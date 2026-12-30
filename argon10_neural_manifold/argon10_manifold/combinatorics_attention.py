"""Combinatoric S_3 dilated manifold scanner, windowed cross/self-attention bypass, and fuzzy attention."""

from __future__ import annotations

import hashlib
from typing import Any, Dict, List, Tuple

import torch
import torch.nn as nn
import torch.nn.functional as F


class ConvolutionalCombinatoricsManifoldScanner(nn.Module):
    """
    18-branch combinatoric 1D depthwise manifold scanner:
      - All 6 permutations of ``S_3`` over a learned 3-tap depthwise kernel
      - x 3 dilation scales ``(1, 2, 4)``
      - Context-conditioned softmax selector over the 18 branches
      - Learned bit-ignore gate + smooth manifold coordinate warp
    """

    def __init__(self, channels: int = 64) -> None:
        super().__init__()
        self.channels = int(channels)
        perms = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]
        self.register_buffer("perm_indices", torch.tensor(perms, dtype=torch.long))
        self.base_kernel_w = nn.Parameter(torch.randn(self.channels, 1, 3) * 0.15)
        self.order_selector = nn.Linear(2 * self.channels, 18)
        self.bit_ignore_gate = nn.Sequential(nn.Linear(2 * self.channels, self.channels), nn.Sigmoid())
        self.manifold_warp_net = nn.Sequential(
            nn.Conv1d(self.channels, self.channels, kernel_size=3, padding=1, groups=self.channels),
            nn.Tanh(),
        )

    def forward(
        self, context_win_bwd: torch.Tensor, query_summary_bd: torch.Tensor
    ) -> Tuple[torch.Tensor, Dict[str, torch.Tensor]]:
        N_w, W_l, D = context_win_bwd.shape
        q_exp_win = query_summary_bd.expand(N_w, D)
        q_exp_tok = q_exp_win.unsqueeze(1).expand(N_w, W_l, D)

        ignore_mask = self.bit_ignore_gate(torch.cat([context_win_bwd, q_exp_tok], dim=-1))
        masked_seq = context_win_bwd * ignore_mask

        x_bdt = masked_seq.permute(0, 2, 1)
        warp_delta = 0.35 * self.manifold_warp_net(x_bdt)
        x_warped = x_bdt + warp_delta * (
            torch.roll(x_bdt, shifts=-1, dims=-1) - torch.roll(x_bdt, shifts=1, dims=-1)
        )

        ctx_summary = torch.cat([masked_seq.mean(dim=1), q_exp_win], dim=-1)
        comb_weights = F.softmax(self.order_selector(ctx_summary), dim=-1)

        branch_outputs: List[torch.Tensor] = []
        for p_idx in range(6):
            perm = self.perm_indices[p_idx]
            w_perm = self.base_kernel_w[:, :, perm]
            for d_val in (1, 2, 4):
                x_pad = F.pad(x_warped, (2 * d_val, 0), mode="replicate")
                branch_outputs.append(F.conv1d(x_pad, w_perm, dilation=d_val, groups=D))

        stack_18 = torch.stack(branch_outputs, dim=1)
        combined_bdt = torch.sum(stack_18 * comb_weights.view(N_w, 18, 1, 1), dim=1)
        out_bwd = F.silu(combined_bdt.permute(0, 2, 1) + masked_seq)

        q_unit = F.normalize(q_exp_win, p=2, dim=-1).unsqueeze(1)
        o_unit = F.normalize(out_bwd, p=2, dim=-1)
        win_token_sim = torch.sum(o_unit * q_unit, dim=-1)
        win_peak_scores, _ = torch.max(win_token_sim, dim=-1)

        return out_bwd, {
            "combinatoric_weights_18": comb_weights,
            "bit_ignore_mask": ignore_mask,
            "win_peak_scores": win_peak_scores,
            "active_bit_fraction": ignore_mask.mean(),
        }


class WindowedCrossSelfAttentionBypass(nn.Module):
    """Query-to-window multihead cross-attention followed by inter-window self-attention."""

    def __init__(self, dim: int = 64, num_heads: int = 4) -> None:
        super().__init__()
        self.dim = int(dim)
        self.cross_attn = nn.MultiheadAttention(embed_dim=self.dim, num_heads=num_heads, batch_first=True)
        self.self_attn = nn.MultiheadAttention(embed_dim=self.dim, num_heads=num_heads, batch_first=True)
        self.norm_cross = nn.LayerNorm(self.dim)
        self.norm_self = nn.LayerNorm(self.dim)
        self.window_score_head = nn.Linear(self.dim, 1)

    def forward(
        self,
        query_emb_1ld: torch.Tensor,
        comb_windows_nwd: torch.Tensor,
        comb_win_peaks_n: torch.Tensor,
        win_lex_priors_n: torch.Tensor,
    ) -> Dict[str, Any]:
        N_w = comb_windows_nwd.shape[0]
        q_rep = query_emb_1ld.expand(N_w, -1, -1)

        cross_out, attn_weights = self.cross_attn(
            query=q_rep, key=comb_windows_nwd, value=comb_windows_nwd, need_weights=True
        )
        win_vecs = self.norm_cross(cross_out + q_rep).mean(dim=1, keepdim=True).permute(1, 0, 2)

        self_out, _ = self.self_attn(query=win_vecs, key=win_vecs, value=win_vecs, need_weights=False)
        refined_wins = self.norm_self(win_vecs + self_out).squeeze(0)

        attn_peak_per_win = attn_weights.max(dim=-1)[0].mean(dim=-1)
        learned_win_logit = torch.tanh(self.window_score_head(refined_wins).squeeze(-1))
        raw_neural_score = 0.45 * comb_win_peaks_n + 0.35 * attn_peak_per_win + 0.20 * learned_win_logit

        lex_gate = torch.clamp(0.15 + 0.85 * (win_lex_priors_n > 0.0).float(), 0.15, 1.0)
        window_scores = raw_neural_score * lex_gate + 0.55 * win_lex_priors_n

        win_weights = F.softmax(window_scores * 4.0, dim=0).unsqueeze(-1)
        bypass_vec = torch.sum(refined_wins * win_weights, dim=0, keepdim=True)
        best_win_idx = int(torch.argmax(window_scores).detach().cpu().item())

        return {
            "bypass_vec": bypass_vec,
            "window_scores": window_scores,
            "best_window_idx": best_win_idx,
            "best_window_score": window_scores[best_win_idx],
        }


class FuzzyCodebookAttentionBridge(nn.Module):
    """Offline character n-gram hash embedding + multihead self-attention bridge."""

    def __init__(self, d_model: int = 64, num_heads: int = 8, ngram_buckets: int = 2048) -> None:
        super().__init__()
        self.d_model = int(d_model)
        self.ngram_buckets = int(ngram_buckets)
        self.ngram_embed = nn.Embedding(self.ngram_buckets, self.d_model)
        self.attn = nn.MultiheadAttention(embed_dim=self.d_model, num_heads=num_heads, batch_first=True)
        self.norm = nn.LayerNorm(self.d_model)

    def _ngram_ids(self, text: str, max_len: int = 48) -> List[int]:
        s = (text or "").lower().strip()
        if not s:
            return [0]
        ids: List[int] = []
        padded = f"<{s}>"
        for i in range(max(1, len(padded) - 2)):
            tri = padded[i : i + 3]
            h = int(hashlib.blake2b(tri.encode("utf-8"), digest_size=4).hexdigest(), 16)
            ids.append(h % self.ngram_buckets)
            if len(ids) >= max_len:
                break
        return ids

    def forward(self, query_text: str, key_text: str) -> Tuple[torch.Tensor, torch.Tensor]:
        dev = self.ngram_embed.weight.device
        q_ids = torch.tensor([self._ngram_ids(query_text)], dtype=torch.long, device=dev)
        k_ids = torch.tensor([self._ngram_ids(key_text)], dtype=torch.long, device=dev)
        q_e = self.ngram_embed(q_ids)
        k_e = self.ngram_embed(k_ids)
        out, _ = self.attn(q_e, k_e, k_e, need_weights=False)
        q_vec = self.norm(q_e + out).mean(dim=1).squeeze(0)
        k_vec = k_e.mean(dim=1).squeeze(0)
        return q_vec, k_vec


class QueryContextCrossAttentionTransformer(nn.Module):
    """Generic residual cross-attention block between a context representation and a query."""

    def __init__(self, d_model: int = 64, num_heads: int = 8) -> None:
        super().__init__()
        self.attn = nn.MultiheadAttention(embed_dim=d_model, num_heads=num_heads, batch_first=True)
        self.norm1 = nn.LayerNorm(d_model)
        self.ffn = nn.Sequential(
            nn.Linear(d_model, d_model * 2),
            nn.GELU(),
            nn.Linear(d_model * 2, d_model),
        )
        self.norm2 = nn.LayerNorm(d_model)

    def forward(self, context_vec: torch.Tensor, query_vec: torch.Tensor) -> torch.Tensor:
        c = context_vec.view(1, 1, -1) if context_vec.dim() == 1 else context_vec
        q = query_vec.view(1, 1, -1) if query_vec.dim() == 1 else query_vec
        out, _ = self.attn(q, c, c, need_weights=False)
        h = self.norm1(q + out)
        return self.norm2(h + self.ffn(h))
