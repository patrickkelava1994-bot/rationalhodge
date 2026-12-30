"""
Unified Standalone ``Argon10ManifoldNetwork`` assembling all 18 canonical neural
submodules (plus optional ``CertifiedProperSpikingFastSynapse`` in spiking mode).

Zero network access, zero online crawling, zero hardcoded domain logic.
Accepts raw strings, token IDs, or continuous tensors, plus optional graph structure.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple, Union

import torch
import torch.nn as nn
import torch.nn.functional as F

from .combinatorics_attention import (
    ConvolutionalCombinatoricsManifoldScanner,
    WindowedCrossSelfAttentionBypass,
)
from .hyperzoom import AsymmetricConcatCoordinator, ConcentricHyperzoomGuidanceSpace
from .soma import (
    CertifiedMultiCompartmentDendriticSiegertSoma,
    CertifiedProperSpikingDendriticSiegertSoma,
    CertifiedProperSpikingFastSynapse,
)
from .spiking_cascade import SpikingCascadeInterruptionAndDeltaCodebook
from .tokenizer import OfflineCodebookTokenizer
from .topology_pde import (
    CompactifiedHypercubeResolventCoupling,
    DualPDEHexeractAutoregressiveController,
    IncidenceResolventDiscoveryModule,
    StandaloneMultiGraphPDEZoo,
)


class Argon10ManifoldNetwork(nn.Module):
    """
    Standalone generic Argon-10 Neural Manifold Network.

    Submodules (exact canonical names matching 199/199 ``net_state_dict`` tensors):
      1. ``codebook_embed``                      (4096 x 64)
      2. ``combinatoric_scanner``                (S_3 x 3 dilations = 18 branches)
      3. ``attn_bypass``                         (Query-to-window cross + self attention)
      4. ``concentric_guidance``                 (Detached Fourier/Mellin hyperzoom, no_grad)
      5. ``incidence_resolvent``                 (Rota-Fubini / Mobius poset resolvent)
      6. ``hexeract_6d``                         (64V/192E Clifford Hexeract Q_6 FWHT)
      7. ``dendritic_soma``                      (Continuous or Proper {0,1} LIF-Siegert)
      8. ``lstm_cell``                           (64D recurrent manifold memory)
      9. ``zipper_gate``                         (Coherent vs. Innovation gate kappa(t))
     10. ``ignore_neuron``                       (Telemetry-conditioned validity gate)
     11. ``traj_ring_buffer``                    (1 x 64 x 64 detached trajectory history)
     12. ``nav_policy_head``                     (2-way decision logits)
     13. ``link_scorer_head``                    (Generic candidate scoring MLP, 198 -> 64 -> 1)
     14. ``iter_to_unique_head``                 (Halting/distance estimate head)
     15. ``asymmetric_concat_zoom``              (Detached 2-pass seq + graph zoom coordinator)
     16. ``hexeract_line_integral_autoregressor`` (Outer 6D PDE + gauge bound + inner S^1 AR)
     17. ``multi_graph_pde_zoo``                 (4-PDE Graph Solver Zoo)
     18. ``spiking_delta_codebook``              (512-slot 8-atomic cascade interruption codebook)
     (+ ``fast_spike_synapse`` when ``spiking_mode == "proper_spiking"``)
    """

    def __init__(
        self,
        vocab_size: int = 4096,
        dim: int = 64,
        num_heads: int = 4,
        spiking_mode: str = "proper_spiking",
    ) -> None:
        super().__init__()
        if spiking_mode not in ("proper_spiking", "continuous"):
            raise ValueError("spiking_mode must be 'proper_spiking' or 'continuous'")
        self.vocab_size = int(vocab_size)
        self.dim = int(dim)
        self.spiking_mode = spiking_mode
        self.tokenizer = OfflineCodebookTokenizer(vocab_size=self.vocab_size)

        self.codebook_embed = nn.Embedding(self.vocab_size, self.dim, padding_idx=0)
        self.combinatoric_scanner = ConvolutionalCombinatoricsManifoldScanner(channels=self.dim)
        self.attn_bypass = WindowedCrossSelfAttentionBypass(dim=self.dim, num_heads=num_heads)
        self.concentric_guidance = ConcentricHyperzoomGuidanceSpace(hidden_dim=self.dim)
        self.incidence_resolvent = IncidenceResolventDiscoveryModule(channels=self.dim, max_chain_order=4)
        self.hexeract_6d = CompactifiedHypercubeResolventCoupling(
            channels=self.dim, hypercube_dim=6, initial_eta=0.08, resolvent_mode="edge_exact"
        )
        if self.spiking_mode == "proper_spiking":
            self.dendritic_soma: nn.Module = CertifiedProperSpikingDendriticSiegertSoma(
                total_dend_in=2 * self.dim + 6, hidden_dim=self.dim
            )
            self.fast_spike_synapse: Optional[CertifiedProperSpikingFastSynapse] = (
                CertifiedProperSpikingFastSynapse(in_dim=self.dim, hidden_dim=32, gain=1.0)
            )
        else:
            self.dendritic_soma = CertifiedMultiCompartmentDendriticSiegertSoma(
                total_dend_in=2 * self.dim + 6, hidden_dim=self.dim
            )
            self.fast_spike_synapse = None

        self.lstm_cell = nn.LSTMCell(self.dim + 6, self.dim)
        self.zipper_gate = nn.Sequential(nn.Linear(2 * self.dim, self.dim), nn.Sigmoid())
        self.ignore_neuron = nn.Sequential(nn.Linear(6, 1), nn.Sigmoid())
        with torch.no_grad():
            self.ignore_neuron[0].bias.fill_(2.0)

        self.register_buffer("traj_ring_buffer", torch.zeros(1, 64, self.dim))
        self.traj_len: int = 0

        self.nav_policy_head = nn.Linear(self.dim, 2)
        self.link_scorer_head = nn.Sequential(
            nn.Linear(3 * self.dim + 6, self.dim), nn.SiLU(), nn.Linear(self.dim, 1)
        )
        self.iter_to_unique_head = nn.Sequential(
            nn.Linear(self.dim, self.dim // 2), nn.SiLU(), nn.Linear(self.dim // 2, 1)
        )

        self.asymmetric_concat_zoom = AsymmetricConcatCoordinator(
            concentric_space=self.concentric_guidance, dim=self.dim
        )
        self.hexeract_line_integral_autoregressor = DualPDEHexeractAutoregressiveController(
            dim=self.dim, autoregress_steps=3
        )
        self.multi_graph_pde_zoo = StandaloneMultiGraphPDEZoo(dim=self.dim)
        self.spiking_delta_codebook = SpikingCascadeInterruptionAndDeltaCodebook(
            num_buckets=512, dim=self.dim
        )

        self.hx: Optional[Tuple[torch.Tensor, torch.Tensor]] = None

    def reset_state(self) -> None:
        self.hx = None
        self.traj_len = 0
        with torch.no_grad():
            self.traj_ring_buffer.zero_()
        if isinstance(self.dendritic_soma, CertifiedProperSpikingDendriticSiegertSoma):
            self.dendritic_soma.reset_spiking_state(1, self.traj_ring_buffer.device)
        self.asymmetric_concat_zoom.telescoping_zoom.h_zoom_recurrent = None
        self.spiking_delta_codebook.reset_history()

    def _resolve_inputs(
        self,
        *,
        query_text: Optional[str],
        context_texts: Optional[Union[str, Sequence[str]]],
        query_ids: Optional[torch.Tensor],
        window_ids: Optional[torch.Tensor],
        win_lex_priors: Optional[torch.Tensor],
        query_emb: Optional[torch.Tensor],
        context_windows: Optional[torch.Tensor],
    ) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        dev = self.codebook_embed.weight.device
        dt = self.codebook_embed.weight.dtype
        if query_emb is not None and context_windows is not None:
            q_e = query_emb.to(device=dev, dtype=dt)
            p_e = context_windows.to(device=dev, dtype=dt)
            if q_e.dim() == 2:
                q_e = q_e.unsqueeze(0)
            if p_e.dim() == 2:
                p_e = p_e.unsqueeze(0)
            priors = (
                win_lex_priors.to(device=dev, dtype=dt)
                if win_lex_priors is not None
                else torch.zeros(p_e.shape[0], device=dev, dtype=dt)
            )
            return q_e, p_e, priors

        if query_ids is not None and window_ids is not None:
            q_ids = query_ids.to(device=dev, dtype=torch.long)
            w_ids = window_ids.to(device=dev, dtype=torch.long)
            if q_ids.dim() == 1:
                q_ids = q_ids.unsqueeze(0)
            if w_ids.dim() == 1:
                w_ids = w_ids.unsqueeze(0)
            priors = (
                win_lex_priors.to(device=dev, dtype=dt)
                if win_lex_priors is not None
                else torch.zeros(w_ids.shape[0], device=dev, dtype=dt)
            )
            return self.codebook_embed(q_ids), self.codebook_embed(w_ids), priors

        if query_text is not None or context_texts is not None:
            q_arr = self.tokenizer.encode_text(query_text or "", max_len=64)
            w_arr, pr_arr = self.tokenizer.encode_windows(
                context_texts if context_texts is not None else [query_text or ""],
                query_text=query_text or "",
                max_windows=16,
                win_len=64,
            )
            q_ids = torch.tensor(q_arr, device=dev, dtype=torch.long).unsqueeze(0)
            w_ids = torch.tensor(w_arr, device=dev, dtype=torch.long)
            priors = torch.tensor(pr_arr, device=dev, dtype=dt)
            return self.codebook_embed(q_ids), self.codebook_embed(w_ids), priors

        raise ValueError("Provide (query_emb, context_windows), (query_ids, window_ids), or (query_text, context_texts).")

    def forward(
        self,
        *,
        query_text: Optional[str] = None,
        context_texts: Optional[Union[str, Sequence[str]]] = None,
        query_ids: Optional[torch.Tensor] = None,
        window_ids: Optional[torch.Tensor] = None,
        win_lex_priors: Optional[torch.Tensor] = None,
        query_emb: Optional[torch.Tensor] = None,
        context_windows: Optional[torch.Tensor] = None,
        telemetry_6d: Optional[torch.Tensor] = None,
        valid_flag: Optional[torch.Tensor] = None,
        candidate_embs: Optional[torch.Tensor] = None,
        candidate_feats: Optional[torch.Tensor] = None,
        node_features: Optional[torch.Tensor] = None,
        edge_index: Optional[torch.Tensor] = None,
        run_cascade_observer: bool = True,
    ) -> Dict[str, Any]:
        dev = self.codebook_embed.weight.device
        dt = self.codebook_embed.weight.dtype

        q_e, p_win_e, priors = self._resolve_inputs(
            query_text=query_text,
            context_texts=context_texts,
            query_ids=query_ids,
            window_ids=window_ids,
            win_lex_priors=win_lex_priors,
            query_emb=query_emb,
            context_windows=context_windows,
        )
        q_sum = q_e.mean(dim=1)  # (1, D)

        if telemetry_6d is None:
            tel = torch.zeros(1, 6, device=dev, dtype=dt)
        else:
            tel = telemetry_6d.to(device=dev, dtype=dt).view(1, 6)
        v_flag = (
            torch.ones(1, 1, device=dev, dtype=dt)
            if valid_flag is None
            else valid_flag.to(device=dev, dtype=dt).view(1, 1)
        )
        g_ign = v_flag.clamp(0.0, 1.0) * self.ignore_neuron(tel)

        comb_wins, comb_info = self.combinatoric_scanner(p_win_e, q_sum)
        attn_out = self.attn_bypass(q_e, comb_wins, comb_info["win_peak_scores"], priors)
        bypass_vec = attn_out["bypass_vec"]

        if self.hx is None or self.hx[0].device != dev:
            h_prev = torch.zeros(1, self.dim, device=dev, dtype=dt)
            c_prev = torch.zeros(1, self.dim, device=dev, dtype=dt)
        else:
            h_prev, c_prev = self.hx[0].detach(), self.hx[1].detach()

        h_new, c_new = self.lstm_cell(torch.cat([bypass_vec * g_ign, tel * g_ign], dim=-1), (h_prev, c_prev))

        dend_in = torch.cat([h_new, bypass_vec, tel], dim=-1)
        upsilon, gamma = self.dendritic_soma.compute_box_a_and_b(dend_in)
        kappa = self.zipper_gate(torch.cat([h_new, bypass_vec], dim=-1))
        phi_rss, sieg_rate = self.dendritic_soma.forward_rss(c_new + upsilon, gamma, kappa_gate=kappa)

        h_soma = g_ign * phi_rss + (1.0 - g_ign) * h_prev
        c_soma = g_ign * c_new + (1.0 - g_ign) * c_prev
        self.hx = (h_soma, c_soma)

        with torch.no_grad():
            self.traj_ring_buffer = torch.cat(
                [self.traj_ring_buffer[:, 1:, :].to(dev), h_soma.detach().unsqueeze(1)], dim=1
            )
            self.traj_len = min(64, self.traj_len + 1)

        T_active = max(4, self.traj_len)
        seq_in = torch.cat([self.traj_ring_buffer[:, -T_active:-1, :].detach(), h_soma.unsqueeze(1)], dim=1)
        seq_guided, _g_info = self.concentric_guidance.forward_sequence_guidance(seq_in)
        inc_out = self.incidence_resolvent(seq_guided)
        h_inc_last = inc_out["resolved_sequence"][:, -1, :]
        synergy_q = float(inc_out["synergy_quotient"][0, -1, 0].detach().cpu().item())

        h_hex, _g_edges = self.hexeract_6d(h_inc_last)
        h_fused = (1.0 - kappa) * (0.65 * h_soma + 0.35 * h_hex) + kappa * bypass_vec

        base_nav_logits = self.nav_policy_head(h_fused)
        base_pred_iters = 1.0 + F.softplus(self.iter_to_unique_head(h_fused)).squeeze(-1) * 5.0

        zoom_out = self.asymmetric_concat_zoom(
            h_main=h_fused,
            traj_seq_detached=seq_in.detach(),
            main_weight_detached=self.incidence_resolvent.q_proj.weight.detach(),
            g_ign=g_ign.detach(),
            base_nav_logits=base_nav_logits,
            base_pred_iters=base_pred_iters,
            node_features=node_features,
            edge_index=edge_index,
        )

        ar_out = self.hexeract_line_integral_autoregressor(
            current_state_vec=h_fused.squeeze(0),
            query_vec=q_sum.squeeze(0),
            candidate_vecs=candidate_embs.to(device=dev, dtype=dt) if candidate_embs is not None else None,
        )

        pde_out = None
        if node_features is not None and node_features.shape[0] >= 1:
            pde_out = self.multi_graph_pde_zoo.solve_all_four_graph_pdes(
                node_features=node_features.to(device=dev, dtype=dt),
                edge_index=edge_index.to(device=dev) if edge_index is not None else None,
                query_vec=q_sum.squeeze(0),
            )

        candidate_scores = None
        if candidate_embs is not None and candidate_embs.shape[0] > 0:
            c_e = candidate_embs.to(device=dev, dtype=dt)
            M = c_e.shape[0]
            c_f = (
                candidate_feats.to(device=dev, dtype=dt)
                if candidate_feats is not None
                else torch.zeros(M, 5, device=dev, dtype=dt)
            )
            h_rep = h_fused.expand(M, -1)
            q_rep = q_sum.expand(M, -1)
            q_cos = F.cosine_similarity(q_rep, c_e, dim=-1).unsqueeze(-1)
            scorer_in = torch.cat([h_rep, q_rep, c_e, c_f, q_cos], dim=-1)
            candidate_scores = self.link_scorer_head(scorer_in).squeeze(-1)
            if ar_out["candidate_alignment_bonus"] is not None:
                candidate_scores = candidate_scores + 0.5 * ar_out["candidate_alignment_bonus"]

        bin_spikes = None
        fast_spikes = None
        membrane_v = None
        if isinstance(self.dendritic_soma, CertifiedProperSpikingDendriticSiegertSoma):
            bin_spikes = self.dendritic_soma.last_binary_spikes
            membrane_v = self.dendritic_soma.last_membrane_v
            if self.fast_spike_synapse is not None:
                _fc, fast_spikes = self.fast_spike_synapse(bypass_vec)

        cascade_event = None
        if run_cascade_observer:
            v_val = float(membrane_v.mean().item()) if membrane_v is not None else float(upsilon.detach().mean().item())
            cascade_event = self.spiking_delta_codebook.observe_and_interrupt(
                V_membrane=v_val,
                siegert_nu=float(sieg_rate.detach().mean().item()),
                attn_phi=float(kappa.detach().mean().item()),
                noise_sigma=float(gamma.detach().mean().item()),
                admitted_hit=bool(sieg_rate.detach().mean().item() > 0.45),
            )

        return {
            "h_fused": h_fused,
            "h_soma": h_soma,
            "h_hexeract": h_hex,
            "h_zoom": zoom_out["h_zoom"],
            "autoregressive_target_64d": ar_out["synthesized_target_64d"],
            "graph_pde_potential": pde_out["active_potential"] if pde_out is not None else None,
            "graph_pde_residual": pde_out["static_residual"] if pde_out is not None else None,
            "policy_logits": zoom_out["nav_logits"],
            "predicted_halting_steps": zoom_out["pred_iters"],
            "candidate_scores": candidate_scores,
            "kappa_coherent_gate": kappa,
            "siegert_rate_mean": float(sieg_rate.detach().mean().item()),
            "rota_synergy_q": synergy_q,
            "binary_spikes": bin_spikes,
            "fast_spikes": fast_spikes,
            "membrane_v": membrane_v,
            "cascade_atomic_event": cascade_event,
        }

    def architecture_summary(self) -> Dict[str, Any]:
        """Return per-subsystem parameter/buffer counts for quick architectural inspection."""
        groups: Dict[str, Dict[str, int]] = {}
        total_params = 0
        total_buffers = 0
        for name, mod in self.named_children():
            np_cnt = sum(p.numel() for p in mod.parameters())
            nb_cnt = sum(b.numel() for b in mod.buffers())
            groups[name] = {"params": np_cnt, "buffers": nb_cnt}
            total_params += np_cnt
            total_buffers += nb_cnt
        buf_ring = self.traj_ring_buffer.numel()
        total_buffers += buf_ring
        groups["traj_ring_buffer"] = {"params": 0, "buffers": buf_ring}
        return {
            "spiking_mode": self.spiking_mode,
            "dim": self.dim,
            "vocab_size": self.vocab_size,
            "total_params": total_params,
            "total_buffers": total_buffers,
            "submodules": groups,
        }

    def load_legacy_checkpoint(self, ckpt_path: Union[str, Path]) -> Dict[str, Any]:
        """
        Hydrate ``net_state_dict`` from a legacy ``argon_neural_checkpoint.pt`` file,
        ignoring crawler/URL metadata keys.
        """
        ckpt = torch.load(Path(ckpt_path), map_location="cpu", weights_only=False)
        sd = ckpt["net_state_dict"] if isinstance(ckpt, dict) and "net_state_dict" in ckpt else ckpt
        res = self.load_state_dict(sd, strict=False)
        return {
            "total_ckpt_keys": len(sd),
            "loaded_keys": len(sd) - len(res.unexpected_keys),
            "missing_keys": list(res.missing_keys),
            "unexpected_keys": list(res.unexpected_keys),
        }
