"""Pure offline deterministic word + character-trigram codebook tokenizer."""

from __future__ import annotations

import hashlib
import re
from typing import List, Sequence, Tuple, Union

import numpy as np


class OfflineCodebookTokenizer:
    """
    Deterministic zero-dependency hash tokenizer mapping arbitrary text strings
    to bounded codebook IDs in ``[1, vocab_size - 1]`` (``0`` reserved for padding).

    Combines:
      - Blake2b (32-bit) full-word hash bucket
      - SHA-1 (32-bit) character-trigram subword hash buckets (up to 4 trigrams/word)

    Contains zero network access, zero disk I/O, and zero external vocabulary files.
    """

    def __init__(self, vocab_size: int = 4096) -> None:
        if vocab_size < 16:
            raise ValueError("vocab_size must be at least 16")
        self.vocab_size = int(vocab_size)

    def _word_bucket(self, word: str) -> int:
        h = int(hashlib.blake2b(word.encode("utf-8"), digest_size=4).hexdigest(), 16)
        return 1 + (h % (self.vocab_size - 1))

    def _trigram_bucket(self, trigram: str) -> int:
        h = int(hashlib.sha1(f"<{trigram}>".encode("utf-8")).hexdigest()[:8], 16)
        return 1 + (h % (self.vocab_size - 1))

    def encode_text(self, text: str, max_len: int = 64) -> np.ndarray:
        """Encode a single text string to an int64 array of shape ``(max_len,)``."""
        clean = re.sub(r"\s+", " ", (text or "").lower().strip())
        arr = np.zeros(max_len, dtype=np.int64)
        if not clean:
            return arr

        tokens: List[int] = []
        for w in re.findall(r"[a-z0-9_]+", clean):
            tokens.append(self._word_bucket(w))
            if len(w) >= 3:
                for i in range(0, min(len(w) - 2, 4)):
                    tokens.append(self._trigram_bucket(w[i : i + 3]))
            if len(tokens) >= max_len:
                break

        n_copy = min(len(tokens), max_len)
        arr[:n_copy] = tokens[:n_copy]
        return arr

    def _lexical_overlap_prior(self, window_text: str, query_text: str) -> float:
        q_words = set(re.findall(r"[a-z0-9_]+", (query_text or "").lower()))
        if not q_words:
            return 0.0
        w_words = set(re.findall(r"[a-z0-9_]+", (window_text or "").lower()))
        if not w_words:
            return 0.0
        exact_hits = len(q_words & w_words)
        partial_hits = sum(
            1 for qw in q_words if len(qw) >= 4 and any(qw[:4] in ww for ww in w_words)
        )
        return float((exact_hits + 0.35 * partial_hits) / max(1, len(q_words)))

    def encode_windows(
        self,
        windows_or_text: Union[str, Sequence[str]],
        query_text: str = "",
        max_windows: int = 16,
        win_len: int = 64,
    ) -> Tuple[np.ndarray, np.ndarray]:
        """
        Encode either a list of context window strings or one long document string into:
          - ``win_ids``: int64 array ``(N_w, win_len)``
          - ``win_priors``: float32 array ``(N_w,)`` lexical overlap priors against ``query_text``
        """
        if isinstance(windows_or_text, str):
            words = windows_or_text.split()
            if not words:
                return (
                    np.zeros((1, win_len), dtype=np.int64),
                    np.zeros(1, dtype=np.float32),
                )
            words_per_win = 32
            stride = max(14, len(words) // max(1, max_windows * 2))
            chunks = [
                " ".join(words[s : s + words_per_win])
                for s in range(0, len(words), stride)
            ]
        else:
            chunks = [str(c) for c in windows_or_text if str(c).strip()]

        if not chunks:
            return (
                np.zeros((1, win_len), dtype=np.int64),
                np.zeros(1, dtype=np.float32),
            )

        scored = [(self._lexical_overlap_prior(c, query_text), c) for c in chunks]
        if query_text:
            scored.sort(key=lambda x: x[0], reverse=True)
        picked = scored[:max_windows]

        win_ids = np.stack([self.encode_text(c, max_len=win_len) for _, c in picked], axis=0)
        win_priors = np.array([p for p, _ in picked], dtype=np.float32)
        return win_ids, win_priors
