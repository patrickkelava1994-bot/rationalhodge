#!/usr/bin/env python3
"""Exact proof-carrying census of Fermat fourfold Hodge (2,2)-characters.

Mirrors rationalhodge-main/FermatFourfoldHodge.lean bit-for-bit:

  * `check_is_hodge` mirrors `checkIsHodge` (unitsHalf, complementary units).
  * `gen_indec(m, mode)`:
      mode "a0"   = exact mirror of `genIndec6` (kills all 15 vanishing pairs
                   but zero-sum triples only through the first entry);
      mode "full" = all 20 triples dead (audit semantics / `HasZeroSumTriple`).
  * Certificate search over the FULL IsAlgCert calculus:
      grammar (kernel-checkable by the repo's `checkCert`):
        .cancel1  alpha + {x, m-x} = two Hodge quadruples (surfaces)
        .cancel2  alpha + {x,m-x} + {y,m-y} = Hodge quad + ZST sextuple
                  (z6 emitted in an order whose first entry lies in the
                   zero-sum triple, so the repo's `hasZST6Bool` fires)
      extended (IsAlgCert constructors, emitted as term-mode Lean proofs):
        .glueNonzero (Shioda Case 2): 3+3 split with complementary glue b
        .aokiOdd/.aokiEven standard sextuples (d = 5 / d = 4)
        .ascent: certify d*alpha at degree d*m, pull back to alpha
        .descent: imprimitive characters reduce to degree m/gcd
  * Emits Lean tables + theorem fragments in the repository's exact style.

Usage:
    python3 fermat_cert_atlas.py --max-deg 60
    python3 fermat_cert_atlas.py --min-deg 3 --max-deg 36 --emit-lean OUT.lean
"""
from __future__ import annotations

import argparse
import json
import math
import sys
import time
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

Char = Tuple[int, ...]
Witness = Dict[str, object]


# ---------------------------------------------------------------- modular basics

def units_all(m: int) -> Tuple[int, ...]:
    return tuple(t for t in range(1, m) if math.gcd(t, m) == 1)


def units_half(m: int) -> Tuple[int, ...]:
    return tuple(t for t in range(1, m // 2 + 1) if math.gcd(t, m) == 1)


@lru_cache(maxsize=None)
def check_is_hodge(m: int, alpha: Tuple[int, ...]) -> bool:
    """Mirror of checkIsHodge (order-insensitive: used on sorted lists)."""
    if m < 2 or len(alpha) % 2 != 0:
        return False
    s = 0
    for a in alpha:
        if not (0 < a < m):
            return False
        s += a
    if s % m != 0:
        return False
    target = (len(alpha) // 2) * m
    return all(sum((t * a) % m for a in alpha) == target for t in units_half(m))


def has_vp(m: int, alpha: Sequence[int]) -> bool:
    return any(alpha[i] + alpha[j] == m
               for i in range(len(alpha))
               for j in range(i + 1, len(alpha)))


def has_zst_full(m: int, alpha: Sequence[int]) -> bool:
    return any(sum(tri) % m == 0 for tri in combinations(alpha, 3))


# ---------------------------------------------------------------- enumeration

def gen_indec(m: int, mode: str = "a0") -> List[Char]:
    """Sorted 6-tuples in {1..m-1}^6, sum 3m, no vanishing pair, and
    zero-sum-triple-free in the requested sense."""
    target = 3 * m
    out: List[Char] = []
    full = (mode == "full")
    for a0 in range(1, min(m // 2, target) + 1):
        for a1 in range(a0, min(m - 1, (target - a0) // 5) + 1):
            if a0 + a1 == m:
                continue
            s1 = a0 + a1
            for a2 in range(a1, min(m - 1, (target - s1) // 4) + 1):
                if (a0 + a2 == m or a1 + a2 == m or (a0 + a1 + a2) % m == 0):
                    continue
                s2 = s1 + a2
                for a3 in range(a2, min(m - 1, (target - s2) // 3) + 1):
                    if (a0 + a3 == m or a1 + a3 == m or a2 + a3 == m
                            or (a0 + a1 + a3) % m == 0 or (a0 + a2 + a3) % m == 0):
                        continue
                    if full and (a1 + a2 + a3) % m == 0:
                        continue
                    s3 = s2 + a3
                    for a4 in range(a3, min(m - 1, (target - s3) // 2) + 1):
                        if (a0 + a4 == m or a1 + a4 == m or a2 + a4 == m
                                or a3 + a4 == m or (a0 + a1 + a4) % m == 0
                                or (a0 + a2 + a4) % m == 0
                                or (a0 + a3 + a4) % m == 0):
                            continue
                        if full and ((a1 + a2 + a4) % m == 0
                                     or (a1 + a3 + a4) % m == 0
                                     or (a2 + a3 + a4) % m == 0):
                            continue
                        a5 = target - s3 - a4
                        if a4 > a5 or a5 >= m:
                            continue
                        if (a0 + a5 == m or a1 + a5 == m or a2 + a5 == m
                                or a3 + a5 == m or a4 + a5 == m
                                or (a0 + a1 + a5) % m == 0
                                or (a0 + a2 + a5) % m == 0
                                or (a0 + a3 + a5) % m == 0
                                or (a0 + a4 + a5) % m == 0):
                            continue
                        if full and ((a1 + a2 + a5) % m == 0
                                     or (a1 + a3 + a5) % m == 0
                                     or (a2 + a3 + a5) % m == 0
                                     or (a1 + a4 + a5) % m == 0
                                     or (a2 + a4 + a5) % m == 0
                                     or (a3 + a4 + a5) % m == 0):
                            continue
                        out.append((a0, a1, a2, a3, a4, a5))
    return out


# ---------------------------------------------------------------- orbits

def scale_sorted(m: int, t: int, alpha: Sequence[int]) -> Char:
    return tuple(sorted((t * a) % m for a in alpha))


def galois_orbit(m: int, alpha: Sequence[int]) -> List[Char]:
    return sorted({scale_sorted(m, t, alpha) for t in units_all(m)})


def orbit_reps(m: int, tuples: Sequence[Char]) -> List[Char]:
    reps: Dict[Char, Char] = {}
    for a in tuples:
        canon = galois_orbit(m, a)[0]
        reps.setdefault(canon, canon)
    return sorted(reps)


# ---------------------------------------------------------------- certificate search

def find_cancel1(m: int, alpha: Sequence[int]) -> Optional[Witness]:
    """(.cancel1 x b1 b2): alpha + {x, m-x} permutes into two Hodge quads."""
    for x in range(1, m // 2 + 1):
        pool = tuple(sorted(list(alpha) + [x, m - x]))
        for quad in combinations(pool[1:], 3):  # quads containing pool[0]
            b1 = tuple(sorted((pool[0],) + quad))
            if sum(b1) % m or not check_is_hodge(m, b1):
                continue
            rest = list(pool)
            for v in b1:
                rest.remove(v)
            b2 = tuple(rest)
            if sum(b2) % m or not check_is_hodge(m, b2):
                continue
            return {"kind": "cancel1", "x": x, "b1": list(b1), "b2": list(b2)}
    return None


def find_cancel2(m: int, alpha: Sequence[int]) -> Optional[Witness]:
    """(.cancel2 x y b4 z6): alpha + two VP pairs = Hodge quad + ZST sextuple.

    All C(10,4) quads are tried (quad/sextuple roles are not symmetric).
    z6 is ordered so its first entry lies in a zero-sum triple, matching
    hasZST6Bool's a0-limited check.
    """
    for x in range(1, m // 2 + 1):
        for y in range(x, m // 2 + 1):
            pool = tuple(sorted(list(alpha) + [x, m - x, y, m - y]))
            for quad in combinations(range(10), 4):
                b4 = tuple(sorted(pool[i] for i in quad))
                if sum(b4) % m or not check_is_hodge(m, b4):
                    continue
                z6 = [pool[i] for i in range(10) if i not in quad]
                if not check_is_hodge(m, tuple(sorted(z6))):
                    continue
                trip = None
                for i, j, k in combinations(range(6), 3):
                    if (z6[i] + z6[j] + z6[k]) % m == 0:
                        trip = (i, j, k)
                        break
                if trip is None:
                    continue
                i0 = trip[0]
                ordered = [z6[i0]] + [z6[t] for t in range(6) if t != i0]
                if not any((ordered[0] + ordered[a] + ordered[b]) % m == 0
                           for a, b in combinations(range(1, 6), 2)):
                    continue  # cannot happen, but mirrors hasZST6Bool exactly
                return {"kind": "cancel2", "x": x, "y": y,
                        "b4": list(b4), "z6": ordered}
    return None


def find_vp(m: int, alpha: Sequence[int]) -> Optional[Witness]:
    """Trivial VP extraction (grammar cert `.vp`): alpha contains {x, m-x}.

    Only fires for lifted / descended aux chars (census reps are VP-free).
    Member is ordered with the pair's first element at the head so that the
    repo's `extractVP` finds it.
    """
    idx = [(i, j) for i in range(6) for j in range(i + 1, 6)
           if alpha[i] + alpha[j] == m]
    if not idx:
        return None
    i, j = idx[0]
    x = min(alpha[i], alpha[j])
    rest = [alpha[k] for k in range(6) if k not in (i, j)]
    if not check_is_hodge(m, tuple(sorted(rest))):
        return None  # impossible by isHodge_cancel_vp; guards mirror bugs
    member = [x] + rest + [m - x]
    return {"kind": "vp", "x": x, "rest": rest, "member": member}


def find_zst(m: int, alpha: Sequence[int]) -> Optional[Witness]:
    """Trivial ZST (grammar cert `.zst`): alpha has a zero-sum triple.

    Member ordered so the triple's first element is at the head, matching
    `hasZST6Bool`'s a0-limited check.
    """
    for i, j, k in combinations(range(6), 3):
        if (alpha[i] + alpha[j] + alpha[k]) % m == 0:
            c = alpha[i]
            member = [c] + [alpha[t] for t in range(6) if t != i]
            return {"kind": "zst", "triple": [alpha[i], alpha[j], alpha[k]],
                    "member": member}
    return None


def find_glue(m: int, alpha: Sequence[int]) -> Optional[Witness]:
    """(glueNonzero b beta gamma): 3+3 split; beta+[b], gamma+[m-b] Hodge."""
    for beta_idx in combinations(range(6), 3):
        beta = tuple(sorted(alpha[i] for i in beta_idx))
        gamma = tuple(sorted(alpha[i] for i in range(6) if i not in beta_idx))
        if beta > gamma:
            continue
        b = (-sum(beta)) % m
        if b == 0:
            continue
        if not check_is_hodge(m, tuple(sorted(beta + (b,)))):
            continue
        if not check_is_hodge(m, tuple(sorted(gamma + (m - b,)))):
            continue
        return {"kind": "glue", "b": b, "beta": list(beta), "gamma": list(gamma)}
    return None


@lru_cache(maxsize=None)
def aoki_family(m: int, d: int) -> List[Tuple[List[int], int]]:
    """Standard sextuples delta_{m,d}(a) in DEFINITION order, with their a.

    d = 5 (aokiStdOdd, needs 5 | m) or d = 4 (aokiStdEven, needs 4 | m).
    """
    out: List[Tuple[List[int], int]] = []
    if m % d:
        return out
    q = m // d
    for a in range(1, m):
        if (d * a) % m == 0:
            continue
        if d == 5:
            lst = [(a + j * q) % m for j in range(5)] + [m - (5 * a) % m]
        else:
            lst = [(a + j * q) % m for j in range(4)] + [m - (4 * a) % m, m // 2]
        if not all(0 < v < m for v in lst):
            continue
        if not check_is_hodge(m, tuple(sorted(lst))):
            continue
        out.append((lst, a))
    return out


def find_aoki(m: int, alpha: Sequence[int]) -> Optional[Witness]:
    """alpha's Galois orbit meets a standard sextuple (as a multiset).

    Only iterates units on `alpha` itself: the orbit of alpha is exactly
    {t * alpha}, so testing every unit t here covers every member.
    """
    fams = [(d, aoki_family(m, d)) for d in (5, 4)]
    if not any(f for _, f in fams):
        return None
    for t in units_all(m):
        s = scale_sorted(m, t, alpha)
        for d, fam in fams:
            for lst, a in fam:
                if tuple(sorted(lst)) == s:
                    scaled = [(t * v) % m for v in alpha]
                    return {"kind": "aoki", "d": d, "a": a, "unit": t,
                            "delta": lst, "scaled_member": scaled,
                            "member": list(alpha)}
    return None


def sub_certify_sextuple(m: int, s: Sequence[int],
                         twopair_depth: int = 0) -> Optional[Witness]:
    """Certify a sextuple piece by direct rules, plus nested two-pair.

    twopair_depth = 0: direct rules only (vp, zst, cancel1, glue, aoki).
    twopair_depth = k > 0: also try a two-pair whose own sextuple may nest
    to depth k-1.  Depth 1 suffices for the m = 50 witness
    [1, 7, 27, 30, 41, 44] (two-pair -> two-pair -> aoki, per the repo's
    FermatFourfoldHodgeNext_50_WST_augmented.lean).
    """
    for finder in (find_vp, find_zst, find_cancel1, find_glue, find_aoki):
        w = finder(m, s)
        if w is not None:
            w["member"] = list(w.get("member", s))
            return w
    if twopair_depth > 0:
        w = find_twopair(m, s, twopair_depth - 1)
        if w is not None:
            w["member"] = list(w.get("member", s))
            return w
    return None


def find_twopair(m: int, alpha: Sequence[int],
                 twopair_depth: int = 0) -> Optional[Witness]:
    """General two-pair rule (Jumagulov Thm 1.3 shape):

        alpha + {x, m-x} + {y, m-y} = Q ++ S,   Q a grade-2 quadruple,
        S a sextuple certified by any direct rule, or (twopair_depth > 0)
        by a nested two-pair of depth twopair_depth.

    The repo grammar's `.cancel2` is the special case S = ZST sextuple; the
    m = 33 exceptional witness needs S = cancel1-closed sextuple, and the
    m = 50 witness needs one more nesting level.
    """
    for x in range(1, m // 2 + 1):
        for y in range(x, m // 2 + 1):
            pool = tuple(sorted(list(alpha) + [x, m - x, y, m - y]))
            for quad in combinations(range(10), 4):
                q = tuple(sorted(pool[i] for i in quad))
                if sum(q) % m or not check_is_hodge(m, q):
                    continue
                s = [pool[i] for i in range(10) if i not in quad]
                if not check_is_hodge(m, tuple(sorted(s))):
                    continue
                sub = sub_certify_sextuple(m, s, twopair_depth)
                if sub is None:
                    continue
                return {"kind": "twopair", "x": x, "y": y,
                        "quad": list(q), "sext": list(s), "sub": sub,
                        "member": list(alpha)}
    return None


DIRECT_ORDER = ("vp", "zst", "cancel1", "glue", "aoki", "cancel2", "twopair")


def direct_cert(m: int, alpha: Sequence[int],
                try_cancel2: bool = True,
                twopair: bool = True,
                twopair_depth: int = 0) -> Optional[Witness]:
    """Every Galois-scaled member x every direct method (early exit)."""
    members = galois_orbit(m, alpha)
    for kind in DIRECT_ORDER:
        if kind == "cancel2" and not try_cancel2:
            continue
        if kind == "twopair" and not twopair:
            continue
        if kind == "aoki":
            w = find_aoki(m, alpha)
        elif kind == "twopair":
            w = None
            for mu in members:
                w = find_twopair(m, mu, twopair_depth)
                if w is not None:
                    w["member"] = list(w.get("member", mu))
                    break
        else:
            w = None
            finder = {"vp": find_vp, "zst": find_zst,
                      "cancel1": find_cancel1, "cancel2": find_cancel2,
                      "glue": find_glue}[kind]
            for mu in members:
                w = finder(m, mu)
                if w is not None:
                    w["member"] = list(w.get("member", mu))
                    break
        if w is not None:
            return w
    return None


def char_gcd(m: int, alpha: Sequence[int]) -> int:
    g = m
    for a in alpha:
        g = math.gcd(g, a)
    return g


def certify(m: int, alpha: Sequence[int], depth: int = 2,
            lifts: Sequence[int] = (2, 3),
            visited: Optional[Set[Tuple[int, Char]]] = None,
            try_cancel2: bool = True,
            twopair_max: int = 130,
            twopair_depth: int = 0) -> Optional[Witness]:
    """Full-calculus search: direct certs, descent, ascent lifts."""
    key = (m, tuple(sorted(alpha)))
    visited = visited if visited is not None else set()
    if key in visited:
        return None
    visited.add(key)

    w = direct_cert(m, alpha, try_cancel2=try_cancel2,
                    twopair=(m <= twopair_max),
                    twopair_depth=twopair_depth)
    if w is not None:
        w["degree"] = m
        return w

    g = char_gcd(m, alpha)
    if g > 1:
        sub = certify(m // g, tuple(a // g for a in alpha),
                      depth, lifts, visited, try_cancel2, twopair_max,
                      twopair_depth)
        if sub is not None:
            return {"kind": "descent", "d": g, "degree": m, "sub": sub}

    if depth > 0:
        for d in lifts:
            lam = tuple(sorted(d * a for a in alpha))
            if not check_is_hodge(d * m, lam):
                continue
            sub = certify(d * m, lam, depth - 1, lifts, visited, try_cancel2,
                          twopair_max, twopair_depth)
            if sub is not None:
                return {"kind": "ascent", "d": d, "degree": m,
                        "lifted": list(lam), "sub": sub}
    return None


# ---------------------------------------------------------------- census

def census_degree(m: int, lifts: Sequence[int], try_cancel2: bool,
                  time_budget: float, twopair_max: int = 130,
                  lift_depth: int = 2,
                  twopair_depth: int = 0) -> Dict[str, object]:
    t0 = time.time()
    indec_full = [a for a in gen_indec(m, "full") if check_is_hodge(m, a)]
    indec_a0 = [a for a in gen_indec(m, "a0") if check_is_hodge(m, a)]
    set_full = set(indec_full)
    extra_a0 = [a for a in indec_a0 if a not in set_full]

    reps = orbit_reps(m, indec_full)
    orbits: List[Dict[str, object]] = []
    for rep in reps:
        status = "UNSEARCHED"
        w = None
        if time.time() - t0 <= time_budget:
            w = certify(m, rep, depth=lift_depth, lifts=lifts,
                        try_cancel2=try_cancel2, twopair_max=twopair_max,
                        twopair_depth=twopair_depth)
            if w is not None:
                status = str(w["kind"])
            else:
                status = "OPEN"
        orbits.append({"rep": list(rep), "status": status, "witness": w,
                       "orbit_size": len(galois_orbit(m, rep))})

    kinds: Dict[str, int] = {}
    for o in orbits:
        kinds[str(o["status"])] = kinds.get(str(o["status"]), 0) + 1

    return {
        "m": m,
        "factors": factorize(m),
        "phi_m": len(units_all(m)),
        "elapsed_sec": round(time.time() - t0, 3),
        "indec_hodge_full": len(indec_full),
        "indec_hodge_a0": len(indec_a0),
        "hidden_zst_extra_a0": [list(a) for a in extra_a0],
        "orbit_count": len(orbits),
        "orbit_kinds": kinds,
        "orbits": orbits,
        "open_reps": [o["rep"] for o in orbits if o["status"] in ("OPEN", "UNSEARCHED")],
    }


def factorize(m: int) -> str:
    fs, n, d = [], m, 2
    while d * d <= n:
        e = 0
        while n % d == 0:
            n //= d
            e += 1
        if e:
            fs.append(f"{d}^{e}" if e > 1 else str(d))
        d += 1
    if n > 1:
        fs.append(str(n))
    return "·".join(fs)


# ---------------------------------------------------------------- Lean emission

def L(lst: Sequence[int]) -> str:
    return "[" + ", ".join(str(v) for v in lst) + "]"


def modinv(t: int, m: int) -> int:
    for u in range(1, m):
        if (u * t) % m == 1:
            return u
    raise AssertionError(f"no inverse of {t} mod {m}")


def emit_grammar_cert(w: Witness) -> str:
    k = w["kind"]
    if k == "cancel1":
        return f".cancel1 {w['x']} {L(w['b1'])} {L(w['b2'])}"
    if k == "cancel2":
        return f".cancel2 {w['x']} {w['y']} {L(w['b4'])} {L(w['z6'])}"
    if k == "vp":
        return "Cert.vp"
    if k == "zst":
        return "Cert.zst"
    raise ValueError(k)


def emit_isalgcert_term(m: int, w: Witness) -> str:
    """Emit a Lean term whose type is `IsAlgCert m MEMBERliteral`.

    MEMBER is w["member"]: the exact list the direct certificate applies to.
    All constructor applications use @-explicit implicit arguments so that no
    `by decide` side condition is ever elaborated against a metavariable; every
    chain bottoms out in checkCert_sound / checkPerm_sound / checkIsHodge_sound
    or @-explicit IsAlgCert constructors on numeric literals.
    """
    k = w["kind"]
    member = list(w["member"])
    if k in ("cancel1", "cancel2", "vp", "zst"):
        cert = emit_grammar_cert(w)
        return f"checkCert_sound ({cert}) {m} {L(member)} (by decide)"
    if k == "twopair":
        x, y = w["x"], w["y"]
        q = list(w["quad"])
        s = list(w["sext"])
        sub = dict(w["sub"])
        sub["member"] = list(sub.get("member", s))
        s_term = emit_isalgcert_term(m, sub)
        q_term = (f"@IsAlgCert.surface {m} {L(q)} (by decide) "
                  f"(checkIsHodge_sound (by decide : checkIsHodge {m} {L(q)} = true))")
        pool = member + [x, m - x, y, m - y]
        joined = f"({L(q)} ++ {L(s)})"
        perm_term = (f"@IsAlgCert.perm {m} {L(pool)} {joined} "
                     f"(checkPerm_sound (by decide : "
                     f"checkPerm {L(pool)} {joined} = true)) "
                     f"(@IsAlgCert.joinZero {m} {L(q)} {L(s)} ({q_term}) ({s_term}))")
        return (f"@IsAlgCert.cancelVP {m} {x} {L(member)} (by decide) (by decide) "
                f"(@IsAlgCert.cancelVP {m} {y} ({L(member)} ++ {L([x, m - x])}) "
                f"(by decide) (by decide) ({perm_term}))")
    if k == "glue":
        b = w["b"]
        beta = list(w["beta"])
        gamma = list(w["gamma"])
        beta_b = beta + [b]
        gamma_b = gamma + [m - b]
        pieces = (f"@IsAlgCert.glueNonzero {m} {b} {L(beta)} {L(gamma)} "
                  f"(by decide) (by decide) "
                  f"(@IsAlgCert.surface {m} {L(beta_b)} (by decide) "
                  f"(checkIsHodge_sound (by decide : checkIsHodge {m} {L(beta_b)} = true))) "
                  f"(@IsAlgCert.surface {m} {L(gamma_b)} (by decide) "
                  f"(checkIsHodge_sound (by decide : checkIsHodge {m} {L(gamma_b)} = true)))")
        bg = beta + gamma
        return (f"@IsAlgCert.perm {m} {L(member)} {L(bg)} "
                f"(checkPerm_sound (by decide : checkPerm {L(member)} {L(bg)} = true)) "
                f"({pieces})")
    if k == "aoki":
        d, a, t = w["d"], w["a"], w["unit"]
        delta = list(w["delta"])
        scaled = list(w["scaled_member"])
        u = modinv(t, m)
        rescaled = [(u * v) % m for v in scaled]
        if rescaled != member:
            raise AssertionError("inverse scaling mismatch")
        if d == 5:
            aoki = (f"@IsAlgCert.aokiOdd {m} 5 {a} (by decide) (by decide) "
                    f"(by decide) (by decide) (by decide) (by decide)")
        else:
            aoki = (f"@IsAlgCert.aokiEven {m} 4 {a} (by decide) (by decide) "
                    f"(by decide) (by decide) (by decide) (by decide)")
        have_scaled = (f"@IsAlgCert.perm {m} {L(scaled)} {L(delta)} "
                       f"(checkPerm_sound (by decide : "
                       f"checkPerm {L(scaled)} {L(delta)} = true)) ({aoki})")
        # member = scaled.map (fun a => (u * a) % m) definitionally
        return (f"@IsAlgCert.scale {m} {u} {L(scaled)} (by decide) (by decide) "
                f"(by decide) ({have_scaled})")
    raise ValueError(k)


def emit_orbit_proof_with_rep(m: int, w: Witness) -> str:
    """Proof term of type `IsAlgCert m REP` where REP = w['rep'] literal."""
    kind = w["kind"]
    rep = list(w["rep"])

    if kind in ("cancel1", "cancel2", "glue", "aoki", "vp", "zst", "twopair"):
        member = list(w["member"])
        term = emit_isalgcert_term(m, w)
        if member != rep:
            if sorted(member) == rep:
                # reordered permutation of the rep (vp/zst orderings)
                term = (f"@IsAlgCert.perm {m} {L(rep)} {L(member)} "
                        f"(checkPerm_sound (by decide : "
                        f"checkPerm {L(rep)} {L(member)} = true)) ({term})")
            else:
                # member = t * rep for some unit t; scale back by t^{-1}
                t = None
                for cand in units_all(m):
                    if tuple(sorted((cand * a) % m for a in rep)) == tuple(member):
                        t = cand
                        break
                if t is None:
                    raise AssertionError("member is not a unit scaling of rep")
                u = modinv(t, m)
                back = [(u * a) % m for a in member]
                if back != rep:
                    raise AssertionError("member does not scale back to rep")
                term = (f"@IsAlgCert.scale {m} {u} {L(member)} "
                        f"(by decide) (by decide) (by decide) ({term})")
        return term

    if kind == "descent":
        d = w["d"]
        sub_rep = [a // d for a in rep]
        sub_w = dict(w["sub"])
        sub_w["rep"] = sub_rep
        sub_term = emit_orbit_proof_with_rep(m // d, sub_w)
        return (f"@IsAlgCert.descent {m} {d} {L(sub_rep)} (by decide) (by decide) "
                f"({sub_term})")

    if kind == "ascent":
        d = w["d"]
        lam = [d * a for a in rep]
        if sorted(lam) != list(w["lifted"]):
            raise AssertionError("lifted member is not the doubled rep")
        sub_w = dict(w["sub"])
        sub_w["rep"] = lam
        sub_term = emit_orbit_proof_with_rep(d * m, sub_w)
        return (f"@IsAlgCert.ascent {d * m} {d} {L(rep)} (by decide) (by decide) "
                f"(checkIsHodge_sound (by decide : checkIsHodge {m} {L(rep)} = true)) "
                f"({sub_term})")

    raise ValueError(kind)

AUDIT_NUMBERS = {  # (hodge multisets, indecomposable multisets, orbits)
    3: (1, 0, 0), 4: (4, 0, 0), 5: (4, 0, 0), 6: (18, 0, 0), 7: (10, 0, 0),
    8: (30, 0, 0), 9: (28, 0, 0), 10: (79, 0, 0), 11: (35, 0, 0),
    12: (174, 4, 1), 13: (56, 0, 0), 14: (202, 2, 1), 15: (174, 0, 0),
    16: (216, 4, 2), 17: (120, 0, 0), 18: (597, 58, 11),
    20: (748, 48, 8), 22: (566, 30, 3),
}
AUDIT_TABLE_REPS = {
    12: [[1, 1, 8, 8, 9, 9]],
    14: [[1, 1, 9, 9, 11, 11]],
    16: [[1, 3, 9, 10, 11, 14], [1, 5, 8, 9, 12, 13]],
    18: [[1, 1, 9, 14, 14, 15], [1, 1, 10, 13, 14, 15], [1, 1, 12, 12, 14, 14],
         [1, 2, 11, 12, 14, 14], [1, 2, 12, 12, 13, 14], [1, 3, 10, 12, 12, 16],
         [1, 5, 7, 9, 16, 16], [1, 6, 6, 10, 15, 16], [1, 6, 7, 9, 15, 16],
         [1, 7, 9, 12, 12, 13], [2, 6, 8, 9, 14, 15]],
    20: [[1, 1, 12, 12, 17, 17], [1, 1, 12, 13, 16, 17], [1, 2, 12, 13, 16, 16],
         [1, 3, 11, 13, 14, 18], [1, 4, 10, 13, 14, 18], [1, 4, 11, 12, 14, 18],
         [1, 6, 10, 11, 16, 16], [1, 10, 11, 12, 12, 14]],
    22: [[1, 3, 11, 14, 17, 20], [1, 3, 12, 14, 16, 20], [1, 6, 8, 12, 19, 20]],
}
HARVESTER_FRONTIERS = {
    32: [[1, 9, 17, 20, 24, 25]],
    33: [[1, 4, 16, 22, 25, 31]],
    36: [[1, 4, 13, 27, 29, 34], [1, 5, 12, 27, 29, 34], [1, 5, 12, 28, 29, 33],
         [1, 5, 14, 26, 29, 33], [1, 5, 14, 27, 29, 32], [1, 5, 18, 25, 27, 32],
         [1, 7, 19, 25, 26, 30], [1, 14, 15, 19, 26, 33]],
}


def all_hodge_multisets(m: int) -> List[Char]:
    """Every sorted Hodge multiset (the audit's brute-force enumeration)."""
    from itertools import combinations_with_replacement
    out = []
    for a in combinations_with_replacement(range(1, m), 6):
        if sum(a) != 3 * m:
            continue
        if check_is_hodge(m, a):
            out.append(a)
    return out


def validate_against_audit() -> List[str]:
    problems: List[str] = []
    for m, (hodge, indec, orbits) in sorted(AUDIT_NUMBERS.items()):
        full = all_hodge_multisets(m)
        got_hodge = len(full)
        got_indec = [a for a in full if not has_vp(m, a) and not has_zst_full(m, a)]
        got_orbits = len(orbit_reps(m, got_indec))
        if (got_hodge, len(got_indec), got_orbits) != (hodge, indec, orbits):
            problems.append(f"m={m}: expected {(hodge, indec, orbits)}, "
                            f"got {(got_hodge, len(got_indec), got_orbits)}")
        if m in AUDIT_TABLE_REPS:
            mine = {tuple(r) for r in orbit_reps(m, got_indec)}
            want = {tuple(r) for r in AUDIT_TABLE_REPS[m]}
            if mine != want:
                problems.append(f"m={m}: orbit reps differ from Lean tables")
    # gen_indec mirrors genIndec6, which enumerates PRE-Hodge tuples
    # (checkIndecEntry applies the Hodge filter).  Compare against the
    # unfiltered brute sets.
    from itertools import combinations_with_replacement
    for m in sorted(AUDIT_NUMBERS):
        allsorted = [t for t in combinations_with_replacement(range(1, m), 6)
                     if sum(t) == 3 * m]
        brute_full = {t for t in allsorted
                     if not has_vp(m, t) and not has_zst_full(m, t)}
        if brute_full != set(gen_indec(m, "full")):
            problems.append(f"m={m}: gen_indec(full) != brute-force set")
        brute_a0 = {t for t in allsorted
                    if not has_vp(m, t) and not any(
                        (t[0] + t[i] + t[j]) % m == 0
                        for i, j in combinations(range(1, 6), 2))}
        if brute_a0 != set(gen_indec(m, "a0")):
            problems.append(f"m={m}: gen_indec(a0) != genIndec6 brute-force set")
    return problems



# ---------------------------------------------------------------- parallel driver

def _census_job(spec):
    m, lifts, try_cancel2, time_budget, twopair_max, lift_depth, tp_depth = spec
    t0 = time.time()
    row = census_degree(m, lifts, try_cancel2, time_budget, twopair_max,
                        lift_depth, tp_depth)
    return m, row, time.time() - t0

_job_with_timing = _census_job


def parse_degrees(spec: str, default_min: int, default_max: int) -> List[int]:
    if not spec:
        return list(range(default_min, default_max + 1))
    out: List[int] = []
    for tok in spec.split(","):
        tok = tok.strip()
        if not tok:
            continue
        if "-" in tok:
            a, b = tok.split("-")
            out.extend(range(int(a), int(b) + 1))
        else:
            out.append(int(tok))
    return sorted(set(out))


# ---------------------------------------------------------------- Lean file

def my_check_perm(a: Sequence[int], b: Sequence[int]) -> bool:
    """Mirror of checkPerm (multiset equality)."""
    return sorted(a) == sorted(b)


def my_check_cert(m: int, alpha: Sequence[int], w: Witness) -> bool:
    """Exact mirror of checkCert for the grammar certs emitted into tables."""
    k = w["kind"]
    if k == "cancel1":
        x, b1, b2 = w["x"], w["b1"], w["b2"]
        if not (0 < x < m) or len(b1) != 4 or len(b2) != 4:
            return False
        if not check_is_hodge(m, tuple(b1)) or not check_is_hodge(m, tuple(b2)):
            return False
        return my_check_perm(list(alpha) + [x, m - x], list(b1) + list(b2))
    if k == "cancel2":
        x, y, b4, z6 = w["x"], w["y"], w["b4"], w["z6"]
        if not (0 < x < m and 0 < y < m) or len(b4) != 4 or len(z6) != 6:
            return False
        if not check_is_hodge(m, tuple(b4)) or not check_is_hodge(m, tuple(sorted(z6))):
            return False
        if not any((z6[0] + z6[a] + z6[b]) % m == 0
                   for a, b in combinations(range(1, 6), 2)):
            return False
        return my_check_perm(list(alpha) + [x, m - x, y, m - y],
                             list(b4) + list(z6))
    if k == "vp":
        if not check_is_hodge(m, tuple(alpha)):
            return False
        # extractVP succeeds iff some element has its complement later
        for i in range(len(alpha)):
            if 0 < alpha[i] < m and (m - alpha[i]) in alpha[i + 1:]:
                return True
        return False
    if k == "zst":
        if not check_is_hodge(m, tuple(alpha)):
            return False
        return any((alpha[0] + alpha[a] + alpha[b]) % m == 0
                   for a, b in combinations(range(1, 6), 2))
    raise ValueError(k)


def simulate_check_all_indec6(m: int,
                              table: Dict[Char, Witness]) -> Tuple[bool, List[Char]]:
    """Exact mirror of `checkAllIndec6 m tbl = true` for a table of grammar certs.

    Returns (verdict, uncovered chars) using the genIndec6-semantics set
    (vanishing pairs dead, zero-sum triples only through the first entry).
    """
    uncovered: List[Char] = []
    for alpha in gen_indec(m, "a0"):
        if not check_is_hodge(m, alpha):
            continue
        covered = False
        decided = False
        # findOrbitCertAux stops at the FIRST unit whose scaled key hits the
        # table; that hit's cert alone decides the entry.
        for t in units_all(m):
            scaled = [(t * a) % m for a in alpha]
            key = tuple(sorted(scaled))
            w = table.get(key)
            if w is not None:
                covered = my_check_cert(m, scaled, w)
                decided = True
                break
        if not decided or not covered:
            uncovered.append(alpha)
    return (not uncovered), uncovered


LEAN_HEADER = """\
/-
  FermatFourfoldHodgeNext.lean  [GENERATED by scripts/fermat_cert_atlas.py]

  New-degree certificate tables for the Fermat fourfold Hodge (2,2) character
  calculus, extending the shipped tables (m = 12, 14, 16, 18, 20, 22).

  Every entry below was found by an exact Python mirror of `checkIsHodge` /
  `checkCert` and is re-checked by the `by decide` lemmas emitted alongside it,
  so the kernel re-verifies every certificate from the Lean definitions alone.

  Two theorem families per degree m:
    * `cert_mM_grammar_orbits`  -- orbits closed by the shipped `Cert` grammar
      (.cancel1 / .cancel2), proved via `checkCert_sound`;
    * `cert_mM_ext_K`           -- orbits closed by the extended constructors
      (glueNonzero / aokiOdd / aokiEven / ascent / descent), proved by explicit
      term-mode constructor chains whose side conditions are `by decide` facts.

  This file is a FRAGMENT: paste its contents into FermatFourfoldHodge.lean
  just before the final `end FermatFourfoldHodge` (or use the merged file).
  No new axioms, no `sorry`, no `native_decide`.
-/

section NextCertificates

"""


SHIPPED_COVERED = set(range(3, 23))  # degrees already certified by the repo file


def emit_lean_fragment(degrees: Dict[int, Dict]) -> str:
    out: List[str] = [LEAN_HEADER]
    for m in sorted(degrees):
        row = degrees[m]
        if m in SHIPPED_COVERED:
            continue  # already certified by FermatFourfoldHodge.lean itself
        if not row["orbits"]:
            # Zero primitive indecomposable orbits: every Hodge character is
            # decomposable.  Emit the vacuous-table exhaustive theorem after
            # mirror-verifying `checkAllIndec6 m [] = true`.
            if row["hidden_zst_extra_a0"]:
                out.append(f"/- m = {m}: no indecomposable orbits, but "
                           f"genIndec6-semantics extras exist "
                           f"({row['hidden_zst_extra_a0']}); no clean "
                           f"vacuous table. -/")
                continue
            ok, uncovered = simulate_check_all_indec6(m, {})
            if not ok:
                out.append(f"/- m = {m}: MIRROR MISMATCH for the vacuous "
                           f"table; nothing emitted. -/")
                continue
            out.append(f"/-! ### Degree m = {m} ({row['factors']}): zero "
                       f"primitive indecomposable orbits. -/")
            out.append(f"set_option maxRecDepth 100000 in")
            out.append(f"set_option maxHeartbeats 4000000 in")
            out.append(f"private lemma ok_m{m}_all : "
                       f"checkAllIndec6 {m} [] = true := by decide")
            out.append("")
            out.append(f"/-- EXHAUSTIVE at m = {m}: every Hodge (2,2) "
                       f"character on X_{m}^4 is decomposable, so every one "
                       f"admits a certificate. -/")
            out.append(f"theorem fermat_fourfold_hodge_m{m} "
                       f"(α : List Nat) (hlen : α.length = 6)")
            out.append(f"    (hh : IsHodge {m} α) : IsAlgCert {m} α :=")
            out.append(f"  isAlgCert_of_checkAllIndec6 (by decide) "
                       f"ok_m{m}_all α hlen hh")
            out.append("")
            continue
        grammar = [o for o in row["orbits"]
                   if o["status"] in ("cancel1", "cancel2", "vp", "zst")]
        ext = [o for o in row["orbits"]
               if o["status"] in ("glue", "aoki", "ascent", "descent", "twopair")]
        openo = [o for o in row["orbits"] if o["status"] in ("OPEN", "UNSEARCHED")]
        out.append(f"/-! ### Degree m = {m} ({row['factors']}) — "
                   f"{row['orbit_count']} primitive indecomposable orbits, "
                   f"{len(grammar)} grammar-closed, {len(ext)} extended, "
                   f"{len(openo)} open. -/")
        if row["hidden_zst_extra_a0"]:
            out.append(f"/- NOTE: genIndec6-semantics extras (hidden ZSTs) "
                       f"at m = {m}: {row['hidden_zst_extra_a0']} -/")
        if grammar:
            tbl_name = f"table{m}Orbits"
            table: Dict[Char, Witness] = {}
            out.append(f"private def {tbl_name} : List (List Nat × Cert) := [")
            for o in grammar:
                w = dict(o["witness"])
                key = tuple(sorted(w["member"]))
                assert key not in table, f"duplicate key at m={m}"
                table[key] = w
                # key = the certified orbit member (checkAllIndec6-style lookup
                # tries every unit scaling, so any orbit member works as key)
                out.append(f"  ({L(w['member'])}, {emit_grammar_cert(w)}),")
            out.append("]")
            out.append("")
            out.append(f"private lemma ok_m{m}_orbits :")
            out.append(f"    allTrue (fun p => checkIsHodge {m} p.1 && "
                       f"checkCert {m} p.1 p.2) {tbl_name} = true := by decide")
            out.append("")
            out.append(f"/-- All {len(grammar)} grammar-certifiable primitive "
                       f"indec orbits at m = {m} are Hodge and IsAlgCert. -/")
            out.append(f"theorem cert_m{m}_grammar_orbits :")
            out.append(f"    ∀ p ∈ {tbl_name}, IsHodge {m} p.1 ∧ IsAlgCert {m} p.1 := by")
            out.append(f"  intro p hp")
            out.append(f"  have h := (allTrue_iff {tbl_name}).mp ok_m{m}_orbits p hp")
            out.append(f"  simp only [Bool.and_eq_true] at h")
            out.append(f"  exact ⟨checkIsHodge_sound h.1, "
                       f"checkCert_sound p.2 {m} p.1 h.2⟩")
            out.append("")
            if not ext and not openo and not row["hidden_zst_extra_a0"]:
                ok, uncovered = simulate_check_all_indec6(m, table)
                if ok:
                    out.append(f"/-- EXHAUSTIVE at m = {m}: every Hodge (2,2) "
                               f"character on X_{m}^4 admits a certificate, "
                               f"mirroring `checkAllIndec6 {m} {tbl_name} = true`. "
                               f"Kernel cost grows with m; if `by decide` exceeds "
                               f"heartbeats, raise the set_options or split by "
                               f"first entry (see PROOF_APPROACHES). Pre-verified "
                               f"by the exact Python mirror "
                               f"(`simulate_check_all_indec6`). -/")
                    out.append(f"set_option maxRecDepth 100000 in")
                    out.append(f"set_option maxHeartbeats 4000000 in")
                    out.append(f"private lemma ok_m{m}_all : "
                               f"checkAllIndec6 {m} {tbl_name} = true := by decide")
                    out.append("")
                    out.append(f"theorem fermat_fourfold_hodge_m{m} "
                               f"(α : List Nat) (hlen : α.length = 6)")
                    out.append(f"    (hh : IsHodge {m} α) : IsAlgCert {m} α :=")
                    out.append(f"  isAlgCert_of_checkAllIndec6 (by decide) "
                                f"ok_m{m}_all α hlen hh")
                    out.append("")
                else:
                    out.append(f"/- MIRROR MISMATCH at m = {m}: the coverage "
                               f"simulation found {len(uncovered)} uncovered "
                               f"chars; NOT emitting ok_m{m}_all. -/")
                    for u in uncovered[:5]:
                        out.append(f"--   uncovered: {list(u)}")
                    out.append("")
        for i, o in enumerate(ext):
            w = dict(o["witness"])
            w["rep"] = o["rep"]
            proof = emit_orbit_proof_with_rep(m, w)
            rep = L(o["rep"])
            out.append(f"/-- m = {m}, extended orbit {i + 1}/{len(ext)} "
                       f"({o['status']}). -/")
            out.append(f"theorem cert_m{m}_ext_{i + 1} :")
            out.append(f"    IsHodge {m} {rep} ∧ IsAlgCert {m} {rep} :=")
            out.append(f"  ⟨checkIsHodge_sound (by decide), {proof}⟩")
            out.append("")
        if openo:
            out.append(f"/-! STILL OPEN at m = {m} under the full calculus "
                       f"(direct + descent + lifts {{2,3}}): -/")
            for o in openo:
                out.append(f"--   {o['rep']}")
            out.append("")
        out.append("")
    out.append("end NextCertificates")
    out.append("")
    return "\n".join(out)


# ---------------------------------------------------------------- main

def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--min-deg", type=int, default=3)
    ap.add_argument("--max-deg", type=int, default=36)
    ap.add_argument("--degrees", type=str, default="",
                    help="comma list and A-B ranges, e.g. '3-49,51-53,50'; "
                         "overrides min/max deg")
    ap.add_argument("--lifts", type=str, default="2,3",
                    help="ascent lift factors, e.g. '2,3,5,7'")
    ap.add_argument("--lift-depth", type=int, default=2,
                    help="max number of nested ascent lifts (>=1)")
    ap.add_argument("--no-cancel2", action="store_true")
    ap.add_argument("--time-budget", type=float, default=120.0,
                    help="seconds per degree before remaining orbits are "
                         "marked UNSEARCHED")
    ap.add_argument("--twopair-depth", type=int, default=0,
                    help="nesting levels for the recursive two-pair rule "
                         "(1 closes the m=50 witness shape)")
    ap.add_argument("--twopair-max-deg", type=int, default=130,
                    help="two-pair search allowed only at levels <= this "
                         "(cost control; the m=33 lift lives at 66)")
    ap.add_argument("--workers", type=int, default=1,
                    help="parallel processes over degrees")
    ap.add_argument("--validate-only", action="store_true")
    ap.add_argument("--json-out", type=Path)
    ap.add_argument("--emit-lean", type=Path)
    args = ap.parse_args()

    lifts = tuple(int(x) for x in args.lifts.split(","))

    print("Validating engine against the shipped audit (m in 3..22)...", flush=True)
    problems = validate_against_audit()
    if problems:
        for p in problems:
            print("  MISMATCH:", p)
        print("Refusing to run with a mismatching engine.", file=sys.stderr)
        return 2
    print("  exact match: multisets, indecomposables, orbits, table reps, "
          "genIndec6 semantics.", flush=True)
    if args.validate_only:
        return 0

    degree_list = parse_degrees(args.degrees, args.min_deg, args.max_deg)
    jobs = [(m, lifts, not args.no_cancel2, args.time_budget,
             args.twopair_max_deg, args.lift_depth, args.twopair_depth)
            for m in degree_list]

    def show(m: int, row: Dict, elapsed: float) -> None:
        print(f"m={m:>3} ({row['factors']:<9} phi={row['phi_m']:>2}) "
              f"orbits={row['orbit_count']:>4} kinds={row['orbit_kinds']} "
              f"[{elapsed:.1f}s]", flush=True)
        for rep in row["open_reps"]:
            print(f"      OPEN: {rep}", flush=True)
        if row["hidden_zst_extra_a0"]:
            print(f"      hidden-ZST extras: {row['hidden_zst_extra_a0']}",
                  flush=True)

    degrees: Dict[int, Dict] = {}
    if args.workers > 1:
        import multiprocessing as mp
        with mp.Pool(args.workers) as pool:
            for m, row, el in pool.imap(_job_with_timing, jobs):
                degrees[m] = row
                show(m, row, el)
    else:
        for (m, *_) in jobs:
            t0 = time.time()
            row = census_degree(m, lifts, not args.no_cancel2,
                                args.time_budget, args.twopair_max_deg,
                                args.lift_depth, args.twopair_depth)
            degrees[m] = row
            show(m, row, time.time() - t0)

    report = {
        "scope": ("exact proof-carrying census mirroring FermatFourfoldHodge.lean; "
                  "witnesses are combinatorial certificates, not geometric cycles"),
        "lifts": list(lifts),
        "degrees": [degrees[m] for m in sorted(degrees)],
        "open_frontier": {m: degrees[m]["open_reps"] for m in sorted(degrees)
                          if degrees[m]["open_reps"]},
    }
    if args.json_out:
        args.json_out.write_text(json.dumps(report, indent=1) + "\n")
        print(f"JSON atlas -> {args.json_out}")

    if args.emit_lean:
        frag = emit_lean_fragment(degrees)
        args.emit_lean.write_text(frag)
        print(f"Lean fragment -> {args.emit_lean}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
