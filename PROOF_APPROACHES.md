# Approaching a proof from the finite Fermat fourfold census

Written against: `FermatFourfoldHodge.lean` (Shioda–Aoki character calculus, exhaustive
`by decide` certificates for m ∈ 3..18, orbit tables at m = 20, 22), the audit bundle, and
the harvester census (m ≤ 36). Engine: `scripts/fermat_cert_atlas.py` — an exact mirror of
the Lean checkers, validated to reproduce the audit's brute-force numbers, the Lean table
representatives, and `genIndec6`'s exact enumeration semantics before every run.

---

## 0. What the finite search is actually up against

The census question at each degree m is finite and (now) cheap:

> Enumerate sorted 6-tuples in {1,…,m−1}⁶ with Σ = 3m and no vanishing pair / zero-sum
> triple; keep the Shioda-Hodge ones; group into (ℤ/m)×-orbits; certify each orbit.

Everything else in the Hodge-conjecture lane is one of three things:

1. **Certificate power** — which orbits the calculus can close (search breadth);
2. **Kernel checkability** — which certificates the Lean `Cert` grammar can carry;
3. **The geometric bridge** — turning `IsAlgCert` into actual algebraic cycles
   (Chow-to-Betti). This is orthogonal to the finite search and remains open per your
   own audit README; nothing below discharges it.

The engine delivered with this memo separates (1) and (2): it searches the *full*
`IsAlgCert` calculus (all constructors, not just `cancel1`), and emits certificates in the
shipped grammar where possible, explicit `@`-constructor term chains otherwise.

## 1. New finite results (checked by the delivered census, m = 3..53)

- **Every degree checked through m = 53 closes except one orbit.** The census
  (full calculus: vp/zst/cancel1/cancel2/glue/aoki/twopair + descent + lifts {2,3})
  leaves exactly **one OPEN orbit in the whole range: m = 50, rep [1, 7, 27, 30, 41, 44]**
  (it exhausted two-pair at 50 and at level 100 after the 2-lift; see RUNBOOK for the
  suggested deeper attack — wider lifts, deeper nesting, higher two-pair budget).
- **m = 32 and m = 36 close completely** under the shipped grammar (12 `cancel1` + 1
  `cancel2` orbits at 32; 73 + 8 at 36). The harvester's `frontier_exceptional` orbits
  there were artifacts of its restricted "quasi" rule (it only tries one-pair
  decompositions where each quadruple takes exactly one added element; the full `cancel1`
  allows any 4+4 split of α ⊎ {x, m−x}).
- **m = 33's exceptional witness (1,4,16,22,25,31) closes** — but *not* by any direct
  certificate. It needs the **level-lift to 66 + two-pair decomposition + self-pair
  `cancel1`**, exactly the construction Jumagulov (2026) publishes:
  `2w ⊎ {1,65} ⊎ {25,41} = Q ⊎ S`, `Q = (1,25,44,62)`,
  `S ⊎ {33,33} = (2,32,33,65) ⊎ (8,33,41,50)`. The engine re-derives this witness
  independently in under a second, and the emitted Lean proof chain is:
  `IsAlgCert.ascent` ∘ `cancelVP` ∘ `cancelVP` ∘ `perm` ∘ `joinZero` ∘ `surface` ∘
  `checkCert_sound(.cancel1 33 …)`. Note the **self-complement pair {33,33}** (x = m/2):
  your grammar already allows it (`0 < x ∧ x < m`), but the search has to try it.
- **Every prime degree checked (29, 31, 37, 41, 43, 47, 53) has zero indecomposable
  orbits at all**, and so does **49 = 7²** — every Hodge character on X_49⁴ is
  decomposable. Together with 3, 5, 7, 11, 13, 17, 19, 23 this is now census evidence
  across the whole prime range up to 53 (see §3, target T1). The contrast with
  25 = 5² (one Aoki orbit) makes prime squares the sharpest next test: run
  `--degrees 121,169,289` (see RUNBOOK).
- **Odd degrees through 53 close entirely** (25, 35, 45 by Aoki/two-pair; 33 by the
  lift; all others by `cancel1`/ZST), consistent with Jumagulov's odd m ≤ 199 result
  being reproducible by this calculus.
- **Even degrees through 52 close entirely** — 48 = 2⁴·3 needed three two-pair
  certificates; 50 = 2·5² is the first even degree with a resistant orbit; 51, 52
  close by `cancel1`/`cancel2` alone. The even-degree lane (the open literature lane)
  is closed this far and every witness is in the JSON.

## 2. Certificate-power upgrades (Lean-side)

The `IsAlgCert` inductive relation already contains the constructors that matter
(`glueNonzero`, `aokiOdd/aokiEven`, `ascent`, `descent`, `cancelVP`, `joinZero`).
The shipped `Cert` grammar exposes only `vp / zst / cancel1 / cancel2 / galois / desc`.
Four upgrades, in order of value:

1. **Recursive two-pair (`cancel2′`).** Replace `cancel2`'s `hasZST6Bool` requirement on
   the sextuple by *any sub-certificate* (ZST, Aoki, `cancel1`, `glue`, VP). This single
   change closes the m = 33 lift and is Jumagulov's Theorem 1.3 shape:
   `α ⊎ p₁ ⊎ p₂ = Q ⊎ S`, Q grade-2 quadruple, S certified. Proof obligations are the
   existing `joinZero`/`cancelVP`/`perm` lemmas — the soundness case is structurally the
   `.cancel2` case of `checkCert_sound` with `IsAlgCert.zst` replaced by the sub-proof.
   The generated file `FermatFourfoldHodgeNext.lean` already emits these as explicit
   term chains, so the grammar change is a convenience, not a prerequisite.
2. **Aoki sextuples in the grammar** (`.aoki d a`): trivial checker, soundness is
   `isHodge_aokiStdOdd/Even` + `IsAlgCert.aokiOdd/aokiEven`.
3. **`ascent` in the grammar** (`.ascent d cert`): checker verifies
   `d ∣ m`, `checkIsHodge (m/d) α`, and recurses at `d·m` on `α.map (d·)`. Soundness is
   the `ascent` constructor. This is what makes level-lifts kernel-checkable end-to-end
   (m = 33 depends on it).
4. **Sliced coverage for `by decide` exhaustion.** `checkAllIndec6 m tbl` in one kernel
   `decide` needed 2 M heartbeats at m = 18 and will not scale to m ≥ 24. Slice the
   generator by first entry: `genIndec6 m = (rangeIcc 1 (m/2)).flatMap (genIndec6From m)`
   with `genIndec6From m a0` the existing body — then one `decide` per a0-slice, each
   tiny, summed by `allTrue`. This is the cheapest route to kernel-verified *exhaustive*
   theorems at m = 24…36+ (mirroring `fermat_fourfold_hodge_all_m_3_to_18`). The
   generated file marks these `ok_m{N}_all` lemmas as pre-verified by the exact Python
   mirror `simulate_check_all_indec6`; the mirror exists precisely so a failed `decide`
   means a toolchain problem, not a data problem.

## 3. Uniform targets the census data points at

These are the "what else" that turns finite search into a proof program. Each has a
computable finitization and a plausible proof route.

- **T1 (prime degree).** *For m prime, every Hodge (2,2)-character of X_m⁴ is
  decomposable.* Census: 0 indecomposable orbits at every prime m checked. Proof route:
  for p prime the unit group acts freely and the character condition is maximally
  restrictive; a Lam–Leung-style length argument (vanishing sums of p-th roots have
  lengths in p·ℤ≥0 — a 6-term sum is not minimal for p ≥ 7, so it splits; p = 3, 5 by
  hand) may give it in one page. This would also explain why the hard degrees are all
  even or 3·q / 5·q.
- **T2 (odd degree).** *For odd m, every orbit closes under direct certs + two-pair +
  level-lift {2}.* The census verifies this through its full range and matches
  Jumagulov's odd ≤ 199 (his three closure criteria are exactly: ZST, two-pair-with-Aoki,
  level-lift — all subsumed by the calculus here). If T1 and the level structure of §4
  hold, the remaining content of T2 is bounding *how far* lifts must go for odd m —
  the census says one level (×2) suffices in every case seen.
- **T3 (2-adic collapse / the even-degree reduction).** Indecomposable orbits at even m
  which are imprimitive descend; primitive ones do not. The census organizes the
  survivors by the odd part u of m = 2ᵏ·u. The question that makes "finite" a proof:
  **is the primitive indecomposable set at m a function of u alone** (independent of k,
  beyond k = 0, 1)? If yes, the whole conjecture-at-character-level reduces to odd
  degrees (T2) plus a doubling lemma, and the even-degree census in this bundle is the
  evidence base. If no, the k-dependence data is exactly what to study next.
- **T4 (root-of-unity classification).** The Hodge condition on α is literally a
  Galois-stable vanishing sum of six m-th roots of unity: Σ ζ^{t·a_i} = 0 for every
  unit t. Minimal vanishing sums of small weight are classified (Lam–Leung lengths;
  Conway–Jones for ≤ 4 terms; Poonen–Rubinstein's six-term classification). The right
  uniform theorem shape: *every Galois-stable 6-term vanishing sum with no vanishing
  pair or triple is a union of Aoki-type families* — that would collapse the census to
  structure. The "hidden-ZST divergence" the engine tracks (genIndec6 semantics vs
  full 20-triple semantics: 0 characters diverge through m = 60) says the obstruction
  set is small and rigid.
- **T5 (family mining).** Convert residual tables into parametric families like the
  shipped `aoki5_fourfold_family`: each closed orbit in the atlas comes with a witness
  (x, b₁, b₂) or (b, β, γ) that is piecewise-linear in m along arithmetic progressions.
  Min the witness data for templates that hold for all m ≡ r (mod L); each such template
  becomes an unconditional Lean family theorem. The m = 33 two-pair witness already
  looks templatable (pairs {1, m−1}, {25, 41} scale to 2·33 = 66).

## 4. What the finite search can never do alone

The audit already says this, and it should stay front and center: closing every orbit at
every degree with `IsAlgCert` certificates is still only a *conditional* Hodge result.
The conditional bridge (`FermatCohomologyBridge` / `HodgeSchemeBridge` in your audit
bundle) needs, once and for all: genuine rational Hodge subspace identification, a
genuine Chow/cycle-group with a cycle-class map to Betti cohomology, and the
realization of each certificate rule as an actual geometric operation (Lefschetz (1,1)
on surfaces, products of curves, the X_{2m} → X_m pullback for ascent). None of that is
touched by pushing m higher; all of it is orthogonal to the census lane.

## 5. Literature anchors

- da Silva Jr., *Notes on the Hodge conjecture for Fermat varieties* (2021) — the
  Shioda-machine setup, quasi-decomposability, the degree-33 witness.
- Jumagulov (2026), arXiv:2608.18134 — computer-assisted HC for **odd** m ≤ 199; the
  three closure criteria (ZST / two-pair-with-Aoki / level-lift); the m=33 Jacobi-sum
  obstruction analysis (no cycle over ℚ(ζ₃₃) projects onto the exceptional block) —
  a template for *negative* results at fixed degree; even degrees explicitly deferred
  to a companion census.
- The even-degree lane (m = 32, 34, 36, … here) is therefore live territory: the atlas
  in this bundle closes every even degree it reaches, and records the witness shapes
  that did it.
- Lam & Leung (2000), Conway & Jones (1976), Poonen & Rubinstein (1998) — the
  classification machinery for T4.

## 6. Concrete next actions

1. Compile `FermatFourfoldHodgeNext.lean` (fragment or merged) in the qualified toolchain;
   every `by decide` there is backed by the Python mirror and should kernel-check.
2. Land the grammar extensions of §2 (two-pair first), rerun the harvester lane against
   the extended checker, and re-audit m = 32/33/36 the same way the shipped audit did
   for 20/22.
3. **Run the deep census on your box** (RUNBOOK §Quick start): `--degrees 50,54-100
   --workers 8 --twopair-max-deg 400`. The m = 50 orbit `[1,7,27,30,41,44]` is the
   immediate target — wider lifts/deeper nesting if it's closable, a new construction
   (the next "degree-33 moment") if it isn't. Extract the T3 tables: primitive
   indecomposable orbits by (m mod 2ᵏ, odd part).
4. Prime squares are one-command probes of the Aoki boundary: `--degrees 121,169,289`.
5. Attack T1 on paper (prime degree, one Lam–Leung page); attack T4 by matching the
   census residuals against the Poonen–Rubinstein six-term classification.
6. Keep the honesty ledger: every new degree adds `#print axioms` receipts; Python
   replay is never counted as kernel verification (per your README discipline).
