# NEXT STEPS — after the Fermat certs landed

Written against `rationalhodge-main(34)`: `FermatFourfoldHodgeNext_50.lean`,
`FermatFourfoldHodgeNext_50_WST_augmented.lean`, `FermatHodgeBridgeCore_33.lean`
overlay (`degree33_exceptional_witness_is_certificate` …),
`HodgeFrontierScan_3_35.*`, `DEGREE33_RESEARCH_NOTE.md`.

## 0. What I just verified about the landed work

- **The WST-augmented m = 50 certificate is arithmetically correct.** The nested
  chain `[1,7,27,30,41,44] ⊎ {4,46} ⊎ {24,26} = [1,26,27,46] ⊎ S₁`,
  `S₁ ⊎ {14,36} ⊎ {16,34} = [7,16,36,41] ⊎ S₂`, `S₂ = δ_{50,5}(4)` — every
  multiset identity, every grade condition, and the Aoki identification check
  out against the mirror.
- **The engine now finds that witness on its own.** `fermat_cert_atlas.py` has
  a new `--twopair-depth K` flag (recursive two-pair nesting); at depth 1 it
  re-derives the exact same witness (x=4, y=24 → x=14, y=16 → aoki a=4) in 48 s.
  Future censuses will find m = 50-shaped obstructions automatically.
- **Their 3–35 scan left exactly two residual orbits: m = 33 and m = 32.**
  m = 33 is landed. m = 32 `[1,9,17,20,24,25]` is a *shipped-grammar*
  `.cancel2` certificate — it never needed the extended calculus.
- Fixed a real emission bug in the delivered `FermatFourfoldHodgeNext.lean`:
  the exhaustive-coverage doc comment had a stray `-/` (Lean syntax error) on
  every grammar-closed degree. Regenerated clean (0 suspect lines, all 95
  theorems). **The previously delivered 24–53 file does not compile — replace
  it with the regenerated one.**

## 1. Paste the m = 32 certificate (minutes, zero risk)

[FermatFourfoldHodgeNext_32.lean](FermatFourfoldHodgeNext_32.lean) closes the
last residual their scan reports anywhere in 3–35, using only the shipped
grammar: 13 table entries (12 `.cancel1` + 1 `.cancel2` — the residual orbit
`[1,9,17,20,24,25]` gets `.cancel2 2 14 [2,18,20,24] [1,9,14,17,25,30]`),
the `ok_m32_orbits` decide lemma, and — because m = 32 closes completely —
the **exhaustive** lemma `checkAllIndec6 32 table32Orbits = true` and the
`fermat_fourfold_hodge_m32` theorem, mirroring the repo's m ≤ 18 result at
degree 32. This is the first *even* degree with a kernel-checkable exhaustive
certificate of this shape, pre-verified by the exact Python mirror.

## 2. Kernel-verify the landed files (the repo's own discipline)

Everything above is Python-mirror-verified but **not kernel-verified**. Per
the lab's honesty rule, the next compile lane receipts should cover:

- `FermatFourfoldHodgeNext_50.lean` + `..._WST_augmented.lean` (m = 50, 17/17)
- `FermatHodgeBridgeCore_33.lean` overlay theorems (m = 33 + quasi-residual)
- `FermatFourfoldHodgeNext_32.lean` (m = 32, exhaustive)
- the regenerated `FermatFourfoldHodgeNext.lean` (m = 24–53)

Each with `#print axioms` receipts; `ok_m{N}_all` decides may need raised
heartbeats (set_options are pre-inserted; if a decide still times out, split
`genIndec6` by first entry and decide per slice).

## 3. Land the grammar extension (makes the m = 50 proof one line)

`CertGrammarExtension.draft.lean` is already in the repo. The nested two-pair
witness at m = 50 — currently a ~1 KB term chain — becomes

```lean
.twopair 4 24 [1, 26, 27, 46] [4, 7, 24, 30, 41, 44]
  (.twopair 14 16 [7, 16, 36, 41] [4, 14, 24, 30, 34, 44]
     (.aoki 5 4))
```

and m = 33 becomes `.ascent 2 (.twopair 1 25 [1,25,44,62] [2,8,32,41,50,65] (.cancel1 33 …))`.
The draft's four `checkCert`/`checkCert_sound` cases are written to be pasted
into the existing match/induction; no new geometry, no new axioms. Landing this
turns every extended-theorem term chain in the generated files into a table
entry, and makes future censuses kernel-checkable end-to-end.

## 4. The searches to run on the box (in priority order)

```bash
# even degrees 54-100 — the open literature lane
python3 fermat_cert_atlas.py --degrees 54-100 --workers 8 \
    --twopair-depth 1 --twopair-max-deg 400 --time-budget 3600 \
    --json-out atlas_54_100.json --emit-lean Next_54_100.lean

# independent verification of Jumagulov's odd m <= 199 claim
# (DEGREE33_RESEARCH_NOTE.md explicitly declines to validate his census; this can)
python3 fermat_cert_atlas.py --degrees 55-199 --workers 8 \
    --twopair-depth 1 --twopair-max-deg 600 --time-budget 1800 \
    --json-out atlas_odd_55_199.json

# prime squares — the Aoki boundary (25 = 5² has one orbit, 49 = 7² has zero)
python3 fermat_cert_atlas.py --degrees 121,169,289 --twopair-max-deg 600
```

Anything OPEN that survives `--lifts 2,3,5 --lift-depth 3 --twopair-depth 2`
is the next "degree-33 moment" — a genuinely new construction worth writing
down. Everything else becomes a table entry.

## 5. Paper-level targets this sets up (from PROOF_APPROACHES.md)

- **T1 (prime degree).** Both engines now agree: zero indecomposable orbits at
  every prime ≤ 53. A Lam–Leung-style one-pager would make this a theorem and
  explain why the hard degrees are all composite.
- **T5 (family mining) — two templates are now proven-in-calculus:**
  the m = 33 level-lift (ascent ∘ two-pair ∘ cancel1) and the m = 50 nested
  two-pair (twopair ∘ twopair ∘ aoki). Both witness families look templatable
  along arithmetic progressions of m; each template that survives all
  m ≡ r (mod L) becomes an unconditional Lean family theorem like the shipped
  `aoki5_fourfold_family`.
- **T3 (2-adic collapse).** With the atlas JSON, diff primitive indecomposable
  sets across m = u, 2u, 4u, 8u for odd u; if the set stabilizes at k = 1,
  the even-degree problem reduces to odd degrees + a doubling lemma.
- **T4 (root-of-unity classification).** Match census residuals against the
  Poonen–Rubinstein six-term classification — the zero "hidden-ZST divergence"
  through m = 53 says the obstruction set is small and rigid.

## 6. The standing caveat (unchanged)

Certificate-calculus closure is still conditional: the geometric bridge
(genuine rational Hodge subspace, genuine Chow-to-Betti cycle-class map,
realization of each certificate rule as a geometric operation) is what turns
`IsAlgCert` into actual algebraic cycles. Nothing in the census lane
discharges it; the audit README's framing still applies.

## 7. Files in this delivery

| File | What |
|---|---|
| `fermat_cert_atlas.py` | engine, now with `--twopair-depth` (validated: re-finds the repo's m = 50 witness exactly) |
| `FermatFourfoldHodgeNext_32.lean` | paste-ready m = 32 closure incl. the exhaustive lemma |
| `FermatFourfoldHodgeNext.lean` | regenerated m = 24–53 fragment (comment bug fixed — **replaces the earlier delivery**) |
| `fermat_cert_atlas_3_53.json` | regenerated census data |
| `RUNBOOK.md` | updated for the new flag |
| `NEXT_STEPS.md` | this memo |
