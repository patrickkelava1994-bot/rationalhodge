# Source snapshot / provenance

Inspected public repository `patrickkelava1994-bot/rationalhodge`, default branch `main`, on 2026-12-28.

The package overlays the following source declarations:

- `FermatFourfoldHodge.lean` — Git blob SHA `5f750ac06482e03e5363a1c6ac29f74afa48b5bb`.
- `FermatHodgeBridgeCore.lean` — Git blob SHA `909492d06dbc837f82076d1f161afca02d60eb4e`.
- `HodgeRepresentationAudit.lean` and `fermat_hodge_bruteforce.py` were added in commit `e95df0a2073fd82bd021951d8ee5ca55dd9a1849`.

Relevant source-level facts verified from the repository:

1. `aokiStdOdd` and `aokiStdEven` define Aoki's standard elements.
2. `isHodge_aokiStdOdd` and `isHodge_aokiStdEven` establish their Hodge condition under the stated divisibility and non-divisibility hypotheses.
3. `IsAlgCert.aokiOdd` and `.aokiEven` provide certificate constructors; `aoki4_fourfold_family` and `aoki5_fourfold_family` package the `d=4` and `d=5` fourfold families.
4. `IsAlgCert` also supports permutation, Galois scaling, vanishing-pair cancellation, joins, gluing, descent and ascent.
5. `fermat_fourfold_hodge_all_m_3_to_18` covers every length-six Hodge character in the stated degree interval. The degree-20 and degree-22 theorems certify the listed primitive orbit tables.
6. `aoki_xi35_isHodge_and_hasZST` proves that `[1,2,16,17,21,22,30,31]` is an eight-entry degree-35 Hodge character with a zero-sum triple. It does not identify this object as a fourfold character.
7. `FermatHodgeBridgeCore.lean` defines `FermatCohomologyBridge` as an abstract interface. Its fields include `HodgeSpace`, `AlgCycles`, eigenspaces and transfer rules. The file explicitly documents that it does not itself construct genuine Chow groups, Betti cohomology, or a cycle-class map.

The added Lean overlay is designed as a declaration-level check on those facts. The Python scanner is an independent combinatorial search. Neither is a substitute for proving the geometric bridge.
