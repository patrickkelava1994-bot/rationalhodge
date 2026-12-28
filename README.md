# Fermat certificate Atlas — degree 50

Prepared for sharing with the rationalhodge collaborator on 2026-12-28.

## Original Atlas output (direct run)

The files under `direct/` are the unedited Lean and JSON output of the public `fermat_cert_atlas.py` generator from Patrick Kelava's rationalhodge repository:

- https://github.com/patrickkelava1994-bot/rationalhodge/blob/main/fermat_cert_atlas.py
- Exact Git blob: `8226eea018ab4a340a49b40587d480a8c22f795b`.

The requested full depth-3 run was started separately, passed the built-in audit, but had not emitted output at packaging time. To obtain a usable result without waiting for it, the original script was run with depth 0 instead of 3:

```sh
python3 fermat_cert_atlas.py --degrees 50 --lifts 2,3,5 --lift-depth 0 --twopair-max-deg 400 --time-budget 7200 --json-out atlas_50_deep.json --emit-lean FermatFourfoldHodgeNext_50.lean
```

The original requested filenames are retained inside `direct/`, but these are **direct-search outputs**, not the completed depth-3 run or files copied from the collaborator's workstation. The built-in audit passed. There are 17 indecomposable Galois-orbit representatives: 13 cancel1, 2 Aoki, 1 two-pair, and 1 open.

## WST supplement (separate contribution)

The files under `supplement/` extend the direct-run data with a WST two-step cancellation chain for the one remaining representative `[1,7,27,30,41,44]`, ending in the degree-50 Aoki standard tuple with parameter 4. The certificate is emitted using the upstream Atlas's own recursive term emitter. All 17 representative certificates were replayed in Python, including each exact multiset identity and Hodge condition in the nested chain. The resulting census has 13 cancel1, 2 Aoki and 2 two-pair certificates, with no open representative.

The supplemental script `augment_atlas.py` reproduces the augmented output when run alongside the upstream generator with the included `direct/` and `supplement/` directories. It is a WST addition, not an upstream search result.

## Lean usage and qualification

Both Lean files are generated fragments intended for insertion into the matching upstream `FermatFourfoldHodge.lean` before its final namespace `end`. Choose one version, not both. No Lean compilation or kernel qualification has been performed here. The augmented output provides individual representative certificates and a grammar table, not a kernel-qualified exhaustive degree-50 theorem. The results are combinatorial certificate data, not a self-contained proof of geometric algebraicity or the general Hodge conjecture. Preserve upstream attribution and verify against the appropriate source before merging.
