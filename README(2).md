# Nested two-pair search patch

This update makes the Python atlas discover the already-recorded WST degree-50
certificate automatically. It adds a bounded `nested_depth` argument to
`find_twopair`, threads `--twopair-depth` through single-worker and multiprocessing
census paths, records the setting in JSON output, documents it in `RUNBOOK.md`,
and adds a regression test that checks both the exact nested witness and the
full 17-orbit degree-50 census.

## Apply

From the downloaded bundle:

```bash
python3 apply_nested_twopair_patch.py /path/to/rationalhodge
cd /path/to/rationalhodge
python3 -m unittest -v test_fermat_cert_atlas.py
python3 fermat_cert_atlas.py --validate-only
```

The patcher is deliberately strict. It requires each expected source block to
occur exactly once and computes all replacements before writing. It refuses to
overwrite an existing `test_fermat_cert_atlas.py`.

## Re-run degree 50

```bash
python3 fermat_cert_atlas.py \
  --degrees 50 \
  --twopair-depth 1 \
  --lift-depth 0 \
  --time-budget 7200 \
  --json-out atlas_50_nested_engine.json \
  --emit-lean FermatFourfoldHodgeNext_50_nested_engine.lean
```

`--twopair-depth 0` reproduces the previous one-layer two-pair search. Depth 1
allows one additional two-pair decomposition below the first; this is sufficient
for the WST witness. Higher depths remain available but can increase the search
cost substantially.

The WST chain is an arithmetic `IsAlgCert` certificate search result. It does
not, by itself, instantiate the geometric Chow-to-Betti bridge or prove the
unconditional Hodge conjecture.
