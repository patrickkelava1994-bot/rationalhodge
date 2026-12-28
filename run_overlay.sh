#!/usr/bin/env bash
set -euo pipefail

# Run from the rationalhodge repository root after copying this bundle's files.
python3 hodge_frontier_aoki.py \
  --degrees 3-35 \
  --lean-file FermatFourfoldHodge.lean \
  --json-out HodgeFrontierScan_3_35_with_lean_tables.json

lake build FermatFourfoldHodge FermatHodgeBridgeCore
lake env lean HodgeFrontierAokiAudit.lean
