#!/usr/bin/env python3
"""Apply the targeted Lean proof/parser fixes to ./hodge5.lean.

Run from the directory containing hodge5.lean:
    python3 fix_hodge5_v3.py

The script checks expected occurrence counts before writing, so it will not
silently rewrite a file whose relevant proof text differs from the version
under discussion.
"""
from pathlib import Path

path = Path("hodge5.lean")
if not path.is_file():
    raise SystemExit("ERROR: hodge5.lean was not found in the current directory.")

source = path.read_text()

old_term = "exact Or.inl trivial"
old_fallback = "| ring)"
old_options = (
    "set_option maxRecDepth 250000 in\n"
    "set_option maxHeartbeats 2000000 in\n"
)

term_count = source.count(old_term)
fallback_count = source.count(old_fallback)
options_count = source.count(old_options)

if term_count != 9 or fallback_count != 9:
    raise SystemExit(
        "ERROR: expected exactly 9 Wronskian tactic occurrences, found "
        f"{term_count} `Or.inl trivial` and {fallback_count} `| ring)`; "
        "no changes written. Inspect Section 7 manually."
    )
if options_count != 1:
    raise SystemExit(
        "ERROR: expected exactly one consecutive nested maxRecDepth / "
        f"maxHeartbeats option block, found {options_count}; no changes written."
    )

updated = source.replace(old_term, "exact Or.inl True.intro")
updated = updated.replace(old_fallback, "| ring_nf)")
updated = updated.replace(
    old_options,
    "set_option maxRecDepth 250000\n"
    "set_option maxHeartbeats 2000000\n",
)

backup = path.with_suffix(".lean.v2-backup")
if backup.exists():
    raise SystemExit(f"ERROR: backup already exists: {backup}; no changes written.")
backup.write_text(source)
path.write_text(updated)

print("Applied Section 7 tactic fixes and flattened the option declarations.")
print(f"Original file backed up to: {backup}")
print("Now run: lake +leanprover/lean4:v4.34.0-rc2 build hodge5")
