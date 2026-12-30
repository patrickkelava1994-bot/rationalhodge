#!/usr/bin/env python3
"""Replace only Section 7 of hodge5.lean with the Matrix.of_apply-based proof."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
replacement_file = here / "hodge5_section7_fixed_v5.lean"
target = Path("hodge5.lean")

if not target.is_file():
    sys.exit("ERROR: run this script from the directory containing hodge5.lean")
if not replacement_file.is_file():
    sys.exit(f"ERROR: put {replacement_file.name} next to this script")

text = target.read_text()
start_marker = "section GaussManinMixedRank"
end_marker = "end GaussManinMixedRank"
start = text.find(start_marker)
if start < 0:
    sys.exit("ERROR: could not find section GaussManinMixedRank")
end_start = text.find(end_marker, start)
if end_start < 0:
    sys.exit("ERROR: could not find end GaussManinMixedRank")
end = end_start + len(end_marker)

replacement = replacement_file.read_text().strip()
backup = target.with_suffix(target.suffix + ".bak_v5")
if backup.exists():
    sys.exit(f"ERROR: backup already exists: {backup}; rename it before retrying")
backup.write_text(text)
updated = text[:start] + replacement + text[end:]
target.write_text(updated)
print(f"Replaced Section 7. Backup: {backup}")
