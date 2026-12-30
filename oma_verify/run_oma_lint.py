#!/usr/bin/env python3
"""Run upstream OMA tools/lint.py (and --merged) directly against our staged files."""
import json
import pathlib
import re
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
STAGE_DEFAULT = pathlib.Path(
    "/home/pat/workspace/weather9_balanced_depth_fork/pint/certified_manifolds_lean"
)
LINT_CANDIDATES = [
    HERE / "tools" / "lint.py",
    STAGE_DEFAULT / "oma_verify" / "tools" / "lint.py",
    pathlib.Path("/tmp/oma_verify/oma_lint_harness/tools/lint.py"),
]


def oma_filename_from_module(mod_stem: str) -> str:
    tail = mod_stem.removeprefix("R_wp_hodge_conjecture_")
    return "wp-hodge-conjecture." + tail.replace("_", ".") + ".lean"


def find_lint_src() -> str:
    for p in LINT_CANDIDATES:
        if p.is_file():
            return p.read_text(encoding="utf-8")
    raise FileNotFoundError(
        f"Could not locate OMA tools/lint.py in any of: {[str(p) for p in LINT_CANDIDATES]}"
    )


def main() -> int:
    lint_src = find_lint_src()
    with tempfile.TemporaryDirectory(prefix="oma_lint_harness_") as tmp_dir:
        scratch = pathlib.Path(tmp_dir)
        (scratch / "tools").mkdir(parents=True, exist_ok=True)
        (scratch / "data").mkdir(parents=True, exist_ok=True)
        (scratch / "reductions").mkdir(parents=True, exist_ok=True)
        (scratch / "statements").mkdir(parents=True, exist_ok=True)
        (scratch / "tools" / "lint.py").write_text(lint_src, encoding="utf-8")

        (scratch / "data" / "catalog.json").write_text(
            json.dumps({"meta": {"upstreamCommit": "9097e2f90e66"}, "problems": []}),
            encoding="utf-8",
        )
        (scratch / "content" / "proposals").mkdir(parents=True, exist_ok=True)
        (scratch / "content" / "proposals" / "wp-hodge-conjecture.json").write_text(
            json.dumps({"id": "wp-hodge-conjecture"}),
            encoding="utf-8",
        )

        stage = STAGE_DEFAULT
        (scratch / "statements" / "wp-hodge-conjecture.lean").write_text(
            (stage / "OMAStatements" / "S_wp_hodge_conjecture.lean").read_text(encoding="utf-8"),
            encoding="utf-8",
        )

        for p in sorted((stage / "OMAReductions").glob("R_wp_hodge_conjecture_*.lean")):
            dst_name = oma_filename_from_module(p.stem)
            (scratch / "reductions" / dst_name).write_text(
                p.read_text(encoding="utf-8"), encoding="utf-8"
            )

        for p in sorted((stage / "reductions").glob("wp-hodge-conjecture.*.lean")):
            if re.fullmatch(r"wp-hodge-conjecture(\.(R\d{1,2}|H[1-4]))+\.lean", p.name):
                (scratch / "reductions" / p.name).write_text(
                    p.read_text(encoding="utf-8"), encoding="utf-8"
                )

        ok_all = True
        checked_merged = set()
        for rel in sys.argv[1:]:
            src_p = stage / rel
            dst_p = scratch / rel
            dst_p.parent.mkdir(parents=True, exist_ok=True)
            txt = src_p.read_text(encoding="utf-8")
            dst_p.write_text(txt, encoding="utf-8")
            proc = subprocess.run(
                [sys.executable, "-I", "tools/lint.py", rel, "data/catalog.json"],
                cwd=scratch,
                capture_output=True,
                text=True,
            )
            print(f"=== LINT {rel} (rc={proc.returncode}) ===")
            print(proc.stdout.strip())
            if proc.stderr.strip():
                print("STDERR:", proc.stderr.strip())
            if proc.returncode != 0:
                ok_all = False

            m_imp = re.search(
                r"(?m)^\s*import\s+((?:OMAReductions|OMAStatements)\.[A-Za-z0-9_]+)", txt
            )
            if m_imp and m_imp.group(1) not in checked_merged:
                mod = m_imp.group(1)
                checked_merged.add(mod)
                proc_m = subprocess.run(
                    [sys.executable, "-I", "tools/lint.py", "--merged", str(stage), mod],
                    cwd=scratch,
                    capture_output=True,
                    text=True,
                )
                print(f"=== LINT --merged {mod} (rc={proc_m.returncode}) ===")
                print(proc_m.stdout.strip())
                if proc_m.stderr.strip():
                    print("STDERR:", proc_m.stderr.strip())
                if proc_m.returncode != 0:
                    ok_all = False

        return 0 if ok_all else 1


if __name__ == "__main__":
    raise SystemExit(main())
