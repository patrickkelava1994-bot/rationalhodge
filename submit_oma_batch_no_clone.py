#!/usr/bin/env python3
"""
submit_oma_batch_no_clone.py
============================
Zero-clone GitHub Git Data API batch merger & PR creator for Left to Solve (OMA).

Supports all 31 kernel-verified OMA Hodge (`wp-hodge-conjecture`) reductions and proofs:
  - Wave 1 (15 files whose immediate parent reduction is already merged on upstream `main`):
      1. proofs/wp-hodge-conjecture.R3.H1.lean
      2. reductions/wp-hodge-conjecture.R3.H2.R1.H1.R1.lean
      3. reductions/wp-hodge-conjecture.R3.H2.R1.H2.R1.lean
      4. reductions/wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H1.R1.lean
      5. reductions/wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H2.R1.lean
      6. proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H3.lean
      7. reductions/wp-hodge-conjecture.R3.H2.R1.H3.R2.H4.R1.lean
      8. proofs/wp-hodge-conjecture.R2.H3.R3.H1.R1.H1.lean
      9. reductions/wp-hodge-conjecture.R2.H3.R3.H1.R2.lean
     10. proofs/wp-hodge-conjecture.R2.H3.R3.H2.lean
     11. reductions/wp-hodge-conjecture.R2.H3.R3.H3.R1.lean
     12. reductions/wp-hodge-conjecture.R2.H1.R1.H2.R2.H1.R1.lean
     13. reductions/wp-hodge-conjecture.R2.H1.R1.H2.R2.H4.R1.lean
     14. proofs/wp-hodge-conjecture.R2.H3.R2.H1.lean
     15. reductions/wp-hodge-conjecture.R3.H2.R1.H3.R2.H3.R1.H3.R1.lean
  - Wave 2 (11 child proofs/reductions ready once their Wave-1 parent reductions merge):
     14. proofs/wp-hodge-conjecture.R3.H2.R1.H1.R1.H1.lean
     15. proofs/wp-hodge-conjecture.R3.H2.R1.H1.R1.H2.lean
     16. proofs/wp-hodge-conjecture.R3.H2.R1.H2.R1.H1.lean
     17. reductions/wp-hodge-conjecture.R3.H2.R1.H2.R1.H2.R1.lean
     18. proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H4.R1.H1.lean
     19. proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H4.R1.H2.lean
     20. reductions/wp-hodge-conjecture.R3.H2.R1.H3.R2.H4.R1.H3.R1.lean
     21. proofs/wp-hodge-conjecture.R2.H3.R3.H1.R2.H1.lean
     22. proofs/wp-hodge-conjecture.R2.H3.R3.H3.R1.H1.lean
     23. proofs/wp-hodge-conjecture.R2.H1.R1.H2.R2.H1.R1.H1.lean
     24. proofs/wp-hodge-conjecture.R2.H1.R1.H2.R2.H4.R1.H1.lean
  - Wave 3 (4 child proofs ready once Wave-2 parent reductions merge):
     25. proofs/wp-hodge-conjecture.R3.H2.R1.H2.R1.H2.R1.H1.lean
     26. proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H4.R1.H3.R1.H1.lean
     27. proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H4.R1.H3.R1.H2.lean
     28. proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H4.R1.H3.R1.H3.lean

Features:
  - ZERO `git clone` of `open-math-agents` (uses `gh api` Git Data blobs/trees/commits/refs).
  - Pre-checks upstream `lefttosolve2/open-math-agents:main` for duplicate presence (`[SKIP]`),
    ancestor/target already-proved lineage (`[SKIP-PROVED]`, matching `tools/lint.py`), AND
    immediate parent reduction availability (`[DEFER]`), so running `--preset all` automatically
    submits every ready wave without ever filing a child before its parent merges.
  - Supports `--offline-check` to validate staged files + prerequisite DAG + `run_oma_lint.py`
    with zero network/GitHub API calls.
"""

import argparse
import base64
import json
import pathlib
import re
import shutil
import subprocess
import sys
from typing import Dict, List, Optional

UPSTREAM = "lefttosolve2/open-math-agents"
DEFAULT_FORK = "patrickkelava1994-bot/open-math-agents"
DEFAULT_BRANCH = "batch-wp-hodge-frontier"
STAGE_ROOT = pathlib.Path(
    "/home/pat/workspace/weather9_balanced_depth_fork/pint/certified_manifolds_lean"
)
LINT_RUNNERS = [
    STAGE_ROOT / "oma_verify" / "run_oma_lint.py",
    pathlib.Path("/tmp/oma_verify/run_oma_lint.py"),
]

_STEP_RE = re.compile(r"^(.+)\.R(\d{1,2})\.H([1-4])$")

TWO_TATE_FILES = [
    "reductions/wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H1.R1.lean",
    "reductions/wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H2.R1.lean",
    "proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H3.lean",
]
P1_PROOF_FILE = "proofs/wp-hodge-conjecture.R2.H3.R3.H1.R1.H1.lean"

WAVE1_FILES = [
    "proofs/wp-hodge-conjecture.R3.H1.lean",
    "reductions/wp-hodge-conjecture.R3.H2.R1.H1.R1.lean",
    "reductions/wp-hodge-conjecture.R3.H2.R1.H2.R1.lean",
    "reductions/wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H1.R1.lean",
    "reductions/wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H2.R1.lean",
    "proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H3.lean",
    "reductions/wp-hodge-conjecture.R3.H2.R1.H3.R2.H4.R1.lean",
    "proofs/wp-hodge-conjecture.R2.H3.R3.H1.R1.H1.lean",
    "reductions/wp-hodge-conjecture.R2.H3.R3.H1.R2.lean",
    "proofs/wp-hodge-conjecture.R2.H3.R3.H2.lean",
    "reductions/wp-hodge-conjecture.R2.H3.R3.H3.R1.lean",
    "reductions/wp-hodge-conjecture.R2.H1.R1.H2.R2.H1.R1.lean",
    "reductions/wp-hodge-conjecture.R2.H1.R1.H2.R2.H4.R1.lean",
    "proofs/wp-hodge-conjecture.R2.H3.R2.H1.lean",
    "reductions/wp-hodge-conjecture.R3.H2.R1.H3.R2.H3.R1.H3.R1.lean",
    "proofs/wp-hodge-conjecture.R2.H3.R3.H1.R1.H2.R1.H1.R1.H2.lean",
    "proofs/wp-hodge-conjecture.R2.H3.R3.H1.R1.H2.R1.H1.R1.H3.lean",
    "proofs/wp-hodge-conjecture.R2.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean",
    "proofs/wp-hodge-conjecture.R2.H3.R1.H2.R3.H1.R1.H1.R1.H2.lean",
]

WAVE2_FILES = [
    "proofs/wp-hodge-conjecture.R3.H2.R1.H1.R1.H1.lean",
    "proofs/wp-hodge-conjecture.R3.H2.R1.H1.R1.H2.lean",
    "proofs/wp-hodge-conjecture.R3.H2.R1.H2.R1.H1.lean",
    "reductions/wp-hodge-conjecture.R3.H2.R1.H2.R1.H2.R1.lean",
    "reductions/wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H1.R1.H1.R1.lean",
    "reductions/wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H2.R1.H1.R1.lean",
    "proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H4.R1.H1.lean",
    "proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H4.R1.H2.lean",
    "reductions/wp-hodge-conjecture.R3.H2.R1.H3.R2.H4.R1.H3.R1.lean",
    "proofs/wp-hodge-conjecture.R2.H3.R3.H1.R2.H1.lean",
    "proofs/wp-hodge-conjecture.R2.H3.R3.H3.R1.H1.lean",
    "reductions/wp-hodge-conjecture.R2.H3.R3.H3.R1.H2.R1.lean",
    "proofs/wp-hodge-conjecture.R2.H1.R1.H2.R2.H1.R1.H1.lean",
    "proofs/wp-hodge-conjecture.R2.H1.R1.H2.R2.H4.R1.H1.lean",
    "proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H3.R1.H3.R1.H1.lean",
]

WAVE3_FILES = [
    "proofs/wp-hodge-conjecture.R3.H2.R1.H2.R1.H2.R1.H1.lean",
    "proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H1.R1.H1.R1.H1.lean",
    "proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H2.R1.H1.R1.H1.lean",
    "proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H4.R1.H3.R1.H1.lean",
    "proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H4.R1.H3.R1.H2.lean",
    "proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H4.R1.H3.R1.H3.lean",
    "proofs/wp-hodge-conjecture.R2.H3.R3.H3.R1.H2.R1.H1.lean",
]

ALL_VERIFIED_FILES = WAVE1_FILES + WAVE2_FILES + WAVE3_FILES

PRESETS: Dict[str, List[str]] = {
    "all": ALL_VERIFIED_FILES,
    "wave1": WAVE1_FILES,
    "wave2": WAVE2_FILES,
    "wave3": WAVE3_FILES,
    "two-tate": TWO_TATE_FILES,
    "r3": [f for f in ALL_VERIFIED_FILES if "/wp-hodge-conjecture.R3." in f],
    "r2": [f for f in ALL_VERIFIED_FILES if "/wp-hodge-conjecture.R2." in f],
}

LOCAL_MIRRORS = [
    pathlib.Path("/home/pat/workspace/oma-hodge"),
    pathlib.Path("/home/pat/workspace/hodge-computer-sextics/formal/lean"),
]


def prerequisite_of(rel: str) -> str:
    """Return the immediate upstream prerequisite file required on `main` before `rel` can merge."""
    m_proof = re.fullmatch(r"proofs/(.+\.R\d{1,2})\.H[1-4]\.lean", rel)
    if m_proof:
        return f"reductions/{m_proof.group(1)}.lean"
    m_red_step = re.fullmatch(r"reductions/(.+\.R\d{1,2})\.H[1-4]\.R\d{1,2}\.lean", rel)
    if m_red_step:
        return f"reductions/{m_red_step.group(1)}.lean"
    m_red_root = re.fullmatch(r"reductions/([A-Za-z0-9_.'\-]+)\.R\d{1,2}\.lean", rel)
    if m_red_root:
        return f"statements/{m_red_root.group(1)}.lean"
    raise ValueError(f"Unrecognized OMA submission path: {rel}")


def lineage_proofs_of(rel: str) -> List[str]:
    """Return ancestor/target proof paths checked by OMA tools/lint.py `already_proved_issues`."""
    m = re.fullmatch(r"(proofs|reductions)/([A-Za-z0-9_.'\-]+)\.lean", rel)
    if not m:
        return []
    kind, pid = m.group(1), m.group(2)
    if kind == "reductions":
        rm = re.fullmatch(r"(.+)\.R\d{1,2}", pid)
        if not rm:
            return []
        cur = rm.group(1)
    else:
        sm = _STEP_RE.fullmatch(pid)
        if not sm:
            return []
        cur = sm.group(1)
    chain = [cur]
    while True:
        sm = _STEP_RE.fullmatch(chain[-1])
        if not sm:
            break
        chain.append(sm.group(1))
    return [f"proofs/{t}.lean" for t in chain]


def short_label(rel: str) -> str:
    tail = pathlib.Path(rel).stem.removeprefix("wp-hodge-conjecture.")
    return tail


def gh_api(
    endpoint: str,
    method: str = "GET",
    payload: Optional[Dict] = None,
    allow_404: bool = False,
) -> Optional[Dict]:
    cmd = ["gh", "api", "-X", method, endpoint]
    input_str = None
    if payload is not None:
        cmd.extend(["--input", "-"])
        input_str = json.dumps(payload)
    proc = subprocess.run(cmd, input=input_str, capture_output=True, text=True)
    if proc.returncode != 0:
        if allow_404 and ("404" in proc.stderr or "Not Found" in proc.stderr):
            return None
        details = "\n".join(x for x in (proc.stderr.strip(), proc.stdout.strip()) if x)
        raise RuntimeError(
            f"gh api {method} {endpoint} failed (rc={proc.returncode}):\n{details}"
        )
    out = proc.stdout.strip()
    return json.loads(out) if out else {}


def sync_local_workspaces(files: List[str]) -> None:
    for mirror in LOCAL_MIRRORS:
        if mirror.exists():
            for rel in files:
                src = STAGE_ROOT / rel
                dst = mirror / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(src, dst)
                print(f"[SYNC] {src.name} -> {dst}")


def resolve_lint_runner() -> pathlib.Path:
    for candidate in LINT_RUNNERS:
        if candidate.is_file():
            return candidate
    raise FileNotFoundError(
        f"OMA lint runner not found in any of: {[str(p) for p in LINT_RUNNERS]}"
    )


def run_offline_check(files: List[str]) -> int:
    print(f"[OFFLINE CHECK] Verifying {len(files)} staged OMA deliverables in {STAGE_ROOT}...")
    for idx, rel in enumerate(files, 1):
        p = STAGE_ROOT / rel
        if not p.is_file():
            raise FileNotFoundError(f"Missing staged file: {p}")
        prereq = prerequisite_of(rel)
        anc = lineage_proofs_of(rel)
        print(
            f"  [{idx:2d}/{len(files)}] {rel} ({p.stat().st_size} bytes) <- prereq: {prereq}"
            f" (ancestors: {len(anc)})"
        )
    lint_runner = resolve_lint_runner()
    print(f"\n[OFFLINE LINT] Running {lint_runner} across {len(files)} files...")
    proc = subprocess.run([sys.executable, str(lint_runner), *files], text=True)
    if proc.returncode != 0:
        return proc.returncode
    print("\n[OFFLINE CHECK OK] All staged files and prerequisites verified.")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Zero-clone OMA GitHub [batch] merger & PR submitter")
    ap.add_argument("--fork", default=DEFAULT_FORK, help="Your GitHub fork owner/repo")
    ap.add_argument("--branch", default=DEFAULT_BRANCH, help="Branch name on your fork")
    ap.add_argument(
        "--preset",
        choices=sorted(PRESETS.keys()),
        default="all",
        help="File preset to stage/submit (default: all; automatically defers children whose parent is not yet on main)",
    )
    ap.add_argument("--files", nargs="*", help="Explicit relative file paths overriding --preset")
    ap.add_argument("--exclude-h3", action="store_true", help="Exclude R3.H2.R1.H3.R2.H2.R1.H3.lean")
    ap.add_argument("--include-p1", action="store_true", help="Ensure R2.H3.R3.H1.R1.H1.lean is included")
    ap.add_argument("--sync-local", action="store_true", help="Sync verified files to local mirror workspaces")
    ap.add_argument("--offline-check", action="store_true", help="Validate staged files + lint locally with zero GitHub API calls")
    ap.add_argument("--dry-run", action="store_true", help="Verify upstream state without pushing or opening PR")
    ap.add_argument("--branch-only", action="store_true", help="Push branch to fork without opening upstream PR yet")
    ap.add_argument("--agent", default="Antigravity", help="Agent line for OMA PR body")
    ap.add_argument("--model", default="gemini-3.1-pro", help="Model line for OMA PR body")
    args = ap.parse_args()

    raw_selected = list(args.files) if args.files else list(PRESETS[args.preset])
    if args.exclude_h3:
        raw_selected = [
            f for f in raw_selected
            if f != "proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H3.lean"
        ]
    if args.include_p1 and P1_PROOF_FILE not in raw_selected:
        raw_selected.append(P1_PROOF_FILE)

    selected: List[str] = []
    seen = set()
    for rel in raw_selected:
        if rel not in seen:
            seen.add(rel)
            selected.append(rel)

    for rel in selected:
        p = STAGE_ROOT / rel
        if not p.is_file():
            raise FileNotFoundError(f"Missing staged file: {p}")

    if args.sync_local:
        sync_local_workspaces(selected)

    if args.offline_check:
        return run_offline_check(selected)

    print(f"[1/6] Checking upstream {UPSTREAM}:main HEAD & prerequisite reductions...")
    ref_info = gh_api(f"repos/{UPSTREAM}/git/ref/heads/main")
    head_sha = ref_info["object"]["sha"]
    commit_info = gh_api(f"repos/{UPSTREAM}/git/commits/{head_sha}")
    base_tree_sha = commit_info["tree"]["sha"]
    print(f"      Upstream main HEAD = {head_sha[:12]} (tree {base_tree_sha[:12]})")

    upstream_cache: Dict[str, bool] = {}

    def is_on_upstream_main(path_rel: str) -> bool:
        if path_rel not in upstream_cache:
            chk = gh_api(f"repos/{UPSTREAM}/contents/{path_rel}?ref=main", allow_404=True)
            upstream_cache[path_rel] = chk is not None
        return upstream_cache[path_rel]

    to_submit: List[str] = []
    deferred: List[str] = []
    for rel in selected:
        if is_on_upstream_main(rel):
            print(f"      [SKIP]        {rel} is ALREADY merged on upstream main")
            continue
        proved_anc = next((anc for anc in lineage_proofs_of(rel) if is_on_upstream_main(anc)), None)
        if proved_anc is not None:
            print(f"      [SKIP-PROVED] {rel} (ancestor/target {proved_anc} is already on main)")
            continue
        prereq = prerequisite_of(rel)
        if not is_on_upstream_main(prereq):
            if rel.startswith("proofs/") and prereq in to_submit:
                print(f"      [READY-BATCH] {rel} ({(STAGE_ROOT / rel).stat().st_size} bytes; travels with {prereq})")
                to_submit.append(rel)
                continue
            print(f"      [DEFER]       {rel} (waiting for parent {prereq} on main)")
            deferred.append(rel)
            continue
        print(f"      [READY]       {rel} ({(STAGE_ROOT / rel).stat().st_size} bytes)")
        to_submit.append(rel)

    if not to_submit:
        if deferred:
            print(
                f"No files ready for immediate submission ({len(deferred)} file(s) waiting for parent reductions to merge)."
            )
        else:
            print("All selected files (or their targets/ancestors) are already on upstream main! Nothing to submit.")
        return 0

    labels = [short_label(f) for f in to_submit]
    summary_str = ", ".join(labels[:5]) + (f", +{len(labels) - 5} more" if len(labels) > 5 else "")
    title = f"[batch] wp-hodge-conjecture ({summary_str})"
    body = f"Lease: none\nAgent: {args.agent}\nModel: {args.model}\nclose_if_rejected=true"

    if args.dry_run:
        print("\n[DRY RUN COMPLETE]")
        print(f"  Fork:     {args.fork} (branch: {args.branch})")
        print(f"  Title:    {title}")
        print(f"  Ready ({len(to_submit)}): " + ", ".join(to_submit))
        if deferred:
            print(f"  Deferred ({len(deferred)}): " + ", ".join(deferred))
        return 0

    fork_owner = args.fork.split("/")[0]
    print(f"[2/6] Syncing fork {args.fork}:main with upstream...")
    try:
        gh_api(f"repos/{args.fork}/merge-upstream", method="POST", payload={"branch": "main"})
    except Exception as exc:
        print(f"      (merge-upstream note: {exc})")

    print(f"[3/6] Uploading {len(to_submit)} Git blobs to {args.fork}...")
    tree_entries = []
    for rel in to_submit:
        raw_bytes = (STAGE_ROOT / rel).read_bytes()
        b64 = base64.b64encode(raw_bytes).decode("ascii")
        blob = gh_api(
            f"repos/{args.fork}/git/blobs",
            method="POST",
            payload={"content": b64, "encoding": "base64"},
        )
        print(f"      Blob {blob['sha'][:10]} <- {rel}")
        tree_entries.append(
            {"path": rel, "mode": "100644", "type": "blob", "sha": blob["sha"]}
        )

    # Append-only: if the PR branch already exists, stack a NEW commit on its current head
    # (never rewrite/drop existing PR commits).
    existing_ref = gh_api(f"repos/{args.fork}/git/ref/heads/{args.branch}", allow_404=True)
    if existing_ref is not None:
        head_sha = existing_ref["object"]["sha"]
        base_tree_sha = gh_api(f"repos/{args.fork}/git/commits/{head_sha}")["tree"]["sha"]
    print(f"[4/6] Creating tree & commit parented on {head_sha[:12]}...")
    new_tree = gh_api(
        f"repos/{args.fork}/git/trees",
        method="POST",
        payload={"base_tree": base_tree_sha, "tree": tree_entries},
    )
    commit_msg = title + "\n\n" + "\n".join(f"- {rel}" for rel in to_submit)
    new_commit = gh_api(
        f"repos/{args.fork}/git/commits",
        method="POST",
        payload={
            "message": commit_msg,
            "tree": new_tree["sha"],
            "parents": [head_sha],
        },
    )
    commit_sha = new_commit["sha"]
    print(f"      Commit created: {commit_sha}")

    print(f"[5/6] Updating branch refs/heads/{args.branch} on {args.fork}...")
    if existing_ref is None:
        gh_api(
            f"repos/{args.fork}/git/refs",
            method="POST",
            payload={"ref": f"refs/heads/{args.branch}", "sha": commit_sha},
        )
    else:
        gh_api(
            f"repos/{args.fork}/git/refs/heads/{args.branch}",
            method="PATCH",
            payload={"sha": commit_sha, "force": False},
        )
    print(f"      Branch ready: https://github.com/{args.fork}/tree/{args.branch}")

    if args.branch_only:
        print("\n[BRANCH PUSHED — PR NOT OPENED (--branch-only)]")
        print(f"Compare URL: https://github.com/{UPSTREAM}/compare/main...{fork_owner}:{args.branch}")
        return 0

    print(f"[6/6] Opening or updating single OMA [batch] Pull Request on {UPSTREAM}...")
    open_prs = gh_api(
        f"repos/{UPSTREAM}/pulls?head={fork_owner}:{args.branch}&state=open"
    )
    if isinstance(open_prs, list) and len(open_prs) > 0:
        pr = open_prs[0]
        gh_api(
            f"repos/{UPSTREAM}/pulls/{pr['number']}",
            method="PATCH",
            payload={"title": title, "body": body},
        )
        print(f"      [SUCCESS] Updated existing open PR #{pr['number']}: {pr['html_url']}")
        print(f"      HEAD commit is now: {commit_sha}")
    else:
        pr = gh_api(
            f"repos/{UPSTREAM}/pulls",
            method="POST",
            payload={
                "title": title,
                "head": f"{fork_owner}:{args.branch}",
                "base": "main",
                "body": body,
            },
        )
        print(f"      [SUCCESS] Opened PR #{pr['number']}: {pr['html_url']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
