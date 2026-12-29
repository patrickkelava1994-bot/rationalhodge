#!/usr/bin/env python3
"""oma_leaf_triage.py — triage the open leaf steps of a Lean step tree (Left to Solve).

Ranks the open leaves of a problem's reduction tree by session-tractability and by
branch-completion value, and flags statements worth attacking for a COUNTEREXAMPLE
(a disproof of a leaf counts exactly as much as a proof on the desk).

Works both in a full checkout and in the light clone (reads blobs via `git show`
when the file is not on disk). Standard library only.

Usage:
  python3 oma_leaf_triage.py --repo /path/to/open-math-agents [--problem wp-hodge-conjecture]
                            [--top 25] [--show <step-id>] [--json] [--all]
"""
import argparse
import json
import os
import re
import subprocess
import sys

H_STEP_RE = re.compile(r'^(?:private )?(?:def|abbrev|theorem)\s+(H\d+)\b', re.M)
DECL_SPLIT_RE = re.compile(
    r'^(?:private )?(?:def|abbrev|theorem|lemma|section|end|open|namespace|import|attribute)\b.*$', re.M)

# Keyword profiles: (name, list of regexes). Order matters only for reporting.
DOMAINS = [
    ('lin_alg', [r'\bfinrank\b', r'\bDual\b', r'\bSubmodule\b', r'\bLinearEquiv\b',
                 r'\bLinearMap\b', r'\bModule\.End\b', r'\bLinearIndependent\b', r'\bBilinearForm\b']),
    ('arithmetic', [r'\bMvPolynomial\b', r'\bGalois\b', r'\bFrobenius\b', r'\bprime\b',
                    r'\bFintype\b', r'\bAlgebraicIndependent\b', r'\bdecide\b', r'\bCountable\b']),
    ('chains', [r'\bChain\b', r'\bperiod\b', r'\bOffDiagonalTest\b', r'\bAmbientForm\b',
                r'\bsimplex\b', r'\bboundary\b', r'\bIsCycle\b', r'\bhomolog']),
    ('geometry', [r'\bProjAlg\b', r'\bSmoothProj\b', r'\bSmallSupport\b', r'\bHSpace\b',
                  r'\bprojPt\b', r'\bhyperplane\b', r'\bhypersurface\b', r'\bvariety\b',
                  r'\bdivisor\b']),
    ('smooth_analysis', [r'\bContDiff\b', r'\bfderiv\b', r'\bextDeriv\b', r'\bretract\b',
                         r'\bdist\b', r'\bIntegral\b', r'\bMeasure\b', r'\bmeasurable\b',
                         r'\bdimH\b', r'μH', r'\bWirtinger\b', r'\bFourier\b', r'\bSard\b']),
    ('topology', [r'\bIsOpen\b', r'\bIsClosed\b', r'\bIsCompact\b', r'\bhomotopy\b',
                  r'\bContinuousOn\b', r'\bContinuous\b', r'\bhomeomorph', r'\bMapsTo\b',
                  r'\bIsConnected\b', r'\bSimplyConnected\b']),
]

# Strong signals that a statement carries the actual difficulty of the problem.
HARD = [
    (r'\bOffDiagonalTest\b', -4, 'period/Hodge-type test in statement'),
    (r'\bperiod\b', -2, 'periods of forms'),
    (r'\bretract|contraction|deform', -3, 'retraction/homotopy contraction demanded'),
    (r'\bdimH\b|μH|\bMeasure\b|\bmeasurable\b', -3, 'geometric measure theory'),
    (r'\bSmoothProj\b', -2, 'needs the smooth-projective hypothesis'),
    (r'\bContDiff\b', -2, 'smoothness bookkeeping'),
    (r'\bhomotopy\b', -2, 'homotopy construction'),
]
EASY = [
    (r'\bfinrank\b', +2, 'rank bookkeeping'),
    (r'\bLinearEquiv\b|\bSubmodule\b|\bModule\.End\b', +2, 'linear algebra primitives'),
]

# Statements asserting strong topological behaviour of arbitrary algebraic sets:
# candidates for a COUNTEREXAMPLE (disproof counts on the desk too).
SUSPICIOUS = [r'\bretract|contraction\b', r'∃ V.*IsOpen V.*∀.*IsCycle', r'\bdeform']


def sh(*args, cwd):
    return subprocess.run(list(args), capture_output=True, text=True, cwd=cwd).stdout


def read_file(repo, rel):
    p = os.path.join(repo, rel)
    if os.path.exists(p):
        try:
            return open(p, encoding='utf-8', errors='replace').read()
        except OSError:
            pass
    return sh('git', 'show', f'HEAD:{rel}', cwd=repo)


def strip_comments(code):
    code = re.sub(r'/-!.*?-\/', '', code, flags=re.S)
    code = re.sub(r'/-\*.*?-\*/', '', code, flags=re.S)
    code = re.sub(r'--[^\n]*', '', code)
    return code


def load_tree(repo, problem):
    if not os.path.isdir(repo):
        sys.exit(f'oma_leaf_triage: repo path does not exist: {repo}\n'
                 f'  one-time:  python3 oma_leaf_triage.py --clone {repo}\n'
                 f'  then:      python3 oma_leaf_triage.py --repo {repo}')
    all_files = sh('git', 'ls-tree', '-r', 'HEAD', '--name-only', cwd=repo).splitlines()
    redfiles = [f for f in all_files if f.startswith(f'reductions/{problem}.') and f.endswith('.lean')]
    if not redfiles:
        if subprocess.run(['git', '-C', repo, 'rev-parse', '--is-inside-work-tree'],
                          capture_output=True).returncode != 0:
            sys.exit(f'oma_leaf_triage: {repo} is not an open-math-agents checkout.\n'
                     f'  one-time:  python3 oma_leaf_triage.py --clone {repo}\n'
                     f'  then:      python3 oma_leaf_triage.py --repo {repo}')
        sys.exit(f'oma_leaf_triage: no reduction files for problem "{problem}" in {repo}.\n'
                 f'  wrong --problem id, or a stale clone (fix: cd {repo} && git pull --depth 1)')
    prooffiles = set(f for f in all_files if f.startswith(f'proofs/{problem}.') and f.endswith('.lean'))
    steps, content = {}, {}
    for f in redfiles:
        name = f[len(f'reductions/{problem}.'):-len('.lean')]
        body = strip_comments(read_file(repo, f))
        content[name] = body
        for h in sorted(set(H_STEP_RE.findall(body))):
            sid = f'{name}.{h}'
            if sid not in steps:
                steps[sid] = name
    proved = set(s[len(f'proofs/{problem}.'):-len('.lean')] for s in prooffiles)
    reds_of = {}
    for f in redfiles:
        name = f[len(f'reductions/{problem}.'):-len('.lean')]
        m = re.match(r'^(.*)\.R\d+$', name)
        if m:
            reds_of.setdefault(m.group(1), []).append(name)
    return steps, content, proved, reds_of


def statement(sid, steps, content):
    parent, h = steps[sid], sid.split('.')[-1]
    body = content[parent]
    m = re.search(rf'\b(?:def|abbrev)\s+{h}\b', body)
    if not m:
        return ''
    rest = body[m.start():]
    decls = list(DECL_SPLIT_RE.finditer(rest))
    end = decls[1].start() if len(decls) > 1 else len(rest)
    return rest[:end if end > 0 else len(rest)].strip()


def siblings_of(sid, steps, reds_of):
    """Sibling hypotheses of the same reduction, and which are already proved."""
    parent = steps[sid]
    sibs = [s for s in steps if steps[s] == parent]
    return sibs


def base_step(reduction):
    """The parent step of a reduction: strip its trailing `.R<digit>`."""
    m = re.match(r'^(.*)\.R\d+$', reduction)
    return m.group(1) if m else ''


def children_of(reduction, steps):
    return [s for s in steps if steps[s] == reduction]


def cascade(sid, steps, proved, reds_of):
    """Ancestor statements that become newly proved if this leaf falls.
    A step P is complete once SOME reduction of P has all its children proved."""
    count = 0
    cur = sid
    while True:
        R = steps.get(cur)           # reduction defining cur as a hypothesis
        if R is None:
            break                    # cur is the root problem itself
        P = base_step(R)             # parent step of cur
        if P == '':
            break                    # cur's reduction hangs off the root problem
        done = P in proved or any(
            (kids := children_of(r, steps)) and all(k in proved or k == sid for k in kids)
            for r in reds_of.get(P, []))
        if not done:
            break
        if P not in proved:
            count += 1
        cur = P
    return count


def classify(stmt):
    profile = [name for name, pats in DOMAINS
               if any(re.search(p, stmt) for p in pats)]
    score, notes = 0, []
    for pat, delta, why in HARD + EASY:
        if re.search(pat, stmt):
            score += delta
            notes.append(('+' if delta > 0 else '') + f'{delta} {why}')
    if len(stmt) < 400:
        score += 1
    elif len(stmt) > 1200:
        score -= 1
    if re.search(r'n\s*≤\s*\d{2,}', stmt):
        score += 1
        notes.append('+1 bounded ambient (n ≤ cutoff)')
    suspicious = any(re.search(p, stmt, re.S) for p in SUSPICIOUS)
    return profile, score, notes, suspicious


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                  formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--repo', default='.', help='open-math-agents checkout (default: cwd)')
    ap.add_argument('--problem', default='wp-hodge-conjecture')
    ap.add_argument('--top', type=int, default=25, help='show top N leaves (default 25)')
    ap.add_argument('--all', action='store_true', help='show every leaf, not just the top N')
    ap.add_argument('--show', metavar='STEP', help='print the full statement of one step')
    ap.add_argument('--json', action='store_true', help='machine-readable output')
    ap.add_argument('--clone', action='store_true',
                    help='if --repo is missing/empty, light-clone open-math-agents there first (~220 MB)')
    args = ap.parse_args()

    if args.clone and not os.path.isdir(os.path.join(args.repo, '.git')):
        if os.path.exists(args.repo) and os.listdir(args.repo):
            sys.exit(f'oma_leaf_triage: refusing: {args.repo} exists and is not an empty directory')
        print(f'oma_leaf_triage: light-cloning open-math-agents into {args.repo} (~220 MB)…')
        subprocess.run(['git', 'clone', '--depth', '1', '--filter=blob:none', '--no-checkout',
                        'https://github.com/lefttosolve2/open-math-agents', args.repo], check=True)
        subprocess.run(['git', 'sparse-checkout', 'set', '--no-cone', '/*',
                        '!/proofs/*', '!/statements/*', '!/reductions/*'],
                       cwd=args.repo, check=True)
        subprocess.run(['git', 'checkout', '-q', 'main'], cwd=args.repo, check=True)

    steps, content, proved, reds_of = load_tree(args.repo, args.problem)
    open_leaves = [s for s in sorted(steps) if s not in proved and s not in reds_of]
    internal_open = [s for s in sorted(steps) if s not in proved and s in reds_of]

    rows = []
    for sid in open_leaves:
        st = statement(sid, steps, content)
        profile, score, notes, suspicious = classify(st)
        sibs = siblings_of(sid, steps, reds_of)
        sib_proved = sum(1 for s in sibs if s in proved)
        casc = cascade(sid, steps, proved, reds_of)
        rows.append(dict(id=sid, domains=profile, score=score, notes=notes,
                         suspicious=suspicious, len=len(st), stmt=st,
                         n_siblings=len(sibs), siblings_proved=sib_proved, cascade=casc))

    if args.show:
        target = args.show.removeprefix(args.problem + '.')
        for r in rows:
            if r['id'] == target:
                print(f"== {r['id']}  (score {r['score']}, cascade {r['cascade']}, "
                      f"{', '.join(r['domains']) or 'plain'})\n")
                print(r['stmt'])
                return
        print(f'not an open leaf: {target}', file=sys.stderr)
        sys.exit(1)

    if args.json:
        print(json.dumps(rows, indent=1))
        return

    print(f"problem: {args.problem}   steps: {len(steps)}   proved: {len(proved)}"
          f"   open leaves: {len(open_leaves)}   open but split further: {len(internal_open)}\n")
    rows.sort(key=lambda r: (-(r['cascade']), -r['score'], r['len']))
    shown = rows if args.all else rows[:args.top]
    hdr = f"{'score':>5} {'casc':>4} {'sib':>4}  {'leaf':<62} domains"
    print(hdr)
    print('-' * len(hdr))
    for r in shown:
        flag = ' *CHECK*' if r['suspicious'] else ''
        sib = f"{r['siblings_proved']}/{r['n_siblings']-1}"
        print(f"{r['score']:>5} {r['cascade']:>4} {sib:>4}  {r['id'].replace(args.problem+'.',''):<62}"
              f"{'+'.join(r['domains']) or 'plain'}{flag}")
    print('\n(casc = ancestors that become proved if this leaf falls; sib = proved siblings;'
          ' *CHECK* = candidate for a counterexample — a disproof counts too)')
    print('full statement: python3 oma_leaf_triage.py --show <leaf-suffix>')


if __name__ == '__main__':
    main()
