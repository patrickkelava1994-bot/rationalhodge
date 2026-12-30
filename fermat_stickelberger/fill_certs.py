#!/usr/bin/env python3
"""Fill the certificate section of FermatStickelbergerAllDim.template.lean."""
import json
import sys

S = "/home/pat/.gemini/antigravity/brain/0de7efd6-11e1-4964-bcb6-65df19ac5679/scratch/"
ms = [int(x) for x in sys.argv[1].split(",")]
out = sys.argv[2]
certs = json.load(open(S + "stickel_certs.json"))
tpl = open(S + "FermatStickelbergerAllDim.template.lean").read()


def lst(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


blocks = []
names = []
for m in ms:
    c = certs[str(m)]
    lam = "[" + ", ".join(lst(r) for r in c["lam"]) + "]"
    blocks.append(f"""/-- Finite Stickelberger certificate for `m = {m}`. -/
theorem cert_{m} : checkCert {m} {lst(c['ts'])} {c['D']}
    {lam} = true := by
  decide

/-- **All dimensions, degree {m}:** every Fermat Hodge character of degree `{m}` is a join of
vanishing pairs, and conversely. -/
theorem fermat_{m}_allDim (γ : List ℕ) :
    IsHodgeChar {m} γ ↔ ∃ ps : List ℕ, (∀ a ∈ ps, 0 < a ∧ 2 * a ≤ {m}) ∧ γ.Perm (pairJoin {m} ps) :=
  hodgeChar_iff_pairJoin_of_cert (by norm_num) cert_{m} γ
""")
    names.append(f"fermat_{m}_allDim")

body = tpl.replace("-- CERTIFICATES --", "\n".join(blocks))
tail = "\n".join(f"#print axioms FermatStickelbergerAllDim.{n}" for n in
                 ["pairJoin_of_cert", "hodgeChar_iff_pairJoin_of_cert", "no_cert_m6"] + names)
open(out, "w").write(body + "\n" + tail + "\n")
print("wrote", out, "with", ms)
