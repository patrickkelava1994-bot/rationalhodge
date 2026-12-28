# Extending the symmetry-broken polygamma certificates — where it helps

Answer to: *"what if we extend the symmetry broken polygamma certificates — see if
that helps anywhere."* Built and verified against rationalhodge-main(36), including the
QCR white paper (`QCR_Polygamma_Independent_Research_White_Paper.md-2.pdf`), the sigmoid
root-isolation certificates, and the Fermat census lane.

---

## 0. What I built this session (all verified, script + data delivered)

**`dirichlet_polygamma_anchors.py`** — the general-denominator extension of the QCR
sextic results, with a full verification lane. Everything below was checked at 50–80
digit precision:

**QCR reproduction (their claims, independently confirmed):**
- Theorem 1 (antisymmetric collinearity D15 = (2^s+1)·D24): max error **5.5e-76**
  over s ∈ {2,3,4,5,6,7, 2.5}.
- Two-generator reduction of the five sextic anchors: exact to **1.7e-80** (s=2) and
  **3.0e-80** (s=3), via descent + multiplication + duality with *exact* coefficients.
- QCRE05 mechanism: 16-term forward ladder + optimally-truncated sign-controlled
  Bernoulli tail reaches **1.19e-44** worst-case on all five trigamma anchors
  (the bar was 2^-44 = 5.68e-14; the observed error matches the e^{-2πy} optimal-
  truncation prediction at y ≈ 16.2).

**The extension (new, verified at every census degree 3–53):**
- **(A) Descent** (the "symmetry breaking"/residue-class partition): non-unit anchors
  reduce to proper divisors — exact.
- **(B) Character duality**: Σ_p χ(p)·Hs(p/m) = m^s·L(s,χ) for every Dirichlet
  character — verified against the *polygamma codepath* (independent of mp.zeta).
- **(C) Orthogonality inversion** of anchors on the unit group — verified.
- **(D) Imprimitive cleanup**: L(s, χ mod m) = L(s, χ*)·∏(1−χ*(q)/q^s) — verified;
  imprimitive characters add no generators over Q̄.
- **(E) Parity structure**: at integer order s, the anchor space
  V_m(s) = span_Q̄{Hs(p/m)} has dimension **1 + #parity-mismatched primitive
  characters of conductor dividing m** (the 1 is the shared π^s direction; the rest
  are Clausen-type generators). PSLQ probes found no spurious relations.

**`dirichlet_anchor_table.json`** — for every Fermat census degree m ∈ {3..53}: the
conductor/parity census of primitive characters, the anchor-space dimension at s=2
(trigamma — the order the QCR ladders certify), and the exact finite Clausen-generator
work list. Spot rows:

| m | dim V_m(2) | Clausen generators (conductor; real/complex) |
|---|---|---|
| 6 | **2** | 3 (real) — *the QCR two-generator case, reproduced* |
| 8 | 3 | 4 (= Catalan G), 8 |
| 12 | 3 | 3, 4 |
| 24 | 5 | 3, 4, 8, 24 |
| 33 | 11 | 3, 11 (×5), 33 (×4) |
| 50 | 11 | 5 (×2), 25 (×8) |
| 53 | 27 | 53 (×26) |

## 1. Where the extension genuinely helps

**(a) The period-derivative certificate layer for Fermat — the main win.**
The QCR paper's eq. (34) is the right observation: ∂^{k+1} log B(α,β)/∂α^{k+1} =
ψ^{(k)}(α) − ψ^{(k)}(α+β). Fermat fourfold eigenspace periods are beta/gamma products
at rational lattice points a_i/m, so **every period derivative is a finite rational
combination of polygamma anchors at p/m** — and by the table above, those anchors live
in a space of dimension dim V_m(2)+O(1), with an *explicit finite generator list per
degree*. Practical consequence: to give the Fermat period lane certified dyadic
enclosures at degree m, you do **not** need to certify ~m·φ(m) raw anchor values — you
need enclosures of the listed Clausen generators (e.g., 2 at m=6, 5 at m=24, 11 at
m=50), plus π² and elementary log/cot terms from Gauss digamma. The QCR
ladder + sign-controlled Bernoulli machinery applies verbatim per generator. That is a
work-list reduction of roughly two orders of magnitude at composite degrees, and it is
*degree-indexed* — exactly the shape their WST witness pipeline consumes.

**(b) The sextic replay lane (X_6^4, the known case).** The anchor dimension at m=6 is
2 (confirmed), and descent covers the divisors 3 and 2. So the entire analytic-
certificate arithmetic for the rank-1751 sextic replay sits in a 2-generator space —
their existing ladders already suffice; the extension proves no additional generators
are hiding at the divisors.

**(c) The Belyi / Taylor-Hermite-Padé bridge (X_27 wall-3).** The j(w) = 16(w+27)²/w
reconstruction (tail residual 6.72e-70) and the mirror-map coefficients
u_mir(q) = q + 120q² + 4140q³ + 166720q⁴ − 6012210q⁵ are period-derivative objects.
The generator table + ladder enclosures is what upgrades that floating-point match into
a dyadic enclosure chain with certificate graphs — same "representation / transformation
/ authority" separation their pipeline already enforces. (m=27 has dim 10; the work is
finite and bounded.)

## 2. Where it does NOT help (be honest about this)

- **The character census.** Closed through m = 53 by pure discrete combinatorics
  (certificates are multisets and units). Polygamma objects are the wrong type —
  no extension of them can add or remove a `checkCert` certificate. The census lane's
  remaining work is: kernel verification of the landed Lean, deeper degree sweeps, and
  the T1–T5 targets in PROOF_APPROACHES.md.
- **The GHC threefold lane.** Same situation: finite character combinatorics.
- **The geometric bridge.** The QCR white paper's own §11.2 is exactly right, and the
  extension does not change it: eq. (34) "does not establish that any QCR symbol,
  geometric period, or cohomology class is realized by the specific ladder family."
  The missing arrow (genuine cycle-class realization, Chow-to-Betti) is untouched.
  Extending the analytic layer makes the *evidence* about periods more rigorous; it
  does not construct cycles.

**Bottom line:** extend them — but spend the extension on the period lane, not the
census lane. The delivered table is the complete, verified work list for that spend.

## 3. The sigmoid side (symmetry-broken sigmoid certificates)

The sigmoid certificates (e.g. `cert_sigmoid_nd_siegert_aesz_*`) certify two kinds of
content: `by ring`/`linear_combination` algebraic identities (Wronskian laws, conifold
splittings) and argument-principle root isolation for P(z) = f₁(z) on the strip
(|Im z| < π, dyadic boxes, Darboux transversality — per the Conformal Complex Sigmoid
paper). Extending the symmetry-broken family (parity-broken logistic gauges, two-sigmoid
systems) strengthens the *same* analytic layer: it widens the class of root-isolation
and identity certificates available for the Belyi/CY3 lanes. It likewise does not touch
the census or the bridge. Same bottom line as §2.

## 4. On the "seashell dimensional mechanic" (chat question: does the proof need it)

Short answer: **no current obligation needs a new dimensional mechanic** — but the
intuition has recognizable rigorous cousins, and two of them are already load-bearing
in this program:

- *"Rotate around the axis and the object looks the same, but new structure appears in
  depth as you move inward"* is the shape of **monodromy of a cyclic cover**: go around
  the base once and you return to the same base point on a *different sheet*. The
  program's `ascent`/`descent` transport (x_i ↦ x_i^d, X_66 → X_33) is exactly this —
  and it is precisely what closed degree 33. The "door always behind the wall" is a
  fair poetic description of classes visible only after passing to the cover.
- *"The derivative of the seashell is a flat plane section"* is the shape of
  **Lefschetz hyperplane sections / pencils** — slicing a fibration is how one reduces
  statements about X to statements about lower-dimensional pieces. Also already in the
  calculus (`surface` certificates are exactly (1,1) classes on the surface slice).
- A surface invariant under a screw motion (a literal seashell/helicoid) has a
  2-dimensional orbit space — that is an ordinary quotient, not a new kind of space.

So: the eldritch geometry is fun, and the monodromy/cover version of it is real and
already pulling weight. But nothing in the open stack (cycle-class realization;
kernel verification; deeper census) gets finished faster by formalizing a new
non-Euclidean mechanic. If that lane is ever formalized for its own sake, the honest
framing is: helicoid/screw-symmetry quotients and cyclic-cover monodromy — both are
standard mathematics, and the Lean side would gain no new proof power from them here.

## 5. Status ledger (unchanged obligations)

1. **Kernel verification is still the open box task**: per the repo's own NOTICE.txt,
   the landed Lean (`FermatFourfoldHodgeNext_50.lean`, `..._WST_augmented.lean`,
   `FermatFourfoldHodgeNext_32.lean`, the degree-33 overlay) has **not been compiled**
   in that environment. Every `#print axioms` receipt is still owed.
2. The census lane (m = 54–100 even, odd 55–199 as an independent check of Jumagulov,
   prime squares 121/169/289) is queued per RUNBOOK.md.
3. The period lane now has its verified generator work list (this delivery).

## 6. Files

| File | What |
|---|---|
| `dirichlet_polygamma_anchors.py` | the verified general-denominator extension engine (QCR reproductions + census sweep 3–53) |
| `dirichlet_anchor_table.json` | per-degree primitive-character census, anchor dimensions, Clausen generator work lists |
| `POLYGAMMA_EXTENSION_ASSESSMENT.md` | this memo |
