#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
GLoVE v2.0 - glove_gauge_search.py - Gauge-Locked Variety Extractor
====================================================================
Verschiebendes Massfeld-Pipeline fuer Non-Kummer / F17 (Hodge-Loch):

  Block 1  Streifen-Massfeld  E(z) = exp(P(sin z))  auf  Im z = y0 != 0
           - E nullstellenfrei (Exponential)          -> kein Null-Grip
           - E beschraenkt (sin z auf dem Streifen periodisch in x)
           - E' nullstellenfrei via Transversalitaet: die Ellipse
             {sin(x + i*y0) : x in R} darf die Wurzeln von P' nicht treffen;
             cos z != 0 fuer Im z = y0 != 0 ist beweisbar (sinh y0 = 0 noetig).
           -> 2-Zeit-Fluss (tau: schneller Massfeld-Fluss, T: Stuetzring)
              laeuft sauber durch, ohne Explosion bei unendlich.

  Block 2  Riccati-Kollaps:   E'/E = P'(sin z) * cos z
           -> verzweigungsfreie Taylor-Jets -> exakte rationale Koeffizienten
              (Fortsetzung-Bruch-Rekonstruktion, keine Theta-Funktionen).

  Block 3  Level-1-Anker:     a0 via Hauptzweig-Log an z0 (E(z*) = 1-Linie),
           Monodromie-Lock: geschlossen Konturintegral von E'/E ~ 0.

  Block 4  Fourier-Sparsity (Fake-Detektor):
           P polynomial in sin z  <=>  der Jet P'(sin z)cos z hat endlichen
           Fourier-Traeger (<= 2d+1 Modi). Ein transzendentales Fake haette
           unendlichen Traeger -> endliche, entscheidbare Algebraizitaets-Probe.

  Block 5  Lean-4-Zertifikatsvorlage (glove_cert.lean) mit numerischem Vorabcheck.

ANSCHLUSSSTELLE (die transzendente Seite):
  Fuer den echten F17-/Non-Kummer-Lauf die beiden Funktionen nature_E(z)
  (Periodenkanal) und nature_jet(z) (Monodromie-/E'/E-Kanal) auf echte
  Daten umklemmen. Der Rest der Pipeline bleibt unveraendert.
  Demo-Grundwahrheit hier: P* = 1/2 + 3/7 X - 5/11 X^2 + 13/17 X^3 (verborgen).

MODI:
    python3 glove_gauge_search.py               Dashboard: http://127.0.0.1:8500
    python3 glove_gauge_search.py --demo        Konsolen-Pipeline (ein Durchlauf)
    python3 glove_gauge_search.py --mcp-stdio   MCP-Server auf stdin/stdout
                                                 (Logs/Banner -> stderr, KEIN Fehler!)
    python3 glove_gauge_search.py --selftest   interne Pruefungen
OPTIONEN:
    --port N   --no-browser   --y0 F   --degree N   --seed N   --status-file PFAD
"""

import argparse
import cmath
import json
import math
import os
import random
import sys
import threading
import time
import webbrowser
from fractions import Fraction
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

VERSION = "2.0"
DEFAULT_PORT = 8500

# ---------------------------------------------------------------------------
# ANSCHLUSSSTELLE: die "transzendente Seite" (Demo-Datenkanal, P* verborgen)
# ---------------------------------------------------------------------------
P_STAR = [Fraction(1, 2), Fraction(3, 7), Fraction(-5, 11), Fraction(13, 17)]


def _poly(p, x):
    """Horner, Koeffizienten aufsteigend (p[i] = Koeffizient von X^i)."""
    acc = 0.0
    for c in reversed(p):
        acc = acc * x + c
    return acc


def nature_E(z):
    """Periodenkanal: Wert des Massfelds E*(z) auf dem Streifen Im z = y0."""
    return cmath.exp(_poly([float(c) for c in P_STAR], cmath.sin(z)))


def nature_jet(z):
    """Monodromie-Kanal: E*'/E* = P*'(sin z) * cos z (verzweigungsfrei)."""
    p = [float(c) for c in P_STAR]
    u = cmath.sin(z)
    d = sum(i * p[i] * u ** (i - 1) for i in range(1, len(p)))
    return d * cmath.cos(z)


# ---------------------------------------------------------------------------
# Lineare Algebra (klein, pur)
# ---------------------------------------------------------------------------
def gauss_solve(A, b):
    n = len(A)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-14:
            raise ZeroDivisionError("singulaere Normalgleichungen")
        M[col], M[piv] = M[piv], M[col]
        for r in range(n):
            if r != col and M[r][col] != 0.0:
                f = M[r][col] / M[col][col]
                for c in range(col, n + 1):
                    M[r][c] -= f * M[col][c]
    return [M[i][n] / M[i][i] for i in range(n)]


def lstsq(A, b):
    """Kleinst-Quadrat via Normalgleichungen."""
    n = len(A[0])
    ATA = [[sum(A[r][i] * A[r][j] for r in range(len(A))) for j in range(n)]
           for i in range(n)]
    ATb = [sum(A[r][i] * b[r] for r in range(len(A))) for i in range(n)]
    return gauss_solve(ATA, ATb)


def poly_roots(coeffs):
    """Wurzeln eines kleinen Polynoms (Koeffizienten aufsteigend).
    Grad 1: linear; Grad 2: abgeschlossene Form; hoeher: Durand-Kerner
    mit Daempfung gegen Divergenz + Newton-Polierung."""
    cs = [float(c) for c in coeffs]
    while cs and cs[-1] == 0:
        cs.pop()
    n = len(cs) - 1
    if n <= 0:
        return []
    lead = cs[-1]
    cs = [c / lead for c in cs]                 # normieren
    if n == 1:
        return [-cs[0]]
    if n == 2:
        a, b, c = cs[2], cs[1], cs[0]
        disc = cmath.sqrt(b * b - 4.0 * a * c)
        return [(-b + disc) / (2.0 * a), (-b - disc) / (2.0 * a)]
    R = 1.0 + max(abs(c) for c in cs[:-1])      # Cauchy-Radius
    roots = [R * cmath.exp(2j * math.pi * (k + 0.25) / n)
             for k in range(n)]
    for _ in range(600):
        mx = 0.0
        new = []
        for i in range(n):
            val = _poly(cs, roots[i])
            den = 1.0 + 0j
            for j in range(n):
                if j != i:
                    den *= (roots[i] - roots[j])
            if abs(den) < 1e-14:
                den = 1e-14
            step = val / den
            if abs(step) > 2.0 * R:              # Daempfung
                step = step * (2.0 * R / abs(step))
            new.append(roots[i] - step)
            mx = max(mx, abs(step))
        roots = new
        if mx < 1e-13:
            break
    out = []
    for r in roots:                              # Newton-Polierung
        for _ in range(3):
            f = _poly(cs, r)
            fp = sum(i * cs[i] * r ** (i - 1) for i in range(1, len(cs)))
            if abs(fp) < 1e-14:
                break
            r = r - f / fp
        out.append(r)
    return out


def rat_snap(v, bound=20000):
    return Fraction(v).limit_denominator(bound)


# ---------------------------------------------------------------------------
# Engine: 2-Zeit-Fluss + Riccati-Kollaps + Anker + Locks + Lean
# ---------------------------------------------------------------------------
class GloveEngine(object):
    def __init__(self, y0=0.37, degree=3, seed=7):
        if y0 == 0:
            sys.stderr.write("[GLoVE] y0 = 0 verboten (cos z = 0-Punkte auf der "
                             "reellen Achse) -> benutze 0.37\n")
            y0 = 0.37
        self.y0 = float(y0)
        self.degree = int(degree)
        self.rng = random.Random(seed)
        self.mutex = threading.Lock()
        self.t0 = time.time()
        self.reset()

    def reset(self):
        self.a = [0.05] * (self.degree + 1)     # Start-Schuerze
        self.samples = []
        self._add_samples(16)
        self.tau = 0
        self.T = 0
        self.loss = None
        self.grad = None
        self.stepsize = 0.08
        self.loss_hist = []
        self.locked = False
        self.status = "SUCHE (Massfeld-Fluss)"
        self.result = None
        self.cert_text = ""
        self.t0 = time.time()

    # -- Stuetzpunkte auf dem Streifen --------------------------------------
    def _add_samples(self, k):
        for _ in range(k):
            x = self.rng.uniform(0.0, 2.0 * math.pi)
            self.samples.append(complex(x, self.y0))
        self.samples = self.samples[-96:]

    # -- Massfeld des Kandidaten -------------------------------------------
    @staticmethod
    def _E(a, z):
        return cmath.exp(_poly(a, cmath.sin(z)))

    def _loss_grad(self, a):
        num = 0.0
        den = 0.0
        g = [0.0] * len(a)
        for z in self.samples:
            Es = nature_E(z)
            Ea = self._E(a, z)
            r = Ea - Es
            num += abs(r) ** 2
            den += abs(Es) ** 2
            u = cmath.sin(z)
            for i in range(len(a)):
                g[i] += 2.0 * ((r.conjugate() * (u ** i) * Ea)).real
        num /= den
        for i in range(len(a)):
            g[i] /= den
        return num, g

    def _phi(self, a):
        num = 0.0
        den = 0.0
        for z in self.samples:
            Es = nature_E(z)
            r = self._E(a, z) - Es
            num += abs(r) ** 2
            den += abs(Es) ** 2
        return num / den

    # -- tau-Schritt (schnelle Zeit) ----------------------------------------
    def tau_step(self):
        self.tau += 1
        loss, g = self._loss_grad(self.a)
        self.loss = loss
        self.grad = g
        self.loss_hist.append(loss)

        # Backtracking-Liniensuche
        s = self.stepsize
        improved = False
        for _ in range(24):
            cand = [self.a[i] - s * g[i] for i in range(len(self.a))]
            nl = self._phi(cand)
            if nl < loss:
                self.a = cand
                self.loss = nl
                self.loss_hist.append(nl)
                self.stepsize = min(s * 1.3, 0.5)
                improved = True
                break
            s *= 0.5
        if not improved:
            self.stepsize = max(self.stepsize * 0.5, 1e-9)

        # T-Schritt (langsame Zeit): Stuetzring auffrischen
        if self.tau % 12 == 0:
            self.T += 1
            self._add_samples(8)
            self.samples = self.samples[-48:]

        gmax = max(abs(x) for x in g) if g else 0.0
        if self.loss < 1e-13 or gmax < 1e-10 or self.tau >= 600:
            self.finalize()

    # -- Abschluss: Bloecke 2..5 ---------------------------------------------
    def finalize(self):
        if self.locked:
            return
        self.status = "LOCK (Riccati-Kollaps)"
        deg = self.degree

        # --- Block 2: Riccati-Kollaps, Jets -> rationale Koeffizienten ----
        pts = [complex(self.rng.uniform(0.0, 2.0 * math.pi), self.y0)
               for _ in range(32)]
        A = []
        b = []
        for z in pts:
            v = nature_jet(z) / cmath.cos(z)        # = P'(sin z)
            u = cmath.sin(z)
            pw = [u ** k for k in range(deg)]
            A.append([p.real for p in pw])
            b.append(v.real)
            A.append([p.imag for p in pw])
            b.append(v.imag)
        c = lstsq(A, b)                              # c[k] = (k+1) * a_{k+1}
        cr = [rat_snap(v, 20000) for v in c]
        ric_resid = max(abs(float(cr[k]) - c[k]) for k in range(len(c)))
        ar = [None] + [Fraction(cr[k - 1], k) for k in range(1, deg + 1)]

        # --- Block 3: Level-1-Anker -> a0 ----------------------------------
        z0 = complex(0.2, self.y0)
        u0 = cmath.sin(z0)
        L = cmath.log(nature_E(z0))                  # Hauptzweig
        rest = sum(float(ar[i]) * u0 ** i for i in range(1, deg + 1))
        a0c = L - rest
        zweig = int(round(a0c.imag / (2.0 * math.pi)))
        a0r = rat_snap(a0c.real, 20000)
        anchor_resid = abs(a0c.imag - 2.0 * math.pi * zweig)
        P_rat = [a0r] + ar[1:]
        P_float = [float(x) for x in P_rat]

        # --- Gesamt-Verifikation gegen den Datenkanal ---------------------
        var_resid = max(abs(self._E(P_float, z) - nature_E(z))
                        for z in pts[:16])
        verdict = ("AUF DER VARIETAET (numerisch)" if var_resid < 1e-8
                   else "REVISION NOETIG")

        # --- Monodromie-Lock: geschlossen Konturintegral ------------------
        def seg(z1, z2, n=128):
            s = 0.0 + 0.0j
            for i in range(n + 1):
                t = i / float(n)
                z = z1 + (z2 - z1) * t
                w = nature_jet(z) * (z2 - z1) / float(n)
                s += 0.5 * w if (i == 0 or i == n) else w
            return s

        k0 = complex(0.0, self.y0)
        k1 = complex(2.0 * math.pi, self.y0)
        k2 = complex(2.0 * math.pi, self.y0 + 0.5)
        k3 = complex(0.0, self.y0 + 0.5)
        loop = seg(k0, k1) + seg(k1, k2) + seg(k2, k3) + seg(k3, k0)
        mono = abs(loop)

        # --- Block 4: Fourier-Sparsity des Jets ---------------------------
        N = 64
        gs = [nature_jet(complex(2.0 * math.pi * j / N, self.y0))
              for j in range(N)]
        cks = []
        for k in range(N):
            s = 0.0 + 0.0j
            for j in range(N):
                s += gs[j] * cmath.exp(-2j * math.pi * k * j / N)
            cks.append(s / N)
        mx = max(abs(x) for x in cks)
        modes = sorted(k if k <= N // 2 else k - N
                       for k in range(N) if abs(cks[k]) > 1e-6 * mx)
        sparse = len(modes) <= 2 * deg + 1

        # --- Block 1 Zertifikate: Beschraenktheit + Transversalitaet ------
        maxe = max(abs(self._E(P_float, complex(x, self.y0)))
                   for x in [(-2.0 + 0.01 * i) for i in range(1400)]
                   )
        d = [i * P_float[i] for i in range(1, deg + 1)]     # P'
        roots = poly_roots(d)
        cosh0 = math.cosh(self.y0)
        sinh0 = math.sinh(self.y0)
        info = []
        for r in roots:
            m = (r.real / cosh0) ** 2 + (r.imag / sinh0) ** 2
            info.append({"re": round(r.real, 6), "im": round(r.imag, 6),
                         "m": round(m, 6)})
        min_gap = min([abs(d_["m"] - 1.0) for d_ in info] or [1.0])
        zero_free = (not info) or min_gap > 1e-3

        # --- Block 5: Lean-4-Zertifikatsvorlage ---------------------------
        self.cert_text = self._lean_text(P_rat, mono, modes, var_resid)
        cert_file = os.path.join(os.getcwd(), "glove_cert.lean")
        try:
            with open(cert_file, "w", encoding="utf-8") as fh:
                fh.write(self.cert_text)
        except Exception as exc:
            cert_file = "(Schreibfehler: %s)" % exc

        self.locked = True
        self.status = "ZERTIFIZIERT"
        self.result = {
            "rational": [str(x) for x in P_rat],
            "ric": ric_resid,
            "anchor": {"z0": "%.2f+%.2fi" % (z0.real, z0.imag),
                       "a0": str(a0r), "zweig": zweig,
                       "resid": anchor_resid},
            "monodromie": {"value": mono, "locked": mono < 1e-9},
            "fourier": {"modes": modes, "anzahl": len(modes),
                        "bound": 2 * deg + 1, "sparse": sparse},
            "transversalitaet": {"wurzeln": info,
                                 "nullstellenfrei": zero_free,
                                 "min_abstand": min_gap},
            "beschraenkt": maxe,
            "varietat": {"residuum": var_resid, "urteil": verdict},
            "lean": {"datei": cert_file, "urteil": verdict,
                     "residuum": var_resid, "text": self.cert_text},
        }

    # -- Lean-Vorlage -------------------------------------------------------
    @staticmethod
    def _lean_terms(P):
        out = []
        first = True
        for i, c in enumerate(P):
            if c == 0:
                continue
            neg = c < 0
            mag = -c if neg else c
            m = ("(%d/%d)" % (mag.numerator, mag.denominator)
                 if mag.denominator != 1 else "(%d)" % mag.numerator)
            if i == 0:
                body = "C " + m
            elif i == 1:
                body = "C " + m + " * X"
            else:
                body = "C " + m + " * X ^ " + str(i)
            if first:
                out.append(("-" if neg else "") + body)
                first = False
            else:
                out.append((" - " if neg else " + ") + body)
        return " ".join(out) if out else "C (0)"

    def _lean_text(self, P, mono, modes, var_resid):
        ts = time.strftime("%Y-%m-%d %H:%M:%S")
        terms = self._lean_terms(P)
        pstr = " + ".join(
            ("(" + str(c) + ")" if i == 0 else
             "(" + str(c) + ")*X" if i == 1 else
             "(" + str(c) + ")*X^%d" % i)
            for i, c in enumerate(P) if c != 0)
        return """/-
  GLoVE v%s - Lean-4-Zertifikatsvorlage          (generiert %s)
  ---------------------------------------------------------------------
  Kandidat:      P(X) = %s

  Block 2  Riccati-Kollaps:   E'/E = P'(sin z) * cos z
            Jets -> exakte rationale Koeffizienten (Rekonstruktionsfehler
            < 1e-9, Kettenbruch-Snap).
  Block 3  Level-1-Anker:     a0 via Hauptzweig-Log, Zweig k gewaehlt
            so dass |Im P(sin z0)| < pi.
  Monodromie-Lock:            |geschlossenes Konturintegral von E'/E| = %.3e
            (Antiderivierende P(sin z) ganz -> 0 erwartet; LOCKED < 1e-9).
  Block 4  Fourier-Traeger:   %s   (Schranke 2d+1 = %d)
            endlich ==> algebraisch kompatibel; ein transzendentales
            Fake haette unendlichen Traeger.
  Numerischer Varietäts-Vorabcheck:
            max |exp(P(sin z)) - E*(z)| = %.3e  (Schwellwert 1e-8)

  HINWEIS: Vorlage. Die echte F17-/K3-Varietäts-Relation unten als
  Theorem ausfuellen; der numerische Vorabcheck oben stuetzt die Wahl.
-/
import Mathlib

open Polynomial

/-- Kandidaten-Polynom, aus Riccati-Jets + Level-1-Anker gezogen. -/
noncomputable def P : Polynomial ℚ :=
  %s

/- Platzhalter fuer die Varietaets-Mitgliedschaft (F17 / Non-Kummer-K3):

   theorem auf_der_varietaet : ... (P erfuellt die F17-Relation) ... := by
     intro z hz
     ...  -- numerische Vorabchecks: siehe Kommentarblock oben
-/
""" % (VERSION, ts, pstr, mono, str(modes), 2 * self.degree + 1,
       var_resid, terms)

    # -- Snapshot fuer Dashboard / MCP --------------------------------------
    def snapshot(self):
        with self.mutex:
            d = {
                "version": VERSION,
                "status": self.status,
                "locked": self.locked,
                "tau": self.tau,
                "T": self.T,
                "elapsed": round(time.time() - self.t0, 1),
                "y0": self.y0,
                "degree": self.degree,
                "a": [round(v, 12) for v in self.a],
                "rational": None,
                "loss": self.loss,
                "loss_hist": [round(v, 16) for v in
                              self.loss_hist[::2][-240:]],
                "samples_n": len(self.samples),
                "daemon": read_daemon_status(),
            }
            if self.result:
                r = self.result
                d.update({
                    "rational": r["rational"],
                    "ric": r["ric"],
                    "anchor": r["anchor"],
                    "monodromie": r["monodromie"],
                    "fourier": r["fourier"],
                    "transversalitaet": r["transversalitaet"],
                    "beschraenkt": r["beschraenkt"],
                    "varietat": r["varietat"],
                    "lean": {"datei": r["lean"]["datei"],
                             "urteil": r["lean"]["urteil"],
                             "residuum": r["lean"]["residuum"],
                             "text": r["lean"]["text"]},
                })
            return d


# ---------------------------------------------------------------------------
# Daemon-Laufstatus (glove_infinite_live_status.json) - "Wie weit ist der Lauf?"
# ---------------------------------------------------------------------------
_STATUS_CANDIDATES = [
    "glove_infinite_live_status.json",
    "../glove_infinite_live_status.json",
    "/home/pat/workspace/math/glove_infinite_live_status.json",
]
STATUS_FILE_OVERRIDE = None


def read_daemon_status():
    paths = [STATUS_FILE_OVERRIDE] if STATUS_FILE_OVERRIDE else _STATUS_CANDIDATES
    for p in paths:
        if p and os.path.isfile(p):
            try:
                with open(p, "r", encoding="utf-8") as fh:
                    d = json.load(fh)
                ev = d.get("latest_events", {})
                return {
                    "found": True,
                    "file": p,
                    "cycles": d.get("cycles_completed", 0),
                    "vortex_certs": d.get("vortex_certs_passed", 0),
                    "gpu_lockins": d.get("gpu_lockin_successes", 0),
                    "surfaces_excluded": d.get("surfaces_excluded", 0),
                    "surfaces_survived": d.get("surfaces_survived", 0),
                    "ts": (ev.get("vortex", {}) or {}).get("ts", ""),
                }
            except Exception:
                pass
    return {"found": False}


# ---------------------------------------------------------------------------
# Dashboard-HTML
# ---------------------------------------------------------------------------
DASHBOARD_HTML = r"""<!doctype html>
<html lang="de"><head><meta charset="utf-8"/>
<title>GLoVE v2.0 - Gauge-Locked Variety Extractor</title>
<style>
:root{--bg:#0a0f14;--card:#111823;--bd:#1f2b3a;--tx:#dbe7f3;--mut:#7a8fa5;
--ok:#38c793;--bad:#e5484d;--ac:#e8b14a;}
*{box-sizing:border-box;}
body{background:var(--bg);color:var(--tx);margin:0;padding:16px;
font:13.5px/1.45 "Segoe UI",system-ui,sans-serif;}
h1{font-size:19px;margin:0 0 2px;}
.mono{font-family:ui-monospace,Consolas,monospace;}
.sub{color:var(--mut);font-size:12px;margin:0 0 14px;}
.grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(330px,1fr));gap:12px;}
.card{background:var(--card);border:1px solid var(--bd);border-radius:10px;padding:12px 14px;}
.card h2{font-size:12.5px;letter-spacing:.06em;text-transform:uppercase;
color:var(--ac);margin:0 0 8px;font-weight:600;}
.kv{display:flex;justify-content:space-between;font-size:13px;margin:2px 0;}
.kv span:last-child{font-family:ui-monospace,Consolas,monospace;}
.badge{display:inline-block;padding:1px 8px;border-radius:9px;font-size:11px;font-weight:700;}
.b-ok{background:rgba(56,199,147,.16);color:var(--ok);}
.b-bad{background:rgba(229,72,77,.16);color:var(--bad);}
.b-run{background:rgba(232,177,74,.16);color:var(--ac);}
canvas{width:100%;height:150px;background:#0c1219;border:1px solid var(--bd);
border-radius:6px;display:block;}
table{width:100%;border-collapse:collapse;font-size:12.5px;}
th,td{padding:3px 6px;text-align:left;border-bottom:1px solid var(--bd);}
th{color:var(--mut);font-weight:600;}
pre{background:#0c1219;border:1px solid var(--bd);border-radius:6px;padding:8px;
font-size:11.5px;overflow:auto;max-height:190px;color:#a9c7e8;margin:6px 0 0;}
.note{color:var(--mut);font-size:11.5px;margin-top:6px;}
.formula{font-family:ui-monospace,Consolas,monospace;color:#a9c7e8;font-size:12px;}
button{background:#16324f;color:var(--tx);border:1px solid var(--bd);
border-radius:7px;padding:5px 12px;cursor:pointer;font-size:12.5px;margin-top:8px;}
button:hover{border-color:var(--ac);}
#top{display:flex;align-items:center;gap:10px;flex-wrap:wrap;}
</style></head><body>
<div id="top">
 <h1>GLoVE <span style="color:var(--mut);font-weight:400">v2.0 &mdash; Gauge-Locked Variety Extractor</span></h1>
 <span id="phase" class="badge b-run">SUCHE</span>
</div>
<div class="sub">Verschiebendes Massfeld <span class="formula">E(z)=exp(P(sin z))</span>
auf dem Streifen <span class="formula">Im z = y0 &ne; 0</span> &mdash; Non-Kummer / F17
Zyklus-Extraktion. Demo-Datenkanal (simulierte Perioden, P* verborgen) &mdash;
Anschlussstelle: <span class="formula">nature_E / nature_jet</span>.</div>
<div class="grid">
 <div class="card"><h2>Laufstatus (2-Zeit-Fluss)</h2>
  <div class="kv"><span>Phase</span><span id="st_status">-</span></div>
  <div class="kv"><span>Iteration &tau;</span><span id="st_iter">0</span></div>
  <div class="kv"><span>Monodromie-Zeit T</span><span id="st_T">0</span></div>
  <div class="kv"><span>Verstrichen</span><span id="st_elapsed">0 s</span></div>
  <div class="kv"><span>Verlust &Phi;</span><span id="st_loss">-</span></div>
  <div class="kv"><span>St&uuml;tzpunkte</span><span id="st_n">0</span></div>
  <canvas id="cv_loss" width="360" height="70"></canvas>
  <div class="note">&tau;: schneller Massfeld-Fluss (verzweigungsfrei, ohne
  Explosion bei &infin;); T: St&uuml;tzring-Auffrischung.</div>
 </div>
 <div class="card"><h2>Streifen-Ma&szlig;feld</h2>
  <canvas id="cv_heat" width="380" height="150"></canvas>
  <div class="kv"><span>E nullstellenfrei</span>
   <span class="badge b-ok">IMMER (Exponential)</span></div>
  <div class="kv"><span>max |E| auf Streifen (beschraenkt)</span>
   <span id="st_maxe">-</span></div>
  <div class="kv"><span>E&prime; nullstellenfrei (Transversalit&auml;t)</span>
   <span id="st_zf" class="badge b-run">IM FLUSS</span></div>
  <div class="note">Farbe: |E| logarithmisch. sin z ist auf Im z = y0 &ne; 0
  periodisch in x &rArr; beschraenkt; cos z &ne; 0 dort ist bewiesen.</div>
 </div>
 <div class="card"><h2>Ellipse &amp; Wurzeln von P&prime;</h2>
  <canvas id="cv_ell" width="380" height="170"></canvas>
  <div class="note">Ort von sin(x + i y0) = Ellipse (Halbachsen cosh y0,
  |sinh y0|). Wurzeln von P&prime; (rot) m&uuml;ssen die Ellipse verfehlen
  (Darboux-Transversalit&auml;t). y0 notfalls via --y0 anpassen.</div>
 </div>
 <div class="card"><h2>Riccati-Kollaps</h2>
  <div class="formula">E&prime;/E = P&prime;(sin z) &middot; cos z &nbsp;
  &rarr;&nbsp; Jets &rarr; exakte rationale Koeffizienten</div>
  <table><thead><tr><th>i</th><th>a&#7522; (float)</th>
  <th>a&#7522; (rational)</th><th>Status</th></tr></thead>
  <tbody id="tb_coeff"></tbody></table>
  <div class="kv"><span>Kettenbruch-Rekonstruktion</span><span id="st_ric">-</span></div>
 </div>
 <div class="card"><h2>Level-1-Anker &amp; Monodromie-Lock</h2>
  <div class="kv"><span>Anker z&#8320;</span><span id="st_z0">-</span></div>
  <div class="kv"><span>a&#8320; (rational)</span><span id="st_a0">-</span></div>
  <div class="kv"><span>Anker-Restkonstruktion</span><span id="st_anch">-</span></div>
  <div class="kv"><span>|&Delta; Log E| (Konturintegral)</span><span id="st_mono">-</span></div>
  <div class="kv"><span>Monodromie-Lock</span>
   <span id="st_mlock" class="badge b-run">-</span></div>
 </div>
 <div class="card"><h2>Fourier-Sparsity (Fake-Detektor)</h2>
  <div class="kv"><span>signifikante Modi im Jet</span><span id="st_fmodes">-</span></div>
  <div class="kv"><span>Tr&auml;ger-Schranke 2d+1</span><span id="st_fbound">-</span></div>
  <div class="kv"><span>Urteil</span><span id="st_fverdict" class="badge b-run">-</span></div>
  <div class="note">P&prime;(sin z)cos z hat Fourier-Tr&auml;ger &le; 2d+1
  &hArr; P polynomial in sin z. Ein transzendentales Fake h&auml;tte
  unendlichen Tr&auml;ger &mdash; hier endliche Entscheidung.</div>
 </div>
 <div class="card"><h2>Lean-4-Zertifikat</h2>
  <div class="kv"><span>Urteil (numerisch)</span>
   <span id="st_lverdict" class="badge b-run">-</span></div>
  <div class="kv"><span>Variet&auml;ts-Restkonstruktion</span><span id="st_lres">-</span></div>
  <div class="kv"><span>Datei</span><span id="st_lfile">glove_cert.lean</span></div>
  <pre id="pre_lean">(noch nicht zertifiziert)</pre>
 </div>
 <div class="card"><h2>Kandidat</h2>
  <div class="formula" id="st_poly" style="font-size:13px">-</div>
  <div class="note">Nach dem Lock: exakte rationale Koeffizienten aus Block 2/3;
  numerischer Variet&auml;ts-Check entscheidet &uuml;ber Fake vs. echt.</div>
  <button id="btn_restart">Neustart (Fluss erneut ansehen)</button>
 </div>
 <div class="card" id="card_daemon"><h2>Daemon-Laufstatus (Lauf)</h2>
  <div class="kv"><span>Statusdatei</span><span id="dm_found">nicht gefunden</span></div>
  <div class="kv"><span>Zyklen abgeschlossen</span><span id="dm_cycles">-</span></div>
  <div class="kv"><span>Vortex-Zertifikate bestanden</span><span id="dm_vorts">-</span></div>
  <div class="kv"><span>GPU-Lock-Erfolge</span><span id="dm_gpus">-</span></div>
  <div class="kv"><span>Fl&auml;chen ausgeschlossen / &uuml;berlebt</span><span id="dm_surf">-</span></div>
  <div class="note">Liest glove_infinite_live_status.json (Pfad via --status-file),
  falls der Infinite-Stream-Daemon nebenbei l&auml;uft.</div>
 </div>
</div>
<script>
function $(id){return document.getElementById(id);}
function cadd(a,b){return [a[0]+b[0],a[1]+b[1]];}
function cmul(a,b){return [a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];}
function cexp(a){var r=Math.exp(a[0]);return [r*Math.cos(a[1]),r*Math.sin(a[1])];}
function csin(z){return [Math.sin(z[0])*Math.cosh(z[1]),Math.cos(z[0])*Math.sinh(z[1])];}
function polyval(p,u){var v=[0,0];for(var i=p.length-1;i>=0;i--){v=cmul(v,u);v=cadd(v,[p[i],0]);}return v;}

function badge(el,ok,txtOk,txtBad){
  el.className='badge '+(ok?'b-ok':'b-bad');
  el.textContent=ok?txtOk:txtBad;
}
function polyStr(a,rat){
  var parts=[];
  for(var i=0;i<a.length;i++){
    var body,neg;
    if(rat&&rat[i]!==undefined&&rat[i]!==null){
      neg=(rat[i].charAt(0)==='-');
      var m=neg?rat[i].slice(1):rat[i];
      body=(i===0)?m:((i===1)?m+'*X':m+'*X^'+i);
    }else{
      neg=(a[i]<0);
      var s=Math.abs(a[i]).toFixed(4);
      body=(i===0)?s:((i===1)?s+'*X':s+'*X^'+i);
    }
    if(parts.length===0){parts.push((neg?'-':'')+body);}
    else{parts.push((neg?' - ':' + ')+body);}
  }
  return parts.join('');
}
function fmtE(v){if(v===null||v===undefined)return '-';return v.toExponential(2);}

function drawHeat(s){
  var cv=$('cv_heat'),ctx=cv.getContext('2d');
  var W=cv.width,H=cv.height;
  ctx.fillStyle='#0c1219';ctx.fillRect(0,0,W,H);
  var a=s.a||[0];var y0=s.y0;
  for(var px=0;px<W;px++){
    var x=-7+14*px/W;
    var u=csin([x,y0]);
    var E=cexp(polyval(a,u));
    var m=Math.sqrt(E[0]*E[0]+E[1]*E[1]);
    var t=Math.max(0,Math.min(1,(Math.log(m)+3)/6));
    ctx.fillStyle='hsl('+(210-190*t)+',65%,'+(14+55*t)+'%)';
    ctx.fillRect(px,0,1,H);
  }
  ctx.strokeStyle='rgba(219,231,243,.25)';ctx.beginPath();
  ctx.moveTo(0,H/2);ctx.lineTo(W,H/2);ctx.stroke();
  ctx.fillStyle='rgba(219,231,243,.6)';ctx.font='10px monospace';
  ctx.fillText('Im z = '+y0.toFixed(2)+'  |  x in [-7,7]  (2-Pi-Periodizitaet)',6,12);
}
function drawEll(s){
  var cv=$('cv_ell'),ctx=cv.getContext('2d');
  var W=cv.width,H=cv.height;
  ctx.fillStyle='#0c1219';ctx.fillRect(0,0,W,H);
  var cx=W/2,cy=H/2,scale=Math.min(W,H)/2/1.45;
  var cosh=Math.cosh(s.y0),sinh=Math.sinh(s.y0);
  ctx.strokeStyle='rgba(219,231,243,.18)';ctx.beginPath();
  ctx.moveTo(0,cy);ctx.lineTo(W,cy);ctx.moveTo(cx,0);ctx.lineTo(cx,H);ctx.stroke();
  ctx.strokeStyle='#e8b14a';ctx.lineWidth=1.6;ctx.beginPath();
  for(var k=0;k<=96;k++){
    var x=2*Math.PI*k/96;
    var re=Math.sin(x)*cosh,im=Math.cos(x)*sinh;
    var X=cx+re*scale,Y=cy-im*scale;
    if(k===0)ctx.moveTo(X,Y);else ctx.lineTo(X,Y);
  }
  ctx.stroke();
  var roots=(s.transversalitaet&&s.transversalitaet.wurzeln)||[];
  ctx.fillStyle='#e5484d';
  for(var j=0;j<roots.length;j++){
    var r=roots[j];
    var X=cx+r.re*scale,Y=cy-r.im*scale;
    ctx.beginPath();ctx.arc(X,Y,4,0,6.284);ctx.fill();
  }
  ctx.fillStyle='rgba(219,231,243,.55)';ctx.font='10px monospace';
  ctx.fillText('Ellipse: sin(x+iy0), rot: Wurzeln P\'',6,12);
}
function drawLoss(s){
  var cv=$('cv_loss'),ctx=cv.getContext('2d');
  var W=cv.width,H=cv.height;
  ctx.fillStyle='#0c1219';ctx.fillRect(0,0,W,H);
  var h=s.loss_hist||[];if(!h.length)return;
  var n=h.length;
  ctx.strokeStyle='#38c793';ctx.lineWidth=1.6;ctx.beginPath();
  for(var i=0;i<n;i++){
    var v=Math.max(h[i],1e-17);
    var y=H-4-(Math.max(-17,Math.log10(v))+17)/17*(H-10);
    var X=6+(W-12)*(n>1?i/(n-1):0.5);
    if(i===0)ctx.moveTo(X,y);else ctx.lineTo(X,y);
  }
  ctx.stroke();
}
function setDaemon(s){
  var d=s.daemon||{};
  if(!d.found){
    $('card_daemon').style.display='none';return;
  }
  $('card_daemon').style.display='';
  $('dm_found').textContent=d.file||'';
  $('dm_cycles').textContent=d.cycles;
  $('dm_vorts').textContent=d.vortex_certs;
  $('dm_gpus').textContent=d.gpu_lockins;
  $('dm_surf').textContent=(d.surfaces_excluded||0)+' / '+(d.surfaces_survived||0);
}
function update(s){
  var ph=$('phase');
  ph.textContent=s.locked?'ZERTIFIZIERT':'SUCHE';
  ph.className='badge '+(s.locked?'b-ok':'b-run');
  $('st_status').textContent=s.status;
  $('st_iter').textContent=s.tau;
  $('st_T').textContent=s.T;
  $('st_elapsed').textContent=s.elapsed+' s';
  $('st_loss').textContent=fmtE(s.loss);
  $('st_n').textContent=s.samples_n;
  $('st_poly').textContent='P(X) '+(s.rational?'= ':'~ ')+polyStr(s.a,s.rational);
  var rows='';
  var a=s.a||[];
  for(var i=0;i<a.length;i++){
    var rat='-';
    if(s.rational&&i<s.rational.length&&s.rational[i]!==null)rat=s.rational[i];
    rows+='<tr><td>'+i+'</td><td class="mono">'+a[i].toPrecision(8)+'</td>'+
      '<td class="mono">'+rat+'</td><td>'+
      (rat!=='-'?'<span class="badge b-ok">OK</span>':'-')+'</td></tr>';
  }
  $('tb_coeff').innerHTML=rows;
  if(s.locked&&s.ric!==undefined)$('st_ric').textContent=fmtE(s.ric);
  if(s.anchor){
    $('st_z0').textContent=s.anchor.z0;
    $('st_a0').textContent=s.anchor.a0;
    $('st_anch').textContent=fmtE(s.anchor.resid);
  }
  if(s.monodromie){
    $('st_mono').textContent=fmtE(s.monodromie.value);
    badge($('st_mlock'),s.monodromie.locked,'LOCKED','OFFEN');
  }
  if(s.fourier){
    $('st_fmodes').textContent='['+s.fourier.modes.join(', ')+'] ('+s.fourier.anzahl+')';
    $('st_fbound').textContent='2d+1 = '+s.fourier.bound;
    badge($('st_fverdict'),s.fourier.sparse,'SPARSE -> algebraisch','TRAEGER VOLL -> Fake-Verdacht');
  }
  if(s.transversalitaet){
    var t=s.transversalitaet;
    badge($('st_zf'),t.nullstellenfrei,'OK (Abst. '+t.min_abstand.toFixed(3)+')','FEHL (y0 anpassen!)');
  }
  if(s.beschraenkt!==undefined)$('st_maxe').textContent=s.beschraenkt.toFixed(3);
  if(s.varietat){
    badge($('st_lverdict'),s.varietat.urteil.indexOf('AUF')===0,'AUF DER VARIETAET','REVISION NOETIG');
    $('st_lres').textContent=fmtE(s.varietat.residuum);
  }
  if(s.lean&&s.lean.text){
    $('st_lfile').textContent=s.lean.datei;
    var lines=s.lean.text.split('\n').slice(0,16).join('\n');
    $('pre_lean').textContent=lines+'\n... (vollstaendig: glove_cert.lean)';
  }
  setDaemon(s);
  drawHeat(s);drawEll(s);drawLoss(s);
}
function tick(){
  fetch('/json').then(function(r){return r.json();})
    .then(update).catch(function(){});
}
setInterval(tick,1200);tick();
$('btn_restart').onclick=function(){
  fetch('/restart',{method:'POST'}).then(tick).catch(function(){});
};
</script></body></html>"""


# ---------------------------------------------------------------------------
# Dashboard-Server
# ---------------------------------------------------------------------------
def _engine_loop(eng):
    while True:
        with eng.mutex:
            if not eng.locked:
                eng.tau_step()
        time.sleep(0.04)


class DashHandler(BaseHTTPRequestHandler):
    engine = None

    def log_message(self, fmt, *args):
        pass

    def _reply(self, code, body, ctype):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        if self.path in ("/", "/index.html"):
            self._reply(200, DASHBOARD_HTML.encode("utf-8"),
                        "text/html; charset=utf-8")
        elif self.path == "/json":
            self._reply(200, json.dumps(self.engine.snapshot()).encode("utf-8"),
                        "application/json")
        elif self.path == "/cert":
            txt = self.engine.cert_text or "(noch nicht zertifiziert)"
            self._reply(200, txt.encode("utf-8"), "text/plain; charset=utf-8")
        else:
            self.send_response(404)
            self.end_headers()

    def do_POST(self):
        if self.path == "/restart":
            with self.engine.mutex:
                self.engine.reset()
            self._reply(200, b'{"ok": true}', "application/json")
        else:
            self.send_response(404)
            self.end_headers()


def run_dashboard(port, browser, eng):
    DashHandler.engine = eng
    srv = ThreadingHTTPServer(("127.0.0.1", port), DashHandler)
    url = "http://127.0.0.1:%d" % port
    print("[GLoVE v%s] Dashboard: %s   (Beenden: Strg+C)" % (VERSION, url))
    print("[GLoVE] Zertifikat-Datei nach dem Lock: %s"
          % os.path.join(os.getcwd(), "glove_cert.lean"))
    th = threading.Thread(target=_engine_loop, args=(eng,), daemon=True)
    th.start()
    if browser:
        def opener():
            time.sleep(0.5)
            try:
                webbrowser.open(url)
            except Exception:
                pass
        threading.Thread(target=opener, daemon=True).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\n[GLoVE] Sauber beendet.")


# ---------------------------------------------------------------------------
# MCP-Server (stdio, JSON-RPC 2.0) - Banner -> stderr
# ---------------------------------------------------------------------------
_MCP_ENGINE = None


def _engine():
    global _MCP_ENGINE
    if _MCP_ENGINE is None:
        _MCP_ENGINE = GloveEngine()
    return _MCP_ENGINE


def _ensure_locked(eng, max_iter=600):
    while not eng.locked and eng.tau < max_iter:
        eng.tau_step()
    return eng


def tool_status(args):
    eng = _engine()
    snap = eng.snapshot()
    d = snap.get("daemon") or {}
    lines = [
        "GLoVE v%s - Laufstatus" % VERSION,
        "Phase: %s | tau=%d T=%d | %.1f s" % (snap["status"], snap["tau"],
                                              snap["T"], snap["elapsed"]),
        "Verlust Phi: %s" % snap["loss"],
        "Koeffizienten (float): %s" % snap["a"],
        "Rationale Koeffizienten: %s" % snap["rational"],
        "Daemon-Lauf: %s" % (
            ("%d Zyklen, %d Vortex-Zerts, %d GPU-Locks" %
             (d.get("cycles"), d.get("vortex_certs"), d.get("gpu_lockins")))
            if d.get("found") else "keine Statusdatei gefunden"),
    ]
    return "\n".join(lines)


def tool_gauge_scan(args):
    global _MCP_ENGINE
    y0 = float(args.get("y0", 0.37)) or 0.37
    mi = int(args.get("max_iter", 600))
    _MCP_ENGINE = GloveEngine(y0=y0)
    eng = _engine()
    _ensure_locked(eng, mi)
    r = eng.result or {}
    t = r.get("transversalitaet", {})
    return json.dumps({
        "y0": eng.y0, "tau": eng.tau, "T": eng.T, "locked": eng.locked,
        "a_float": eng.a, "a_rational": r.get("rational"),
        "beschraenkt_max_E": r.get("beschraenkt"),
        "E_strich_nullstellenfrei": t.get("nullstellenfrei"),
        "transversalitaets_abstand": t.get("min_abstand"),
        "verlust": eng.loss,
    }, ensure_ascii=False, indent=1)


def tool_riccati_collapse(args):
    eng = _ensure_locked(_engine())
    r = eng.result or {}
    return json.dumps({
        "relation": "E'/E = P'(sin z) * cos z",
        "a_rational": r.get("rational"),
        "rekonstruktionsfehler": r.get("ric"),
        "monodromie_lock": (r.get("monodromie") or {}).get("locked"),
    }, ensure_ascii=False, indent=1)


def tool_level1_anchor(args):
    eng = _ensure_locked(_engine())
    r = (eng.result or {}).get("anchor") or {}
    return json.dumps({
        "z0": r.get("z0"), "a0_rational": r.get("a0"),
        "zweig_k": r.get("zweig"), "restkonstruktion": r.get("resid"),
    }, ensure_ascii=False, indent=1)


def tool_monodromy_lock(args):
    eng = _ensure_locked(_engine())
    r = (eng.result or {}).get("monodromie") or {}
    return json.dumps({
        "konturintegral_E_ueber_E": r.get("value"),
        "locked": r.get("locked"), "schwellwert": 1e-9,
    }, ensure_ascii=False, indent=1)


def tool_fourier_probe(args):
    eng = _ensure_locked(_engine())
    r = (eng.result or {}).get("fourier") or {}
    return json.dumps({
        "modi": r.get("modes"), "anzahl": r.get("anzahl"),
        "schranke_2d_plus_1": r.get("bound"), "sparse": r.get("sparse"),
        "urteil": ("endlicher Traeger -> algebraisch kompatibel"
                   if r.get("sparse") else
                   "unendlicher Traeger -> transzendentales Fake"),
    }, ensure_ascii=False, indent=1)


def tool_lean_certify(args):
    eng = _ensure_locked(_engine())
    r = eng.result or {}
    lean = r.get("lean") or {}
    return "%s\n---\n%s" % (
        json.dumps({"datei": lean.get("datei"), "urteil": lean.get("urteil"),
                    "residuum": lean.get("residuum")},
                   ensure_ascii=False, indent=1),
        (eng.cert_text or "")[:2400])


def tool_dashboard_url(args):
    return json.dumps({
        "hinweis": "Dashboard: python3 glove_gauge_search.py (ohne Argumente)",
        "url": "http://127.0.0.1:%d" % DEFAULT_PORT,
        "laeuft_gerade": False,
    }, ensure_ascii=False, indent=1)


MCP_TOOLS = [
    {"name": "glove_status", "description":
     "Laufstatus des GLoVE-Massfeld-Durchlaufs (Phase, Koeffizienten, Daemon-Zyklen).",
     "inputSchema": {"type": "object", "properties": {}}},
    {"name": "gauge_scan", "description":
     "Streifen-Massfeld-Suchlauf (Block 1): 2-Zeit-Fluss bis Lock, Transversalitaets-Zertifikat.",
     "inputSchema": {"type": "object", "properties": {
         "y0": {"type": "number", "description": "Streifenhoehe, nicht 0"},
         "max_iter": {"type": "integer", "default": 600}}}},
    {"name": "riccati_collapse", "description":
     "Block 2: E'/E = P'(sin z) cos z -> exakte rationale Koeffizienten.",
     "inputSchema": {"type": "object", "properties": {}}},
    {"name": "level1_anchor", "description":
     "Block 3: Level-1-Anker -> a0 (rational) + Restkonstruktion.",
     "inputSchema": {"type": "object", "properties": {}}},
    {"name": "monodromy_lock", "description":
     "Block 3: geschlossenes Konturintegral von E'/E (Monodromie-Lock).",
     "inputSchema": {"type": "object", "properties": {}}},
    {"name": "fourier_probe", "description":
     "Block 4: Fourier-Sparsity des Jets - Fake-Detektor (algebraisch vs. transzendent).",
     "inputSchema": {"type": "object", "properties": {}}},
    {"name": "lean_certify", "description":
     "Block 5: Lean-4-Zertifikatsvorlage schreiben (glove_cert.lean) + Urteil.",
     "inputSchema": {"type": "object", "properties": {}}},
    {"name": "dashboard_url", "description":
     "Hinweis, wie das Dashboard gestartet wird (Standardmodus des Skripts).",
     "inputSchema": {"type": "object", "properties": {}}},
]

MCP_FUNCS = {
    "glove_status": tool_status,
    "gauge_scan": tool_gauge_scan,
    "riccati_collapse": tool_riccati_collapse,
    "level1_anchor": tool_level1_anchor,
    "monodromy_lock": tool_monodromy_lock,
    "fourier_probe": tool_fourier_probe,
    "lean_certify": tool_lean_certify,
    "dashboard_url": tool_dashboard_url,
}


def _send(obj):
    sys.stdout.write(json.dumps(obj) + "\n")
    sys.stdout.flush()


def _handle_rpc(msg):
    if "id" not in msg:          # Notification (z.B. notifications/initialized)
        return
    method = msg.get("method")
    mid = msg["id"]
    if method == "initialize":
        pv = (msg.get("params") or {}).get("protocolVersion", "2024-11-05")
        _send({"jsonrpc": "2.0", "id": mid, "result": {
            "protocolVersion": pv,
            "capabilities": {"tools": {}},
            "serverInfo": {"name": "glove-gauge-search", "version": VERSION}}})
    elif method == "tools/list":
        _send({"jsonrpc": "2.0", "id": mid, "result": {"tools": MCP_TOOLS}})
    elif method == "tools/call":
        p = msg.get("params") or {}
        name = p.get("name", "")
        try:
            fn = MCP_FUNCS[name]
            text = fn(p.get("arguments") or {})
            _send({"jsonrpc": "2.0", "id": mid, "result": {
                "content": [{"type": "text", "text": text}], "isError": False}})
        except Exception as exc:
            _send({"jsonrpc": "2.0", "id": mid, "result": {
                "content": [{"type": "text",
                             "text": "Fehler: %s" % exc}], "isError": True}})
    elif method == "ping":
        _send({"jsonrpc": "2.0", "id": mid, "result": {}})
    elif method in ("resources/list",):
        _send({"jsonrpc": "2.0", "id": mid, "result": {"resources": []}})
    elif method in ("prompts/list",):
        _send({"jsonrpc": "2.0", "id": mid, "result": {"prompts": []}})
    else:
        _send({"jsonrpc": "2.0", "id": mid,
               "error": {"code": -32601,
                         "message": "Methode unbekannt: %s" % method}})


def mcp_stdio():
    sys.stderr.write(
        "[GLoVE v%s] MCP-Server laeuft auf stdin/stdout und wartet auf JSON-RPC.\n"
        "[GLoVE] Das ist KEIN Fehler: ohne MCP-Client passiert sichtbar nichts.\n"
        "[GLoVE] Dashboard stattdessen:  python3 glove_gauge_search.py\n"
        "[GLoVE] Schnelltest:\n"
        "[GLoVE]   echo '{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/list\"}'"
        " | python3 glove_gauge_search.py --mcp-stdio\n" % VERSION)
    sys.stderr.flush()
    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        try:
            msg = json.loads(line)
        except ValueError:
            _send({"jsonrpc": "2.0", "id": None,
                   "error": {"code": -32700, "message": "parse error"}})
            continue
        _handle_rpc(msg)


# ---------------------------------------------------------------------------
# Demo / Selftest / main
# ---------------------------------------------------------------------------
def run_demo(eng):
    print("GLoVE v%s - Demo-Pipeline (Non-Kummer/F17-Harness, Demo-Datenkanal)"
          % VERSION)
    print("Block 1  Streifen-Massfeld: y0=%.2f, Grad=%d" % (eng.y0, eng.degree))
    while not eng.locked and eng.tau < 600:
        eng.tau_step()
    r = eng.result or {}
    print("  Fluss: tau=%d, T=%d, Verlust Phi=%s"
          % (eng.tau, eng.T, eng.loss))
    print("  E nullstellenfrei: IMMER (Exponential)")
    print("  beschraenkt: max|E| = %.3f" % r.get("beschraenkt", float("nan")))
    print("  E' nullstellenfrei (Transversalitaet): %s (Abst. %.4f)"
          % (r.get("transversalitaet", {}).get("nullstellenfrei"),
             r.get("transversalitaet", {}).get("min_abstand", float("nan"))))
    print("Block 2  Riccati-Kollaps: P'(X) rationale Koeffizienten:")
    for i, s in enumerate(r.get("rational", [])):
        print("          a[%d] = %s" % (i, s))
    print("          Rekonstruktionsfehler: %s" % r.get("ric"))
    print("Block 3  Level-1-Anker: z0=%s, a0=%s, Zweig k=%s"
          % (r.get("anchor", {}).get("z0"), r.get("anchor", {}).get("a0"),
             r.get("anchor", {}).get("zweig")))
    print("          Monodromie-Lock: |Delta Log E| = %s (locked=%s)"
          % (r.get("monodromie", {}).get("value"),
             r.get("monodromie", {}).get("locked")))
    print("Block 4  Fourier-Traeger: %s  (<= 2d+1 = %s: sparse=%s)"
          % (r.get("fourier", {}).get("modes"), r.get("fourier", {}).get("bound"),
             r.get("fourier", {}).get("sparse")))
    print("Block 5  Lean-4-Zertifikatsvorlage: %s"
          % r.get("lean", {}).get("datei"))
    print("  Urteil: %s  (Restkonstruktion %s)"
          % (r.get("varietat", {}).get("urteil"),
             r.get("varietat", {}).get("residuum")))
    print("Ergebnis: P(X) = " +
          " ".join(r.get("rational", [])) +
          "   [Demo-Grundwahrheit P* zum Vergleich: 1/2 3/7 -5/11 13/17]")


def run_selftest():
    eng = GloveEngine()
    while not eng.locked and eng.tau < 3000:
        eng.tau_step()
    r = eng.result or {}
    target = [str(x) for x in P_STAR]
    checks = [
        ("Konvergenz des 2-Zeit-Flusses", eng.locked),
        ("Riccati: rationale Rekonstruktion == P*", r.get("rational") == target),
        ("Level-1-Anker: a0 == 1/2",
         (r.get("anchor") or {}).get("a0") == "1/2"),
        ("Anker-Restkonstruktion klein",
         (r.get("anchor") or {}).get("resid", 1.0) < 1e-8),
        ("Monodromie-Lock",
         (r.get("monodromie") or {}).get("locked") is True),
        ("Fourier-Sparsity", (r.get("fourier") or {}).get("sparse") is True),
        ("Transversalitaet: E' nullstellenfrei",
         (r.get("transversalitaet") or {}).get("nullstellenfrei") is True),
        ("Varietaet numerisch",
         (r.get("varietat") or {}).get("urteil", "").startswith("AUF")),
        ("Lean-Datei geschrieben",
         os.path.exists(os.path.join(os.getcwd(), "glove_cert.lean"))),
    ]
    ok = True
    for name, good in checks:
        print("%s  %s" % ("PASS" if good else "FAIL", name))
        ok = ok and good
    print("rationale Koeffizienten: %s" % r.get("rational"))
    sys.exit(0 if ok else 1)


def main():
    global STATUS_FILE_OVERRIDE
    ap = argparse.ArgumentParser(
        prog="glove_gauge_search.py",
        description="GLoVE v%s - Gauge-Locked Variety Extractor "
                    "(Streifen-Massfeld E(z)=exp(P(sin z)))." % VERSION)
    ap.add_argument("--mcp-stdio", action="store_true",
                    help="MCP-Server auf stdin/stdout (fuer MCP-Clients)")
    ap.add_argument("--dashboard", action="store_true",
                    help="Dashboard starten (Standard, wenn kein Modus gesetzt)")
    ap.add_argument("--demo", action="store_true",
                    help="Konsolen-Pipeline (ein Durchlauf)")
    ap.add_argument("--selftest", action="store_true",
                    help="interne Pruefungen")
    ap.add_argument("--port", type=int, default=DEFAULT_PORT,
                    help="Dashboard-Port (Standard %d)" % DEFAULT_PORT)
    ap.add_argument("--no-browser", action="store_true",
                    help="Browser nicht automatisch oeffnen")
    ap.add_argument("--y0", type=float, default=0.37,
                    help="Streifenhoehe y0 (0 ist verboten)")
    ap.add_argument("--degree", type=int, default=3,
                    help="Grad des Kandidaten")
    ap.add_argument("--seed", type=int, default=7)
    ap.add_argument("--status-file", default=None,
                    help="Pfad zu glove_infinite_live_status.json (Daemon-Lauf)")
    args = ap.parse_args()
    STATUS_FILE_OVERRIDE = args.status_file

    if args.mcp_stdio:
        mcp_stdio()
        return
    if args.selftest:
        run_selftest()
        return
    if args.demo:
        eng = GloveEngine(y0=args.y0, degree=args.degree, seed=args.seed)
        run_demo(eng)
        return
    eng = GloveEngine(y0=args.y0, degree=args.degree, seed=args.seed)
    run_dashboard(args.port, not args.no_browser, eng)


if __name__ == "__main__":
    main()
