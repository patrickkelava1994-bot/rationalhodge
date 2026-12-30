with open("hodge18.lean") as f:
    s = f.read()

old = """private def w1Step (e2 e3 e4 e5 : ℕ) (acc : W1Stats) (e0 : ℕ) : W1Stats :=
  let s25 := 2 * (e2 + e3 + e4 + e5)
  let e1 := (10 - (e0 + s25) % 10) % 10
  if e1 < 9 then
    let dw := e0 + e1 + s25
    let mC := maxMult4 e2 e3 e4 e5
    let isHor := (mC == 4) && (e0 == e1) && ((e0 + 5 - e2) % 5 == 0)
    { h40 := if dw == 0 then acc.h40 + 1 else acc.h40
      h31 := if dw == 10 then acc.h31 + 1 else acc.h31
      h22 := if dw == 20 then acc.h22 + 1 else acc.h22
      h13 := if dw == 30 then acc.h13 + 1 else acc.h13
      h04 := if dw == 40 then acc.h04 + 1 else acc.h04
      hor := if isHor then acc.hor + 1 else acc.hor
      cov := if mC ≤ 2 then acc.cov + 1 else acc.cov
      rem31 := if mC == 3 then acc.rem31 + 1 else acc.rem31
      rem4 := if mC == 4 && !isHor then acc.rem4 + 1 else acc.rem4
      rem4AllNe := acc.rem4AllNe && (!(mC == 4 && !isHor) || (e0 != e1)) }
  else acc

private def w1ScanE5 (e2 e3 e4 : ℕ) (acc : W1Stats) : W1Stats :=
  (List.range 4).foldl (fun a e5 => (List.range 9).foldl (w1Step e2 e3 e4 e5) a) acc

private def w1ScanE4 (e2 e3 : ℕ) (acc : W1Stats) : W1Stats :=
  (List.range 4).foldl (fun a e4 => w1ScanE5 e2 e3 e4 a) acc

private def w1ScanE3 (e2 : ℕ) (acc : W1Stats) : W1Stats :=
  (List.range 4).foldl (fun a e3 => w1ScanE4 e2 e3 a) acc

def wall1GhcScanStats : W1Stats :=
  (List.range 4).foldl (fun a e2 => w1ScanE3 e2 a) ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, true⟩"""

new = """private def addStats (a b : W1Stats) : W1Stats :=
  { h40 := a.h40 + b.h40
    h31 := a.h31 + b.h31
    h22 := a.h22 + b.h22
    h13 := a.h13 + b.h13
    h04 := a.h04 + b.h04
    hor := a.hor + b.hor
    cov := a.cov + b.cov
    rem31 := a.rem31 + b.rem31
    rem4 := a.rem4 + b.rem4
    rem4AllNe := a.rem4AllNe && b.rem4AllNe }

private def sum4Stats (f : ℕ → W1Stats) : W1Stats :=
  addStats (addStats (f 0) (f 1)) (addStats (f 2) (f 3))

private def sum9Stats (f : ℕ → W1Stats) : W1Stats :=
  addStats (addStats (sum4Stats f) (sum4Stats (fun k => f (k + 4)))) (f 8)

private def w1Single (e2 e3 e4 e5 e0 : ℕ) : W1Stats :=
  let s25 := 2 * (e2 + e3 + e4 + e5)
  let e1 := (10 - (e0 + s25) % 10) % 10
  if e1 < 9 then
    let dw := e0 + e1 + s25
    let mC := maxMult4 e2 e3 e4 e5
    let isHor := (mC == 4) && (e0 == e1) && ((e0 + 5 - e2) % 5 == 0)
    { h40 := if dw == 0 then 1 else 0
      h31 := if dw == 10 then 1 else 0
      h22 := if dw == 20 then 1 else 0
      h13 := if dw == 30 then 1 else 0
      h04 := if dw == 40 then 1 else 0
      hor := if isHor then 1 else 0
      cov := if mC ≤ 2 then 1 else 0
      rem31 := if mC == 3 then 1 else 0
      rem4 := if mC == 4 && !isHor then 1 else 0
      rem4AllNe := !(mC == 4 && !isHor) || (e0 != e1) }
  else ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, true⟩

def wall1GhcScanStats : W1Stats :=
  sum4Stats fun e2 => sum4Stats fun e3 => sum4Stats fun e4 =>
    sum4Stats fun e5 => sum9Stats (w1Single e2 e3 e4 e5)"""

assert old in s, "Scan block not found!"
with open("hodge18.lean", "w") as f:
    f.write(s.replace(old, new, 1))
print("Patched wall1GhcScanStats to shallow tree-sum cleanly.")
