with open("hodge18.lean") as f:
    s = f.read()

old = """structure W1Stats where
  h40 : ℕ; h31 : ℕ; h22 : ℕ; h13 : ℕ; h04 : ℕ
  hor : ℕ; cov : ℕ; rem31 : ℕ; rem4 : ℕ; rem4AllNe : Bool
  deriving DecidableEq"""

new = """structure W1Stats where
  h40 : ℕ
  h31 : ℕ
  h22 : ℕ
  h13 : ℕ
  h04 : ℕ
  hor : ℕ
  cov : ℕ
  rem31 : ℕ
  rem4 : ℕ
  rem4AllNe : Bool
  deriving DecidableEq"""

assert old in s, "W1Stats block not found!"
with open("hodge18.lean", "w") as f:
    f.write(s.replace(old, new, 1))
print("Patched W1Stats cleanly.")
