with open("hodge20.lean") as f:
    s = f.read()

patches = [
    ("    · ext i j; simp; ring",
     "    · ext i j; simp"),
    ("  have hdiv : a = 4 * (a / 4) + a % 4 := (Int.ediv_add_emod a 4).symm",
     "  have hdiv : a = 4 * (a / 4) + a % 4 := by omega"),
    ("      have hl : (p ^ 2 + 2 * q ^ 2) % 8 = (p ^ 2 % 8 + 2 * (q ^ 2 % 8)) % 8 := by\n        rw [Int.add_emod, Int.mul_emod, show (2 : ℤ) % 8 = 2 by decide, Int.emod_emod]",
     "      have hl : (p ^ 2 + 2 * q ^ 2) % 8 = (p ^ 2 % 8 + 2 * (q ^ 2 % 8)) % 8 := by\n        set P : ℤ := p ^ 2; set Q : ℤ := q ^ 2; omega"),
]

for i, (o, n) in enumerate(patches, 1):
    assert o in s, f"Patch {i} not found!"
    s = s.replace(o, n, 1)

with open("hodge20.lean", "w") as f:
    f.write(s)
print("All 3 patches applied cleanly to hodge20.lean.")
