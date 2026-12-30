with open("hodge21.lean") as f:
    s = f.read()

s = s.replace("  | zero =>\n      unfold A_red\n      simp [pochR]", "  | zero => unfold A_red; simp [pochR]", 1)
s = s.replace("  | zero =>\n      unfold A_red\n      simp [pochR]", "  | zero => unfold A_red; simp [pochR]", 1)

with open("hodge21.lean", "w") as f:
    f.write(s)
