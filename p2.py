with open("hodge22.lean") as f:
    s = f.read()

s = s.replace("unfold sigW antiSigW", "unfold antiSigW sigW")
s = s.replace("ring_nf", "ring")

with open("hodge22.lean", "w") as f:
    f.write(s)
