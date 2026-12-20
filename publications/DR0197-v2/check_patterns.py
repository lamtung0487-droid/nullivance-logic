# Exhaustive independent check on two atoms; Python 3, no dependencies.
V = range(16)
def mask(xs):
    return sum(1 << x for x in xs)
F = {mask(x for x in V if x >> i & 1) for i in range(4)}
while True:
    G = F | {a & b for a in F for b in F} | {a | b for a in F for b in F}
    if G == F: break
    F = G
def signature(s):
    return tuple((s & f == s, s & f == 0) for f in sorted(F))
seen = {}
exact = 0
for s in range(1, 1 << 16):
    lo, hi = 15, 0
    for x in V:
        if s >> x & 1:
            lo &= x
            hi |= x
    if (lo, hi) not in seen:
        box = mask(x for x in V if x & lo == lo and x | hi == hi)
        seen[lo, hi] = signature(box)
    same = signature(s) == seen[lo, hi]
    assert same == bool(s >> lo & s >> hi & 1)
    exact += same
print(len(F), len(seen), exact, 65535 - exact)
