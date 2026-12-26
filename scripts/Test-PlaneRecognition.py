"""DR-0201: dyadic adversarial games and exact interval propagation.
No Lean output is read. Integers hold units of 1/(64 * UNIT)."""
from functools import cache
from itertools import product
from fractions import Fraction as F

DEPTH = 8
UNIT = 1 << (DEPTH+2)
TOP = 32 * UNIT


def gain(x):
    if x % 2:
        raise ArithmeticError("insufficient dyadic precision")
    return min(2*x, TOP//2 + x//2)


def interval(x, rho):
    return max(0, gain(x)-rho), min(TOP, gain(x)+rho)


def lower_game(delta, eps, rho):
    # A restricted process adversary drives the two possible amplitudes
    # as close as possible and coalesces them when their intervals intersect.
    levels = [(0, delta)]
    for _ in range(DEPTH):
        a, b = (interval(x, rho) for x in levels[-1])
        if a[1] < b[0]:
            nxt = a[1], b[0]
        else:
            nxt = b[0], b[0]
        if not all(l <= y <= h for y, (l, h) in zip(nxt, (a, b))):
            raise AssertionError((a, b, nxt))
        levels.append(nxt)

    @cache
    def game(states, n, fuel, retain):
        # state = original alpha bit, original displacement bit, current port map
        if retain:
            images = {(levels[n][a], levels[n][b]) for _, _, a, b in states}
            if len(images) != len(states):
                return False
        if len({x == 0 and y == 1 for x, y, _, _ in states}) == 1:
            return True
        if fuel == 0:
            return False
        for q in (0, 1):
            # At most two equal-radius closed intervals. Every reply subset
            # is contained in one generated at an endpoint.
            replies = {levels[n][s[2+q]] + e for s in states for e in (-eps, eps)}
            beliefs = set()
            for v in replies:
                child = tuple((x, y, b, a) if q else (x, y, a, b)
                              for x, y, a, b in states
                              if abs(levels[n][(a, b)[q]]-v) <= eps)
                beliefs.add(child)
            if all(game(c, n+1, fuel-1, retain) for c in beliefs):
                return True
        return False

    init = tuple((x, y, x, y) for x, y in product(range(2), repeat=2))
    return lambda k, full: game(init, 0, k, full)


def verify(delta, eps, rho):
    solve = lower_game(delta, eps, rho)
    low, high = (0, 0), (delta, TOP)
    readable = []
    for k in range(DEPTH+1):
        # Upper bound: two direct reads of distinct original coordinates at
        # disjoint-band times are sufficient. First true-port read swaps
        # the coordinates; false-port waiting reads do not.
        upper = len(readable) >= 2
        # A lower-game loss rules out every real policy. Agreement with the
        # sufficient test brackets the optimum, without enumerating real noise.
        if solve(k, False) != upper:
            raise AssertionError((delta, eps, rho, k, readable))
        if delta == TOP or rho == 0:
            if solve(k, True) != upper:
                raise AssertionError(("retention", delta, eps, rho, k))
        else:
            # Witness collision hidden in either unread coordinate.
            near = max(delta, TOP-rho)
            if not (near < TOP and interval(near, rho)[1] >= TOP):
                raise AssertionError(("alias", near, rho))
        if k < DEPTH:
            if low[1] + eps < high[0] - eps:
                readable.append(k)
            low, high = [(interval(a, rho)[0], interval(b, rho)[1])
                         for a, b in (low, high)]
    return readable


def mixed_example():
    # Direct forward images: monotone maps bound both coordinates on each
    # of the four initial rectangles. Ignore unused readings. No rounding.
    d, e, p, w = F(1, 16), F(1, 16), F(1, 64), F(1, 128)
    half = F(1, 2)

    def update(state, q, err):
        a, b = (min(2*x, F(1, 4)+x/2) for x in state)
        if q:
            a, b = b, a
        return tuple(min(half, max(0, (1-w)*x + w*y + err))
                     for x, y in ((a, b), (b, a)))

    for alpha, displacement in product((0, 1), repeat=2):
        lo = (d*alpha, d*displacement)
        hi = (half*alpha, half*displacement)
        for n, q in enumerate((0, 0, 1, 1)):
            if n >= 2:
                bit = displacement if n == 2 else alpha
                cut = [F(31, 256), F(51, 256)][n-2]
                if not (lo[q]-e > cut if bit else hi[q]+e <= cut):
                    raise AssertionError((alpha, displacement, n, lo, hi, cut))
            lo, hi = update(lo, q, -p), update(hi, q, p)
    # Radius 3/256 is contained in the actual mixed successors.
    if lower_game(4*UNIT, 4*UNIT, 3*UNIT//4)(3, False):
        raise AssertionError("inner adversary did not rule out three queries")
    print("mixed example: four initial rectangles pass; three queries excluded")


if __name__ == "__main__":
    mixed_example()
    count = 0
    for d, e, p in product((1, 2, 4, 8, 16, 24, 32),
                           (0, 1, 2, 4, 8, 12, 16), (0, 1, 2, 4, 8, 16)):
        good = verify(d*UNIT, e*UNIT, p*UNIT)
        count += 1
        if (d, e, p) in ((4, 4, 1), (4, 4, 2), (32, 8, 8), (32, 8, 4)):
            print((d, e, p), "in units of 1/64; clear zero-based times:", good)
    print(count, "configurations;", count*(DEPTH+1), "budget comparisons passed")
