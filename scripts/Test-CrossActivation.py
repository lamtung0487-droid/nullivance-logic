"""DR-0199: compare finite real-response games to the two hitting times."""
from functools import cache
from itertools import product

# Values are multiples of 1/16. Keep the true INITIAL Q in the last slot.
HALF = 8
LAWS = (
    lambda x: 0,
    lambda x: min(HALF, x),
    lambda x: min(HALF, x * 2),
    lambda x: min(HALF, x * 4),
    lambda x: min(HALF, x // 2),
    lambda x: min(5, x + 1) if x else 0,
    lambda x: HALF if x >= 3 else 0,
)


def beliefs(delta):
    states = set()
    for x in (0, delta, HALF):
        for d in (1, HALF, -HALF):
            states.add((0, x, HALF - d, x == 0))
        for sign in (-1, 1):
            states.add((16, 0, HALF + sign * x, x != 0))
    return frozenset(states)


def branches(b, q, eps, f, g):
    """Closed intervals: every endpoint and one point in each open cell."""
    cuts = sorted({2 * (s[q] + e) for s in b for e in (-eps, eps)})
    probes = cuts + [(x+y)//2 for x, y in zip(cuts, cuts[1:])]

    def step(s):
        _, a, t, label = s
        if q == 0:
            return HALF, f(a), HALF - g(abs(t-HALF)), label
        return HALF, 0, HALF, label

    for y in probes:
        next_b = frozenset(step(s) for s in b if abs(2*s[q] - y) <= 2*eps)
        if next_b:
            yield next_b


def check(delta, eps, f, g):
    @cache
    def win(b, k):
        if len({s[3] for s in b}) == 1:
            return True
        return k > 0 and any(
            all(win(c, k-1) for c in branches(b, q, eps, f, g))
            for q in range(3)
        )

    def first(law):
        x = delta
        seen = set()
        while x not in seen:
            seen.add(x)
            x = law(x)
            if x > 2 * eps:
                return len(seen) + 1
        return float('inf')

    bound = max(first(f), first(g))
    b = beliefs(delta)
    for k in range(9):
        if win(b, k) != (k >= bound):
            raise AssertionError((delta, eps, LAWS.index(f), LAWS.index(g), k, bound))
    win.cache_clear()


if __name__ == '__main__':
    count = 0
    for case in product(range(1, 9), (0, 1, 2, 3, 4, 8), LAWS, LAWS):
        check(*case)
        count += 1
    print(count, 'games;', count*9, 'budget comparisons passed')
