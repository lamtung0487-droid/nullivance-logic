"""DR-0200: independent game search on a grid, with exact real reply cells."""
from functools import lru_cache
from itertools import product

# Units 1/32 for state and epsilon, 1/64 for replies.
ACTIONS = ("listen", "+", "-", "alpha", "theta")


def initial(delta):
    return frozenset(
        ((b, x), (0 if b else 32, x, 8-x if b else 8+x))
        for b in (False, True) for x in (0, *range(delta, 9))
    )


def step(state, action):
    _, a, t = state
    if action == "listen":
        return 16, a, t
    if action in ("alpha", "theta"):
        return 16, 0, 16
    s = min(8, abs(a + (8-t) if action == "+" else a - (8-t)))
    return 16, s, 8-s


def children(belief, action, eps):
    index = {"alpha": 1, "theta": 2}.get(action, 0)
    cuts = sorted({2*(s[index]+e) for _, s in belief for e in (-eps, eps)})
    replies = cuts + [(l+r)//2 for l, r in zip(cuts, cuts[1:])]
    for y in replies:
        child = frozenset((origin, step(s, action)) for origin, s in belief
                          if abs(2*s[index]-y) <= 2*eps)
        if child:
            yield child


def game(eps):
    @lru_cache(None)
    def win(belief, k, strong):
        if strong and len({s for _, s in belief}) != len(belief):
            return False
        if len({x == 0 for (_, x), _ in belief}) == 1:
            return True
        if k == 0:
            return False
        return any(all(win(child, k-1, strong and action not in ("alpha", "theta"))
                       for child in children(belief, action, eps)) for action in ACTIONS)
    return win


def main():
    total = 0
    differing = 0
    for eps in (*range(7), 8, 16):
        win = game(eps)
        for delta, k in product(range(1, 9), range(9)):
            belief = initial(delta)
            observed = tuple(win(belief, k, full) for full in (False, True))
            direct = k >= 1 and 2*eps < delta
            amplified = k >= 2 and 2*eps < min(8, 2**(k-2)*delta)
            expected = direct or amplified, direct
            if observed != expected:
                raise AssertionError((eps, delta, k, observed, expected))
            differing += observed[0] != observed[1]
            total += 1
        win.cache_clear()
    print(total, 'parameter triples;', total*2, 'decisions matched;',
          differing, 'Q possible without full retention')


if __name__ == "__main__":
    main()
