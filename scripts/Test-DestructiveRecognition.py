"""DR-0198 finite cross-check, standard library only. Units are eighths.
No discretization of observation noise: branch at each interval endpoint and
in every open cell between successive endpoints (doubled integer coordinates).
This is a diagnostic, not part of the Lean proof or a verification of Python.
"""
from functools import lru_cache
from itertools import product

TAG, POWER, SHAPE = range(3)
ACTIONS = (TAG, POWER, SHAPE)
HALF = 4


def erase(s, a):
    t, p, q = s
    return (HALF, p, q) if a == TAG else (t, 0, HALF)


def branches(worlds, action, eps):
    ends = sorted({s[action] + d for _, s in worlds for d in (-eps, eps)})
    samples = [2 * x for x in ends] + [x + y for x, y in zip(ends, ends[1:])]
    return {frozenset((label, erase(s, action)) for label, s in worlds
                      if abs(z - 2 * s[action]) <= 2 * eps)
            for z in samples} - {frozenset()}


@lru_cache(None)
def search(worlds, eps, k, fixed=None):
    if len({label for label, _ in worlds}) <= 1:
        return True
    if k == 0:
        return False
    acts = ACTIONS if fixed is None else fixed[:1]
    tail = None if fixed is None else fixed[1:]
    return any(all(search(child, eps, k - 1, tail)
                   for child in branches(worlds, a, eps)) for a in acts)


def separate(worlds, eps):
    # Independent criterion: a controller fails iff a bad power pair
    # and a bad shape pair can both be live at one common tag value.
    bad = {POWER: [], SHAPE: []}
    for b, x in worlds:
        for c, y in worlds:
            if b and not c:
                for a in bad:
                    if abs(x[a] - y[a]) <= 2 * eps:
                        bad[a].append((x[TAG], y[TAG]))
    return not any(max(u + v) - min(u + v) <= 2 * eps
                   for u in bad[POWER] for v in bad[SHAPE])


def main():
    # Positive intensity is fixed to zero. Tuples: theta+, alpha-, theta-.
    states = list(product((0, 8), (0, 2), (2, HALF)))
    trials = 0
    for eps in (0, 1, 2, 4):
        for labels in product((None, False, True), repeat=len(states)):
            w = frozenset((b, s) for b, s in zip(labels, states) if b is not None)
            if not w:
                continue
            expected = separate(w, eps)
            for k in (2, 3):
                if search(w, eps, k) != expected:
                    raise AssertionError((w, eps, k))
            trials += 1
        search.cache_clear()
    print("arbitrary priors/labels/noise cases, depths 2 and 3:", trials)
    runs = 0
    for delta in (1, 2, 3, 4):
        # Independent subfamily with both obstructions to a fixed schedule.
        prior = ((0, 0, 0), (0, 8, 0), (8, 0, HALF - delta), (8, 0, HALF))
        w = frozenset((p == 0 and q != HALF, (t, p, q)) for t, p, q in prior)
        for eps in range(5):
            for k in range(5):
                if search(w, eps, k) != (k >= 2 and 2 * eps < delta):
                    raise AssertionError((delta, eps, k))
                for plan in product(ACTIONS, repeat=k):
                    if search(w, eps, k, plan):
                        raise AssertionError((delta, eps, plan))
                    runs += 1
    print("budget/noise cases: 100; fixed schedules rejected:", runs)


if __name__ == "__main__":
    main()
