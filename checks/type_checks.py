"""Tests for Section 7: from a fair choice to a map A -> B below the trivial bound.

For random finite maps f : n x A -> m x B that are exactly k-to-one, the script
  1. computes the types of all points and the map theta on critical types and labels,
  2. checks that theta is well defined and injective,
  3. finds a fair choice j for theta by bipartite matching,
  4. checks that g(a) = B-coordinate of f(j(type of a), a) has no fibre of size mk.
"""
import itertools
import random
import sys

sys.setrecursionlimit(10000)


def types(n, m, k, A, B, f):
    """Colour refinement, as in the paper. Returns integer names for the types."""
    edges = {b: [] for b in range(B)}
    for a in range(A):
        for i in range(n):
            c, b = f[i, a]
            edges[b].append((i, c, a))
    critical = [len(edges[b]) == m * k == len({a for _, _, a in edges[b]}) for b in range(B)]
    ta, tb = [0] * A, [int(x) for x in critical]
    size = 0
    while True:
        na = [("a",) + tuple((f[i, a][0], tb[f[i, a][1]]) for i in range(n)) for a in range(A)]
        nb = [("b", critical[b], tuple(sorted((i, c, ta[a]) for i, c, a in edges[b])))
              for b in range(B)]
        names = {t: x for x, t in enumerate(sorted(set(na + nb), key=repr))}
        ta, tb = [names[t] for t in na], [names[t] for t in nb]
        if len(names) == size:
            return ta, tb, edges, critical
        size = len(names)


def fair(theta, jobs, n, m):
    """Give every bin and every job a flag of its own; jobs pick theirs."""
    inv = {v: u for u, v in theta.items()}
    bins = {t for t, _ in theta}
    owner = {}

    def slots(x):
        return [theta[x[1], c] for c in range(m)] if x[0] == "bin" else [(x[1], i) for i in range(n)]

    def augment(x, seen):
        for s in slots(x):
            if s not in seen:
                seen.add(s)
                if s not in owner or augment(owner[s], seen):
                    owner[s] = x
                    return True
        return False

    for x in [("bin", t) for t in bins] + [("job", e) for e in jobs]:
        assert augment(x, set()), "no fair choice"
    return {x[1]: s[1] for s, x in owner.items() if x[0] == "job"}


def test(n, m, k, B, rng, cyclic):
    if m * k * B % n:
        return None
    A = m * k * B // n
    targets = [(c, b) for c in range(m) for b in range(B) for _ in range(k)]
    if cyclic:  # a rotation of A and B by a common factor keeps the number of types small
        g = cyclic
        if A % g or B % g:
            return None
        reps = [(i, a) for i in range(n) for a in range(A // g)]
        pool = [(c, b) for c in range(m) for b in range(B // g) for _ in range(k)]
        rng.shuffle(pool)
        f = {}
        for (i, a), (c, b) in zip(reps, pool):
            s = rng.randrange(g)
            for r in range(g):
                f[i, a + (A // g) * r] = (c, b + (B // g) * ((r + s) % g))
    else:
        rng.shuffle(targets)
        f = dict(zip(itertools.product(range(n), range(A)), targets))
    ta, tb, edges, critical = types(n, m, k, A, B, f)
    theta = {}
    for b in range(B):
        if critical[b]:
            for c in range(m):
                v = min((ta[a], i) for i, c2, a in edges[b] if c2 == c)
                assert theta.setdefault((tb[b], c), v) == v, "theta is not well defined"
    assert len(set(theta.values())) == len(theta), "theta is not injective"
    j = fair(theta, set(ta), n, m)
    fibre = [0] * B
    for a in range(A):
        fibre[f[j[ta[a]], a][1]] += 1
    assert max(fibre) <= m * k - 1, "a fibre has mk points"
    return sum(critical), len(set(ta)) < A


if __name__ == "__main__":
    rng = random.Random(1)
    runs = crit = merged = 0
    for _ in range(20000):
        n, m, k = rng.randint(2, 4), rng.randint(2, 4), rng.randint(1, 3)
        r = test(n, m, k, rng.randint(1, 24), rng, rng.choice([0, 2, 3, 4, 6]))
        if r:
            runs += 1
            crit += r[0] > 0
            merged += r[0] > 0 and r[1]
    print(f"{runs} random maps checked: all correct. {crit} of them have critical points, "
          f"and in {merged} of these different points share a type.")
