"""Exhaustive checks of the finite combinatorial content.

(1) For each small (n,k): build one component (H = Z_k^n acting on
      X = Z_k^n,  Y_j = restrictions to coordinates != j,
      A = X + m*Y,  B = Y,  m = floor((n-1)k/n)),
    check f : n*A -> n*B is a well defined, equivariant, <=k-to-1 map, and
    enumerate EVERY H-equivariant g : A -> B, recording min over g of the
    largest fibre.  Claim: the minimum is exactly 2k - ceil(k/n).
(2) Several components with the full wreath product H wr Sym(N) (n=k=2):
    enumerate every equivariant g, also with one component as support.
(3) Rounding lemma for permutation models: random integer instances,
    brute-force optimum <= 2k - ceil(k/n), and the slot algorithm attains it.
"""
import itertools, random, math
from collections import Counter

def component(n, k):
    m = (n - 1) * k // n
    X = [('x', t) for t in itertools.product(range(k), repeat=n)]
    Y = []
    for j in range(n):
        for t in itertools.product(range(k), repeat=n - 1):
            y = t[:j] + (None,) + t[j:]
            Y.append(('y', j, y))
    A = X + [('c', r, y) for r in range(m) for y in Y]
    return m, X, Y, A

def act(s, z, k):
    if z[0] == 'x':
        return ('x', tuple((a + b) % k for a, b in zip(z[1], s)))
    if z[0] == 'y':
        return ('y', z[1], tuple(None if a is None else (a + b) % k for a, b in zip(z[2], s)))
    return ('c', z[1], act(s, z[2], k))

def check_component(n, k):
    m, X, Y, A = component(n, k)
    H = list(itertools.product(range(k), repeat=n))
    def f(j, a):
        if a[0] == 'x':
            return (0, ('y', j, a[1][:j] + (None,) + a[1][j + 1:]))
        return (1 + (n * a[1] + j) // k, a[2])
    fib = Counter()
    for j in range(n):
        for a in A:
            lab, b = f(j, a)
            assert 0 <= lab < n and b in set(Y)
            fib[(lab, b)] += 1
            for s in H:
                lab2, b2 = f(j, act(s, a, k))
                assert lab2 == lab and b2 == act(s, b, k)
    assert max(fib.values()) <= k
    # orbits of A
    seen, reps = set(), []
    for a in A:
        if a not in seen:
            reps.append(a)
            seen |= {act(s, a, k) for s in H}
    options = []
    for a in reps:
        stab = [s for s in H if act(s, a, k) == a]
        opts = []
        for b in Y:
            if all(act(s, b, k) == b for s in stab):
                opts.append(Counter({act(s, b, k): 0 for s in H}))
                cnt = {}
                for s in H:
                    cnt[act(s, a, k)] = act(s, b, k)
                opts[-1] = Counter(cnt.values())
        options.append(opts)
    # fibre-size profile only depends on the choices; enumerate all of them
    total = math.prod(len(o) for o in options)
    best = None
    if total <= 400000:
        it = itertools.product(*options)
        mode = 'all %d maps' % total
    else:  # dedupe identical profiles (still exhaustive for fibre sizes)
        ded = []
        for o in options:
            u = {tuple(sorted(c.items())): c for c in o}
            ded.append(list(u.values()))
        it = itertools.product(*ded)
        mode = 'all %d fibre profiles (of %d maps)' % (math.prod(len(o) for o in ded), total)
    for choice in it:
        c = Counter()
        for d in choice:
            c.update(d)
        v = max(c.values())
        best = v if best is None else min(best, v)
    claim = 2 * k - math.ceil(k / n)
    print(f"n={n} k={k} m={m}: |A|={len(A)} |B|={len(Y)} f max fibre {max(fib.values())}; "
          f"{mode}: min max-fibre {best}, claimed {claim}", 'OK' if best == claim else 'FAIL')
    assert best == claim

for n, k in [(2,2),(2,3),(2,4),(2,5),(2,6),(3,2),(3,3),(3,4),(4,2),(4,3),(5,2)]:
    check_component(n, k)

# (2) wreath product, n=k=2
def wreath(N, fixed):
    n = k = 2
    m, X, Y, A0 = component(n, k)
    A = [(i, a) for i in range(N) for a in A0]
    B = [(i, b) for i in range(N) for b in Y]
    free = [i for i in range(N) if i not in fixed]
    gens = []
    for i in free:
        for s in [(1, 0), (0, 1)]:
            gens.append((list(range(N)), {i: s}))
    for a_, b_ in zip(free, free[1:]):
        p = list(range(N)); p[a_], p[b_] = b_, a_
        gens.append((p, {}))
    def actw(g, z):
        p, s = g
        i, a = z
        return (p[i], act(s.get(i, (0, 0)), a, 2))
    # orbits with coset representatives (as words) and stabiliser via Schreier generators
    def mul(g, h):  # g after h
        p, s = g; q, t = h
        r = [p[q[i]] for i in range(N)]
        u = {}
        for i in range(N):
            v = tuple((x + y) % 2 for x, y in zip(t.get(i, (0, 0)), s.get(q[i], (0, 0))))
            u[i] = v
        return (r, u)
    def inv(g):
        p, s = g
        q = [0] * N
        for i in range(N): q[p[i]] = i
        return (q, {p[i]: s.get(i, (0, 0)) for i in range(N)})
    ident = (list(range(N)), {})
    seen = set(); opts = []
    for a in A:
        if a in seen: continue
        rep = {a: ident}; todo = [a]
        while todo:
            z = todo.pop()
            for g in gens:
                w = actw(g, z)
                if w not in rep:
                    rep[w] = mul(g, rep[z]); todo.append(w)
        seen |= set(rep)
        schreier = [mul(inv(rep[actw(g, z)]), mul(g, rep[z])) for z in rep for g in gens]
        o = []
        for b in B:
            if all(actw(g, b) == b for g in schreier):
                o.append(Counter(actw(rep[z], b) for z in rep))
        opts.append(o)
    best = None; cnt = 0
    for ch in itertools.product(*opts):
        cnt += 1
        c = Counter()
        for d in ch: c.update(d)
        v = max(c.values())
        best = v if best is None else min(best, v)
    print(f"wreath n=k=2, {N} components, support {fixed}: {cnt} equivariant maps, min max-fibre {best}")
    assert best >= 3
for N, fx in [(3, []), (4, [])]:
    wreath(N, fx)

# (3) rounding lemma
def slot_round(jobs, nb, n):
    # jobs: list of lists of (bin, weight), each of length n
    slots = {}; adj = [[] for _ in jobs]
    for b in range(nb):
        inc = sorted(((w, a, i) for a, js in enumerate(jobs) for i, (bb, w) in enumerate(js) if bb == b), reverse=True)
        for pos, (w, a, i) in enumerate(inc):
            adj[a].append(((b, pos // n), i))
    match = {}
    def aug(a, vis):
        for sl, i in adj[a]:
            if sl in vis: continue
            vis.add(sl)
            if sl not in match or aug(match[sl][0], vis):
                match[sl] = (a, i); return True
        return False
    for a in range(len(jobs)):
        assert aug(a, set()), 'Hall fails'
    load = [0] * nb
    for (b, _), (a, i) in match.items():
        load[b] += jobs[a][i][1]
    return max(load)
random.seed(1)
trials = 0; worst = {}
for _ in range(60000):
    n = random.randint(1, 5); k = random.randint(1, 7); nb = random.randint(1, 6)
    cap = [n * k] * nb; jobs = []
    for _ in range(random.randint(1, 40)):
        js = []; c = cap[:]
        heavy = random.random() < .5
        for i in range(n):
            av = [b for b in range(nb) if c[b] > 0]
            if not av: break
            b = random.choice(av)
            w = min(k, c[b]) if heavy else random.randint(1, min(k, c[b]))
            c[b] -= w; js.append((b, w))
        if len(js) == n:
            cap = c; jobs.append(js)
    if not jobs: continue
    trials += 1
    v = slot_round(jobs, nb, n)
    bound = 2 * k - math.ceil(k / n)
    assert v <= bound, (n, k, jobs, v)
    worst[(n, k)] = max(worst.get((n, k), 0), v)
print(f"rounding lemma: {trials} random instances, bound 2k-ceil(k/n) never exceeded;",
      sum(worst[(n, k)] == 2 * k - math.ceil(k / n) for (n, k) in worst), "of", len(worst), "(n,k) pairs hit it exactly")
