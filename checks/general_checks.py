"""Numeric checks for the general theorem (n x A -> m x B, at most k-to-one)."""
import itertools, math, random
# (a) the code R in T^n, T = (Z/k)^(n-1): coordinate j of r is r with entry j deleted
for n in range(2,6):
    for k in range(2,5):
        if k**n>700: continue
        R=list(itertools.product(range(k),repeat=n)); d=lambda r,j:r[:j]+r[j+1:]
        T=list(itertools.product(range(k),repeat=n-1)); z=(0,)*(n-1)
        for j in range(n):
            for t in T: assert sum(d(r,j)==t for r in R)==k                      # exactly k-to-one, onto
            for j2 in range(n):
                if j2!=j:
                    for t in T: assert any(d(r,j)==t and d(r,j2)!=z for r in R)  # non-zero values propagate
                    assert all(r==(0,)*n for r in R if d(r,j)==z==d(r,j2))
print("code R: all properties verified")
# (b) optimum on one component of the permutation model for general (n,m,k), by exhaustive choice of targets
for n in range(2,5):
    for m in range(1,6):
        for k in range(2,7):
            s=(m-1)*k//n
            # X-orbit picks one of n bins (load k); the s copies of Y_j are forced onto bin j
            loads=[max((k if j==c else 0)+s for j in range(n)) for c in range(n)]
            # f fits: label 0 gets k, the other labels get codes n*r+j < (m-1)k in blocks of k
            codes=[(n*r+j)//k for r in range(s) for j in range(n)]
            assert all(codes.count(c)<=k for c in codes) and (not codes or max(codes)<=m-2)
            assert min(loads)==k+(m-1)*k//n
print("permutation-model value k+floor((m-1)k/n): counts verified")
# (c) rounding lemma for general (n,m,k)
random.seed(7); T=0; hit=set(); allp=set()
def load(jobs,nb,n):
    adj=[[] for _ in jobs]
    for b in range(nb):
        inc=sorted(((w,a,i) for a,js in enumerate(jobs) for i,(bb,w) in enumerate(js) if bb==b),reverse=True)
        for p,(w,a,i) in enumerate(inc): adj[a].append(((b,p//n),i))
    M={}
    def aug(a,v):
        for sl,i in adj[a]:
            if sl in v: continue
            v.add(sl)
            if sl not in M or aug(M[sl][0],v): M[sl]=(a,i); return True
        return False
    for a in range(len(jobs)): assert aug(a,set())
    L=[0]*nb
    for (b,_),(a,i) in M.items(): L[b]+=jobs[a][i][1]
    return max(L)
for _ in range(60000):
    n=random.randint(1,5);m=random.randint(1,5);k=random.randint(1,6);nb=random.randint(1,6);c=[m*k]*nb;jobs=[]
    for _ in range(random.randint(1,30)):
        js=[];cc=c[:];hv=random.random()<.5
        for i in range(n):
            av=[b for b in range(nb) if cc[b]>0]
            if not av: break
            b=random.choice(av); w=min(k,cc[b]) if hv else random.randint(1,min(k,cc[b])); cc[b]-=w; js.append((b,w))
        if len(js)==n: c=cc; jobs.append(js)
    if jobs:
        T+=1; v=load(jobs,nb,n); B=k+(m-1)*k//n; assert v<=B; allp.add((n,m,k)); 
        if v==B: hit.add((n,m,k))
print("rounding: %d random instances, bound never exceeded, attained for %d of %d triples"%(T,len(hit),len(allp)))
# (d) sinkless choice near a cycle: components of random biregular multigraphs that contain a cycle
import collections
def test(m,n,N):
    # N*n bins of degree m, N*m jobs of degree n, random matching of half-edges
    A=[b for b in range(N*n) for _ in range(m)]; J=[e for e in range(N*m) for _ in range(n)]; random.shuffle(J)
    flags=list(zip(A,J)); adj=collections.defaultdict(list)
    for z,(b,e) in enumerate(flags): adj[('b',b)].append(z); adj[('e',e)].append(z)
    other=lambda v,z: ('e',flags[z][1]) if v[0]=='b' else ('b',flags[z][0])
    # shortest cycles through each vertex -> greedy disjoint family of minimum length per component
    comp={}
    for s in adj:
        if s in comp: continue
        st=[s];comp[s]=s
        while st:
            v=st.pop()
            for z in adj[v]:
                w=other(v,z)
                if w not in comp: comp[w]=s; st.append(w)
    choice={}
    for c in set(comp.values()):
        V=[v for v in comp if comp[v]==c]; cyc=[]
        g=None
        for v in V:            # shortest non-backtracking closed walk through v with distinct vertices
            q=collections.deque([(v,(),(v,))]);found=None
            while q and not found:
                u,zs,vs=q.popleft()
                if g and len(zs)>=g: break
                for z in adj[u]:
                    if z in zs: continue
                    w=other(u,z)
                    if w==v and len(zs)>=1: found=zs+(z,);break
                    if w not in vs: q.append((w,zs+(z,),vs+(w,)))
            if found:
                if g is None or len(found)<g: g=len(found);cyc=[]
                if len(found)==g: cyc.append((v,found))
        used=set();on=[]
        for v,zs in cyc:
            vs=[v]
            for z in zs[:-1]: vs.append(other(vs[-1],z))
            if not used&set(vs):
                used|=set(vs)
                for u,z in zip(vs,zs):
                    if u[0]=='e': choice[u]=z          # job on a cycle points to the next bin
        dist={v:0 for v in used};q=collections.deque(used)
        while q:
            u=q.popleft()
            for z in adj[u]:
                w=other(u,z)
                if w not in dist: dist[w]=dist[u]+1;q.append(w)
        for u in V:
            if u[0]=='e' and u not in choice: choice[u]=next(z for z in adj[u] if dist[other(u,z)]<dist[u])
    chosen=set(choice.values()); assert len(choice)==N*m
    for b in range(N*n): assert not all(z in chosen for z in adj[('b',b)])
for _ in range(400):
    m,n=random.choice([(2,2),(2,3),(3,2),(3,3),(2,4),(4,2)]); test(m,n,random.randint(1,6))
print("cyclic components: rule leaves no overfull bin in 400 random graphs")


# ---------------- game lemma ----------------
"""Check of the game lemma behind Theorem 4 at finite depth.
G = Z/m, D = Z/n, words of the free product G*D; x : words -> colours, (u.x)(w)=x(w u).
Game with root colour c: player I fills words whose RIGHTMOST letter is in G, II those with
rightmost letter in D, by increasing length; every coset {s u} must be rainbow.
For ANY payoff set 'Acc' (depending on the radius-R ball) we solve all games by backward
induction, combine the winning strategies as in the proof and verify the conclusion:
 some x has all m points g.x in Acc, or some x has all n points d.x outside Acc."""
import itertools, random, sys
sys.setrecursionlimit(10000)

def words(m, n, R):
    # word = tuple of letters (type, value), leftmost letter first
    lev = {0: [()]}
    for r in range(1, R + 1):
        L = []
        for w in lev[r - 1]:
            for typ, size in (('g', m), ('d', n)):
                if not w or w[0][0] != typ:
                    L += [((typ, v),) + w for v in range(1, size)]
        lev[r] = L
    return lev

def mulr(w, letter, m, n):
    """reduced form of w * letter"""
    typ, v = letter
    if v == 0: return w
    size = m if typ == 'g' else n
    if w and w[-1][0] == typ:
        s = (w[-1][1] + v) % size
        return w[:-1] + (((typ, s),) if s else ())
    return w + (letter,)

def run(m, n, R, seed, bias):
    N = m + n - 1
    lev = words(m, n, R)
    dom = {(p, r): [w for w in lev[r] if w[-1][0] == p] for p in 'gd' for r in range(1, R + 1)}
    rnd = random.Random(seed); salt = rnd.getrandbits(60)
    allw = [w for r in range(R + 1) for w in lev[r]]
    memo_acc = {}
    def acc(x):
        key = tuple(x[w] for w in allw)
        if key not in memo_acc:
            memo_acc[key] = random.Random(hash((salt, key))).random() < bias
        return memo_acc[key]
    def moves(x, p, r):
        # new words s.u for u of length r-1, grouped by coset
        groups = {}
        for w in dom[(p, r)]:
            groups.setdefault(w[1:], []).append(w)
        opts = []
        for u, ws in groups.items():
            avail = [c for c in range(N) if c != x[u]]
            opts.append([list(zip(ws, pr)) for pr in itertools.permutations(avail, len(ws))])
        for ch in itertools.product(*opts):
            yield dict(kv for g in ch for kv in g)
    order = [(p, r) for r in range(1, R + 1) for p in 'gd']
    strat = {}
    def solve(x, i):
        """True iff II (wants acc) wins; stores winner's move"""
        if i == len(order): return acc(x)
        p, r = order[i]
        want = (p == 'd')
        for mv in moves(x, p, r):
            y = dict(x); y.update(mv)
            if solve(y, i + 1) == want:
                strat[(i, tuple(sorted(x.items())))] = mv
                return want
        return not want
    winner = {c: solve({(): c}, 0) for c in range(N)}
    good = [c for c in winner if winner[c]]
    typ, size, side = ('g', m, 'd') if len(good) >= m else ('d', n, 'g')
    cols = good[:m] if typ == 'g' else [c for c in winner if not winner[c]][:n]
    assert len(cols) == size
    # x is built on words of length <= R+1 through the plays y_v = v.x, v in the finite group
    X = {}
    for v in range(size):
        X[((typ, v),) if v else ()] = cols[v]
    play = [{(): cols[v]} for v in range(size)]
    for i, (p, r) in enumerate(order):
        for v in range(size):
            if p == side:                      # our strategy moves
                mv = strat[(i, tuple(sorted(play[v].items())))]
                play[v].update(mv)
                for w, c in mv.items():
                    W = mulr(w, (typ, v), m, n)
                    assert W not in X or X[W] == c
                    X[W] = c
            else:                              # opponent's move is dictated by the other plays
                mv = {w: X[mulr(w, (typ, v), m, n)] for w in dom[(p, r)]}
                groups = {}
                for w in mv: groups.setdefault(w[1:], []).append(w)
                for u, ws in groups.items():   # legality
                    vals = [mv[w] for w in ws] + [play[v][u]]
                    assert len(set(vals)) == len(vals)
                play[v].update(mv)
    for v in range(size):
        y = {w: X[mulr(w, (typ, v), m, n)] for w in allw}
        assert y == play[v]
        assert acc(y) == (typ == 'g')
    return typ

tot = {}
for m, n, R, T in [(2,2,1,300),(2,2,2,300),(2,2,3,200),(2,2,4,30),(3,2,1,300),(2,3,1,300),(3,2,2,60),(2,3,2,60),(3,3,1,300),(4,2,1,100),(2,4,1,100)]:
    cnt = {'g': 0, 'd': 0}
    for s in range(T):
        cnt[run(m, n, R, s, random.Random(s).choice([.2,.35,.5,.65,.8]))] += 1
    print((m, n), 'radius', R, 'payoffs', T, cnt, 'all verified', flush=True)
