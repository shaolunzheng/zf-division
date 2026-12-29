# Dividing at-most-k-to-one maps without choice

Dec 29, 2026

## Result

Suppose a map n × A → m × B hits every point at most k times. How well can one copy of A then be mapped into one copy of B? Let c(n, m, k) be the least c such that ZF proves that some map A → B hits every point at most c times. ZF is assumed to be consistent throughout.

- **If k = 1**, then c(n, m, 1) = ⌈m/n⌉. Division works as well as it does with choice.
- **If k ≥ 2**, then c(n, m, k) = mk. This is the trivial bound, reached by using one copy of A and ignoring the other n − 1.

So as soon as points may be hit twice, the extra copies of A are worthless in ZF. The proof for n, m ≥ 2 assumes that ZF plus the axiom of determinacy (AD) is consistent, which follows from standard large cardinals.

Hu and Shen’s Question 5.2 is the case m = n with target bound k. The answer is **no** for all n, k ≥ 2, and this needs only the consistency of ZF.

| Setting | Best bound for A → B | Value for n = m = 3, k = 2 | Shown in |
| --- | --- | --- | --- |
| Choice for families of sets with at most k elements | ⌈mk/n⌉ | 2 | Next section |
| Permutation models | k + ⌊(m − 1)k/n⌋ | 3 | Theorems 1 and 3 |
| ZF alone, k ≥ 2 | mk | 6 | Theorem 4 |

Three cases of the last row need no determinacy: n = 1 (finite sets already show it), m = 1 (Theorem 1), and n = m = 2 (Theorem 2).

This is a new, unrefereed argument. The section on checks says which parts were machine-checked and which were only checked by hand.

## The question

Dividing by n without the axiom of choice is a classical theme. If n × A injects into n × B, then A injects into B, and [Doyle and Qiu](https://arxiv.org/pdf/1504.01402) give a short choice-free proof. [Hu and Shen](https://arxiv.org/pdf/2407.10183) (Logic Journal of the IGPL, 2025) asked whether injections can be replaced by maps with at most k preimages per point, for every positive n and k. They note that k = 1 is the classical theorem.

With the axiom of choice the statement is true, and much less is enough. Suppose every family of nonempty sets with at most k elements has a choice function. Then the fibres of f: n × A → m × B can be listed in order, which gives an injection of n × A into mk × B, and hence into n × (⌈mk/n⌉ × B). Classical division gives an injection A → ⌈mk/n⌉ × B, so A → B is at most ⌈mk/n⌉-to-one. For k = 1 the fibres need no listing, so ZF alone gives ⌈m/n⌉. Finite sets show that these bounds cannot be lowered.

### The idea in socks

Take n = k = 2. For each index i take two pairs of socks, Pᵢ and Qᵢ. Let B be the set of all single socks. Let A be all single socks together with all mixed couples (p, q), where p ∈ Pᵢ and q ∈ Qᵢ.

- The two copies of a couple (p, q) go to p and to q, on label 0.
- The two copies of a single sock s both go to s, on label 1.

Every point of 2 × B is hit exactly twice. Now try to map A to B at most two-to-one. Without choice, a single sock can only be sent into its own pair. All four couples of index i must be sent to the same pair, and they already use up both socks twice. The single socks of that pair then give a third preimage.

## Theorem 1: the counterexample from ZF alone

**Theorem 1.** Let n, k ≥ 2 and m ≥ 1. It is consistent with ZF that there are sets A, B and an at-most-k-to-one map f: n × A → m × B such that every map A → B has a point with at least k + ⌊(m − 1)k/n⌋ preimages.

For m = n this number is 2k − ⌈k/n⌉, which exceeds k. So Question 5.2 has a negative answer for all n, k ≥ 2.

### Setup

Put s = ⌊(m − 1)k/n⌋.

Work in ZFA with choice, with atoms a(i, j, t) for i ∈ ω, j < n, t ∈ ℤ/k. Let P(i, j) = {a(i, j, t) : t ∈ ℤ/k}. The group G consists of all permutations

```math
a(i,j,t)\;\mapsto\; a(\sigma(i),\,j,\,t+s(i,j)),\qquad \sigma\in\mathrm{Sym}(\omega),\quad s:\omega\times n\to\mathbb Z/k .
```

Let V be the permutation model given by G and finite supports. In V define:

- X(i): all functions x on n with x(j) ∈ P(i, j) for each j.
- Y(i, j): all restrictions of such x to n ∖ {j}. Forgetting coordinate j is exactly k-to-one from X(i) onto Y(i, j).
- X and Y: the unions of the X(i) and of the Y(i, j).
- A = X ∪ (s × Y) and B = Y.

### The map f

```math
f(j,x)=\bigl(0,\;x\restriction(n\setminus\{j\})\bigr),\qquad f\bigl(j,(r,y)\bigr)=\Bigl(1+\Bigl\lfloor\frac{nr+j}{k}\Bigr\rfloor,\;y\Bigr)
```

For r < s and j < n we have nr + j < ns ≤ (m − 1)k, so the label is at most m − 1. A point (0, y) with y ∈ Y(i, j) has exactly k preimages, the extensions of y. A point (l, y) with l ≥ 1 has at most k, because nr + j determines r and j and lies in an interval of length k. Every element of G fixes f, so f is in V.

### Every g: A → B in V has a fibre of size at least k + s

Let g ∈ V. We may assume that all fibres of g are finite. Choose a finite set F ⊂ ω such that g is fixed by every π ∈ G that fixes all atoms with index in F. Take i ∉ F, and let A(i) and B(i) be the parts of A and B with index i.

1. **g maps A(i) into B(i).** Let a ∈ A(i) and suppose g(a) has index i′ ≠ i. If i′ ∈ F, swapping i with any other index outside F fixes g and g(a) but moves a, so g(a) has infinitely many preimages. If i′ ∉ F, swapping i′ with a third index outside F fixes g and a but moves g(a). Both are impossible.
2. **g commutes with H = (ℤ/k)ⁿ acting on index i.** These rotations fix all atoms with index in F.
3. **Copies of Y(i, j) go to Y(i, j), bijectively.** The stabiliser in H of a point of Y(i, j) is the group L(j) of rotations of coordinate j alone. If y ∈ Y(i, j) and g(r, y) ∈ Y(i, j′), then L(j) ⊆ L(j′), so j = j′ because k ≥ 2. Since H acts transitively, y ↦ g(r, y) maps the finite set Y(i, j) onto itself.
4. **X(i) goes onto one Y(i, j), exactly k-to-one.** H is transitive on X(i), so the image is a single orbit Y(i, j), and all fibres have the same size kⁿ / kⁿ⁻¹ = k.

For that j, each point of Y(i, j) has k preimages in X(i) and one more in each of the s copies of Y(i, j). That makes at least k + s. ∎

### From atoms to ZF

The statement only involves sets of bounded rank over the set of atoms: A, B, f and all maps A → B. The Jech–Sochor First Embedding Theorem (Jech, *The Axiom of Choice*, Chapter 6) therefore transfers it to a model of ZF.

## Theorem 2: two copies on each side, from ZF alone

**Theorem 2.** Let k ≥ 2. It is consistent with ZF that there are sets A, B and an exactly k-to-one map f: 2 × A → 2 × B such that every map A → B has a point with at least 2k preimages.

If n = 2q, replacing f by q disjoint copies of it gives an exactly k-to-one map n × A → n × B with the same A and B. So c(n, n, k) ≥ 2k for all even n, without using determinacy.

The idea is to join two obstructions. Socks force A → B to move along the edges of a graph, and the graph consists of two-way infinite paths that have no definable direction.

### The model

Let D be the infinite dihedral group, generated by a and b with a² = b² = 1. Start from a model of ZFC and force with finite partial functions into {0, 1}, adding:

- reals x(i, d) ∈ 2^D for i ∈ ω and d ∈ D, where x(i, d)(e) = G(i, ed) for one generic function G: ω × D → 2;
- mutually generic reals c(i, d, t, l) for i, l ∈ ω, d ∈ D, t ∈ ℤ/k.

Put S(i, d, t) = {c(i, d, t, l) : l ∈ ω}. These play the role of socks, and the drawer at x = x(i, d) is P(x) = {S(i, d, t) : t ∈ ℤ/k}.

Let N be the symmetric extension given by finite supports (finite sets of quadruples) and the group of all index permutations

```math
(i,d,t,l)\;\mapsto\;\bigl(\sigma(i),\;d\,\delta(i),\;t+\rho(i,d),\;\tau_{i,d,t}(l)\bigr)
```

with σ and all τ permutations of ω, δ(i) ∈ D and ρ(i, d) ∈ ℤ/k. Such a map sends x(i, d) to x(σ(i), dδ(i)) and S(i, d, t) to S(σ(i), dδ(i), t + ρ(i, d)). So N contains the set of all x(i, d), the map x ↦ P(x), and the action u·x(i, d) = x(i, ud) of D.

### The sets and the map f

Join x to a·x by an edge of colour a and to b·x by an edge of colour b. The points with index i form a two-way infinite path L(i) whose edges alternate in colour.

For an edge e = {x, y}, let A(e) be the set of functions α on e with α(x) ∈ P(x) and α(y) ∈ P(y). Let A be the union of all A(e), and B the union of all P(x).

The ends of an edge are reals, so they can be ordered: e = {x₀ < x₁}. For α ∈ A(e) put f(j, α) = (colour of e, α(xⱼ)). Given a colour and a point S ∈ P(x), the edge e and the position j of x in e are determined, and exactly k functions α ∈ A(e) satisfy α(x) = S. So f is exactly k-to-one, and f ∈ N.

### Every g: A → B in N has a fibre of size at least 2k

Suppose a condition p forces that g: A → B has all fibres smaller than 2k. Let g have finite support, and let F be the finite set of indices i occurring in it. Automorphisms that are trivial on all indices in F fix g. If q ≤ p forces a statement and πq is compatible with q, then q ∪ πq also forces the statement moved by π. Fix i ∉ F.

1. **Values stay on the edge.** Let e be an edge of L(i) and α ∈ A(e). Suppose q ≤ p forces g(α) = S(i′, d′, u), where x(i′, d′) is not an end of e.
   - If i′ ∉ F, let π rotate the drawer at (i′, d′) by 1 and move the finitely many l mentioned there by q to new places. Then π fixes g and α, and πq is compatible with q. So g(α) would equal both S(i′, d′, u) and S(i′, d′, u + 1), which are different because k ≥ 2.
   - If i′ ∈ F, take 2k indices outside F ∪ {i} that q does not mention, and swap i with each in turn. The union of q and its images is a condition forcing 2k different elements to have value S(i′, d′, u).
2. **Each A(e) goes k-to-one onto one end.** By step 1, some q forces g(α) ∈ P(x) for one end x of e. Rotate the drawers at both ends of e in all k² ways, moving the mentioned l to pairwise disjoint places. The images of q are compatible. Together they force that the value depends only on α(x), and that g maps A(e) onto P(x) with all fibres of size k. Call this end h(e).
3. **Different edges choose different ends.** If h(e) = h(e′) = x for two edges of L(i), every point of P(x) has 2k preimages.
4. **L(i) gets a direction or a special point.** Each edge of a two-way infinite path picks one of its ends, and no vertex is picked twice. So either all edges point the same way, or exactly one vertex is not picked and all edges point away from it.
5. **Symmetry forbids both.** For δ ∈ D let π send (i, d, t, l) to (i, dδ, t, l) and fix all other quadruples. It fixes g and h, and for all but finitely many δ the condition πq is compatible with q. On L(i) it acts as a translation when δ ≠ 1 has even length, and as a reflection reversing the path when δ has odd length.
   - If q forces that x(i, d) is the only vertex not picked, then q ∪ πq forces the same for x(i, dδ), a different vertex.
   - If q forces that all edges point the same way and decides which way, choose δ of odd length. Then q ∪ πq forces both directions.

Both cases are contradictory, so no such g exists. ∎

## Theorem 3: the exact bound in permutation models

**Theorem 3.** Let V be any permutation model built over a model of ZFA with choice, and let f: n × A → m × B in V be at most k-to-one. Then V contains a map g: A → B that is at most (k + ⌊(m − 1)k/n⌋)-to-one.

By Theorem 1 this bound cannot be lowered. It also explains why Theorems 2 and 4 need forcing: for n, m ≥ 2 the bound mk is out of reach for permutation models.

**Proof.** Let G be the group of permutations in the filter that fix A, B and f. Write f(i, a) = (label, φ(i, a)). Each φ(i, ·): A → B commutes with G.

Work in the outer model, where choice holds. For a G-orbit α of A and i < n, the image φ(i, α) is an orbit β of B. Every point of β has the same number w(α, i) of preimages in α under φ(i, ·). The labels are constant on orbits, so w(α, i) ≤ k. For a fixed β, the weights of all pairs (α, i) landing in β add up to at most mk.

For each β, list its pairs by decreasing weight w₁ ≥ w₂ ≥ … and cut the list into slots of n consecutive pairs. Consider the bipartite graph between orbits α and slots. Each α has n edges and each slot has at most n, so Hall’s theorem gives every α its own slot. Hall’s theorem applies to infinite graphs here because every α has finite degree and choice holds.

This picks one i(α) for each α. Put g(a) = φ(i(α), a) for a ∈ α. Then g commutes with G, so g ∈ V. Each slot contributes at most one pair, and n·w at the start of a later slot is at most the sum of the n weights ending there. Hence a point of β has at most this many preimages:

```math
w_1+w_{n+1}+w_{2n+1}+\cdots\;\le\; w_1+\frac{mk-w_1}{n}\;=\;\frac{mk}{n}+w_1\Bigl(1-\frac1n\Bigr)\;\le\;k+\frac{(m-1)k}{n} .
```

The left side is an integer, so it is at most k + ⌊(m − 1)k/n⌋. ∎

## Theorem 4: the trivial bound is optimal

**Theorem 4.** Let n, m, k ≥ 2 and assume that ZF + AD is consistent. Then it is consistent with ZF that there are sets A, B and an exactly k-to-one map f: n × A → m × B such that every map A → B has a point with at least mk preimages.

The plan is that of Theorem 2, with the paths replaced by trees. AD supplies trees on which a certain choice is impossible. Socks then force every map A → B to make that choice.

### Trees without a fair choice

Let Γ = ℤ/m, Δ = ℤ/n, and let Π = Γ ∗ Δ be their free product. Use m + n − 1 colours. Let Y be the set of all x: Π → {1, …, m + n − 1} with x(su) ≠ x(u) for all u ∈ Π and all s ≠ 1 in Γ ∪ Δ. The group Π acts on Y by (u·x)(w) = x(wu).

Call the points of Y flags, the Γ-orbits bins and the Δ-orbits jobs. A bin has exactly m flags and a job exactly n. Each flag joins its bin to its job, which makes bins and jobs the vertices of a graph. Let X ⊆ Y be the set of flags with trivial stabiliser. On X every component of the graph is a tree.

A **fair choice** picks one flag from every job so that no bin has all its m flags picked.

**Lemma A (ZF + AD).** There is no fair choice on Y.

This is the method of Marks’s *A determinacy approach to Borel combinatorics*, applied to all sets instead of Borel sets.

*Proof.* Let P ⊆ Y be the set of picked flags. For each colour c consider a game that builds x ∈ Y with x(1) = c. Player I fills in x on the reduced words whose rightmost letter is in Γ, player II on those whose rightmost letter is in Δ. In turn r they fill in the words of length r, I before II, always respecting the rule for Y. Legal moves exist because there are at least m and at least n colours. Player II wins if x ∈ P. By AD each game is determined. With m + n − 1 colours, one of two cases holds.

- **II wins for m colours.** Assign these colours to the elements γ ∈ Γ. Play the m games for the points γ·x at the same time, with II following winning strategies. The words of length r that I must fill in one game were filled in during turn r − 1 by II in another game, or are root colours. So the plays fit together to one x with γ·x ∈ P for all γ. This bin has all its flags picked, a contradiction.
- **I wins for n colours.** In the same way there is an x with δ·x ∉ P for all δ ∈ Δ. This job has no flag picked, a contradiction. ∎

**Lemma B (ZF).** A fair choice on all but finitely many components of X extends to a fair choice on Y.

*Proof.* In each of the finitely many missing trees, fix a root bin and let every job pick a flag leading away from the root. Every bin has a job below it, and that job picks a different bin.

A component outside X contains a cycle. Its cycles of minimal length are finite sets of reals, and each meets only finitely many others. Give each such cycle the first basic open set that contains it (as a point of a Polish space) but none of the others it meets. This colours the cycles with countably many colours so that intersecting cycles differ. Going through the colours one by one yields a maximal disjoint family of these cycles. Direct each chosen cycle using the order of the reals. Jobs on a chosen cycle pick the flag to the next bin. All other jobs pick a flag that leads one step closer to the chosen cycles. Then every bin has a job that picks a different flag: the next job on its cycle, or the next job on a shortest path to a cycle. ∎

### New subsets of an ordinal without new sets of reals

Let W be a model of ZF + AD + V = L(ℝ). Let H be its class HOD of hereditarily ordinal definable sets. Let λ be the cardinal in H of the family of OD sets of pairs of reals, and let κ > λ⁺ be regular in H. Let Q be the set of all functions in H from an ordinal below κ to {0, 1}, ordered by extension.

**Lemma C.** For finite d, forcing with Qᵈ over W adds no new sets of reals.

*Proof.* Every set in L(ℝ) is OD from a real. So a name for a set of reals has the form s(r₀), where r ↦ s(r) is an OD function on the reals. For q ∈ Qᵈ let v(q) be the set of pairs (r, x) of reals such that q decides whether x ∈ s(r). The map q ↦ v(q) is OD, and v(q) grows as q gets stronger. If v(q) does not contain all pairs, some stronger q′ has a strictly larger v(q′).

Starting from any condition, pass repeatedly to the least such q′ in the well-order of H, taking unions at limits. This recursion takes place in H. The differences of successive v(q) are disjoint nonempty OD sets, so it stops before stage λ⁺ < κ. The final condition decides x ∈ s(r) for all pairs. Hence it forces the named set to lie in W. ∎

### The model and the map f

Let T = (ℤ/k)ⁿ⁻¹. For r ∈ (ℤ/k)ⁿ let r\[j\] ∈ T be r with its j-th entry deleted. Let R be the group of all tuples (r\[0\], …, r\[n − 1\]). Each t ∈ T equals r\[j\] for exactly k elements r.

Work with the bins and jobs of X. Flags are reals, so the flags of a job e can be listed in increasing order. Let β₀(e), …, βₙ₋₁(e) be their bins. Force over W with finite partial functions from Bins × T × ω to Q. This adds generic sets c(β, t, l) ⊂ κ. Put S(β, t) = {c(β, t, l) : l ∈ ω}.

Let N be the symmetric extension given by finite supports and the group of all maps

```math
(\beta,t,l)\;\mapsto\;\bigl(\beta,\;t+\chi(\beta),\;\tau_{\beta,t}(l)\bigr)
```

where every τ is a permutation of ω and χ: Bins → T is **compatible**: the tuple (χ(β₀(e)), …, χ(βₙ₋₁(e))) lies in R for every job e.

- B is the set of all socks S(β, t).
- A is the set of all pairs (e, α), where e is a job, α = (S(β₀(e), t₀), …, S(βₙ₋₁(e), tₙ₋₁)) and (t₀, …, tₙ₋₁) ∈ R. Let A(e) be the part belonging to e.
- f(j, (e, α)) = (c, αⱼ), where c < m is the position of the j-th flag of e within its bin.

A label c and a sock S(β, t) determine the flag, hence e and j, and then exactly k tuples α remain. So f is exactly k-to-one, and f ∈ N.

**Extending χ.** Since the components are trees, a compatible χ may be prescribed on one job (any value in R) or one bin, and then extended job by job. Nonzero values can be kept nonzero along any path: given χ(βⱼ(e)) = t, choose r with r\[j\] = t and j-th entry nonzero. Then χ is nonzero at all other bins of e.

### Every g: A → B in N has a fibre of size at least mk

Suppose a condition p forces that g: A → B has all fibres smaller than mk. Let E be a finite support of g that contains the domain of p, and let F be the set of bins occurring in E. Let H(F) be the finite set of bins that lie on the finite subtrees spanned by F or belong to a job on them. Call a component untouched if it contains no bin of F.

1. **Values stay on the job or in H(F).** Let e be a job in an untouched component and suppose q ≤ p forces g(e, α) = S(β′, u) with β′ ∉ e and β′ ∉ H(F). Then some compatible χ is zero on F and on e but nonzero at β′. Combine it with permutations of ω that fix E and move all other l mentioned by q to new places. The resulting automorphism fixes g and (e, α) and moves q to a compatible condition. So g(e, α) would also equal S(β′, u + χ(β′)), a contradiction.
2. **Only finitely many jobs use H(F).** The socks in bins of H(F) are finitely many, and each has fewer than mk preimages. So after discarding finitely many components, all values of g on A(e) lie in bins of e.
3. **Each A(e) goes k-to-one onto one bin of e.** Suppose q forces g(e, α) = S(β, u) with β = βⱼ(e). Apply automorphisms whose χ takes every possible value in R on e, moving the mentioned l to disjoint places. Together the images of q force that g maps A(e) onto the socks of β, and that α and α′ have the same value exactly when αⱼ = α′ⱼ. That is k-to-one. Let h(e) be the flag from e to β.
4. **h is a fair choice.** If all m flags of a bin β were picked, each sock of β would have mk preimages.
5. **h lies in W.** Permutations of ω that fix E make any two conditions with the same restriction to E compatible. So h is decided by the generic sets c(z) with z ∈ E, which means h ∈ W\[c(z) : z ∈ E\]. By Lemma C, h ∈ W, because h is coded by a set of reals.

So W has a fair choice on all but finitely many components of X. By Lemma B it has one on Y, which contradicts Lemma A. ∎

## What was checked

| Part | Check |
| --- | --- |
| Theorem 1: f is at most k-to-one and symmetric; every finitely supported symmetric g has a fibre of size at least k + s | Formal proof in Coq 8.18 with MathComp, for all n, k ≥ 2 and m ≥ 1, with no extra axioms |
| Theorem 1: exact value on one component | Exhaustive computer search over all symmetric maps, for 11 pairs (n, k) with m = n |
| Theorem 1: passing from the atom model to ZF | By hand, citing the Jech–Sochor theorem |
| Theorem 2 | By hand only |
| Theorem 3 | By hand; the slot rounding was also tested on more than 100,000 random instances |
| Theorem 4, Lemma A | By hand; combining the strategies was also tested by solving all games for 2,050 random winning sets at finite depth |
| Theorem 4, Lemma B | By hand; the cycle rule was also tested on 400 random graphs |
| Theorem 4, Lemma C and the forcing argument | By hand only |
| Question 5.2 being open | Literature search on 29 December 2026: the latest arXiv version (v4) still poses it, and Shen’s publication list and web searches showed no answer |

Theorem 4 is the longest argument and the one that most needs an expert’s eye. A literature search can miss an unpublished or very recent answer. No expert has reviewed these proofs.

## Still open

- Can the determinacy assumption in Theorem 4 be replaced by the consistency of ZF alone? For n = m = 2 it can, by Theorem 2.
- Which weak choice principle is equivalent to division for at-most-k-to-one maps? Choice for families of sets with at most k elements suffices, and ZF alone does not.

## Sources

- [Xiao Hu and Guozhen Shen, Boundedly finite-to-one functions](https://arxiv.org/pdf/2407.10183), Question 5.2
- [Guozhen Shen’s publication list](https://sites.google.com/view/gshen/publications)
- [Peter Doyle and Cecil Qiu, Division by four](https://arxiv.org/pdf/1504.01402)
- [Andrew Marks, A determinacy approach to Borel combinatorics](https://arxiv.org/pdf/1304.3830), Lemma 2.1 and Theorem 1.6
- Thomas Jech, *The Axiom of Choice*, North-Holland 1973, Chapter 6 (cited from memory, not opened for this document)
