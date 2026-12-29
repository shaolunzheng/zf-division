# Dividing at-most-k-to-one maps without the axiom of choice

If n copies of a set A map to m copies of a set B and hit every point at most k times, how well can one copy of A be mapped to one copy of B? This repository answers the question in ZF, set theory without the axiom of choice.

> **Status: not peer reviewed.** The argument was found and written with Claude, an AI model by Anthropic. Only the parts marked below were checked by machine. Corrections are welcome as issues.

## Results

- For k = 1 the best guaranteed bound is ⌈m/n⌉.
- For k ≥ 2 it is mk, the trivial bound. For n, m ≥ 2 the proof assumes that ZF + AD (the axiom of determinacy) is consistent. The case n = m = 2 needs only the consistency of ZF.
- In permutation models the best bound is k + ⌊(m − 1)k/n⌋.

The case m = n gives a negative answer to Question 5.2 of Hu and Shen, [Boundedly finite-to-one functions](https://arxiv.org/abs/2407.10183), for all n, k ≥ 2. This answer needs only the consistency of ZF.

## Contents

| File | What it is |
|---|---|
| [PROOF.md](PROOF.md) | Full statements and proofs |
| [coq/division_counterexample.v](coq/division_counterexample.v) | Formal proof of the core of Theorem 1, with no extra axioms |
| [checks/division_checks.py](checks/division_checks.py) | Exhaustive search for small cases with m = n |
| [checks/general_checks.py](checks/general_checks.py) | Tests for general n and m, including the game argument |

## What was checked

| Part | Check |
|---|---|
| Theorem 1, core of the counterexample | Formal proof in Coq |
| Theorem 1, transfer from atoms to ZF | By hand, citing the Jech–Sochor theorem |
| Theorem 2 | By hand only |
| Theorem 3 | By hand, with numeric tests of the rounding step |
| Theorem 4, Lemmas A and B | By hand, with finite computer tests |
| Theorem 4, Lemma C and the forcing argument | By hand only |

## Running the checks

Coq 8.18 with MathComp 1.x:

```sh
cd coq && coqc division_counterexample.v
```

It should print "Closed under the global context" three times.

Python 3, no packages needed:

```sh
python3 checks/division_checks.py
python3 checks/general_checks.py
```
