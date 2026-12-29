# Dividing at-most-k-to-one maps without the axiom of choice

[![Lean](https://github.com/shaolunzheng/zf-division/actions/workflows/lean.yml/badge.svg)](https://github.com/shaolunzheng/zf-division/actions/workflows/lean.yml)

**Shaolun Zheng** · proofs found by Claude (Anthropic)

If n copies of a set A map to m copies of a set B and hit every point at most k times, how well can one copy of A be mapped to one copy of B? This repository answers the question in ZF, set theory without the axiom of choice.

**[Read the paper (PDF)](paper/zf-division.pdf)**

> **Status: not peer reviewed.** The proofs were found by Claude (Claude Opus 5.6), an AI model made by Anthropic, in a conversation with Shaolun Zheng, who set the task and asked for the general version. Claude also wrote the text and the code. No expert has checked the paper yet. Corrections are welcome as [issues](https://github.com/shaolunzheng/zf-division/issues).

## Results

- For k = 1 the best guaranteed bound is ⌈m/n⌉.
- For k ≥ 2 it is mk, the trivial bound. For n, m ≥ 2 the proof assumes that ZF + AD (the axiom of determinacy) is consistent. The case n = m = 2 needs only the consistency of ZF.
- In permutation models the best bound is k + ⌊(m − 1)k/n⌋.

The case m = n gives a negative answer to Question 5.2 of Hu and Shen, [Boundedly finite-to-one functions](https://arxiv.org/abs/2407.10183), for all n, k ≥ 2. This answer needs only the consistency of ZF.

## Contents

| Path | What it is |
|---|---|
| [`paper/`](paper) | The paper: LaTeX source and PDF |
| [`lean/`](lean) | Lean 4 proof of the core of Theorem 1 |
| [`coq/`](coq) | A second formal proof of the same core, in Coq |
| [`checks/`](checks) | Python tests on small and random cases |

## What was checked

| Part of the paper | Check |
|---|---|
| Theorem 1, core of the counterexample | Formal proof in Lean and in Coq |
| Theorem 1, transfer from atoms to ZF | By hand, citing the Jech–Sochor theorem |
| Theorem 2 | By hand only |
| Theorem 3 | By hand, with numeric tests of the rounding step |
| Theorem 4, Lemmas 6.2 and 6.3 | By hand, with finite computer tests |
| Theorem 4, Lemma 6.4 and the forcing argument | By hand only |

## The Lean proof

The main statement is `question_5_2` in [`lean/ZFDivision/Counterexample.lean`](lean/ZFDivision/Counterexample.lean). It says that the map f from n × A to n × B is at most k-to-one, but that no map from A to B with a finite support is. The definitions to check by eye are in [`Fibres.lean`](lean/ZFDivision/Fibres.lean) and [`Model.lean`](lean/ZFDivision/Model.lean).

The proof uses Lean's standard axioms, which include a form of choice. That is no contradiction. The permutation model is studied from outside, in a universe where choice holds, and "lies in the model" is expressed by the condition of having a finite support.

To check it yourself, [install Lean](https://lean-lang.org/install/) and run:

```sh
cd lean
lake build
lake env lean Check.lean   # shows the statements and the axioms used
```

There are no dependencies, so this takes a few seconds after Lean is installed.

## Other checks

```sh
cd coq && coqc division_counterexample.v     # Coq 8.18 with MathComp 1.x
python3 checks/division_checks.py            # Python 3, no packages needed
python3 checks/general_checks.py
cd paper && latexmk -pdf zf-division.tex     # rebuilds the PDF
```

## Licence

- Code (everything outside `paper/`): [Apache License 2.0](LICENSE)
- Paper (everything in `paper/`): [Creative Commons Attribution 4.0](paper/LICENSE)

Copyright 2026 Shaolun Zheng.
