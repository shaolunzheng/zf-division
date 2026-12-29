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

- Whether the bound is mk does not depend on k ≥ 2. For n, m ≥ 2 it is equivalent to a statement about sets of reals: ZF does not prove that a certain space of tree colourings has a "fair choice" (Theorem 5).

The case m = n gives a negative answer to Question 5.2 of Hu and Shen, [Boundedly finite-to-one functions](https://arxiv.org/abs/2407.10183), for all n, k ≥ 2. This answer needs only the consistency of ZF.

**Still open:** can the exact value mk be proved from the consistency of ZF alone, without AD? This is Question 9.1 in the paper. It is known for n = m = 2.

## Contents

| Path | What it is |
|---|---|
| [`paper/`](paper) | The paper: LaTeX source and PDF |
| [`lean/`](lean) | Lean 4 proofs of the combinatorial parts of Theorems 1, 3 and 4 |
| [`coq/`](coq) | A second formal proof of the core of Theorem 1, in Coq |
| [`checks/`](checks) | Python tests on small and random cases |

## What was checked

| Part of the paper | Check |
|---|---|
| Theorem 1, core of the counterexample | Formal proof in Lean and in Coq |
| Theorem 1, transfer from atoms to ZF | By hand, citing the Jech–Sochor theorem |
| Theorem 2 | By hand only |
| Theorem 3, final estimate | Formal proof in Lean |
| Theorem 3, the rest | By hand, with numeric tests of the rounding step |
| Theorem 4, Lemma 6.2 (determinacy excludes a fair choice) | Formal proof in Lean, with determinacy as a hypothesis |
| Theorem 4, the map f and Step 4 | Formal proof in Lean |
| Theorem 4, Lemma 6.3 | By hand, with finite computer tests |
| Theorem 4, Lemmas 6.4 and 6.5 and the forcing argument | By hand only |
| Theorem 5 | By hand, with tests of Proposition 7.3 on random finite maps |

## The Lean proofs

| File | Main statement | Part of the paper |
|---|---|---|
| [`Counterexample.lean`](lean/ZFDivision/Counterexample.lean) | `question_5_2`: f is at most k-to-one, but no map A → B with a finite support is | Theorem 1 |
| [`Slots.lean`](lean/ZFDivision/Slots.lean) | `slot_bound`: the final estimate | Theorem 3 |
| [`Game.lean`](lean/ZFDivision/Game.lean) | `no_fair_choice`: if the games are determined, there is no fair choice | Lemma 6.2 |
| [`Socks.lean`](lean/ZFDivision/Socks.lean) | `f_atMost`, `f_atLeast`: f is exactly k-to-one; `fair_of_symmetric`: a symmetric map below the bound mk gives a fair choice | Theorem 4 |

The definitions to check by eye are at the top of each file, and in [`Fibres.lean`](lean/ZFDivision/Fibres.lean) and [`Model.lean`](lean/ZFDivision/Model.lean).

**What is not formalized.** The steps that connect these statements to models of ZF: the Jech–Sochor theorem, symmetric extensions, HOD and L(ℝ), and all of Theorems 2 and 5. As far as we know, no Lean library contains permutation models, symmetric extensions or HOD, so this would be a large project of its own.

The proofs use Lean's standard axioms, which include a form of choice. That is no contradiction. For example, the permutation model is studied from outside, in a universe where choice holds, and "lies in the model" is expressed by the condition of having a finite support.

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
python3 checks/type_checks.py
cd paper && latexmk -pdf zf-division.tex     # rebuilds the PDF
```

## Licence

- Code (everything outside `paper/`): [Apache License 2.0](LICENSE)
- Paper (everything in `paper/`): [Creative Commons Attribution 4.0](paper/LICENSE)

Copyright 2026 Shaolun Zheng.
