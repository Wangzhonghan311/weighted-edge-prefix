# A constant bound for two-sparse prefix discrepancy

Zhonghan Wang · [Manuscript](paper/main.pdf) · [LaTeX](paper/main.tex) · [Archived proof and paper](https://doi.org/10.5281/zenodo.25709439)

Choose a sign for each column of a real matrix in its given order. If every column has at most two nonzero entries and their absolute values sum to at most one, a single choice keeps each running row sum bounded by 3 × 2^320 in absolute value. The constant is independent of the number of rows and columns.

## What the two statements check

* [EdgePrefix.original](Proof/Original.lean) proves Theorem 1. There are at least two rows and one column. Each column has two distinct designated endpoints with opposite orientations and independent magnitudes in the closed interval [0, 1/2]. Zero weights and repeated edges are allowed. One signing works for all rows, with bound 2^320 on all prefixes including the empty prefix and 2^321 on all nonempty contiguous intervals.
* [EdgePrefix.sparseBound](Proof/FiveClaims.lean) proves the explicit bound in Corollary 2. It allows arbitrary real signs of the entries, zero or singleton supports and empty dimensions. Boolean values encode the two signs. The comparison of optimal discrepancy functions in the paper is outside this statement.

This is an offline existence result. The two targets do not certify an efficient signing algorithm, the scheduling applications or the examples in the appendix.

## Sources and provenance

The [archived paper](https://doi.org/10.5281/zenodo.25709439), Section 1, gives both statements. The general case addresses [Conjecture 4](https://arxiv.org/abs/2202.02217v1). The proof passes through an inequality for prices on a binary tree. Lemma 3 uses a finite distribution and adapts [Hollom, Lemma 3.2](https://hexagonmath.org/abs/2612.00337v1). The accompanying manuscript identifies the analytical ingredients in Section 2. The proof and formalization were developed independently. No priority claim is made.

This branch ports the author's [Lean 4.34.1 development](https://github.com/Wangzhonghan311/weighted-edge-prefix/tree/9ff282c36a3853715af17286e4bf6f2d05cf61f9/Lean) to Lean 4.37.0-rc2 and the pinned Mathlib in lake-manifest.json. It updates imports, declaration visibility and proofs affected by API changes. The manuscript refers to the archived toolchain.

## Verification

Run these commands from the repository root with elan installed.

```sh
lake exe cache get
lake build Solution Challenge
lake env leanchecker --fresh Solution
```

[Challenge](Challenge.lean) contains two unproved reference statements for Comparator. [Solution](Solution.lean) imports the proofs without importing Challenge. The permitted axioms are propext, Classical.choice and Quot.sound. [Comparator configuration](comparator.json) names both targets.

Zhonghan Wang directed the project and specified the verification objectives. ChatGPT and OpenAI Codex assisted with the mathematical argument, manuscript, Lean proofs and checks. Gemini reviewed an earlier informal argument. Local checks include Lean compilation, comparison of the statements, axiom inspection and con-ron. No independent human certification is claimed.

The proof code is licensed under [Apache 2.0](LICENSE). The manuscript and its source in paper/ are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
