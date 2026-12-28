# A constant bound for two-sparse prefix discrepancy

Zhonghan Wang · Preprint 2.0.0 · 28 December 2026

[Paper](two-sparse-prefix.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25709439) · [Lean 4 supplement](two-sparse-lean-v2.zip) · [Research page](https://wangzhonghan311.github.io/research/weighted-edge-prefix/)

For every prescribed finite sequence of real vectors with at most two nonzero entries per vector and ℓ₁ norm at most one, a single signing bounds the absolute value of every coordinate of every prefix by 3 × 2³²⁰. The bound is independent of dimension and length. For weighted edges with opposite signs and endpoint magnitudes at most 1/2, the prefix bound is 2³²⁰ and the same signing bounds every contiguous interval by 2³²¹. A finite distribution supplies the branching step in a proof using real prices on a binary tree. The Lean 4 supplement proves the weighted-edge theorem and the general two-sparse prefix bound. The scheduling applications are mathematical arguments outside the formalization. Liu and Reis also establish the constant bound in Two-sparse prefix Beck–Fiala (Hexagon 2612.09576v1), published before this revision. We give a proof based on a real-price inequality and supply the Lean source.

## What changed

Version 2 replaces the cube-root logarithmic bound in [version 1](https://doi.org/10.5281/zenodo.25672851) with an absolute constant. It includes the reduction for arbitrary real two-sparse columns and a finite distribution in Lemma 3. The result establishes existence. It does not supply a polynomial-time signing algorithm.

## Verification

The complete Lean source is in two-sparse-lean-v2.zip. Unpack it into a clean directory and follow README.md there. FiveClaims.lean gives five endpoints and an equivalence theorem for the one-sided optimum. Start with Original.lean for explicit signs, Main.lean for the edge theorem and SparseMain.lean for arbitrary two-sparse vectors. The only permitted axioms are propext, Classical.choice and Quot.sound. The formal claims exclude the scheduling applications and the appendix.

Use Lean 4.34.1 and mathlib4 d13f23b723b8a846827a245b89c10fc7d3f11612. Run python3 verify_stage3.py --replay from the extracted supplement with MATHLIB_DIR pointing to that checkout. The release does not include dependency caches. From the paper directory, run the following commands to check file integrity and build the PDF with Tectonic.

~~~sh
shasum -a 256 -c SHA256SUMS
SOURCE_DATE_EPOCH=1798416000 tectonic src/main.tex
~~~

## Contributions and licensing

Zhonghan Wang directed the research, specified the problem and the verification criteria, and takes responsibility for this paper. ChatGPT assisted with the mathematical arguments, literature comparisons, manuscript preparation and Lean formalization. A separate AI system reviewed an earlier draft of the mathematical argument.

The manuscript and source are under CC BY 4.0. Original Lean and Python code is under Apache 2.0.
