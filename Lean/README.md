# A constant bound for two-sparse prefix discrepancy

Lean 4 supplement, version 2.0.0. Zhonghan Wang, 28 December 2026.
The original Lean and Python sources are distributed under Apache 2.0.
The project does not redistribute Lean or mathlib.

## Statements

* Original.lean, EdgePrefix.original gives explicit real signs and closed, one-based intervals. The same signs work for all coordinates and all prefixes and intervals.
* Main.lean, EdgePrefix.main proves the frozen Spec.lean target using zero-based half-open intervals. EdgePrefix.gapMain gives the one-sided interval bound.
* SparseMain.lean, EdgePrefix.sparseMain proves the bound 3 times 2^320 for real columns with at most two nonzero entries and l1 norm at most one. It includes zero columns.
* TerminalClosed.lean proves Cube.branch and the terminal estimate. RoundSampleClosed.lean and Main.lean discharge the round argument. Conditional.lean supplies an intermediate implication used by Main.lean.
* The scheduling applications, the optimal-constant comparison as a whole and the appendix are outside these formalized claims. The proofs are existential.

## Reproduction

Use Python 3.9 or later, Git, Lean 4.34.1 and mathlib4 at commit d13f23b723b8a846827a245b89c10fc7d3f11612. With elan installed, start inside this unpacked directory. Keep the dependency checkout outside this directory.

~~~sh
export LEAN_BIN="$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
export MATHLIB_DIR="$PWD/../mathlib4"
elan toolchain install leanprover/lean4:v4.34.1
git clone https://github.com/leanprover-community/mathlib4.git "$MATHLIB_DIR"
git -C "$MATHLIB_DIR" checkout --detach d13f23b723b8a846827a245b89c10fc7d3f11612
imports="$PWD/mathlib-imports.txt"
(cd "$MATHLIB_DIR" && lake exe cache get $(cat "$imports"))
shasum -a 256 -c sources.sha256
python3 verify_stage3.py --replay
~~~

An existing checkout and cache at the same revision can be used instead.
The verifier builds all local modules into an empty temporary directory, rejects local axioms, checks theorem dependencies and the expanded statement, and runs 17 negative controls. The optional --replay flag runs the bundled Lean distribution's leanchecker in fresh mode on FiveClaims, including SparseMain, Main and Original. This reuses the Lean kernel. Allow several minutes and adequate memory. Successful verification ends in PASS. The only permitted axioms are propext, Classical.choice and Quot.sound. Mutation failures test the present proof and do not establish lower bounds.


## The five checks

FiveClaims.lean is an additional entry point atop the unchanged 150
modules. It gives the real-price estimate, the prefix bound, the joint
bound with a single signing, a literal minimum over signs of a maximum
over nonempty intervals and rows, and the general two-sparse estimate.
Theorem g_iff identifies the minimum-maximum statement with the witness
form for any real threshold. The uniform bound takes the infimum of all
valid thresholds at fixed dimension and sequence length. Window endpoints
index the n columns. The original Section 4 of arXiv:2202.02217v1
prints m at the upper endpoint. Here all windows are valid column
windows, including singletons, as in version 1 of this preprint.

For a separate Lake build from the root of this supplement, with elan
installed, run the following commands. Do not run both builds at once on
a low-memory machine.

~~~sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get $(cat mathlib-imports.txt)
lake build
lake env leanchecker --fresh -v FiveClaims
~~~
