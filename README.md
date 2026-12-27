# A cube-root logarithmic bound for prefix discrepancy of weighted edge vectors

**Zhonghan Wang · Preprint 1.0.0 · 27 December 2026**

[Paper](two-sparse-prefix.pdf) · [DOI 10.5281/zenodo.25672851](https://doi.org/10.5281/zenodo.25672851) · [LaTeX source](src/main.tex) · [Checks](code/) · [Research page](https://wangzhonghan311.github.io/research/weighted-edge-prefix/)

For an ordered sequence of $n$ vectors $a e_i-b e_j$ with $i\ne j$ and $a,b\in[0,1/2]$, Theorem 1 gives one signing whose maximum absolute coordinate over all prefixes is $O((\log(2n))^{1/3})$. The same order holds for all consecutive intervals. Section 7 gives applications to the maximum and total flow-time relaxations for unrelated machines.

The theorem is existential. Whether an absolute constant suffices for the one-sided interval problem remains open.

## Reproduce the finite checks

Run the following from the root of this package with Python 3.11 or later. No third-party packages are needed.

~~~sh
python3 -I -S -B code/verify.py
shasum -a 256 -c SHA256SUMS
~~~

The verifier compares each output with the accompanying text file. It then checks that four separate algebraic errors cause assertion failures.

| Program | Scope |
| --- | --- |
| tree.py | Exact elimination for small binary trees, matching primal and dual values, and exhaustive sign enumeration. Includes 215 nonzero words of length three from the six displayed columns in the script. |
| branches.py | Two discrete input distributions, each with 16 histories of length four. Checks label laws and common controls. |
| potential.py | Exact enumeration of tie blocks in dimension three. Checks 1,458 segments at the endpoints and midpoint, plus two one-batch scheduling examples. |
| thresholds.py | 2,251 rational checks of the normalization and gain thresholds. |

These tests illustrate individual steps. The paper gives the proofs for unrestricted sizes. In tree.txt the field leaf-needed counts returned certificates with positive terminal cost. Another optimal certificate for the same word could have zero terminal cost.

## Build the paper

The bibliography is embedded in the source. With Tectonic and a populated TeX bundle, run

~~~sh
SOURCE_DATE_EPOCH=1798329600 tectonic --only-cached src/main.tex
~~~

This writes src/main.pdf. The distributed PDF is two-sparse-prefix.pdf. Font and engine versions can affect binary reproducibility.

## Contributions and licensing

Zhonghan Wang directed the research, specified the problem and the verification criteria, and takes responsibility for the paper. ChatGPT assisted with mathematical derivations, proof checks, literature comparisons, verification code and manuscript preparation.

The paper and its LaTeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original Python programs are licensed under the [Apache License 2.0](code/LICENSE).
