# Stanley's Pure O-Sequence Conjecture for All Finite Rank-Five Matroids

**Authors:** Qian Peng (corresponding author, `qianpeng@student.unimelb.edu.au`, ORCID `0009-0009-2486-2485`) and Peiwei Wu (ORCID `0009-0008-3096-1669`)

**Preprint DOI:** [10.5281/zenodo.25073896](https://doi.org/10.5281/zenodo.25073896) (Concept DOI: [10.5281/zenodo.25071898](https://doi.org/10.5281/zenodo.25071898))

## Overview

This repository accompanies the preprint *Stanley's Pure $O$-Sequence Conjecture for All Finite Rank-Five Matroids*, which proves Stanley's 1977 conjecture **unconditionally** for every finite matroid of rank five---with no representability or excluded-minor assumption, with arbitrary loops and parallel multiplicities, and completely self-contained back to standard textbook matroid theory, Macaulay's 1927 theorem, and three finite enumerations (zero unrefereed-preprint dependencies, zero external matroid catalogues).

The proof splits along a sharp dichotomy on the simplification $P = \operatorname{si}(M)$:

1. **Avoiding-basis case (Sections 2--3).** We first give a self-contained proof in all ranks of the fibre-system purity theorem (via series-class inclusion--exclusion for the $h$-polynomial and a permutation-box decomposition of exterior avoiding strata for purity), together with an explicit two-variable staircase ideal realizing every corank-two $h$-vector. We then prove that a basis $B$ of an arbitrary finite rank-five matroid $M$ carries a fibre system if and only if no three nonbasis elements form a single marked eight-element binary restriction $R_8$ (with $R_8/e_0 \cong F_7^*$). All $15{,}314$ marked rank-three dual frames and all $141{,}459$ ordered short-support quadruple records are constructed from first principles via rank-three geometry and dual rank-four modular cuts.
2. **Saturated-core case (Sections 4--8).** For the infinite residual class $\mathcal{S}_5$ of simple rank-five matroids in which every basis sees $R_8$ (including $\mathrm{PG}(4,2^k)$ for all $k \ge 1$), every $P \in \mathcal{S}_5$ is $3$-connected and has cogirth at least $6$ (with $c^*=5$ excluded by an exact $18{,}158$-node partition-array backtracking search). Combining a random-priority Harris correlation inequality $h_{r-1}(M) \le \frac{r}{c^*(M)-1}h_r(M)$ for universal first-difference nonnegativity and contraction nesting, a self-contained rank-three criterion (monomial-block construction for $k \ge 4$ classes and an elementary graded-algebra quotient for $k = 3$ classes), a rank-four shadow lemma, a three-term triangle-splitting rule proved via a closure-preserving injective circuit matching, and a binary-core sign certificate on $R_8$ that persists in arbitrary nonrepresentable extensions, we verify all hypotheses of a nested colex parallel-extension lift for every $P \in \mathcal{S}_5$, yielding an explicit pure order ideal for every parallel extension of every $P \in \mathcal{S}_5$.

## Repository Contents

- `paper/main.tex` --- Complete LaTeX source of the manuscript (builds with zero warnings under Tectonic).
- `paper/main.pdf` --- Compiled 26-page manuscript PDF.
- `verify_all.py` --- Standalone, catalogue-free, pure Python 3.12 standard-library verifier (zero `assert` statements; every invariant raises `RuntimeError` on failure; deterministic under `-I -B` and `-O`).
- `verified_stdout.txt` --- Exact recorded output of `verify_all.py`.
- `CITATION.cff`, `.zenodo.json`, `LICENSE`, `SHA256SUMS.txt` --- Citation, archival metadata, checksums, and dual licensing (CC BY 4.0 for manuscript/docs, MIT for `verify_all.py`).

## Reproducing the Verification and Manuscript

### 1. Run the standalone verifier (~58 seconds, pure Python 3.12 stdlib)

```bash
python3 -W error -I -B verify_all.py
python3 -W error -O verify_all.py
```

Both invocations produce byte-identical output matching `verified_stdout.txt`, certifying:
- **Check 1 (Proof certificate, Theorem 3.1):** `1, 2, 4, 9, 23, 68` simple rank-3 geometries $\to$ `15,314` marked frames $\to$ `1,772` ordered positive-rank records $\to$ unique obstruction class $R_8$ (`28` frames).
- **Check 2 (Proof certificate, Theorem 3.1):** Catalogue-free dual rank-4 modular-cut generation from all `70` size-7 and `25` size-6 loopless rank-3 hyperplanes (`183` unique $N_8$'s) $\to$ `141,459` ordered records, `50` inherited $R_8$ failures, `0` new failures.
- **Check 3 (Proof certificate, Theorem 4.1):** Exact cogirth $\ge 6$ exclusion for $\mathcal{S}_5$ (`0` all-high-incidence 5-graphs; `0` partition-array solutions at $w=4$ in `20` nodes and $w=5$ in `18,158` nodes; positive controls on $\mathrm{PG}(4,2)\setminus L$).
- **Checks 4--8 (Structural & base-case controls):** `30,516` Macaulay arithmetic checks, `122,874` $\Phi_v^{(j)}$ checks, `24` direct line-defect matroids; `2,001` direct-sum sign controls and Rank-4 Lemma checks; exhaustive audit of all `1,278` labelled simple $R_8+e$ modular cuts (`965` provably non-representable); explicit triangle-splitting matchings on $\mathbb{F}_4$ ($U_{2,4}$, $S_8$), non-representable 10-point, Vamós $V_8$, and `40` $R_8+e$ extensions; and nested colex lift checks on $\mathrm{PG}(4,q)$, $\mathrm{PG}(4,2)\setminus L$, and $U_{5,11}$.
- **Check 9 (Explicit monomial-ideal audit, Sections 2--3):** Verifies the explicit staircase ideal of Proposition 2.3 across all `229` corank-2 isomorphism classes ($n \le 9$), verifies $R_8$ rejection and $R_8$ plus a free point (both failure on the $R_8$ basis and success on an avoiding basis), and explicitly constructs the full based monomial ideals $P^*(\mathcal{F})$ and exterior sets $\mathcal{D}_S$ (`8,587` verified monomials) across `70` rank-signature-distinct rank-5 matroids via the single-pass Case 1 descending-lexicographic rule.

### 2. Compile the manuscript

```bash
cd paper && tectonic -X compile main.tex
```

## Author Contributions and Use of AI

Qian Peng and Peiwei Wu conceived the research program, posed the problem of closing Stanley's conjecture for all finite rank-five matroids, directed the proof strategy, and take responsibility for the content of the paper. AI assistants (Codex and Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.

## License

The manuscript, documentation, and verification output are licensed under CC BY 4.0; `verify_all.py` is licensed under the MIT License. See `LICENSE` for details.
