# Stanley's Pure O-Sequence Conjecture for All Finite Rank-Five Matroids

**Qian Peng and Peiwei Wu** · Version 2.2.0 · December 14, 2026

[Paper (30 pp. PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean 4 formalization](lean/) · [Release v2.2.0](https://github.com/zxcipo753/stanley-conjecture-all-rank-five-matroids/releases/tag/v2.2.0) · [Zenodo v2.2.0](https://doi.org/10.5281/zenodo.25168221) · [Zenodo (latest)](https://doi.org/10.5281/zenodo.25071898)

> **100% Zero-Mathlib Lean 4.35.0 Quadruple-Kernel Verified (`lake --wfail build`, `leanchecker`, `leanchecker-paranoid`, Rust `nanoda_bin` — 4/4 `PASS_4K`):** Pure zero-dependency Lean 4 formalization (`external_packages: []`) under [`lean/`](lean/) covering **Theorem 1.1 and all 8 newly added theorems/lemmas/corollaries** of the 30-page paper (`25` `.lean` files, `41,787` lines, `829` named theorems / `4,682` public declarations, `36` explicit audit targets including `9` native `rfl` Spec-Gates and `StanleyRank5.Audit.verified_full_bundle`, `0 sorry`, `0 admit`, `0` custom axioms, `0 native_decide`, `0 unsafe`, `0` warnings; standard axioms `[propext, Classical.choice, Quot.sound]` only; independently replayed across `10,383` exported declarations / `7,137` theorems by `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda_bin` with `0` errors).

## Overview

Theorem 1.1 proves that the independence complex of every finite rank-five matroid has a pure $O$-sequence as its $h$-vector, allowing loops, coloops, and arbitrary parallel multiplicities without matroid enumeration or computer certificates. Theorem 1.2 and its companion results extend the first-difference, cogirth, shadow-defect, and nested-colex parallel-extension machinery to arbitrary rank, including the full-range cogirth inequality $(c-1)h_{j-1}\le j h_j$ with exact equality characterizations (Theorem 5.2), sharp sign and contraction-nesting bounds (Corollary 5.3), the two-miss comparison (Lemma 5.4), general first-circuit shadow defects (Lemma 6.2), the rank-four equivalence (Lemma 6.3), the strengthened parallel-extension lift (Lemma 8.1), and the sharp rank-six girth-and-cogirth-five corollary (Corollary 8.2).

## Lean 4 Formalization (100% Full-Paper Zero-Mathlib Quadruple-Kernel Verified)

In [`lean/StanleyRank5/SpecGate.lean`](lean/StanleyRank5/SpecGate.lean), `FinMatroid` encodes a finite matroid directly via a natural-valued rank function satisfying the cardinality bound, monotonicity, and submodularity, with **zero external packages** (`external_packages: []`). The definition of `hCoeff` matches equation (1) of the paper, and `HasPureHVector` requires a nonempty, duplicate-free, divisor-closed list of monomials all dividing monomials of a common degree with the prescribed count in every degree.

All nine headline and structural results are proved unconditionally from the finite rank axioms, matched by definitional `rfl` specification gates in [`lean/StanleyRank5/Audit.lean`](lean/StanleyRank5/Audit.lean), and bundled in `StanleyRank5.Audit.verified_full_bundle` (preserving `verified_bundle`):

| Paper Result | Lean Declaration | Module (`lean/StanleyRank5/`) | `rfl` Spec-Gate |
| --- | --- | --- | --- |
| Theorem 1.1 (Rank-5 Stanley conjecture) | `StanleyRank5.Case1QuadruplesAndMain.stanley_rank5_unconditional` | [Case1QuadruplesAndMain.lean](lean/StanleyRank5/Case1QuadruplesAndMain.lean) | `spec_gate_1_1` |
| Theorem 1.2 (Long circuits in arbitrary rank) | `StanleyRank5.FullPaper.thm_long_circuits` | [LongCircuits.lean](lean/StanleyRank5/LongCircuits.lean) | `spec_gate_1_2` |
| Theorem 5.2 (Full-range cogirth bound & equality) | `StanleyRank5.FullPaper.thm_harris` | [HarrisEquality.lean](lean/StanleyRank5/HarrisEquality.lean) · [HarrisRange.lean](lean/StanleyRank5/HarrisRange.lean) · [ActivitySwap.lean](lean/StanleyRank5/ActivitySwap.lean) | `spec_gate_5_2` |
| Corollary 5.3 (Signs & contraction nesting) | `StanleyRank5.FullPaper.cor_nest` | [GeneralRank.lean](lean/StanleyRank5/GeneralRank.lean) | `spec_gate_5_3` |
| Lemma 5.4 (Two-miss first-element bound) | `StanleyRank5.FullPaper.lem_twomiss` | [TwoMiss.lean](lean/StanleyRank5/TwoMiss.lean) | `spec_gate_5_4` |
| Lemma 6.2 (First-circuit shadow defects) | `StanleyRank5.FullPaper.lem_shadow_general` | [Shadow.lean](lean/StanleyRank5/Shadow.lean) | `spec_gate_6_2` |
| Lemma 6.3 (Exact rank-four criterion) | `StanleyRank5.FullPaper.lem_rank4_iff` | [Shadow.lean](lean/StanleyRank5/Shadow.lean) · [Rank4Lemma.lean](lean/StanleyRank5/Rank4Lemma.lean) | `spec_gate_6_3` |
| Lemma 8.1 (Strengthened parallel-extension lift) | `StanleyRank5.FullPaper.lem_lift_strengthened` | [ParallelLift.lean](lean/StanleyRank5/ParallelLift.lean) · [NestedColex.lean](lean/StanleyRank5/NestedColex.lean) | `spec_gate_8_1` |
| Corollary 8.2 (Rank-6 girth & cogirth $\ge 5$) | `StanleyRank5.FullPaper.cor_rank6_girth_cogirth_5` | [LongCircuits.lean](lean/StanleyRank5/LongCircuits.lean) · [Incidence.lean](lean/StanleyRank5/Incidence.lean) | `spec_gate_8_2` |

Supporting rank-five proof modules under `lean/StanleyRank5/` include [FibrePurity.lean](lean/StanleyRank5/FibrePurity.lean) (Theorem 2.2), [Case1Pairs.lean](lean/StanleyRank5/Case1Pairs.lean) and [Case1TriplesD2.lean](lean/StanleyRank5/Case1TriplesD2.lean) (Section 3 direct fibre construction), [CogirthSix.lean](lean/StanleyRank5/CogirthSix.lean) (Section 4 cogirth $\ge 6$), [CircuitAndSign.lean](lean/StanleyRank5/CircuitAndSign.lean) (Section 5), [Macaulay.lean](lean/StanleyRank5/Macaulay.lean) and [Colex.lean](lean/StanleyRank5/Colex.lean) (Section 6), and [TriangleSplitAndCase2.lean](lean/StanleyRank5/TriangleSplitAndCase2.lean) (Section 7).

### Quadruple-Kernel Verification Summary (`PASS_4K`)

| Checker | Scope | Result | Time |
| --- | --- | --- | --- |
| `lake --wfail build StanleyRank5` (`lean4:v4.35.0`, zero Mathlib) | All 25 Lean files (41,787 lines, 4,682 public declarations) | PASS (0 warnings) | 173.97 s |
| `leanchecker --from-export` | All 10,383 exported declarations | PASS (0 errors) | 109.48 s |
| `leanchecker-paranoid --from-export` | All 10,383 exported declarations | PASS (0 errors) | 134.26 s |
| Rust `nanoda_bin` (8 threads) | All 10,383 exported declarations (7,137 theorems) | PASS (0 errors) | 26.11 s |

Audit artifacts tracked in `lean/`: [`lean_audit_report.json`](lean/lean_audit_report.json), [`audit.log`](lean/audit.log), and [`check_lean.py`](lean/check_lean.py). The complete standalone proof-export archive `stanley_rank5_full_export.ndjson.gz` (`28,438,826` bytes, SHA-256 `3cd4f76e062368f454623e3ad9a8e1a9e0bdde90a7557e00d8f065fd927c6b8a`; uncompressed NDJSON `182,511,443` bytes, SHA-256 `4e829b726d5f2413d69b9d7a27516556c07ccf9627622ddb2c6b5b357a64de8c`) is attached to the [GitHub Release v2.2.0](https://github.com/zxcipo753/stanley-conjecture-all-rank-five-matroids/releases/tag/v2.2.0).

## Reproduction

To run the static Lean hygiene check, build the zero-Mathlib package, or replay the quadruple-kernel audit from `lean/` (requires `lean4:v4.35.0`, `leanexport`, `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda_bin` on `PATH`):

```sh
cd lean
python3 check_lean.py --static-only
lake --wfail build StanleyRank5
python3 check_lean.py --fresh --json-out replay.json
```

To replay the published standalone proof export directly without rebuilding Lean sources:

```sh
gunzip -k stanley_rank5_full_export.ndjson.gz
leanchecker --from-export stanley_rank5_full_export.ndjson
leanchecker-paranoid --from-export stanley_rank5_full_export.ndjson
nanoda_bin stanley_rank5_full_export.ndjson
```

The standalone Python supplement `verify_all.py` uses only the Python standard library; `verified_stdout.txt` records its output. From the repository root:

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -I -B verify_all.py
tectonic -X compile paper/main.tex
```
