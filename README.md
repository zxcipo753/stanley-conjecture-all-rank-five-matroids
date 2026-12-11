# Stanley's Pure O-Sequence Conjecture for All Finite Rank-Five Matroids

Qian Peng and Peiwei Wu

[Paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Zenodo](https://doi.org/10.5281/zenodo.25094531)

Theorem 1.1 gives a pure order ideal whose degree polynomial is the h-polynomial of the independence complex of any finite rank-five matroid. The ground set may contain loops, coloops and parallel classes of arbitrary size.

## Reading the proofs

The TeX source and PDF are in `paper/`. The paper uses three finite enumerations. The Lean development gives a second route to the same main theorem. The two routes share the distinction between an avoiding basis and a marked restriction at every basis.

In `lean/StanleyRank5/SpecGate.lean`, `FinMatroid` uses a natural-valued rank function on subsets of a finite ground set with the cardinality bound, monotonicity and submodularity. The definition of `hCoeff` is the coefficient expansion of (1), extended by zero beyond the rank. The conclusion `HasPureHVector` asks for a nonempty, duplicate-free list of monomials closed under division, with a common degree for the maximal elements and the prescribed count in every degree. This allows trailing zeros when coloops are present.

The main declaration is `StanleyRank5.Case1QuadruplesAndMain.stanley_rank5_unconditional`. Its type is `StanleyRank5.SpecGate.StanleyRank5Statement`. The two cases are proved internally. No Python output enters the statement as a premise.

| Paper | Lean declaration or module under `lean/StanleyRank5/` | Role |
| --- | --- | --- |
| Theorem 2.2 | `FibrePurity.hasPureHVector_of_fibreSystem` | A compatible system gives a pure realization. |
| Theorem 3.1, sufficiency | `Case1QuadruplesAndMain.rank5Fibre_isFibreSystem` | Direct construction using the pair, triple and quadruple arguments. The counts in Tables 1 and 2 belong to the Python enumeration. |
| Theorem 4.1, cogirth | `CogirthSix.cogirth_ge_six_of_inS5` | The five-point case uses `w5_refuted`, `checkRefute_sound` and `no_valid_array`. |
| Lemma 5.1 and Theorem 5.2 | `CircuitAndSign.circuit_decomp_h`, `circuit_decomp_g`, `harris_cogirth_bound` | The activity proof works on finite priority grids and bounds the effect of ties. |
| Section 6 | `Rank4Lemma.simple_g4_le_mac_g3`, `rank4_mac_lemma` | Quartic growth and the rank-four lemma. |
| Section 7 | `TriangleSplitAndCase2.triangle_split_mac`, `r8_core_sign_cert`, `quintic_mac_of_spanning_r8` | Triangle splitting and the spanning restriction. |
| Section 8 | `NestedColex.nested_colex_lift`, `TriangleSplitAndCase2.stanley_rank5_case2_of_all_bases_r8` | The saturated case supplies all hypotheses of the lift. |

The source files retain their audited bytes. For equation references in source comments, use the following correspondence.

| Module | Numbers in comments | Numbers in this PDF |
| --- | --- | --- |
| `CircuitAndSign` | (2)–(6) | (6)–(10), in order |
| `Rank4Lemma` | (11), (12) | (14), (15) |
| `TriangleSplitAndCase2` | (14), (15) | (18), (19) |

## Audit and reproduction

The saved report `lean/audit_report.json` records the source digests, theorem targets, axiom dependencies and checker outcomes. The main theorem and `StanleyRank5.Audit.verified_bundle` use only `propext`, `Classical.choice` and `Quot.sound`. The recorded run includes fresh replay, two Lean export replays and an independent Rust replay by nanoda. The report is the original audit record for the enclosed Lean sources.

To build the formal proof, enter `lean/` and run the following command with the pinned toolchain.

```sh
lake --wfail build StanleyRank5
```

For a fresh audit in the same directory, make `leanexport`, `leanchecker`, `leanchecker-paranoid` and `nanoda_bin` available on the Lake environment's PATH. The command below writes a separate report.

```sh
python3 check_lean.py --fresh --json-out replay.json
```

The standalone Python verifier uses the standard library. Checks 1–3 reproduce the enumerations in Sections 3 and 4. Checks 4–9 cover examples and auxiliary identities. The file `verified_stdout.txt` contains the recorded output. From the package root, the following commands check the files, reproduce the Python checks and build the paper.

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -I -B verify_all.py
tectonic -X compile paper/main.tex
```
