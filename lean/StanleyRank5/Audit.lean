import StanleyRank5.SpecGate
import StanleyRank5.Macaulay
import StanleyRank5.Colex
import StanleyRank5.MatroidBasic
import StanleyRank5.NestedColex
import StanleyRank5.CircuitAndSign
import StanleyRank5.CogirthSix
import StanleyRank5.Rank4Lemma
import StanleyRank5.TriangleSplitAndCase2
import StanleyRank5.FibrePurity
import StanleyRank5.Case1Pairs
import StanleyRank5.Case1TriplesD2
import StanleyRank5.Case1QuadruplesAndMain
import StanleyRank5.HarrisEquality
import StanleyRank5.LongCircuits

namespace StanleyRank5.Audit

open StanleyRank5.SpecGate
open StanleyRank5.Macaulay
open StanleyRank5.Colex
open StanleyRank5.MatroidBasic
open StanleyRank5.NestedColex
open StanleyRank5.CircuitAndSign
open StanleyRank5.CogirthSix
open StanleyRank5.Rank4Lemma
open StanleyRank5.TriangleSplitAndCase2
open StanleyRank5.FibrePurity
open StanleyRank5.Case1TriplesD2
open StanleyRank5.Case1QuadruplesAndMain

open StanleyRank5.FullPaper

/-- The original headline and the eight additional numbered results are
    compared with independently stated propositions by definitional equality. -/
theorem spec_gate_1_1 : StanleyRank5Statement =
    (∀ (n : Nat) (M : FinMatroid n), M.rank = 5 → HasPureHVector M) := rfl

theorem spec_gate_1_2 : Theorem1_2_Statement =
    (∀ (p : Nat) (P : FinMatroid p) (c : Nat), IsSimple P → 3 ≤ P.rank →
        GirthGe P (P.rank - 1) → P.HasCogirth c →
        ((5 ≤ c ∧ 2 * P.rank ≤ (c - 4) * (p - P.rank) + c) ∨ 2 * P.rank ≤ c * (c - 3)) →
        ∀ (n : Nat) (M : FinMatroid n), ParallelExtension P M →
          (HasPureHVector M ∧ ∀ J, HasOSequenceGVector (contractSub M J)) ∧ (2 * P.rank ≤ c * (c - 3) →
            ∀ J j, j ≤ (contractSub M J).rank → 0 < (contractSub M J).gCoeff j)) := rfl

theorem spec_gate_5_2 : Theorem5_2_Statement =
    (∀ (n : Nat) (M : FinMatroid n) (c : Nat), 1 ≤ M.rank → 2 ≤ c →
        (CogirthGe M c → ∀ j, 1 ≤ j → j ≤ M.rank → ((c - 1 : Nat) : Int) * M.hCoeff (j - 1) ≤ (j : Int) * M.hCoeff j) ∧
        (M.HasCogirth c →
          (((c - 1 : Nat) : Int) * M.hCoeff (M.rank - 1) = (M.rank : Int) * M.hCoeff M.rank ↔
            classCount M = M.rank ∧ (∀ F ∈ flatsOfRank M 1, card F = c) ∧ nonloopCount M = M.rank * c) ∧
          ∀ j, 1 ≤ j → j < M.rank → (((c - 1 : Nat) : Int) * M.hCoeff (j - 1) = (j : Int) * M.hCoeff j ↔ j = 1 ∧
            ∀ A, sub A (nonloops M) → card A ≤ M.rank → M.isIndep A = true))) := rfl

theorem spec_gate_5_3 : Corollary5_3_Statement =
    (∀ (n : Nat) (M : FinMatroid n), 1 ≤ M.rank →
        (∀ j, 1 ≤ j → j ≤ M.rank → CogirthGe M (j + 1) → 0 ≤ M.gCoeff j) ∧
        ∀ e, ¬ IsLoop M e → ∀ j, j < M.rank →
          (CogirthGe M j ∨ (IsSimple M ∧ 2 ≤ j ∧ CogirthGe M (max 2 (j - 1)))) →
          (contractElem M e).gCoeff j ≤ M.gCoeff j) := rfl

theorem spec_gate_5_4 : Lemma5_4_Statement =
    (∀ (n : Nat) (M : FinMatroid n) (m c : Nat), Loopless M → 3 ≤ M.rank →
        n = M.rank + m → GirthGe M (M.rank - 1) → CogirthGe M c → 5 ≤ c →
        2 * M.rank ≤ (c - 4) * m + c →
        M.hCoeff (M.rank - 1) ≤ M.hCoeff M.rank ∧
        (2 * M.rank < (c - 4) * m + c ∨ m = c → M.hCoeff (M.rank - 1) < M.hCoeff M.rank)) := rfl

theorem spec_gate_6_2 : Lemma6_2_Statement =
    (∀ (n : Nat) (M : FinMatroid n) (j : Nat), Loopless M → M.rank + 1 ≤ n →
        2 ≤ j → j < M.rank → (∀ A, card A = j - 1 → M.isIndep A = true) →
      let v := n - M.rank - 1
      (∀ i, 1 ≤ i → i < j → defect M v i = 0) ∧
      defect M v j = (sumNat ((flatsOfRank M (j - 1)).map (fun F => binom (card F) j)) : Int) ∧
      defect M v (j + 1) =
        sumInt ((flatsOfRank M (j - 1)).map (fun F =>
          ((v : Int) + (j : Int) - (card F : Int)) * (binom (card F) j : Int) +
          (binom (card F) (j + 1) : Int))) + (circuitCount M (j + 1) : Int) ∧
      (0 ≤ M.gCoeff j → M.gCoeff (j + 1) ≤ (mac j (M.gCoeff j).toNat : Int))) := rfl

theorem spec_gate_6_3 : Lemma6_3_Statement =
    (∀ (n : Nat) (R : FinMatroid n), R.rank = 4 →
        (IsOSequence 4 (TopClipped R) ↔ 0 ≤ R.gCoeff 1 ∧ 0 ≤ R.gCoeff 2 ∧ 0 ≤ R.gCoeff 3) ∧
        (IsColoopless R ∨ 5 ≤ classCount R → 0 ≤ R.gCoeff 3 → IsOSequence 4 (TopClipped R))) := rfl

theorem spec_gate_8_1 : Lemma8_1_Statement =
    (∀ (m : Nat) (P : FinMatroid m), IsSimple P → (∀ I, P.isIndep I = true →
          (1 ≤ P.rank - card I → IsColoopless (contractSub P I)) ∧
          HasOSequenceGVector (contractSub P I) ∧
          ∀ e, I e = false → P.isIndep (ins e I) = true → ∀ j, j < P.rank - card I →
            (contractSub P (ins e I)).gCoeff j ≤ (contractSub P I).gCoeff j) →
        ∀ (n : Nat) (M : FinMatroid n), ParallelExtension P M → (HasPureHVector M ∧ ∀ J, HasOSequenceGVector (contractSub M J))) := rfl

theorem spec_gate_8_2 : Corollary8_2_Statement =
    (∀ (p : Nat) (P : FinMatroid p), P.rank = 6 → GirthGe P 5 → CogirthGe P 5 →
        ∀ (n : Nat) (M : FinMatroid n), ParallelExtension P M → (HasPureHVector M ∧ ∀ J, HasOSequenceGVector (contractSub M J))) := rfl

/-- All previously bundled conclusions together with the eight paper statements. -/
theorem verified_full_bundle :
    (StanleyRank5Statement ∧
    (∀ d a b, 1 ≤ d → mac d a + mac d b ≤ mac d (a + b)) ∧
    (∀ m d c, IsMacSeq d c → c 1 ≤ m →
      IsOrderIdeal (colexIdeal m d c) ∧ ∀ j, layerCount (colexIdeal m d c) j = if j ≤ d then c j else 0)) ∧
    Theorem1_2_Statement ∧
    Theorem5_2_Statement ∧
    Corollary5_3_Statement ∧
    Lemma5_4_Statement ∧
    Lemma6_2_Statement ∧
    Lemma6_3_Statement ∧
    Lemma8_1_Statement ∧
    Corollary8_2_Statement :=
  ⟨⟨stanley_rank5_unconditional,
   fun _ a b hd => mac_super hd a b,
   fun _ _ _ hm hcm => ⟨colexIdeal_isOrderIdeal hm hcm, colexIdeal_layerCount hm hcm⟩⟩,
   thm_long_circuits,
   thm_harris,
   cor_nest,
   lem_twomiss,
   lem_shadow_general,
   lem_rank4_iff,
   lem_lift_strengthened,
   cor_rank6_girth_cogirth_5⟩

/-- Preserve the original public type, including its two nested projections. -/
theorem verified_bundle :
    StanleyRank5Statement ∧
    (∀ d a b, 1 ≤ d → mac d a + mac d b ≤ mac d (a + b)) ∧
    (∀ m d c, IsMacSeq d c → c 1 ≤ m →
      IsOrderIdeal (colexIdeal m d c) ∧ ∀ j, layerCount (colexIdeal m d c) j = if j ≤ d then c j else 0) :=
  verified_full_bundle.1

end StanleyRank5.Audit

#print axioms StanleyRank5.Case1QuadruplesAndMain.stanley_rank5_unconditional
#print axioms StanleyRank5.Macaulay.mac_super
#print axioms StanleyRank5.Colex.colexIdeal_isOrderIdeal
#print axioms StanleyRank5.Colex.colexIdeal_layerCount
#print axioms StanleyRank5.CircuitAndSign.harris_cogirth_bound
#print axioms StanleyRank5.Rank4Lemma.rank4_mac_lemma
#print axioms StanleyRank5.NestedColex.nested_colex_lift
#print axioms StanleyRank5.FullPaper.thm_harris_full
#print axioms StanleyRank5.FullPaper.thm_harris_equality
#print axioms StanleyRank5.FullPaper.thm_harris_top_equality
#print axioms StanleyRank5.FullPaper.harris_below_lower_bound
#print axioms StanleyRank5.FullPaper.cor_nest_sign
#print axioms StanleyRank5.FullPaper.cor_nest_contraction
#print axioms StanleyRank5.FullPaper.cogirth_spec
#print axioms StanleyRank5.FullPaper.cogirth_ge_iff
#print axioms StanleyRank5.FullPaper.hasCogirth_iff
#print axioms StanleyRank5.FullPaper.realize_o
#print axioms StanleyRank5.FullPaper.thm_long_circuits
#print axioms StanleyRank5.FullPaper.thm_harris
#print axioms StanleyRank5.FullPaper.cor_nest
#print axioms StanleyRank5.FullPaper.lem_twomiss
#print axioms StanleyRank5.FullPaper.lem_shadow_general
#print axioms StanleyRank5.FullPaper.lem_rank4_iff
#print axioms StanleyRank5.FullPaper.lem_lift_strengthened
#print axioms StanleyRank5.FullPaper.cor_rank6_girth_cogirth_5
#print axioms StanleyRank5.Audit.spec_gate_1_1
#print axioms StanleyRank5.Audit.spec_gate_1_2
#print axioms StanleyRank5.Audit.spec_gate_5_2
#print axioms StanleyRank5.Audit.spec_gate_5_3
#print axioms StanleyRank5.Audit.spec_gate_5_4
#print axioms StanleyRank5.Audit.spec_gate_6_2
#print axioms StanleyRank5.Audit.spec_gate_6_3
#print axioms StanleyRank5.Audit.spec_gate_8_1
#print axioms StanleyRank5.Audit.spec_gate_8_2
#print axioms StanleyRank5.Audit.verified_full_bundle
#print axioms StanleyRank5.Audit.verified_bundle
