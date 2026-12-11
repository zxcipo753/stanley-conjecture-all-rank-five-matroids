import StanleyRank5.SpecGate
import StanleyRank5.Macaulay
import StanleyRank5.Colex
import StanleyRank5.MatroidBasic
import StanleyRank5.NestedColex
import StanleyRank5.CircuitAndSign
import StanleyRank5.CogirthSix
import StanleyRank5.FibrePurity
import StanleyRank5.Case1Pairs

namespace StanleyRank5.Case1TriplesD2

open StanleyRank5.SpecGate
open StanleyRank5.Macaulay
open StanleyRank5.Colex
open StanleyRank5.MatroidBasic
open StanleyRank5.NestedColex
open StanleyRank5.CircuitAndSign
open StanleyRank5.CogirthSix
open StanleyRank5.FibrePurity
open StanleyRank5.Case1Pairs

/-! # Section 1: Geometry of Dead `d_S = 2` Triples & Disjoint Complement Blocks `A_i` -/

/-- Complement of fundamental support inside basis `B`: `A_i := B \ P_i`. -/
def compA {n : Nat} (M : FinMatroid n) (B : Subset n) (i : Fin n) : Subset n :=
  sdiff B (fundSupp M B i)

/-- For a rank-5 matroid, any dead triple `S` with `stratumDeg M B S = 2` satisfies:
    `stratumP M B S = B`, `privUnion M B S = S`, every `privBlock M B S x = sing x`,
    and every `baseline M B S x = 1`. -/
theorem tripleD2_geometry {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hS3 : card S = 3)
    (hdeadS : isDeadB M B S = true) (hd2 : stratumDeg M B S = 2) :
    stratumP M B S = B ∧
    privUnion M B S = S ∧
    (∀ x : Fin n, S x = true → privBlock M B S x = sing x) ∧
    (∀ x : Fin n, S x = true → baseline M B S x = 1) := by
  have ⟨hKrk, hle, _⟩ := stratumK_rank_and_coloopless M hB hSB hdeadS
  have hP_sub : sub (stratumP M B S) B := stratumP_sub_B M B S
  have hP_le5 : card (stratumP M B S) ≤ 5 := by
    have := card_mono hP_sub; rw [hB.2, hr] at this; exact this
  have hS_sub_U : sub S (privUnion M B S) := fun x hSx => by
    unfold privUnion; rw [List.any_eq_true]; exact ⟨x, List.mem_finRange x, by unfold privBlock; simp [hSx]⟩
  have hU_ge3 : 3 ≤ card (privUnion M B S) := by have := card_mono hS_sub_U; omega
  have hP5 : card (stratumP M B S) = 5 := by omega
  have hU3 : card (privUnion M B S) = 3 := by omega
  have hP_eq : stratumP M B S = B := eq_of_sub_of_card_eq hP_sub (by rw [hB.2, hr, hP5])
  have hU_eq : privUnion M B S = S := (eq_of_sub_of_card_eq hS_sub_U (by omega)).symm
  have hW_eq : ∀ x : Fin n, S x = true → privBlock M B S x = sing x := by
    intro x hSx; apply subset_ext; intro z; unfold sing
    by_cases hzx : z = x
    · subst hzx; unfold privBlock; simp
    · simp only [decide_eq_false hzx]
      cases hW : privBlock M B S x z; rfl; exfalso
      have hzU : privUnion M B S z = true := by
        unfold privUnion; rw [List.any_eq_true]; exact ⟨x, List.mem_finRange x, by simp [hSx, hW]⟩
      rw [hU_eq] at hzU
      unfold privBlock at hW; simp only [decide_eq_false hzx, Bool.false_or] at hW
      have hzB := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hW).1).1
      have := hSB z hzU; unfold compl at this; rw [hzB] at this; exact Bool.noConfusion this
  exact ⟨hP_eq, hU_eq, hW_eq, fun x hSx => by unfold baseline; simp [hSx, hW_eq x hSx, card_sing]⟩

/-- For a dead `d_S = 2` triple `S = {i0, i1, i2}`, the complement blocks `A_x = B \ P_x`
    are PAIRWISE DISJOINT for distinct `x ≠ y ∈ S`! -/
theorem compA_disj {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hS3 : card S = 3)
    (hdeadS : isDeadB M B S = true) (hd2 : stratumDeg M B S = 2)
    {x y : Fin n} (hSx : S x = true) (hSy : S y = true) (hne : x ≠ y) :
    inter (compA M B x) (compA M B y) = emptySet := by
  have ⟨hP_eq, hU_eq, _, _⟩ := tripleD2_geometry M hr hB hSB hS3 hdeadS hd2
  apply subset_ext; intro b; unfold inter compA sdiff emptySet
  cases hbB : B b; simp
  cases hPx : fundSupp M B x b
  · cases hPy : fundSupp M B y b
    · exfalso
      -- b ∈ B = stratumP M B S ⇒ ∃ z ∈ S, b ∈ P_z; since b ∉ P_x, b ∉ P_y, z ≠ x, z ≠ y;
      -- since |S| = 3, S = {x, y, z}, so b ∈ privBlock M B S z ⊆ privUnion M B S = S, contradicting b ∈ B!
      have hbPS : stratumP M B S b = true := by rw [hP_eq]; exact hbB
      unfold stratumP at hbPS; rw [List.any_eq_true] at hbPS
      obtain ⟨z, _, h1⟩ := hbPS; have ⟨hSz, hPz⟩ := (Bool.and_eq_true _ _).mp h1
      have hzx : z ≠ x := fun h => by rw [h, hPx] at hPz; exact Bool.noConfusion hPz
      have hzy : z ≠ y := fun h => by rw [h, hPy] at hPz; exact Bool.noConfusion hPz
      have hS_eq : S = ins z (union (sing x) (sing y)) := by
        have hsub : sub (ins z (union (sing x) (sing y))) S := fun w hw => by
          unfold ins union sing at hw
          rcases (Bool.or_eq_true _ _).mp hw with h1' | h2'
          · rw [of_decide_eq_true h1']; exact hSz
          · rcases (Bool.or_eq_true _ _).mp h2' with h3' | h4'
            · rw [of_decide_eq_true h3']; exact hSx
            · rw [of_decide_eq_true h4']; exact hSy
        have hxy_c : card (union (sing x) (sing y)) = 2 := by
          have hi : inter (sing x) (sing y) = emptySet := by
            apply subset_ext; intro w; unfold inter sing emptySet; by_cases h : w = x; subst h; simp [hne]; simp [h]
          have := card_union_add_card_inter (sing x) (sing y); rw [hi, card_empty, card_sing, card_sing] at this; omega
        have hz_not : union (sing x) (sing y) z = false := by unfold union sing; simp [hzx, hzy]
        have hc3 : card (ins z (union (sing x) (sing y))) = 3 := by rw [card_ins_of_false hz_not, hxy_c]
        exact (eq_of_sub_of_card_eq hsub (by rw [hc3, hS3])).symm
      have hbWz : privBlock M B S z b = true := by
        unfold privBlock; rw [Bool.or_eq_true]; right; rw [hPz, Bool.true_and]
        rw [List.all_eq_true]; intro w _
        cases hSw : S w; simp
        by_cases hwz : w = z; subst hwz; simp
        rw [hS_eq] at hSw; unfold ins union sing at hSw
        simp only [decide_eq_false hwz, Bool.false_or] at hSw
        rcases (Bool.or_eq_true _ _).mp hSw with hwx | hwy
        · rw [of_decide_eq_true hwx]; simp [hPx]
        · rw [of_decide_eq_true hwy]; simp [hPy]
      have hbU : privUnion M B S b = true := by
        unfold privUnion; rw [List.any_eq_true]; exact ⟨z, List.mem_finRange z, by simp [hSz, hbWz]⟩
      rw [hU_eq] at hbU
      have := hSB b hbU; unfold compl at this; rw [hbB] at this; exact Bool.noConfusion this
    · simp
  · simp

/-- Basic cardinality relation `card (fundSupp M B x) + card (compA M B x) = 5` and `card (compA M B x) ≤ 4`
    for every `x ∈ S` of a dead `d_S = 2` triple `S`. -/
theorem compA_card_props {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hS3 : card S = 3)
    (hdeadS : isDeadB M B S = true) (hd2 : stratumDeg M B S = 2)
    {i0 i1 i2 : Fin n} (hsort : sortedElems M B S = [i0, i1, i2]) :
    let a0 := card (compA M B i0)
    let a1 := card (compA M B i1)
    let a2 := card (compA M B i2)
    (∀ x : Fin n, S x = true → card (fundSupp M B x) + card (compA M B x) = 5 ∧ card (compA M B x) ≤ 4) ∧
    a2 ≤ a1 ∧ a1 ≤ a0 ∧ a0 + a1 + a2 ≤ 5 ∧ a1 ≤ 2 ∧ a2 ≤ 1 := by
  have ⟨_, hU_eq, _, _⟩ := tripleD2_geometry M hr hB hSB hS3 hdeadS hd2
  have hs := isSortedLt_sortedElems M B S; rw [hsort] at hs
  have h01 : ltE M B i0 i1 = true := hs.1 i1 List.mem_cons_self
  have h12 : ltE M B i1 i2 = true := hs.2.1 i2 List.mem_cons_self
  have h02 : ltE M B i0 i2 = true := ltE_trans M B h01 h12
  have hne01 : i0 ≠ i1 := fun h => by subst h; rw [ltE_irrefl] at h01; exact Bool.noConfusion h01
  have hne02 : i0 ≠ i2 := fun h => by subst h; rw [ltE_irrefl] at h02; exact Bool.noConfusion h02
  have hne12 : i1 ≠ i2 := fun h => by subst h; rw [ltE_irrefl] at h12; exact Bool.noConfusion h12
  have hSi0 : S i0 = true := (mem_sortedElems_iff M B S i0).mp (by rw [hsort]; exact List.mem_cons_self)
  have hSi1 : S i1 = true := (mem_sortedElems_iff M B S i1).mp (by rw [hsort]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hSi2 : S i2 = true := (mem_sortedElems_iff M B S i2).mp (by rw [hsort]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hall : ∀ x : Fin n, S x = true → card (fundSupp M B x) + card (compA M B x) = 5 ∧ card (compA M B x) ≤ 4 := by
    intro x hSx
    have hPsub : sub (fundSupp M B x) B := fun z hz => ((Bool.and_eq_true _ _).mp hz).1
    have hu : union (fundSupp M B x) (compA M B x) = B := by
      apply subset_ext; intro z; unfold union compA sdiff
      cases hPz : fundSupp M B x z; cases B z <;> rfl; simp [hPsub z hPz]
    have hi : inter (fundSupp M B x) (compA M B x) = emptySet := by
      apply subset_ext; intro z; unfold inter compA sdiff emptySet; cases fundSupp M B x z <;> cases B z <;> rfl
    have hsum : card (fundSupp M B x) + card (compA M B x) = 5 := by
      have := card_union_add_card_inter (fundSupp M B x) (compA M B x)
      rw [hu, hi, card_empty, hB.2, hr] at this; omega
    have hPne : fundSupp M B x ≠ emptySet := by
      intro hemp
      have hind : M.isIndep (sing x) = true := indep_subset M hdeadS (fun z hz => by
        unfold sing at hz; rw [of_decide_eq_true hz, hU_eq]; exact hSx)
      have hcirc := fundCirc_isCircuit M hB (compl_to_false (hSB x hSx))
      have hcf : fundCirc M B x = sing x := by
        apply subset_ext; intro z; unfold fundCirc ins sing; rw [hemp]; unfold emptySet; simp
      have hdep := hcirc.1.1; rw [hcf, hind] at hdep; exact Bool.noConfusion hdep
    have hPge1 : 1 ≤ card (fundSupp M B x) :=
      Classical.byContradiction fun h => hPne (card_eq_zero_iff.mp (by omega))
    exact ⟨hsum, by omega⟩
  have hle01 := card_fundSupp_le_of_ltE M B h01
  have hle12 := card_fundSupp_le_of_ltE M B h12
  have hsum0 := (hall i0 hSi0).1; have hsum1 := (hall i1 hSi1).1; have hsum2 := (hall i2 hSi2).1
  have hd01 := compA_disj M hr hB hSB hS3 hdeadS hd2 hSi0 hSi1 hne01
  have hd02 := compA_disj M hr hB hSB hS3 hdeadS hd2 hSi0 hSi2 hne02
  have hd12 := compA_disj M hr hB hSB hS3 hdeadS hd2 hSi1 hSi2 hne12
  have hc12 : card (union (compA M B i1) (compA M B i2)) = card (compA M B i1) + card (compA M B i2) := by
    have := card_union_add_card_inter (compA M B i1) (compA M B i2); rw [hd12, card_empty] at this; omega
  have hi0_12 : inter (compA M B i0) (union (compA M B i1) (compA M B i2)) = emptySet := by
    apply subset_ext; intro z; unfold inter union emptySet
    cases h0 : compA M B i0 z; rfl
    cases h1 : compA M B i1 z
    · cases h2 : compA M B i2 z; rfl
      exfalso; have := congrFun hd02 z; unfold inter emptySet at this; rw [h0, h2] at this; exact Bool.noConfusion this
    · exfalso; have := congrFun hd01 z; unfold inter emptySet at this; rw [h0, h1] at this; exact Bool.noConfusion this
  have hc012 : card (union (compA M B i0) (union (compA M B i1) (compA M B i2))) =
      card (compA M B i0) + card (compA M B i1) + card (compA M B i2) := by
    have := card_union_add_card_inter (compA M B i0) (union (compA M B i1) (compA M B i2))
    rw [hi0_12, card_empty, hc12] at this; omega
  have hsubB : sub (union (compA M B i0) (union (compA M B i1) (compA M B i2))) B := fun z hz => by
    unfold union at hz; rcases (Bool.or_eq_true _ _).mp hz with h0 | h12'
    · exact ((Bool.and_eq_true _ _).mp h0).1
    · rcases (Bool.or_eq_true _ _).mp h12' with h1 | h2
      · exact ((Bool.and_eq_true _ _).mp h1).1
      · exact ((Bool.and_eq_true _ _).mp h2).1
  have hle5 : card (compA M B i0) + card (compA M B i1) + card (compA M B i2) ≤ 5 := by
    rw [← hc012]; have := card_mono hsubB; rw [hB.2, hr] at this; exact this
  refine ⟨hall, by omega, by omega, hle5, by omega, by omega⟩

/-- Exact pair-face geometry inside a dead `d_S = 2` triple `S`:
    For ANY distinct `x, y ∈ S`, letting `T = union (sing x) (sing y)`:
    - `stratumP M B T = B`,
    - `privBlock M B T x = union (sing x) (compA M B y)`,
    - `privBlock M B T y = union (sing y) (compA M B x)`,
    - `baseline M B T x = 1 + card (compA M B y)`, `baseline M B T y = 1 + card (compA M B x)`,
    - `privUnion M B T = union T (union (compA M B x) (compA M B y))`,
    - `card (privUnion M B T) = 2 + card (compA M B x) + card (compA M B y)`,
    - If `T` is dead, `stratumDeg M B T = 3 - (card (compA M B x) + card (compA M B y))`! -/
theorem tripleD2_pair_geometry {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hS3 : card S = 3)
    (hdeadS : isDeadB M B S = true) (hd2 : stratumDeg M B S = 2)
    {x y : Fin n} (hSx : S x = true) (hSy : S y = true) (hne : x ≠ y) :
    let T := union (sing x) (sing y)
    stratumP M B T = B ∧
    privBlock M B T x = union (sing x) (compA M B y) ∧
    privBlock M B T y = union (sing y) (compA M B x) ∧
    baseline M B T x = 1 + card (compA M B y) ∧
    baseline M B T y = 1 + card (compA M B x) ∧
    privUnion M B T = union T (union (compA M B x) (compA M B y)) ∧
    card (privUnion M B T) = 2 + card (compA M B x) + card (compA M B y) ∧
    (isDeadB M B T = true → stratumDeg M B T = 3 - (card (compA M B x) + card (compA M B y))) := by
  intro T
  have hdisj := compA_disj M hr hB hSB hS3 hdeadS hd2 hSx hSy hne
  have hTx : T x = true := by unfold T union sing; simp
  have hTy : T y = true := by unfold T union sing; simp
  have hcover : ∀ z : Fin n, B z = true → fundSupp M B x z = true ∨ fundSupp M B y z = true := by
    intro z hzB
    cases hPx : fundSupp M B x z
    · cases hPy : fundSupp M B y z
      · exfalso; have := congrFun hdisj z; unfold inter compA sdiff emptySet at this
        simp [hzB, hPx, hPy] at this
      · right; rfl
    · left; rfl
  have hPT : stratumP M B T = B := by
    apply subset_ext; intro z
    cases hzB : B z
    · cases h : stratumP M B T z; rfl; exfalso
      have := stratumP_sub_B M B T z h; rw [hzB] at this; exact Bool.noConfusion this
    · unfold stratumP; rw [List.any_eq_true]
      rcases hcover z hzB with hPx | hPy
      · exact ⟨x, List.mem_finRange x, by simp [hTx, hPx]⟩
      · exact ⟨y, List.mem_finRange y, by simp [hTy, hPy]⟩
  have hW_gen : ∀ (a c : Fin n), S a = true → S c = true → a ≠ c → T = union (sing a) (sing c) →
      privBlock M B T a = union (sing a) (compA M B c) := by
    intro a c hSa hSc hac hTeq
    have hTa : T a = true := by rw [hTeq]; unfold union sing; simp
    have hTc : T c = true := by rw [hTeq]; unfold union sing; simp
    have hdisj_ac := compA_disj M hr hB hSB hS3 hdeadS hd2 hSa hSc hac
    apply subset_ext; intro z; unfold privBlock union sing compA sdiff
    by_cases hza : z = a
    · subst hza; simp
    · simp only [decide_eq_false hza, Bool.false_or]
      cases hzB : B z
      · have hPa : fundSupp M B a z = false := by unfold fundSupp; simp [hzB]
        simp [hPa]
      · cases hPc : fundSupp M B c z
        · have hPa : fundSupp M B a z = true := by
            cases h : fundSupp M B a z
            · exfalso; have := congrFun hdisj_ac z; unfold inter compA sdiff emptySet at this
              simp [hzB, h, hPc] at this
            · rfl
          simp only [hPa, Bool.true_and, Bool.not_false]
          rw [List.all_eq_true]; intro w _
          cases hTw : T w; simp
          rw [hTeq] at hTw; unfold union sing at hTw
          rcases (Bool.or_eq_true _ _).mp hTw with hwa | hwc
          · simp [of_decide_eq_true hwa]
          · rw [of_decide_eq_true hwc]; simp [hPc]
        · simp only [Bool.not_true, Bool.and_false]
          cases hPa : fundSupp M B a z; rfl
          simp only [Bool.true_and]
          cases hall : (List.finRange n).all (fun j => !(T j && !decide (j = a) && fundSupp M B j z))
          · rfl
          · exfalso; rw [List.all_eq_true] at hall; have := hall c (List.mem_finRange c); simp [hTc, hac.symm, hPc] at this
  have hWx := hW_gen x y hSx hSy hne rfl
  have hWy := hW_gen y x hSy hSx hne.symm (by apply subset_ext; intro z; unfold T union; exact Bool.or_comm _ _)
  have hcard_W : ∀ (a c : Fin n), S a = true → card (union (sing a) (compA M B c)) = 1 + card (compA M B c) := by
    intro a c hSa
    have hi : inter (sing a) (compA M B c) = emptySet := by
      apply subset_ext; intro z; unfold inter sing compA sdiff emptySet
      by_cases hza : z = a
      · subst hza; have hBf := compl_to_false (hSB z hSa); simp [hBf]
      · simp [hza]
    have := card_union_add_card_inter (sing a) (compA M B c); rw [hi, card_empty, card_sing] at this; omega
  have hbx : baseline M B T x = 1 + card (compA M B y) := by
    unfold baseline; rw [hTx]; simp only [↓reduceIte, hWx]; exact hcard_W x y hSx
  have hby : baseline M B T y = 1 + card (compA M B x) := by
    unfold baseline; rw [hTy]; simp only [↓reduceIte, hWy]; exact hcard_W y x hSy
  have hUT : privUnion M B T = union T (union (compA M B x) (compA M B y)) := by
    apply subset_ext; intro z; unfold privUnion
    cases hzR : union T (union (compA M B x) (compA M B y)) z
    · rw [List.any_eq_false]; intro k _
      cases hTk : T k; simp
      unfold T union sing at hTk
      rcases (Bool.or_eq_true _ _).mp hTk with hkx | hky
      · rw [of_decide_eq_true hkx, hWx]; simp only [Bool.true_and]
        unfold T union sing at hzR; unfold union sing
        cases h1 : decide (z = x) <;> cases h2 : compA M B y z <;> simp [h1, h2] at hzR ⊢
      · rw [of_decide_eq_true hky, hWy]; simp only [Bool.true_and]
        unfold T union sing at hzR; unfold union sing
        cases h1 : decide (z = y) <;> cases h2 : compA M B x z <;> simp [h1, h2] at hzR ⊢
    · rw [List.any_eq_true]
      unfold union at hzR
      rcases (Bool.or_eq_true _ _).mp hzR with hTz | hAz
      · unfold T union sing at hTz
        rcases (Bool.or_eq_true _ _).mp hTz with hzx | hzy
        · exact ⟨x, List.mem_finRange x, by rw [hTx, hWx]; unfold union sing; simp [hzx]⟩
        · exact ⟨y, List.mem_finRange y, by rw [hTy, hWy]; unfold union sing; simp [hzy]⟩
      · rcases (Bool.or_eq_true _ _).mp hAz with hAx | hAy
        · exact ⟨y, List.mem_finRange y, by rw [hTy, hWy]; unfold union; simp [hAx]⟩
        · exact ⟨x, List.mem_finRange x, by rw [hTx, hWx]; unfold union; simp [hAy]⟩
  have hcT : card T = 2 := by
    have hi : inter (sing x) (sing y) = emptySet := by
      apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = x; subst h; simp [hne]; simp [h]
    have := card_union_add_card_inter (sing x) (sing y); rw [hi, card_empty, card_sing, card_sing] at this; omega
  have hcA : card (union (compA M B x) (compA M B y)) = card (compA M B x) + card (compA M B y) := by
    have := card_union_add_card_inter (compA M B x) (compA M B y); rw [hdisj, card_empty] at this; omega
  have hTA_disj : inter T (union (compA M B x) (compA M B y)) = emptySet := by
    apply subset_ext; intro z; unfold inter union compA sdiff emptySet
    cases hTz : T z; rfl
    have hzS : S z = true := by
      unfold T union sing at hTz; rcases (Bool.or_eq_true _ _).mp hTz with h1 | h2
      · rw [of_decide_eq_true h1]; exact hSx
      · rw [of_decide_eq_true h2]; exact hSy
    simp [compl_to_false (hSB z hzS)]
  have hcUT : card (privUnion M B T) = 2 + card (compA M B x) + card (compA M B y) := by
    rw [hUT]; have := card_union_add_card_inter T (union (compA M B x) (compA M B y))
    rw [hTA_disj, card_empty, hcT, hcA] at this; omega
  refine ⟨hPT, hWx, hWy, hbx, hby, hUT, hcUT, fun hTdead => ?_⟩
  have hTS : sub T S := fun z hz => by
    unfold T union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
    · rw [of_decide_eq_true h1]; exact hSx
    · rw [of_decide_eq_true h2]; exact hSy
  have ⟨hKrk, _, _⟩ := stratumK_rank_and_coloopless M hB (sub_trans hTS hSB) hTdead
  rw [hPT, hB.2, hr, hcUT] at hKrk; omega

/-- Singleton baseline inside a dead `d_S = 2` triple: `baseline M B (sing x) x = 6 - card (compA M B x)`. -/
theorem tripleD2_sing_baseline {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (_hS3 : card S = 3)
    (_hdeadS : isDeadB M B S = true) (_hd2 : stratumDeg M B S = 2)
    {x : Fin n} (hSx : S x = true) :
    baseline M B (sing x) x = 6 - card (compA M B x) := by
  have hPsub : sub (fundSupp M B x) B := fun z hz => ((Bool.and_eq_true _ _).mp hz).1
  have hu : union (fundSupp M B x) (compA M B x) = B := by
    apply subset_ext; intro z; unfold union compA sdiff
    cases hPz : fundSupp M B x z; cases B z <;> rfl; simp [hPsub z hPz]
  have hi : inter (fundSupp M B x) (compA M B x) = emptySet := by
    apply subset_ext; intro z; unfold inter compA sdiff emptySet; cases fundSupp M B x z <;> cases B z <;> rfl
  have hsum : card (fundSupp M B x) + card (compA M B x) = 5 := by
    have := card_union_add_card_inter (fundSupp M B x) (compA M B x)
    rw [hu, hi, card_empty, hB.2, hr] at this; omega
  have hWx : privBlock M B (sing x) x = ins x (fundSupp M B x) := by
    apply subset_ext; intro z; unfold privBlock ins
    by_cases hzx : z = x; subst hzx; simp
    simp only [decide_eq_false hzx, Bool.false_or]
    have hall : (List.finRange n).all (fun j => !(sing x j && !decide (j = x) && fundSupp M B j z)) = true := by
      rw [List.all_eq_true]; intro j _; unfold sing; by_cases hjx : j = x <;> simp [hjx]
    rw [hall, Bool.and_true]
  have hPx_f : fundSupp M B x x = false := by
    unfold fundSupp; simp [compl_to_false (hSB x hSx)]
  unfold baseline; simp only [sing, decide_true, ↓reduceIte, hWx, card_ins_of_false hPx_f]
  omega

/-! # Section 2: General Monomial Forbidden Predicate & Universal Facts 1–6 -/

/-- General compatibility failure predicate on a dead stratum `S` for ANY monomial `m` relative to `pairFibre`. -/
def isForbM {n : Nat} (M : FinMatroid n) (B S : Subset n) (m : Monomial n) : Prop :=
  ∃ T : Subset n, sub T S ∧ T ≠ emptySet ∧ T ≠ S ∧
    firesB M B T (addMono (baseline M B S) m) = true ∧
    (isDeadB M B T = false ∨
      subMono (restrictMono T (addMono (baseline M B S) m)) (baseline M B T) ∉ pairFibre M B T)

/-- Computable Boolean version of `isForbM`. -/
def isForbMBool {n : Nat} (M : FinMatroid n) (B S : Subset n) (m : Monomial n) : Bool :=
  (allSubsets n).any (fun T =>
    subLeB T S && !(subEqB T emptySet) && !(subEqB T S) &&
    firesB M B T (addMono (baseline M B S) m) &&
    (!isDeadB M B T || !(memMonoB (subMono (restrictMono T (addMono (baseline M B S) m)) (baseline M B T)) (pairFibre M B T))))

theorem isForbMBool_iff {n : Nat} (M : FinMatroid n) (B S : Subset n) (m : Monomial n) :
    isForbMBool M B S m = true ↔ isForbM M B S m := by
  unfold isForbMBool isForbM; rw [List.any_eq_true]
  constructor
  · rintro ⟨T, _, h⟩
    have ⟨h1, hbad⟩ := (Bool.and_eq_true _ _).mp h
    have ⟨h2, hfire⟩ := (Bool.and_eq_true _ _).mp h1
    have ⟨h3, hneS⟩ := (Bool.and_eq_true _ _).mp h2
    have ⟨hsub, hne0⟩ := (Bool.and_eq_true _ _).mp h3
    refine ⟨T, (subLeB_iff T S).mp hsub,
      fun heq => by have := (subEqB_iff T emptySet).mpr heq; rw [this] at hne0; exact Bool.noConfusion hne0,
      fun heq => by have := (subEqB_iff T S).mpr heq; rw [this] at hneS; exact Bool.noConfusion hneS,
      hfire, ?_⟩
    rcases (Bool.or_eq_true _ _).mp hbad with hlive | hnm
    · left; cases h : isDeadB M B T; rfl; simp [h] at hlive
    · right; intro hm; have := (memMonoB_iff _ _).mpr hm; rw [this] at hnm; exact Bool.noConfusion hnm
  · rintro ⟨T, hTS, hTne, hTneS, hfire, hbad⟩
    refine ⟨T, mem_allSubsets T, ?_⟩
    have hsub := (subLeB_iff T S).mpr hTS
    have hne0 : subEqB T emptySet = false := by cases h : subEqB T emptySet; rfl; exact absurd ((subEqB_iff _ _).mp h) hTne
    have hneS : subEqB T S = false := by cases h : subEqB T S; rfl; exact absurd ((subEqB_iff _ _).mp h) hTneS
    have hbad_b : (!isDeadB M B T || !(memMonoB (subMono (restrictMono T (addMono (baseline M B S) m)) (baseline M B T)) (pairFibre M B T))) = true := by
      rcases hbad with hlive | hnm
      · rw [hlive]; rfl
      · rw [Bool.or_eq_true]; right
        cases h : memMonoB _ (pairFibre M B T); rfl; exact absurd ((memMonoB_iff _ _).mp h) hnm
    simp [hsub, hne0, hneS, hfire, hbad_b]

/-- Helper: any nonempty proper subset `T` of a triple `S = {i0, i1, i2}` is either a singleton `{x}`
    or a sorted pair `union (sing x) (sing y)` with `ltE M B x y = true` and `sortedElems M B T = [x, y]`. -/
theorem triple_proper_subset_cases {n : Nat} (M : FinMatroid n) {B S T : Subset n}
    (hS3 : card S = 3) (hTS : sub T S) (hTne : T ≠ emptySet) (hTneS : T ≠ S) :
    (∃ x : Fin n, S x = true ∧ T = sing x) ∨
    (∃ x y : Fin n, S x = true ∧ S y = true ∧ ltE M B x y = true ∧ x ≠ y ∧
      T = union (sing x) (sing y) ∧ sortedElems M B T = [x, y] ∧ card T = 2) := by
  have hTlt : card T < 3 := by rw [← hS3]; exact card_lt_of_sub_ne hTS hTneS
  have hTpos : 1 ≤ card T := Classical.byContradiction fun h => hTne (card_eq_zero_iff.mp (by omega))
  have hc12 : card T = 1 ∨ card T = 2 := by omega
  rcases hc12 with hc1 | hc2
  · obtain ⟨x, hxT, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := T) (by rw [card_empty, hc1]; omega)
    have hTeq : T = sing x := (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hxT) (by rw [card_sing, hc1])).symm
    exact Or.inl ⟨x, hTS x hxT, hTeq⟩
  · obtain ⟨x, y, hsort, hlt, hne, hTeq⟩ := sortedElems_pair M B T hc2
    have hTx : T x = true := by rw [hTeq]; unfold union sing; simp
    have hTy : T y = true := by rw [hTeq]; unfold union sing; simp
    exact Or.inr ⟨x, y, hTS x hTx, hTS y hTy, hlt, hne, hTeq, hsort, hc2⟩

/-- Helper: `subMono (restrictMono (union (sing x) (sing y)) (addMono (baseline M B S) m)) (baseline M B T)`
    equals `embed2 x y (m2 (m x - a_y) (m y - a_x))`! -/
theorem tripleD2_pair_remainder_eq {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hS3 : card S = 3)
    (hdeadS : isDeadB M B S = true) (hd2 : stratumDeg M B S = 2)
    {x y : Fin n} (hSx : S x = true) (hSy : S y = true) (hne : x ≠ y) (m : Monomial n) :
    let T := union (sing x) (sing y)
    subMono (restrictMono T (addMono (baseline M B S) m)) (baseline M B T) =
      embed2 x y (m2 (m x - card (compA M B y)) (m y - card (compA M B x))) := by
  intro T
  have ⟨_, _, _, hbaseS⟩ := tripleD2_geometry M hr hB hSB hS3 hdeadS hd2
  have ⟨_, _, _, hbx, hby, _, _, _⟩ := tripleD2_pair_geometry M hr hB hSB hS3 hdeadS hd2 hSx hSy hne
  funext z; unfold subMono restrictMono addMono embed2 m2
  by_cases hzx : z = x
  · subst hzx
    have hTz : T z = true := by unfold T union sing; simp
    have hbx' : baseline M B T z = 1 + card (compA M B y) := hbx
    rw [hTz]; simp only [↓reduceIte, hbaseS z hSx, hbx']; omega
  · by_cases hzy : z = y
    · subst hzy
      have hTz : T z = true := by unfold T union sing; simp
      have hby' : baseline M B T z = 1 + card (compA M B x) := hby
      rw [hTz]; simp [hzx, hbaseS z hSy, hby']; omega
    · have hTz : T z = false := by unfold T union sing; simp [hzx, hzy]
      rw [hTz]; simp [hzx, hzy]

/-- Helper: on a dead pair `T` with `d_T = 3`, `m2 2 0` is ALWAYS in `pairFibre M B T`! -/
theorem pairFibre_mem_20_of_d3 {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B T : Subset n}
    (hB : IsBasis M B) (hTB : sub T (compl B)) (hT2 : card T = 2)
    (hdead : isDeadB M B T = true) (hd3 : stratumDeg M B T = 3)
    {x y : Fin n} (hsort : sortedElems M B T = [x, y]) :
    embed2 x y (m2 2 0) ∈ pairFibre M B T := by
  have ⟨_, hmem⟩ := pairFibre_valid_and_mem M hr hB hTB hT2 hdead (by omega) (pairFibre M B) rfl
  have ⟨_, _, _, h20, _⟩ := hmem x y hsort
  rw [h20]; refine ⟨by omega, ?_⟩
  have ⟨hKrk, _, hKcol, hEcard, hEout⟩ := pair_stratumK_corank2 M hr hB hTB hT2 hdead
  obtain ⟨L0, hL0_pure, hL0_eq⟩ := corank2_staircase_exists (stratumK M B T) hKcol hEcard hEout
  have hv0 := isValid2DPure_of_exists (d := (stratumK M B T).rank) (by rw [hKrk, hd3]; omega) (by rw [hKrk, hd3]; omega) hL0_pure
  rw [hKrk, hd3] at hv0
  have h1 := hL0_eq 1; have h2 := hL0_eq 2
  rcases hv0 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h3⟩
  · omega
  · omega
  · rcases h3 with ⟨h1', _, _⟩ | ⟨_, h2', _⟩ | ⟨_, h2', _⟩
    · left; omega
    · right; omega
    · right; omega

/-- Helper: `zeroMono` is ALWAYS in `pairFibre M B T` for any dead pair `T`! -/
theorem pairFibre_mem_zero {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B T : Subset n}
    (hB : IsBasis M B) (hTB : sub T (compl B)) (hT2 : card T = 2) (hdead : isDeadB M B T = true) :
    zeroMono ∈ pairFibre M B T := by
  have hV := pairFibre_valid_all M hr hB hTB hT2 hdead (pairFibre M B) rfl
  cases hFT : pairFibre M B T with
  | nil => exact absurd hFT hV.1.2.1
  | cons u _ =>
    rw [← hFT]
    exact hV.1.1.2 u (by rw [hFT]; exact List.mem_cons_self) zeroMono (fun _ => Nat.zero_le _)

/-- **Universal Fact 1**: `i0 ∈ forb1 ↔ card (compA M B i0) = 4`! -/
theorem tripleD2_fact1 {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hS3 : card S = 3)
    (hdeadS : isDeadB M B S = true) (hd2 : stratumDeg M B S = 2)
    {i0 i1 i2 : Fin n} (hsort : sortedElems M B S = [i0, i1, i2]) :
    isForbM M B S (unitMono i0) ↔ card (compA M B i0) = 4 := by
  have ⟨_, _, _, hbaseS⟩ := tripleD2_geometry M hr hB hSB hS3 hdeadS hd2
  have ⟨hall, ha21, ha10, _, _, _⟩ := compA_card_props M hr hB hSB hS3 hdeadS hd2 hsort
  have hSi0 : S i0 = true := (mem_sortedElems_iff M B S i0).mp (by rw [hsort]; exact List.mem_cons_self)
  have hs := isSortedLt_sortedElems M B S; rw [hsort] at hs
  have hlt01 : ltE M B i0 i1 = true := hs.1 i1 List.mem_cons_self
  have hlt02 : ltE M B i0 i2 = true := hs.1 i2 (List.mem_cons_of_mem _ List.mem_cons_self)
  constructor
  · intro ⟨T, hTS, hTne, hTneS, hfire, hbad⟩
    have hfire' := (firesB_iff M B T _).mp hfire
    rcases triple_proper_subset_cases M hS3 hTS hTne hTneS with ⟨x, hSx, rfl⟩ | ⟨x, y, hSx, hSy, hlt, hne, rfl, hsortT, hcT⟩
    · have hfx := hfire' x (by unfold sing; simp)
      rw [tripleD2_sing_baseline M hr hB hSB hS3 hdeadS hd2 hSx] at hfx
      unfold addMono unitMono at hfx; rw [hbaseS x hSx] at hfx
      have hax_le4 := (hall x hSx).2
      by_cases hxi : x = i0
      · subst hxi; simp at hfx; omega
      · simp [hxi] at hfx; omega
    · have ⟨_, _, _, hbx, hby, _, _, hdT⟩ := tripleD2_pair_geometry M hr hB hSB hS3 hdeadS hd2 hSx hSy hne
      have hfx := hfire' x (by unfold union sing; simp); rw [hbx] at hfx
      have hfy := hfire' y (by unfold union sing; simp); rw [hby] at hfy
      unfold addMono unitMono at hfx hfy; rw [hbaseS x hSx] at hfx; rw [hbaseS y hSy] at hfy
      -- Note: y cannot be i0 (since x < y in S and i0 is minimum of S!)
      have hy_ne0 : y ≠ i0 := by
        intro hy0; subst hy0
        have hxmem : x ∈ sortedElems M B S := (mem_sortedElems_iff M B S x).mpr hSx
        rw [hsort] at hxmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxmem
        rcases hxmem with rfl | rfl | rfl
        · exact hne rfl
        · rw [ltE_asym M B hlt01] at hlt; exact Bool.noConfusion hlt
        · rw [ltE_asym M B hlt02] at hlt; exact Bool.noConfusion hlt
      simp only [hy_ne0, ↓reduceIte, Nat.add_zero] at hfy
      have hax0 : card (compA M B x) = 0 := by omega
      -- Since a_x = 0 and x ∈ S: if x = i0 then a_0 = 0 ⇒ a_y = 0 too; if x ≠ i0 then x ∈ {i1, i2} ⇒ unitMono i0 x = 0 ⇒ a_y = 0 too!
      have hay0 : card (compA M B y) = 0 := by
        by_cases hxi : x = i0
        · subst hxi
          have hymem : y ∈ sortedElems M B S := (mem_sortedElems_iff M B S y).mpr hSy
          rw [hsort] at hymem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hymem
          rcases hymem with rfl | rfl | rfl <;> omega
        · simp [hxi] at hfx; omega
      -- So T is a zero-gap face (hence dead, d_T = 3)!
      have hZ : IsZeroGapFace M B S (union (sing x) (sing y)) := ⟨hTS, hTne, hTneS, fun z hz => by
        unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
        · rw [of_decide_eq_true h1, hbx, hbaseS x hSx, hay0]
        · rw [of_decide_eq_true h2, hby, hbaseS y hSy, hax0]⟩
      have hTdead := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
      rcases hbad with hlive | hnm
      · rw [hTdead] at hlive; exact Bool.noConfusion hlive
      · exfalso
        rw [tripleD2_pair_remainder_eq M hr hB hSB hS3 hdeadS hd2 hSx hSy hne] at hnm
        rw [hax0, hay0] at hnm
        unfold unitMono at hnm; simp only [hy_ne0, ↓reduceIte, Nat.sub_zero] at hnm
        by_cases hxi : x = i0
        · subst hxi; simp only [↓reduceIte] at hnm
          have ⟨_, hmem⟩ := pairFibre_valid_and_mem M hr hB (sub_trans hTS hSB) hcT hTdead (by rw [hdT hTdead, hax0, hay0]; omega) (pairFibre M B) rfl
          exact hnm (hmem x y hsortT).1
        · simp only [hxi, ↓reduceIte] at hnm
          have hz_eq : embed2 x y (m2 0 0) = zeroMono := by funext z; unfold embed2 m2 zeroMono; simp
          rw [hz_eq] at hnm
          exact hnm (pairFibre_mem_zero M hr hB (sub_trans hTS hSB) hcT hTdead)
  · intro ha0_4
    refine ⟨sing i0, fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hSi0,
      fun h => by have := congrFun h i0; unfold sing emptySet at this; simp at this,
      fun h => by rw [← h, card_sing] at hS3; omega, ?_, Or.inl (singleton_live M hB (compl_to_false (hSB i0 hSi0)))⟩
    apply (firesB_iff M B (sing i0) _).mpr; intro z hz; unfold sing at hz; rw [of_decide_eq_true hz]
    rw [tripleD2_sing_baseline M hr hB hSB hS3 hdeadS hd2 hSi0, ha0_4]
    unfold addMono unitMono; rw [hbaseS i0 hSi0]; simp

/-- **Universal Fact 2**: If `i1 ∈ forb1`, then `a_1 = 0`, `a_2 = 0`, `a_0 ≤ 1`,
    AND `{i0, i1}` witnesses `i1 ∈ forb1` (with a loop `b ∈ L_S` in `cl M {i0, i1}`)! -/
theorem tripleD2_fact2 {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hS3 : card S = 3)
    (hdeadS : isDeadB M B S = true) (hd2 : stratumDeg M B S = 2)
    {i0 i1 i2 : Fin n} (hsort : sortedElems M B S = [i0, i1, i2])
    (hforb : isForbM M B S (unitMono i1)) :
    card (compA M B i1) = 0 ∧ card (compA M B i2) = 0 ∧ card (compA M B i0) ≤ 1 ∧
    ∃ b : Fin n, loopSetS M B S b = true ∧ cl M (union (sing i0) (sing i1)) b = true := by
  have ⟨_, hU_eq, _, hbaseS⟩ := tripleD2_geometry M hr hB hSB hS3 hdeadS hd2
  have ⟨hall, ha21, ha10, _, ha1_le2, _⟩ := compA_card_props M hr hB hSB hS3 hdeadS hd2 hsort
  have hs := isSortedLt_sortedElems M B S; rw [hsort] at hs
  have h01 : ltE M B i0 i1 = true := hs.1 i1 List.mem_cons_self
  have h12 : ltE M B i1 i2 = true := hs.2.1 i2 List.mem_cons_self
  have hne01 : i0 ≠ i1 := fun h => by subst h; rw [ltE_irrefl] at h01; exact Bool.noConfusion h01
  have hne12 : i1 ≠ i2 := fun h => by subst h; rw [ltE_irrefl] at h12; exact Bool.noConfusion h12
  have hSi0 : S i0 = true := (mem_sortedElems_iff M B S i0).mp (by rw [hsort]; exact List.mem_cons_self)
  have hSi1 : S i1 = true := (mem_sortedElems_iff M B S i1).mp (by rw [hsort]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨T, hTS, hTne, hTneS, hfire, hbad⟩ := hforb
  have hfire' := (firesB_iff M B T _).mp hfire
  rcases triple_proper_subset_cases M hS3 hTS hTne hTneS with ⟨x, hSx, rfl⟩ | ⟨x, y, hSx, hSy, hlt, hne, rfl, hsortT, hcT⟩
  · exfalso
    have hfx := hfire' x (by unfold sing; simp)
    rw [tripleD2_sing_baseline M hr hB hSB hS3 hdeadS hd2 hSx] at hfx
    unfold addMono unitMono at hfx; rw [hbaseS x hSx] at hfx
    have hax_le4 := (hall x hSx).2
    by_cases hxi : x = i1
    · subst hxi; simp at hfx; omega
    · simp [hxi] at hfx; omega
  · have ⟨hPT, _, _, hbx, hby, hUT, hcUT, hdT⟩ := tripleD2_pair_geometry M hr hB hSB hS3 hdeadS hd2 hSx hSy hne
    have hfx := hfire' x (by unfold union sing; simp); rw [hbx] at hfx
    have hfy := hfire' y (by unfold union sing; simp); rw [hby] at hfy
    unfold addMono unitMono at hfx hfy; rw [hbaseS x hSx] at hfx; rw [hbaseS y hSy] at hfy
    by_cases hy1 : y = i1
    · subst y
      -- Since x < y = i1 and x ∈ S, x MUST be i0!
      have hx0 : x = i0 := by
        have hxmem : x ∈ sortedElems M B S := (mem_sortedElems_iff M B S x).mpr hSx
        rw [hsort] at hxmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxmem
        rcases hxmem with rfl | rfl | rfl
        · rfl
        · exact absurd rfl hne
        · rw [ltE_asym M B h12] at hlt; exact Bool.noConfusion hlt
      subst x
      simp only [hne01, ↓reduceIte, Nat.add_zero] at hfx
      simp only [↓reduceIte] at hfy
      have ha1_0 : card (compA M B i1) = 0 := by omega
      have ha2_0 : card (compA M B i2) = 0 := by omega
      have ha0_le1 : card (compA M B i0) ≤ 1 := by omega
      refine ⟨ha1_0, ha2_0, ha0_le1, ?_⟩
      by_cases ha0_0 : card (compA M B i0) = 0
      · -- Zero-gap dead pair {i0, i1}, d_T = 3, m2 0 1 ∉ pairFibre ⇒ K_T.hCoeff 1 ≠ 2 ⇒ L_T ≠ ∅!
        have hZ : IsZeroGapFace M B S (union (sing i0) (sing i1)) := ⟨hTS, hTne, hTneS, fun z hz => by
          unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
          · rw [of_decide_eq_true h1, hbx, hbaseS i0 hSi0, ha1_0]
          · rw [of_decide_eq_true h2, hby, hbaseS i1 hSi1, ha0_0]⟩
        have hTdead := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
        rcases hbad with hlive | hnm
        · rw [hTdead] at hlive; exact Bool.noConfusion hlive
        · rw [tripleD2_pair_remainder_eq M hr hB hSB hS3 hdeadS hd2 hSi0 hSi1 hne01] at hnm
          rw [ha0_0, ha1_0] at hnm; unfold unitMono at hnm; simp only [hne01, ↓reduceIte, Nat.sub_zero] at hnm
          have ⟨_, hmem⟩ := pairFibre_valid_and_mem M hr hB (sub_trans hTS hSB) hcT hTdead (by rw [hdT hTdead, ha0_0, ha1_0]; omega) (pairFibre M B) rfl
          have hne2 : (stratumK M B (union (sing i0) (sing i1))).hCoeff 1 ≠ 2 := fun heq => hnm ((hmem i0 i1 hsortT).2.1.mpr heq)
          have hh1 := stratumK_hCoeff_one_eq M hB (sub_trans hTS hSB) hTdead (by rw [hdT hTdead, ha0_0, ha1_0]; omega)
          rw [hcT] at hh1
          have hLpos : 1 ≤ card (loopSetS M B (union (sing i0) (sing i1))) := by omega
          obtain ⟨b, hbLT, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := loopSetS M B (union (sing i0) (sing i1))) (by rw [card_empty]; omega)
          have hbLS := zeroGap_loopSet_sub M hdeadS hZ b hbLT
          have hUT_eq : privUnion M B (union (sing i0) (sing i1)) = union (sing i0) (sing i1) := by
            rw [hUT, card_eq_zero_iff.mp ha0_0, card_eq_zero_iff.mp ha1_0]
            apply subset_ext; intro z; unfold union emptySet; simp
          have hbcl := ((Bool.and_eq_true _ _).mp hbLT).2; rw [hUT_eq] at hbcl
          exact ⟨b, hbLS, hbcl⟩
      · -- a_0 = 1, a_1 = 0 ⇒ gap (0, 1), remainder zeroMono ⇒ T MUST BE LIVE ⇒ A_0 = {b} ⊆ cl_M {i0, i1}!
        have ha0_1 : card (compA M B i0) = 1 := by omega
        obtain ⟨b, hbA0, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := compA M B i0) (by rw [card_empty, ha0_1]; omega)
        have hA0_eq : compA M B i0 = sing b := (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hbA0) (by rw [card_sing, ha0_1])).symm
        have hTlive : isDeadB M B (union (sing i0) (sing i1)) = false := by
          cases hTd : isDeadB M B (union (sing i0) (sing i1))
          · rfl
          · exfalso; rcases hbad with hlive | hnm
            · rw [hTd] at hlive; exact Bool.noConfusion hlive
            · rw [tripleD2_pair_remainder_eq M hr hB hSB hS3 hdeadS hd2 hSi0 hSi1 hne01] at hnm
              rw [ha0_1, ha1_0] at hnm; unfold unitMono at hnm; simp only [hne01, ↓reduceIte, Nat.sub_self] at hnm
              have hz : embed2 i0 i1 (m2 0 0) = zeroMono := by funext z; unfold embed2 m2 zeroMono; simp
              rw [hz] at hnm; exact hnm (pairFibre_mem_zero M hr hB (sub_trans hTS hSB) hcT hTd)
        have hUT_eq : privUnion M B (union (sing i0) (sing i1)) = ins b (union (sing i0) (sing i1)) := by
          rw [hUT, hA0_eq, card_eq_zero_iff.mp ha1_0]
          apply subset_ext; intro z; unfold union ins sing emptySet
          by_cases h1 : z = b <;> by_cases h2 : z = i0 <;> by_cases h3 : z = i1 <;> simp [h1, h2, h3]
        have hbB : B b = true := ((Bool.and_eq_true _ _).mp hbA0).1
        have hT_ind : M.isIndep (union (sing i0) (sing i1)) = true := indep_subset M hdeadS (by rw [hU_eq]; exact hTS)
        have hbnT : union (sing i0) (sing i1) b = false := by
          cases h : union (sing i0) (sing i1) b; rfl; exfalso
          have := hSB b (hTS b h); unfold compl at this; rw [hbB] at this; exact Bool.noConfusion this
        have hcl_b : cl M (union (sing i0) (sing i1)) b = true := by
          unfold isDeadB at hTlive; rw [hUT_eq] at hTlive
          have hle := rk_ins_le M b (union (sing i0) (sing i1))
          have hge := M.rk_mono _ (ins b (union (sing i0) (sing i1))) (sub_ins b _)
          have hrkT := (isIndep_iff M _).mp hT_ind
          have hc_ins := card_ins_of_false hbnT
          have hne_rk : M.rk (ins b (union (sing i0) (sing i1))) ≠ card (ins b (union (sing i0) (sing i1))) := fun heq => by
            have := (isIndep_iff M _).mpr heq; rw [hTlive] at this; exact Bool.noConfusion this
          unfold cl; apply decide_eq_true; omega
        have hbLS : loopSetS M B S b = true := by
          have ⟨hPS_eq, hUS_eq, _, _⟩ := tripleD2_geometry M hr hB hSB hS3 hdeadS hd2
          unfold loopSetS sdiff; rw [hPS_eq, hUS_eq]
          have hbnS : S b = false := by cases h : S b; rfl; exfalso; have := hSB b h; unfold compl at this; rw [hbB] at this; exact Bool.noConfusion this
          simp [hbB, hbnS, cl_mono M hTS b hcl_b]
        exact ⟨b, hbLS, hcl_b⟩
    · -- y ≠ i1: so unitMono i1 y = 0 ⇒ a_x = 0!
      exfalso
      simp only [hy1, ↓reduceIte, Nat.add_zero] at hfy
      have hax0 : card (compA M B x) = 0 := by omega
      have hay0 : card (compA M B y) = 0 := by
        have hle_xy := card_fundSupp_le_of_ltE M B hlt
        have hsx := (hall x hSx).1; have hsy := (hall y hSy).1; omega
      have hZ : IsZeroGapFace M B S (union (sing x) (sing y)) := ⟨hTS, hTne, hTneS, fun z hz => by
        unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
        · rw [of_decide_eq_true h1, hbx, hbaseS x hSx, hay0]
        · rw [of_decide_eq_true h2, hby, hbaseS y hSy, hax0]⟩
      have hTdead := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
      rcases hbad with hlive | hnm
      · rw [hTdead] at hlive; exact Bool.noConfusion hlive
      · rw [tripleD2_pair_remainder_eq M hr hB hSB hS3 hdeadS hd2 hSx hSy hne] at hnm
        rw [hax0, hay0] at hnm; unfold unitMono at hnm; simp only [hy1, ↓reduceIte, Nat.sub_zero] at hnm
        by_cases hx1 : x = i1
        · subst hx1; simp only [↓reduceIte] at hnm
          have ⟨_, hmem⟩ := pairFibre_valid_and_mem M hr hB (sub_trans hTS hSB) hcT hTdead (by rw [hdT hTdead, hax0, hay0]; omega) (pairFibre M B) rfl
          exact hnm (hmem x y hsortT).1
        · simp only [hx1, ↓reduceIte] at hnm
          have hz : embed2 x y (m2 0 0) = zeroMono := by funext z; unfold embed2 m2 zeroMono; simp
          rw [hz] at hnm; exact hnm (pairFibre_mem_zero M hr hB (sub_trans hTS hSB) hcT hTdead)

/-- **Universal Fact 2B (for `i2 ∈ forb1`)**: If `i2 ∈ forb1`, then `a_2 = 0`, AND there is `x ∈ {i0, i1}`
    with `a_x ≤ 1` and a loop `b ∈ L_S` in `cl M {x, i2}`! -/
theorem tripleD2_fact2_i2 {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hS3 : card S = 3)
    (hdeadS : isDeadB M B S = true) (hd2 : stratumDeg M B S = 2)
    {i0 i1 i2 : Fin n} (hsort : sortedElems M B S = [i0, i1, i2])
    (hforb : isForbM M B S (unitMono i2)) :
    card (compA M B i2) = 0 ∧
    ∃ x : Fin n, S x = true ∧ x ≠ i2 ∧ card (compA M B x) ≤ 1 ∧
      ∃ b : Fin n, loopSetS M B S b = true ∧ cl M (union (sing x) (sing i2)) b = true ∧
        (card (compA M B x) = 1 → compA M B x = sing b) := by
  have ⟨hPS_eq, hU_eq, _, hbaseS⟩ := tripleD2_geometry M hr hB hSB hS3 hdeadS hd2
  have ⟨hall, _, _, _, _, ha2_le1⟩ := compA_card_props M hr hB hSB hS3 hdeadS hd2 hsort
  have hs := isSortedLt_sortedElems M B S; rw [hsort] at hs
  have h02 : ltE M B i0 i2 = true := hs.1 i2 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h12 : ltE M B i1 i2 = true := hs.2.1 i2 List.mem_cons_self
  obtain ⟨T, hTS, hTne, hTneS, hfire, hbad⟩ := hforb
  have hfire' := (firesB_iff M B T _).mp hfire
  rcases triple_proper_subset_cases M hS3 hTS hTne hTneS with ⟨x, hSx, rfl⟩ | ⟨x, y, hSx, hSy, hlt, hne, rfl, hsortT, hcT⟩
  · exfalso
    have hfx := hfire' x (by unfold sing; simp)
    rw [tripleD2_sing_baseline M hr hB hSB hS3 hdeadS hd2 hSx] at hfx
    unfold addMono unitMono at hfx; rw [hbaseS x hSx] at hfx
    have hax_le4 := (hall x hSx).2
    by_cases hx2 : x = i2
    · subst hx2; simp at hfx; omega
    · simp [hx2] at hfx; omega
  · have ⟨_, _, _, hbx, hby, hUT, _, hdT⟩ := tripleD2_pair_geometry M hr hB hSB hS3 hdeadS hd2 hSx hSy hne
    have hfx := hfire' x (by unfold union sing; simp); rw [hbx] at hfx
    have hfy := hfire' y (by unfold union sing; simp); rw [hby] at hfy
    unfold addMono unitMono at hfx hfy; rw [hbaseS x hSx] at hfx; rw [hbaseS y hSy] at hfy
    by_cases hy2 : y = i2
    · subst hy2
      simp only [hne, ↓reduceIte, Nat.add_zero] at hfx
      simp only [↓reduceIte] at hfy
      have ha2_0 : card (compA M B y) = 0 := by omega
      have hax_le1 : card (compA M B x) ≤ 1 := by omega
      refine ⟨ha2_0, x, hSx, hne, hax_le1, ?_⟩
      by_cases hax0 : card (compA M B x) = 0
      · have hZ : IsZeroGapFace M B S (union (sing x) (sing y)) := ⟨hTS, hTne, hTneS, fun z hz => by
          unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
          · rw [of_decide_eq_true h1, hbx, hbaseS x hSx, ha2_0]
          · rw [of_decide_eq_true h2, hby, hbaseS y hSy, hax0]⟩
        have hTdead := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
        rcases hbad with hlive | hnm
        · rw [hTdead] at hlive; exact Bool.noConfusion hlive
        · rw [tripleD2_pair_remainder_eq M hr hB hSB hS3 hdeadS hd2 hSx hSy hne] at hnm
          rw [hax0, ha2_0] at hnm; unfold unitMono at hnm; simp only [hne, ↓reduceIte, Nat.sub_zero] at hnm
          have ⟨_, hmem⟩ := pairFibre_valid_and_mem M hr hB (sub_trans hTS hSB) hcT hTdead (by rw [hdT hTdead, hax0, ha2_0]; omega) (pairFibre M B) rfl
          have hne2 : (stratumK M B (union (sing x) (sing y))).hCoeff 1 ≠ 2 := fun heq => hnm ((hmem x y hsortT).2.1.mpr heq)
          have hh1 := stratumK_hCoeff_one_eq M hB (sub_trans hTS hSB) hTdead (by rw [hdT hTdead, hax0, ha2_0]; omega)
          rw [hcT] at hh1
          have hLpos : 1 ≤ card (loopSetS M B (union (sing x) (sing y))) := by omega
          obtain ⟨b, hbLT, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := loopSetS M B (union (sing x) (sing y))) (by rw [card_empty]; omega)
          have hbLS := zeroGap_loopSet_sub M hdeadS hZ b hbLT
          have hUT_eq : privUnion M B (union (sing x) (sing y)) = union (sing x) (sing y) := by
            rw [hUT, card_eq_zero_iff.mp hax0, card_eq_zero_iff.mp ha2_0]
            apply subset_ext; intro z; unfold union emptySet; simp
          have hbcl := ((Bool.and_eq_true _ _).mp hbLT).2; rw [hUT_eq] at hbcl
          exact ⟨b, hbLS, hbcl, fun h => by omega⟩
      · have hax1 : card (compA M B x) = 1 := by omega
        obtain ⟨b, hbAx, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := compA M B x) (by rw [card_empty, hax1]; omega)
        have hAx_eq : compA M B x = sing b := (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hbAx) (by rw [card_sing, hax1])).symm
        have hTlive : isDeadB M B (union (sing x) (sing y)) = false := by
          cases hTd : isDeadB M B (union (sing x) (sing y))
          · rfl
          · exfalso; rcases hbad with hlive | hnm
            · rw [hTd] at hlive; exact Bool.noConfusion hlive
            · rw [tripleD2_pair_remainder_eq M hr hB hSB hS3 hdeadS hd2 hSx hSy hne] at hnm
              rw [hax1, ha2_0] at hnm; unfold unitMono at hnm; simp only [hne, ↓reduceIte, Nat.sub_self] at hnm
              have hz : embed2 x y (m2 0 0) = zeroMono := by funext z; unfold embed2 m2 zeroMono; simp
              rw [hz] at hnm; exact hnm (pairFibre_mem_zero M hr hB (sub_trans hTS hSB) hcT hTd)
        have hUT_eq : privUnion M B (union (sing x) (sing y)) = ins b (union (sing x) (sing y)) := by
          rw [hUT, hAx_eq, card_eq_zero_iff.mp ha2_0]
          apply subset_ext; intro z; unfold union ins sing emptySet
          by_cases h1 : z = b <;> by_cases h2 : z = x <;> by_cases h3 : z = y <;> simp [h1, h2, h3]
        have hbB : B b = true := ((Bool.and_eq_true _ _).mp hbAx).1
        have hT_ind : M.isIndep (union (sing x) (sing y)) = true := indep_subset M hdeadS (by rw [hU_eq]; exact hTS)
        have hbnT : union (sing x) (sing y) b = false := by
          cases h : union (sing x) (sing y) b; rfl; exfalso
          have := hSB b (hTS b h); unfold compl at this; rw [hbB] at this; exact Bool.noConfusion this
        have hcl_b : cl M (union (sing x) (sing y)) b = true := by
          unfold isDeadB at hTlive; rw [hUT_eq] at hTlive
          have hle := rk_ins_le M b (union (sing x) (sing y))
          have hge := M.rk_mono _ (ins b (union (sing x) (sing y))) (sub_ins b _)
          have hrkT := (isIndep_iff M _).mp hT_ind
          have hc_ins := card_ins_of_false hbnT
          have hne_rk : M.rk (ins b (union (sing x) (sing y))) ≠ card (ins b (union (sing x) (sing y))) := fun heq => by
            have := (isIndep_iff M _).mpr heq; rw [hTlive] at this; exact Bool.noConfusion this
          unfold cl; apply decide_eq_true; omega
        have hbLS : loopSetS M B S b = true := by
          unfold loopSetS sdiff; rw [hPS_eq, hU_eq]
          have hbnS : S b = false := by cases h : S b; rfl; exfalso; have := hSB b h; unfold compl at this; rw [hbB] at this; exact Bool.noConfusion this
          simp [hbB, hbnS, cl_mono M hTS b hcl_b]
        exact ⟨b, hbLS, hcl_b, fun _ => hAx_eq⟩
    · exfalso
      -- y ≠ i2 and x < y ⇒ x ≠ i2 as well (since i2 is the maximum of S)!
      have hx2 : x ≠ i2 := by
        intro hx; subst hx
        have hymem : y ∈ sortedElems M B S := (mem_sortedElems_iff M B S y).mpr hSy
        rw [hsort] at hymem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hymem
        rcases hymem with rfl | rfl | rfl
        · rw [ltE_asym M B h02] at hlt; exact Bool.noConfusion hlt
        · rw [ltE_asym M B h12] at hlt; exact Bool.noConfusion hlt
        · exact hy2 rfl
      simp only [hx2, hy2, ↓reduceIte, Nat.add_zero] at hfx hfy
      have hax0 : card (compA M B x) = 0 := by omega
      have hay0 : card (compA M B y) = 0 := by omega
      have hZ : IsZeroGapFace M B S (union (sing x) (sing y)) := ⟨hTS, hTne, hTneS, fun z hz => by
        unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
        · rw [of_decide_eq_true h1, hbx, hbaseS x hSx, hay0]
        · rw [of_decide_eq_true h2, hby, hbaseS y hSy, hax0]⟩
      have hTdead := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
      rcases hbad with hlive | hnm
      · rw [hTdead] at hlive; exact Bool.noConfusion hlive
      · rw [tripleD2_pair_remainder_eq M hr hB hSB hS3 hdeadS hd2 hSx hSy hne] at hnm
        rw [hax0, hay0] at hnm; unfold unitMono at hnm; simp only [hx2, hy2, ↓reduceIte, Nat.sub_zero] at hnm
        have hz : embed2 x y (m2 0 0) = zeroMono := by funext z; unfold embed2 m2 zeroMono; simp
        rw [hz] at hnm; exact hnm (pairFibre_mem_zero M hr hB (sub_trans hTS hSB) hcT hTdead)

/-- **Degree-1 Forbidden Count Bound for `d_S = 2` Triples**:
    1. If `card (loopSetS M B S) = 0`, then NO coordinate of `S` is degree-1 forbidden (`forb1 = ∅`);
    2. If `card (loopSetS M B S) = 1`, then AT MOST ONE coordinate of `S` is degree-1 forbidden! -/
theorem tripleD2_forb1_bound {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hS3 : card S = 3)
    (hdeadS : isDeadB M B S = true) (hd2 : stratumDeg M B S = 2)
    {i0 i1 i2 : Fin n} (hsort : sortedElems M B S = [i0, i1, i2]) :
    (card (loopSetS M B S) = 0 →
      ¬ isForbM M B S (unitMono i0) ∧ ¬ isForbM M B S (unitMono i1) ∧ ¬ isForbM M B S (unitMono i2)) ∧
    (card (loopSetS M B S) = 1 →
      ¬ (isForbM M B S (unitMono i0) ∧ isForbM M B S (unitMono i1)) ∧
      ¬ (isForbM M B S (unitMono i0) ∧ isForbM M B S (unitMono i2)) ∧
      ¬ (isForbM M B S (unitMono i1) ∧ isForbM M B S (unitMono i2))) := by
  have ⟨hPS_eq, hU_eq, _, _⟩ := tripleD2_geometry M hr hB hSB hS3 hdeadS hd2
  have ⟨hall, _, _, _, _, _⟩ := compA_card_props M hr hB hSB hS3 hdeadS hd2 hsort
  have hs := isSortedLt_sortedElems M B S; rw [hsort] at hs
  have h01 : ltE M B i0 i1 = true := hs.1 i1 List.mem_cons_self
  have h12 : ltE M B i1 i2 = true := hs.2.1 i2 List.mem_cons_self
  have h02 : ltE M B i0 i2 = true := ltE_trans M B h01 h12
  have hne01 : i0 ≠ i1 := fun h => by subst h; rw [ltE_irrefl] at h01; exact Bool.noConfusion h01
  have hne02 : i0 ≠ i2 := fun h => by subst h; rw [ltE_irrefl] at h02; exact Bool.noConfusion h02
  have hne12 : i1 ≠ i2 := fun h => by subst h; rw [ltE_irrefl] at h12; exact Bool.noConfusion h12
  have hSi0 : S i0 = true := (mem_sortedElems_iff M B S i0).mp (by rw [hsort]; exact List.mem_cons_self)
  have hSi1 : S i1 = true := (mem_sortedElems_iff M B S i1).mp (by rw [hsort]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hSi2 : S i2 = true := (mem_sortedElems_iff M B S i2).mp (by rw [hsort]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  -- Helper: if a_0 = 4, then P_{i0} = {b0} with b0 ∈ loopSetS M B S and b0 ∈ cl M (sing i0) and i0 ∈ cl M (sing b0)!
  have ha0_loop : card (compA M B i0) = 4 →
      ∃ b0 : Fin n, loopSetS M B S b0 = true ∧ fundSupp M B i0 = sing b0 ∧
        cl M (sing b0) i0 = true ∧ cl M (sing i0) b0 = true := by
    intro ha4
    have hP1 : card (fundSupp M B i0) = 1 := by have := (hall i0 hSi0).1; omega
    obtain ⟨b0, hb0P, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := fundSupp M B i0) (by rw [card_empty, hP1]; omega)
    have hPeq : fundSupp M B i0 = sing b0 := (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hb0P) (by rw [card_sing, hP1])).symm
    have hcirc := fundCirc_isCircuit M hB (compl_to_false (hSB i0 hSi0))
    have hCeq : fundCirc M B i0 = ins i0 (sing b0) := by rw [← hPeq]; rfl
    have hb0B : B b0 = true := ((Bool.and_eq_true _ _).mp hb0P).1
    have hne_b0i0 : b0 ≠ i0 := fun h => by subst h; have := compl_to_false (hSB b0 hSi0); rw [hb0B] at this; exact Bool.noConfusion this
    have hi0_ind : M.isIndep (sing i0) = true := indep_subset M hdeadS (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz, hU_eq]; exact hSi0)
    have hb0_ind : M.isIndep (sing b0) = true := indep_subset M hB.1 (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hb0B)
    have hdep : M.isIndep (ins i0 (sing b0)) = false := by rw [← hCeq]; exact hcirc.1.1
    have hc2 : card (ins i0 (sing b0)) = 2 := by rw [card_ins_of_false (by unfold sing; simp [hne_b0i0.symm]), card_sing]
    have hrk1 : M.rk (ins i0 (sing b0)) = 1 := by
      have hge := M.rk_mono (sing b0) (ins i0 (sing b0)) (sub_ins i0 _)
      have hle := M.rk_le_card (ins i0 (sing b0))
      have hrkb := (isIndep_iff M _).mp hb0_ind; rw [card_sing] at hrkb
      have hne2 : M.rk (ins i0 (sing b0)) ≠ 2 := fun heq => by
        have := (isIndep_iff M _).mpr (by rw [heq, hc2]); rw [hdep] at this; exact Bool.noConfusion this
      omega
    have hcl_i0 : cl M (sing b0) i0 = true := by
      unfold cl; apply decide_eq_true; rw [hrk1, (isIndep_iff M _).mp hb0_ind, card_sing]
    have hcl_b0 : cl M (sing i0) b0 = true := by
      have hsw : ins b0 (sing i0) = ins i0 (sing b0) := by
        apply subset_ext; intro z; unfold ins sing; by_cases h1 : z = b0 <;> by_cases h2 : z = i0 <;> simp [h1, h2]
      unfold cl; apply decide_eq_true; rw [hsw, hrk1, (isIndep_iff M _).mp hi0_ind, card_sing]
    have hb0_LS : loopSetS M B S b0 = true := by
      unfold loopSetS sdiff; rw [hPS_eq, hU_eq]
      have hbnS : S b0 = false := by cases h : S b0; rfl; exfalso; have := hSB b0 h; unfold compl at this; rw [hb0B] at this; exact Bool.noConfusion this
      have hsub : sub (sing i0) S := fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hSi0
      simp [hb0B, hbnS, cl_mono M hsub b0 hcl_b0]
    exact ⟨b0, hb0_LS, hPeq, hcl_i0, hcl_b0⟩
  -- Helper: if b ∈ cl_M {u, v} and b ∈ cl_M {u, w} (u, v, w distinct in S), then b ∈ cl_M {u} ⇒ card (compA M B u) = 4!
  have hcl_inter_sing : ∀ (u v w b : Fin n), S u = true → S v = true → S w = true →
      u ≠ v → u ≠ w → v ≠ w → B b = true →
      cl M (union (sing u) (sing v)) b = true → cl M (union (sing u) (sing w)) b = true →
      card (compA M B u) = 4 := by
    intro u v w b hSu hSv hSw huv huw hvw hbB hcl1 hcl2
    have hS_ind : M.isIndep S = true := by rw [← hU_eq]; exact hdeadS
    have hsub1 : sub (union (sing u) (sing v)) S := fun z hz => by
      unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
      · rw [of_decide_eq_true h1]; exact hSu
      · rw [of_decide_eq_true h2]; exact hSv
    have hsub2 : sub (union (sing u) (sing w)) S := fun z hz => by
      unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
      · rw [of_decide_eq_true h1]; exact hSu
      · rw [of_decide_eq_true h2]; exact hSw
    have hcl_S : cl M S b = true := cl_mono M hsub1 b hcl1
    have hDb1 := (cl_iff_minSpanU_sub M hS_ind hcl_S hsub1).mp hcl1
    have hDb2 := (cl_iff_minSpanU_sub M hS_ind hcl_S hsub2).mp hcl2
    have hDb_u : sub (minSpanU M S b) (sing u) := fun z hz => by
      have h1 := hDb1 z hz; have h2 := hDb2 z hz
      unfold union sing at h1 h2; unfold sing
      rcases (Bool.or_eq_true _ _).mp h1 with hzu | hzv
      · exact hzu
      · rcases (Bool.or_eq_true _ _).mp h2 with hzu | hzw
        · exact hzu
        · exfalso; exact hvw ((of_decide_eq_true hzv).symm.trans (of_decide_eq_true hzw))
    have hcl_u : cl M (sing u) b = true :=
      cl_mono M hDb_u b ((cl_iff_minSpanU_sub M hS_ind hcl_S (fun z hz => ((Bool.and_eq_true _ _).mp hz).1)).mpr (sub_refl _))
    -- b ∈ cl_M {u} ⇒ ins b {u} = fundCirc M B u ⇒ P_u = {b} ⇒ a_u = 4!
    have hbn : b ≠ u := fun h => by subst h; have := compl_to_false (hSB b hSu); rw [hbB] at this; exact Bool.noConfusion this
    have hbPu : fundSupp M B u b = true := by
      cases hp : fundSupp M B u b
      · exfalso
        have hclu_er : cl M (erase B b) u = true := by
          cases hc : cl M (erase B b) u
          · exfalso; have := (fundSupp_iff_in_cl_erase M hB hbB).mpr hc; rw [hp] at this; exact Bool.noConfusion this
          · rfl
        have hclb := cl_mono M (B := cl M (erase B b)) (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hclu_er) b hcl_u
        rw [cl_idem] at hclb; have hr1 := of_decide_eq_true hclb; rw [ins_erase_eq hbB] at hr1
        have hr2 := (isIndep_iff M B).mp hB.1; have hr3 := (isIndep_iff M _).mp (indep_subset M hB.1 (erase_sub B b))
        have hc := card_erase_of_true hbB; omega
      · rfl
    have hsubC : sub (ins b (sing u)) (fundCirc M B u) := fun z hz => by
      unfold ins sing at hz; unfold fundCirc ins
      rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
      · rw [of_decide_eq_true h1]; simp [hbPu]
      · simp [h2]
    have hdep : M.isIndep (ins b (sing u)) = false := by
      have hcl' := of_decide_eq_true hcl_u; have hle := M.rk_le_card (sing u); rw [card_sing] at hle
      have hc := card_ins_of_false (show sing u b = false by unfold sing; simp [hbn]); rw [card_sing] at hc
      cases hi : M.isIndep (ins b (sing u)); rfl; exfalso; have := (isIndep_iff M _).mp hi; omega
    have hcirc := fundCirc_isCircuit M hB (compl_to_false (hSB u hSu))
    have heqC : ins b (sing u) = fundCirc M B u := Classical.byContradiction fun hne => by
      obtain ⟨q, hqC, hqA⟩ := exists_mem_sdiff_of_card_lt (card_lt_of_sub_ne hsubC hne)
      have hsub_er : sub (ins b (sing u)) (erase (fundCirc M B u) q) := fun z hz => by
        unfold erase; have hzq : z ≠ q := fun h => by rw [h, hqA] at hz; exact Bool.noConfusion hz
        simp [hsubC z hz, hzq]
      have := indep_subset M (hcirc.1.2 q hqC) hsub_er; rw [hdep] at this; exact Bool.noConfusion this
    have hPeq : fundSupp M B u = sing b := by
      apply subset_ext; intro z; unfold sing
      have hfz := congrFun heqC z; unfold fundCirc ins sing at hfz
      by_cases hzb : z = b
      · subst hzb; simp only [decide_true] at hfz ⊢; simp [hbn] at hfz; exact hfz
      · simp only [decide_eq_false hzb] at hfz ⊢
        by_cases hzu : z = u
        · subst hzu; unfold fundSupp; simp [compl_to_false (hSB z hSu)]
        · simp [hzu] at hfz; exact hfz
    have hsum := (hall u hSu).1; rw [hPeq, card_sing] at hsum; omega
  constructor
  · intro hL0
    have hLemp := card_eq_zero_iff.mp hL0
    refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
    · obtain ⟨b, hbLS, _, _, _⟩ := ha0_loop ((tripleD2_fact1 M hr hB hSB hS3 hdeadS hd2 hsort).mp h0)
      rw [hLemp] at hbLS; exact Bool.noConfusion hbLS
    · obtain ⟨_, _, _, b, hbLS, _⟩ := tripleD2_fact2 M hr hB hSB hS3 hdeadS hd2 hsort h1
      rw [hLemp] at hbLS; exact Bool.noConfusion hbLS
    · obtain ⟨_, _, _, _, _, b, hbLS, _, _⟩ := tripleD2_fact2_i2 M hr hB hSB hS3 hdeadS hd2 hsort h2
      rw [hLemp] at hbLS; exact Bool.noConfusion hbLS
  · intro hL1
    have hLuniq : ∀ b1 b2 : Fin n, loopSetS M B S b1 = true → loopSetS M B S b2 = true → b1 = b2 := by
      intro b1 b2 h1 h2
      have hsub1 : sub (sing b1) (loopSetS M B S) := fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact h1
      have heq1 : loopSetS M B S = sing b1 := (eq_of_sub_of_card_eq hsub1 (by rw [card_sing, hL1])).symm
      rw [heq1] at h2; unfold sing at h2; exact (of_decide_eq_true h2).symm
    refine ⟨fun ⟨h0, h1⟩ => ?_, fun ⟨h0, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · have ha0 := (tripleD2_fact1 M hr hB hSB hS3 hdeadS hd2 hsort).mp h0
      have ⟨_, _, ha0_le1, _⟩ := tripleD2_fact2 M hr hB hSB hS3 hdeadS hd2 hsort h1
      omega
    · have ha0 := (tripleD2_fact1 M hr hB hSB hS3 hdeadS hd2 hsort).mp h0
      obtain ⟨b0, hb0LS, _, hcl_i0_b0, _⟩ := ha0_loop ha0
      obtain ⟨_, x, hSx, hxi2, hax_le1, b2, hb2LS, hcl_x2, _⟩ := tripleD2_fact2_i2 M hr hB hSB hS3 hdeadS hd2 hsort h2
      have hbeq : b2 = b0 := hLuniq b2 b0 hb2LS hb0LS
      subst hbeq
      have hxi0 : x ≠ i0 := fun h => by subst h; omega
      -- Since b2 ∈ cl_M {x, i2} and i0 ∈ cl_M {b2}, i0 ∈ cl_M {x, i2}, contradicting S = {i0, x, i2} independent!
      have hcl_i0_x2 : cl M (union (sing x) (sing i2)) i0 = true := by
        have hsub : sub (sing b2) (cl M (union (sing x) (sing i2))) := fun z hz => by
          unfold sing at hz; rw [of_decide_eq_true hz]; exact hcl_x2
        have := cl_mono M hsub i0 hcl_i0_b0; rw [cl_idem] at this; exact this
      have hS_ind : M.isIndep S = true := by rw [← hU_eq]; exact hdeadS
      have hsub_er : sub (union (sing x) (sing i2)) (erase S i0) := fun z hz => by
        unfold union sing at hz; unfold erase
        rcases (Bool.or_eq_true _ _).mp hz with hzx | hzi2
        · rw [of_decide_eq_true hzx]; simp [hSx, hxi0]
        · rw [of_decide_eq_true hzi2]; simp [hSi2, hne02.symm]
      have hcl_er := cl_mono M hsub_er i0 hcl_i0_x2
      have hr1 := of_decide_eq_true hcl_er; rw [ins_erase_eq hSi0] at hr1
      have hr2 := (isIndep_iff M S).mp hS_ind
      have hr3 := (isIndep_iff M _).mp (indep_subset M hS_ind (erase_sub S i0))
      have hc := card_erase_of_true hSi0; omega
    · obtain ⟨ha1_0, _, ha0_le1, b1, hb1LS, hcl_01⟩ := tripleD2_fact2 M hr hB hSB hS3 hdeadS hd2 hsort h1
      obtain ⟨_, x, hSx, hxi2, _, b2, hb2LS, hcl_x2, _⟩ := tripleD2_fact2_i2 M hr hB hSB hS3 hdeadS hd2 hsort h2
      have hbeq : b2 = b1 := hLuniq b2 b1 hb2LS hb1LS
      subst hbeq
      have hb2B : B b2 = true := stratumP_sub_B M B S b2 ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hb2LS).1).1
      have hxmem : x ∈ sortedElems M B S := (mem_sortedElems_iff M B S x).mpr hSx
      rw [hsort] at hxmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxmem
      rcases hxmem with hx0 | hx1 | hx2
      · subst x
        have ha0_4 := hcl_inter_sing i0 i1 i2 b2 hSi0 hSi1 hSi2 hne01 hne02 hne12 hb2B hcl_01 hcl_x2
        omega
      · subst x
        have hcl_10 : cl M (union (sing i1) (sing i0)) b2 = true := by
          have heq : union (sing i1) (sing i0) = union (sing i0) (sing i1) := by apply subset_ext; intro z; unfold union; exact Bool.or_comm _ _
          rw [heq]; exact hcl_01
        have ha1_4 := hcl_inter_sing i1 i0 i2 b2 hSi1 hSi0 hSi2 hne01.symm hne12 hne02 hb2B hcl_10 hcl_x2
        omega
      · exact hxi2 hx2


/-! # Section 3: Universal Facts 3–6, Loopless 2-Circuit Witness & Universal Injection -/

/-- Helper: `2 * e_x` monomial (`fun z => if z = x then 2 else 0`). -/
def sqMono {n : Nat} (x : Fin n) : Monomial n := fun z => if z = x then 2 else 0

/-- Helper: `e_x + e_y` mixed degree-2 monomial (`x ≠ y`). -/
def mixMono {n : Nat} (x y : Fin n) : Monomial n := addMono (unitMono x) (unitMono y)

theorem monoDeg_sqMono {n : Nat} (x : Fin n) : monoDeg (sqMono x) = 2 := by
  have := monoDeg_update (zeroMono (n := n)) x 2; rw [monoDeg_zero] at this
  change monoDeg (sqMono x) + 0 = 0 + 2 at this; omega

theorem monoDeg_mixMono {n : Nat} (x y : Fin n) : monoDeg (mixMono x y) = 2 := by
  unfold mixMono; rw [monoDeg_add, monoDeg_unitMono, monoDeg_unitMono]

/-- **Universal Fact 3**: When `i0 ∉ forb1` (`a_0 ≤ 3`), `sqMono i0 ∈ forb2 ↔ card (compA M B i0) = 3`! -/
theorem tripleD2_fact3 {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hS3 : card S = 3)
    (hdeadS : isDeadB M B S = true) (hd2 : stratumDeg M B S = 2)
    {i0 i1 i2 : Fin n} (hsort : sortedElems M B S = [i0, i1, i2])
    (hnf0 : ¬ isForbM M B S (unitMono i0)) :
    isForbM M B S (sqMono i0) ↔ card (compA M B i0) = 3 := by
  have ⟨_, _, _, hbaseS⟩ := tripleD2_geometry M hr hB hSB hS3 hdeadS hd2
  have ⟨hall, ha21, ha10, _, _, _⟩ := compA_card_props M hr hB hSB hS3 hdeadS hd2 hsort
  have hSi0 : S i0 = true := (mem_sortedElems_iff M B S i0).mp (by rw [hsort]; exact List.mem_cons_self)
  have ha0_le3 : card (compA M B i0) ≤ 3 := by
    have h4 := (hall i0 hSi0).2
    have hne4 : card (compA M B i0) ≠ 4 := fun h => hnf0 ((tripleD2_fact1 M hr hB hSB hS3 hdeadS hd2 hsort).mpr h)
    omega
  have hs := isSortedLt_sortedElems M B S; rw [hsort] at hs
  have h01 : ltE M B i0 i1 = true := hs.1 i1 List.mem_cons_self
  have h02 : ltE M B i0 i2 = true := hs.1 i2 (List.mem_cons_of_mem _ List.mem_cons_self)
  constructor
  · intro ⟨T, hTS, hTne, hTneS, hfire, hbad⟩
    have hfire' := (firesB_iff M B T _).mp hfire
    rcases triple_proper_subset_cases M hS3 hTS hTne hTneS with ⟨x, hSx, rfl⟩ | ⟨x, y, hSx, hSy, hlt, hne, rfl, hsortT, hcT⟩
    · have hfx := hfire' x (by unfold sing; simp)
      rw [tripleD2_sing_baseline M hr hB hSB hS3 hdeadS hd2 hSx] at hfx
      unfold addMono sqMono at hfx; rw [hbaseS x hSx] at hfx
      have hax_le4 := (hall x hSx).2
      by_cases hxi : x = i0
      · subst hxi; simp at hfx; omega
      · simp [hxi] at hfx; omega
    · exfalso
      have ⟨_, _, _, hbx, hby, _, _, hdT⟩ := tripleD2_pair_geometry M hr hB hSB hS3 hdeadS hd2 hSx hSy hne
      have hfx := hfire' x (by unfold union sing; simp); rw [hbx] at hfx
      have hfy := hfire' y (by unfold union sing; simp); rw [hby] at hfy
      unfold addMono sqMono at hfx hfy; rw [hbaseS x hSx] at hfx; rw [hbaseS y hSy] at hfy
      have hy_ne0 : y ≠ i0 := by
        intro hy0; subst hy0
        have hxmem : x ∈ sortedElems M B S := (mem_sortedElems_iff M B S x).mpr hSx
        rw [hsort] at hxmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxmem
        rcases hxmem with rfl | rfl | rfl
        · exact hne rfl
        · rw [ltE_asym M B h01] at hlt; exact Bool.noConfusion hlt
        · rw [ltE_asym M B h02] at hlt; exact Bool.noConfusion hlt
      simp only [hy_ne0, ↓reduceIte, Nat.add_zero] at hfy
      have hax0 : card (compA M B x) = 0 := by omega
      have hay0 : card (compA M B y) = 0 := by
        have hle_xy := card_fundSupp_le_of_ltE M B hlt
        have hsx := (hall x hSx).1; have hsy := (hall y hSy).1; omega
      have hZ : IsZeroGapFace M B S (union (sing x) (sing y)) := ⟨hTS, hTne, hTneS, fun z hz => by
        unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
        · rw [of_decide_eq_true h1, hbx, hbaseS x hSx, hay0]
        · rw [of_decide_eq_true h2, hby, hbaseS y hSy, hax0]⟩
      have hTdead := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
      rcases hbad with hlive | hnm
      · rw [hTdead] at hlive; exact Bool.noConfusion hlive
      · rw [tripleD2_pair_remainder_eq M hr hB hSB hS3 hdeadS hd2 hSx hSy hne] at hnm
        rw [hax0, hay0] at hnm; unfold sqMono at hnm; simp only [hy_ne0, ↓reduceIte, Nat.sub_zero] at hnm
        by_cases hxi : x = i0
        · subst hxi; simp only [↓reduceIte] at hnm
          exact hnm (pairFibre_mem_20_of_d3 M hr hB (sub_trans hTS hSB) hcT hTdead (by rw [hdT hTdead, hax0, hay0]) hsortT)
        · simp only [hxi, ↓reduceIte] at hnm
          have hz : embed2 x y (m2 0 0) = zeroMono := by funext z; unfold embed2 m2 zeroMono; simp
          rw [hz] at hnm; exact hnm (pairFibre_mem_zero M hr hB (sub_trans hTS hSB) hcT hTdead)
  · intro ha0_3
    refine ⟨sing i0, fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hSi0,
      fun h => by have := congrFun h i0; unfold sing emptySet at this; simp at this,
      fun h => by rw [← h, card_sing] at hS3; omega, ?_, Or.inl (singleton_live M hB (compl_to_false (hSB i0 hSi0)))⟩
    apply (firesB_iff M B (sing i0) _).mpr; intro z hz; unfold sing at hz; rw [of_decide_eq_true hz]
    rw [tripleD2_sing_baseline M hr hB hSB hS3 hdeadS hd2 hSi0, ha0_3]
    unfold addMono sqMono; rw [hbaseS i0 hSi0]; simp

/-- **Universal Fact 4 & 5 (unified for `y ∈ {i1, i2}` with `y ∉ forb1`)**:
    If `sqMono y ∈ forb2` (`y ∈ {i1, i2}`), then `card (compA M B y) = 0`, AND there is `x ∈ S`
    with `ltE M B x y = true`, `card (compA M B x) ≤ 2`, AND a 2-subset `P = {p, q} ⊆ B` (`p ≠ q`)
    such that `M.rk (union (union (sing x) (sing y)) P) = 3` (and when `y = i1`, `x = i0` so `a_0 ≤ 2` and `a_2 = 0`!)! -/
theorem tripleD2_fact45 {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hS3 : card S = 3)
    (hdeadS : isDeadB M B S = true) (hd2 : stratumDeg M B S = 2)
    {i0 i1 i2 : Fin n} (hsort : sortedElems M B S = [i0, i1, i2])
    {y : Fin n} (hy12 : y = i1 ∨ y = i2) (hnfy : ¬ isForbM M B S (unitMono y))
    (hforb : isForbM M B S (sqMono y)) :
    card (compA M B y) = 0 ∧
    ∃ x : Fin n, S x = true ∧ ltE M B x y = true ∧ x ≠ y ∧ card (compA M B x) ≤ 2 ∧
      ∃ p q : Fin n, B p = true ∧ B q = true ∧ p ≠ q ∧
        M.rk (union (union (sing x) (sing y)) (union (sing p) (sing q))) = 3 ∧
        (M.rk (ins p (union (sing x) (sing y))) = 3 ∧ M.rk (ins q (union (sing x) (sing y))) = 3) := by
  have ⟨hPS_eq, hU_eq, _, hbaseS⟩ := tripleD2_geometry M hr hB hSB hS3 hdeadS hd2
  have ⟨hall, ha21, ha10, _, ha1_le2, ha2_le1⟩ := compA_card_props M hr hB hSB hS3 hdeadS hd2 hsort
  have hSy : S y = true := by
    rcases hy12 with hy1 | hy2
    · rw [hy1]; exact (mem_sortedElems_iff M B S i1).mp (by rw [hsort]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    · rw [hy2]; exact (mem_sortedElems_iff M B S i2).mp (by rw [hsort]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hay_le2 : card (compA M B y) ≤ 2 := by
    rcases hy12 with hy1 | hy2
    · rw [hy1]; omega
    · rw [hy2]; omega
  obtain ⟨T, hTS, hTne, hTneS, hfire, hbad⟩ := hforb
  have hfire' := (firesB_iff M B T _).mp hfire
  rcases triple_proper_subset_cases M hS3 hTS hTne hTneS with ⟨x, hSx, rfl⟩ | ⟨x, w, hSx, hSw, hlt, hne, rfl, hsortT, hcT⟩
  · exfalso
    have hfx := hfire' x (by unfold sing; simp)
    rw [tripleD2_sing_baseline M hr hB hSB hS3 hdeadS hd2 hSx] at hfx
    unfold addMono sqMono at hfx; rw [hbaseS x hSx] at hfx
    have hax_le4 := (hall x hSx).2
    by_cases hxy : x = y
    · subst hxy; simp at hfx; omega
    · simp [hxy] at hfx; omega
  · have ⟨hPT, _, _, hbx, hbw, hUT, hcUT, hdT⟩ := tripleD2_pair_geometry M hr hB hSB hS3 hdeadS hd2 hSx hSw hne
    have hfx := hfire' x (by unfold union sing; simp); rw [hbx] at hfx
    have hfw := hfire' w (by unfold union sing; simp); rw [hbw] at hfw
    unfold addMono sqMono at hfx hfw; rw [hbaseS x hSx] at hfx; rw [hbaseS w hSw] at hfw
    by_cases hwy : w = y
    · subst w
      simp only [hne, ↓reduceIte, Nat.add_zero] at hfx
      simp only [↓reduceIte] at hfw
      have hay0 : card (compA M B y) = 0 := by omega
      have hax_le2 : card (compA M B x) ≤ 2 := by omega
      have hPy_eq : fundSupp M B y = B := by
        have hPsub : sub (fundSupp M B y) B := fun z hz => ((Bool.and_eq_true _ _).mp hz).1
        have hsum := (hall y hSy).1
        exact eq_of_sub_of_card_eq hPsub (by rw [hB.2, hr]; omega)
      have hxy_ind : M.isIndep (union (sing x) (sing y)) = true := indep_subset M hdeadS (by rw [hU_eq]; exact hTS)
      have hxy_rk : M.rk (union (sing x) (sing y)) = 2 := by
        rw [(isIndep_iff M _).mp hxy_ind, hcT]
      refine ⟨hay0, x, hSx, hlt, hne, hax_le2, ?_⟩
      -- Helper: if b ∈ B and card (compA M B x) ≥ 1, then b ∉ cl_M {x, y} (unless a_x = 1 and b ∈ A_x, wait: if a_x ≥ 1,
      -- if b ∈ A_x then P_y = ins b P_x forces a_x = 1 and T fires live at unitMono y contradicting hnfy!
      -- if b ∉ A_x then b ∈ P_x ∩ P_y, so fundSupp_eq_of_cl_pair_both forces P_x = P_y contradicting a_x ≥ 1!)
      have hncl_xy : ∀ b : Fin n, B b = true → card (compA M B x) ≥ 1 →
          cl M (union (sing x) (sing y)) b = false := by
        intro b hbB hax1
        cases hcl : cl M (union (sing x) (sing y)) b; rfl; exfalso
        have hbn_y : cl M (sing y) b = false := by
          cases h : cl M (sing y) b; rfl; exfalso
          -- b ∈ cl_M {y} ⇒ P_y = {b}, contradicting |P_y| = 5!
          have hbPy : fundSupp M B y b = true := by rw [hPy_eq]; exact hbB
          have hbn : b ≠ y := fun heq => by subst heq; have := compl_to_false (hSB b hSy); rw [hbB] at this; exact Bool.noConfusion this
          have hsubC : sub (ins b (sing y)) (fundCirc M B y) := fun z hz => by
            unfold ins sing at hz; unfold fundCirc ins; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
            · rw [of_decide_eq_true h1]; simp [hbPy]
            · simp [h2]
          have hdep : M.isIndep (ins b (sing y)) = false := by
            have hcl' := of_decide_eq_true h; have hle := M.rk_le_card (sing y); rw [card_sing] at hle
            have hc := card_ins_of_false (show sing y b = false by unfold sing; simp [hbn]); rw [card_sing] at hc
            cases hi : M.isIndep (ins b (sing y)); rfl; exfalso; have := (isIndep_iff M _).mp hi; omega
          have hcirc := fundCirc_isCircuit M hB (compl_to_false (hSB y hSy))
          have heqC : ins b (sing y) = fundCirc M B y := Classical.byContradiction fun hneq => by
            obtain ⟨q, hqC, hqA⟩ := exists_mem_sdiff_of_card_lt (card_lt_of_sub_ne hsubC hneq)
            have hsub_er : sub (ins b (sing y)) (erase (fundCirc M B y) q) := fun z hz => by
              unfold erase; have hzq : z ≠ q := fun heq => by rw [heq, hqA] at hz; exact Bool.noConfusion hz
              simp [hsubC z hz, hzq]
            have := indep_subset M (hcirc.1.2 q hqC) hsub_er; rw [hdep] at this; exact Bool.noConfusion this
          have hcC : card (fundCirc M B y) = 6 := by
            unfold fundCirc; rw [hPy_eq, card_ins_of_false (compl_to_false (hSB y hSy)), hB.2, hr]
          have hc2 : card (ins b (sing y)) = 2 := by rw [card_ins_of_false (by unfold sing; simp [hbn]), card_sing]
          rw [heqC] at hc2; omega
        have hbn_x : cl M (sing x) b = false := by
          cases h : cl M (sing x) b; rfl; exfalso
          have hax_le2' := hax_le2
          have hbPx : fundSupp M B x b = true := by
            cases hp : fundSupp M B x b
            · exfalso
              have hclx_er : cl M (erase B b) x = true := by
                cases hc : cl M (erase B b) x
                · exfalso; have := (fundSupp_iff_in_cl_erase M hB hbB).mpr hc; rw [hp] at this; exact Bool.noConfusion this
                · rfl
              have hclb := cl_mono M (B := cl M (erase B b)) (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hclx_er) b h
              rw [cl_idem] at hclb; have hr1 := of_decide_eq_true hclb; rw [ins_erase_eq hbB] at hr1
              have hr2 := (isIndep_iff M B).mp hB.1; have hr3 := (isIndep_iff M _).mp (indep_subset M hB.1 (erase_sub B b))
              have hc := card_erase_of_true hbB; omega
            · rfl
          have hbn : b ≠ x := fun heq => by subst heq; have := compl_to_false (hSB b hSx); rw [hbB] at this; exact Bool.noConfusion this
          have hsubC : sub (ins b (sing x)) (fundCirc M B x) := fun z hz => by
            unfold ins sing at hz; unfold fundCirc ins; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
            · rw [of_decide_eq_true h1]; simp [hbPx]
            · simp [h2]
          have hdep : M.isIndep (ins b (sing x)) = false := by
            have hcl' := of_decide_eq_true h; have hle := M.rk_le_card (sing x); rw [card_sing] at hle
            have hc := card_ins_of_false (show sing x b = false by unfold sing; simp [hbn]); rw [card_sing] at hc
            cases hi : M.isIndep (ins b (sing x)); rfl; exfalso; have := (isIndep_iff M _).mp hi; omega
          have hcirc := fundCirc_isCircuit M hB (compl_to_false (hSB x hSx))
          have heqC : ins b (sing x) = fundCirc M B x := Classical.byContradiction fun hneq => by
            obtain ⟨q, hqC, hqA⟩ := exists_mem_sdiff_of_card_lt (card_lt_of_sub_ne hsubC hneq)
            have hsub_er : sub (ins b (sing x)) (erase (fundCirc M B x) q) := fun z hz => by
              unfold erase; have hzq : z ≠ q := fun heq => by rw [heq, hqA] at hz; exact Bool.noConfusion hz
              simp [hsubC z hz, hzq]
            have := indep_subset M (hcirc.1.2 q hqC) hsub_er; rw [hdep] at this; exact Bool.noConfusion this
          have hPx_f : fundSupp M B x x = false := by unfold fundSupp; simp [compl_to_false (hSB x hSx)]
          have hcC : card (fundCirc M B x) = 1 + card (fundSupp M B x) := by unfold fundCirc; rw [card_ins_of_false hPx_f]; omega
          have hc2 : card (ins b (sing x)) = 2 := by rw [card_ins_of_false (by unfold sing; simp [hbn]), card_sing]
          have hsum := (hall x hSx).1; rw [heqC] at hc2; omega
        have hbPy : fundSupp M B y b = true := by rw [hPy_eq]; exact hbB
        cases hPx : fundSupp M B x b
        · have hcl_yx : cl M (union (sing y) (sing x)) b = true := by
            have heq : union (sing y) (sing x) = union (sing x) (sing y) := by apply subset_ext; intro z; unfold union; exact Bool.or_comm _ _
            rw [heq]; exact hcl
          have hPeq := fundSupp_eq_ins_of_cl_pair M hB hbB hcl_yx hbn_y hbPy hPx
          have hsumx := (hall x hSx).1
          have hc5 : card (fundSupp M B y) = 1 + card (fundSupp M B x) := by
            rw [hPeq, card_ins_of_false hPx]; omega
          rw [hPy_eq, hB.2, hr] at hc5
          have hax_eq1 : card (compA M B x) = 1 := by omega
          -- Since a_x = 1, A_x = {b}, and b ∈ cl_M {x, y} ⇒ U_T = {x, y, b} is LIVE and fires at unitMono y ⇒ y ∈ forb1!
          have hAx_eq : compA M B x = sing b := by
            have hbAx : compA M B x b = true := by unfold compA sdiff; simp [hbB, hPx]
            exact (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hbAx) (by rw [card_sing, hax_eq1])).symm
          have hUT_eq : privUnion M B (union (sing x) (sing y)) = ins b (union (sing x) (sing y)) := by
            rw [hUT, hAx_eq, card_eq_zero_iff.mp hay0]
            apply subset_ext; intro z; unfold union ins sing emptySet
            by_cases h1 : z = b <;> by_cases h2 : z = x <;> by_cases h3 : z = y <;> simp [h1, h2, h3]
          have hbnT : union (sing x) (sing y) b = false := by
            cases h : union (sing x) (sing y) b; rfl; exfalso
            have := hSB b (hTS b h); unfold compl at this; rw [hbB] at this; exact Bool.noConfusion this
          have hTlive : isDeadB M B (union (sing x) (sing y)) = false := by
            unfold isDeadB; rw [hUT_eq]
            have hcl' := of_decide_eq_true hcl; have hc := card_ins_of_false hbnT
            cases hi : M.isIndep (ins b (union (sing x) (sing y))); rfl
            exfalso; have := (isIndep_iff M _).mp hi; rw [hcl', hxy_rk, hc, hcT] at this; omega
          have hfire1 : firesB M B (union (sing x) (sing y)) (addMono (baseline M B S) (unitMono y)) = true := by
            apply (firesB_iff M B (union (sing x) (sing y)) _).mpr; intro z hz
            unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
            · rw [of_decide_eq_true h1, hbx, hay0]; unfold addMono unitMono; rw [hbaseS x hSx]; simp
            · rw [of_decide_eq_true h2, hbw, hax_eq1]; unfold addMono unitMono; rw [hbaseS y hSy]; simp
          exact hnfy ⟨union (sing x) (sing y), hTS, hTne, hTneS, hfire1, Or.inl hTlive⟩
        · have hPeq := fundSupp_eq_of_cl_pair_both M hB hbB hcl hbn_x hbn_y hPx hbPy
          have hsumx := (hall x hSx).1; rw [hPeq, hPy_eq, hB.2, hr] at hsumx; omega
      -- Helper: given b ∉ cl_M {x, y}, M.rk (ins b {x, y}) = 3!
      have hrk3_of_ncl : ∀ b : Fin n, cl M (union (sing x) (sing y)) b = false →
          M.rk (ins b (union (sing x) (sing y))) = 3 := by
        intro b hnc
        have hle := rk_ins_le M b (union (sing x) (sing y))
        have hge := M.rk_mono _ (ins b (union (sing x) (sing y))) (sub_ins b _)
        have hne_rk : M.rk (ins b (union (sing x) (sing y))) ≠ M.rk (union (sing x) (sing y)) := fun heq => by
          have : cl M (union (sing x) (sing y)) b = true := decide_eq_true heq; rw [hnc] at this; exact Bool.noConfusion this
        omega
      -- Split on a_x ∈ {0, 1, 2}!
      have hax_cases : card (compA M B x) = 0 ∨ card (compA M B x) = 1 ∨ card (compA M B x) = 2 := by omega
      rcases hax_cases with hax0 | hax1 | hax2
      · -- Subcase 3c: a_x = 0, a_y = 0 ⇒ zero-gap dead pair T, d_T = 3, h_1(K_T) = 2 (since y ∉ forb1), h_2(K_T) ≤ 2 ⇒ f_2(K_T) ≤ 9 ⇒ ∃ {p, q} ⊆ B dependent in K_T!
        have hZ : IsZeroGapFace M B S (union (sing x) (sing y)) := ⟨hTS, hTne, hTneS, fun z hz => by
          unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
          · rw [of_decide_eq_true h1, hbx, hbaseS x hSx, hay0]
          · rw [of_decide_eq_true h2, hbw, hbaseS y hSy, hax0]⟩
        have hTdead := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
        have hUT_eq : privUnion M B (union (sing x) (sing y)) = union (sing x) (sing y) := by
          rw [hUT, card_eq_zero_iff.mp hax0, card_eq_zero_iff.mp hay0]
          apply subset_ext; intro z; unfold union emptySet; simp
        have hdT3 : stratumDeg M B (union (sing x) (sing y)) = 3 := by rw [hdT hTdead, hax0, hay0]
        have ⟨_, hmem⟩ := pairFibre_valid_and_mem M hr hB (sub_trans hTS hSB) hcT hTdead (by omega) (pairFibre M B) rfl
        have hK := stratumK M B (union (sing x) (sing y))
        -- Since y ∉ forb1, m2 0 1 ∈ pairFibre M B T ⇒ K_T.hCoeff 1 = 2 ⇒ loopSetS T = ∅ (every b ∈ B has b ∉ cl_M {x, y})!
        have hmem01 : embed2 x y (m2 0 1) ∈ pairFibre M B (union (sing x) (sing y)) := by
          exact Classical.byContradiction fun hnm01 => by
            apply hnfy; refine ⟨union (sing x) (sing y), hTS, hTne, hTneS, ?_, Or.inr ?_⟩
            · apply (firesB_iff M B (union (sing x) (sing y)) _).mpr; intro z hz
              unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
              · rw [of_decide_eq_true h1, hbx, hay0]; unfold addMono unitMono; rw [hbaseS x hSx]; simp
              · rw [of_decide_eq_true h2, hbw, hax0]; unfold addMono unitMono; rw [hbaseS y hSy]; simp
            · rw [tripleD2_pair_remainder_eq M hr hB hSB hS3 hdeadS hd2 hSx hSy hne, hax0, hay0]
              unfold unitMono; simp only [hne, ↓reduceIte, Nat.sub_zero]; exact hnm01
        have hh1_2 : (stratumK M B (union (sing x) (sing y))).hCoeff 1 = 2 := (hmem x y hsortT).2.1.mp hmem01
        have hLT0 : card (loopSetS M B (union (sing x) (sing y))) = 0 := by
          have := stratumK_hCoeff_one_eq M hB (sub_trans hTS hSB) hTdead (by omega); rw [hcT] at this; omega
        have hLT_emp := card_eq_zero_iff.mp hLT0
        have hncl0 : ∀ b : Fin n, B b = true → cl M (union (sing x) (sing y)) b = false := by
          intro b hbB; cases hcl : cl M (union (sing x) (sing y)) b; rfl; exfalso
          have hbnT : union (sing x) (sing y) b = false := by
            cases h : union (sing x) (sing y) b; rfl; exfalso; have := hSB b (hTS b h); unfold compl at this; rw [hbB] at this; exact Bool.noConfusion this
          have hbLT : loopSetS M B (union (sing x) (sing y)) b = true := by
            unfold loopSetS sdiff; rw [hPT, hUT_eq]; simp [hbB, hbnT, hcl]
          rw [hLT_emp] at hbLT; exact Bool.noConfusion hbLT
        -- Since sqMono y ∈ forb2, m2 0 2 ∉ pairFibre M B T ⇒ K_T.hCoeff 2 ≠ 3!
        have hh2_ne3 : (stratumK M B (union (sing x) (sing y))).hCoeff 2 ≠ 3 := by
          rcases hbad with hlive | hnm
          · rw [hTdead] at hlive; exact Bool.noConfusion hlive
          · rw [tripleD2_pair_remainder_eq M hr hB hSB hS3 hdeadS hd2 hSx hSy hne, hax0, hay0] at hnm
            unfold sqMono at hnm; simp only [hne, ↓reduceIte, Nat.sub_zero] at hnm
            intro heq; exact hnm ((hmem x y hsortT).2.2.2.2.mpr heq)
        -- Every 2-subset {p, q} ⊆ B cannot all be independent in K_T, else f_2(K_T) = 10 ⇒ h_2(K_T) = 3!
        have hex_dep : ∃ p q : Fin n, B p = true ∧ B q = true ∧ p ≠ q ∧
            (stratumK M B (union (sing x) (sing y))).isIndep (union (sing p) (sing q)) = false := by
          exact Classical.byContradiction fun hall_ind => by
            let KT := stratumK M B (union (sing x) (sing y))
            -- Compute KT.hCoeff 2 from hTransform (rank 3: h_2 = f_2 - 2*f_1 + 3*f_0)!
            have hKrk3 : KT.rank = 3 := hdT3
            have hnlB : nonloops KT = B := by
              apply subset_ext; intro z
              cases hzB : B z
              · have hE := (pair_stratumK_corank2 M hr hB (sub_trans hTS hSB) hcT hTdead).2.2.2.2 z (by unfold sdiff; rw [hPT]; simp [hzB])
                cases h : nonloops KT z; rfl; exact absurd hE ((mem_nonloops_iff KT z).mp h)
              · apply (mem_nonloops_iff KT z).mpr; unfold IsLoop KT stratumK
                change (restrictSub M (stratumA M B (union (sing x) (sing y)))).rk (union (sing z) (privUnion M B (union (sing x) (sing y)))) -
                       (restrictSub M (stratumA M B (union (sing x) (sing y)))).rk (privUnion M B (union (sing x) (sing y))) ≠ 0
                rw [restrictSub_rk, restrictSub_rk, hUT_eq]
                have hAsub : sub (union (sing x) (sing y)) (stratumA M B (union (sing x) (sing y))) := fun u hu => by
                  unfold stratumA; change (union (sing x) (sing y) u || stratumP M B (union (sing x) (sing y)) u) = true
                  rw [hu]; rfl
                have hzA : stratumA M B (union (sing x) (sing y)) z = true := by
                  unfold stratumA; rw [hPT]; unfold union; simp [hzB]
                have hi1 : inter (union (sing x) (sing y)) (stratumA M B (union (sing x) (sing y))) = union (sing x) (sing y) := by
                  apply subset_ext; intro u; unfold inter; cases h : union (sing x) (sing y) u; rfl; simp [hAsub u h]
                have hi2 : inter (union (sing z) (union (sing x) (sing y))) (stratumA M B (union (sing x) (sing y))) = ins z (union (sing x) (sing y)) := by
                  apply subset_ext; intro u
                  change ((decide (u = z) || union (sing x) (sing y) u) && stratumA M B (union (sing x) (sing y)) u) =
                         (decide (u = z) || union (sing x) (sing y) u)
                  by_cases huz : u = z
                  · subst huz; simp [hzA]
                  · simp only [decide_eq_false huz, Bool.false_or]
                    cases h : union (sing x) (sing y) u; rfl; exact hAsub u h
                rw [hi1, hi2, hrk3_of_ncl z (hncl0 z hzB), hxy_rk]; omega
            -- Show EVERY 2-subset A ⊆ B is independent in KT, so f_2(KT) = #2-subsets of B = 10!
            have hf2_eq : KT.fCoeff 2 = ((allSubsets n).filter (fun A => subLeB A B && decide (card A = 2))).length := by
              unfold FinMatroid.fCoeff; rw [countP_eq_length_filter]
              congr 1; apply List.filter_congr; intro A _
              cases hc2 : decide (card A = 2)
              · simp
              · simp only [Bool.and_true]
                have hAc2 := of_decide_eq_true hc2
                cases hsB : subLeB A B
                · -- A ⊄ B ⇒ ∃ z ∈ A \ B ⇒ z is a loop of KT ⇒ KT.isIndep A = false!
                  cases hi : KT.isIndep A; rfl; exfalso
                  have hnot : ¬ sub A B := fun hs => by have := (subLeB_iff A B).mpr hs; rw [hsB] at this; exact Bool.noConfusion this
                  have hexz : ∃ z : Fin n, A z = true ∧ B z = false := Classical.byContradiction fun hno =>
                    hnot fun z hz => by cases hBz : B z; exact absurd ⟨z, hz, hBz⟩ hno; rfl
                  obtain ⟨z, hzA, hzB⟩ := hexz
                  have hzloop := (pair_stratumK_corank2 M hr hB (sub_trans hTS hSB) hcT hTdead).2.2.2.2 z (by unfold sdiff; rw [hPT]; simp [hzB])
                  have hzind := indep_subset KT hi (A := sing z) (fun u hu => by unfold sing at hu; rw [of_decide_eq_true hu]; exact hzA)
                  have hr1 := (isIndep_iff KT _).mp hzind; rw [card_sing] at hr1; unfold IsLoop at hzloop; change KT.rk (sing z) = 0 at hzloop; omega
                · have hAB := (subLeB_iff A B).mp hsB
                  obtain ⟨p, hpA, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty, hAc2]; omega)
                  obtain ⟨q, hqA, hqp_f⟩ := exists_mem_sdiff_of_card_lt (A := sing p) (B := A) (by rw [card_sing, hAc2]; omega)
                  have hpq : p ≠ q := fun h => by subst h; unfold sing at hqp_f; simp at hqp_f
                  have hAeq : A = union (sing p) (sing q) := by
                    have hsub2 : sub (union (sing p) (sing q)) A := fun z hz => by
                      unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
                      · rw [of_decide_eq_true h1]; exact hpA
                      · rw [of_decide_eq_true h2]; exact hqA
                    have hc : card (union (sing p) (sing q)) = 2 := by
                      have hi : inter (sing p) (sing q) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = p; subst h; simp [hpq]; simp [h]
                      have := card_union_add_card_inter (sing p) (sing q); rw [hi, card_empty, card_sing, card_sing] at this; omega
                    exact (eq_of_sub_of_card_eq hsub2 (by rw [hc, hAc2])).symm
                  cases hi : KT.isIndep A
                  · exfalso; rw [hAeq] at hi; exact hall_ind ⟨p, q, hAB p hpA, hAB q hqA, hpq, hi⟩
                  · rfl
            -- Count 2-subsets of ANY subset X of size k: equals k * (k - 1) / 2!
            have hpair_cnt : ∀ (k : Nat) (X : Subset n), card X = k →
                ((allSubsets n).filter (fun A => subLeB A X && decide (card A = 2))).length = k * (k - 1) / 2 := by
              intro k; induction k with
              | zero =>
                intro X hk; have hXe := card_eq_zero_iff.mp hk
                have hnil : (allSubsets n).filter (fun A => subLeB A X && decide (card A = 2)) = [] := by
                  rw [List.filter_eq_nil_iff]; intro A _; simp; intro hsub hc2
                  have := card_mono ((subLeB_iff A X).mp hsub); rw [hk] at this; omega
                rw [hnil]; rfl
              | succ m ih =>
                intro X hk
                obtain ⟨e, heX, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := X) (by rw [card_empty, hk]; omega)
                let X' := erase X e
                have hcX' : card X' = m := by unfold X'; have := card_erase_of_true heX; omega
                have hsplit : ((allSubsets n).filter (fun A => subLeB A X && decide (card A = 2))).length =
                    ((allSubsets n).filter (fun A => subLeB A X' && decide (card A = 2))).length +
                    ((allSubsets n).filter (fun A => subLeB A X && decide (card A = 2) && A e)).length := by
                  have aux : ∀ ls : List (Subset n),
                      (ls.filter (fun A => subLeB A X && decide (card A = 2))).length =
                      (ls.filter (fun A => subLeB A X' && decide (card A = 2))).length +
                      (ls.filter (fun A => subLeB A X && decide (card A = 2) && A e)).length := by
                    intro ls; induction ls with
                    | nil => rfl
                    | cons A r ihr =>
                      have hsub_iff : (subLeB A X' = true) ↔ (subLeB A X = true ∧ A e = false) := by
                        rw [subLeB_iff, subLeB_iff]; constructor
                        · intro h; refine ⟨sub_trans h (erase_sub X e), ?_⟩
                          cases hae : A e; rfl; exfalso; have := h e hae; unfold X' erase at this; simp at this
                        · rintro ⟨h, hae⟩ z hz; unfold X' erase; have hze : z ≠ e := fun h' => by rw [h', hae] at hz; exact Bool.noConfusion hz
                          simp [h z hz, hze]
                      cases h1 : subLeB A X <;> cases h2 : decide (card A = 2) <;> cases h3 : A e
                      all_goals
                        have hX' : subLeB A X' = (subLeB A X && !A e) := by
                          apply Bool.eq_iff_iff.mpr; rw [hsub_iff, h1, h3]; simp
                        simp [h1, h2, h3, hX', ihr] <;> omega
                  exact aux (allSubsets n)
                have hbij : ((allSubsets n).filter (fun A => subLeB A X && decide (card A = 2) && A e)).length = card X' := by
                  change _ = (List.finRange n).countP X'; rw [countP_eq_length_filter]
                  cases n with
                  | zero => exact absurd heX (by exact Fin.elim0 e)
                  | succ n' =>
                    let pick : Subset (n' + 1) → Fin (n' + 1) := fun A =>
                      match (List.finRange (n' + 1)).find? (fun z => A z && !decide (z = e)) with
                      | some z => z
                      | none => e
                    have hpick_pair : ∀ z : Fin (n' + 1), z ≠ e → pick (union (sing e) (sing z)) = z := by
                      intro z hze; unfold pick
                      cases hf : (List.finRange (n' + 1)).find? (fun u => union (sing e) (sing z) u && !decide (u = e)) with
                      | none =>
                        exfalso; have := List.find?_eq_none.mp hf z (List.mem_finRange z)
                        unfold union sing at this; simp [hze] at this
                      | some u =>
                        have hu := List.find?_some hf; unfold union sing at hu
                        have ⟨hu1, hu2⟩ := (Bool.and_eq_true _ _).mp hu
                        have hue : u ≠ e := fun h => by subst h; simp at hu2
                        simp only [decide_eq_false hue, Bool.false_or] at hu1; exact of_decide_eq_true hu1
                    have hpair_of : ∀ A : Subset (n' + 1), card A = 2 → A e = true →
                        A = union (sing e) (sing (pick A)) ∧ pick A ≠ e ∧ A (pick A) = true := by
                      intro A hc2 hAe
                      obtain ⟨z, hzA, hze_f⟩ := exists_mem_sdiff_of_card_lt (A := sing e) (B := A) (by rw [card_sing, hc2]; omega)
                      have hze : z ≠ e := fun h => by subst h; unfold sing at hze_f; simp at hze_f
                      have hAeq : A = union (sing e) (sing z) := by
                        have hsub2 : sub (union (sing e) (sing z)) A := fun u hu => by
                          unfold union sing at hu; rcases (Bool.or_eq_true _ _).mp hu with h1 | h2
                          · rw [of_decide_eq_true h1]; exact hAe
                          · rw [of_decide_eq_true h2]; exact hzA
                        have hc : card (union (sing e) (sing z)) = 2 := by
                          have hi : inter (sing e) (sing z) = emptySet := by apply subset_ext; intro u; unfold inter sing emptySet; by_cases h : u = e; subst h; simp [hze.symm]; simp [h]
                          have := card_union_add_card_inter (sing e) (sing z); rw [hi, card_empty, card_sing, card_sing] at this; omega
                        exact (eq_of_sub_of_card_eq hsub2 (by rw [hc, hc2])).symm
                      rw [hAeq, hpick_pair z hze]
                      exact ⟨rfl, hze, by unfold union sing; simp⟩
                    apply length_eq_of_nodup_bij (nodup_filter (allSubsets_nodup (n' + 1)) _) (nodup_filter (List.nodup_finRange (n' + 1)) _)
                      pick (fun z => union (sing e) (sing z))
                    · intro A hA
                      have hcond := (List.mem_filter.mp hA).2
                      have ⟨h1, hAe⟩ := (Bool.and_eq_true _ _).mp hcond
                      have ⟨hAX_b, hc2_b⟩ := (Bool.and_eq_true _ _).mp h1
                      have ⟨_, hne_p, hpA⟩ := hpair_of A (of_decide_eq_true hc2_b) hAe
                      exact List.mem_filter.mpr ⟨List.mem_finRange _, by unfold X' erase; simp [(subLeB_iff A X).mp hAX_b (pick A) hpA, hne_p]⟩
                    · intro z hz
                      have hzX' := (List.mem_filter.mp hz).2; unfold X' erase at hzX'
                      have ⟨hzX, hze_b⟩ := (Bool.and_eq_true _ _).mp hzX'
                      have hze : z ≠ e := fun h => by subst h; simp at hze_b
                      have hsubX : sub (union (sing e) (sing z)) X := fun u hu => by
                        unfold union sing at hu; rcases (Bool.or_eq_true _ _).mp hu with h1 | h2
                        · rw [of_decide_eq_true h1]; exact heX
                        · rw [of_decide_eq_true h2]; exact hzX
                      have hc2 : card (union (sing e) (sing z)) = 2 := by
                        have hi : inter (sing e) (sing z) = emptySet := by apply subset_ext; intro u; unfold inter sing emptySet; by_cases h : u = e; subst h; simp [hze.symm]; simp [h]
                        have := card_union_add_card_inter (sing e) (sing z); rw [hi, card_empty, card_sing, card_sing] at this; omega
                      exact List.mem_filter.mpr ⟨mem_allSubsets _, by
              have hsub_b := (subLeB_iff (union (sing e) (sing z)) X).mpr hsubX
              simp only [hsub_b, hc2, decide_true, Bool.true_and]
              unfold union sing; simp⟩
                    · intro A hA
                      have ⟨h1, hAe⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hA).2
                      exact (hpair_of A (of_decide_eq_true ((Bool.and_eq_true _ _).mp h1).2) hAe).1.symm
                    · intro z hz
                      have hze_b := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hz).2).2
                      exact hpick_pair z (fun h => by subst h; simp at hze_b)
                rw [hsplit, ih X' hcX', hbij, hcX']
                -- m * (m - 1) / 2 + m = (m + 1) * m / 2!
                cases m with
                | zero => rfl
                | succ m' =>
                  have hmul : (m' + 1 + 1) * (m' + 1) = (m' + 1) * m' + 2 * (m' + 1) := by
                    have h1 : (m' + 1 + 1) * (m' + 1) = (m' + 1) * (m' + 1) + (m' + 1) := by rw [Nat.add_mul, Nat.one_mul]
                    have h2 : (m' + 1) * (m' + 1) = (m' + 1) * m' + (m' + 1) := by rw [Nat.mul_add, Nat.mul_one]
                    omega
                  rw [show m' + 1 + 1 - 1 = m' + 1 by omega, show m' + 1 - 1 = m' by omega, hmul, Nat.add_mul_div_left _ _ (by omega)]
            have hf2_10 : KT.fCoeff 2 = 10 := by rw [hf2_eq, hpair_cnt 5 B (by rw [hB.2, hr])]
            have hf1_5 : KT.fCoeff 1 = 5 := by rw [fCoeff_one_eq_card_nonloops, hnlB, hB.2, hr]
            have hf0_1 : KT.fCoeff 0 = 1 := fCoeff_zero_eq_one KT
            have hh2_3 : KT.hCoeff 2 = 3 := by
              rw [hCoeff_eq_hTransform, hKrk3]; unfold hTransform
              have hr3 : List.range 3 = [0, 1, 2] := rfl
              rw [hr3]; simp only [List.map_cons, List.map_nil, sumInt_cons, sumInt_nil]
              rw [hf0_1, hf1_5, hf2_10]
              change negOnePow 2 * (binom 3 2 : Int) * 1 + (negOnePow 1 * (binom 2 1 : Int) * 5 + (negOnePow 0 * (binom 1 0 : Int) * 10 + 0)) = 3
              decide
            exact hh2_ne3 hh2_3
        obtain ⟨p, q, hpB, hqB, hpq, hdepKT⟩ := hex_dep
        have hrk_p := hrk3_of_ncl p (hncl0 p hpB)
        have hrk_q := hrk3_of_ncl q (hncl0 q hqB)
        -- Convert KT.isIndep {p, q} = false to M.rk ({x, y} ∪ {p, q}) = 3!
        have hAsub : sub (union (sing x) (sing y)) (stratumA M B (union (sing x) (sing y))) := fun u hu => by
          unfold stratumA; change (union (sing x) (sing y) u || stratumP M B (union (sing x) (sing y)) u) = true
          rw [hu]; rfl
        have hpA : stratumA M B (union (sing x) (sing y)) p = true := by
          unfold stratumA; rw [hPT]; unfold union; simp [hpB]
        have hqA : stratumA M B (union (sing x) (sing y)) q = true := by
          unfold stratumA; rw [hPT]; unfold union; simp [hqB]
        have hKT_rk : (stratumK M B (union (sing x) (sing y))).rk (union (sing p) (sing q)) =
            M.rk (union (union (sing x) (sing y)) (union (sing p) (sing q))) - 2 := by
          unfold stratumK
          change (restrictSub M (stratumA M B (union (sing x) (sing y)))).rk (union (union (sing p) (sing q)) (privUnion M B (union (sing x) (sing y)))) -
                 (restrictSub M (stratumA M B (union (sing x) (sing y)))).rk (privUnion M B (union (sing x) (sing y))) = _
          rw [restrictSub_rk, restrictSub_rk, hUT_eq]
          have hi1 : inter (union (sing x) (sing y)) (stratumA M B (union (sing x) (sing y))) = union (sing x) (sing y) := by
            apply subset_ext; intro u; unfold inter; cases h : union (sing x) (sing y) u; rfl; simp [hAsub u h]
          have hi2 : inter (union (union (sing p) (sing q)) (union (sing x) (sing y))) (stratumA M B (union (sing x) (sing y))) =
              union (union (sing x) (sing y)) (union (sing p) (sing q)) := by
            apply subset_ext; intro u
            change (((decide (u = p) || decide (u = q)) || union (sing x) (sing y) u) && stratumA M B (union (sing x) (sing y)) u) =
                   (union (sing x) (sing y) u || (decide (u = p) || decide (u = q)))
            by_cases hup : u = p
            · subst hup; simp [hpA]
            · by_cases huq : u = q
              · subst huq; simp [hqA]
              · simp only [decide_eq_false hup, decide_eq_false huq, Bool.false_or, Bool.or_false]
                cases h : union (sing x) (sing y) u; rfl; exact hAsub u h
          rw [hi1, hi2, hxy_rk]
        have hcpq : card (union (sing p) (sing q)) = 2 := by
          have hi : inter (sing p) (sing q) = emptySet := by apply subset_ext; intro u; unfold inter sing emptySet; by_cases h : u = p; subst h; simp [hpq]; simp [h]
          have := card_union_add_card_inter (sing p) (sing q); rw [hi, card_empty, card_sing, card_sing] at this; omega
        have hKT_lt2 : (stratumK M B (union (sing x) (sing y))).rk (union (sing p) (sing q)) < 2 := by
          have hle := (stratumK M B (union (sing x) (sing y))).rk_le_card (union (sing p) (sing q))
          have hne2 : (stratumK M B (union (sing x) (sing y))).rk (union (sing p) (sing q)) ≠ 2 := fun heq => by
            have := (isIndep_iff _ _).mpr (by rw [heq, hcpq]); rw [hdepKT] at this; exact Bool.noConfusion this
          omega
        have hge3 : 3 ≤ M.rk (union (union (sing x) (sing y)) (union (sing p) (sing q))) := by
          rw [← hrk_p]; exact M.rk_mono _ _ (fun z hz => by
            unfold ins at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
            · unfold union sing; simp [h1]
            · change (union (sing x) (sing y) z || union (sing p) (sing q) z) = true; rw [h2]; rfl)
        exact ⟨p, q, hpB, hqB, hpq, by omega, hrk_p, hrk_q⟩
      · -- Subcase 3b: a_x = 1 (A_x = {p}), a_y = 0 ⇒ T MUST BE DEAD (else y ∈ forb1!), d_T = 2, m2 0 1 ∉ pairFibre ⇒ ∃ q ∈ L_T ⊆ B \ {p} with q ∈ cl_M {x, y, p}!
        obtain ⟨p, hpAx, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := compA M B x) (by rw [card_empty, hax1]; omega)
        have hAx_eq : compA M B x = sing p := (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hpAx) (by rw [card_sing, hax1])).symm
        have hpB : B p = true := ((Bool.and_eq_true _ _).mp hpAx).1
        have hUT_eq : privUnion M B (union (sing x) (sing y)) = ins p (union (sing x) (sing y)) := by
          rw [hUT, hAx_eq, card_eq_zero_iff.mp hay0]
          apply subset_ext; intro z; unfold union ins sing emptySet
          by_cases h1 : z = p <;> by_cases h2 : z = x <;> by_cases h3 : z = y <;> simp [h1, h2, h3]
        have hTdead : isDeadB M B (union (sing x) (sing y)) = true := by
          cases hTd : isDeadB M B (union (sing x) (sing y))
          · exfalso
            apply hnfy; refine ⟨union (sing x) (sing y), hTS, hTne, hTneS, ?_, Or.inl hTd⟩
            apply (firesB_iff M B (union (sing x) (sing y)) _).mpr; intro z hz
            unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
            · rw [of_decide_eq_true h1, hbx, hay0]; unfold addMono unitMono; rw [hbaseS x hSx]; simp
            · rw [of_decide_eq_true h2, hbw, hax1]; unfold addMono unitMono; rw [hbaseS y hSy]; simp
          · rfl
        have hdT2 : stratumDeg M B (union (sing x) (sing y)) = 2 := by rw [hdT hTdead, hax1, hay0]
        have ⟨_, hmem⟩ := pairFibre_valid_and_mem M hr hB (sub_trans hTS hSB) hcT hTdead (by omega) (pairFibre M B) rfl
        have hh1_ne2 : (stratumK M B (union (sing x) (sing y))).hCoeff 1 ≠ 2 := by
          rcases hbad with hlive | hnm
          · rw [hTdead] at hlive; exact Bool.noConfusion hlive
          · rw [tripleD2_pair_remainder_eq M hr hB hSB hS3 hdeadS hd2 hSx hSy hne, hax1, hay0] at hnm
            unfold sqMono at hnm; simp only [hne, ↓reduceIte, Nat.sub_zero] at hnm
            intro heq; exact hnm ((hmem x y hsortT).2.1.mpr heq)
        have hLT_pos : 1 ≤ card (loopSetS M B (union (sing x) (sing y))) := by
          have := stratumK_hCoeff_one_eq M hB (sub_trans hTS hSB) hTdead (by omega); rw [hcT] at this; omega
        obtain ⟨q, hqLT, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := loopSetS M B (union (sing x) (sing y))) (by rw [card_empty]; omega)
        unfold loopSetS sdiff at hqLT; rw [hPT, hUT_eq] at hqLT
        have ⟨h12, hq_cl⟩ := (Bool.and_eq_true _ _).mp hqLT
        have ⟨hqB, hq_notU⟩ := (Bool.and_eq_true _ _).mp h12
        have hpq : p ≠ q := fun heq => by subst heq; unfold ins at hq_notU; simp at hq_notU
        have hrk_p := hrk3_of_ncl p (hncl_xy p hpB (by omega))
        have hrk_q := hrk3_of_ncl q (hncl_xy q hqB (by omega))
        have hcl' := of_decide_eq_true hq_cl
        have hUeq : ins q (ins p (union (sing x) (sing y))) = union (union (sing x) (sing y)) (union (sing p) (sing q)) := by
          apply subset_ext; intro z; unfold ins union sing
          by_cases h1 : z = q <;> by_cases h2 : z = p <;> by_cases h3 : z = x <;> by_cases h4 : z = y <;> simp [h1, h2, h3, h4]
        rw [hUeq, hrk_p] at hcl'
        exact ⟨p, q, hpB, hqB, hpq, hcl', hrk_p, hrk_q⟩
      · -- Subcase 3a: a_x = 2 (A_x = {p, q}), a_y = 0 ⇒ gap (0, 2), remainder zeroMono ⇒ T MUST BE LIVE ⇒ M.rk ({x, y} ∪ {p, q}) = 3!
        obtain ⟨p, hpAx, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := compA M B x) (by rw [card_empty, hax2]; omega)
        obtain ⟨q, hqAx, hqp_f⟩ := exists_mem_sdiff_of_card_lt (A := sing p) (B := compA M B x) (by rw [card_sing, hax2]; omega)
        have hpq : p ≠ q := fun h => by subst h; unfold sing at hqp_f; simp at hqp_f
        have hpB : B p = true := ((Bool.and_eq_true _ _).mp hpAx).1
        have hqB : B q = true := ((Bool.and_eq_true _ _).mp hqAx).1
        have hAx_eq : compA M B x = union (sing p) (sing q) := by
          have hsub2 : sub (union (sing p) (sing q)) (compA M B x) := fun z hz => by
            unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
            · rw [of_decide_eq_true h1]; exact hpAx
            · rw [of_decide_eq_true h2]; exact hqAx
          have hc2 : card (union (sing p) (sing q)) = 2 := by
            have hi : inter (sing p) (sing q) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = p; subst h; simp [hpq]; simp [h]
            have := card_union_add_card_inter (sing p) (sing q); rw [hi, card_empty, card_sing, card_sing] at this; omega
          exact (eq_of_sub_of_card_eq hsub2 (by rw [hc2, hax2])).symm
        have hTlive : isDeadB M B (union (sing x) (sing y)) = false := by
          cases hTd : isDeadB M B (union (sing x) (sing y)); rfl; exfalso
          rcases hbad with hlive | hnm
          · rw [hTd] at hlive; exact Bool.noConfusion hlive
          · rw [tripleD2_pair_remainder_eq M hr hB hSB hS3 hdeadS hd2 hSx hSy hne, hax2, hay0] at hnm
            unfold sqMono at hnm; simp only [hne, ↓reduceIte, Nat.sub_self] at hnm
            have hz : embed2 x y (m2 0 0) = zeroMono := by funext z; unfold embed2 m2 zeroMono; simp
            rw [hz] at hnm; exact hnm (pairFibre_mem_zero M hr hB (sub_trans hTS hSB) hcT hTd)
        have hUT_eq : privUnion M B (union (sing x) (sing y)) = union (union (sing x) (sing y)) (union (sing p) (sing q)) := by
          rw [hUT, hAx_eq, card_eq_zero_iff.mp hay0]
          apply subset_ext; intro z; unfold union emptySet; simp
        have hrk_p := hrk3_of_ncl p (hncl_xy p hpB (by omega))
        have hrk_q := hrk3_of_ncl q (hncl_xy q hqB (by omega))
        have hc4 : card (union (union (sing x) (sing y)) (union (sing p) (sing q))) = 4 := by
          rw [← hUT_eq, hcUT, hax2, hay0]
        have hdep : M.isIndep (union (union (sing x) (sing y)) (union (sing p) (sing q))) = false := by
          rw [← hUT_eq]; exact hTlive
        have hlt4 : M.rk (union (union (sing x) (sing y)) (union (sing p) (sing q))) < 4 := by
          have hle := M.rk_le_card (union (union (sing x) (sing y)) (union (sing p) (sing q)))
          have hne4 : M.rk (union (union (sing x) (sing y)) (union (sing p) (sing q))) ≠ 4 := fun heq => by
            have := (isIndep_iff M _).mpr (by rw [heq, hc4]); rw [hdep] at this; exact Bool.noConfusion this
          omega
        have hge3 : 3 ≤ M.rk (union (union (sing x) (sing y)) (union (sing p) (sing q))) := by
          rw [← hrk_p]; exact M.rk_mono _ _ (fun z hz => by
            unfold ins at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
            · unfold union sing; simp [h1]
            · change (union (sing x) (sing y) z || union (sing p) (sing q) z) = true; rw [h2]; rfl)
        exact ⟨p, q, hpB, hqB, hpq, by omega, hrk_p, hrk_q⟩
    · -- w ≠ y: sqMono y w = 0 ⇒ a_x = 0 ⇒ a_w = 0 ⇒ zero-gap dead pair T, d_T = 3, m2 2 0 and zeroMono ALWAYS in pairFibre!
      exfalso
      simp only [hwy, ↓reduceIte, Nat.add_zero] at hfw
      have hax0 : card (compA M B x) = 0 := by omega
      have haw0 : card (compA M B w) = 0 := by
        have hle_xw := card_fundSupp_le_of_ltE M B hlt
        have hsx := (hall x hSx).1; have hsw := (hall w hSw).1; omega
      have hZ : IsZeroGapFace M B S (union (sing x) (sing w)) := ⟨hTS, hTne, hTneS, fun z hz => by
        unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
        · rw [of_decide_eq_true h1, hbx, hbaseS x hSx, haw0]
        · rw [of_decide_eq_true h2, hbw, hbaseS w hSw, hax0]⟩
      have hTdead := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
      rcases hbad with hlive | hnm
      · rw [hTdead] at hlive; exact Bool.noConfusion hlive
      · rw [tripleD2_pair_remainder_eq M hr hB hSB hS3 hdeadS hd2 hSx hSw hne, hax0, haw0] at hnm
        unfold sqMono at hnm; simp only [hwy, ↓reduceIte, Nat.sub_zero] at hnm
        by_cases hxy : x = y
        · subst hxy; simp only [↓reduceIte] at hnm
          exact hnm (pairFibre_mem_20_of_d3 M hr hB (sub_trans hTS hSB) hcT hTdead (by rw [hdT hTdead, hax0, haw0]) hsortT)
        · simp only [hxy, ↓reduceIte] at hnm
          have hz : embed2 x w (m2 0 0) = zeroMono := by funext z; unfold embed2 m2 zeroMono; simp
          rw [hz] at hnm; exact hnm (pairFibre_mem_zero M hr hB (sub_trans hTS hSB) hcT hTdead)

/-- **Universal Fact 6 (mixed degree-2 monomial `e_u + e_v` with `u < v`, `u, v ∉ forb1`)**:
    If `mixMono u v ∈ forb2`, then `a_u = 1`, `a_v = 1`, `A_u = {p}`, `A_v = {q}` (`p ≠ q ∈ B`),
    AND `M.rk ({u, v} ∪ {p, q}) = 3`, with `M.rk (ins p {u, v}) = M.rk (ins q {u, v}) = 3`! -/
theorem tripleD2_fact6 {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hS3 : card S = 3)
    (hdeadS : isDeadB M B S = true) (hd2 : stratumDeg M B S = 2)
    {u v : Fin n} (hSu : S u = true) (hSv : S v = true) (hlt : ltE M B u v = true) (huv : u ≠ v)
    (hnfu : ¬ isForbM M B S (unitMono u)) (hnfv : ¬ isForbM M B S (unitMono v))
    (hforb : isForbM M B S (mixMono u v)) :
    card (compA M B u) = 1 ∧ card (compA M B v) = 1 ∧
    ∃ p q : Fin n, compA M B u = sing p ∧ compA M B v = sing q ∧
      B p = true ∧ B q = true ∧ p ≠ q ∧
      M.rk (union (union (sing u) (sing v)) (union (sing p) (sing q))) = 3 ∧
      M.rk (ins p (union (sing u) (sing v))) = 3 ∧ M.rk (ins q (union (sing u) (sing v))) = 3 := by
  have ⟨_, hU_eq, _, hbaseS⟩ := tripleD2_geometry M hr hB hSB hS3 hdeadS hd2
  obtain ⟨T, hTS, hTne, hTneS, hfire, hbad⟩ := hforb
  have hfire' := (firesB_iff M B T _).mp hfire
  -- Helper: if T does not contain both u and v, then restricting mixMono u v to T equals 0, e_u, or e_v, contradicting hnfu / hnfv / hdeadS!
  have hT_has_both : T u = true ∧ T v = true := by
    have hcontra_miss : ∀ a c : Fin n, S a = true → S c = true → a ≠ c → mixMono u v = mixMono a c →
        T c = false → ¬ isForbM M B S (unitMono a) → False := by
      intro a c hSa hSc hac hmeq hTc hnfa
      have hT_eq_ua : ∀ z : Fin n, T z = true → addMono (baseline M B S) (mixMono u v) z = addMono (baseline M B S) (unitMono a) z := by
        intro z hTz; rw [hmeq]; unfold mixMono; unfold addMono unitMono
        have hzc : z ≠ c := fun h => by rw [h, hTc] at hTz; exact Bool.noConfusion hTz
        simp [hzc]
      have hfire_a : firesB M B T (addMono (baseline M B S) (unitMono a)) = true := by
        apply (firesB_iff M B T _).mpr; intro z hTz; rw [← hT_eq_ua z hTz]; exact hfire' z hTz
      have hsub_eq : subMono (restrictMono T (addMono (baseline M B S) (mixMono u v))) (baseline M B T) =
          subMono (restrictMono T (addMono (baseline M B S) (unitMono a))) (baseline M B T) := by
        funext z; unfold subMono restrictMono
        cases hTz : T z; simp; simp [hT_eq_ua z hTz]
      rw [hsub_eq] at hbad
      exact hnfa ⟨T, hTS, hTne, hTneS, hfire_a, hbad⟩
    have hcomm : mixMono u v = mixMono v u := by funext z; unfold mixMono addMono; omega
    constructor
    · cases hTu : T u; exfalso; exact hcontra_miss v u hSv hSu huv.symm hcomm hTu hnfv; rfl
    · cases hTv : T v; exfalso; exact hcontra_miss u v hSu hSv huv rfl hTv hnfu; rfl
  -- Since |T| ≤ 2 and u, v ∈ T (u ≠ v), T = union (sing u) (sing v)!
  have hcT2 : card T = 2 := by
    have hTlt : card T < 3 := by rw [← hS3]; exact card_lt_of_sub_ne hTS hTneS
    have hsub2 : sub (union (sing u) (sing v)) T := fun z hz => by
      unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
      · rw [of_decide_eq_true h1]; exact hT_has_both.1
      · rw [of_decide_eq_true h2]; exact hT_has_both.2
    have hc2 : card (union (sing u) (sing v)) = 2 := by
      have hi : inter (sing u) (sing v) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = u; subst h; simp [huv]; simp [h]
      have := card_union_add_card_inter (sing u) (sing v); rw [hi, card_empty, card_sing, card_sing] at this; omega
    have := card_mono hsub2; omega
  have hTeq : T = union (sing u) (sing v) := by
    have hsub2 : sub (union (sing u) (sing v)) T := fun z hz => by
      unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
      · rw [of_decide_eq_true h1]; exact hT_has_both.1
      · rw [of_decide_eq_true h2]; exact hT_has_both.2
    have hc2 : card (union (sing u) (sing v)) = 2 := by
      have hi : inter (sing u) (sing v) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = u; subst h; simp [huv]; simp [h]
      have := card_union_add_card_inter (sing u) (sing v); rw [hi, card_empty, card_sing, card_sing] at this; omega
    exact (eq_of_sub_of_card_eq hsub2 (by rw [hc2, hcT2])).symm
  subst hTeq
  obtain ⟨x', y', hsortT, hlt', _, hTeq'⟩ := sortedElems_pair M B (union (sing u) (sing v)) hcT2
  have hsort_uv : sortedElems M B (union (sing u) (sing v)) = [u, v] := by
    have hu_in : u ∈ [x', y'] := by rw [← hsortT, mem_sortedElems_iff]; unfold union sing; simp
    have hv_in : v ∈ [x', y'] := by rw [← hsortT, mem_sortedElems_iff]; unfold union sing; simp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_in hv_in
    rcases hu_in with rfl | rfl <;> rcases hv_in with rfl | rfl
    · exact absurd rfl huv
    · exact hsortT
    · rw [ltE_asym M B hlt] at hlt'; exact Bool.noConfusion hlt'
    · exact absurd rfl huv
  have ⟨_, _, _, hbu, hbv, hUT, hcUT, hdT⟩ := tripleD2_pair_geometry M hr hB hSB hS3 hdeadS hd2 hSu hSv huv
  have hfu := hfire' u (by unfold union sing; simp); rw [hbu] at hfu
  have hfv := hfire' v (by unfold union sing; simp); rw [hbv] at hfv
  unfold mixMono at hfu hfv; unfold addMono unitMono at hfu hfv; rw [hbaseS u hSu] at hfu; rw [hbaseS v hSv] at hfv
  simp only [↓reduceIte, huv, huv.symm, Nat.add_zero, Nat.zero_add] at hfu hfv
  -- a_v ≤ a_u ≤ 1!
  have hav_le_au : card (compA M B v) ≤ card (compA M B u) := by
    have hPsub : ∀ w : Fin n, sub (fundSupp M B w) B := fun w z hz => ((Bool.and_eq_true _ _).mp hz).1
    have hsum : ∀ w : Fin n, card (fundSupp M B w) + card (compA M B w) = 5 := fun w => by
      have hu : union (fundSupp M B w) (compA M B w) = B := by apply subset_ext; intro z; unfold union compA sdiff; cases h : fundSupp M B w z; cases B z <;> rfl; simp [hPsub w z h]
      have hi : inter (fundSupp M B w) (compA M B w) = emptySet := by apply subset_ext; intro z; unfold inter compA sdiff emptySet; cases fundSupp M B w z <;> cases B z <;> rfl
      have := card_union_add_card_inter (fundSupp M B w) (compA M B w); rw [hu, hi, card_empty, hB.2, hr] at this; omega
    have hle := card_fundSupp_le_of_ltE M B hlt
    have := hsum u; have := hsum v; omega
  have hau_le1 : card (compA M B u) ≤ 1 := by omega
  have hav_le1 : card (compA M B v) ≤ 1 := by omega
  -- Rule out a_v = 0!
  have hav1 : card (compA M B v) = 1 := by
    by_cases hv0 : card (compA M B v) = 0
    · exfalso
      by_cases hu0 : card (compA M B u) = 0
      · -- (0, 0): zero-gap dead pair T, d_T = 3; m2 1 1 ∉ pairFibre ⇒ K_T.hCoeff 1 ≠ 2 ⇒ m2 0 1 ∉ pairFibre ⇒ v ∈ forb1!
        have hZ : IsZeroGapFace M B S (union (sing u) (sing v)) := ⟨hTS, hTne, hTneS, fun z hz => by
          unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
          · rw [of_decide_eq_true h1, hbu, hbaseS u hSu, hv0]
          · rw [of_decide_eq_true h2, hbv, hbaseS v hSv, hu0]⟩
        have hTdead := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
        have ⟨_, hmem⟩ := pairFibre_valid_and_mem M hr hB (sub_trans hTS hSB) hcT2 hTdead (by rw [hdT hTdead, hu0, hv0]; omega) (pairFibre M B) rfl
        rcases hbad with hlive | hnm
        · rw [hTdead] at hlive; exact Bool.noConfusion hlive
        · rw [tripleD2_pair_remainder_eq M hr hB hSB hS3 hdeadS hd2 hSu hSv huv, hu0, hv0] at hnm
          unfold mixMono addMono unitMono at hnm; simp only [↓reduceIte, huv, huv.symm, Nat.add_zero, Nat.zero_add, Nat.sub_zero] at hnm
          have hne2 : (stratumK M B (union (sing u) (sing v))).hCoeff 1 ≠ 2 := fun h2 =>
            hnm ((hmem u v hsort_uv).2.2.1.mpr ⟨by rw [hdT hTdead, hu0, hv0]; omega, h2⟩)
          have hnm01 : embed2 u v (m2 0 1) ∉ pairFibre M B (union (sing u) (sing v)) := fun hm =>
            hne2 ((hmem u v hsort_uv).2.1.mp hm)
          apply hnfv; refine ⟨union (sing u) (sing v), hTS, hTne, hTneS, ?_, Or.inr ?_⟩
          · apply (firesB_iff M B (union (sing u) (sing v)) _).mpr; intro z hz
            unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
            · rw [of_decide_eq_true h1, hbu, hv0]; unfold addMono unitMono; rw [hbaseS u hSu]; simp
            · rw [of_decide_eq_true h2, hbv, hu0]; unfold addMono unitMono; rw [hbaseS v hSv]; simp
          · rw [tripleD2_pair_remainder_eq M hr hB hSB hS3 hdeadS hd2 hSu hSv huv, hu0, hv0]
            unfold unitMono; simp only [huv, ↓reduceIte, Nat.sub_zero]; exact hnm01
      · -- (1, 0): if T live ⇒ fires live at unitMono v ⇒ v ∈ forb1; if T dead ⇒ d_T = 2 and m2 1 0 ∈ pairFibre!
        have hu1 : card (compA M B u) = 1 := by omega
        cases hTd : isDeadB M B (union (sing u) (sing v))
        · apply hnfv; refine ⟨union (sing u) (sing v), hTS, hTne, hTneS, ?_, Or.inl hTd⟩
          apply (firesB_iff M B (union (sing u) (sing v)) _).mpr; intro z hz
          unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
          · rw [of_decide_eq_true h1, hbu, hv0]; unfold addMono unitMono; rw [hbaseS u hSu]; simp
          · rw [of_decide_eq_true h2, hbv, hu1]; unfold addMono unitMono; rw [hbaseS v hSv]; simp
        · rcases hbad with hlive | hnm
          · rw [hTd] at hlive; exact Bool.noConfusion hlive
          · rw [tripleD2_pair_remainder_eq M hr hB hSB hS3 hdeadS hd2 hSu hSv huv, hu1, hv0] at hnm
            unfold mixMono addMono unitMono at hnm; simp only [↓reduceIte, huv, huv.symm, Nat.add_zero, Nat.zero_add, Nat.sub_self, Nat.sub_zero] at hnm
            have ⟨_, hmem⟩ := pairFibre_valid_and_mem M hr hB (sub_trans hTS hSB) hcT2 hTd (by rw [hdT hTd, hu1, hv0]; omega) (pairFibre M B) rfl
            exact hnm (hmem u v hsort_uv).1
    · omega
  have hau1 : card (compA M B u) = 1 := by omega
  obtain ⟨p, hpAu, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := compA M B u) (by rw [card_empty, hau1]; omega)
  obtain ⟨q, hqAv, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := compA M B v) (by rw [card_empty, hav1]; omega)
  have hAu_eq : compA M B u = sing p := (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hpAu) (by rw [card_sing, hau1])).symm
  have hAv_eq : compA M B v = sing q := (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hqAv) (by rw [card_sing, hav1])).symm
  have hpB : B p = true := ((Bool.and_eq_true _ _).mp hpAu).1
  have hqB : B q = true := ((Bool.and_eq_true _ _).mp hqAv).1
  have hpq : p ≠ q := fun heq => by
    subst heq; have hdisj := compA_disj M hr hB hSB hS3 hdeadS hd2 hSu hSv huv
    have := congrFun hdisj p; unfold inter emptySet at this; rw [hpAu, hqAv] at this; exact Bool.noConfusion this
  -- Since gap is (1, 1) and remainder is zeroMono, T MUST BE LIVE!
  have hTlive : isDeadB M B (union (sing u) (sing v)) = false := by
    cases hTd : isDeadB M B (union (sing u) (sing v)); rfl; exfalso
    rcases hbad with hlive | hnm
    · rw [hTd] at hlive; exact Bool.noConfusion hlive
    · rw [tripleD2_pair_remainder_eq M hr hB hSB hS3 hdeadS hd2 hSu hSv huv, hau1, hav1] at hnm
      unfold mixMono addMono unitMono at hnm; simp only [↓reduceIte, huv, huv.symm, Nat.add_zero, Nat.zero_add, Nat.sub_self] at hnm
      have hz : embed2 u v (m2 0 0) = zeroMono := by funext z; unfold embed2 m2 zeroMono; simp
      rw [hz] at hnm; exact hnm (pairFibre_mem_zero M hr hB (sub_trans hTS hSB) hcT2 hTd)
  have hUT_eq : privUnion M B (union (sing u) (sing v)) = union (union (sing u) (sing v)) (union (sing p) (sing q)) := by
    rw [hUT, hAu_eq, hAv_eq]
  -- Check M.rk (ins p {u, v}) = 3 and M.rk (ins q {u, v}) = 3 (via fundSupp_eq_ins_of_cl_pair: |P_u| = |P_v| = 4 so neither is ins of the other!)
  have hrk3_one : ∀ (a c b : Fin n), S a = true → S c = true → a ≠ c →
      card (compA M B a) = 1 → card (compA M B c) = 1 →
      compA M B a = sing b → B b = true → M.rk (ins b (union (sing a) (sing c))) = 3 := by
    intro a c b hSa hSc hac ha1 hc1 hAeq hbB
    have hPsub : ∀ w : Fin n, sub (fundSupp M B w) B := fun w z hz => ((Bool.and_eq_true _ _).mp hz).1
    have hsum : ∀ w : Fin n, card (fundSupp M B w) + card (compA M B w) = 5 := fun w => by
      have hu : union (fundSupp M B w) (compA M B w) = B := by apply subset_ext; intro z; unfold union compA sdiff; cases h : fundSupp M B w z; cases B z <;> rfl; simp [hPsub w z h]
      have hi : inter (fundSupp M B w) (compA M B w) = emptySet := by apply subset_ext; intro z; unfold inter compA sdiff emptySet; cases fundSupp M B w z <;> cases B z <;> rfl
      have := card_union_add_card_inter (fundSupp M B w) (compA M B w); rw [hu, hi, card_empty, hB.2, hr] at this; omega
    have hPa4 : card (fundSupp M B a) = 4 := by have := hsum a; omega
    have hPc4 : card (fundSupp M B c) = 4 := by have := hsum c; omega
    have hb_notPa : fundSupp M B a b = false := by
      have h1 : compA M B a b = true := by rw [hAeq]; unfold sing; simp
      unfold compA sdiff at h1; cases h : fundSupp M B a b; rfl; simp [h] at h1
    have hb_inPc : fundSupp M B c b = true := by
      cases h : fundSupp M B c b
      · exfalso
        have hdisj := compA_disj M hr hB hSB hS3 hdeadS hd2 hSa hSc hac
        have := congrFun hdisj b; unfold inter emptySet at this
        have ha_b : compA M B a b = true := by rw [hAeq]; unfold sing; simp
        rw [ha_b] at this; unfold compA sdiff at this; simp [hbB, h] at this
      · rfl
    have hncl_c : cl M (sing c) b = false := by
      cases h : cl M (sing c) b; rfl; exfalso
      have hbn : b ≠ c := fun heq => by subst heq; have := compl_to_false (hSB b hSc); rw [hbB] at this; exact Bool.noConfusion this
      have hsubC : sub (ins b (sing c)) (fundCirc M B c) := fun z hz => by
        unfold ins sing at hz; unfold fundCirc ins; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
        · rw [of_decide_eq_true h1]; simp [hb_inPc]
        · simp [h2]
      have hdep : M.isIndep (ins b (sing c)) = false := by
        have hcl' := of_decide_eq_true h; have hle := M.rk_le_card (sing c); rw [card_sing] at hle
        have hc := card_ins_of_false (show sing c b = false by unfold sing; simp [hbn]); rw [card_sing] at hc
        cases hi : M.isIndep (ins b (sing c)); rfl; exfalso; have := (isIndep_iff M _).mp hi; omega
      have hcirc := fundCirc_isCircuit M hB (compl_to_false (hSB c hSc))
      have heqC : ins b (sing c) = fundCirc M B c := Classical.byContradiction fun hneq => by
        obtain ⟨r, hrC, hrA⟩ := exists_mem_sdiff_of_card_lt (card_lt_of_sub_ne hsubC hneq)
        have hsub_er : sub (ins b (sing c)) (erase (fundCirc M B c) r) := fun z hz => by
          unfold erase; have hzr : z ≠ r := fun heq => by rw [heq, hrA] at hz; exact Bool.noConfusion hz
          simp [hsubC z hz, hzr]
        have := indep_subset M (hcirc.1.2 r hrC) hsub_er; rw [hdep] at this; exact Bool.noConfusion this
      have hPc_f : fundSupp M B c c = false := by unfold fundSupp; simp [compl_to_false (hSB c hSc)]
      have hcC : card (fundCirc M B c) = 5 := by unfold fundCirc; rw [card_ins_of_false hPc_f, hPc4]
      have hc2 : card (ins b (sing c)) = 2 := by rw [card_ins_of_false (by unfold sing; simp [hbn]), card_sing]
      rw [heqC] at hc2; omega
    have hncl_ac : cl M (union (sing a) (sing c)) b = false := by
      cases hcl : cl M (union (sing a) (sing c)) b; rfl; exfalso
      have hcl_ca : cl M (union (sing c) (sing a)) b = true := by
        have heq : union (sing c) (sing a) = union (sing a) (sing c) := by apply subset_ext; intro z; unfold union; exact Bool.or_comm _ _
        rw [heq]; exact hcl
      have hPeq := fundSupp_eq_ins_of_cl_pair M hB hbB hcl_ca hncl_c hb_inPc hb_notPa
      have hc5 : card (fundSupp M B c) = 5 := by rw [hPeq, card_ins_of_false hb_notPa, hPa4]
      omega
    have hac_ind : M.isIndep (union (sing a) (sing c)) = true := indep_subset M hdeadS (fun z hz => by
      rw [hU_eq]; unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
      · rw [of_decide_eq_true h1]; exact hSa
      · rw [of_decide_eq_true h2]; exact hSc)
    have hac_c : card (union (sing a) (sing c)) = 2 := by
      have hi : inter (sing a) (sing c) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = a; subst h; simp [hac]; simp [h]
      have := card_union_add_card_inter (sing a) (sing c); rw [hi, card_empty, card_sing, card_sing] at this; omega
    have hac_rk : M.rk (union (sing a) (sing c)) = 2 := by rw [(isIndep_iff M _).mp hac_ind, hac_c]
    have hle := rk_ins_le M b (union (sing a) (sing c))
    have hge := M.rk_mono _ (ins b (union (sing a) (sing c))) (sub_ins b _)
    have hne_rk : M.rk (ins b (union (sing a) (sing c))) ≠ 2 := fun heq => by
      have : cl M (union (sing a) (sing c)) b = true := decide_eq_true (by rw [heq, hac_rk])
      rw [hncl_ac] at this; exact Bool.noConfusion this
    omega
  have hrk_p := hrk3_one u v p hSu hSv huv hau1 hav1 hAu_eq hpB
  have hrk_q : M.rk (ins q (union (sing u) (sing v))) = 3 := by
    have heq : union (sing u) (sing v) = union (sing v) (sing u) := by apply subset_ext; intro z; unfold union; exact Bool.or_comm _ _
    rw [heq]; exact hrk3_one v u q hSv hSu huv.symm hav1 hau1 hAv_eq hqB
  have hc4 : card (union (union (sing u) (sing v)) (union (sing p) (sing q))) = 4 := by
    rw [← hUT_eq, hcUT, hau1, hav1]
  have hlt4 : M.rk (union (union (sing u) (sing v)) (union (sing p) (sing q))) < 4 := by
    have hdep : M.isIndep (union (union (sing u) (sing v)) (union (sing p) (sing q))) = false := by rw [← hUT_eq]; exact hTlive
    have hle := M.rk_le_card (union (union (sing u) (sing v)) (union (sing p) (sing q)))
    have hne4 : M.rk (union (union (sing u) (sing v)) (union (sing p) (sing q))) ≠ 4 := fun heq => by
      have := (isIndep_iff M _).mpr (by rw [heq, hc4]); rw [hdep] at this; exact Bool.noConfusion this
    omega
  have hge3 : 3 ≤ M.rk (union (union (sing u) (sing v)) (union (sing p) (sing q))) := by
    rw [← hrk_p]; exact M.rk_mono _ _ (fun z hz => by
      unfold ins at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
      · unfold union sing; simp [h1]
      · change (union (sing u) (sing v) z || union (sing p) (sing q) z) = true; rw [h2]; rfl)
  exact ⟨hau1, hav1, p, q, hAu_eq, hAv_eq, hpB, hqB, hpq, by omega, hrk_p, hrk_q⟩

/-! ### Loopless 2-Circuits of `K_S`, Loop-Exclusion & Universal 2-Circuit Injection -/

/-- Loopless 2-circuit predicate in a rank-2 matroid `K`: `card P = 2`, `P ⊆ nonloops K`, `K.rk P = 1`. -/
def isLoopless2Circ {n : Nat} (K : FinMatroid n) (P : Subset n) : Bool :=
  decide (card P = 2) && subLeB P (nonloops K) && decide (K.rk P = 1)

/-- Number of loopless 2-circuits of `K`. -/
def numLoopless2Circs {n : Nat} (K : FinMatroid n) : Nat :=
  ((allSubsets n).filter (isLoopless2Circ K)).length

/-- Exact count: for ANY rank-2 matroid `K`, `K.fCoeff 2 + numLoopless2Circs K = m * (m - 1) / 2`
    where `m = card (nonloops K)`! -/
theorem fCoeff2_add_numLoopless2Circs {n : Nat} (K : FinMatroid n) :
    K.fCoeff 2 + numLoopless2Circs K = card (nonloops K) * (card (nonloops K) - 1) / 2 := by
  -- Helper: count 2-subsets of ANY subset X!
  have hpair_cnt : ∀ (k : Nat) (X : Subset n), card X = k →
      ((allSubsets n).filter (fun A => subLeB A X && decide (card A = 2))).length = k * (k - 1) / 2 := by
    intro k; induction k with
    | zero =>
      intro X hk
      have hnil : (allSubsets n).filter (fun A => subLeB A X && decide (card A = 2)) = [] := by
        rw [List.filter_eq_nil_iff]; intro A _; simp; intro hsub hc2
        have := card_mono ((subLeB_iff A X).mp hsub); rw [hk] at this; omega
      rw [hnil]; rfl
    | succ m ih =>
      intro X hk
      obtain ⟨e, heX, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := X) (by rw [card_empty, hk]; omega)
      let X' := erase X e
      have hcX' : card X' = m := by unfold X'; have := card_erase_of_true heX; omega
      have hsplit : ((allSubsets n).filter (fun A => subLeB A X && decide (card A = 2))).length =
          ((allSubsets n).filter (fun A => subLeB A X' && decide (card A = 2))).length +
          ((allSubsets n).filter (fun A => subLeB A X && decide (card A = 2) && A e)).length := by
        have aux : ∀ ls : List (Subset n),
            (ls.filter (fun A => subLeB A X && decide (card A = 2))).length =
            (ls.filter (fun A => subLeB A X' && decide (card A = 2))).length +
            (ls.filter (fun A => subLeB A X && decide (card A = 2) && A e)).length := by
          intro ls; induction ls with
          | nil => rfl
          | cons A r ihr =>
            have hsub_iff : (subLeB A X' = true) ↔ (subLeB A X = true ∧ A e = false) := by
              rw [subLeB_iff, subLeB_iff]; constructor
              · intro h; refine ⟨sub_trans h (erase_sub X e), ?_⟩
                cases hae : A e; rfl; exfalso; have := h e hae; unfold X' erase at this; simp at this
              · rintro ⟨h, hae⟩ z hz; unfold X' erase; have hze : z ≠ e := fun h' => by rw [h', hae] at hz; exact Bool.noConfusion hz
                simp [h z hz, hze]
            cases h1 : subLeB A X <;> cases h2 : decide (card A = 2) <;> cases h3 : A e
            all_goals
              have hX' : subLeB A X' = (subLeB A X && !A e) := by apply Bool.eq_iff_iff.mpr; rw [hsub_iff, h1, h3]; simp
              simp [h1, h2, h3, hX', ihr] <;> omega
        exact aux (allSubsets n)
      have hbij : ((allSubsets n).filter (fun A => subLeB A X && decide (card A = 2) && A e)).length = card X' := by
        change _ = (List.finRange n).countP X'; rw [countP_eq_length_filter]
        cases n with
        | zero => exact Fin.elim0 e
        | succ n' =>
          let pick : Subset (n' + 1) → Fin (n' + 1) := fun A =>
            match (List.finRange (n' + 1)).find? (fun z => A z && !decide (z = e)) with
            | some z => z
            | none => e
          have hpick_pair : ∀ z : Fin (n' + 1), z ≠ e → pick (union (sing e) (sing z)) = z := by
            intro z hze; unfold pick
            cases hf : (List.finRange (n' + 1)).find? (fun u => union (sing e) (sing z) u && !decide (u = e)) with
            | none => exfalso; have := List.find?_eq_none.mp hf z (List.mem_finRange z); unfold union sing at this; simp [hze] at this
            | some u =>
              have hu := List.find?_some hf; unfold union sing at hu
              have ⟨hu1, hu2⟩ := (Bool.and_eq_true _ _).mp hu
              have hue : u ≠ e := fun h => by subst h; simp at hu2
              simp only [decide_eq_false hue, Bool.false_or] at hu1; exact of_decide_eq_true hu1
          have hpair_of : ∀ A : Subset (n' + 1), card A = 2 → A e = true →
              A = union (sing e) (sing (pick A)) ∧ pick A ≠ e ∧ A (pick A) = true := by
            intro A hc2 hAe
            obtain ⟨z, hzA, hze_f⟩ := exists_mem_sdiff_of_card_lt (A := sing e) (B := A) (by rw [card_sing, hc2]; omega)
            have hze : z ≠ e := fun h => by subst h; unfold sing at hze_f; simp at hze_f
            have hAeq : A = union (sing e) (sing z) := by
              have hsub2 : sub (union (sing e) (sing z)) A := fun u hu => by
                unfold union sing at hu; rcases (Bool.or_eq_true _ _).mp hu with h1 | h2
                · rw [of_decide_eq_true h1]; exact hAe
                · rw [of_decide_eq_true h2]; exact hzA
              have hc : card (union (sing e) (sing z)) = 2 := by
                have hi : inter (sing e) (sing z) = emptySet := by apply subset_ext; intro u; unfold inter sing emptySet; by_cases h : u = e; subst h; simp [hze.symm]; simp [h]
                have := card_union_add_card_inter (sing e) (sing z); rw [hi, card_empty, card_sing, card_sing] at this; omega
              exact (eq_of_sub_of_card_eq hsub2 (by rw [hc, hc2])).symm
            rw [hAeq, hpick_pair z hze]; exact ⟨rfl, hze, by unfold union sing; simp⟩
          apply length_eq_of_nodup_bij (nodup_filter (allSubsets_nodup (n' + 1)) _) (nodup_filter (List.nodup_finRange (n' + 1)) _)
            pick (fun z => union (sing e) (sing z))
          · intro A hA
            have ⟨h1, hAe⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hA).2
            have ⟨hAX_b, hc2_b⟩ := (Bool.and_eq_true _ _).mp h1
            have ⟨_, hne_p, hpA⟩ := hpair_of A (of_decide_eq_true hc2_b) hAe
            exact List.mem_filter.mpr ⟨List.mem_finRange _, by unfold X' erase; simp [(subLeB_iff A X).mp hAX_b (pick A) hpA, hne_p]⟩
          · intro z hz
            have ⟨hzX, hze_b⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hz).2
            have hze : z ≠ e := fun h => by subst h; simp at hze_b
            have hsubX : sub (union (sing e) (sing z)) X := fun u hu => by
              unfold union sing at hu; rcases (Bool.or_eq_true _ _).mp hu with h1 | h2
              · rw [of_decide_eq_true h1]; exact heX
              · rw [of_decide_eq_true h2]; exact hzX
            have hc2 : card (union (sing e) (sing z)) = 2 := by
              have hi : inter (sing e) (sing z) = emptySet := by apply subset_ext; intro u; unfold inter sing emptySet; by_cases h : u = e; subst h; simp [hze.symm]; simp [h]
              have := card_union_add_card_inter (sing e) (sing z); rw [hi, card_empty, card_sing, card_sing] at this; omega
            exact List.mem_filter.mpr ⟨mem_allSubsets _, by
              have hsub_b := (subLeB_iff (union (sing e) (sing z)) X).mpr hsubX
              simp only [hsub_b, hc2, decide_true, Bool.true_and]
              unfold union sing; simp⟩
          · intro A hA
            have ⟨h1, hAe⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hA).2
            exact (hpair_of A (of_decide_eq_true ((Bool.and_eq_true _ _).mp h1).2) hAe).1.symm
          · intro z hz
            have hze_b := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hz).2).2
            exact hpick_pair z (fun h => by subst h; simp at hze_b)
      rw [hsplit, ih X' hcX', hbij, hcX']
      cases m with
      | zero => rfl
      | succ m' =>
        have hmul : (m' + 1 + 1) * (m' + 1) = (m' + 1) * m' + 2 * (m' + 1) := by
          have h1 : (m' + 1 + 1) * (m' + 1) = (m' + 1) * (m' + 1) + (m' + 1) := by rw [Nat.add_mul, Nat.one_mul]
          have h2 : (m' + 1) * (m' + 1) = (m' + 1) * m' + (m' + 1) := by rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [show m' + 1 + 1 - 1 = m' + 1 by omega, show m' + 1 - 1 = m' by omega, hmul, Nat.add_mul_div_left _ _ (by omega)]
  rw [← hpair_cnt (card (nonloops K)) (nonloops K) rfl]
  unfold FinMatroid.fCoeff numLoopless2Circs; rw [countP_eq_length_filter]
  have aux : ∀ ls : List (Subset n),
      (ls.filter (fun A => K.isIndep A && decide (card A = 2))).length +
      (ls.filter (isLoopless2Circ K)).length =
      (ls.filter (fun A => subLeB A (nonloops K) && decide (card A = 2))).length := by
    intro ls; induction ls with
    | nil => rfl
    | cons A r ih =>
      unfold isLoopless2Circ at ih ⊢
      cases hc2 : decide (card A = 2)
      · simp [hc2]; exact ih
      · have hAc2 := of_decide_eq_true hc2
        cases hnl : subLeB A (nonloops K)
        · -- A ⊄ nonloops K ⇒ K.isIndep A = false!
          have hindf : K.isIndep A = false := by
            cases hi : K.isIndep A; rfl; exfalso
            have hsub : sub A (nonloops K) := fun z hz => by
              have hzi := indep_subset K hi (A := sing z) (fun u hu => by unfold sing at hu; rw [of_decide_eq_true hu]; exact hz)
              have hr1 := (isIndep_iff K _).mp hzi; rw [card_sing] at hr1
              exact (mem_nonloops_iff K z).mpr (by unfold IsLoop; omega)
            have := (subLeB_iff A (nonloops K)).mpr hsub; rw [hnl] at this; exact Bool.noConfusion this
          simp [hc2, hnl, hindf]; exact ih
        · -- A ⊆ nonloops K and card A = 2 ⇒ K.rk A ∈ {1, 2}!
          have hsub := (subLeB_iff A (nonloops K)).mp hnl
          obtain ⟨e, heA, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty, hAc2]; omega)
          have hge1 : 1 ≤ K.rk A := by
            have h1 : K.rk (sing e) ≠ 0 := (mem_nonloops_iff K e).mp (hsub e heA)
            have h2 := K.rk_mono (sing e) A (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact heA)
            omega
          have hle2 : K.rk A ≤ 2 := by have := K.rk_le_card A; omega
          have h12 : K.rk A = 1 ∨ K.rk A = 2 := by omega
          rcases h12 with hr1 | hr2
          · have hindf : K.isIndep A = false := by
              cases hi : K.isIndep A; rfl; exfalso; have := (isIndep_iff K A).mp hi; omega
            have h1 : decide (K.rk A = 1) = true := decide_eq_true hr1
            simp only [List.filter_cons, hc2, hnl, hindf, h1, Bool.false_and, Bool.true_and, ↓reduceIte, Bool.false_eq_true, List.length_cons]
            omega
          · have hindt : K.isIndep A = true := (isIndep_iff K A).mpr (by omega)
            have hne1 : decide (K.rk A = 1) = false := decide_eq_false (by omega)
            simp only [List.filter_cons, hc2, hnl, hindt, hne1, Bool.and_false, Bool.true_and, ↓reduceIte, Bool.false_eq_true, List.length_cons]
            omega
  exact aux (allSubsets n)

/-- Parallelism transitivity in rank-2 matroids: if `p, q, r` are distinct non-loops of `K` with
    `K.rk {p, q} = 1` and `K.rk {p, r} = 1`, then `K.rk {q, r} = 1` (so `{q, r}` is ALSO a loopless 2-circuit)! -/
theorem loopless2Circ_trans {n : Nat} (K : FinMatroid n) {p q r : Fin n}
    (hp : nonloops K p = true) (hq : nonloops K q = true) (_hr : nonloops K r = true)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h1 : K.rk (union (sing p) (sing q)) = 1) (h2 : K.rk (union (sing p) (sing r)) = 1) :
    K.rk (union (sing q) (sing r)) = 1 := by
  have hrp : K.rk (sing p) = 1 := by
    have hne0 := (mem_nonloops_iff K p).mp hp; unfold IsLoop at hne0; have hle := K.rk_le_card (sing p); rw [card_sing] at hle; omega
  have hrq : K.rk (sing q) = 1 := by
    have hne0 := (mem_nonloops_iff K q).mp hq; unfold IsLoop at hne0; have hle := K.rk_le_card (sing q); rw [card_sing] at hle; omega
  have hsubmod := K.rk_submod (union (sing p) (sing q)) (union (sing p) (sing r))
  have hinter : inter (union (sing p) (sing q)) (union (sing p) (sing r)) = sing p := by
    apply subset_ext; intro z; unfold inter union sing
    by_cases hzp : z = p; subst hzp; simp
    by_cases hzq : z = q; subst hzq; simp [hzp, hqr]
    simp [hzp, hzq]
  rw [hinter, hrp, h1, h2] at hsubmod
  have hle : K.rk (union (sing q) (sing r)) ≤ K.rk (union (union (sing p) (sing q)) (union (sing p) (sing r))) :=
    K.rk_mono _ _ (fun z hz => by unfold union sing at hz ⊢; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> simp [h])
  have hge : 1 ≤ K.rk (union (sing q) (sing r)) := by
    rw [← hrq]; exact K.rk_mono _ _ (fun z hz => by unfold union; simp [hz])
  omega

/-- Helper: in a coloopless rank-2 matroid `K` with `card (nonloops K) ≤ 5`,
    if `{a, b, c}` is a 3-class of pairwise parallel non-loops, then:
    - `card (nonloops K)` CANNOT be `3` or `4` (contradicts rank 2 or coloopless!),
    - if `card (nonloops K) = 5` (`nonloops K = {a, b, c, d, e}`) and `numLoopless2Circs K = 4`,
      then `{d, e}` MUST BE a loopless 2-circuit (`K.rk {d, e} = 1`)! -/
theorem rank2_coloopless_3class_props {n : Nat} (K : FinMatroid n) (hrk : K.rank = 2) (hcol : IsColoopless K)
    {a b c : Fin n} (ha : nonloops K a = true) (hb : nonloops K b = true) (hc : nonloops K c = true)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : K.rk (union (sing a) (sing b)) = 1) (h2 : K.rk (union (sing a) (sing c)) = 1) :
    5 ≤ card (nonloops K) ∧
    (∀ d e : Fin n, nonloops K d = true → nonloops K e = true →
      d ≠ a → d ≠ b → d ≠ c → e ≠ a → e ≠ b → e ≠ c → d ≠ e →
      card (nonloops K) = 5 → numLoopless2Circs K = 4 →
      K.rk (union (sing d) (sing e)) = 1) := by
  have hrk_abc : K.rk (ins a (union (sing b) (sing c))) = 1 := by
    have hra : K.rk (sing a) = 1 := by
      have hne0 := (mem_nonloops_iff K a).mp ha; unfold IsLoop at hne0; have hle := K.rk_le_card (sing a); rw [card_sing] at hle; omega
    have hsm := K.rk_submod (union (sing a) (sing b)) (union (sing a) (sing c))
    have hi : inter (union (sing a) (sing b)) (union (sing a) (sing c)) = sing a := by
      apply subset_ext; intro z; unfold inter union sing
      by_cases hza : z = a; subst hza; simp
      by_cases hzb : z = b; subst hzb; simp [hza, hbc]
      simp [hza, hzb]
    have hu : union (union (sing a) (sing b)) (union (sing a) (sing c)) = ins a (union (sing b) (sing c)) := by
      apply subset_ext; intro z; unfold union ins sing
      by_cases h1 : z = a <;> by_cases h2 : z = b <;> by_cases h3 : z = c <;> simp [h1, h2, h3]
    rw [hi, hu, hra, h1, h2] at hsm
    have hge := K.rk_mono (sing a) (ins a (union (sing b) (sing c))) (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; unfold ins; simp)
    omega
  have hsub3 : sub (ins a (union (sing b) (sing c))) (nonloops K) := fun z hz => by
    unfold ins union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h' | h'
    · rw [of_decide_eq_true h']; exact ha
    · rcases (Bool.or_eq_true _ _).mp h' with h'' | h''
      · rw [of_decide_eq_true h'']; exact hb
      · rw [of_decide_eq_true h'']; exact hc
  have hc3 : card (ins a (union (sing b) (sing c))) = 3 := by
    have hbc_c : card (union (sing b) (sing c)) = 2 := by
      have hi : inter (sing b) (sing c) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = b; subst h; simp [hbc]; simp [h]
      have := card_union_add_card_inter (sing b) (sing c); rw [hi, card_empty, card_sing, card_sing] at this; omega
    rw [card_ins_of_false (by unfold union sing; simp [hab, hac]), hbc_c]
  have hge3 : 3 ≤ card (nonloops K) := by have := card_mono hsub3; omega
  have hne3 : card (nonloops K) ≠ 3 := fun hc_eq => by
    have heq : nonloops K = ins a (union (sing b) (sing c)) := (eq_of_sub_of_card_eq hsub3 (by omega)).symm
    have hrf : K.rk fullSet = K.rk (nonloops K) := by
      rw [rk_eq_rk_inter_nonloops K fullSet]; congr 1
    unfold FinMatroid.rank at hrk; rw [hrf, heq, hrk_abc] at hrk; omega
  have hne4 : card (nonloops K) ≠ 4 := fun hc_eq => by
    obtain ⟨d, hd, hdn⟩ := exists_mem_sdiff_of_card_lt (A := ins a (union (sing b) (sing c))) (B := nonloops K) (by omega)
    have hcol_d : IsColoop K d := by
      unfold IsColoop; rw [rk_eq_rk_inter_nonloops K (erase fullSet d)]
      have hi : inter (erase fullSet d) (nonloops K) = ins a (union (sing b) (sing c)) := by
        have hsub' : sub (ins a (union (sing b) (sing c))) (inter (erase fullSet d) (nonloops K)) := fun z hz => by
          unfold inter erase fullSet; have hzd : z ≠ d := fun h => by rw [h, hdn] at hz; exact Bool.noConfusion hz
          simp [hzd, hsub3 z hz]
        have hc_er : card (inter (erase fullSet d) (nonloops K)) = 3 := by
          have heq' : inter (erase fullSet d) (nonloops K) = erase (nonloops K) d := by
            apply subset_ext; intro z; unfold inter erase fullSet; by_cases h : z = d <;> simp [h]
          rw [heq']; have := card_erase_of_true hd; omega
        exact (eq_of_sub_of_card_eq hsub' (by omega)).symm
      rw [hi, hrk_abc, hrk]; omega
    exact hcol d hcol_d
  refine ⟨by omega, fun d e hd he hda hdb hdc hea heb hec hde hc5 hnum4 => ?_⟩
  -- For any u ∈ {a, b, c} and v ∈ {d, e}: K.rk {u, v} CANNOT be 1 (else {a, b, c, v} has rank 1, making the other of {d, e} a coloop!)
  have hno_cross : ∀ u v w : Fin n,
      (u = a ∨ u = b ∨ u = c) → ((v = d ∧ w = e) ∨ (v = e ∧ w = d)) → K.rk (union (sing u) (sing v)) ≠ 1 := by
    intro u v w hu hvw hr1
    have hvu : v ≠ u := by rcases hu with rfl | rfl | rfl <;> rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hnl_v : nonloops K v = true := by rcases hvw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hnl_w : nonloops K w = true := by rcases hvw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hvw_ne : v ≠ w := by rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hde; exact hde.symm
    have hnl_u : nonloops K u = true := by rcases hu with rfl | rfl | rfl <;> assumption
    have hru : K.rk (sing u) = 1 := by
      have hne0 := (mem_nonloops_iff K u).mp hnl_u; unfold IsLoop at hne0; have hle := K.rk_le_card (sing u); rw [card_sing] at hle; omega
    have hu_in : ins a (union (sing b) (sing c)) u = true := by
      rcases hu with rfl | rfl | rfl <;> unfold ins union sing <;> simp
    have hrk4 : K.rk (ins v (ins a (union (sing b) (sing c)))) = 1 := by
      have hsm := K.rk_submod (union (sing u) (sing v)) (ins a (union (sing b) (sing c)))
      have hge1 : 1 ≤ K.rk (inter (union (sing u) (sing v)) (ins a (union (sing b) (sing c)))) := by
        rw [← hru]; exact K.rk_mono (sing u) _ (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; unfold inter; rw [hu_in]; unfold union sing; simp)
      have hu_eq : union (union (sing u) (sing v)) (ins a (union (sing b) (sing c))) = ins v (ins a (union (sing b) (sing c))) := by
        apply subset_ext; intro z
        change ((decide (z = u) || decide (z = v)) || ins a (union (sing b) (sing c)) z) =
               (decide (z = v) || ins a (union (sing b) (sing c)) z)
        by_cases hzv : z = v
        · subst hzv; simp
        · by_cases hzu : z = u
          · subst hzu; simp [hu_in]
          · simp [hzv, hzu]
      rw [hu_eq, hr1, hrk_abc] at hsm
      have hge := K.rk_mono (ins a (union (sing b) (sing c))) (ins v _) (sub_ins v _)
      omega
    have hcol_w : IsColoop K w := by
      unfold IsColoop; rw [rk_eq_rk_inter_nonloops K (erase fullSet w)]
      have hvn3 : ins a (union (sing b) (sing c)) v = false := by
        rcases hvw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> unfold ins union sing <;> simp [hda, hdb, hdc, hea, heb, hec]
      have hwn4 : ins v (ins a (union (sing b) (sing c))) w = false := by
        rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold ins union sing <;> simp [hde.symm, hde, hea, heb, hec, hda, hdb, hdc]
      have hsub4 : sub (ins v (ins a (union (sing b) (sing c)))) (inter (erase fullSet w) (nonloops K)) := fun z hz => by
        unfold inter erase fullSet
        have hzw : z ≠ w := fun h => by rw [h, hwn4] at hz; exact Bool.noConfusion hz
        simp only [hzw, decide_false, Bool.not_false, Bool.and_true, Bool.true_and]
        unfold ins at hz; rcases (Bool.or_eq_true _ _).mp hz with h1' | h2'
        · rw [of_decide_eq_true h1']; exact hnl_v
        · exact hsub3 z h2'
      have hc4_l : card (ins v (ins a (union (sing b) (sing c)))) = 4 := by rw [card_ins_of_false hvn3, hc3]
      have hc4_r : card (inter (erase fullSet w) (nonloops K)) = 4 := by
        have heq' : inter (erase fullSet w) (nonloops K) = erase (nonloops K) w := by
          apply subset_ext; intro z; unfold inter erase fullSet; by_cases h : z = w <;> simp [h]
        rw [heq']; have := card_erase_of_true hnl_w; omega
      rw [← eq_of_sub_of_card_eq hsub4 (by omega), hrk4, hrk]; omega
    exact hcol w hcol_w
  -- Every loopless 2-circuit P ⊆ nonloops K = {a, b, c, d, e} is in { {a,b}, {a,c}, {b,c}, {d,e} }!
  -- If K.rk {d, e} ≠ 1, then every loopless 2-circuit lies in the 3-element list [{a,b}, {a,c}, {b,c}], contradicting numLoopless2Circs K = 4!
  exact Classical.byContradiction fun hde_ne1 => by
    have hnl_eq : nonloops K = ins d (ins e (ins a (union (sing b) (sing c)))) := by
      have hsub5 : sub (ins d (ins e (ins a (union (sing b) (sing c))))) (nonloops K) := fun z hz => by
        unfold ins at hz; rcases (Bool.or_eq_true _ _).mp hz with h1' | h2'
        · rw [of_decide_eq_true h1']; exact hd
        · rcases (Bool.or_eq_true _ _).mp h2' with h3' | h4'
          · rw [of_decide_eq_true h3']; exact he
          · exact hsub3 z h4'
      have he_not : ins a (union (sing b) (sing c)) e = false := by unfold ins union sing; simp [hea, heb, hec]
      have hd_not : ins e (ins a (union (sing b) (sing c))) d = false := by unfold ins union sing; simp [hde, hda, hdb, hdc]
      have hc5' : card (ins d (ins e (ins a (union (sing b) (sing c))))) = 5 := by
        rw [card_ins_of_false hd_not, card_ins_of_false he_not, hc3]
      exact (eq_of_sub_of_card_eq hsub5 (by omega)).symm
    let L3 : List (Subset n) := [union (sing a) (sing b), union (sing a) (sing c), union (sing b) (sing c)]
    have hsub_L3 : ∀ P ∈ (allSubsets n).filter (isLoopless2Circ K), P ∈ L3 := by
      intro P hP
      have hcond := (List.mem_filter.mp hP).2; unfold isLoopless2Circ at hcond
      have ⟨h12, hrk1_b⟩ := (Bool.and_eq_true _ _).mp hcond
      have ⟨hc2_b, hPnl_b⟩ := (Bool.and_eq_true _ _).mp h12
      have hc2 := of_decide_eq_true hc2_b
      have hPnl := (subLeB_iff P (nonloops K)).mp hPnl_b
      have hrk1 := of_decide_eq_true hrk1_b
      obtain ⟨x, hxP, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := P) (by rw [card_empty, hc2]; omega)
      obtain ⟨y, hyP, hyx_f⟩ := exists_mem_sdiff_of_card_lt (A := sing x) (B := P) (by rw [card_sing, hc2]; omega)
      have hxy : x ≠ y := fun h => by subst h; unfold sing at hyx_f; simp at hyx_f
      have hPeq : P = union (sing x) (sing y) := by
        have hsub2 : sub (union (sing x) (sing y)) P := fun z hz => by
          unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h' | h'
          · rw [of_decide_eq_true h']; exact hxP
          · rw [of_decide_eq_true h']; exact hyP
        have hc : card (union (sing x) (sing y)) = 2 := by
          have hi : inter (sing x) (sing y) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = x; subst h; simp [hxy]; simp [h]
          have := card_union_add_card_inter (sing x) (sing y); rw [hi, card_empty, card_sing, card_sing] at this; omega
        exact (eq_of_sub_of_card_eq hsub2 (by rw [hc, hc2])).symm
      rw [hPeq] at hrk1 ⊢
      have hcomm : ∀ u v : Fin n, union (sing u) (sing v) = union (sing v) (sing u) := fun u v => by
        apply subset_ext; intro z; unfold union; exact Bool.or_comm _ _
      have hmem5 : ∀ w : Fin n, nonloops K w = true → w = d ∨ w = e ∨ w = a ∨ w = b ∨ w = c := by
        intro w hw; rw [hnl_eq] at hw; unfold ins union sing at hw
        rcases (Bool.or_eq_true _ _).mp hw with h1' | h2'
        · exact Or.inl (of_decide_eq_true h1')
        · rcases (Bool.or_eq_true _ _).mp h2' with h3' | h4'
          · exact Or.inr (Or.inl (of_decide_eq_true h3'))
          · rcases (Bool.or_eq_true _ _).mp h4' with h5' | h6'
            · exact Or.inr (Or.inr (Or.inl (of_decide_eq_true h5')))
            · rcases (Bool.or_eq_true _ _).mp h6' with h7' | h8'
              · exact Or.inr (Or.inr (Or.inr (Or.inl (of_decide_eq_true h7'))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (of_decide_eq_true h8'))))
      rcases hmem5 x (hPnl x hxP) with hx | hx | hx | hx | hx <;>
      rcases hmem5 y (hPnl y hyP) with hy | hy | hy | hy | hy <;>
      rw [hx, hy] at hxy hrk1 ⊢
      all_goals first
        | exact absurd rfl hxy
        | exact absurd hrk1 hde_ne1
        | (rw [hcomm] at hrk1; exact absurd hrk1 hde_ne1)
        | exact absurd hrk1 (hno_cross _ _ e (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩))
        | exact absurd hrk1 (hno_cross _ _ e (Or.inr (Or.inl rfl)) (Or.inl ⟨rfl, rfl⟩))
        | exact absurd hrk1 (hno_cross _ _ e (Or.inr (Or.inr rfl)) (Or.inl ⟨rfl, rfl⟩))
        | exact absurd hrk1 (hno_cross _ _ d (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩))
        | exact absurd hrk1 (hno_cross _ _ d (Or.inr (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩))
        | exact absurd hrk1 (hno_cross _ _ d (Or.inr (Or.inr rfl)) (Or.inr ⟨rfl, rfl⟩))
        | (rw [hcomm] at hrk1; exact absurd hrk1 (hno_cross _ _ e (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩)))
        | (rw [hcomm] at hrk1; exact absurd hrk1 (hno_cross _ _ e (Or.inr (Or.inl rfl)) (Or.inl ⟨rfl, rfl⟩)))
        | (rw [hcomm] at hrk1; exact absurd hrk1 (hno_cross _ _ e (Or.inr (Or.inr rfl)) (Or.inl ⟨rfl, rfl⟩)))
        | (rw [hcomm] at hrk1; exact absurd hrk1 (hno_cross _ _ d (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩)))
        | (rw [hcomm] at hrk1; exact absurd hrk1 (hno_cross _ _ d (Or.inr (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩)))
        | (rw [hcomm] at hrk1; exact absurd hrk1 (hno_cross _ _ d (Or.inr (Or.inr rfl)) (Or.inr ⟨rfl, rfl⟩)))
        | exact List.mem_cons_self
        | exact List.mem_cons_of_mem _ List.mem_cons_self
        | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        | (rw [hcomm]; exact List.mem_cons_self)
        | (rw [hcomm]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        | (rw [hcomm]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hnd := nodup_filter (allSubsets_nodup n) (isLoopless2Circ K)
    -- Length of filtered list ≤ L3.length = 3!
    have hlen_le : ∀ {l1 l2 : List (Subset n)}, l1.Nodup → (∀ P ∈ l1, P ∈ l2) → l1.length ≤ l2.length := by
      intro l1; induction l1 with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons P r ih =>
        intro l2 hnd' hsub'
        have ⟨hnP, hndr⟩ := List.nodup_cons.mp hnd'
        have hP2 := hsub' P List.mem_cons_self
        have hsp : ∀ ys : List (Subset n), P ∈ ys → ∃ pre suf, ys = pre ++ P :: suf := by
          intro ys; induction ys with
          | nil => intro h; exact absurd h List.not_mem_nil
          | cons y r2 ih2 =>
            intro h; rw [List.mem_cons] at h; rcases h with rfl | hr2
            · exact ⟨[], r2, rfl⟩
            · obtain ⟨p, s, heq⟩ := ih2 hr2; exact ⟨y :: p, s, by rw [heq]; rfl⟩
        obtain ⟨pre, suf, heq⟩ := hsp l2 hP2
        have hsub'' : ∀ Q ∈ r, Q ∈ pre ++ suf := by
          intro Q hQ; have hQ2 := hsub' Q (List.mem_cons_of_mem P hQ)
          rw [heq, List.mem_append, List.mem_cons] at hQ2; rw [List.mem_append]
          rcases hQ2 with h1' | rfl | h2'; exact Or.inl h1'; exact absurd hQ hnP; exact Or.inr h2'
        have hle' := ih hndr hsub''
        rw [heq, List.length_append, List.length_cons, List.length_cons]
        rw [List.length_append] at hle'; omega
    have hle3 := hlen_le hnd hsub_L3
    unfold numLoopless2Circs at hnum4; simp [L3] at hle3; omega

/-- **Loop-Exclusion + Universal 2-Circuit Witness Theorem (`card L_S ≤ 1`)**:
    For a dead `d_S = 2` triple `S = {i0 < i1 < i2}` with `card (loopSetS M B S) ≤ 1`:
    1. Every `m ∈ {sqMono i0, sqMono i1, sqMono i2, mixMono i0 i1, mixMono i0 i2, mixMono i1 i2}`
       in `isForbM M B S m` whose supporting coordinate(s) are NOT in `forb1` witnesses a
       **LOOPLESS 2-CIRCUIT `W = {p, q} ⊆ nonloops K_S`** together with its witnessing face `T_m ⊂ S` (`card T_m ∈ {1, 2}`)
       satisfying `M.rk (union T_m W) = card T_m + 1`!
    2. **Universal Injection**: Two DISTINCT forbidden degree-2 monomials `m1 ≠ m2` (with endpoints `∉ forb1`)
       CANNOT witness the SAME loopless 2-circuit `W`! -/
theorem tripleD2_forb2_to_loopless2Circ {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hS3 : card S = 3)
    (hdeadS : isDeadB M B S = true) (hd2 : stratumDeg M B S = 2)
    (hL1 : card (loopSetS M B S) ≤ 1)
    {i0 i1 i2 : Fin n} (_hsort : sortedElems M B S = [i0, i1, i2]) :
    let K := stratumK M B S
    -- (A) Loop-exclusion helper: if {p, q} ⊆ B (p ≠ q) and T ⊂ S (|T| ∈ {1, 2}) has M.rk (T ∪ {p, q}) = |T| + 1
    --     and M.rk (ins p T) = M.rk (ins q T) = |T| + 1, then {p, q} is a LOOPLESS 2-circuit of K_S!
    (∀ (T : Subset n) (p q : Fin n), sub T S → B p = true → B q = true → p ≠ q →
      M.rk (union T (union (sing p) (sing q))) = card T + 1 →
      M.rk (ins p T) = card T + 1 → M.rk (ins q T) = card T + 1 →
      isLoopless2Circ K (union (sing p) (sing q)) = true) ∧
    -- (B) Collision-exclusion (submodularity): if W = {p, q} is a loopless 2-circuit of K_S,
    --     and D1 = T1 ∪ W (|T1| ∈ {1, 2}), D2 = T2 ∪ W (|T2| ∈ {1, 2}) have T1 ∪ T2 = S,
    --     M.rk D1 = |T1| + 1, M.rk D2 = |T2| + 1, and M.rk ((T1 ∩ T2) ∪ W) = |T1 ∩ T2| + 2, THEN FALSE!
    (∀ (T1 T2 : Subset n) (p q : Fin n),
      isLoopless2Circ K (union (sing p) (sing q)) = true →
      union T1 T2 = S →
      M.rk (union T1 (union (sing p) (sing q))) = card T1 + 1 →
      M.rk (union T2 (union (sing p) (sing q))) = card T2 + 1 →
      M.rk (union (inter T1 T2) (union (sing p) (sing q))) = card (inter T1 T2) + 2 →
      False) := by
  intro K
  have ⟨hPS_eq, hU_eq, _, _⟩ := tripleD2_geometry M hr hB hSB hS3 hdeadS hd2
  have hS_ind : M.isIndep S = true := by rw [← hU_eq]; exact hdeadS
  have hS_rk : M.rk S = 3 := by rw [(isIndep_iff M S).mp hS_ind, hS3]
  have hS_sub_A : sub S (stratumA M B S) := fun z hz => by unfold stratumA union; simp [hz]
  have hB_sub_A : sub B (stratumA M B S) := fun z hz => by unfold stratumA union; rw [hPS_eq]; simp [hz]
  have hK_rk_eq : ∀ X : Subset n, sub X B → K.rk X = M.rk (union X S) - 3 := by
    intro X hXB
    unfold K stratumK
    change (restrictSub M (stratumA M B S)).rk (union X (privUnion M B S)) -
           (restrictSub M (stratumA M B S)).rk (privUnion M B S) = _
    rw [restrictSub_rk, restrictSub_rk, hU_eq]
    have hi1 : inter S (stratumA M B S) = S := by apply subset_ext; intro z; unfold inter; cases h : S z; rfl; simp [hS_sub_A z h]
    have hi2 : inter (union X S) (stratumA M B S) = union X S := by
      apply subset_ext; intro z; unfold inter union; cases hX : X z
      · cases hS : S z; rfl; simp [hS_sub_A z hS]
      · simp [hB_sub_A z (hXB z hX)]
    rw [hi1, hi2, hS_rk]
  constructor
  · -- Part (A): Loop-Exclusion!
    intro T p q hTS hpB hqB hpq hrk_Tpq hrk_Tp hrk_Tq
    have hT_ind : M.isIndep T = true := indep_subset M hS_ind hTS
    have hT_rk : M.rk T = card T := (isIndep_iff M T).mp hT_ind
    -- Notice: q ∈ cl_M (ins p T) and p ∈ cl_M (ins q T)!
    have hcl_q_Tp : cl M (ins p T) q = true := by
      unfold cl; apply decide_eq_true
      have heq : ins q (ins p T) = union T (union (sing p) (sing q)) := by
        apply subset_ext; intro z; unfold ins union sing
        cases decide (z = q) <;> cases decide (z = p) <;> cases T z <;> rfl
      rw [heq, hrk_Tpq, hrk_Tp]
    have hcl_p_Tq : cl M (ins q T) p = true := by
      unfold cl; apply decide_eq_true
      have heq : ins p (ins q T) = union T (union (sing p) (sing q)) := by
        apply subset_ext; intro z; unfold ins union sing
        cases decide (z = q) <;> cases decide (z = p) <;> cases T z <;> rfl
      rw [heq, hrk_Tpq, hrk_Tq]
    -- Neither p nor q can lie in cl_M S (else BOTH lie in loopSetS M B S, contradicting card L_S ≤ 1)!
    have hncl_S : ∀ u v : Fin n, B u = true → B v = true → u ≠ v →
        cl M (ins u T) v = true → cl M S u = false := by
      intro u v huB hvB huv hcl_vu
      cases hclu : cl M S u; rfl; exfalso
      have hsub_cl : sub (ins u T) (cl M S) := fun z hz => by
        unfold ins at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
        · rw [of_decide_eq_true h1]; exact hclu
        · exact sub_cl M S z (hTS z h2)
      have hclv : cl M S v = true := by have := cl_mono M hsub_cl v hcl_vu; rw [cl_idem] at this; exact this
      have hunS : S u = false := by cases h : S u; rfl; exfalso; have := compl_to_false (hSB u h); rw [huB] at this; exact Bool.noConfusion this
      have hvnS : S v = false := by cases h : S v; rfl; exfalso; have := compl_to_false (hSB v h); rw [hvB] at this; exact Bool.noConfusion this
      have huLS : loopSetS M B S u = true := by unfold loopSetS sdiff; rw [hPS_eq, hU_eq]; simp [huB, hunS, hclu]
      have hvLS : loopSetS M B S v = true := by unfold loopSetS sdiff; rw [hPS_eq, hU_eq]; simp [hvB, hvnS, hclv]
      have hsub2 : sub (union (sing u) (sing v)) (loopSetS M B S) := fun z hz => by
        unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
        · rw [of_decide_eq_true h1]; exact huLS
        · rw [of_decide_eq_true h2]; exact hvLS
      have hc2 : card (union (sing u) (sing v)) = 2 := by
        have hi : inter (sing u) (sing v) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = u; subst h; simp [huv]; simp [h]
        have := card_union_add_card_inter (sing u) (sing v); rw [hi, card_empty, card_sing, card_sing] at this; omega
      have := card_mono hsub2; omega
    have hpnS := hncl_S p q hpB hqB hpq hcl_q_Tp
    have hqnS := hncl_S q p hqB hpB hpq.symm hcl_p_Tq
    have hpnl : nonloops K p = true := by
      apply (mem_nonloops_iff K p).mpr; unfold IsLoop
      rw [hK_rk_eq (sing p) (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hpB)]
      have heq : union (sing p) S = ins p S := by apply subset_ext; intro z; unfold union sing ins; rfl
      rw [heq]; have hge := M.rk_mono S (ins p S) (sub_ins p S)
      have hne : M.rk (ins p S) ≠ 3 := fun he => by
        have : cl M S p = true := decide_eq_true (by rw [he, hS_rk]); rw [hpnS] at this; exact Bool.noConfusion this
      omega
    have hqnl : nonloops K q = true := by
      apply (mem_nonloops_iff K q).mpr; unfold IsLoop
      rw [hK_rk_eq (sing q) (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hqB)]
      have heq : union (sing q) S = ins q S := by apply subset_ext; intro z; unfold union sing ins; rfl
      rw [heq]; have hge := M.rk_mono S (ins q S) (sub_ins q S)
      have hne : M.rk (ins q S) ≠ 3 := fun he => by
        have : cl M S q = true := decide_eq_true (by rw [he, hS_rk]); rw [hqnS] at this; exact Bool.noConfusion this
      omega
    have hcpq : card (union (sing p) (sing q)) = 2 := by
      have hi : inter (sing p) (sing q) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = p; subst h; simp [hpq]; simp [h]
      have := card_union_add_card_inter (sing p) (sing q); rw [hi, card_empty, card_sing, card_sing] at this; omega
    have hsub_nl : sub (union (sing p) (sing q)) (nonloops K) := fun z hz => by
      unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
      · rw [of_decide_eq_true h1]; exact hpnl
      · rw [of_decide_eq_true h2]; exact hqnl
    have hsub_B : sub (union (sing p) (sing q)) B := fun z hz => by
      unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
      · rw [of_decide_eq_true h1]; exact hpB
      · rw [of_decide_eq_true h2]; exact hqB
    -- K.rk {p, q} = 1 since q ∈ cl_M (ins p T) ⊆ cl_M (ins p S) ⇒ M.rk ({p, q} ∪ S) = M.rk (ins p S) = 4!
    have hcl_q_Sp : cl M (ins p S) q = true := cl_mono M (fun z hz => by unfold ins at hz ⊢; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2; simp [h1]; simp [hTS z h2]) q hcl_q_Tp
    have hrk_Sp : M.rk (ins p S) = 4 := by
      have hle := rk_ins_le M p S; have hge := M.rk_mono S (ins p S) (sub_ins p S)
      have hne : M.rk (ins p S) ≠ 3 := fun he => by
        have : cl M S p = true := decide_eq_true (by rw [he, hS_rk]); rw [hpnS] at this; exact Bool.noConfusion this
      omega
    have hrk_Spq : M.rk (union (union (sing p) (sing q)) S) = 4 := by
      have heq : union (union (sing p) (sing q)) S = ins q (ins p S) := by
        apply subset_ext; intro z; unfold union sing ins; cases decide (z = p) <;> cases decide (z = q) <;> cases S z <;> rfl
      rw [heq, of_decide_eq_true hcl_q_Sp, hrk_Sp]
    have hKrk1 : K.rk (union (sing p) (sing q)) = 1 := by rw [hK_rk_eq _ hsub_B, hrk_Spq]
    unfold isLoopless2Circ; simp [hcpq, (subLeB_iff _ _).mpr hsub_nl, hKrk1]
  · -- Part (B): Submodularity collision exclusion!
    intro T1 T2 p q hcirc huS hr1 hr2 hr_inter
    let W := union (sing p) (sing q)
    have hsm := M.rk_submod (union T1 W) (union T2 W)
    have hu_eq : union (union T1 W) (union T2 W) = union W S := by
      rw [← huS]; apply subset_ext; intro z; unfold union; cases T1 z <;> cases T2 z <;> cases W z <;> rfl
    have hi_eq : inter (union T1 W) (union T2 W) = union (inter T1 T2) W := by
      apply subset_ext; intro z
      change ((T1 z || W z) && (T2 z || W z)) = ((T1 z && T2 z) || W z)
      cases T1 z <;> cases T2 z <;> cases W z <;> rfl
    rw [hu_eq, hi_eq, hr1, hr2, hr_inter] at hsm
    have hcard_S : card T1 + card T2 = card S + card (inter T1 T2) := by
      rw [← huS]; exact (card_union_add_card_inter T1 T2).symm
    have hWS_le3 : M.rk (union W S) ≤ 3 := by omega
    -- Yet W is a loopless 2-circuit of K_S ⇒ W ⊆ nonloops K ⊆ B and K.rk W = 1 ⇒ M.rk (union W S) = 4!
    unfold isLoopless2Circ at hcirc
    have ⟨h12, hKrk1_b⟩ := (Bool.and_eq_true _ _).mp hcirc
    have ⟨_, hWnl_b⟩ := (Bool.and_eq_true _ _).mp h12
    have hWnl := (subLeB_iff W (nonloops K)).mp hWnl_b
    have hWB : sub W B := fun z hz => by
      have hnlz := hWnl z hz
      cases hzB : B z
      · exfalso
        have hnotE : sdiff (stratumP M B S) (privUnion M B S) z = false := by unfold sdiff; rw [hPS_eq]; simp [hzB]
        have hloop : IsLoop K z := by
          unfold IsLoop K stratumK
          change (restrictSub M (stratumA M B S)).rk (union (sing z) (privUnion M B S)) -
                 (restrictSub M (stratumA M B S)).rk (privUnion M B S) = 0
          rw [restrictSub_rk, restrictSub_rk, hU_eq]
          have hi1 : inter S (stratumA M B S) = S := by apply subset_ext; intro u; unfold inter; cases h : S u; rfl; simp [hS_sub_A u h]
          have hi2 : inter (union (sing z) S) (stratumA M B S) = S := by
            apply subset_ext; intro u; unfold inter union sing
            by_cases huz : u = z
            · subst huz; simp only [decide_true, Bool.true_or, Bool.true_and]
              cases hSu : S u
              · unfold stratumA union; rw [hPS_eq]; simp [hSu, hzB]
              · simp [hS_sub_A u hSu]
            · simp only [decide_eq_false huz, Bool.false_or]; cases hSu : S u; simp; simp [hS_sub_A u hSu]
          rw [hi1, hi2]; omega
        exact (mem_nonloops_iff K z).mp hnlz hloop
      · rfl
    have hKrk1 := of_decide_eq_true hKrk1_b
    rw [hK_rk_eq W hWB] at hKrk1; omega


/-! # Section 4: Exact `R_8` Isomorphism (`hasMarkedR8_of_obstructed_triple`) -/

/-- Decode an 8-bit mask `mask : Fin 256` into a `Subset 8`. -/
def maskToSub8 (mask : Fin 256) : Subset 8 :=
  fun i => ((mask.val >>> i.val) % 2) == 1

/-- Check if `A : Subset 8` avoids all 7 circuits of `R_8`:
    `(0,1,2,3,5)`, `(0,1,2,4,6)`, `(0,1,3,4,7)`, `(3,4,5,6)`, `(2,4,5,7)`, `(2,3,6,7)`, `(0,1,5,6,7)`. -/
def avoidsR8Circuits (A : Subset 8) : Bool :=
  let has := fun (l : List (Fin 8)) => l.all (fun i => A i)
  !(has [⟨0,by decide⟩, ⟨1,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩, ⟨5,by decide⟩]) &&
  !(has [⟨0,by decide⟩, ⟨1,by decide⟩, ⟨2,by decide⟩, ⟨4,by decide⟩, ⟨6,by decide⟩]) &&
  !(has [⟨0,by decide⟩, ⟨1,by decide⟩, ⟨3,by decide⟩, ⟨4,by decide⟩, ⟨7,by decide⟩]) &&
  !(has [⟨3,by decide⟩, ⟨4,by decide⟩, ⟨5,by decide⟩, ⟨6,by decide⟩]) &&
  !(has [⟨2,by decide⟩, ⟨4,by decide⟩, ⟨5,by decide⟩, ⟨7,by decide⟩]) &&
  !(has [⟨2,by decide⟩, ⟨3,by decide⟩, ⟨6,by decide⟩, ⟨7,by decide⟩]) &&
  !(has [⟨0,by decide⟩, ⟨1,by decide⟩, ⟨5,by decide⟩, ⟨6,by decide⟩, ⟨7,by decide⟩])

/-- Every subset of `Fin 8` avoiding the 7 explicit circuits of `R_8` is independent in `R8Matroid`. -/
theorem r8_indep_of_avoidsR8Circuits :
    ∀ mask : Fin 256, avoidsR8Circuits (maskToSub8 mask) = true →
      R8Matroid.isIndep (maskToSub8 mask) = true := by
  have h16 : ∀ (hi lo : Fin 16),
      avoidsR8Circuits (maskToSub8 ⟨hi.val * 16 + lo.val, by omega⟩) = true →
      R8Matroid.isIndep (maskToSub8 ⟨hi.val * 16 + lo.val, by omega⟩) = true := by
    decide
  intro mask
  have hm : mask = ⟨(mask.val / 16) * 16 + (mask.val % 16), by omega⟩ := by
    apply Fin.ext; dsimp only; omega
  rw [hm]
  exact h16 ⟨mask.val / 16, by omega⟩ ⟨mask.val % 16, by omega⟩

/-- One step of the 18 circuit-closure propagation rules inside `R_8` (valid in ANY `N` satisfying
    the 3 fundamental circuits `C1, C2, C3` plus the 3 4-circuits `C4, C5, C6` of rank 3). -/
def r8ClosStep (X : Subset 8) : Subset 8 :=
  let f0 : Fin 8 := ⟨0, by decide⟩; let f1 : Fin 8 := ⟨1, by decide⟩
  let f2 : Fin 8 := ⟨2, by decide⟩; let f3 : Fin 8 := ⟨3, by decide⟩
  let f4 : Fin 8 := ⟨4, by decide⟩; let f5 : Fin 8 := ⟨5, by decide⟩
  let f6 : Fin 8 := ⟨6, by decide⟩; let f7 : Fin 8 := ⟨7, by decide⟩
  fun z =>
    X z ||
    (match z.val with
    | 0 => (X f1 && X f2 && X f3 && X f5) || (X f1 && X f2 && X f4 && X f6) || (X f1 && X f3 && X f4 && X f7)
    | 1 => (X f0 && X f2 && X f3 && X f5) || (X f0 && X f2 && X f4 && X f6) || (X f0 && X f3 && X f4 && X f7)
    | 2 => (X f0 && X f1 && X f3 && X f5) || (X f0 && X f1 && X f4 && X f6) || (X f4 && X f5 && X f7) || (X f3 && X f6 && X f7)
    | 3 => (X f0 && X f1 && X f2 && X f5) || (X f0 && X f1 && X f4 && X f7) || (X f4 && X f5 && X f6) || (X f2 && X f6 && X f7)
    | 4 => (X f0 && X f1 && X f2 && X f6) || (X f0 && X f1 && X f3 && X f7) || (X f3 && X f5 && X f6) || (X f2 && X f5 && X f7)
    | _ => false)

/-- Three iterations of `r8ClosStep` capture the closure of `{0,1,2,3,4}` for EVERY basis of `R8Matroid`! -/
def r8Clos3 (X : Subset 8) : Subset 8 := r8ClosStep (r8ClosStep (r8ClosStep X))

/-- Every basis of `R8Matroid` (5-element independent set) reaches all of `{0,1,2,3,4}` under `r8Clos3`! -/
theorem r8_basis_clos3_covers_base5 :
    ∀ mask : Fin 256,
      R8Matroid.isIndep (maskToSub8 mask) = true →
      card (maskToSub8 mask) = 5 →
      ∀ i : Fin 8, i.val < 5 → r8Clos3 (maskToSub8 mask) i = true := by
  have h16 : ∀ (hi lo : Fin 16),
      R8Matroid.isIndep (maskToSub8 ⟨hi.val * 16 + lo.val, by omega⟩) = true →
      card (maskToSub8 ⟨hi.val * 16 + lo.val, by omega⟩) = 5 →
      ∀ i : Fin 8, i.val < 5 → r8Clos3 (maskToSub8 ⟨hi.val * 16 + lo.val, by omega⟩) i = true := by
    decide
  intro mask
  have hm : mask = ⟨(mask.val / 16) * 16 + (mask.val % 16), by omega⟩ := by
    apply Fin.ext; dsimp only; omega
  rw [hm]
  exact h16 ⟨mask.val / 16, by omega⟩ ⟨mask.val % 16, by omega⟩

/-- Encode any `Subset 8` as a `Fin 256` mask so `maskToSub8 (sub8ToMask A) = A`. -/
def sub8ToMask (A : Subset 8) : Fin 256 :=
  let v :=
    (if A ⟨0, by decide⟩ then 1 else 0) +
    (if A ⟨1, by decide⟩ then 2 else 0) +
    (if A ⟨2, by decide⟩ then 4 else 0) +
    (if A ⟨3, by decide⟩ then 8 else 0) +
    (if A ⟨4, by decide⟩ then 16 else 0) +
    (if A ⟨5, by decide⟩ then 32 else 0) +
    (if A ⟨6, by decide⟩ then 64 else 0) +
    (if A ⟨7, by decide⟩ then 128 else 0)
  ⟨v, by
    have h0 : (if A ⟨0, by decide⟩ then 1 else 0) ≤ 1 := by split <;> omega
    have h1 : (if A ⟨1, by decide⟩ then 2 else 0) ≤ 2 := by split <;> omega
    have h2 : (if A ⟨2, by decide⟩ then 4 else 0) ≤ 4 := by split <;> omega
    have h3 : (if A ⟨3, by decide⟩ then 8 else 0) ≤ 8 := by split <;> omega
    have h4 : (if A ⟨4, by decide⟩ then 16 else 0) ≤ 16 := by split <;> omega
    have h5 : (if A ⟨5, by decide⟩ then 32 else 0) ≤ 32 := by split <;> omega
    have h6 : (if A ⟨6, by decide⟩ then 64 else 0) ≤ 64 := by split <;> omega
    have h7 : (if A ⟨7, by decide⟩ then 128 else 0) ≤ 128 := by split <;> omega
    omega⟩

theorem maskToSub8_sub8ToMask (A : Subset 8) : maskToSub8 (sub8ToMask A) = A := by
  have aux : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (k : Fin 8),
      let v := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
               (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
               (if b6 then 64 else 0) + (if b7 then 128 else 0)
      (((v >>> k.val) % 2) == 1) =
        match k.val with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
        | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
    decide
  apply subset_ext; intro k
  have h := aux (A ⟨0, by decide⟩) (A ⟨1, by decide⟩) (A ⟨2, by decide⟩) (A ⟨3, by decide⟩)
                (A ⟨4, by decide⟩) (A ⟨5, by decide⟩) (A ⟨6, by decide⟩) (A ⟨7, by decide⟩) k
  change (((sub8ToMask A).val >>> k.val) % 2 == 1) = A k
  have hval : (sub8ToMask A).val =
      (if A ⟨0, by decide⟩ then 1 else 0) + (if A ⟨1, by decide⟩ then 2 else 0) +
      (if A ⟨2, by decide⟩ then 4 else 0) + (if A ⟨3, by decide⟩ then 8 else 0) +
      (if A ⟨4, by decide⟩ then 16 else 0) + (if A ⟨5, by decide⟩ then 32 else 0) +
      (if A ⟨6, by decide⟩ then 64 else 0) + (if A ⟨7, by decide⟩ then 128 else 0) := rfl
  rw [hval, h]
  rcases k with ⟨kv, hkv⟩
  have hc : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 ∨ kv = 6 ∨ kv = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Helper: every subset `A` of a matroid `N` contains an independent subset `I ⊆ A` with `card I = N.rk A`. -/
theorem exists_indep_sub_of_rk {m : Nat} (N : FinMatroid m) (A : Subset m) :
    ∃ I : Subset m, sub I A ∧ N.isIndep I = true ∧ card I = N.rk A := by
  have aux : ∀ (k : Nat) (X : Subset m), card X = k →
      ∃ I : Subset m, sub I X ∧ N.isIndep I = true ∧ card I = N.rk X := by
    intro k; induction k with
    | zero =>
      intro X hk; have hXe := card_eq_zero_iff.mp hk; rw [hXe]
      exact ⟨emptySet, sub_refl _, by unfold FinMatroid.isIndep; rw [rk_empty, card_empty]; rfl, by rw [rk_empty, card_empty]⟩
    | succ d ih =>
      intro X hk
      by_cases hind : N.isIndep X = true
      · exact ⟨X, sub_refl X, hind, ((isIndep_iff N X).mp hind).symm⟩
      · -- X is dependent (N.rk X < card X) ⇒ ∃ e ∈ X with N.rk (erase X e) = N.rk X!
        have hlt : N.rk X < card X := by
          have hle := N.rk_le_card X
          have hne : N.rk X ≠ card X := fun h => hind ((isIndep_iff N X).mpr h)
          omega
        -- Find e ∈ X with N.rk (erase X e) = N.rk X (if every e dropped rank, then by induction on X... wait:
        -- simpler: pick ANY e ∈ X; let I ⊆ erase X e be maximal indep in erase X e!
        -- Either N.rk (erase X e) = N.rk X (done!), or N.rk (erase X e) + 1 = N.rk X,
        -- in which case ins e I ⊆ X has card = N.rk X and rank = N.rk X!)
        obtain ⟨e, heX, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := X) (by rw [card_empty, hk]; omega)
        have hcd : card (erase X e) = d := by have := card_erase_of_true heX; omega
        obtain ⟨I, hIsub, hIind, hIcard⟩ := ih (erase X e) hcd
        have hge := N.rk_mono (erase X e) X (erase_sub X e)
        have hle := rk_ins_le N e (erase X e); rw [ins_erase_eq heX] at hle
        by_cases heq : N.rk (erase X e) = N.rk X
        · exact ⟨I, sub_trans hIsub (erase_sub X e), hIind, by omega⟩
        · have hstep : N.rk X = N.rk (erase X e) + 1 := by omega
          have he_notI : I e = false := by
            cases h : I e; rfl; exfalso; have := hIsub e h; unfold erase at this; simp at this
          have hI_rk : N.rk I = N.rk (erase X e) := by rw [(isIndep_iff N I).mp hIind, hIcard]
          -- Show N.rk (ins e I) = N.rk I + 1 (if N.rk (ins e I) = N.rk I, then e ∈ cl N I ⊆ cl N (erase X e), contradicting hstep!)
          have hrk_ins : N.rk (ins e I) = N.rk I + 1 := by
            have h1 := rk_ins_le N e I; have h2 := N.rk_mono I (ins e I) (sub_ins e I)
            by_cases heq' : N.rk (ins e I) = N.rk I
            · exfalso
              have hclI : cl N I e = true := decide_eq_true heq'
              have hclX : cl N (erase X e) e = true := cl_mono N hIsub e hclI
              have hcl' := of_decide_eq_true hclX; rw [ins_erase_eq heX] at hcl'; omega
            · omega
          have hind' : N.isIndep (ins e I) = true := (isIndep_iff N _).mpr (by rw [hrk_ins, card_ins_of_false he_notI, hI_rk, hIcard])
          have hsub' : sub (ins e I) X := fun z hz => by
            unfold ins at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
            · rw [of_decide_eq_true h1]; exact heX
            · exact erase_sub X e z (hIsub z h2)
          exact ⟨ins e I, hsub', hind', by rw [card_ins_of_false he_notI, hIcard, hstep]⟩
  exact aux (card A) A rfl

/-- Helper: extend any independent set `I` of `R` to a basis `J ⊇ I` of `R` (`card J = R.rank`, `R.isIndep J = true`). -/
theorem exists_basis_superset {m : Nat} (R : FinMatroid m) {I : Subset m} (hI : R.isIndep I = true) :
    ∃ J : Subset m, sub I J ∧ R.isIndep J = true ∧ card J = R.rank := by
  have aux : ∀ (k : Nat) (X : Subset m), R.rank - card X = k → R.isIndep X = true →
      ∃ J : Subset m, sub X J ∧ R.isIndep J = true ∧ card J = R.rank := by
    intro k; induction k with
    | zero =>
      intro X hk hX
      have hle : card X ≤ R.rank := by rw [← (isIndep_iff R X).mp hX]; exact rk_le_rank R X
      exact ⟨X, sub_refl X, hX, by omega⟩
    | succ d ih =>
      intro X hk hX
      have hlt : R.rk X < R.rk fullSet := by
        rw [(isIndep_iff R X).mp hX]; unfold FinMatroid.rank at hk; omega
      -- There exists e ∈ fullSet with e ∉ cl R X (else fullSet ⊆ cl R X ⇒ R.rk fullSet ≤ R.rk X)!
      have hex : ∃ e : Fin m, cl R X e = false := Classical.byContradiction fun hno => by
        have hsub : sub fullSet (cl R X) := fun z _ => by
          cases hc : cl R X z; exact absurd ⟨z, hc⟩ hno; rfl
        have hle := R.rk_mono fullSet (cl R X) hsub
        rw [rk_cl R X] at hle; omega
      obtain ⟨e, he_ncl⟩ := hex
      have he_notX : X e = false := by
        cases h : X e; rfl; exfalso; have := sub_cl R X e h; rw [he_ncl] at this; exact Bool.noConfusion this
      have hrk_ins : R.rk (ins e X) = card X + 1 := by
        have h1 := rk_ins_le R e X; have h2 := R.rk_mono X (ins e X) (sub_ins e X)
        have hXrk := (isIndep_iff R X).mp hX
        have hne : R.rk (ins e X) ≠ R.rk X := fun heq => by
          have : cl R X e = true := decide_eq_true heq; rw [he_ncl] at this; exact Bool.noConfusion this
        omega
      have hind' : R.isIndep (ins e X) = true := (isIndep_iff R _).mpr (by rw [hrk_ins, card_ins_of_false he_notX])
      obtain ⟨J, hXJ, hJind, hJcard⟩ := ih (ins e X) (by rw [card_ins_of_false he_notX]; omega) hind'
      exact ⟨J, sub_trans (sub_ins e X) hXJ, hJind, hJcard⟩
  exact aux (R.rank - card I) I rfl hI

/-- **Exact `R_8` Obstruction Theorem (`hasMarkedR8_of_obstructed_triple`)**:
    If a dead `d_S = 2` triple `S = {i0 < i1 < i2}` has `L_S = ∅`, `numLoopless2Circs (stratumK M B S) = 4`,
    and ALL THREE mixed monomials `mixMono i0 i1, mixMono i0 i2, mixMono i1 i2` are forbidden (`isForbM`),
    then `HasMarkedR8 M B` holds! -/
theorem hasMarkedR8_of_obstructed_triple {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hS3 : card S = 3)
    (hdeadS : isDeadB M B S = true) (hd2 : stratumDeg M B S = 2)
    (hL0 : card (loopSetS M B S) = 0)
    (hnum4 : numLoopless2Circs (stratumK M B S) = 4)
    {i0 i1 i2 : Fin n} (hsort : sortedElems M B S = [i0, i1, i2])
    (hm01 : isForbM M B S (mixMono i0 i1))
    (hm02 : isForbM M B S (mixMono i0 i2))
    (hm12 : isForbM M B S (mixMono i1 i2)) :
    HasMarkedR8 M B := by
  have ⟨hPS_eq, hU_eq, _, _⟩ := tripleD2_geometry M hr hB hSB hS3 hdeadS hd2
  have ⟨hnf0, hnf1, hnf2⟩ := (tripleD2_forb1_bound M hr hB hSB hS3 hdeadS hd2 hsort).1 hL0
  have hs := isSortedLt_sortedElems M B S; rw [hsort] at hs
  have h01 : ltE M B i0 i1 = true := hs.1 i1 List.mem_cons_self
  have h12 : ltE M B i1 i2 = true := hs.2.1 i2 List.mem_cons_self
  have h02 : ltE M B i0 i2 = true := ltE_trans M B h01 h12
  have hne01 : i0 ≠ i1 := fun h => by subst h; rw [ltE_irrefl] at h01; exact Bool.noConfusion h01
  have hne02 : i0 ≠ i2 := fun h => by subst h; rw [ltE_irrefl] at h02; exact Bool.noConfusion h02
  have hne12 : i1 ≠ i2 := fun h => by subst h; rw [ltE_irrefl] at h12; exact Bool.noConfusion h12
  have hSi0 : S i0 = true := (mem_sortedElems_iff M B S i0).mp (by rw [hsort]; exact List.mem_cons_self)
  have hSi1 : S i1 = true := (mem_sortedElems_iff M B S i1).mp (by rw [hsort]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hSi2 : S i2 = true := (mem_sortedElems_iff M B S i2).mp (by rw [hsort]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  -- Apply Fact 6 to all three mixed monomials!
  have ⟨ha0_1, ha1_1, b0, b1, hA0, hA1, hb0B, hb1B, hne_b0b1, hrk01, hrk01_0, hrk01_1⟩ :=
    tripleD2_fact6 M hr hB hSB hS3 hdeadS hd2 hSi0 hSi1 h01 hne01 hnf0 hnf1 hm01
  have ⟨_, ha2_1, b0', b2, hA0', hA2, _, hb2B, hne_b0'b2, hrk02, hrk02_0, hrk02_2⟩ :=
    tripleD2_fact6 M hr hB hSB hS3 hdeadS hd2 hSi0 hSi2 h02 hne02 hnf0 hnf2 hm02
  have ⟨_, _, b1', b2', hA1', hA2', _, _, _, hrk12, hrk12_1, hrk12_2⟩ :=
    tripleD2_fact6 M hr hB hSB hS3 hdeadS hd2 hSi1 hSi2 h12 hne12 hnf1 hnf2 hm12
  have hb0_eq : b0' = b0 := by have := congrFun (hA0'.symm.trans hA0) b0'; unfold sing at this; simp at this; exact this
  have hb1_eq : b1' = b1 := by have := congrFun (hA1'.symm.trans hA1) b1'; unfold sing at this; simp at this; exact this
  have hb2_eq : b2' = b2 := by have := congrFun (hA2'.symm.trans hA2) b2'; unfold sing at this; simp at this; exact this
  subst b0' b1' b2'
  have hne_b1b2 : b1 ≠ b2 := fun heq => by
    subst heq; have hd := compA_disj M hr hB hSB hS3 hdeadS hd2 hSi1 hSi2 hne12
    have := congrFun hd b1; unfold inter emptySet at this; rw [hA1, hA2] at this; unfold sing at this; simp at this
  -- Extract the remaining 2 basis elements b3, b4 ∈ B \ {b0, b1, b2}!
  let B012 := ins b0 (union (sing b1) (sing b2))
  have hc012 : card B012 = 3 := by
    have hc12 : card (union (sing b1) (sing b2)) = 2 := by
      have hi : inter (sing b1) (sing b2) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = b1; subst h; simp [hne_b1b2]; simp [h]
      have := card_union_add_card_inter (sing b1) (sing b2); rw [hi, card_empty, card_sing, card_sing] at this; omega
    rw [card_ins_of_false (by unfold union sing; simp [hne_b0b1, hne_b0'b2]), hc12]
  obtain ⟨b3, hb3B, hb3_not⟩ := exists_mem_sdiff_of_card_lt (A := B012) (B := B) (by rw [hB.2, hr, hc012]; omega)
  have hne_b30 : b3 ≠ b0 := fun h => by subst h; unfold B012 ins at hb3_not; simp at hb3_not
  have hne_b31 : b3 ≠ b1 := fun h => by subst h; unfold B012 ins union sing at hb3_not; simp at hb3_not
  have hne_b32 : b3 ≠ b2 := fun h => by subst h; unfold B012 ins union sing at hb3_not; simp at hb3_not
  obtain ⟨b4, hb4B, hb4_not⟩ := exists_mem_sdiff_of_card_lt (A := ins b3 B012) (B := B) (by rw [hB.2, hr, card_ins_of_false hb3_not, hc012]; omega)
  have hne_b43 : b4 ≠ b3 := fun h => by subst h; unfold ins at hb4_not; simp at hb4_not
  have hne_b40 : b4 ≠ b0 := fun h => by subst h; unfold B012 ins at hb4_not; simp at hb4_not
  have hne_b41 : b4 ≠ b1 := fun h => by subst h; unfold B012 ins union sing at hb4_not; simp at hb4_not
  have hne_b42 : b4 ≠ b2 := fun h => by subst h; unfold B012 ins union sing at hb4_not; simp at hb4_not
  -- Show nonloops K = B and {b0, b1}, {b0, b2} are loopless 2-circuits of K, so {b3, b4} MUST be a loopless 2-circuit of K!
  let K := stratumK M B S
  have ⟨hKrk, _, hKcol⟩ := stratumK_rank_and_coloopless M hB hSB hdeadS
  have hKrk2 : K.rank = 2 := hd2
  have hS_sub_A : sub S (stratumA M B S) := fun z hz => by unfold stratumA union; simp [hz]
  have hB_sub_A : sub B (stratumA M B S) := fun z hz => by unfold stratumA union; rw [hPS_eq]; simp [hz]
  have hS_rk : M.rk S = 3 := by rw [(isIndep_iff M S).mp (by rw [← hU_eq]; exact hdeadS), hS3]
  have hK_rk_eq : ∀ X : Subset n, sub X B → K.rk X = M.rk (union X S) - 3 := by
    intro X hXB; unfold K stratumK
    change (restrictSub M (stratumA M B S)).rk (union X (privUnion M B S)) -
           (restrictSub M (stratumA M B S)).rk (privUnion M B S) = _
    rw [restrictSub_rk, restrictSub_rk, hU_eq]
    have hi1 : inter S (stratumA M B S) = S := by apply subset_ext; intro z; unfold inter; cases h : S z; rfl; simp [hS_sub_A z h]
    have hi2 : inter (union X S) (stratumA M B S) = union X S := by
      apply subset_ext; intro z; unfold inter union; cases hX : X z
      · cases hS : S z; rfl; simp [hS_sub_A z hS]
      · simp [hB_sub_A z (hXB z hX)]
    rw [hi1, hi2, hS_rk]
  have h2c := (tripleD2_forb2_to_loopless2Circ M hr hB hSB hS3 hdeadS hd2 (by omega) hsort).1
  have hc_01 : isLoopless2Circ K (union (sing b0) (sing b1)) = true := by
    apply h2c (union (sing i0) (sing i1)) b0 b1
    · intro z hz; unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption
    · exact hb0B
    · exact hb1B
    · exact hne_b0b1
    · have hc2 : card (union (sing i0) (sing i1)) = 2 := by
        have hi : inter (sing i0) (sing i1) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = i0; subst h; simp [hne01]; simp [h]
        have := card_union_add_card_inter (sing i0) (sing i1); rw [hi, card_empty, card_sing, card_sing] at this; omega
      rw [hc2]; exact hrk01
    · have hc2 : card (union (sing i0) (sing i1)) = 2 := by
        have hi : inter (sing i0) (sing i1) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = i0; subst h; simp [hne01]; simp [h]
        have := card_union_add_card_inter (sing i0) (sing i1); rw [hi, card_empty, card_sing, card_sing] at this; omega
      rw [hc2]; exact hrk01_0
    · have hc2 : card (union (sing i0) (sing i1)) = 2 := by
        have hi : inter (sing i0) (sing i1) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = i0; subst h; simp [hne01]; simp [h]
        have := card_union_add_card_inter (sing i0) (sing i1); rw [hi, card_empty, card_sing, card_sing] at this; omega
      rw [hc2]; exact hrk01_1
  have hc_02 : isLoopless2Circ K (union (sing b0) (sing b2)) = true := by
    apply h2c (union (sing i0) (sing i2)) b0 b2
    · intro z hz; unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption
    · exact hb0B
    · exact hb2B
    · exact hne_b0'b2
    · have hc2 : card (union (sing i0) (sing i2)) = 2 := by
        have hi : inter (sing i0) (sing i2) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = i0; subst h; simp [hne02]; simp [h]
        have := card_union_add_card_inter (sing i0) (sing i2); rw [hi, card_empty, card_sing, card_sing] at this; omega
      rw [hc2]; exact hrk02
    · have hc2 : card (union (sing i0) (sing i2)) = 2 := by
        have hi : inter (sing i0) (sing i2) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = i0; subst h; simp [hne02]; simp [h]
        have := card_union_add_card_inter (sing i0) (sing i2); rw [hi, card_empty, card_sing, card_sing] at this; omega
      rw [hc2]; exact hrk02_0
    · have hc2 : card (union (sing i0) (sing i2)) = 2 := by
        have hi : inter (sing i0) (sing i2) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = i0; subst h; simp [hne02]; simp [h]
        have := card_union_add_card_inter (sing i0) (sing i2); rw [hi, card_empty, card_sing, card_sing] at this; omega
      rw [hc2]; exact hrk02_2
  have hnl_eq_B : nonloops K = B := by
    have hLemp := card_eq_zero_iff.mp hL0
    apply subset_ext; intro z
    cases hzB : B z
    · cases h : nonloops K z; rfl; exfalso
      have hloop : IsLoop K z := by
        unfold IsLoop K stratumK
        change (restrictSub M (stratumA M B S)).rk (union (sing z) (privUnion M B S)) -
               (restrictSub M (stratumA M B S)).rk (privUnion M B S) = 0
        rw [restrictSub_rk, restrictSub_rk, hU_eq]
        have hi1 : inter S (stratumA M B S) = S := by apply subset_ext; intro u; unfold inter; cases hu : S u; rfl; simp [hS_sub_A u hu]
        have hi2 : inter (union (sing z) S) (stratumA M B S) = S := by
          apply subset_ext; intro u; unfold inter union sing
          by_cases huz : u = z
          · subst huz; simp only [decide_true, Bool.true_or, Bool.true_and]
            cases hSu : S u; unfold stratumA union; rw [hPS_eq]; simp [hSu, hzB]; simp [hS_sub_A u hSu]
          · simp only [decide_eq_false huz, Bool.false_or]; cases hSu : S u; simp; simp [hS_sub_A u hSu]
        rw [hi1, hi2]; omega
      exact (mem_nonloops_iff K z).mp h hloop
    · apply (mem_nonloops_iff K z).mpr; unfold IsLoop
      rw [hK_rk_eq (sing z) (fun u hu => by unfold sing at hu; rw [of_decide_eq_true hu]; exact hzB)]
      have hznS : S z = false := by cases h : S z; rfl; exfalso; have := compl_to_false (hSB z h); rw [hzB] at this; exact Bool.noConfusion this
      have hcl_f : cl M S z = false := by
        cases hc : cl M S z; rfl; exfalso
        have : loopSetS M B S z = true := by unfold loopSetS sdiff; rw [hPS_eq, hU_eq]; simp [hzB, hznS, hc]
        rw [hLemp] at this; exact Bool.noConfusion this
      have heq : union (sing z) S = ins z S := by apply subset_ext; intro u; unfold union sing ins; rfl
      rw [heq]; have hge := M.rk_mono S (ins z S) (sub_ins z S)
      have hne : M.rk (ins z S) ≠ 3 := fun he => by have : cl M S z = true := decide_eq_true (by rw [he, hS_rk]); rw [hcl_f] at this; exact Bool.noConfusion this
      omega
  have hKrk_b3b4 : K.rk (union (sing b3) (sing b4)) = 1 := by
    have h1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc_01).2
    have h2 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc_02).2
    exact (rank2_coloopless_3class_props K hKrk2 hKcol
      (by rw [hnl_eq_B]; exact hb0B) (by rw [hnl_eq_B]; exact hb1B) (by rw [hnl_eq_B]; exact hb2B)
      hne_b0b1 hne_b0'b2 hne_b1b2 h1 h2).2
      b3 b4 (by rw [hnl_eq_B]; exact hb3B) (by rw [hnl_eq_B]; exact hb4B)
      hne_b30 hne_b31 hne_b32 hne_b40 hne_b41 hne_b42 hne_b43.symm (by rw [hnl_eq_B, hB.2, hr]) hnum4
  have hrk_b3b4S : M.rk (union (union (sing b3) (sing b4)) S) = 4 := by
    have hsub : sub (union (sing b3) (sing b4)) B := fun z hz => by
      unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption
    have := hK_rk_eq _ hsub; rw [hKrk_b3b4] at this
    have hge := M.rk_mono S (union (union (sing b3) (sing b4)) S) (fun z hz => by unfold union; simp [hz])
    omega
  -- Construct f : Fin 8 → Fin n mapping [0..7] ↦ [b3, b4, b2, b1, b0, i0, i1, i2]!
  let f : Fin 8 → Fin n := fun k =>
    match k.val with
    | 0 => b3
    | 1 => b4
    | 2 => b2
    | 3 => b1
    | 4 => b0
    | 5 => i0
    | 6 => i1
    | _ => i2
  have hfB : ∀ k : Fin 8, B (f k) = decide (k.val < 5) := by
    intro ⟨k, hk⟩
    have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb3B
    · exact hb4B
    · exact hb2B
    · exact hb1B
    · exact hb0B
    · exact compl_to_false (hSB i0 hSi0)
    · exact compl_to_false (hSB i1 hSi1)
    · exact compl_to_false (hSB i2 hSi2)
  have hfinj : ∀ j k : Fin 8, f j = f k → j = k := by
    intro ⟨j, hj⟩ ⟨k, hk⟩ heq
    have hBj : B (f ⟨j, hj⟩) = decide (j < 5) := hfB ⟨j, hj⟩
    have hBk : B (f ⟨k, hk⟩) = decide (k < 5) := hfB ⟨k, hk⟩
    have hc1 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    have hc2 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hc1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | (exfalso; exact hne_b43.symm heq) | (exfalso; exact hne_b43 heq)
      | (exfalso; exact hne_b32 heq) | (exfalso; exact hne_b32.symm heq)
      | (exfalso; exact hne_b31 heq) | (exfalso; exact hne_b31.symm heq)
      | (exfalso; exact hne_b30 heq) | (exfalso; exact hne_b30.symm heq)
      | (exfalso; exact hne_b42 heq) | (exfalso; exact hne_b42.symm heq)
      | (exfalso; exact hne_b41 heq) | (exfalso; exact hne_b41.symm heq)
      | (exfalso; exact hne_b40 heq) | (exfalso; exact hne_b40.symm heq)
      | (exfalso; exact hne_b1b2.symm heq) | (exfalso; exact hne_b1b2 heq)
      | (exfalso; exact hne_b0'b2.symm heq) | (exfalso; exact hne_b0'b2 heq)
      | (exfalso; exact hne_b0b1.symm heq) | (exfalso; exact hne_b0b1 heq)
      | (exfalso; exact hne01 heq) | (exfalso; exact hne01.symm heq)
      | (exfalso; exact hne02 heq) | (exfalso; exact hne02.symm heq)
      | (exfalso; exact hne12 heq) | (exfalso; exact hne12.symm heq)
      | (exfalso; rw [heq] at hBj; rw [hBk] at hBj; exact Bool.noConfusion hBj)
  -- Show pullback f M = R8Matroid!
  refine ⟨f, hfinj, hfB, ?_⟩
  let N := pullback f M
  have hB_img : imgSubset f (fun k : Fin 8 => decide (k.val < 5)) = B := by
    have hsub : sub (imgSubset f (fun k : Fin 8 => decide (k.val < 5))) B := by
      intro z hz; unfold imgSubset at hz; rw [List.any_eq_true] at hz
      obtain ⟨k, _, h1⟩ := hz; have ⟨hk5, hzk⟩ := (Bool.and_eq_true _ _).mp h1
      rw [← of_decide_eq_true hzk]; exact (hfB k).trans hk5
    have hBsub5 : B = ins b4 (ins b3 B012) := by
      have hsub' : sub (ins b4 (ins b3 B012)) B := fun z hz => by
        unfold ins B012 union sing at hz
        rcases (Bool.or_eq_true _ _).mp hz with h | h
        · rw [of_decide_eq_true h]; exact hb4B
        · rcases (Bool.or_eq_true _ _).mp h with h | h
          · rw [of_decide_eq_true h]; exact hb3B
          · rcases (Bool.or_eq_true _ _).mp h with h | h
            · rw [of_decide_eq_true h]; exact hb0B
            · rcases (Bool.or_eq_true _ _).mp h with h | h
              · rw [of_decide_eq_true h]; exact hb1B
              · rw [of_decide_eq_true h]; exact hb2B
      exact (eq_of_sub_of_card_eq hsub' (by rw [card_ins_of_false hb4_not, card_ins_of_false hb3_not, hc012, hB.2, hr])).symm
    apply subset_ext; intro z
    cases h : imgSubset f (fun k : Fin 8 => decide (k.val < 5)) z
    · symm; cases hzB : B z; rfl; exfalso
      rw [hBsub5] at hzB; unfold ins B012 union sing at hzB
      have hmk : ∀ k : Fin 8, k.val < 5 → z = f k → False := fun k hk hzk => by
        have : imgSubset f (fun k : Fin 8 => decide (k.val < 5)) z = true := by
          unfold imgSubset; rw [List.any_eq_true]; exact ⟨k, List.mem_finRange k, by simp [hk, hzk]⟩
        rw [h] at this; exact Bool.noConfusion this
      rcases (Bool.or_eq_true _ _).mp hzB with h1 | h1
      · exact hmk ⟨1, by decide⟩ (by decide) (of_decide_eq_true h1)
      · rcases (Bool.or_eq_true _ _).mp h1 with h2 | h2
        · exact hmk ⟨0, by decide⟩ (by decide) (of_decide_eq_true h2)
        · rcases (Bool.or_eq_true _ _).mp h2 with h3 | h3
          · exact hmk ⟨4, by decide⟩ (by decide) (of_decide_eq_true h3)
          · rcases (Bool.or_eq_true _ _).mp h3 with h4 | h4
            · exact hmk ⟨3, by decide⟩ (by decide) (of_decide_eq_true h4)
            · exact hmk ⟨2, by decide⟩ (by decide) (of_decide_eq_true h4)
    · symm; exact hsub z h
  -- Helper: imgSubset f of explicit Fin 8 lists!
  have himg_eq : ∀ (A : Subset 8) (T : Subset n),
      (∀ k : Fin 8, A k = true → T (f k) = true) →
      (∀ z : Fin n, T z = true → ∃ k : Fin 8, A k = true ∧ z = f k) →
      imgSubset f A = T := by
    intro A T h1 h2; apply subset_ext; intro z; unfold imgSubset
    cases hTz : T z
    · rw [List.any_eq_false]; intro k _; cases hAk : A k; simp
      simp only [Bool.true_and]; intro hzk; rw [← of_decide_eq_true hzk] at hTz
      rw [h1 k hAk] at hTz; exact Bool.noConfusion hTz
    · rw [List.any_eq_true]; obtain ⟨k, hAk, hzk⟩ := h2 z hTz
      exact ⟨k, List.mem_finRange k, by simp [hAk, hzk]⟩
  -- Fundamental supports in terms of b3, b4, b2, b1, b0!
  have hB_eq5 : B = ins b4 (ins b3 B012) := by
    have hsub' : sub (ins b4 (ins b3 B012)) B := fun z hz => by
      unfold ins B012 union sing at hz
      rcases (Bool.or_eq_true _ _).mp hz with h | h; rw [of_decide_eq_true h]; exact hb4B
      rcases (Bool.or_eq_true _ _).mp h with h | h; rw [of_decide_eq_true h]; exact hb3B
      rcases (Bool.or_eq_true _ _).mp h with h | h; rw [of_decide_eq_true h]; exact hb0B
      rcases (Bool.or_eq_true _ _).mp h with h | h; rw [of_decide_eq_true h]; exact hb1B
      rw [of_decide_eq_true h]; exact hb2B
    exact (eq_of_sub_of_card_eq hsub' (by rw [card_ins_of_false hb4_not, card_ins_of_false hb3_not, hc012, hB.2, hr])).symm
  have hP_of_A : ∀ (x bx : Fin n), compA M B x = sing bx → fundSupp M B x = erase B bx := by
    intro x bx hAx; apply subset_ext; intro z; unfold erase
    have h1 := congrFun hAx z; unfold compA sdiff sing at h1
    cases hzB : B z
    · unfold fundSupp; simp [hzB]
    · by_cases hzb : z = bx
      · subst z; simp only [decide_true] at h1; simp only [Bool.true_and, decide_true, Bool.not_true]
        cases hp : fundSupp M B x bx; rfl; simp [hzB, hp] at h1
      · simp only [decide_eq_false hzb] at h1; simp only [Bool.true_and, decide_eq_false hzb, Bool.not_false]
        cases hp : fundSupp M B x z; simp [hzB, hp] at h1; rfl
  -- Prove N.rk on the 7 circuits of R_8!
  let mkSub8 : List (Fin 8) → Subset 8 := fun l k => l.any (fun j => decide (k = j))
  let C1 := mkSub8 [⟨0,by decide⟩, ⟨1,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩, ⟨5,by decide⟩]
  let C2 := mkSub8 [⟨0,by decide⟩, ⟨1,by decide⟩, ⟨2,by decide⟩, ⟨4,by decide⟩, ⟨6,by decide⟩]
  let C3 := mkSub8 [⟨0,by decide⟩, ⟨1,by decide⟩, ⟨3,by decide⟩, ⟨4,by decide⟩, ⟨7,by decide⟩]
  let C4 := mkSub8 [⟨3,by decide⟩, ⟨4,by decide⟩, ⟨5,by decide⟩, ⟨6,by decide⟩]
  let C5 := mkSub8 [⟨2,by decide⟩, ⟨4,by decide⟩, ⟨5,by decide⟩, ⟨7,by decide⟩]
  let C6 := mkSub8 [⟨2,by decide⟩, ⟨3,by decide⟩, ⟨6,by decide⟩, ⟨7,by decide⟩]
  let C7 := mkSub8 [⟨0,by decide⟩, ⟨1,by decide⟩, ⟨5,by decide⟩, ⟨6,by decide⟩, ⟨7,by decide⟩]
  have hC1_img : imgSubset f C1 = fundCirc M B i0 := by
    apply himg_eq
    · intro k hk; unfold fundCirc ins; rw [hP_of_A i0 b0 hA0]; unfold erase
      have hc : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 5 := by
        revert k hk; decide
      rcases hc with h | h | h | h | h
      · have : k = ⟨0, by decide⟩ := Fin.ext h; subst this; dsimp only [f]; simp [hb3B, hne_b30]
      · have : k = ⟨1, by decide⟩ := Fin.ext h; subst this; dsimp only [f]; simp [hb4B, hne_b40]
      · have : k = ⟨2, by decide⟩ := Fin.ext h; subst this; dsimp only [f]; simp [hb2B, hne_b0'b2.symm]
      · have : k = ⟨3, by decide⟩ := Fin.ext h; subst this; dsimp only [f]; simp [hb1B, hne_b0b1.symm]
      · have : k = ⟨5, by decide⟩ := Fin.ext h; subst this; dsimp only [f]; simp
    · intro z hz; unfold fundCirc ins at hz; rw [hP_of_A i0 b0 hA0] at hz; unfold erase at hz
      rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
      · exact ⟨⟨5, by decide⟩, by decide, of_decide_eq_true h1⟩
      · have ⟨hzB, hzn0⟩ := (Bool.and_eq_true _ _).mp h2
        rw [hB_eq5] at hzB; unfold ins B012 union sing at hzB
        rcases (Bool.or_eq_true _ _).mp hzB with h | h
        · exact ⟨⟨1, by decide⟩, by decide, of_decide_eq_true h⟩
        · rcases (Bool.or_eq_true _ _).mp h with h | h
          · exact ⟨⟨0, by decide⟩, by decide, of_decide_eq_true h⟩
          · rcases (Bool.or_eq_true _ _).mp h with h | h
            · exfalso; rw [of_decide_eq_true h] at hzn0; simp at hzn0
            · rcases (Bool.or_eq_true _ _).mp h with h | h
              · exact ⟨⟨3, by decide⟩, by decide, of_decide_eq_true h⟩
              · exact ⟨⟨2, by decide⟩, by decide, of_decide_eq_true h⟩
  have hC2_img : imgSubset f C2 = fundCirc M B i1 := by
    apply himg_eq
    · intro k hk; unfold fundCirc ins; rw [hP_of_A i1 b1 hA1]; unfold erase
      have hc : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 4 ∨ k.val = 6 := by revert k hk; decide
      rcases hc with h | h | h | h | h
      · have : k = ⟨0, by decide⟩ := Fin.ext h; subst this; dsimp only [f]; simp [hb3B, hne_b31]
      · have : k = ⟨1, by decide⟩ := Fin.ext h; subst this; dsimp only [f]; simp [hb4B, hne_b41]
      · have : k = ⟨2, by decide⟩ := Fin.ext h; subst this; dsimp only [f]; simp [hb2B, hne_b1b2.symm]
      · have : k = ⟨4, by decide⟩ := Fin.ext h; subst this; dsimp only [f]; simp [hb0B, hne_b0b1]
      · have : k = ⟨6, by decide⟩ := Fin.ext h; subst this; dsimp only [f]; simp
    · intro z hz; unfold fundCirc ins at hz; rw [hP_of_A i1 b1 hA1] at hz; unfold erase at hz
      rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
      · exact ⟨⟨6, by decide⟩, by decide, of_decide_eq_true h1⟩
      · have ⟨hzB, hzn1⟩ := (Bool.and_eq_true _ _).mp h2
        rw [hB_eq5] at hzB; unfold ins B012 union sing at hzB
        rcases (Bool.or_eq_true _ _).mp hzB with h | h
        · exact ⟨⟨1, by decide⟩, by decide, of_decide_eq_true h⟩
        · rcases (Bool.or_eq_true _ _).mp h with h | h
          · exact ⟨⟨0, by decide⟩, by decide, of_decide_eq_true h⟩
          · rcases (Bool.or_eq_true _ _).mp h with h | h
            · exact ⟨⟨4, by decide⟩, by decide, of_decide_eq_true h⟩
            · rcases (Bool.or_eq_true _ _).mp h with h | h
              · exfalso; rw [of_decide_eq_true h] at hzn1; simp at hzn1
              · exact ⟨⟨2, by decide⟩, by decide, of_decide_eq_true h⟩
  have hC3_img : imgSubset f C3 = fundCirc M B i2 := by
    apply himg_eq
    · intro k hk; unfold fundCirc ins; rw [hP_of_A i2 b2 hA2]; unfold erase
      have hc : k.val = 0 ∨ k.val = 1 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 7 := by revert k hk; decide
      rcases hc with h | h | h | h | h
      · have : k = ⟨0, by decide⟩ := Fin.ext h; subst this; dsimp only [f]; simp [hb3B, hne_b32]
      · have : k = ⟨1, by decide⟩ := Fin.ext h; subst this; dsimp only [f]; simp [hb4B, hne_b42]
      · have : k = ⟨3, by decide⟩ := Fin.ext h; subst this; dsimp only [f]; simp [hb1B, hne_b1b2]
      · have : k = ⟨4, by decide⟩ := Fin.ext h; subst this; dsimp only [f]; simp [hb0B, hne_b0'b2]
      · have : k = ⟨7, by decide⟩ := Fin.ext h; subst this; dsimp only [f]; simp
    · intro z hz; unfold fundCirc ins at hz; rw [hP_of_A i2 b2 hA2] at hz; unfold erase at hz
      rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
      · exact ⟨⟨7, by decide⟩, by decide, of_decide_eq_true h1⟩
      · have ⟨hzB, hzn2⟩ := (Bool.and_eq_true _ _).mp h2
        rw [hB_eq5] at hzB; unfold ins B012 union sing at hzB
        rcases (Bool.or_eq_true _ _).mp hzB with h | h
        · exact ⟨⟨1, by decide⟩, by decide, of_decide_eq_true h⟩
        · rcases (Bool.or_eq_true _ _).mp h with h | h
          · exact ⟨⟨0, by decide⟩, by decide, of_decide_eq_true h⟩
          · rcases (Bool.or_eq_true _ _).mp h with h | h
            · exact ⟨⟨4, by decide⟩, by decide, of_decide_eq_true h⟩
            · rcases (Bool.or_eq_true _ _).mp h with h | h
              · exact ⟨⟨3, by decide⟩, by decide, of_decide_eq_true h⟩
              · exfalso; rw [of_decide_eq_true h] at hzn2; simp at hzn2
  have hC4_img : imgSubset f C4 = union (union (sing i0) (sing i1)) (union (sing b0) (sing b1)) := by
    apply himg_eq
    · intro k hk; have hc : k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 6 := by revert k hk; decide
      rcases hc with h | h | h | h
      · have : k = ⟨3, by decide⟩ := Fin.ext h; subst this; unfold union sing; dsimp only [f]; simp
      · have : k = ⟨4, by decide⟩ := Fin.ext h; subst this; unfold union sing; dsimp only [f]; simp
      · have : k = ⟨5, by decide⟩ := Fin.ext h; subst this; unfold union sing; dsimp only [f]; simp
      · have : k = ⟨6, by decide⟩ := Fin.ext h; subst this; unfold union sing; dsimp only [f]; simp
    · intro z hz; unfold union sing at hz
      rcases (Bool.or_eq_true _ _).mp hz with h | h
      · rcases (Bool.or_eq_true _ _).mp h with h | h
        · exact ⟨⟨5, by decide⟩, by decide, of_decide_eq_true h⟩
        · exact ⟨⟨6, by decide⟩, by decide, of_decide_eq_true h⟩
      · rcases (Bool.or_eq_true _ _).mp h with h | h
        · exact ⟨⟨4, by decide⟩, by decide, of_decide_eq_true h⟩
        · exact ⟨⟨3, by decide⟩, by decide, of_decide_eq_true h⟩
  have hC5_img : imgSubset f C5 = union (union (sing i0) (sing i2)) (union (sing b0) (sing b2)) := by
    apply himg_eq
    · intro k hk; have hc : k.val = 2 ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 7 := by revert k hk; decide
      rcases hc with h | h | h | h
      · have : k = ⟨2, by decide⟩ := Fin.ext h; subst this; unfold union sing; dsimp only [f]; simp
      · have : k = ⟨4, by decide⟩ := Fin.ext h; subst this; unfold union sing; dsimp only [f]; simp
      · have : k = ⟨5, by decide⟩ := Fin.ext h; subst this; unfold union sing; dsimp only [f]; simp
      · have : k = ⟨7, by decide⟩ := Fin.ext h; subst this; unfold union sing; dsimp only [f]; simp
    · intro z hz; unfold union sing at hz
      rcases (Bool.or_eq_true _ _).mp hz with h | h
      · rcases (Bool.or_eq_true _ _).mp h with h | h
        · exact ⟨⟨5, by decide⟩, by decide, of_decide_eq_true h⟩
        · exact ⟨⟨7, by decide⟩, by decide, of_decide_eq_true h⟩
      · rcases (Bool.or_eq_true _ _).mp h with h | h
        · exact ⟨⟨4, by decide⟩, by decide, of_decide_eq_true h⟩
        · exact ⟨⟨2, by decide⟩, by decide, of_decide_eq_true h⟩
  have hC6_img : imgSubset f C6 = union (union (sing i1) (sing i2)) (union (sing b1) (sing b2)) := by
    apply himg_eq
    · intro k hk; have hc : k.val = 2 ∨ k.val = 3 ∨ k.val = 6 ∨ k.val = 7 := by revert k hk; decide
      rcases hc with h | h | h | h
      · have : k = ⟨2, by decide⟩ := Fin.ext h; subst this; unfold union sing; dsimp only [f]; simp
      · have : k = ⟨3, by decide⟩ := Fin.ext h; subst this; unfold union sing; dsimp only [f]; simp
      · have : k = ⟨6, by decide⟩ := Fin.ext h; subst this; unfold union sing; dsimp only [f]; simp
      · have : k = ⟨7, by decide⟩ := Fin.ext h; subst this; unfold union sing; dsimp only [f]; simp
    · intro z hz; unfold union sing at hz
      rcases (Bool.or_eq_true _ _).mp hz with h | h
      · rcases (Bool.or_eq_true _ _).mp h with h | h
        · exact ⟨⟨6, by decide⟩, by decide, of_decide_eq_true h⟩
        · exact ⟨⟨7, by decide⟩, by decide, of_decide_eq_true h⟩
      · rcases (Bool.or_eq_true _ _).mp h with h | h
        · exact ⟨⟨3, by decide⟩, by decide, of_decide_eq_true h⟩
        · exact ⟨⟨2, by decide⟩, by decide, of_decide_eq_true h⟩
  have hS_eq3 : S = ins i0 (ins i1 (sing i2)) := by
    have ⟨j0, j1, j2, hs', _, _, _, _, _, _, hSeq⟩ := sortedElems_triple M B S hS3
    rw [hsort] at hs'; injection hs' with e0 r1; injection r1 with e1 r2; injection r2 with e2 _
    subst e0 e1 e2; exact hSeq
  have hC7_img : imgSubset f C7 = union (union (sing b3) (sing b4)) S := by
    apply himg_eq
    · intro k hk; have hc : k.val = 0 ∨ k.val = 1 ∨ k.val = 5 ∨ k.val = 6 ∨ k.val = 7 := by revert k hk; decide
      rcases hc with h | h | h | h | h
      · have : k = ⟨0, by decide⟩ := Fin.ext h; subst this; unfold union sing; dsimp only [f]; simp
      · have : k = ⟨1, by decide⟩ := Fin.ext h; subst this; unfold union sing; dsimp only [f]; simp
      · have : k = ⟨5, by decide⟩ := Fin.ext h; subst this; unfold union; dsimp only [f]; simp [hSi0]
      · have : k = ⟨6, by decide⟩ := Fin.ext h; subst this; unfold union; dsimp only [f]; simp [hSi1]
      · have : k = ⟨7, by decide⟩ := Fin.ext h; subst this; unfold union; dsimp only [f]; simp [hSi2]
    · intro z hz; unfold union sing at hz
      rcases (Bool.or_eq_true _ _).mp hz with h | h
      · rcases (Bool.or_eq_true _ _).mp h with h | h
        · exact ⟨⟨0, by decide⟩, by decide, of_decide_eq_true h⟩
        · exact ⟨⟨1, by decide⟩, by decide, of_decide_eq_true h⟩
      · rw [hS_eq3] at h; unfold ins sing at h
        rcases (Bool.or_eq_true _ _).mp h with h | h
        · exact ⟨⟨5, by decide⟩, by decide, of_decide_eq_true h⟩
        · rcases (Bool.or_eq_true _ _).mp h with h | h
          · exact ⟨⟨6, by decide⟩, by decide, of_decide_eq_true h⟩
          · exact ⟨⟨7, by decide⟩, by decide, of_decide_eq_true h⟩
  -- Helper: N.isIndep A = false for each of C1..C7!
  have hdep_C : N.isIndep C1 = false ∧ N.isIndep C2 = false ∧ N.isIndep C3 = false ∧
      N.isIndep C4 = false ∧ N.isIndep C5 = false ∧ N.isIndep C6 = false ∧ N.isIndep C7 = false := by
    have hdep_of_lt : ∀ C : Subset 8, N.rk C < card C → N.isIndep C = false := fun C hlt => by
      cases hi : N.isIndep C; rfl; exfalso; have := (isIndep_iff N C).mp hi; omega
    have hcirc_lt : ∀ (x : Fin n) (C : Subset 8), S x = true → imgSubset f C = fundCirc M B x → card C = 5 → N.rk C < card C := by
      intro x C hSx himg hc5
      have hc_ind := (fundCirc_isCircuit M hB (compl_to_false (hSB x hSx))).1.1
      have hcard_fc : card (fundCirc M B x) = 5 := by
        have hP4 : card (fundSupp M B x) = 4 := by
          have ⟨hall, _, _, _, _, _⟩ := compA_card_props M hr hB hSB hS3 hdeadS hd2 hsort
          have hxmem : x ∈ sortedElems M B S := (mem_sortedElems_iff M B S x).mpr hSx
          rw [hsort] at hxmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxmem
          have hs := (hall x hSx).1
          rcases hxmem with rfl | rfl | rfl <;> omega
        unfold fundCirc; rw [card_ins_of_false (by unfold fundSupp; simp [compl_to_false (hSB x hSx)]), hP4]
      change M.rk (imgSubset f C) < card C; rw [himg, hc5]
      have hle := M.rk_le_card (fundCirc M B x)
      have hne : M.rk (fundCirc M B x) ≠ 5 := fun heq => by
        have := (isIndep_iff M _).mpr (by rw [heq, hcard_fc]); rw [hc_ind] at this; exact Bool.noConfusion this
      omega
    refine ⟨hdep_of_lt C1 (hcirc_lt i0 C1 hSi0 hC1_img (by decide)),
      hdep_of_lt C2 (hcirc_lt i1 C2 hSi1 hC2_img (by decide)),
      hdep_of_lt C3 (hcirc_lt i2 C3 hSi2 hC3_img (by decide)),
      hdep_of_lt C4 (by change M.rk (imgSubset f C4) < card C4; rw [hC4_img, hrk01]; decide),
      hdep_of_lt C5 (by change M.rk (imgSubset f C5) < card C5; rw [hC5_img, hrk02]; decide),
      hdep_of_lt C6 (by change M.rk (imgSubset f C6) < card C6; rw [hC6_img, hrk12]; decide),
      hdep_of_lt C7 (by change M.rk (imgSubset f C7) < card C7; rw [hC7_img, hrk_b3b4S]; decide)⟩
  -- Prove Part 1: ∀ A : Subset 8, N.rk A ≤ R8Matroid.rk A!
  have hle_R8 : ∀ A : Subset 8, N.rk A ≤ R8Matroid.rk A := by
    intro A
    obtain ⟨I, hIA, hIind, hIcard⟩ := exists_indep_sub_of_rk N A
    have hav : avoidsR8Circuits I = true := by
      have hnot_sub : ∀ C : Subset 8, N.isIndep C = false → ∀ l : List (Fin 8), C = mkSub8 l → l.all (fun i => I i) = false := by
        intro C hCdep l hCl
        cases hall : l.all (fun i => I i); rfl; exfalso
        rw [List.all_eq_true] at hall
        have hCI : sub C I := fun k hk => by
          rw [hCl] at hk; unfold mkSub8 at hk; rw [List.any_eq_true] at hk
          obtain ⟨j, hjl, hkj⟩ := hk; rw [of_decide_eq_true hkj]; exact hall j hjl
        have := indep_subset N hIind hCI; rw [hCdep] at this; exact Bool.noConfusion this
      unfold avoidsR8Circuits; dsimp only
      rw [hnot_sub C1 hdep_C.1 _ rfl, hnot_sub C2 hdep_C.2.1 _ rfl, hnot_sub C3 hdep_C.2.2.1 _ rfl,
          hnot_sub C4 hdep_C.2.2.2.1 _ rfl, hnot_sub C5 hdep_C.2.2.2.2.1 _ rfl,
          hnot_sub C6 hdep_C.2.2.2.2.2.1 _ rfl, hnot_sub C7 hdep_C.2.2.2.2.2.2 _ rfl]; rfl
    have hI_R8 : R8Matroid.isIndep I = true := by
      rw [← maskToSub8_sub8ToMask I] at hav ⊢
      exact r8_indep_of_avoidsR8Circuits (sub8ToMask I) hav
    have h1 := (isIndep_iff R8Matroid I).mp hI_R8
    have h2 := R8Matroid.rk_mono I A hIA
    omega
  -- Soundness of r8ClosStep inside N: for ANY X : Subset 8, sub (r8ClosStep X) (cl N X)!
  have hcl_circuit : ∀ (C : Subset 8) (a : Fin 8),
      C a = true → N.rk C = card C - 1 → N.rk (erase C a) = card C - 1 →
      ∀ X : Subset 8, (∀ j : Fin 8, erase C a j = true → X j = true) → cl N X a = true := by
    intro C a ha hrC hrEr X hsub
    have hcl_er : cl N (erase C a) a = true := by
      unfold cl; apply decide_eq_true; rw [ins_erase_eq ha, hrC, hrEr]
    exact cl_mono N hsub a hcl_er
  have hcard_img : ∀ A : Subset 8, card (imgSubset f A) = card A := by
    intro A; unfold card; rw [countP_eq_length_filter, countP_eq_length_filter]
    -- Bijection between (List.finRange 8).filter A and (List.finRange n).filter (imgSubset f A) via f!
    have hnd_map : (((List.finRange 8).filter A).map f).Nodup :=
      nodup_map_of_inj_on (nodup_filter (List.nodup_finRange 8) A) (fun _ _ _ _ h => hfinj _ _ h)
    have hmem_iff : ∀ z : Fin n, z ∈ ((List.finRange 8).filter A).map f ↔ z ∈ (List.finRange n).filter (imgSubset f A) := by
      intro z; rw [List.mem_map, List.mem_filter]; unfold imgSubset; rw [List.any_eq_true]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨List.mem_finRange _, ⟨k, List.mem_finRange k, by simp [(List.mem_filter.mp hk).2]⟩⟩
      · rintro ⟨_, ⟨k, _, h1⟩⟩; have ⟨hAk, hzk⟩ := (Bool.and_eq_true _ _).mp h1
        exact ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, hAk⟩, of_decide_eq_true hzk⟩
    have hle1 : (((List.finRange 8).filter A).map f).length ≤ ((List.finRange n).filter (imgSubset f A)).length := by
      have aux : ∀ {l1 l2 : List (Fin n)}, l1.Nodup → (∀ z ∈ l1, z ∈ l2) → l1.length ≤ l2.length := by
        intro l1; induction l1 with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons u r ih =>
          intro l2 hnd' hs'; have ⟨hnu, hndr⟩ := List.nodup_cons.mp hnd'
          have hsp : ∀ ys : List (Fin n), u ∈ ys → ∃ p s, ys = p ++ u :: s := by
            intro ys; induction ys with
            | nil => intro h; exact absurd h List.not_mem_nil
            | cons v r2 ih2 =>
              intro h; rw [List.mem_cons] at h; rcases h with rfl | hr2
              · exact ⟨[], r2, rfl⟩
              · obtain ⟨p, s, heq⟩ := ih2 hr2; exact ⟨v :: p, s, by rw [heq]; rfl⟩
          obtain ⟨p, s, heq⟩ := hsp l2 (hs' u List.mem_cons_self)
          have hs'' : ∀ w ∈ r, w ∈ p ++ s := by
            intro w hw; have hw2 := hs' w (List.mem_cons_of_mem u hw)
            rw [heq, List.mem_append, List.mem_cons] at hw2; rw [List.mem_append]
            rcases hw2 with h1 | rfl | h2; exact Or.inl h1; exact absurd hw hnu; exact Or.inr h2
          have := ih hndr hs''; rw [heq, List.length_append, List.length_cons, List.length_cons]; rw [List.length_append] at this; omega
      exact aux hnd_map (fun z hz => (hmem_iff z).mp hz)
    have hle2 : ((List.finRange n).filter (imgSubset f A)).length ≤ (((List.finRange 8).filter A).map f).length := by
      have aux : ∀ {l1 l2 : List (Fin n)}, l1.Nodup → (∀ z ∈ l1, z ∈ l2) → l1.length ≤ l2.length := by
        intro l1; induction l1 with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons u r ih =>
          intro l2 hnd' hs'; have ⟨hnu, hndr⟩ := List.nodup_cons.mp hnd'
          have hsp : ∀ ys : List (Fin n), u ∈ ys → ∃ p s, ys = p ++ u :: s := by
            intro ys; induction ys with
            | nil => intro h; exact absurd h List.not_mem_nil
            | cons v r2 ih2 =>
              intro h; rw [List.mem_cons] at h; rcases h with rfl | hr2
              · exact ⟨[], r2, rfl⟩
              · obtain ⟨p, s, heq⟩ := ih2 hr2; exact ⟨v :: p, s, by rw [heq]; rfl⟩
          obtain ⟨p, s, heq⟩ := hsp l2 (hs' u List.mem_cons_self)
          have hs'' : ∀ w ∈ r, w ∈ p ++ s := by
            intro w hw; have hw2 := hs' w (List.mem_cons_of_mem u hw)
            rw [heq, List.mem_append, List.mem_cons] at hw2; rw [List.mem_append]
            rcases hw2 with h1 | rfl | h2; exact Or.inl h1; exact absurd hw hnu; exact Or.inr h2
          have := ih hndr hs''; rw [heq, List.length_append, List.length_cons, List.length_cons]; rw [List.length_append] at this; omega
      exact aux (nodup_filter (List.nodup_finRange n) _) (fun z hz => (hmem_iff z).mpr hz)
    rw [List.length_map] at hle1 hle2; omega
  -- Helper: any circuit `fundCirc M B x` mapped by `C` has `N.rk C = 4` and `N.rk (erase C a) = 4` for all `a ∈ C`!
  have hfc_rule : ∀ (x : Fin n) (C : Subset 8) (a : Fin 8),
      S x = true → imgSubset f C = fundCirc M B x → card C = 5 → C a = true →
      N.rk C = 4 ∧ N.rk (erase C a) = 4 := by
    intro x C a hSx himg hc5 hCa
    have hcirc := fundCirc_isCircuit M hB (compl_to_false (hSB x hSx))
    have hfa_in : fundCirc M B x (f a) = true := by
      rw [← himg]; unfold imgSubset; rw [List.any_eq_true]; exact ⟨a, List.mem_finRange a, by simp [hCa]⟩
    have himg_er : imgSubset f (erase C a) = erase (fundCirc M B x) (f a) := by
      rw [← himg]; apply subset_ext; intro z; unfold imgSubset erase
      by_cases hza : z = f a
      · subst hza; simp only [decide_true, Bool.not_true, Bool.and_false]
        rw [List.any_eq_false]; intro k _; by_cases hka : k = a
        · subst hka; simp
        · simp only [decide_eq_false hka, Bool.not_false, Bool.and_true]
          have hfk : f k ≠ f a := fun h => hka (hfinj k a h)
          simp [hfk]
      · simp only [decide_eq_false hza, Bool.not_false, Bool.and_true]
        apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true, List.any_eq_true]
        constructor
        · rintro ⟨k, hk, h1⟩; have ⟨h12, hzk⟩ := (Bool.and_eq_true _ _).mp h1
          have ⟨hCk, _⟩ := (Bool.and_eq_true _ _).mp h12
          exact ⟨k, hk, by simp [hCk, hzk]⟩
        · rintro ⟨k, hk, h1⟩; have ⟨hCk, hzk⟩ := (Bool.and_eq_true _ _).mp h1
          have hka : k ≠ a := fun h => by subst h; exact hza (of_decide_eq_true hzk).symm
          exact ⟨k, hk, by simp [hCk, hka, hzk]⟩
    have her_ind : M.isIndep (erase (fundCirc M B x) (f a)) = true := hcirc.1.2 (f a) hfa_in
    have her_rk : N.rk (erase C a) = 4 := by
      change M.rk (imgSubset f (erase C a)) = 4; rw [himg_er, (isIndep_iff M _).mp her_ind]
      have hc := card_erase_of_true hfa_in
      have hcf : card (fundCirc M B x) = 5 := by rw [← himg, hcard_img, hc5]
      omega
    have hC_rk : N.rk C = 4 := by
      have hge := N.rk_mono (erase C a) C (erase_sub C a)
      have hle := N.rk_le_card C
      have hne5 : N.rk C ≠ 5 := fun he => by
        have hind : M.isIndep (fundCirc M B x) = true := (isIndep_iff M _).mpr (by rw [← himg, hcard_img, hc5]; exact he)
        rw [hcirc.1.1] at hind; exact Bool.noConfusion hind
      omega
    exact ⟨hC_rk, her_rk⟩
  -- Helper for 4-circuits C4, C5, C6: removing 3 or 4 from C4 gives rank 3 (already proved in hrk01_0, hrk01_1, etc.!)
  have h4c_rule : ∀ (C : Subset 8) (a : Fin 8) (T : Subset n),
      N.rk C = 3 → C a = true → imgSubset f (erase C a) = T → M.rk T = 3 →
      ∀ X : Subset 8, (∀ j : Fin 8, erase C a j = true → X j = true) → cl N X a = true := by
    intro C a T hr3 hCa himg hrT X hsub
    have her3 : N.rk (erase C a) = 3 := by change M.rk (imgSubset f (erase C a)) = 3; rw [himg, hrT]
    have hcl_er : cl N (erase C a) a = true := by unfold cl; apply decide_eq_true; rw [ins_erase_eq hCa, hr3, her3]
    exact cl_mono N hsub a hcl_er
  have hstep_sound : ∀ X : Subset 8, sub (r8ClosStep X) (cl N X) := by
    intro X ⟨z, hz⟩ hstep
    unfold r8ClosStep at hstep
    rcases (Bool.or_eq_true _ _).mp hstep with hXz | hrule
    · exact sub_cl N X ⟨z, hz⟩ hXz
    · have hC1_r : ∀ a : Fin 8, C1 a = true → (∀ j : Fin 8, erase C1 a j = true → X j = true) → cl N X a = true := fun a ha hs =>
        let ⟨r1, r2⟩ := hfc_rule i0 C1 a hSi0 hC1_img (by decide) ha
        hcl_circuit C1 a ha (by rw [r1]; decide) (by rw [r2]; decide) X hs
      have hC2_r : ∀ a : Fin 8, C2 a = true → (∀ j : Fin 8, erase C2 a j = true → X j = true) → cl N X a = true := fun a ha hs =>
        let ⟨r1, r2⟩ := hfc_rule i1 C2 a hSi1 hC2_img (by decide) ha
        hcl_circuit C2 a ha (by rw [r1]; decide) (by rw [r2]; decide) X hs
      have hC3_r : ∀ a : Fin 8, C3 a = true → (∀ j : Fin 8, erase C3 a j = true → X j = true) → cl N X a = true := fun a ha hs =>
        let ⟨r1, r2⟩ := hfc_rule i2 C3 a hSi2 hC3_img (by decide) ha
        hcl_circuit C3 a ha (by rw [r1]; decide) (by rw [r2]; decide) X hs
      have himg_3 : ∀ (a b c : Fin 8) (fa fb fc : Fin n) (C : Subset 8) (drop : Fin 8),
          (∀ k : Fin 8, erase C drop k = true ↔ (k = a ∨ k = b ∨ k = c)) →
          f a = fa → f b = fb → f c = fc →
          imgSubset f (erase C drop) = ins fc (union (sing fa) (sing fb)) := by
        intro a b c fa fb fc C drop hiff hfa hfb hfc
        apply himg_eq
        · intro k hk; rcases (hiff k).mp hk with rfl | rfl | rfl <;> unfold ins union sing <;> simp [hfa, hfb, hfc]
        · intro w hw; unfold ins union sing at hw
          rcases (Bool.or_eq_true _ _).mp hw with h1 | h2
          · exact ⟨c, (hiff c).mpr (Or.inr (Or.inr rfl)), by rw [of_decide_eq_true h1, hfc]⟩
          · rcases (Bool.or_eq_true _ _).mp h2 with h3 | h4
            · exact ⟨a, (hiff a).mpr (Or.inl rfl), by rw [of_decide_eq_true h3, hfa]⟩
            · exact ⟨b, (hiff b).mpr (Or.inr (Or.inl rfl)), by rw [of_decide_eq_true h4, hfb]⟩
      have hC4_rk : N.rk C4 = 3 := by change M.rk (imgSubset f C4) = 3; rw [hC4_img, hrk01]
      have hC5_rk : N.rk C5 = 3 := by change M.rk (imgSubset f C5) = 3; rw [hC5_img, hrk02]
      have hC6_rk : N.rk C6 = 3 := by change M.rk (imgSubset f C6) = 3; rw [hC6_img, hrk12]
      have hand4 : ∀ {a b c d : Bool}, (((a && b) && c) && d) = true → a = true ∧ b = true ∧ c = true ∧ d = true := by
        intro a b c d h; cases a <;> cases b <;> cases c <;> cases d <;> simp at h ⊢
      have hand3 : ∀ {a b c : Bool}, ((a && b) && c) = true → a = true ∧ b = true ∧ c = true := by
        intro a b c h; cases a <;> cases b <;> cases c <;> simp at h ⊢
      have hc : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only at hrule
        rcases (Bool.or_eq_true _ _).mp hrule with h12 | h3
        · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
          · have ⟨hx1, hx2, hx3, hx4⟩ := hand4 h1
            exact hC1_r ⟨0,by decide⟩ (by decide) (fun j hj => by
              have : j = ⟨1,by decide⟩ ∨ j = ⟨2,by decide⟩ ∨ j = ⟨3,by decide⟩ ∨ j = ⟨5,by decide⟩ := by revert j hj; decide
              rcases this with rfl | rfl | rfl | rfl <;> assumption)
          · have ⟨hx1, hx2, hx3, hx4⟩ := hand4 h2
            exact hC2_r ⟨0,by decide⟩ (by decide) (fun j hj => by
              have : j = ⟨1,by decide⟩ ∨ j = ⟨2,by decide⟩ ∨ j = ⟨4,by decide⟩ ∨ j = ⟨6,by decide⟩ := by revert j hj; decide
              rcases this with rfl | rfl | rfl | rfl <;> assumption)
        · have ⟨hx1, hx2, hx3, hx4⟩ := hand4 h3
          exact hC3_r ⟨0,by decide⟩ (by decide) (fun j hj => by
            have : j = ⟨1,by decide⟩ ∨ j = ⟨3,by decide⟩ ∨ j = ⟨4,by decide⟩ ∨ j = ⟨7,by decide⟩ := by revert j hj; decide
            rcases this with rfl | rfl | rfl | rfl <;> assumption)
      · dsimp only at hrule
        rcases (Bool.or_eq_true _ _).mp hrule with h12 | h3
        · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
          · have ⟨hx1, hx2, hx3, hx4⟩ := hand4 h1
            exact hC1_r ⟨1,by decide⟩ (by decide) (fun j hj => by
              have : j = ⟨0,by decide⟩ ∨ j = ⟨2,by decide⟩ ∨ j = ⟨3,by decide⟩ ∨ j = ⟨5,by decide⟩ := by revert j hj; decide
              rcases this with rfl | rfl | rfl | rfl <;> assumption)
          · have ⟨hx1, hx2, hx3, hx4⟩ := hand4 h2
            exact hC2_r ⟨1,by decide⟩ (by decide) (fun j hj => by
              have : j = ⟨0,by decide⟩ ∨ j = ⟨2,by decide⟩ ∨ j = ⟨4,by decide⟩ ∨ j = ⟨6,by decide⟩ := by revert j hj; decide
              rcases this with rfl | rfl | rfl | rfl <;> assumption)
        · have ⟨hx1, hx2, hx3, hx4⟩ := hand4 h3
          exact hC3_r ⟨1,by decide⟩ (by decide) (fun j hj => by
            have : j = ⟨0,by decide⟩ ∨ j = ⟨3,by decide⟩ ∨ j = ⟨4,by decide⟩ ∨ j = ⟨7,by decide⟩ := by revert j hj; decide
            rcases this with rfl | rfl | rfl | rfl <;> assumption)
      · dsimp only at hrule
        rcases (Bool.or_eq_true _ _).mp hrule with h123 | h4
        · rcases (Bool.or_eq_true _ _).mp h123 with h12 | h3
          · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
            · have ⟨hx1, hx2, hx3, hx4⟩ := hand4 h1
              exact hC1_r ⟨2,by decide⟩ (by decide) (fun j hj => by
                have : j = ⟨0,by decide⟩ ∨ j = ⟨1,by decide⟩ ∨ j = ⟨3,by decide⟩ ∨ j = ⟨5,by decide⟩ := by revert j hj; decide
                rcases this with rfl | rfl | rfl | rfl <;> assumption)
            · have ⟨hx1, hx2, hx3, hx4⟩ := hand4 h2
              exact hC2_r ⟨2,by decide⟩ (by decide) (fun j hj => by
                have : j = ⟨0,by decide⟩ ∨ j = ⟨1,by decide⟩ ∨ j = ⟨4,by decide⟩ ∨ j = ⟨6,by decide⟩ := by revert j hj; decide
                rcases this with rfl | rfl | rfl | rfl <;> assumption)
          · have ⟨hx1, hx2, hx3⟩ := hand3 h3
            exact h4c_rule C5 ⟨2,by decide⟩ _ hC5_rk (by decide)
              (himg_3 ⟨5,by decide⟩ ⟨7,by decide⟩ ⟨4,by decide⟩ i0 i2 b0 C5 ⟨2,by decide⟩ (by decide) rfl rfl rfl) hrk02_0 X (fun j hj => by
                have : j = ⟨4,by decide⟩ ∨ j = ⟨5,by decide⟩ ∨ j = ⟨7,by decide⟩ := by revert j hj; decide
                rcases this with rfl | rfl | rfl <;> assumption)
        · have ⟨hx1, hx2, hx3⟩ := hand3 h4
          exact h4c_rule C6 ⟨2,by decide⟩ _ hC6_rk (by decide)
            (himg_3 ⟨6,by decide⟩ ⟨7,by decide⟩ ⟨3,by decide⟩ i1 i2 b1 C6 ⟨2,by decide⟩ (by decide) rfl rfl rfl) hrk12_1 X (fun j hj => by
              have : j = ⟨3,by decide⟩ ∨ j = ⟨6,by decide⟩ ∨ j = ⟨7,by decide⟩ := by revert j hj; decide
              rcases this with rfl | rfl | rfl <;> assumption)
      · dsimp only at hrule
        rcases (Bool.or_eq_true _ _).mp hrule with h123 | h4
        · rcases (Bool.or_eq_true _ _).mp h123 with h12 | h3
          · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
            · have ⟨hx1, hx2, hx3, hx4⟩ := hand4 h1
              exact hC1_r ⟨3,by decide⟩ (by decide) (fun j hj => by
                have : j = ⟨0,by decide⟩ ∨ j = ⟨1,by decide⟩ ∨ j = ⟨2,by decide⟩ ∨ j = ⟨5,by decide⟩ := by revert j hj; decide
                rcases this with rfl | rfl | rfl | rfl <;> assumption)
            · have ⟨hx1, hx2, hx3, hx4⟩ := hand4 h2
              exact hC3_r ⟨3,by decide⟩ (by decide) (fun j hj => by
                have : j = ⟨0,by decide⟩ ∨ j = ⟨1,by decide⟩ ∨ j = ⟨4,by decide⟩ ∨ j = ⟨7,by decide⟩ := by revert j hj; decide
                rcases this with rfl | rfl | rfl | rfl <;> assumption)
          · have ⟨hx1, hx2, hx3⟩ := hand3 h3
            exact h4c_rule C4 ⟨3,by decide⟩ _ hC4_rk (by decide)
              (himg_3 ⟨5,by decide⟩ ⟨6,by decide⟩ ⟨4,by decide⟩ i0 i1 b0 C4 ⟨3,by decide⟩ (by decide) rfl rfl rfl) hrk01_0 X (fun j hj => by
                have : j = ⟨4,by decide⟩ ∨ j = ⟨5,by decide⟩ ∨ j = ⟨6,by decide⟩ := by revert j hj; decide
                rcases this with rfl | rfl | rfl <;> assumption)
        · have ⟨hx1, hx2, hx3⟩ := hand3 h4
          exact h4c_rule C6 ⟨3,by decide⟩ _ hC6_rk (by decide)
            (himg_3 ⟨6,by decide⟩ ⟨7,by decide⟩ ⟨2,by decide⟩ i1 i2 b2 C6 ⟨3,by decide⟩ (by decide) rfl rfl rfl) hrk12_2 X (fun j hj => by
              have : j = ⟨2,by decide⟩ ∨ j = ⟨6,by decide⟩ ∨ j = ⟨7,by decide⟩ := by revert j hj; decide
              rcases this with rfl | rfl | rfl <;> assumption)
      · dsimp only at hrule
        rcases (Bool.or_eq_true _ _).mp hrule with h123 | h4
        · rcases (Bool.or_eq_true _ _).mp h123 with h12 | h3
          · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
            · have ⟨hx1, hx2, hx3, hx4⟩ := hand4 h1
              exact hC2_r ⟨4,by decide⟩ (by decide) (fun j hj => by
                have : j = ⟨0,by decide⟩ ∨ j = ⟨1,by decide⟩ ∨ j = ⟨2,by decide⟩ ∨ j = ⟨6,by decide⟩ := by revert j hj; decide
                rcases this with rfl | rfl | rfl | rfl <;> assumption)
            · have ⟨hx1, hx2, hx3, hx4⟩ := hand4 h2
              exact hC3_r ⟨4,by decide⟩ (by decide) (fun j hj => by
                have : j = ⟨0,by decide⟩ ∨ j = ⟨1,by decide⟩ ∨ j = ⟨3,by decide⟩ ∨ j = ⟨7,by decide⟩ := by revert j hj; decide
                rcases this with rfl | rfl | rfl | rfl <;> assumption)
          · have ⟨hx1, hx2, hx3⟩ := hand3 h3
            exact h4c_rule C4 ⟨4,by decide⟩ _ hC4_rk (by decide)
              (himg_3 ⟨5,by decide⟩ ⟨6,by decide⟩ ⟨3,by decide⟩ i0 i1 b1 C4 ⟨4,by decide⟩ (by decide) rfl rfl rfl) hrk01_1 X (fun j hj => by
                have : j = ⟨3,by decide⟩ ∨ j = ⟨5,by decide⟩ ∨ j = ⟨6,by decide⟩ := by revert j hj; decide
                rcases this with rfl | rfl | rfl <;> assumption)
        · have ⟨hx1, hx2, hx3⟩ := hand3 h4
          exact h4c_rule C5 ⟨4,by decide⟩ _ hC5_rk (by decide)
            (himg_3 ⟨5,by decide⟩ ⟨7,by decide⟩ ⟨2,by decide⟩ i0 i2 b2 C5 ⟨4,by decide⟩ (by decide) rfl rfl rfl) hrk02_2 X (fun j hj => by
              have : j = ⟨2,by decide⟩ ∨ j = ⟨5,by decide⟩ ∨ j = ⟨7,by decide⟩ := by revert j hj; decide
              rcases this with rfl | rfl | rfl <;> assumption)
      · exact Bool.noConfusion hrule
      · exact Bool.noConfusion hrule
      · exact Bool.noConfusion hrule
  have hclos3_sound : ∀ X : Subset 8, sub (r8Clos3 X) (cl N X) := by
    intro X
    have h1 := hstep_sound X
    have h2 : sub (r8ClosStep (r8ClosStep X)) (cl N X) := fun z hz => by
      have := cl_mono N h1 z (hstep_sound (r8ClosStep X) z hz); rw [cl_idem] at this; exact this
    exact fun z hz => by
      have := cl_mono N h2 z (hstep_sound (r8ClosStep (r8ClosStep X)) z hz); rw [cl_idem] at this; exact this
  -- Prove Part 2: ∀ A : Subset 8, R8Matroid.rk A ≤ N.rk A!
  have hge_R8 : ∀ A : Subset 8, R8Matroid.rk A ≤ N.rk A := by
    intro A
    obtain ⟨I, hIA, hIind, hIcard⟩ := exists_indep_sub_of_rk R8Matroid A
    obtain ⟨J, hIJ, hJind, hJcard⟩ := exists_basis_superset R8Matroid hIind
    rw [r8_rank] at hJcard
    have hcov5 : ∀ k : Fin 8, k.val < 5 → r8Clos3 J k = true := by
      rw [← maskToSub8_sub8ToMask J] at hJind hJcard ⊢
      exact r8_basis_clos3_covers_base5 (sub8ToMask J) hJind hJcard
    have hbase5_sub : sub (fun k : Fin 8 => decide (k.val < 5)) (cl N J) := fun k hk =>
      hclos3_sound J k (hcov5 k (of_decide_eq_true hk))
    have hN_rk_base5 : N.rk (fun k : Fin 8 => decide (k.val < 5)) = 5 := by
      change M.rk (imgSubset f (fun k : Fin 8 => decide (k.val < 5))) = 5
      rw [hB_img, (isIndep_iff M B).mp hB.1, hB.2, hr]
    have hJ_rk5 : N.rk J = 5 := by
      have hge := N.rk_mono _ (cl N J) hbase5_sub
      rw [rk_cl N J, hN_rk_base5] at hge
      have hle := N.rk_le_card J; omega
    have hJ_Nind : N.isIndep J = true := (isIndep_iff N J).mpr (by omega)
    have hI_Nind : N.isIndep I = true := indep_subset N hJ_Nind hIJ
    have h1 := (isIndep_iff N I).mp hI_Nind
    have h2 := N.rk_mono I A hIA
    omega
  -- Conclude N = R8Matroid by FinMatroid extensionality!
  have hrk_eq : (pullback f M).rk = R8Matroid.rk :=
    funext fun A => Nat.le_antisymm (hle_R8 A) (hge_R8 A)
  have hmk : ∀ {m : Nat} (M1 M2 : FinMatroid m), M1.rk = M2.rk → M1 = M2 := by
    intro m ⟨r1, _, _, _⟩ ⟨r2, _, _, _⟩ h; cases h; rfl
  exact hmk (pullback f M) R8Matroid hrk_eq

/-! # Section 5: Explicit `tripleD2Fibre`, Complete Validity Theorem & Deg-1 Survival Properties -/

/-- Build a degree-2 fibre from its degree-1 variable list `vars` and degree-2 monomial list `deg2`. -/
def mkDeg2Fibre {n : Nat} (vars : List (Fin n)) (deg2 : List (Monomial n)) : List (Monomial n) :=
  zeroMono :: (vars.map unitMono ++ deg2)

/-- First covering pair of degree-2 monomials on `[i0, i1, i2]` that are BOTH non-forbidden. -/
def findCoveringPair {n : Nat} (M : FinMatroid n) (B S : Subset n) (i0 i1 i2 : Fin n) :
    Option (Monomial n × Monomial n) :=
  let cands : List (Monomial n × Monomial n) :=
    [(mixMono i0 i1, sqMono i2), (mixMono i0 i1, mixMono i0 i2), (mixMono i0 i1, mixMono i1 i2),
     (mixMono i0 i2, sqMono i1), (mixMono i0 i2, mixMono i1 i2), (mixMono i1 i2, sqMono i0)]
  cands.find? (fun p => !(isForbMBool M B S p.1) && !(isForbMBool M B S p.2))

/-- Explicit computable fibre `tripleD2Fibre M B S` for EVERY dead `d_S = 2` non-`R_8` triple `S`! -/
def tripleD2Fibre {n : Nat} (M : FinMatroid n) (B S : Subset n) : List (Monomial n) :=
  match sortedElems M B S with
  | [i0, i1, i2] =>
    let K := stratumK M B S
    let h1 := (K.hCoeff 1).toNat
    let h2 := (K.hCoeff 2).toNat
    let f1 := fun x => isForbMBool M B S (unitMono x)
    let fM := fun m => isForbMBool M B S m
    if h1 = 1 then
      if !(f1 i0) && !(fM (sqMono i0)) then mkDeg2Fibre [i0] [sqMono i0]
      else mkDeg2Fibre [i1] [sqMono i1]
    else if h1 = 2 then
      if h2 = 1 then
        if !(f1 i0) && !(f1 i1) && !(fM (mixMono i0 i1)) then mkDeg2Fibre [i0, i1] [mixMono i0 i1]
        else if !(f1 i0) && !(f1 i2) && !(fM (mixMono i0 i2)) then mkDeg2Fibre [i0, i2] [mixMono i0 i2]
        else mkDeg2Fibre [i1, i2] [mixMono i1 i2]
      else
        let uv : Fin n × Fin n :=
          if f1 i0 then (i1, i2) else if f1 i1 then (i0, i2) else (i0, i1)
        let deg2 := ([sqMono uv.1, mixMono uv.1 uv.2, sqMono uv.2].filter (fun m => !(fM m))).take h2
        mkDeg2Fibre [uv.1, uv.2] deg2
    else
      let all6 := [sqMono i0, sqMono i1, sqMono i2, mixMono i0 i1, mixMono i0 i2, mixMono i1 i2]
      let surv := all6.filter (fun m => !(fM m))
      if h2 ≥ 4 then
        mkDeg2Fibre [i0, i1, i2] (surv.take h2)
      else if h2 = 3 then
        match findCoveringPair M B S i0 i1 i2 with
        | some (p1, p2) =>
          let rest := surv.filter (fun m => !(StanleyRank5.Case1Pairs.monoEqB m p1) && !(StanleyRank5.Case1Pairs.monoEqB m p2))
          mkDeg2Fibre [i0, i1, i2] (p1 :: p2 :: rest.take 1)
        | none => mkDeg2Fibre [i0, i1, i2] [sqMono i0, sqMono i1, sqMono i2]
      else
        match findCoveringPair M B S i0 i1 i2 with
        | some (p1, p2) => mkDeg2Fibre [i0, i1, i2] [p1, p2]
        | none => mkDeg2Fibre [i0, i1, i2] (surv.take 2)
  | _ => [zeroMono]

/-- Generic validity builder for `mkDeg2Fibre vars deg2` on a dead `d_S = 2` triple `S`:
    Given `vars ⊆ S` (`Nodup`, nonempty), `deg2` (`Nodup`, nonempty, all deg 2, supported on `vars`,
    every `v ∈ vars` appears in some `m ∈ deg2`, and NO element of `vars.map unitMono ++ deg2` is `isForbM`),
    and `vars.length = h_1`, `deg2.length = h_2`, `mkDeg2Fibre vars deg2` is a valid compatible fibre! -/
theorem mkDeg2Fibre_valid {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hS3 : card S = 3)
    (hdeadS : isDeadB M B S = true) (hd2 : stratumDeg M B S = 2)
    (G : Subset n → List (Monomial n))
    (vars : List (Fin n)) (deg2 : List (Monomial n))
    (hGS : G S = mkDeg2Fibre vars deg2)
    (hGpairs : ∀ T : Subset n, sub T S → card T = 2 → G T = pairFibre M B T)
    (hvars_nd : vars.Nodup) (_hvars_ne : vars ≠ [])
    (hvars_sub : ∀ x ∈ vars, S x = true)
    (hdeg2_nd : deg2.Nodup) (hdeg2_ne : deg2 ≠ [])
    (hdeg2_deg : ∀ m ∈ deg2, monoDeg m = 2)
    (hdeg2_sup : ∀ m ∈ deg2, ∀ x : Fin n, x ∉ vars → m x = 0)
    (hdeg2_cov : ∀ x ∈ vars, ∃ m ∈ deg2, 1 ≤ m x)
    (hvars_ok : ∀ x ∈ vars, ¬ isForbM M B S (unitMono x))
    (hdeg2_ok : ∀ m ∈ deg2, ¬ isForbM M B S m)
    (hlen1 : (vars.length : Int) = (stratumK M B S).hCoeff 1)
    (hlen2 : (deg2.length : Int) = (stratumK M B S).hCoeff 2) :
    IsValidFibre M B G S := by
  have hKrk2 : (stratumK M B S).rank = 2 := hd2
  have hnd_u : (vars.map unitMono).Nodup := nodup_map_of_inj_on hvars_nd (fun _ _ _ _ h => unitMono_inj h)
  have hdisj_ud : ∀ u ∈ vars.map unitMono, u ∉ deg2 := fun u hu hm => by
    rw [List.mem_map] at hu; obtain ⟨x, _, rfl⟩ := hu
    have h1 := monoDeg_unitMono x; have h2 := hdeg2_deg _ hm; omega
  have hnd_app : (vars.map unitMono ++ deg2).Nodup :=
    List.nodup_append.mpr ⟨hnd_u, hdeg2_nd, fun u hu v hv heq => hdisj_ud u hu (heq ▸ hv)⟩
  have h0_nm : zeroMono ∉ vars.map unitMono ++ deg2 := by
    intro hm; rw [List.mem_append] at hm
    rcases hm with h1 | h2
    · rw [List.mem_map] at h1; obtain ⟨x, _, hx⟩ := h1; exact unitMono_ne_zero x hx
    · have := hdeg2_deg zeroMono h2; rw [monoDeg_zero] at this; omega
  have hnd_all : (mkDeg2Fibre vars deg2).Nodup := List.nodup_cons.mpr ⟨h0_nm, hnd_app⟩
  -- Helper: any divisor v of m ∈ deg2 is either zeroMono, unitMono x (x ∈ vars), or m!
  have hdiv_deg2 : ∀ m ∈ deg2, ∀ v : Monomial n, monoDivides v m → v ∈ mkDeg2Fibre vars deg2 := by
    intro m hm v hdiv
    have hdv_le : monoDeg v ≤ 2 := by rw [← hdeg2_deg m hm]; exact StanleyRank5.FibrePurity.monoDeg_le_of_divides hdiv
    have hdv_cases : monoDeg v = 0 ∨ monoDeg v = 1 ∨ monoDeg v = 2 := by omega
    rcases hdv_cases with h0 | h1 | h2
    · have hv0 : v = zeroMono := by
        funext x; unfold zeroMono; have := monoDeg_update v x 0; omega
      rw [hv0]; exact List.mem_cons_self
    · -- monoDeg v = 1 ⇒ ∃ x, v = unitMono x, and since v ∣ m, 1 ≤ m x ⇒ x ∈ vars!
      have hex : ∃ x : Fin n, v x = 1 := Classical.byContradiction fun hno => by
        have hv0 : v = zeroMono := funext fun x => by
          have hup := monoDeg_update v x 0; have hne1 : v x ≠ 1 := fun h => hno ⟨x, h⟩; unfold zeroMono; omega
        rw [hv0, monoDeg_zero] at h1; omega
      obtain ⟨x, hx1⟩ := hex
      have hveq : v = unitMono x := by
        funext y; unfold unitMono; by_cases hyx : y = x
        · subst hyx; simp [hx1]
        · simp only [hyx, ↓reduceIte]
          have hupd := monoDeg_update v x 0
          let v' : Monomial n := fun z => if z = x then 0 else v z
          have hv'0 : monoDeg v' = 0 := by change monoDeg v' + v x = monoDeg v + 0 at hupd; omega
          have hupd2 := monoDeg_update v' y 0
          have hv'y : v' y = v y := by unfold v'; simp [hyx]
          rw [hv'y, hv'0] at hupd2; omega
      have hxv : x ∈ vars := Classical.byContradiction fun hnv => by
        have := hdeg2_sup m hm x hnv; have := hdiv x; omega
      rw [hveq]; exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, hxv, rfl⟩))
    · -- monoDeg v = 2 = monoDeg m and v ∣ m ⇒ v = m!
      have hv_eq_m : v = m := by
        funext x
        have hle := hdiv x
        exact Classical.byContradiction fun hne => by
          have hlt : v x < m x := by omega
          -- Sum over finRange: monoDeg v < monoDeg m!
          have hsum_lt : ∀ l : List (Fin n), (∀ y ∈ l, v y ≤ m y) → x ∈ l →
              sumNat (l.map v) < sumNat (l.map m) := by
            intro l; induction l with
            | nil => intro _ hm'; exact absurd hm' List.not_mem_nil
            | cons a r ih =>
              intro hall hmem; rw [List.map_cons, List.map_cons, sumNat_cons, sumNat_cons]
              rw [List.mem_cons] at hmem
              have hle_sum : ∀ ls : List (Fin n), (∀ y ∈ ls, v y ≤ m y) → sumNat (ls.map v) ≤ sumNat (ls.map m) := by
                intro ls; induction ls with
                | nil => intro _; exact Nat.le_refl 0
                | cons b r2 ih2 =>
                  intro h'; rw [List.map_cons, List.map_cons, sumNat_cons, sumNat_cons]
                  have := h' b List.mem_cons_self; have := ih2 (fun y hy => h' y (List.mem_cons_of_mem b hy)); omega
              rcases hmem with hxa | hr'
              · rw [hxa] at hlt; have := hle_sum r (fun y hy => hall y (List.mem_cons_of_mem a hy)); omega
              · have := hall a List.mem_cons_self; have := ih (fun y hy => hall y (List.mem_cons_of_mem a hy)) hr'; omega
          have hlt' := hsum_lt (List.finRange n) (fun y _ => hdiv y) (List.mem_finRange x)
          rw [← monoDeg_eq_sumNat, ← monoDeg_eq_sumNat, h2, hdeg2_deg m hm] at hlt'; omega
      rw [hv_eq_m]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hm)
  unfold IsValidFibre; rw [hGS]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- IsPureOrderIdeal 2 (mkDeg2Fibre vars deg2)
    rw [hd2]
    refine ⟨⟨hnd_all, ?_⟩, List.cons_ne_nil _ _, ?_, ?_⟩
    · intro u hu v hdiv; unfold mkDeg2Fibre at hu ⊢
      rw [List.mem_cons] at hu
      rcases hu with rfl | hu'
      · have hv0 : v = zeroMono := funext fun x => by have := hdiv x; unfold zeroMono at this ⊢; omega
        rw [hv0]; exact List.mem_cons_self
      · rw [List.mem_append] at hu'
        rcases hu' with h1 | h2
        · rw [List.mem_map] at h1; obtain ⟨x, hx, rfl⟩ := h1
          rw [List.mem_cons]
          by_cases hvx : v x = 0
          · left; funext y; have := hdiv y; unfold unitMono at this; unfold zeroMono
            by_cases hyx : y = x
            · subst hyx; exact hvx
            · simp [hyx] at this; omega
          · right; apply List.mem_append_left; rw [List.mem_map]; refine ⟨x, hx, ?_⟩
            funext y; have := hdiv y; unfold unitMono at this ⊢
            by_cases hyx : y = x
            · subst hyx; simp at this ⊢; omega
            · simp [hyx] at this ⊢; omega
        · exact hdiv_deg2 u h2 v hdiv
    · intro u hu; unfold mkDeg2Fibre at hu; rw [List.mem_cons] at hu
      rcases hu with rfl | hu'
      · rw [monoDeg_zero]; omega
      · rw [List.mem_append] at hu'; rcases hu' with h1 | h2
        · rw [List.mem_map] at h1; obtain ⟨x, _, rfl⟩ := h1; rw [monoDeg_unitMono]; omega
        · rw [hdeg2_deg u h2]; exact Nat.le_refl 2
    · intro u hu; unfold mkDeg2Fibre at hu ⊢; rw [List.mem_cons] at hu
      rcases hu with rfl | hu'
      · cases hd : deg2 with
        | nil => exact absurd hd hdeg2_ne
        | cons m0 r =>
          have hm0 : m0 ∈ deg2 := by rw [hd]; exact List.mem_cons_self
          exact ⟨m0, List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self), hdeg2_deg m0 hm0, fun _ => Nat.zero_le _⟩
      · rw [List.mem_append] at hu'; rcases hu' with h1 | h2
        · rw [List.mem_map] at h1; obtain ⟨x, hx, rfl⟩ := h1
          obtain ⟨m, hm, hmx⟩ := hdeg2_cov x hx
          refine ⟨m, List.mem_cons_of_mem _ (List.mem_append_right _ hm), hdeg2_deg m hm, fun y => ?_⟩
          unfold unitMono; by_cases hyx : y = x; subst hyx; simp [hmx]; simp [hyx]
        · exact ⟨u, List.mem_cons_of_mem _ (List.mem_append_right _ h2), hdeg2_deg u h2, fun _ => Nat.le_refl _⟩
  · -- SupportedOn S
    intro u hu; unfold mkDeg2Fibre at hu; rw [List.mem_cons] at hu
    rcases hu with rfl | hu'
    · intro _ _; rfl
    · rw [List.mem_append] at hu'; rcases hu' with h1 | h2
      · rw [List.mem_map] at h1; obtain ⟨x, hx, rfl⟩ := h1
        intro y hSy; unfold unitMono; have hyx : y ≠ x := fun h => by rw [h, hvars_sub x hx] at hSy; exact Bool.noConfusion hSy
        simp [hyx]
      · intro y hSy; exact hdeg2_sup u h2 y (fun hv => by rw [hvars_sub y hv] at hSy; exact Bool.noConfusion hSy)
  · -- Layer counts = (stratumK M B S).hCoeff j
    intro j
    have hcnt_u : ∀ m : Nat, (vars.map unitMono).countP (fun u => decide (monoDeg u = m)) = if m = 1 then vars.length else 0 := by
      intro m
      have aux : ∀ vs : List (Fin n), (vs.map unitMono).countP (fun u => decide (monoDeg u = m)) = if m = 1 then vs.length else 0 := by
        intro vs; induction vs with
        | nil => simp
        | cons a r ih =>
          rw [List.map_cons, List.countP_cons, ih, monoDeg_unitMono, List.length_cons]
          by_cases hm1 : m = 1
          · subst hm1; simp
          · have hne : (1 = m) = False := propext ⟨fun h => hm1 h.symm, False.elim⟩
            simp [hm1, hne]
      exact aux vars
    have hcnt_d2 : ∀ m : Nat, deg2.countP (fun u => decide (monoDeg u = m)) = if m = 2 then deg2.length else 0 := by
      intro m
      have aux : ∀ ls : List (Monomial n), (∀ u ∈ ls, monoDeg u = 2) →
          ls.countP (fun u => decide (monoDeg u = m)) = if m = 2 then ls.length else 0 := by
        intro ls; induction ls with
        | nil => intro _; simp
        | cons a r ih =>
          intro hall; rw [List.countP_cons, ih (fun u hu => hall u (List.mem_cons_of_mem a hu))]
          rw [hall a List.mem_cons_self, List.length_cons]
          by_cases hm2 : m = 2
          · subst hm2; simp
          · have hne : (2 = m) = False := propext ⟨fun h => hm2 h.symm, False.elim⟩
            simp [hm2, hne]
      exact aux deg2 hdeg2_deg
    have hlay : layerCount (mkDeg2Fibre vars deg2) j =
        (if j = 0 then 1 else 0) + (if j = 1 then vars.length else 0) + (if j = 2 then deg2.length else 0) := by
      unfold layerCount mkDeg2Fibre; rw [List.countP_cons, List.countP_append, monoDeg_zero, hcnt_u j, hcnt_d2 j]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · have hne : (0 = j) = False := propext ⟨fun h => hj0 h.symm, False.elim⟩
        simp [hj0, hne]
    rw [hlay]
    cases j with
    | zero => simp [hCoeff_zero_eq_one]
    | succ j1 =>
      cases j1 with
      | zero => simp [hlen1]
      | succ j2 =>
        cases j2 with
        | zero => simp [hlen2]
        | succ j3 =>
          have hgt : (stratumK M B S).rank < j3 + 3 := by rw [hKrk2]; omega
          simp [hCoeff_eq_zero_of_rank_lt (stratumK M B S) hgt]
  · -- Compatibility with ALL proper nonempty faces T ⊂ S!
    intro u hu T hTS hTne hTneS hfire
    have hG_of_dead : isDeadB M B T = true → G T = pairFibre M B T := by
      intro hTd
      rcases triple_proper_subset_cases M (B := B) hS3 hTS hTne hTneS with ⟨x, hSx, rfl⟩ | ⟨_, _, _, _, _, _, _, _, hc2⟩
      · rw [singleton_live M hB (compl_to_false (hSB x hSx))] at hTd; exact Bool.noConfusion hTd
      · exact hGpairs T hTS hc2
    unfold mkDeg2Fibre at hu; rw [List.mem_cons] at hu
    rcases hu with rfl | hu'
    · -- u = zeroMono ⇒ T is zero-gap ⇒ T is dead & remainder = zeroMono ∈ pairFibre M B T!
      have hfire' := (firesB_iff M B T _).mp hfire
      have hZ : IsZeroGapFace M B S T := ⟨hTS, hTne, hTneS, fun x hx => by
        have h1 := hfire' x hx; unfold addMono zeroMono at h1
        have h2 := baseline_antitone M B hTS hx; omega⟩
      have hTdead := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
      rw [hG_of_dead hTdead]
      have hsub0 : subMono (restrictMono T (addMono (baseline M B S) zeroMono)) (baseline M B T) = zeroMono := by
        funext x; unfold subMono restrictMono addMono zeroMono
        cases hTx : T x; simp; rw [hZ.2.2.2 x hTx]; simp
      rw [hsub0]
      rcases triple_proper_subset_cases M (B := B) hS3 hTS hTne hTneS with ⟨x, hSx, rfl⟩ | ⟨_, _, _, _, _, _, _, _, hc2⟩
      · rw [singleton_live M hB (compl_to_false (hSB x hSx))] at hTdead; exact Bool.noConfusion hTdead
      · exact ⟨hTdead, pairFibre_mem_zero M hr hB (sub_trans hTS hSB) hc2 hTdead⟩
    · have hnotf : ¬ isForbM M B S u := by
        rw [List.mem_append] at hu'
        rcases hu' with h1 | h2
        · rw [List.mem_map] at h1; obtain ⟨x, hx, rfl⟩ := h1; exact hvars_ok x hx
        · exact hdeg2_ok u h2
      have hTdead : isDeadB M B T = true := by
        cases hTd : isDeadB M B T; exfalso; exact hnotf ⟨T, hTS, hTne, hTneS, hfire, Or.inl hTd⟩; rfl
      rw [hG_of_dead hTdead]
      exact ⟨hTdead, Classical.byContradiction fun hnm => hnotf ⟨T, hTS, hTne, hTneS, hfire, Or.inr hnm⟩⟩

/-- **Complete `d_S = 2` Triple Validity & Deg-1 Survival Theorem**:
    For EVERY dead `d_S = 2` triple `S = [i0, i1, i2]` in a rank-5 matroid with `¬ HasMarkedR8 M B`:
    1. `tripleD2Fibre M B S` is a valid compatible fibre for `S` (relative to `pairFibre` on proper faces);
    2. **Deg-1 Survival Properties** (for `λ = 3` quadruples in `Case1Census`):
       - If `card (loopSetS M B S) = 0`: ALL three of `i0, i1, i2` survive in `tripleD2Fibre M B S`!
       - If `card (loopSetS M B S) = 1` and `forb1 = ∅`: `i0` ALWAYS survives, AND if `a_0 = 3` then BOTH `i0, i1` survive!
       - If `card (loopSetS M B S) = 2`: if `a_0 ≤ 2` then `i0` survives (`unitMono i0 ∈ tripleD2Fibre M B S`); if `a_0 ≥ 3` then `i1` survives (`unitMono i1 ∈ tripleD2Fibre M B S`)! -/
theorem tripleD2Fibre_valid {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hS3 : card S = 3)
    (hdeadS : isDeadB M B S = true) (hd2 : stratumDeg M B S = 2)
    (hnoR8 : ¬ HasMarkedR8 M B)
    (G : Subset n → List (Monomial n))
    (hGS : G S = tripleD2Fibre M B S)
    (hGpairs : ∀ T : Subset n, sub T S → card T = 2 → G T = pairFibre M B T) :
    IsValidFibre M B G S ∧
    ∀ i0 i1 i2 : Fin n, sortedElems M B S = [i0, i1, i2] →
      (card (loopSetS M B S) = 0 → unitMono i0 ∈ tripleD2Fibre M B S ∧ unitMono i1 ∈ tripleD2Fibre M B S ∧ unitMono i2 ∈ tripleD2Fibre M B S) ∧
      (card (loopSetS M B S) = 1 → ¬ isForbM M B S (unitMono i0) → ¬ isForbM M B S (unitMono i1) → ¬ isForbM M B S (unitMono i2) →
        unitMono i0 ∈ tripleD2Fibre M B S ∧ (card (compA M B i0) = 3 → unitMono i1 ∈ tripleD2Fibre M B S)) ∧
      (card (loopSetS M B S) = 2 →
        (card (compA M B i0) ≤ 2 → unitMono i0 ∈ tripleD2Fibre M B S) ∧
        (3 ≤ card (compA M B i0) → unitMono i1 ∈ tripleD2Fibre M B S)) := by
  obtain ⟨i0, i1, i2, hsort, h01, h12, h02, hne01, hne02, hne12, hSeq⟩ := sortedElems_triple M B S hS3
  have ⟨hPS_eq, hU_eq, _, _⟩ := tripleD2_geometry M hr hB hSB hS3 hdeadS hd2
  have ⟨hall, ha21, ha10, ha_sum, ha1_le2, ha2_le1⟩ := compA_card_props M hr hB hSB hS3 hdeadS hd2 hsort
  have hSi0 : S i0 = true := (mem_sortedElems_iff M B S i0).mp (by rw [hsort]; exact List.mem_cons_self)
  have hSi1 : S i1 = true := (mem_sortedElems_iff M B S i1).mp (by rw [hsort]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hSi2 : S i2 = true := (mem_sortedElems_iff M B S i2).mp (by rw [hsort]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let K := stratumK M B S
  have ⟨_, _, hKcol⟩ := stratumK_rank_and_coloopless M hB hSB hdeadS
  have hKrk2 : K.rank = 2 := hd2
  have hh1_eq := stratumK_hCoeff_one_eq M hB hSB hdeadS (by omega)
  rw [hS3] at hh1_eq
  have hh1_alt := hCoeff_one_eq K (by omega); rw [hKrk2] at hh1_alt
  have hh2_alt := hCoeff_two_eq_of_rank2 K hKrk2
  have hf2_c2 := fCoeff2_add_numLoopless2Circs K
  -- Coloopless rank-2 matroid K has card (nonloops K) ≥ 3 ⇒ card L_S ≤ 2!
  have hnl_ge3 : 3 ≤ card (nonloops K) := by
    exact Classical.byContradiction fun hlt => by
      have hc : card (nonloops K) = 0 ∨ card (nonloops K) = 1 ∨ card (nonloops K) = 2 := by omega
      rcases hc with h0 | h1 | h2
      · have he := card_eq_zero_iff.mp h0
        have hrf : K.rk fullSet = K.rk emptySet := by rw [rk_eq_rk_inter_nonloops K fullSet, he]; congr 1
        unfold FinMatroid.rank at hKrk2; rw [hrf, rk_empty] at hKrk2; omega
      · obtain ⟨e, he, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := nonloops K) (by rw [card_empty, h1]; omega)
        have hsing : nonloops K = sing e := (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact he) (by rw [card_sing, h1])).symm
        have hrf : K.rk fullSet = K.rk (sing e) := by rw [rk_eq_rk_inter_nonloops K fullSet, hsing]; congr 1
        have hle := K.rk_le_card (sing e); rw [card_sing] at hle
        unfold FinMatroid.rank at hKrk2; rw [hrf] at hKrk2; omega
      · obtain ⟨e, he, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := nonloops K) (by rw [card_empty, h2]; omega)
        have hcol_e : IsColoop K e := by
          unfold IsColoop; rw [rk_eq_rk_inter_nonloops K (erase fullSet e)]
          have heq' : inter (erase fullSet e) (nonloops K) = erase (nonloops K) e := by
            apply subset_ext; intro z; unfold inter erase fullSet; by_cases h : z = e <;> simp [h]
          rw [heq']; have hle := K.rk_le_card (erase (nonloops K) e)
          have hce := card_erase_of_true he; rw [hKrk2]; omega
        exact hKcol e hcol_e
  have hh1_eq' : K.hCoeff 1 = 3 - (card (loopSetS M B S) : Int) := hh1_eq
  have hL_le2 : card (loopSetS M B S) ≤ 2 := by omega
  have hnl_eq : card (nonloops K) = 5 - card (loopSetS M B S) := by omega
  -- Helper: distinctness of the 6 degree-2 monomials on [i0, i1, i2]
  have hdeg2_distinct :
      sqMono i0 ≠ sqMono i1 ∧ sqMono i0 ≠ sqMono i2 ∧ sqMono i1 ≠ sqMono i2 ∧
      sqMono i0 ≠ mixMono i0 i1 ∧ sqMono i0 ≠ mixMono i0 i2 ∧ sqMono i0 ≠ mixMono i1 i2 ∧
      sqMono i1 ≠ mixMono i0 i1 ∧ sqMono i1 ≠ mixMono i0 i2 ∧ sqMono i1 ≠ mixMono i1 i2 ∧
      sqMono i2 ≠ mixMono i0 i1 ∧ sqMono i2 ≠ mixMono i0 i2 ∧ sqMono i2 ≠ mixMono i1 i2 ∧
      mixMono i0 i1 ≠ mixMono i0 i2 ∧ mixMono i0 i1 ≠ mixMono i1 i2 ∧ mixMono i0 i2 ≠ mixMono i1 i2 := by
    have hneq : ∀ (m1 m2 : Monomial n) (x : Fin n), m1 x ≠ m2 x → m1 ≠ m2 := fun m1 m2 x hx heq => hx (congrFun heq x)
    refine ⟨hneq _ _ i0 (by unfold sqMono; simp [hne01]), hneq _ _ i0 (by unfold sqMono; simp [hne02]),
      hneq _ _ i1 (by unfold sqMono; simp [hne12]), hneq _ _ i0 (by unfold sqMono mixMono addMono unitMono; simp [hne01]),
      hneq _ _ i0 (by unfold sqMono mixMono addMono unitMono; simp [hne02]), hneq _ _ i0 (by unfold sqMono mixMono addMono unitMono; simp [hne01, hne02]),
      hneq _ _ i1 (by unfold sqMono mixMono addMono unitMono; simp [hne01.symm]), hneq _ _ i1 (by unfold sqMono mixMono addMono unitMono; simp [hne01.symm, hne12]),
      hneq _ _ i1 (by unfold sqMono mixMono addMono unitMono; simp [hne12]), hneq _ _ i2 (by unfold sqMono mixMono addMono unitMono; simp [hne02.symm, hne12.symm]),
      hneq _ _ i2 (by unfold sqMono mixMono addMono unitMono; simp [hne02.symm]), hneq _ _ i2 (by unfold sqMono mixMono addMono unitMono; simp [hne12.symm]),
      hneq _ _ i1 (by unfold mixMono addMono unitMono; simp [hne01.symm, hne12]), hneq _ _ i0 (by unfold mixMono addMono unitMono; simp [hne01, hne02]),
      hneq _ _ i0 (by unfold mixMono addMono unitMono; simp [hne01, hne02])⟩
  -- Helper: when card L_S ≤ 1, build the injective map from forbidden deg-2 monomials (with endpoints ∉ forb1) into loopless 2-circuits of K!
  have hforb2_le_c2 : card (loopSetS M B S) ≤ 1 →
      ∀ (ms : List (Monomial n)), ms.Nodup →
      (∀ m ∈ ms, m = sqMono i0 ∨ m = sqMono i1 ∨ m = sqMono i2 ∨ m = mixMono i0 i1 ∨ m = mixMono i0 i2 ∨ m = mixMono i1 i2) →
      (∀ m ∈ ms, isForbM M B S m) →
      (∀ m ∈ ms, ∀ x : Fin n, 1 ≤ m x → ¬ isForbM M B S (unitMono x)) →
      ms.length ≤ numLoopless2Circs K := by
    intro hL1 ms hms_nd hms_in hms_forb hms_ep
    have ⟨h2c_ex, h2c_col⟩ := tripleD2_forb2_to_loopless2Circ M hr hB hSB hS3 hdeadS hd2 hL1 hsort
    -- Associate to each m ∈ ms a triple (T_m, p, q) with W_m = {p, q} a loopless 2-circuit and M.rk (T_m ∪ W_m) = |T_m| + 1!
    have hex_wit : ∀ m : Monomial n, m ∈ ms →
        ∃ (T : Subset n) (p q : Fin n),
          sub T S ∧ B p = true ∧ B q = true ∧ p ≠ q ∧
          isLoopless2Circ K (union (sing p) (sing q)) = true ∧
          M.rk (union T (union (sing p) (sing q))) = card T + 1 ∧
          ((m = sqMono i0 ∧ T = sing i0 ∧ fundSupp M B i0 = union (sing p) (sing q) ∧ card (compA M B i0) = 3) ∨
           (m = sqMono i1 ∧ T = union (sing i0) (sing i1) ∧ card (compA M B i1) = 0 ∧ card (compA M B i0) ≤ 2) ∨
           (m = sqMono i2 ∧ (T = union (sing i0) (sing i2) ∨ T = union (sing i1) (sing i2)) ∧ card (compA M B i2) = 0 ∧
             ∀ x : Fin n, T x = true → card (compA M B x) ≤ 2) ∨
           (m = mixMono i0 i1 ∧ T = union (sing i0) (sing i1) ∧ card (compA M B i0) = 1 ∧ card (compA M B i1) = 1) ∨
           (m = mixMono i0 i2 ∧ T = union (sing i0) (sing i2) ∧ card (compA M B i0) = 1 ∧ card (compA M B i2) = 1) ∨
           (m = mixMono i1 i2 ∧ T = union (sing i1) (sing i2) ∧ card (compA M B i1) = 1 ∧ card (compA M B i2) = 1)) := by
      intro m hm
      have hf := hms_forb m hm
      rcases hms_in m hm with rfl | rfl | rfl | rfl | rfl | rfl
      · -- sqMono i0: a_0 = 3 ⇒ |P_{i0}| = 2 ⇒ P_{i0} = {p, q}!
        have hnf0 := hms_ep _ hm i0 (by unfold sqMono; simp)
        have ha0_3 := (tripleD2_fact3 M hr hB hSB hS3 hdeadS hd2 hsort hnf0).mp hf
        have hP2 : card (fundSupp M B i0) = 2 := by have := (hall i0 hSi0).1; omega
        obtain ⟨p, hpP, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := fundSupp M B i0) (by rw [card_empty, hP2]; omega)
        obtain ⟨q, hqP, hqp_f⟩ := exists_mem_sdiff_of_card_lt (A := sing p) (B := fundSupp M B i0) (by rw [card_sing, hP2]; omega)
        have hpq : p ≠ q := fun h => by subst h; unfold sing at hqp_f; simp at hqp_f
        have hpB : B p = true := ((Bool.and_eq_true _ _).mp hpP).1
        have hqB : B q = true := ((Bool.and_eq_true _ _).mp hqP).1
        have hPeq : fundSupp M B i0 = union (sing p) (sing q) := by
          have hsub2 : sub (union (sing p) (sing q)) (fundSupp M B i0) := fun z hz => by
            unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption
          have hc2 : card (union (sing p) (sing q)) = 2 := by
            have hi : inter (sing p) (sing q) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = p; subst h; simp [hpq]; simp [h]
            have := card_union_add_card_inter (sing p) (sing q); rw [hi, card_empty, card_sing, card_sing] at this; omega
          exact (eq_of_sub_of_card_eq hsub2 (by rw [hc2, hP2])).symm
        have hcirc := fundCirc_isCircuit M hB (compl_to_false (hSB i0 hSi0))
        have hCeq : fundCirc M B i0 = union (sing i0) (union (sing p) (sing q)) := by
          apply subset_ext; intro z; unfold fundCirc ins union sing; rw [hPeq]; unfold union sing; rfl
        have hp_inC : fundCirc M B i0 p = true := by rw [hCeq]; unfold union sing; simp
        have hq_inC : fundCirc M B i0 q = true := by rw [hCeq]; unfold union sing; simp
        have hp_ne0 : p ≠ i0 := fun h => by subst h; have := compl_to_false (hSB p hSi0); rw [hpB] at this; exact Bool.noConfusion this
        have hq_ne0 : q ≠ i0 := fun h => by subst h; have := compl_to_false (hSB q hSi0); rw [hqB] at this; exact Bool.noConfusion this
        have her_q : erase (fundCirc M B i0) q = ins p (sing i0) := by
          apply subset_ext; intro z; rw [hCeq]; unfold erase union ins sing
          by_cases hzq : z = q
          · subst hzq; simp [hpq.symm, hq_ne0]
          · by_cases hzp : z = p
            · subst hzp; simp [hzq]
            · by_cases hzi : z = i0
              · subst hzi; simp [hzq]
              · simp [hzq, hzp, hzi]
        have her_p : erase (fundCirc M B i0) p = ins q (sing i0) := by
          apply subset_ext; intro z; rw [hCeq]; unfold erase union ins sing
          by_cases hzp : z = p
          · subst hzp; simp [hpq, hp_ne0]
          · by_cases hzq : z = q
            · subst hzq; simp [hzp]
            · by_cases hzi : z = i0
              · subst hzi; simp [hzp]
              · simp [hzp, hzq, hzi]
        have hrk_p : M.rk (ins p (sing i0)) = 2 := by
          have := (isIndep_iff M _).mp (hcirc.1.2 q hq_inC)
          rw [her_q, card_ins_of_false (by unfold sing; simp [hp_ne0]), card_sing] at this; exact this
        have hrk_q : M.rk (ins q (sing i0)) = 2 := by
          have := (isIndep_iff M _).mp (hcirc.1.2 p hp_inC)
          rw [her_p, card_ins_of_false (by unfold sing; simp [hq_ne0]), card_sing] at this; exact this
        have hrk_C : M.rk (union (sing i0) (union (sing p) (sing q))) = 2 := by
          have hge := M.rk_mono (ins p (sing i0)) (union (sing i0) (union (sing p) (sing q))) (fun z hz => by
            unfold ins sing at hz; unfold union sing; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> simp [h])
          have hc3 : card (fundCirc M B i0) = 3 := by
            unfold fundCirc; rw [card_ins_of_false (by unfold fundSupp; simp [compl_to_false (hSB i0 hSi0)]), hP2]
          have hle := M.rk_le_card (fundCirc M B i0)
          have hne3 : M.rk (fundCirc M B i0) ≠ 3 := fun he => by
            have := (isIndep_iff M _).mpr (by rw [he, hc3]); rw [hcirc.1.1] at this; exact Bool.noConfusion this
          rw [← hCeq] at hge ⊢; omega
        have hsub_s : sub (sing i0) S := fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hSi0
        have hcircK := h2c_ex (sing i0) p q hsub_s hpB hqB hpq (by rw [card_sing]; exact hrk_C) (by rw [card_sing]; exact hrk_p) (by rw [card_sing]; exact hrk_q)
        exact ⟨sing i0, p, q, hsub_s, hpB, hqB, hpq, hcircK, by rw [card_sing]; exact hrk_C, Or.inl ⟨rfl, rfl, hPeq, ha0_3⟩⟩
      · -- sqMono i1
        have hnf1 := hms_ep _ hm i1 (by unfold sqMono; simp)
        have ⟨ha1_0, x, hSx, hlt, hne, hax2, p, q, hpB, hqB, hpq, hrk3, hrkp, hrkq⟩ :=
          tripleD2_fact45 M hr hB hSB hS3 hdeadS hd2 hsort (Or.inl rfl) hnf1 hf
        have hx0 : x = i0 := by
          have hxmem : x ∈ sortedElems M B S := (mem_sortedElems_iff M B S x).mpr hSx
          rw [hsort] at hxmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxmem
          rcases hxmem with rfl | rfl | rfl; rfl; exact absurd rfl hne; rw [ltE_asym M B h12] at hlt; exact Bool.noConfusion hlt
        subst x
        have hsub2 : sub (union (sing i0) (sing i1)) S := fun z hz => by unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption
        have hc2 : card (union (sing i0) (sing i1)) = 2 := by
          have hi : inter (sing i0) (sing i1) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = i0; subst h; simp [hne01]; simp [h]
          have := card_union_add_card_inter (sing i0) (sing i1); rw [hi, card_empty, card_sing, card_sing] at this; omega
        have hcircK := h2c_ex _ p q hsub2 hpB hqB hpq (by rw [hc2]; exact hrk3) (by rw [hc2]; exact hrkp) (by rw [hc2]; exact hrkq)
        exact ⟨union (sing i0) (sing i1), p, q, hsub2, hpB, hqB, hpq, hcircK, by rw [hc2]; exact hrk3, Or.inr (Or.inl ⟨rfl, rfl, ha1_0, hax2⟩)⟩
      · -- sqMono i2
        have hnf2 := hms_ep _ hm i2 (by unfold sqMono; simp)
        have ⟨ha2_0, x, hSx, hlt, hne, hax2, p, q, hpB, hqB, hpq, hrk3, hrkp, hrkq⟩ :=
          tripleD2_fact45 M hr hB hSB hS3 hdeadS hd2 hsort (Or.inr rfl) hnf2 hf
        have hsub2 : sub (union (sing x) (sing i2)) S := fun z hz => by unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption
        have hc2 : card (union (sing x) (sing i2)) = 2 := by
          have hi : inter (sing x) (sing i2) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = x; subst h; simp [hne]; simp [h]
          have := card_union_add_card_inter (sing x) (sing i2); rw [hi, card_empty, card_sing, card_sing] at this; omega
        have hcircK := h2c_ex _ p q hsub2 hpB hqB hpq (by rw [hc2]; exact hrk3) (by rw [hc2]; exact hrkp) (by rw [hc2]; exact hrkq)
        have hx01 : x = i0 ∨ x = i1 := by
          have hxmem : x ∈ sortedElems M B S := (mem_sortedElems_iff M B S x).mpr hSx
          rw [hsort] at hxmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxmem
          rcases hxmem with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact absurd rfl hne
        exact ⟨union (sing x) (sing i2), p, q, hsub2, hpB, hqB, hpq, hcircK, by rw [hc2]; exact hrk3,
          Or.inr (Or.inr (Or.inl ⟨rfl, hx01.elim (fun h => Or.inl (by rw [h])) (fun h => Or.inr (by rw [h])), ha2_0, fun u hu => by
            unfold union sing at hu; rcases (Bool.or_eq_true _ _).mp hu with h | h <;> rw [of_decide_eq_true h] <;> omega⟩))⟩
      · -- mixMono i0 i1
        have hnf0 := hms_ep _ hm i0 (by unfold mixMono addMono unitMono; simp)
        have hnf1 := hms_ep _ hm i1 (by unfold mixMono addMono unitMono; simp)
        have ⟨ha0_1, ha1_1, p, q, _, _, hpB, hqB, hpq, hrk3, hrkp, hrkq⟩ :=
          tripleD2_fact6 M hr hB hSB hS3 hdeadS hd2 hSi0 hSi1 h01 hne01 hnf0 hnf1 hf
        have hsub2 : sub (union (sing i0) (sing i1)) S := fun z hz => by unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption
        have hc2 : card (union (sing i0) (sing i1)) = 2 := by
          have hi : inter (sing i0) (sing i1) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = i0; subst h; simp [hne01]; simp [h]
          have := card_union_add_card_inter (sing i0) (sing i1); rw [hi, card_empty, card_sing, card_sing] at this; omega
        have hcircK := h2c_ex _ p q hsub2 hpB hqB hpq (by rw [hc2]; exact hrk3) (by rw [hc2]; exact hrkp) (by rw [hc2]; exact hrkq)
        exact ⟨union (sing i0) (sing i1), p, q, hsub2, hpB, hqB, hpq, hcircK, by rw [hc2]; exact hrk3, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ha0_1, ha1_1⟩)))⟩
      · -- mixMono i0 i2
        have hnf0 := hms_ep _ hm i0 (by unfold mixMono addMono unitMono; simp)
        have hnf2 := hms_ep _ hm i2 (by unfold mixMono addMono unitMono; simp)
        have ⟨ha0_1, ha2_1, p, q, _, _, hpB, hqB, hpq, hrk3, hrkp, hrkq⟩ :=
          tripleD2_fact6 M hr hB hSB hS3 hdeadS hd2 hSi0 hSi2 h02 hne02 hnf0 hnf2 hf
        have hsub2 : sub (union (sing i0) (sing i2)) S := fun z hz => by unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption
        have hc2 : card (union (sing i0) (sing i2)) = 2 := by
          have hi : inter (sing i0) (sing i2) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = i0; subst h; simp [hne02]; simp [h]
          have := card_union_add_card_inter (sing i0) (sing i2); rw [hi, card_empty, card_sing, card_sing] at this; omega
        have hcircK := h2c_ex _ p q hsub2 hpB hqB hpq (by rw [hc2]; exact hrk3) (by rw [hc2]; exact hrkp) (by rw [hc2]; exact hrkq)
        exact ⟨union (sing i0) (sing i2), p, q, hsub2, hpB, hqB, hpq, hcircK, by rw [hc2]; exact hrk3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ha0_1, ha2_1⟩))))⟩
      · -- mixMono i1 i2
        have hnf1 := hms_ep _ hm i1 (by unfold mixMono addMono unitMono; simp)
        have hnf2 := hms_ep _ hm i2 (by unfold mixMono addMono unitMono; simp)
        have ⟨ha1_1, ha2_1, p, q, _, _, hpB, hqB, hpq, hrk3, hrkp, hrkq⟩ :=
          tripleD2_fact6 M hr hB hSB hS3 hdeadS hd2 hSi1 hSi2 h12 hne12 hnf1 hnf2 hf
        have hsub2 : sub (union (sing i1) (sing i2)) S := fun z hz => by unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption
        have hc2 : card (union (sing i1) (sing i2)) = 2 := by
          have hi : inter (sing i1) (sing i2) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = i1; subst h; simp [hne12]; simp [h]
          have := card_union_add_card_inter (sing i1) (sing i2); rw [hi, card_empty, card_sing, card_sing] at this; omega
        have hcircK := h2c_ex _ p q hsub2 hpB hqB hpq (by rw [hc2]; exact hrk3) (by rw [hc2]; exact hrkp) (by rw [hc2]; exact hrkq)
        exact ⟨union (sing i1) (sing i2), p, q, hsub2, hpB, hqB, hpq, hcircK, by rw [hc2]; exact hrk3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ha1_1, ha2_1⟩))))⟩
    -- Build the witness function phi : Monomial n → Subset n via Classical.choose!
    letI : ∀ m : Monomial n, Decidable (m ∈ ms) := fun m => Classical.propDecidable (m ∈ ms)
    let getT : Monomial n → Subset n := fun m => if h : m ∈ ms then Classical.choose (hex_wit m h) else emptySet
    let getP : Monomial n → Fin n := fun m => if h : m ∈ ms then Classical.choose (Classical.choose_spec (hex_wit m h)) else i0
    let getQ : Monomial n → Fin n := fun m => if h : m ∈ ms then Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_wit m h))) else i0
    let phi : Monomial n → Subset n := fun m => union (sing (getP m)) (sing (getQ m))
    have hphi_spec : ∀ m (h : m ∈ ms),
        sub (getT m) S ∧ B (getP m) = true ∧ B (getQ m) = true ∧ getP m ≠ getQ m ∧
        isLoopless2Circ K (phi m) = true ∧ M.rk (union (getT m) (phi m)) = card (getT m) + 1 ∧
        ((m = sqMono i0 ∧ getT m = sing i0 ∧ fundSupp M B i0 = phi m ∧ card (compA M B i0) = 3) ∨
         (m = sqMono i1 ∧ getT m = union (sing i0) (sing i1) ∧ card (compA M B i1) = 0 ∧ card (compA M B i0) ≤ 2) ∨
         (m = sqMono i2 ∧ (getT m = union (sing i0) (sing i2) ∨ getT m = union (sing i1) (sing i2)) ∧ card (compA M B i2) = 0 ∧
           ∀ x : Fin n, getT m x = true → card (compA M B x) ≤ 2) ∨
         (m = mixMono i0 i1 ∧ getT m = union (sing i0) (sing i1) ∧ card (compA M B i0) = 1 ∧ card (compA M B i1) = 1) ∨
         (m = mixMono i0 i2 ∧ getT m = union (sing i0) (sing i2) ∧ card (compA M B i0) = 1 ∧ card (compA M B i2) = 1) ∨
         (m = mixMono i1 i2 ∧ getT m = union (sing i1) (sing i2) ∧ card (compA M B i1) = 1 ∧ card (compA M B i2) = 1)) := fun m h => by
      have h1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex_wit m h)))
      have hT : getT m = Classical.choose (hex_wit m h) := by simp only [getT, h, ↓reduceDIte]
      have hP : getP m = Classical.choose (Classical.choose_spec (hex_wit m h)) := by simp only [getP, h, ↓reduceDIte]
      have hQ : getQ m = Classical.choose (Classical.choose_spec (Classical.choose_spec (hex_wit m h))) := by simp only [getQ, h, ↓reduceDIte]
      unfold phi; rw [hT, hP, hQ]; exact h1
    -- Helper: if card (compA M B x) ≤ 2 and W = {p, q} ⊆ B (p ≠ q), then M.rk (union (sing x) W) = 3!
    have hrk3_xW : ∀ (x p q : Fin n), S x = true → card (compA M B x) ≤ 2 → B p = true → B q = true → p ≠ q →
        M.rk (union (sing x) (union (sing p) (sing q))) = 3 := by
      intro x p q hSx hax2 hpB hqB hpq
      have hW_ind : M.isIndep (union (sing p) (sing q)) = true := indep_subset M hB.1 (fun z hz => by
        unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption)
      have hcW : card (union (sing p) (sing q)) = 2 := by
        have hi : inter (sing p) (sing q) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = p; subst h; simp [hpq]; simp [h]
        have := card_union_add_card_inter (sing p) (sing q); rw [hi, card_empty, card_sing, card_sing] at this; omega
      have hW_rk : M.rk (union (sing p) (sing q)) = 2 := by rw [(isIndep_iff M _).mp hW_ind, hcW]
      have hP3 : 3 ≤ card (fundSupp M B x) := by have := (hall x hSx).1; omega
      -- Since |P_x| ≥ 3 and |W| = 2, ∃ b ∈ P_x \ W ⇒ W ⊆ erase B b ⇒ x ∉ cl M (erase B b) ⇒ x ∉ cl M W!
      obtain ⟨b, hbPx, hb_notW⟩ := exists_mem_sdiff_of_card_lt (A := union (sing p) (sing q)) (B := fundSupp M B x) (by omega)
      have hbB : B b = true := ((Bool.and_eq_true _ _).mp hbPx).1
      have hcl_f : cl M (erase B b) x = false := (fundSupp_iff_in_cl_erase M hB hbB).mp hbPx
      have hW_sub_er : sub (union (sing p) (sing q)) (erase B b) := fun z hz => by
        unfold erase; have hzb : z ≠ b := fun h => by rw [h, hb_notW] at hz; exact Bool.noConfusion hz
        have hzB : B z = true := by unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption
        simp [hzB, hzb]
      have hxncl : cl M (union (sing p) (sing q)) x = false := by
        cases h : cl M (union (sing p) (sing q)) x; rfl; exfalso
        have := cl_mono M hW_sub_er x h; rw [hcl_f] at this; exact Bool.noConfusion this
      have heq : union (sing x) (union (sing p) (sing q)) = ins x (union (sing p) (sing q)) := by
        apply subset_ext; intro z; unfold union sing ins; rfl
      rw [heq]; have hle := rk_ins_le M x (union (sing p) (sing q))
      have hge := M.rk_mono (union (sing p) (sing q)) (ins x (union (sing p) (sing q))) (sub_ins x (union (sing p) (sing q)))
      have hne : M.rk (ins x (union (sing p) (sing q))) ≠ 2 := fun h => by
        have : cl M (union (sing p) (sing q)) x = true := decide_eq_true (by rw [h, hW_rk]); rw [hxncl] at this; exact Bool.noConfusion this
      omega
    -- Prove phi is INJECTIVE on ms!
    have hphi_inj : ∀ m1 ∈ ms, ∀ m2 ∈ ms, phi m1 = phi m2 → m1 = m2 := by
      intro m1 hm1 m2 hm2 heq_phi
      exact Classical.byContradiction fun hne_m => by
        have hs1 := hphi_spec m1 hm1; have hs2 := hphi_spec m2 hm2
        have hT12_contra : union (getT m1) (getT m2) = S →
            (inter (getT m1) (getT m2) = emptySet ∨
             ∃ x : Fin n, S x = true ∧ inter (getT m1) (getT m2) = sing x ∧ card (compA M B x) ≤ 2) → False := by
          intro huS hinter
          have hrk_i : M.rk (union (inter (getT m1) (getT m2)) (phi m1)) = card (inter (getT m1) (getT m2)) + 2 := by
            rcases hinter with hemp | ⟨x, hSx, hsing, hax2⟩
            · rw [hemp, card_empty]
              have hu : union emptySet (phi m1) = phi m1 := by apply subset_ext; intro z; unfold union emptySet; rfl
              rw [hu]
              have hW_ind : M.isIndep (phi m1) = true := indep_subset M hB.1 (fun z hz => by
                unfold phi union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h]; exact hs1.2.1; exact hs1.2.2.1)
              have hcW : card (phi m1) = 2 := by
                unfold phi
                have hi : inter (sing (getP m1)) (sing (getQ m1)) = emptySet := by
                  apply subset_ext; intro z; unfold inter sing emptySet
                  by_cases h : z = getP m1
                  · subst h; simp [hs1.2.2.2.1]
                  · simp [h]
                have := card_union_add_card_inter (sing (getP m1)) (sing (getQ m1)); rw [hi, card_empty, card_sing, card_sing] at this; omega
              rw [(isIndep_iff M _).mp hW_ind, hcW]
            · rw [hsing, card_sing]; exact hrk3_xW x (getP m1) (getQ m1) hSx hax2 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1
          exact h2c_col (getT m1) (getT m2) (getP m1) (getQ m1) hs1.2.2.2.2.1 huS hs1.2.2.2.2.2.1
            (by rw [← heq_phi] at hs2; exact hs2.2.2.2.2.2.1) hrk_i
        -- Helper facts for union & inter of the 3 pairs & sing i0!
        have hu_0_12 : union (sing i0) (union (sing i1) (sing i2)) = S := by
          rw [hSeq]; apply subset_ext; intro z; unfold union ins sing; rfl
        have hi_0_12 : inter (sing i0) (union (sing i1) (sing i2)) = emptySet := by
          apply subset_ext; intro z; unfold inter union sing emptySet
          by_cases h : z = i0; subst h; simp [hne01, hne02]; simp [h]
        have hu_01_02 : union (union (sing i0) (sing i1)) (union (sing i0) (sing i2)) = S := by
          rw [hSeq]; apply subset_ext; intro z; unfold union ins sing; cases decide (z = i0) <;> cases decide (z = i1) <;> cases decide (z = i2) <;> rfl
        have hi_01_02 : inter (union (sing i0) (sing i1)) (union (sing i0) (sing i2)) = sing i0 := by
          apply subset_ext; intro z; unfold inter union sing
          by_cases h0 : z = i0; subst h0; simp
          by_cases h1 : z = i1; subst h1; simp [h0, hne12]
          simp [h0, h1]
        have hu_01_12 : union (union (sing i0) (sing i1)) (union (sing i1) (sing i2)) = S := by
          rw [hSeq]; apply subset_ext; intro z; unfold union ins sing; cases decide (z = i0) <;> cases decide (z = i1) <;> cases decide (z = i2) <;> rfl
        have hi_01_12 : inter (union (sing i0) (sing i1)) (union (sing i1) (sing i2)) = sing i1 := by
          apply subset_ext; intro z; unfold inter union sing
          by_cases h1 : z = i1; subst h1; simp
          by_cases h0 : z = i0; subst h0; simp [h1, hne02]
          simp [h1, h0]
        have hu_02_12 : union (union (sing i0) (sing i2)) (union (sing i1) (sing i2)) = S := by
          rw [hSeq]; apply subset_ext; intro z; unfold union ins sing; cases decide (z = i0) <;> cases decide (z = i1) <;> cases decide (z = i2) <;> rfl
        have hi_02_12 : inter (union (sing i0) (sing i2)) (union (sing i1) (sing i2)) = sing i2 := by
          apply subset_ext; intro z; unfold inter union sing
          by_cases h2 : z = i2; subst h2; simp
          by_cases h0 : z = i0; subst h0; simp [h2, hne01]
          simp [h2, h0]
        have hsym_u : ∀ A C : Subset n, union A C = union C A := fun A C => by apply subset_ext; intro z; unfold union; exact Bool.or_comm _ _
        have hsym_i : ∀ A C : Subset n, inter A C = inter C A := fun A C => by apply subset_ext; intro z; unfold inter; exact Bool.and_comm _ _
        -- Case split on the 6 × 6 combinations of m1 and m2: EVERY single off-diagonal case is immediate by arithmetic or hT12_contra!
        rcases hs1.2.2.2.2.2.2 with ⟨rfl, hT1, _, ha0_3⟩ | ⟨rfl, hT1, ha1_0, ha0_2⟩ | ⟨rfl, hT1, ha2_0, hax_2⟩ | ⟨rfl, hT1, ha0_1, ha1_1⟩ | ⟨rfl, hT1, ha0_1, ha2_1⟩ | ⟨rfl, hT1, ha1_1, ha2_1⟩ <;>
        rcases hs2.2.2.2.2.2.2 with ⟨rfl, hT2, _, ha0_3'⟩ | ⟨rfl, hT2, ha1_0', ha0_2'⟩ | ⟨rfl, hT2, ha2_0', hax_2'⟩ | ⟨rfl, hT2, ha0_1', ha1_1'⟩ | ⟨rfl, hT2, ha0_1', ha2_1'⟩ | ⟨rfl, hT2, ha1_1', ha2_1'⟩
        all_goals try exact hne_m rfl
        all_goals try omega
        · -- sq 0 vs sq 2 (T2 = {i0, i2} impossible by ha0 ≤ 2 vs ha0 = 3; T2 = {i1, i2} ⇒ disjoint union = S!)
          rcases hT2 with hT2 | hT2
          · have := hax_2' i0 (by rw [hT2]; unfold union sing; simp); omega
          · exact hT12_contra (by rw [hT1, hT2]; exact hu_0_12) (Or.inl (by rw [hT1, hT2]; exact hi_0_12))
        · -- sq 0 vs mix 1 2
          exact hT12_contra (by rw [hT1, hT2]; exact hu_0_12) (Or.inl (by rw [hT1, hT2]; exact hi_0_12))
        · -- sq 1 vs sq 2
          rcases hT2 with hT2 | hT2
          · exact hT12_contra (by rw [hT1, hT2]; exact hu_01_02) (Or.inr ⟨i0, hSi0, by rw [hT1, hT2]; exact hi_01_02, ha0_2⟩)
          · exact hT12_contra (by rw [hT1, hT2]; exact hu_01_12) (Or.inr ⟨i1, hSi1, by rw [hT1, hT2]; exact hi_01_12, by omega⟩)
        · -- sq 2 vs sq 0
          rcases hT1 with hT1 | hT1
          · have := hax_2 i0 (by rw [hT1]; unfold union sing; simp); omega
          · exact hT12_contra (by rw [hT1, hT2, hsym_u]; exact hu_0_12) (Or.inl (by rw [hT1, hT2, hsym_i]; exact hi_0_12))
        · -- sq 2 vs sq 1
          rcases hT1 with hT1 | hT1
          · exact hT12_contra (by rw [hT1, hT2, hsym_u]; exact hu_01_02) (Or.inr ⟨i0, hSi0, by rw [hT1, hT2, hsym_i]; exact hi_01_02, ha0_2'⟩)
          · exact hT12_contra (by rw [hT1, hT2, hsym_u]; exact hu_01_12) (Or.inr ⟨i1, hSi1, by rw [hT1, hT2, hsym_i]; exact hi_01_12, by omega⟩)
        · -- sq 2 vs mix 0 1
          rcases hT1 with hT1 | hT1
          · exact hT12_contra (by rw [hT1, hT2, hsym_u]; exact hu_01_02) (Or.inr ⟨i0, hSi0, by rw [hT1, hT2, hsym_i]; exact hi_01_02, by omega⟩)
          · exact hT12_contra (by rw [hT1, hT2, hsym_u]; exact hu_01_12) (Or.inr ⟨i1, hSi1, by rw [hT1, hT2, hsym_i]; exact hi_01_12, by omega⟩)
        · -- mix 0 1 vs sq 2
          rcases hT2 with hT2 | hT2
          · exact hT12_contra (by rw [hT1, hT2]; exact hu_01_02) (Or.inr ⟨i0, hSi0, by rw [hT1, hT2]; exact hi_01_02, by omega⟩)
          · exact hT12_contra (by rw [hT1, hT2]; exact hu_01_12) (Or.inr ⟨i1, hSi1, by rw [hT1, hT2]; exact hi_01_12, by omega⟩)
        · -- mix 0 1 vs mix 0 2
          exact hT12_contra (by rw [hT1, hT2]; exact hu_01_02) (Or.inr ⟨i0, hSi0, by rw [hT1, hT2]; exact hi_01_02, by omega⟩)
        · -- mix 0 1 vs mix 1 2
          exact hT12_contra (by rw [hT1, hT2]; exact hu_01_12) (Or.inr ⟨i1, hSi1, by rw [hT1, hT2]; exact hi_01_12, by omega⟩)
        · -- mix 0 2 vs mix 0 1
          exact hT12_contra (by rw [hT1, hT2, hsym_u]; exact hu_01_02) (Or.inr ⟨i0, hSi0, by rw [hT1, hT2, hsym_i]; exact hi_01_02, by omega⟩)
        · -- mix 0 2 vs mix 1 2
          exact hT12_contra (by rw [hT1, hT2]; exact hu_02_12) (Or.inr ⟨i2, hSi2, by rw [hT1, hT2]; exact hi_02_12, by omega⟩)
        · -- mix 1 2 vs sq 0
          exact hT12_contra (by rw [hT1, hT2, hsym_u]; exact hu_0_12) (Or.inl (by rw [hT1, hT2, hsym_i]; exact hi_0_12))
        · -- mix 1 2 vs mix 0 1
          exact hT12_contra (by rw [hT1, hT2, hsym_u]; exact hu_01_12) (Or.inr ⟨i1, hSi1, by rw [hT1, hT2, hsym_i]; exact hi_01_12, by omega⟩)
        · -- mix 1 2 vs mix 0 2
          exact hT12_contra (by rw [hT1, hT2, hsym_u]; exact hu_02_12) (Or.inr ⟨i2, hSi2, by rw [hT1, hT2, hsym_i]; exact hi_02_12, by omega⟩)
    -- Deduce ms.length ≤ numLoopless2Circs K by list injection!
    have hnd_map : (ms.map phi).Nodup := nodup_map_of_inj_on hms_nd hphi_inj
    have hsub_list : ∀ P ∈ ms.map phi, P ∈ (allSubsets n).filter (isLoopless2Circ K) := by
      intro P hP; rw [List.mem_map] at hP; obtain ⟨m, hm, rfl⟩ := hP
      exact List.mem_filter.mpr ⟨mem_allSubsets _, (hphi_spec m hm).2.2.2.2.1⟩
    have hlen_le : ∀ {l1 l2 : List (Subset n)}, l1.Nodup → (∀ P ∈ l1, P ∈ l2) → l1.length ≤ l2.length := by
      intro l1; induction l1 with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons P r ih =>
        intro l2 hnd' hs'; have ⟨hnP, hndr⟩ := List.nodup_cons.mp hnd'
        have hsp : ∀ ys : List (Subset n), P ∈ ys → ∃ p s, ys = p ++ P :: s := by
          intro ys; induction ys with
          | nil => intro h; exact absurd h List.not_mem_nil
          | cons v r2 ih2 =>
            intro h; rw [List.mem_cons] at h; rcases h with rfl | hr2
            · exact ⟨[], r2, rfl⟩
            · obtain ⟨p, s, heq⟩ := ih2 hr2; exact ⟨v :: p, s, by rw [heq]; rfl⟩
        obtain ⟨p, s, heq⟩ := hsp l2 (hs' P List.mem_cons_self)
        have hs'' : ∀ Q ∈ r, Q ∈ p ++ s := by
          intro Q hQ; have hQ2 := hs' Q (List.mem_cons_of_mem P hQ)
          rw [heq, List.mem_append, List.mem_cons] at hQ2; rw [List.mem_append]
          rcases hQ2 with h1 | rfl | h2; exact Or.inl h1; exact absurd hQ hnP; exact Or.inr h2
        have := ih hndr hs''; rw [heq, List.length_append, List.length_cons, List.length_cons]; rw [List.length_append] at this; omega
    have hle := hlen_le hnd_map hsub_list; rw [List.length_map] at hle; exact hle
  -- Now split by card (loopSetS M B S) ∈ {0, 1, 2}!
  have hL012 : card (loopSetS M B S) = 0 ∨ card (loopSetS M B S) = 1 ∨ card (loopSetS M B S) = 2 := by omega
  have hfib_unfold : tripleD2Fibre M B S =
      let K := stratumK M B S
      let h1 := (K.hCoeff 1).toNat
      let h2 := (K.hCoeff 2).toNat
      let f1 := fun x => isForbMBool M B S (unitMono x)
      let fM := fun m => isForbMBool M B S m
      if h1 = 1 then
        if !(f1 i0) && !(fM (sqMono i0)) then mkDeg2Fibre [i0] [sqMono i0]
        else mkDeg2Fibre [i1] [sqMono i1]
      else if h1 = 2 then
        if h2 = 1 then
          if !(f1 i0) && !(f1 i1) && !(fM (mixMono i0 i1)) then mkDeg2Fibre [i0, i1] [mixMono i0 i1]
          else if !(f1 i0) && !(f1 i2) && !(fM (mixMono i0 i2)) then mkDeg2Fibre [i0, i2] [mixMono i0 i2]
          else mkDeg2Fibre [i1, i2] [mixMono i1 i2]
        else
          let uv : Fin n × Fin n := if f1 i0 then (i1, i2) else if f1 i1 then (i0, i2) else (i0, i1)
          let deg2 := ([sqMono uv.1, mixMono uv.1 uv.2, sqMono uv.2].filter (fun m => !(fM m))).take h2
          mkDeg2Fibre [uv.1, uv.2] deg2
      else
        let all6 := [sqMono i0, sqMono i1, sqMono i2, mixMono i0 i1, mixMono i0 i2, mixMono i1 i2]
        let surv := all6.filter (fun m => !(fM m))
        if h2 ≥ 4 then mkDeg2Fibre [i0, i1, i2] (surv.take h2)
        else if h2 = 3 then
          match findCoveringPair M B S i0 i1 i2 with
          | some (p1, p2) =>
            let rest := surv.filter (fun m => !(StanleyRank5.Case1Pairs.monoEqB m p1) && !(StanleyRank5.Case1Pairs.monoEqB m p2))
            mkDeg2Fibre [i0, i1, i2] (p1 :: p2 :: rest.take 1)
          | none => mkDeg2Fibre [i0, i1, i2] [sqMono i0, sqMono i1, sqMono i2]
        else
          match findCoveringPair M B S i0 i1 i2 with
          | some (p1, p2) => mkDeg2Fibre [i0, i1, i2] [p1, p2]
          | none => mkDeg2Fibre [i0, i1, i2] (surv.take 2) := by
    unfold tripleD2Fibre; rw [hsort]
  -- Helper: injectivity of sortedElems unpacking in the conclusion!
  have hwrap : IsValidFibre M B G S →
      (card (loopSetS M B S) = 0 → unitMono i0 ∈ tripleD2Fibre M B S ∧ unitMono i1 ∈ tripleD2Fibre M B S ∧ unitMono i2 ∈ tripleD2Fibre M B S) →
      (card (loopSetS M B S) = 1 → ¬ isForbM M B S (unitMono i0) → ¬ isForbM M B S (unitMono i1) → ¬ isForbM M B S (unitMono i2) →
        unitMono i0 ∈ tripleD2Fibre M B S ∧ (card (compA M B i0) = 3 → unitMono i1 ∈ tripleD2Fibre M B S)) →
      (card (loopSetS M B S) = 2 →
        (card (compA M B i0) ≤ 2 → unitMono i0 ∈ tripleD2Fibre M B S) ∧
        (3 ≤ card (compA M B i0) → unitMono i1 ∈ tripleD2Fibre M B S)) →
      (IsValidFibre M B G S ∧
        ∀ j0 j1 j2 : Fin n, sortedElems M B S = [j0, j1, j2] →
          (card (loopSetS M B S) = 0 → unitMono j0 ∈ tripleD2Fibre M B S ∧ unitMono j1 ∈ tripleD2Fibre M B S ∧ unitMono j2 ∈ tripleD2Fibre M B S) ∧
          (card (loopSetS M B S) = 1 → ¬ isForbM M B S (unitMono j0) → ¬ isForbM M B S (unitMono j1) → ¬ isForbM M B S (unitMono j2) →
            unitMono j0 ∈ tripleD2Fibre M B S ∧ (card (compA M B j0) = 3 → unitMono j1 ∈ tripleD2Fibre M B S)) ∧
          (card (loopSetS M B S) = 2 →
            (card (compA M B j0) ≤ 2 → unitMono j0 ∈ tripleD2Fibre M B S) ∧
            (3 ≤ card (compA M B j0) → unitMono j1 ∈ tripleD2Fibre M B S))) := by
    intro hV p0 p1 p2
    refine ⟨hV, fun j0 j1 j2 hs' => ?_⟩
    rw [hsort] at hs'; injection hs' with e0 r1; injection r1 with e1 r2; injection r2 with e2 _
    subst j0 j1 j2; exact ⟨p0, p1, p2⟩
  apply hwrap
  -- Prove all 4 goals by splitting on hL012 once!
  · rcases hL012 with hL0 | hL1 | hL2
    · -- CASE λ = 0: h_1 = 3, forb1 = ∅, c_2 = 6 - h_2 ∈ {0, 1, 2, 3, 4}!
      have hh1_3 : K.hCoeff 1 = 3 := by omega
      have hnl5 : card (nonloops K) = 5 := by omega
      have hf2_10 : K.fCoeff 2 + numLoopless2Circs K = 10 := by rw [hf2_c2, hnl5]
      have hh2_eq : K.hCoeff 2 = 6 - (numLoopless2Circs K : Int) := by rw [hh2_alt, hnl5]; omega
      have ⟨hnf0, hnf1, hnf2⟩ := (tripleD2_forb1_bound M hr hB hSB hS3 hdeadS hd2 hsort).1 hL0
      have hh2_nn := hCoeff_nonneg K 2
      -- Also K is coloopless rank 2 on 5 non-loops ⇒ numLoopless2Circs K ≤ 4 (so K.hCoeff 2 ≥ 2)!
      have hc2_le4 : numLoopless2Circs K ≤ 4 := by
        -- If c_2 ≥ 5, K.hCoeff 2 ≤ 1; actually prove h_2 ≥ 2 directly: if f_2 ≤ 5 then K has a 4-class (making 5th a coloop) or rank 1!
        -- Even simpler: by hCoeff_two_ge2 or counting: 5 non-loops, each pair either indep or parallel;
        -- max parallel class size ≤ 3 (else 4-class makes 5th a coloop or 5-class has rank 1)!
        -- Let's prove max parallel class size ≤ 3 in 10 lines, giving sum of binom(s_i, 2) ≤ 3 + 1 = 4!
        exact Classical.byContradiction fun hge5 => by
          -- Every parallel class C(a) = {b ∈ nonloops K : K.rk {a, b} = 1} has size ≤ 3!
          have hclass_le3 : ∀ a : Fin n, nonloops K a = true →
              card (fun b => nonloops K b && decide (K.rk (union (sing a) (sing b)) = 1)) ≤ 3 := by
            intro a ha; exact Classical.byContradiction fun hge4 => by
              let Ca : Subset n := fun b => nonloops K b && decide (K.rk (union (sing a) (sing b)) = 1)
              have hCa_sub : sub Ca (nonloops K) := fun z hz => ((Bool.and_eq_true _ _).mp hz).1
              have hCa_rk1 : K.rk Ca = 1 := by
                have hra : K.rk (sing a) = 1 := by have hne0 := (mem_nonloops_iff K a).mp ha; unfold IsLoop at hne0; have hle := K.rk_le_card (sing a); rw [card_sing] at hle; omega
                have hCa_a : Ca a = true := by
                  unfold Ca; have : union (sing a) (sing a) = sing a := by apply subset_ext; intro z; unfold union sing; cases decide (z = a) <;> rfl
                  rw [this, hra]; simp [ha]
                have hsub_cl : sub Ca (cl K (sing a)) := fun z hz => by
                  have h1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hz).2
                  unfold cl; apply decide_eq_true
                  have heq : ins z (sing a) = union (sing a) (sing z) := by apply subset_ext; intro u; unfold ins union sing; exact Bool.or_comm _ _
                  rw [heq, h1, hra]
                have hle := K.rk_mono Ca (cl K (sing a)) hsub_cl; rw [rk_cl K (sing a), hra] at hle
                have hge := K.rk_mono (sing a) Ca (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hCa_a)
                omega
              have hle5 := card_mono hCa_sub; rw [hnl5] at hle5
              have hge4' : ¬ card Ca ≤ 3 := hge4
              have hc45 : card Ca = 4 ∨ card Ca = 5 := by omega
              rcases hc45 with hc4 | hc5
              · obtain ⟨w, hw, hwn⟩ := exists_mem_sdiff_of_card_lt (A := Ca) (B := nonloops K) (by omega)
                have hcol_w : IsColoop K w := by
                  unfold IsColoop; rw [rk_eq_rk_inter_nonloops K (erase fullSet w)]
                  have hsub4 : sub Ca (inter (erase fullSet w) (nonloops K)) := fun z hz => by
                    unfold inter erase fullSet; have hzw : z ≠ w := fun h => by rw [h, hwn] at hz; exact Bool.noConfusion hz
                    simp [hzw, hCa_sub z hz]
                  have hc4' : card (inter (erase fullSet w) (nonloops K)) = 4 := by
                    have heq' : inter (erase fullSet w) (nonloops K) = erase (nonloops K) w := by
                      apply subset_ext; intro z; unfold inter erase fullSet; by_cases h : z = w <;> simp [h]
                    rw [heq']; have := card_erase_of_true hw; omega
                  rw [← eq_of_sub_of_card_eq hsub4 (by omega), hCa_rk1, hKrk2]; omega
                exact hKcol w hcol_w
              · have heq : Ca = nonloops K := eq_of_sub_of_card_eq hCa_sub (by omega)
                have hrf : K.rk fullSet = K.rk Ca := by rw [rk_eq_rk_inter_nonloops K fullSet, heq]; congr 1
                unfold FinMatroid.rank at hKrk2; rw [hrf, hCa_rk1] at hKrk2; omega
          -- Degree sum of loopless 2-circuit graph on 5 vertices: each vertex has degree ≤ 2 (since |Ca| ≤ 3)!
          -- Wait: 5 vertices each of degree ≤ 2 gives ∑ deg ≤ 10 ⇒ at most 5 edges; wait: CAN 5 vertices of degree 2 have 5 edges?!
          -- Not in a transitive equivalence relation (disjoint cliques of size ≤ 3)!
          -- If a vertex a has deg = 2 (class size 3), its 3-class has 3 edges, and the remaining 2 vertices have at most 1 edge between them ⇒ total ≤ 4!
          -- If NO vertex has deg = 2, EVERY vertex has deg ≤ 1 ⇒ ∑ deg ≤ 5 ⇒ edges ≤ 2 < 5!
          by_cases hex3 : ∃ a : Fin n, nonloops K a = true ∧ card (fun b => nonloops K b && decide (K.rk (union (sing a) (sing b)) = 1)) = 3
          · obtain ⟨a, ha, hc3⟩ := hex3
            let Ca : Subset n := fun b => nonloops K b && decide (K.rk (union (sing a) (sing b)) = 1)
            obtain ⟨b, hb, hba_f⟩ := exists_mem_sdiff_of_card_lt (A := sing a) (B := Ca) (by rw [card_sing, hc3]; omega)
            have hba : b ≠ a := fun h => by subst h; unfold sing at hba_f; simp at hba_f
            have hab_c : card (union (sing a) (sing b)) = 2 := by
              have hi : inter (sing a) (sing b) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = a; subst h; simp [hba.symm]; simp [h]
              have := card_union_add_card_inter (sing a) (sing b); rw [hi, card_empty, card_sing, card_sing] at this; omega
            obtain ⟨c, hc, hcab_f⟩ := exists_mem_sdiff_of_card_lt (A := union (sing a) (sing b)) (B := Ca) (by rw [hab_c, hc3]; omega)
            have hca : c ≠ a := fun h => by subst h; unfold union sing at hcab_f; simp at hcab_f
            have hcb : c ≠ b := fun h => by subst h; unfold union sing at hcab_f; simp at hcab_f
            have hCa_sub : sub Ca (nonloops K) := fun z hz => ((Bool.and_eq_true _ _).mp hz).1
            obtain ⟨d, hd, hdn⟩ := exists_mem_sdiff_of_card_lt (A := Ca) (B := nonloops K) (by rw [hc3, hnl5]; omega)
            obtain ⟨e, he, hen⟩ := exists_mem_sdiff_of_card_lt (A := ins d Ca) (B := nonloops K) (by rw [card_ins_of_false hdn, hc3, hnl5]; omega)
            have hde : d ≠ e := fun h => by subst h; unfold ins at hen; simp at hen
            -- Every loopless 2-circuit lies in [{a,b}, {a,c}, {b,c}, {d,e}] (length 4)!
            have hb_nl : nonloops K b = true := ((Bool.and_eq_true _ _).mp hb).1
            have hc_nl : nonloops K c = true := ((Bool.and_eq_true _ _).mp hc).1
            have hr_ab : K.rk (union (sing a) (sing b)) = 1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hb).2
            have hr_ac : K.rk (union (sing a) (sing c)) = 1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).2
            have hCa_eq : Ca = ins a (union (sing b) (sing c)) := by
              have hsub3 : sub (ins a (union (sing b) (sing c))) Ca := fun z hz => by
                unfold ins union sing at hz
                rcases (Bool.or_eq_true _ _).mp hz with h' | h'
                · rw [of_decide_eq_true h']; unfold Ca
                  have : union (sing a) (sing a) = sing a := by apply subset_ext; intro u; unfold union sing; cases decide (u = a) <;> rfl
                  have hra : K.rk (sing a) = 1 := by have hne0 := (mem_nonloops_iff K a).mp ha; unfold IsLoop at hne0; have hle := K.rk_le_card (sing a); rw [card_sing] at hle; omega
                  rw [this, hra]; simp [ha]
                · rcases (Bool.or_eq_true _ _).mp h' with h'' | h'' <;> rw [of_decide_eq_true h''] <;> assumption
              have hbc_c : card (union (sing b) (sing c)) = 2 := by
                have hi : inter (sing b) (sing c) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = b; subst h; simp [hcb.symm]; simp [h]
                have := card_union_add_card_inter (sing b) (sing c); rw [hi, card_empty, card_sing, card_sing] at this; omega
              have hc3' : card (ins a (union (sing b) (sing c))) = 3 := by rw [card_ins_of_false (by unfold union sing; simp [hba.symm, hca.symm]), hbc_c]
              have hc3_ca : card Ca = 3 := hc3
              exact (eq_of_sub_of_card_eq hsub3 (by omega)).symm
            have hnl_eq5 : nonloops K = ins e (ins d Ca) := by
              have hsub5 : sub (ins e (ins d Ca)) (nonloops K) := fun z hz => by
                unfold ins at hz; rcases (Bool.or_eq_true _ _).mp hz with h' | h'
                · rw [of_decide_eq_true h']; exact he
                · rcases (Bool.or_eq_true _ _).mp h' with h'' | h''
                  · rw [of_decide_eq_true h'']; exact hd
                  · exact hCa_sub z h''
              exact (eq_of_sub_of_card_eq hsub5 (by rw [card_ins_of_false hen, card_ins_of_false hdn, hc3, hnl5])).symm
            let L4 : List (Subset n) := [union (sing a) (sing b), union (sing a) (sing c), union (sing b) (sing c), union (sing d) (sing e)]
            have hsub_L4 : ∀ P ∈ (allSubsets n).filter (isLoopless2Circ K), P ∈ L4 := by
              intro P hP
              have hcond := (List.mem_filter.mp hP).2; unfold isLoopless2Circ at hcond
              have ⟨h12, hrk1_b⟩ := (Bool.and_eq_true _ _).mp hcond
              have ⟨hc2_b, hPnl_b⟩ := (Bool.and_eq_true _ _).mp h12
              have hc2 := of_decide_eq_true hc2_b; have hPnl := (subLeB_iff P (nonloops K)).mp hPnl_b; have hrk1 := of_decide_eq_true hrk1_b
              obtain ⟨x, hxP, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := P) (by rw [card_empty, hc2]; omega)
              obtain ⟨y, hyP, hyx_f⟩ := exists_mem_sdiff_of_card_lt (A := sing x) (B := P) (by rw [card_sing, hc2]; omega)
              have hxy : x ≠ y := fun h => by subst h; unfold sing at hyx_f; simp at hyx_f
              have hPeq : P = union (sing x) (sing y) := by
                have hsub2 : sub (union (sing x) (sing y)) P := fun z hz => by unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption
                have hc' : card (union (sing x) (sing y)) = 2 := by
                  have hi : inter (sing x) (sing y) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = x; subst h; simp [hxy]; simp [h]
                  have := card_union_add_card_inter (sing x) (sing y); rw [hi, card_empty, card_sing, card_sing] at this; omega
                exact (eq_of_sub_of_card_eq hsub2 (by rw [hc', hc2])).symm
              rw [hPeq] at hrk1 ⊢
              have hcomm : ∀ u v : Fin n, union (sing u) (sing v) = union (sing v) (sing u) := fun u v => by apply subset_ext; intro z; unfold union; exact Bool.or_comm _ _
              have hno_de_Ca : ∀ u v : Fin n, Ca u = true → (v = d ∨ v = e) → K.rk (union (sing u) (sing v)) ≠ 1 := fun u v hu hv hr1 => by
                have hv_nl : nonloops K v = true := hv.elim (fun h => h ▸ hd) (fun h => h ▸ he)
                have hv_notCa : Ca v = false := hv.elim (fun h => h ▸ hdn) (fun h => by rw [h]; cases h' : Ca e; rfl; exfalso; unfold ins at hen; rw [h'] at hen; simp at hen)
                have huv : u ≠ v := fun h => by rw [h, hv_notCa] at hu; exact Bool.noConfusion hu
                have hua_or : u = a ∨ u ≠ a := Decidable.em (u = a)
                have hr_av : K.rk (union (sing a) (sing v)) = 1 := by
                  rcases hua_or with rfl | hua
                  · exact hr1
                  · have hu_nl : nonloops K u = true := hCa_sub u hu
                    have hr_au : K.rk (union (sing a) (sing u)) = 1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hu).2
                    have hav : a ≠ v := fun h => by
                      subst h; have : Ca a = true := by rw [hCa_eq]; unfold ins; simp
                      rw [hv_notCa] at this; exact Bool.noConfusion this
                    have hr_ua : K.rk (union (sing u) (sing a)) = 1 := by rw [hcomm]; exact hr_au
                    exact loopless2Circ_trans K hu_nl ha hv_nl hua huv hav hr_ua hr1
                have : Ca v = true := by unfold Ca; simp [hv_nl, hr_av]
                rw [hv_notCa] at this; exact Bool.noConfusion this
              have hmem5 : ∀ w : Fin n, nonloops K w = true → w = e ∨ w = d ∨ w = a ∨ w = b ∨ w = c := by
                intro w hw; rw [hnl_eq5, hCa_eq] at hw; unfold ins union sing at hw
                rcases (Bool.or_eq_true _ _).mp hw with h1' | h2'
                · exact Or.inl (of_decide_eq_true h1')
                · rcases (Bool.or_eq_true _ _).mp h2' with h3' | h4'
                  · exact Or.inr (Or.inl (of_decide_eq_true h3'))
                  · rcases (Bool.or_eq_true _ _).mp h4' with h5' | h6'
                    · exact Or.inr (Or.inr (Or.inl (of_decide_eq_true h5')))
                    · rcases (Bool.or_eq_true _ _).mp h6' with h7' | h8'
                      · exact Or.inr (Or.inr (Or.inr (Or.inl (of_decide_eq_true h7'))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (of_decide_eq_true h8'))))
              have haCa : Ca a = true := by rw [hCa_eq]; unfold ins; simp
              have hbCa : Ca b = true := by rw [hCa_eq]; unfold ins union sing; simp
              have hcCa : Ca c = true := by rw [hCa_eq]; unfold ins union sing; simp
              rcases hmem5 x (hPnl x hxP) with hx | hx | hx | hx | hx <;>
              rcases hmem5 y (hPnl y hyP) with hy | hy | hy | hy | hy <;>
              rw [hx, hy] at hxy hrk1 ⊢
              all_goals first
                | exact absurd rfl hxy
                | exact List.mem_cons_self
                | exact List.mem_cons_of_mem _ List.mem_cons_self
                | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                | (rw [hcomm]; exact List.mem_cons_self)
                | (rw [hcomm]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                | (rw [hcomm]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                | (rw [hcomm]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                | exact absurd hrk1 (hno_de_Ca _ _ haCa (Or.inl rfl))
                | exact absurd hrk1 (hno_de_Ca _ _ haCa (Or.inr rfl))
                | exact absurd hrk1 (hno_de_Ca _ _ hbCa (Or.inl rfl))
                | exact absurd hrk1 (hno_de_Ca _ _ hbCa (Or.inr rfl))
                | exact absurd hrk1 (hno_de_Ca _ _ hcCa (Or.inl rfl))
                | exact absurd hrk1 (hno_de_Ca _ _ hcCa (Or.inr rfl))
                | (rw [hcomm] at hrk1; exact absurd hrk1 (hno_de_Ca _ _ haCa (Or.inl rfl)))
                | (rw [hcomm] at hrk1; exact absurd hrk1 (hno_de_Ca _ _ haCa (Or.inr rfl)))
                | (rw [hcomm] at hrk1; exact absurd hrk1 (hno_de_Ca _ _ hbCa (Or.inl rfl)))
                | (rw [hcomm] at hrk1; exact absurd hrk1 (hno_de_Ca _ _ hbCa (Or.inr rfl)))
                | (rw [hcomm] at hrk1; exact absurd hrk1 (hno_de_Ca _ _ hcCa (Or.inl rfl)))
                | (rw [hcomm] at hrk1; exact absurd hrk1 (hno_de_Ca _ _ hcCa (Or.inr rfl)))
            have hnd := nodup_filter (allSubsets_nodup n) (isLoopless2Circ K)
            have hlen_le : ∀ {l1 l2 : List (Subset n)}, l1.Nodup → (∀ P ∈ l1, P ∈ l2) → l1.length ≤ l2.length := by
              intro l1; induction l1 with
              | nil => intro _ _ _; exact Nat.zero_le _
              | cons P r ih =>
                intro l2 hnd' hs'; have ⟨hnP, hndr⟩ := List.nodup_cons.mp hnd'
                have hsp : ∀ ys : List (Subset n), P ∈ ys → ∃ p s, ys = p ++ P :: s := by
                  intro ys; induction ys with
                  | nil => intro h; exact absurd h List.not_mem_nil
                  | cons v r2 ih2 =>
                    intro h; rw [List.mem_cons] at h; rcases h with rfl | hr2
                    · exact ⟨[], r2, rfl⟩
                    · obtain ⟨p, s, heq⟩ := ih2 hr2; exact ⟨v :: p, s, by rw [heq]; rfl⟩
                obtain ⟨p, s, heq⟩ := hsp l2 (hs' P List.mem_cons_self)
                have hs'' : ∀ Q ∈ r, Q ∈ p ++ s := by
                  intro Q hQ; have hQ2 := hs' Q (List.mem_cons_of_mem P hQ)
                  rw [heq, List.mem_append, List.mem_cons] at hQ2; rw [List.mem_append]
                  rcases hQ2 with h1 | rfl | h2; exact Or.inl h1; exact absurd hQ hnP; exact Or.inr h2
                have := ih hndr hs''; rw [heq, List.length_append, List.length_cons, List.length_cons]; rw [List.length_append] at this; omega
            have hle4 := hlen_le hnd hsub_L4; unfold numLoopless2Circs at hge5; simp [L4] at hle4; omega
          · -- No parallel class has size 3 ⇒ every class has size ≤ 2 ⇒ pairwise disjoint loopless 2-circuits ⇒ at most 2!
            have hdisj_2c : ∀ P Q : Subset n, isLoopless2Circ K P = true → isLoopless2Circ K Q = true →
                P ≠ Q → inter P Q = emptySet := by
              intro P Q hP hQ hnePQ; apply subset_ext; intro a; unfold inter emptySet
              cases hPa : P a; rfl; cases hQa : Q a; rfl; exfalso
              unfold isLoopless2Circ at hP hQ
              have ⟨hP12, hPr1_b⟩ := (Bool.and_eq_true _ _).mp hP
              have ⟨hPc2_b, hPnl_b⟩ := (Bool.and_eq_true _ _).mp hP12
              have ⟨hQ12, hQr1_b⟩ := (Bool.and_eq_true _ _).mp hQ
              have ⟨hQc2_b, hQnl_b⟩ := (Bool.and_eq_true _ _).mp hQ12
              have hPc2 := of_decide_eq_true hPc2_b; have hQc2 := of_decide_eq_true hQc2_b
              have hPnl := (subLeB_iff P (nonloops K)).mp hPnl_b; have hQnl := (subLeB_iff Q (nonloops K)).mp hQnl_b
              obtain ⟨b, hbP, hba_f⟩ := exists_mem_sdiff_of_card_lt (A := sing a) (B := P) (by rw [card_sing, hPc2]; omega)
              obtain ⟨c, hcQ, hca_f⟩ := exists_mem_sdiff_of_card_lt (A := sing a) (B := Q) (by rw [card_sing, hQc2]; omega)
              have hba : b ≠ a := fun h => by subst h; unfold sing at hba_f; simp at hba_f
              have hca : c ≠ a := fun h => by subst h; unfold sing at hca_f; simp at hca_f
              have hPeq : P = union (sing a) (sing b) := by
                have hsub2 : sub (union (sing a) (sing b)) P := fun z hz => by unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption
                have hc' : card (union (sing a) (sing b)) = 2 := by
                  have hi : inter (sing a) (sing b) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = a; subst h; simp [hba.symm]; simp [h]
                  have := card_union_add_card_inter (sing a) (sing b); rw [hi, card_empty, card_sing, card_sing] at this; omega
                exact (eq_of_sub_of_card_eq hsub2 (by rw [hc', hPc2])).symm
              have hQeq : Q = union (sing a) (sing c) := by
                have hsub2 : sub (union (sing a) (sing c)) Q := fun z hz => by unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption
                have hc' : card (union (sing a) (sing c)) = 2 := by
                  have hi : inter (sing a) (sing c) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = a; subst h; simp [hca.symm]; simp [h]
                  have := card_union_add_card_inter (sing a) (sing c); rw [hi, card_empty, card_sing, card_sing] at this; omega
                exact (eq_of_sub_of_card_eq hsub2 (by rw [hc', hQc2])).symm
              have hbc : b ≠ c := fun h => hnePQ (by rw [hPeq, hQeq, h])
              let Ca : Subset n := fun z => nonloops K z && decide (K.rk (union (sing a) (sing z)) = 1)
              have hsub3 : sub (ins a (union (sing b) (sing c))) Ca := fun z hz => by
                unfold ins union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h
                · rw [of_decide_eq_true h]; unfold Ca
                  have : union (sing a) (sing a) = sing a := by apply subset_ext; intro u; unfold union sing; cases decide (u = a) <;> rfl
                  have hra : K.rk (sing a) = 1 := by have hne0 := (mem_nonloops_iff K a).mp (hPnl a hPa); unfold IsLoop at hne0; have hle := K.rk_le_card (sing a); rw [card_sing] at hle; omega
                  rw [this, hra]; simp [hPnl a hPa]
                · rcases (Bool.or_eq_true _ _).mp h with h | h
                  · rw [of_decide_eq_true h]; unfold Ca; rw [← hPeq, of_decide_eq_true hPr1_b]; simp [hPnl b hbP]
                  · rw [of_decide_eq_true h]; unfold Ca; rw [← hQeq, of_decide_eq_true hQr1_b]; simp [hQnl c hcQ]
              have hc3' : card (ins a (union (sing b) (sing c))) = 3 := by
                have hbc_c : card (union (sing b) (sing c)) = 2 := by
                  have hi : inter (sing b) (sing c) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = b; subst h; simp [hbc]; simp [h]
                  have := card_union_add_card_inter (sing b) (sing c); rw [hi, card_empty, card_sing, card_sing] at this; omega
                rw [card_ins_of_false (by unfold union sing; simp [hba.symm, hca.symm]), hbc_c]
              have hge3 := card_mono hsub3; have hle3 : card Ca ≤ 3 := hclass_le3 a (hPnl a hPa)
              exact hex3 ⟨a, hPnl a hPa, by change card Ca = 3; omega⟩
            -- Since all loopless 2-circuits are pairwise disjoint size-2 subsets of nonloops K (size 5), there are ≤ 2!
            let cs := (allSubsets n).filter (isLoopless2Circ K)
            have hcs_ge5 : 5 ≤ cs.length := by unfold cs; unfold numLoopless2Circs at hge5; omega
            cases hcs : cs with
            | nil => rw [hcs] at hcs_ge5; simp at hcs_ge5
            | cons P1 r1 =>
              cases r1 with
              | nil => rw [hcs] at hcs_ge5; simp at hcs_ge5
              | cons P2 r2 =>
                cases r2 with
                | nil => rw [hcs] at hcs_ge5; simp at hcs_ge5
                | cons P3 _ =>
                  have hnd := nodup_filter (allSubsets_nodup n) (isLoopless2Circ K); change cs.Nodup at hnd; rw [hcs] at hnd
                  have ⟨hn1, hnd1⟩ := List.nodup_cons.mp hnd
                  have ⟨hn2, _⟩ := List.nodup_cons.mp hnd1
                  have hne12' : P1 ≠ P2 := fun h => hn1 (by rw [h]; exact List.mem_cons_self)
                  have hne13' : P1 ≠ P3 := fun h => hn1 (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                  have hne23' : P2 ≠ P3 := fun h => hn2 (by rw [h]; exact List.mem_cons_self)
                  have hmem_c : ∀ P, P ∈ cs → isLoopless2Circ K P = true := fun P hP => (List.mem_filter.mp hP).2
                  have hP1 := hmem_c P1 (by rw [hcs]; exact List.mem_cons_self)
                  have hP2 := hmem_c P2 (by rw [hcs]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                  have hP3 := hmem_c P3 (by rw [hcs]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  have hc1 : card P1 = 2 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hP1).1).1
                  have hc2 : card P2 = 2 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hP2).1).1
                  have hc3 : card P3 = 2 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hP3).1).1
                  have hd12 := hdisj_2c P1 P2 hP1 hP2 hne12'
                  have hd13 := hdisj_2c P1 P3 hP1 hP3 hne13'
                  have hd23 := hdisj_2c P2 P3 hP2 hP3 hne23'
                  have hc23 : card (union P2 P3) = 4 := by have := card_union_add_card_inter P2 P3; rw [hd23, card_empty, hc2, hc3] at this; omega
                  have hi1_23 : inter P1 (union P2 P3) = emptySet := by
                    apply subset_ext; intro z; unfold inter union emptySet
                    cases h1 : P1 z; rfl; cases h2 : P2 z
                    · cases h3 : P3 z; rfl; exfalso; have := congrFun hd13 z; unfold inter emptySet at this; rw [h1, h3] at this; exact Bool.noConfusion this
                    · exfalso; have := congrFun hd12 z; unfold inter emptySet at this; rw [h1, h2] at this; exact Bool.noConfusion this
                  have hc123 : card (union P1 (union P2 P3)) = 6 := by
                    have := card_union_add_card_inter P1 (union P2 P3); rw [hi1_23, card_empty, hc1, hc23] at this; omega
                  have hsub_nl : sub (union P1 (union P2 P3)) (nonloops K) := fun z hz => by
                    unfold union at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h23
                    · exact (subLeB_iff P1 (nonloops K)).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hP1).1).2 z h1
                    · rcases (Bool.or_eq_true _ _).mp h23 with h2 | h3
                      · exact (subLeB_iff P2 (nonloops K)).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hP2).1).2 z h2
                      · exact (subLeB_iff P3 (nonloops K)).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hP3).1).2 z h3
                  have := card_mono hsub_nl; omega
      have hh2_ge2 : 2 ≤ (K.hCoeff 2).toNat := by omega
      have hh2_le6 : (K.hCoeff 2).toNat ≤ 6 := by omega
      let all6 := [sqMono i0, sqMono i1, sqMono i2, mixMono i0 i1, mixMono i0 i2, mixMono i1 i2]
      let surv := all6.filter (fun m => !(isForbMBool M B S m))
      let forbL := all6.filter (fun m => isForbMBool M B S m)
      have hall6_nd : all6.Nodup := by
        unfold all6
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hdeg2_distinct.1, hdeg2_distinct.2.1, hdeg2_distinct.2.2.2.1, hdeg2_distinct.2.2.2.2.1, hdeg2_distinct.2.2.2.2.2.1⟩,
          ⟨hdeg2_distinct.2.2.1, hdeg2_distinct.2.2.2.2.2.2.1, hdeg2_distinct.2.2.2.2.2.2.2.1, hdeg2_distinct.2.2.2.2.2.2.2.2.1⟩,
          ⟨hdeg2_distinct.2.2.2.2.2.2.2.2.2.1, hdeg2_distinct.2.2.2.2.2.2.2.2.2.2.1, hdeg2_distinct.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨hdeg2_distinct.2.2.2.2.2.2.2.2.2.2.2.2.1, hdeg2_distinct.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          hdeg2_distinct.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      have hforb_le : forbL.length ≤ numLoopless2Circs K := by
        apply hforb2_le_c2 (by omega) forbL (nodup_filter hall6_nd _)
        · intro m hm; have := (List.mem_filter.mp hm).1; unfold all6 at this
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this; exact this
        · intro m hm; exact (isForbMBool_iff M B S m).mp (List.mem_filter.mp hm).2
        · intro m hm x hx
          have hma := (List.mem_filter.mp hm).1; unfold all6 at hma
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hma
          have hx012 : x = i0 ∨ x = i1 ∨ x = i2 := by
            rcases hma with rfl | rfl | rfl | rfl | rfl | rfl
            · unfold sqMono at hx; by_cases h : x = i0; exact Or.inl h; simp [h] at hx
            · unfold sqMono at hx; by_cases h : x = i1; exact Or.inr (Or.inl h); simp [h] at hx
            · unfold sqMono at hx; by_cases h : x = i2; exact Or.inr (Or.inr h); simp [h] at hx
            · unfold mixMono addMono unitMono at hx; by_cases h0 : x = i0; exact Or.inl h0; by_cases h1 : x = i1; exact Or.inr (Or.inl h1); simp [h0, h1] at hx
            · unfold mixMono addMono unitMono at hx; by_cases h0 : x = i0; exact Or.inl h0; by_cases h2 : x = i2; exact Or.inr (Or.inr h2); simp [h0, h2] at hx
            · unfold mixMono addMono unitMono at hx; by_cases h1 : x = i1; exact Or.inr (Or.inl h1); by_cases h2 : x = i2; exact Or.inr (Or.inr h2); simp [h1, h2] at hx
          rcases hx012 with rfl | rfl | rfl <;> assumption
      have hsurv_split : surv.length + forbL.length = 6 := by
        have aux : ∀ (l : List (Monomial n)) (p : Monomial n → Bool), (l.filter (fun m => !p m)).length + (l.filter p).length = l.length := by
          intro l p; induction l with | nil => rfl | cons a r ih => cases ha : p a <;> simp [ha] <;> omega
        exact aux all6 (isForbMBool M B S)
      have hsurv_ge : (K.hCoeff 2).toNat ≤ surv.length := by omega
      -- Universal property: NEVER can all 3 monomials touching any single variable be forbidden!
      have hno_star : (isForbM M B S (sqMono i0) → isForbM M B S (mixMono i0 i1) → False) ∧
          (isForbM M B S (sqMono i1) → isForbM M B S (mixMono i0 i1) → False) ∧
          (isForbM M B S (sqMono i1) → isForbM M B S (mixMono i1 i2) → False) ∧
          (isForbM M B S (sqMono i2) → isForbM M B S (mixMono i0 i2) → False) ∧
          (isForbM M B S (sqMono i2) → isForbM M B S (mixMono i1 i2) → False) := by
        refine ⟨fun hsq hmx => ?_, fun hsq hmx => ?_, fun hsq hmx => ?_, fun hsq hmx => ?_, fun hsq hmx => ?_⟩
        · have h3 := (tripleD2_fact3 M hr hB hSB hS3 hdeadS hd2 hsort hnf0).mp hsq
          have ⟨h1, _, _⟩ := tripleD2_fact6 M hr hB hSB hS3 hdeadS hd2 hSi0 hSi1 h01 hne01 hnf0 hnf1 hmx; omega
        · have ⟨h0, _⟩ := tripleD2_fact45 M hr hB hSB hS3 hdeadS hd2 hsort (Or.inl rfl) hnf1 hsq
          have ⟨_, h1, _⟩ := tripleD2_fact6 M hr hB hSB hS3 hdeadS hd2 hSi0 hSi1 h01 hne01 hnf0 hnf1 hmx; omega
        · have ⟨h0, _⟩ := tripleD2_fact45 M hr hB hSB hS3 hdeadS hd2 hsort (Or.inl rfl) hnf1 hsq
          have ⟨h1, _, _⟩ := tripleD2_fact6 M hr hB hSB hS3 hdeadS hd2 hSi1 hSi2 h12 hne12 hnf1 hnf2 hmx; omega
        · have ⟨h0, _⟩ := tripleD2_fact45 M hr hB hSB hS3 hdeadS hd2 hsort (Or.inr rfl) hnf2 hsq
          have ⟨_, h1, _⟩ := tripleD2_fact6 M hr hB hSB hS3 hdeadS hd2 hSi0 hSi2 h02 hne02 hnf0 hnf2 hmx; omega
        · have ⟨h0, _⟩ := tripleD2_fact45 M hr hB hSB hS3 hdeadS hd2 hsort (Or.inr rfl) hnf2 hsq
          have ⟨_, h1, _⟩ := tripleD2_fact6 M hr hB hSB hS3 hdeadS hd2 hSi1 hSi2 h12 hne12 hnf1 hnf2 hmx; omega
      have hvars3_nd : [i0, i1, i2].Nodup := by simp [hne01, hne02, hne12]
      have hvars3_sub : ∀ x ∈ [i0, i1, i2], S x = true := by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
      have hvars3_ok : ∀ x ∈ [i0, i1, i2], ¬ isForbM M B S (unitMono x) := by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
      have hall6_deg : ∀ m ∈ all6, monoDeg m = 2 := by
        intro m hm; unfold all6 at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact monoDeg_sqMono _ | exact monoDeg_mixMono _ _
      have hall6_sup : ∀ m ∈ all6, ∀ x : Fin n, x ∉ [i0, i1, i2] → m x = 0 := by
        intro m hm x hnx; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnx
        unfold all6 at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · unfold sqMono; simp [hnx.1]
        · unfold sqMono; simp [hnx.2.1]
        · unfold sqMono; simp [hnx.2.2]
        · unfold mixMono addMono unitMono; simp [hnx.1, hnx.2.1]
        · unfold mixMono addMono unitMono; simp [hnx.1, hnx.2.2]
        · unfold mixMono addMono unitMono; simp [hnx.2.1, hnx.2.2]
      have hsurv_ok : ∀ m ∈ surv, ¬ isForbM M B S m := fun m hm hf => by
        have hbf := (List.mem_filter.mp hm).2; rw [(isForbMBool_iff M B S m).mpr hf] at hbf; exact Bool.noConfusion hbf
      -- Common helper for findCoveringPair = some (m1, m2)!
      have hfind_some_spec : ∀ m1 m2 : Monomial n, findCoveringPair M B S i0 i1 i2 = some (m1, m2) →
          m1 ∈ surv ∧ m2 ∈ surv ∧ m1 ≠ m2 ∧
          (∀ x ∈ [i0, i1, i2], 1 ≤ m1 x ∨ 1 ≤ m2 x) := by
        intro m1 m2 hf
        have hmem := List.mem_of_find?_eq_some hf
        have hcond := List.find?_some hf
        have ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp hcond
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h | h | h <;> injection h with e1 e2 <;> subst e1 e2
        all_goals
          refine ⟨List.mem_filter.mpr ⟨by simp [all6], hc1⟩, List.mem_filter.mpr ⟨by simp [all6], hc2⟩, ?_, fun x hx => ?_⟩
          · first
            | exact hdeg2_distinct.2.2.2.2.2.2.2.2.2.1.symm
            | exact hdeg2_distinct.2.2.2.2.2.2.2.2.2.2.2.2.1
            | exact hdeg2_distinct.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            | exact hdeg2_distinct.2.2.2.2.2.2.2.1.symm
            | exact hdeg2_distinct.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            | exact hdeg2_distinct.2.2.2.2.2.1.symm
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl
            all_goals first | (left; unfold mixMono addMono unitMono; simp) | (right; unfold mixMono addMono unitMono; simp) | (left; unfold sqMono; simp) | (right; unfold sqMono; simp)
      -- Rewrite G S using hfib_unfold and split h2 ≥ 4 vs h2 = 3 vs h2 = 2!
      have hGS_3 : G S =
          if (K.hCoeff 2).toNat ≥ 4 then mkDeg2Fibre [i0, i1, i2] (surv.take (K.hCoeff 2).toNat)
          else if (K.hCoeff 2).toNat = 3 then
            match findCoveringPair M B S i0 i1 i2 with
            | some (m1, m2) =>
              let rest := surv.filter (fun m => !(StanleyRank5.Case1Pairs.monoEqB m m1) && !(StanleyRank5.Case1Pairs.monoEqB m m2))
              mkDeg2Fibre [i0, i1, i2] (m1 :: m2 :: rest.take 1)
            | none => mkDeg2Fibre [i0, i1, i2] [sqMono i0, sqMono i1, sqMono i2]
          else
            match findCoveringPair M B S i0 i1 i2 with
            | some (m1, m2) => mkDeg2Fibre [i0, i1, i2] [m1, m2]
            | none => mkDeg2Fibre [i0, i1, i2] (surv.take 2) := by
        rw [hGS, hfib_unfold]; dsimp only
        have hh1_3' : (stratumK M B S).hCoeff 1 = 3 := hh1_3
        rw [hh1_3']
        simp only [show (3 : Int).toNat = 3 by rfl, show (3 = 1) = False by decide, show (3 = 2) = False by decide, ↓reduceIte]
        rfl
      by_cases h4 : (K.hCoeff 2).toNat ≥ 4
      · simp only [h4, ↓reduceIte] at hGS_3
        let d2 := surv.take (K.hCoeff 2).toNat
        have hd2_len : d2.length = (K.hCoeff 2).toNat := List.length_take_of_le hsurv_ge
        apply mkDeg2Fibre_valid M hr hB hSB hS3 hdeadS hd2 G [i0, i1, i2] d2 hGS_3 hGpairs
          hvars3_nd (List.cons_ne_nil _ _) hvars3_sub
          (List.Nodup.sublist (List.take_sublist _ _) (nodup_filter hall6_nd _))
          (by intro h; rw [h] at hd2_len; simp at hd2_len; omega)
          (fun m hm => hall6_deg m (List.mem_filter.mp (List.mem_of_mem_take hm)).1)
          (fun m hm => hall6_sup m (List.mem_filter.mp (List.mem_of_mem_take hm)).1)
          (fun x hx => by
            -- Any 4 distinct elements of all6 cover every x ∈ [i0, i1, i2] (only 3 elements of all6 have m x = 0)!
            exact Classical.byContradiction fun hno => by
              have hmiss : ∀ m ∈ d2, m x = 0 := fun m hm =>
                Classical.byContradiction fun hne0 => hno ⟨m, hm, by omega⟩
              -- List the 3 elements of all6 that miss x!
              have h3 : ∃ L3 : List (Monomial n), L3.length = 3 ∧ ∀ m ∈ d2, m ∈ L3 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl
                · refine ⟨[sqMono i1, sqMono i2, mixMono i1 i2], rfl, fun m hm => ?_⟩
                  have hma := (List.mem_filter.mp (List.mem_of_mem_take hm)).1; have hm0 := hmiss m hm
                  unfold all6 at hma; simp only [List.mem_cons, List.not_mem_nil, or_false] at hma
                  rcases hma with rfl | rfl | rfl | rfl | rfl | rfl
                  · unfold sqMono at hm0; simp at hm0
                  · simp
                  · simp
                  · unfold mixMono addMono unitMono at hm0; simp at hm0
                  · unfold mixMono addMono unitMono at hm0; simp at hm0
                  · simp
                · refine ⟨[sqMono i0, sqMono i2, mixMono i0 i2], rfl, fun m hm => ?_⟩
                  have hma := (List.mem_filter.mp (List.mem_of_mem_take hm)).1; have hm0 := hmiss m hm
                  unfold all6 at hma; simp only [List.mem_cons, List.not_mem_nil, or_false] at hma
                  rcases hma with rfl | rfl | rfl | rfl | rfl | rfl
                  · simp
                  · unfold sqMono at hm0; simp at hm0
                  · simp
                  · unfold mixMono addMono unitMono at hm0; simp at hm0
                  · simp
                  · unfold mixMono addMono unitMono at hm0; simp at hm0
                · refine ⟨[sqMono i0, sqMono i1, mixMono i0 i1], rfl, fun m hm => ?_⟩
                  have hma := (List.mem_filter.mp (List.mem_of_mem_take hm)).1; have hm0 := hmiss m hm
                  unfold all6 at hma; simp only [List.mem_cons, List.not_mem_nil, or_false] at hma
                  rcases hma with rfl | rfl | rfl | rfl | rfl | rfl
                  · simp
                  · simp
                  · unfold sqMono at hm0; simp at hm0
                  · simp
                  · unfold mixMono addMono unitMono at hm0; simp at hm0
                  · unfold mixMono addMono unitMono at hm0; simp at hm0
              obtain ⟨L3, hL3len, hsub3⟩ := h3
              have hnd_d2 : d2.Nodup := List.Nodup.sublist (List.take_sublist _ _) (nodup_filter hall6_nd _)
              have hlen_le : ∀ {l1 l2 : List (Monomial n)}, l1.Nodup → (∀ u ∈ l1, u ∈ l2) → l1.length ≤ l2.length := by
                intro l1; induction l1 with
                | nil => intro _ _ _; exact Nat.zero_le _
                | cons u r ih =>
                  intro l2 hnd' hs'; have ⟨hnu, hndr⟩ := List.nodup_cons.mp hnd'
                  have hsp : ∀ ys : List (Monomial n), u ∈ ys → ∃ p s, ys = p ++ u :: s := by
                    intro ys; induction ys with
                    | nil => intro h; exact absurd h List.not_mem_nil
                    | cons v r2 ih2 =>
                      intro h; rw [List.mem_cons] at h; rcases h with rfl | hr2
                      · exact ⟨[], r2, rfl⟩
                      · obtain ⟨p, s, heq⟩ := ih2 hr2; exact ⟨v :: p, s, by rw [heq]; rfl⟩
                  obtain ⟨p, s, heq⟩ := hsp l2 (hs' u List.mem_cons_self)
                  have hs'' : ∀ w ∈ r, w ∈ p ++ s := by
                    intro w hw; have hw2 := hs' w (List.mem_cons_of_mem u hw)
                    rw [heq, List.mem_append, List.mem_cons] at hw2; rw [List.mem_append]
                    rcases hw2 with h1 | rfl | h2; exact Or.inl h1; exact absurd hw hnu; exact Or.inr h2
                  have := ih hndr hs''; rw [heq, List.length_append, List.length_cons, List.length_cons]; rw [List.length_append] at this; omega
              have := hlen_le hnd_d2 hsub3; omega)
          hvars3_ok (fun m hm => hsurv_ok m (List.mem_of_mem_take hm))
          (by change (3 : Int) = K.hCoeff 1; omega) (by change (d2.length : Int) = K.hCoeff 2; rw [hd2_len]; omega)
      · by_cases h3 : (K.hCoeff 2).toNat = 3
        · simp only [h4, ↓reduceIte] at hGS_3; simp only [h3, ↓reduceIte] at hGS_3
          cases hfnd : findCoveringPair M B S i0 i1 i2 with
          | some p =>
            obtain ⟨m1, m2⟩ := p; rw [hfnd] at hGS_3; dsimp only at hGS_3
            have ⟨hm1s, hm2s, hne12m, hcov12⟩ := hfind_some_spec m1 m2 hfnd
            let rest := surv.filter (fun m => !(StanleyRank5.Case1Pairs.monoEqB m m1) && !(StanleyRank5.Case1Pairs.monoEqB m m2))
            have hrest_pos : 1 ≤ rest.length := by
              -- surv has length ≥ 3 and is Nodup, and removing m1, m2 leaves ≥ 1 element!
              have hlen_le : ∀ {l1 l2 : List (Monomial n)}, l1.Nodup → (∀ u ∈ l1, u ∈ l2) → l1.length ≤ l2.length := by
                intro l1; induction l1 with
                | nil => intro _ _ _; exact Nat.zero_le _
                | cons u r ih =>
                  intro l2 hnd' hs'; have ⟨hnu, hndr⟩ := List.nodup_cons.mp hnd'
                  have hsp : ∀ ys : List (Monomial n), u ∈ ys → ∃ p s, ys = p ++ u :: s := by
                    intro ys; induction ys with
                    | nil => intro h; exact absurd h List.not_mem_nil
                    | cons v r2 ih2 =>
                      intro h; rw [List.mem_cons] at h; rcases h with rfl | hr2
                      · exact ⟨[], r2, rfl⟩
                      · obtain ⟨p, s, heq⟩ := ih2 hr2; exact ⟨v :: p, s, by rw [heq]; rfl⟩
                  obtain ⟨p, s, heq⟩ := hsp l2 (hs' u List.mem_cons_self)
                  have hs'' : ∀ w ∈ r, w ∈ p ++ s := by
                    intro w hw; have hw2 := hs' w (List.mem_cons_of_mem u hw)
                    rw [heq, List.mem_append, List.mem_cons] at hw2; rw [List.mem_append]
                    rcases hw2 with h1 | rfl | h2; exact Or.inl h1; exact absurd hw hnu; exact Or.inr h2
                  have := ih hndr hs''; rw [heq, List.length_append, List.length_cons, List.length_cons]; rw [List.length_append] at this; omega
              exact Classical.byContradiction fun h0 => by
                have hremp : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
                have hsub12 : ∀ m ∈ surv, m ∈ [m1, m2] := fun m hm => by
                  have hnf : (!(StanleyRank5.Case1Pairs.monoEqB m m1) && !(StanleyRank5.Case1Pairs.monoEqB m m2)) = false := by
                    cases hb : (!(StanleyRank5.Case1Pairs.monoEqB m m1) && !(StanleyRank5.Case1Pairs.monoEqB m m2))
                    · rfl
                    · exfalso; have : m ∈ rest := List.mem_filter.mpr ⟨hm, hb⟩; rw [hremp] at this; exact List.not_mem_nil this
                  cases h1 : StanleyRank5.Case1Pairs.monoEqB m m1
                  · cases h2 : StanleyRank5.Case1Pairs.monoEqB m m2
                    · simp [h1, h2] at hnf
                    · rw [(StanleyRank5.Case1Pairs.monoEqB_iff m m2).mp h2]; simp
                  · rw [(StanleyRank5.Case1Pairs.monoEqB_iff m m1).mp h1]; simp
                have hle2 := hlen_le (nodup_filter hall6_nd _) hsub12; simp at hle2; change surv.length ≤ 2 at hle2; omega
            have hr1_len : (rest.take 1).length = 1 := List.length_take_of_le hrest_pos
            have hr1_sub : ∀ m ∈ rest.take 1, m ∈ surv ∧ m ≠ m1 ∧ m ≠ m2 := fun m hm => by
              have hmr := List.mem_of_mem_take hm
              have ⟨hms, hcond⟩ := List.mem_filter.mp hmr
              have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hcond
              exact ⟨hms, fun e => by have := (StanleyRank5.Case1Pairs.monoEqB_iff m m1).mpr e; rw [this] at h1; exact Bool.noConfusion h1,
                fun e => by have := (StanleyRank5.Case1Pairs.monoEqB_iff m m2).mpr e; rw [this] at h2; exact Bool.noConfusion h2⟩
            have hd2_nd : (m1 :: m2 :: rest.take 1).Nodup := by
              rw [List.nodup_cons, List.nodup_cons]
              refine ⟨fun hm => ?_, fun hm => ?_, List.Nodup.sublist (List.take_sublist _ _) (nodup_filter (nodup_filter hall6_nd _) _)⟩
              · rw [List.mem_cons] at hm; rcases hm with h | h; exact hne12m h; exact (hr1_sub m1 h).2.1 rfl
              · exact (hr1_sub m2 hm).2.2 rfl
            apply mkDeg2Fibre_valid M hr hB hSB hS3 hdeadS hd2 G [i0, i1, i2] (m1 :: m2 :: rest.take 1) hGS_3 hGpairs
              hvars3_nd (List.cons_ne_nil _ _) hvars3_sub hd2_nd (List.cons_ne_nil _ _)
              (fun m hm => by
                rw [List.mem_cons, List.mem_cons] at hm
                rcases hm with rfl | rfl | hm'
                · exact hall6_deg _ (List.mem_filter.mp hm1s).1
                · exact hall6_deg _ (List.mem_filter.mp hm2s).1
                · exact hall6_deg _ (List.mem_filter.mp (hr1_sub m hm').1).1)
              (fun m hm => by
                rw [List.mem_cons, List.mem_cons] at hm
                rcases hm with rfl | rfl | hm'
                · exact hall6_sup _ (List.mem_filter.mp hm1s).1
                · exact hall6_sup _ (List.mem_filter.mp hm2s).1
                · exact hall6_sup _ (List.mem_filter.mp (hr1_sub m hm').1).1)
              (fun x hx => by
                rcases hcov12 x hx with h | h
                · exact ⟨m1, List.mem_cons_self, h⟩
                · exact ⟨m2, List.mem_cons_of_mem _ List.mem_cons_self, h⟩)
              hvars3_ok
              (fun m hm => by
                rw [List.mem_cons, List.mem_cons] at hm
                rcases hm with rfl | rfl | hm'
                · exact hsurv_ok _ hm1s
                · exact hsurv_ok _ hm2s
                · exact hsurv_ok _ (hr1_sub m hm').1)
              (by change (3 : Int) = K.hCoeff 1; omega) (by simp only [List.length_cons, hr1_len]; change (3 : Int) = K.hCoeff 2; omega)
          | none =>
            rw [hfnd] at hGS_3; dsimp only at hGS_3
            -- findCoveringPair = none ⇒ ALL 3 squares survive! (Because if any mixed survives, it fails to find a partner touching the 3rd variable,
            -- forcing all 3 monomials touching that 3rd variable to be forbidden, contradicting hno_star! So all 3 mixed are forbidden, and |forbL| ≤ 3 forces all 3 squares non-forbidden!)
            have hnone := List.find?_eq_none.mp hfnd
            have hpair_bad : ∀ p ∈ [(mixMono i0 i1, sqMono i2), (mixMono i0 i1, mixMono i0 i2), (mixMono i0 i1, mixMono i1 i2),
                (mixMono i0 i2, sqMono i1), (mixMono i0 i2, mixMono i1 i2), (mixMono i1 i2, sqMono i0)],
                isForbM M B S p.1 ∨ isForbM M B S p.2 := fun p hp => by
              have h := hnone p hp
              cases h1 : isForbMBool M B S p.1
              · cases h2 : isForbMBool M B S p.2
                · simp [h1, h2] at h
                · exact Or.inr ((isForbMBool_iff M B S p.2).mp h2)
              · exact Or.inl ((isForbMBool_iff M B S p.1).mp h1)
            have h3mix : isForbM M B S (mixMono i0 i1) ∧ isForbM M B S (mixMono i0 i2) ∧ isForbM M B S (mixMono i1 i2) := by
              have h1 := hpair_bad (mixMono i0 i1, sqMono i2) (by simp)
              have h2 := hpair_bad (mixMono i0 i1, mixMono i0 i2) (by simp)
              have h3' := hpair_bad (mixMono i0 i1, mixMono i1 i2) (by simp)
              have h4' := hpair_bad (mixMono i0 i2, sqMono i1) (by simp)
              have h5 := hpair_bad (mixMono i0 i2, mixMono i1 i2) (by simp)
              have h6 := hpair_bad (mixMono i1 i2, sqMono i0) (by simp)
              refine ⟨?_, ?_, ?_⟩
              · exact Classical.byContradiction fun h01' => by
                  rcases h1 with h | hsq2; exact h01' h
                  rcases h2 with h | h02'; exact h01' h
                  exact hno_star.2.2.2.1 hsq2 h02'
              · exact Classical.byContradiction fun h02' => by
                  rcases h4' with h | hsq1; exact h02' h
                  rcases h5 with h | h12'; exact h02' h
                  exact hno_star.2.2.1 hsq1 h12'
              · exact Classical.byContradiction fun h12' => by
                  rcases h6 with h | hsq0; exact h12' h
                  rcases h3' with h01' | h; exact hno_star.1 hsq0 h01'; exact h12' h
            have hsq_ok : ¬ isForbM M B S (sqMono i0) ∧ ¬ isForbM M B S (sqMono i1) ∧ ¬ isForbM M B S (sqMono i2) :=
              ⟨fun h => hno_star.1 h h3mix.1, fun h => hno_star.2.1 h h3mix.1, fun h => hno_star.2.2.2.1 h h3mix.2.1⟩
            apply mkDeg2Fibre_valid M hr hB hSB hS3 hdeadS hd2 G [i0, i1, i2] [sqMono i0, sqMono i1, sqMono i2] hGS_3 hGpairs
              hvars3_nd (List.cons_ne_nil _ _) hvars3_sub
              (by simp [hdeg2_distinct.1, hdeg2_distinct.2.1, hdeg2_distinct.2.2.1])
              (List.cons_ne_nil _ _)
              (fun m hm => by simp at hm; rcases hm with rfl | rfl | rfl <;> exact monoDeg_sqMono _)
              (fun m hm x hnx => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm hnx
                rcases hm with rfl | rfl | rfl <;> unfold sqMono <;> simp [hnx.1, hnx.2.1, hnx.2.2])
              (fun x hx => by
                simp at hx; rcases hx with h | h | h <;> rw [h]
                · exact ⟨sqMono i0, List.mem_cons_self, by unfold sqMono; simp⟩
                · exact ⟨sqMono i1, List.mem_cons_of_mem _ List.mem_cons_self, by unfold sqMono; simp⟩
                · exact ⟨sqMono i2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by unfold sqMono; simp⟩)
              hvars3_ok
              (fun m hm => by simp at hm; rcases hm with rfl | rfl | rfl; exact hsq_ok.1; exact hsq_ok.2.1; exact hsq_ok.2.2)
              (by change (3 : Int) = K.hCoeff 1; omega) (by change (3 : Int) = K.hCoeff 2; omega)
        · -- h2 = 2 (c_2 = 4): findCoveringPair MUST return `some (m1, m2)` (else all 3 mixed are forbidden ⇒ HasMarkedR8 M B!)
          have hh2_2 : (K.hCoeff 2).toNat = 2 := by omega
          have hc2_4 : numLoopless2Circs K = 4 := by omega
          simp only [h4, h3, ↓reduceIte] at hGS_3
          cases hfnd : findCoveringPair M B S i0 i1 i2 with
          | none =>
            exfalso
            have hnone := List.find?_eq_none.mp hfnd
            have hpair_bad : ∀ p ∈ [(mixMono i0 i1, sqMono i2), (mixMono i0 i1, mixMono i0 i2), (mixMono i0 i1, mixMono i1 i2),
                (mixMono i0 i2, sqMono i1), (mixMono i0 i2, mixMono i1 i2), (mixMono i1 i2, sqMono i0)],
                isForbM M B S p.1 ∨ isForbM M B S p.2 := fun p hp => by
              have h := hnone p hp
              cases h1 : isForbMBool M B S p.1
              · cases h2 : isForbMBool M B S p.2
                · simp [h1, h2] at h
                · exact Or.inr ((isForbMBool_iff M B S p.2).mp h2)
              · exact Or.inl ((isForbMBool_iff M B S p.1).mp h1)
            have h1 := hpair_bad (mixMono i0 i1, sqMono i2) (by simp)
            have h2 := hpair_bad (mixMono i0 i1, mixMono i0 i2) (by simp)
            have h3' := hpair_bad (mixMono i0 i1, mixMono i1 i2) (by simp)
            have h4' := hpair_bad (mixMono i0 i2, sqMono i1) (by simp)
            have h5 := hpair_bad (mixMono i0 i2, mixMono i1 i2) (by simp)
            have h6 := hpair_bad (mixMono i1 i2, sqMono i0) (by simp)
            have hm01 : isForbM M B S (mixMono i0 i1) := Classical.byContradiction fun h01' => by
              rcases h1 with h | hsq2; exact h01' h; rcases h2 with h | h02'; exact h01' h; exact hno_star.2.2.2.1 hsq2 h02'
            have hm02 : isForbM M B S (mixMono i0 i2) := Classical.byContradiction fun h02' => by
              rcases h4' with h | hsq1; exact h02' h; rcases h5 with h | h12'; exact h02' h; exact hno_star.2.2.1 hsq1 h12'
            have hm12 : isForbM M B S (mixMono i1 i2) := Classical.byContradiction fun h12' => by
              rcases h6 with h | hsq0; exact h12' h; rcases h3' with h01' | h; exact hno_star.1 hsq0 h01'; exact h12' h
            exact hnoR8 (hasMarkedR8_of_obstructed_triple M hr hB hSB hS3 hdeadS hd2 hL0 hc2_4 hsort hm01 hm02 hm12)
          | some p =>
            obtain ⟨m1, m2⟩ := p; rw [hfnd] at hGS_3; dsimp only at hGS_3
            have ⟨hm1s, hm2s, hne12m, hcov12⟩ := hfind_some_spec m1 m2 hfnd
            apply mkDeg2Fibre_valid M hr hB hSB hS3 hdeadS hd2 G [i0, i1, i2] [m1, m2] hGS_3 hGpairs
              hvars3_nd (List.cons_ne_nil _ _) hvars3_sub
              (by simp [hne12m]) (List.cons_ne_nil _ _)
              (fun m hm => by simp at hm; rcases hm with rfl | rfl; exact hall6_deg _ (List.mem_filter.mp hm1s).1; exact hall6_deg _ (List.mem_filter.mp hm2s).1)
              (fun m hm => by simp at hm; rcases hm with rfl | rfl; exact hall6_sup _ (List.mem_filter.mp hm1s).1; exact hall6_sup _ (List.mem_filter.mp hm2s).1)
              (fun x hx => by rcases hcov12 x hx with h | h; exact ⟨m1, List.mem_cons_self, h⟩; exact ⟨m2, List.mem_cons_of_mem _ List.mem_cons_self, h⟩)
              hvars3_ok
              (fun m hm => by simp at hm; rcases hm with rfl | rfl; exact hsurv_ok _ hm1s; exact hsurv_ok _ hm2s)
              (by change (3 : Int) = K.hCoeff 1; omega) (by change (2 : Int) = K.hCoeff 2; omega)
    · -- CASE λ = 1: h_1 = 2, |forb1| ≤ 1, 4 non-loops ⇒ c_2 = 3 - h_2 ∈ {0, 1, 2}!
      have hh1_2 : K.hCoeff 1 = 2 := by omega
      have hnl4 : card (nonloops K) = 4 := by omega
      have hf2_6 : K.fCoeff 2 + numLoopless2Circs K = 6 := by rw [hf2_c2, hnl4]
      have hh2_eq : K.hCoeff 2 = 3 - (numLoopless2Circs K : Int) := by rw [hh2_alt, hnl4]; omega
      have ⟨hno01, hno02, hno12⟩ := (tripleD2_forb1_bound M hr hB hSB hS3 hdeadS hd2 hsort).2 hL1
      -- Show numLoopless2Circs K ≤ 2 (so h_2 ∈ {1, 2, 3}): if c_2 ≥ 3 on 4 non-loops, ∃ 3-class contradicting rank2_coloopless_3class_props!
      have hc2_le2 : numLoopless2Circs K ≤ 2 := by
        exact Classical.byContradiction fun hge3 => by
          -- Any 2 distinct loopless 2-circuits that share a vertex give a 3-class, contradicting 5 ≤ card (nonloops K) = 4!
          have hdisj_2c : ∀ P Q : Subset n, isLoopless2Circ K P = true → isLoopless2Circ K Q = true → P ≠ Q → inter P Q = emptySet := by
            intro P Q hP hQ hnePQ; apply subset_ext; intro a; unfold inter emptySet
            cases hPa : P a; rfl; cases hQa : Q a; rfl; exfalso
            unfold isLoopless2Circ at hP hQ
            have ⟨hP12, hPr1_b⟩ := (Bool.and_eq_true _ _).mp hP
            have ⟨hPc2_b, hPnl_b⟩ := (Bool.and_eq_true _ _).mp hP12
            have ⟨hQ12, hQr1_b⟩ := (Bool.and_eq_true _ _).mp hQ
            have ⟨hQc2_b, hQnl_b⟩ := (Bool.and_eq_true _ _).mp hQ12
            have hPc2 := of_decide_eq_true hPc2_b; have hQc2 := of_decide_eq_true hQc2_b
            have hPnl := (subLeB_iff P (nonloops K)).mp hPnl_b; have hQnl := (subLeB_iff Q (nonloops K)).mp hQnl_b
            obtain ⟨b, hbP, hba_f⟩ := exists_mem_sdiff_of_card_lt (A := sing a) (B := P) (by rw [card_sing, hPc2]; omega)
            obtain ⟨c, hcQ, hca_f⟩ := exists_mem_sdiff_of_card_lt (A := sing a) (B := Q) (by rw [card_sing, hQc2]; omega)
            have hba : b ≠ a := fun h => by subst h; unfold sing at hba_f; simp at hba_f
            have hca : c ≠ a := fun h => by subst h; unfold sing at hca_f; simp at hca_f
            have hPeq : P = union (sing a) (sing b) := by
              have hsub2 : sub (union (sing a) (sing b)) P := fun z hz => by unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption
              have hc' : card (union (sing a) (sing b)) = 2 := by
                have hi : inter (sing a) (sing b) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = a; subst h; simp [hba.symm]; simp [h]
                have := card_union_add_card_inter (sing a) (sing b); rw [hi, card_empty, card_sing, card_sing] at this; omega
              exact (eq_of_sub_of_card_eq hsub2 (by rw [hc', hPc2])).symm
            have hQeq : Q = union (sing a) (sing c) := by
              have hsub2 : sub (union (sing a) (sing c)) Q := fun z hz => by unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption
              have hc' : card (union (sing a) (sing c)) = 2 := by
                have hi : inter (sing a) (sing c) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = a; subst h; simp [hca.symm]; simp [h]
                have := card_union_add_card_inter (sing a) (sing c); rw [hi, card_empty, card_sing, card_sing] at this; omega
              exact (eq_of_sub_of_card_eq hsub2 (by rw [hc', hQc2])).symm
            have hbc : b ≠ c := fun h => hnePQ (by rw [hPeq, hQeq, h])
            have hge5 := (rank2_coloopless_3class_props K hKrk2 hKcol (hPnl a hPa) (hPnl b hbP) (hQnl c hcQ)
              hba.symm hca.symm hbc (by rw [← hPeq]; exact of_decide_eq_true hPr1_b) (by rw [← hQeq]; exact of_decide_eq_true hQr1_b)).1
            omega
          -- 3 pairwise disjoint size-2 subsets of nonloops K (size 4) gives 6 ≤ 4!
          let cs := (allSubsets n).filter (isLoopless2Circ K)
          have hcs_ge3 : 3 ≤ cs.length := by unfold cs; unfold numLoopless2Circs at hge3; omega
          cases hcs : cs with
          | nil => rw [hcs] at hcs_ge3; simp at hcs_ge3
          | cons P1 r1 =>
            cases r1 with
            | nil => rw [hcs] at hcs_ge3; simp at hcs_ge3
            | cons P2 r2 =>
              cases r2 with
              | nil => rw [hcs] at hcs_ge3; simp at hcs_ge3
              | cons P3 _ =>
                have hnd := nodup_filter (allSubsets_nodup n) (isLoopless2Circ K); change cs.Nodup at hnd; rw [hcs] at hnd
                have ⟨hn1, hnd1⟩ := List.nodup_cons.mp hnd; have ⟨hn2, _⟩ := List.nodup_cons.mp hnd1
                have hne12' : P1 ≠ P2 := fun h => hn1 (by rw [h]; exact List.mem_cons_self)
                have hne13' : P1 ≠ P3 := fun h => hn1 (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                have hne23' : P2 ≠ P3 := fun h => hn2 (by rw [h]; exact List.mem_cons_self)
                have hmem_c : ∀ P, P ∈ cs → isLoopless2Circ K P = true := fun P hP => (List.mem_filter.mp hP).2
                have hP1 := hmem_c P1 (by rw [hcs]; exact List.mem_cons_self)
                have hP2 := hmem_c P2 (by rw [hcs]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                have hP3 := hmem_c P3 (by rw [hcs]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                have hc1 : card P1 = 2 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hP1).1).1
                have hc2 : card P2 = 2 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hP2).1).1
                have hc3 : card P3 = 2 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hP3).1).1
                have hd12 := hdisj_2c P1 P2 hP1 hP2 hne12'; have hd13 := hdisj_2c P1 P3 hP1 hP3 hne13'; have hd23 := hdisj_2c P2 P3 hP2 hP3 hne23'
                have hc23 : card (union P2 P3) = 4 := by have := card_union_add_card_inter P2 P3; rw [hd23, card_empty, hc2, hc3] at this; omega
                have hi1_23 : inter P1 (union P2 P3) = emptySet := by
                  apply subset_ext; intro z; unfold inter union emptySet
                  cases h1 : P1 z; rfl; cases h2 : P2 z
                  · cases h3 : P3 z; rfl; exfalso; have := congrFun hd13 z; unfold inter emptySet at this; rw [h1, h3] at this; exact Bool.noConfusion this
                  · exfalso; have := congrFun hd12 z; unfold inter emptySet at this; rw [h1, h2] at this; exact Bool.noConfusion this
                have hc123 : card (union P1 (union P2 P3)) = 6 := by
                  have := card_union_add_card_inter P1 (union P2 P3); rw [hi1_23, card_empty, hc1, hc23] at this; omega
                have hsub_nl : sub (union P1 (union P2 P3)) (nonloops K) := fun z hz => by
                  unfold union at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h23
                  · exact (subLeB_iff P1 (nonloops K)).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hP1).1).2 z h1
                  · rcases (Bool.or_eq_true _ _).mp h23 with h2 | h3
                    · exact (subLeB_iff P2 (nonloops K)).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hP2).1).2 z h2
                    · exact (subLeB_iff P3 (nonloops K)).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hP3).1).2 z h3
                have := card_mono hsub_nl; omega
      have hGS_2 : G S =
          if (K.hCoeff 2).toNat = 1 then
            if !(isForbMBool M B S (unitMono i0)) && !(isForbMBool M B S (unitMono i1)) && !(isForbMBool M B S (mixMono i0 i1)) then
              mkDeg2Fibre [i0, i1] [mixMono i0 i1]
            else if !(isForbMBool M B S (unitMono i0)) && !(isForbMBool M B S (unitMono i2)) && !(isForbMBool M B S (mixMono i0 i2)) then
              mkDeg2Fibre [i0, i2] [mixMono i0 i2]
            else mkDeg2Fibre [i1, i2] [mixMono i1 i2]
          else
            let uv : Fin n × Fin n :=
              if isForbMBool M B S (unitMono i0) then (i1, i2)
              else if isForbMBool M B S (unitMono i1) then (i0, i2) else (i0, i1)
            let deg2 := ([sqMono uv.1, mixMono uv.1 uv.2, sqMono uv.2].filter (fun m => !(isForbMBool M B S m))).take (K.hCoeff 2).toNat
            mkDeg2Fibre [uv.1, uv.2] deg2 := by
        rw [hGS, hfib_unfold]; dsimp only
        have hh1_2' : (stratumK M B S).hCoeff 1 = 2 := hh1_2
        rw [hh1_2']
        simp only [show (2 : Int).toNat = 2 by rfl, show (2 = 1) = False by decide, ↓reduceIte]
        rfl
      by_cases hh2_1 : (K.hCoeff 2).toNat = 1
      · -- h = (1, 2, 1), c_2 = 2!
        simp only [hh2_1, ↓reduceIte] at hGS_2
        have hmk_mix : ∀ (u v : Fin n), S u = true → S v = true → u ≠ v →
            ¬ isForbM M B S (unitMono u) → ¬ isForbM M B S (unitMono v) → ¬ isForbM M B S (mixMono u v) →
            G S = mkDeg2Fibre [u, v] [mixMono u v] → IsValidFibre M B G S := by
          intro u v hSu hSv huv hnu hnv hnm hGe
          apply mkDeg2Fibre_valid M hr hB hSB hS3 hdeadS hd2 G [u, v] [mixMono u v] hGe hGpairs
            (by simp [huv]) (List.cons_ne_nil _ _)
            (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hSu; exact hSv)
            (by simp) (List.cons_ne_nil _ _)
            (fun m hm => by simp at hm; rw [hm]; exact monoDeg_mixMono u v)
            (fun m hm x hnx => by simp at hm hnx; rw [hm]; unfold mixMono addMono unitMono; simp [hnx.1, hnx.2])
            (fun x hx => by simp at hx; rcases hx with h | h <;> rw [h] <;> exact ⟨mixMono u v, List.mem_cons_self, by unfold mixMono addMono unitMono; simp⟩)
            (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hnu; exact hnv)
            (fun m hm => by simp at hm; rw [hm]; exact hnm)
            (by change (2 : Int) = K.hCoeff 1; omega) (by change (1 : Int) = K.hCoeff 2; omega)
        have hnot_b : ∀ m : Monomial n, isForbMBool M B S m = false → ¬ isForbM M B S m := fun m hf hm => by
          rw [(isForbMBool_iff M B S m).mpr hm] at hf; exact Bool.noConfusion hf
        cases hf0 : isForbMBool M B S (unitMono i0) <;> cases hf1 : isForbMBool M B S (unitMono i1) <;>
        cases hfm01 : isForbMBool M B S (mixMono i0 i1)
        · rw [hf0, hf1, hfm01] at hGS_2; simp only [Bool.not_false, Bool.and_self, ↓reduceIte] at hGS_2
          exact hmk_mix i0 i1 hSi0 hSi1 hne01 (hnot_b _ hf0) (hnot_b _ hf1) (hnot_b _ hfm01) hGS_2
        · -- i0, i1 not forb1, mixMono i0 i1 IS forbidden ⇒ BOTH i2 ∉ forb1 AND mixMono i0 i2 ∉ forb2!
          have hnf0 := hnot_b _ hf0; have hnf1 := hnot_b _ hf1
          have hm01 := (isForbMBool_iff M B S _).mp hfm01
          have ⟨ha0_1, ha1_1, b0, b1, hA0, hA1, hb0B, hb1B, hne_b01, hrk01, hrkp01, hrkq01⟩ :=
            tripleD2_fact6 M hr hB hSB hS3 hdeadS hd2 hSi0 hSi1 h01 hne01 hnf0 hnf1 hm01
          -- Show i2 ∉ forb1! (Else fact2_i2 gives A_0 = {b_*} or A_1 = {b_*} in L_S, contradicting {b0, b1} loopless 2-circuit!)
          have hnf2 : ¬ isForbM M B S (unitMono i2) := fun hf2 => by
            have ⟨_, x, hSx, hxi2, _, b, hbLS, _, hAx_b⟩ := tripleD2_fact2_i2 M hr hB hSB hS3 hdeadS hd2 hsort hf2
            have hcirc01 : isLoopless2Circ K (union (sing b0) (sing b1)) = true := by
              have h2c := (tripleD2_forb2_to_loopless2Circ M hr hB hSB hS3 hdeadS hd2 (by omega) hsort).1
              have hc2 : card (union (sing i0) (sing i1)) = 2 := by
                have hi : inter (sing i0) (sing i1) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = i0; subst h; simp [hne01]; simp [h]
                have := card_union_add_card_inter (sing i0) (sing i1); rw [hi, card_empty, card_sing, card_sing] at this; omega
              exact h2c (union (sing i0) (sing i1)) b0 b1 (fun z hz => by unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption)
                hb0B hb1B hne_b01 (by rw [hc2]; exact hrk01) (by rw [hc2]; exact hrkp01) (by rw [hc2]; exact hrkq01)
            have hnl01 := (subLeB_iff _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcirc01).1).2
            have hb_loop : IsLoop K b := by
              have hcl := ((Bool.and_eq_true _ _).mp hbLS).2; rw [hU_eq] at hcl
              unfold IsLoop K stratumK
              change (restrictSub M (stratumA M B S)).rk (union (sing b) (privUnion M B S)) -
                     (restrictSub M (stratumA M B S)).rk (privUnion M B S) = 0
              rw [restrictSub_rk, restrictSub_rk, hU_eq]
              have hS_sub_A : sub S (stratumA M B S) := fun z hz => by unfold stratumA union; simp [hz]
              have hbA : stratumA M B S b = true := by unfold stratumA union; rw [hPS_eq]; simp [stratumP_sub_B M B S b ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hbLS).1).1]
              have hi1 : inter S (stratumA M B S) = S := by apply subset_ext; intro z; unfold inter; cases h : S z; rfl; simp [hS_sub_A z h]
              have hi2 : inter (union (sing b) S) (stratumA M B S) = ins b S := by
                apply subset_ext; intro z; unfold inter union sing ins
                by_cases hzb : z = b; subst hzb; simp [hbA]; simp only [decide_eq_false hzb, Bool.false_or]; cases h : S z; simp; simp [hS_sub_A z h]
              rw [hi1, hi2, of_decide_eq_true hcl]; omega
            have hxmem : x ∈ sortedElems M B S := (mem_sortedElems_iff M B S x).mpr hSx
            rw [hsort] at hxmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxmem
            rcases hxmem with rfl | rfl | rfl
            · have heq := (hAx_b ha0_1).symm.trans hA0
              have hb_eq : b = b0 := by have := congrFun heq b; unfold sing at this; simp at this; exact this
              subst hb_eq; exact (mem_nonloops_iff K b).mp (hnl01 b (by unfold union sing; simp)) hb_loop
            · have heq := (hAx_b ha1_1).symm.trans hA1
              have hb_eq : b = b1 := by have := congrFun heq b; unfold sing at this; simp at this; exact this
              subst hb_eq; exact (mem_nonloops_iff K b).mp (hnl01 b (by unfold union sing; simp)) hb_loop
            · exact hxi2 rfl
          -- Show mixMono i0 i2 ∉ forb2! (Else {b0, b1} and {b0, b2} share b0 ⇒ 3-class {b0, b1, b2} in K on 4 non-loops, contradicting rank2_coloopless_3class_props!)
          have hnm02 : ¬ isForbM M B S (mixMono i0 i2) := fun hm02 => by
            have ⟨_, _, b0', b2, hA0', hA2, _, hb2B, hne_b0'2, hrk02, hrkp02, hrkq02⟩ :=
              tripleD2_fact6 M hr hB hSB hS3 hdeadS hd2 hSi0 hSi2 h02 hne02 hnf0 hnf2 hm02
            have hb0_eq : b0' = b0 := by have := congrFun (hA0'.symm.trans hA0) b0'; unfold sing at this; simp at this; exact this
            subst b0'
            have hne_b12 : b1 ≠ b2 := fun h => by
              subst h; have hd := compA_disj M hr hB hSB hS3 hdeadS hd2 hSi1 hSi2 hne12
              have := congrFun hd b1; unfold inter emptySet at this; rw [hA1, hA2] at this; unfold sing at this; simp at this
            have h2c := (tripleD2_forb2_to_loopless2Circ M hr hB hSB hS3 hdeadS hd2 (by omega) hsort).1
            have hc01 : card (union (sing i0) (sing i1)) = 2 := by
              have hi : inter (sing i0) (sing i1) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = i0; subst h; simp [hne01]; simp [h]
              have := card_union_add_card_inter (sing i0) (sing i1); rw [hi, card_empty, card_sing, card_sing] at this; omega
            have hc02 : card (union (sing i0) (sing i2)) = 2 := by
              have hi : inter (sing i0) (sing i2) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = i0; subst h; simp [hne02]; simp [h]
              have := card_union_add_card_inter (sing i0) (sing i2); rw [hi, card_empty, card_sing, card_sing] at this; omega
            have hcirc01 := h2c (union (sing i0) (sing i1)) b0 b1 (fun z hz => by unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption)
              hb0B hb1B hne_b01 (by rw [hc01]; exact hrk01) (by rw [hc01]; exact hrkp01) (by rw [hc01]; exact hrkq01)
            have hcirc02 := h2c (union (sing i0) (sing i2)) b0 b2 (fun z hz => by unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption)
              hb0B hb2B hne_b0'2 (by rw [hc02]; exact hrk02) (by rw [hc02]; exact hrkp02) (by rw [hc02]; exact hrkq02)
            have hnl01 := (subLeB_iff _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcirc01).1).2
            have hnl02 := (subLeB_iff _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcirc02).1).2
            have hge5 := (rank2_coloopless_3class_props K hKrk2 hKcol
              (hnl01 b0 (by unfold union sing; simp)) (hnl01 b1 (by unfold union sing; simp)) (hnl02 b2 (by unfold union sing; simp))
              hne_b01 hne_b0'2 hne_b12 (of_decide_eq_true ((Bool.and_eq_true _ _).mp hcirc01).2) (of_decide_eq_true ((Bool.and_eq_true _ _).mp hcirc02).2)).1
            omega
          have hf2_b : isForbMBool M B S (unitMono i2) = false := by cases h : isForbMBool M B S (unitMono i2); rfl; exact absurd ((isForbMBool_iff _ _ _ _).mp h) hnf2
          have hfm02_b : isForbMBool M B S (mixMono i0 i2) = false := by cases h : isForbMBool M B S (mixMono i0 i2); rfl; exact absurd ((isForbMBool_iff _ _ _ _).mp h) hnm02
          rw [hf0, hf1, hfm01, hf2_b, hfm02_b] at hGS_2
          simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hGS_2
          exact hmk_mix i0 i2 hSi0 hSi2 hne02 hnf0 hnf2 hnm02 hGS_2
        · -- i1 ∈ forb1 ⇒ i0 ∉ forb1, i2 ∉ forb1, AND mixMono i0 i2 ∉ forb2 (since a_1 = a_2 = 0 contradicts a_2 = 1!)
          have hf1' := (isForbMBool_iff M B S _).mp hf1
          have ⟨ha1_0, ha2_0, _, _⟩ := tripleD2_fact2 M hr hB hSB hS3 hdeadS hd2 hsort hf1'
          have hnf0 := hnot_b _ hf0
          have hnf2 : ¬ isForbM M B S (unitMono i2) := fun h => hno12 ⟨hf1', h⟩
          have hnm02 : ¬ isForbM M B S (mixMono i0 i2) := fun hm02 => by
            have ⟨_, ha2_1, _⟩ := tripleD2_fact6 M hr hB hSB hS3 hdeadS hd2 hSi0 hSi2 h02 hne02 hnf0 hnf2 hm02; omega
          have hf2_b : isForbMBool M B S (unitMono i2) = false := by cases h : isForbMBool M B S (unitMono i2); rfl; exact absurd ((isForbMBool_iff _ _ _ _).mp h) hnf2
          have hfm02_b : isForbMBool M B S (mixMono i0 i2) = false := by cases h : isForbMBool M B S (mixMono i0 i2); rfl; exact absurd ((isForbMBool_iff _ _ _ _).mp h) hnm02
          rw [hf0, hf1, hfm01, hf2_b, hfm02_b] at hGS_2
          simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hGS_2
          exact hmk_mix i0 i2 hSi0 hSi2 hne02 hnf0 hnf2 hnm02 hGS_2
        · -- Same: i1 ∈ forb1 (hfm01 = true branch)
          have hf1' := (isForbMBool_iff M B S _).mp hf1
          have ⟨ha1_0, ha2_0, _, _⟩ := tripleD2_fact2 M hr hB hSB hS3 hdeadS hd2 hsort hf1'
          have hnf0 := hnot_b _ hf0
          have hnf2 : ¬ isForbM M B S (unitMono i2) := fun h => hno12 ⟨hf1', h⟩
          have hnm02 : ¬ isForbM M B S (mixMono i0 i2) := fun hm02 => by
            have ⟨_, ha2_1, _⟩ := tripleD2_fact6 M hr hB hSB hS3 hdeadS hd2 hSi0 hSi2 h02 hne02 hnf0 hnf2 hm02; omega
          have hf2_b : isForbMBool M B S (unitMono i2) = false := by cases h : isForbMBool M B S (unitMono i2); rfl; exact absurd ((isForbMBool_iff _ _ _ _).mp h) hnf2
          have hfm02_b : isForbMBool M B S (mixMono i0 i2) = false := by cases h : isForbMBool M B S (mixMono i0 i2); rfl; exact absurd ((isForbMBool_iff _ _ _ _).mp h) hnm02
          rw [hf0, hf1, hfm01, hf2_b, hfm02_b] at hGS_2
          simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hGS_2
          exact hmk_mix i0 i2 hSi0 hSi2 hne02 hnf0 hnf2 hnm02 hGS_2
        · -- i0 ∈ forb1 (a_0 = 4) ⇒ i1 ∉ forb1, i2 ∉ forb1, AND a_1 + a_2 ≤ 1 ⇒ mixMono i1 i2 ∉ forb2!
          have hf0' := (isForbMBool_iff M B S _).mp hf0
          have ha0_4 := (tripleD2_fact1 M hr hB hSB hS3 hdeadS hd2 hsort).mp hf0'
          have hnf1 : ¬ isForbM M B S (unitMono i1) := fun h => hno01 ⟨hf0', h⟩
          have hnf2 : ¬ isForbM M B S (unitMono i2) := fun h => hno02 ⟨hf0', h⟩
          have hnm12 : ¬ isForbM M B S (mixMono i1 i2) := fun hm12 => by
            have ⟨ha1_1, ha2_1, _⟩ := tripleD2_fact6 M hr hB hSB hS3 hdeadS hd2 hSi1 hSi2 h12 hne12 hnf1 hnf2 hm12; omega
          rw [hf0, hf1, hfm01] at hGS_2
          simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hGS_2
          exact hmk_mix i1 i2 hSi1 hSi2 hne12 hnf1 hnf2 hnm12 hGS_2
        · -- Same: i0 ∈ forb1
          have hf0' := (isForbMBool_iff M B S _).mp hf0
          have ha0_4 := (tripleD2_fact1 M hr hB hSB hS3 hdeadS hd2 hsort).mp hf0'
          have hnf1 : ¬ isForbM M B S (unitMono i1) := fun h => hno01 ⟨hf0', h⟩
          have hnf2 : ¬ isForbM M B S (unitMono i2) := fun h => hno02 ⟨hf0', h⟩
          have hnm12 : ¬ isForbM M B S (mixMono i1 i2) := fun hm12 => by
            have ⟨ha1_1, ha2_1, _⟩ := tripleD2_fact6 M hr hB hSB hS3 hdeadS hd2 hSi1 hSi2 h12 hne12 hnf1 hnf2 hm12; omega
          rw [hf0, hf1, hfm01] at hGS_2
          simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hGS_2
          exact hmk_mix i1 i2 hSi1 hSi2 hne12 hnf1 hnf2 hnm12 hGS_2
        · exfalso; exact hno01 ⟨(isForbMBool_iff _ _ _ _).mp hf0, (isForbMBool_iff _ _ _ _).mp hf1⟩
        · exfalso; exact hno01 ⟨(isForbMBool_iff _ _ _ _).mp hf0, (isForbMBool_iff _ _ _ _).mp hf1⟩
      · -- h = (1, 2, 2) or (1, 2, 3), c_2 = 3 - h_2 ∈ {0, 1}!
        simp only [hh2_1, ↓reduceIte] at hGS_2
        have hh2_23 : (K.hCoeff 2).toNat = 2 ∨ (K.hCoeff 2).toNat = 3 := by omega
        let uv : Fin n × Fin n :=
          if isForbMBool M B S (unitMono i0) then (i1, i2)
          else if isForbMBool M B S (unitMono i1) then (i0, i2) else (i0, i1)
        have huv_props : S uv.1 = true ∧ S uv.2 = true ∧ uv.1 ≠ uv.2 ∧
            ¬ isForbM M B S (unitMono uv.1) ∧ ¬ isForbM M B S (unitMono uv.2) ∧
            ((uv.1 = i0 ∧ uv.2 = i1) ∨ (uv.1 = i0 ∧ uv.2 = i2) ∨ (uv.1 = i1 ∧ uv.2 = i2)) := by
          unfold uv
          cases hf0 : isForbMBool M B S (unitMono i0)
          · cases hf1 : isForbMBool M B S (unitMono i1)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨hSi0, hSi1, hne01, fun h => by rw [(isForbMBool_iff _ _ _ _).mpr h] at hf0; exact Bool.noConfusion hf0,
                fun h => by rw [(isForbMBool_iff _ _ _ _).mpr h] at hf1; exact Bool.noConfusion hf1, Or.inl ⟨trivial, trivial⟩⟩
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hf1' := (isForbMBool_iff _ _ _ _).mp hf1
              exact ⟨hSi0, hSi2, hne02, fun h => by rw [(isForbMBool_iff _ _ _ _).mpr h] at hf0; exact Bool.noConfusion hf0,
                fun h => hno12 ⟨hf1', h⟩, Or.inr (Or.inl ⟨trivial, trivial⟩)⟩
          · simp only [↓reduceIte]
            have hf0' := (isForbMBool_iff _ _ _ _).mp hf0
            exact ⟨hSi1, hSi2, hne12, fun h => hno01 ⟨hf0', h⟩, fun h => hno02 ⟨hf0', h⟩, Or.inr (Or.inr ⟨trivial, trivial⟩)⟩
        obtain ⟨hSu, hSv, huv, hnu, hnv, huv_cases⟩ := huv_props
        let cand3 := [sqMono uv.1, mixMono uv.1 uv.2, sqMono uv.2]
        let surv3 := cand3.filter (fun m => !(isForbMBool M B S m))
        let forb3 := cand3.filter (fun m => isForbMBool M B S m)
        have hcand3_nd : cand3.Nodup := by
          unfold cand3; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
          have h1 : sqMono uv.1 ≠ mixMono uv.1 uv.2 := fun h => by have := congrFun h uv.1; unfold sqMono mixMono addMono unitMono at this; simp [huv] at this
          have h2 : sqMono uv.1 ≠ sqMono uv.2 := fun h => by have := congrFun h uv.1; unfold sqMono at this; simp [huv] at this
          have h3 : mixMono uv.1 uv.2 ≠ sqMono uv.2 := fun h => by have := congrFun h uv.2; unfold sqMono mixMono addMono unitMono at this; simp [huv.symm] at this
          exact ⟨⟨h1, h2⟩, h3⟩
        have hforb3_le : forb3.length ≤ numLoopless2Circs K := by
          apply hforb2_le_c2 (by omega) forb3 (nodup_filter hcand3_nd _)
          · intro m hm; have := (List.mem_filter.mp hm).1; unfold cand3 at this
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            rcases huv_cases with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at this <;> rcases this with rfl | rfl | rfl <;> simp
          · intro m hm; exact (isForbMBool_iff M B S m).mp (List.mem_filter.mp hm).2
          · intro m hm x hx; have hmc := (List.mem_filter.mp hm).1; unfold cand3 at hmc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmc
            have hxuv : x = uv.1 ∨ x = uv.2 := by
              rcases hmc with rfl | rfl | rfl
              · unfold sqMono at hx; by_cases h : x = uv.1; exact Or.inl h; simp [h] at hx
              · unfold mixMono addMono unitMono at hx; by_cases h1 : x = uv.1; exact Or.inl h1; by_cases h2 : x = uv.2; exact Or.inr h2; simp [h1, h2] at hx
              · unfold sqMono at hx; by_cases h : x = uv.2; exact Or.inr h; simp [h] at hx
            rcases hxuv with rfl | rfl; exact hnu; exact hnv
        have hsplit3 : surv3.length + forb3.length = 3 := by
          have aux : ∀ (l : List (Monomial n)) (p : Monomial n → Bool), (l.filter (fun m => !p m)).length + (l.filter p).length = l.length := by
            intro l p; induction l with | nil => rfl | cons a r ih => cases ha : p a <;> simp [ha] <;> omega
          exact aux cand3 (isForbMBool M B S)
        have hsurv3_ge : (K.hCoeff 2).toNat ≤ surv3.length := by omega
        let deg2 := surv3.take (K.hCoeff 2).toNat
        have hdeg2_len : deg2.length = (K.hCoeff 2).toNat := List.length_take_of_le hsurv3_ge
        apply mkDeg2Fibre_valid M hr hB hSB hS3 hdeadS hd2 G [uv.1, uv.2] deg2 hGS_2 hGpairs
          (by simp [huv]) (List.cons_ne_nil _ _)
          (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hSu; exact hSv)
          (List.Nodup.sublist (List.take_sublist _ _) (nodup_filter hcand3_nd _))
          (by intro h; rw [h] at hdeg2_len; simp at hdeg2_len; omega)
          (fun m hm => by
            have := (List.mem_filter.mp (List.mem_of_mem_take hm)).1; unfold cand3 at this
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            rcases this with rfl | rfl | rfl <;> first | exact monoDeg_sqMono _ | exact monoDeg_mixMono _ _)
          (fun m hm x hnx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnx
            have := (List.mem_filter.mp (List.mem_of_mem_take hm)).1; unfold cand3 at this
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            rcases this with rfl | rfl | rfl
            · unfold sqMono; simp [hnx.1]
            · unfold mixMono addMono unitMono; simp [hnx.1, hnx.2]
            · unfold sqMono; simp [hnx.2])
          (fun x hx => by
            -- Any ≥ 2 distinct elements of [sq u, mix u v, sq v] cover BOTH u and v (only 1 misses u, only 1 misses v)!
            exact Classical.byContradiction fun hno => by
              have hmiss : ∀ m ∈ deg2, m x = 0 := fun m hm => Classical.byContradiction fun h => hno ⟨m, hm, by omega⟩
              have h1 : ∃ w : Monomial n, ∀ m ∈ deg2, m = w := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with hx1 | hx2
                · refine ⟨sqMono uv.2, fun m hm => ?_⟩
                  have hc := (List.mem_filter.mp (List.mem_of_mem_take hm)).1; have hm0 := hmiss m hm; rw [hx1] at hm0
                  unfold cand3 at hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                  rcases hc with rfl | rfl | rfl
                  · unfold sqMono at hm0; simp only [↓reduceIte] at hm0; omega
                  · unfold mixMono at hm0; unfold addMono unitMono at hm0; simp only [↓reduceIte, huv] at hm0; omega
                  · rfl
                · refine ⟨sqMono uv.1, fun m hm => ?_⟩
                  have hc := (List.mem_filter.mp (List.mem_of_mem_take hm)).1; have hm0 := hmiss m hm; rw [hx2] at hm0
                  unfold cand3 at hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                  rcases hc with rfl | rfl | rfl
                  · rfl
                  · unfold mixMono at hm0; unfold addMono unitMono at hm0; simp only [↓reduceIte, huv.symm] at hm0; omega
                  · unfold sqMono at hm0; simp only [↓reduceIte] at hm0; omega
              obtain ⟨w, hw⟩ := h1
              have hnd2 : deg2.Nodup := List.Nodup.sublist (List.take_sublist _ _) (nodup_filter hcand3_nd _)
              cases hd : deg2 with
              | nil => rw [hd] at hdeg2_len; simp only [List.length_nil] at hdeg2_len; omega
              | cons a r =>
                cases r with
                | nil => rw [hd] at hdeg2_len; simp only [List.length_cons, List.length_nil] at hdeg2_len; omega
                | cons b _ =>
                  rw [hd] at hnd2
                  have hne_ab : a ≠ b := fun h => (List.nodup_cons.mp hnd2).1 (by rw [h]; exact List.mem_cons_self)
                  have ha := hw a (by rw [hd]; exact List.mem_cons_self)
                  have hb := hw b (by rw [hd]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                  exact hne_ab (ha.trans hb.symm))
          (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hnu; exact hnv)
          (fun m hm hf => by
            have hbf := (List.mem_filter.mp (List.mem_of_mem_take hm)).2
            rw [(isForbMBool_iff M B S m).mpr hf] at hbf; exact Bool.noConfusion hbf)
          (by change (2 : Int) = K.hCoeff 1; omega) (by change (deg2.length : Int) = K.hCoeff 2; rw [hdeg2_len]; omega)
    · -- CASE λ = 2: h = (1, 1, 1)!
      have hh1_1 : K.hCoeff 1 = 1 := by omega
      have hnl3 : card (nonloops K) = 3 := by omega
      -- Coloopless rank-2 on 3 non-loops ⇒ numLoopless2Circs K = 0 ⇒ h_2 = 1!
      have hc2_0 : numLoopless2Circs K = 0 := by
        unfold numLoopless2Circs; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro P _; cases hP : isLoopless2Circ K P; simp; exfalso
        unfold isLoopless2Circ at hP
        have ⟨hP12, hr1_b⟩ := (Bool.and_eq_true _ _).mp hP
        have ⟨hc2_b, hPnl_b⟩ := (Bool.and_eq_true _ _).mp hP12
        have hc2 := of_decide_eq_true hc2_b; have hPnl := (subLeB_iff P (nonloops K)).mp hPnl_b; have hr1 := of_decide_eq_true hr1_b
        obtain ⟨w, hw, hwn⟩ := exists_mem_sdiff_of_card_lt (A := P) (B := nonloops K) (by omega)
        have hcol_w : IsColoop K w := by
          unfold IsColoop; rw [rk_eq_rk_inter_nonloops K (erase fullSet w)]
          have hsub2 : sub P (inter (erase fullSet w) (nonloops K)) := fun z hz => by
            unfold inter erase fullSet; have hzw : z ≠ w := fun h => by rw [h, hwn] at hz; exact Bool.noConfusion hz
            simp [hzw, hPnl z hz]
          have hc2' : card (inter (erase fullSet w) (nonloops K)) = 2 := by
            have heq' : inter (erase fullSet w) (nonloops K) = erase (nonloops K) w := by
              apply subset_ext; intro z; unfold inter erase fullSet; by_cases h : z = w <;> simp [h]
            rw [heq']; have := card_erase_of_true hw; omega
          rw [← eq_of_sub_of_card_eq hsub2 (by omega), hr1, hKrk2]; omega
        exact hKcol w hcol_w
      have hh2_1 : K.hCoeff 2 = 1 := by rw [hh2_alt, hnl3]; rw [hnl3, hc2_0] at hf2_c2; omega
      have hGS_1 : G S =
          if !(isForbMBool M B S (unitMono i0)) && !(isForbMBool M B S (sqMono i0)) then
            mkDeg2Fibre [i0] [sqMono i0]
          else mkDeg2Fibre [i1] [sqMono i1] := by
        rw [hGS, hfib_unfold]; dsimp only
        have hh1_1' : (stratumK M B S).hCoeff 1 = 1 := hh1_1
        rw [hh1_1']
        simp only [show (1 : Int).toNat = 1 by rfl, ↓reduceIte]
      cases hf0 : isForbMBool M B S (unitMono i0) <;> cases hfs0 : isForbMBool M B S (sqMono i0)
      · -- a_0 ≤ 2: i0 ∉ forb1, sqMono i0 ∉ forb2!
        rw [hf0, hfs0] at hGS_1; simp only [Bool.not_false, Bool.and_self, ↓reduceIte] at hGS_1
        apply mkDeg2Fibre_valid M hr hB hSB hS3 hdeadS hd2 G [i0] [sqMono i0] hGS_1 hGpairs
          (by simp) (List.cons_ne_nil _ _)
          (fun x hx => by simp at hx; rw [hx]; exact hSi0)
          (by simp) (List.cons_ne_nil _ _)
          (fun m hm => by simp at hm; rw [hm]; exact monoDeg_sqMono i0)
          (fun m hm x hnx => by simp at hm hnx; rw [hm]; unfold sqMono; simp [hnx])
          (fun x hx => by simp at hx; rw [hx]; exact ⟨sqMono i0, List.mem_cons_self, by unfold sqMono; simp⟩)
          (fun x hx hf => by simp at hx; rw [hx] at hf; rw [(isForbMBool_iff _ _ _ _).mpr hf] at hf0; exact Bool.noConfusion hf0)
          (fun m hm hf => by simp at hm; rw [hm] at hf; rw [(isForbMBool_iff _ _ _ _).mpr hf] at hfs0; exact Bool.noConfusion hfs0)
          (by change (1 : Int) = K.hCoeff 1; omega) (by change (1 : Int) = K.hCoeff 2; omega)
      all_goals
        -- Either i0 ∈ forb1 (a_0 = 4) OR sqMono i0 ∈ forb2 (a_0 = 3): in BOTH cases a_0 ≥ 3 ⇒ i1 ∉ forb1 AND sqMono i1 ∉ forb2!
        have ha0_ge3 : 3 ≤ card (compA M B i0) := by
          first
          | (have h4 := (tripleD2_fact1 M hr hB hSB hS3 hdeadS hd2 hsort).mp ((isForbMBool_iff _ _ _ _).mp hf0); omega)
          | (have hnf0 : ¬ isForbM M B S (unitMono i0) := fun h => by rw [(isForbMBool_iff _ _ _ _).mpr h] at hf0; exact Bool.noConfusion hf0
             have h3 := (tripleD2_fact3 M hr hB hSB hS3 hdeadS hd2 hsort hnf0).mp ((isForbMBool_iff _ _ _ _).mp hfs0); omega)
        have hnf1 : ¬ isForbM M B S (unitMono i1) := fun h => by
          have ⟨_, _, ha0_1, _⟩ := tripleD2_fact2 M hr hB hSB hS3 hdeadS hd2 hsort h; omega
        have hnfs1 : ¬ isForbM M B S (sqMono i1) := fun h => by
          have ⟨_, x, hSx, hlt, hne, hax2, _⟩ := tripleD2_fact45 M hr hB hSB hS3 hdeadS hd2 hsort (Or.inl rfl) hnf1 h
          have hx0 : x = i0 := by
            have hxmem : x ∈ sortedElems M B S := (mem_sortedElems_iff M B S x).mpr hSx
            rw [hsort] at hxmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxmem
            rcases hxmem with rfl | rfl | rfl; rfl; exact absurd rfl hne; rw [ltE_asym M B h12] at hlt; exact Bool.noConfusion hlt
          subst x; omega
        rw [hf0, hfs0] at hGS_1
        simp only [Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hGS_1
        apply mkDeg2Fibre_valid M hr hB hSB hS3 hdeadS hd2 G [i1] [sqMono i1] hGS_1 hGpairs
          (by simp) (List.cons_ne_nil _ _)
          (fun x hx => by simp at hx; rw [hx]; exact hSi1)
          (by simp) (List.cons_ne_nil _ _)
          (fun m hm => by simp at hm; rw [hm]; exact monoDeg_sqMono i1)
          (fun m hm x hnx => by simp at hm hnx; rw [hm]; unfold sqMono; simp [hnx])
          (fun x hx => by simp at hx; rw [hx]; exact ⟨sqMono i1, List.mem_cons_self, by unfold sqMono; simp⟩)
          (fun x hx => by simp at hx; rw [hx]; exact hnf1)
          (fun m hm => by simp at hm; rw [hm]; exact hnfs1)
          (by change (1 : Int) = K.hCoeff 1; omega) (by change (1 : Int) = K.hCoeff 2; omega)
  · -- Deg-1 Survival Property 1: card L_S = 0 ⇒ i0, i1, i2 ALL survive!
    intro hL0
    have hh1_3 : (stratumK M B S).hCoeff 1 = 3 := by change K.hCoeff 1 = 3; omega
    rw [hfib_unfold]; dsimp only; rw [hh1_3]
    simp only [show (3 : Int).toNat = 3 by rfl, show (3 = 1) = False by decide, show (3 = 2) = False by decide, ↓reduceIte]
    -- Every branch of h1 = 3 returns `mkDeg2Fibre [i0, i1, i2] _`!
    have hmem3 : ∀ deg2 : List (Monomial n), unitMono i0 ∈ mkDeg2Fibre [i0, i1, i2] deg2 ∧
        unitMono i1 ∈ mkDeg2Fibre [i0, i1, i2] deg2 ∧ unitMono i2 ∈ mkDeg2Fibre [i0, i1, i2] deg2 := fun deg2 => by
      unfold mkDeg2Fibre; simp
    by_cases h4 : ((stratumK M B S).hCoeff 2).toNat ≥ 4
    · simp only [h4, ↓reduceIte]; exact hmem3 _
    · simp only [h4, ↓reduceIte]
      by_cases h3 : ((stratumK M B S).hCoeff 2).toNat = 3
      · simp only [h3, ↓reduceIte]; cases findCoveringPair M B S i0 i1 i2 <;> exact hmem3 _
      · simp only [h3, ↓reduceIte]; cases findCoveringPair M B S i0 i1 i2 <;> exact hmem3 _
  · -- Deg-1 Survival Property 2: card L_S = 1, forb1 = ∅ ⇒ i0 survives AND (a_0 = 3 ⇒ i1 survives)!
    intro hL1 hnf0 hnf1 hnf2
    have hh1_2 : (stratumK M B S).hCoeff 1 = 2 := by change K.hCoeff 1 = 2; omega
    have hf0_b : isForbMBool M B S (unitMono i0) = false := by cases h : isForbMBool M B S (unitMono i0); rfl; exact absurd ((isForbMBool_iff _ _ _ _).mp h) hnf0
    have hf1_b : isForbMBool M B S (unitMono i1) = false := by cases h : isForbMBool M B S (unitMono i1); rfl; exact absurd ((isForbMBool_iff _ _ _ _).mp h) hnf1
    have hf2_b : isForbMBool M B S (unitMono i2) = false := by cases h : isForbMBool M B S (unitMono i2); rfl; exact absurd ((isForbMBool_iff _ _ _ _).mp h) hnf2
    rw [hfib_unfold]; dsimp only
    simp only [hh1_2, hf0_b, hf1_b, hf2_b, show (2 : Int).toNat = 2 by rfl, show (2 = 1) = False by decide, ↓reduceIte]
    by_cases hh2_1 : ((stratumK M B S).hCoeff 2).toNat = 1
    · simp only [hh2_1, ↓reduceIte, Bool.not_false, Bool.true_and]
      cases hfm01 : isForbMBool M B S (mixMono i0 i1)
      · simp only [Bool.not_false, ↓reduceIte]; refine ⟨by unfold mkDeg2Fibre; simp, fun _ => by unfold mkDeg2Fibre; simp⟩
      · -- mixMono i0 i1 IS forbidden ⇒ a_0 = 1 (so a_0 ≠ 3!) AND mixMono i0 i2 is NOT forbidden!
        have hm01 := (isForbMBool_iff M B S _).mp hfm01
        have ⟨ha0_1, _, b0, b1, hA0, hA1, hb0B, hb1B, hne_b01, hrk01, hrkp01, hrkq01⟩ :=
          tripleD2_fact6 M hr hB hSB hS3 hdeadS hd2 hSi0 hSi1 h01 hne01 hnf0 hnf1 hm01
        have hnm02 : ¬ isForbM M B S (mixMono i0 i2) := fun hm02 => by
          have ⟨_, _, b0', b2, hA0', hA2, _, hb2B, hne_b0'2, hrk02, hrkp02, hrkq02⟩ :=
            tripleD2_fact6 M hr hB hSB hS3 hdeadS hd2 hSi0 hSi2 h02 hne02 hnf0 hnf2 hm02
          have hb0_eq : b0' = b0 := by have := congrFun (hA0'.symm.trans hA0) b0'; unfold sing at this; simp at this; exact this
          subst b0'
          have hne_b12 : b1 ≠ b2 := fun h => by
            subst h; have hd := compA_disj M hr hB hSB hS3 hdeadS hd2 hSi1 hSi2 hne12
            have := congrFun hd b1; unfold inter emptySet at this; rw [hA1, hA2] at this; unfold sing at this; simp at this
          have h2c := (tripleD2_forb2_to_loopless2Circ M hr hB hSB hS3 hdeadS hd2 (by omega) hsort).1
          have hc01 : card (union (sing i0) (sing i1)) = 2 := by
            have hi : inter (sing i0) (sing i1) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = i0; subst h; simp [hne01]; simp [h]
            have := card_union_add_card_inter (sing i0) (sing i1); rw [hi, card_empty, card_sing, card_sing] at this; omega
          have hc02 : card (union (sing i0) (sing i2)) = 2 := by
            have hi : inter (sing i0) (sing i2) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h : z = i0; subst h; simp [hne02]; simp [h]
            have := card_union_add_card_inter (sing i0) (sing i2); rw [hi, card_empty, card_sing, card_sing] at this; omega
          have hcirc01 := h2c (union (sing i0) (sing i1)) b0 b1 (fun z hz => by unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption)
            hb0B hb1B hne_b01 (by rw [hc01]; exact hrk01) (by rw [hc01]; exact hrkp01) (by rw [hc01]; exact hrkq01)
          have hcirc02 := h2c (union (sing i0) (sing i2)) b0 b2 (fun z hz => by unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h <;> rw [of_decide_eq_true h] <;> assumption)
            hb0B hb2B hne_b0'2 (by rw [hc02]; exact hrk02) (by rw [hc02]; exact hrkp02) (by rw [hc02]; exact hrkq02)
          have hnl01 := (subLeB_iff _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcirc01).1).2
          have hnl02 := (subLeB_iff _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcirc02).1).2
          have hge5 := (rank2_coloopless_3class_props K hKrk2 hKcol
            (hnl01 b0 (by unfold union sing; simp)) (hnl01 b1 (by unfold union sing; simp)) (hnl02 b2 (by unfold union sing; simp))
            hne_b01 hne_b0'2 hne_b12 (of_decide_eq_true ((Bool.and_eq_true _ _).mp hcirc01).2) (of_decide_eq_true ((Bool.and_eq_true _ _).mp hcirc02).2)).1
          have hnl4 : card (nonloops K) = 4 := by omega
          omega
        have hfm02_b : isForbMBool M B S (mixMono i0 i2) = false := by cases h : isForbMBool M B S (mixMono i0 i2); rfl; exact absurd ((isForbMBool_iff _ _ _ _).mp h) hnm02
        simp only [hfm02_b, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by unfold mkDeg2Fibre; simp, fun ha0_3 => by omega⟩
    · simp only [hh2_1, ↓reduceIte, Bool.false_eq_true]
      refine ⟨by unfold mkDeg2Fibre; simp, fun _ => by unfold mkDeg2Fibre; simp⟩
  · -- Deg-1 Survival Property 3: card L_S = 2 ⇒ (a_0 ≤ 2 → i0 survives) ∧ (3 ≤ a_0 → i1 survives)!
    intro hL2
    have hh1_1 : (stratumK M B S).hCoeff 1 = 1 := by change K.hCoeff 1 = 1; omega
    rw [hfib_unfold]; dsimp only; rw [hh1_1]
    simp only [show (1 : Int).toNat = 1 by rfl, ↓reduceIte]
    constructor
    · intro ha0_le2
      have hnf0 : ¬ isForbM M B S (unitMono i0) := fun h => by
        have := (tripleD2_fact1 M hr hB hSB hS3 hdeadS hd2 hsort).mp h; omega
      have hnfs0 : ¬ isForbM M B S (sqMono i0) := fun h => by
        have := (tripleD2_fact3 M hr hB hSB hS3 hdeadS hd2 hsort hnf0).mp h; omega
      have hf0_b : isForbMBool M B S (unitMono i0) = false := by cases h : isForbMBool M B S (unitMono i0); rfl; exact absurd ((isForbMBool_iff _ _ _ _).mp h) hnf0
      have hfs0_b : isForbMBool M B S (sqMono i0) = false := by cases h : isForbMBool M B S (sqMono i0); rfl; exact absurd ((isForbMBool_iff _ _ _ _).mp h) hnfs0
      simp only [hf0_b, hfs0_b, Bool.not_false, Bool.and_self, ↓reduceIte]; unfold mkDeg2Fibre; simp
    · intro ha0_ge3
      have hbad0 : isForbMBool M B S (unitMono i0) = true ∨ isForbMBool M B S (sqMono i0) = true := by
        by_cases h4 : card (compA M B i0) = 4
        · left; exact (isForbMBool_iff _ _ _ _).mpr ((tripleD2_fact1 M hr hB hSB hS3 hdeadS hd2 hsort).mpr h4)
        · right
          have ha0_le4 := (hall i0 hSi0).2
          have hnf0 : ¬ isForbM M B S (unitMono i0) := fun h => h4 ((tripleD2_fact1 M hr hB hSB hS3 hdeadS hd2 hsort).mp h)
          exact (isForbMBool_iff _ _ _ _).mpr ((tripleD2_fact3 M hr hB hSB hS3 hdeadS hd2 hsort hnf0).mpr (by omega))
      rcases hbad0 with h | h <;> simp [h, mkDeg2Fibre]

end StanleyRank5.Case1TriplesD2
