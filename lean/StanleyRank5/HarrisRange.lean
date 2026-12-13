import StanleyRank5.TwoMiss

namespace StanleyRank5.FullPaper

open StanleyRank5.SpecGate StanleyRank5.MatroidBasic StanleyRank5.NestedColex
open StanleyRank5.Macaulay StanleyRank5.Colex StanleyRank5.CircuitAndSign
open StanleyRank5.Rank4Lemma StanleyRank5.TriangleSplitAndCase2

variable {n : Nat}

theorem positive_h (M : FinMatroid n) (hc : IsColoopless M) {i : Nat} (hi : i ≤ M.rank) :
    0 < M.hCoeff i := by
  have aux : ∀ r (T : FinMatroid n), T.rank ≤ r → IsColoopless T → i ≤ T.rank →
      0 < T.hCoeff i := by
    intro r
    induction r with
    | zero =>
      intro T ht _ hit
      rw [show i = 0 by omega, hCoeff_zero]; omega
    | succ r ih =>
      intro T ht hcol hit
      by_cases heq : i = T.rank
      · rw [heq]; exact hCoeff_top_pos_of_coloopless T hcol
      obtain ⟨e, he⟩ := exists_nonloop_of_rank_pos T (by omega)
      have hr := contractElem_rank_of_not_loop T he
      have hp := ih _ (by omega) (coloopless_contractElem hcol e) (by omega)
      have hle : 0 ≤ T.hCoeff i - (contractElem T e).hCoeff i := by
        rw [circuit_decomp_h T he]
        apply sumInt_map_nonneg
        intro C _
        split
        · exact hCoeff_nonneg _ _
        · omega
      omega
  exact aux _ M (Nat.le_refl _) hc hi

theorem harris_inductive_step {M : FinMatroid n} {c j : Nat} {e : Fin n}
    (hc : 2 ≤ c) (hg : CogirthGe M c) (hj : 1 ≤ j) (hr : j < M.rank)
    (he : ¬ IsLoop M e)
    (ih : ∀ T : FinMatroid n, T.rank < M.rank → CogirthGe T c →
      ∀ i, 1 ≤ i → i ≤ T.rank → HarrisBound T c i) :
    HarrisBound M c j ∧
    (HarrisTight M c j → ∀ C ∈ circuitsThrough M e, j + 1 < card C) := by
  let a := fun C => ((c - 1 : Nat) : Int) * shiftedH M (j - 1) C
  let b := fun C => (j : Int) * shiftedH M j C
  have hterm : ∀ C ∈ circuitsThrough M e, a C ≤ b C ∧ (a C = b C → j + 1 < card C) := by
    intro C hC
    obtain ⟨hi, hce⟩ := (mem_circuitsThrough _ _ _).mp hC
    have hc2 := circuit_card_ge_two_of_nonloop M he hi hce
    have ht := contractSub_circuit_rank M hi
    have hg' := cogirthGe_contractSub hg C
    unfold a b shiftedH
    by_cases h : card C - 1 ≤ j
    · rw [ite_eq_left h]
      have hp := positive_h (contractSub M C) ((cogirthGe_two_iff_coloopless _).mp
        (cogirthGe_mono hc hg')) (i := j - (card C - 1)) (by omega)
      have hlt := positive_product
        (show 0 < (j : Int) - ((j - (card C - 1) : Nat) : Int) by omega) hp
      rw [Int.sub_mul] at hlt
      by_cases h' : card C - 1 ≤ j - 1
      · rw [ite_eq_left h', show j - 1 - (card C - 1) = j - (card C - 1) - 1 by omega]
        have hb := ih _ (by omega) hg' (j - (card C - 1)) (by omega) (by omega)
        unfold HarrisBound at hb
        constructor <;> omega
      · rw [ite_eq_right h', Int.mul_zero]
        have := positive_product (show 0 < (j : Int) by omega) hp
        constructor <;> omega
    · rw [ite_eq_right h, ite_eq_right (show ¬ card C - 1 ≤ j - 1 by omega), Int.mul_zero, Int.mul_zero]
      constructor <;> omega
  have hle : ∀ C ∈ circuitsThrough M e, a C ≤ b C := fun C hC => (hterm C hC).1
  have hsum := sum_le_int hle
  have hcr := contractElem_rank_of_not_loop M he
  have hb := ih _ (by omega) (cogirthGe_contractElem hg e) j hj (by omega)
  unfold HarrisBound at hb
  have hA : sumInt ((circuitsThrough M e).map a) =
      ((c - 1 : Nat) : Int) * M.hCoeff (j - 1) -
      ((c - 1 : Nat) : Int) * (contractElem M e).hCoeff (j - 1) := by
    unfold a shiftedH
    rw [sumInt_map_mul_left, ← circuit_decomp_h M he, Int.mul_sub]
  have hB : sumInt ((circuitsThrough M e).map b) =
      (j : Int) * M.hCoeff j - (j : Int) * (contractElem M e).hCoeff j := by
    unfold b shiftedH
    rw [sumInt_map_mul_left, ← circuit_decomp_h M he, Int.mul_sub]
  constructor
  · unfold HarrisBound; omega
  · intro heq C hC
    unfold HarrisTight at heq
    apply (hterm C hC).2
    exact sum_tight_int hle (by omega) C hC

theorem thm_harris_full (M : FinMatroid n) {c : Nat} (hc : 2 ≤ c) (hg : CogirthGe M c)
    (j : Nat) (hj : 1 ≤ j) (hr : j ≤ M.rank) : HarrisBound M c j := by
  have aux : ∀ r (T : FinMatroid n), T.rank ≤ r → CogirthGe T c →
      ∀ i, 1 ≤ i → i ≤ T.rank → HarrisBound T c i := by
    intro r
    induction r with
    | zero => intro T ht _ i hi hle; omega
    | succ r ih =>
      intro T ht h i hi hle
      by_cases he : i = T.rank
      · subst i; exact harris_cogirth_bound T hi hc h
      obtain ⟨e, hn⟩ := exists_nonloop_of_rank_pos T (by omega)
      exact (harris_inductive_step hc h hi (by omega) hn (fun U hu => ih U (by omega))).1
  exact aux _ M (Nat.le_refl _) hg j hj hr

theorem harris_below {M : FinMatroid n} {c j : Nat} (hc : 2 ≤ c) (hg : M.HasCogirth c)
    (hj : 1 ≤ j) (hr : j < M.rank) :
    HarrisTight M c j ↔ j = 1 ∧ UniformOnNonloops M := by
  have hr1 : 1 ≤ M.rank := by omega
  have hone : HarrisTight M c 1 ↔ nonloopCount M + 1 = M.rank + c := by
    unfold HarrisTight
    rw [show 1 - 1 = 0 by rfl, hCoeff_zero, hCoeff_one_eq M hr1, fCoeff_one_eq, Int.mul_one]
    rw [Int.natCast_one, Int.one_mul]
    constructor <;> intro h <;> omega
  constructor
  · intro he
    have hs : SmallSets M j := by
      intro A ha hsize
      cases hin : M.isIndep A
      · exfalso
        obtain ⟨C, hca, hC⟩ := exists_circuit_sub M hin
        obtain ⟨e, hce, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := C)
          (by rw [card_empty]; exact circuit_nonempty hC)
        have hn := (mem_nonloops_iff _ _).mp (ha e (hca e hce))
        have h := (harris_inductive_step hc hg.1 hj hr hn
          (fun T _ ht => thm_harris_full T hc ht)).2 he C
          ((mem_circuitsThrough _ _ _).mpr ⟨hC, hce⟩)
        have := card_mono hca; omega
      · rfl
    have hbound := corank_bound hr1 hg.1
    let m := nonloopCount M - M.rank
    have hm : 1 ≤ m := by unfold m; omega
    have hj1 : j = 1 := by
      by_cases h : j = 1
      · exact h
      have hsmall : SmallSets M (j - 1) := fun A ha hA => hs A ha (by omega)
      have hprev : M.hCoeff (j - 1) = (binom (m + j - 1 - 1) (j - 1) : Int) := by
        rw [h_full (show j - 1 ≤ M.rank by omega) hsmall]
        unfold m
        rw [show nonloopCount M - M.rank + (j - 1) - 1 = nonloopCount M - M.rank + j - 1 - 1 by omega]
      have htop : M.hCoeff j = (binom (m + j - 1) j : Int) := h_full (by omega) hs
      have hbin := binom_mul_binom (m + j - 1) j 1 hj (by omega)
      rw [binom_one_right, binom_one_right, Nat.mul_comm, Nat.mul_comm (binom (m + j - 1) j)] at hbin
      have hpos := binom_pos_of_le (show j - 1 ≤ m + j - 1 - 1 by omega)
      unfold HarrisTight at he
      rw [hprev, htop, ← Int.natCast_mul, ← Int.natCast_mul, ← hbin] at he
      have hx : m + j - 1 ≤ c - 1 := Nat.le_of_mul_le_mul_right
        (show (m + j - 1) * binom (m + j - 1 - 1) (j - 1) ≤
          (c - 1) * binom (m + j - 1 - 1) (j - 1) by omega) hpos
      unfold m at hx; omega
    subst j
    exact ⟨rfl, uniform_of_extremal hg.1 (hone.mp he)⟩
  · rintro ⟨rfl, hu⟩
    exact hone.mpr (extremal_of_uniform hr1 hg hu)

/-- A lower bound can be substituted into the inequality. It can be
    tight only when the bound is attained by a rank-lowering deletion. -/
theorem harris_bound_attained {M : FinMatroid n} {c j : Nat} (hc : 2 ≤ c)
    (hg : CogirthGe M c) (hj : 1 ≤ j) (hr : j ≤ M.rank)
    (he : HarrisTight M c j) : M.HasCogirth c := by
  have hp : 1 ≤ M.rank := by omega
  have hle := (cogirth_ge_iff hp c).mp hg
  apply (hasCogirth_iff hp c).mpr
  by_cases h : M.cogirth = c
  · exact h
  have hbig := thm_harris_full M (c := c + 1) (by omega)
    ((cogirth_ge_iff hp (c + 1)).mpr (by omega)) j hj hr
  have hpos := positive_h M ((cogirthGe_two_iff_coloopless _).mp (cogirthGe_mono hc hg))
    (i := j - 1) (by omega)
  unfold HarrisTight at he
  unfold HarrisBound at hbig
  have hsucc : ((c + 1 - 1 : Nat) : Int) = ((c - 1 : Nat) : Int) + 1 := by omega
  rw [hsucc, Int.add_mul, Int.one_mul] at hbig
  omega

theorem harris_below_lower_bound {M : FinMatroid n} {c j : Nat} (hc : 2 ≤ c)
    (hg : CogirthGe M c) (hj : 1 ≤ j) (hr : j < M.rank) :
    HarrisTight M c j ↔ j = 1 ∧ UniformOnNonloops M ∧ M.cogirth = c := by
  have hp : 1 ≤ M.rank := by omega
  constructor
  · intro he
    have ha := harris_bound_attained hc hg hj (by omega) he
    obtain ⟨h1, hu⟩ := (harris_below hc ha hj hr).mp he
    exact ⟨h1, hu, (hasCogirth_iff hp c).mp ha⟩
  · rintro ⟨h1, hu, h⟩
    exact (harris_below hc ((hasCogirth_iff hp c).mpr h) hj hr).mpr ⟨h1, hu⟩

end StanleyRank5.FullPaper
