import StanleyRank5.TriangleSplitAndCase2

namespace StanleyRank5.FullPaper

open StanleyRank5.SpecGate StanleyRank5.MatroidBasic StanleyRank5.NestedColex
open StanleyRank5.Macaulay StanleyRank5.Colex StanleyRank5.CircuitAndSign
open StanleyRank5.Rank4Lemma StanleyRank5.TriangleSplitAndCase2

variable {n : Nat}

theorem minCut_spec (M : FinMatroid n) (l : List (Subset n)) :
    (∀ S ∈ l, M.rk (compl S) < M.rank → minCutSize M l ≤ card S) ∧
    (minCutSize M l = n + 1 ∨ ∃ S, card S = minCutSize M l ∧ M.rk (compl S) < M.rank) := by
  induction l with
  | nil => exact ⟨by simp, Or.inl rfl⟩
  | cons A l ih =>
    rw [minCutSize]
    by_cases h : M.rk (compl A) < M.rank
    · rw [ite_eq_left h, Nat.min_def]
      split
      · refine ⟨?_, Or.inr ⟨A, rfl, h⟩⟩
        intro S hS hr
        rcases List.mem_cons.mp hS with rfl | hs
        · exact Nat.le_refl _
        · have := ih.1 S hs hr; omega
      · refine ⟨?_, ih.2⟩
        intro S hS hr
        rcases List.mem_cons.mp hS with rfl | hs
        · omega
        · exact ih.1 S hs hr
    · rw [ite_eq_right h]
      refine ⟨?_, ih.2⟩
      intro S hS hr
      rcases List.mem_cons.mp hS with rfl | hs
      · exact False.elim (h hr)
      · exact ih.1 S hs hr

theorem cogirth_spec (M : FinMatroid n) (hr : 1 ≤ M.rank) : M.HasCogirth M.cogirth := by
  have hs := minCut_spec M (allSubsets n)
  unfold FinMatroid.cogirth
  constructor
  · intro S hS
    have hle := rk_le_rank M (compl S)
    by_cases h : M.rk (compl S) < M.rank
    · have := hs.1 S (mem_allSubsets S) h; omega
    · omega
  · rcases hs.2 with h | h
    · have hf : M.rk (compl fullSet) < M.rank := by
        change M.rk emptySet < M.rank
        rw [rk_empty]; omega
      have ht := hs.1 fullSet (mem_allSubsets _) hf
      rw [card_full] at ht; omega
    · exact h

theorem cogirth_ge_iff {M : FinMatroid n} (hr : 1 ≤ M.rank) (c : Nat) :
    CogirthGe M c ↔ c ≤ M.cogirth := by
  have hs := cogirth_spec M hr
  constructor
  · intro hc
    obtain ⟨S, hS, hrS⟩ := hs.2
    by_cases h : card S < c
    · have := hc S h; omega
    · omega
  · exact fun h => cogirthGe_mono h hs.1

theorem hasCogirth_iff {M : FinMatroid n} (hr : 1 ≤ M.rank) (c : Nat) :
    M.HasCogirth c ↔ M.cogirth = c := by
  constructor
  · rintro ⟨hc, S, hs, hlt⟩
    have hle := (cogirth_ge_iff hr c).mp hc
    have hmin : M.cogirth ≤ card S := (minCut_spec M (allSubsets n)).1 S (mem_allSubsets S) hlt
    omega
  · intro h
    rw [← h]
    exact cogirth_spec M hr

theorem nonloops_full {M : FinMatroid n} (h : Loopless M) : nonloops M = fullSet := by
  apply subset_ext
  intro e
  exact (mem_nonloops_iff M e).mpr (h e)

theorem loopless_count {M : FinMatroid n} (h : Loopless M) : nonloopCount M = n := by
  rw [← card_nonloops, nonloops_full h, card_full]

theorem card_diff_of_sub {A B : Subset n} (h : sub A B) :
    card (sdiff B A) + card A = card B := by
  have hu : union (sdiff B A) A = B := by
    apply subset_ext
    intro x
    cases ha : A x
    · simp [union, sdiff, ha]
    · simp [union, h x ha, ha]
  have hi : inter (sdiff B A) A = emptySet := by
    apply subset_ext
    intro x
    cases ha : A x <;> simp [inter, sdiff, emptySet, ha]
  have := card_union_add_card_inter (sdiff B A) A
  rw [hu, hi, card_empty] at this
  omega

theorem fill_to {A B : Subset n} {k : Nat} (h : sub A B) (hl : card A ≤ k)
    (hu : k ≤ card B) : ∃ D, sub A D ∧ sub D B ∧ card D = k := by
  induction k with
  | zero => exact ⟨A, sub_refl _, h, by omega⟩
  | succ k ih =>
    by_cases he : card A = k + 1
    · exact ⟨A, sub_refl _, h, he⟩
    obtain ⟨D, ha, hb, hd⟩ := ih (by omega) (by omega)
    obtain ⟨x, hx, hx'⟩ := exists_mem_sdiff_of_card_lt (A := D) (B := B) (by omega)
    refine ⟨ins x D, sub_trans ha (sub_ins _ _), ?_, by rw [card_ins_of_false hx', hd]⟩
    intro y hy
    rcases (Bool.or_eq_true _ _).mp hy with hxy | hy'
    · rw [of_decide_eq_true hxy]; exact hx
    · exact hb y hy'

theorem small_indep {M : FinMatroid n} {k : Nat} (h : GirthGe M k)
    (A : Subset n) (ha : card A < k) : M.isIndep A = true := by
  cases hi : M.isIndep A
  · obtain ⟨C, hs, hc⟩ := exists_circuit_sub M hi
    have := card_mono hs
    have := h C hc
    omega
  · rfl

theorem rank_le_size (M : FinMatroid n) : M.rank ≤ nonloopCount M := by
  obtain ⟨B, hb⟩ := exists_basis M
  have h := card_mono (sub_nonloops_of_isIndep M hb.1)
  rwa [hb.2, card_nonloops] at h

theorem cut_bound {M : FinMatroid n} {c : Nat} (hc : CogirthGe M c)
    {A : Subset n} (ha : sub A (nonloops M)) (hr : M.rk A < M.rank) :
    card A + c ≤ nonloopCount M := by
  let D := sdiff (nonloops M) A
  have hd : card D + card A = nonloopCount M := card_diff_of_sub ha
  by_cases h : card D < c
  · have he := hc D h
    have hi : inter (compl D) (nonloops M) = A := by
      apply subset_ext
      intro x
      cases hx : A x
      · cases hn : nonloops M x <;> simp [inter, compl, D, sdiff, hx, hn]
      · simp [inter, compl, D, sdiff, hx, ha x hx]
    rw [rk_eq_rk_inter_nonloops M (compl D), hi] at he
    omega
  · omega

theorem corank_bound {M : FinMatroid n} {c : Nat} (hr : 1 ≤ M.rank) (hc : CogirthGe M c) :
    M.rank + c ≤ nonloopCount M + 1 := by
  obtain ⟨B, hB⟩ := exists_basis M
  obtain ⟨x, hx, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := B)
    (by rw [card_empty, hB.2]; omega)
  have he := card_erase_of_true hx
  rw [hB.2] at he
  have := cut_bound hc (sub_trans (erase_sub B x) (sub_nonloops_of_isIndep M hB.1))
    (Nat.lt_of_le_of_lt (M.rk_le_card _) (by omega))
  omega

/-- A dependent set can be enlarged without losing its nullity. -/
theorem uniform_of_extremal {M : FinMatroid n} {c : Nat} (hc : CogirthGe M c)
    (h : nonloopCount M + 1 = M.rank + c) : UniformOnNonloops M := by
  intro A ha hle
  obtain ⟨D, hAD, hD, hd⟩ := fill_to ha hle (rank_le_size M)
  refine indep_subset M ?_ hAD
  rw [isIndep_iff, hd]
  have hl := rk_le_rank M D
  by_cases ht : M.rk D < M.rank
  · have := cut_bound hc hD ht; omega
  · omega

theorem extremal_of_uniform {M : FinMatroid n} {c : Nat} (hr : 1 ≤ M.rank)
    (hc : M.HasCogirth c) (hu : UniformOnNonloops M) :
    nonloopCount M + 1 = M.rank + c := by
  have hlo := corank_bound hr hc.1
  obtain ⟨S, hs, hd⟩ := hc.2
  let A := inter (compl S) (nonloops M)
  have hcard := card_union_add_card_inter (compl S) (nonloops M)
  have ht := card_mono (sub_full (union (compl S) (nonloops M)))
  rw [card_full] at ht
  rw [card_nonloops] at hcard
  have := card_compl S
  have hle : card A < M.rank := by
    by_cases h : M.rank ≤ card A
    · obtain ⟨D, _, hD, hsize⟩ := fill_to (sub_empty A) (k := M.rank) (by rw [card_empty]; omega) h
      have hin := (isIndep_iff M _).mp (hu D (sub_trans hD (inter_sub_right _ _)) (by omega))
      have hm := M.rk_mono _ _ (sub_trans hD (inter_sub_left _ _))
      omega
    · omega
  unfold A at hle
  omega

theorem contract_empty (M : FinMatroid n) : contractSub M emptySet = M := by
  apply finMatroid_ext
  intro X
  change M.rk (union X emptySet) - M.rk emptySet = _
  rw [union_empty, rk_empty, Nat.sub_zero]

theorem contract_union (M : FinMatroid n) (A B : Subset n) :
    contractSub (contractSub M A) B = contractSub M (union B A) := by
  apply finMatroid_ext
  intro X
  change M.rk (union (union X B) A) - M.rk A - (M.rk (union B A) - M.rk A) =
    M.rk (union X (union B A)) - M.rk (union B A)
  rw [union_assoc]
  have := M.rk_mono _ _ (sub_union_right B A)
  omega

theorem contract_basis (M : FinMatroid n) (J : Subset n) :
    ∃ I, M.isIndep I = true ∧ contractSub M J = contractSub M I := by
  obtain ⟨I, _, hs, hi, he⟩ := exists_basis_of_subset M J (sub_empty J) (indep_empty M)
  refine ⟨I, hi, ?_⟩
  have hr : M.rk I = M.rk J := ((isIndep_iff M I).mp hi).trans he
  apply finMatroid_ext
  intro X
  change M.rk (union X J) - M.rk J = M.rk (union X I) - M.rk I
  have hu : union (union X I) J = union X J := by
    apply subset_ext
    intro x
    cases hx : I x
    · simp [union, hx]
    · simp [union, hx, hs x hx]
  have ht : sub I (inter (union X I) J) := fun x hx => by simp [inter, union, hx, hs x hx]
  have hsm := M.rk_submod (union X I) J
  have hmono := M.rk_mono _ _ (sub_union_left (union X I) J)
  rw [hu] at hsm hmono
  have := M.rk_mono _ _ ht
  omega

theorem cor_nest_sign (M : FinMatroid n) (hr : 1 ≤ M.rank) (j : Nat)
    (hj : 1 ≤ j) (hle : j ≤ M.rank) (hc : CogirthGe M (j + 1)) : 0 ≤ M.gCoeff j :=
  gCoeff_nonneg_of_cogirth M hr hj hle hc

theorem cor_nest_contraction (M : FinMatroid n) (e : Fin n) (he : ¬ IsLoop M e)
    (j : Nat) (hj : j < M.rank)
    (h : CogirthGe M j ∨ (IsSimple M ∧ 2 ≤ j ∧ CogirthGe M (max 2 (j - 1)))) :
    (contractElem M e).gCoeff j ≤ M.gCoeff j := by
  rcases h with h | ⟨hs, hj2, hc⟩
  · exact gCoeff_contractElem_le_of_cogirth M he hj h
  · exact gCoeff_contractElem_le_of_parallelFree_cogirth M
      (fun x y _ _ hxy => hs.2 x y hxy) he hj2 hj (cogirthGe_mono (show j - 1 ≤ max 2 (j - 1) by omega) hc)

theorem cor_nest : Corollary5_3_Statement :=
  fun _ M hr => ⟨cor_nest_sign M hr, cor_nest_contraction M⟩

theorem realize_o {d : Nat} {a : Nat → Int} (ha : IsOSequence d a) :
    ∃ (m : Nat) (L : List (Monomial m)), IsOrderIdeal L ∧
      ∀ j, (layerCount L j : Int) = if j ≤ d then a j else 0 := by
  let u := fun j => (a j).toNat
  refine ⟨u 1, colexIdeal (u 1) d u, colexIdeal_isOrderIdeal ha.2 (Nat.le_refl _), ?_⟩
  intro j
  rw [colexIdeal_layerCount ha.2 (Nat.le_refl _) j]
  by_cases h : j ≤ d
  · have := ha.1 j h; simp only [h, ↓reduceIte]; omega
  · simp [h]

theorem contraction_step {M : FinMatroid n} {e : Fin n} (he : ¬ IsLoop M e)
    {j : Nat} (hj : j < M.rank)
    (h : ∀ C, IsCircuit M C → C e = true → ∀ i, i ≤ (contractSub M C).rank →
      0 ≤ (contractSub M C).gCoeff i) :
    (contractElem M e).gCoeff j ≤ M.gCoeff j := by
  have hd := circuit_decomp_g M he j
  have hnn : 0 ≤ M.gCoeff j - (contractElem M e).gCoeff j := by
    rw [hd]
    apply sumInt_map_nonneg
    intro C hC
    obtain ⟨hc, hce⟩ := (mem_circuitsThrough _ _ _).mp hC
    have hr := contractSub_circuit_rank M hc
    split
    · exact h C hc hce _ (by omega)
    · exact Int.le_refl _
  omega

end StanleyRank5.FullPaper
