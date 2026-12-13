import StanleyRank5.ParallelLift
import StanleyRank5.HarrisRange

namespace StanleyRank5.FullPaper

open StanleyRank5.SpecGate StanleyRank5.MatroidBasic StanleyRank5.NestedColex
open StanleyRank5.Macaulay StanleyRank5.Colex StanleyRank5.CircuitAndSign
open StanleyRank5.Rank4Lemma StanleyRank5.TriangleSplitAndCase2

variable {n : Nat}

theorem long_contraction {P : FinMatroid n} (hg : GirthGe P (P.rank - 1))
    (J : Subset n) (hr : 3 ≤ (contractSub P J).rank) :
    NearLong (contractSub P J) ∧
    nonloopCount (contractSub P J) = (contractSub P J).rank + (n - P.rank) := by
  obtain ⟨I, hi, he⟩ := contract_basis P J
  rw [he] at hr ⊢
  have ht := contractSub_rank_of_indep P hi
  have hsmall : ∀ A, inter A I = emptySet → card A ≤ (contractSub P I).rank - 2 →
      (contractSub P I).isIndep A = true := by
    intro A hd ha
    apply (contractSub_isIndep_iff P hi A).mpr
    refine ⟨hd, small_indep hg _ ?_⟩
    have hc := card_union_add_card_inter A I
    rw [hd, card_empty] at hc
    omega
  have hn : nonloops (contractSub P I) = compl I := by
    apply subset_ext
    intro x
    cases hx : I x
    · have hd : inter (sing x) I = emptySet := by
        apply subset_ext
        intro y
        by_cases h : y = x <;> simp [inter, sing, emptySet, h, hx]
      have hind := (isIndep_iff _ _).mp (hsmall (sing x) hd (by rw [card_sing]; omega))
      rw [card_sing] at hind
      rw [show compl I x = true by simp [compl, hx], mem_nonloops_iff, not_isLoop_iff_rk_one]
      exact hind
    · have hl : IsLoop (contractSub P I) x := by
        change P.rk (ins x I) - P.rk I = 0
        rw [ins_eq_self hx, Nat.sub_self]
      simp [nonloops, compl, hx, show (contractSub P I).rk (sing x) = 0 from hl]
  constructor
  · intro A ha hsize
    refine hsmall A ?_ hsize
    rw [hn] at ha
    apply subset_ext
    intro x
    cases hx : A x
    · simp [inter, emptySet, hx]
    · have hx' := eq_false_of_not_eq_true (ha x hx)
      simp [inter, emptySet, hx, hx']
  · rw [← card_nonloops, hn]
    have := card_compl I
    have hrank : P.rank ≤ n := by
      have h := P.rk_le_card fullSet
      rw [card_full] at h; exact h
    omega

theorem long_growth (M : FinMatroid n) (hs : NearLong M) (hc : CogirthGe M 5)
    (hg : ∀ i, i ≤ M.rank → 0 ≤ M.gCoeff i) : HasOSequenceGVector M := by
  refine ⟨hg, by simp [gCoeff_zero], ?_⟩
  intro j hj hlt
  by_cases h1 : j = 1
  · subst j; exact gCoeff_two_le_mac_one _ (by omega) (hg 1 (by omega))
  let v := nonloopCount M - (M.rank + 1)
  have hb := corank_bound (M := M) (by omega) hc
  have hv : M.rank + 1 + v = nonloopCount M := by unfold v; omega
  have hvp : 1 ≤ v := by unfold v; omega
  by_cases htop : j + 1 = M.rank
  · refine shadow_growth hv (by omega) hlt ?_ (hg j (by omega))
    intro A ha h; exact hs A ha (by omega)
  · have hsmall : SmallSets M j := fun A ha h => hs A ha (by omega)
    have hfull := g_full hv (i := j) (by omega) hsmall
    have hsize : (M.gCoeff j).toNat = binom (v + j - 1) j := by omega
    dsimp only
    rw [hsize, mac_binom hj (show j ≤ v + j - 1 by omega), show v + j - 1 + 1 = v + j by omega]
    have hnext := (first_defects hv (q := j + 1) (by omega) (by omega)
      (by rw [Nat.add_sub_cancel]; exact hsmall)).1
    unfold defect at hnext
    rw [show v + (j + 1) - 1 = v + j by omega] at hnext
    omega

theorem top_difference (M : FinMatroid n) (hr : 1 ≤ M.rank) :
    M.gCoeff M.rank = M.hCoeff M.rank - M.hCoeff (M.rank - 1) := by
  cases h : M.rank with
  | zero => omega
  | succ i => rfl

theorem small_top (M : FinMatroid n) (hr : M.rank ≤ 2) (hg : CogirthGe M 5) :
    0 < M.gCoeff M.rank := by
  rcases Nat.eq_zero_or_pos M.rank with h | hp
  · rw [h, gCoeff_zero]; omega
  have hle := harris_cogirth_bound M hp (show 2 ≤ 5 by decide) hg
  have ht := hCoeff_top_pos_of_coloopless M
    ((cogirthGe_two_iff_coloopless _).mp (cogirthGe_mono (by decide) hg))
  rw [top_difference M hp]
  have hmul := mul_right_le (show (M.rank : Int) ≤ 2 by omega)
    (show 0 ≤ M.hCoeff M.rank by omega)
  change 4 * M.hCoeff (M.rank - 1) ≤ _ at hle
  omega

/-- The eleven-element rank-six case follows directly from counting
    extensions of independent five-sets. -/
theorem six_eleven (M : FinMatroid n) (hr : M.rank = 6) (hn : nonloopCount M = 11)
    (hs : NearLong M) (hg : CogirthGe M 5) : 0 < M.gCoeff M.rank := by
  have hb := bases_lower M hg (by omega)
  rw [hr, show 6 - 1 = 5 by rfl] at hb
  have h5 := fCoeff_add_depCount M 5
  have h6 := fCoeff_add_depCount M 6
  rw [hn, show binom 11 5 = 462 by decide] at h5
  rw [hn, show binom 11 6 = 462 by decide] at h6
  have hv : M.rank + 1 + 4 = nonloopCount M := by omega
  have hd := (first_defects hv (q := 5) (by decide) (by omega)
    (by unfold NearLong at hs; rw [hr] at hs; exact hs)).2
  unfold defect at hd
  rw [hr, show binom (4 + (5 + 1) - 1) (5 + 1) = 84 by decide] at hd
  change 84 - M.gCoeff 6 = (depCount M 6 : Int) - 2 * (depCount M 5 : Int) at hd
  rw [hr]
  omega

def LargeCogirth (r m c : Nat) : Prop :=
  2 * r ≤ (c - 4) * m + c ∨ 2 * r ≤ c * (c - 3) ∨ (r = 6 ∧ c = 5)

theorem threshold_arith {r d m c : Nat} (hc : 5 ≤ c) (hm : c ≤ m)
    (hd : d ≤ r) (h : LargeCogirth r m c) :
    (2 * d ≤ (c - 4) * m + c ∧
      (2 * r ≤ c * (c - 3) → 2 * d < (c - 4) * m + c ∨ m = c)) ∨
    (d = 6 ∧ c = 5 ∧ (m = 5 ∨ m = 6) ∧ ¬ 2 * r ≤ c * (c - 3)) := by
  have he : (c - 4) * c + c = c * (c - 3) := by
    rw [Nat.mul_comm (c - 4), show c - 3 = c - 4 + 1 by omega, Nat.mul_add, Nat.mul_one]
  have hlo := Nat.mul_le_mul_left (c - 4) hm
  have hs : 2 * r ≤ c * (c - 3) → 2 * d < (c - 4) * m + c ∨ m = c := by
    intro ht
    by_cases hmc : m = c
    · exact Or.inr hmc
    have hh := Nat.mul_le_mul_left (c - 4) (show c + 1 ≤ m by omega)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega
  rcases h with h | h | ⟨hr, h5⟩
  · exact Or.inl ⟨by omega, hs⟩
  · exact Or.inl ⟨by omega, hs⟩
  · by_cases ht : 2 * d ≤ (c - 4) * m + c
    · exact Or.inl ⟨ht, hs⟩
    · subst c
      change ¬ 2 * d ≤ 1 * m + 5 at ht
      exact Or.inr ⟨by omega, rfl, by omega, by omega⟩

theorem long_top {P : FinMatroid n} {c : Nat} (hcir : GirthGe P (P.rank - 1))
    (hg : CogirthGe P c) (hc : 5 ≤ c) (ht : LargeCogirth P.rank (n - P.rank) c)
    (J : Subset n) :
    let T := contractSub P J
    0 ≤ T.gCoeff T.rank ∧ (2 * P.rank ≤ c * (c - 3) → 0 < T.gCoeff T.rank) := by
  let M := contractSub P J
  change 0 ≤ M.gCoeff M.rank ∧ (2 * P.rank ≤ c * (c - 3) → 0 < M.gCoeff M.rank)
  have hcg : CogirthGe M c := cogirthGe_contractSub hg J
  have h5 : CogirthGe M 5 := cogirthGe_mono hc hcg
  by_cases hd : M.rank ≤ 2
  · have hp := small_top M hd h5
    exact ⟨by omega, fun _ => hp⟩
  have hr : 3 ≤ M.rank := by omega
  obtain ⟨hs, hm⟩ := long_contraction hcir J hr
  change nonloopCount M = M.rank + (n - P.rank) at hm
  have hbound := corank_bound (M := M) (by omega) hcg
  have hle : M.rank ≤ P.rank := by unfold M; rw [contractSub_rank_eq]; omega
  by_cases hm' : c ≤ n - P.rank
  · rcases threshold_arith hc hm' hle ht with ⟨h, hpos⟩ | ⟨hd6, hc5, ht', hn⟩
    · have hb := two_miss_nonloops hr hm hs hcg hc h
      rw [top_difference M (by omega)]
      exact ⟨by have := hb.1; omega, fun hh => by have := hb.2 (hpos hh); omega⟩
    · refine ⟨?_, fun h => False.elim (hn h)⟩
      rcases ht' with h | h
      · have := six_eleven M hd6 (by omega) hs h5; omega
      · have hb := (two_global hr hm hs hcg hc (Or.inr ⟨hd6, h, hc5⟩)).1
        rw [top_difference M (by omega)]; omega
  · have hu := uniform_of_extremal hcg (by omega)
    have hv : M.rank + 1 + (c - 2) = nonloopCount M := by omega
    have hf := g_full hv (i := M.rank) (Nat.le_refl _) hu
    have hp := binom_pos_of_le (show M.rank ≤ c - 2 + M.rank - 1 by omega)
    exact ⟨by omega, fun _ => by omega⟩


/-- Once the top signs hold hereditarily, the circuit recursion supplies
    every lower sign and the comparisons for a one-point contraction. -/
theorem inherit_signs {P : FinMatroid n} {p : Prop}
    (ht : ∀ J,
      let T := contractSub P J
      0 ≤ T.gCoeff T.rank ∧ (p → 0 < T.gCoeff T.rank)) :
    ∀ J j, j ≤ (contractSub P J).rank →
      0 ≤ (contractSub P J).gCoeff j ∧ (p → 0 < (contractSub P J).gCoeff j) := by
  have aux : ∀ r (J : Subset n), (contractSub P J).rank ≤ r →
      ∀ j, j ≤ (contractSub P J).rank →
        0 ≤ (contractSub P J).gCoeff j ∧ (p → 0 < (contractSub P J).gCoeff j) := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro J hr j hj
      let M := contractSub P J
      by_cases he : j = M.rank
      · rw [he]; exact ht J
      change M.rank ≤ r at hr
      change j ≤ M.rank at hj
      obtain ⟨e, hn⟩ := exists_nonloop_of_rank_pos M (by omega)
      have hstep : ∀ C, (contractSub M C).rank < M.rank →
          ∀ i, i ≤ (contractSub M C).rank →
            0 ≤ (contractSub M C).gCoeff i ∧ (p → 0 < (contractSub M C).gCoeff i) := by
        intro C hl
        unfold M at hl ⊢
        rw [contract_union] at hl ⊢
        exact ih _ (Nat.lt_of_lt_of_le hl hr) (union C J) (Nat.le_refl _)
      have hcon := contractElem_rank_of_not_loop M hn
      have hs := hstep (sing e) (show (contractElem M e).rank < M.rank by omega) j
        (show j ≤ (contractElem M e).rank by omega)
      have hnest := contraction_step hn (show j < M.rank by omega)
        (fun C hC hce i hi => (hstep C (by
          have := contractSub_circuit_rank M hC
          have := circuit_card_ge_two_of_nonloop M hn hC hce
          omega) i hi).1)
      refine ⟨Int.le_trans hs.1 hnest, ?_⟩
      intro h
      have hpos : 0 < (contractElem M e).gCoeff j := hs.2 h
      change 0 < M.gCoeff j
      omega
  exact fun J => aux _ J (Nat.le_refl _)

theorem long_lift_conditions {P : FinMatroid n} {c : Nat} (hcir : GirthGe P (P.rank - 1))
    (hg : CogirthGe P c) (hc : 5 ≤ c) (ht : LargeCogirth P.rank (n - P.rank) c) :
    LiftConditions P ∧ (2 * P.rank ≤ c * (c - 3) → PositiveContractions P) := by
  have hall := inherit_signs (P := P) (p := 2 * P.rank ≤ c * (c - 3)) (long_top hcir hg hc ht)
  refine ⟨?_, fun h J j hj => (hall J j hj).2 h⟩
  intro I hi
  have h5 := cogirthGe_contractSub (cogirthGe_mono hc hg) I
  have hr := contractSub_rank_of_indep P hi
  refine ⟨fun _ => (cogirthGe_two_iff_coloopless _).mp (cogirthGe_mono (by decide) h5), ?_, ?_⟩
  · have hs : NearLong (contractSub P I) := by
      by_cases h : 3 ≤ (contractSub P I).rank
      · exact (long_contraction hcir I h).1
      · intro A ha hsize
        exact singleton_small _ A ha (by omega)
    exact long_growth _ hs h5 (fun j hj => (hall I j hj).1)
  · intro e he hind j hj
    have hne : ¬ IsLoop (contractSub P I) e := by
      unfold IsLoop
      change P.rk (ins e I) - P.rk I ≠ 0
      rw [(isIndep_iff _ _).mp hind, (isIndep_iff _ _).mp hi, card_ins_of_false he]
      omega
    have heq : contractElem (contractSub P I) e = contractSub P (ins e I) :=
      contract_union P I (sing e)
    rw [← heq]
    apply contraction_step hne (by omega)
    intro C _ _ i hle
    rw [contract_union] at hle ⊢
    exact (hall _ i hle).1

theorem thm_long_circuits : Theorem1_2_Statement := by
  intro p P c _ hr hcir hcg hth n M he
  have hc : 5 ≤ c := by
    rcases hth with ⟨h, _⟩ | h
    · exact h
    · by_cases h5 : 5 ≤ c
      · exact h5
      have := Nat.mul_le_mul (show c ≤ 4 by omega) (show c - 3 ≤ 1 by omega)
      omega
  have ht : LargeCogirth P.rank (p - P.rank) c := by
    rcases hth with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hl := long_lift_conditions hcir hcg.1 hc ht
  have h := lift_all hl.1 he
  exact ⟨h.1, fun hpos => h.2 (hl.2 hpos)⟩

theorem cor_rank6_girth_cogirth_5 : Corollary8_2_Statement := by
  intro p P hr hcir hc n M he
  have h : GirthGe P (P.rank - 1) := by rw [hr]; exact hcir
  have ht : LargeCogirth P.rank (p - P.rank) 5 := Or.inr (Or.inr ⟨hr, rfl⟩)
  exact (lift_all (long_lift_conditions h hc (Nat.le_refl 5) ht).1 he).1

end StanleyRank5.FullPaper
