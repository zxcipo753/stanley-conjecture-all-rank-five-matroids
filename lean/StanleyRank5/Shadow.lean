import StanleyRank5.GeneralRank

namespace StanleyRank5.FullPaper

open StanleyRank5.SpecGate StanleyRank5.MatroidBasic StanleyRank5.NestedColex
open StanleyRank5.Macaulay StanleyRank5.Colex StanleyRank5.CircuitAndSign
open StanleyRank5.Rank4Lemma StanleyRank5.TriangleSplitAndCase2

variable {n : Nat}

/-- Pascal induction in the excess number of points. The base is the
    alternating sum of the rows of Pascal's triangle. -/
theorem full_transform (m r j : Nat) (hj : j ≤ r) :
    hTransform r (fun i => (binom (r + m) i : Int)) j = (binom (m + j - 1) j : Int) := by
  induction m generalizing r j with
  | zero =>
    rw [Nat.add_zero]
    unfold hTransform
    have he : sumInt ((List.range (j + 1)).map (fun i =>
        negOnePow (j - i) * (binom (r - i) (j - i) : Int) * (binom r i : Int))) =
        (binom r j : Int) * (if j = 0 then 1 else 0) := by
      rw [← sumInt_alt_binom, ← sumInt_map_mul_left]
      apply sumInt_map_congr
      intro i hi
      rw [List.mem_range] at hi
      rw [Int.mul_assoc, ← Int.natCast_mul, binom_mul_binom r j i (by omega) hj,
        Int.natCast_mul]
      grind
    rw [he]
    cases j with
    | zero => simp [Macaulay.binom_zero_right]
    | succ j =>
      rw [binom_eq_zero_of_lt (show 0 + (j + 1) - 1 < j + 1 by omega)]
      simp
  | succ m ih =>
    -- The shifted term keeps the excess and decreases the degree.
    induction j generalizing r with
    | zero =>
      unfold hTransform
      simp [sumInt_cons, sumInt_nil, negOnePow_zero, Macaulay.binom_zero_right]
    | succ k ihk =>
      have he : (fun i => (binom (r + (m + 1)) i : Int)) =
          (fun i => (binom (r + m) i : Int) + (if 1 ≤ i then (binom (r + m) (i - 1) : Int) else 0)) := by
        funext i
        cases i with
        | zero => simp [Macaulay.binom_zero_right]
        | succ i =>
          rw [← Nat.add_assoc, binom_succ_succ]
          simp only [show 1 ≤ i + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, Int.natCast_add]
          omega
      rw [he, hTransform_add, hTransform_shift r 1 (by omega)
        (fun i => (binom (r + m) i : Int)), ite_eq_left (show 1 ≤ k + 1 by omega),
        Nat.add_sub_cancel, ih r (k + 1) hj]
      have ht := ihk (r - 1) (by omega)
      rw [show r - 1 + (m + 1) = r + m by omega] at ht
      rw [ht, show m + 1 + (k + 1) - 1 = (m + k) + 1 by omega,
        show m + (k + 1) - 1 = m + k by omega,
        show m + 1 + k - 1 = m + k by omega, binom_succ_succ, Int.natCast_add]
      omega

def SmallSets (M : FinMatroid n) (q : Nat) : Prop :=
  ∀ A, sub A (nonloops M) → card A ≤ q → M.isIndep A = true

theorem dep_zero {M : FinMatroid n} {q : Nat} (hs : SmallSets M q) {i : Nat} (hi : i ≤ q) :
    depCount M i = 0 := by
  unfold depCount
  rw [List.countP_eq_zero]
  intro A _
  by_cases ha : sub A (nonloops M)
  · by_cases he : card A = i
    · simp [hs A ha (by omega)]
    · simp [he]
  · simp [ha]

theorem h_full {M : FinMatroid n} {i : Nat} (hi : i ≤ M.rank) (hs : SmallSets M i) :
    M.hCoeff i = (binom (nonloopCount M - M.rank + i - 1) i : Int) := by
  rw [hCoeff_eq_hTransform, ← full_transform (nonloopCount M - M.rank) M.rank i hi]
  unfold hTransform
  apply sumInt_map_congr
  intro k hk
  rw [List.mem_range] at hk
  have hf := fCoeff_add_depCount M k
  rw [dep_zero (i := k) hs (by omega), Nat.add_zero] at hf
  dsimp only
  rw [hf, show M.rank + (nonloopCount M - M.rank) = nonloopCount M by
    have := rank_le_size M; omega]

theorem g_transform (M : FinMatroid n) (i : Nat) :
    M.gCoeff i = hTransform (M.rank + 1) (fun k => (M.fCoeff k : Int)) i := by
  rw [hTransform_rank_succ M.rank (fun k => (M.fCoeff k : Int))
      (fun k hk => by simp [fCoeff_eq_zero_of_rank_lt M hk]),
    ← hCoeff_eq_hTransform, ← hCoeff_eq_hTransform]
  cases i <;> simp [FinMatroid.gCoeff]

theorem defect_transform {M : FinMatroid n} {v i : Nat}
    (hv : M.rank + 1 + v = nonloopCount M) (hi : i ≤ M.rank) :
    defect M v i = hTransform (M.rank + 1) (fun k => (depCount M k : Int)) i := by
  have h := full_transform v (M.rank + 1) i (by omega)
  have he : (fun k => (binom (M.rank + 1 + v) k : Int)) =
      (fun k => (M.fCoeff k : Int) + (depCount M k : Int)) := by
    funext k
    rw [hv, ← fCoeff_add_depCount, Int.natCast_add]
  rw [he, hTransform_add, ← g_transform] at h
  unfold defect
  omega

theorem g_full {M : FinMatroid n} {v i : Nat}
    (hv : M.rank + 1 + v = nonloopCount M) (hi : i ≤ M.rank) (hs : SmallSets M i) :
    M.gCoeff i = (binom (v + i - 1) i : Int) := by
  have h := defect_transform hv hi
  have hz : hTransform (M.rank + 1) (fun k => (depCount M k : Int)) i = 0 := by
    unfold hTransform
    apply sumInt_map_zero
    intro k hk
    rw [List.mem_range] at hk
    dsimp only
    rw [dep_zero (i := k) hs (by omega), Int.natCast_zero, Int.mul_zero]
  unfold defect at h
  omega

theorem first_defects {M : FinMatroid n} {v q : Nat}
    (hv : M.rank + 1 + v = nonloopCount M) (_hq : 2 ≤ q) (hr : q < M.rank)
    (hs : SmallSets M (q - 1)) :
    defect M v q = (depCount M q : Int) ∧
    defect M v (q + 1) = (depCount M (q + 1) : Int) -
      ((M.rank + 1 - q : Nat) : Int) * (depCount M q : Int) := by
  have hz : ∀ j, sumInt ((List.range q).map (fun i =>
      negOnePow (j - i) * (binom (M.rank + 1 - i) (j - i) : Int) * (depCount M i : Int))) = 0 := by
    intro j
    apply sumInt_map_zero
    intro i hi
    rw [List.mem_range] at hi
    rw [dep_zero (i := i) hs (by omega), Int.natCast_zero, Int.mul_zero]
  rw [defect_transform hv (show q ≤ M.rank by omega),
    defect_transform hv (show q + 1 ≤ M.rank by omega)]
  unfold hTransform
  constructor
  · rw [List.range_succ]
    simp only [List.map_append, List.map_singleton, sumInt_append, sumInt_cons, sumInt_nil,
      hz, Nat.sub_self, Macaulay.binom_zero_right, negOnePow_zero,
      show ((1 : Nat) : Int) = 1 by rfl, Int.one_mul]
    omega
  · rw [List.range_succ, List.range_succ]
    simp only [List.map_append, List.map_singleton, sumInt_append, sumInt_cons, sumInt_nil,
      hz, Nat.sub_self, show q + 1 - q = 1 by omega, Macaulay.binom_zero_right,
      binom_one_right, negOnePow_zero, show negOnePow 1 = -1 by rfl,
      show ((1 : Nat) : Int) = 1 by rfl, Int.neg_mul, Int.one_mul]
    omega

theorem sum_member {α : Type} {l : List α} {x : α} (hx : x ∈ l) (f : α → Nat) :
    f x ≤ sumNat (l.map f) := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
  rw [List.map_append, List.map_cons, sumNat_append, sumNat_cons]
  omega

theorem shadow_growth {M : FinMatroid n} {v q : Nat}
    (hv : M.rank + 1 + v = nonloopCount M) (hq : 2 ≤ q) (hr : q < M.rank)
    (hs : SmallSets M (q - 1)) (hg : 0 ≤ M.gCoeff q) :
    (M.gCoeff (q + 1)).toNat ≤ mac q (M.gCoeff q).toNat := by
  obtain ⟨h1, h2⟩ := first_defects hv hq hr hs
  unfold defect at h1 h2
  rw [show v + (q + 1) - 1 = v + q by omega, ← Int.natCast_mul] at h2
  obtain ⟨hd, hd'⟩ := flat_defect_sums M hq hs
  have ht : sumNat ((flatsOfRank M (q - 1)).map (fun F => binom (card F) q)) ≤
      binom (v + q - 1) q := by rw [← hd]; omega
  have hb : ∀ F ∈ flatsOfRank M (q - 1), card F ≤ v + q - 1 := by
    intro F hF
    have hl := sum_member hF (fun X => binom (card X) q)
    by_cases h : v + q - 1 < card F
    · have hlt := binom_strict_mono_left (d := q) (by omega) (by omega) h
      omega
    · omega
  rcases Nat.eq_zero_or_pos v with h0 | hp
  · have hz := binom_eq_zero_of_lt (show v + q - 1 < q by omega)
    have hz' := binom_eq_zero_of_lt (show v + q < q + 1 by omega)
    have hdep : depCount M q = 0 := by omega
    rw [hdep, Nat.mul_zero] at h2
    omega
  · have hphi := phi_sum_flats_le v q hp (by omega) _ hb ht
    have he : sumNat ((flatsOfRank M (q - 1)).map (fun F =>
          (v + q - card F) * binom (card F) q + binom (card F) (q + 1))) +
          (M.rank + 1 - q) * depCount M q ≤ depCount M (q + 1) := by
      refine Nat.le_trans ?_ hd'
      rw [hd, ← sumNat_map_mul_left, ← sumNat_map_add]
      apply sumNat_map_le
      intro F hF
      have hf := hb F hF
      have heq : nonloopCount M - card F = (v + q - card F) + (M.rank + 1 - q) := by omega
      rw [heq, Nat.add_mul]
      omega
    unfold phi at hphi
    rw [← hd] at hphi
    rw [show (M.gCoeff q).toNat = binom (v + q - 1) q - depCount M q by omega]
    omega

/-- A dependent set of size q+1 is either a circuit or has a dependent
    one-point deletion. Exactly the latter sets occur in the flat sum. -/
theorem second_count {M : FinMatroid n} {q : Nat} (hl : Loopless M) (hq : 2 ≤ q)
    (hs : SmallSets M (q - 1)) :
    depCount M (q + 1) = sumNat ((flatsOfRank M (q - 1)).map (fun F =>
        (nonloopCount M - card F) * binom (card F) q + binom (card F) (q + 1))) +
      circuitCount M (q + 1) := by
  rw [← (flat_defect_partition M hq hs).2.2]
  let hit := fun B : Subset n =>
    (flatsOfRank M (q - 1)).any (fun F => decide (q ≤ card (inter B F)))
  have hnl : ∀ B, sub B (nonloops M) := by
    intro B; rw [nonloops_full hl]; exact sub_full _
  have hex : ∀ B, card B = q + 1 → (hit B = true ↔
      ∃ x, B x = true ∧ M.isIndep (erase B x) = false) := by
    intro B hb
    unfold hit
    rw [List.any_eq_true]
    constructor
    · rintro ⟨F, hF, ht⟩
      have hf := ((mem_flatsOfRank _ _ _).mp hF).2.1
      obtain ⟨A, _, ha, he⟩ := fill_to (sub_empty (inter B F)) (k := q)
        (by rw [card_empty]; omega) (of_decide_eq_true ht)
      have hab := sub_trans ha (inter_sub_left _ _)
      obtain ⟨x, hx, hx'⟩ := exists_mem_sdiff_of_card_lt (A := A) (B := B) (by omega)
      have heq : A = erase B x := by
        apply eq_of_sub_of_card_eq
        · intro y hy
          have hne : y ≠ x := by intro e; subst y; rw [hx'] at hy; contradiction
          simp [erase, hab y hy, hne]
        · have := card_erase_of_true hx; omega
      have hm := M.rk_mono _ _ (sub_trans ha (inter_sub_right _ _))
      refine ⟨x, hx, ?_⟩
      rw [← heq]
      exact decide_eq_false (show M.rk A ≠ card A by omega)
    · rintro ⟨x, hx, hd⟩
      let A := erase B x
      have ha : card A = q := by have := card_erase_of_true hx; unfold A; omega
      have hrk : M.rk A = q - 1 := by
        obtain ⟨y, hy, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A)
          (by rw [card_empty]; omega)
        have := card_erase_of_true hy
        have hi := (isIndep_iff M _).mp (hs (erase A y) (hnl _) (by omega))
        have hm := M.rk_mono _ _ (erase_sub A y)
        have hu := M.rk_le_card A
        have hn : M.rk A ≠ card A := of_decide_eq_false hd
        omega
      let F := inter (cl M A) (nonloops M)
      have hF : F ∈ flatsOfRank M (q - 1) := by
        rw [← hrk]; exact inter_cl_nonloops_mem_flatsOfRank M
      refine ⟨F, hF, decide_eq_true ?_⟩
      rw [← ha]
      apply card_mono
      intro y hy
      exact (Bool.and_eq_true _ _).mpr ⟨erase_sub B x y hy,
        (Bool.and_eq_true _ _).mpr ⟨sub_cl M A y hy, hnl A y hy⟩⟩
  unfold depCount circuitCount
  change _ = (allSubsets n).countP (fun B =>
    decide (sub B (nonloops M)) && decide (card B = q + 1) && hit B) + _
  generalize allSubsets n = l
  induction l with
  | nil => rfl
  | cons B l ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
    by_cases hb : card B = q + 1
    · cases hh : hit B
      · have hc : isCircuitB M B = !M.isIndep B := by
          apply Bool.eq_iff_iff.mpr
          rw [isCircuitB_iff, Bool.not_eq_true']
          refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
          intro x hx
          cases hi : M.isIndep (erase B x)
          · have := (hex B hb).mpr ⟨x, hx, hi⟩
            rw [hh] at this; contradiction
          · rfl
        cases hi : M.isIndep B <;> simp [hb, hnl B, hc, hi] <;> omega
      · obtain ⟨x, hx, hd⟩ := (hex B hb).mp hh
        have hi : M.isIndep B = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          have := indep_subset M h (erase_sub B x)
          rw [hd] at this; contradiction
        have hc : isCircuitB M B = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          have := ((isCircuitB_iff _ _).mp h).2 x hx
          rw [hd] at this; contradiction
        simp [hi, hc, hnl B, hb] <;> omega
    · simp [hb]

theorem lem_shadow_general : Lemma6_2_Statement := by
  intro n M j hl hn hj hr hind
  let v := n - M.rank - 1
  have hv : M.rank + 1 + v = nonloopCount M := by rw [loopless_count hl]; unfold v; omega
  have hs : SmallSets M (j - 1) := by
    intro A _ ha
    obtain ⟨B, hAB, _, hb⟩ := fill_to (sub_full A) ha (by rw [card_full]; omega)
    exact indep_subset M (hind B hb) hAB
  obtain ⟨h1, h2⟩ := first_defects hv hj hr hs
  have hd := (flat_defect_sums M hj hs).1
  change ShadowConclusion M v j
  refine ⟨?_, h1.trans (congrArg (fun k : Nat => (k : Int)) hd), ?_, ?_⟩
  · intro i _ hi
    have hsi : SmallSets M i := fun A hA h => hs A hA (by omega)
    unfold defect
    rw [g_full hv (show i ≤ M.rank by omega) hsi, Int.sub_self]
  · rw [h2, second_count hl hj hs, hd, Int.natCast_add, ← sumInt_map_natCast,
      ← sumInt_map_natCast, ← sumInt_map_mul_left]
    have ht : ∀ a b c : Int, a + b - c = a - c + b := by intros; omega
    rw [ht, ← sumInt_map_sub]
    congr 1
    apply sumInt_map_congr
    intro F hF
    have hle := card_mono ((mem_flatsOfRank _ _ _).mp hF).1
    rw [card_nonloops] at hle
    have he : ((nonloopCount M - card F : Nat) : Int) - ((M.rank + 1 - j : Nat) : Int) =
        (v : Int) + (j : Int) - (card F : Int) := by omega
    rw [Int.natCast_add, Int.natCast_mul, ← he, Int.sub_mul]
    omega
  · intro hg
    have := shadow_growth hv hj hr hs hg
    omega

theorem singleton_small (M : FinMatroid n) : SmallSets M 1 := by
  intro A ha hc
  rcases Nat.eq_zero_or_pos (card A) with h | h
  · rw [card_eq_zero_iff.mp h]; exact indep_empty _
  obtain ⟨e, he, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A)
    (by rw [card_empty]; omega)
  have heq : sing e = A := eq_of_sub_of_card_eq
    (fun x hx => by rw [of_decide_eq_true hx]; exact he) (by rw [card_sing]; omega)
  rw [← heq, isIndep_iff, card_sing]
  exact (not_isLoop_iff_rk_one _ _).mp ((mem_nonloops_iff _ _).mp (ha e he))

theorem lem_rank4_iff : Lemma6_3_Statement := by
  intro n R hr
  have hf : IsOSequence 4 (TopClipped R) ↔
      0 ≤ R.gCoeff 1 ∧ 0 ≤ R.gCoeff 2 ∧ 0 ≤ R.gCoeff 3 := by
    constructor
    · intro ho
      have h := ho.1
      exact ⟨by simpa [TopClipped, hr] using h 1 (by decide),
        by simpa [TopClipped, hr] using h 2 (by decide),
        by simpa [TopClipped, hr] using h 3 (by decide)⟩
    · rintro ⟨h1, h2, h3⟩
      have hv : R.rank + 1 + (nonloopCount R - (R.rank + 1)) = nonloopCount R := by
        rw [gCoeff_one_eq R (by omega)] at h1; omega
      have h0 := gCoeff_zero R
      have h4 := rank4_quartic R hr h3
      have h12 := gCoeff_two_le_mac_one R (by omega) h1
      have h23 := shadow_growth (q := 2) hv (by decide) (by omega) (singleton_small R) h2
      have ht : (fun j => (TopClipped R j).toNat) = (fun j => (R.gCoeff j).toNat) := by
        funext j
        unfold TopClipped
        split
        · rw [Int.max_def]; split <;> omega
        · rfl
      constructor
      · intro j hj
        unfold TopClipped
        split
        · rw [Int.max_def]; split <;> omega
        · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> omega
      · rw [ht]
        refine ⟨by simp [h0], ?_⟩
        intro j hj hl
        have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl
        · exact h12
        · exact h23
        · exact h4
  refine ⟨hf, ?_⟩
  intro h h3
  apply hf.mpr
  rcases h with hc | hk
  · obtain ⟨e, he⟩ := exists_nonloop_of_rank_pos R (by omega)
    have hc3 := contractElem_rank_of_not_loop R he
    have hg := (rank3_coloopless_mac (contractElem R e) (by omega) (coloopless_contractElem hc e)).2.1
    have hn := rank4_coloopless_nest R hr hc he (j := 2) (by decide)
    exact ⟨gCoeff_one_nonneg_of_coloopless R (by omega) hc, Int.le_trans hg hn, h3⟩
  · have hg := mac_deg3_of_classes_ge R (by omega) (by omega)
    exact ⟨hg.1, hg.2.1, h3⟩

end StanleyRank5.FullPaper
