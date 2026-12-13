import StanleyRank5.Shadow

namespace StanleyRank5.FullPaper

open StanleyRank5.SpecGate StanleyRank5.MatroidBasic StanleyRank5.NestedColex
open StanleyRank5.Macaulay StanleyRank5.Colex StanleyRank5.CircuitAndSign
open StanleyRank5.Rank4Lemma StanleyRank5.TriangleSplitAndCase2

variable {n : Nat}

def points (M : FinMatroid n) := (List.finRange n).filter (nonloops M)

theorem points_length (M : FinMatroid n) : (points M).length = nonloopCount M := by
  exact (countP_eq_length_filter (List.finRange n) (nonloops M)).symm

theorem mem_points {M : FinMatroid n} {e : Fin n} :
    e ∈ points M ↔ ¬ IsLoop M e := by
  simp [points, mem_nonloops_iff]

theorem points_count {M : FinMatroid n} {A : Subset n} (hA : sub A (nonloops M)) :
    (points M).countP A = card A := by
  unfold points card
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.filter_cons, List.countP_cons]
    cases h : nonloops M e
    · have he : A e = false := Bool.eq_false_iff.mpr (fun h' => by
        have := hA e h'; rw [h] at this; contradiction)
      simp [he, ih]
    · simp [List.countP_cons, ih]

theorem sum_const_int {α : Type} (l : List α) (a : Int) :
    sumInt (l.map (fun _ => a)) = (l.length : Int) * a := by
  induction l with
  | nil => simp [sumInt_nil]
  | cons x l ih =>
    rw [List.map_cons, sumInt_cons, ih, List.length_cons]
    have h : ((l.length + 1 : Nat) : Int) = (l.length : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul, Int.add_comm]

theorem sum_le_int {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x ≤ g x) : sumInt (l.map f) ≤ sumInt (l.map g) := by
  have hnn := sumInt_map_nonneg l (fun x => g x - f x) (fun x hx => by have := h x hx; omega)
  rw [sumInt_map_sub] at hnn
  omega

theorem sum_tight_int {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x ≤ g x) (he : sumInt (l.map f) = sumInt (l.map g)) :
    ∀ x ∈ l, f x = g x := by
  intro x hx
  obtain ⟨p, s, rfl⟩ := List.append_of_mem hx
  have hp := sum_le_int (l := p) (f := f) (g := g)
    (fun y hy => h y (List.mem_append.mpr (Or.inl hy)))
  have hs := sum_le_int (l := s) (f := f) (g := g)
    (fun y hy => h y (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem x hy))))
  have hx' := h x (List.mem_append.mpr (Or.inr List.mem_cons_self))
  simp only [List.map_append, List.map_cons, sumInt_append, sumInt_cons] at he
  omega

theorem marked_sum (M : FinMatroid n) (i : Nat) :
    sumNat ((points M).map (fun e => if 1 ≤ i then (contractElem M e).fCoeff (i - 1) else 0)) =
      i * M.fCoeff i := by
  let p := fun A => M.isIndep A && decide (card A = i)
  have he : ∀ e ∈ points M, (if 1 ≤ i then (contractElem M e).fCoeff (i - 1) else 0) =
      sumNat ((allSubsets n).map (fun A => if (p A && A e) then 1 else 0)) := by
    intro e he
    rw [sumNat_map_ite_eq_countP _ (fun A => p A && A e)]
    exact (fCoeff_marked M (mem_points.mp he) i).symm
  rw [sumNat_map_congr he, sumNat_swap]
  change _ = i * (allSubsets n).countP p
  rw [← sumNat_map_ite_eq_countP, ← sumNat_map_mul_left]
  apply sumNat_map_congr
  intro A _
  cases ha : p A
  · simp [sumNat_map_const]
  · have hi := (Bool.and_eq_true _ _).mp ha
    have hc : card A = i := of_decide_eq_true hi.2
    simp only [Bool.true_and, ↓reduceIte, Nat.mul_one]
    rw [sumNat_map_ite_eq_countP _ A, points_count (sub_nonloops_of_isIndep M hi.1), hc]

theorem contractions_f (M : FinMatroid n) (i : Nat) :
    sumNat ((points M).map (fun e => (contractElem M e).fCoeff i)) =
      (i + 1) * M.fCoeff (i + 1) := by
  simpa only [show 1 ≤ i + 1 by omega, ↓reduceIte, Nat.add_sub_cancel] using marked_sum M (i + 1)

/-- Count extensions of independent codimension-one sets, inductively
    marking an element of each of the two layers. -/
theorem bases_lower (M : FinMatroid n) {c : Nat} (hc : CogirthGe M c)
    (hr : 1 ≤ M.rank) : c * M.fCoeff (M.rank - 1) ≤ M.rank * M.fCoeff M.rank := by
  have aux : ∀ d (T : FinMatroid n), T.rank = d + 1 → CogirthGe T c →
      c * T.fCoeff d ≤ (d + 1) * T.fCoeff (d + 1) := by
    intro d
    induction d with
    | zero =>
      intro T ht h
      rw [fCoeff_zero, Nat.mul_one, Nat.zero_add, Nat.one_mul, fCoeff_one_eq]
      have := corank_bound (show 1 ≤ T.rank by omega) h
      omega
    | succ d ih =>
      intro T ht h
      have hm : ∀ e ∈ points T, c * (contractElem T e).fCoeff d ≤
          (d + 1) * (contractElem T e).fCoeff (d + 1) := by
        intro e he
        have := contractElem_rank_of_not_loop T (mem_points.mp he)
        exact ih _ (by omega) (cogirthGe_contractElem h e)
      have hs := sumNat_map_le hm
      rw [sumNat_map_mul_left, sumNat_map_mul_left, contractions_f, contractions_f] at hs
      have he : c * ((d + 1) * T.fCoeff (d + 1)) = (d + 1) * (c * T.fCoeff (d + 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm c, Nat.mul_assoc]
      rw [he] at hs
      exact Nat.le_of_mul_le_mul_left hs (by omega)
  have he : M.rank = M.rank - 1 + 1 := by omega
  have h := aux _ M he hc
  rw [← he] at h
  exact h

theorem penult_binom (k : Nat) : binom (k + 1) k = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [binom_succ_succ, ih, binom_self]

/-- A derivative identity at the last coefficient. -/
theorem weighted_top (M : FinMatroid n) {d : Nat} (hr : M.rank = d + 1) :
    hTransform M.rank (fun i => (i : Int) * (M.fCoeff i : Int)) M.rank =
      M.hCoeff d + (M.rank : Int) * M.hCoeff M.rank := by
  rw [hCoeff_eq_sumInt M d (by omega), hCoeff_eq_sumInt M M.rank (Nat.le_refl _)]
  unfold hTransform
  rw [hr, List.range_succ (n := d + 1), ← sumInt_map_mul_left]
  simp only [List.map_append, List.map_singleton, sumInt_append, sumInt_cons, sumInt_nil,
    Int.add_zero, Nat.sub_self, negOnePow_zero, binom_self, show ((1 : Nat) : Int) = 1 by rfl, Int.one_mul]
  have he : ∀ a b c : Int, a + (b + c) = a + b + c := by intros; omega
  rw [he, ← sumInt_map_add]
  congr 1
  apply sumInt_map_congr
  intro i hi
  rw [List.mem_range] at hi
  rw [show d + 1 - i = d - i + 1 by omega, negOnePow_succ, penult_binom]
  have ht : ((d + 1 : Nat) : Int) = (i : Int) + ((d - i + 1 : Nat) : Int) := by omega
  rw [ht]
  grind

theorem contractions_top (M : FinMatroid n) (hr : 1 ≤ M.rank) :
    sumInt ((points M).map (fun e => (contractElem M e).hCoeff (M.rank - 1))) =
      M.hCoeff (M.rank - 1) + (M.rank : Int) * M.hCoeff M.rank := by
  let F := fun (e : Fin n) (i : Nat) =>
    if 1 ≤ i then ((contractElem M e).fCoeff (i - 1) : Int) else 0
  have hf : ∀ i, sumInt ((points M).map (fun e => F e i)) = (i : Int) * (M.fCoeff i : Int) := by
    intro i
    rw [← Int.natCast_mul, ← marked_sum, ← sumInt_map_natCast]
    apply sumInt_map_congr
    intro e _
    unfold F
    split <;> rfl
  rw [← weighted_top M (d := M.rank - 1) (by omega), ← funext hf, hTransform_sum]
  apply sumInt_map_congr
  intro e he
  have hc := contractElem_rank_of_not_loop M (mem_points.mp he)
  unfold F
  rw [hTransform_shift _ 1 hr (fun i => ((contractElem M e).fCoeff i : Int)), ite_eq_left hr,
    hCoeff_eq_hTransform, show (contractElem M e).rank = M.rank - 1 by omega]

end StanleyRank5.FullPaper
