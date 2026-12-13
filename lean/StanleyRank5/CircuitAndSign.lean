import StanleyRank5.Core
import StanleyRank5.Macaulay
import StanleyRank5.Colex
import StanleyRank5.MatroidBasic
import StanleyRank5.NestedColex

namespace StanleyRank5.CircuitAndSign

open StanleyRank5.SpecGate
open StanleyRank5.Macaulay
open StanleyRank5.Colex
open StanleyRank5.MatroidBasic
open StanleyRank5.NestedColex

/-! ## Constructive Decidable instances & tiny helpers -/

theorem eq_false_of_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b
  · rfl
  · exact Bool.noConfusion h

theorem finMatroid_ext {n : Nat} {M1 M2 : FinMatroid n} (h : ∀ A, M1.rk A = M2.rk A) :
    M1 = M2 := by
  cases M1 with
  | mk rk1 _ _ _ =>
    cases M2 with
    | mk rk2 _ _ _ =>
      have hrk : rk1 = rk2 := funext h
      subst hrk
      rfl

theorem erase_ins_of_false {n : Nat} {e : Fin n} {A : Subset n} (h : A e = false) :
    erase (ins e A) e = A := by
  apply subset_ext; intro x; unfold erase ins
  by_cases hxe : x = e
  · subst hxe; simp [h]
  · simp [hxe]

instance instDecidableEqSubset {n : Nat} : DecidableEq (Subset n) := fun A B =>
  if h : (List.finRange n).all (fun x => A x == B x) = true then
    isTrue (by
      apply subset_ext; intro x
      have hx := List.all_eq_true.mp h x (List.mem_finRange x)
      exact beq_iff_eq.mp hx)
  else
    isFalse (by
      intro heq; apply h; rw [List.all_eq_true]
      intro x _; subst heq; simp)

instance instDecidableSub {n : Nat} (A B : Subset n) : Decidable (sub A B) :=
  if h : (List.finRange n).all (fun x => !A x || B x) = true then
    isTrue (by
      intro x hAx
      have hx := List.all_eq_true.mp h x (List.mem_finRange x)
      rw [hAx] at hx; simpa using hx)
  else
    isFalse (by
      intro hsub; apply h; rw [List.all_eq_true]
      intro x _
      cases hAx : A x
      · simp
      · simp [hsub x hAx])

/-! ## Section 1: Cogirth, loops/coloops, algebraic `hTransform`, and deletion-contraction -/

theorem cogirthGe_mono {n : Nat} {M : FinMatroid n} {k1 k2 : Nat}
    (hle : k1 ≤ k2) (h : CogirthGe M k2) : CogirthGe M k1 :=
  fun S hS => h S (Nat.lt_of_lt_of_le hS hle)

theorem cogirthGe_two_iff_coloopless {n : Nat} (M : FinMatroid n) :
    CogirthGe M 2 ↔ IsColoopless M := by
  constructor
  · intro h e hcol
    have hc : card (sing e) < 2 := by rw [card_sing]; omega
    have hrk := h (sing e) hc
    have hce : compl (sing e) = erase fullSet e := by
      apply subset_ext; intro x; simp [compl, sing, erase, fullSet]
    rw [hce] at hrk
    unfold IsColoop at hcol
    omega
  · intro h S hS
    rcases Nat.eq_zero_or_pos (card S) with h0 | hpos
    · have hSe := card_eq_zero_iff.mp h0
      have hc : compl S = fullSet := by
        apply subset_ext; intro x; rw [hSe]; simp [compl, emptySet, fullSet]
      rw [hc]; rfl
    · have hc1 : card S = 1 := by omega
      obtain ⟨e, hSe, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := S) (by rw [card_empty]; omega)
      have hSsing : S = sing e := by
        have hsub : sub (sing e) S := by
          intro x hx
          have hxe : x = e := of_decide_eq_true hx
          subst hxe; exact hSe
        exact (eq_of_sub_of_card_eq hsub (by rw [card_sing, hc1])).symm
      have hce : compl S = erase fullSet e := by
        apply subset_ext; intro x; rw [hSsing]; simp [compl, sing, erase, fullSet]
      rw [hce]
      have hnc := h e
      unfold IsColoop at hnc
      have hle := rk_le_rank M (erase fullSet e)
      omega

theorem cogirthGe_contractSub {n : Nat} {M : FinMatroid n} {k : Nat}
    (h : CogirthGe M k) (X : Subset n) : CogirthGe (contractSub M X) k := by
  intro S hS
  have h1 : M.rk (compl S) = M.rank := h S hS
  have h2 : M.rk (compl S) ≤ M.rk (union (compl S) X) :=
    M.rk_mono _ _ (sub_union_left (compl S) X)
  have h3 : M.rk (union (compl S) X) ≤ M.rank := rk_le_rank M _
  have h4 : union fullSet X = fullSet := by
    apply subset_ext; intro x; simp [union, fullSet]
  change M.rk (union (compl S) X) - M.rk X = M.rk (union fullSet X) - M.rk X
  rw [h4]
  change M.rk (union (compl S) X) - M.rk X = M.rank - M.rk X
  omega

theorem cogirthGe_contractElem {n : Nat} {M : FinMatroid n} {k : Nat}
    (h : CogirthGe M k) (e : Fin n) : CogirthGe (contractElem M e) k :=
  cogirthGe_contractSub h (sing e)

theorem coloopless_contractSub {n : Nat} {M : FinMatroid n}
    (h : IsColoopless M) (X : Subset n) : IsColoopless (contractSub M X) :=
  (cogirthGe_two_iff_coloopless _).mp
    (cogirthGe_contractSub ((cogirthGe_two_iff_coloopless M).mpr h) X)

theorem coloopless_contractElem {n : Nat} {M : FinMatroid n}
    (h : IsColoopless M) (e : Fin n) : IsColoopless (contractElem M e) :=
  coloopless_contractSub h (sing e)

theorem inter_compl_sing {n : Nat} (A : Subset n) (e : Fin n) :
    inter A (compl (sing e)) = erase A e := by
  apply subset_ext; intro x; simp [inter, compl, sing, erase]

theorem union_sing_eq_ins {n : Nat} (A : Subset n) (e : Fin n) :
    union A (sing e) = ins e A := by
  apply subset_ext; intro x; simp only [union, sing, ins]; cases A x <;> cases decide (x = e) <;> rfl

theorem deleteElem_rk {n : Nat} (M : FinMatroid n) (e : Fin n) (A : Subset n) :
    (deleteElem M e).rk A = M.rk (erase A e) := by
  change M.rk (inter A (compl (sing e))) = M.rk (erase A e)
  rw [inter_compl_sing]

theorem contractElem_rk {n : Nat} (M : FinMatroid n) (e : Fin n) (A : Subset n) :
    (contractElem M e).rk A = M.rk (ins e A) - M.rk (sing e) := by
  change M.rk (union A (sing e)) - M.rk (sing e) = M.rk (ins e A) - M.rk (sing e)
  rw [union_sing_eq_ins]

theorem not_isLoop_iff_rk_one {n : Nat} (M : FinMatroid n) (e : Fin n) :
    ¬ IsLoop M e ↔ M.rk (sing e) = 1 := by
  unfold IsLoop
  have hle : M.rk (sing e) ≤ 1 := by
    have := M.rk_le_card (sing e); rw [card_sing] at this; exact this
  omega

theorem rk_ins_of_loop {n : Nat} (M : FinMatroid n) {e : Fin n} (hl : IsLoop M e) (A : Subset n) :
    M.rk (ins e A) = M.rk A := by
  have hsm := M.rk_submod (sing e) A
  have hu : union (sing e) A = ins e A := by
    apply subset_ext; intro x; simp [union, sing, ins]
  have hle := M.rk_mono A (ins e A) (sub_ins e A)
  rw [hu, hl] at hsm
  omega

theorem rk_erase_of_loop {n : Nat} (M : FinMatroid n) {e : Fin n} (hl : IsLoop M e) (A : Subset n) :
    M.rk (erase A e) = M.rk A := by
  cases hAe : A e
  · have : erase A e = A := by
      apply subset_ext; intro x; unfold erase
      by_cases hxe : x = e
      · subst hxe; simp [hAe]
      · simp [hxe]
    rw [this]
  · have hins : ins e (erase A e) = A := ins_erase_eq hAe
    have := rk_ins_of_loop M hl (erase A e)
    rw [hins] at this
    exact this.symm

theorem rk_ins_of_coloop {n : Nat} (M : FinMatroid n) {e : Fin n} (hc : IsColoop M e) (A : Subset n) :
    M.rk (ins e A) = M.rk (erase A e) + 1 := by
  have hsm := M.rk_submod (ins e A) (erase fullSet e)
  have hu : union (ins e A) (erase fullSet e) = fullSet := by
    apply subset_ext; intro x; unfold union ins erase fullSet
    by_cases hxe : x = e <;> simp [hxe]
  have hi : inter (ins e A) (erase fullSet e) = erase A e := by
    apply subset_ext; intro x; unfold inter ins erase fullSet
    by_cases hxe : x = e <;> simp [hxe]
  rw [hu, hi] at hsm
  have hle1 : M.rk (ins e A) ≤ M.rk (erase A e) + 1 := by
    have hins : ins e (erase A e) = ins e A := by
      apply subset_ext; intro x; unfold ins erase
      by_cases hxe : x = e <;> simp [hxe]
    rw [← hins]
    exact rk_ins_le M e (erase A e)
  unfold IsColoop FinMatroid.rank at hc
  omega

theorem not_isLoop_of_coloop {n : Nat} (M : FinMatroid n) {e : Fin n} (hc : IsColoop M e) :
    ¬ IsLoop M e := by
  intro hl
  have h1 := rk_ins_of_coloop M hc emptySet
  have h2 : ins e emptySet = sing e := by
    apply subset_ext; intro x; simp [ins, emptySet, sing]
  have h3 : erase emptySet e = emptySet := by
    apply subset_ext; intro x; simp [erase, emptySet]
  rw [h2, h3, rk_empty, hl] at h1
  omega

theorem deleteElem_rank_of_not_coloop {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hnc : ¬ IsColoop M e) : (deleteElem M e).rank = M.rank := by
  unfold FinMatroid.rank
  rw [deleteElem_rk]
  unfold IsColoop FinMatroid.rank at hnc
  have hle := rk_le_rank M (erase fullSet e)
  unfold FinMatroid.rank at hle
  omega

theorem deleteElem_rank_of_coloop {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hc : IsColoop M e) : (deleteElem M e).rank + 1 = M.rank := by
  unfold FinMatroid.rank
  rw [deleteElem_rk]
  have h1 := rk_ins_of_coloop M hc fullSet
  have h2 : ins e fullSet = fullSet := by
    apply subset_ext; intro x; simp [ins, fullSet]
  rw [h2] at h1
  exact h1.symm

theorem contractElem_rank_of_not_loop {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hnl : ¬ IsLoop M e) : (contractElem M e).rank + 1 = M.rank := by
  unfold FinMatroid.rank
  rw [contractElem_rk]
  have h1 : ins e fullSet = fullSet := by
    apply subset_ext; intro x; simp [ins, fullSet]
  have hr1 : M.rk (sing e) = 1 := (not_isLoop_iff_rk_one M e).mp hnl
  have hpos : 1 ≤ M.rk fullSet := by
    have := M.rk_mono (sing e) fullSet (fun _ _ => rfl); omega
  rw [h1, hr1]
  omega

theorem exists_nonloop_of_rank_pos {n : Nat} (M : FinMatroid n) (hr : 0 < M.rank) :
    ∃ e : Fin n, ¬ IsLoop M e := by
  obtain ⟨B, hB⟩ := exists_basis M
  have hc : card (emptySet (n := n)) < card B := by rw [card_empty, hB.2]; exact hr
  obtain ⟨e, hBe, _⟩ := exists_mem_sdiff_of_card_lt hc
  refine ⟨e, fun hl => ?_⟩
  have hsub : sub (sing e) B := by
    intro x hx; have hxe : x = e := of_decide_eq_true hx; subst hxe; exact hBe
  have hind := (isIndep_iff M (sing e)).mp (indep_subset M hB.1 hsub)
  rw [card_sing, hl] at hind
  omega

theorem fCoeff_eq_zero_of_rank_lt {n : Nat} (M : FinMatroid n) {i : Nat} (hi : M.rank < i) :
    M.fCoeff i = 0 := by
  unfold FinMatroid.fCoeff
  rw [countP_eq_length_filter]
  have hnil : (allSubsets n).filter (fun A => M.isIndep A && decide (card A = i)) = [] := by
    cases hf : (allSubsets n).filter (fun A => M.isIndep A && decide (card A = i)) with
    | nil => rfl
    | cons A rest =>
      exfalso
      have hmem : A ∈ (allSubsets n).filter (fun A => M.isIndep A && decide (card A = i)) := by
        rw [hf]; exact List.mem_cons_self
      have hcond := (List.mem_filter.mp hmem).2
      have h1 := (Bool.and_eq_true _ _).mp hcond
      have hind := (isIndep_iff M A).mp h1.1
      have hcard := of_decide_eq_true h1.2
      have hle := rk_le_rank M A
      omega
  rw [hnil]; rfl

theorem hCoeff_eq_zero_of_rank_lt {n : Nat} (M : FinMatroid n) {j : Nat} (hj : M.rank < j) :
    M.hCoeff j = 0 := by
  unfold FinMatroid.hCoeff
  have hnot : ¬ j ≤ M.rank := by omega
  simp [hnot]

theorem negOnePow_succ (k : Nat) : negOnePow (k + 1) = - negOnePow k := by
  unfold negOnePow
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

theorem negOnePow_zero : negOnePow 0 = 1 := rfl

theorem sumInt_map_zero {α : Type} (l : List α) (f : α → Int) (hf : ∀ x, x ∈ l → f x = 0) :
    sumInt (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, sumInt_cons]
    rw [hf a List.mem_cons_self, ih (fun x hx => hf x (List.mem_cons_of_mem a hx))]
    omega

theorem sumInt_map_sub {α : Type} (l : List α) (f g : α → Int) :
    sumInt (l.map (fun x => f x - g x)) = sumInt (l.map f) - sumInt (l.map g) := by
  induction l with
  | nil => simp [sumInt_nil]
  | cons a r ih => simp only [List.map_cons, sumInt_cons, ih]; omega

theorem sumInt_map_nonneg {α : Type} (l : List α) (f : α → Int)
    (hf : ∀ x, x ∈ l → 0 ≤ f x) : 0 ≤ sumInt (l.map f) := by
  induction l with
  | nil => simp [sumInt_nil]
  | cons a r ih =>
    simp only [List.map_cons, sumInt_cons]
    have h1 := hf a List.mem_cons_self
    have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    omega

/-- Pure algebraic `h`-transform of an integer sequence `f` at rank `r` and degree `j`. -/
def hTransform (r : Nat) (f : Nat → Int) (j : Nat) : Int :=
  sumInt ((List.range (j + 1)).map (fun i =>
    negOnePow (j - i) * (binom (r - i) (j - i) : Int) * f i))

theorem hCoeff_eq_hTransform {n : Nat} (M : FinMatroid n) (j : Nat) :
    M.hCoeff j = hTransform M.rank (fun i => (M.fCoeff i : Int)) j := by
  by_cases hj : j ≤ M.rank
  · exact hCoeff_eq_sumInt M j hj
  · rw [hCoeff_eq_zero_of_rank_lt M (by omega)]
    symm
    unfold hTransform
    apply sumInt_map_zero
    intro i hi
    rw [List.mem_range] at hi
    by_cases hir : i ≤ M.rank
    · have hlt : M.rank - i < j - i := by omega
      rw [binom_eq_zero_of_lt hlt]
      simp
    · dsimp only; rw [fCoeff_eq_zero_of_rank_lt M (by omega)]; simp

theorem hTransform_add (r : Nat) (f g : Nat → Int) (j : Nat) :
    hTransform r (fun i => f i + g i) j = hTransform r f j + hTransform r g j := by
  unfold hTransform
  rw [← sumInt_map_add]
  apply sumInt_map_congr
  intro i _
  rw [Int.mul_add]

theorem hTransform_sum {α : Type} (r : Nat) (l : List α) (F : α → Nat → Int) (j : Nat) :
    hTransform r (fun i => sumInt (l.map (fun a => F a i))) j =
      sumInt (l.map (fun a => hTransform r (F a) j)) := by
  unfold hTransform
  have h1 :
      sumInt ((List.range (j + 1)).map (fun i =>
        negOnePow (j - i) * (binom (r - i) (j - i) : Int) * sumInt (l.map (fun a => F a i)))) =
      sumInt ((List.range (j + 1)).map (fun i =>
        sumInt (l.map (fun a =>
          negOnePow (j - i) * (binom (r - i) (j - i) : Int) * F a i)))) := by
    apply sumInt_map_congr
    intro i _
    rw [← sumInt_map_mul_left]
  rw [h1, sumInt_swap]

theorem range_add_split (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun k => a + k) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have heq : a + (b + 1) = (a + b) + 1 := by omega
    rw [heq, List.range_succ, ih, List.range_succ, List.map_append, List.map_singleton,
        List.append_assoc]

theorem hTransform_shift (r s : Nat) (_hs : s ≤ r) (f : Nat → Int) (j : Nat) :
    hTransform r (fun i => if s ≤ i then f (i - s) else 0) j =
      if s ≤ j then hTransform (r - s) f (j - s) else 0 := by
  by_cases hsj : s ≤ j
  · simp only [hsj, ↓reduceIte]
    unfold hTransform
    have hsplit : j + 1 = s + (j - s + 1) := by omega
    rw [hsplit, range_add_split, List.map_append, sumInt_append]
    have hfirst :
        sumInt ((List.range s).map (fun i =>
          negOnePow (s + (j - s + 1) - 1 - i) *
            (binom (r - i) (s + (j - s + 1) - 1 - i) : Int) *
            (if s ≤ i then f (i - s) else 0))) = 0 := by
      apply sumInt_map_zero
      intro i hi
      rw [List.mem_range] at hi
      have hnot : ¬ s ≤ i := by omega
      simp [hnot]
    have hfirst' :
        sumInt ((List.range s).map (fun i =>
          negOnePow (j - i) * (binom (r - i) (j - i) : Int) *
            (if s ≤ i then f (i - s) else 0))) = 0 := by
      apply sumInt_map_zero
      intro i hi
      rw [List.mem_range] at hi
      have hnot : ¬ s ≤ i := by omega
      simp [hnot]
    rw [hfirst', Int.zero_add, List.map_map]
    apply sumInt_map_congr
    intro k _
    have hge : s ≤ s + k := by omega
    have h1 : j - (s + k) = (j - s) - k := by omega
    have h2 : r - (s + k) = (r - s) - k := by omega
    have h3 : (s + k) - s = k := by omega
    simp only [Function.comp_apply, hge, ↓reduceIte, h1, h2, h3]
  · simp only [hsj, ↓reduceIte]
    unfold hTransform
    apply sumInt_map_zero
    intro i hi
    rw [List.mem_range] at hi
    have hnot : ¬ s ≤ i := by omega
    simp [hnot]

theorem hTransform_rank_succ (r : Nat) (f : Nat → Int) (hf : ∀ i, r < i → f i = 0) (j : Nat) :
    hTransform (r + 1) f j =
      hTransform r f j - (if j = 0 then 0 else hTransform r f (j - 1)) := by
  cases j with
  | zero =>
    unfold hTransform
    simp [List.range_succ, sumInt_cons, sumInt_nil, binom_zero_right, negOnePow_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    unfold hTransform
    have hL :
        sumInt ((List.range (k + 1 + 1)).map (fun i =>
          negOnePow (k + 1 - i) * (binom (r + 1 - i) (k + 1 - i) : Int) * f i)) =
        sumInt ((List.range (k + 1)).map (fun i =>
          negOnePow (k + 1 - i) * (binom (r + 1 - i) (k + 1 - i) : Int) * f i)) +
        (negOnePow (k + 1 - (k + 1)) * (binom (r + 1 - (k + 1)) (k + 1 - (k + 1)) : Int) * f (k + 1) + 0) := by
      rw [List.range_succ, List.map_append, List.map_singleton, sumInt_append, sumInt_cons, sumInt_nil]
    have hR :
        sumInt ((List.range (k + 1 + 1)).map (fun i =>
          negOnePow (k + 1 - i) * (binom (r - i) (k + 1 - i) : Int) * f i)) =
        sumInt ((List.range (k + 1)).map (fun i =>
          negOnePow (k + 1 - i) * (binom (r - i) (k + 1 - i) : Int) * f i)) +
        (negOnePow (k + 1 - (k + 1)) * (binom (r - (k + 1)) (k + 1 - (k + 1)) : Int) * f (k + 1) + 0) := by
      rw [List.range_succ, List.map_append, List.map_singleton, sumInt_append, sumInt_cons, sumInt_nil]
    rw [hL, hR]
    have hlast :
        negOnePow (k + 1 - (k + 1)) * (binom (r + 1 - (k + 1)) (k + 1 - (k + 1)) : Int) * f (k + 1) =
        negOnePow (k + 1 - (k + 1)) * (binom (r - (k + 1)) (k + 1 - (k + 1)) : Int) * f (k + 1) := by
      simp [binom_zero_right]
    have hbody :
        sumInt ((List.range (k + 1)).map (fun i =>
          negOnePow (k + 1 - i) * (binom (r + 1 - i) (k + 1 - i) : Int) * f i)) =
        sumInt ((List.range (k + 1)).map (fun i =>
          negOnePow (k + 1 - i) * (binom (r - i) (k + 1 - i) : Int) * f i)) -
        sumInt ((List.range (k + 1)).map (fun i =>
          negOnePow (k - i) * (binom (r - i) (k - i) : Int) * f i)) := by
      rw [← sumInt_map_sub]
      apply sumInt_map_congr
      intro i hi
      rw [List.mem_range] at hi
      by_cases hir : i ≤ r
      · have hri : r + 1 - i = (r - i) + 1 := by omega
        have hki : k + 1 - i = (k - i) + 1 := by omega
        rw [hri, hki, binom_succ_succ, negOnePow_succ, Int.natCast_add]
        grind
      · rw [hf i (by omega)]
        simp
    rw [hlast, hbody]
    omega

/-- Count independent sets marked at a specified point. -/
theorem fCoeff_marked {n : Nat} (M : FinMatroid n) {e : Fin n} (hnl : ¬ IsLoop M e) (i : Nat) :
    (allSubsets n).countP (fun A => M.isIndep A && decide (card A = i) && A e) =
      (if 1 ≤ i then (contractElem M e).fCoeff (i - 1) else 0) := by
  have hr1 : M.rk (sing e) = 1 := (not_isLoop_iff_rk_one M e).mp hnl
  unfold FinMatroid.fCoeff
  -- Second term = if 1 ≤ i then (contractElem M e).fCoeff (i - 1) else 0
  by_cases hi : 1 ≤ i
  · simp only [hi, ↓reduceIte]
    rw [countP_eq_length_filter, countP_eq_length_filter]
    apply length_eq_of_nodup_bij
      (nodup_filter (allSubsets_nodup n) _)
      (nodup_filter (allSubsets_nodup n) _)
      (fun A => erase A e) (fun B => ins e B)
    · intro A hA
      have hmem := (List.mem_filter.mp hA).2
      have h12 := (Bool.and_eq_true _ _).mp hmem
      have h11 := (Bool.and_eq_true _ _).mp h12.1
      have hind := (isIndep_iff M A).mp h11.1
      have hcard := of_decide_eq_true h11.2
      have hAe := h12.2
      have hc_er := card_erase_of_true hAe
      have hins := ins_erase_eq hAe
      refine List.mem_filter.mpr ⟨mem_allSubsets _, ?_⟩
      rw [Bool.and_eq_true]
      refine ⟨(isIndep_iff _ _).mpr ?_, decide_eq_true (by omega)⟩
      rw [contractElem_rk, hins, hr1, hind]
      omega
    · intro B hB
      have hmem := (List.mem_filter.mp hB).2
      have h12 := (Bool.and_eq_true _ _).mp hmem
      have hind := (isIndep_iff _ B).mp h12.1
      have hcard := of_decide_eq_true h12.2
      rw [contractElem_rk, hr1] at hind
      have hBe : B e = false := by
        cases h : B e
        · rfl
        · exfalso
          have hins : ins e B = B := ins_eq_self h
          rw [hins] at hind
          have := M.rk_le_card B
          have := card_erase_of_true h
          omega
      have hc_ins := card_ins_of_false hBe
      have hpos : 1 ≤ M.rk (ins e B) := by
        have := M.rk_mono (sing e) (ins e B) (fun x hx => by
          have hxe : x = e := of_decide_eq_true hx; subst hxe; simp [ins])
        omega
      refine List.mem_filter.mpr ⟨mem_allSubsets _, ?_⟩
      rw [Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨(isIndep_iff M _).mpr (by omega), decide_eq_true (by omega)⟩, by simp [ins]⟩
    · intro A hA
      have hAe := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hA).2).2
      exact ins_erase_eq hAe
    · intro B hB
      have hmem := (List.mem_filter.mp hB).2
      have hind := (isIndep_iff _ B).mp ((Bool.and_eq_true _ _).mp hmem).1
      rw [contractElem_rk, hr1] at hind
      have hBe : B e = false := by
        cases h : B e
        · rfl
        · exfalso; rw [ins_eq_self h] at hind; have := M.rk_le_card B; have := card_erase_of_true h; omega
      exact erase_ins_of_false hBe
  · simp only [hi, ↓reduceIte]
    rw [countP_eq_length_filter]
    have hnil : (allSubsets n).filter (fun A => M.isIndep A && decide (card A = i) && A e) = [] := by
      cases hf : (allSubsets n).filter (fun A => M.isIndep A && decide (card A = i) && A e) with
      | nil => rfl
      | cons A rest =>
        exfalso
        have hmem : A ∈ (allSubsets n).filter (fun A => M.isIndep A && decide (card A = i) && A e) := by
          rw [hf]; exact List.mem_cons_self
        have h12 := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hmem).2
        have hcard := of_decide_eq_true ((Bool.and_eq_true _ _).mp h12.1).2
        have hc := card_erase_of_true h12.2
        omega
    rw [hnil]; rfl

/-- `fCoeff` split at any nonloop `e` (whether coloop or not). -/
theorem fCoeff_nonloop_split {n : Nat} (M : FinMatroid n) {e : Fin n} (hnl : ¬ IsLoop M e) (i : Nat) :
    M.fCoeff i = (deleteElem M e).fCoeff i + (if 1 ≤ i then (contractElem M e).fCoeff (i - 1) else 0) := by
  -- Split independent sets of size i into those with A e = false and A e = true
  have hpart :
      (allSubsets n).countP (fun A => M.isIndep A && decide (card A = i)) =
      (allSubsets n).countP (fun A => M.isIndep A && decide (card A = i) && !A e) +
      (allSubsets n).countP (fun A => M.isIndep A && decide (card A = i) && A e) := by
    have aux : ∀ (l : List (Subset n)) (p q : Subset n → Bool),
        l.countP p = l.countP (fun x => p x && !q x) + l.countP (fun x => p x && q x) := by
      intro l p q
      induction l with
      | nil => rfl
      | cons a r ih =>
        simp only [List.countP_cons]
        cases p a <;> cases q a <;> simp [ih] <;> omega
    exact aux (allSubsets n) _ (fun A => A e)
  unfold FinMatroid.fCoeff
  rw [hpart]
  -- First term = (deleteElem M e).fCoeff i
  have h1 :
      (allSubsets n).countP (fun A => M.isIndep A && decide (card A = i) && !A e) =
      (allSubsets n).countP (fun A => (deleteElem M e).isIndep A && decide (card A = i)) := by
    have hpred : ∀ A : Subset n,
        (M.isIndep A && decide (card A = i) && !A e) =
        ((deleteElem M e).isIndep A && decide (card A = i)) := by
      intro A
      cases hAe : A e
      · have her : erase A e = A := by
          apply subset_ext; intro x; unfold erase
          by_cases hxe : x = e
          · subst hxe; simp [hAe]
          · simp [hxe]
        have hind : (deleteElem M e).isIndep A = M.isIndep A := by
          unfold FinMatroid.isIndep; rw [deleteElem_rk, her]
        simp [hind]
      · have hnot : (deleteElem M e).isIndep A = false := by
          unfold FinMatroid.isIndep
          rw [deleteElem_rk]
          have hle := M.rk_le_card (erase A e)
          have hc := card_erase_of_true hAe
          have hne : M.rk (erase A e) ≠ card A := by omega
          simp [hne]
        simp [hnot]
    simp [hpred]
  rw [h1]
  congr 1
  exact fCoeff_marked M hnl i

/-- Deletion-contraction for `hCoeff` at any nonloop, noncoloop `e`. -/
theorem hCoeff_del_contract {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hnl : ¬ IsLoop M e) (hnc : ¬ IsColoop M e) (j : Nat) :
    M.hCoeff j =
      (deleteElem M e).hCoeff j + (if 1 ≤ j then (contractElem M e).hCoeff (j - 1) else 0) := by
  have hr_del : (deleteElem M e).rank = M.rank := deleteElem_rank_of_not_coloop M hnc
  have hr_con : (contractElem M e).rank + 1 = M.rank := contractElem_rank_of_not_loop M hnl
  have hr_pos : 1 ≤ M.rank := by omega
  rw [hCoeff_eq_hTransform M j, hCoeff_eq_hTransform (deleteElem M e) j]
  have hf : (fun i => (M.fCoeff i : Int)) =
      (fun i => ((deleteElem M e).fCoeff i : Int) +
        (if 1 ≤ i then ((contractElem M e).fCoeff (i - 1) : Int) else 0)) := by
    funext i
    rw [fCoeff_nonloop_split M hnl i]
    by_cases hi : 1 ≤ i <;> simp [hi, Int.natCast_add]
  rw [hf, hTransform_add, hr_del]
  congr 1
  have hsh := hTransform_shift M.rank 1 hr_pos (fun i => ((contractElem M e).fCoeff i : Int)) j
  have hrc : M.rank - 1 = (contractElem M e).rank := by omega
  rw [hrc] at hsh
  rw [hsh]
  by_cases hj : 1 ≤ j
  · simp only [hj, ↓reduceIte]; exact (hCoeff_eq_hTransform (contractElem M e) (j - 1)).symm
  · simp [hj]

/-- Deleting or contracting a loop preserves `hCoeff`. -/
theorem hCoeff_deleteElem_of_loop {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hl : IsLoop M e) (j : Nat) : (deleteElem M e).hCoeff j = M.hCoeff j := by
  have heq : deleteElem M e = M := by
    apply finMatroid_ext; intro A
    rw [deleteElem_rk]
    exact rk_erase_of_loop M hl A
  rw [heq]

theorem hCoeff_contractElem_of_loop {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hl : IsLoop M e) (j : Nat) : (contractElem M e).hCoeff j = M.hCoeff j := by
  have heq : contractElem M e = M := by
    apply finMatroid_ext; intro A
    rw [contractElem_rk, rk_ins_of_loop M hl A, hl]
    omega
  rw [heq]

/-- Deleting or contracting a coloop preserves `hCoeff` (and `deleteElem M e = contractElem M e`). -/
theorem deleteElem_eq_contractElem_of_coloop {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hc : IsColoop M e) : deleteElem M e = contractElem M e := by
  have hnl := not_isLoop_of_coloop M hc
  have hr1 : M.rk (sing e) = 1 := (not_isLoop_iff_rk_one M e).mp hnl
  apply finMatroid_ext; intro A
  rw [deleteElem_rk, contractElem_rk, hr1, rk_ins_of_coloop M hc A]
  omega

theorem hCoeff_deleteElem_of_coloop {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hc : IsColoop M e) (j : Nat) : (deleteElem M e).hCoeff j = M.hCoeff j := by
  have hnl := not_isLoop_of_coloop M hc
  have hr_del : (deleteElem M e).rank + 1 = M.rank := deleteElem_rank_of_coloop M hc
  have hdeq : deleteElem M e = contractElem M e := deleteElem_eq_contractElem_of_coloop M hc
  rw [hCoeff_eq_hTransform M j, hCoeff_eq_hTransform (deleteElem M e) j]
  have hf : (fun i => (M.fCoeff i : Int)) =
      (fun i => ((deleteElem M e).fCoeff i : Int) +
        (if 1 ≤ i then ((deleteElem M e).fCoeff (i - 1) : Int) else 0)) := by
    funext i
    rw [fCoeff_nonloop_split M hnl i, ← hdeq]
    by_cases hi : 1 ≤ i <;> simp [hi, Int.natCast_add]
  rw [hf, hTransform_add, ← hr_del]
  have h1 := hTransform_rank_succ (deleteElem M e).rank
    (fun i => ((deleteElem M e).fCoeff i : Int))
    (fun i hi => by rw [fCoeff_eq_zero_of_rank_lt _ hi]; rfl) j
  have h2 := hTransform_shift ((deleteElem M e).rank + 1) 1 (by omega)
    (fun i => ((deleteElem M e).fCoeff i : Int)) j
  rw [Nat.add_sub_cancel] at h2
  rw [h1, h2]
  cases j with
  | zero => simp
  | succ k => simp

theorem hCoeff_contractElem_of_coloop {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hc : IsColoop M e) (j : Nat) : (contractElem M e).hCoeff j = M.hCoeff j := by
  rw [← deleteElem_eq_contractElem_of_coloop M hc]
  exact hCoeff_deleteElem_of_coloop M hc j

/-- Number of nonloops of `M`. -/
def nonloopCount {n : Nat} (M : FinMatroid n) : Nat :=
  card (fun e => !decide (M.rk (sing e) = 0))

theorem nonloopCount_deleteElem_lt {n : Nat} (M : FinMatroid n) {e : Fin n} (hnl : ¬ IsLoop M e) :
    nonloopCount (deleteElem M e) < nonloopCount M := by
  unfold nonloopCount
  have hsub : sub (fun x => !decide ((deleteElem M e).rk (sing x) = 0))
      (erase (fun x => !decide (M.rk (sing x) = 0)) e) := by
    intro x hx
    unfold erase
    by_cases hxe : x = e
    · subst hxe
      have h0 : (deleteElem M x).rk (sing x) = 0 := by
        rw [deleteElem_rk]
        have : erase (sing x) x = emptySet := by
          apply subset_ext; intro y; unfold erase sing emptySet
          by_cases h : y = x <;> simp [h]
        rw [this, rk_empty]
      simp [h0] at hx
    · have her : erase (sing x) e = sing x := by
        apply subset_ext; intro y; unfold erase sing
        by_cases hyx : y = x
        · subst hyx; simp [hxe]
        · simp [hyx]
      dsimp only at hx; rw [deleteElem_rk, her] at hx; simp [hx, hxe]
  have hmem : (fun x => !decide (M.rk (sing x) = 0)) e = true := by
    unfold IsLoop at hnl; simp [hnl]
  have hle := card_mono hsub
  have hc := card_erase_of_true (A := fun x => !decide (M.rk (sing x) = 0)) hmem
  omega

theorem nonloopCount_contractElem_lt {n : Nat} (M : FinMatroid n) {e : Fin n} (hnl : ¬ IsLoop M e) :
    nonloopCount (contractElem M e) < nonloopCount M := by
  unfold nonloopCount
  have hsub : sub (fun x => !decide ((contractElem M e).rk (sing x) = 0))
      (erase (fun x => !decide (M.rk (sing x) = 0)) e) := by
    intro x hx
    unfold erase
    by_cases hxe : x = e
    · subst hxe
      have h0 : (contractElem M x).rk (sing x) = 0 := by
        rw [contractElem_rk]
        have : ins x (sing x) = sing x := by
          apply subset_ext; intro y; simp [ins, sing]
        rw [this]; omega
      simp [h0] at hx
    · have hne0 : (contractElem M e).rk (sing x) ≠ 0 := by simpa using hx
      have hmx : M.rk (sing x) ≠ 0 := by
        intro hlx
        rw [contractElem_rk] at hne0
        have h1 := M.rk_submod (sing e) (sing x)
        have hu : union (sing e) (sing x) = ins e (sing x) := by
          apply subset_ext; intro y; simp [union, sing, ins]
        rw [hu, hlx] at h1
        have h2 := M.rk_mono (sing e) (ins e (sing x)) (fun y hy => by
          have := of_decide_eq_true hy; subst this; simp [ins])
        omega
      simp [hmx, hxe]
  have hmem : (fun x => !decide (M.rk (sing x) = 0)) e = true := by
    unfold IsLoop at hnl; simp [hnl]
  have hle := card_mono hsub
  have hc := card_erase_of_true (A := fun x => !decide (M.rk (sing x) = 0)) hmem
  omega

/-- Every `h_j(M)` is nonnegative. -/
theorem hCoeff_nonneg {n : Nat} (M : FinMatroid n) (j : Nat) : 0 ≤ M.hCoeff j := by
  have aux : ∀ k (M : FinMatroid n), nonloopCount M ≤ k → ∀ j, 0 ≤ M.hCoeff j := by
    intro k
    induction k with
    | zero =>
      intro M hk j
      have hr0 : M.rank = 0 := by
        rcases Nat.eq_zero_or_pos M.rank with h0 | hpos
        · exact h0
        · exfalso
          obtain ⟨e, hnl⟩ := exists_nonloop_of_rank_pos M hpos
          have hmem : (fun x => !decide (M.rk (sing x) = 0)) e = true := by
            unfold IsLoop at hnl; simp [hnl]
          have hc := card_erase_of_true (A := fun x => !decide (M.rk (sing x) = 0)) hmem
          unfold nonloopCount at hk
          omega
      cases j with
      | zero => rw [hCoeff_zero M]; omega
      | succ j' => rw [hCoeff_eq_zero_of_rank_lt M (by omega)]; omega
    | succ k ih =>
      intro M hk j
      rcases Nat.eq_zero_or_pos M.rank with h0 | hpos
      · cases j with
        | zero => rw [hCoeff_zero M]; omega
        | succ j' => rw [hCoeff_eq_zero_of_rank_lt M (by omega)]; omega
      · obtain ⟨e, hnl⟩ := exists_nonloop_of_rank_pos M hpos
        have hdlt := nonloopCount_deleteElem_lt M hnl
        have hclt := nonloopCount_contractElem_lt M hnl
        by_cases hcol : IsColoop M e
        · rw [← hCoeff_deleteElem_of_coloop M hcol j]
          exact ih (deleteElem M e) (by omega) j
        · rw [hCoeff_del_contract M hnl hcol j]
          have h1 := ih (deleteElem M e) (by omega) j
          by_cases hj : 1 ≤ j
          · simp only [hj, ↓reduceIte]
            have h2 := ih (contractElem M e) (by omega) (j - 1)
            omega
          · simp only [hj, ↓reduceIte]; omega
  exact aux (nonloopCount M) M (Nat.le_refl _) j

/-- For any coloopless matroid `M`, `h_r(M) > 0`. -/
theorem hCoeff_top_pos_of_coloopless {n : Nat} (M : FinMatroid n) (hcol : IsColoopless M) :
    0 < M.hCoeff M.rank := by
  have aux : ∀ r (M : FinMatroid n), M.rank = r → IsColoopless M → 0 < M.hCoeff r := by
    intro r
    induction r with
    | zero =>
      intro M _ _
      rw [hCoeff_zero M]; omega
    | succ r ih =>
      intro M hr hcol
      obtain ⟨e, hnl⟩ := exists_nonloop_of_rank_pos M (by omega)
      have hnc : ¬ IsColoop M e := hcol e
      rw [hCoeff_del_contract M hnl hnc (r + 1)]
      simp only [show 1 ≤ r + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      have h1 := hCoeff_nonneg (deleteElem M e) (r + 1)
      have hr_c : (contractElem M e).rank = r := by
        have := contractElem_rank_of_not_loop M hnl; omega
      have h2 := ih (contractElem M e) hr_c (coloopless_contractElem hcol e)
      omega
  exact aux M.rank M rfl hcol

theorem hCoeff_rank_eq_zero_of_coloop {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hc : IsColoop M e) : M.hCoeff M.rank = 0 := by
  rw [← hCoeff_deleteElem_of_coloop M hc M.rank]
  have hr := deleteElem_rank_of_coloop M hc
  exact hCoeff_eq_zero_of_rank_lt (deleteElem M e) (by omega)

/-! ## Section 2: Lemma 5.1 — Fundamental-circuit recursion -/

/-- Decidable Boolean circuit test. -/
def isCircuitB {n : Nat} (M : FinMatroid n) (C : Subset n) : Bool :=
  !M.isIndep C && (List.finRange n).all (fun x => !C x || M.isIndep (erase C x))

theorem isCircuitB_iff {n : Nat} (M : FinMatroid n) (C : Subset n) :
    isCircuitB M C = true ↔ IsCircuit M C := by
  unfold isCircuitB IsCircuit
  rw [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · rintro ⟨hdep, hall⟩
    refine ⟨hdep, fun x hx => ?_⟩
    have h := hall x (List.mem_finRange x)
    rcases (Bool.or_eq_true _ _).mp h with hnot | hind
    · rw [hx] at hnot; exact Bool.noConfusion hnot
    · exact hind
  · rintro ⟨hdep, hall⟩
    refine ⟨hdep, fun x _ => ?_⟩
    cases hx : C x
    · simp
    · simp [hall x hx]

/-- List of all circuits of `M` containing `e`. -/
def circuitsThrough {n : Nat} (M : FinMatroid n) (e : Fin n) : List (Subset n) :=
  (allSubsets n).filter (fun C => isCircuitB M C && C e)

theorem circuitsThrough_nodup {n : Nat} (M : FinMatroid n) (e : Fin n) :
    (circuitsThrough M e).Nodup :=
  nodup_filter (allSubsets_nodup n) _

theorem mem_circuitsThrough {n : Nat} (M : FinMatroid n) (e : Fin n) (C : Subset n) :
    C ∈ circuitsThrough M e ↔ IsCircuit M C ∧ C e = true := by
  unfold circuitsThrough
  rw [List.mem_filter, Bool.and_eq_true, isCircuitB_iff]
  exact ⟨fun h => h.2, fun h => ⟨mem_allSubsets C, h⟩⟩

theorem contractSub_circuit_eq {n : Nat} (M : FinMatroid n) {C : Subset n} {e : Fin n}
    (hC : IsCircuit M C) (hCe : C e = true) :
    contractSub M C = contractSub M (erase C e) := by
  have hrkC : M.rk C = M.rk (erase C e) := by
    have h1 := circuit_rk hC
    have h2 := (isIndep_iff M (erase C e)).mp (hC.2 e hCe)
    have h3 := card_erase_of_true hCe
    omega
  have hrk_u : ∀ A : Subset n, M.rk (union A C) = M.rk (union A (erase C e)) := by
    intro A
    have hle1 : M.rk (union A (erase C e)) ≤ M.rk (union A C) :=
      M.rk_mono _ _ (fun x hx => by
        unfold union at hx ⊢
        rcases (Bool.or_eq_true _ _).mp hx with hA | hE
        · simp [hA]
        · simp [erase_sub C e x hE])
    have hsm := M.rk_submod (union A (erase C e)) C
    have hu : union (union A (erase C e)) C = union A C := by
      apply subset_ext; intro x; unfold union erase
      by_cases hxe : x = e
      · subst hxe; simp [hCe]
      · simp [hxe]
    have hsub_i : sub (erase C e) (inter (union A (erase C e)) C) := by
      intro x hx
      unfold inter union
      have hCx := erase_sub C e x hx
      simp [hx, hCx]
    have hi_ge := M.rk_mono _ _ hsub_i
    rw [hu] at hsm
    omega
  apply finMatroid_ext; intro A
  change M.rk (union A C) - M.rk C = M.rk (union A (erase C e)) - M.rk (erase C e)
  rw [hrk_u A, hrkC]

theorem contractSub_circuit_rank {n : Nat} (M : FinMatroid n) {C : Subset n} (hC : IsCircuit M C) :
    (contractSub M C).rank = M.rank - (card C - 1) := by
  have h1 := circuit_rk hC
  have hu : union fullSet C = fullSet := by
    apply subset_ext; intro x; simp [union, fullSet]
  change M.rk (union fullSet C) - M.rk C = M.rk fullSet - (card C - 1)
  rw [hu]
  omega

theorem circuit_card_ge_two_of_nonloop {n : Nat} (M : FinMatroid n) {C : Subset n} {e : Fin n}
    (hnl : ¬ IsLoop M e) (hC : IsCircuit M C) (hCe : C e = true) : 2 ≤ card C := by
  have hpos := circuit_nonempty hC
  by_cases h1 : card C = 1
  · exfalso
    have hCsing : C = sing e := by
      have hsub : sub (sing e) C := by
        intro x hx; have := of_decide_eq_true hx; subst this; exact hCe
      exact (eq_of_sub_of_card_eq hsub (by rw [card_sing, h1])).symm
    have hrk := circuit_rk hC
    rw [hCsing, card_sing] at hrk
    exact hnl (by unfold IsLoop; omega)
  · omega

theorem not_mem_circuit_of_coloop {n : Nat} (M : FinMatroid n) {e : Fin n} (hc : IsColoop M e)
    {C : Subset n} (hC : IsCircuit M C) : C e = false := by
  cases h : C e
  · rfl
  · exfalso
    have h1 := rk_ins_of_coloop M hc C
    rw [ins_eq_self h] at h1
    have h2 := circuit_rk hC
    have h3 := (isIndep_iff M (erase C e)).mp (hC.2 e h)
    have h4 := card_erase_of_true h
    omega

/-- `fCoeff` fundamental-circuit decomposition at any nonloop `e`. -/
theorem fCoeff_circuit_decomp {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hnl : ¬ IsLoop M e) (i : Nat) :
    (deleteElem M e).fCoeff i =
      (contractElem M e).fCoeff i +
      sumNat ((circuitsThrough M e).map (fun C =>
        if card C - 1 ≤ i then (contractSub M C).fCoeff (i - (card C - 1)) else 0)) := by
  have hr1 : M.rk (sing e) = 1 := (not_isLoop_iff_rk_one M e).mp hnl
  -- Split independent sets I of M \ e by whether M.isIndep (ins e I)
  have hpart :
      (allSubsets n).countP (fun I => (deleteElem M e).isIndep I && decide (card I = i)) =
      (allSubsets n).countP (fun I => (deleteElem M e).isIndep I && decide (card I = i) && M.isIndep (ins e I)) +
      (allSubsets n).countP (fun I => (deleteElem M e).isIndep I && decide (card I = i) && !M.isIndep (ins e I)) := by
    have aux : ∀ (l : List (Subset n)) (p q : Subset n → Bool),
        l.countP p = l.countP (fun x => p x && q x) + l.countP (fun x => p x && !q x) := by
      intro l p q
      induction l with
      | nil => rfl
      | cons a r ih =>
        simp only [List.countP_cons]
        cases p a <;> cases q a <;> simp [ih] <;> omega
    exact aux (allSubsets n) _ (fun I => M.isIndep (ins e I))
  unfold FinMatroid.fCoeff
  rw [hpart]
  -- Part 1: matches (contractElem M e).fCoeff i
  have h1 :
      (allSubsets n).countP (fun I => (deleteElem M e).isIndep I && decide (card I = i) && M.isIndep (ins e I)) =
      (allSubsets n).countP (fun I => (contractElem M e).isIndep I && decide (card I = i)) := by
    have hpred : ∀ I : Subset n,
        ((deleteElem M e).isIndep I && decide (card I = i) && M.isIndep (ins e I)) =
        ((contractElem M e).isIndep I && decide (card I = i)) := by
      intro I
      cases hIe : I e
      · have her : erase I e = I := by
          apply subset_ext; intro x; unfold erase
          by_cases hxe : x = e
          · subst hxe; simp [hIe]
          · simp [hxe]
        have hc_ins := card_ins_of_false hIe
        have hpos : 1 ≤ M.rk (ins e I) := by
          have := M.rk_mono (sing e) (ins e I) (fun x hx => by
            have := of_decide_eq_true hx; subst this; simp [ins])
          omega
        cases hci : decide (card I = i)
        · simp
        · cases hcon : (contractElem M e).isIndep I
          · simp only [Bool.false_and]
            cases hind : M.isIndep (ins e I)
            · simp
            · exfalso
              have hA := (isIndep_iff M (ins e I)).mp hind
              have hC' : (contractElem M e).isIndep I = true := by
                rw [isIndep_iff, contractElem_rk, hr1, hA]; omega
              rw [hcon] at hC'; exact Bool.noConfusion hC'
          · simp only [Bool.true_and]
            have hC' := (isIndep_iff _ I).mp hcon
            rw [contractElem_rk, hr1] at hC'
            have hA : M.isIndep (ins e I) = true := (isIndep_iff M _).mpr (by omega)
            have hI : M.isIndep I = true := indep_subset M hA (sub_ins e I)
            have hD : (deleteElem M e).isIndep I = true := by
              rw [isIndep_iff, deleteElem_rk, her]; exact (isIndep_iff M I).mp hI
            simp [hD, hA]
      · have hndel : (deleteElem M e).isIndep I = false := by
          unfold FinMatroid.isIndep; rw [deleteElem_rk]
          have := M.rk_le_card (erase I e); have := card_erase_of_true hIe
          simp [show M.rk (erase I e) ≠ card I by omega]
        have hncon : (contractElem M e).isIndep I = false := by
          unfold FinMatroid.isIndep; rw [contractElem_rk, hr1, ins_eq_self hIe]
          have := M.rk_le_card I
          have := card_erase_of_true hIe
          simp [show M.rk I - 1 ≠ card I by omega]
        simp [hndel, hncon]
    simp [hpred]
  rw [h1]
  congr 1
  -- Part 2: bijection between dependent-after-ins-e independent sets I of M\e and
  -- pairs (C, J) with C ∈ circuitsThrough M e, J indep in M/C of size i - (|C| - 1)
  let Lpairs : List (Subset n × Subset n) :=
    (circuitsThrough M e).flatMap (fun C =>
      ((allSubsets n).filter (fun J =>
        decide (card C - 1 ≤ i) && (contractSub M C).isIndep J && decide (card J = i - (card C - 1)))).map
        (fun J => (C, J)))
  have hlen_pairs :
      Lpairs.length =
        sumNat ((circuitsThrough M e).map (fun C =>
          if card C - 1 ≤ i then
            (allSubsets n).countP (fun J => (contractSub M C).isIndep J && decide (card J = i - (card C - 1)))
          else 0)) := by
    have aux : ∀ (l : List (Subset n)),
        (l.flatMap (fun C =>
          ((allSubsets n).filter (fun J =>
            decide (card C - 1 ≤ i) && (contractSub M C).isIndep J && decide (card J = i - (card C - 1)))).map
            (fun J => (C, J)))).length =
        sumNat (l.map (fun C =>
          if card C - 1 ≤ i then
            (allSubsets n).countP (fun J => (contractSub M C).isIndep J && decide (card J = i - (card C - 1)))
          else 0)) := by
      intro l
      induction l with
      | nil => rfl
      | cons C r ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.map_cons, sumNat_cons]
        rw [ih]
        congr 1
        by_cases hle : card C - 1 ≤ i
        · simp [hle, countP_eq_length_filter]
        · simp only [hle, ↓reduceIte, decide_false, Bool.false_and]
          have hnil : (allSubsets n).filter (fun _ => false) = [] := by
            clear ih; induction allSubsets n with | nil => rfl | cons _ _ ih' => simp [ih']
          rw [hnil]; rfl
    exact aux (circuitsThrough M e)
  rw [← hlen_pairs, countP_eq_length_filter]
  have hnd_pairs : Lpairs.Nodup := by
    apply nodup_flatMap_of (circuitsThrough_nodup M e)
    · intro C _
      exact nodup_map_of_inj_on (nodup_filter (allSubsets_nodup n) _)
        (fun _ _ _ _ h => (Prod.mk.inj h).2)
    · intro C1 _ C2 _ hne p hp1 hp2
      rw [List.mem_map] at hp1 hp2
      obtain ⟨J1, _, rfl⟩ := hp1
      obtain ⟨J2, _, heq⟩ := hp2
      exact hne (Prod.mk.inj heq).1.symm
  -- Bijection between L_left and Lpairs
  let Lleft := (allSubsets n).filter (fun I =>
    (deleteElem M e).isIndep I && decide (card I = i) && !M.isIndep (ins e I))
  have hLleft_mem : ∀ I, I ∈ Lleft →
      I e = false ∧ M.isIndep I = true ∧ card I = i ∧ M.isIndep (ins e I) = false := by
    intro I hI
    have hc := (List.mem_filter.mp hI).2
    have h12 := (Bool.and_eq_true _ _).mp hc
    have h11 := (Bool.and_eq_true _ _).mp h12.1
    have hdep : M.isIndep (ins e I) = false := eq_false_of_not_eq_true h12.2
    have hcard := of_decide_eq_true h11.2
    have hdel := (isIndep_iff _ I).mp h11.1
    rw [deleteElem_rk] at hdel
    have hIe : I e = false := by
      cases h : I e
      · rfl
      · exfalso; have := M.rk_le_card (erase I e); have := card_erase_of_true h; omega
    have her : erase I e = I := by
      apply subset_ext; intro x; unfold erase
      by_cases hxe : x = e
      · subst hxe; simp [hIe]
      · simp [hxe]
    rw [her] at hdel
    exact ⟨hIe, (isIndep_iff M I).mpr hdel, hcard, hdep⟩
  -- Map left -> right: find the unique circuit C in ins e I
  let toPair : Subset n → Subset n × Subset n := fun I =>
    match (circuitsThrough M e).find? (fun C => decide (sub (erase C e) I)) with
    | none => (emptySet, emptySet)
    | some C => (C, sdiff I (erase C e))
  let ofPair : Subset n × Subset n → Subset n := fun p =>
    union (erase p.1 e) p.2
  -- Helper: unique circuit characterization
  have huniqC : ∀ I, I ∈ Lleft →
      ∃ C, C ∈ circuitsThrough M e ∧ sub (erase C e) I ∧
        ∀ C', C' ∈ circuitsThrough M e → sub (erase C' e) I → C' = C := by
    intro I hI
    obtain ⟨_, hind, _, hdep⟩ := hLleft_mem I hI
    obtain ⟨C, hCsub, hC, hCe, huniq⟩ := fundamental_circuit M hind hdep
    refine ⟨C, (mem_circuitsThrough M e C).mpr ⟨hC, hCe⟩, ?_, ?_⟩
    · intro x hx
      have hxC := erase_sub C e x hx
      have hne : x ≠ e := by
        unfold erase at hx; intro hxe; subst hxe; simp at hx
      have h1 := hCsub x hxC; unfold ins at h1; simp [hne] at h1; exact h1
    · intro C' hC'm hC'sub
      obtain ⟨hC', hC'e⟩ := (mem_circuitsThrough M e C').mp hC'm
      apply huniq C' _ hC'
      intro x hx
      unfold ins
      by_cases hxe : x = e
      · simp [hxe]
      · simp [hxe]; exact hC'sub x (by unfold erase; simp [hx, hxe])
  have hfind_eq : ∀ I (C : Subset n), I ∈ Lleft → C ∈ circuitsThrough M e → sub (erase C e) I →
      (circuitsThrough M e).find? (fun C' => decide (sub (erase C' e) I)) = some C := by
    intro I C hI hCm hCsub
    obtain ⟨C0, hC0m, hC0sub, huniq⟩ := huniqC I hI
    have hCC0 : C = C0 := huniq C hCm hCsub
    subst hCC0
    cases hf : (circuitsThrough M e).find? (fun C' => decide (sub (erase C' e) I)) with
    | none =>
      exfalso
      have hno := List.find?_eq_none.mp hf C hCm
      exact hno (decide_eq_true hCsub)
    | some C' =>
      have hmem := List.mem_of_find?_eq_some hf
      have hfs := List.find?_some hf
      have hpred := of_decide_eq_true hfs
      rw [huniq C' hmem hpred]
  apply length_eq_of_nodup_bij (nodup_filter (allSubsets_nodup n) _) hnd_pairs toPair ofPair
  · intro I hI
    obtain ⟨hIe, hind, hcard, _⟩ := hLleft_mem I hI
    obtain ⟨C, hCm, hCsub, _⟩ := huniqC I hI
    obtain ⟨hC, hCe⟩ := (mem_circuitsThrough M e C).mp hCm
    have hto : toPair I = (C, sdiff I (erase C e)) := by
      unfold toPair; rw [hfind_eq I C hI hCm hCsub]
    rw [hto]
    rw [List.mem_flatMap]
    refine ⟨C, hCm, List.mem_map.mpr ⟨sdiff I (erase C e), List.mem_filter.mpr ⟨mem_allSubsets _, ?_⟩, rfl⟩⟩
    have hc_er := card_erase_of_true hCe
    have hc_sub := card_mono hCsub
    have hu : union (sdiff I (erase C e)) (erase C e) = I := by
      apply subset_ext; intro x; unfold union sdiff
      cases hIx : I x
      · cases hEx : erase C e x
        · rfl
        · exfalso; have := hCsub x hEx; rw [hIx] at this; exact Bool.noConfusion this
      · cases erase C e x <;> rfl
    have hi : inter (sdiff I (erase C e)) (erase C e) = emptySet := by
      apply subset_ext; intro x; unfold inter sdiff emptySet
      cases I x <;> cases erase C e x <;> rfl
    have hci := card_union_add_card_inter (sdiff I (erase C e)) (erase C e)
    rw [hu, hi, card_empty] at hci
    have hcon_ind : (contractSub M C).isIndep (sdiff I (erase C e)) = true := by
      rw [contractSub_circuit_eq M hC hCe]
      exact (contractSub_isIndep_iff M (hC.2 e hCe) _).mpr ⟨hi, by rw [hu]; exact hind⟩
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨decide_eq_true (by omega), hcon_ind⟩, decide_eq_true (by omega)⟩
  · intro p hp
    rw [List.mem_flatMap] at hp
    obtain ⟨C, hCm, hp2⟩ := hp
    rw [List.mem_map] at hp2
    obtain ⟨J, hJm, rfl⟩ := hp2
    obtain ⟨hC, hCe⟩ := (mem_circuitsThrough M e C).mp hCm
    have hJc := (List.mem_filter.mp hJm).2
    have hJ12 := (Bool.and_eq_true _ _).mp hJc
    have hJ11 := (Bool.and_eq_true _ _).mp hJ12.1
    have hcle : card C - 1 ≤ i := of_decide_eq_true hJ11.1
    have hJind : (contractSub M C).isIndep J = true := hJ11.2
    have hJcard : card J = i - (card C - 1) := of_decide_eq_true hJ12.2
    have hJe : J e = false := by
      cases h : J e
      · rfl
      · exfalso
        have h1 := (isIndep_iff _ J).mp hJind
        have hsub : sub (sing e) J := by
          intro x hx; have := of_decide_eq_true hx; subst this; exact h
        have h2 := (isIndep_iff _ (sing e)).mp (indep_subset _ hJind hsub)
        have h0 : (contractSub M C).rk (sing e) = 0 := by
          change M.rk (union (sing e) C) - M.rk C = 0
          have hu : union (sing e) C = C := by
            apply subset_ext; intro x; unfold union sing
            by_cases hxe : x = e
            · subst hxe; simp [hCe]
            · simp [hxe]
          rw [hu]; omega
        rw [card_sing, h0] at h2
        omega
    rw [contractSub_circuit_eq M hC hCe] at hJind
    obtain ⟨hdisj, huind⟩ := (contractSub_isIndep_iff M (hC.2 e hCe) J).mp hJind
    have hcomm : union (erase C e) J = union J (erase C e) := by
      apply subset_ext; intro x; simp [union, Bool.or_comm]
    have hI_ind : M.isIndep (union (erase C e) J) = true := by rw [hcomm]; exact huind
    have hI_e : union (erase C e) J e = false := by simp [union, erase, hJe]
    have hI_del : (deleteElem M e).isIndep (union (erase C e) J) = true := by
      rw [isIndep_iff, deleteElem_rk]
      have her : erase (union (erase C e) J) e = union (erase C e) J := by
        apply subset_ext; intro x; unfold erase
        by_cases hxe : x = e
        · subst hxe; simp [union, hJe]
        · simp [hxe]
      rw [her]; exact (isIndep_iff M _).mp hI_ind
    have hI_card : card (union (erase C e) J) = i := by
      have hci := card_union_add_card_inter J (erase C e)
      rw [hdisj, card_empty] at hci
      have hcer := card_erase_of_true hCe
      rw [hcomm]; omega
    have hI_dep : M.isIndep (ins e (union (erase C e) J)) = false := by
      cases h : M.isIndep (ins e (union (erase C e) J))
      · rfl
      · exfalso
        have hsub : sub C (ins e (union (erase C e) J)) := by
          intro x hx; unfold ins union erase
          by_cases hxe : x = e
          · simp [hxe]
          · simp [hxe, hx]
        have := indep_subset M h hsub
        rw [hC.1] at this; exact Bool.noConfusion this
    refine List.mem_filter.mpr ⟨mem_allSubsets _, ?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true]
    dsimp only [ofPair]; exact ⟨⟨hI_del, decide_eq_true hI_card⟩, by simp [hI_dep]⟩
  · intro I hI
    obtain ⟨C, hCm, hCsub, _⟩ := huniqC I hI
    have hto : toPair I = (C, sdiff I (erase C e)) := by
      unfold toPair; rw [hfind_eq I C hI hCm hCsub]
    rw [hto]
    apply subset_ext; intro x; dsimp only [ofPair]; unfold union sdiff
    cases hEx : erase C e x
    · simp
    · simp [hCsub x hEx]
  · intro p hp
    rw [List.mem_flatMap] at hp
    obtain ⟨C, hCm, hp2⟩ := hp
    rw [List.mem_map] at hp2
    obtain ⟨J, hJm, rfl⟩ := hp2
    obtain ⟨hC, hCe⟩ := (mem_circuitsThrough M e C).mp hCm
    have hJc := (List.mem_filter.mp hJm).2
    have hJind : (contractSub M C).isIndep J = true :=
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hJc).1).2
    rw [contractSub_circuit_eq M hC hCe] at hJind
    obtain ⟨hdisj, _⟩ := (contractSub_isIndep_iff M (hC.2 e hCe) J).mp hJind
    -- Need `ofPair (C, J) ∈ Lleft` to use hfind_eq
    have hIin : ofPair (C, J) ∈ Lleft := by
      -- reuse proof above cleanly
      have hJe : J e = false := by
        cases h : J e
        · rfl
        · exfalso
          have hJind' : (contractSub M C).isIndep J = true :=
            ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hJc).1).2
          have hsub : sub (sing e) J := by
            intro x hx; have := of_decide_eq_true hx; subst this; exact h
          have h2 := (isIndep_iff _ (sing e)).mp (indep_subset _ hJind' hsub)
          have h0 : (contractSub M C).rk (sing e) = 0 := by
            change M.rk (union (sing e) C) - M.rk C = 0
            have hu : union (sing e) C = C := by
              apply subset_ext; intro x; unfold union sing
              by_cases hxe : x = e
              · subst hxe; simp [hCe]
              · simp [hxe]
            rw [hu]; omega
          rw [card_sing, h0] at h2; omega
      have hJ12 := (Bool.and_eq_true _ _).mp hJc
      have hJ11 := (Bool.and_eq_true _ _).mp hJ12.1
      have hcle : card C - 1 ≤ i := of_decide_eq_true hJ11.1
      have hJcard : card J = i - (card C - 1) := of_decide_eq_true hJ12.2
      obtain ⟨_, huind⟩ := (contractSub_isIndep_iff M (hC.2 e hCe) J).mp hJind
      have hcomm : union (erase C e) J = union J (erase C e) := by
        apply subset_ext; intro x; simp [union, Bool.or_comm]
      have hI_ind : M.isIndep (union (erase C e) J) = true := by rw [hcomm]; exact huind
      have hI_e : union (erase C e) J e = false := by simp [union, erase, hJe]
      have hI_del : (deleteElem M e).isIndep (union (erase C e) J) = true := by
        rw [isIndep_iff, deleteElem_rk]
        have her : erase (union (erase C e) J) e = union (erase C e) J := by
          apply subset_ext; intro x; unfold erase
          by_cases hxe : x = e
          · subst hxe; simp [union, hJe]
          · simp [hxe]
        rw [her]; exact (isIndep_iff M _).mp hI_ind
      have hI_card : card (union (erase C e) J) = i := by
        have hci := card_union_add_card_inter J (erase C e)
        rw [hdisj, card_empty] at hci
        have hcer := card_erase_of_true hCe
        rw [hcomm]; omega
      have hI_dep : M.isIndep (ins e (union (erase C e) J)) = false := by
        cases h : M.isIndep (ins e (union (erase C e) J))
        · rfl
        · exfalso
          have hsub : sub C (ins e (union (erase C e) J)) := by
            intro x hx; unfold ins union erase
            by_cases hxe : x = e
            · simp [hxe]
            · simp [hxe, hx]
          have := indep_subset M h hsub
          rw [hC.1] at this; exact Bool.noConfusion this
      refine List.mem_filter.mpr ⟨mem_allSubsets _, ?_⟩
      rw [Bool.and_eq_true, Bool.and_eq_true]
      dsimp only [ofPair]; exact ⟨⟨hI_del, decide_eq_true hI_card⟩, by simp [hI_dep]⟩
    have hsubC : sub (erase C e) (ofPair (C, J)) := sub_union_left (erase C e) J
    unfold toPair
    rw [hfind_eq (ofPair (C, J)) C hIin hCm hsubC]
    dsimp only
    congr 1
    apply subset_ext; intro x; dsimp only [ofPair]; unfold sdiff union
    cases hEx : erase C e x
    · simp
    · simp only [Bool.true_or, Bool.not_true, Bool.and_false]
      cases hJx : J x
      · rfl
      · exfalso
        have h := congrFun hdisj x
        simp [inter, emptySet, hJx, hEx] at h

/-- **Lemma 5.1 (Eq. 2)**: Fundamental-circuit recursion for `hCoeff`. -/
theorem circuit_decomp_h {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hnl : ¬ IsLoop M e) (j : Nat) :
    M.hCoeff j - (contractElem M e).hCoeff j =
      sumInt ((circuitsThrough M e).map (fun C =>
        if card C - 1 ≤ j then (contractSub M C).hCoeff (j - (card C - 1)) else 0)) := by
  by_cases hcol : IsColoop M e
  · rw [hCoeff_contractElem_of_coloop M hcol j, Int.sub_self]
    symm
    apply sumInt_map_zero
    intro C hC
    obtain ⟨hCc, hCe⟩ := (mem_circuitsThrough M e C).mp hC
    have hfalse := not_mem_circuit_of_coloop M hcol hCc
    rw [hfalse] at hCe; exact Bool.noConfusion hCe
  · have hr_del : (deleteElem M e).rank = M.rank := deleteElem_rank_of_not_coloop M hcol
    have hr_con : (contractElem M e).rank + 1 = M.rank := contractElem_rank_of_not_loop M hnl
    have hdc := hCoeff_del_contract M hnl hcol j
    rw [hCoeff_eq_hTransform (deleteElem M e) j, hr_del] at hdc
    have hf : (fun i => ((deleteElem M e).fCoeff i : Int)) =
        (fun i => ((contractElem M e).fCoeff i : Int) +
          sumInt ((circuitsThrough M e).map (fun C =>
            if card C - 1 ≤ i then ((contractSub M C).fCoeff (i - (card C - 1)) : Int) else 0))) := by
      funext i
      rw [fCoeff_circuit_decomp M hnl i, Int.natCast_add, ← sumInt_map_natCast]
      congr 1
      apply sumInt_map_congr
      intro C _
      by_cases h : card C - 1 ≤ i <;> simp [h]
    rw [hf, hTransform_add] at hdc
    have hcon_part :
        hTransform M.rank (fun i => ((contractElem M e).fCoeff i : Int)) j =
        (contractElem M e).hCoeff j - (if j = 0 then 0 else (contractElem M e).hCoeff (j - 1)) := by
      rw [← hr_con]
      have h1 := hTransform_rank_succ (contractElem M e).rank
        (fun i => ((contractElem M e).fCoeff i : Int))
        (fun i hi => by rw [fCoeff_eq_zero_of_rank_lt _ hi]; rfl) j
      rw [h1, ← hCoeff_eq_hTransform (contractElem M e) j]
      cases j with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [← hCoeff_eq_hTransform (contractElem M e) k]
    have hcirc_part :
        hTransform M.rank
          (fun i => sumInt ((circuitsThrough M e).map (fun C =>
            if card C - 1 ≤ i then ((contractSub M C).fCoeff (i - (card C - 1)) : Int) else 0))) j =
        sumInt ((circuitsThrough M e).map (fun C =>
          if card C - 1 ≤ j then (contractSub M C).hCoeff (j - (card C - 1)) else 0)) := by
      rw [hTransform_sum]
      apply sumInt_map_congr
      intro C hCm
      obtain ⟨hCc, _⟩ := (mem_circuitsThrough M e C).mp hCm
      have hle_r : card C - 1 ≤ M.rank := by
        have h1 := circuit_rk hCc; have h2 := rk_le_rank M C; omega
      have hsh := hTransform_shift M.rank (card C - 1) hle_r (fun k => ((contractSub M C).fCoeff k : Int)) j
      rw [hsh]
      by_cases hle : card C - 1 ≤ j
      · simp only [hle, ↓reduceIte]
        rw [← contractSub_circuit_rank M hCc, ← hCoeff_eq_hTransform (contractSub M C)]
      · simp [hle]
    rw [hcon_part, hcirc_part] at hdc
    cases j with
    | zero => simp only [Nat.not_le.mpr (Nat.zero_lt_one), ↓reduceIte, Int.sub_zero, Int.add_zero] at hdc; omega
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, show 1 ≤ k + 1 by omega, Nat.add_sub_cancel] at hdc
      omega

/-- **Lemma 5.1 (Eq. 3)**: Fundamental-circuit recursion for `gCoeff`. -/
theorem circuit_decomp_g {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hnl : ¬ IsLoop M e) (j : Nat) :
    M.gCoeff j - (contractElem M e).gCoeff j =
      sumInt ((circuitsThrough M e).map (fun C =>
        if card C - 1 ≤ j then (contractSub M C).gCoeff (j - (card C - 1)) else 0)) := by
  cases j with
  | zero =>
    rw [gCoeff_zero M, gCoeff_zero (contractElem M e), Int.sub_self]
    symm
    apply sumInt_map_zero
    intro C hCm
    obtain ⟨hCc, hCe⟩ := (mem_circuitsThrough M e C).mp hCm
    have hge2 := circuit_card_ge_two_of_nonloop M hnl hCc hCe
    have hnot : ¬ card C - 1 ≤ 0 := by omega
    simp [hnot]
  | succ k =>
    change (M.hCoeff (k + 1) - M.hCoeff k) - ((contractElem M e).hCoeff (k + 1) - (contractElem M e).hCoeff k) = _
    have h1 := circuit_decomp_h M hnl (k + 1)
    have h2 := circuit_decomp_h M hnl k
    have hdiff :
        (M.hCoeff (k + 1) - M.hCoeff k) - ((contractElem M e).hCoeff (k + 1) - (contractElem M e).hCoeff k) =
        (M.hCoeff (k + 1) - (contractElem M e).hCoeff (k + 1)) - (M.hCoeff k - (contractElem M e).hCoeff k) := by
      omega
    rw [hdiff, h1, h2, ← sumInt_map_sub]
    apply sumInt_map_congr
    intro C hCm
    by_cases hle1 : card C - 1 ≤ k + 1
    · by_cases hle2 : card C - 1 ≤ k
      · simp only [hle1, hle2, ↓reduceIte]
        have hstep : k + 1 - (card C - 1) = (k - (card C - 1)) + 1 := by omega
        rw [hstep]
        rfl
      · have heq : card C - 1 = k + 1 := by omega
        rw [heq]
        simp only [Nat.le_refl, ↓reduceIte, show ¬ k + 1 ≤ k by omega, Nat.sub_self, Int.sub_zero]
        rfl
    · have hle2 : ¬ card C - 1 ≤ k := by omega
      simp [hle1, hle2]

/-! ## Section 3: Greedy Björner Basis-Activity Partition -/

/-- Replacement set `R_b(B) = C*(b, B) \ {b}` of `b ∈ B`. -/
def replSet {n : Nat} (M : FinMatroid n) (B : Subset n) (b : Fin n) : Subset n :=
  fun x => !B x && decide (M.rk (ins x (erase B b)) = M.rank)

/-- Internal activity predicate for `b` in basis `B` under priority map `u : Fin n → Fin N`. -/
def isIA {n N : Nat} (M : FinMatroid n) (u : Fin n → Fin N) (B : Subset n) (b : Fin n) : Bool :=
  B b && (List.finRange n).all (fun x => !replSet M B b x || decide ((u b).val < (u x).val))

def iaSet {n N : Nat} (M : FinMatroid n) (u : Fin n → Fin N) (B : Subset n) : Subset n :=
  fun b => isIA M u B b

def iaCount {n N : Nat} (M : FinMatroid n) (u : Fin n → Fin N) (B : Subset n) : Nat :=
  card (iaSet M u B)

def isBasisB {n : Nat} (M : FinMatroid n) (B : Subset n) : Bool :=
  M.isIndep B && decide (card B = M.rank)

theorem isBasisB_iff {n : Nat} (M : FinMatroid n) (B : Subset n) :
    isBasisB M B = true ↔ IsBasis M B := by
  unfold isBasisB IsBasis
  rw [Bool.and_eq_true]
  exact ⟨fun h => ⟨h.1, of_decide_eq_true h.2⟩, fun h => ⟨h.1, decide_eq_true h.2⟩⟩

def allBases {n : Nat} (M : FinMatroid n) : List (Subset n) :=
  (allSubsets n).filter (isBasisB M)

theorem mem_allBases {n : Nat} (M : FinMatroid n) (B : Subset n) :
    B ∈ allBases M ↔ IsBasis M B := by
  unfold allBases
  rw [List.mem_filter, isBasisB_iff]
  exact ⟨fun h => h.2, fun h => ⟨mem_allSubsets B, h⟩⟩

/-- Constructive greedy basis extension of `I` scanning priority values `0, 1, ..., k - 1`. -/
def greedyUpTo {n N : Nat} (M : FinMatroid n) (u : Fin n → Fin N) (I : Subset n) : Nat → Subset n
  | 0 => I
  | k + 1 =>
    let S := greedyUpTo M u I k
    match (List.finRange n).find? (fun x => decide ((u x).val = k)) with
    | none => S
    | some x => if M.isIndep (ins x S) then ins x S else S

theorem greedyUpTo_step_sub {n N : Nat} (M : FinMatroid n) (u : Fin n → Fin N) (I : Subset n) (k : Nat) :
    sub (greedyUpTo M u I k) (greedyUpTo M u I (k + 1)) := by
  have hdef : greedyUpTo M u I (k + 1) =
      match (List.finRange n).find? (fun x => decide ((u x).val = k)) with
      | none => greedyUpTo M u I k
      | some x => if M.isIndep (ins x (greedyUpTo M u I k)) then ins x (greedyUpTo M u I k) else greedyUpTo M u I k := rfl
  rw [hdef]
  cases (List.finRange n).find? (fun x => decide ((u x).val = k)) with
  | none => exact sub_refl _
  | some x =>
    dsimp only
    cases M.isIndep (ins x (greedyUpTo M u I k))
    · exact sub_refl _
    · exact sub_ins x _

theorem greedyUpTo_mono {n N : Nat} (M : FinMatroid n) (u : Fin n → Fin N) (I : Subset n)
    {k1 k2 : Nat} (h : k1 ≤ k2) : sub (greedyUpTo M u I k1) (greedyUpTo M u I k2) := by
  induction h with
  | refl => exact sub_refl _
  | @step m _ ih => exact sub_trans ih (greedyUpTo_step_sub M u I m)

theorem greedyUpTo_indep {n N : Nat} (M : FinMatroid n) (u : Fin n → Fin N) {I : Subset n}
    (hI : M.isIndep I = true) (k : Nat) : M.isIndep (greedyUpTo M u I k) = true := by
  induction k with
  | zero => exact hI
  | succ k ih =>
    unfold greedyUpTo
    cases (List.finRange n).find? (fun x => decide ((u x).val = k)) with
    | none => exact ih
    | some x =>
      dsimp only
      cases hind : M.isIndep (ins x (greedyUpTo M u I k))
      · exact ih
      · exact hind

theorem greedyUpTo_mem_lt {n N : Nat} (M : FinMatroid n) (u : Fin n → Fin N) (I : Subset n)
    (k : Nat) (x : Fin n) (hx : greedyUpTo M u I k x = true) :
    I x = true ∨ (u x).val < k := by
  induction k with
  | zero => exact Or.inl hx
  | succ k ih =>
    unfold greedyUpTo at hx
    cases hf : (List.finRange n).find? (fun y => decide ((u y).val = k)) with
    | none =>
      rw [hf] at hx
      rcases ih hx with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Nat.lt_succ_of_lt h2)
    | some y =>
      rw [hf] at hx
      dsimp only at hx
      cases hind : M.isIndep (ins y (greedyUpTo M u I k))
      · rw [hind] at hx
        simp only [Bool.false_eq_true, ↓reduceIte] at hx
        rcases ih hx with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Nat.lt_succ_of_lt h2)
      · rw [hind] at hx
        simp only [↓reduceIte] at hx
        unfold ins at hx
        rcases (Bool.or_eq_true _ _).mp hx with hxy | hS
        · have heq : x = y := of_decide_eq_true hxy
          subst heq
          have hfs := List.find?_some hf
          have huy : (u x).val = k := of_decide_eq_true hfs
          exact Or.inr (by omega)
        · rcases ih hS with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Nat.lt_succ_of_lt h2)

theorem find_unique_of_inj {n N : Nat} {u : Fin n → Fin N}
    (hinj : ∀ x y : Fin n, u x = u y → x = y) (x : Fin n) :
    (List.finRange n).find? (fun y => decide ((u y).val = (u x).val)) = some x := by
  cases hf : (List.finRange n).find? (fun y => decide ((u y).val = (u x).val)) with
  | none =>
    exfalso
    have hno := List.find?_eq_none.mp hf x (List.mem_finRange x)
    simp at hno
  | some y =>
    have hfs := List.find?_some hf
    have hval : (u y).val = (u x).val := of_decide_eq_true hfs
    have hueq : u y = u x := Fin.ext hval
    rw [hinj y x hueq]

theorem greedyUpTo_isBasis {n N : Nat} (M : FinMatroid n) {u : Fin n → Fin N}
    (hinj : ∀ x y : Fin n, u x = u y → x = y) {I : Subset n} (hI : M.isIndep I = true) :
    IsBasis M (greedyUpTo M u I N) := by
  have hind := greedyUpTo_indep M u hI N
  refine ⟨hind, ?_⟩
  have hle : card (greedyUpTo M u I N) ≤ M.rank := by
    rw [← (isIndep_iff M _).mp hind]; exact rk_le_rank M _
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exfalso
    have hlt' : M.rk (greedyUpTo M u I N) < M.rk fullSet := by
      rw [(isIndep_iff M _).mp hind]; exact hlt
    obtain ⟨x, _, hinc⟩ := rk_augment M hlt'
    have hins_ind : M.isIndep (ins x (greedyUpTo M u I N)) = true := by
      rw [isIndep_iff, card_ins_of_false hinc.1, hinc.2, (isIndep_iff M _).mp hind]
    have hsub_step : sub (ins x (greedyUpTo M u I (u x).val)) (ins x (greedyUpTo M u I N)) :=
      fun y hy => by
        unfold ins at hy ⊢
        rcases (Bool.or_eq_true _ _).mp hy with h1 | h2
        · simp [h1]
        · simp [greedyUpTo_mono M u I (Nat.le_of_lt (u x).isLt) y h2]
    have hstep_ind : M.isIndep (ins x (greedyUpTo M u I (u x).val)) = true :=
      indep_subset M hins_ind hsub_step
    have hadded : greedyUpTo M u I ((u x).val + 1) x = true := by
      unfold greedyUpTo
      rw [find_unique_of_inj hinj x]
      simp [hstep_ind, ins]
    have hmem : greedyUpTo M u I N x = true :=
      greedyUpTo_mono M u I (u x).isLt x hadded
    rw [ins_eq_self hmem] at hinc
    omega
  · exact heq

/-- Fundamental-circuit replacement lemma: if `x ∉ B` and `C ⊆ ins x B` is a circuit with `C b = true` (`b ≠ x`),
    then `x ∈ replSet M B b`. -/
theorem mem_replSet_of_circuit {n : Nat} (M : FinMatroid n) {B C : Subset n} {x b : Fin n}
    (hB : IsBasis M B) (hxB : B x = false) (hC : IsCircuit M C) (hCsub : sub C (ins x B))
    (hCb : C b = true) (hbx : b ≠ x) :
    replSet M B b x = true := by
  unfold replSet
  rw [hxB]; simp only [Bool.not_false, Bool.true_and]
  apply decide_eq_true
  have hle := rk_le_rank M (ins x (erase B b))
  -- Show b ∈ cl M (ins x (erase B b)) via C \ {b} ⊆ ins x (erase B b)
  have hCb_sub : sub (erase C b) (ins x (erase B b)) := by
    intro y hy
    unfold erase at hy
    have h1 := (Bool.and_eq_true _ _).mp hy
    have hne : y ≠ b := by intro heq; subst heq; simp at h1
    have hy_in := hCsub y h1.1
    unfold ins at hy_in ⊢
    rcases (Bool.or_eq_true _ _).mp hy_in with hyx | hyB
    · simp [hyx]
    · unfold erase; simp [hyB, hne]
  have hrkC := circuit_rk hC
  have hrkCb := (isIndep_iff M (erase C b)).mp (hC.2 b hCb)
  have hcardCb := card_erase_of_true hCb
  have hb_clC : cl M (erase C b) b = true := by
    unfold cl; apply decide_eq_true
    rw [ins_erase_eq hCb]; omega
  have hb_cl : cl M (ins x (erase B b)) b = true :=
    cl_mono M hCb_sub b hb_clC
  have hBsub : sub B (cl M (ins x (erase B b))) := by
    intro y hy
    by_cases hyb : y = b
    · subst hyb; exact hb_cl
    · exact sub_cl M _ y (by unfold ins erase; simp [hy, hyb])
  have hge : M.rank ≤ M.rk (ins x (erase B b)) := by
    have h1 := M.rk_mono _ _ hBsub
    rw [rk_cl] at h1
    have h2 : M.rk B = M.rank := by rw [(isIndep_iff M B).mp hB.1, hB.2]
    omega
  omega

/-- Exact Björner interval characterization of `greedyUpTo M u I N = B`. -/
theorem greedyUpTo_eq_iff {n N : Nat} (M : FinMatroid n) {u : Fin n → Fin N}
    (hinj : ∀ x y : Fin n, u x = u y → x = y) {B I : Subset n}
    (hB : IsBasis M B) (_hI : M.isIndep I = true) :
    greedyUpTo M u I N = B ↔ sub I B ∧ sub (sdiff B (iaSet M u B)) I := by
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [← heq]
      exact greedyUpTo_mono M u I (Nat.zero_le N) x hx
    · intro b hb
      unfold sdiff at hb
      have h1 := (Bool.and_eq_true _ _).mp hb
      have hBb : B b = true := h1.1
      have hnia : iaSet M u B b = false := eq_false_of_not_eq_true h1.2
      cases hIb : I b
      · exfalso
        unfold iaSet isIA at hnia
        rw [hBb, Bool.true_and] at hnia
        have hex : ∃ x : Fin n, replSet M B b x = true ∧ ¬ ((u b).val < (u x).val) := by
          have hnot_all : ¬ ((List.finRange n).all (fun x => !replSet M B b x || decide ((u b).val < (u x).val)) = true) := by
            rw [hnia]; exact Bool.noConfusion
          have aux : ∀ l : List (Fin n),
              ¬ (l.all (fun x => !replSet M B b x || decide ((u b).val < (u x).val)) = true) →
              ∃ x, x ∈ l ∧ replSet M B b x = true ∧ ¬ ((u b).val < (u x).val) := by
            intro l
            induction l with
            | nil => intro h; exact absurd rfl h
            | cons a r ih =>
              intro h
              simp only [List.all_cons, Bool.and_eq_true] at h
              cases hra : replSet M B b a
              · have hr' : ¬ (r.all (fun x => !replSet M B b x || decide ((u b).val < (u x).val)) = true) := by
                  intro hok; exact h ⟨by simp [hra], hok⟩
                obtain ⟨x, hx, h1', h2'⟩ := ih hr'
                exact ⟨x, List.mem_cons_of_mem a hx, h1', h2'⟩
              · by_cases hlt : (u b).val < (u a).val
                · have hr' : ¬ (r.all (fun x => !replSet M B b x || decide ((u b).val < (u x).val)) = true) := by
                    intro hok; exact h ⟨by simp [hlt], hok⟩
                  obtain ⟨x, hx, h1', h2'⟩ := ih hr'
                  exact ⟨x, List.mem_cons_of_mem a hx, h1', h2'⟩
                · exact ⟨a, List.mem_cons_self, hra, hlt⟩
          obtain ⟨x, _, hrx, hnotlt⟩ := aux (List.finRange n) hnot_all
          exact ⟨x, hrx, hnotlt⟩
        obtain ⟨x, hrx, hnotlt⟩ := hex
        unfold replSet at hrx
        have hr1 := (Bool.and_eq_true _ _).mp hrx
        have hxB : B x = false := eq_false_of_not_eq_true hr1.1
        have hrk_repl : M.rk (ins x (erase B b)) = M.rank := of_decide_eq_true hr1.2
        have hxb : x ≠ b := by intro h; subst h; rw [hxB] at hBb; exact Bool.noConfusion hBb
        have hult : (u x).val < (u b).val := by
          have hne : (u x).val ≠ (u b).val := fun h => hxb (hinj x b (Fin.ext h))
          omega
        -- Let S = greedyUpTo M u I (u x).val; show S ⊆ erase B b
        have hSsub : sub (greedyUpTo M u I (u x).val) (erase B b) := by
          intro y hy
          have hyB : B y = true := by
            rw [← heq]
            exact greedyUpTo_mono M u I (Nat.le_of_lt (u x).isLt) y hy
          have hyb : y ≠ b := by
            intro h; subst h
            rcases greedyUpTo_mem_lt M u I (u x).val y hy with hIy | hlt'
            · rw [hIb] at hIy; exact Bool.noConfusion hIy
            · omega
          unfold erase; simp [hyB, hyb]
        -- ins x (erase B b) is independent
        have hrepl_ind : M.isIndep (ins x (erase B b)) = true := by
          rw [isIndep_iff, hrk_repl]
          have hx_er : erase B b x = false := by unfold erase; simp [hxB]
          rw [card_ins_of_false hx_er]
          have hc := card_erase_of_true hBb
          have hBr := hB.2
          omega
        have hstep_ind : M.isIndep (ins x (greedyUpTo M u I (u x).val)) = true :=
          indep_subset M hrepl_ind (fun y hy => by
            unfold ins at hy ⊢
            rcases (Bool.or_eq_true _ _).mp hy with h1' | h2'
            · simp [h1']
            · simp [hSsub y h2'])
        have hadded : greedyUpTo M u I ((u x).val + 1) x = true := by
          unfold greedyUpTo; rw [find_unique_of_inj hinj x]; simp [hstep_ind, ins]
        have hx_in : B x = true := by
          rw [← heq]; exact greedyUpTo_mono M u I (u x).isLt x hadded
        rw [hxB] at hx_in; exact Bool.noConfusion hx_in
      · rfl
  · rintro ⟨hIB, hIAI⟩
    have hinv : ∀ k, sub (greedyUpTo M u I k) B ∧
        ∀ b : Fin n, B b = true → (u b).val < k → greedyUpTo M u I k b = true := by
      intro k
      induction k with
      | zero => exact ⟨hIB, fun _ _ h => by omega⟩
      | succ k ih =>
        obtain ⟨hSsub, hSlt⟩ := ih
        unfold greedyUpTo
        cases hf : (List.finRange n).find? (fun y => decide ((u y).val = k)) with
        | none =>
          refine ⟨hSsub, fun b hBb hlt => ?_⟩
          have hne : (u b).val ≠ k := by
            intro heq
            have hno := List.find?_eq_none.mp hf b (List.mem_finRange b)
            simp [heq] at hno
          exact hSlt b hBb (by omega)
        | some x =>
          dsimp only
          have hfs := List.find?_some hf
          have hux : (u x).val = k := of_decide_eq_true hfs
          cases hBx : B x
          · -- x ∉ B: show ins x S is dependent!
            have hdepB : M.isIndep (ins x B) = false := by
              unfold FinMatroid.isIndep
              have hle := rk_le_rank M (ins x B)
              rw [card_ins_of_false hBx, hB.2]
              simp [show M.rk (ins x B) ≠ M.rank + 1 by omega]
            obtain ⟨C, hCsub, hC, hCx, _⟩ := fundamental_circuit M hB.1 hdepB
            have hCer_S : sub (erase C x) (greedyUpTo M u I k) := by
              intro b hb
              have hne : b ≠ x := by
                unfold erase at hb; intro h; subst h; simp at hb
              have hCb : C b = true := erase_sub C x b hb
              have hBb : B b = true := by
                have := hCsub b hCb; unfold ins at this; simp [hne] at this; exact this
              cases hIb : I b
              · -- b ∈ B \ I, so b must be IA in B
                have hbia : iaSet M u B b = true := by
                  cases hia : iaSet M u B b
                  · exfalso
                    have hsd : sdiff B (iaSet M u B) b = true := by unfold sdiff; simp [hBb, hia]
                    have := hIAI b hsd; rw [hIb] at this; exact Bool.noConfusion this
                  · rfl
                have hrx : replSet M B b x = true :=
                  mem_replSet_of_circuit M hB hBx hC hCsub hCb hne
                unfold iaSet isIA at hbia
                have hall := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hbia).2 x (List.mem_finRange x)
                rcases (Bool.or_eq_true _ _).mp hall with hnotr | hlt
                · rw [hrx] at hnotr; exact Bool.noConfusion hnotr
                · exact hSlt b hBb (by have := of_decide_eq_true hlt; omega)
              · exact greedyUpTo_mono M u I (Nat.zero_le k) b hIb
            have hdepS : M.isIndep (ins x (greedyUpTo M u I k)) = false := by
              cases h : M.isIndep (ins x (greedyUpTo M u I k))
              · rfl
              · exfalso
                have hC_in : sub C (ins x (greedyUpTo M u I k)) := by
                  intro y hy; unfold ins
                  by_cases hyx : y = x
                  · simp [hyx]
                  · simp [hyx, hCer_S y (by unfold erase; simp [hy, hyx])]
                have := indep_subset M h hC_in
                rw [hC.1] at this; exact Bool.noConfusion this
            rw [hdepS]; simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨hSsub, fun b hBb hlt => ?_⟩
            have hne : (u b).val ≠ k := by
              intro heq
              have hbx : b = x := hinj b x (Fin.ext (by omega))
              subst hbx; rw [hBx] at hBb; exact Bool.noConfusion hBb
            exact hSlt b hBb (by omega)
          · -- x ∈ B: ins x S ⊆ B so ins x S is independent!
            have hins_sub : sub (ins x (greedyUpTo M u I k)) B := by
              intro y hy; unfold ins at hy
              rcases (Bool.or_eq_true _ _).mp hy with hyx | hyS
              · have := of_decide_eq_true hyx; subst this; exact hBx
              · exact hSsub y hyS
            have hindS : M.isIndep (ins x (greedyUpTo M u I k)) = true :=
              indep_subset M hB.1 hins_sub
            rw [hindS]; simp only [↓reduceIte]
            refine ⟨hins_sub, fun b hBb hlt => ?_⟩
            by_cases hbx : b = x
            · subst hbx; simp [ins]
            · have hne : (u b).val ≠ k := fun heq => hbx (hinj b x (Fin.ext (by omega)))
              exact sub_ins x _ b (hSlt b hBb (by omega))
    obtain ⟨h1, h2⟩ := hinv N
    apply subset_ext; intro b
    cases hBb : B b
    · cases hGb : greedyUpTo M u I N b
      · rfl
      · exfalso; have := h1 b hGb; rw [hBb] at this; exact Bool.noConfusion this
    · exact h2 b hBb (u b).isLt

/-! ### Binomial identities & Björner's `hCoeff = iaCount` theorem -/

theorem binom_mul_binom : ∀ (a d j : Nat), j ≤ d → d ≤ a →
    binom (a - j) (d - j) * binom a j = binom a d * binom d j
  | a, d, 0, _, _ => by simp [binom_zero_right]
  | a, 0, j + 1, hjd, _ => by omega
  | 0, d + 1, _, _, hda => by omega
  | a + 1, d + 1, j + 1, hjd, hda => by
    have h1 : binom (a - j) (d - j) * binom a j = binom a d * binom d j :=
      binom_mul_binom a d j (by omega) (by omega)
    have h2 : j + 1 ≤ d → binom (a - (j + 1)) (d - (j + 1)) * binom a (j + 1) = binom a d * binom d (j + 1) :=
      fun h => binom_mul_binom a d (j + 1) h (by omega)
    -- Use Pascal on a + 1! Actually easier: prove directly via (a + 1) * binom a k = (k + 1) * binom (a + 1) (k + 1)!
    have hmul : ∀ (n k : Nat), (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
      intro n
      induction n with
      | zero =>
        intro k
        cases k with
        | zero => rfl
        | succ k' => simp [binom_zero_left, binom_succ_succ]
      | succ n ihn =>
        intro k
        cases k with
        | zero => simp [binom_one_right, binom_zero_right]
        | succ k' =>
          have e1 := ihn k'
          have e2 := ihn (k' + 1)
          rw [binom_succ_succ (n + 1) (k' + 1), Nat.mul_add, e2]
          have hb : binom (n + 1) (k' + 1) = binom n k' + binom n (k' + 1) := rfl
          rw [hb]
          grind
    have hstep1 := hmul a j
    have hstep2 := hmul a d
    have hstep3 := hmul d j
    -- Multiply goal by (j + 1) * (d + 1) and cancel!
    have hne : 0 < (j + 1) * (d + 1) := Nat.mul_pos (Nat.succ_pos j) (Nat.succ_pos d)
    have hbig :
        ((j + 1) * (d + 1)) * (binom (a + 1 - (j + 1)) (d + 1 - (j + 1)) * binom (a + 1) (j + 1)) =
        ((j + 1) * (d + 1)) * (binom (a + 1) (d + 1) * binom (d + 1) (j + 1)) := by
      have hsub1 : a + 1 - (j + 1) = a - j := by omega
      have hsub2 : d + 1 - (j + 1) = d - j := by omega
      rw [hsub1, hsub2]
      calc
        ((j + 1) * (d + 1)) * (binom (a - j) (d - j) * binom (a + 1) (j + 1))
          = (d + 1) * (binom (a - j) (d - j) * ((j + 1) * binom (a + 1) (j + 1))) := by grind
        _ = (d + 1) * (binom (a - j) (d - j) * ((a + 1) * binom a j)) := by rw [hstep1]
        _ = (a + 1) * ((d + 1) * (binom (a - j) (d - j) * binom a j)) := by grind
        _ = (a + 1) * ((d + 1) * (binom a d * binom d j)) := by rw [h1]
        _ = ((a + 1) * binom a d) * ((d + 1) * binom d j) := by grind
        _ = ((d + 1) * binom (a + 1) (d + 1)) * ((j + 1) * binom (d + 1) (j + 1)) := by rw [← hstep2, ← hstep3]
        _ = ((j + 1) * (d + 1)) * (binom (a + 1) (d + 1) * binom (d + 1) (j + 1)) := by grind
    exact Nat.eq_of_mul_eq_mul_left hne hbig

theorem sumInt_alt_binom (d : Nat) :
    sumInt ((List.range (d + 1)).map (fun j => negOnePow (d - j) * (binom d j : Int))) =
      if d = 0 then 1 else 0 := by
  induction d with
  | zero => simp [sumInt_cons, sumInt_nil, binom_zero_right, negOnePow_zero]
  | succ d ih =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    -- Split off j = 0 and j = d + 1, or simply rewrite binom (d + 1) j using Pascal!
    cases d with
    | zero =>
      simp [List.range_succ, sumInt_cons, sumInt_nil, binom_zero_right,
            binom_self, negOnePow]
    | succ d' =>
      -- Rewrite sum over j = 0..d'+2 as two sums over j = 0..d'+1 via Pascal!
      rw [List.range_succ, List.map_append, List.map_singleton, sumInt_append, sumInt_cons, sumInt_nil]
      have hsplit0 : List.range (d' + 2) = 0 :: (List.range (d' + 1)).map (· + 1) := by
        have h := range_add_split 1 (d' + 1)
        have heq : 1 + (d' + 1) = d' + 2 := by omega
        rw [heq] at h
        rw [h]
        simp [List.range_succ, Nat.add_comm]
      rw [hsplit0, List.map_cons, sumInt_cons, List.map_map]
      have hmid :
          sumInt ((List.range (d' + 1)).map (fun j =>
            negOnePow (d' + 2 - (j + 1)) * (binom (d' + 2) (j + 1) : Int))) =
          sumInt ((List.range (d' + 1)).map (fun j =>
            negOnePow (d' + 1 - j) * (binom (d' + 1) j : Int))) +
          sumInt ((List.range (d' + 1)).map (fun j =>
            negOnePow (d' + 1 - j) * (binom (d' + 1) (j + 1) : Int))) := by
        rw [← sumInt_map_add]
        apply sumInt_map_congr
        intro j _
        have hsub : d' + 2 - (j + 1) = d' + 1 - j := by omega
        rw [hsub, binom_succ_succ (d' + 1) j, Int.natCast_add, Int.mul_add]
      have hmid' :
          sumInt ((List.range (d' + 1)).map
            ((fun j => negOnePow (d' + 2 - j) * (binom (d' + 2) j : Int)) ∘ (· + 1))) =
          sumInt ((List.range (d' + 1)).map (fun j =>
            negOnePow (d' + 1 - j) * (binom (d' + 1) j : Int))) +
          sumInt ((List.range (d' + 1)).map (fun j =>
            negOnePow (d' + 1 - j) * (binom (d' + 1) (j + 1) : Int))) := by
        exact hmid
      rw [hmid']
      -- Compare first term + last term with ih!
      have hih : sumInt ((List.range (d' + 2)).map (fun j =>
            negOnePow (d' + 1 - j) * (binom (d' + 1) j : Int))) = 0 := by
        simp only [Nat.succ_ne_zero, ↓reduceIte] at ih
        exact ih
      have h1 :
          sumInt ((List.range (d' + 1)).map (fun j =>
            negOnePow (d' + 1 - j) * (binom (d' + 1) j : Int))) +
          (negOnePow (d' + 2 - (d' + 2)) * (binom (d' + 2) (d' + 2) : Int) + 0) =
          sumInt ((List.range (d' + 2)).map (fun j =>
            negOnePow (d' + 1 - j) * (binom (d' + 1) j : Int))) := by
        have hstep :
            sumInt ((List.range (d' + 2)).map (fun j =>
              negOnePow (d' + 1 - j) * (binom (d' + 1) j : Int))) =
            sumInt ((List.range (d' + 1)).map (fun j =>
              negOnePow (d' + 1 - j) * (binom (d' + 1) j : Int))) +
            (negOnePow (d' + 1 - (d' + 1)) * (binom (d' + 1) (d' + 1) : Int) + 0) := by
          rw [show d' + 2 = (d' + 1) + 1 from rfl, List.range_succ, List.map_append, List.map_singleton,
              sumInt_append, sumInt_cons, sumInt_nil]
        rw [hstep]
        simp [binom_self, negOnePow_zero]
      -- Second term + j = 0 term = - ih!
      have h2 :
          negOnePow (d' + 2 - 0) * (binom (d' + 2) 0 : Int) +
          sumInt ((List.range (d' + 1)).map (fun j =>
            negOnePow (d' + 1 - j) * (binom (d' + 1) (j + 1) : Int))) =
          - sumInt ((List.range (d' + 2)).map (fun j =>
            negOnePow (d' + 1 - j) * (binom (d' + 1) j : Int))) := by
        rw [hsplit0, List.map_cons, sumInt_cons, List.map_map]
        have hneg0 : negOnePow (d' + 2 - 0) * (binom (d' + 2) 0 : Int) =
            - (negOnePow (d' + 1 - 0) * (binom (d' + 1) 0 : Int)) := by
          simp [binom_zero_right, negOnePow_succ]
        have hneg_tail :
            sumInt ((List.range (d' + 1)).map (fun j =>
              negOnePow (d' + 1 - j) * (binom (d' + 1) (j + 1) : Int))) =
            - sumInt ((List.range (d' + 1)).map
              ((fun j => negOnePow (d' + 1 - j) * (binom (d' + 1) j : Int)) ∘ (· + 1))) := by
          have hmul : - sumInt ((List.range (d' + 1)).map
              ((fun j => negOnePow (d' + 1 - j) * (binom (d' + 1) j : Int)) ∘ (· + 1))) =
            sumInt ((List.range (d' + 1)).map (fun j =>
              (-1 : Int) * (negOnePow (d' + 1 - (j + 1)) * (binom (d' + 1) (j + 1) : Int)))) := by
            have hcomp :
                ((List.range (d' + 1)).map
                  ((fun j => negOnePow (d' + 1 - j) * (binom (d' + 1) j : Int)) ∘ (· + 1))) =
                ((List.range (d' + 1)).map (fun j =>
                  negOnePow (d' + 1 - (j + 1)) * (binom (d' + 1) (j + 1) : Int))) := rfl
            rw [hcomp, sumInt_map_mul_left]; omega
          rw [hmul]
          apply sumInt_map_congr
          intro j hj
          rw [List.mem_range] at hj
          have hs : d' + 1 - j = (d' + 1 - (j + 1)) + 1 := by omega
          rw [hs, negOnePow_succ]
          grind
        rw [hneg0, hneg_tail]; omega
      have h0eq : d' + 1 + 1 = d' + 2 := rfl
      rw [h0eq] at *
      omega

/-- Number of subsets of a subset `A` of cardinality `m` is `binom (card A) m`. -/
theorem count_sub_of_card {n : Nat} (A : Subset n) (m : Nat) :
    (allSubsets n).countP (fun J => decide (sub J A) && decide (card J = m)) = binom (card A) m := by
  have aux : ∀ k (A : Subset n) (m : Nat), card A = k →
      (allSubsets n).countP (fun J => decide (sub J A) && decide (card J = m)) = binom k m := by
    intro k
    induction k with
    | zero =>
      intro A m hA
      have hAe := card_eq_zero_iff.mp hA
      cases m with
      | zero =>
        rw [binom_zero_right]
        apply countP_eq_of_unique_witness (allSubsets_nodup n) _ emptySet (mem_allSubsets _)
        · simp only [Bool.and_eq_true]; exact ⟨decide_eq_true (fun x hx => by simp [emptySet] at hx), decide_eq_true card_empty⟩
        · intro J _ hJ
          exact card_eq_zero_iff.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hJ).2)
      | succ m' =>
        rw [binom_zero_left, countP_eq_length_filter]
        have hnil : (allSubsets n).filter (fun J => decide (sub J A) && decide (card J = m' + 1)) = [] := by
          cases hf : (allSubsets n).filter (fun J => decide (sub J A) && decide (card J = m' + 1)) with
          | nil => rfl
          | cons J _ =>
            exfalso
            have hmem : J ∈ (allSubsets n).filter (fun J => decide (sub J A) && decide (card J = m' + 1)) := by
              rw [hf]; exact List.mem_cons_self
            have h1 := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hmem).2
            have hle := card_mono (of_decide_eq_true h1.1)
            have hc := of_decide_eq_true h1.2
            omega
        rw [hnil]; rfl
    | succ k ih =>
      intro A m hA
      obtain ⟨e, hAe, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
      have hcer : card (erase A e) = k := by have := card_erase_of_true hAe; omega
      have hpart :
          (allSubsets n).countP (fun J => decide (sub J A) && decide (card J = m)) =
          (allSubsets n).countP (fun J => decide (sub J A) && decide (card J = m) && !J e) +
          (allSubsets n).countP (fun J => decide (sub J A) && decide (card J = m) && J e) := by
        have hsp : ∀ (l : List (Subset n)) (p q : Subset n → Bool),
            l.countP p = l.countP (fun x => p x && !q x) + l.countP (fun x => p x && q x) := by
          intro l p q
          induction l with
          | nil => rfl
          | cons a r ihr => simp only [List.countP_cons]; cases p a <;> cases q a <;> simp [ihr] <;> omega
        exact hsp (allSubsets n) _ (fun J => J e)
      rw [hpart]
      -- First term = subsets of erase A e of size m
      have h1 :
          (allSubsets n).countP (fun J => decide (sub J A) && decide (card J = m) && !J e) =
          (allSubsets n).countP (fun J => decide (sub J (erase A e)) && decide (card J = m)) := by
        have hp : ∀ J : Subset n,
            (decide (sub J A) && decide (card J = m) && !J e) =
            (decide (sub J (erase A e)) && decide (card J = m)) := by
          intro J
          cases hJe : J e
          · suffices sub J A ↔ sub J (erase A e) by simp [this]
            constructor
            · intro h x hx
              have hne : x ≠ e := by intro heq; subst heq; rw [hJe] at hx; exact Bool.noConfusion hx
              unfold erase; simp [h x hx, hne]
            · intro h; exact sub_trans h (erase_sub A e)
          · have hnot : ¬ sub J (erase A e) := by
              intro h; have := h e hJe; unfold erase at this; simp at this
            simp [hnot]
        simp [hp]
      rw [h1, ih (erase A e) m hcer]
      cases m with
      | zero =>
        rw [binom_zero_right, binom_zero_right]
        have h0 : (allSubsets n).countP (fun J => decide (sub J A) && decide (card J = 0) && J e) = 0 := by
          rw [countP_eq_length_filter]
          have hnil : (allSubsets n).filter (fun J => decide (sub J A) && decide (card J = 0) && J e) = [] := by
            cases hf : (allSubsets n).filter (fun J => decide (sub J A) && decide (card J = 0) && J e) with
            | nil => rfl
            | cons J _ =>
              exfalso
              have hmem : J ∈ (allSubsets n).filter (fun J => decide (sub J A) && decide (card J = 0) && J e) := by
                rw [hf]; exact List.mem_cons_self
              have h12 := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hmem).2
              have hc0 := of_decide_eq_true ((Bool.and_eq_true _ _).mp h12.1).2
              have hce := card_erase_of_true h12.2
              omega
          rw [hnil]; rfl
        rw [h0]
      | succ m' =>
        rw [binom_succ_succ]
        have h2 :
            (allSubsets n).countP (fun J => decide (sub J A) && decide (card J = m' + 1) && J e) =
            (allSubsets n).countP (fun J => decide (sub J (erase A e)) && decide (card J = m')) := by
          rw [countP_eq_length_filter, countP_eq_length_filter]
          apply length_eq_of_nodup_bij
            (nodup_filter (allSubsets_nodup n) _)
            (nodup_filter (allSubsets_nodup n) _)
            (fun J => erase J e) (fun K => ins e K)
          · intro J hJ
            have h12 := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hJ).2
            have h11 := (Bool.and_eq_true _ _).mp h12.1
            have hsub := of_decide_eq_true h11.1
            have hcard := of_decide_eq_true h11.2
            have hJe := h12.2
            have hce := card_erase_of_true hJe
            refine List.mem_filter.mpr ⟨mem_allSubsets _, ?_⟩
            rw [Bool.and_eq_true]
            refine ⟨decide_eq_true ?_, decide_eq_true (by omega)⟩
            intro x hx; unfold erase at hx ⊢
            have h1' := (Bool.and_eq_true _ _).mp hx
            simp [hsub x h1'.1, h1'.2]
          · intro K hK
            have h11 := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hK).2
            have hsub := of_decide_eq_true h11.1
            have hcard := of_decide_eq_true h11.2
            have hKe : K e = false := by
              cases h : K e
              · rfl
              · exfalso; have := hsub e h; unfold erase at this; simp at this
            have hcins := card_ins_of_false hKe
            refine List.mem_filter.mpr ⟨mem_allSubsets _, ?_⟩
            rw [Bool.and_eq_true, Bool.and_eq_true]
            refine ⟨⟨decide_eq_true ?_, decide_eq_true (by omega)⟩, by simp [ins]⟩
            intro x hx; unfold ins at hx
            rcases (Bool.or_eq_true _ _).mp hx with hxe | hKx
            · have := of_decide_eq_true hxe; subst this; exact hAe
            · exact erase_sub A e x (hsub x hKx)
          · intro J hJ
            exact ins_erase_eq ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hJ).2).2
          · intro K hK
            have hsub := of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hK).2).1
            have hKe : K e = false := by
              cases h : K e
              · rfl
              · exfalso; have := hsub e h; unfold erase at this; simp at this
            exact erase_ins_of_false hKe
        rw [h2, ih (erase A e) m' hcer]
        omega
  exact aux (card A) A m rfl

/-- **Björner's Basis-Activity Partition**: for every injective `u : Fin n → Fin N` and `k ≤ M.rank`,
    `M.hCoeff k` equals the number of bases `B` with `iaCount M u B = M.rank - k`. -/
theorem hCoeff_eq_iaCount {n N : Nat} (M : FinMatroid n) {u : Fin n → Fin N}
    (hinj : ∀ x y : Fin n, u x = u y → x = y) {k : Nat} (hk : k ≤ M.rank) :
    M.hCoeff k =
      ((allBases M).countP (fun B => decide (iaCount M u B = M.rank - k)) : Int) := by
  -- Step 1: express fCoeff i as sum over allBases M
  have hf_sum : ∀ i : Nat,
      M.fCoeff i = sumNat ((allBases M).map (fun B =>
        if M.rank - iaCount M u B ≤ i then
          binom (iaCount M u B) (i - (M.rank - iaCount M u B))
        else 0)) := by
    intro i
    -- Partition independent sets of size i by greedyUpTo M u I N ∈ allBases M
    have hcount_fib : ∀ B : Subset n, IsBasis M B →
        (allSubsets n).countP (fun I => M.isIndep I && decide (card I = i) && decide (greedyUpTo M u I N = B)) =
        if M.rank - iaCount M u B ≤ i then
          binom (iaCount M u B) (i - (M.rank - iaCount M u B))
        else 0 := by
      intro B hB
      have hia_sub : sub (iaSet M u B) B := by
        intro b hb; unfold iaSet isIA at hb; exact ((Bool.and_eq_true _ _).mp hb).1
      have hsd_card : card (sdiff B (iaSet M u B)) = M.rank - iaCount M u B := by
        have hu : union (sdiff B (iaSet M u B)) (iaSet M u B) = B := by
          apply subset_ext; intro x; unfold union sdiff
          cases hBx : B x
          · cases hix : iaSet M u B x
            · rfl
            · exfalso; have := hia_sub x hix; rw [hBx] at this; exact Bool.noConfusion this
          · cases iaSet M u B x <;> rfl
        have hi : inter (sdiff B (iaSet M u B)) (iaSet M u B) = emptySet := by
          apply subset_ext; intro x; unfold inter sdiff emptySet
          cases B x <;> cases iaSet M u B x <;> rfl
        have hci := card_union_add_card_inter (sdiff B (iaSet M u B)) (iaSet M u B)
        rw [hu, hi, card_empty, hB.2] at hci
        unfold iaCount; omega
      by_cases hle : M.rank - iaCount M u B ≤ i
      · simp only [hle, ↓reduceIte]
        change _ = binom (card (iaSet M u B)) (i - (M.rank - iaCount M u B))
        rw [← count_sub_of_card (iaSet M u B) (i - (M.rank - iaCount M u B))]
        rw [countP_eq_length_filter, countP_eq_length_filter]
        apply length_eq_of_nodup_bij
          (nodup_filter (allSubsets_nodup n) _)
          (nodup_filter (allSubsets_nodup n) _)
          (fun I => inter I (iaSet M u B))
          (fun J => union (sdiff B (iaSet M u B)) J)
        · intro I hI
          have h12 := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hI).2
          have h11 := (Bool.and_eq_true _ _).mp h12.1
          have hgre := of_decide_eq_true h12.2
          obtain ⟨hIB, hsdI⟩ := (greedyUpTo_eq_iff M hinj hB h11.1).mp hgre
          have hcard := of_decide_eq_true h11.2
          have hu : union (sdiff B (iaSet M u B)) (inter I (iaSet M u B)) = I := by
            apply subset_ext; intro x; unfold union sdiff inter
            cases hIx : I x
            · cases hBx : B x
              · simp
              · cases hix : iaSet M u B x
                · exfalso
                  have := hsdI x (by unfold sdiff; simp [hBx, hix])
                  rw [hIx] at this; exact Bool.noConfusion this
                · simp
            · have hBx := hIB x hIx; cases iaSet M u B x <;> simp [hBx]
          have hi : inter (sdiff B (iaSet M u B)) (inter I (iaSet M u B)) = emptySet := by
            apply subset_ext; intro x; unfold inter sdiff emptySet
            cases B x <;> cases iaSet M u B x <;> cases I x <;> rfl
          have hci := card_union_add_card_inter (sdiff B (iaSet M u B)) (inter I (iaSet M u B))
          rw [hu, hi, card_empty, hsd_card, hcard] at hci
          refine List.mem_filter.mpr ⟨mem_allSubsets _, ?_⟩
          rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (inter_sub_right I _), decide_eq_true (by omega)⟩
        · intro J hJ
          have h11 := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hJ).2
          have hJsub := of_decide_eq_true h11.1
          have hJcard := of_decide_eq_true h11.2
          have huB : sub (union (sdiff B (iaSet M u B)) J) B := by
            intro x hx; unfold union sdiff at hx
            rcases (Bool.or_eq_true _ _).mp hx with h1 | h2
            · exact ((Bool.and_eq_true _ _).mp h1).1
            · exact hia_sub x (hJsub x h2)
          have hindU : M.isIndep (union (sdiff B (iaSet M u B)) J) = true :=
            indep_subset M hB.1 huB
          have hi : inter (sdiff B (iaSet M u B)) J = emptySet := by
            apply subset_ext; intro x; unfold inter sdiff emptySet
            cases hJx : J x
            · simp
            · simp [hJsub x hJx]
          have hci := card_union_add_card_inter (sdiff B (iaSet M u B)) J
          rw [hi, card_empty, hsd_card, hJcard] at hci
          have hgre : greedyUpTo M u (union (sdiff B (iaSet M u B)) J) N = B :=
            (greedyUpTo_eq_iff M hinj hB hindU).mpr ⟨huB, sub_union_left _ _⟩
          refine List.mem_filter.mpr ⟨mem_allSubsets _, ?_⟩
          rw [Bool.and_eq_true, Bool.and_eq_true]
          exact ⟨⟨hindU, decide_eq_true (by omega)⟩, decide_eq_true hgre⟩
        · intro I hI
          have h12 := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hI).2
          have h11 := (Bool.and_eq_true _ _).mp h12.1
          obtain ⟨hIB, hsdI⟩ := (greedyUpTo_eq_iff M hinj hB h11.1).mp (of_decide_eq_true h12.2)
          apply subset_ext; intro x; unfold union sdiff inter
          cases hIx : I x
          · cases hBx : B x
            · simp
            · cases hix : iaSet M u B x
              · exfalso
                have := hsdI x (by unfold sdiff; simp [hBx, hix])
                rw [hIx] at this; exact Bool.noConfusion this
              · simp
          · have hBx := hIB x hIx; cases iaSet M u B x <;> simp [hBx]
        · intro J hJ
          have hJsub := of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hJ).2).1
          apply subset_ext; intro x; unfold inter union sdiff
          cases hJx : J x
          · cases B x <;> cases iaSet M u B x <;> simp
          · simp [hJsub x hJx]
      · simp only [hle, ↓reduceIte]
        rw [countP_eq_length_filter]
        have hnil : (allSubsets n).filter (fun I =>
            M.isIndep I && decide (card I = i) && decide (greedyUpTo M u I N = B)) = [] := by
          cases hf : (allSubsets n).filter (fun I =>
              M.isIndep I && decide (card I = i) && decide (greedyUpTo M u I N = B)) with
          | nil => rfl
          | cons I _ =>
            exfalso
            have hmem : I ∈ (allSubsets n).filter (fun I =>
                M.isIndep I && decide (card I = i) && decide (greedyUpTo M u I N = B)) := by
              rw [hf]; exact List.mem_cons_self
            have h12 := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hmem).2
            have h11 := (Bool.and_eq_true _ _).mp h12.1
            obtain ⟨_, hsdI⟩ := (greedyUpTo_eq_iff M hinj hB h11.1).mp (of_decide_eq_true h12.2)
            have hcard := of_decide_eq_true h11.2
            have hm := card_mono hsdI
            omega
        rw [hnil]; rfl
    -- Sum fiber counts over allBases M
    have hfiber_sum : ∀ (l : List (Subset n)) (q : Subset n → Bool) (f : Subset n → Subset n) (targets : List (Subset n)),
        targets.Nodup → (∀ x, x ∈ l → q x = true → f x ∈ targets) →
        l.countP q = sumNat (targets.map (fun t => l.countP (fun x => q x && decide (f x = t)))) := by
      intro l q f targets hnd hcov
      induction l with
      | nil =>
        simp only [List.countP_nil]
        symm
        clear hnd hcov
        induction targets with
        | nil => rfl
        | cons _ r ihr => simp [sumNat_cons, ihr]
      | cons a r ih =>
        simp only [List.countP_cons]
        have ihr := ih (fun x hx hqx => hcov x (List.mem_cons_of_mem a hx) hqx)
        rw [ihr]
        cases hqa : q a
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        · simp only [Bool.true_and, ↓reduceIte]
          have hfa : f a ∈ targets := hcov a List.mem_cons_self hqa
          -- Adding 1 to the unique matching target t = f a
          have hadd1 : ∀ (ts : List (Subset n)) (g : Subset n → Nat),
              ts.Nodup → f a ∈ ts →
              sumNat (ts.map (fun t => (if f a = t then 1 else 0) + g t)) = 1 + sumNat (ts.map g) := by
            intro ts g hnd' hmem'
            induction ts with
            | nil => simp at hmem'
            | cons t tr iht =>
              rw [List.nodup_cons] at hnd'
              rw [List.mem_cons] at hmem'
              simp only [List.map_cons, sumNat_cons]
              rcases hmem' with rfl | htr
              · simp only [↓reduceIte]
                have hzero : sumNat (tr.map (fun t => (if f a = t then 1 else 0) + g t)) = sumNat (tr.map g) := by
                  apply sumNat_map_congr
                  intro t ht
                  have hne : f a ≠ t := fun h => hnd'.1 (h ▸ ht)
                  simp [hne]
                rw [hzero]; omega
              · have hne : f a ≠ t := fun h => hnd'.1 (h ▸ htr)
                simp only [hne, ↓reduceIte, Nat.zero_add]
                rw [iht hnd'.2 htr]; omega
          have hmap_eq :
              sumNat (targets.map (fun t =>
                r.countP (fun x => q x && decide (f x = t)) + if decide (f a = t) = true then 1 else 0)) =
              sumNat (targets.map (fun t =>
                (if f a = t then 1 else 0) + r.countP (fun x => q x && decide (f x = t)))) := by
            apply sumNat_map_congr
            intro t _
            by_cases h : f a = t <;> simp [h]; omega
          have hadd := hadd1 targets (fun t => r.countP (fun x => q x && decide (f x = t))) hnd hfa
          rw [hmap_eq, hadd]
          omega
    unfold FinMatroid.fCoeff
    rw [hfiber_sum (allSubsets n) (fun I => M.isIndep I && decide (card I = i))
        (fun I => greedyUpTo M u I N) (allBases M)
        (nodup_filter (allSubsets_nodup n) _)
        (fun I _ hI => (mem_allBases M _).mpr (greedyUpTo_isBasis M hinj ((Bool.and_eq_true _ _).mp hI).1))]
    apply sumNat_map_congr
    intro B hB
    exact hcount_fib B ((mem_allBases M B).mp hB)
  -- Step 2: plug hf_sum into hCoeff_eq_hTransform and evaluate each basis's contribution
  rw [hCoeff_eq_hTransform M k]
  have hf_int : (fun i => (M.fCoeff i : Int)) =
      (fun i => sumInt ((allBases M).map (fun B =>
        if M.rank - iaCount M u B ≤ i then
          (binom (iaCount M u B) (i - (M.rank - iaCount M u B)) : Int)
        else 0))) := by
    funext i
    rw [hf_sum i, ← sumInt_map_natCast]
    apply sumInt_map_congr
    intro B _
    by_cases h : M.rank - iaCount M u B ≤ i <;> simp [h]
  rw [hf_int, hTransform_sum]
  have hterm : ∀ B, B ∈ allBases M →
      hTransform M.rank (fun i =>
        if M.rank - iaCount M u B ≤ i then
          (binom (iaCount M u B) (i - (M.rank - iaCount M u B)) : Int)
        else 0) k =
      if iaCount M u B = M.rank - k then 1 else 0 := by
    intro B hBm
    have hB := (mem_allBases M B).mp hBm
    have hia_le : iaCount M u B ≤ M.rank := by
      have hsub : sub (iaSet M u B) B := fun b hb => ((Bool.and_eq_true _ _).mp hb).1
      unfold iaCount; have := card_mono hsub; rw [hB.2] at this; exact this
    let a := iaCount M u B
    let s := M.rank - a
    have hsr : s ≤ M.rank := by omega
    rw [hTransform_shift M.rank s hsr (fun j => (binom a j : Int)) k]
    by_cases hsk : s ≤ k
    · simp only [hsk, ↓reduceIte]
      have hras : M.rank - s = a := by omega
      rw [hras]
      unfold hTransform
      let d := k - s
      have hda : d ≤ a := by omega
      have heq :
          sumInt ((List.range (d + 1)).map (fun j =>
            negOnePow (d - j) * (binom (a - j) (d - j) : Int) * (binom a j : Int))) =
          (binom a d : Int) * sumInt ((List.range (d + 1)).map (fun j =>
            negOnePow (d - j) * (binom d j : Int))) := by
        rw [← sumInt_map_mul_left]
        apply sumInt_map_congr
        intro j hj
        rw [List.mem_range] at hj
        have hbm := binom_mul_binom a d j (by omega) hda
        have hbmI : (binom (a - j) (d - j) : Int) * (binom a j : Int) =
            (binom a d : Int) * (binom d j : Int) := by
          rw [← Int.natCast_mul, ← Int.natCast_mul, hbm]
        calc
          negOnePow (d - j) * (binom (a - j) (d - j) : Int) * (binom a j : Int)
            = negOnePow (d - j) * ((binom (a - j) (d - j) : Int) * (binom a j : Int)) := by grind
          _ = negOnePow (d - j) * ((binom a d : Int) * (binom d j : Int)) := by rw [hbmI]
          _ = (binom a d : Int) * (negOnePow (d - j) * (binom d j : Int)) := by grind
      rw [heq, sumInt_alt_binom d]
      by_cases hd0 : d = 0
      · have haeq : iaCount M u B = M.rank - k := by dsimp only [a, s, d] at *; omega
        simp [hd0, haeq, binom_zero_right]
      · have hane : iaCount M u B ≠ M.rank - k := by dsimp only [a, s, d] at *; omega
        simp [hd0, hane]
    · have hane : iaCount M u B ≠ M.rank - k := by dsimp only [a, s] at *; omega
      simp [hsk, hane]
  rw [sumInt_map_congr hterm]
  -- Convert sum of 1/0 over allBases M to countP
  have hsum_cp : ∀ (l : List (Subset n)) (p : Subset n → Bool),
      sumInt (l.map (fun x => if p x = true then (1 : Int) else 0)) = (l.countP p : Int) := by
    intro l p
    induction l with
    | nil => rfl
    | cons a r ih =>
      simp only [List.map_cons, sumInt_cons, List.countP_cons, ih]
      cases p a <;> simp [Int.natCast_add] <;> omega
  have h1 := hsum_cp (allBases M) (fun B => decide (iaCount M u B = M.rank - k))
  rw [← h1]
  apply sumInt_map_congr
  intro B _
  by_cases h : iaCount M u B = M.rank - k <;> simp [h]


/-! ## Section 4: Discrete Grid Harris–FKG & Sharp Cogirth Activity Bound (Theorem 5.2) -/

theorem sumNat_map_add {α : Type} (l : List α) (f g : α → Nat) :
    sumNat (l.map (fun x => f x + g x)) = sumNat (l.map f) + sumNat (l.map g) := by
  induction l with
  | nil => simp [sumNat_nil]
  | cons a r ih => simp only [List.map_cons, sumNat_cons, ih]; omega

theorem sumNat_map_mul_left {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    sumNat (l.map (fun x => c * f x)) = c * sumNat (l.map f) := by
  induction l with
  | nil => simp [sumNat_nil]
  | cons a r ih => simp only [List.map_cons, sumNat_cons, ih, Nat.mul_add]

theorem sumNat_map_mul_right {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    sumNat (l.map (fun x => f x * c)) = sumNat (l.map f) * c := by
  induction l with
  | nil => simp [sumNat_nil]
  | cons a r ih => simp only [List.map_cons, sumNat_cons, ih, Nat.add_mul]

theorem sumNat_map_const {α : Type} (l : List α) (c : Nat) :
    sumNat (l.map (fun _ => c)) = l.length * c := by
  induction l with
  | nil => simp [sumNat_nil]
  | cons a r ih => simp only [List.map_cons, sumNat_cons, List.length_cons, ih]; grind

theorem sumNat_map_le {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x, x ∈ l → f x ≤ g x) : sumNat (l.map f) ≤ sumNat (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a r ih =>
    simp only [List.map_cons, sumNat_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumNat_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    sumNat (la.map (fun a => sumNat (lb.map (fun b => f a b)))) =
      sumNat (lb.map (fun b => sumNat (la.map (fun a => f a b)))) := by
  induction la with
  | nil =>
    simp only [List.map_nil, sumNat_nil]
    induction lb with
    | nil => rfl
    | cons _ r ih => simp only [List.map_cons, sumNat_cons, ← ih]
  | cons a ra iha =>
    simp only [List.map_cons, sumNat_cons, iha]
    rw [← sumNat_map_add]

theorem sumNat_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    sumNat ((l.flatMap g).map f) = sumNat (l.map (fun a => sumNat ((g a).map f))) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.flatMap_cons, List.map_append, sumNat_append, List.map_cons, sumNat_cons, ih]

theorem sumNat_map_ite_eq_countP {α : Type} (l : List α) (p : α → Bool) :
    sumNat (l.map (fun x => if p x = true then 1 else 0)) = l.countP p := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, sumNat_cons, List.countP_cons, ih]
    cases p a <;> simp <;> omega

def prodNat (l : List Nat) : Nat := l.foldl (· * ·) 1

theorem foldl_mul_nat_shift (l : List Nat) (init : Nat) :
    l.foldl (· * ·) init = init * prodNat l := by
  unfold prodNat
  induction l generalizing init with
  | nil => simp
  | cons a r ih =>
    simp only [List.foldl_cons, Nat.one_mul]
    rw [ih (init * a), ih a, Nat.mul_assoc]

theorem prodNat_nil : prodNat [] = 1 := rfl

theorem prodNat_cons (a : Nat) (l : List Nat) : prodNat (a :: l) = a * prodNat l := by
  unfold prodNat; simp only [List.foldl_cons, Nat.one_mul]; exact foldl_mul_nat_shift l a

theorem prodNat_map_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x, x ∈ l → f x = g x) : prodNat (l.map f) = prodNat (l.map g) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, prodNat_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem prodNat_map_le {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x, x ∈ l → f x ≤ g x) : prodNat (l.map f) ≤ prodNat (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 1
  | cons a r ih =>
    simp only [List.map_cons, prodNat_cons]
    exact Nat.mul_le_mul (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem prodNat_extract {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup) {x0 : α} (hx0 : x0 ∈ l)
    (f : α → Nat) (v0 : Nat) (g : α → Nat)
    (hg : ∀ x, x ∈ l → g x = if x = x0 then v0 else f x) :
    prodNat (l.map g) = v0 * prodNat (l.map (fun x => if x = x0 then 1 else f x)) := by
  induction l with
  | nil => simp at hx0
  | cons a r ih =>
    rw [List.nodup_cons] at hnd
    rw [List.mem_cons] at hx0
    simp only [List.map_cons, prodNat_cons]
    rcases hx0 with rfl | hr
    · rw [hg x0 List.mem_cons_self]
      simp only [↓reduceIte, Nat.one_mul]
      congr 1
      apply prodNat_map_congr
      intro x hx
      have hne : x ≠ x0 := fun h => hnd.1 (h ▸ hx)
      rw [hg x (List.mem_cons_of_mem x0 hx)]
      simp [hne]
    · have hne : a ≠ x0 := fun h => hnd.1 (h ▸ hr)
      rw [hg a List.mem_cons_self]
      simp only [hne, ↓reduceIte]
      rw [ih hnd.2 hr (fun x hx => hg x (List.mem_cons_of_mem a hx))]
      grind

/-- Prepend a coordinate `a : Fin (N + 1)` to a tuple `Fin n → Fin (N + 1)`. -/
def consTuple {n N : Nat} (a : Fin (N + 1)) (r : Fin n → Fin (N + 1)) : Fin (n + 1) → Fin (N + 1) :=
  fun i =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨k + 1, h⟩ => r ⟨k, Nat.lt_of_succ_lt_succ h⟩

def tailSubset {n : Nat} (S : Subset (n + 1)) : Subset n :=
  fun i => S ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem finRange_succ_eq (n : Nat) :
    List.finRange (n + 1) = ⟨0, Nat.zero_lt_succ n⟩ :: (List.finRange n).map Fin.succ := by
  rw [List.finRange_succ]; rfl

theorem card_succ {n : Nat} (S : Subset (n + 1)) :
    card S = (if S ⟨0, Nat.zero_lt_succ n⟩ = true then 1 else 0) + card (tailSubset S) := by
  unfold card
  rw [finRange_succ_eq, List.countP_cons, List.countP_map]
  have heq : (S ∘ Fin.succ) = tailSubset S := by
    funext i; rfl
  rw [heq]
  cases S ⟨0, Nat.zero_lt_succ n⟩ <;> simp <;> omega

/-- Complete list of tuples on `Fin n` varying freely on `S` and pinned to `0` outside `S`. -/
def allTuplesOn : {n : Nat} → Subset n → (N : Nat) → List (Fin n → Fin (N + 1))
  | 0, _, _ => [fun i => i.elim0]
  | _ + 1, S, N =>
    let tail := allTuplesOn (tailSubset S) N
    if S ⟨0, Nat.zero_lt_succ _⟩ then
      (List.finRange (N + 1)).flatMap (fun a => tail.map (consTuple a))
    else
      tail.map (consTuple ⟨0, Nat.zero_lt_succ N⟩)

theorem allTuplesOn_succ {n : Nat} (S : Subset (n + 1)) (N : Nat) :
    allTuplesOn S N =
      if S ⟨0, Nat.zero_lt_succ n⟩ then
        (List.finRange (N + 1)).flatMap (fun a => (allTuplesOn (tailSubset S) N).map (consTuple a))
      else
        (allTuplesOn (tailSubset S) N).map (consTuple ⟨0, Nat.zero_lt_succ N⟩) := rfl

theorem allTuplesOn_length : ∀ {n : Nat} (S : Subset n) (N : Nat),
    (allTuplesOn S N).length = (N + 1) ^ card S
  | 0, S, N => by
    have h0 : card S = 0 := by unfold card; rfl
    rw [h0]; rfl
  | n + 1, S, N => by
    unfold allTuplesOn
    rw [card_succ S]
    have ih := allTuplesOn_length (tailSubset S) N
    cases h0 : S ⟨0, Nat.zero_lt_succ n⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.length_map, ih]
    · simp only [↓reduceIte]
      have hlen : ∀ (l : List (Fin (N + 1))) (t : List (Fin n → Fin (N + 1))),
          (l.flatMap (fun a => t.map (consTuple a))).length = l.length * t.length := by
        intro l t
        induction l with
        | nil => simp
        | cons _ r ihr => simp [List.flatMap_cons, List.length_append, ihr]; grind
      rw [hlen, List.length_finRange, ih, Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]

theorem sumNat_allTuples_split : ∀ {n : Nat} (B : Subset n) (N : Nat)
    (F : (Fin n → Fin (N + 1)) → Nat),
    sumNat ((allTuplesOn fullSet N).map F) =
      sumNat ((allTuplesOn (compl B) N).map (fun uR =>
        sumNat ((allTuplesOn B N).map (fun uB => F (fun x => if B x then uB x else uR x)))))
  | 0, B, N, F => by
    simp only [allTuplesOn, List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero]
    congr 1; funext x; exact x.elim0
  | n + 1, B, N, F => by
    have htf : tailSubset (fullSet (n := n + 1)) = fullSet := rfl
    have htc : tailSubset (compl B) = compl (tailSubset B) := by
      funext i; rfl
    have hfull_eq : allTuplesOn (fullSet (n := n + 1)) N =
        (List.finRange (N + 1)).flatMap (fun a => (allTuplesOn fullSet N).map (consTuple a)) := by
      rw [allTuplesOn_succ]; simp [fullSet, htf]
    rw [hfull_eq, sumNat_flatMap]
    cases hB0 : B ⟨0, Nat.zero_lt_succ n⟩
    · -- B 0 = false: compl B has 0 = true, B has 0 = false
      have hc0 : compl B ⟨0, Nat.zero_lt_succ n⟩ = true := by unfold compl; rw [hB0]; rfl
      have h1 : allTuplesOn (compl B) N =
          (List.finRange (N + 1)).flatMap (fun a => (allTuplesOn (compl (tailSubset B)) N).map (consTuple a)) := by
        rw [allTuplesOn_succ, hc0, htc]; rfl
      have h2 : allTuplesOn B N =
          (allTuplesOn (tailSubset B) N).map (consTuple ⟨0, Nat.zero_lt_succ N⟩) := by
        rw [allTuplesOn_succ, hB0]; rfl
      rw [h1, h2, sumNat_flatMap]
      apply sumNat_map_congr
      intro a _
      rw [List.map_map, List.map_map]
      have ih := sumNat_allTuples_split (tailSubset B) N (fun r => F (consTuple a r))
      change sumNat ((allTuplesOn fullSet N).map (fun r => F (consTuple a r))) = _
      rw [ih]
      apply sumNat_map_congr
      intro uR _
      dsimp only [Function.comp_apply]
      rw [List.map_map]
      apply sumNat_map_congr
      intro uB _
      simp only [Function.comp_apply]
      congr 1
      funext x
      match x with
      | ⟨0, _⟩ => simp only [consTuple, hB0, Bool.false_eq_true, ↓reduceIte]
      | ⟨k + 1, hk⟩ => rfl
    · -- B 0 = true: compl B has 0 = false, B has 0 = true
      have hc0 : compl B ⟨0, Nat.zero_lt_succ n⟩ = false := by unfold compl; rw [hB0]; rfl
      have h1 : allTuplesOn (compl B) N =
          (allTuplesOn (compl (tailSubset B)) N).map (consTuple ⟨0, Nat.zero_lt_succ N⟩) := by
        rw [allTuplesOn_succ, hc0, htc]; rfl
      have h2 : allTuplesOn B N =
          (List.finRange (N + 1)).flatMap (fun a => (allTuplesOn (tailSubset B) N).map (consTuple a)) := by
        rw [allTuplesOn_succ, hB0]; rfl
      rw [h1, h2, List.map_map]
      have hswap1 :
          sumNat ((List.finRange (N + 1)).map (fun a =>
            sumNat (((allTuplesOn fullSet N).map (consTuple a)).map F))) =
          sumNat ((List.finRange (N + 1)).map (fun a =>
            sumNat ((allTuplesOn (compl (tailSubset B)) N).map (fun uR =>
              sumNat ((allTuplesOn (tailSubset B) N).map (fun uB =>
                F (consTuple a (fun x => if tailSubset B x then uB x else uR x)))))))) := by
        apply sumNat_map_congr
        intro a _
        rw [List.map_map]
        exact sumNat_allTuples_split (tailSubset B) N (fun r => F (consTuple a r))
      rw [hswap1, sumNat_swap]
      apply sumNat_map_congr
      intro uR _
      simp only [Function.comp_apply]
      rw [sumNat_flatMap]
      apply sumNat_map_congr
      intro a _
      rw [List.map_map]
      apply sumNat_map_congr
      intro uB _
      simp only [Function.comp_apply]
      congr 1
      funext x
      match x with
      | ⟨0, _⟩ => simp only [consTuple, hB0, ↓reduceIte]
      | ⟨k + 1, hk⟩ => rfl

/-- 1D Chebyshev negative-correlation inequality in pure `Nat` via `Int`. -/
theorem chebyshev_neg {N : Nat} (F G : Fin (N + 1) → Nat)
    (hF : ∀ a b : Fin (N + 1), a.val ≤ b.val → F a ≤ F b)
    (hG : ∀ a b : Fin (N + 1), a.val ≤ b.val → G b ≤ G a) :
    (N + 1) * sumNat ((List.finRange (N + 1)).map (fun a => F a * G a)) ≤
      sumNat ((List.finRange (N + 1)).map F) * sumNat ((List.finRange (N + 1)).map G) := by
  let l := List.finRange (N + 1)
  have hnonneg :
      0 ≤ sumInt (l.map (fun a => sumInt (l.map (fun b =>
            ((F a : Int) - (F b : Int)) * ((G b : Int) - (G a : Int)))))) := by
    apply sumInt_map_nonneg
    intro a _
    apply sumInt_map_nonneg
    intro b _
    rcases Nat.le_total a.val b.val with hab | hba
    · have hf := hF a b hab
      have hg := hG a b hab
      have h1 : (F a : Int) - (F b : Int) ≤ 0 := by omega
      have h2 : (G b : Int) - (G a : Int) ≤ 0 := by omega
      have h1' : 0 ≤ (F b : Int) - (F a : Int) := by omega
      have h2' : 0 ≤ (G a : Int) - (G b : Int) := by omega
      have hprod := Int.mul_nonneg h1' h2'
      have heq : ((F a : Int) - (F b : Int)) * ((G b : Int) - (G a : Int)) =
          ((F b : Int) - (F a : Int)) * ((G a : Int) - (G b : Int)) := by grind
      omega
    · have hf := hF b a hba
      have hg := hG b a hba
      exact Int.mul_nonneg (by omega) (by omega)
  -- Expand the double sum: it equals 2 * (sum F * sum G - (N + 1) * sum (F * G))
  have hexp :
      sumInt (l.map (fun a => sumInt (l.map (fun b =>
        ((F a : Int) - (F b : Int)) * ((G b : Int) - (G a : Int)))))) =
      2 * ((sumNat (l.map F) : Int) * (sumNat (l.map G) : Int) -
           ((N + 1 : Nat) : Int) * (sumNat (l.map (fun a => F a * G a)) : Int)) := by
    have hsplit : ∀ a : Fin (N + 1),
        sumInt (l.map (fun b => ((F a : Int) - (F b : Int)) * ((G b : Int) - (G a : Int)))) =
        (F a : Int) * (sumNat (l.map G) : Int) + (G a : Int) * (sumNat (l.map F) : Int) -
        ((N + 1 : Nat) : Int) * ((F a : Int) * (G a : Int)) -
        (sumNat (l.map (fun b => F b * G b)) : Int) := by
      intro a
      have hterm : ∀ b : Fin (N + 1),
          ((F a : Int) - (F b : Int)) * ((G b : Int) - (G a : Int)) =
          ((F a : Int) * (G b : Int) + (G a : Int) * (F b : Int)) -
          ((F a : Int) * (G a : Int) + (F b : Int) * (G b : Int)) := by
        intro b; grind
      have h1 :
          sumInt (l.map (fun b => ((F a : Int) - (F b : Int)) * ((G b : Int) - (G a : Int)))) =
          sumInt (l.map (fun b =>
            ((F a : Int) * (G b : Int) + (G a : Int) * (F b : Int)) -
            ((F a : Int) * (G a : Int) + (F b : Int) * (G b : Int)))) :=
        sumInt_map_congr (fun b _ => hterm b)
      rw [h1, sumInt_map_sub, sumInt_map_add, sumInt_map_add,
          sumInt_map_mul_left, sumInt_map_mul_left,
          sumInt_map_natCast, sumInt_map_natCast]
      have hconst : sumInt (l.map (fun _ => (F a : Int) * (G a : Int))) =
          ((N + 1 : Nat) : Int) * ((F a : Int) * (G a : Int)) := by
        have hlen : l.length = N + 1 := List.length_finRange
        have haux : ∀ (ls : List (Fin (N + 1))) (c : Int), sumInt (ls.map (fun _ => c)) = (ls.length : Int) * c := by
          intro ls c
          induction ls with
          | nil => simp [sumInt_nil]
          | cons _ r ihr =>
            simp only [List.map_cons, sumInt_cons, List.length_cons, ihr, Int.natCast_add]
            grind
        rw [haux l _, hlen]
      have hfg : sumInt (l.map (fun b => (F b : Int) * (G b : Int))) =
          (sumNat (l.map (fun b => F b * G b)) : Int) := by
        rw [← sumInt_map_natCast]
        apply sumInt_map_congr; intro b _; exact (Int.natCast_mul _ _).symm
      rw [hconst, hfg]; omega
    rw [sumInt_map_congr (fun a _ => hsplit a)]
    rw [sumInt_map_sub, sumInt_map_sub, sumInt_map_add]
    have hA : sumInt (l.map (fun a => (F a : Int) * (sumNat (l.map G) : Int))) =
        (sumNat (l.map F) : Int) * (sumNat (l.map G) : Int) := by
      have : sumInt (l.map (fun a => (F a : Int) * (sumNat (l.map G) : Int))) =
          sumInt (l.map (fun a => (sumNat (l.map G) : Int) * (F a : Int))) :=
        sumInt_map_congr (fun a _ => Int.mul_comm _ _)
      rw [this, sumInt_map_mul_left, sumInt_map_natCast, Int.mul_comm]
    have hB : sumInt (l.map (fun a => (G a : Int) * (sumNat (l.map F) : Int))) =
        (sumNat (l.map F) : Int) * (sumNat (l.map G) : Int) := by
      have : sumInt (l.map (fun a => (G a : Int) * (sumNat (l.map F) : Int))) =
          sumInt (l.map (fun a => (sumNat (l.map F) : Int) * (G a : Int))) :=
        sumInt_map_congr (fun a _ => Int.mul_comm _ _)
      rw [this, sumInt_map_mul_left, sumInt_map_natCast]
    have hC : sumInt (l.map (fun a => ((N + 1 : Nat) : Int) * ((F a : Int) * (G a : Int)))) =
        ((N + 1 : Nat) : Int) * (sumNat (l.map (fun a => F a * G a)) : Int) := by
      rw [sumInt_map_mul_left]
      congr 1
      rw [← sumInt_map_natCast]
      apply sumInt_map_congr; intro a _; exact (Int.natCast_mul _ _).symm
    have hD : sumInt (l.map (fun _ => (sumNat (l.map (fun b => F b * G b)) : Int))) =
        ((N + 1 : Nat) : Int) * (sumNat (l.map (fun b => F b * G b)) : Int) := by
      have hlen : l.length = N + 1 := List.length_finRange
      have haux : ∀ (ls : List (Fin (N + 1))) (c : Int), sumInt (ls.map (fun _ => c)) = (ls.length : Int) * c := by
        intro ls c
        induction ls with
        | nil => simp [sumInt_nil]
        | cons _ r ihr =>
          simp only [List.map_cons, sumInt_cons, List.length_cons, ihr, Int.natCast_add]
          grind
      rw [haux l _, hlen]
    rw [hA, hB, hC, hD]; omega
  rw [hexp] at hnonneg
  have hint : ((N + 1 : Nat) : Int) * (sumNat (l.map (fun a => F a * G a)) : Int) ≤
      (sumNat (l.map F) : Int) * (sumNat (l.map G) : Int) := by omega
  rw [← Int.natCast_mul, ← Int.natCast_mul] at hint
  exact Int.ofNat_le.mp hint

/-- Coordinatewise monotonicity on subset `S`. -/
def IsMonoIncOn {n N : Nat} (S : Subset n) (f : (Fin n → Fin (N + 1)) → Nat) : Prop :=
  ∀ u v : Fin n → Fin (N + 1),
    (∀ x : Fin n, S x = true → (u x).val ≤ (v x).val) → f u ≤ f v

def IsMonoDecOn {n N : Nat} (S : Subset n) (g : (Fin n → Fin (N + 1)) → Nat) : Prop :=
  ∀ u v : Fin n → Fin (N + 1),
    (∀ x : Fin n, S x = true → (u x).val ≤ (v x).val) → g v ≤ g u

/-- Multivariate discrete Harris–FKG negative-correlation inequality on `allTuplesOn S N`. -/
theorem harris_fkg_on : ∀ {n : Nat} (S : Subset n) (N : Nat)
    (f g : (Fin n → Fin (N + 1)) → Nat),
    IsMonoIncOn S f → IsMonoDecOn S g →
    (N + 1) ^ card S * sumNat ((allTuplesOn S N).map (fun u => f u * g u)) ≤
      sumNat ((allTuplesOn S N).map f) * sumNat ((allTuplesOn S N).map g)
  | 0, S, N, f, g, _, _ => by
    have h0 : card S = 0 := rfl
    rw [h0]
    simp [allTuplesOn, sumNat_cons, sumNat_nil]
  | n + 1, S, N, f, g, hf, hg => by
    unfold allTuplesOn
    rw [card_succ S]
    cases hS0 : S ⟨0, Nat.zero_lt_succ n⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.map_map]
      have hf' : IsMonoIncOn (tailSubset S) (fun r => f (consTuple ⟨0, Nat.zero_lt_succ N⟩ r)) := by
        intro u v huv
        apply hf
        intro x hx
        match x with
        | ⟨0, _⟩ => rw [hS0] at hx; exact Bool.noConfusion hx
        | ⟨k + 1, hk⟩ => exact huv ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hx
      have hg' : IsMonoDecOn (tailSubset S) (fun r => g (consTuple ⟨0, Nat.zero_lt_succ N⟩ r)) := by
        intro u v huv
        apply hg
        intro x hx
        match x with
        | ⟨0, _⟩ => rw [hS0] at hx; exact Bool.noConfusion hx
        | ⟨k + 1, hk⟩ => exact huv ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hx
      exact harris_fkg_on (tailSubset S) N _ _ hf' hg'
    · simp only [↓reduceIte]
      rw [sumNat_flatMap, sumNat_flatMap, sumNat_flatMap]
      let F : Fin (N + 1) → Nat := fun a =>
        sumNat ((allTuplesOn (tailSubset S) N).map (fun r => f (consTuple a r)))
      let G : Fin (N + 1) → Nat := fun a =>
        sumNat ((allTuplesOn (tailSubset S) N).map (fun r => g (consTuple a r)))
      have hstep : ∀ a : Fin (N + 1),
          (N + 1) ^ card (tailSubset S) *
            sumNat (((allTuplesOn (tailSubset S) N).map (consTuple a)).map (fun u => f u * g u)) ≤
          F a * G a := by
        intro a
        rw [List.map_map]
        have hf' : IsMonoIncOn (tailSubset S) (fun r => f (consTuple a r)) := by
          intro u v huv; apply hf; intro x hx
          match x with
          | ⟨0, _⟩ => exact Nat.le_refl _
          | ⟨k + 1, hk⟩ => exact huv ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hx
        have hg' : IsMonoDecOn (tailSubset S) (fun r => g (consTuple a r)) := by
          intro u v huv; apply hg; intro x hx
          match x with
          | ⟨0, _⟩ => exact Nat.le_refl _
          | ⟨k + 1, hk⟩ => exact huv ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hx
        exact harris_fkg_on (tailSubset S) N _ _ hf' hg'
      have hFmono : ∀ a b : Fin (N + 1), a.val ≤ b.val → F a ≤ F b := by
        intro a b hab
        apply sumNat_map_le
        intro r _
        apply hf
        intro x _
        match x with
        | ⟨0, _⟩ => exact hab
        | ⟨k + 1, _⟩ => exact Nat.le_refl _
      have hGmono : ∀ a b : Fin (N + 1), a.val ≤ b.val → G b ≤ G a := by
        intro a b hab
        apply sumNat_map_le
        intro r _
        apply hg
        intro x _
        match x with
        | ⟨0, _⟩ => exact hab
        | ⟨k + 1, _⟩ => exact Nat.le_refl _
      have hcheb := chebyshev_neg F G hFmono hGmono
      have hsum_le :
          (N + 1) ^ card (tailSubset S) *
            sumNat ((List.finRange (N + 1)).map (fun a =>
              sumNat (((allTuplesOn (tailSubset S) N).map (consTuple a)).map (fun u => f u * g u)))) ≤
          sumNat ((List.finRange (N + 1)).map (fun a => F a * G a)) := by
        rw [← sumNat_map_mul_left]
        exact sumNat_map_le (fun a _ => hstep a)
      have hpow : (N + 1) ^ (1 + card (tailSubset S)) = (N + 1) * (N + 1) ^ card (tailSubset S) := by
        rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
      have hF_eq : sumNat ((List.finRange (N + 1)).map (fun a =>
          sumNat (((allTuplesOn (tailSubset S) N).map (consTuple a)).map f))) =
          sumNat ((List.finRange (N + 1)).map F) := by
        apply sumNat_map_congr; intro a _; rw [List.map_map]; rfl
      have hG_eq : sumNat ((List.finRange (N + 1)).map (fun a =>
          sumNat (((allTuplesOn (tailSubset S) N).map (consTuple a)).map g))) =
          sumNat ((List.finRange (N + 1)).map G) := by
        apply sumNat_map_congr; intro a _; rw [List.map_map]; rfl
      rw [hpow, hF_eq, hG_eq, Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left (N + 1) hsum_le) hcheb

/-- Minimum coordinate value of `u` over a subset `R` (capped at `N + 1`). -/
def minOn {n N : Nat} (R : Subset n) (u : Fin n → Fin (N + 1)) : Nat :=
  (List.finRange n).foldl (fun acc x => if R x then Nat.min acc (u x).val else acc) (N + 1)

theorem foldl_minOn_le {n N : Nat} (R : Subset n) (u : Fin n → Fin (N + 1))
    (l : List (Fin n)) (init : Nat) :
    l.foldl (fun acc x => if R x then Nat.min acc (u x).val else acc) init ≤ init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons a r ih =>
    simp only [List.foldl_cons]
    cases R a
    · exact ih init
    · exact Nat.le_trans (ih (Nat.min init (u a).val)) (Nat.min_le_left _ _)

theorem minOn_le {n N : Nat} (R : Subset n) (u : Fin n → Fin (N + 1)) :
    minOn R u ≤ N + 1 :=
  foldl_minOn_le R u (List.finRange n) (N + 1)

theorem lt_foldl_minOn_iff {n N : Nat} (R : Subset n) (u : Fin n → Fin (N + 1))
    (l : List (Fin n)) (init t : Nat) :
    t < l.foldl (fun acc x => if R x then Nat.min acc (u x).val else acc) init ↔
      t < init ∧ ∀ x, x ∈ l → R x = true → t < (u x).val := by
  induction l generalizing init with
  | nil => simp
  | cons a r ih =>
    simp only [List.foldl_cons]
    rw [ih]
    cases hRa : R a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨ht, hall⟩
        refine ⟨ht, fun x hx hRx => ?_⟩
        rw [List.mem_cons] at hx
        rcases hx with rfl | hr
        · rw [hRa] at hRx; exact Bool.noConfusion hRx
        · exact hall x hr hRx
      · rintro ⟨ht, hall⟩
        exact ⟨ht, fun x hx hRx => hall x (List.mem_cons_of_mem a hx) hRx⟩
    · simp only [↓reduceIte, Nat.lt_min]
      constructor
      · rintro ⟨⟨ht, ha⟩, hall⟩
        refine ⟨ht, fun x hx hRx => ?_⟩
        rw [List.mem_cons] at hx
        rcases hx with rfl | hr
        · exact ha
        · exact hall x hr hRx
      · rintro ⟨ht, hall⟩
        exact ⟨⟨ht, hall a List.mem_cons_self hRa⟩, fun x hx hRx => hall x (List.mem_cons_of_mem a hx) hRx⟩

theorem lt_minOn_iff {n N : Nat} (R : Subset n) (u : Fin n → Fin (N + 1)) {t : Nat} (ht : t < N + 1) :
    t < minOn R u ↔ ∀ x : Fin n, R x = true → t < (u x).val := by
  unfold minOn
  rw [lt_foldl_minOn_iff]
  exact ⟨fun h x hx => h.2 x (List.mem_finRange x) hx, fun h => ⟨ht, fun x _ hx => h x hx⟩⟩

theorem minOn_mono {n N : Nat} {R S : Subset n} (hRS : sub R S) :
    IsMonoIncOn S (minOn (N := N) R) := by
  intro u v huv
  have aux : ∀ (l : List (Fin n)) (a b : Nat), a ≤ b →
      l.foldl (fun acc x => if R x then Nat.min acc (u x).val else acc) a ≤
      l.foldl (fun acc x => if R x then Nat.min acc (v x).val else acc) b := by
    intro l
    induction l with
    | nil => intro a b hab; exact hab
    | cons x r ih =>
      intro a b hab
      simp only [List.foldl_cons]
      cases hRx : R x
      · exact ih a b hab
      · apply ih
        have hux := huv x (hRS x hRx)
        by_cases h1 : a ≤ (u x).val <;> by_cases h2 : b ≤ (v x).val <;> simp only [Nat.min_def, h1, h2, ↓reduceIte] <;> omega
  exact aux (List.finRange n) (N + 1) (N + 1) (Nat.le_refl _)

theorem minOn_eq_of_eq_on {n N : Nat} {R : Subset n} {u v : Fin n → Fin (N + 1)}
    (heq : ∀ x, R x = true → u x = v x) : minOn R u = minOn R v := by
  have aux : ∀ (l : List (Fin n)) (acc : Nat),
      l.foldl (fun acc x => if R x then Nat.min acc (u x).val else acc) acc =
      l.foldl (fun acc x => if R x then Nat.min acc (v x).val else acc) acc := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x r ih =>
      intro acc; simp only [List.foldl_cons]
      cases hRx : R x
      · exact ih acc
      · rw [heq x hRx]; exact ih _
  exact aux (List.finRange n) (N + 1)

theorem isIA_iff_lt_minOn {n N : Nat} (M : FinMatroid n) (u : Fin n → Fin (N + 1))
    (B : Subset n) (b : Fin n) :
    isIA M u B b = true ↔ B b = true ∧ (u b).val < minOn (replSet M B b) u := by
  unfold isIA
  rw [Bool.and_eq_true, List.all_eq_true, lt_minOn_iff (replSet M B b) u (u b).isLt]
  constructor
  · rintro ⟨hBb, hall⟩
    refine ⟨hBb, fun x hrx => ?_⟩
    have h := hall x (List.mem_finRange x)
    rcases (Bool.or_eq_true _ _).mp h with hnot | hlt
    · rw [hrx] at hnot; exact Bool.noConfusion hnot
    · exact of_decide_eq_true hlt
  · rintro ⟨hBb, hall⟩
    refine ⟨hBb, fun x _ => ?_⟩
    cases hrx : replSet M B b x
    · simp
    · simp [hall x hrx]

/-- Exact elementary power-sum inequality `(k + 1) * ∑_{j=0}^N j^k ≤ (N + 1)^(k + 1)`. -/
theorem pow_step_bound (k N : Nat) :
    (k + 1) * N ^ k + N ^ (k + 1) ≤ (N + 1) ^ (k + 1) := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    have h1 : N ^ (k + 1) ≤ (N + 1) ^ (k + 1) := by
      have aux : ∀ m, N ^ m ≤ (N + 1) ^ m := by
        intro m
        induction m with
        | zero => exact Nat.le_refl 1
        | succ m ihm =>
          rw [Nat.pow_succ, Nat.pow_succ]
          exact Nat.mul_le_mul ihm (by omega)
      exact aux (k + 1)
    have hmul := Nat.mul_le_mul_right N ih
    have heq1 : ((k + 1) * N ^ k + N ^ (k + 1)) * N + N ^ (k + 1) =
        (k + 2) * N ^ (k + 1) + N ^ (k + 2) := by
      rw [Nat.pow_succ N k, Nat.pow_succ N (k + 1)]
      grind
    have heq2 : (N + 1) ^ (k + 1) * N + (N + 1) ^ (k + 1) = (N + 1) ^ (k + 2) := by
      rw [Nat.pow_succ (N + 1) (k + 1)]
      grind
    change (k + 2) * N ^ (k + 1) + N ^ (k + 2) ≤ (N + 1) ^ (k + 2)
    omega

theorem pow_sum_bound (k N : Nat) :
    (k + 1) * sumNat ((List.range (N + 1)).map (fun j => j ^ k)) ≤ (N + 1) ^ (k + 1) := by
  induction N with
  | zero =>
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_singleton,
               sumNat_cons, sumNat_nil, Nat.add_zero]
    cases k with
    | zero => simp
    | succ k' => simp [Nat.zero_pow (Nat.succ_pos k')]
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, sumNat_append,
        sumNat_cons, sumNat_nil, Nat.add_zero, Nat.mul_add]
    have hstep := pow_step_bound k (N + 1)
    change (k + 1) * sumNat ((List.range (N + 1)).map (fun j => j ^ k)) + (k + 1) * (N + 1) ^ k ≤ (N + 1 + 1) ^ (k + 1)
    omega

theorem sumNat_range_rev_pow (k N : Nat) :
    sumNat ((List.range (N + 1)).map (fun t => (N - t) ^ k)) =
      sumNat ((List.range (N + 1)).map (fun j => j ^ k)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : List.range (N + 2) = 0 :: (List.range (N + 1)).map (· + 1) := by
      have h := range_add_split 1 (N + 1)
      have heq : 1 + (N + 1) = N + 2 := by omega
      rw [heq] at h; rw [h]; simp [List.range_succ, Nat.add_comm]
    have hL :
        sumNat ((List.range (N + 2)).map (fun t => (N + 1 - t) ^ k)) =
        (N + 1) ^ k + sumNat ((List.range (N + 1)).map (fun t => (N - t) ^ k)) := by
      rw [hsplit, List.map_cons, sumNat_cons, List.map_map, Nat.sub_zero]
      congr 1
      apply sumNat_map_congr; intro t _; simp [Function.comp_apply]
    have hR :
        sumNat ((List.range (N + 2)).map (fun j => j ^ k)) =
        sumNat ((List.range (N + 1)).map (fun j => j ^ k)) + (N + 1) ^ k := by
      rw [show N + 2 = (N + 1) + 1 from rfl, List.range_succ, List.map_append, List.map_singleton,
          sumNat_append, sumNat_cons, sumNat_nil]
      omega
    change sumNat ((List.range (N + 2)).map (fun t => (N + 1 - t) ^ k)) =
      sumNat ((List.range (N + 2)).map (fun j => j ^ k))
    rw [hL, hR, ih]
    omega

theorem sumNat_lt_indicator (M a : Nat) (ha : a ≤ M) :
    sumNat ((List.range M).map (fun t => if t < a then 1 else 0)) = a := by
  induction M generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; rfl
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, sumNat_append,
        sumNat_cons, sumNat_nil, Nat.add_zero]
    by_cases hlt : M < a
    · have haeq : a = M + 1 := by omega
      subst haeq
      simp only [hlt, ↓reduceIte]
      have hall : sumNat ((List.range M).map (fun t => if t < M + 1 then 1 else 0)) =
          sumNat ((List.range M).map (fun t => if t < M then 1 else 0)) := by
        apply sumNat_map_congr; intro t ht; rw [List.mem_range] at ht
        simp [ht, show t < M + 1 by omega]
      rw [hall, ih M (Nat.le_refl M)]
    · simp only [hlt, ↓reduceIte, Nat.add_zero]
      exact ih a (by omega)

theorem count_finRange_gt (N t : Nat) (ht : t < N + 1) :
    sumNat ((List.finRange (N + 1)).map (fun a => if t < a.val then 1 else 0)) = N - t := by
  have haux : ∀ m, (List.finRange m).map Fin.val = List.range m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm =>
      rw [finRange_succ_eq, List.map_cons, List.map_map]
      have hsplit : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
        have h := range_add_split 1 m
        have heq : 1 + m = m + 1 := by omega
        rw [heq] at h; rw [h]; simp [List.range_succ, Nat.add_comm]
      rw [hsplit]
      congr 1
      rw [← ihm, List.map_map]
      rfl
  have h1 :
      (List.finRange (N + 1)).map (fun a => if t < a.val then 1 else 0) =
      (List.range (N + 1)).map (fun k => if t < k then 1 else 0) := by
    rw [← haux (N + 1), List.map_map]; rfl
  rw [h1]
  have h2 : sumNat ((List.range (N + 1)).map (fun k => if t < k then 1 else 0)) +
      sumNat ((List.range (N + 1)).map (fun k => if k < t + 1 then 1 else 0)) = N + 1 := by
    rw [← sumNat_map_add]
    have hones : sumNat ((List.range (N + 1)).map (fun k =>
        (if t < k then 1 else 0) + (if k < t + 1 then 1 else 0))) =
        sumNat ((List.range (N + 1)).map (fun _ => 1)) := by
      apply sumNat_map_congr; intro k _
      by_cases h : t < k
      · have hnot : ¬ k < t + 1 := by omega
        simp [h, hnot]
      · have hlt : k < t + 1 := by omega
        simp [h, hlt]
    rw [hones, sumNat_map_const, List.length_range, Nat.mul_one]
  rw [sumNat_lt_indicator (N + 1) (t + 1) (by omega)] at h2
  omega

theorem count_allTuplesOn_gt : ∀ {n : Nat} (S R : Subset n) (N t : Nat),
    sub R S → t < N + 1 →
    sumNat ((allTuplesOn S N).map (fun u => if t < minOn R u then 1 else 0)) =
      (N - t) ^ card R * (N + 1) ^ (card S - card R)
  | 0, S, R, N, t, _, ht => by
    have hS : card S = 0 := rfl
    have hR : card R = 0 := rfl
    have hm : minOn R (fun i => i.elim0) = N + 1 := rfl
    rw [hS, hR]
    simp [allTuplesOn, sumNat_cons, sumNat_nil, hm, ht]
  | n + 1, S, R, N, t, hRS, ht => by
    have hRS' : sub (tailSubset R) (tailSubset S) :=
      fun i hi => hRS ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ hi
    have hcard_le : card (tailSubset R) ≤ card (tailSubset S) := card_mono hRS'
    have hmin_step : ∀ (a : Fin (N + 1)) (r : Fin n → Fin (N + 1)),
        (t < minOn R (consTuple a r)) ↔
          (R ⟨0, Nat.zero_lt_succ n⟩ = true → t < a.val) ∧ t < minOn (tailSubset R) r := by
      intro a r
      rw [lt_minOn_iff R (consTuple a r) ht, lt_minOn_iff (tailSubset R) r ht]
      constructor
      · intro h
        refine ⟨fun hR0 => h ⟨0, Nat.zero_lt_succ n⟩ hR0, fun i hi => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ hi⟩
      · rintro ⟨h0, htail⟩ x hx
        match x with
        | ⟨0, _⟩ => exact h0 hx
        | ⟨k + 1, hk⟩ => exact htail ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hx
    unfold allTuplesOn
    rw [card_succ S, card_succ R]
    cases hS0 : S ⟨0, Nat.zero_lt_succ n⟩
    · have hR0 : R ⟨0, Nat.zero_lt_succ n⟩ = false := by
        cases h : R ⟨0, Nat.zero_lt_succ n⟩
        · rfl
        · exfalso; have := hRS _ h; rw [hS0] at this; exact Bool.noConfusion this
      simp only [Bool.false_eq_true, ↓reduceIte, hR0, Nat.zero_add, List.map_map]
      have hcongr :
          sumNat ((allTuplesOn (tailSubset S) N).map
            ((fun u => if t < minOn R u then 1 else 0) ∘ consTuple ⟨0, Nat.zero_lt_succ N⟩)) =
          sumNat ((allTuplesOn (tailSubset S) N).map (fun r => if t < minOn (tailSubset R) r then 1 else 0)) := by
        apply sumNat_map_congr; intro r _
        simp only [Function.comp_apply]
        have hiff := hmin_step ⟨0, Nat.zero_lt_succ N⟩ r
        rw [hR0] at hiff
        by_cases h1 : t < minOn (tailSubset R) r
        · have h2 : t < minOn R (consTuple ⟨0, Nat.zero_lt_succ N⟩ r) :=
            hiff.mpr ⟨fun hc => Bool.noConfusion hc, h1⟩
          simp only [h1, h2, ↓reduceIte]
        · have h2 : ¬ t < minOn R (consTuple ⟨0, Nat.zero_lt_succ N⟩ r) := fun hm => h1 (hiff.mp hm).2
          simp only [h1, h2, ↓reduceIte]
      rw [hcongr]
      exact count_allTuplesOn_gt (tailSubset S) (tailSubset R) N t hRS' ht
    · simp only [↓reduceIte]
      rw [sumNat_flatMap]
      have ih := count_allTuplesOn_gt (tailSubset S) (tailSubset R) N t hRS' ht
      cases hR0 : R ⟨0, Nat.zero_lt_succ n⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hinner : ∀ a : Fin (N + 1),
            sumNat (((allTuplesOn (tailSubset S) N).map (consTuple a)).map
              (fun u => if t < minOn R u then 1 else 0)) =
            (N - t) ^ card (tailSubset R) * (N + 1) ^ (card (tailSubset S) - card (tailSubset R)) := by
          intro a
          rw [List.map_map, ← ih]
          apply sumNat_map_congr; intro r _
          simp only [Function.comp_apply]
          have hiff := hmin_step a r
          rw [hR0] at hiff
          by_cases h1 : t < minOn (tailSubset R) r
          · have h2 : t < minOn R (consTuple a r) := hiff.mpr ⟨fun hc => Bool.noConfusion hc, h1⟩
            simp [h1, h2]
          · have h2 : ¬ t < minOn R (consTuple a r) := fun hm => h1 (hiff.mp hm).2
            simp [h1, h2]
        rw [sumNat_map_congr (fun a _ => hinner a), sumNat_map_const, List.length_finRange]
        have hsub : 1 + card (tailSubset S) - card (tailSubset R) =
            (card (tailSubset S) - card (tailSubset R)) + 1 := by omega
        rw [hsub, Nat.pow_succ]; grind
      · simp only [↓reduceIte]
        have hinner : ∀ a : Fin (N + 1),
            sumNat (((allTuplesOn (tailSubset S) N).map (consTuple a)).map
              (fun u => if t < minOn R u then 1 else 0)) =
            (if t < a.val then 1 else 0) *
              ((N - t) ^ card (tailSubset R) * (N + 1) ^ (card (tailSubset S) - card (tailSubset R))) := by
          intro a
          rw [List.map_map]
          by_cases ha : t < a.val
          · simp only [ha, ↓reduceIte, Nat.one_mul, ← ih]
            apply sumNat_map_congr; intro r _
            simp only [Function.comp_apply]
            have hiff := hmin_step a r
            rw [hR0] at hiff
            by_cases h1 : t < minOn (tailSubset R) r
            · have h2 : t < minOn R (consTuple a r) := hiff.mpr ⟨fun _ => ha, h1⟩
              simp [h1, h2]
            · have h2 : ¬ t < minOn R (consTuple a r) := fun hm => h1 (hiff.mp hm).2
              simp [h1, h2]
          · simp only [ha, ↓reduceIte, Nat.zero_mul]
            have h0 : sumNat ((allTuplesOn (tailSubset S) N).map
                ((fun u => if t < minOn R u then 1 else 0) ∘ consTuple a)) =
                sumNat ((allTuplesOn (tailSubset S) N).map (fun _ => 0)) := by
              apply sumNat_map_congr; intro r _
              simp only [Function.comp_apply]
              have hiff := hmin_step a r
              rw [hR0] at hiff
              have hnot : ¬ t < minOn R (consTuple a r) := fun hm => ha ((hiff.mp hm).1 rfl)
              simp [hnot]
            rw [h0, sumNat_map_const, Nat.mul_zero]
        rw [sumNat_map_congr (fun a _ => hinner a), sumNat_map_mul_right, count_finRange_gt N t ht]
        have hsub : 1 + card (tailSubset S) - (1 + card (tailSubset R)) =
            card (tailSubset S) - card (tailSubset R) := by omega
        have hpow : (N - t) ^ (1 + card (tailSubset R)) = (N - t) * (N - t) ^ card (tailSubset R) := by
          rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
        rw [hsub, hpow, Nat.mul_assoc]

/-- Expected-minimum upper bound on `allTuplesOn S N`:
    `(|R| + 1) * ∑_{u} minOn R u ≤ (N + 1)^{|S| + 1}`. -/
theorem sum_minOn_bound {n : Nat} (S R : Subset n) (N : Nat) (hRS : sub R S) :
    (card R + 1) * sumNat ((allTuplesOn S N).map (minOn R)) ≤ (N + 1) ^ (card S + 1) := by
  have h1 : sumNat ((allTuplesOn S N).map (minOn R)) =
      sumNat ((allTuplesOn S N).map (fun u =>
        sumNat ((List.range (N + 1)).map (fun t => if t < minOn R u then 1 else 0)))) := by
    apply sumNat_map_congr
    intro u _
    exact (sumNat_lt_indicator (N + 1) (minOn R u) (minOn_le R u)).symm
  rw [h1, sumNat_swap]
  have h2 : sumNat ((List.range (N + 1)).map (fun t =>
      sumNat ((allTuplesOn S N).map (fun u => if t < minOn R u then 1 else 0)))) =
      sumNat ((List.range (N + 1)).map (fun t =>
        (N - t) ^ card R * (N + 1) ^ (card S - card R))) := by
    apply sumNat_map_congr
    intro t ht
    rw [List.mem_range] at ht
    exact count_allTuplesOn_gt S R N t hRS ht
  rw [h2, sumNat_map_mul_right, sumNat_range_rev_pow (card R) N]
  have hpb := pow_sum_bound (card R) N
  have hcard_le := card_mono hRS
  have hmul := Nat.mul_le_mul_right ((N + 1) ^ (card S - card R)) hpb
  have hexp : (N + 1) ^ (card R + 1) * (N + 1) ^ (card S - card R) = (N + 1) ^ (card S + 1) := by
    rw [← Nat.pow_add]
    congr 1; omega
  rw [hexp] at hmul
  calc
    (card R + 1) * (sumNat ((List.range (N + 1)).map (fun j => j ^ card R)) * (N + 1) ^ (card S - card R))
      = ((card R + 1) * sumNat ((List.range (N + 1)).map (fun j => j ^ card R))) * (N + 1) ^ (card S - card R) := by
          rw [Nat.mul_assoc]
    _ ≤ (N + 1) ^ (card S + 1) := hmul

/-- Inner basis-coordinate product formula for `allTuplesOn B N`. -/
theorem count_uB_prod : ∀ {n : Nat} (B : Subset n) (N : Nat)
    (thr : Fin n → Nat) (_hthr : ∀ x, thr x ≤ N + 1) (wantLt : Fin n → Bool),
    sumNat ((allTuplesOn B N).map (fun uB =>
      if (List.finRange n).all (fun b =>
          !B b || (if wantLt b then decide ((uB b).val < thr b) else decide (thr b ≤ (uB b).val))) then 1 else 0)) =
      prodNat ((List.finRange n).map (fun b =>
        if B b then (if wantLt b then thr b else (N + 1) - thr b) else 1))
  | 0, _, _, _, _, _ => rfl
  | n + 1, B, N, thr, hthr, wantLt => by
    let thr' : Fin n → Nat := fun i => thr ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    let wantLt' : Fin n → Bool := fun i => wantLt ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hthr' : ∀ i, thr' i ≤ N + 1 := fun i => hthr _
    have ih := count_uB_prod (tailSubset B) N thr' hthr' wantLt'
    have hall_split : ∀ (a : Fin (N + 1)) (r : Fin n → Fin (N + 1)),
        (List.finRange (n + 1)).all (fun b =>
          !B b || (if wantLt b then decide ((consTuple a r b).val < thr b) else decide (thr b ≤ (consTuple a r b).val))) =
        ((!B ⟨0, Nat.zero_lt_succ n⟩ ||
            (if wantLt ⟨0, Nat.zero_lt_succ n⟩ then decide (a.val < thr ⟨0, Nat.zero_lt_succ n⟩)
             else decide (thr ⟨0, Nat.zero_lt_succ n⟩ ≤ a.val))) &&
         (List.finRange n).all (fun i =>
          !tailSubset B i || (if wantLt' i then decide ((r i).val < thr' i) else decide (thr' i ≤ (r i).val)))) := by
      intro a r
      rw [finRange_succ_eq, List.all_cons, List.all_map]
      rfl
    have hprod_split :
        prodNat ((List.finRange (n + 1)).map (fun b =>
          if B b then (if wantLt b then thr b else (N + 1) - thr b) else 1)) =
        (if B ⟨0, Nat.zero_lt_succ n⟩ then
          (if wantLt ⟨0, Nat.zero_lt_succ n⟩ then thr ⟨0, Nat.zero_lt_succ n⟩ else (N + 1) - thr ⟨0, Nat.zero_lt_succ n⟩)
         else 1) *
        prodNat ((List.finRange n).map (fun i =>
          if tailSubset B i then (if wantLt' i then thr' i else (N + 1) - thr' i) else 1)) := by
      rw [finRange_succ_eq, List.map_cons, prodNat_cons, List.map_map]; rfl
    rw [hprod_split, ← ih]
    rw [allTuplesOn_succ]
    cases hB0 : B ⟨0, Nat.zero_lt_succ n⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul, List.map_map]
      apply sumNat_map_congr; intro r _
      simp only [Function.comp_apply, hall_split, hB0, Bool.not_false, Bool.true_or, Bool.true_and]
    · simp only [↓reduceIte]
      rw [sumNat_flatMap]
      have hcnt : ∀ a : Fin (N + 1),
          sumNat (((allTuplesOn (tailSubset B) N).map (consTuple a)).map (fun uB =>
            if (List.finRange (n + 1)).all (fun b =>
              !B b || (if wantLt b then decide ((uB b).val < thr b) else decide (thr b ≤ (uB b).val))) then 1 else 0)) =
          (if (if wantLt ⟨0, Nat.zero_lt_succ n⟩ then decide (a.val < thr ⟨0, Nat.zero_lt_succ n⟩)
               else decide (thr ⟨0, Nat.zero_lt_succ n⟩ ≤ a.val)) = true then 1 else 0) *
          sumNat ((allTuplesOn (tailSubset B) N).map (fun r =>
            if (List.finRange n).all (fun i =>
              !tailSubset B i || (if wantLt' i then decide ((r i).val < thr' i) else decide (thr' i ≤ (r i).val))) then 1 else 0)) := by
        intro a
        rw [List.map_map]
        cases hcond : (if wantLt ⟨0, Nat.zero_lt_succ n⟩ then decide (a.val < thr ⟨0, Nat.zero_lt_succ n⟩)
                       else decide (thr ⟨0, Nat.zero_lt_succ n⟩ ≤ a.val))
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
          have h0 : sumNat ((allTuplesOn (tailSubset B) N).map (fun r =>
              if (List.finRange (n + 1)).all (fun b =>
                !B b || (if wantLt b then decide ((consTuple a r b).val < thr b) else decide (thr b ≤ (consTuple a r b).val))) then 1 else 0)) =
              sumNat ((allTuplesOn (tailSubset B) N).map (fun _ => 0)) := by
            apply sumNat_map_congr; intro r _
            rw [hall_split, hB0, Bool.not_true, Bool.false_or, hcond, Bool.false_and]
            rfl
          exact Eq.trans h0 (by rw [sumNat_map_const, Nat.mul_zero])
        · simp only [↓reduceIte, Nat.one_mul]
          apply sumNat_map_congr; intro r _
          simp only [Function.comp_apply, hall_split, hB0, Bool.not_true, Bool.false_or, hcond, Bool.true_and]
      rw [sumNat_map_congr (fun a _ => hcnt a), sumNat_map_mul_right]
      congr 1
      have hfin_val : (List.finRange (N + 1)).map Fin.val = List.range (N + 1) := by
        have haux : ∀ m, (List.finRange m).map Fin.val = List.range m := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [finRange_succ_eq, List.map_cons, List.map_map]
            have hsplit : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
              have h := range_add_split 1 m
              have heq : 1 + m = m + 1 := by omega
              rw [heq] at h; rw [h]; simp [List.range_succ, Nat.add_comm]
            rw [hsplit]; congr 1; rw [← ihm, List.map_map]; rfl
        exact haux (N + 1)
      let t0 := thr ⟨0, Nat.zero_lt_succ n⟩
      have ht0 : t0 ≤ N + 1 := hthr ⟨0, Nat.zero_lt_succ n⟩
      cases hw : wantLt ⟨0, Nat.zero_lt_succ n⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have heq : sumNat ((List.finRange (N + 1)).map (fun a => if decide (t0 ≤ a.val) = true then 1 else 0)) =
            sumNat ((List.range (N + 1)).map (fun k => if t0 ≤ k then 1 else 0)) := by
          have : (List.finRange (N + 1)).map (fun a => if decide (t0 ≤ a.val) = true then 1 else 0) =
              (List.range (N + 1)).map (fun k => if t0 ≤ k then 1 else 0) := by
            rw [← hfin_val, List.map_map]
            apply List.map_congr_left; intro a _; by_cases h : t0 ≤ a.val <;> simp [h]
          rw [this]
        rw [heq]
        have hsum : sumNat ((List.range (N + 1)).map (fun k => if t0 ≤ k then 1 else 0)) +
            sumNat ((List.range (N + 1)).map (fun k => if k < t0 then 1 else 0)) = N + 1 := by
          rw [← sumNat_map_add]
          have h1 : sumNat ((List.range (N + 1)).map (fun k =>
              (if t0 ≤ k then 1 else 0) + (if k < t0 then 1 else 0))) =
              sumNat ((List.range (N + 1)).map (fun _ => 1)) := by
            apply sumNat_map_congr; intro k _
            by_cases h : t0 ≤ k
            · simp [h, show ¬ k < t0 by omega]
            · simp [h, show k < t0 by omega]
          rw [h1, sumNat_map_const, List.length_range, Nat.mul_one]
        rw [sumNat_lt_indicator (N + 1) t0 ht0] at hsum
        omega
      · simp only [↓reduceIte]
        have heq : sumNat ((List.finRange (N + 1)).map (fun a => if decide (a.val < t0) = true then 1 else 0)) =
            sumNat ((List.range (N + 1)).map (fun k => if k < t0 then 1 else 0)) := by
          have : (List.finRange (N + 1)).map (fun a => if decide (a.val < t0) = true then 1 else 0) =
              (List.range (N + 1)).map (fun k => if k < t0 then 1 else 0) := by
            rw [← hfin_val, List.map_map]
            apply List.map_congr_left; intro a _; by_cases h : a.val < t0 <;> simp [h]
          rw [this]
        rw [heq, sumNat_lt_indicator (N + 1) t0 ht0]

/-- Replacement set cardinality lower bound from cogirth: `|R_b(B)| + 1 ≥ c`. -/
theorem replSet_card_ge {n : Nat} (M : FinMatroid n) {c : Nat} (hcog : CogirthGe M c)
    {B : Subset n} (hB : IsBasis M B) {b : Fin n} (hBb : B b = true) :
    c ≤ card (replSet M B b) + 1 := by
  let H := cl M (erase B b)
  have her_ind : M.isIndep (erase B b) = true := indep_subset M hB.1 (erase_sub B b)
  have hcard_er : card (erase B b) + 1 = M.rank := by
    have := card_erase_of_true hBb; rw [hB.2] at this; exact this
  have hrkH : M.rk H = M.rank - 1 := by
    rw [rk_cl, (isIndep_iff M (erase B b)).mp her_ind]; omega
  have hcomp_eq : compl H = ins b (replSet M B b) := by
    apply subset_ext; intro x
    unfold compl H cl replSet
    by_cases hxb : x = b
    · subst hxb
      have hinsR : ins x (fun y => !B y && decide (M.rk (ins y (erase B x)) = M.rank)) x = true := by
        unfold ins; simp
      rw [hinsR, ins_erase_eq hBb, (isIndep_iff M B).mp hB.1, hB.2, (isIndep_iff M (erase B x)).mp her_ind]
      simp [show M.rank ≠ card (erase B x) by omega]
    · have hinsR : ins b (fun y => !B y && decide (M.rk (ins y (erase B b)) = M.rank)) x =
          (!B x && decide (M.rk (ins x (erase B b)) = M.rank)) := by
        unfold ins; simp [hxb]
      rw [hinsR]
      cases hBx : B x
      · simp only [Bool.not_false, Bool.true_and]
        have hle1 := rk_le_rank M (ins x (erase B b))
        have hge1 := M.rk_mono (erase B b) (ins x (erase B b)) (sub_ins x _)
        have hrk_er := (isIndep_iff M (erase B b)).mp her_ind
        by_cases heq : M.rk (ins x (erase B b)) = M.rank
        · simp [heq, hrk_er, show M.rank ≠ card (erase B b) by omega]
        · simp [hrk_er, show M.rk (ins x (erase B b)) = card (erase B b) by omega, show card (erase B b) ≠ M.rank by omega]
      · simp only [Bool.not_true, Bool.false_and]
        have hxer : erase B b x = true := by unfold erase; simp [hBx, hxb]
        rw [ins_eq_self hxer]
        simp
  have hbrepl : replSet M B b b = false := by unfold replSet; simp [hBb]
  have hcard_comp : card (compl H) = card (replSet M B b) + 1 := by
    rw [hcomp_eq, card_ins_of_false hbrepl]
  by_cases hlt : card (compl H) < c
  · exfalso
    have h1 := hcog (compl H) hlt
    have hcc : compl (compl H) = H := by
      apply subset_ext; intro x; simp [compl]
    rw [hcc] at h1
    omega
  · omega

/-- Core per-basis, per-element discrete Harris inequality for EVERY finite grid size `N + 1`. -/
theorem basis_elem_harris_grid {n : Nat} (M : FinMatroid n) {c : Nat}
    (hc : 2 ≤ c) (hcog : CogirthGe M c)
    {B : Subset n} (hB : IsBasis M B) {b0 : Fin n} (hb0 : B b0 = true) (N : Nat) :
    (c - 1) * sumNat ((allTuplesOn fullSet N).map (fun u => if iaSet M u B = sing b0 then 1 else 0)) ≤
      sumNat ((allTuplesOn fullSet N).map (fun u => if iaSet M u B = emptySet then 1 else 0)) := by
  -- Express both sums via sumNat_allTuples_split on B
  let Y : Fin n → (Fin n → Fin (N + 1)) → Nat := fun b uR => minOn (replSet M B b) uR
  let Z : (Fin n → Fin (N + 1)) → Nat := fun uR =>
    prodNat ((List.finRange n).map (fun b =>
      if B b && !decide (b = b0) then (N + 1) - Y b uR else 1))
  have hrepl_sub : ∀ b, sub (replSet M B b) (compl B) := by
    intro b x hx; unfold replSet at hx; unfold compl
    exact ((Bool.and_eq_true _ _).mp hx).1
  -- Inner sum identity for iaSet M u B = sing b0
  have hLHS_eq :
      sumNat ((allTuplesOn fullSet N).map (fun u => if iaSet M u B = sing b0 then 1 else 0)) =
      sumNat ((allTuplesOn (compl B) N).map (fun uR => Y b0 uR * Z uR)) := by
    rw [sumNat_allTuples_split B N]
    apply sumNat_map_congr
    intro uR _
    have hpred : ∀ uB : Fin n → Fin (N + 1),
        (if iaSet M (fun x => if B x then uB x else uR x) B = sing b0 then 1 else 0) =
        (if (List.finRange n).all (fun b =>
          !B b || (if decide (b = b0) then decide ((uB b).val < Y b uR) else decide (Y b uR ≤ (uB b).val))) then 1 else 0) := by
      intro uB
      let u := fun x => if B x then uB x else uR x
      have hYeq : ∀ b, minOn (replSet M B b) u = Y b uR := by
        intro b; apply minOn_eq_of_eq_on; intro x hx
        have hxB : B x = false := eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp hx).1
        simp [u, hxB]
      have hiff : iaSet M u B = sing b0 ↔
          (List.finRange n).all (fun b =>
            !B b || (if decide (b = b0) then decide ((uB b).val < Y b uR) else decide (Y b uR ≤ (uB b).val))) = true := by
        rw [List.all_eq_true]
        constructor
        · intro heq b _
          cases hBb : B b
          · simp
          · simp only [Bool.not_true, Bool.false_or]
            have hub : u b = uB b := by simp [u, hBb]
            by_cases hbe : b = b0
            · subst hbe
              have hia : isIA M u B b = true := by
                change iaSet M u B b = true; rw [heq]; simp [sing]
              have hlt := ((isIA_iff_lt_minOn M u B b).mp hia).2
              rw [hub, hYeq b] at hlt
              simp [hlt]
            · have hnia : isIA M u B b = false := by
                change iaSet M u B b = false; rw [heq]; unfold sing; simp [hbe]
              have hge : Y b uR ≤ (uB b).val := by
                rcases Nat.lt_or_ge (uB b).val (Y b uR) with hlt | hge
                · exfalso
                  have hia := (isIA_iff_lt_minOn M u B b).mpr ⟨hBb, by rw [hub, hYeq b]; exact hlt⟩
                  rw [hnia] at hia; exact Bool.noConfusion hia
                · exact hge
              simp [hbe, hge]
        · intro hall
          apply subset_ext; intro b
          have h := hall b (List.mem_finRange b)
          cases hBb : B b
          · have hne : b ≠ b0 := by intro heq; subst heq; rw [hBb] at hb0; exact Bool.noConfusion hb0
            unfold iaSet isIA sing; simp [hBb, hne]
          · simp only [hBb, Bool.not_true, Bool.false_or] at h
            have hub : u b = uB b := by simp [u, hBb]
            by_cases hbe : b = b0
            · subst hbe
              simp only [decide_true, ↓reduceIte] at h
              have hlt : (u b).val < minOn (replSet M B b) u := by
                rw [hub, hYeq b]; exact of_decide_eq_true h
              have hia := (isIA_iff_lt_minOn M u B b).mpr ⟨hBb, hlt⟩
              change isIA M u B b = sing b b; rw [hia]; simp [sing]
            · simp only [decide_eq_false hbe, Bool.false_eq_true, ↓reduceIte] at h
              have hge : Y b uR ≤ (uB b).val := of_decide_eq_true h
              have hnia : isIA M u B b = false := by
                cases hi : isIA M u B b
                · rfl
                · exfalso
                  have hlt := ((isIA_iff_lt_minOn M u B b).mp hi).2
                  rw [hub, hYeq b] at hlt; omega
              change isIA M u B b = sing b0 b; rw [hnia]; unfold sing; simp [hbe]
      change (if iaSet M u B = sing b0 then 1 else 0) = _
      by_cases h : iaSet M u B = sing b0
      · simp only [h, hiff.mp h, ↓reduceIte]
      · have h2 : (List.finRange n).all (fun b =>
            !B b || (if decide (b = b0) then decide ((uB b).val < Y b uR) else decide (Y b uR ≤ (uB b).val))) ≠ true :=
          fun ht => h (hiff.mpr ht)
        simp only [h, h2, ↓reduceIte, Bool.false_eq_true]
    rw [sumNat_map_congr (fun uB _ => hpred uB)]
    rw [count_uB_prod B N (fun b => Y b uR) (fun b => minOn_le _ uR) (fun b => decide (b = b0))]
    have hextr := prodNat_extract (List.nodup_finRange n) (List.mem_finRange b0)
      (fun b => if B b then (N + 1) - Y b uR else 1) (Y b0 uR)
      (fun b => if B b then (if decide (b = b0) then Y b uR else (N + 1) - Y b uR) else 1)
      (fun b _ => by
        by_cases hbe : b = b0
        · subst hbe; simp [hb0]
        · simp [hbe])
    rw [hextr]
    congr 1
    apply prodNat_map_congr; intro b _
    by_cases hbe : b = b0
    · subst hbe; simp
    · cases B b <;> simp [hbe]
  -- Inner sum identity for iaSet M u B = emptySet
  have hRHS_eq :
      sumNat ((allTuplesOn fullSet N).map (fun u => if iaSet M u B = emptySet then 1 else 0)) =
      sumNat ((allTuplesOn (compl B) N).map (fun uR => ((N + 1) - Y b0 uR) * Z uR)) := by
    rw [sumNat_allTuples_split B N]
    apply sumNat_map_congr
    intro uR _
    have hpred : ∀ uB : Fin n → Fin (N + 1),
        (if iaSet M (fun x => if B x then uB x else uR x) B = emptySet then 1 else 0) =
        (if (List.finRange n).all (fun b =>
          !B b || (if false then decide ((uB b).val < Y b uR) else decide (Y b uR ≤ (uB b).val))) then 1 else 0) := by
      intro uB
      let u := fun x => if B x then uB x else uR x
      have hYeq : ∀ b, minOn (replSet M B b) u = Y b uR := by
        intro b; apply minOn_eq_of_eq_on; intro x hx
        have hxB : B x = false := eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp hx).1
        simp [u, hxB]
      have hiff : iaSet M u B = emptySet ↔
          (List.finRange n).all (fun b => !B b || decide (Y b uR ≤ (uB b).val)) = true := by
        rw [List.all_eq_true]
        constructor
        · intro heq b _
          cases hBb : B b
          · simp
          · simp only [Bool.not_true, Bool.false_or]
            have hub : u b = uB b := by simp [u, hBb]
            have hnia : isIA M u B b = false := by
              change iaSet M u B b = false; rw [heq]; rfl
            have hge : Y b uR ≤ (uB b).val := by
              rcases Nat.lt_or_ge (uB b).val (Y b uR) with hlt | hge
              · exfalso
                have hia := (isIA_iff_lt_minOn M u B b).mpr ⟨hBb, by rw [hub, hYeq b]; exact hlt⟩
                rw [hnia] at hia; exact Bool.noConfusion hia
              · exact hge
            simp [hge]
        · intro hall
          apply subset_ext; intro b
          have h := hall b (List.mem_finRange b)
          cases hBb : B b
          · unfold iaSet isIA emptySet; simp [hBb]
          · simp only [hBb, Bool.not_true, Bool.false_or] at h
            have hub : u b = uB b := by simp [u, hBb]
            have hge : Y b uR ≤ (uB b).val := of_decide_eq_true h
            have hnia : isIA M u B b = false := by
              cases hi : isIA M u B b
              · rfl
              · exfalso
                have hlt := ((isIA_iff_lt_minOn M u B b).mp hi).2
                rw [hub, hYeq b] at hlt; omega
            exact hnia
      change (if iaSet M u B = emptySet then 1 else 0) = _
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h : iaSet M u B = emptySet
      · simp only [h, hiff.mp h, ↓reduceIte]
      · have h2 : (List.finRange n).all (fun b => !B b || decide (Y b uR ≤ (uB b).val)) ≠ true :=
          fun ht => h (hiff.mpr ht)
        simp only [h, h2, ↓reduceIte, Bool.false_eq_true]
    rw [sumNat_map_congr (fun uB _ => hpred uB)]
    rw [count_uB_prod B N (fun b => Y b uR) (fun b => minOn_le _ uR) (fun _ => false)]
    have hextr := prodNat_extract (List.nodup_finRange n) (List.mem_finRange b0)
      (fun b => if B b then (N + 1) - Y b uR else 1) ((N + 1) - Y b0 uR)
      (fun b => if B b then (if false = true then Y b uR else (N + 1) - Y b uR) else 1)
      (fun b _ => by
        by_cases hbe : b = b0
        · subst hbe; simp [hb0]
        · simp [hbe])
    rw [hextr]
    congr 1
    apply prodNat_map_congr; intro b _
    by_cases hbe : b = b0
    · subst hbe; simp
    · cases B b <;> simp [hbe]
  rw [hLHS_eq, hRHS_eq]
  -- Apply Harris-FKG on compl B to Y b0 (increasing) and Z (decreasing)
  have hYmono : IsMonoIncOn (compl B) (Y b0) := minOn_mono (hrepl_sub b0)
  have hZmono : IsMonoDecOn (compl B) Z := by
    intro u v huv
    apply prodNat_map_le
    intro b _
    cases B b && !decide (b = b0)
    · exact Nat.le_refl 1
    · have hle := minOn_mono (hrepl_sub b) u v huv
      change (N + 1) - minOn (replSet M B b) v ≤ (N + 1) - minOn (replSet M B b) u
      omega
  have hfkg := harris_fkg_on (compl B) N (Y b0) Z hYmono hZmono
  have hRge := replSet_card_ge M hcog hB hb0
  have hsumY := sum_minOn_bound (compl B) (replSet M B b0) N (hrepl_sub b0)
  have hcY : c * sumNat ((allTuplesOn (compl B) N).map (Y b0)) ≤ (N + 1) ^ (card (compl B) + 1) :=
    Nat.le_trans (Nat.mul_le_mul_right _ hRge) hsumY
  -- Combine: c * (N+1)^m * sum(Y*Z) ≤ c * sum(Y) * sum(Z) ≤ (N+1)^(m+1) * sum(Z)
  have hcomb :
      (N + 1) ^ card (compl B) * (c * sumNat ((allTuplesOn (compl B) N).map (fun uR => Y b0 uR * Z uR))) ≤
      (N + 1) ^ card (compl B) * ((N + 1) * sumNat ((allTuplesOn (compl B) N).map Z)) := by
    calc
      (N + 1) ^ card (compl B) * (c * sumNat ((allTuplesOn (compl B) N).map (fun uR => Y b0 uR * Z uR)))
        = c * ((N + 1) ^ card (compl B) * sumNat ((allTuplesOn (compl B) N).map (fun uR => Y b0 uR * Z uR))) := by grind
      _ ≤ c * (sumNat ((allTuplesOn (compl B) N).map (Y b0)) * sumNat ((allTuplesOn (compl B) N).map Z)) :=
          Nat.mul_le_mul_left c hfkg
      _ = (c * sumNat ((allTuplesOn (compl B) N).map (Y b0))) * sumNat ((allTuplesOn (compl B) N).map Z) := by grind
      _ ≤ (N + 1) ^ (card (compl B) + 1) * sumNat ((allTuplesOn (compl B) N).map Z) :=
          Nat.mul_le_mul_right _ hcY
      _ = (N + 1) ^ card (compl B) * ((N + 1) * sumNat ((allTuplesOn (compl B) N).map Z)) := by
          rw [Nat.pow_succ]; grind
  have hpow_pos : 0 < (N + 1) ^ card (compl B) := Nat.pow_pos (Nat.succ_pos N)
  have hcancel :
      c * sumNat ((allTuplesOn (compl B) N).map (fun uR => Y b0 uR * Z uR)) ≤
      (N + 1) * sumNat ((allTuplesOn (compl B) N).map Z) :=
    Nat.le_of_mul_le_mul_left hcomb hpow_pos
  -- Rewrite (N + 1) * sum Z = sum (Y * Z) + sum (((N + 1) - Y) * Z)
  have hdecomp :
      (N + 1) * sumNat ((allTuplesOn (compl B) N).map Z) =
      sumNat ((allTuplesOn (compl B) N).map (fun uR => Y b0 uR * Z uR)) +
      sumNat ((allTuplesOn (compl B) N).map (fun uR => ((N + 1) - Y b0 uR) * Z uR)) := by
    rw [← sumNat_map_mul_left, ← sumNat_map_add]
    apply sumNat_map_congr
    intro uR _
    have hle : Y b0 uR ≤ N + 1 := minOn_le _ uR
    rw [← Nat.add_mul]
    congr 1; omega
  rw [hdecomp] at hcancel
  have hcsplit : c * sumNat ((allTuplesOn (compl B) N).map (fun uR => Y b0 uR * Z uR)) =
      (c - 1) * sumNat ((allTuplesOn (compl B) N).map (fun uR => Y b0 uR * Z uR)) +
      sumNat ((allTuplesOn (compl B) N).map (fun uR => Y b0 uR * Z uR)) := by
    have hc1 : c = (c - 1) + 1 := by omega
    have h1 : c * sumNat ((allTuplesOn (compl B) N).map (fun uR => Y b0 uR * Z uR)) =
        ((c - 1) + 1) * sumNat ((allTuplesOn (compl B) N).map (fun uR => Y b0 uR * Z uR)) := by
      rw [← hc1]
    rw [h1, Nat.add_mul, Nat.one_mul]
  omega

/-- Decidable injectivity predicate on `u : Fin n → Fin (N + 1)`. -/
def isInjB {n N : Nat} (u : Fin n → Fin (N + 1)) : Bool :=
  (List.finRange n).all (fun i =>
    (List.finRange n).all (fun j => decide (i = j) || !decide (u i = u j)))

theorem isInjB_iff {n N : Nat} (u : Fin n → Fin (N + 1)) :
    isInjB u = true ↔ ∀ x y : Fin n, u x = u y → x = y := by
  unfold isInjB
  rw [List.all_eq_true]
  constructor
  · intro h x y hxy
    have h1 := List.all_eq_true.mp (h x (List.mem_finRange x)) y (List.mem_finRange y)
    rcases (Bool.or_eq_true _ _).mp h1 with heq | hne
    · exact of_decide_eq_true heq
    · simp [hxy] at hne
  · intro h x _
    rw [List.all_eq_true]
    intro y _
    by_cases hxy : x = y
    · simp [hxy]
    · have hne : u x ≠ u y := fun heq => hxy (h x y heq)
      simp [hxy, hne]

/-- Exact count of tuples with `u i = u j` (`i ≠ j`) is `(N + 1)^(n - 1)`. -/
theorem count_eq_pair {n N : Nat} {i j : Fin n} (hne : i ≠ j) :
    sumNat ((allTuplesOn fullSet N).map (fun u => if u i = u j then 1 else 0)) =
      (N + 1) ^ (n - 1) := by
  rw [sumNat_allTuples_split (sing i) N]
  have hinner : ∀ uR : Fin n → Fin (N + 1),
      sumNat ((allTuplesOn (sing i) N).map (fun uB =>
        if (if sing i i then uB i else uR i) = (if sing i j then uB j else uR j) then 1 else 0)) = 1 := by
    intro uR
    have hsii : sing i i = true := by simp [sing]
    have hsij : sing i j = false := by unfold sing; simp [hne.symm]
    -- Use count_uB_prod? Even simpler: prove by induction on n that evaluating at i gives each Fin (N+1) once!
    have hcount_sing : ∀ {m : Nat} (k : Fin m) (target : Fin (N + 1)),
        sumNat ((allTuplesOn (sing k) N).map (fun uB => if uB k = target then 1 else 0)) = 1 := by
      intro m
      induction m with
      | zero => intro k; exact k.elim0
      | succ m ihm =>
        intro k target
        unfold allTuplesOn
        match k with
        | ⟨0, _⟩ =>
          have h0 : sing (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ⟨0, Nat.zero_lt_succ m⟩ = true := by simp [sing]
          have htail : tailSubset (sing (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1))) = emptySet := by
            funext x; unfold tailSubset sing emptySet; simp [Fin.ext_iff]
          simp only [h0, ↓reduceIte, htail]
          rw [sumNat_flatMap]
          have hlen_emp : (allTuplesOn (emptySet (n := m)) N).length = 1 := by
            rw [allTuplesOn_length, card_empty]; rfl
          have hstep : ∀ a : Fin (N + 1),
              sumNat (((allTuplesOn (emptySet (n := m)) N).map (consTuple a)).map
                (fun uB => if uB ⟨0, Nat.zero_lt_succ m⟩ = target then 1 else 0)) =
              if a = target then 1 else 0 := by
            intro a
            rw [List.map_map]
            have hc : sumNat ((allTuplesOn (emptySet (n := m)) N).map
                ((fun uB => if uB ⟨0, Nat.zero_lt_succ m⟩ = target then 1 else 0) ∘ consTuple a)) =
                sumNat ((allTuplesOn (emptySet (n := m)) N).map (fun _ => if a = target then 1 else 0)) := by
              apply sumNat_map_congr; intro r _; rfl
            rw [hc, sumNat_map_const, hlen_emp, Nat.one_mul]
          rw [sumNat_map_congr (fun a _ => hstep a)]
          have hcp : sumNat ((List.finRange (N + 1)).map (fun a => if a = target then 1 else 0)) =
              (List.finRange (N + 1)).countP (fun a => decide (a = target)) := by
            rw [← sumNat_map_ite_eq_countP]
            apply sumNat_map_congr; intro a _; by_cases h : a = target <;> simp [h]
          rw [hcp]
          exact countP_eq_of_unique_witness (List.nodup_finRange (N + 1)) _ target (List.mem_finRange target)
            (by simp) (fun a _ ha => of_decide_eq_true ha)
        | ⟨k' + 1, hk⟩ =>
          have h0 : sing (⟨k' + 1, hk⟩ : Fin (m + 1)) ⟨0, Nat.zero_lt_succ m⟩ = false := by
            unfold sing; simp [Fin.ext_iff]
          have htail : tailSubset (sing (⟨k' + 1, hk⟩ : Fin (m + 1))) = sing ⟨k', Nat.lt_of_succ_lt_succ hk⟩ := by
            funext x; unfold tailSubset sing; simp [Fin.ext_iff]
          simp only [h0, Bool.false_eq_true, ↓reduceIte, htail, List.map_map]
          exact ihm ⟨k', Nat.lt_of_succ_lt_succ hk⟩ target
    have hcongr :
        sumNat ((allTuplesOn (sing i) N).map (fun uB =>
          if (if sing i i then uB i else uR i) = (if sing i j then uB j else uR j) then 1 else 0)) =
        sumNat ((allTuplesOn (sing i) N).map (fun uB => if uB i = uR j then 1 else 0)) := by
      apply sumNat_map_congr; intro uB _; simp [hsii, hsij]
    rw [hcongr]
    exact hcount_sing i (uR j)
  rw [sumNat_map_congr (fun uR _ => hinner uR), sumNat_map_const, allTuplesOn_length, Nat.mul_one]
  congr 1
  have hc := card_compl (sing i)
  rw [card_sing] at hc
  omega

/-- Upper bound on the number of non-injective tuples in `allTuplesOn fullSet N`. -/
theorem count_noninj_le {n : Nat} (N : Nat) :
    sumNat ((allTuplesOn (fullSet (n := n)) N).map (fun u => if isInjB u = false then 1 else 0)) ≤
      n * n * (N + 1) ^ (n - 1) := by
  -- For every u, (if isInjB u = false then 1 else 0) ≤ ∑_{i, j} (if i ≠ j ∧ u i = u j then 1 else 0)
  have hpoint : ∀ u : Fin n → Fin (N + 1),
      (if isInjB u = false then 1 else 0) ≤
      sumNat ((List.finRange n).map (fun i =>
        sumNat ((List.finRange n).map (fun j => if i ≠ j ∧ u i = u j then 1 else 0)))) := by
    intro u
    cases hinj : isInjB u
    · simp only [↓reduceIte]
      have hnot : ¬ ∀ x y : Fin n, u x = u y → x = y := by
        intro h; have := (isInjB_iff u).mpr h; rw [hinj] at this; exact Bool.noConfusion this
      have hex : ∃ i j : Fin n, i ≠ j ∧ u i = u j := by
        have aux : ∀ l1 : List (Fin n),
            (∃ i, i ∈ l1 ∧ ∃ j, j ∈ List.finRange n ∧ i ≠ j ∧ u i = u j) ∨
            (∀ i, i ∈ l1 → ∀ j, j ∈ List.finRange n → u i = u j → i = j) := by
          intro l1
          induction l1 with
          | nil => exact Or.inr (fun _ h => by simp at h)
          | cons a r ih =>
            rcases ih with ⟨i, hi, hrest⟩ | hall
            · exact Or.inl ⟨i, List.mem_cons_of_mem a hi, hrest⟩
            · have aux2 : ∀ l2 : List (Fin n),
                  (∃ j, j ∈ l2 ∧ a ≠ j ∧ u a = u j) ∨
                  (∀ j, j ∈ l2 → u a = u j → a = j) := by
                intro l2
                induction l2 with
                | nil => exact Or.inr (fun _ h => by simp at h)
                | cons b r2 ih2 =>
                  rcases ih2 with ⟨j, hj, h1, h2⟩ | hall2
                  · exact Or.inl ⟨j, List.mem_cons_of_mem b hj, h1, h2⟩
                  · by_cases hab : a = b
                    · exact Or.inr (fun j hj huj => by
                        rw [List.mem_cons] at hj; rcases hj with rfl | hr2
                        · exact hab
                        · exact hall2 j hr2 huj)
                    · by_cases huab : u a = u b
                      · exact Or.inl ⟨b, List.mem_cons_self, hab, huab⟩
                      · exact Or.inr (fun j hj huj => by
                          rw [List.mem_cons] at hj; rcases hj with rfl | hr2
                          · exact absurd huj huab
                          · exact hall2 j hr2 huj)
              rcases aux2 (List.finRange n) with ⟨j, hj, h1, h2⟩ | hall2
              · exact Or.inl ⟨a, List.mem_cons_self, j, hj, h1, h2⟩
              · exact Or.inr (fun i hi j hj huij => by
                  rw [List.mem_cons] at hi; rcases hi with rfl | hr
                  · exact hall2 j hj huij
                  · exact hall i hr j hj huij)
        rcases aux (List.finRange n) with ⟨i, _, j, _, h1, h2⟩ | hall
        · exact ⟨i, j, h1, h2⟩
        · exfalso; exact hnot (fun x y hxy => hall x (List.mem_finRange x) y (List.mem_finRange y) hxy)
      obtain ⟨i0, j0, hne, heq⟩ := hex
      have hge1 : ∀ {α : Type} (l : List α) (f : α → Nat) (a : α), a ∈ l → 1 ≤ f a → 1 ≤ sumNat (l.map f) := by
        intro α l f a ha hfa
        induction l with
        | nil => simp at ha
        | cons x r ih =>
          simp only [List.map_cons, sumNat_cons]
          rw [List.mem_cons] at ha
          rcases ha with rfl | hr
          · omega
          · have := ih hr; omega
      apply hge1 (List.finRange n) _ i0 (List.mem_finRange i0)
      apply hge1 (List.finRange n) _ j0 (List.mem_finRange j0)
      simp [hne, heq]
    · simp
  have h1 := sumNat_map_le (l := allTuplesOn (fullSet (n := n)) N) (fun u _ => hpoint u)
  rw [sumNat_swap] at h1
  have h2 :
      sumNat ((List.finRange n).map (fun i =>
        sumNat ((allTuplesOn (fullSet (n := n)) N).map (fun u =>
          sumNat ((List.finRange n).map (fun j => if i ≠ j ∧ u i = u j then 1 else 0)))))) ≤
      sumNat ((List.finRange n).map (fun _ => n * (N + 1) ^ (n - 1))) := by
    apply sumNat_map_le
    intro i _
    rw [sumNat_swap]
    have h3 :
        sumNat ((List.finRange n).map (fun j =>
          sumNat ((allTuplesOn (fullSet (n := n)) N).map (fun u => if i ≠ j ∧ u i = u j then 1 else 0)))) ≤
        sumNat ((List.finRange n).map (fun _ => (N + 1) ^ (n - 1))) := by
      apply sumNat_map_le
      intro j _
      by_cases hne : i ≠ j
      · have hcongr :
            sumNat ((allTuplesOn (fullSet (n := n)) N).map (fun u => if i ≠ j ∧ u i = u j then 1 else 0)) =
            sumNat ((allTuplesOn (fullSet (n := n)) N).map (fun u => if u i = u j then 1 else 0)) := by
          apply sumNat_map_congr; intro u _; by_cases h : u i = u j <;> simp [hne, h]
        rw [hcongr, count_eq_pair hne]; exact Nat.le_refl _
      · have h0 :
            sumNat ((allTuplesOn (fullSet (n := n)) N).map (fun u => if i ≠ j ∧ u i = u j then 1 else 0)) =
            sumNat ((allTuplesOn (fullSet (n := n)) N).map (fun _ => 0)) := by
          apply sumNat_map_congr; intro u _; simp [hne]
        rw [h0, sumNat_map_const, Nat.mul_zero]; exact Nat.zero_le _
    rw [sumNat_map_const, List.length_finRange] at h3
    exact h3
  rw [sumNat_map_const, List.length_finRange] at h2
  rw [Nat.mul_assoc]
  exact Nat.le_trans h1 h2

/-- **Theorem 5.2 (Eq. 4)**: Sharp cogirth activity bound
    `(c - 1) * h_{r - 1}(M) ≤ r * h_r(M)` for every finite matroid `M` of rank `r ≥ 1`
    with cogirth `c ≥ 2`. -/
theorem harris_cogirth_bound {n : Nat} (M : FinMatroid n) {c : Nat}
    (hr : 1 ≤ M.rank) (hc : 2 ≤ c) (hcog : CogirthGe M c) :
    ((c - 1 : Nat) : Int) * M.hCoeff (M.rank - 1) ≤ (M.rank : Int) * M.hCoeff M.rank := by
  have hn_pos : 1 ≤ n := by
    have := M.rk_le_card fullSet
    have hcf : card (fullSet (n := n)) = n := by
      unfold card fullSet; simp
    unfold FinMatroid.rank at hr this; omega
  -- Step 1: For any N, prove the global grid inequality
  have hgrid : ∀ N : Nat,
      (c - 1) * sumNat ((allTuplesOn fullSet N).map (fun u =>
        (allBases M).countP (fun B => decide (iaCount M u B = 1)))) ≤
      M.rank * sumNat ((allTuplesOn fullSet N).map (fun u =>
        (allBases M).countP (fun B => decide (iaCount M u B = 0)))) := by
    intro N
    -- Convert countP over allBases M into sum over allBases M and swap with u
    have hconv : ∀ (k : Nat),
        sumNat ((allTuplesOn fullSet N).map (fun u =>
          (allBases M).countP (fun B => decide (iaCount M u B = k)))) =
        sumNat ((allBases M).map (fun B =>
          sumNat ((allTuplesOn fullSet N).map (fun u => if iaCount M u B = k then 1 else 0)))) := by
      intro k
      have h1 : ∀ u : Fin n → Fin (N + 1),
          (allBases M).countP (fun B => decide (iaCount M u B = k)) =
          sumNat ((allBases M).map (fun B => if iaCount M u B = k then 1 else 0)) := by
        intro u
        rw [← sumNat_map_ite_eq_countP]
        apply sumNat_map_congr; intro B _; by_cases h : iaCount M u B = k <;> simp [h]
      rw [sumNat_map_congr (fun u _ => h1 u), sumNat_swap]
    rw [hconv 1, hconv 0, ← sumNat_map_mul_left, ← sumNat_map_mul_left]
    apply sumNat_map_le
    intro B hBm
    have hB := (mem_allBases M B).mp hBm
    -- Express (iaCount M u B = 1) as ∑_{b ∈ B} (iaSet M u B = sing b)
    have h1_split : ∀ u : Fin n → Fin (N + 1),
        (if iaCount M u B = 1 then 1 else 0) =
        sumNat (((List.finRange n).filter B).map (fun b0 => if iaSet M u B = sing b0 then 1 else 0)) := by
      intro u
      have hia_sub : sub (iaSet M u B) B := fun b hb => ((Bool.and_eq_true _ _).mp hb).1
      by_cases h1 : iaCount M u B = 1
      · simp only [h1, ↓reduceIte]
        have hpos : card (emptySet (n := n)) < card (iaSet M u B) := by rw [card_empty]; unfold iaCount at h1; omega
        obtain ⟨b0, hia0, _⟩ := exists_mem_sdiff_of_card_lt hpos
        have hb0B : B b0 = true := hia_sub b0 hia0
        have heq_sing : iaSet M u B = sing b0 := by
          have hsub : sub (sing b0) (iaSet M u B) := by
            intro x hx; have := of_decide_eq_true hx; subst this; exact hia0
          exact (eq_of_sub_of_card_eq hsub (by rw [card_sing]; exact h1.symm)).symm
        rw [heq_sing]
        have hcp : sumNat (((List.finRange n).filter B).map (fun b => if sing b0 = sing b then 1 else 0)) =
            ((List.finRange n).filter B).countP (fun b => decide (sing b0 = sing b)) := by
          rw [← sumNat_map_ite_eq_countP]
          apply sumNat_map_congr; intro b _; by_cases h : sing b0 = sing b <;> simp [h]
        rw [hcp]
        symm
        apply countP_eq_of_unique_witness (nodup_filter (List.nodup_finRange n) B) _ b0
          (List.mem_filter.mpr ⟨List.mem_finRange b0, hb0B⟩) (by simp)
        intro b _ hsb
        have hs := of_decide_eq_true hsb
        have hval := congrFun hs b0
        simp [sing] at hval
        exact hval.symm
      · simp only [h1, ↓reduceIte]
        symm
        have h0 : sumNat (((List.finRange n).filter B).map (fun b0 => if iaSet M u B = sing b0 then 1 else 0)) =
            sumNat (((List.finRange n).filter B).map (fun _ => 0)) := by
          apply sumNat_map_congr; intro b0 _
          have hne : iaSet M u B ≠ sing b0 := by
            intro heq; apply h1; unfold iaCount; rw [heq, card_sing]
          simp [hne]
        rw [h0, sumNat_map_const, Nat.mul_zero]
    have h0_eq : ∀ u : Fin n → Fin (N + 1),
        (if iaCount M u B = 0 then 1 else 0) = (if iaSet M u B = emptySet then 1 else 0) := by
      intro u
      by_cases h : iaCount M u B = 0
      · have he := card_eq_zero_iff.mp h; simp [h, he]
      · have hne : iaSet M u B ≠ emptySet := fun he => h (by unfold iaCount; rw [he, card_empty])
        simp [h, hne]
    rw [sumNat_map_congr (fun u _ => h1_split u), sumNat_swap, ← sumNat_map_mul_left]
    rw [sumNat_map_congr (fun u _ => h0_eq u)]
    have hlenB : ((List.finRange n).filter B).length = M.rank := by
      rw [← countP_eq_length_filter]; exact hB.2
    have hle_sum :
        sumNat (((List.finRange n).filter B).map (fun b0 =>
          (c - 1) * sumNat ((allTuplesOn fullSet N).map (fun u => if iaSet M u B = sing b0 then 1 else 0)))) ≤
        sumNat (((List.finRange n).filter B).map (fun _ =>
          sumNat ((allTuplesOn fullSet N).map (fun u => if iaSet M u B = emptySet then 1 else 0)))) := by
      apply sumNat_map_le
      intro b0 hb0
      exact basis_elem_harris_grid M hc hcog hB (List.mem_filter.mp hb0).2 N
    rw [sumNat_map_const, hlenB] at hle_sum
    exact hle_sum
  -- Step 2: Instantiate N sufficiently large so injective tuples dominate non-injective ties!
  let h1Nat : Nat := (M.hCoeff (M.rank - 1)).toNat
  let h0Nat : Nat := (M.hCoeff M.rank).toNat
  have hh1_nn := hCoeff_nonneg M (M.rank - 1)
  have hh0_nn := hCoeff_nonneg M M.rank
  have hh1_eq : (h1Nat : Int) = M.hCoeff (M.rank - 1) := by omega
  have hh0_eq : (h0Nat : Int) = M.hCoeff M.rank := by omega
  suffices hnat : (c - 1) * h1Nat ≤ M.rank * h0Nat by
    rw [← hh1_eq, ← hh0_eq, ← Int.natCast_mul, ← Int.natCast_mul]
    exact Int.ofNat_le.mpr hnat
  -- Choose N := n * n + M.rank * (allBases M).length * (n * n)
  let N : Nat := n * n + M.rank * (allBases M).length * (n * n)
  let IN : Nat := sumNat ((allTuplesOn (fullSet (n := n)) N).map (fun u => if isInjB u = true then 1 else 0))
  let TN : Nat := sumNat ((allTuplesOn (fullSet (n := n)) N).map (fun u => if isInjB u = false then 1 else 0))
  have hIT : IN + TN = (N + 1) ^ n := by
    rw [← sumNat_map_add]
    have h1 : sumNat ((allTuplesOn (fullSet (n := n)) N).map (fun u =>
        (if isInjB u = true then 1 else 0) + (if isInjB u = false then 1 else 0))) =
        sumNat ((allTuplesOn (fullSet (n := n)) N).map (fun _ => 1)) := by
      apply sumNat_map_congr; intro u _; cases isInjB u <;> rfl
    have hcf : card (fullSet (n := n)) = n := by
      unfold card fullSet; simp
    rw [h1, sumNat_map_const, allTuplesOn_length, hcf, Nat.mul_one]
  have hTN_le : TN ≤ n * n * (N + 1) ^ (n - 1) := count_noninj_le N
  -- Lower bound on LHS of hgrid N using injective u
  have hLHS_ge :
      h1Nat * IN ≤ sumNat ((allTuplesOn (fullSet (n := n)) N).map (fun u =>
        (allBases M).countP (fun B => decide (iaCount M u B = 1)))) := by
    rw [← sumNat_map_mul_left]
    apply sumNat_map_le
    intro u _
    cases hinj : isInjB u
    · simp
    · simp only [↓reduceIte, Nat.mul_one]
      have hbj := hCoeff_eq_iaCount M ((isInjB_iff u).mp hinj) (show M.rank - 1 ≤ M.rank by omega)
      have hsub1 : M.rank - (M.rank - 1) = 1 := by omega
      rw [hsub1] at hbj
      have : (h1Nat : Int) = ((allBases M).countP (fun B => decide (iaCount M u B = 1)) : Int) := by
        rw [hh1_eq, hbj]
      have := Int.ofNat.inj this
      omega
  -- Upper bound on RHS of hgrid N splitting into injective u and non-injective u
  have hRHS_le :
      sumNat ((allTuplesOn (fullSet (n := n)) N).map (fun u =>
        (allBases M).countP (fun B => decide (iaCount M u B = 0)))) ≤
      h0Nat * IN + (allBases M).length * TN := by
    rw [← sumNat_map_mul_left, ← sumNat_map_mul_left, ← sumNat_map_add]
    apply sumNat_map_le
    intro u _
    cases hinj : isInjB u
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
      exact List.countP_le_length
    · simp only [Bool.true_eq_false, ↓reduceIte, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      have hbj := hCoeff_eq_iaCount M ((isInjB_iff u).mp hinj) (Nat.le_refl M.rank)
      rw [Nat.sub_self] at hbj
      have : (h0Nat : Int) = ((allBases M).countP (fun B => decide (iaCount M u B = 0)) : Int) := by
        rw [hh0_eq, hbj]
      have := Int.ofNat.inj this
      omega
  have hgN := hgrid N
  have hmain : (c - 1) * h1Nat * IN ≤ M.rank * h0Nat * IN + M.rank * (allBases M).length * TN := by
    have h1 := Nat.mul_le_mul_left (c - 1) hLHS_ge
    have h2 := Nat.mul_le_mul_left M.rank hRHS_le
    rw [Nat.mul_add] at h2
    have := Nat.le_trans (Nat.le_trans h1 hgN) h2
    grind
  -- If (c - 1) * h1Nat ≥ M.rank * h0Nat + 1, derive IN ≤ M.rank * |allBases M| * TN, contradiction!
  by_cases hok : (c - 1) * h1Nat ≤ M.rank * h0Nat
  · exact hok
  · exfalso
    have hgt : M.rank * h0Nat < (c - 1) * h1Nat := by omega
    have h1 : (M.rank * h0Nat + 1) * IN ≤ (c - 1) * h1Nat * IN :=
      Nat.mul_le_mul_right IN hgt
    rw [Nat.add_mul, Nat.one_mul] at h1
    have hIN_le : IN ≤ M.rank * (allBases M).length * TN := by omega
    have hpow_split : (N + 1) ^ n = (N + 1) * (N + 1) ^ (n - 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      have h1 : (N + 1) ^ n = (N + 1) ^ ((n - 1) + 1) := by rw [← hn1]
      rw [h1, Nat.pow_succ, Nat.mul_comm]
    have hpow_pos : 0 < (N + 1) ^ (n - 1) := Nat.pow_pos (Nat.succ_pos N)
    -- IN + TN = (N + 1) * (N + 1)^(n - 1)
    -- TN ≤ n*n * (N + 1)^(n - 1)
    -- IN ≤ M.rank * |allBases M| * n*n * (N + 1)^(n - 1)
    -- So (N + 1) * (N + 1)^(n - 1) ≤ (n*n + M.rank * |allBases M| * n*n) * (N + 1)^(n - 1) = N * (N + 1)^(n - 1), impossible!
    have hIN_le2 : IN ≤ M.rank * (allBases M).length * (n * n) * (N + 1) ^ (n - 1) := by
      have := Nat.mul_le_mul_left (M.rank * (allBases M).length) hTN_le
      grind
    have hsum_bound : (N + 1) * (N + 1) ^ (n - 1) ≤ N * (N + 1) ^ (n - 1) := by
      have hsum_eq : (n * n + M.rank * (allBases M).length * (n * n)) * (N + 1) ^ (n - 1) =
          N * (N + 1) ^ (n - 1) := rfl
      rw [← hpow_split, ← hIT]
      have : n * n * (N + 1) ^ (n - 1) + M.rank * (allBases M).length * (n * n) * (N + 1) ^ (n - 1) =
          N * (N + 1) ^ (n - 1) := by
        rw [← Nat.add_mul]
      omega
    have hcontra : N + 1 ≤ N := Nat.le_of_mul_le_mul_right hsum_bound hpow_pos
    omega

/-! ## Section 5: Universal Sign Bound (Eq. 5) & Contraction Nesting (Eq. 6) -/

/-- **Theorem 5.2 (Eq. 5)**: If `M` has rank `r ≥ 1`, `1 ≤ j ≤ r`, and `CogirthGe M (j + 1)`,
    then `g_j(M) ≥ 0`. -/
theorem gCoeff_nonneg_of_cogirth {n : Nat} (M : FinMatroid n) {j : Nat}
    (hr : 1 ≤ M.rank) (hj1 : 1 ≤ j) (hjr : j ≤ M.rank) (hcog : CogirthGe M (j + 1)) :
    0 ≤ M.gCoeff j := by
  have aux : ∀ r (M : FinMatroid n) (j : Nat),
      M.rank ≤ r → 1 ≤ M.rank → 1 ≤ j → j ≤ M.rank → CogirthGe M (j + 1) → 0 ≤ M.gCoeff j := by
    intro r
    induction r with
    | zero => intro M _ hle hr'; omega
    | succ r ih =>
      intro M j hle hr' hj1' hjr' hcog'
      by_cases htop : j = M.rank
      · subst htop
        have hhb := harris_cogirth_bound M hr' (by omega) hcog'
        have hsub : M.rank + 1 - 1 = M.rank := Nat.add_sub_cancel M.rank 1
        rw [hsub] at hhb
        have hpos : (0 : Int) < (M.rank : Int) := by omega
        have hle_h : M.hCoeff (M.rank - 1) ≤ M.hCoeff M.rank := by
          have : (M.rank : Int) * (M.hCoeff M.rank - M.hCoeff (M.rank - 1)) ≥ 0 := by
            rw [Int.mul_sub]; omega
          by_cases hok : M.hCoeff (M.rank - 1) ≤ M.hCoeff M.rank
          · exact hok
          · exfalso
            have hneg : M.hCoeff M.rank - M.hCoeff (M.rank - 1) ≤ -1 := by omega
            have hprod : (M.rank : Int) * (M.hCoeff M.rank - M.hCoeff (M.rank - 1)) ≤ - (M.rank : Int) := by
              have h1 : (M.rank : Int) * (M.hCoeff (M.rank - 1) - M.hCoeff M.rank) ≥ (M.rank : Int) * 1 :=
                Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
              grind
            omega
        have hgeq : M.gCoeff M.rank = M.hCoeff M.rank - M.hCoeff (M.rank - 1) := by
          cases hM : M.rank with
          | zero => omega
          | succ m => rfl
        omega
      · obtain ⟨e, hnl⟩ := exists_nonloop_of_rank_pos M (by omega)
        have hdec := circuit_decomp_g M hnl j
        have hrc : (contractElem M e).rank + 1 = M.rank := contractElem_rank_of_not_loop M hnl
        have h1 : 0 ≤ (contractElem M e).gCoeff j :=
          ih (contractElem M e) j (by omega) (by omega) hj1' (by omega) (cogirthGe_contractElem hcog' e)
        have h2 : 0 ≤ sumInt ((circuitsThrough M e).map (fun C =>
            if card C - 1 ≤ j then (contractSub M C).gCoeff (j - (card C - 1)) else 0)) := by
          apply sumInt_map_nonneg
          intro C hCm
          obtain ⟨hCc, hCe⟩ := (mem_circuitsThrough M e C).mp hCm
          by_cases hcle : card C - 1 ≤ j
          · simp only [hcle, ↓reduceIte]
            have hge2 := circuit_card_ge_two_of_nonloop M hnl hCc hCe
            have hrankC := contractSub_circuit_rank M hCc
            by_cases hj0 : j - (card C - 1) = 0
            · rw [hj0, gCoeff_zero]; omega
            · apply ih (contractSub M C) (j - (card C - 1)) (by omega) (by omega) (by omega) (by omega)
              exact cogirthGe_mono (by omega) (cogirthGe_contractSub hcog' C)
          · simp [hcle]
        omega
  exact aux M.rank M j (Nat.le_refl _) hr hj1 hjr hcog

/-- **Theorem 5.2 (Eq. 6)**: Universal contraction nesting
    `c*(M) ≥ j → g_j(M / e) ≤ g_j(M)` for `0 ≤ j < r` and nonloop `e`. -/
theorem gCoeff_contractElem_le_of_cogirth {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hnl : ¬ IsLoop M e) {j : Nat} (hjr : j < M.rank) (hcog : CogirthGe M j) :
    (contractElem M e).gCoeff j ≤ M.gCoeff j := by
  have hdec := circuit_decomp_g M hnl j
  have hnn : 0 ≤ sumInt ((circuitsThrough M e).map (fun C =>
      if card C - 1 ≤ j then (contractSub M C).gCoeff (j - (card C - 1)) else 0)) := by
    apply sumInt_map_nonneg
    intro C hCm
    obtain ⟨hCc, hCe⟩ := (mem_circuitsThrough M e C).mp hCm
    by_cases hcle : card C - 1 ≤ j
    · simp only [hcle, ↓reduceIte]
      have hge2 := circuit_card_ge_two_of_nonloop M hnl hCc hCe
      have hrankC := contractSub_circuit_rank M hCc
      by_cases hj0 : j - (card C - 1) = 0
      · rw [hj0, gCoeff_zero]; omega
      · apply gCoeff_nonneg_of_cogirth (contractSub M C) (by omega) (by omega) (by omega)
        exact cogirthGe_mono (by omega) (cogirthGe_contractSub hcog C)
    · simp [hcle]
  omega

/-- Parallel-free variant of Eq. (6): for parallel-free `M`, `j ≥ 2`, `j < r`,
    `CogirthGe M (j - 1)` already implies `g_j(M / e) ≤ g_j(M)`. -/
theorem gCoeff_contractElem_le_of_parallelFree_cogirth {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hpf : IsParallelFree M) (hnl : ¬ IsLoop M e) {j : Nat}
    (hj2 : 2 ≤ j) (hjr : j < M.rank) (hcog : CogirthGe M (j - 1)) :
    (contractElem M e).gCoeff j ≤ M.gCoeff j := by
  have hdec := circuit_decomp_g M hnl j
  have hnn : 0 ≤ sumInt ((circuitsThrough M e).map (fun C =>
      if card C - 1 ≤ j then (contractSub M C).gCoeff (j - (card C - 1)) else 0)) := by
    apply sumInt_map_nonneg
    intro C hCm
    obtain ⟨hCc, hCe⟩ := (mem_circuitsThrough M e C).mp hCm
    -- Every circuit through nonloop e in a parallel-free matroid has size ≥ 3!
    have hge3 : 3 ≤ card C := by
      have hge2 := circuit_card_ge_two_of_nonloop M hnl hCc hCe
      by_cases h2 : card C = 2
      · exfalso
        have hcer : card (erase C e) = 1 := by have := card_erase_of_true hCe; omega
        obtain ⟨f, hfC, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase C e) (by rw [card_empty]; omega)
        have hfe : f ≠ e := by unfold erase at hfC; intro h; subst h; simp at hfC
        have hCf : C f = true := erase_sub C e f hfC
        have hCeq : C = union (sing e) (sing f) := by
          have hsub : sub (union (sing e) (sing f)) C := by
            intro x hx; unfold union sing at hx
            rcases (Bool.or_eq_true _ _).mp hx with h1 | h2'
            · have := of_decide_eq_true h1; subst this; exact hCe
            · have := of_decide_eq_true h2'; subst this; exact hCf
          have hcu : card (union (sing e) (sing f)) = 2 := by
            have hu : union (sing e) (sing f) = ins e (sing f) := by
              apply subset_ext; intro x; simp [union, sing, ins]
            rw [hu, card_ins_of_false (by unfold sing; simp [hfe.symm]), card_sing]
          exact (eq_of_sub_of_card_eq hsub (by omega)).symm
        have hnlf : ¬ IsLoop M f := by
          intro hlf
          have hind := (isIndep_iff M (erase C e)).mp (hCc.2 e hCe)
          have hsub : sub (sing f) (erase C e) := by
            intro x hx; have := of_decide_eq_true hx; subst this; exact hfC
          have hindf := (isIndep_iff M (sing f)).mp (indep_subset M (hCc.2 e hCe) hsub)
          rw [card_sing, hlf] at hindf; omega
        have hrk2 := hpf e f hnl hnlf hfe.symm
        have hrkC := circuit_rk hCc
        rw [h2, hCeq, hrk2] at hrkC
        omega
      · omega
    by_cases hcle : card C - 1 ≤ j
    · simp only [hcle, ↓reduceIte]
      have hrankC := contractSub_circuit_rank M hCc
      by_cases hj0 : j - (card C - 1) = 0
      · rw [hj0, gCoeff_zero]; omega
      · apply gCoeff_nonneg_of_cogirth (contractSub M C) (by omega) (by omega) (by omega)
        exact cogirthGe_mono (by omega) (cogirthGe_contractSub hcog C)
    · simp [hcle]
  omega

end StanleyRank5.CircuitAndSign
