import StanleyRank5.Core
import StanleyRank5.Macaulay
import StanleyRank5.Colex
import StanleyRank5.MatroidBasic
import StanleyRank5.NestedColex
import StanleyRank5.CircuitAndSign
import StanleyRank5.CogirthSix

/-!
# StanleyRank5.Rank4Lemma

Section 6 of the paper (Macaulay shadow arithmetic, low-rank sign and growth bounds,
and Lemma 6.2 — the Rank-Four `O`-Sequence Lemma), together with simplification
construction (`simplification_exists`) and a unified flat-defect Macaulay bound
covering ranks 3, 4, and triangle-free rank 5 simultaneously.

Zero Mathlib, zero external packages, pure constructive arithmetic.
-/

namespace StanleyRank5.Rank4Lemma

open StanleyRank5.SpecGate
open StanleyRank5.Macaulay
open StanleyRank5.Colex
open StanleyRank5.MatroidBasic
open StanleyRank5.NestedColex
open StanleyRank5.CircuitAndSign
open StanleyRank5.CogirthSix

/-! ## Section 1: `gCoeff` algebra, nonloop-bijection invariance, and Simplification -/

theorem restrictSub_rk {n : Nat} (M : FinMatroid n) (T A : Subset n) :
    (restrictSub M T).rk A = M.rk (inter A T) := rfl

theorem binom_zero_right (x : Nat) : binom x 0 = 1 := by
  cases x <;> rfl

theorem exists_circuit_of_dep {n : Nat} (M : FinMatroid n) (A : Subset n)
    (hdep : M.isIndep A = false) :
    ∃ C : Subset n, sub C A ∧ IsCircuit M C := by
  have aux : ∀ k (S : Subset n), card S ≤ k → M.isIndep S = false →
      ∃ C : Subset n, sub C S ∧ IsCircuit M C := by
    intro k
    induction k with
    | zero =>
      intro S hk hS
      have h0 := card_eq_zero_iff.mp (Nat.le_zero.mp hk)
      rw [h0, indep_empty M] at hS; exact Bool.noConfusion hS
    | succ k ih =>
      intro S hk hS
      by_cases hall : ∀ x : Fin n, S x = true → M.isIndep (erase S x) = true
      · exact ⟨S, sub_refl S, hS, hall⟩
      · cases hex : (List.finRange n).any (fun x => S x && !M.isIndep (erase S x))
        · exfalso; apply hall; intro x hx
          cases hi : M.isIndep (erase S x)
          · exfalso
            have ht : (List.finRange n).any (fun x => S x && !M.isIndep (erase S x)) = true := by
              rw [List.any_eq_true]; exact ⟨x, List.mem_finRange x, by simp [hx, hi]⟩
            rw [hex] at ht; exact Bool.noConfusion ht
          · rfl
        · rw [List.any_eq_true] at hex
          obtain ⟨x, _, hxc⟩ := hex
          have ⟨hxS, hdep'⟩ := (Bool.and_eq_true _ _).mp hxc
          have hcer := card_erase_of_true hxS
          obtain ⟨C, hCsub, hCcirc⟩ := ih (erase S x) (by omega) (eq_false_of_not_eq_true hdep')
          exact ⟨C, sub_trans hCsub (erase_sub S x), hCcirc⟩
  exact aux (card A) A (Nat.le_refl _) hdep

theorem gCoeff_del_contract {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hnl : ¬ IsLoop M e) (hnc : ¬ IsColoop M e) (j : Nat) :
    M.gCoeff j =
      (deleteElem M e).gCoeff j + (if 1 ≤ j then (contractElem M e).gCoeff (j - 1) else 0) := by
  cases j with
  | zero =>
    simp only [FinMatroid.gCoeff]
    rw [hCoeff_zero M, hCoeff_zero (deleteElem M e)]
    simp
  | succ k =>
    cases k with
    | zero =>
      simp only [FinMatroid.gCoeff]
      rw [hCoeff_del_contract M hnl hnc 1, hCoeff_zero M, hCoeff_zero (deleteElem M e)]
      simp; omega
    | succ k' =>
      simp only [FinMatroid.gCoeff]
      rw [hCoeff_del_contract M hnl hnc (k' + 2), hCoeff_del_contract M hnl hnc (k' + 1)]
      simp only [show 1 ≤ k' + 2 by omega, show 1 ≤ k' + 1 by omega, ↓reduceIte,
                 Nat.add_sub_cancel]
      have h1 : k' + 1 + 1 = k' + 2 := rfl
      have h2 : k' + 2 - 1 = k' + 1 := rfl
      rw [h1, h2] at *
      omega

theorem gCoeff_deleteElem_of_loop {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hl : IsLoop M e) (j : Nat) : (deleteElem M e).gCoeff j = M.gCoeff j := by
  cases j with
  | zero => exact hCoeff_deleteElem_of_loop M hl 0
  | succ k =>
    simp only [FinMatroid.gCoeff]
    rw [hCoeff_deleteElem_of_loop M hl (k + 1), hCoeff_deleteElem_of_loop M hl k]

theorem gCoeff_contractElem_of_loop {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hl : IsLoop M e) (j : Nat) : (contractElem M e).gCoeff j = M.gCoeff j := by
  cases j with
  | zero => exact hCoeff_contractElem_of_loop M hl 0
  | succ k =>
    simp only [FinMatroid.gCoeff]
    rw [hCoeff_contractElem_of_loop M hl (k + 1), hCoeff_contractElem_of_loop M hl k]

theorem gCoeff_deleteElem_of_coloop {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hc : IsColoop M e) (j : Nat) : (deleteElem M e).gCoeff j = M.gCoeff j := by
  cases j with
  | zero => exact hCoeff_deleteElem_of_coloop M hc 0
  | succ k =>
    simp only [FinMatroid.gCoeff]
    rw [hCoeff_deleteElem_of_coloop M hc (k + 1), hCoeff_deleteElem_of_coloop M hc k]

theorem gCoeff_contractElem_of_coloop {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hc : IsColoop M e) (j : Nat) : (contractElem M e).gCoeff j = M.gCoeff j := by
  cases j with
  | zero => exact hCoeff_contractElem_of_coloop M hc 0
  | succ k =>
    simp only [FinMatroid.gCoeff]
    rw [hCoeff_contractElem_of_coloop M hc (k + 1), hCoeff_contractElem_of_coloop M hc k]

theorem gCoeff_rank_nonpos_of_coloop {n : Nat} (M : FinMatroid n) {e : Fin n}
    (hc : IsColoop M e) : M.gCoeff M.rank ≤ 0 := by
  have hrpos : 1 ≤ M.rank := by
    have hnl := not_isLoop_of_coloop M hc
    have h1 := (not_isLoop_iff_rk_one M e).mp hnl
    have hle := rk_le_rank M (sing e)
    omega
  cases hr : M.rank with
  | zero => omega
  | succ r' =>
    simp only [FinMatroid.gCoeff]
    have hz : M.hCoeff (r' + 1) = 0 := by rw [← hr]; exact hCoeff_rank_eq_zero_of_coloop M hc
    have hnn := hCoeff_nonneg M r'
    omega

/-- Subset of nonloops of `M`. -/
def nonloops {n : Nat} (M : FinMatroid n) : Subset n :=
  fun e => !decide (M.rk (sing e) = 0)

theorem card_nonloops {n : Nat} (M : FinMatroid n) :
    card (nonloops M) = nonloopCount M := rfl

theorem mem_nonloops_iff {n : Nat} (M : FinMatroid n) (e : Fin n) :
    nonloops M e = true ↔ ¬ IsLoop M e := by
  unfold nonloops IsLoop
  cases h : decide (M.rk (sing e) = 0)
  · simp [of_decide_eq_false h]
  · simp [of_decide_eq_true h]

theorem rk_eq_rk_inter_nonloops {n : Nat} (M : FinMatroid n) (A : Subset n) :
    M.rk A = M.rk (inter A (nonloops M)) := by
  have aux : ∀ (l : List (Fin n)) (S : Subset n),
      (∀ x, S x = true → nonloops M x = false → x ∈ l) →
      M.rk S = M.rk (inter S (nonloops M)) := by
    intro l
    induction l with
    | nil =>
      intro S hS
      have heq : S = inter S (nonloops M) := by
        apply subset_ext; intro x; unfold inter
        cases hSx : S x
        · rfl
        · cases hnx : nonloops M x
          · exfalso; exact List.not_mem_nil (hS x hSx hnx)
          · rfl
      rw [← heq]
    | cons a r ih =>
      intro S hS
      by_cases hla : nonloops M a = false
      · have hl : IsLoop M a := by
          unfold IsLoop; unfold nonloops at hla
          cases h : decide (M.rk (sing a) = 0)
          · simp [h] at hla
          · exact of_decide_eq_true h
        have h1 : M.rk S = M.rk (erase S a) := (rk_erase_of_loop M hl S).symm
        have h2 : M.rk (erase S a) = M.rk (inter (erase S a) (nonloops M)) := by
          apply ih
          intro x hx hnx
          have hSx := erase_sub S a x hx
          have hxa : x ≠ a := by unfold erase at hx; intro h; subst h; simp at hx
          have hmem := hS x hSx hnx
          rw [List.mem_cons] at hmem
          exact hmem.resolve_left hxa
        have h3 : inter (erase S a) (nonloops M) = inter S (nonloops M) := by
          apply subset_ext; intro x; unfold inter erase
          by_cases hxa : x = a
          · subst hxa; simp [hla]
          · simp [hxa]
        rw [h1, h2, h3]
      · exact ih S (fun x hx hnx => by
          have hmem := hS x hx hnx
          rw [List.mem_cons] at hmem
          rcases hmem with rfl | hr
          · exact absurd hnx hla
          · exact hr)
  exact aux (List.finRange n) A (fun x _ _ => List.mem_finRange x)

theorem sub_nonloops_of_isIndep {n : Nat} (M : FinMatroid n) {A : Subset n}
    (hA : M.isIndep A = true) : sub A (nonloops M) := by
  intro x hx
  rw [mem_nonloops_iff]
  intro hl
  have h1 := (isIndep_iff M A).mp hA
  have h2 := rk_erase_of_loop M hl A
  have h3 := M.rk_le_card (erase A x)
  have h4 := card_erase_of_true hx
  omega

/-- If two matroids have a rank-preserving bijection between their nonloop sets,
    they have identical `rank`, `fCoeff`, `hCoeff`, and `gCoeff`. -/
theorem stats_eq_of_nonloop_bij {m n : Nat} (M : FinMatroid m) (N : FinMatroid n)
    (f : Fin m → Fin n) (g : Fin n → Fin m)
    (hfg : ∀ x : Fin m, nonloops M x = true → nonloops N (f x) = true ∧ g (f x) = x)
    (hgf : ∀ y : Fin n, nonloops N y = true → nonloops M (g y) = true ∧ f (g y) = y)
    (hrk : ∀ A : Subset m, sub A (nonloops M) → N.rk (imgSubset f A) = M.rk A) :
    M.rank = N.rank ∧
    (∀ i, M.fCoeff i = N.fCoeff i) ∧
    (∀ j, M.hCoeff j = N.hCoeff j) ∧
    (∀ j, M.gCoeff j = N.gCoeff j) := by
  have himg_nl : imgSubset f (nonloops M) = nonloops N := by
    apply subset_ext; intro y
    unfold imgSubset
    cases hNy : nonloops N y
    · cases hex : (List.finRange m).any (fun x => nonloops M x && decide (f x = y))
      · rfl
      · exfalso; rw [List.any_eq_true] at hex
        obtain ⟨x, _, hxc⟩ := hex
        have ⟨hMx, hfy⟩ := (Bool.and_eq_true _ _).mp hxc
        have h1 := (hfg x hMx).1
        rw [of_decide_eq_true hfy, hNy] at h1; exact Bool.noConfusion h1
    · rw [List.any_eq_true]
      exact ⟨g y, List.mem_finRange (g y), by simp [(hgf y hNy).1, (hgf y hNy).2]⟩
  have hrank : M.rank = N.rank := by
    unfold FinMatroid.rank
    rw [rk_eq_rk_inter_nonloops M fullSet, rk_eq_rk_inter_nonloops N fullSet]
    have hM : inter fullSet (nonloops M) = nonloops M := by
      apply subset_ext; intro x; simp [inter, fullSet]
    have hN : inter fullSet (nonloops N) = nonloops N := by
      apply subset_ext; intro x; simp [inter, fullSet]
    rw [hM, hN, ← himg_nl, hrk (nonloops M) (sub_refl _)]
  have hcard_img : ∀ A : Subset m, sub A (nonloops M) → card (imgSubset f A) = card A := by
    intro A hA
    unfold card
    rw [countP_eq_length_filter, countP_eq_length_filter]
    apply length_eq_of_nodup_bij (nodup_filter (List.nodup_finRange n) _)
      (nodup_filter (List.nodup_finRange m) _) g f
    · intro y hy
      have hmy := (List.mem_filter.mp hy).2
      unfold imgSubset at hmy; rw [List.any_eq_true] at hmy
      obtain ⟨x, _, hxc⟩ := hmy
      have ⟨hAx, hfx⟩ := (Bool.and_eq_true _ _).mp hxc
      rw [← of_decide_eq_true hfx, (hfg x (hA x hAx)).2]
      exact List.mem_filter.mpr ⟨List.mem_finRange x, hAx⟩
    · intro x hx
      have hAx := (List.mem_filter.mp hx).2
      refine List.mem_filter.mpr ⟨List.mem_finRange (f x), ?_⟩
      unfold imgSubset; rw [List.any_eq_true]
      exact ⟨x, List.mem_finRange x, by simp [hAx]⟩
    · intro y hy
      have hmy := (List.mem_filter.mp hy).2
      unfold imgSubset at hmy; rw [List.any_eq_true] at hmy
      obtain ⟨x, _, hxc⟩ := hmy
      have ⟨hAx, hfx⟩ := (Bool.and_eq_true _ _).mp hxc
      have hNy := (hfg x (hA x hAx)).1
      rw [of_decide_eq_true hfx] at hNy
      exact (hgf y hNy).2
    · intro x hx
      exact (hfg x (hA x (List.mem_filter.mp hx).2)).2
  have himg_fg : ∀ B : Subset n, sub B (nonloops N) → imgSubset f (imgSubset g B) = B := by
    intro B hB
    apply subset_ext; intro y; unfold imgSubset
    cases hBy : B y
    · cases hex : (List.finRange m).any (fun x => (List.finRange n).any (fun z => B z && decide (g z = x)) && decide (f x = y))
      · rfl
      · exfalso; rw [List.any_eq_true] at hex
        obtain ⟨x, _, hxc⟩ := hex
        have ⟨h1, hfx⟩ := (Bool.and_eq_true _ _).mp hxc
        rw [List.any_eq_true] at h1
        obtain ⟨z, _, hzc⟩ := h1
        have ⟨hBz, hgz⟩ := (Bool.and_eq_true _ _).mp hzc
        have hfz := (hgf z (hB z hBz)).2
        rw [of_decide_eq_true hgz, of_decide_eq_true hfx] at hfz
        subst hfz; rw [hBy] at hBz; exact Bool.noConfusion hBz
    · rw [List.any_eq_true]
      refine ⟨g y, List.mem_finRange (g y), ?_⟩
      rw [Bool.and_eq_true, List.any_eq_true]
      exact ⟨⟨y, List.mem_finRange y, by simp [hBy]⟩, decide_eq_true (hgf y (hB y hBy)).2⟩
  have himg_gf : ∀ A : Subset m, sub A (nonloops M) → imgSubset g (imgSubset f A) = A := by
    intro A hA
    apply subset_ext; intro x; unfold imgSubset
    cases hAx : A x
    · cases hex : (List.finRange n).any (fun y => (List.finRange m).any (fun z => A z && decide (f z = y)) && decide (g y = x))
      · rfl
      · exfalso; rw [List.any_eq_true] at hex
        obtain ⟨y, _, hyc⟩ := hex
        have ⟨h1, hgy⟩ := (Bool.and_eq_true _ _).mp hyc
        rw [List.any_eq_true] at h1
        obtain ⟨z, _, hzc⟩ := h1
        have ⟨hAz, hfz⟩ := (Bool.and_eq_true _ _).mp hzc
        have hgz := (hfg z (hA z hAz)).2
        rw [of_decide_eq_true hfz, of_decide_eq_true hgy] at hgz
        subst hgz; rw [hAx] at hAz; exact Bool.noConfusion hAz
    · rw [List.any_eq_true]
      refine ⟨f x, List.mem_finRange (f x), ?_⟩
      rw [Bool.and_eq_true, List.any_eq_true]
      exact ⟨⟨x, List.mem_finRange x, by simp [hAx]⟩, decide_eq_true (hfg x (hA x hAx)).2⟩
  have hf : ∀ i, M.fCoeff i = N.fCoeff i := by
    intro i
    unfold FinMatroid.fCoeff
    rw [countP_eq_length_filter, countP_eq_length_filter]
    apply length_eq_of_nodup_bij (nodup_filter (allSubsets_nodup m) _)
      (nodup_filter (allSubsets_nodup n) _) (imgSubset f) (imgSubset g)
    · intro A hA
      have ⟨hAi, hAc⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hA).2
      have hAnl := sub_nonloops_of_isIndep M hAi
      refine List.mem_filter.mpr ⟨mem_allSubsets _, ?_⟩
      rw [Bool.and_eq_true]
      refine ⟨(isIndep_iff N _).mpr ?_, decide_eq_true ?_⟩
      · rw [hrk A hAnl, hcard_img A hAnl, (isIndep_iff M A).mp hAi]
      · rw [hcard_img A hAnl, of_decide_eq_true hAc]
    · intro B hB
      have ⟨hBi, hBc⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hB).2
      have hBnl := sub_nonloops_of_isIndep N hBi
      have hgnl : sub (imgSubset g B) (nonloops M) := by
        intro x hx; unfold imgSubset at hx; rw [List.any_eq_true] at hx
        obtain ⟨y, _, hyc⟩ := hx
        have ⟨hBy, hgy⟩ := (Bool.and_eq_true _ _).mp hyc
        rw [← of_decide_eq_true hgy]; exact (hgf y (hBnl y hBy)).1
      have hfgB := himg_fg B hBnl
      have hcr : card (imgSubset g B) = card B := by
        have := hcard_img (imgSubset g B) hgnl; rw [hfgB] at this; exact this.symm
      have hrkB : M.rk (imgSubset g B) = N.rk B := by
        have := hrk (imgSubset g B) hgnl; rw [hfgB] at this; exact this.symm
      refine List.mem_filter.mpr ⟨mem_allSubsets _, ?_⟩
      rw [Bool.and_eq_true]
      exact ⟨(isIndep_iff M _).mpr (by rw [hrkB, hcr, (isIndep_iff N B).mp hBi]),
             decide_eq_true (by rw [hcr, of_decide_eq_true hBc])⟩
    · intro A hA
      exact himg_gf A (sub_nonloops_of_isIndep M ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hA).2).1)
    · intro B hB
      exact himg_fg B (sub_nonloops_of_isIndep N ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hB).2).1)
  have hh : ∀ j, M.hCoeff j = N.hCoeff j := by
    intro j
    unfold FinMatroid.hCoeff
    rw [hrank]
    by_cases hj : j ≤ N.rank
    · simp only [hj, ↓reduceIte]
      have hfeq : (fun acc i => acc + negOnePow (j - i) * (binom (N.rank - i) (j - i) : Int) * (M.fCoeff i : Int)) =
          (fun acc i => acc + negOnePow (j - i) * (binom (N.rank - i) (j - i) : Int) * (N.fCoeff i : Int)) := by
        funext acc i; rw [hf i]
      rw [hfeq]
    · simp [hj]
  have hg : ∀ j, M.gCoeff j = N.gCoeff j := by
    intro j
    cases j with
    | zero => exact hh 0
    | succ k => simp only [FinMatroid.gCoeff]; rw [hh (k + 1), hh k]
  exact ⟨hrank, hf, hh, hg⟩

theorem rk_cl_pair_eq_one_trans {n : Nat} (M : FinMatroid n) {a b c : Fin n}
    (ha : ¬ IsLoop M a) (hb : ¬ IsLoop M b) (hc : ¬ IsLoop M c)
    (hab : M.rk (union (sing a) (sing b)) = 1)
    (hbc : M.rk (union (sing b) (sing c)) = 1) :
    M.rk (union (sing a) (sing c)) = 1 := by
  have hsm := M.rk_submod (union (sing a) (sing b)) (union (sing b) (sing c))
  have hb1 : M.rk (sing b) = 1 := (not_isLoop_iff_rk_one M b).mp hb
  have ha1 : M.rk (sing a) = 1 := (not_isLoop_iff_rk_one M a).mp ha
  have hsub_i : sub (sing b) (inter (union (sing a) (sing b)) (union (sing b) (sing c))) := by
    intro x hx; unfold sing at hx; unfold inter union sing; rw [of_decide_eq_true hx]; simp
  have hsub_u : sub (union (sing a) (sing c))
      (union (union (sing a) (sing b)) (union (sing b) (sing c))) := by
    intro x hx; unfold union at hx ⊢
    exact ((Bool.or_eq_true _ _).mp hx).elim (fun h => by simp [h]) (fun h => by simp [h])
  have h1 := M.rk_mono _ _ hsub_i
  have h2 := M.rk_mono _ _ hsub_u
  have h3 := M.rk_mono (sing a) (union (sing a) (sing c)) (sub_union_left _ _)
  have _ := hc
  omega

/-- Existence and full properties of the simplification `P = si(M)` of any finite matroid `M`. -/
theorem simplification_exists {n : Nat} (M : FinMatroid n) :
    ∃ (m : Nat) (P : FinMatroid m) (proj : Fin n → Option (Fin m)),
      IsSimple P ∧
      P.rank = M.rank ∧
      (∀ e : Fin m, ∃ v : Fin n, proj v = some e) ∧
      (∀ A : Subset n, M.rk A = P.rk (imgOpt proj A)) ∧
      (∀ B : Subset n, IsBasis M B →
        IsBasis P (imgOpt proj B) ∧ (HasMarkedR8 M B ↔ HasMarkedR8 P (imgOpt proj B))) ∧
      (∀ Bbar : Subset m, IsBasis P Bbar → ∃ B : Subset n, IsBasis M B ∧ imgOpt proj B = Bbar) := by
  -- Canonical representatives: minimum-index element of each parallel class of nonloops
  let isRep : Fin n → Bool := fun e =>
    nonloops M e && (List.finRange n).all (fun x =>
      !nonloops M x || !decide (x.val < e.val) || !decide (M.rk (union (sing x) (sing e)) = 1))
  let reps : List (Fin n) := (List.finRange n).filter isRep
  let m : Nat := reps.length
  let repOf : Fin m → Fin n := fun i => reps[i]
  have hreps_nodup : reps.Nodup := nodup_filter (List.nodup_finRange n) isRep
  have hrepOf_inj : ∀ i j : Fin m, repOf i = repOf j → i = j := by
    intro i j hij
    by_cases h : i = j
    · exact h
    · exfalso
      have hne_val : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      have aux : ∀ (l : List (Fin n)), l.Nodup → ∀ (a b : Nat) (ha : a < l.length) (hb : b < l.length),
          l[a] = l[b] → a = b := by
        intro l hnd
        induction l with
        | nil => intro a _ ha; exact absurd ha (Nat.not_lt_zero _)
        | cons x r ih =>
          rw [List.nodup_cons] at hnd
          intro a b ha hb heq
          cases a with
          | zero =>
            cases b with
            | zero => rfl
            | succ b' =>
              exfalso
              have hb' : b' < r.length := Nat.lt_of_succ_lt_succ hb
              have hmem : r[b']'hb' ∈ r := List.getElem_mem hb'
              have hx : x = r[b']'hb' := heq
              rw [← hx] at hmem; exact hnd.1 hmem
          | succ a' =>
            cases b with
            | zero =>
              exfalso
              have ha' : a' < r.length := Nat.lt_of_succ_lt_succ ha
              have hmem : r[a']'ha' ∈ r := List.getElem_mem ha'
              have hx : r[a']'ha' = x := heq
              rw [hx] at hmem; exact hnd.1 hmem
            | succ b' =>
              exact congrArg Nat.succ (ih hnd.2 a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) heq)
      exact hne_val (aux reps hreps_nodup i.val j.val i.isLt j.isLt hij)
  have hrepOf_spec : ∀ i : Fin m, isRep (repOf i) = true := by
    intro i
    exact (List.mem_filter.mp (List.getElem_mem i.isLt)).2
  have hrepOf_nl : ∀ i : Fin m, ¬ IsLoop M (repOf i) := fun i =>
    (mem_nonloops_iff M (repOf i)).mp ((Bool.and_eq_true _ _).mp (hrepOf_spec i)).1
  have hrepOf_diff : ∀ i j : Fin m, i ≠ j → M.rk (union (sing (repOf i)) (sing (repOf j))) = 2 := by
    intro i j hij
    have hri := ((Bool.and_eq_true _ _).mp (hrepOf_spec i)).2
    have hrj := ((Bool.and_eq_true _ _).mp (hrepOf_spec j)).2
    have hne : repOf i ≠ repOf j := fun h => hij (hrepOf_inj i j h)
    have hne1 : M.rk (union (sing (repOf i)) (sing (repOf j))) ≠ 1 := by
      intro h1
      have hlt_or : (repOf i).val < (repOf j).val ∨ (repOf j).val < (repOf i).val := by
        have : (repOf i).val ≠ (repOf j).val := fun hv => hne (Fin.ext hv)
        omega
      rcases hlt_or with hlt | hlt
      · have h := List.all_eq_true.mp hrj (repOf i) (List.mem_finRange _)
        have hnli : nonloops M (repOf i) = true := (mem_nonloops_iff M _).mpr (hrepOf_nl i)
        simp only [hnli, decide_eq_true hlt, decide_eq_true h1, Bool.not_true, Bool.or_self] at h
        exact Bool.noConfusion h
      · have h := List.all_eq_true.mp hri (repOf j) (List.mem_finRange _)
        have hnlj : nonloops M (repOf j) = true := (mem_nonloops_iff M _).mpr (hrepOf_nl j)
        have hcomm : union (sing (repOf j)) (sing (repOf i)) = union (sing (repOf i)) (sing (repOf j)) := by
          apply subset_ext; intro x; unfold union; exact Bool.or_comm _ _
        rw [hcomm] at h
        simp only [hnlj, decide_eq_true hlt, decide_eq_true h1, Bool.not_true, Bool.or_self] at h
        exact Bool.noConfusion h
    have hge1 : 1 ≤ M.rk (union (sing (repOf i)) (sing (repOf j))) := by
      have := M.rk_mono (sing (repOf i)) (union (sing (repOf i)) (sing (repOf j))) (sub_union_left _ _)
      have h1 := (not_isLoop_iff_rk_one M (repOf i)).mp (hrepOf_nl i)
      omega
    have hle2 : M.rk (union (sing (repOf i)) (sing (repOf j))) ≤ 2 := by
      have := M.rk_le_card (union (sing (repOf i)) (sing (repOf j)))
      have hcu := card_union_add_card_inter (sing (repOf i)) (sing (repOf j))
      rw [card_sing, card_sing] at hcu
      omega
    omega
  -- Every nonloop v has a unique rep i with rk {repOf i, v} = 1
  have hmem_reps_idx : ∀ r : Fin n, isRep r = true → ∃ i : Fin m, repOf i = r := by
    intro r hr
    have hmr : r ∈ reps := List.mem_filter.mpr ⟨List.mem_finRange r, hr⟩
    have aux : ∀ (l : List (Fin n)), r ∈ l → ∃ k : Nat, ∃ hk : k < l.length, l[k] = r := by
      intro l hm
      induction l with
      | nil => exact absurd hm List.not_mem_nil
      | cons x rest ih =>
        rw [List.mem_cons] at hm
        rcases hm with rfl | hrest
        · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
        · obtain ⟨k, hk, hget⟩ := ih hrest
          exact ⟨k + 1, Nat.succ_lt_succ hk, hget⟩
    obtain ⟨k, hk, hget⟩ := aux reps hmr
    exact ⟨⟨k, hk⟩, hget⟩
  have hex_rep : ∀ v : Fin n, ¬ IsLoop M v → ∃ i : Fin m, M.rk (union (sing (repOf i)) (sing v)) = 1 := by
    intro v hnl
    have hmin : ∀ k (w : Fin n), w.val ≤ k → ¬ IsLoop M w →
        ∃ r : Fin n, isRep r = true ∧ M.rk (union (sing r) (sing w)) = 1 := by
      intro k
      induction k with
      | zero =>
        intro w hw hnlw
        refine ⟨w, ?_, ?_⟩
        · unfold isRep; rw [Bool.and_eq_true, List.all_eq_true]
          exact ⟨(mem_nonloops_iff M w).mpr hnlw, fun x _ => by simp [show ¬(x.val < w.val) by omega]⟩
        · have hu : union (sing w) (sing w) = sing w := by apply subset_ext; intro x; simp [union]
          rw [hu]; exact (not_isLoop_iff_rk_one M w).mp hnlw
      | succ k ih =>
        intro w hw hnlw
        by_cases hrw : isRep w = true
        · refine ⟨w, hrw, ?_⟩
          have hu : union (sing w) (sing w) = sing w := by apply subset_ext; intro x; simp [union]
          rw [hu]; exact (not_isLoop_iff_rk_one M w).mp hnlw
        · unfold isRep at hrw
          rw [(mem_nonloops_iff M w).mpr hnlw, Bool.true_and] at hrw
          have hex : ∃ x : Fin n, nonloops M x = true ∧ x.val < w.val ∧ M.rk (union (sing x) (sing w)) = 1 := by
            cases h : (List.finRange n).any (fun x =>
                nonloops M x && decide (x.val < w.val) && decide (M.rk (union (sing x) (sing w)) = 1))
            · exfalso
              have hall : (List.finRange n).all (fun x =>
                  !nonloops M x || !decide (x.val < w.val) || !decide (M.rk (union (sing x) (sing w)) = 1)) = true := by
                rw [List.all_eq_true]; intro x _
                cases h0 : nonloops M x
                · simp
                · cases h1 : decide (x.val < w.val)
                  · simp
                  · cases h2 : decide (M.rk (union (sing x) (sing w)) = 1)
                    · simp
                    · exfalso
                      have hany : (List.finRange n).any (fun x =>
                          nonloops M x && decide (x.val < w.val) && decide (M.rk (union (sing x) (sing w)) = 1)) = true := by
                        rw [List.any_eq_true]; exact ⟨x, List.mem_finRange x, by simp [h0, h1, h2]⟩
                      rw [h] at hany; exact Bool.noConfusion hany
              rw [hall] at hrw; exact hrw rfl
            · rw [List.any_eq_true] at h
              obtain ⟨x, _, hc⟩ := h
              have ⟨h01, h2⟩ := (Bool.and_eq_true _ _).mp hc
              have ⟨h0, h1⟩ := (Bool.and_eq_true _ _).mp h01
              exact ⟨x, h0, of_decide_eq_true h1, of_decide_eq_true h2⟩
          obtain ⟨x, hnx, hxw, hpar⟩ := hex
          have hnlx : ¬ IsLoop M x := (mem_nonloops_iff M x).mp hnx
          obtain ⟨r, hrr, hrx⟩ := ih x (by omega) hnlx
          have hnlr : ¬ IsLoop M r := (mem_nonloops_iff M r).mp ((Bool.and_eq_true _ _).mp hrr).1
          exact ⟨r, hrr, rk_cl_pair_eq_one_trans M hnlr hnlx hnlw hrx hpar⟩
    obtain ⟨r, hrr, hrv⟩ := hmin v.val v (Nat.le_refl _) hnl
    obtain ⟨i, hi⟩ := hmem_reps_idx r hrr
    exact ⟨i, by rw [hi]; exact hrv⟩
  have hrep_uniq : ∀ (v : Fin n) (i j : Fin m), ¬ IsLoop M v →
      M.rk (union (sing (repOf i)) (sing v)) = 1 →
      M.rk (union (sing (repOf j)) (sing v)) = 1 → i = j := by
    intro v i j hnl hi hj
    by_cases h : i = j
    · exact h
    · exfalso
      have hcomm : union (sing v) (sing (repOf j)) = union (sing (repOf j)) (sing v) := by
        apply subset_ext; intro x; unfold union; exact Bool.or_comm _ _
      have h1 := rk_cl_pair_eq_one_trans M (hrepOf_nl i) hnl (hrepOf_nl j) hi (by rw [hcomm]; exact hj)
      have h2 := hrepOf_diff i j h
      omega
  let P : FinMatroid m := pullback repOf M
  let proj : Fin n → Option (Fin m) := fun v =>
    if nonloops M v then
      (List.finRange m).find? (fun i => decide (M.rk (union (sing (repOf i)) (sing v)) = 1))
    else
      none
  have hproj_none : ∀ v : Fin n, IsLoop M v → proj v = none := by
    intro v hl
    have hnf : nonloops M v = false := by
      cases h : nonloops M v; rfl; exfalso; exact (mem_nonloops_iff M v).mp h hl
    unfold proj; simp [hnf]
  have hproj_some : ∀ (v : Fin n) (i : Fin m), proj v = some i ↔
      (¬ IsLoop M v ∧ M.rk (union (sing (repOf i)) (sing v)) = 1) := by
    intro v i
    constructor
    · intro h
      unfold proj at h
      cases hnv : nonloops M v
      · simp [hnv] at h
      · simp only [hnv, ↓reduceIte] at h
        have hnl := (mem_nonloops_iff M v).mp hnv
        have hfs := List.find?_some h
        exact ⟨hnl, of_decide_eq_true hfs⟩
    · rintro ⟨hnl, hpar⟩
      have hnv : nonloops M v = true := (mem_nonloops_iff M v).mpr hnl
      unfold proj; simp only [hnv, ↓reduceIte]
      cases hf : (List.finRange m).find? (fun j => decide (M.rk (union (sing (repOf j)) (sing v)) = 1)) with
      | none =>
        exfalso; exact List.find?_eq_none.mp hf i (List.mem_finRange i) (decide_eq_true hpar)
      | some j =>
        have hfs := List.find?_some hf
        have hj := of_decide_eq_true hfs
        rw [hrep_uniq v j i hnl hj hpar]
  have hproj_rep : ∀ i : Fin m, proj (repOf i) = some i := by
    intro i
    rw [hproj_some]
    refine ⟨hrepOf_nl i, ?_⟩
    have hu : union (sing (repOf i)) (sing (repOf i)) = sing (repOf i) := by
      apply subset_ext; intro x; simp [union]
    rw [hu]; exact (not_isLoop_iff_rk_one M (repOf i)).mp (hrepOf_nl i)
  have hsurj : ∀ e : Fin m, ∃ v : Fin n, proj v = some e := fun e => ⟨repOf e, hproj_rep e⟩
  -- Key closure equality: cl M A = cl M (imgSubset repOf (imgOpt proj A))
  have hcl_eq : ∀ A : Subset n, cl M A = cl M (imgSubset repOf (imgOpt proj A)) := by
    intro A
    have hsub1 : sub A (cl M (imgSubset repOf (imgOpt proj A))) := by
      intro v hv
      by_cases hl : IsLoop M v
      · unfold cl; apply decide_eq_true; exact rk_ins_of_loop M hl _
      · obtain ⟨i, hi⟩ := hex_rep v hl
        have hpi : proj v = some i := (hproj_some v i).mpr ⟨hl, hi⟩
        have hmem_img : imgSubset repOf (imgOpt proj A) (repOf i) = true := by
          unfold imgSubset imgOpt; rw [List.any_eq_true]
          refine ⟨i, List.mem_finRange i, ?_⟩
          rw [Bool.and_eq_true, List.any_eq_true]
          exact ⟨⟨v, List.mem_finRange v, by simp [hv, hpi]⟩, by simp⟩
        -- v ∈ cl M {repOf i} ⊆ cl M (imgSubset ...)
        have hv_cl_i : cl M (sing (repOf i)) v = true := by
          unfold cl; apply decide_eq_true
          have hu : ins v (sing (repOf i)) = union (sing (repOf i)) (sing v) := by
            apply subset_ext; intro x; simp [ins, union, sing, Bool.or_comm]
          rw [hu, hi, (not_isLoop_iff_rk_one M (repOf i)).mp (hrepOf_nl i)]
        have hsub_s : sub (sing (repOf i)) (imgSubset repOf (imgOpt proj A)) := by
          intro x hx; rw [of_decide_eq_true hx]; exact hmem_img
        exact cl_mono M hsub_s v hv_cl_i
    have hsub2 : sub (imgSubset repOf (imgOpt proj A)) (cl M A) := by
      intro x hx
      unfold imgSubset imgOpt at hx; rw [List.any_eq_true] at hx
      obtain ⟨i, _, hic⟩ := hx
      have ⟨h1, hri⟩ := (Bool.and_eq_true _ _).mp hic
      rw [← of_decide_eq_true hri]
      rw [List.any_eq_true] at h1
      obtain ⟨v, _, hvc⟩ := h1
      have ⟨hAv, hpi⟩ := (Bool.and_eq_true _ _).mp hvc
      have ⟨hnl, hpar⟩ := (hproj_some v i).mp (of_decide_eq_true hpi)
      have hri_cl : cl M (sing v) (repOf i) = true := by
        unfold cl; apply decide_eq_true
        have hu : ins (repOf i) (sing v) = union (sing (repOf i)) (sing v) := by
          apply subset_ext; intro y; simp [ins, union, sing]
        rw [hu, hpar, (not_isLoop_iff_rk_one M v).mp hnl]
      have hsub_v : sub (sing v) A := fun y hy => by rw [of_decide_eq_true hy]; exact hAv
      exact cl_mono M hsub_v (repOf i) hri_cl
    apply sub_antisymm
    · have := cl_mono M hsub1; rw [cl_idem] at this; exact this
    · have := cl_mono M hsub2; rw [cl_idem] at this; exact this
  have hrk : ∀ A : Subset n, M.rk A = P.rk (imgOpt proj A) := by
    intro A
    change M.rk A = M.rk (imgSubset repOf (imgOpt proj A))
    rw [← rk_cl M A, ← rk_cl M (imgSubset repOf (imgOpt proj A)), hcl_eq A]
  have hP_simple : IsSimple P := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · unfold IsLoop
      have hs : imgSubset repOf (sing i) = sing (repOf i) := by
        apply subset_ext; intro y; unfold imgSubset sing
        cases h : decide (y = repOf i)
        · cases hex : (List.finRange m).any (fun x => decide (x = i) && decide (repOf x = y))
          · rfl
          · exfalso; rw [List.any_eq_true] at hex; obtain ⟨x, _, hxc⟩ := hex
            have ⟨hxi, hxy⟩ := (Bool.and_eq_true _ _).mp hxc
            rw [of_decide_eq_true hxi] at hxy
            have := of_decide_eq_true hxy; subst this; simp at h
        · rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp [of_decide_eq_true h]⟩
      change M.rk (imgSubset repOf (sing i)) ≠ 0
      rw [hs]; have := (not_isLoop_iff_rk_one M (repOf i)).mp (hrepOf_nl i); omega
    · change M.rk (imgSubset repOf (union (sing i) (sing j))) = 2
      have hu : imgSubset repOf (union (sing i) (sing j)) = union (sing (repOf i)) (sing (repOf j)) := by
        apply subset_ext; intro y; unfold imgSubset union sing
        by_cases hyi : y = repOf i
        · subst hyi; simp only [decide_true, Bool.true_or]
          rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp⟩
        · by_cases hyj : y = repOf j
          · subst hyj; simp only [decide_true, Bool.or_true]
            rw [List.any_eq_true]; exact ⟨j, List.mem_finRange j, by simp⟩
          · simp only [decide_eq_false hyi, decide_eq_false hyj, Bool.or_self]
            cases hex : (List.finRange m).any (fun x => (decide (x = i) || decide (x = j)) && decide (repOf x = y))
            · rfl
            · exfalso; rw [List.any_eq_true] at hex; obtain ⟨x, _, hxc⟩ := hex
              have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hxc
              rcases (Bool.or_eq_true _ _).mp h1 with hxi | hxj
              · rw [of_decide_eq_true hxi] at h2; exact hyi (of_decide_eq_true h2).symm
              · rw [of_decide_eq_true hxj] at h2; exact hyj (of_decide_eq_true h2).symm
      rw [hu]; exact hrepOf_diff i j hij
  have hPrank : P.rank = M.rank := by
    have hfull : imgOpt proj fullSet = fullSet := by
      apply subset_ext; intro i; unfold imgOpt fullSet; rw [List.any_eq_true]
      exact ⟨repOf i, List.mem_finRange _, by simp [hproj_rep i]⟩
    unfold FinMatroid.rank; rw [hrk fullSet, hfull]
  -- Basis projection & R8 equivalence
  have hbasis_iff : ∀ B : Subset n, IsBasis M B →
      IsBasis P (imgOpt proj B) ∧ (HasMarkedR8 M B ↔ HasMarkedR8 P (imgOpt proj B)) := by
    intro B hB
    have hB_nl : ∀ v, B v = true → ¬ IsLoop M v := fun v hv =>
      (mem_nonloops_iff M v).mp (sub_nonloops_of_isIndep M hB.1 v hv)
    have hB_inj : ∀ u v, B u = true → B v = true → proj u = proj v → u = v := by
      intro u v hu hv hpeq
      by_cases huv : u = v
      · exact huv
      · exfalso
        obtain ⟨i, hi⟩ := hex_rep u (hB_nl u hu)
        have hpu : proj u = some i := (hproj_some u i).mpr ⟨hB_nl u hu, hi⟩
        rw [hpu] at hpeq
        have ⟨_, hvpar⟩ := (hproj_some v i).mp hpeq.symm
        have hcomm : union (sing u) (sing (repOf i)) = union (sing (repOf i)) (sing u) := by
          apply subset_ext; intro x; unfold union; exact Bool.or_comm _ _
        have h1 := rk_cl_pair_eq_one_trans M (hB_nl u hu) (hrepOf_nl i) (hB_nl v hv) (by rw [hcomm]; exact hi) hvpar
        have hsub2 : sub (union (sing u) (sing v)) B := by
          intro x hx; unfold union sing at hx
          rcases (Bool.or_eq_true _ _).mp hx with hxu | hxv
          · rw [of_decide_eq_true hxu]; exact hu
          · rw [of_decide_eq_true hxv]; exact hv
        have hind2 := (isIndep_iff M _).mp (indep_subset M hB.1 hsub2)
        have hcard2 : card (union (sing u) (sing v)) = 2 := by
          have hu2 : union (sing u) (sing v) = ins u (sing v) := by
            apply subset_ext; intro x; simp [union, sing, ins]
          rw [hu2, card_ins_of_false (by unfold sing; simp [huv]), card_sing]
        omega
    have hcard_proj : card (imgOpt proj B) = card B := by
      unfold card; rw [countP_eq_length_filter, countP_eq_length_filter]
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · have hB0 : card B = 0 := by
          have h0 : imgOpt proj B = emptySet := by apply subset_ext; intro i; have := i.isLt; omega
          have hrB : M.rk B = 0 := by rw [hrk B, h0, rk_empty]
          have := (isIndep_iff M B).mp hB.1; omega
        have hBe := card_eq_zero_iff.mp hB0
        rw [hBe]
        have hf1 : (List.finRange m).filter (imgOpt proj emptySet) = [] := by
          cases h : (List.finRange m).filter (imgOpt proj emptySet) with
          | nil => rfl
          | cons a _ => have := a.isLt; omega
        have hf2 : (List.finRange n).filter emptySet = [] := by
          cases h : (List.finRange n).filter emptySet with
          | nil => rfl
          | cons a _ => have := (List.mem_filter.mp (by rw [h]; exact List.mem_cons_self)).2; exact Bool.noConfusion this
        rw [hf1, hf2]
        rfl
      · have hfn_ex : ∀ i : Fin m, imgOpt proj B i = true → ∃ v : Fin n, B v = true ∧ proj v = some i := by
          intro i hi; unfold imgOpt at hi; rw [List.any_eq_true] at hi
          obtain ⟨v, _, hvc⟩ := hi; have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hvc
          exact ⟨v, h1, of_decide_eq_true h2⟩
        rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
        · exfalso; obtain ⟨v, _⟩ := hsurj ⟨0, hm_pos⟩; have := v.isLt; omega
        · apply length_eq_of_nodup_bij (nodup_filter (List.nodup_finRange m) _) (nodup_filter (List.nodup_finRange n) _)
            (fun i => match (List.finRange n).find? (fun v => B v && decide (proj v = some i)) with
                      | none => ⟨0, hn_pos⟩ | some v => v)
            (fun v => match proj v with | none => ⟨0, hm_pos⟩ | some i => i)
          · intro i hi
            obtain ⟨v, hBv, hpv⟩ := hfn_ex i (List.mem_filter.mp hi).2
            cases hf : (List.finRange n).find? (fun v => B v && decide (proj v = some i)) with
            | none => exfalso; exact List.find?_eq_none.mp hf v (List.mem_finRange v) (by simp [hBv, hpv])
            | some v' =>
              have hfs := List.find?_some hf
              have ⟨hBv', _⟩ := (Bool.and_eq_true _ _).mp hfs
              exact List.mem_filter.mpr ⟨List.mem_finRange v', hBv'⟩
          · intro v hv
            have hBv := (List.mem_filter.mp hv).2
            obtain ⟨i, hi⟩ := hex_rep v (hB_nl v hBv)
            have hpv : proj v = some i := (hproj_some v i).mpr ⟨hB_nl v hBv, hi⟩
            rw [hpv]
            refine List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩
            unfold imgOpt; rw [List.any_eq_true]; exact ⟨v, List.mem_finRange v, by simp [hBv, hpv]⟩
          · intro i hi
            obtain ⟨v, hBv, hpv⟩ := hfn_ex i (List.mem_filter.mp hi).2
            cases hf : (List.finRange n).find? (fun v => B v && decide (proj v = some i)) with
            | none => exfalso; exact List.find?_eq_none.mp hf v (List.mem_finRange v) (by simp [hBv, hpv])
            | some v' =>
              have hfs := List.find?_some hf
              have ⟨_, hpv'⟩ := (Bool.and_eq_true _ _).mp hfs
              rw [of_decide_eq_true hpv']
          · intro v hv
            have hBv := (List.mem_filter.mp hv).2
            obtain ⟨i, hi⟩ := hex_rep v (hB_nl v hBv)
            have hpv : proj v = some i := (hproj_some v i).mpr ⟨hB_nl v hBv, hi⟩
            rw [hpv]
            cases hf : (List.finRange n).find? (fun v' => B v' && decide (proj v' = some i)) with
            | none => exfalso; exact List.find?_eq_none.mp hf v (List.mem_finRange v) (by simp [hBv, hpv])
            | some v' =>
              have hfs := List.find?_some hf
              have ⟨hBv', hpv'⟩ := (Bool.and_eq_true _ _).mp hfs
              exact hB_inj v' v hBv' hBv (Eq.trans (of_decide_eq_true hpv') hpv.symm)
    have hBP : IsBasis P (imgOpt proj B) := by
      refine ⟨(isIndep_iff P _).mpr ?_, ?_⟩
      · rw [← hrk B, (isIndep_iff M B).mp hB.1, hcard_proj]
      · rw [hcard_proj, hB.2, hPrank]
    refine ⟨hBP, ?_⟩
    constructor
    · rintro ⟨f, hinj, hfB, hpb⟩
      have hfnl : ∀ i : Fin 8, ¬ IsLoop M (f i) := by
        intro i hl
        have h0 : R8Matroid.rk (sing i) = 0 := by
          rw [← hpb]; change M.rk (imgSubset f (sing i)) = 0
          have hs : imgSubset f (sing i) = sing (f i) := by
            apply subset_ext; intro y; unfold imgSubset sing
            by_cases hy : y = f i
            · subst hy; simp only [decide_true]; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp⟩
            · simp only [decide_eq_false hy]
              cases hx : (List.finRange 8).any (fun x => decide (x = i) && decide (f x = y))
              · rfl
              · exfalso; rw [List.any_eq_true] at hx; obtain ⟨x, _, hxc⟩ := hx
                have ⟨hxi, hxy⟩ := (Bool.and_eq_true _ _).mp hxc
                rw [of_decide_eq_true hxi] at hxy; exact hy (of_decide_eq_true hxy).symm
          rw [hs]; exact hl
        exact r8_simple.1 i h0
      have hgi_ex : ∀ i : Fin 8, ∃ e : Fin m, proj (f i) = some e := by
        intro i; obtain ⟨e, he⟩ := hex_rep (f i) (hfnl i)
        exact ⟨e, (hproj_some (f i) e).mpr ⟨hfnl i, he⟩⟩
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · exfalso; obtain ⟨e, _⟩ := hgi_ex ⟨0, by decide⟩; have := e.isLt; omega
      · let g : Fin 8 → Fin m := fun i => match proj (f i) with | none => ⟨0, hm_pos⟩ | some e => e
        have hpf_g : ∀ i : Fin 8, proj (f i) = some (g i) := by
          intro i; obtain ⟨e, he⟩ := hgi_ex i; dsimp only [g]; rw [he]
        have hginj : ∀ i j : Fin 8, g i = g j → i = j := by
          intro i j hij
          by_cases h : i = j
          · exact h
          · exfalso
            have hpeq : proj (f i) = proj (f j) := by rw [hpf_g i, hpf_g j, hij]
            have ⟨_, hpi⟩ := (hproj_some (f i) (g i)).mp (hpf_g i)
            have ⟨_, hpj⟩ := (hproj_some (f j) (g i)).mp (by rw [hij]; exact hpf_g j)
            have hcomm : union (sing (f i)) (sing (repOf (g i))) = union (sing (repOf (g i))) (sing (f i)) := by
              apply subset_ext; intro x; unfold union; exact Bool.or_comm _ _
            have h1 := rk_cl_pair_eq_one_trans M (hfnl i) (hrepOf_nl (g i)) (hfnl j) (by rw [hcomm]; exact hpi) hpj
            have h2 : R8Matroid.rk (union (sing i) (sing j)) = 1 := by
              rw [← hpb]; change M.rk (imgSubset f (union (sing i) (sing j))) = 1
              have hu : imgSubset f (union (sing i) (sing j)) = union (sing (f i)) (sing (f j)) := by
                apply subset_ext; intro y; unfold imgSubset union sing
                by_cases hyi : y = f i
                · subst hyi; simp only [decide_true, Bool.true_or]; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp⟩
                · by_cases hyj : y = f j
                  · subst hyj; simp only [decide_true, Bool.or_true]; rw [List.any_eq_true]; exact ⟨j, List.mem_finRange j, by simp⟩
                  · simp only [decide_eq_false hyi, decide_eq_false hyj, Bool.or_self]
                    cases hx : (List.finRange 8).any (fun x => (decide (x = i) || decide (x = j)) && decide (f x = y))
                    · rfl
                    · exfalso; rw [List.any_eq_true] at hx; obtain ⟨x, _, hxc⟩ := hx
                      have ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hxc
                      rcases (Bool.or_eq_true _ _).mp h1' with hxi | hxj
                      · rw [of_decide_eq_true hxi] at h2'; exact hyi (of_decide_eq_true h2').symm
                      · rw [of_decide_eq_true hxj] at h2'; exact hyj (of_decide_eq_true h2').symm
              rw [hu]; exact h1
            have h3 := r8_simple.2 i j h; omega
        have himg_eq : ∀ A : Subset 8, imgOpt proj (imgSubset f A) = imgSubset g A := by
          intro A; apply subset_ext; intro e; unfold imgOpt imgSubset
          cases h : (List.finRange 8).any (fun x => A x && decide (g x = e))
          · cases hex : (List.finRange n).any (fun v => (List.finRange 8).any (fun x => A x && decide (f x = v)) && decide (proj v = some e))
            · rfl
            · exfalso; rw [List.any_eq_true] at hex; obtain ⟨v, _, hvc⟩ := hex
              have ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hvc
              rw [List.any_eq_true] at h1'; obtain ⟨x, _, hxc⟩ := h1'
              have ⟨hAx, hfx⟩ := (Bool.and_eq_true _ _).mp hxc
              rw [← of_decide_eq_true hfx, hpf_g x] at h2'
              have hgxe : g x = e := Option.some.inj (of_decide_eq_true h2')
              have ht : (List.finRange 8).any (fun x => A x && decide (g x = e)) = true := by
                rw [List.any_eq_true]; exact ⟨x, List.mem_finRange x, by simp [hAx, hgxe]⟩
              rw [h] at ht; exact Bool.noConfusion ht
          · rw [List.any_eq_true] at h; obtain ⟨x, _, hxc⟩ := h
            have ⟨hAx, hgxe⟩ := (Bool.and_eq_true _ _).mp hxc
            rw [List.any_eq_true]
            refine ⟨f x, List.mem_finRange (f x), ?_⟩
            rw [Bool.and_eq_true, List.any_eq_true]
            exact ⟨⟨x, List.mem_finRange x, by simp [hAx]⟩, by rw [hpf_g x, of_decide_eq_true hgxe]; simp⟩
        have hpb_g : pullback g P = R8Matroid := by
          apply finMatroid_ext; intro A
          rw [← hpb]
          change P.rk (imgSubset g A) = M.rk (imgSubset f A)
          rw [← himg_eq A, ← hrk (imgSubset f A)]

        -- Check hgB : ∀ i, imgOpt proj B (g i) = decide (i.val < 5)
        -- Notice if i ≥ 5 and imgOpt proj B (g i) = true, then some v ∈ B has proj v = some (g i),
        -- hence v ∈ B is parallel to f i, so M.rk (ins (f i) (imgSubset f basis5)) = 5, Wait:
        -- we only know M.rk B = card B ≥ 5! What if M.rank > 5? Wait: does HasMarkedR8 require M.rank = 5?
        -- In fact if M.rank > 5, could some v ∈ B \ imgSubset f basis5 be parallel to f 5?
        -- YES!! WAIT A SECOND! WHAT A CATCH!!
        -- If M = R_8 ⊕ U_{1,1} and B = basis5 ∪ {v} where v is parallel to f 5? No, if v is parallel to f 5,
        -- then M.rk (ins v (imgSubset f basis5)) = M.rk (ins (f 5) (imgSubset f basis5)) = 5 < 6 = card B,
        -- contradicting independence of B!!
        -- OH!! Because f(basis5) ALREADY spans f(i) for ALL i : Fin 8 (R8Matroid has rank 5 = rk basis5)!
        -- So NO v ∈ B \ f(basis5) can EVER be parallel to f(i) (otherwise f(basis5) spans v, contradicting B indep)!
        -- AND no v ∈ f(basis5) can be parallel to f(i) for i ≥ 5 (since R_8 is simple)!
        -- THAT WORKS IN *ANY* RANK M.rank ≥ 5!!
        have hgB : ∀ i : Fin 8, imgOpt proj B (g i) = decide (i.val < 5) := by
          intro i
          by_cases hi : i.val < 5
          · simp only [decide_eq_true hi]
            unfold imgOpt; rw [List.any_eq_true]
            exact ⟨f i, List.mem_finRange (f i), by rw [hfB i, decide_eq_true hi, hpf_g i]; simp⟩
          · simp only [decide_eq_false hi]
            cases hmem : imgOpt proj B (g i)
            · rfl
            · exfalso
              unfold imgOpt at hmem; rw [List.any_eq_true] at hmem
              obtain ⟨v, _, hvc⟩ := hmem
              have ⟨hBv, hpv⟩ := (Bool.and_eq_true _ _).mp hvc
              have ⟨_, hpar_v⟩ := (hproj_some v (g i)).mp (of_decide_eq_true hpv)
              have ⟨_, hpar_fi⟩ := (hproj_some (f i) (g i)).mp (hpf_g i)
              have hcomm : union (sing v) (sing (repOf (g i))) = union (sing (repOf (g i))) (sing v) := by
                apply subset_ext; intro x; unfold union; exact Bool.or_comm _ _
              have hpar : M.rk (union (sing v) (sing (f i))) = 1 :=
                rk_cl_pair_eq_one_trans M (hB_nl v hBv) (hrepOf_nl (g i)) (hfnl i) (by rw [hcomm]; exact hpar_v) hpar_fi
              -- v ∈ cl M (sing (f i)) ⊆ cl M (imgSubset f basis5)
              have hfi_cl : cl M (imgSubset f basis5) (f i) = true := by
                unfold cl; apply decide_eq_true
                have h1 : M.rk (ins (f i) (imgSubset f basis5)) = R8Matroid.rk (ins i basis5) := by
                  rw [← hpb]; change M.rk _ = M.rk (imgSubset f (ins i basis5)); rw [imgSubset_ins]
                have h2 : M.rk (imgSubset f basis5) = R8Matroid.rk basis5 := by
                  rw [← hpb]; rfl
                have h3 : ∀ x : Fin 8, R8Matroid.rk (ins x basis5) = R8Matroid.rk basis5 := by decide
                rw [h1, h2, h3 i]
              have hv_cl : cl M (imgSubset f basis5) v = true := by
                have hv1 : cl M (sing (f i)) v = true := by
                  unfold cl; apply decide_eq_true
                  have hu : ins v (sing (f i)) = union (sing v) (sing (f i)) := by
                    apply subset_ext; intro x; simp [ins, union, sing]
                  rw [hu, hpar, (not_isLoop_iff_rk_one M (f i)).mp (hfnl i)]
                have hsub_fi : sub (sing (f i)) (cl M (imgSubset f basis5)) := fun x hx => by
                  rw [of_decide_eq_true hx]; exact hfi_cl
                have := cl_mono M hsub_fi v hv1; rw [cl_idem] at this; exact this
              -- Since imgSubset f basis5 ⊆ B and B is independent, v ∈ cl M (imgSubset f basis5) implies v ∈ imgSubset f basis5!
              have hsubB : sub (imgSubset f basis5) B := by
                intro y hy; unfold imgSubset basis5 at hy; rw [List.any_eq_true] at hy
                obtain ⟨k, _, hkc⟩ := hy; have ⟨hk, hfk⟩ := (Bool.and_eq_true _ _).mp hkc
                rw [← of_decide_eq_true hfk, hfB k]; exact hk
              have hv_in : imgSubset f basis5 v = true := by
                cases h : imgSubset f basis5 v
                · exfalso
                  have hsub' : sub (ins v (imgSubset f basis5)) B := fun y hy => by
                    unfold ins at hy; rcases (Bool.or_eq_true _ _).mp hy with h1' | h2'
                    · rw [of_decide_eq_true h1']; exact hBv
                    · exact hsubB y h2'
                  have hind1 := (isIndep_iff M _).mp (indep_subset M hB.1 hsub')
                  have hind2 := (isIndep_iff M _).mp (indep_subset M hB.1 hsubB)
                  have hcl_eq' : M.rk (ins v (imgSubset f basis5)) = M.rk (imgSubset f basis5) := of_decide_eq_true hv_cl
                  have hcins := card_ins_of_false h
                  omega
                · rfl
              unfold imgSubset basis5 at hv_in; rw [List.any_eq_true] at hv_in
              obtain ⟨k, _, hkc⟩ := hv_in
              have ⟨hk, hfk⟩ := (Bool.and_eq_true _ _).mp hkc
              have hk_lt : k.val < 5 := of_decide_eq_true hk
              have hki : k ≠ i := fun heq => hi (by rw [← heq]; exact hk_lt)
              have hfk_eq : f k = v := of_decide_eq_true hfk
              have hgk : g k = g i := by
                have hp1 := hpf_g k; rw [hfk_eq] at hp1
                exact Option.some.inj (Eq.trans hp1.symm (of_decide_eq_true hpv))
              exact hki (hginj k i hgk)
        exact ⟨g, hginj, hgB, hpb_g⟩
    · rintro ⟨g, hginj, hgB, hpb_g⟩
      -- Lift g : Fin 8 → Fin m back to f : Fin 8 → Fin n!
      -- For i < 5, g i ∈ imgOpt proj B so pick the unique v ∈ B with proj v = some (g i);
      -- for i ≥ 5, pick repOf (g i) (which has proj = some (g i))!
      rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · exfalso; obtain ⟨v, _⟩ := hsurj (g ⟨0, by decide⟩); have := v.isLt; omega
      · let f : Fin 8 → Fin n := fun i =>
          if i.val < 5 then
            match (List.finRange n).find? (fun v => B v && decide (proj v = some (g i))) with
            | none => ⟨0, hn_pos⟩
            | some v => v
          else
            repOf (g i)
        have hf_proj : ∀ i : Fin 8, proj (f i) = some (g i) := by
          intro i; dsimp only [f]
          by_cases hi : i.val < 5
          · simp only [hi, ↓reduceIte]
            have hmem : imgOpt proj B (g i) = true := by rw [hgB i]; exact decide_eq_true hi
            unfold imgOpt at hmem; rw [List.any_eq_true] at hmem
            obtain ⟨v, _, hvc⟩ := hmem
            cases hf : (List.finRange n).find? (fun v => B v && decide (proj v = some (g i))) with
            | none => exfalso; exact List.find?_eq_none.mp hf v (List.mem_finRange v) hvc
            | some v' =>
              have hfs := List.find?_some hf
              exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hfs).2
          · simp only [hi, ↓reduceIte]; exact hproj_rep (g i)
        have hfinj : ∀ i j : Fin 8, f i = f j → i = j := by
          intro i j hij
          have hp : proj (f i) = proj (f j) := by rw [hij]
          rw [hf_proj i, hf_proj j] at hp
          exact hginj i j (Option.some.inj hp)
        have hfB : ∀ i : Fin 8, B (f i) = decide (i.val < 5) := by
          intro i
          by_cases hi : i.val < 5
          · simp only [decide_eq_true hi]; dsimp only [f]; simp only [hi, ↓reduceIte]
            have hmem : imgOpt proj B (g i) = true := by rw [hgB i]; exact decide_eq_true hi
            unfold imgOpt at hmem; rw [List.any_eq_true] at hmem
            obtain ⟨v, _, hvc⟩ := hmem
            cases hf : (List.finRange n).find? (fun v => B v && decide (proj v = some (g i))) with
            | none => exfalso; exact List.find?_eq_none.mp hf v (List.mem_finRange v) hvc
            | some v' =>
              have hfs := List.find?_some hf
              exact ((Bool.and_eq_true _ _).mp hfs).1
          · simp only [decide_eq_false hi]
            cases hBf : B (f i)
            · rfl
            · exfalso
              have hmem : imgOpt proj B (g i) = true := by
                unfold imgOpt; rw [List.any_eq_true]
                exact ⟨f i, List.mem_finRange (f i), by simp [hBf, hf_proj i]⟩
              rw [hgB i, decide_eq_false hi] at hmem; exact Bool.noConfusion hmem
        have himg_eq : ∀ A : Subset 8, imgOpt proj (imgSubset f A) = imgSubset g A := by
          intro A; apply subset_ext; intro e; unfold imgOpt imgSubset
          cases h : (List.finRange 8).any (fun x => A x && decide (g x = e))
          · cases hex : (List.finRange n).any (fun v => (List.finRange 8).any (fun x => A x && decide (f x = v)) && decide (proj v = some e))
            · rfl
            · exfalso; rw [List.any_eq_true] at hex; obtain ⟨v, _, hvc⟩ := hex
              have ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hvc
              rw [List.any_eq_true] at h1'; obtain ⟨x, _, hxc⟩ := h1'
              have ⟨hAx, hfx⟩ := (Bool.and_eq_true _ _).mp hxc
              rw [← of_decide_eq_true hfx, hf_proj x] at h2'
              have hgxe : g x = e := Option.some.inj (of_decide_eq_true h2')
              have ht : (List.finRange 8).any (fun x => A x && decide (g x = e)) = true := by
                rw [List.any_eq_true]; exact ⟨x, List.mem_finRange x, by simp [hAx, hgxe]⟩
              rw [h] at ht; exact Bool.noConfusion ht
          · rw [List.any_eq_true] at h; obtain ⟨x, _, hxc⟩ := h
            have ⟨hAx, hgxe⟩ := (Bool.and_eq_true _ _).mp hxc
            rw [List.any_eq_true]
            refine ⟨f x, List.mem_finRange (f x), ?_⟩
            rw [Bool.and_eq_true, List.any_eq_true]
            exact ⟨⟨x, List.mem_finRange x, by simp [hAx]⟩, by rw [hf_proj x, of_decide_eq_true hgxe]; simp⟩
        have hpb_f : pullback f M = R8Matroid := by
          apply finMatroid_ext; intro A
          rw [← hpb_g]
          change M.rk (imgSubset f A) = P.rk (imgSubset g A)
          rw [hrk (imgSubset f A), himg_eq A]
        exact ⟨f, hfinj, hfB, hpb_f⟩
  have hbasis_lift : ∀ Bbar : Subset m, IsBasis P Bbar → ∃ B : Subset n, IsBasis M B ∧ imgOpt proj B = Bbar := by
    intro Bbar hBbar
    let B : Subset n := imgSubset repOf Bbar
    have hprojB : imgOpt proj B = Bbar := by
      apply subset_ext; intro e; unfold imgOpt B imgSubset
      cases hBe : Bbar e
      · cases hex : (List.finRange n).any (fun v => (List.finRange m).any (fun x => Bbar x && decide (repOf x = v)) && decide (proj v = some e))
        · rfl
        · exfalso; rw [List.any_eq_true] at hex; obtain ⟨v, _, hvc⟩ := hex
          have ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hvc
          rw [List.any_eq_true] at h1'; obtain ⟨x, _, hxc⟩ := h1'
          have ⟨hBx, hrx⟩ := (Bool.and_eq_true _ _).mp hxc
          rw [← of_decide_eq_true hrx, hproj_rep x] at h2'
          have hxe : x = e := Option.some.inj (of_decide_eq_true h2')
          subst hxe; rw [hBe] at hBx; exact Bool.noConfusion hBx
      · rw [List.any_eq_true]
        refine ⟨repOf e, List.mem_finRange (repOf e), ?_⟩
        rw [Bool.and_eq_true, List.any_eq_true]
        exact ⟨⟨e, List.mem_finRange e, by simp [hBe]⟩, by simp [hproj_rep e]⟩
    have hcardB : card B = card Bbar := card_imgSubset_of_inj hrepOf_inj Bbar
    refine ⟨B, ⟨(isIndep_iff M B).mpr ?_, ?_⟩, hprojB⟩
    · rw [hrk B, hprojB, hcardB, (isIndep_iff P Bbar).mp hBbar.1]
    · rw [hcardB, hBbar.2, hPrank]
  exact ⟨m, P, proj, hP_simple, hPrank, hsurj, hrk, hbasis_iff, hbasis_lift⟩

/-! ## Section 2: Exact `g_1..g_5` Formulas & Unified Flat-Defect Theorem -/

/-- Exact binomial subset count: number of `k`-element subsets of `S` is `binom (card S) k`. -/
theorem count_subsets_of_card : ∀ {n : Nat} (S : Subset n) (k : Nat),
    (allSubsets n).countP (fun A => decide (sub A S) && decide (card A = k)) = binom (card S) k := by
  intro n
  induction n with
  | zero =>
    intro S k
    have hS0 : card S = 0 := rfl
    rw [hS0]
    cases k with
    | zero =>
      change (if decide (sub (fun i => i.elim0) S) && decide (card (fun i => i.elim0) = 0) then 1 else 0) = 1
      have h1 : sub (fun i => i.elim0) S := fun i => i.elim0
      have h2 : card (fun i : Fin 0 => i.elim0) = 0 := rfl
      simp [h1, h2]
    | succ k' =>
      change (if decide (sub (fun i => i.elim0) S) && decide (card (fun i => i.elim0) = k' + 1) then 1 else 0) = 0
      have hc0 : card (fun i : Fin 0 => i.elim0) = 0 := rfl
      rw [hc0]; simp
  | succ n ih =>
    intro S k
    let S' : Subset n := fun i => S i.succ
    have hcardS : card S = (if S ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + card S' := by
      unfold card
      rw [finRange_succ_eq, List.countP_cons]
      have hmap : ((List.finRange n).map Fin.succ).countP S = (List.finRange n).countP S' := by
        have aux : ∀ l : List (Fin n), (l.map Fin.succ).countP S = l.countP S' := by
          intro l; induction l with | nil => rfl | cons a r ihr => simp [List.map_cons, List.countP_cons, S', ihr]
        exact aux (List.finRange n)
      rw [hmap]; cases S ⟨0, Nat.zero_lt_succ n⟩ <;> simp <;> omega
    have hcard_cons : ∀ (b : Bool) (A : Subset n), card (consSubset b A) = (if b then 1 else 0) + card A := by
      intro b A; unfold card
      rw [finRange_succ_eq, List.countP_cons]
      have hmap : ((List.finRange n).map Fin.succ).countP (consSubset b A) = (List.finRange n).countP A := by
        have aux : ∀ l : List (Fin n), (l.map Fin.succ).countP (consSubset b A) = l.countP A := by
          intro l; induction l with | nil => rfl | cons a r ihr => rw [List.map_cons, List.countP_cons, List.countP_cons, ihr]; rfl
        exact aux (List.finRange n)
      rw [hmap]; cases b <;> simp [consSubset] <;> omega
    have hsub_cons : ∀ (b : Bool) (A : Subset n),
        sub (consSubset b A) S ↔ ((b = true → S ⟨0, Nat.zero_lt_succ n⟩ = true) ∧ sub A S') := by
      intro b A
      constructor
      · intro h
        refine ⟨fun hb => h ⟨0, Nat.zero_lt_succ n⟩ hb, fun i hi => h i.succ hi⟩
      · rintro ⟨h0, h'⟩ x hx
        rcases x with ⟨xv, hxv⟩
        cases xv with
        | zero => exact h0 hx
        | succ xv' => exact h' ⟨xv', Nat.lt_of_succ_lt_succ hxv⟩ hx
    change ((allSubsets n).map (consSubset false) ++ (allSubsets n).map (consSubset true)).countP _ = _
    rw [List.countP_append]
    have hmap_c : ∀ (b : Bool),
        ((allSubsets n).map (consSubset b)).countP (fun A => decide (sub A S) && decide (card A = k)) =
        (allSubsets n).countP (fun A => decide (sub (consSubset b A) S) && decide (card (consSubset b A) = k)) := by
      intro b
      have aux : ∀ l : List (Subset n),
          (l.map (consSubset b)).countP (fun A => decide (sub A S) && decide (card A = k)) =
          l.countP (fun A => decide (sub (consSubset b A) S) && decide (card (consSubset b A) = k)) := by
        intro l; induction l with | nil => rfl | cons a r ihr => simp [List.map_cons, List.countP_cons, ihr]
      exact aux (allSubsets n)
    rw [hmap_c false, hmap_c true]
    have hfalse_eq : (allSubsets n).countP (fun A => decide (sub (consSubset false A) S) && decide (card (consSubset false A) = k)) =
        binom (card S') k := by
      rw [← ih S' k]
      have aux : ∀ l : List (Subset n),
          l.countP (fun A => decide (sub (consSubset false A) S) && decide (card (consSubset false A) = k)) =
          l.countP (fun A => decide (sub A S') && decide (card A = k)) := by
        intro l; induction l with
        | nil => rfl
        | cons A r ihr =>
          rw [List.countP_cons, List.countP_cons, ihr]
          have hc := hcard_cons false A; simp at hc
          have hs : decide (sub (consSubset false A) S) = decide (sub A S') := by
            by_cases h : sub A S'
            · rw [decide_eq_true h, decide_eq_true ((hsub_cons false A).mpr ⟨fun h' => Bool.noConfusion h', h⟩)]
            · rw [decide_eq_false h, decide_eq_false (fun h' => h ((hsub_cons false A).mp h').2)]
          rw [hs, hc]
      exact aux (allSubsets n)
    rw [hfalse_eq, hcardS]
    cases hS0 : S ⟨0, Nat.zero_lt_succ n⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have htrue0 : (allSubsets n).countP (fun A => decide (sub (consSubset true A) S) && decide (card (consSubset true A) = k)) = 0 := by
        have aux : ∀ l : List (Subset n),
            l.countP (fun A => decide (sub (consSubset true A) S) && decide (card (consSubset true A) = k)) = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons A r ihr =>
            rw [List.countP_cons, ihr]
            have hns : ¬ sub (consSubset true A) S := fun h => by
              have := ((hsub_cons true A).mp h).1 rfl; rw [hS0] at this; exact Bool.noConfusion this
            simp [hns]
        exact aux (allSubsets n)
      rw [htrue0, Nat.add_zero]
    · simp only [↓reduceIte]
      have h1 : 1 + card S' = card S' + 1 := Nat.add_comm 1 (card S')
      rw [h1]
      cases k with
      | zero =>
        have htrue0 : (allSubsets n).countP (fun A => decide (sub (consSubset true A) S) && decide (card (consSubset true A) = 0)) = 0 := by
          have aux : ∀ l : List (Subset n),
              l.countP (fun A => decide (sub (consSubset true A) S) && decide (card (consSubset true A) = 0)) = 0 := by
            intro l; induction l with
            | nil => rfl
            | cons A r ihr =>
              rw [List.countP_cons, ihr]
              have hc := hcard_cons true A; simp at hc
              have hne : card (consSubset true A) ≠ 0 := by omega
              simp [hne]
          exact aux (allSubsets n)
        rw [htrue0, Nat.add_zero, binom_zero_right, binom_zero_right]
      | succ k' =>
        have htrue_eq : (allSubsets n).countP (fun A => decide (sub (consSubset true A) S) && decide (card (consSubset true A) = k' + 1)) =
            binom (card S') k' := by
          rw [← ih S' k']
          have aux : ∀ l : List (Subset n),
              l.countP (fun A => decide (sub (consSubset true A) S) && decide (card (consSubset true A) = k' + 1)) =
              l.countP (fun A => decide (sub A S') && decide (card A = k')) := by
            intro l; induction l with
            | nil => rfl
            | cons A r ihr =>
              rw [List.countP_cons, List.countP_cons, ihr]
              have hc := hcard_cons true A; simp at hc
              have hs : decide (sub (consSubset true A) S) = decide (sub A S') := by
                by_cases h : sub A S'
                · rw [decide_eq_true h, decide_eq_true ((hsub_cons true A).mpr ⟨fun _ => hS0, h⟩)]
                · rw [decide_eq_false h, decide_eq_false (fun h' => h ((hsub_cons true A).mp h').2)]
              have hceq : decide (card (consSubset true A) = k' + 1) = decide (card A = k') := by
                by_cases h : card A = k' <;> simp [h, hc] <;> omega
              rw [hs, hceq]
          exact aux (allSubsets n)
        rw [htrue_eq, binom_succ_succ]; omega

/-- Number of dependent `k`-element subsets of `nonloops M`. -/
def depCount {n : Nat} (M : FinMatroid n) (k : Nat) : Nat :=
  (allSubsets n).countP (fun A => decide (sub A (nonloops M)) && !M.isIndep A && decide (card A = k))

theorem fCoeff_add_depCount {n : Nat} (M : FinMatroid n) (k : Nat) :
    M.fCoeff k + depCount M k = binom (nonloopCount M) k := by
  rw [← card_nonloops M, ← count_subsets_of_card (nonloops M) k]
  unfold FinMatroid.fCoeff depCount
  have aux : ∀ l : List (Subset n),
      l.countP (fun A => M.isIndep A && decide (card A = k)) +
      l.countP (fun A => decide (sub A (nonloops M)) && !M.isIndep A && decide (card A = k)) =
      l.countP (fun A => decide (sub A (nonloops M)) && decide (card A = k)) := by
    intro l; induction l with
    | nil => rfl
    | cons A r ih =>
      rw [List.countP_cons, List.countP_cons, List.countP_cons]
      cases hi : M.isIndep A
      · cases hs : decide (sub A (nonloops M)) <;> cases hc : decide (card A = k) <;> simp [ih] <;> omega
      · have hsub := sub_nonloops_of_isIndep M hi
        simp only [decide_eq_true hsub, Bool.true_and, Bool.not_true, Bool.false_and]
        cases hc : decide (card A = k) <;> simp [ih] <;> omega
  exact aux (allSubsets n)

theorem depCount_zero {n : Nat} (M : FinMatroid n) : depCount M 0 = 0 := by
  unfold depCount
  have aux : ∀ l : List (Subset n),
      l.countP (fun A => decide (sub A (nonloops M)) && !M.isIndep A && decide (card A = 0)) = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons A r ih =>
      rw [List.countP_cons, ih]
      by_cases hc : card A = 0
      · have hA : A = emptySet := card_eq_zero_iff.mp hc
        rw [hA, indep_empty M]; simp
      · simp [hc]
  exact aux (allSubsets n)

theorem depCount_one {n : Nat} (M : FinMatroid n) : depCount M 1 = 0 := by
  unfold depCount
  have aux : ∀ l : List (Subset n),
      l.countP (fun A => decide (sub A (nonloops M)) && !M.isIndep A && decide (card A = 1)) = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons A r ih =>
      rw [List.countP_cons, ih]
      by_cases h1 : sub A (nonloops M) ∧ card A = 1
      · obtain ⟨e, heA, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
        have hAsing : A = sing e := (eq_of_sub_of_card_eq (fun x hx => by rw [of_decide_eq_true hx]; exact heA) (by rw [card_sing]; omega)).symm
        have hnl : ¬ IsLoop M e := (mem_nonloops_iff M e).mp (h1.1 e heA)
        have hind : M.isIndep A = true := by
          rw [isIndep_iff, hAsing, card_sing, (not_isLoop_iff_rk_one M e).mp hnl]
        simp [hind]
      · cases hs : decide (sub A (nonloops M))
        · simp
        · cases hc : decide (card A = 1)
          · simp
          · exact absurd ⟨of_decide_eq_true hs, of_decide_eq_true hc⟩ h1
  exact aux (allSubsets n)

theorem fCoeff_zero_eq {n : Nat} (M : FinMatroid n) : M.fCoeff 0 = 1 := by
  have h := fCoeff_add_depCount M 0
  rw [depCount_zero] at h
  have hb : binom (nonloopCount M) 0 = 1 := binom_zero_right _
  omega

theorem fCoeff_one_eq {n : Nat} (M : FinMatroid n) : M.fCoeff 1 = nonloopCount M := by
  have h := fCoeff_add_depCount M 1
  rw [depCount_one, binom_one_right] at h
  omega

-- Closed-form binomial identities for degrees 2, 3, 4, 5
theorem binom_two_mul_int (x : Nat) : 2 * (binom x 2 : Int) = (x : Int) * ((x : Int) - 1) := by
  induction x with
  | zero => decide
  | succ k ih =>
    have h1 : binom (k + 1) 2 = binom k 1 + binom k 2 := binom_succ_succ k 1
    rw [binom_one_right] at h1
    rw [h1, Int.natCast_add, Int.natCast_add]; grind

theorem binom_three_mul_int (x : Nat) :
    6 * (binom x 3 : Int) = (x : Int) * ((x : Int) - 1) * ((x : Int) - 2) := by
  induction x with
  | zero => decide
  | succ k ih =>
    have h1 : binom (k + 1) 3 = binom k 2 + binom k 3 := binom_succ_succ k 2
    have h2 := binom_two_mul_int k
    rw [h1, Int.natCast_add, Int.natCast_add]; grind

theorem binom_four_mul_int (x : Nat) :
    24 * (binom x 4 : Int) = (x : Int) * ((x : Int) - 1) * ((x : Int) - 2) * ((x : Int) - 3) := by
  induction x with
  | zero => decide
  | succ k ih =>
    have h1 : binom (k + 1) 4 = binom k 3 + binom k 4 := binom_succ_succ k 3
    have h2 := binom_three_mul_int k
    rw [h1, Int.natCast_add, Int.natCast_add]; grind

theorem binom_five_mul_int (x : Nat) :
    120 * (binom x 5 : Int) = (x : Int) * ((x : Int) - 1) * ((x : Int) - 2) * ((x : Int) - 3) * ((x : Int) - 4) := by
  induction x with
  | zero => decide
  | succ k ih =>
    have h1 : binom (k + 1) 5 = binom k 4 + binom k 5 := binom_succ_succ k 4
    have h2 := binom_four_mul_int k
    rw [h1, Int.natCast_add, Int.natCast_add]; grind

-- Explicit expanded forms of hCoeff 0..5 and gCoeff 1..5
theorem hCoeff_one_eq {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank) :
    M.hCoeff 1 = (M.fCoeff 1 : Int) - (M.rank : Int) := by
  unfold FinMatroid.hCoeff
  simp only [hr, ↓reduceIte]
  have hr2 : List.range 2 = [0, 1] := rfl
  rw [hr2]; simp only [List.foldl_cons, List.foldl_nil, Nat.sub_zero, Nat.sub_self,
    binom_one_right, fCoeff_zero_eq]
  have h1 : negOnePow 1 = -1 := rfl
  have h0 : negOnePow 0 = 1 := rfl
  have hb0 : binom (M.rank - 1) 0 = 1 := binom_zero_right _
  rw [h1, h0, hb0]; omega

theorem hCoeff_two_eq {n : Nat} (M : FinMatroid n) (hr : 2 ≤ M.rank) :
    M.hCoeff 2 = (M.fCoeff 2 : Int) - ((M.rank - 1 : Nat) : Int) * (M.fCoeff 1 : Int) + (binom M.rank 2 : Int) := by
  unfold FinMatroid.hCoeff
  simp only [hr, ↓reduceIte]
  have hr3 : List.range 3 = [0, 1, 2] := rfl
  rw [hr3]; simp only [List.foldl_cons, List.foldl_nil, Nat.sub_zero, Nat.sub_self, fCoeff_zero_eq]
  have h2 : negOnePow 2 = 1 := rfl
  have h1 : negOnePow (2 - 1) = -1 := rfl
  have h0 : negOnePow 0 = 1 := rfl
  have hb1 : binom (M.rank - 1) (2 - 1) = M.rank - 1 := binom_one_right _
  have hb0 : binom (M.rank - 2) 0 = 1 := binom_zero_right _
  rw [h2, h1, h0, hb1, hb0]; grind

theorem hCoeff_three_eq {n : Nat} (M : FinMatroid n) (hr : 3 ≤ M.rank) :
    M.hCoeff 3 = (M.fCoeff 3 : Int) - ((M.rank - 2 : Nat) : Int) * (M.fCoeff 2 : Int) +
      (binom (M.rank - 1) 2 : Int) * (M.fCoeff 1 : Int) - (binom M.rank 3 : Int) := by
  unfold FinMatroid.hCoeff
  simp only [hr, ↓reduceIte]
  have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hr4]; simp only [List.foldl_cons, List.foldl_nil, Nat.sub_zero, Nat.sub_self, fCoeff_zero_eq]
  have h3 : negOnePow 3 = -1 := rfl
  have h2 : negOnePow (3 - 1) = 1 := rfl
  have h1 : negOnePow (3 - 2) = -1 := rfl
  have h0 : negOnePow 0 = 1 := rfl
  have hb2 : binom (M.rank - 1) (3 - 1) = binom (M.rank - 1) 2 := rfl
  have hb1 : binom (M.rank - 2) (3 - 2) = M.rank - 2 := binom_one_right _
  have hb0 : binom (M.rank - 3) 0 = 1 := binom_zero_right _
  rw [h3, h2, h1, h0, hb2, hb1, hb0]; grind

theorem hCoeff_four_eq {n : Nat} (M : FinMatroid n) (hr : 4 ≤ M.rank) :
    M.hCoeff 4 = (M.fCoeff 4 : Int) - ((M.rank - 3 : Nat) : Int) * (M.fCoeff 3 : Int) +
      (binom (M.rank - 2) 2 : Int) * (M.fCoeff 2 : Int) -
      (binom (M.rank - 1) 3 : Int) * (M.fCoeff 1 : Int) + (binom M.rank 4 : Int) := by
  unfold FinMatroid.hCoeff
  simp only [hr, ↓reduceIte]
  have hr5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  rw [hr5]; simp only [List.foldl_cons, List.foldl_nil, Nat.sub_zero, Nat.sub_self, fCoeff_zero_eq]
  have h4 : negOnePow 4 = 1 := rfl
  have h3 : negOnePow (4 - 1) = -1 := rfl
  have h2 : negOnePow (4 - 2) = 1 := rfl
  have h1 : negOnePow (4 - 3) = -1 := rfl
  have h0 : negOnePow 0 = 1 := rfl
  have hb3 : binom (M.rank - 1) (4 - 1) = binom (M.rank - 1) 3 := rfl
  have hb2 : binom (M.rank - 2) (4 - 2) = binom (M.rank - 2) 2 := rfl
  have hb1 : binom (M.rank - 3) (4 - 3) = M.rank - 3 := binom_one_right _
  have hb0 : binom (M.rank - 4) 0 = 1 := binom_zero_right _
  rw [h4, h3, h2, h1, h0, hb3, hb2, hb1, hb0]; grind

theorem hCoeff_five_eq {n : Nat} (M : FinMatroid n) (hr : 5 ≤ M.rank) :
    M.hCoeff 5 = (M.fCoeff 5 : Int) - ((M.rank - 4 : Nat) : Int) * (M.fCoeff 4 : Int) +
      (binom (M.rank - 3) 2 : Int) * (M.fCoeff 3 : Int) -
      (binom (M.rank - 2) 3 : Int) * (M.fCoeff 2 : Int) +
      (binom (M.rank - 1) 4 : Int) * (M.fCoeff 1 : Int) - (binom M.rank 5 : Int) := by
  unfold FinMatroid.hCoeff
  simp only [hr, ↓reduceIte]
  have hr6 : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
  rw [hr6]; simp only [List.foldl_cons, List.foldl_nil, Nat.sub_zero, Nat.sub_self, fCoeff_zero_eq]
  have h5 : negOnePow 5 = -1 := rfl
  have h4 : negOnePow (5 - 1) = 1 := rfl
  have h3 : negOnePow (5 - 2) = -1 := rfl
  have h2 : negOnePow (5 - 3) = 1 := rfl
  have h1 : negOnePow (5 - 4) = -1 := rfl
  have h0 : negOnePow 0 = 1 := rfl
  have hb4 : binom (M.rank - 1) (5 - 1) = binom (M.rank - 1) 4 := rfl
  have hb3 : binom (M.rank - 2) (5 - 2) = binom (M.rank - 2) 3 := rfl
  have hb2 : binom (M.rank - 3) (5 - 3) = binom (M.rank - 3) 2 := rfl
  have hb1 : binom (M.rank - 4) (5 - 4) = M.rank - 4 := binom_one_right _
  have hb0 : binom (M.rank - 5) 0 = 1 := binom_zero_right _
  rw [h5, h4, h3, h2, h1, h0, hb4, hb3, hb2, hb1, hb0]; grind

theorem gCoeff_one_eq {n : Nat} (M : FinMatroid n) (hr : 1 ≤ M.rank) :
    M.gCoeff 1 = (nonloopCount M : Int) - (M.rank + 1 : Int) := by
  simp only [FinMatroid.gCoeff]
  rw [hCoeff_one_eq M hr, hCoeff_zero M, fCoeff_one_eq M]; omega

theorem gCoeff_two_eq {n : Nat} (M : FinMatroid n) (hr : 2 ≤ M.rank)
    (hm : M.rank + 1 ≤ nonloopCount M) :
    let v := nonloopCount M - (M.rank + 1)
    M.gCoeff 2 = (binom (v + 1) 2 : Int) - (depCount M 2 : Int) := by
  intro v
  simp only [FinMatroid.gCoeff]
  rw [hCoeff_two_eq M hr, hCoeff_one_eq M (by omega), fCoeff_one_eq M]
  have hf2 : (M.fCoeff 2 : Int) = (binom (nonloopCount M) 2 : Int) - (depCount M 2 : Int) := by
    have := fCoeff_add_depCount M 2; omega
  rw [hf2]
  have hb1 := binom_two_mul_int (nonloopCount M)
  have hb2 := binom_two_mul_int M.rank
  have hb3 := binom_two_mul_int (v + 1)
  have hveq : (nonloopCount M : Int) = (v : Int) + (M.rank : Int) + 1 := by
    change (nonloopCount M : Int) = ((nonloopCount M - (M.rank + 1) : Nat) : Int) + (M.rank : Int) + 1; omega
  have hr1 : ((M.rank - 1 : Nat) : Int) = (M.rank : Int) - 1 := by omega
  rw [hr1]; grind

theorem gCoeff_three_eq {n : Nat} (M : FinMatroid n) (hr : 3 ≤ M.rank)
    (hm : M.rank + 1 ≤ nonloopCount M) :
    let v := nonloopCount M - (M.rank + 1)
    M.gCoeff 3 = (binom (v + 2) 3 : Int) -
      ((depCount M 3 : Int) - ((M.rank - 1 : Nat) : Int) * (depCount M 2 : Int)) := by
  intro v
  simp only [FinMatroid.gCoeff]
  rw [hCoeff_three_eq M hr, hCoeff_two_eq M (by omega), fCoeff_one_eq M]
  have hf2 : (M.fCoeff 2 : Int) = (binom (nonloopCount M) 2 : Int) - (depCount M 2 : Int) := by
    have := fCoeff_add_depCount M 2; omega
  have hf3 : (M.fCoeff 3 : Int) = (binom (nonloopCount M) 3 : Int) - (depCount M 3 : Int) := by
    have := fCoeff_add_depCount M 3; omega
  rw [hf2, hf3]
  have hb2m := binom_two_mul_int (nonloopCount M)
  have hb3m := binom_three_mul_int (nonloopCount M)
  have hb2r := binom_two_mul_int M.rank
  have hb2r1 := binom_two_mul_int (M.rank - 1)
  have hb3r := binom_three_mul_int M.rank
  have hb3v := binom_three_mul_int (v + 2)
  have hveq : (nonloopCount M : Int) = (v : Int) + (M.rank : Int) + 1 := by
    change (nonloopCount M : Int) = ((nonloopCount M - (M.rank + 1) : Nat) : Int) + (M.rank : Int) + 1; omega
  have hr1 : ((M.rank - 1 : Nat) : Int) = (M.rank : Int) - 1 := by omega
  have hr2 : ((M.rank - 2 : Nat) : Int) = (M.rank : Int) - 2 := by omega
  simp only [hr1, hr2, Int.natCast_add] at hb2r1 hb3v ⊢
  have hL : 6 * ((binom (nonloopCount M) 3 : Int) - (depCount M 3 : Int) -
      ((M.rank : Int) - 2) * ((binom (nonloopCount M) 2 : Int) - (depCount M 2 : Int)) +
      (binom (M.rank - 1) 2 : Int) * (nonloopCount M : Int) - (binom M.rank 3 : Int) -
      ((binom (nonloopCount M) 2 : Int) - (depCount M 2 : Int) -
      ((M.rank : Int) - 1) * (nonloopCount M : Int) + (binom M.rank 2 : Int))) =
    (6 * (binom (nonloopCount M) 3 : Int)) - 3 * ((M.rank : Int) - 1) * (2 * (binom (nonloopCount M) 2 : Int)) +
    3 * (2 * (binom (M.rank - 1) 2 : Int)) * (nonloopCount M : Int) - (6 * (binom M.rank 3 : Int)) -
    3 * (2 * (binom M.rank 2 : Int)) + 6 * ((M.rank : Int) - 1) * (nonloopCount M : Int) +
    6 * ((M.rank : Int) - 1) * (depCount M 2 : Int) - 6 * (depCount M 3 : Int) := by grind
  have hR : 6 * ((binom (v + 2) 3 : Int) - ((depCount M 3 : Int) - ((M.rank : Int) - 1) * (depCount M 2 : Int))) =
    (6 * (binom (v + 2) 3 : Int)) - 6 * (depCount M 3 : Int) + 6 * ((M.rank : Int) - 1) * (depCount M 2 : Int) := by grind
  rw [hb3m, hb2m, hb2r1, hb3r, hb2r] at hL
  rw [hb3v] at hR
  have hLR : 6 * ((binom (nonloopCount M) 3 : Int) - (depCount M 3 : Int) -
      ((M.rank : Int) - 2) * ((binom (nonloopCount M) 2 : Int) - (depCount M 2 : Int)) +
      (binom (M.rank - 1) 2 : Int) * (nonloopCount M : Int) - (binom M.rank 3 : Int) -
      ((binom (nonloopCount M) 2 : Int) - (depCount M 2 : Int) -
      ((M.rank : Int) - 1) * (nonloopCount M : Int) + (binom M.rank 2 : Int))) =
    6 * ((binom (v + 2) 3 : Int) - ((depCount M 3 : Int) - ((M.rank : Int) - 1) * (depCount M 2 : Int))) := by
    rw [hL, hR, hveq]; grind
  omega

theorem gCoeff_four_eq_of_d2_zero {n : Nat} (M : FinMatroid n) (hr : 4 ≤ M.rank)
    (hm : M.rank + 1 ≤ nonloopCount M) (hd2 : depCount M 2 = 0) :
    let v := nonloopCount M - (M.rank + 1)
    M.gCoeff 4 = (binom (v + 3) 4 : Int) -
      ((depCount M 4 : Int) - ((M.rank - 2 : Nat) : Int) * (depCount M 3 : Int)) := by
  intro v
  simp only [FinMatroid.gCoeff]
  rw [hCoeff_four_eq M hr, hCoeff_three_eq M (by omega), fCoeff_one_eq M]
  have hf2 : (M.fCoeff 2 : Int) = (binom (nonloopCount M) 2 : Int) := by
    have := fCoeff_add_depCount M 2; rw [hd2] at this; omega
  have hf3 : (M.fCoeff 3 : Int) = (binom (nonloopCount M) 3 : Int) - (depCount M 3 : Int) := by
    have := fCoeff_add_depCount M 3; omega
  have hf4 : (M.fCoeff 4 : Int) = (binom (nonloopCount M) 4 : Int) - (depCount M 4 : Int) := by
    have := fCoeff_add_depCount M 4; omega
  rw [hf2, hf3, hf4]
  have hb2m := binom_two_mul_int (nonloopCount M)
  have hb3m := binom_three_mul_int (nonloopCount M)
  have hb4m := binom_four_mul_int (nonloopCount M)
  have hb2r1 := binom_two_mul_int (M.rank - 1)
  have hb2r2 := binom_two_mul_int (M.rank - 2)
  have hb3r := binom_three_mul_int M.rank
  have hb3r1 := binom_three_mul_int (M.rank - 1)
  have hb4r := binom_four_mul_int M.rank
  have hb4v := binom_four_mul_int (v + 3)
  have hveq : (nonloopCount M : Int) = (v : Int) + (M.rank : Int) + 1 := by
    change (nonloopCount M : Int) = ((nonloopCount M - (M.rank + 1) : Nat) : Int) + (M.rank : Int) + 1; omega
  have hr1 : ((M.rank - 1 : Nat) : Int) = (M.rank : Int) - 1 := by omega
  have hr2 : ((M.rank - 2 : Nat) : Int) = (M.rank : Int) - 2 := by omega
  have hr3 : ((M.rank - 3 : Nat) : Int) = (M.rank : Int) - 3 := by omega
  simp only [hr1, hr2, hr3, Int.natCast_add] at hb2r1 hb2r2 hb3r1 hb4v ⊢
  have hL : 24 * ((binom (nonloopCount M) 4 : Int) - (depCount M 4 : Int) -
      ((M.rank : Int) - 3) * ((binom (nonloopCount M) 3 : Int) - (depCount M 3 : Int)) +
      (binom (M.rank - 2) 2 : Int) * (binom (nonloopCount M) 2 : Int) -
      (binom (M.rank - 1) 3 : Int) * (nonloopCount M : Int) + (binom M.rank 4 : Int) -
      ((binom (nonloopCount M) 3 : Int) - (depCount M 3 : Int) -
      ((M.rank : Int) - 2) * (binom (nonloopCount M) 2 : Int) +
      (binom (M.rank - 1) 2 : Int) * (nonloopCount M : Int) - (binom M.rank 3 : Int))) =
    (24 * (binom (nonloopCount M) 4 : Int)) - 4 * ((M.rank : Int) - 2) * (6 * (binom (nonloopCount M) 3 : Int)) +
    6 * (2 * (binom (M.rank - 2) 2 : Int)) * (2 * (binom (nonloopCount M) 2 : Int)) +
    12 * ((M.rank : Int) - 2) * (2 * (binom (nonloopCount M) 2 : Int)) -
    4 * (6 * (binom (M.rank - 1) 3 : Int)) * (nonloopCount M : Int) -
    12 * (2 * (binom (M.rank - 1) 2 : Int)) * (nonloopCount M : Int) +
    (24 * (binom M.rank 4 : Int)) + 4 * (6 * (binom M.rank 3 : Int)) +
    24 * ((M.rank : Int) - 2) * (depCount M 3 : Int) - 24 * (depCount M 4 : Int) := by grind
  have hR : 24 * ((binom (v + 3) 4 : Int) - ((depCount M 4 : Int) - ((M.rank : Int) - 2) * (depCount M 3 : Int))) =
    (24 * (binom (v + 3) 4 : Int)) - 24 * (depCount M 4 : Int) + 24 * ((M.rank : Int) - 2) * (depCount M 3 : Int) := by grind
  rw [hb4m, hb3m, hb2r2, hb2m, hb3r1, hb2r1, hb4r, hb3r] at hL
  rw [hb4v] at hR
  have hLR : 24 * ((binom (nonloopCount M) 4 : Int) - (depCount M 4 : Int) -
      ((M.rank : Int) - 3) * ((binom (nonloopCount M) 3 : Int) - (depCount M 3 : Int)) +
      (binom (M.rank - 2) 2 : Int) * (binom (nonloopCount M) 2 : Int) -
      (binom (M.rank - 1) 3 : Int) * (nonloopCount M : Int) + (binom M.rank 4 : Int) -
      ((binom (nonloopCount M) 3 : Int) - (depCount M 3 : Int) -
      ((M.rank : Int) - 2) * (binom (nonloopCount M) 2 : Int) +
      (binom (M.rank - 1) 2 : Int) * (nonloopCount M : Int) - (binom M.rank 3 : Int))) =
    24 * ((binom (v + 3) 4 : Int) - ((depCount M 4 : Int) - ((M.rank : Int) - 2) * (depCount M 3 : Int))) := by
    rw [hL, hR, hveq]; grind
  omega

theorem gCoeff_five_eq_of_d23_zero {n : Nat} (M : FinMatroid n) (hr : 5 ≤ M.rank)
    (hm : M.rank + 1 ≤ nonloopCount M) (hd2 : depCount M 2 = 0) (hd3 : depCount M 3 = 0) :
    let v := nonloopCount M - (M.rank + 1)
    M.gCoeff 5 = (binom (v + 4) 5 : Int) -
      ((depCount M 5 : Int) - ((M.rank - 3 : Nat) : Int) * (depCount M 4 : Int)) := by
  intro v
  simp only [FinMatroid.gCoeff]
  rw [hCoeff_five_eq M hr, hCoeff_four_eq M (by omega), fCoeff_one_eq M]
  have hf2 : (M.fCoeff 2 : Int) = (binom (nonloopCount M) 2 : Int) := by
    have := fCoeff_add_depCount M 2; rw [hd2] at this; omega
  have hf3 : (M.fCoeff 3 : Int) = (binom (nonloopCount M) 3 : Int) := by
    have := fCoeff_add_depCount M 3; rw [hd3] at this; omega
  have hf4 : (M.fCoeff 4 : Int) = (binom (nonloopCount M) 4 : Int) - (depCount M 4 : Int) := by
    have := fCoeff_add_depCount M 4; omega
  have hf5 : (M.fCoeff 5 : Int) = (binom (nonloopCount M) 5 : Int) - (depCount M 5 : Int) := by
    have := fCoeff_add_depCount M 5; omega
  rw [hf2, hf3, hf4, hf5]
  have hb2m := binom_two_mul_int (nonloopCount M)
  have hb3m := binom_three_mul_int (nonloopCount M)
  have hb4m := binom_four_mul_int (nonloopCount M)
  have hb5m := binom_five_mul_int (nonloopCount M)
  have hb2r2 := binom_two_mul_int (M.rank - 2)
  have hb2r3 := binom_two_mul_int (M.rank - 3)
  have hb3r1 := binom_three_mul_int (M.rank - 1)
  have hb3r2 := binom_three_mul_int (M.rank - 2)
  have hb4r := binom_four_mul_int M.rank
  have hb4r1 := binom_four_mul_int (M.rank - 1)
  have hb5r := binom_five_mul_int M.rank
  have hb5v := binom_five_mul_int (v + 4)
  have hveq : (nonloopCount M : Int) = (v : Int) + (M.rank : Int) + 1 := by
    change (nonloopCount M : Int) = ((nonloopCount M - (M.rank + 1) : Nat) : Int) + (M.rank : Int) + 1; omega
  have hr1 : ((M.rank - 1 : Nat) : Int) = (M.rank : Int) - 1 := by omega
  have hr2 : ((M.rank - 2 : Nat) : Int) = (M.rank : Int) - 2 := by omega
  have hr3 : ((M.rank - 3 : Nat) : Int) = (M.rank : Int) - 3 := by omega
  have hr4 : ((M.rank - 4 : Nat) : Int) = (M.rank : Int) - 4 := by omega
  simp only [hr1, hr2, hr3, hr4, Int.natCast_add] at hb2r2 hb2r3 hb3r1 hb3r2 hb4r1 hb5v ⊢
  have hL : 120 * ((binom (nonloopCount M) 5 : Int) - (depCount M 5 : Int) -
      ((M.rank : Int) - 4) * ((binom (nonloopCount M) 4 : Int) - (depCount M 4 : Int)) +
      (binom (M.rank - 3) 2 : Int) * (binom (nonloopCount M) 3 : Int) -
      (binom (M.rank - 2) 3 : Int) * (binom (nonloopCount M) 2 : Int) +
      (binom (M.rank - 1) 4 : Int) * (nonloopCount M : Int) - (binom M.rank 5 : Int) -
      ((binom (nonloopCount M) 4 : Int) - (depCount M 4 : Int) -
      ((M.rank : Int) - 3) * (binom (nonloopCount M) 3 : Int) +
      (binom (M.rank - 2) 2 : Int) * (binom (nonloopCount M) 2 : Int) -
      (binom (M.rank - 1) 3 : Int) * (nonloopCount M : Int) + (binom M.rank 4 : Int))) =
    (120 * (binom (nonloopCount M) 5 : Int)) - 5 * ((M.rank : Int) - 3) * (24 * (binom (nonloopCount M) 4 : Int)) +
    10 * (2 * (binom (M.rank - 3) 2 : Int)) * (6 * (binom (nonloopCount M) 3 : Int)) +
    20 * ((M.rank : Int) - 3) * (6 * (binom (nonloopCount M) 3 : Int)) -
    10 * (6 * (binom (M.rank - 2) 3 : Int)) * (2 * (binom (nonloopCount M) 2 : Int)) -
    30 * (2 * (binom (M.rank - 2) 2 : Int)) * (2 * (binom (nonloopCount M) 2 : Int)) +
    5 * (24 * (binom (M.rank - 1) 4 : Int)) * (nonloopCount M : Int) +
    20 * (6 * (binom (M.rank - 1) 3 : Int)) * (nonloopCount M : Int) -
    (120 * (binom M.rank 5 : Int)) - 5 * (24 * (binom M.rank 4 : Int)) +
    120 * ((M.rank : Int) - 3) * (depCount M 4 : Int) - 120 * (depCount M 5 : Int) := by grind
  have hR : 120 * ((binom (v + 4) 5 : Int) - ((depCount M 5 : Int) - ((M.rank : Int) - 3) * (depCount M 4 : Int))) =
    (120 * (binom (v + 4) 5 : Int)) - 120 * (depCount M 5 : Int) + 120 * ((M.rank : Int) - 3) * (depCount M 4 : Int) := by grind
  rw [hb5m, hb4m, hb2r3, hb3m, hb3r2, hb2m, hb2r2, hb4r1, hb3r1, hb5r, hb4r] at hL
  rw [hb5v] at hR
  have hLR : 120 * ((binom (nonloopCount M) 5 : Int) - (depCount M 5 : Int) -
      ((M.rank : Int) - 4) * ((binom (nonloopCount M) 4 : Int) - (depCount M 4 : Int)) +
      (binom (M.rank - 3) 2 : Int) * (binom (nonloopCount M) 3 : Int) -
      (binom (M.rank - 2) 3 : Int) * (binom (nonloopCount M) 2 : Int) +
      (binom (M.rank - 1) 4 : Int) * (nonloopCount M : Int) - (binom M.rank 5 : Int) -
      ((binom (nonloopCount M) 4 : Int) - (depCount M 4 : Int) -
      ((M.rank : Int) - 3) * (binom (nonloopCount M) 3 : Int) +
      (binom (M.rank - 2) 2 : Int) * (binom (nonloopCount M) 2 : Int) -
      (binom (M.rank - 1) 3 : Int) * (nonloopCount M : Int) + (binom M.rank 4 : Int))) =
    120 * ((binom (v + 4) 5 : Int) - ((depCount M 5 : Int) - ((M.rank : Int) - 3) * (depCount M 4 : Int))) := by
    rw [hL, hR, hveq]; grind
  omega

/-- Nonloop flats of rank `k` in `M`. -/
def flatsOfRank {n : Nat} (M : FinMatroid n) (k : Nat) : List (Subset n) :=
  (allSubsets n).filter (fun F =>
    decide (sub F (nonloops M)) && decide (M.rk F = k) && decide (inter (cl M F) (nonloops M) = F))

theorem mem_flatsOfRank {n : Nat} (M : FinMatroid n) (k : Nat) (F : Subset n) :
    F ∈ flatsOfRank M k ↔
      sub F (nonloops M) ∧ M.rk F = k ∧ inter (cl M F) (nonloops M) = F := by
  unfold flatsOfRank
  rw [List.mem_filter, Bool.and_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨_, ⟨h1, h2⟩, h3⟩
    exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨mem_allSubsets F, ⟨decide_eq_true h1, decide_eq_true h2⟩, decide_eq_true h3⟩

theorem flatsOfRank_nodup {n : Nat} (M : FinMatroid n) (k : Nat) :
    (flatsOfRank M k).Nodup :=
  nodup_filter (allSubsets_nodup n) _

/-- Closure restricted to nonloops produces a flat of the same rank. -/
theorem inter_cl_nonloops_mem_flatsOfRank {n : Nat} (M : FinMatroid n) {A : Subset n} :
    inter (cl M A) (nonloops M) ∈ flatsOfRank M (M.rk A) := by
  rw [mem_flatsOfRank]
  have hsub : sub (inter (cl M A) (nonloops M)) (nonloops M) := fun x hx =>
    ((Bool.and_eq_true _ _).mp hx).2
  have hrk : M.rk (inter (cl M A) (nonloops M)) = M.rk A := by
    rw [← rk_eq_rk_inter_nonloops M (cl M A), rk_cl]
  have hcl : cl M (inter (cl M A) (nonloops M)) = cl M A := by
    apply subset_ext; intro x
    change decide (M.rk (ins x (inter (cl M A) (nonloops M))) = M.rk (inter (cl M A) (nonloops M))) =
           decide (M.rk (ins x A) = M.rk A)
    have h1 : M.rk (ins x (inter (cl M A) (nonloops M))) = M.rk (ins x (cl M A)) := by
      have hsub1 : sub (ins x (inter (cl M A) (nonloops M))) (ins x (cl M A)) := by
        intro y hy; unfold ins at hy ⊢
        exact ((Bool.or_eq_true _ _).mp hy).elim (fun h => by simp [h]) (fun h => by simp [((Bool.and_eq_true _ _).mp h).1])
      have hle1 := M.rk_mono _ _ hsub1
      have hge1 : M.rk (ins x (cl M A)) ≤ M.rk (ins x (inter (cl M A) (nonloops M))) := by
        rw [rk_eq_rk_inter_nonloops M (ins x (cl M A))]
        apply M.rk_mono; intro y hy; unfold inter ins at hy ⊢
        have ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp hy
        rcases (Bool.or_eq_true _ _).mp h1' with hxy | hcy
        · simp [hxy]
        · simp [hcy, h2']
      omega
    have h2 : M.rk (ins x (cl M A)) = M.rk (ins x A) := by
      have hle1 := M.rk_mono (ins x A) (ins x (cl M A)) (fun y hy => by
        unfold ins at hy ⊢; exact ((Bool.or_eq_true _ _).mp hy).elim (fun h => by simp [h]) (fun h => by simp [sub_cl M A y h]))
      have hsub2 : sub (ins x (cl M A)) (cl M (ins x A)) := fun y hy => by
        unfold ins at hy
        rcases (Bool.or_eq_true _ _).mp hy with hxy | hcy
        · rw [of_decide_eq_true hxy]; exact sub_cl M (ins x A) x (by simp [ins])
        · exact cl_mono M (sub_ins x A) y hcy
      have hle2 := M.rk_mono _ _ hsub2; rw [rk_cl] at hle2; omega
    rw [h1, h2, hrk]
  refine ⟨hsub, hrk, ?_⟩
  rw [hcl]

theorem flat_unique_of_sub_rk {n : Nat} (M : FinMatroid n) {k : Nat}
    {A F : Subset n} (hF : F ∈ flatsOfRank M k) (hAF : sub A F) (hrA : M.rk A = k) :
    F = inter (cl M A) (nonloops M) := by
  have ⟨_, hrF, hclF⟩ := (mem_flatsOfRank M k F).mp hF
  have hcl_eq : cl M A = cl M F := by
    apply sub_antisymm (cl_mono M hAF)
    intro x hx
    unfold cl at hx ⊢
    have hle1 := M.rk_mono A (ins x A) (sub_ins x A)
    have hle2 := M.rk_mono (ins x A) (ins x F) (fun y hy => by
      unfold ins at hy ⊢; exact ((Bool.or_eq_true _ _).mp hy).elim (fun h => by simp [h]) (fun h => by simp [hAF y h]))
    have hxF : M.rk (ins x F) = M.rk F := of_decide_eq_true hx
    exact decide_eq_true (by omega)
  rw [← hclF, hcl_eq]

/-- Helper: partition-sum of `countP` over a disjoint `Nodup` family of predicates. -/
theorem countP_eq_sumNat_of_partition {α β : Type} (ls : List α) (fs : List β) (hf_nd : fs.Nodup)
    (P : α → Bool) (Q : β → α → Bool)
    (hcov : ∀ a ∈ ls, P a = true → ∃ b, b ∈ fs ∧ Q b a = true ∧ ∀ b', b' ∈ fs → Q b' a = true → b' = b)
    (hsub : ∀ b ∈ fs, ∀ a ∈ ls, Q b a = true → P a = true) :
    ls.countP P = sumNat (fs.map (fun b => ls.countP (Q b))) := by
  induction ls with
  | nil =>
    have h0 : sumNat (fs.map (fun _ => 0)) = 0 := by rw [sumNat_map_const, Nat.mul_zero]
    exact h0.symm
  | cons a r ih =>
    rw [List.countP_cons]
    have hmap_add : sumNat (fs.map (fun b => (a :: r).countP (Q b))) =
        sumNat (fs.map (fun b => if Q b a then 1 else 0)) + sumNat (fs.map (fun b => r.countP (Q b))) := by
      rw [← sumNat_map_add]
      apply sumNat_map_congr; intro b _; rw [List.countP_cons]; cases Q b a <;> simp <;> omega
    rw [hmap_add, ih (fun x hx hPx => hcov x (List.mem_cons_of_mem a hx) hPx)
                     (fun b hb x hx hQx => hsub b hb x (List.mem_cons_of_mem a hx) hQx)]
    rw [Nat.add_comm (sumNat (fs.map (fun b => if Q b a then 1 else 0)))]
    congr 1
    cases hPa : P a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : sumNat (fs.map (fun b => if Q b a then 1 else 0)) = sumNat (fs.map (fun _ => 0)) := by
        apply sumNat_map_congr; intro b hb
        cases hQb : Q b a
        · rfl
        · exfalso; have := hsub b hb a List.mem_cons_self hQb; rw [hPa] at this; exact Bool.noConfusion this
      rw [h0, sumNat_map_const, Nat.mul_zero]
    · simp only [↓reduceIte]
      obtain ⟨b0, hb0, hQb0, huniq⟩ := hcov a List.mem_cons_self hPa
      have h1 : ∀ l : List β, l.Nodup → b0 ∈ l → (∀ b ∈ l, Q b a = true → b = b0) →
          sumNat (l.map (fun b => if Q b a then 1 else 0)) = 1 := by
        intro l hnd hm hu
        induction l with
        | nil => exact absurd hm List.not_mem_nil
        | cons b rest ihr =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, sumNat_cons]
          rw [List.mem_cons] at hm
          rcases hm with rfl | hrest
          · simp only [hQb0, ↓reduceIte]
            have hz : sumNat (rest.map (fun x => if Q x a then 1 else 0)) = 0 := by
              have h0' : sumNat (rest.map (fun x => if Q x a then 1 else 0)) = sumNat (rest.map (fun _ => 0)) := by
                apply sumNat_map_congr; intro x hx
                cases hQx : Q x a
                · rfl
                · exfalso; have := hu x (List.mem_cons_of_mem b0 hx) hQx; subst this; exact hnd.1 hx
              rw [h0', sumNat_map_const, Nat.mul_zero]
            omega
          · have hQb_f : Q b a = false := by
              cases hQb : Q b a
              · rfl
              · exfalso; have := hu b List.mem_cons_self hQb; subst this; exact hnd.1 hrest
            simp only [hQb_f, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact ihr hnd.2 hrest (fun x hx hQx => hu x (List.mem_cons_of_mem b hx) hQx)
      exact (h1 fs hf_nd hb0 (fun b hb hQb => huniq b hb hQb)).symm

/-- Number of `(q + 1)`-subsets `B ⊆ nonloops M` containing a `q`-subset of `F` (when `F ⊆ nonloops M`). -/
theorem count_q_succ_meeting_flat {n : Nat} (M : FinMatroid n) {F : Subset n} (hFsub : sub F (nonloops M))
    (q : Nat) :
    (allSubsets n).countP (fun B =>
      decide (sub B (nonloops M)) && decide (card B = q + 1) && decide (q ≤ card (inter B F))) =
    (nonloopCount M - card F) * binom (card F) q + binom (card F) (q + 1) := by
  -- Split into |B ∩ F| = q + 1 (i.e. B ⊆ F) and |B ∩ F| = q (1 element in nonloops M \ F)
  have hsplit : ∀ l : List (Subset n),
      l.countP (fun B => decide (sub B (nonloops M)) && decide (card B = q + 1) && decide (q ≤ card (inter B F))) =
      l.countP (fun B => decide (sub B (nonloops M)) && decide (card B = q + 1) && decide (card (inter B F) = q)) +
      l.countP (fun B => decide (sub B (nonloops M)) && decide (card B = q + 1) && decide (card (inter B F) = q + 1)) := by
    intro l; induction l with
    | nil => rfl
    | cons B r ih =>
      rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
      have hle : card (inter B F) ≤ card B := card_mono (fun x hx => ((Bool.and_eq_true _ _).mp hx).1)
      by_cases h1 : sub B (nonloops M) ∧ card B = q + 1
      · simp only [decide_eq_true h1.1, decide_eq_true h1.2, Bool.true_and]
        by_cases hq : card (inter B F) = q
        · simp [hq]; omega
        · by_cases hq1 : card (inter B F) = q + 1
          · simp [hq1, show q ≤ q + 1 by omega]; omega
          · have hlt : ¬ (q ≤ card (inter B F)) := by omega
            simp [hq, hq1, hlt]
      · cases hs : decide (sub B (nonloops M))
        · simp
        · cases hc : decide (card B = q + 1)
          · simp
          · exact absurd ⟨of_decide_eq_true hs, of_decide_eq_true hc⟩ h1
  rw [hsplit (allSubsets n)]
  -- Part 2: |B ∩ F| = q + 1 ↔ B ⊆ F ∧ |B| = q + 1 → count = binom (card F) (q + 1)
  have hpart2 :
      (allSubsets n).countP (fun B => decide (sub B (nonloops M)) && decide (card B = q + 1) && decide (card (inter B F) = q + 1)) =
      binom (card F) (q + 1) := by
    rw [← count_subsets_of_card F (q + 1)]
    have aux : ∀ l : List (Subset n),
        l.countP (fun B => decide (sub B (nonloops M)) && decide (card B = q + 1) && decide (card (inter B F) = q + 1)) =
        l.countP (fun B => decide (sub B F) && decide (card B = q + 1)) := by
      intro l; induction l with
      | nil => rfl
      | cons B r ih =>
        rw [List.countP_cons, List.countP_cons, ih]
        congr 1
        by_cases hc : card B = q + 1
        · simp only [decide_eq_true hc, Bool.and_true]
          by_cases hBF : sub B F
          · have hBn := sub_trans hBF hFsub
            have hi : inter B F = B := by
              apply subset_ext; intro x; unfold inter
              cases hBx : B x; rfl; simp [hBF x hBx]
            simp [hBF, hBn, hi, hc]
          · simp only [decide_eq_false hBF]
            by_cases hBn : sub B (nonloops M)
            · simp only [decide_eq_true hBn, Bool.true_and]
              have hne : card (inter B F) ≠ q + 1 := by
                intro heq
                have hsub_i : sub (inter B F) B := fun x hx => ((Bool.and_eq_true _ _).mp hx).1
                have heqB : inter B F = B := eq_of_sub_of_card_eq hsub_i (by omega)
                exact hBF (fun x hx => by rw [← heqB] at hx; exact ((Bool.and_eq_true _ _).mp hx).2)
              simp [hne]
            · simp [hBn]
        · simp [hc]
    exact aux (allSubsets n)
  -- Part 1: |B ∩ F| = q ∧ B ⊆ nonloops M ∧ |B| = q + 1 ↔ B = ins x A for unique x ∈ nonloops M \ F and A ⊆ F, |A| = q
  have hpart1 :
      (allSubsets n).countP (fun B => decide (sub B (nonloops M)) && decide (card B = q + 1) && decide (card (inter B F) = q)) =
      (nonloopCount M - card F) * binom (card F) q := by
    let outList : List (Fin n) := (List.finRange n).filter (fun x => sdiff (nonloops M) F x)
    have hout_nd : outList.Nodup := nodup_filter (List.nodup_finRange n) _
    have hout_len : outList.length = nonloopCount M - card F := by
      rw [← countP_eq_length_filter]
      change card (sdiff (nonloops M) F) = nonloopCount M - card F
      have hu : union (sdiff (nonloops M) F) F = nonloops M := by
        apply subset_ext; intro x; unfold union sdiff
        cases hnx : nonloops M x
        · cases hFx : F x; rfl; exfalso; have := hFsub x hFx; rw [hnx] at this; exact Bool.noConfusion this
        · cases F x <;> rfl
      have hi : inter (sdiff (nonloops M) F) F = emptySet := by
        apply subset_ext; intro x; unfold inter sdiff emptySet; cases nonloops M x <;> cases F x <;> rfl
      have hci := card_union_add_card_inter (sdiff (nonloops M) F) F
      rw [hu, hi, card_empty, card_nonloops] at hci; omega
    have hpart := countP_eq_sumNat_of_partition (allSubsets n) outList hout_nd
      (fun B => decide (sub B (nonloops M)) && decide (card B = q + 1) && decide (card (inter B F) = q))
      (fun x B => decide (sub B (nonloops M)) && decide (card B = q + 1) && decide (card (inter B F) = q) && B x)
      (fun B _ hB => by
        have ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp hB
        have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
        have hBn := of_decide_eq_true h1
        have hBc := of_decide_eq_true h2
        have hBi := of_decide_eq_true h3
        have hlt : card (inter B F) < card B := by omega
        obtain ⟨x0, hx0B, hx0i⟩ := exists_mem_sdiff_of_card_lt hlt
        have hx0nF : F x0 = false := by
          cases h : F x0; rfl; exfalso; unfold inter at hx0i; rw [hx0B, h] at hx0i; exact Bool.noConfusion hx0i
        have hx0_mem : x0 ∈ outList := List.mem_filter.mpr ⟨List.mem_finRange x0, by unfold sdiff; simp [hBn x0 hx0B, hx0nF]⟩
        refine ⟨x0, hx0_mem, by rw [hB, hx0B]; rfl, ?_⟩
        intro y hy_out hyQ
        have hyB : B y = true := ((Bool.and_eq_true _ _).mp hyQ).2
        have hy_sd := (List.mem_filter.mp hy_out).2
        have hynF : F y = false := eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp hy_sd).2
        by_cases hyx : y = x0
        · exact hyx
        · exfalso
          have hsub_ins : sub (ins y (ins x0 (inter B F))) B := by
            intro z hz; unfold ins at hz
            rcases (Bool.or_eq_true _ _).mp hz with hzy | hz2
            · rw [of_decide_eq_true hzy]; exact hyB
            · rcases (Bool.or_eq_true _ _).mp hz2 with hzx | hzi
              · rw [of_decide_eq_true hzx]; exact hx0B
              · exact ((Bool.and_eq_true _ _).mp hzi).1
          have hc2 : card (ins y (ins x0 (inter B F))) = q + 2 := by
            rw [card_ins_of_false (by unfold ins inter; simp [hyx, hynF]),
                card_ins_of_false (by unfold inter; simp [hx0nF]), hBi]
          have := card_mono hsub_ins; omega)
      (fun x _ B _ hQ => ((Bool.and_eq_true _ _).mp hQ).1)
    rw [hpart]
    have hconst : ∀ x ∈ outList,
        (allSubsets n).countP (fun B => decide (sub B (nonloops M)) && decide (card B = q + 1) && decide (card (inter B F) = q) && B x) =
        binom (card F) q := by
      intro x hx
      have hxsd := (List.mem_filter.mp hx).2
      have hxnl : nonloops M x = true := ((Bool.and_eq_true _ _).mp hxsd).1
      have hxnF : F x = false := eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp hxsd).2
      rw [← count_subsets_of_card F q, countP_eq_length_filter, countP_eq_length_filter]
      apply length_eq_of_nodup_bij (nodup_filter (allSubsets_nodup n) _) (nodup_filter (allSubsets_nodup n) _)
        (fun B => erase B x) (fun A => ins x A)
      · intro B hB
        have hBp := (List.mem_filter.mp hB).2
        have ⟨hB123, hBx⟩ := (Bool.and_eq_true _ _).mp hBp
        have ⟨hB12, hB3⟩ := (Bool.and_eq_true _ _).mp hB123
        have ⟨hB1, hB2⟩ := (Bool.and_eq_true _ _).mp hB12
        have hBc := of_decide_eq_true hB2
        have hBi := of_decide_eq_true hB3
        have hcer := card_erase_of_true hBx
        have hsub_er : sub (inter B F) (erase B x) := by
          intro y hy; have ⟨hyB, hyF⟩ := (Bool.and_eq_true _ _).mp hy
          have hne : y ≠ x := fun h => by subst h; rw [hxnF] at hyF; exact Bool.noConfusion hyF
          unfold erase; simp [hyB, hne]
        have heq_er : inter B F = erase B x := eq_of_sub_of_card_eq hsub_er (by omega)
        refine List.mem_filter.mpr ⟨mem_allSubsets _, ?_⟩
        rw [Bool.and_eq_true]
        refine ⟨decide_eq_true (fun y hy => by rw [← heq_er] at hy; exact ((Bool.and_eq_true _ _).mp hy).2),
                decide_eq_true (by omega)⟩
      · intro A hA
        have ⟨hAF, hAc⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hA).2
        have hAF' := of_decide_eq_true hAF
        have hAc' := of_decide_eq_true hAc
        have hAx : A x = false := by
          cases h : A x; rfl; exfalso; have := hAF' x h; rw [hxnF] at this; exact Bool.noConfusion this
        have hinter : inter (ins x A) F = A := by
          apply subset_ext; intro y; unfold inter ins
          by_cases hyx : y = x
          · subst hyx; simp [hxnF, hAx]
          · cases hAy : A y; simp [hyx]; simp [hyx, hAF' y hAy]
        have hsub_nl : sub (ins x A) (nonloops M) := fun y hy => by
          unfold ins at hy; rcases (Bool.or_eq_true _ _).mp hy with hyx | hAy
          · rw [of_decide_eq_true hyx]; exact hxnl
          · exact hFsub y (hAF' y hAy)
        refine List.mem_filter.mpr ⟨mem_allSubsets _, ?_⟩
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨⟨decide_eq_true hsub_nl, decide_eq_true (by rw [card_ins_of_false hAx, hAc'])⟩,
                decide_eq_true (by rw [hinter, hAc'])⟩, by simp [ins]⟩
      · intro B hB
        have hBx : B x = true := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hB).2).2
        apply subset_ext; intro y; unfold ins erase
        by_cases hyx : y = x
        · subst hyx; simp [hBx]
        · simp [hyx]
      · intro A hA
        have hAF' := of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hA).2).1
        have hAx : A x = false := by
          cases h : A x; rfl; exfalso; have := hAF' x h; rw [hxnF] at this; exact Bool.noConfusion this
        exact erase_ins_of_false hAx
    have hsum : sumNat (outList.map (fun x => (allSubsets n).countP
        (fun B => decide (sub B (nonloops M)) && decide (card B = q + 1) && decide (card (inter B F) = q) && B x))) =
        sumNat (outList.map (fun _ => binom (card F) q)) :=
      sumNat_map_congr hconst
    rw [hsum, sumNat_map_const, hout_len]
  rw [hpart1, hpart2]

/-- Unified flat-partition formulas for `depCount M q` and `depCount M (q + 1)`
    when every subset of `nonloops M` of size `≤ q - 1` is independent (`q ≥ 2`). -/
theorem flat_defect_partition {n : Nat} (M : FinMatroid n) {q : Nat} (hq : 2 ≤ q)
    (hgirth : ∀ A : Subset n, sub A (nonloops M) → card A ≤ q - 1 → M.isIndep A = true) :
    depCount M q = sumNat ((flatsOfRank M (q - 1)).map (fun F => binom (card F) q)) ∧
    sumNat ((flatsOfRank M (q - 1)).map (fun F =>
        (nonloopCount M - card F) * binom (card F) q + binom (card F) (q + 1))) ≤
      depCount M (q + 1) ∧
    (allSubsets n).countP (fun B =>
      decide (sub B (nonloops M)) && decide (card B = q + 1) &&
      (flatsOfRank M (q - 1)).any (fun F => decide (q ≤ card (inter B F)))) =
      sumNat ((flatsOfRank M (q - 1)).map (fun F =>
        (nonloopCount M - card F) * binom (card F) q + binom (card F) (q + 1))) := by
  have h1 : depCount M q = sumNat ((flatsOfRank M (q - 1)).map (fun F => binom (card F) q)) := by
    unfold depCount
    rw [countP_eq_sumNat_of_partition (allSubsets n) (flatsOfRank M (q - 1)) (flatsOfRank_nodup M (q - 1))
      (fun A => decide (sub A (nonloops M)) && !M.isIndep A && decide (card A = q))
      (fun F A => decide (sub A F) && decide (card A = q))]
    · apply sumNat_map_congr; intro F _; exact count_subsets_of_card F q
    · intro A _ hA
      have ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp hA
      have ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp h12
      have hAnl := of_decide_eq_true h1'
      have hAdep : M.isIndep A = false := eq_false_of_not_eq_true h2'
      have hAc := of_decide_eq_true h3
      have hrkA : M.rk A = q - 1 := by
        obtain ⟨e, heA, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
        have hcer := card_erase_of_true heA
        have her_ind := hgirth (erase A e) (sub_trans (erase_sub A e) hAnl) (by omega)
        have her_rk := (isIndep_iff M (erase A e)).mp her_ind
        have hge := M.rk_mono (erase A e) A (erase_sub A e)
        have hle := M.rk_le_card A
        have hne : M.rk A ≠ card A := fun heq => by
          have := (isIndep_iff M A).mpr heq; rw [hAdep] at this; exact Bool.noConfusion this
        omega
      let F0 := inter (cl M A) (nonloops M)
      have hF0_mem : F0 ∈ flatsOfRank M (q - 1) := by
        rw [← hrkA]; exact inter_cl_nonloops_mem_flatsOfRank M
      have hAF0 : sub A F0 := fun x hx => by unfold F0 inter; simp [sub_cl M A x hx, hAnl x hx]
      refine ⟨F0, hF0_mem, by simp [hAF0, hAc], ?_⟩
      intro F hFmem hAFc
      have hAF := of_decide_eq_true ((Bool.and_eq_true _ _).mp hAFc).1
      exact flat_unique_of_sub_rk M hFmem hAF hrkA
    · intro F hF A _ hAFc
      have ⟨hFnl, hFrk, _⟩ := (mem_flatsOfRank M (q - 1) F).mp hF
      have ⟨hAF, hAc⟩ := (Bool.and_eq_true _ _).mp hAFc
      have hAF' := of_decide_eq_true hAF
      have hAc' := of_decide_eq_true hAc
      have hdep : M.isIndep A = false := by
        cases hi : M.isIndep A; rfl; exfalso
        have h1' := (isIndep_iff M A).mp hi
        have h2' := M.rk_mono A F hAF'
        omega
      simp [sub_trans hAF' hFnl, hdep, hAc']
  -- Part 2: every (q+1)-subset B ⊆ nonloops M meeting SOME flat F ∈ flatsOfRank M (q-1) in ≥ q points
  -- meets a UNIQUE such flat F AND is dependent!
  let hasFlat : Subset n → Bool := fun B =>
    decide (sub B (nonloops M)) && decide (card B = q + 1) &&
    (flatsOfRank M (q - 1)).any (fun F => decide (q ≤ card (inter B F)))
  have h2_eq : (allSubsets n).countP hasFlat =
      sumNat ((flatsOfRank M (q - 1)).map (fun F =>
        (nonloopCount M - card F) * binom (card F) q + binom (card F) (q + 1))) := by
    rw [countP_eq_sumNat_of_partition (allSubsets n) (flatsOfRank M (q - 1)) (flatsOfRank_nodup M (q - 1))
      hasFlat
      (fun F B => decide (sub B (nonloops M)) && decide (card B = q + 1) && decide (q ≤ card (inter B F)))]
    · apply sumNat_map_congr; intro F hF
      exact count_q_succ_meeting_flat M ((mem_flatsOfRank M (q - 1) F).mp hF).1 q
    · intro B _ hB
      unfold hasFlat at hB
      have ⟨h12, hany⟩ := (Bool.and_eq_true _ _).mp hB
      have ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp h12
      have hBnl := of_decide_eq_true h1'
      have hBc := of_decide_eq_true h2'
      rw [List.any_eq_true] at hany
      obtain ⟨F0, hF0, hq0⟩ := hany
      refine ⟨F0, hF0, by simp [hBnl, hBc, of_decide_eq_true hq0], ?_⟩
      intro F hF hQF
      have hqF := of_decide_eq_true ((Bool.and_eq_true _ _).mp hQF).2
      -- |B ∩ F0| ≥ q and |B ∩ F| ≥ q inside |B| = q + 1 → |B ∩ F0 ∩ F| ≥ q - 1!
      let I := inter (inter B F0) (inter B F)
      have hcu := card_union_add_card_inter (inter B F0) (inter B F)
      have hsub_u : sub (union (inter B F0) (inter B F)) B := fun x hx => by
        unfold union inter at hx
        rcases (Bool.or_eq_true _ _).mp hx with hL | hR
        · exact ((Bool.and_eq_true _ _).mp hL).1
        · exact ((Bool.and_eq_true _ _).mp hR).1
      have hcu_le := card_mono hsub_u
      have hq0' : q ≤ card (inter B F0) := of_decide_eq_true hq0
      have hI_ge : q - 1 ≤ card I := by change q - 1 ≤ card (inter (inter B F0) (inter B F)); omega
      -- Take a (q - 1)-subset J ⊆ I; by hgirth, J is independent so M.rk J = q - 1!
      have hI_sub_F0 : sub I F0 := fun x hx => ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hx).1).2
      have hI_sub_F : sub I F := fun x hx => ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hx).2).2
      have hI_nl : sub I (nonloops M) := sub_trans hI_sub_F ((mem_flatsOfRank M (q - 1) F).mp hF).1
      -- Pick a subset J ⊆ I of size q - 1
      have hexJ : ∀ (S : Subset n) (t : Nat), t ≤ card S → ∃ J : Subset n, sub J S ∧ card J = t := by
        intro S t
        induction t with
        | zero => intro _; exact ⟨emptySet, sub_empty S, card_empty⟩
        | succ t' iht =>
          intro hle
          obtain ⟨J', hJ'sub, hJ'c⟩ := iht (by omega)
          obtain ⟨x, hxS, hxJ'⟩ := exists_mem_sdiff_of_card_lt (A := J') (B := S) (by omega)
          refine ⟨ins x J', fun y hy => by
            unfold ins at hy; exact ((Bool.or_eq_true _ _).mp hy).elim (fun h => by rw [of_decide_eq_true h]; exact hxS) (fun h => hJ'sub y h),
            by rw [card_ins_of_false hxJ', hJ'c]⟩
      obtain ⟨J, hJI, hJc⟩ := hexJ I (q - 1) hI_ge
      have hJ_rk : M.rk J = q - 1 := by
        have := hgirth J (sub_trans hJI hI_nl) (by omega)
        rw [(isIndep_iff M J).mp this, hJc]
      have hF0_eq := flat_unique_of_sub_rk M hF0 (sub_trans hJI hI_sub_F0) hJ_rk
      have hF_eq := flat_unique_of_sub_rk M hF (sub_trans hJI hI_sub_F) hJ_rk
      rw [hF_eq, ← hF0_eq]
    · intro F hF B _ hQF
      have ⟨h12, hqF⟩ := (Bool.and_eq_true _ _).mp hQF
      unfold hasFlat; rw [Bool.and_eq_true, List.any_eq_true]
      exact ⟨h12, ⟨F, hF, hqF⟩⟩
  have h2_le : (allSubsets n).countP hasFlat ≤ depCount M (q + 1) := by
    unfold depCount
    have aux : ∀ l : List (Subset n),
        l.countP hasFlat ≤ l.countP (fun B => decide (sub B (nonloops M)) && !M.isIndep B && decide (card B = q + 1)) := by
      intro l; induction l with
      | nil => exact Nat.le_refl 0
      | cons B r ih =>
        rw [List.countP_cons, List.countP_cons]
        cases hfB : hasFlat B
        · simp; omega
        · unfold hasFlat at hfB
          have ⟨h12, hany⟩ := (Bool.and_eq_true _ _).mp hfB
          have ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp h12
          rw [List.any_eq_true] at hany
          obtain ⟨F, hF, hqF⟩ := hany
          have hFrk := ((mem_flatsOfRank M (q - 1) F).mp hF).2.1
          have hdep : M.isIndep B = false := by
            cases hi : M.isIndep B; rfl; exfalso
            have hsub_i : sub (inter B F) B := fun x hx => ((Bool.and_eq_true _ _).mp hx).1
            have hind_i := (isIndep_iff M _).mp (indep_subset M hi hsub_i)
            have hle_i := M.rk_mono (inter B F) F (fun x hx => ((Bool.and_eq_true _ _).mp hx).2)
            have hqge := of_decide_eq_true hqF
            omega
          simp [h1', h2', hdep]; omega
    exact aux (allSubsets n)
  exact ⟨h1, by omega, h2_eq⟩

theorem flat_defect_sums {n : Nat} (M : FinMatroid n) {q : Nat} (hq : 2 ≤ q)
    (hgirth : ∀ A : Subset n, sub A (nonloops M) → card A ≤ q - 1 → M.isIndep A = true) :
    depCount M q = sumNat ((flatsOfRank M (q - 1)).map (fun F => binom (card F) q)) ∧
    sumNat ((flatsOfRank M (q - 1)).map (fun F =>
        (nonloopCount M - card F) * binom (card F) q + binom (card F) (q + 1))) ≤
      depCount M (q + 1) := by
  have hp := flat_defect_partition M hq hgirth
  exact ⟨hp.1, hp.2.1⟩

/-- Iterated subadditivity of `phi v q` over a list of flats using `phi_binom_bound` and `phi_subadd`. -/
theorem phi_sum_flats_le {n : Nat} (v q : Nat) (hv : 1 ≤ v) (hq : 1 ≤ q)
    (fs : List (Subset n))
    (hbound : ∀ F ∈ fs, card F ≤ v + q - 1)
    (htot : sumNat (fs.map (fun F => binom (card F) q)) ≤ binom (v + q - 1) q) :
    phi v q (sumNat (fs.map (fun F => binom (card F) q))) ≤
      sumNat (fs.map (fun F => (v + q - card F) * binom (card F) q + binom (card F) (q + 1))) := by
  induction fs with
  | nil =>
    simp only [List.map_nil, sumNat_nil]
    unfold phi
    have hsub : binom (v + q - 1) q - 0 = binom (v + q - 1) q := Nat.sub_zero _
    rw [hsub, mac_binom hq (by omega)]
    have heq : v + q - 1 + 1 = v + q := by omega
    rw [heq, Nat.sub_self]; exact Nat.le_refl 0
  | cons F rest ih =>
    simp only [List.map_cons, sumNat_cons] at htot ⊢
    have hF_le : card F ≤ v + q - 1 := hbound F List.mem_cons_self
    have hsub := phi_subadd hv hq htot
    have hrest := ih (fun G hG => hbound G (List.mem_cons_of_mem F hG)) (by omega)
    have hhead : phi v q (binom (card F) q) ≤
        (v + q - card F) * binom (card F) q + binom (card F) (q + 1) := by
      by_cases hFq : q ≤ card F
      · exact phi_binom_bound hv hq hFq hF_le
      · have hbz : binom (card F) q = 0 := binom_eq_zero_of_lt (by omega)
        rw [hbz]
        unfold phi
        have hsub0 : binom (v + q - 1) q - 0 = binom (v + q - 1) q := Nat.sub_zero _
        rw [hsub0, mac_binom hq (by omega)]
        have heq : v + q - 1 + 1 = v + q := by omega
        rw [heq, Nat.sub_self]; exact Nat.zero_le _
    omega

/-- **Unified Flat-Defect Macaulay Bound** (covers `q = 2` classes, `q = 3` simple lines,
    and `q = 4` triangle-free planes simultaneously!). -/
theorem mac_defect_bound {n : Nat} (M : FinMatroid n) {q : Nat}
    (hq_range : q = 2 ∨ q = 3 ∨ q = 4)
    (hr : q + 1 ≤ M.rank)
    (hm : M.rank + 1 ≤ nonloopCount M)
    (hgirth : ∀ A : Subset n, sub A (nonloops M) → card A ≤ q - 1 → M.isIndep A = true)
    (hflat : ∀ F ∈ flatsOfRank M (q - 1), card F ≤ nonloopCount M - (M.rank + 1) + q - 1)
    (hgq : 0 ≤ M.gCoeff q) :
    (M.gCoeff (q + 1)).toNat ≤ mac q (M.gCoeff q).toNat := by
  let v := nonloopCount M - (M.rank + 1)
  have hq2 : 2 ≤ q := by rcases hq_range with rfl | rfl | rfl <;> omega
  obtain ⟨hdq, hdq1⟩ := flat_defect_sums M hq2 hgirth
  -- Express g_q and g_{q+1} uniformly via our exact formulas
  have hg_formulas :
      M.gCoeff q = (binom (v + q - 1) q : Int) - (depCount M q : Int) ∧
      M.gCoeff (q + 1) = (binom (v + q) (q + 1) : Int) -
        ((depCount M (q + 1) : Int) - ((M.rank + 1 - q : Nat) : Int) * (depCount M q : Int)) := by
    have hd_lt : ∀ k, k ≤ q - 1 → depCount M k = 0 := by
      intro k hk
      unfold depCount
      have aux : ∀ l : List (Subset n),
          l.countP (fun A => decide (sub A (nonloops M)) && !M.isIndep A && decide (card A = k)) = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons A r ih =>
          rw [List.countP_cons, ih]
          by_cases hA : sub A (nonloops M) ∧ card A = k
          · have hind := hgirth A hA.1 (by omega); simp [hind]
          · cases hs : decide (sub A (nonloops M))
            · simp
            · cases hc : decide (card A = k)
              · simp
              · exact absurd ⟨of_decide_eq_true hs, of_decide_eq_true hc⟩ hA
      exact aux (allSubsets n)
    rcases hq_range with rfl | rfl | rfl
    · have h1 := gCoeff_two_eq M (by omega) hm
      have h2 := gCoeff_three_eq M (by omega) hm
      exact ⟨h1, h2⟩
    · have hd2 : depCount M 2 = 0 := hd_lt 2 (by omega)
      have h1 := gCoeff_three_eq M (by omega) hm
      rw [hd2] at h1; simp only [Int.natCast_zero, Int.mul_zero, Int.sub_zero] at h1
      have h2 := gCoeff_four_eq_of_d2_zero M (by omega) hm hd2
      exact ⟨h1, h2⟩
    · have hd2 : depCount M 2 = 0 := hd_lt 2 (by omega)
      have hd3 : depCount M 3 = 0 := hd_lt 3 (by omega)
      have h1 := gCoeff_four_eq_of_d2_zero M (by omega) hm hd2
      rw [hd3] at h1; simp only [Int.natCast_zero, Int.mul_zero, Int.sub_zero] at h1
      have h2 := gCoeff_five_eq_of_d23_zero M (by omega) hm hd2 hd3
      exact ⟨h1, h2⟩
  -- Handle v = 0 vs v ≥ 1
  rcases Nat.eq_zero_or_pos v with hv0 | hv_pos
  · -- When v = 0, every flat F has card F ≤ q - 1, so depCount M q = 0 and binom (q - 1) q = 0!
    have hbz1 : binom (v + q - 1) q = 0 := by rw [hv0, Nat.zero_add]; exact binom_eq_zero_of_lt (by omega)
    have hbz2 : binom (v + q) (q + 1) = 0 := by rw [hv0, Nat.zero_add]; exact binom_eq_zero_of_lt (by omega)
    have hdq0 : depCount M q = 0 := by
      have h1 := hg_formulas.1; rw [hbz1] at h1; omega
    have hgq1_le : M.gCoeff (q + 1) ≤ 0 := by
      have h2 := hg_formulas.2; rw [hbz2, hdq0] at h2; simp at h2; omega
    have hto0 : (M.gCoeff (q + 1)).toNat = 0 := by omega
    rw [hto0]; exact Nat.zero_le _
  · -- v ≥ 1: apply phi_sum_flats_le!
    have hD_le : sumNat ((flatsOfRank M (q - 1)).map (fun F => binom (card F) q)) ≤ binom (v + q - 1) q := by
      have h1 := hg_formulas.1; rw [← hdq]; omega
    have hphi := phi_sum_flats_le v q hv_pos (by omega) (flatsOfRank M (q - 1)) hflat hD_le
    -- Compare sum of ((v + q - card F) * binom (card F) q + binom (card F) (q + 1)) with D_{q+1}!
    have hsum_rel :
        sumNat ((flatsOfRank M (q - 1)).map (fun F => (v + q - card F) * binom (card F) q + binom (card F) (q + 1))) +
        (M.rank + 1 - q) * sumNat ((flatsOfRank M (q - 1)).map (fun F => binom (card F) q)) =
        sumNat ((flatsOfRank M (q - 1)).map (fun F =>
          (nonloopCount M - card F) * binom (card F) q + binom (card F) (q + 1))) := by
      rw [← sumNat_map_mul_left, ← sumNat_map_add]
      apply sumNat_map_congr; intro F hF
      have hFle := hflat F hF
      have hcoeff : (v + q - card F) + (M.rank + 1 - q) = nonloopCount M - card F := by
        change (nonloopCount M - (M.rank + 1) + q - card F) + (M.rank + 1 - q) = nonloopCount M - card F
        omega
      rw [← hcoeff, Nat.add_mul]; omega
    have hgq_nat : (M.gCoeff q).toNat = binom (v + q - 1) q - depCount M q := by
      have h1 := hg_formulas.1; omega
    rw [hgq_nat]
    rw [← hdq] at hphi hsum_rel
    unfold phi at hphi
    have htop := mac_le_binom_top (v := v) (j := q) (D := depCount M q) hv_pos (by omega)
    have h2 := hg_formulas.2
    have hmul_int : ((M.rank + 1 - q : Nat) : Int) * (depCount M q : Int) =
        (((M.rank + 1 - q) * depCount M q : Nat) : Int) := by simp [Int.natCast_mul]
    rw [hmul_int] at h2
    omega


/-! ## Section 3: Parallel Classes, Rank-3/Rank-4 Signs, Eq. (11), and Lemma 6.2 -/

/-- Number of distinct parallel classes (rank-1 nonloop flats) of `M`. -/
def classCount {n : Nat} (M : FinMatroid n) : Nat :=
  (flatsOfRank M 1).length

theorem nonloops_partition_by_classes {n : Nat} (M : FinMatroid n) :
    sumNat ((flatsOfRank M 1).map card) = nonloopCount M := by
  rw [← card_nonloops M]
  unfold card
  have hpart := countP_eq_sumNat_of_partition (List.finRange n) (flatsOfRank M 1) (flatsOfRank_nodup M 1)
    (nonloops M) (fun F x => F x)
    (fun x _ hx => by
      have hnl : ¬ IsLoop M x := (mem_nonloops_iff M x).mp hx
      have hr1 : M.rk (sing x) = 1 := (not_isLoop_iff_rk_one M x).mp hnl
      let F0 := inter (cl M (sing x)) (nonloops M)
      have hF0 : F0 ∈ flatsOfRank M 1 := by
        rw [← hr1]; exact inter_cl_nonloops_mem_flatsOfRank M
      have hxF0 : F0 x = true := by unfold F0 inter; simp [sub_cl M (sing x) x (by simp [sing]), hx]
      refine ⟨F0, hF0, hxF0, ?_⟩
      intro F hF hxF
      exact flat_unique_of_sub_rk M hF (fun y hy => by rw [of_decide_eq_true hy]; exact hxF) hr1)
    (fun F hF x _ hxF => ((mem_flatsOfRank M 1 F).mp hF).1 x hxF)
  exact hpart.symm

theorem class_card_ge_one {n : Nat} (M : FinMatroid n) {F : Subset n} (hF : F ∈ flatsOfRank M 1) :
    1 ≤ card F := by
  have hr := ((mem_flatsOfRank M 1 F).mp hF).2.1
  have hle := M.rk_le_card F; omega

theorem classCount_le_nonloopCount {n : Nat} (M : FinMatroid n) :
    classCount M ≤ nonloopCount M := by
  rw [← nonloops_partition_by_classes M]
  unfold classCount
  have aux : ∀ fs : List (Subset n), (∀ F ∈ fs, 1 ≤ card F) → fs.length ≤ sumNat (fs.map card) := by
    intro fs hge; induction fs with
    | nil => exact Nat.le_refl 0
    | cons F r ih =>
      simp only [List.length_cons, List.map_cons, sumNat_cons]
      have h1 := hge F List.mem_cons_self
      have h2 := ih (fun G hG => hge G (List.mem_cons_of_mem F hG))
      omega
  exact aux (flatsOfRank M 1) (fun F hF => class_card_ge_one M hF)

theorem classCount_ge_rank {n : Nat} (M : FinMatroid n) :
    M.rank ≤ classCount M := by
  obtain ⟨B, hB⟩ := exists_basis_of_subset M fullSet (sub_empty fullSet) (indep_empty M)
  obtain ⟨_, _, hBind, hBcard⟩ := hB
  have hrB : M.rank = card B := by rw [hBcard]; rfl
  -- Map each x ∈ B to its rank-1 flat inter (cl M (sing x)) (nonloops M) ∈ flatsOfRank M 1
  let Blist : List (Fin n) := (List.finRange n).filter B
  have hBnd : Blist.Nodup := nodup_filter (List.nodup_finRange n) B
  have hBlen : Blist.length = M.rank := by rw [hrB]; unfold card; exact (countP_eq_length_filter _ _).symm
  let f : Fin n → Subset n := fun x => inter (cl M (sing x)) (nonloops M)
  have hf_mem : ∀ x ∈ Blist, f x ∈ flatsOfRank M 1 := by
    intro x hx
    have hxB := (List.mem_filter.mp hx).2
    have hnl : ¬ IsLoop M x := (mem_nonloops_iff M x).mp (sub_nonloops_of_isIndep M hBind x hxB)
    have hr1 : M.rk (sing x) = 1 := (not_isLoop_iff_rk_one M x).mp hnl
    change inter (cl M (sing x)) (nonloops M) ∈ flatsOfRank M 1
    rw [← hr1]; exact inter_cl_nonloops_mem_flatsOfRank M
  have hf_inj : ∀ x ∈ Blist, ∀ y ∈ Blist, f x = f y → x = y := by
    intro x hx y hy hfeq
    by_cases hxy : x = y
    · exact hxy
    · exfalso
      have hxB := (List.mem_filter.mp hx).2
      have hyB := (List.mem_filter.mp hy).2
      have hxnl := sub_nonloops_of_isIndep M hBind x hxB
      have hynl := sub_nonloops_of_isIndep M hBind y hyB
      have hy_fx : f x y = true := by
        rw [hfeq]; unfold f inter; simp [sub_cl M (sing y) y (by simp [sing]), hynl]
      have hy_cl : cl M (sing x) y = true := ((Bool.and_eq_true _ _).mp hy_fx).1
      have hrk1 : M.rk (ins y (sing x)) = 1 := by
        unfold cl at hy_cl
        have h1 := of_decide_eq_true hy_cl
        have h2 := (not_isLoop_iff_rk_one M x).mp ((mem_nonloops_iff M x).mp hxnl)
        omega
      have hsub2 : sub (ins y (sing x)) B := fun z hz => by
        unfold ins sing at hz
        exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by rw [of_decide_eq_true h]; exact hyB)
                                                (fun h => by rw [of_decide_eq_true h]; exact hxB)
      have hind2 := (isIndep_iff M _).mp (indep_subset M hBind hsub2)
      have hc2 : card (ins y (sing x)) = 2 := by
        rw [card_ins_of_false (by unfold sing; simp [Ne.symm hxy]), card_sing]
      omega
  have hle_len : ∀ (l : List (Fin n)) (t : List (Subset n)), l.Nodup →
      (∀ x ∈ l, f x ∈ t) → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.length ≤ t.length := by
    intro l t hnd hmem hinj
    have hmap_nd : (l.map f).Nodup := by
      induction l with
      | nil => exact List.nodup_nil
      | cons a r ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 (fun x hx => hmem x (List.mem_cons_of_mem a hx))
          (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
        rw [List.mem_map] at hm
        obtain ⟨b, hb, hfb⟩ := hm
        have hab := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hfb
        subst hab; exact hnd.1 hb
    have hsub_t : ∀ u ∈ l.map f, u ∈ t := by
      intro u hu; rw [List.mem_map] at hu; obtain ⟨x, hx, rfl⟩ := hu; exact hmem x hx
    have hlen_sub : ∀ (a b : List (Subset n)), a.Nodup → (∀ u ∈ a, u ∈ b) → a.length ≤ b.length := by
      intro a
      induction a with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons x rest iha =>
        intro b hnda hsubb
        rw [List.nodup_cons] at hnda
        have hxb : x ∈ b := hsubb x List.mem_cons_self
        let b' := b.filter (fun u => !decide (u = x))
        have hsub' : ∀ u ∈ rest, u ∈ b' := fun u hu => by
          refine List.mem_filter.mpr ⟨hsubb u (List.mem_cons_of_mem x hu), ?_⟩
          have hne : u ≠ x := fun h => by subst h; exact hnda.1 hu
          simp [hne]
        have hlt : b'.length < b.length := by
          clear iha hsub' hsubb hnda
          induction b with
          | nil => exact absurd hxb List.not_mem_nil
          | cons y rb ihb =>
            rw [List.mem_cons] at hxb
            simp only [b', List.filter_cons, List.length_cons]
            by_cases hyx : y = x
            · subst hyx; simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hle_f : (rb.filter (fun u => !decide (u = y))).length ≤ rb.length := List.length_filter_le _ _
              omega
            · have hxf : (!decide (y = x)) = true := by simp [hyx]
              simp only [hxf, ↓reduceIte, List.length_cons]
              rcases hxb with rfl | hrb
              · exact absurd rfl hyx
              · have := ihb hrb; omega
        have := iha b' hnda.2 hsub'
        simp only [List.length_cons]; omega
    have := hlen_sub (l.map f) t hmap_nd hsub_t
    rw [List.length_map] at this; exact this
  rw [← hBlen]; unfold classCount
  exact hle_len Blist (flatsOfRank M 1) hBnd hf_mem hf_inj

theorem classCount_ge_of_hasAtLeastClasses {n : Nat} {M : FinMatroid n} {k : Nat}
    (h : HasAtLeastClasses M k) : k ≤ classCount M := by
  obtain ⟨f, hfnl, hfp⟩ := h
  let g : Fin k → Subset n := fun i => inter (cl M (sing (f i))) (nonloops M)
  have hg_mem : ∀ i ∈ List.finRange k, g i ∈ flatsOfRank M 1 := by
    intro i _
    have hr1 : M.rk (sing (f i)) = 1 := (not_isLoop_iff_rk_one M (f i)).mp (hfnl i)
    change inter (cl M (sing (f i))) (nonloops M) ∈ flatsOfRank M 1
    rw [← hr1]; exact inter_cl_nonloops_mem_flatsOfRank M
  have hg_inj : ∀ i j : Fin k, g i = g j → i = j := by
    intro i j hij
    by_cases hne : i = j
    · exact hne
    · exfalso
      have hnlj : nonloops M (f j) = true := (mem_nonloops_iff M (f j)).mpr (hfnl j)
      have hj_gi : g i (f j) = true := by rw [hij]; unfold g inter; simp [sub_cl M (sing (f j)) (f j) (by simp [sing]), hnlj]
      have hj_cl : cl M (sing (f i)) (f j) = true := ((Bool.and_eq_true _ _).mp hj_gi).1
      have hrk1 : M.rk (ins (f j) (sing (f i))) = 1 := by
        unfold cl at hj_cl
        have h1 := of_decide_eq_true hj_cl
        have h2 := (not_isLoop_iff_rk_one M (f i)).mp (hfnl i)
        omega
      have hu : ins (f j) (sing (f i)) = union (sing (f i)) (sing (f j)) := by
        apply subset_ext; intro x; simp [ins, union, sing, Bool.or_comm]
      rw [hu, hfp i j hne] at hrk1; omega
  have hmap_nd : ((List.finRange k).map g).Nodup := by
    have aux : ∀ l : List (Fin k), l.Nodup → (l.map g).Nodup := by
      intro l hnd; induction l with
      | nil => exact List.nodup_nil
      | cons a r ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2⟩
        rw [List.mem_map] at hm; obtain ⟨b, hb, hgb⟩ := hm
        rw [hg_inj b a hgb] at hb; exact hnd.1 hb
    exact aux (List.finRange k) (List.nodup_finRange k)
  have hlen_sub : ∀ (a b : List (Subset n)), a.Nodup → (∀ u ∈ a, u ∈ b) → a.length ≤ b.length := by
    intro a; induction a with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x rest iha =>
      intro b hnda hsubb; rw [List.nodup_cons] at hnda
      have hxb := hsubb x List.mem_cons_self
      let b' := b.filter (fun u => !decide (u = x))
      have hsub' : ∀ u ∈ rest, u ∈ b' := fun u hu => List.mem_filter.mpr
        ⟨hsubb u (List.mem_cons_of_mem x hu), by simp [show u ≠ x from fun h => by subst h; exact hnda.1 hu]⟩
      have hlt : b'.length < b.length := by
        clear iha hsub' hsubb hnda
        induction b with
        | nil => exact absurd hxb List.not_mem_nil
        | cons y rb ihb =>
          rw [List.mem_cons] at hxb
          simp only [b', List.filter_cons, List.length_cons]
          by_cases hyx : y = x
          · subst hyx; simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have := List.length_filter_le (fun u => !decide (u = y)) rb; omega
          · have hxf : (!decide (y = x)) = true := by simp [hyx]
            simp only [hxf, ↓reduceIte, List.length_cons]
            rcases hxb with rfl | hrb
            · exact absurd rfl hyx
            · have := ihb hrb; omega
      have := iha b' hnda.2 hsub'; simp only [List.length_cons]; omega
  have hle := hlen_sub ((List.finRange k).map g) (flatsOfRank M 1) hmap_nd
    (fun u hu => by rw [List.mem_map] at hu; obtain ⟨i, hi, rfl⟩ := hu; exact hg_mem i hi)
  rw [List.length_map, List.length_finRange] at hle
  exact hle

/-- Every positive-rank coloopless matroid has `M.rank + 1 ≤ nonloopCount M` and `0 ≤ M.gCoeff 1`. -/
theorem nonloopCount_ge_rank_succ_of_coloopless {n : Nat} (M : FinMatroid n)
    (hr : 1 ≤ M.rank) (hcol : IsColoopless M) :
    M.rank + 1 ≤ nonloopCount M := by
  obtain ⟨B, _, _, hBind, hBcard⟩ := exists_basis_of_subset M fullSet (sub_empty fullSet) (indep_empty M)
  have hBrk : card B = M.rank := by rw [hBcard]; rfl
  have hBnl : sub B (nonloops M) := sub_nonloops_of_isIndep M hBind
  obtain ⟨e, heB, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := B) (by rw [card_empty]; omega)
  have hnc : ¬ IsColoop M e := hcol e
  -- Since e is not a coloop, M.rk (erase fullSet e) = M.rank, so erase fullSet e ⊄ B cannot hold:
  -- actually M.rk (erase B e) = M.rank - 1 < M.rank = M.rk (erase fullSet e), so there is a nonloop x ∈ nonloops M \ B!
  have hlt : card B < card (nonloops M) := by
    by_cases heq : card B = card (nonloops M)
    · exfalso
      have hBeq : B = nonloops M := eq_of_sub_of_card_eq hBnl heq
      have hr_er : M.rk (erase fullSet e) = M.rk (erase B e) := by
        rw [rk_eq_rk_inter_nonloops M (erase fullSet e)]
        have hi : inter (erase fullSet e) (nonloops M) = erase B e := by
          apply subset_ext; intro x; unfold inter erase fullSet; rw [hBeq]
          cases nonloops M x <;> cases decide (x = e) <;> rfl
        rw [hi]
      have h1 : M.rk (erase B e) = M.rank - 1 := by
        have := (isIndep_iff M (erase B e)).mp (indep_subset M hBind (erase_sub B e))
        have hc := card_erase_of_true heB; omega
      have h2 : M.rk (erase fullSet e) = M.rank := by
        unfold IsColoop at hnc; have hle := rk_le_rank M (erase fullSet e)
        have h3 := rk_ins_le M e (erase fullSet e)
        have hu : ins e (erase fullSet e) = fullSet := by
          apply subset_ext; intro x; unfold ins erase fullSet; by_cases h : x = e <;> simp [h]
        rw [hu] at h3; change M.rk fullSet ≤ M.rk (erase fullSet e) + 1 at h3; omega
      omega
    · have := card_mono hBnl; omega
  rw [card_nonloops] at hlt; omega

theorem gCoeff_one_nonneg_of_coloopless {n : Nat} (M : FinMatroid n)
    (hr : 1 ≤ M.rank) (hcol : IsColoopless M) :
    0 ≤ M.gCoeff 1 := by
  have hm := nonloopCount_ge_rank_succ_of_coloopless M hr hcol
  rw [gCoeff_one_eq M hr]; omega

/-- For any matroid `M` of rank `≥ 2` with `0 ≤ M.gCoeff 1`, `M.gCoeff 2 ≤ mac 1 (M.gCoeff 1)`. -/
theorem gCoeff_two_le_mac_one {n : Nat} (M : FinMatroid n) (hr : 2 ≤ M.rank)
    (hg1 : 0 ≤ M.gCoeff 1) :
    (M.gCoeff 2).toNat ≤ mac 1 (M.gCoeff 1).toNat := by
  have hm : M.rank + 1 ≤ nonloopCount M := by rw [gCoeff_one_eq M (by omega)] at hg1; omega
  have hg2 := gCoeff_two_eq M hr hm
  have hv_eq : (M.gCoeff 1).toNat = nonloopCount M - (M.rank + 1) := by
    rw [gCoeff_one_eq M (by omega)]; omega
  rw [hv_eq, mac_one]; omega

/-- **At least `d + 1` parallel classes (Section 6.2)**:
    For any matroid `M` of rank `d ≥ 3` with `d + 1 ≤ classCount M`:
    `0 ≤ g_1(M)`, `0 ≤ g_2(M)`, and `(1, g_1, g_2, max(0, g_3))` is a Macaulay sequence. -/
theorem mac_deg3_of_classes_ge {n : Nat} (M : FinMatroid n) (hr : 3 ≤ M.rank)
    (hk : M.rank + 1 ≤ classCount M) :
    0 ≤ M.gCoeff 1 ∧ 0 ≤ M.gCoeff 2 ∧ IsMacSeq 3 (fun j => (M.gCoeff j).toNat) := by
  have hm : M.rank + 1 ≤ nonloopCount M := Nat.le_trans hk (classCount_le_nonloopCount M)
  have hg1 : 0 ≤ M.gCoeff 1 := by rw [gCoeff_one_eq M (by omega)]; omega
  let v := nonloopCount M - (M.rank + 1)
  -- Sum of (card F - 1) over classes F equals nonloopCount M - classCount M ≤ v!
  have hsum_sub1 : sumNat ((flatsOfRank M 1).map (fun F => card F - 1)) ≤ v := by
    have hadd : sumNat ((flatsOfRank M 1).map (fun F => card F - 1)) + classCount M = nonloopCount M := by
      rw [← nonloops_partition_by_classes M]; unfold classCount
      have aux : ∀ fs : List (Subset n), (∀ F ∈ fs, 1 ≤ card F) →
          sumNat (fs.map (fun F => card F - 1)) + fs.length = sumNat (fs.map card) := by
        intro fs hge; induction fs with
        | nil => rfl
        | cons F r ih =>
          simp only [List.map_cons, sumNat_cons, List.length_cons]
          have h1 := hge F List.mem_cons_self
          have h2 := ih (fun G hG => hge G (List.mem_cons_of_mem F hG))
          omega
      exact aux (flatsOfRank M 1) (fun F hF => class_card_ge_one M hF)
    change sumNat ((flatsOfRank M 1).map (fun F => card F - 1)) ≤ nonloopCount M - (M.rank + 1)
    omega
  -- Every class F has card F - 1 ≤ sum ≤ v, hence card F ≤ v + 1!
  have hflat_le : ∀ F ∈ flatsOfRank M 1, card F ≤ v + 1 := by
    intro F hF
    have hmem_le : ∀ (l : List (Subset n)) (G : Subset n), G ∈ l →
        card G - 1 ≤ sumNat (l.map (fun X => card X - 1)) := by
      intro l G hmG; induction l with
      | nil => exact absurd hmG List.not_mem_nil
      | cons X r ih =>
        rw [List.map_cons, sumNat_cons]; rw [List.mem_cons] at hmG
        rcases hmG with rfl | hrG; omega; have := ih hrG; omega
    have h1 := hmem_le (flatsOfRank M 1) F hF
    have h2 := class_card_ge_one M hF
    omega
  -- Superadditivity of mac 1 (= binom (x + 1) 2) gives depCount M 2 = ∑ binom (card F) 2 ≤ binom (v + 1) 2!
  have hgirth2 : ∀ A : Subset n, sub A (nonloops M) → card A ≤ 1 → M.isIndep A = true := by
    intro A hAnl hAc
    rcases Nat.eq_zero_or_pos (card A) with h0 | h1
    · rw [card_eq_zero_iff.mp h0]; exact indep_empty M
    · have hAc1 : card A = 1 := by omega
      obtain ⟨e, heA, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
      have hAsing : A = sing e := (eq_of_sub_of_card_eq (fun x hx => by rw [of_decide_eq_true hx]; exact heA) (by rw [card_sing]; omega)).symm
      rw [isIndep_iff, hAsing, card_sing]
      exact (not_isLoop_iff_rk_one M e).mp ((mem_nonloops_iff M e).mp (hAnl e heA))
  have hd2_eq : depCount M 2 = sumNat ((flatsOfRank M 1).map (fun F => binom (card F) 2)) := (flat_defect_sums M (q := 2) (by omega) hgirth2).1
  have hd2_le : depCount M 2 ≤ binom (v + 1) 2 := by
    rw [hd2_eq]
    have hsup : ∀ fs : List (Subset n), (∀ F ∈ fs, 1 ≤ card F) →
        sumNat (fs.map (fun F => binom (card F) 2)) ≤ mac 1 (sumNat (fs.map (fun F => card F - 1))) := by
      intro fs hge; induction fs with
      | nil => exact Nat.zero_le _
      | cons F r ih =>
        simp only [List.map_cons, sumNat_cons]
        have hF1 := hge F List.mem_cons_self
        have hr1 := ih (fun G hG => hge G (List.mem_cons_of_mem F hG))
        have hF_mac : binom (card F) 2 = mac 1 (card F - 1) := by
          rw [mac_one]; congr 1; omega
        rw [hF_mac]
        have hs := mac_super (d := 1) (by omega) (card F - 1) (sumNat (r.map (fun F => card F - 1)))
        omega
    have h1 := hsup (flatsOfRank M 1) (fun F hF => class_card_ge_one M hF)
    have h2 := mac_mono (d := 1) hsum_sub1
    simp only [mac_one] at h1 h2
    change sumNat ((flatsOfRank M 1).map (fun F => binom (card F) 2)) ≤ binom (v + 1) 2
    omega
  have hg2 : 0 ≤ M.gCoeff 2 := by
    have h1 := gCoeff_two_eq M (by omega) hm; dsimp only at h1; dsimp only [v] at hd2_le; omega
  have hmac3 := mac_defect_bound M (q := 2) (Or.inl rfl) hr hm hgirth2 hflat_le hg2
  refine ⟨hg1, hg2, ?_, ?_⟩
  · change (M.hCoeff 0).toNat = 1; rw [hCoeff_zero M]; rfl
  · intro j hj1 hj3
    have hcases : j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl
    · exact gCoeff_two_le_mac_one M (by omega) hg1
    · exact hmac3

/-- **Coloopless rank-three criterion (Section 6.2 — ZERO Swartz 2003!)**:
    For every coloopless rank-3 matroid `V`, `0 ≤ g_1(V)`, `0 ≤ g_2(V)`, and
    top-clipped `g(V)` is a Macaulay sequence. -/
theorem rank3_coloopless_mac {n : Nat} (V : FinMatroid n) (hr : V.rank = 3)
    (hcol : IsColoopless V) :
    0 ≤ V.gCoeff 1 ∧ 0 ≤ V.gCoeff 2 ∧ IsMacSeq 3 (fun j => (V.gCoeff j).toNat) := by
  by_cases hk4 : 4 ≤ classCount V
  · exact mac_deg3_of_classes_ge V (by omega) (by omega)
  · -- Exactly 3 parallel classes! Since V is coloopless of rank 3, V ≅ U_{1, A+1} ⊕ U_{1, B+1} ⊕ U_{1, C+1}!
    have hk3 : classCount V = 3 := by have := classCount_ge_rank V; omega
    unfold classCount at hk3
    cases hfs : flatsOfRank V 1 with
    | nil => rw [hfs] at hk3; simp at hk3
    | cons F1 rest1 =>
      cases rest1 with
      | nil => rw [hfs] at hk3; simp at hk3
      | cons F2 rest2 =>
        cases rest2 with
        | nil => rw [hfs] at hk3; simp at hk3
        | cons F3 rest3 =>
          cases rest3 with
          | cons _ _ => rw [hfs] at hk3; simp at hk3
          | nil =>
            -- F1, F2, F3 are the 3 distinct rank-1 nonloop flats partitioning nonloops V!
            have hnd := flatsOfRank_nodup V 1
            rw [hfs] at hnd
            rw [List.nodup_cons] at hnd
            have hnd2 := hnd.2; rw [List.nodup_cons] at hnd2
            have hF12 : F1 ≠ F2 := fun h => hnd.1 (by rw [h]; exact List.mem_cons_self)
            have hF13 : F1 ≠ F3 := fun h => hnd.1 (by rw [h]; exact List.mem_cons_of_mem F2 List.mem_cons_self)
            have hF23 : F2 ≠ F3 := fun h => hnd2.1 (by rw [h]; exact List.mem_cons_self)
            have hF1m : F1 ∈ flatsOfRank V 1 := by rw [hfs]; exact List.mem_cons_self
            have hF2m : F2 ∈ flatsOfRank V 1 := by rw [hfs]; exact List.mem_cons_of_mem _ List.mem_cons_self
            have hF3m : F3 ∈ flatsOfRank V 1 := by rw [hfs]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            have hdisj : ∀ (F G : Subset n), F ∈ flatsOfRank V 1 → G ∈ flatsOfRank V 1 → F ≠ G →
                ∀ x, F x = true → G x = false := by
              intro F G hFm hGm hFG x hxF
              cases hxG : G x
              · rfl
              · exfalso
                have hnlx : ¬ IsLoop V x := (mem_nonloops_iff V x).mp (((mem_flatsOfRank V 1 F).mp hFm).1 x hxF)
                have hr1 := (not_isLoop_iff_rk_one V x).mp hnlx
                have h1 := flat_unique_of_sub_rk V hFm (fun y hy => by rw [of_decide_eq_true hy]; exact hxF) hr1
                have h2 := flat_unique_of_sub_rk V hGm (fun y hy => by rw [of_decide_eq_true hy]; exact hxG) hr1
                exact hFG (Eq.trans h1 h2.symm)
            have hcov : ∀ x : Fin n, nonloops V x = true → F1 x = true ∨ F2 x = true ∨ F3 x = true := by
              intro x hx
              have hnlx := (mem_nonloops_iff V x).mp hx
              have hr1 := (not_isLoop_iff_rk_one V x).mp hnlx
              have hm : inter (cl V (sing x)) (nonloops V) ∈ flatsOfRank V 1 := by
                rw [← hr1]; exact inter_cl_nonloops_mem_flatsOfRank V
              rw [hfs] at hm
              have hxin : inter (cl V (sing x)) (nonloops V) x = true := by
                unfold inter; simp [sub_cl V (sing x) x (by simp [sing]), hx]
              rcases List.mem_cons.mp hm with h1 | hm2
              · left; rw [← h1]; exact hxin
              · rcases List.mem_cons.mp hm2 with h2 | hm3
                · right; left; rw [← h2]; exact hxin
                · right; right; rw [← List.mem_singleton.mp hm3]; exact hxin
            -- Every class has size ≥ 2 (if card F = 1, its unique element is a coloop of V!)
            have hge2 : ∀ F ∈ flatsOfRank V 1, 2 ≤ card F := by
              intro F hFm
              have hc1 := class_card_ge_one V hFm
              by_cases h1 : card F = 1
              · exfalso
                obtain ⟨e, heF, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := F) (by rw [card_empty]; omega)
                have hFeq : F = sing e := (eq_of_sub_of_card_eq (fun y hy => by rw [of_decide_eq_true hy]; exact heF) (by rw [card_sing]; omega)).symm
                -- nonloops V \ {e} is covered by the OTHER 2 rank-1 flats, so rk (erase fullSet e) ≤ 2 < 3 = V.rank!
                have hother : ∃ G1 G2 : Subset n, G1 ∈ flatsOfRank V 1 ∧ G2 ∈ flatsOfRank V 1 ∧
                    sub (inter (erase fullSet e) (nonloops V)) (union G1 G2) := by
                  rw [hfs] at hFm
                  rcases List.mem_cons.mp hFm with rfl | hm2
                  · refine ⟨F2, F3, hF2m, hF3m, fun x hx => ?_⟩
                    have ⟨her, hnl⟩ := (Bool.and_eq_true _ _).mp hx
                    have hxe : x ≠ e := by unfold erase at her; intro h; subst h; simp at her
                    rcases hcov x hnl with hx1 | hx2 | hx3
                    · rw [hFeq] at hx1; exact absurd (of_decide_eq_true hx1) hxe
                    · unfold union; simp [hx2]
                    · unfold union; simp [hx3]
                  · rcases List.mem_cons.mp hm2 with rfl | hm3
                    · refine ⟨F1, F3, hF1m, hF3m, fun x hx => ?_⟩
                      have ⟨her, hnl⟩ := (Bool.and_eq_true _ _).mp hx
                      have hxe : x ≠ e := by unfold erase at her; intro h; subst h; simp at her
                      rcases hcov x hnl with hx1 | hx2 | hx3
                      · unfold union; simp [hx1]
                      · rw [hFeq] at hx2; exact absurd (of_decide_eq_true hx2) hxe
                      · unfold union; simp [hx3]
                    · rw [List.mem_singleton.mp hm3] at hFeq
                      refine ⟨F1, F2, hF1m, hF2m, fun x hx => ?_⟩
                      have ⟨her, hnl⟩ := (Bool.and_eq_true _ _).mp hx
                      have hxe : x ≠ e := by unfold erase at her; intro h; subst h; simp at her
                      rcases hcov x hnl with hx1 | hx2 | hx3
                      · unfold union; simp [hx1]
                      · unfold union; simp [hx2]
                      · rw [hFeq] at hx3; exact absurd (of_decide_eq_true hx3) hxe
                obtain ⟨G1, G2, hG1m, hG2m, hsubU⟩ := hother
                have hrk_er : V.rk (erase fullSet e) ≤ 2 := by
                  rw [rk_eq_rk_inter_nonloops V (erase fullSet e)]
                  have h1' := V.rk_mono _ _ hsubU
                  have hsm := V.rk_submod G1 G2
                  have hr1 := ((mem_flatsOfRank V 1 G1).mp hG1m).2.1
                  have hr2 := ((mem_flatsOfRank V 1 G2).mp hG2m).2.1
                  omega
                have hcol_e : IsColoop V e := by unfold IsColoop; omega
                exact hcol e hcol_e
              · omega
            let a1 := card F1; let a2 := card F2; let a3 := card F3
            have ha1 : 2 ≤ a1 := hge2 F1 hF1m
            have ha2 : 2 ≤ a2 := hge2 F2 hF2m
            have ha3 : 2 ≤ a3 := hge2 F3 hF3m
            have htot_m : nonloopCount V = a1 + a2 + a3 := by
              rw [← nonloops_partition_by_classes V, hfs]
              simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil]; omega
            -- Every triple choosing 1 element from each of F1, F2, F3 is independent (rank 3)!
            have htri_ind : ∀ x1 x2 x3 : Fin n, F1 x1 = true → F2 x2 = true → F3 x3 = true →
                V.isIndep (ins x1 (ins x2 (sing x3))) = true := by
              intro x1 x2 x3 h1 h2 h3
              -- {x1, x2, x3} spans F1 ∪ F2 ∪ F3 = nonloops V, so has rank V.rank = 3!
              have hcl_F : ∀ (F : Subset n) (x : Fin n), F ∈ flatsOfRank V 1 → F x = true →
                  sub F (cl V (sing x)) := by
                intro F x hFm hxF
                have hnlx := (mem_nonloops_iff V x).mp (((mem_flatsOfRank V 1 F).mp hFm).1 x hxF)
                have hr1 := (not_isLoop_iff_rk_one V x).mp hnlx
                have hFeq := flat_unique_of_sub_rk V hFm (fun y hy => by rw [of_decide_eq_true hy]; exact hxF) hr1
                intro y hy; rw [hFeq] at hy; exact ((Bool.and_eq_true _ _).mp hy).1
              have hsub_cl : sub (nonloops V) (cl V (ins x1 (ins x2 (sing x3)))) := by
                intro y hy
                rcases hcov y hy with hy1 | hy2 | hy3
                · exact cl_mono V (fun z hz => by rw [of_decide_eq_true hz]; simp [ins]) y (hcl_F F1 x1 hF1m h1 y hy1)
                · exact cl_mono V (fun z hz => by rw [of_decide_eq_true hz]; simp [ins]) y (hcl_F F2 x2 hF2m h2 y hy2)
                · exact cl_mono V (fun z hz => by rw [of_decide_eq_true hz]; simp [ins, sing]) y (hcl_F F3 x3 hF3m h3 y hy3)
              have hrk3 : V.rk (ins x1 (ins x2 (sing x3))) = 3 := by
                have hge : 3 ≤ V.rk (ins x1 (ins x2 (sing x3))) := by
                  rw [← rk_cl V (ins x1 (ins x2 (sing x3)))]
                  have h1' := V.rk_mono (nonloops V) _ hsub_cl
                  have hnl_rk : V.rk (nonloops V) = 3 := by
                    have h := rk_eq_rk_inter_nonloops V fullSet
                    have hi : inter fullSet (nonloops V) = nonloops V := by apply subset_ext; intro z; simp [inter, fullSet]
                    rw [hi] at h; change V.rank = 3 at hr; unfold FinMatroid.rank at hr; omega
                  omega
                have hle := rk_le_rank V (ins x1 (ins x2 (sing x3))); omega
              have h12 : x1 ≠ x2 := fun h => by subst h; have := hdisj F1 F2 hF1m hF2m hF12 x1 h1; rw [h2] at this; exact Bool.noConfusion this
              have h13 : x1 ≠ x3 := fun h => by subst h; have := hdisj F1 F3 hF1m hF3m hF13 x1 h1; rw [h3] at this; exact Bool.noConfusion this
              have h23 : x2 ≠ x3 := fun h => by subst h; have := hdisj F2 F3 hF2m hF3m hF23 x2 h2; rw [h3] at this; exact Bool.noConfusion this
              have hc3 : card (ins x1 (ins x2 (sing x3))) = 3 := by
                rw [card_ins_of_false (by unfold ins sing; simp [h12, h13]),
                    card_ins_of_false (by unfold sing; simp [h23]), card_sing]
              rw [isIndep_iff, hrk3, hc3]
            -- Compute f_2 and f_3 explicitly!
            have hf2_eq : V.fCoeff 2 = a1 * a2 + a2 * a3 + a3 * a1 := by
              have hdep := fCoeff_add_depCount V 2
              have hgirth2 : ∀ A : Subset n, sub A (nonloops V) → card A ≤ 1 → V.isIndep A = true := by
                intro A hAnl hAc
                rcases Nat.eq_zero_or_pos (card A) with h0 | h1
                · rw [card_eq_zero_iff.mp h0]; exact indep_empty V
                · obtain ⟨e, heA, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
                  have hAsing : A = sing e := (eq_of_sub_of_card_eq (fun x hx => by rw [of_decide_eq_true hx]; exact heA) (by rw [card_sing]; omega)).symm
                  rw [isIndep_iff, hAsing, card_sing]; exact (not_isLoop_iff_rk_one V e).mp ((mem_nonloops_iff V e).mp (hAnl e heA))
              have hd2 := (flat_defect_sums V (q := 2) (by omega) hgirth2).1
              rw [hfs] at hd2; simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil] at hd2
              rw [htot_m, hd2] at hdep
              have hb := binom_two_mul_int (a1 + a2 + a3)
              have hb1 := binom_two_mul_int a1
              have hb2 := binom_two_mul_int a2
              have hb3 := binom_two_mul_int a3
              have hInt : (V.fCoeff 2 : Int) = (a1 : Int) * a2 + a2 * a3 + a3 * a1 := by
                have hdInt : (V.fCoeff 2 : Int) + (binom a1 2 : Int) + (binom a2 2 : Int) + (binom a3 2 : Int) =
                    (binom (a1 + a2 + a3) 2 : Int) := by
                  have : V.fCoeff 2 + (binom a1 2 + (binom a2 2 + (binom a3 2 + 0))) = binom (a1 + a2 + a3) 2 := hdep
                  omega
                grind
              exact Int.ofNat.inj (by simpa [Int.natCast_add, Int.natCast_mul] using hInt)
            have hf3_eq : V.fCoeff 3 = a1 * a2 * a3 := by
              -- Count independent 3-sets by bijection with triples (x1, x2, x3) ∈ F1 × F2 × F3!
              let L1 := (List.finRange n).filter F1
              let L2 := (List.finRange n).filter F2
              let L3 := (List.finRange n).filter F3
              have hL1 : L1.length = a1 := (countP_eq_length_filter _ _).symm
              have hL2 : L2.length = a2 := (countP_eq_length_filter _ _).symm
              have hL3 : L3.length = a3 := (countP_eq_length_filter _ _).symm
              have hL1_nd : L1.Nodup := nodup_filter (List.nodup_finRange n) F1
              have hL2_nd : L2.Nodup := nodup_filter (List.nodup_finRange n) F2
              have hL3_nd : L3.Nodup := nodup_filter (List.nodup_finRange n) F3
              -- Every independent 3-set S has exactly one element in each of F1, F2, F3!
              have huniq_triple : ∀ S : Subset n, V.isIndep S = true → card S = 3 →
                  ∃ x1 x2 x3 : Fin n, F1 x1 = true ∧ F2 x2 = true ∧ F3 x3 = true ∧ S = ins x1 (ins x2 (sing x3)) := by
                intro S hSind hSc
                have hSnl := sub_nonloops_of_isIndep V hSind
                have hle1 : ∀ F ∈ flatsOfRank V 1, card (inter S F) ≤ 1 := by
                  intro F hFm
                  have hi_ind := (isIndep_iff V (inter S F)).mp (indep_subset V hSind (A := inter S F) (fun x hx => ((Bool.and_eq_true _ _).mp hx).1))
                  have hi_rk := V.rk_mono (inter S F) F (fun x hx => ((Bool.and_eq_true _ _).mp hx).2)
                  have hFrk := ((mem_flatsOfRank V 1 F).mp hFm).2.1
                  omega
                have hsum3 : card (inter S F1) + card (inter S F2) + card (inter S F3) = 3 := by
                  have hpart := countP_eq_sumNat_of_partition (List.finRange n) (flatsOfRank V 1) (flatsOfRank_nodup V 1)
                    S (fun F x => S x && F x)
                    (fun x _ hxS => by
                      have hnl := hSnl x hxS
                      have hr1 := (not_isLoop_iff_rk_one V x).mp ((mem_nonloops_iff V x).mp hnl)
                      let F0 := inter (cl V (sing x)) (nonloops V)
                      have hF0 : F0 ∈ flatsOfRank V 1 := by rw [← hr1]; exact inter_cl_nonloops_mem_flatsOfRank V
                      have hxF0 : F0 x = true := by unfold F0 inter; simp [sub_cl V (sing x) x (by simp [sing]), hnl]
                      refine ⟨F0, hF0, by simp [hxS, hxF0], ?_⟩
                      intro F hF hSF
                      exact flat_unique_of_sub_rk V hF (fun y hy => by rw [of_decide_eq_true hy]; exact ((Bool.and_eq_true _ _).mp hSF).2) hr1)
                    (fun _ _ _ _ hSF => ((Bool.and_eq_true _ _).mp hSF).1)
                  rw [hfs] at hpart; simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil] at hpart
                  change card S = card (inter S F1) + (card (inter S F2) + (card (inter S F3) + 0)) at hpart
                  omega
                have h1 := hle1 F1 hF1m; have h2 := hle1 F2 hF2m; have h3 := hle1 F3 hF3m
                obtain ⟨x1, hx1, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := inter S F1) (by rw [card_empty]; omega)
                obtain ⟨x2, hx2, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := inter S F2) (by rw [card_empty]; omega)
                obtain ⟨x3, hx3, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := inter S F3) (by rw [card_empty]; omega)
                have ⟨hx1S, hx1F⟩ := (Bool.and_eq_true _ _).mp hx1
                have ⟨hx2S, hx2F⟩ := (Bool.and_eq_true _ _).mp hx2
                have ⟨hx3S, hx3F⟩ := (Bool.and_eq_true _ _).mp hx3
                have h12 : x1 ≠ x2 := fun h => by subst h; have := hdisj F1 F2 hF1m hF2m hF12 x1 hx1F; rw [hx2F] at this; exact Bool.noConfusion this
                have h13 : x1 ≠ x3 := fun h => by subst h; have := hdisj F1 F3 hF1m hF3m hF13 x1 hx1F; rw [hx3F] at this; exact Bool.noConfusion this
                have h23 : x2 ≠ x3 := fun h => by subst h; have := hdisj F2 F3 hF2m hF3m hF23 x2 hx2F; rw [hx3F] at this; exact Bool.noConfusion this
                have hsub3 : sub (ins x1 (ins x2 (sing x3))) S := fun y hy => by
                  unfold ins sing at hy
                  rcases (Bool.or_eq_true _ _).mp hy with h1' | hy2
                  · rw [of_decide_eq_true h1']; exact hx1S
                  · rcases (Bool.or_eq_true _ _).mp hy2 with h2' | h3'
                    · rw [of_decide_eq_true h2']; exact hx2S
                    · rw [of_decide_eq_true h3']; exact hx3S
                have hc3 : card (ins x1 (ins x2 (sing x3))) = 3 := by
                  rw [card_ins_of_false (by unfold ins sing; simp [h12, h13]),
                      card_ins_of_false (by unfold sing; simp [h23]), card_sing]
                exact ⟨x1, x2, x3, hx1F, hx2F, hx3F, (eq_of_sub_of_card_eq hsub3 (by omega)).symm⟩
              let triples : List (Fin n × Fin n × Fin n) :=
                L1.flatMap (fun x1 => L2.flatMap (fun x2 => L3.map (fun x3 => (x1, x2, x3))))
              have htri_len : triples.length = a1 * a2 * a3 := by
                have aux3 : ∀ (l1 l2 l3 : List (Fin n)),
                    (l1.flatMap (fun x1 => l2.flatMap (fun x2 => l3.map (fun x3 => (x1, x2, x3))))).length =
                    l1.length * l2.length * l3.length := by
                  intro l1 l2 l3
                  have hinner : ∀ (x1 : Fin n) (la lb : List (Fin n)),
                      (la.flatMap (fun x2 => lb.map (fun x3 => (x1, x2, x3)))).length = la.length * lb.length := by
                    intro x1 la lb; induction la with
                    | nil => simp
                    | cons a r ih =>
                      rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul]; omega
                  induction l1 with
                  | nil => simp
                  | cons a r ih =>
                    rw [List.flatMap_cons, List.length_append, hinner a l2 l3, ih, List.length_cons, Nat.succ_mul, Nat.add_mul]; omega
                rw [aux3 L1 L2 L3, hL1, hL2, hL3]
              have htri_nd : triples.Nodup := by
                have aux_nd : ∀ (l1 l2 l3 : List (Fin n)), l1.Nodup → l2.Nodup → l3.Nodup →
                    (l1.flatMap (fun x1 => l2.flatMap (fun x2 => l3.map (fun x3 => (x1, x2, x3))))).Nodup := by
                  intro l1 l2 l3 hnd1 hnd2 hnd3
                  have hnd_in : ∀ (x1 : Fin n) (la lb : List (Fin n)), la.Nodup → lb.Nodup →
                      (la.flatMap (fun x2 => lb.map (fun x3 => (x1, x2, x3)))).Nodup := by
                    intro x1 la lb hnda hndb; induction la with
                    | nil => exact List.nodup_nil
                    | cons a r ih =>
                      rw [List.nodup_cons] at hnda
                      rw [List.flatMap_cons, List.nodup_append]
                      refine ⟨?_, ih hnda.2, ?_⟩
                      · clear ih hnda; induction lb with
                        | nil => exact List.nodup_nil
                        | cons b rb ihb =>
                          rw [List.nodup_cons] at hndb
                          rw [List.map_cons, List.nodup_cons]
                          refine ⟨fun hm => ?_, ihb hndb.2⟩
                          rw [List.mem_map] at hm; obtain ⟨c, hc, heq⟩ := hm
                          injection heq with _ h2'; injection h2' with _ h3'; subst h3'; exact hndb.1 hc
                      · intro p hp1 p2 hp2 heq; subst heq
                        rw [List.mem_map] at hp1; obtain ⟨b, _, rfl⟩ := hp1
                        rw [List.mem_flatMap] at hp2; obtain ⟨a', ha', h2'⟩ := hp2
                        rw [List.mem_map] at h2'; obtain ⟨c, _, heq'⟩ := h2'
                        injection heq' with _ h2''; injection h2'' with h2a _
                        rw [h2a] at ha'; exact hnda.1 ha'
                  induction l1 with
                  | nil => exact List.nodup_nil
                  | cons a r ih =>
                    rw [List.nodup_cons] at hnd1
                    rw [List.flatMap_cons, List.nodup_append]
                    refine ⟨hnd_in a l2 l3 hnd2 hnd3, ih hnd1.2, ?_⟩
                    intro p hp1 p2 hp2 heq; subst heq
                    rw [List.mem_flatMap] at hp1; obtain ⟨b, _, hb1⟩ := hp1
                    rw [List.mem_map] at hb1; obtain ⟨c, _, rfl⟩ := hb1
                    rw [List.mem_flatMap] at hp2; obtain ⟨a', ha', ha1⟩ := hp2
                    rw [List.mem_flatMap] at ha1; obtain ⟨b', _, hb2⟩ := ha1
                    rw [List.mem_map] at hb2; obtain ⟨c', _, heq'⟩ := hb2
                    injection heq' with haeq _; rw [haeq] at ha'; exact hnd1.1 ha'
                exact aux_nd L1 L2 L3 hL1_nd hL2_nd hL3_nd
              have hdef_n : 0 < n := by
                rcases Nat.eq_zero_or_pos n with rfl | hpos
                · exfalso; have : a1 = 0 := rfl; omega
                · exact hpos
              rw [← htri_len]
              unfold FinMatroid.fCoeff; rw [countP_eq_length_filter]
              apply length_eq_of_nodup_bij (nodup_filter (allSubsets_nodup n) _) htri_nd
                (fun S => (
                  (L1.find? (fun x => S x)).getD ⟨0, hdef_n⟩,
                  (L2.find? (fun x => S x)).getD ⟨0, hdef_n⟩,
                  (L3.find? (fun x => S x)).getD ⟨0, hdef_n⟩))
                (fun p => ins p.1 (ins p.2.1 (sing p.2.2)))
              · intro S hS
                have ⟨hSi, hSc⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hS).2
                obtain ⟨x1, x2, x3, h1, h2, h3, hSeq⟩ := huniq_triple S hSi (of_decide_eq_true hSc)
                have hx1S : S x1 = true := by rw [hSeq]; simp [ins]
                have hx2S : S x2 = true := by rw [hSeq]; simp [ins]
                have hx3S : S x3 = true := by rw [hSeq]; simp [ins, sing]
                have hf1 : L1.find? (fun x => S x) = some x1 := by
                  cases hf : L1.find? (fun x => S x) with
                  | none => exfalso; exact List.find?_eq_none.mp hf x1 (List.mem_filter.mpr ⟨List.mem_finRange x1, h1⟩) hx1S
                  | some y =>
                    have hyS := List.find?_some hf
                    have hy1 := (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).2
                    rw [hSeq] at hyS; unfold ins sing at hyS
                    rcases (Bool.or_eq_true _ _).mp hyS with h1' | hy'
                    · rw [of_decide_eq_true h1']
                    · rcases (Bool.or_eq_true _ _).mp hy' with h2' | h3'
                      · rw [of_decide_eq_true h2'] at hy1; have := hdisj F1 F2 hF1m hF2m hF12 x2 hy1; rw [h2] at this; exact Bool.noConfusion this
                      · rw [of_decide_eq_true h3'] at hy1; have := hdisj F1 F3 hF1m hF3m hF13 x3 hy1; rw [h3] at this; exact Bool.noConfusion this
                have hf2 : L2.find? (fun x => S x) = some x2 := by
                  cases hf : L2.find? (fun x => S x) with
                  | none => exfalso; exact List.find?_eq_none.mp hf x2 (List.mem_filter.mpr ⟨List.mem_finRange x2, h2⟩) hx2S
                  | some y =>
                    have hyS := List.find?_some hf
                    have hy2 := (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).2
                    rw [hSeq] at hyS; unfold ins sing at hyS
                    rcases (Bool.or_eq_true _ _).mp hyS with h1' | hy'
                    · rw [of_decide_eq_true h1'] at hy2; have := hdisj F1 F2 hF1m hF2m hF12 x1 h1; rw [hy2] at this; exact Bool.noConfusion this
                    · rcases (Bool.or_eq_true _ _).mp hy' with h2' | h3'
                      · rw [of_decide_eq_true h2']
                      · rw [of_decide_eq_true h3'] at hy2; have := hdisj F2 F3 hF2m hF3m hF23 x3 hy2; rw [h3] at this; exact Bool.noConfusion this
                have hf3 : L3.find? (fun x => S x) = some x3 := by
                  cases hf : L3.find? (fun x => S x) with
                  | none => exfalso; exact List.find?_eq_none.mp hf x3 (List.mem_filter.mpr ⟨List.mem_finRange x3, h3⟩) hx3S
                  | some y =>
                    have hyS := List.find?_some hf
                    have hy3 := (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).2
                    rw [hSeq] at hyS; unfold ins sing at hyS
                    rcases (Bool.or_eq_true _ _).mp hyS with h1' | hy'
                    · rw [of_decide_eq_true h1'] at hy3; have := hdisj F1 F3 hF1m hF3m hF13 x1 h1; rw [hy3] at this; exact Bool.noConfusion this
                    · rcases (Bool.or_eq_true _ _).mp hy' with h2' | h3'
                      · rw [of_decide_eq_true h2'] at hy3; have := hdisj F2 F3 hF2m hF3m hF23 x2 h2; rw [hy3] at this; exact Bool.noConfusion this
                      · rw [of_decide_eq_true h3']
                rw [hf1, hf2, hf3]; dsimp only [Option.getD]
                unfold triples; rw [List.mem_flatMap]
                refine ⟨x1, List.mem_filter.mpr ⟨List.mem_finRange x1, h1⟩, ?_⟩
                rw [List.mem_flatMap]
                refine ⟨x2, List.mem_filter.mpr ⟨List.mem_finRange x2, h2⟩, ?_⟩
                rw [List.mem_map]
                exact ⟨x3, List.mem_filter.mpr ⟨List.mem_finRange x3, h3⟩, rfl⟩
              · intro ⟨x1, x2, x3⟩ hp
                unfold triples at hp; rw [List.mem_flatMap] at hp; obtain ⟨y1, hy1, hp⟩ := hp
                rw [List.mem_flatMap] at hp; obtain ⟨y2, hy2, hp⟩ := hp
                rw [List.mem_map] at hp; obtain ⟨y3, hy3, heq⟩ := hp
                injection heq with e1 e23; injection e23 with e2 e3; subst e1 e2 e3
                have h1 := (List.mem_filter.mp hy1).2
                have h2 := (List.mem_filter.mp hy2).2
                have h3 := (List.mem_filter.mp hy3).2
                have h12 : y1 ≠ y2 := fun h => by subst h; have := hdisj F1 F2 hF1m hF2m hF12 y1 h1; rw [h2] at this; exact Bool.noConfusion this
                have h13 : y1 ≠ y3 := fun h => by subst h; have := hdisj F1 F3 hF1m hF3m hF13 y1 h1; rw [h3] at this; exact Bool.noConfusion this
                have h23 : y2 ≠ y3 := fun h => by subst h; have := hdisj F2 F3 hF2m hF3m hF23 y2 h2; rw [h3] at this; exact Bool.noConfusion this
                have hc3 : card (ins y1 (ins y2 (sing y3))) = 3 := by
                  rw [card_ins_of_false (by unfold ins sing; simp [h12, h13]),
                      card_ins_of_false (by unfold sing; simp [h23]), card_sing]
                exact List.mem_filter.mpr ⟨mem_allSubsets _, by simp [htri_ind y1 y2 y3 h1 h2 h3, hc3]⟩
              · intro S hS
                have ⟨hSi, hSc⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hS).2
                obtain ⟨x1, x2, x3, h1, h2, h3, hSeq⟩ := huniq_triple S hSi (of_decide_eq_true hSc)
                have hx1S : S x1 = true := by rw [hSeq]; simp [ins]
                have hx2S : S x2 = true := by rw [hSeq]; simp [ins]
                have hx3S : S x3 = true := by rw [hSeq]; simp [ins, sing]
                have hf1 : L1.find? (fun x => S x) = some x1 := by
                  cases hf : L1.find? (fun x => S x) with
                  | none => exfalso; exact List.find?_eq_none.mp hf x1 (List.mem_filter.mpr ⟨List.mem_finRange x1, h1⟩) hx1S
                  | some y =>
                    have hyS := List.find?_some hf; have hy1 := (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).2
                    rw [hSeq] at hyS; unfold ins sing at hyS
                    rcases (Bool.or_eq_true _ _).mp hyS with h1' | hy'
                    · rw [of_decide_eq_true h1']
                    · rcases (Bool.or_eq_true _ _).mp hy' with h2' | h3'
                      · rw [of_decide_eq_true h2'] at hy1; have := hdisj F1 F2 hF1m hF2m hF12 x2 hy1; rw [h2] at this; exact Bool.noConfusion this
                      · rw [of_decide_eq_true h3'] at hy1; have := hdisj F1 F3 hF1m hF3m hF13 x3 hy1; rw [h3] at this; exact Bool.noConfusion this
                have hf2 : L2.find? (fun x => S x) = some x2 := by
                  cases hf : L2.find? (fun x => S x) with
                  | none => exfalso; exact List.find?_eq_none.mp hf x2 (List.mem_filter.mpr ⟨List.mem_finRange x2, h2⟩) hx2S
                  | some y =>
                    have hyS := List.find?_some hf; have hy2 := (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).2
                    rw [hSeq] at hyS; unfold ins sing at hyS
                    rcases (Bool.or_eq_true _ _).mp hyS with h1' | hy'
                    · rw [of_decide_eq_true h1'] at hy2; have := hdisj F1 F2 hF1m hF2m hF12 x1 h1; rw [hy2] at this; exact Bool.noConfusion this
                    · rcases (Bool.or_eq_true _ _).mp hy' with h2' | h3'
                      · rw [of_decide_eq_true h2']
                      · rw [of_decide_eq_true h3'] at hy2; have := hdisj F2 F3 hF2m hF3m hF23 x3 hy2; rw [h3] at this; exact Bool.noConfusion this
                have hf3 : L3.find? (fun x => S x) = some x3 := by
                  cases hf : L3.find? (fun x => S x) with
                  | none => exfalso; exact List.find?_eq_none.mp hf x3 (List.mem_filter.mpr ⟨List.mem_finRange x3, h3⟩) hx3S
                  | some y =>
                    have hyS := List.find?_some hf; have hy3 := (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).2
                    rw [hSeq] at hyS; unfold ins sing at hyS
                    rcases (Bool.or_eq_true _ _).mp hyS with h1' | hy'
                    · rw [of_decide_eq_true h1'] at hy3; have := hdisj F1 F3 hF1m hF3m hF13 x1 h1; rw [hy3] at this; exact Bool.noConfusion this
                    · rcases (Bool.or_eq_true _ _).mp hy' with h2' | h3'
                      · rw [of_decide_eq_true h2'] at hy3; have := hdisj F2 F3 hF2m hF3m hF23 x2 h2; rw [hy3] at this; exact Bool.noConfusion this
                      · rw [of_decide_eq_true h3']
                dsimp only; rw [hf1, hf2, hf3]; exact hSeq.symm
              · intro ⟨x1, x2, x3⟩ hp
                unfold triples at hp; rw [List.mem_flatMap] at hp; obtain ⟨y1, hy1, hp⟩ := hp
                rw [List.mem_flatMap] at hp; obtain ⟨y2, hy2, hp⟩ := hp
                rw [List.mem_map] at hp; obtain ⟨y3, hy3, heq⟩ := hp
                injection heq with e1 e23; injection e23 with e2 e3; subst e1 e2 e3
                have h1 := (List.mem_filter.mp hy1).2
                have h2 := (List.mem_filter.mp hy2).2
                have h3 := (List.mem_filter.mp hy3).2
                let S := ins y1 (ins y2 (sing y3))
                have hf1 : L1.find? (fun x => S x) = some y1 := by
                  cases hf : L1.find? (fun x => S x) with
                  | none => exfalso; exact List.find?_eq_none.mp hf y1 hy1 (by simp [S, ins])
                  | some z =>
                    have hzS := List.find?_some hf; have hz1 := (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).2
                    unfold S ins sing at hzS
                    rcases (Bool.or_eq_true _ _).mp hzS with h1' | hz'
                    · rw [of_decide_eq_true h1']
                    · rcases (Bool.or_eq_true _ _).mp hz' with h2' | h3'
                      · rw [of_decide_eq_true h2'] at hz1; have := hdisj F1 F2 hF1m hF2m hF12 y2 hz1; rw [h2] at this; exact Bool.noConfusion this
                      · rw [of_decide_eq_true h3'] at hz1; have := hdisj F1 F3 hF1m hF3m hF13 y3 hz1; rw [h3] at this; exact Bool.noConfusion this
                have hf2 : L2.find? (fun x => S x) = some y2 := by
                  cases hf : L2.find? (fun x => S x) with
                  | none => exfalso; exact List.find?_eq_none.mp hf y2 hy2 (by simp [S, ins])
                  | some z =>
                    have hzS := List.find?_some hf; have hz2 := (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).2
                    unfold S ins sing at hzS
                    rcases (Bool.or_eq_true _ _).mp hzS with h1' | hz'
                    · rw [of_decide_eq_true h1'] at hz2; have := hdisj F1 F2 hF1m hF2m hF12 y1 h1; rw [hz2] at this; exact Bool.noConfusion this
                    · rcases (Bool.or_eq_true _ _).mp hz' with h2' | h3'
                      · rw [of_decide_eq_true h2']
                      · rw [of_decide_eq_true h3'] at hz2; have := hdisj F2 F3 hF2m hF3m hF23 y3 hz2; rw [h3] at this; exact Bool.noConfusion this
                have hf3 : L3.find? (fun x => S x) = some y3 := by
                  cases hf : L3.find? (fun x => S x) with
                  | none => exfalso; exact List.find?_eq_none.mp hf y3 hy3 (by simp [S, ins, sing])
                  | some z =>
                    have hzS := List.find?_some hf; have hz3 := (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).2
                    unfold S ins sing at hzS
                    rcases (Bool.or_eq_true _ _).mp hzS with h1' | hz'
                    · rw [of_decide_eq_true h1'] at hz3; have := hdisj F1 F3 hF1m hF3m hF13 y1 h1; rw [hz3] at this; exact Bool.noConfusion this
                    · rcases (Bool.or_eq_true _ _).mp hz' with h2' | h3'
                      · rw [of_decide_eq_true h2'] at hz3; have := hdisj F2 F3 hF2m hF3m hF23 y2 h2; rw [hz3] at this; exact Bool.noConfusion this
                      · rw [of_decide_eq_true h3']
                dsimp only; rw [hf1, hf2, hf3]; rfl
            -- Set A = a1 - 1, B = a2 - 1, C = a3 - 1 (all ≥ 1) and apply rank3_three_class_mac!
            let A := a1 - 1; let B := a2 - 1; let C := a3 - 1
            have hA : 1 ≤ A := by omega
            have hB : 1 ≤ B := by omega
            have hC : 1 ≤ C := by omega
            have ha1_eq : (a1 : Int) = (A : Int) + 1 := by omega
            have ha2_eq : (a2 : Int) = (B : Int) + 1 := by omega
            have ha3_eq : (a3 : Int) = (C : Int) + 1 := by omega
            have hh1 : V.hCoeff 1 = (A : Int) + B + C := by
              rw [hCoeff_one_eq V (by omega), fCoeff_one_eq V, htot_m, hr]; omega
            have hh2 : V.hCoeff 2 = (A : Int) * B + B * C + C * A := by
              rw [hCoeff_two_eq V (by omega), hf2_eq, fCoeff_one_eq V, htot_m, hr]
              have hb32 : binom 3 2 = 3 := rfl
              rw [hb32]; simp only [Int.natCast_add, Int.natCast_mul]
              rw [ha1_eq, ha2_eq, ha3_eq]; grind
            have hh3 : V.hCoeff 3 = (A : Int) * B * C := by
              rw [hCoeff_three_eq V (by omega), hf3_eq, hf2_eq, fCoeff_one_eq V, htot_m, hr]
              have hb22 : binom 2 2 = 1 := rfl
              have hb33 : binom 3 3 = 1 := rfl
              rw [hb22, hb33]; simp only [Int.natCast_add, Int.natCast_mul]
              rw [ha1_eq, ha2_eq, ha3_eq]; grind
            have hg1 : V.gCoeff 1 = (A : Int) + B + C - 1 := by
              simp only [FinMatroid.gCoeff]; rw [hh1, hCoeff_zero V]
            have hg2 : V.gCoeff 2 = (A : Int) * B + B * C + C * A - ((A : Int) + B + C) := by
              simp only [FinMatroid.gCoeff]; rw [hh2, hh1]
            have hg3 : V.gCoeff 3 = (A : Int) * B * C - ((A : Int) * B + B * C + C * A) := by
              simp only [FinMatroid.gCoeff]; rw [hh3, hh2]
            have hg1_nn : 0 ≤ V.gCoeff 1 := by rw [hg1]; omega
            have hg2_nn : 0 ≤ V.gCoeff 2 := by
              rw [hg2]
              have h1 : (A : Int) ≤ (A : Int) * B := by
                have := Int.ofNat_le.mpr (Nat.le_mul_of_pos_right A (by omega : 0 < B))
                simpa [Int.natCast_mul] using this
              have h2 : (B : Int) ≤ (B : Int) * C := by
                have := Int.ofNat_le.mpr (Nat.le_mul_of_pos_right B (by omega : 0 < C))
                simpa [Int.natCast_mul] using this
              have h3 : (C : Int) ≤ (C : Int) * A := by
                have := Int.ofNat_le.mpr (Nat.le_mul_of_pos_right C (by omega : 0 < A))
                simpa [Int.natCast_mul] using this
              omega
            refine ⟨hg1_nn, hg2_nn, ?_, ?_⟩
            · change (V.hCoeff 0).toNat = 1; rw [hCoeff_zero V]; rfl
            · intro j hj1 hj3
              have hc : j = 1 ∨ j = 2 := by omega
              rcases hc with rfl | rfl
              · exact gCoeff_two_le_mac_one V (by omega) hg1_nn
              · by_cases hpos : A * B + B * C + C * A < A * B * C
                · have h3m := rank3_three_class_mac A B C hA hB hC hpos
                  have h2nat : (V.gCoeff 2).toNat = A * B + B * C + C * A - (A + B + C) := by
                    rw [hg2]
                    have hle : A + B + C ≤ A * B + B * C + C * A := by
                      have h1 : A ≤ A * B := Nat.le_mul_of_pos_right A (by omega)
                      have h2 : B ≤ B * C := Nat.le_mul_of_pos_right B (by omega)
                      have h3 : C ≤ C * A := Nat.le_mul_of_pos_right C (by omega)
                      omega
                    have heq : (A : Int) * B + B * C + C * A - ((A : Int) + B + C) =
                        ((A * B + B * C + C * A - (A + B + C) : Nat) : Int) := by
                      simp [Int.natCast_sub hle, Int.natCast_add, Int.natCast_mul]
                    rw [heq]; rfl
                  have h3nat : (V.gCoeff 3).toNat = A * B * C - (A * B + B * C + C * A) := by
                    rw [hg3]
                    have heq : (A : Int) * B * C - ((A : Int) * B + B * C + C * A) =
                        ((A * B * C - (A * B + B * C + C * A) : Nat) : Int) := by
                      simp [Int.natCast_sub (Nat.le_of_lt hpos), Int.natCast_add, Int.natCast_mul]
                    rw [heq]; rfl
                  dsimp only; rw [h2nat, h3nat]; exact h3m
                · have hle : V.gCoeff 3 ≤ 0 := by
                    rw [hg3]
                    have : ((A * B * C : Nat) : Int) ≤ ((A * B + B * C + C * A : Nat) : Int) :=
                      Int.ofNat_le.mpr (Nat.le_of_not_lt hpos)
                    simp only [Int.natCast_add, Int.natCast_mul] at this; omega
                  have hz : (V.gCoeff 3).toNat = 0 := by omega
                  dsimp only; rw [hz]; exact Nat.zero_le _

/-- **Eq. (12) (Rank-four nesting)**: For any coloopless rank-4 matroid `T` and nonloop `p`,
    `g_j(T / p) ≤ g_j(T)` for all `0 ≤ j ≤ 3`. -/
theorem rank4_coloopless_nest {n : Nat} (T : FinMatroid n) (hr : T.rank = 4)
    (hcol : IsColoopless T) {p : Fin n} (hnl : ¬ IsLoop T p) {j : Nat} (hj : j ≤ 3) :
    (contractElem T p).gCoeff j ≤ T.gCoeff j := by
  have hdiff := circuit_decomp_g T hnl j
  suffices hnn : 0 ≤ sumInt ((circuitsThrough T p).map (fun C =>
      if card C - 1 ≤ j then (contractSub T C).gCoeff (j - (card C - 1)) else 0)) by omega
  apply sumInt_map_nonneg
  intro C hC
  have ⟨hCcirc, hCp⟩ := (mem_circuitsThrough T p C).mp hC
  have hCge2 := circuit_card_ge_two_of_nonloop T hnl hCcirc hCp
  by_cases hle : card C - 1 ≤ j
  · simp only [hle, ↓reduceIte]
    have hCcol : IsColoopless (contractSub T C) := coloopless_contractSub hcol C
    have hCrk : (contractSub T C).rank = 4 - (card C - 1) := by
      rw [contractSub_circuit_rank T hCcirc, hr]
    let k := j - (card C - 1)
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with hk0 | hk1 | hk2
    · change 0 ≤ (contractSub T C).gCoeff k; rw [hk0]; simp only [FinMatroid.gCoeff]; rw [hCoeff_zero]; omega
    · change 0 ≤ (contractSub T C).gCoeff k; rw [hk1]
      exact gCoeff_one_nonneg_of_coloopless (contractSub T C) (by omega) hCcol
    · change 0 ≤ (contractSub T C).gCoeff k; rw [hk2]
      have hCr3 : (contractSub T C).rank = 3 := by omega
      exact (rank3_coloopless_mac (contractSub T C) hCr3 hCcol).2.1
  · simp [hle]

/-- Rank-4 spanning extension monotonicity of `g_3`: deleting a nonloop noncoloop cannot increase `g_3`. -/
theorem rank4_extension_g3_mono {n : Nat} (M : FinMatroid n) (hr : M.rank = 4)
    (hcol : IsColoopless M) {e : Fin n} (hnl : ¬ IsLoop M e) :
    (deleteElem M e).gCoeff 3 ≤ M.gCoeff 3 := by
  have hnc : ¬ IsColoop M e := hcol e
  rw [gCoeff_del_contract M hnl hnc 3]
  simp only [show 1 ≤ 3 by omega, ↓reduceIte]
  have hcr : (contractElem M e).rank = 3 := by have := contractElem_rank_of_not_loop M hnl; omega
  have h2 := (rank3_coloopless_mac (contractElem M e) hcr (coloopless_contractElem hcol e)).2.1
  have h31 : 3 - 1 = 2 := rfl; rw [h31] at *; omega

/-- **Eq. (11)**: For any parallel-free coloopless matroid `S` of rank `d ∈ {4, 5}` with `g_3(S) ≥ 0`,
    `g_4(S) ≤ mac 3 (g_3(S))`. -/
theorem simple_g4_le_mac_g3 {n : Nat} (S : FinMatroid n) (hr : 4 ≤ S.rank)
    (hcol : IsColoopless S) (hpf : depCount S 2 = 0) (hg3 : 0 ≤ S.gCoeff 3) :
    (S.gCoeff 4).toNat ≤ mac 3 (S.gCoeff 3).toNat := by
  have hm := nonloopCount_ge_rank_succ_of_coloopless S (by omega) hcol
  have hgirth3 : ∀ A : Subset n, sub A (nonloops S) → card A ≤ 2 → S.isIndep A = true := by
    intro A hAnl hAc
    rcases Nat.eq_zero_or_pos (card A) with h0 | hpos
    · rw [card_eq_zero_iff.mp h0]; exact indep_empty S
    · by_cases h1 : card A = 1
      · obtain ⟨e, heA, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
        have hAsing : A = sing e := (eq_of_sub_of_card_eq (fun x hx => by rw [of_decide_eq_true hx]; exact heA) (by rw [card_sing]; omega)).symm
        rw [isIndep_iff, hAsing, card_sing]; exact (not_isLoop_iff_rk_one S e).mp ((mem_nonloops_iff S e).mp (hAnl e heA))
      · have h2 : card A = 2 := by omega
        cases hi : S.isIndep A
        · exfalso
          have hge1 : 1 ≤ depCount S 2 := by
            unfold depCount
            have aux : ∀ l : List (Subset n), A ∈ l →
                1 ≤ l.countP (fun X => decide (sub X (nonloops S)) && !S.isIndep X && decide (card X = 2)) := by
              intro l hmA; induction l with
              | nil => exact absurd hmA List.not_mem_nil
              | cons X r ih =>
                rw [List.countP_cons]; rw [List.mem_cons] at hmA
                rcases hmA with rfl | hrA
                · simp [hAnl, hi, h2]
                · have := ih hrA; omega
            exact aux (allSubsets n) (mem_allSubsets A)
          omega
        · rfl
  -- Every rank-2 flat L has |L| - 2 ≤ v = nonloopCount S - (S.rank + 1)
  have hflat : ∀ L ∈ flatsOfRank S 2, card L ≤ nonloopCount S - (S.rank + 1) + 3 - 1 := by
    intro L hL
    have ⟨hLnl, hLrk, _⟩ := (mem_flatsOfRank S 2 L).mp hL
    have hcon_col : IsColoopless (contractSub S L) := coloopless_contractSub hcol L
    have hcon_rk : (contractSub S L).rank = S.rank - 2 := by
      have hu : union fullSet L = fullSet := by apply subset_ext; intro x; simp [union, fullSet]
      change S.rk (union fullSet L) - S.rk L = S.rk fullSet - 2; rw [hu, hLrk]
    have hcon_nl := nonloopCount_ge_rank_succ_of_coloopless (contractSub S L) (by omega) hcon_col
    -- Every nonloop of S / L lies in sdiff (nonloops S) L!
    have hsub_nl : sub (nonloops (contractSub S L)) (sdiff (nonloops S) L) := by
      intro x hx
      have hnl_c := (mem_nonloops_iff (contractSub S L) x).mp hx
      have hne0 : S.rk (union (sing x) L) - S.rk L ≠ 0 := hnl_c
      have hxL : L x = false := by
        cases h : L x
        · rfl
        · exfalso
          have hu : union (sing x) L = L := by
            apply subset_ext; intro y; unfold union sing
            by_cases hyx : y = x
            · subst hyx; simp [h]
            · simp [hyx]
          rw [hu] at hne0; omega
      have hnl_S : nonloops S x = true := by
        rw [mem_nonloops_iff]; intro hl
        have h1 : S.rk (union (sing x) L) = S.rk L := by
          have hu : union (sing x) L = ins x L := by apply subset_ext; intro y; simp [union, sing, ins]
          rw [hu]; exact rk_ins_of_loop S hl L
        omega
      unfold sdiff; simp [hnl_S, hxL]
    have hle := card_mono hsub_nl
    have hsd : card (sdiff (nonloops S) L) + card L = nonloopCount S := by
      have hu : union (sdiff (nonloops S) L) L = nonloops S := by
        apply subset_ext; intro x; unfold union sdiff
        cases hnx : nonloops S x
        · cases hLx : L x; rfl; exfalso; have := hLnl x hLx; rw [hnx] at this; exact Bool.noConfusion this
        · cases L x <;> rfl
      have hi : inter (sdiff (nonloops S) L) L = emptySet := by
        apply subset_ext; intro x; unfold inter sdiff emptySet; cases nonloops S x <;> cases L x <;> rfl
      have hci := card_union_add_card_inter (sdiff (nonloops S) L) L
      rw [hu, hi, card_empty, card_nonloops] at hci; omega
    rw [card_nonloops] at hle; omega
  exact mac_defect_bound S (q := 3) (Or.inr (Or.inl rfl)) hr hm hgirth3 hflat hg3

/-- If `T` is spanning in `M` (`M.rk T = M.rank`) and `restrictSub M T` is coloopless,
    then `M` itself is coloopless! -/
theorem coloopless_of_spanning_coloopless {n : Nat} (M : FinMatroid n) (T : Subset n)
    (hTrk : M.rk T = M.rank) (hTcol : IsColoopless (restrictSub M T)) :
    IsColoopless M := by
  intro x hxcol
  have hle_er : M.rk (erase fullSet x) < M.rank := hxcol
  have hT_er : (restrictSub M T).rk (erase fullSet x) = M.rk (erase T x) := by
    rw [restrictSub_rk]; congr 1; apply subset_ext; intro y
    unfold inter erase fullSet; cases T y <;> cases decide (y = x) <;> rfl
  have hT_rk_eq : (restrictSub M T).rank = M.rank := by
    change M.rk (inter fullSet T) = M.rank
    have hi : inter fullSet T = T := by apply subset_ext; intro y; simp [inter, fullSet]
    rw [hi]; exact hTrk
  have hnc : ¬ IsColoop (restrictSub M T) x := hTcol x
  unfold IsColoop at hnc
  rw [hT_er, hT_rk_eq] at hnc
  have hsub : sub (erase T x) (erase fullSet x) := fun y hy => by
    unfold erase at hy; unfold erase fullSet; simp [((Bool.and_eq_true _ _).mp hy).2]
  have hge := M.rk_mono _ _ hsub
  omega

/-- Spanning-extension monotonicity of `g_3` in rank 4: if `S` has rank 4 and `T` is a
    spanning coloopless restriction, then `g_3(S | T) ≤ g_3(S)`. -/
theorem rank4_g3_ge_of_spanning_sub {n : Nat} (S : FinMatroid n) (hr : S.rank = 4)
    (T : Subset n) (hT_rk : S.rk T = 4) (hTcol : IsColoopless (restrictSub S T)) :
    (restrictSub S T).gCoeff 3 ≤ S.gCoeff 3 := by
  have aux : ∀ k (M : FinMatroid n), M.rank = 4 → M.rk T = 4 →
      IsColoopless (restrictSub M T) → card (sdiff (nonloops M) T) ≤ k →
      (restrictSub M T).gCoeff 3 ≤ M.gCoeff 3 := by
    intro k
    induction k with
    | zero =>
      intro M _ _ _ hk0
      have hemp := card_eq_zero_iff.mp (Nat.le_zero.mp hk0)
      have hsub_nl : sub (nonloops M) T := by
        intro x hx
        cases hTx : T x
        · exfalso
          have h1 : sdiff (nonloops M) T x = true := by unfold sdiff; simp [hx, hTx]
          rw [hemp] at h1; exact Bool.noConfusion h1
        · rfl
      have hsame : restrictSub M T = M := by
        apply finMatroid_ext; intro A
        rw [restrictSub_rk, rk_eq_rk_inter_nonloops M A, rk_eq_rk_inter_nonloops M (inter A T)]
        congr 1; apply subset_ext; intro x; unfold inter
        cases A x
        · simp
        · cases hnx : nonloops M x
          · simp
          · simp [hsub_nl x hnx]
      rw [hsame]; exact Int.le_refl _
    | succ k ih =>
      intro M hMr hMT hMTcol hk
      by_cases h0 : card (sdiff (nonloops M) T) = 0
      · exact ih M hMr hMT hMTcol (by omega)
      · obtain ⟨e, he_sd, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := sdiff (nonloops M) T) (by rw [card_empty]; omega)
        have henl : ¬ IsLoop M e := (mem_nonloops_iff M e).mp ((Bool.and_eq_true _ _).mp he_sd).1
        have heT : T e = false := eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp he_sd).2
        have hMcol : IsColoopless M := coloopless_of_spanning_coloopless M T (by omega) hMTcol
        have hstep := rank4_extension_g3_mono M hMr hMcol henl
        have hdel_rk : (deleteElem M e).rank = 4 := by
          rw [deleteElem_rank_of_not_coloop M (hMcol e), hMr]
        have hdel_T : (deleteElem M e).rk T = 4 := by
          rw [deleteElem_rk]
          have her : erase T e = T := by
            apply subset_ext; intro x; unfold erase
            by_cases hxe : x = e
            · subst hxe; simp [heT]
            · simp [hxe]
          rw [her]; exact hMT
        have hdel_res : restrictSub (deleteElem M e) T = restrictSub M T := by
          apply finMatroid_ext; intro A
          rw [restrictSub_rk, deleteElem_rk, restrictSub_rk]
          congr 1; apply subset_ext; intro x; unfold erase inter
          by_cases hxe : x = e
          · subst hxe; simp [heT]
          · simp [hxe]
        have hsd_lt : card (sdiff (nonloops (deleteElem M e)) T) < card (sdiff (nonloops M) T) := by
          have hsub_sd : sub (sdiff (nonloops (deleteElem M e)) T) (erase (sdiff (nonloops M) T) e) := by
            intro x hx
            have ⟨hxnl, hxT⟩ := (Bool.and_eq_true _ _).mp hx
            have hxe : x ≠ e := by
              intro heq; subst heq
              have hnl' := (mem_nonloops_iff (deleteElem M x) x).mp hxnl
              apply hnl'; unfold IsLoop; rw [deleteElem_rk]
              have her : erase (sing x) x = emptySet := by
                apply subset_ext; intro y; unfold erase sing emptySet; by_cases h : y = x <;> simp [h]
              rw [her, rk_empty]
            have hnlM : nonloops M x = true := by
              have hnl' := (mem_nonloops_iff (deleteElem M e) x).mp hxnl
              rw [mem_nonloops_iff]; intro hl; apply hnl'; unfold IsLoop; rw [deleteElem_rk]
              have hle := M.rk_mono (erase (sing x) e) (sing x) (erase_sub _ _)
              unfold IsLoop at hl; omega
            unfold erase sdiff; simp [hnlM, hxT, hxe]
          have hle := card_mono hsub_sd
          have hcer := card_erase_of_true he_sd
          change card (sdiff (nonloops (deleteElem M e)) T) < card (sdiff (nonloops M) T); omega
        have hih := ih (deleteElem M e) hdel_rk hdel_T (by rw [hdel_res]; exact hMTcol) (by omega)
        rw [hdel_res] at hih
        omega
  exact aux (card (sdiff (nonloops S) T)) S hr hT_rk hTcol (Nat.le_refl _)

/-- **Simple Rank-Four Sign Criterion (Section 6.2, Fact 3)**:
    If `S` is parallel-free on nonloops (`depCount S 2 = 0`), coloopless, and rank 4,
    then either `0 ≤ g_3(S)`, OR `g_3(S) = -1 ∧ g_4(S) < 0` AND `S` has a rank-2 flat
    of size `nonloopCount S - 3` (which for `nonloopCount S = 8` is a 5-point line). -/
private theorem poly_g3_lines (a b : Int) :
    (a + b - 1 + ↑(2 : Nat)) * (a + b - 1 + ↑(2 : Nat) - 1) * (a + b - 1 + ↑(2 : Nat) - 2) -
    (a + 2) * (a + 2 - 1) * (a + 2 - 2) -
    (b + 2) * (b + 2 - 1) * (b + 2 - 2) =
    3 * (a * (a * (b - 1) - 1) + b * (b * (a - 1) - 1)) := by
  grind

theorem simple_rank4_sign {n : Nat} (S : FinMatroid n) (hr : S.rank = 4)
    (hcol : IsColoopless S) (hpf : depCount S 2 = 0) :
    0 ≤ S.gCoeff 3 ∨
    (S.gCoeff 3 = -1 ∧ S.gCoeff 4 < 0 ∧ ∃ L ∈ flatsOfRank S 2, card L = nonloopCount S - 3) := by
  have hm := nonloopCount_ge_rank_succ_of_coloopless S (by omega) hcol
  have hpair_ind : ∀ x y : Fin n, nonloops S x = true → nonloops S y = true → x ≠ y →
      S.rk (union (sing x) (sing y)) = 2 := by
    intro x y hx hy hxy
    let P2 := union (sing x) (sing y)
    have hP2_nl : sub P2 (nonloops S) := fun z hz => by
      unfold P2 union sing at hz
      exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by rw [of_decide_eq_true h]; exact hx)
                                              (fun h => by rw [of_decide_eq_true h]; exact hy)
    have hP2_c : card P2 = 2 := by
      have hu : P2 = ins x (sing y) := by apply subset_ext; intro z; simp [P2, union, ins, sing]
      rw [hu, card_ins_of_false (by unfold sing; simp [hxy]), card_sing]
    have hP2_ind : S.isIndep P2 = true := by
      cases hi : S.isIndep P2
      · exfalso
        have hge1 : 1 ≤ depCount S 2 := by
          unfold depCount
          have aux : ∀ l : List (Subset n), P2 ∈ l →
              1 ≤ l.countP (fun A => decide (sub A (nonloops S)) && !S.isIndep A && decide (card A = 2)) := by
            intro l hml; induction l with
            | nil => exact absurd hml List.not_mem_nil
            | cons A r ih =>
              rw [List.countP_cons]; rw [List.mem_cons] at hml
              rcases hml with rfl | hr'
              · simp [hP2_nl, hi, hP2_c]
              · have := ih hr'; omega
          exact aux (allSubsets n) (mem_allSubsets P2)
        omega
      · rfl
    rw [(isIndep_iff S P2).mp hP2_ind, hP2_c]
  have hcirc_nl_ge2 : ∀ C : Subset n, IsCircuit S C → 2 ≤ card C → sub C (nonloops S) := by
    intro C hC hc2 x hx
    rw [mem_nonloops_iff]; intro hl
    have hcer := card_erase_of_true hx
    obtain ⟨y, hy, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase C x) (by rw [card_empty]; omega)
    have hyC := erase_sub C x y hy
    have hxy : x ≠ y := by unfold erase at hy; intro h; subst h; simp at hy
    have hsub_s : sub (sing x) (erase C y) := fun z hz => by
      rw [of_decide_eq_true hz]; unfold erase; simp [hx, hxy]
    have hind := (isIndep_iff S (sing x)).mp (indep_subset S (hC.2 y hyC) hsub_s)
    rw [hl, card_sing] at hind; omega
  have hcirc_ge3 : ∀ C : Subset n, IsCircuit S C → sub C (nonloops S) → 3 ≤ card C := by
    intro C hC hCnl
    have hcpos := circuit_nonempty hC
    by_cases hlt : card C < 3
    · exfalso
      have hne1 : card C ≠ 1 := by
        intro h1
        obtain ⟨x, hx, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := C) (by rw [card_empty]; omega)
        have hC1 : C = sing x := (eq_of_sub_of_card_eq (fun y hy => by rw [of_decide_eq_true hy]; exact hx) (by rw [card_sing]; omega)).symm
        have hrk := circuit_rk hC
        have hr1 := (not_isLoop_iff_rk_one S x).mp ((mem_nonloops_iff S x).mp (hCnl x hx))
        rw [hC1, hr1, card_sing] at hrk; omega
      have hc2 : card C = 2 := by omega
      obtain ⟨x, hx, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := C) (by rw [card_empty]; omega)
      have hcer := card_erase_of_true hx
      obtain ⟨y, hy, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase C x) (by rw [card_empty]; omega)
      have hyC : C y = true := erase_sub C x y hy
      have hxy : x ≠ y := by unfold erase at hy; intro h; subst h; simp at hy
      have hC2 : C = union (sing x) (sing y) := by
        have hsub : sub (union (sing x) (sing y)) C := fun z hz => by
          unfold union sing at hz
          exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by rw [of_decide_eq_true h]; exact hx)
                                                  (fun h => by rw [of_decide_eq_true h]; exact hyC)
        have hc : card (union (sing x) (sing y)) = 2 := by
          have hu : union (sing x) (sing y) = ins x (sing y) := by apply subset_ext; intro z; simp [union, ins, sing]
          rw [hu, card_ins_of_false (by unfold sing; simp [hxy]), card_sing]
        exact (eq_of_sub_of_card_eq hsub (by omega)).symm
      have hrk := circuit_rk hC
      rw [hC2, hpair_ind x y (hCnl x hx) (hCnl y hyC) hxy] at hrk
      have hc2' : card (union (sing x) (sing y)) = 2 := by rw [← hC2]; exact hc2
      omega
    · omega
  -- Case 1: S has a 5-circuit C
  by_cases h5 : ∃ C : Subset n, IsCircuit S C ∧ card C = 5
  · left
    obtain ⟨C, hC, hCc⟩ := h5
    have hCrk : S.rk C = 4 := by have := circuit_rk hC; omega
    have hCcol : IsColoopless (restrictSub S C) := by
      intro x hxcol
      unfold IsColoop at hxcol
      have hres_rk : (restrictSub S C).rank = 4 := by
        change S.rk (inter fullSet C) = 4
        have hi : inter fullSet C = C := by apply subset_ext; intro y; simp [inter, fullSet]
        rw [hi]; exact hCrk
      have hres_er : (restrictSub S C).rk (erase fullSet x) = S.rk (erase C x) := by
        rw [restrictSub_rk]; congr 1; apply subset_ext; intro y
        unfold inter erase fullSet; cases C y <;> cases decide (y = x) <;> rfl
      rw [hres_rk, hres_er] at hxcol
      cases hCx : C x
      · have her : erase C x = C := by
          apply subset_ext; intro y; unfold erase
          by_cases h : y = x
          · subst h; simp [hCx]
          · simp [h]
        rw [her, hCrk] at hxcol; omega
      · have hind := (isIndep_iff S (erase C x)).mp (hC.2 x hCx)
        have hcer := card_erase_of_true hCx; omega
    have hle := rank4_g3_ge_of_spanning_sub S hr C hCrk hCcol
    have hCnl_eq : nonloops (restrictSub S C) = C := by
      apply subset_ext; intro x
      cases hCx : C x
      · unfold nonloops; rw [restrictSub_rk]
        have hi : inter (sing x) C = emptySet := by
          apply subset_ext; intro y; unfold inter sing emptySet
          by_cases h : y = x
          · subst h; simp [hCx]
          · simp [h]
        rw [hi, rk_empty]; rfl
      · unfold nonloops; rw [restrictSub_rk]
        have hi : inter (sing x) C = sing x := by
          apply subset_ext; intro y; unfold inter sing
          by_cases h : y = x
          · subst h; simp [hCx]
          · simp [h]
        rw [hi]
        have hnl := hcirc_nl_ge2 C hC (by omega) x hCx
        have hr1 := (not_isLoop_iff_rk_one S x).mp ((mem_nonloops_iff S x).mp hnl)
        simp [hr1]
    have hCnl_cnt : nonloopCount (restrictSub S C) = 5 := by rw [← card_nonloops, hCnl_eq, hCc]
    have hC_r : (restrictSub S C).rank = 4 := by
      change S.rk (inter fullSet C) = 4
      have hi : inter fullSet C = C := by apply subset_ext; intro y; simp [inter, fullSet]
      rw [hi]; exact hCrk
    have hCd2 : depCount (restrictSub S C) 2 = 0 := by
      unfold depCount
      have aux : ∀ l : List (Subset n),
          l.countP (fun A => decide (sub A (nonloops (restrictSub S C))) && !(restrictSub S C).isIndep A && decide (card A = 2)) = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons A r ih =>
          rw [List.countP_cons, ih]
          by_cases hA : sub A (nonloops (restrictSub S C)) ∧ card A = 2
          · rw [hCnl_eq] at hA
            obtain ⟨y, hyC, hyA⟩ := exists_mem_sdiff_of_card_lt (A := A) (B := C) (by omega)
            have hAsub : sub A (erase C y) := fun z hz => by
              unfold erase; have hne : z ≠ y := fun h => by subst h; rw [hyA] at hz; exact Bool.noConfusion hz
              simp [hA.1 z hz, hne]
            have hindS := indep_subset S (hC.2 y hyC) hAsub
            have hindR : (restrictSub S C).isIndep A = true := by
              rw [isIndep_iff, restrictSub_rk]
              have hi : inter A C = A := by apply subset_ext; intro z; unfold inter; cases hAz : A z; rfl; simp [hA.1 z hAz]
              rw [hi]; exact (isIndep_iff S A).mp hindS
            simp [hindR]
          · cases h1 : decide (sub A (nonloops (restrictSub S C)))
            · simp
            · cases h2 : decide (card A = 2)
              · simp
              · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hA
      exact aux (allSubsets n)
    have hCd3 : depCount (restrictSub S C) 3 = 0 := by
      unfold depCount
      have aux : ∀ l : List (Subset n),
          l.countP (fun A => decide (sub A (nonloops (restrictSub S C))) && !(restrictSub S C).isIndep A && decide (card A = 3)) = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons A r ih =>
          rw [List.countP_cons, ih]
          by_cases hA : sub A (nonloops (restrictSub S C)) ∧ card A = 3
          · rw [hCnl_eq] at hA
            obtain ⟨y, hyC, hyA⟩ := exists_mem_sdiff_of_card_lt (A := A) (B := C) (by omega)
            have hAsub : sub A (erase C y) := fun z hz => by
              unfold erase; have hne : z ≠ y := fun h => by subst h; rw [hyA] at hz; exact Bool.noConfusion hz
              simp [hA.1 z hz, hne]
            have hindS := indep_subset S (hC.2 y hyC) hAsub
            have hindR : (restrictSub S C).isIndep A = true := by
              rw [isIndep_iff, restrictSub_rk]
              have hi : inter A C = A := by apply subset_ext; intro z; unfold inter; cases hAz : A z; rfl; simp [hA.1 z hAz]
              rw [hi]; exact (isIndep_iff S A).mp hindS
            simp [hindR]
          · cases h1 : decide (sub A (nonloops (restrictSub S C)))
            · simp
            · cases h2 : decide (card A = 3)
              · simp
              · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hA
      exact aux (allSubsets n)
    have hg3_0 := gCoeff_three_eq (restrictSub S C) (by omega) (by omega)
    dsimp only at hg3_0; rw [hCnl_cnt, hC_r, hCd2, hCd3] at hg3_0
    have hb23 : binom (5 - (4 + 1) + 2) 3 = 0 := rfl
    rw [hb23] at hg3_0; omega
  · -- Case 2: S has a 4-circuit C
    by_cases h4 : ∃ C : Subset n, IsCircuit S C ∧ card C = 4
    · left
      obtain ⟨C, hC, hCc⟩ := h4
      have hCnl := hcirc_nl_ge2 C hC (by omega)
      have hCrk : S.rk C = 3 := by have := circuit_rk hC; omega
      have hSC_col : IsColoopless (contractSub S C) := coloopless_contractSub hcol C
      have hSC_rk : (contractSub S C).rank = 1 := by
        have hu : union fullSet C = fullSet := by apply subset_ext; intro z; simp [union, fullSet]
        change S.rk (union fullSet C) - S.rk C = 1; rw [hu, ← FinMatroid.rank, hr, hCrk]
      have hSC_nl := nonloopCount_ge_rank_succ_of_coloopless (contractSub S C) (by omega) hSC_col
      obtain ⟨x, hx_nl, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := nonloops (contractSub S C))
        (by rw [card_empty, card_nonloops]; omega)
      have hcer_x := card_erase_of_true hx_nl
      obtain ⟨y, hy_nl, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase (nonloops (contractSub S C)) x)
        (by rw [card_empty]; rw [card_nonloops] at hcer_x; omega)
      have hxy : x ≠ y := by unfold erase at hy_nl; intro h; subst h; simp at hy_nl
      have hy_nl' := erase_sub _ x y hy_nl
      have hmem_not_cl : ∀ z, nonloops (contractSub S C) z = true →
          S.rk (ins z C) = 4 ∧ C z = false ∧ nonloops S z = true := by
        intro z hz
        have hnz := (mem_nonloops_iff (contractSub S C) z).mp hz
        have hne0 : S.rk (union (sing z) C) - S.rk C ≠ 0 := hnz
        have hu : union (sing z) C = ins z C := by apply subset_ext; intro w; simp [union, sing, ins]
        rw [hu, hCrk] at hne0
        have hle := rk_le_rank S (ins z C); rw [hr] at hle
        have h4z : S.rk (ins z C) = 4 := by omega
        have hzC : C z = false := by cases h : C z; rfl; rw [ins_eq_self h, hCrk] at h4z; omega
        have hznl : nonloops S z = true := by
          rw [mem_nonloops_iff]; intro hl; rw [rk_ins_of_loop S hl C, hCrk] at h4z; omega
        exact ⟨h4z, hzC, hznl⟩
      obtain ⟨hx4, hxC, hxS⟩ := hmem_not_cl x hx_nl
      obtain ⟨hy4, hyC, hyS⟩ := hmem_not_cl y hy_nl'
      let S0_set := ins x (ins y C)
      let S0 := restrictSub S S0_set
      have hS0_rk : S.rk S0_set = 4 := by
        have hge := S.rk_mono (ins x C) S0_set (fun z hz => by
          unfold ins at hz; unfold S0_set ins
          exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by simp [h]) (fun h => by simp [h]))
        have hle := rk_le_rank S S0_set; omega
      have hS0_c : card S0_set = 6 := by
        rw [card_ins_of_false (by unfold ins; simp [hxy, hxC]), card_ins_of_false hyC, hCc]
      have hS0_col : IsColoopless S0 := by
        intro z hzcol
        unfold IsColoop at hzcol
        have hrrk : S0.rank = 4 := by
          change S.rk (inter fullSet S0_set) = 4
          have hi : inter fullSet S0_set = S0_set := by apply subset_ext; intro w; simp [inter, fullSet]
          rw [hi]; exact hS0_rk
        have hrer : S0.rk (erase fullSet z) = S.rk (erase S0_set z) := by
          rw [restrictSub_rk]; congr 1; apply subset_ext; intro w
          unfold inter erase fullSet; cases S0_set w <;> cases decide (w = z) <;> rfl
        rw [hrrk, hrer] at hzcol
        by_cases hzx : z = x
        · subst hzx
          have hsub : sub (ins y C) (erase S0_set z) := fun w hw => by
            unfold ins at hw; unfold erase S0_set ins
            rcases (Bool.or_eq_true _ _).mp hw with hwy | hwC
            · have hne : w ≠ z := by rw [of_decide_eq_true hwy]; exact hxy.symm
              simp [hwy, hne]
            · have hne : w ≠ z := fun h => by subst h; rw [hxC] at hwC; exact Bool.noConfusion hwC
              simp [hwC, hne]
          have := S.rk_mono _ _ hsub; omega
        · by_cases hzy : z = y
          · subst hzy
            have hsub : sub (ins x C) (erase S0_set z) := fun w hw => by
              unfold ins at hw; unfold erase S0_set ins
              rcases (Bool.or_eq_true _ _).mp hw with hwx | hwC
              · have hne : w ≠ z := by rw [of_decide_eq_true hwx]; exact hxy
                simp [hwx, hne]
              · have hne : w ≠ z := fun h => by subst h; rw [hyC] at hwC; exact Bool.noConfusion hwC
                simp [hwC, hne]
            have := S.rk_mono _ _ hsub; omega
          · cases hzC : C z
            · have her : erase S0_set z = S0_set := by
                apply subset_ext; intro w; unfold erase S0_set ins
                by_cases hwz : w = z
                · subst hwz; simp [hzx, hzy, hzC]
                · simp [hwz]
              rw [her, hS0_rk] at hzcol; omega
            · have her_rk : S.rk (erase C z) = 3 := by
                have := (isIndep_iff S (erase C z)).mp (hC.2 z hzC)
                have := card_erase_of_true hzC; omega
              have hcl_eq : cl S (erase C z) = cl S C := by
                apply sub_antisymm (cl_mono S (erase_sub C z))
                intro w hw; unfold cl at hw ⊢
                have hle1 := S.rk_mono (erase C z) (ins w (erase C z)) (sub_ins w _)
                have hle2 := S.rk_mono (ins w (erase C z)) (ins w C) (fun u hu => by
                  unfold ins at hu ⊢; exact ((Bool.or_eq_true _ _).mp hu).elim (fun h => by simp [h]) (fun h => by simp [erase_sub C z u h]))
                have h1 := of_decide_eq_true hw; exact decide_eq_true (by omega)
              have hx_ncl : cl S (erase C z) x = false := by
                rw [hcl_eq]; unfold cl; apply decide_eq_false; omega
              unfold cl at hx_ncl
              have hne3 : S.rk (ins x (erase C z)) ≠ 3 := by rw [← her_rk]; exact of_decide_eq_false hx_ncl
              have hge3 := S.rk_mono (erase C z) (ins x (erase C z)) (sub_ins x _)
              have hle4 := S.rk_mono (ins x (erase C z)) (erase S0_set z) (fun w hw => by
                unfold ins at hw; unfold erase S0_set ins
                rcases (Bool.or_eq_true _ _).mp hw with hwx | hwer
                · have hne : w ≠ z := by rw [of_decide_eq_true hwx]; exact Ne.symm hzx
                  simp [hwx, hne]
                · have ⟨hwC, hwne⟩ := (Bool.and_eq_true _ _).mp hwer
                  simp [hwC, of_decide_eq_false (eq_false_of_not_eq_true hwne)])
              omega
      have hge_S0 : S0.gCoeff 3 ≤ S.gCoeff 3 := rank4_g3_ge_of_spanning_sub S hr S0_set hS0_rk hS0_col
      have hS0_nl_eq : nonloops S0 = S0_set := by
        apply subset_ext; intro z
        cases hz : S0_set z
        · unfold nonloops S0; rw [restrictSub_rk]
          have hi : inter (sing z) S0_set = emptySet := by
            apply subset_ext; intro w; unfold inter sing emptySet
            by_cases h : w = z
            · subst h; simp [hz]
            · simp [h]
          rw [hi, rk_empty]; rfl
        · unfold nonloops S0; rw [restrictSub_rk]
          have hi : inter (sing z) S0_set = sing z := by
            apply subset_ext; intro w; unfold inter sing
            by_cases h : w = z
            · subst h; simp [hz]
            · simp [h]
          rw [hi]
          have hznl : nonloops S z = true := by
            unfold S0_set ins at hz
            rcases (Bool.or_eq_true _ _).mp hz with h1 | hz2
            · rw [of_decide_eq_true h1]; exact hxS
            · rcases (Bool.or_eq_true _ _).mp hz2 with h2 | h3
              · rw [of_decide_eq_true h2]; exact hyS
              · exact hCnl z h3
          simp [(not_isLoop_iff_rk_one S z).mp ((mem_nonloops_iff S z).mp hznl)]
      have hS0_nlc : nonloopCount S0 = 6 := by rw [← card_nonloops, hS0_nl_eq, hS0_c]
      have hS0_r : S0.rank = 4 := by
        change S.rk (inter fullSet S0_set) = 4
        have hi : inter fullSet S0_set = S0_set := by apply subset_ext; intro w; simp [inter, fullSet]
        rw [hi]; exact hS0_rk
      have hS0_d2 : depCount S0 2 = 0 := by
        unfold depCount
        have aux : ∀ l : List (Subset n),
            l.countP (fun A => decide (sub A (nonloops S0)) && !S0.isIndep A && decide (card A = 2)) = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons A r ih =>
            rw [List.countP_cons, ih]
            by_cases hA : sub A (nonloops S0) ∧ card A = 2
            · rw [hS0_nl_eq] at hA
              obtain ⟨u, huA, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
              have hcer := card_erase_of_true huA
              obtain ⟨v, hvA, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase A u) (by rw [card_empty]; omega)
              have hvA' := erase_sub A u v hvA
              have huv : u ≠ v := by unfold erase at hvA; intro h; subst h; simp at hvA
              have hAeq : A = union (sing u) (sing v) := by
                have hsub : sub (union (sing u) (sing v)) A := fun w hw => by
                  unfold union sing at hw
                  exact ((Bool.or_eq_true _ _).mp hw).elim (fun h => by rw [of_decide_eq_true h]; exact huA)
                                                          (fun h => by rw [of_decide_eq_true h]; exact hvA')
                have hc : card (union (sing u) (sing v)) = 2 := by
                  have hu : union (sing u) (sing v) = ins u (sing v) := by apply subset_ext; intro w; simp [union, ins, sing]
                  rw [hu, card_ins_of_false (by unfold sing; simp [huv]), card_sing]
                exact (eq_of_sub_of_card_eq hsub (by omega)).symm
              have hSnl : sub S0_set (nonloops S) := fun w hw => by
                unfold S0_set ins at hw
                rcases (Bool.or_eq_true _ _).mp hw with h1 | hw2
                · rw [of_decide_eq_true h1]; exact hxS
                · rcases (Bool.or_eq_true _ _).mp hw2 with h2 | h3
                  · rw [of_decide_eq_true h2]; exact hyS
                  · exact hCnl w h3
              have hr2 := hpair_ind u v (hSnl u (hA.1 u huA)) (hSnl v (hA.1 v hvA')) huv
              have hi_eq : inter A S0_set = A := by
                apply subset_ext; intro w; unfold inter; cases hAw : A w; rfl; simp [hA.1 w hAw]
              have hind : S0.isIndep A = true := by
                rw [isIndep_iff, restrictSub_rk, hi_eq, hAeq, hr2, ← hAeq, hA.2]
              simp [hind]
            · cases h1 : decide (sub A (nonloops S0))
              · simp
              · cases h2 : decide (card A = 2)
                · simp
                · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hA
        exact aux (allSubsets n)
      have hS0_d3 : depCount S0 3 ≤ 1 := by
        suffices hun : ∀ T1 T2 : Subset n,
            sub T1 S0_set → S0.isIndep T1 = false → card T1 = 3 →
            sub T2 S0_set → S0.isIndep T2 = false → card T2 = 3 → T1 = T2 by
          unfold depCount
          have aux : ∀ l : List (Subset n), l.Nodup →
              l.countP (fun A => decide (sub A (nonloops S0)) && !S0.isIndep A && decide (card A = 3)) ≤ 1 := by
            intro l hnd; induction l with
            | nil => exact Nat.zero_le 1
            | cons A r ih =>
              rw [List.nodup_cons] at hnd
              rw [List.countP_cons]
              cases hp : decide (sub A (nonloops S0)) && !S0.isIndep A && decide (card A = 3)
              · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih hnd.2
              · simp only [↓reduceIte]
                have ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp hp
                have ⟨h1', h2'⟩ := (Bool.and_eq_true _ _).mp h12
                have hAsub : sub A S0_set := by rw [← hS0_nl_eq]; exact of_decide_eq_true h1'
                have hAdep : S0.isIndep A = false := eq_false_of_not_eq_true h2'
                have hAc : card A = 3 := of_decide_eq_true h3
                have hr0 : r.countP (fun B => decide (sub B (nonloops S0)) && !S0.isIndep B && decide (card B = 3)) = 0 := by
                  have haux0 : ∀ t : List (Subset n), (∀ B ∈ t, A ≠ B) →
                      t.countP (fun B => decide (sub B (nonloops S0)) && !S0.isIndep B && decide (card B = 3)) = 0 := by
                    intro t hne; induction t with
                    | nil => rfl
                    | cons B rest iht =>
                      rw [List.countP_cons, iht (fun X hX => hne X (List.mem_cons_of_mem B hX))]
                      have hAB : A ≠ B := hne B List.mem_cons_self
                      cases hpB : decide (sub B (nonloops S0)) && !S0.isIndep B && decide (card B = 3)
                      · rfl
                      · exfalso
                        have ⟨hb12, hb3⟩ := (Bool.and_eq_true _ _).mp hpB
                        have ⟨hb1, hb2⟩ := (Bool.and_eq_true _ _).mp hb12
                        have hBsub : sub B S0_set := by rw [← hS0_nl_eq]; exact of_decide_eq_true hb1
                        have hBdep : S0.isIndep B = false := eq_false_of_not_eq_true hb2
                        have hBc : card B = 3 := of_decide_eq_true hb3
                        exact hAB (hun A B hAsub hAdep hAc hBsub hBdep hBc)
                  exact haux0 r (fun B hB h => hnd.1 (h ▸ hB))
                omega
          exact aux (allSubsets n) (allSubsets_nodup n)
        intro T1 T2 hT1s hT1d hT1c hT2s hT2d hT2c
        by_cases heq : T1 = T2
        · exact heq
        · exfalso
          have hTrk2 : ∀ T : Subset n, sub T S0_set → S0.isIndep T = false → card T = 3 → S.rk T = 2 := by
            intro T hTs hTd hTc
            have hi : inter T S0_set = T := by apply subset_ext; intro w; unfold inter; cases hTw : T w; rfl; simp [hTs w hTw]
            have hne3 : S.rk T ≠ 3 := by
              intro h3; have : S0.isIndep T = true := by rw [isIndep_iff, restrictSub_rk, hi, h3, hTc]
              rw [hTd] at this; exact Bool.noConfusion this
            have hle3 : S.rk T ≤ 3 := by have := S.rk_le_card T; omega
            obtain ⟨u, huT, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := T) (by rw [card_empty]; omega)
            have hcer := card_erase_of_true huT
            obtain ⟨v, hvT, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase T u) (by rw [card_empty]; omega)
            have hvT' := erase_sub T u v hvT
            have huv : u ≠ v := by unfold erase at hvT; intro h; subst h; simp at hvT
            have hSnl : sub S0_set (nonloops S) := fun w hw => by
              unfold S0_set ins at hw
              rcases (Bool.or_eq_true _ _).mp hw with h1 | hw2
              · rw [of_decide_eq_true h1]; exact hxS
              · rcases (Bool.or_eq_true _ _).mp hw2 with h2 | h3
                · rw [of_decide_eq_true h2]; exact hyS
                · exact hCnl w h3
            have hge2 : 2 ≤ S.rk T := by
              rw [← hpair_ind u v (hSnl u (hTs u huT)) (hSnl v (hTs v hvT')) huv]
              exact S.rk_mono _ _ (fun w hw => by
                unfold union sing at hw
                exact ((Bool.or_eq_true _ _).mp hw).elim (fun h => by rw [of_decide_eq_true h]; exact huT)
                                                        (fun h => by rw [of_decide_eq_true h]; exact hvT'))
            omega
          have hr1 := hTrk2 T1 hT1s hT1d hT1c
          have hr2 := hTrk2 T2 hT2s hT2d hT2c
          have hsubU : sub (union T1 T2) S0_set := fun w hw => by
            unfold union at hw
            exact ((Bool.or_eq_true _ _).mp hw).elim (fun h => hT1s w h) (fun h => hT2s w h)
          have hci := card_union_add_card_inter T1 T2
          have hne_inter3 : card (inter T1 T2) < 3 := by
            by_cases h3 : card (inter T1 T2) = 3
            · exfalso
              have he1 : inter T1 T2 = T1 := eq_of_sub_of_card_eq (fun w hw => ((Bool.and_eq_true _ _).mp hw).1) (by omega)
              have he2 : inter T1 T2 = T2 := eq_of_sub_of_card_eq (fun w hw => ((Bool.and_eq_true _ _).mp hw).2) (by omega)
              exact heq (Eq.trans he1.symm he2)
            · have := card_mono (A := inter T1 T2) (B := T1) (fun w hw => ((Bool.and_eq_true _ _).mp hw).1); omega
          have hsm := S.rk_submod T1 T2
          rcases Nat.eq_zero_or_pos (card (inter T1 T2)) with hi0 | hipos
          · have hUeq : union T1 T2 = S0_set := eq_of_sub_of_card_eq hsubU (by omega)
            have hC_sub_U : sub C (union T1 T2) := by
              rw [hUeq]; intro w hw; unfold S0_set ins; simp [hw]
            have hC1_le2 : card (inter C T1) ≤ 2 := by
              by_cases h3 : 3 ≤ card (inter C T1)
              · exfalso
                have he1 : inter C T1 = T1 := eq_of_sub_of_card_eq (fun w hw => ((Bool.and_eq_true _ _).mp hw).2)
                  (by have := card_mono (A := inter C T1) (B := T1) (fun w hw => ((Bool.and_eq_true _ _).mp hw).2); omega)
                have hT1C : sub T1 C := fun w hw => by rw [← he1] at hw; exact ((Bool.and_eq_true _ _).mp hw).1
                obtain ⟨z, hzC, hzT1⟩ := exists_mem_sdiff_of_card_lt (A := T1) (B := C) (by omega)
                have hsub_er : sub T1 (erase C z) := fun w hw => by
                  unfold erase; have hne : w ≠ z := fun h => by subst h; rw [hzT1] at hw; exact Bool.noConfusion hw
                  simp [hT1C w hw, hne]
                have hind := (isIndep_iff S T1).mp (indep_subset S (hC.2 z hzC) hsub_er)
                omega
              · omega
            have hC2_le2 : card (inter C T2) ≤ 2 := by
              by_cases h3 : 3 ≤ card (inter C T2)
              · exfalso
                have he2 : inter C T2 = T2 := eq_of_sub_of_card_eq (fun w hw => ((Bool.and_eq_true _ _).mp hw).2)
                  (by have := card_mono (A := inter C T2) (B := T2) (fun w hw => ((Bool.and_eq_true _ _).mp hw).2); omega)
                have hT2C : sub T2 C := fun w hw => by rw [← he2] at hw; exact ((Bool.and_eq_true _ _).mp hw).1
                obtain ⟨z, hzC, hzT2⟩ := exists_mem_sdiff_of_card_lt (A := T2) (B := C) (by omega)
                have hsub_er : sub T2 (erase C z) := fun w hw => by
                  unfold erase; have hne : w ≠ z := fun h => by subst h; rw [hzT2] at hw; exact Bool.noConfusion hw
                  simp [hT2C w hw, hne]
                have hind := (isIndep_iff S T2).mp (indep_subset S (hC.2 z hzC) hsub_er)
                omega
              · omega
            have hC_sum : card (inter C T1) + card (inter C T2) = 4 := by
              have hu : union (inter C T1) (inter C T2) = C := by
                apply subset_ext; intro w; unfold union inter
                cases hCw : C w
                · simp
                · have := hC_sub_U w hCw; unfold union at this; simp [this]
              have hi : inter (inter C T1) (inter C T2) = emptySet := by
                have hemp := card_eq_zero_iff.mp hi0
                apply subset_ext; intro w; unfold inter emptySet
                cases h1 : T1 w <;> cases h2 : T2 w
                · simp
                · simp
                · simp
                · exfalso; have : inter T1 T2 w = true := by unfold inter; simp [h1, h2]
                  rw [hemp] at this; exact Bool.noConfusion this
              have := card_union_add_card_inter (inter C T1) (inter C T2)
              rw [hu, hi, card_empty, hCc] at this; omega
            have hC1_2 : card (inter C T1) = 2 := by omega
            have hC2_2 : card (inter C T2) = 2 := by omega
            have hr_eq : ∀ T : Subset n, sub T S0_set → S.rk T = 2 → card (inter C T) = 2 →
                cl S (inter C T) = cl S T := by
              intro T hTs hrT hc2
              have hr_i : S.rk (inter C T) = 2 := by
                obtain ⟨z, hzC, hzi⟩ := exists_mem_sdiff_of_card_lt (A := inter C T) (B := C) (by omega)
                have hsub_er : sub (inter C T) (erase C z) := fun w hw => by
                  unfold erase; have hne : w ≠ z := fun h => by subst h; rw [hzi] at hw; exact Bool.noConfusion hw
                  simp [((Bool.and_eq_true _ _).mp hw).1, hne]
                rw [(isIndep_iff S _).mp (indep_subset S (hC.2 z hzC) hsub_er), hc2]
              apply sub_antisymm (cl_mono S (fun w hw => ((Bool.and_eq_true _ _).mp hw).2))
              intro w hw; unfold cl at hw ⊢
              have h1 := S.rk_mono (inter C T) (ins w (inter C T)) (sub_ins w _)
              have h2 := S.rk_mono (ins w (inter C T)) (ins w T) (fun u hu => by
                unfold ins at hu ⊢; exact ((Bool.or_eq_true _ _).mp hu).elim (fun h => by simp [h]) (fun h => by simp [((Bool.and_eq_true _ _).mp h).2]))
              have h3 := of_decide_eq_true hw
              apply decide_eq_true
              change S.rk (ins w (inter C T)) = S.rk (inter C T)
              omega
            have hcl1 := hr_eq T1 hT1s hr1 hC1_2
            have hcl2 := hr_eq T2 hT2s hr2 hC2_2
            have hU_clC : sub (union T1 T2) (cl S C) := by
              intro w hw; unfold union at hw
              rcases (Bool.or_eq_true _ _).mp hw with hw1 | hw2
              · have h1 := sub_cl S T1 w hw1; rw [← hcl1] at h1
                exact cl_mono S (fun u hu => ((Bool.and_eq_true _ _).mp hu).1) w h1
              · have h2 := sub_cl S T2 w hw2; rw [← hcl2] at h2
                exact cl_mono S (fun u hu => ((Bool.and_eq_true _ _).mp hu).1) w h2
            have hle4 : S.rk (union T1 T2) ≤ S.rk C := by
              rw [← rk_cl S C]; exact S.rk_mono _ _ hU_clC
            rw [hUeq, hS0_rk, hCrk] at hle4; omega
          · have hr_i : S.rk (inter T1 T2) = card (inter T1 T2) := by
              have hle2 : card (inter T1 T2) ≤ 2 := by omega
              have hSnl : sub (inter T1 T2) (nonloops S) := fun w hw => by
                have hwS0 := hT1s w ((Bool.and_eq_true _ _).mp hw).1
                unfold S0_set ins at hwS0
                rcases (Bool.or_eq_true _ _).mp hwS0 with h1 | hw2
                · rw [of_decide_eq_true h1]; exact hxS
                · rcases (Bool.or_eq_true _ _).mp hw2 with h2 | h3
                  · rw [of_decide_eq_true h2]; exact hyS
                  · exact hCnl w h3
              by_cases h1 : card (inter T1 T2) = 1
              · obtain ⟨u, hu, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := inter T1 T2) (by rw [card_empty]; omega)
                have heq1 : inter T1 T2 = sing u := (eq_of_sub_of_card_eq (fun w hw => by rw [of_decide_eq_true hw]; exact hu) (by rw [card_sing]; omega)).symm
                rw [h1, heq1]; exact (not_isLoop_iff_rk_one S u).mp ((mem_nonloops_iff S u).mp (hSnl u hu))
              · have hc2 : card (inter T1 T2) = 2 := by omega
                obtain ⟨u, hu, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := inter T1 T2) (by rw [card_empty]; omega)
                have hcer := card_erase_of_true hu
                obtain ⟨v, hv, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase (inter T1 T2) u) (by rw [card_empty]; omega)
                have hv' := erase_sub _ u v hv
                have huv : u ≠ v := by unfold erase at hv; intro h; subst h; simp at hv
                have heq2 : inter T1 T2 = union (sing u) (sing v) := by
                  have hsub : sub (union (sing u) (sing v)) (inter T1 T2) := fun w hw => by
                    unfold union sing at hw
                    exact ((Bool.or_eq_true _ _).mp hw).elim (fun h => by rw [of_decide_eq_true h]; exact hu)
                                                            (fun h => by rw [of_decide_eq_true h]; exact hv')
                  have hc : card (union (sing u) (sing v)) = 2 := by
                    have hu' : union (sing u) (sing v) = ins u (sing v) := by apply subset_ext; intro w; simp [union, ins, sing]
                    rw [hu', card_ins_of_false (by unfold sing; simp [huv]), card_sing]
                  exact (eq_of_sub_of_card_eq hsub (by omega)).symm
                rw [hc2, heq2]; exact hpair_ind u v (hSnl u hu) (hSnl v hv') huv
            have hU_rk : S.rk (union T1 T2) ≤ 4 - card (inter T1 T2) := by omega
            obtain ⟨z, hzS0, hzU⟩ := exists_mem_sdiff_of_card_lt (A := union T1 T2) (B := S0_set) (by omega)
            have hsub_er : sub (union T1 T2) (erase S0_set z) := fun w hw => by
              unfold erase; have hne : w ≠ z := fun h => by subst h; rw [hzU] at hw; exact Bool.noConfusion hw
              simp [hsubU w hw, hne]
            have hcer := card_erase_of_true hzS0
            have hdiff_rk : S.rk (erase S0_set z) ≤ S.rk (union T1 T2) + card (sdiff (erase S0_set z) (union T1 T2)) := by
              have hu : union (union T1 T2) (sdiff (erase S0_set z) (union T1 T2)) = erase S0_set z := by
                apply subset_ext; intro w; unfold union sdiff
                cases h1 : union T1 T2 w
                · unfold union at h1; simp [h1]
                · have h2 := hsub_er w h1; unfold union at h1; simp [h1, h2]
              have hsm2 := S.rk_submod (union T1 T2) (sdiff (erase S0_set z) (union T1 T2))
              have hle_sd := S.rk_le_card (sdiff (erase S0_set z) (union T1 T2))
              rw [hu] at hsm2; omega
            have hsd_card : card (sdiff (erase S0_set z) (union T1 T2)) + card (union T1 T2) = card (erase S0_set z) := by
              have hu : union (sdiff (erase S0_set z) (union T1 T2)) (union T1 T2) = erase S0_set z := by
                apply subset_ext; intro w; unfold union sdiff
                cases h1 : union T1 T2 w
                · unfold union at h1; simp [h1]
                · have h2 := hsub_er w h1; unfold union at h1; simp [h1, h2]
              have hi : inter (sdiff (erase S0_set z) (union T1 T2)) (union T1 T2) = emptySet := by
                apply subset_ext; intro w; unfold inter sdiff emptySet; cases erase S0_set z w <;> cases union T1 T2 w <;> rfl
              have := card_union_add_card_inter (sdiff (erase S0_set z) (union T1 T2)) (union T1 T2)
              rw [hu, hi, card_empty] at this; omega
            have hcol_z : IsColoop S0 z := by
              unfold IsColoop
              have hrrk : S0.rank = 4 := hS0_r
              have hrer : S0.rk (erase fullSet z) = S.rk (erase S0_set z) := by
                rw [restrictSub_rk]; congr 1; apply subset_ext; intro w
                unfold inter erase fullSet; cases S0_set w <;> cases decide (w = z) <;> rfl
              rw [hrrk, hrer]; omega
            exact hS0_col z hcol_z
      have hg3_S0 := gCoeff_three_eq S0 (by omega) (by omega)
      dsimp only at hg3_S0; rw [hS0_nlc, hS0_r, hS0_d2] at hg3_S0
      have hb33 : binom (6 - (4 + 1) + 2) 3 = 1 := rfl
      rw [hb33] at hg3_S0
      omega
    · -- Case 3: ALL circuits of S are triangles (card C = 3)!
      have hall_tri : ∀ C : Subset n, IsCircuit S C → sub C (nonloops S) → card C = 3 := by
        intro C hC hCnl
        have hge3 := hcirc_ge3 C hC hCnl
        have hle5 : card C ≤ 5 := by
          have := circuit_rk hC; have := rk_le_rank S C; omega
        have hne4 : card C ≠ 4 := fun h => h4 ⟨C, hC, h⟩
        have hne5 : card C ≠ 5 := fun h => h5 ⟨C, hC, h⟩
        omega
      have hlines_disj : ∀ L1 L2 : Subset n, L1 ∈ flatsOfRank S 2 → L2 ∈ flatsOfRank S 2 →
          3 ≤ card L1 → 3 ≤ card L2 → L1 ≠ L2 → ∀ p, L1 p = true → L2 p = false := by
        intro L1 L2 hL1 hL2 hc1 hc2 hne p hp1
        cases hp2 : L2 p
        · rfl
        · exfalso
          have hpick2 : ∀ L : Subset n, 3 ≤ card L → L p = true →
              ∃ a b : Fin n, L a = true ∧ L b = true ∧ a ≠ p ∧ b ≠ p ∧ a ≠ b := by
            intro L hcL hpL
            have hcer := card_erase_of_true hpL
            obtain ⟨a, ha, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase L p) (by rw [card_empty]; omega)
            have hcer2 := card_erase_of_true ha
            obtain ⟨b, hb, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase (erase L p) a) (by rw [card_empty]; omega)
            have hap : a ≠ p := by unfold erase at ha; intro h; subst h; simp at ha
            have haL : L a = true := erase_sub L p a ha
            have hb1 := erase_sub _ a b hb
            have hba : b ≠ a := by unfold erase at hb; intro h; subst h; simp at hb
            have hbp : b ≠ p := by unfold erase at hb1; intro h; subst h; simp at hb1
            have hbL : L b = true := erase_sub L p b hb1
            exact ⟨a, b, haL, hbL, hap, hbp, hba.symm⟩
          obtain ⟨a1, b1, ha1, hb1, ha1p, hb1p, hab1⟩ := hpick2 L1 hc1 hp1
          obtain ⟨a2, b2, ha2, hb2, ha2p, hb2p, hab2⟩ := hpick2 L2 hc2 hp2
          have hL1p := (mem_flatsOfRank S 2 L1).mp hL1
          have hL2p := (mem_flatsOfRank S 2 L2).mp hL2
          have hdisj_ex : ∀ x, L1 x = true → x ≠ p → L2 x = false := by
            intro x hx1 hxp; cases hx2 : L2 x; rfl; exfalso
            have hr2 := hpair_ind x p (hL1p.1 x hx1) (hL1p.1 p hp1) hxp
            have hsub1 : sub (union (sing x) (sing p)) L1 := fun z hz => by
              unfold union sing at hz; exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by rw [of_decide_eq_true h]; exact hx1) (fun h => by rw [of_decide_eq_true h]; exact hp1)
            have hsub2 : sub (union (sing x) (sing p)) L2 := fun z hz => by
              unfold union sing at hz; exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by rw [of_decide_eq_true h]; exact hx2) (fun h => by rw [of_decide_eq_true h]; exact hp2)
            exact hne (Eq.trans (flat_unique_of_sub_rk S hL1 hsub1 hr2) (flat_unique_of_sub_rk S hL2 hsub2 hr2).symm)
          have ha1n2 := hdisj_ex a1 ha1 ha1p
          have hb1n2 := hdisj_ex b1 hb1 hb1p
          have hne_12 : a1 ≠ a2 ∧ a1 ≠ b2 ∧ b1 ≠ a2 ∧ b1 ≠ b2 :=
            ⟨fun h => by subst h; rw [ha2] at ha1n2; exact Bool.noConfusion ha1n2,
             fun h => by subst h; rw [hb2] at ha1n2; exact Bool.noConfusion ha1n2,
             fun h => by subst h; rw [ha2] at hb1n2; exact Bool.noConfusion hb1n2,
             fun h => by subst h; rw [hb2] at hb1n2; exact Bool.noConfusion hb1n2⟩
          let Q := ins a1 (ins b1 (ins a2 (sing b2)))
          have hQc : card Q = 4 := by
            rw [card_ins_of_false (by unfold ins sing; simp [hab1, hne_12.1, hne_12.2.1]),
                card_ins_of_false (by unfold ins sing; simp [hne_12.2.2.1, hne_12.2.2.2]),
                card_ins_of_false (by unfold sing; simp [hab2]), card_sing]
          have hQrk_le3 : S.rk Q ≤ 3 := by
            have hsubU : sub Q (union L1 L2) := fun z hz => by
              unfold Q ins sing at hz; unfold union
              rcases (Bool.or_eq_true _ _).mp hz with h1 | hz
              · rw [of_decide_eq_true h1]; simp [ha1]
              · rcases (Bool.or_eq_true _ _).mp hz with h2 | hz
                · rw [of_decide_eq_true h2]; simp [hb1]
                · rcases (Bool.or_eq_true _ _).mp hz with h3 | h4
                  · rw [of_decide_eq_true h3]; simp [ha2]
                  · rw [of_decide_eq_true h4]; simp [hb2]
            have hsm := S.rk_submod L1 L2
            have hp_rk : 1 ≤ S.rk (inter L1 L2) := by
              rw [← (not_isLoop_iff_rk_one S p).mp ((mem_nonloops_iff S p).mp (hL1p.1 p hp1))]
              exact S.rk_mono (sing p) (inter L1 L2) (fun z hz => by rw [of_decide_eq_true hz]; unfold inter; simp [hp1, hp2])
            have hleU := S.rk_mono Q (union L1 L2) hsubU
            omega
          have hQdep : S.isIndep Q = false := by
            cases hi : S.isIndep Q; rfl; exfalso; have := (isIndep_iff S Q).mp hi; omega
          obtain ⟨C, hCQ, hCcirc⟩ := exists_circuit_of_dep S Q hQdep
          have hCnl_Q : sub C (nonloops S) := fun w hw => by
            have h1 := hCQ w hw; unfold Q ins sing at h1
            rcases (Bool.or_eq_true _ _).mp h1 with h1' | h1
            · rw [of_decide_eq_true h1']; exact hL1p.1 a1 ha1
            · rcases (Bool.or_eq_true _ _).mp h1 with h2' | h1
              · rw [of_decide_eq_true h2']; exact hL1p.1 b1 hb1
              · rcases (Bool.or_eq_true _ _).mp h1 with h3' | h4'
                · rw [of_decide_eq_true h3']; exact hL2p.1 a2 ha2
                · rw [of_decide_eq_true h4']; exact hL2p.1 b2 hb2
          have hCc3 := hall_tri C hCcirc hCnl_Q
          have htri_ind : ∀ (L : Subset n) (u v w : Fin n), L ∈ flatsOfRank S 2 →
              L u = true → L v = true → u ≠ v → nonloops S w = true → L w = false →
              S.rk (ins w (union (sing u) (sing v))) = 3 := by
            intro L u v w hLm huL hvL huv hwnl hwL
            have hLp := (mem_flatsOfRank S 2 L).mp hLm
            have huv2 := hpair_ind u v (hLp.1 u huL) (hLp.1 v hvL) huv
            have hLeq := flat_unique_of_sub_rk S hLm (fun z hz => by
              unfold union sing at hz; exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by rw [of_decide_eq_true h]; exact huL) (fun h => by rw [of_decide_eq_true h]; exact hvL)) huv2
            have hwncl : cl S (union (sing u) (sing v)) w = false := by
              cases hc : cl S (union (sing u) (sing v)) w; rfl; exfalso
              have : L w = true := by rw [hLeq]; unfold inter; simp [hc, hwnl]
              rw [hwL] at this; exact Bool.noConfusion this
            unfold cl at hwncl
            have hne2 : S.rk (ins w (union (sing u) (sing v))) ≠ 2 := by rw [← huv2]; exact of_decide_eq_false hwncl
            have hge2 := S.rk_mono (union (sing u) (sing v)) (ins w (union (sing u) (sing v))) (sub_ins w _)
            have hle3 := rk_ins_le S w (union (sing u) (sing v))
            omega
          obtain ⟨z, hzQ, hzC⟩ := exists_mem_sdiff_of_card_lt (A := C) (B := Q) (by omega)
          have hCeq : C = erase Q z := eq_of_sub_of_card_eq
            (fun w hw => by unfold erase; have hne' : w ≠ z := fun h => by subst h; rw [hzC] at hw; exact Bool.noConfusion hw
                            simp [hCQ w hw, hne'])
            (by have := card_erase_of_true hzQ; omega)
          have hCrk2 : S.rk C = 2 := by have := circuit_rk hCcirc; omega
          unfold Q ins sing at hzQ
          rcases (Bool.or_eq_true _ _).mp hzQ with hza1 | hzQ
          · have h1 : z = a1 := of_decide_eq_true hza1
            rw [h1] at hCeq
            have hC_eq' : C = ins b1 (union (sing a2) (sing b2)) := by
              rw [hCeq]; apply subset_ext; intro w; unfold erase Q ins union sing
              by_cases hw1 : w = a1
              · subst hw1; simp [hab1, hne_12.1, hne_12.2.1]
              · simp [hw1]
            have h3 := htri_ind L2 a2 b2 b1 hL2 ha2 hb2 hab2 (hL1p.1 b1 hb1) hb1n2
            rw [hC_eq', h3] at hCrk2; omega
          · rcases (Bool.or_eq_true _ _).mp hzQ with hzb1 | hzQ
            · have h2 : z = b1 := of_decide_eq_true hzb1
              rw [h2] at hCeq
              have hC_eq' : C = ins a1 (union (sing a2) (sing b2)) := by
                rw [hCeq]; apply subset_ext; intro w; unfold erase Q ins union sing
                by_cases hw1 : w = b1
                · subst hw1; simp [hab1.symm, hne_12.2.2.1, hne_12.2.2.2]
                · simp [hw1]
              have h3 := htri_ind L2 a2 b2 a1 hL2 ha2 hb2 hab2 (hL1p.1 a1 ha1) ha1n2
              rw [hC_eq', h3] at hCrk2; omega
            · rcases (Bool.or_eq_true _ _).mp hzQ with hza2 | hzb2
              · have h3 : z = a2 := of_decide_eq_true hza2
                rw [h3] at hCeq
                have hb2n1 : L1 b2 = false := by
                  cases h : L1 b2; rfl; exfalso; have := hdisj_ex b2 h hb2p; rw [hb2] at this; exact Bool.noConfusion this
                have hC_eq' : C = ins b2 (union (sing a1) (sing b1)) := by
                  rw [hCeq]; apply subset_ext; intro w; unfold erase Q ins union sing
                  by_cases hw1 : w = a2
                  · subst hw1; simp [hne_12.1.symm, hne_12.2.2.1.symm, hab2]
                  · cases decide (w = a1) <;> cases decide (w = b1) <;> cases decide (w = b2) <;> simp [hw1]
                have h3' := htri_ind L1 a1 b1 b2 hL1 ha1 hb1 hab1 (hL2p.1 b2 hb2) hb2n1
                rw [hC_eq', h3'] at hCrk2; omega
              · have h4' : z = b2 := of_decide_eq_true hzb2
                rw [h4'] at hCeq
                have ha2n1 : L1 a2 = false := by
                  cases h : L1 a2; rfl; exfalso; have := hdisj_ex a2 h ha2p; rw [ha2] at this; exact Bool.noConfusion this
                have hC_eq' : C = ins a2 (union (sing a1) (sing b1)) := by
                  rw [hCeq]; apply subset_ext; intro w; unfold erase Q ins union sing
                  by_cases hw1 : w = b2
                  · subst hw1; simp [hne_12.2.1.symm, hne_12.2.2.2.symm, hab2.symm]
                  · cases decide (w = a1) <;> cases decide (w = b1) <;> cases decide (w = a2) <;> simp [hw1]
                have h3' := htri_ind L1 a1 b1 a2 hL1 ha1 hb1 hab1 (hL2p.1 a2 ha2) ha2n1
                rw [hC_eq', h3'] at hCrk2; omega
      have hex_line : ∀ x : Fin n, nonloops S x = true → ∃ L ∈ flatsOfRank S 2, 3 ≤ card L ∧ L x = true := by
        intro x hx
        have hnc : ¬ IsColoop S x := hcol x
        unfold IsColoop at hnc
        have hr_er : S.rk (erase fullSet x) = 4 := by have := rk_le_rank S (erase fullSet x); omega
        obtain ⟨B, _, hBsub, hBind, hBcard⟩ := exists_basis_of_subset S (erase fullSet x) (sub_empty _) (indep_empty S)
        rw [hr_er] at hBcard
        have hxB : B x = false := by cases h : B x; rfl; exfalso; have := hBsub x h; unfold erase at this; simp at this
        have hdep : S.isIndep (ins x B) = false := by
          cases hi : S.isIndep (ins x B); rfl; exfalso
          have h1 := (isIndep_iff S _).mp hi; have h2 := card_ins_of_false hxB; have h3 := rk_le_rank S (ins x B); omega
        obtain ⟨C, hCsub, hCcirc⟩ := exists_circuit_of_dep S (ins x B) hdep
        have hxC : C x = true := by
          cases h : C x
          · exfalso
            have hCB : sub C B := fun z hz => by
              have h1 := hCsub z hz; unfold ins at h1
              rcases (Bool.or_eq_true _ _).mp h1 with hzx | hzB
              · rw [of_decide_eq_true hzx] at hz; rw [h] at hz; exact Bool.noConfusion hz
              · exact hzB
            have hind := indep_subset S hBind hCB; rw [hCcirc.1] at hind; exact Bool.noConfusion hind
          · rfl
        have hCnl' : sub C (nonloops S) := fun z hz => by
          have h1 := hCsub z hz; unfold ins at h1
          exact ((Bool.or_eq_true _ _).mp h1).elim (fun h => by rw [of_decide_eq_true h]; exact hx) (fun h => sub_nonloops_of_isIndep S hBind z h)
        have hCc3 := hall_tri C hCcirc hCnl'
        have hCrk2 : S.rk C = 2 := by have := circuit_rk hCcirc; omega
        let L := inter (cl S C) (nonloops S)
        have hLm : L ∈ flatsOfRank S 2 := by rw [← hCrk2]; exact inter_cl_nonloops_mem_flatsOfRank S
        have hCL : sub C L := fun z hz => by unfold L inter; simp [sub_cl S C z hz, hCnl' z hz]
        exact ⟨L, hLm, by have := card_mono hCL; omega, hCL x hxC⟩
      obtain ⟨x1, hx1, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := nonloops S) (by rw [card_empty, card_nonloops]; omega)
      obtain ⟨L1, hL1m, hL1c, hx1L1⟩ := hex_line x1 hx1
      have hL1p := (mem_flatsOfRank S 2 L1).mp hL1m
      have hex_out : ∃ x2 : Fin n, nonloops S x2 = true ∧ L1 x2 = false := by
        by_cases hsub : sub (nonloops S) L1
        · exfalso
          have h4 := rk_eq_rk_inter_nonloops S fullSet
          have hi : inter fullSet (nonloops S) = nonloops S := by apply subset_ext; intro z; simp [inter, fullSet]
          rw [hi] at h4
          have hle := S.rk_mono (nonloops S) L1 hsub
          change S.rank = 4 at hr; unfold FinMatroid.rank at hr; omega
        · cases hex : (List.finRange n).any (fun z => nonloops S z && !L1 z)
          · exfalso; apply hsub; intro z hz
            cases hLz : L1 z
            · exfalso
              have ht : (List.finRange n).any (fun z => nonloops S z && !L1 z) = true := by
                rw [List.any_eq_true]; exact ⟨z, List.mem_finRange z, by simp [hz, hLz]⟩
              rw [hex] at ht; exact Bool.noConfusion ht
            · rfl
          · rw [List.any_eq_true] at hex; obtain ⟨x2, _, hc⟩ := hex
            have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hc
            exact ⟨x2, h1, eq_false_of_not_eq_true h2⟩
      obtain ⟨x2, hx2, hx2n1⟩ := hex_out
      obtain ⟨L2, hL2m, hL2c, hx2L2⟩ := hex_line x2 hx2
      have hL2p := (mem_flatsOfRank S 2 L2).mp hL2m
      have hL12 : L1 ≠ L2 := fun h => by rw [← h, hx2n1] at hx2L2; exact Bool.noConfusion hx2L2
      have hU_rk4 : S.rk (union L1 L2) = 4 := by
        have hle4 := rk_le_rank S (union L1 L2)
        by_cases hlt : S.rk (union L1 L2) < 4
        · exfalso
          obtain ⟨a1, ha1, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := L1) (by rw [card_empty]; omega)
          have hc1 := card_erase_of_true ha1
          obtain ⟨b1, hb1, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase L1 a1) (by rw [card_empty]; omega)
          have hb1' := erase_sub L1 a1 b1 hb1
          have hab1 : a1 ≠ b1 := by unfold erase at hb1; intro h; subst h; simp at hb1
          obtain ⟨a2, ha2, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := L2) (by rw [card_empty]; omega)
          have hc2 := card_erase_of_true ha2
          obtain ⟨b2, hb2, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase L2 a2) (by rw [card_empty]; omega)
          have hb2' := erase_sub L2 a2 b2 hb2
          have hab2 : a2 ≠ b2 := by unfold erase at hb2; intro h; subst h; simp at hb2
          have hd12 : ∀ z, L1 z = true → L2 z = false := hlines_disj L1 L2 hL1m hL2m hL1c hL2c hL12
          have hne_12 : a1 ≠ a2 ∧ a1 ≠ b2 ∧ b1 ≠ a2 ∧ b1 ≠ b2 :=
            ⟨fun h => by subst h; have := hd12 a1 ha1; rw [ha2] at this; exact Bool.noConfusion this,
             fun h => by subst h; have := hd12 a1 ha1; rw [hb2'] at this; exact Bool.noConfusion this,
             fun h => by subst h; have := hd12 b1 hb1'; rw [ha2] at this; exact Bool.noConfusion this,
             fun h => by subst h; have := hd12 b1 hb1'; rw [hb2'] at this; exact Bool.noConfusion this⟩
          let Q := ins a1 (ins b1 (ins a2 (sing b2)))
          have hQc : card Q = 4 := by
            rw [card_ins_of_false (by unfold ins sing; simp [hab1, hne_12.1, hne_12.2.1]),
                card_ins_of_false (by unfold ins sing; simp [hne_12.2.2.1, hne_12.2.2.2]),
                card_ins_of_false (by unfold sing; simp [hab2]), card_sing]
          have hQsub : sub Q (union L1 L2) := fun z hz => by
            unfold Q ins sing at hz; unfold union
            rcases (Bool.or_eq_true _ _).mp hz with h1 | hz
            · rw [of_decide_eq_true h1]; simp [ha1]
            · rcases (Bool.or_eq_true _ _).mp hz with h2 | hz
              · rw [of_decide_eq_true h2]; simp [hb1']
              · rcases (Bool.or_eq_true _ _).mp hz with h3 | h4
                · rw [of_decide_eq_true h3]; simp [ha2]
                · rw [of_decide_eq_true h4]; simp [hb2']
          have hQdep : S.isIndep Q = false := by
            cases hi : S.isIndep Q; rfl; exfalso
            have := (isIndep_iff S Q).mp hi; have := S.rk_mono Q (union L1 L2) hQsub; omega
          obtain ⟨C, hCQ, hCcirc⟩ := exists_circuit_of_dep S Q hQdep
          have hCnl' : sub C (nonloops S) := fun z hz => by
            have h1 := hQsub z (hCQ z hz); unfold union at h1
            exact ((Bool.or_eq_true _ _).mp h1).elim (fun h => hL1p.1 z h) (fun h => hL2p.1 z h)
          have hCc3 := hall_tri C hCcirc hCnl'
          have hCrk2 : S.rk C = 2 := by have := circuit_rk hCcirc; omega
          let LC := inter (cl S C) (nonloops S)
          have hLCm : LC ∈ flatsOfRank S 2 := by rw [← hCrk2]; exact inter_cl_nonloops_mem_flatsOfRank S
          have hCL : sub C LC := fun z hz => by unfold LC inter; simp [sub_cl S C z hz, hCnl' z hz]
          have hLCc : 3 ≤ card LC := by have := card_mono hCL; omega
          have hmeet1 : ∃ u, C u = true ∧ L1 u = true := by
            by_cases ha1C : C a1 = true
            · exact ⟨a1, ha1C, ha1⟩
            · by_cases hb1C : C b1 = true
              · exact ⟨b1, hb1C, hb1'⟩
              · exfalso
                have hsub2 : sub C (union (sing a2) (sing b2)) := fun z hz => by
                  have hzQ := hCQ z hz; unfold Q ins sing at hzQ; unfold union sing
                  rcases (Bool.or_eq_true _ _).mp hzQ with h1 | hzQ
                  · rw [of_decide_eq_true h1] at hz; exact absurd hz ha1C
                  · rcases (Bool.or_eq_true _ _).mp hzQ with h2 | h34
                    · rw [of_decide_eq_true h2] at hz; exact absurd hz hb1C
                    · exact h34
                have hle := card_mono hsub2
                have hc2' : card (union (sing a2) (sing b2)) = 2 := by
                  have hu : union (sing a2) (sing b2) = ins a2 (sing b2) := by apply subset_ext; intro z; simp [union, ins, sing]
                  rw [hu, card_ins_of_false (by unfold sing; simp [hab2]), card_sing]
                omega
          have hmeet2 : ∃ v, C v = true ∧ L2 v = true := by
            by_cases ha2C : C a2 = true
            · exact ⟨a2, ha2C, ha2⟩
            · by_cases hb2C : C b2 = true
              · exact ⟨b2, hb2C, hb2'⟩
              · exfalso
                have hsub2 : sub C (union (sing a1) (sing b1)) := fun z hz => by
                  have hzQ := hCQ z hz; unfold Q ins sing at hzQ; unfold union sing
                  rcases (Bool.or_eq_true _ _).mp hzQ with h1 | hzQ
                  · simp [h1]
                  · rcases (Bool.or_eq_true _ _).mp hzQ with h2 | hzQ
                    · simp [h2]
                    · rcases (Bool.or_eq_true _ _).mp hzQ with h3 | h4
                      · rw [of_decide_eq_true h3] at hz; exact absurd hz ha2C
                      · rw [of_decide_eq_true h4] at hz; exact absurd hz hb2C
                have hle := card_mono hsub2
                have hc2' : card (union (sing a1) (sing b1)) = 2 := by
                  have hu : union (sing a1) (sing b1) = ins a1 (sing b1) := by apply subset_ext; intro z; simp [union, ins, sing]
                  rw [hu, card_ins_of_false (by unfold sing; simp [hab1]), card_sing]
                omega
          obtain ⟨u, huC, hu1⟩ := hmeet1
          obtain ⟨v, hvC, hv2⟩ := hmeet2
          have hLC_eq1 : LC = L1 := by
            by_cases he : LC = L1; exact he
            exfalso; have := hlines_disj LC L1 hLCm hL1m hLCc hL1c he u (hCL u huC); rw [hu1] at this; exact Bool.noConfusion this
          have hLC_eq2 : LC = L2 := by
            by_cases he : LC = L2; exact he
            exfalso; have := hlines_disj LC L2 hLCm hL2m hLCc hL2c he v (hCL v hvC); rw [hv2] at this; exact Bool.noConfusion this
          exact hL12 (Eq.trans hLC_eq1.symm hLC_eq2)
        · omega
      have hnl_eq_U : nonloops S = union L1 L2 := by
        apply subset_ext; intro z
        cases hU : union L1 L2 z
        · cases hnz : nonloops S z
          · rfl
          · exfalso
            obtain ⟨B, _, hBU, hBind, hBcard⟩ := exists_basis_of_subset S (union L1 L2) (sub_empty _) (indep_empty S)
            rw [hU_rk4] at hBcard
            have hzB : B z = false := by cases h : B z; rfl; exfalso; have := hBU z h; rw [hU] at this; exact Bool.noConfusion this
            have hdep : S.isIndep (ins z B) = false := by
              cases hi : S.isIndep (ins z B); rfl; exfalso
              have h1 := (isIndep_iff S _).mp hi; have h2 := card_ins_of_false hzB; have h3 := rk_le_rank S (ins z B); omega
            obtain ⟨C, hCsub, hCcirc⟩ := exists_circuit_of_dep S (ins z B) hdep
            have hCnl' : sub C (nonloops S) := fun w hw => by
              have h1 := hCsub w hw; unfold ins at h1
              exact ((Bool.or_eq_true _ _).mp h1).elim (fun h => by rw [of_decide_eq_true h]; exact hnz) (fun h => sub_nonloops_of_isIndep S hBind w h)
            have hCc3 := hall_tri C hCcirc hCnl'
            have hCrk2 : S.rk C = 2 := by have := circuit_rk hCcirc; omega
            have hzC : C z = true := by
              cases h : C z
              · exfalso
                have hCB : sub C B := fun w hw => by
                  have h1 := hCsub w hw; unfold ins at h1
                  rcases (Bool.or_eq_true _ _).mp h1 with hwz | hwB
                  · rw [of_decide_eq_true hwz] at hw; rw [h] at hw; exact Bool.noConfusion hw
                  · exact hwB
                have hind := indep_subset S hBind hCB; rw [hCcirc.1] at hind; exact Bool.noConfusion hind
              · rfl
            let LC := inter (cl S C) (nonloops S)
            have hLCm : LC ∈ flatsOfRank S 2 := by rw [← hCrk2]; exact inter_cl_nonloops_mem_flatsOfRank S
            have hCL : sub C LC := fun w hw => by unfold LC inter; simp [sub_cl S C w hw, hCnl' w hw]
            have hLCc : 3 ≤ card LC := by have := card_mono hCL; omega
            have hcer := card_erase_of_true hzC
            obtain ⟨w, hw, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase C z) (by rw [card_empty]; omega)
            have hwC := erase_sub C z w hw
            have hwz : w ≠ z := by unfold erase at hw; intro h; subst h; simp at hw
            have hwB : B w = true := by
              have h1 := hCsub w hwC; unfold ins at h1
              exact ((Bool.or_eq_true _ _).mp h1).elim (fun h => absurd (of_decide_eq_true h) hwz) id
            have hwU := hBU w hwB
            unfold union at hU hwU
            have hz1 : L1 z = false := by cases h1 : L1 z <;> simp [h1] at hU ⊢
            have hz2 : L2 z = false := by cases h2 : L2 z <;> simp [h2] at hU ⊢
            have hLC_ne1 : LC ≠ L1 := fun h => by have := hCL z hzC; rw [h, hz1] at this; exact Bool.noConfusion this
            have hLC_ne2 : LC ≠ L2 := fun h => by have := hCL z hzC; rw [h, hz2] at this; exact Bool.noConfusion this
            rcases (Bool.or_eq_true _ _).mp hwU with hw1 | hw2
            · have := hlines_disj LC L1 hLCm hL1m hLCc hL1c hLC_ne1 w (hCL w hwC); rw [hw1] at this; exact Bool.noConfusion this
            · have := hlines_disj LC L2 hLCm hL2m hLCc hL2c hLC_ne2 w (hCL w hwC); rw [hw2] at this; exact Bool.noConfusion this
        · unfold union at hU
          rcases (Bool.or_eq_true _ _).mp hU with h1 | h2
          · exact hL1p.1 z h1
          · exact hL2p.1 z h2
      have hL12_disj : inter L1 L2 = emptySet := by
        apply subset_ext; intro z; unfold inter emptySet
        cases h1 : L1 z
        · simp
        · simp [hlines_disj L1 L2 hL1m hL2m hL1c hL2c hL12 z h1]
      have hm_eq : nonloopCount S = card L1 + card L2 := by
        rw [← card_nonloops, hnl_eq_U]
        have := card_union_add_card_inter L1 L2; rw [hL12_disj, card_empty] at this; omega
      have hdep_iff : ∀ A : Subset n, sub A (nonloops S) →
          (S.isIndep A = false ↔ 3 ≤ card (inter A L1) ∨ 3 ≤ card (inter A L2)) := by
        intro A hAnl
        constructor
        · intro hdep
          obtain ⟨C, hCA, hCcirc⟩ := exists_circuit_of_dep S A hdep
          have hCnl' : sub C (nonloops S) := sub_trans hCA hAnl
          have hCc3 := hall_tri C hCcirc hCnl'
          have hCrk2 : S.rk C = 2 := by have := circuit_rk hCcirc; omega
          let LC := inter (cl S C) (nonloops S)
          have hLCm : LC ∈ flatsOfRank S 2 := by rw [← hCrk2]; exact inter_cl_nonloops_mem_flatsOfRank S
          have hCL : sub C LC := fun w hw => by unfold LC inter; simp [sub_cl S C w hw, hCnl' w hw]
          have hLCc : 3 ≤ card LC := by have := card_mono hCL; omega
          obtain ⟨u, huC, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := C) (by rw [card_empty]; omega)
          have huU : union L1 L2 u = true := by rw [← hnl_eq_U]; exact hAnl u (hCA u huC)
          unfold union at huU
          rcases (Bool.or_eq_true _ _).mp huU with hu1 | hu2
          · have hLC1 : LC = L1 := by
              by_cases he : LC = L1; exact he
              exfalso; have := hlines_disj LC L1 hLCm hL1m hLCc hL1c he u (hCL u huC); rw [hu1] at this; exact Bool.noConfusion this
            left; rw [hLC1] at hCL
            have hsub : sub C (inter A L1) := fun w hw => by unfold inter; simp [hCA w hw, hCL w hw]
            have := card_mono hsub; omega
          · have hLC2 : LC = L2 := by
              by_cases he : LC = L2; exact he
              exfalso; have := hlines_disj LC L2 hLCm hL2m hLCc hL2c he u (hCL u huC); rw [hu2] at this; exact Bool.noConfusion this
            right; rw [hLC2] at hCL
            have hsub : sub C (inter A L2) := fun w hw => by unfold inter; simp [hCA w hw, hCL w hw]
            have := card_mono hsub; omega
        · intro hor
          cases hi : S.isIndep A
          · rfl
          · exfalso
            rcases hor with h1 | h2
            · have hi_ind := (isIndep_iff S (inter A L1)).mp (indep_subset S hi (inter_sub_left A L1))
              have hi_rk := S.rk_mono (inter A L1) L1 (inter_sub_right A L1)
              omega
            · have hi_ind := (isIndep_iff S (inter A L2)).mp (indep_subset S hi (inter_sub_left A L2))
              have hi_rk := S.rk_mono (inter A L2) L2 (inter_sub_right A L2)
              omega
      have hd3_eq : depCount S 3 = binom (card L1) 3 + binom (card L2) 3 := by
        rw [← count_subsets_of_card L1 3, ← count_subsets_of_card L2 3]
        unfold depCount
        have aux : ∀ l : List (Subset n),
            l.countP (fun A => decide (sub A (nonloops S)) && !S.isIndep A && decide (card A = 3)) =
            l.countP (fun A => decide (sub A L1) && decide (card A = 3)) +
            l.countP (fun A => decide (sub A L2) && decide (card A = 3)) := by
          intro l; induction l with
          | nil => rfl
          | cons A r ih =>
            rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
            by_cases hAc : card A = 3
            · by_cases hAL1 : sub A L1
              · have hAnl : sub A (nonloops S) := sub_trans hAL1 hL1p.1
                have hAL2 : ¬ sub A L2 := by
                  intro h2; obtain ⟨u, hu, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
                  have := hlines_disj L1 L2 hL1m hL2m hL1c hL2c hL12 u (hAL1 u hu); rw [h2 u hu] at this; exact Bool.noConfusion this
                have hi1 : inter A L1 = A := by apply subset_ext; intro w; unfold inter; cases hAw : A w; rfl; simp [hAL1 w hAw]
                have hdep : S.isIndep A = false := (hdep_iff A hAnl).mpr (Or.inl (by rw [hi1]; omega))
                simp [hAnl, hdep, hAc, hAL1, hAL2]; omega
              · by_cases hAL2 : sub A L2
                · have hAnl : sub A (nonloops S) := sub_trans hAL2 hL2p.1
                  have hi2 : inter A L2 = A := by apply subset_ext; intro w; unfold inter; cases hAw : A w; rfl; simp [hAL2 w hAw]
                  have hdep : S.isIndep A = false := (hdep_iff A hAnl).mpr (Or.inr (by rw [hi2]; omega))
                  simp [hAnl, hdep, hAc, hAL1, hAL2]; omega
                · have hnot : (decide (sub A (nonloops S)) && !S.isIndep A && decide (card A = 3)) = false := by
                    by_cases hAnl : sub A (nonloops S)
                    · simp only [decide_eq_true hAnl, decide_eq_true hAc, Bool.true_and, Bool.and_true]
                      cases hd : S.isIndep A
                      · exfalso
                        rcases (hdep_iff A hAnl).mp hd with h1 | h2
                        · have heq : inter A L1 = A := eq_of_sub_of_card_eq (fun w hw => ((Bool.and_eq_true _ _).mp hw).1)
                            (by have := card_mono (A := inter A L1) (B := A) (fun w hw => ((Bool.and_eq_true _ _).mp hw).1); omega)
                          exact hAL1 (fun w hw => by rw [← heq] at hw; exact ((Bool.and_eq_true _ _).mp hw).2)
                        · have heq : inter A L2 = A := eq_of_sub_of_card_eq (fun w hw => ((Bool.and_eq_true _ _).mp hw).1)
                            (by have := card_mono (A := inter A L2) (B := A) (fun w hw => ((Bool.and_eq_true _ _).mp hw).1); omega)
                          exact hAL2 (fun w hw => by rw [← heq] at hw; exact ((Bool.and_eq_true _ _).mp hw).2)
                      · rfl
                    · simp [hAnl]
                  rw [hnot]; simp [hAL1, hAL2]
            · simp [hAc]
        exact aux (allSubsets n)
      have hd4_eq : depCount S 4 =
          (card L2 * binom (card L1) 3 + binom (card L1) 4) +
          (card L1 * binom (card L2) 3 + binom (card L2) 4) := by
        have hc1 := count_q_succ_meeting_flat S hL1p.1 3
        have hc2 := count_q_succ_meeting_flat S hL2p.1 3
        have hsub1 : nonloopCount S - card L1 = card L2 := by omega
        have hsub2 : nonloopCount S - card L2 = card L1 := by omega
        rw [hsub1] at hc1; rw [hsub2] at hc2
        rw [← hc1, ← hc2]
        unfold depCount
        have aux : ∀ l : List (Subset n),
            l.countP (fun A => decide (sub A (nonloops S)) && !S.isIndep A && decide (card A = 4)) =
            l.countP (fun A => decide (sub A (nonloops S)) && decide (card A = 4) && decide (3 ≤ card (inter A L1))) +
            l.countP (fun A => decide (sub A (nonloops S)) && decide (card A = 4) && decide (3 ≤ card (inter A L2))) := by
          intro l; induction l with
          | nil => rfl
          | cons A r ih =>
            rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
            by_cases hA : sub A (nonloops S) ∧ card A = 4
            · have hsum_le : card (inter A L1) + card (inter A L2) ≤ 4 := by
                have hi : inter (inter A L1) (inter A L2) = emptySet := by
                  apply subset_ext; intro w; unfold inter emptySet
                  cases h1 : L1 w
                  · simp
                  · simp [hlines_disj L1 L2 hL1m hL2m hL1c hL2c hL12 w h1]
                have hsu : sub (union (inter A L1) (inter A L2)) A := fun w hw => by
                  unfold union inter at hw
                  exact ((Bool.or_eq_true _ _).mp hw).elim (fun h => ((Bool.and_eq_true _ _).mp h).1)
                                                          (fun h => ((Bool.and_eq_true _ _).mp h).1)
                have hci := card_union_add_card_inter (inter A L1) (inter A L2)
                have hle := card_mono hsu; rw [hi, card_empty] at hci; omega
              by_cases h1 : 3 ≤ card (inter A L1)
              · have h2 : ¬ (3 ≤ card (inter A L2)) := by omega
                have hdep : S.isIndep A = false := (hdep_iff A hA.1).mpr (Or.inl h1)
                simp [hA.1, hA.2, hdep, h1, h2]; omega
              · by_cases h2 : 3 ≤ card (inter A L2)
                · have hdep : S.isIndep A = false := (hdep_iff A hA.1).mpr (Or.inr h2)
                  simp [hA.1, hA.2, hdep, h1, h2]; omega
                · have hind : S.isIndep A = true := by
                    cases hi : S.isIndep A
                    · exfalso; rcases (hdep_iff A hA.1).mp hi with c1 | c2; exact h1 c1; exact h2 c2
                    · rfl
                  simp [hA.1, hA.2, hind, h1, h2]
            · cases hs : decide (sub A (nonloops S))
              · simp
              · cases hc : decide (card A = 4)
                · simp
                · exact absurd ⟨of_decide_eq_true hs, of_decide_eq_true hc⟩ hA
        exact aux (allSubsets n)
      let A := card L1 - 2
      let B := card L2 - 2
      have hA : 1 ≤ A := by omega
      have hB : 1 ≤ B := by omega
      have hg3_f := gCoeff_three_eq S (by omega) hm
      have hg4_f := gCoeff_four_eq_of_d2_zero S (by omega) hm hpf
      dsimp only at hg3_f hg4_f
      rw [hr, hpf, hd3_eq, hm_eq] at hg3_f
      rw [hr, hd3_eq, hd4_eq, hm_eq] at hg4_f
      have hL1e : (card L1 : Int) = (A : Int) + 2 := by omega
      have hL2e : (card L2 : Int) = (B : Int) + 2 := by omega
      have hveq : ((card L1 + card L2 - (4 + 1) : Nat) : Int) = (A : Int) + B - 1 := by omega
      have hb3v := binom_three_mul_int (card L1 + card L2 - (4 + 1) + 2)
      have hb31 := binom_three_mul_int (card L1)
      have hb32 := binom_three_mul_int (card L2)
      have hb4v := binom_four_mul_int (card L1 + card L2 - (4 + 1) + 3)
      have hb41 := binom_four_mul_int (card L1)
      have hb42 := binom_four_mul_int (card L2)
      have hg3_exact : 2 * S.gCoeff 3 =
          (A : Int) * ((A : Int) * ((B : Int) - 1) - 1) + (B : Int) * ((B : Int) * ((A : Int) - 1) - 1) := by
        simp only [Int.natCast_add] at hb3v hb31 hb32 hg3_f ⊢
        rw [hveq] at hb3v; rw [hL1e] at hb31; rw [hL2e] at hb32
        have h6 : 6 * S.gCoeff 3 =
            (6 * (binom (card L1 + card L2 - (4 + 1) + 2) 3 : Int)) -
            (6 * (binom (card L1) 3 : Int)) - (6 * (binom (card L2) 3 : Int)) := by
          rw [hg3_f]; grind
        rw [hb3v, hb31, hb32] at h6
        have h3 : 6 * S.gCoeff 3 = 3 * ((A : Int) * ((A : Int) * ((B : Int) - 1) - 1) + (B : Int) * ((B : Int) * ((A : Int) - 1) - 1)) := by
          rw [h6]; exact poly_g3_lines (A : Int) (B : Int)
        have hdiv : 3 * (2 * S.gCoeff 3 - ((A : Int) * ((A : Int) * ((B : Int) - 1) - 1) + (B : Int) * ((B : Int) * ((A : Int) - 1) - 1))) = 0 := by
          rw [Int.mul_sub]; omega
        omega
      by_cases hAB2 : 2 ≤ A ∧ 2 ≤ B
      · left
        have h1 : (0 : Int) ≤ (A : Int) * ((B : Int) - 1) - 1 := by
          have ha : (1 : Int) ≤ (A : Int) := by omega
          have hb : (1 : Int) ≤ (B : Int) - 1 := by omega
          have hm := Int.mul_le_mul ha hb (by omega) (by omega)
          omega
        have h2 : (0 : Int) ≤ (B : Int) * ((A : Int) - 1) - 1 := by
          have hb : (1 : Int) ≤ (B : Int) := by omega
          have ha : (1 : Int) ≤ (A : Int) - 1 := by omega
          have hm := Int.mul_le_mul hb ha (by omega) (by omega)
          omega
        have ht1 : (0 : Int) ≤ (A : Int) * ((A : Int) * ((B : Int) - 1) - 1) :=
          Int.mul_nonneg (Int.natCast_nonneg A) h1
        have ht2 : (0 : Int) ≤ (B : Int) * ((B : Int) * ((A : Int) - 1) - 1) :=
          Int.mul_nonneg (Int.natCast_nonneg B) h2
        omega
      · right
        have h1_or : A = 1 ∨ B = 1 := by omega
        rcases h1_or with hA1 | hB1
        · have hg3_m1 : S.gCoeff 3 = -1 := by rw [hA1] at hg3_exact; grind
          have hg4_neg : S.gCoeff 4 = -(B : Int) := by
            simp only [Int.natCast_add, Int.natCast_mul] at hb4v hb41 hb42 hb31 hb32 hg4_f
            rw [hveq] at hb4v; rw [hL1e, hA1] at hb41 hb31; rw [hL2e] at hb42 hb32
            rw [hL1e, hA1, hL2e] at hg4_f
            have h24 : 24 * S.gCoeff 4 =
                (24 * (binom (card L1 + card L2 - (4 + 1) + 3) 4 : Int)) -
                (24 * (binom (card L1) 4 : Int)) - 4 * ((B : Int) + 2) * (6 * (binom (card L1) 3 : Int)) -
                (24 * (binom (card L2) 4 : Int)) - 4 * ((1 : Int) + 2) * (6 * (binom (card L2) 3 : Int)) +
                8 * (6 * (binom (card L1) 3 : Int)) + 8 * (6 * (binom (card L2) 3 : Int)) := by
              rw [hg4_f]; grind
            rw [hb4v, hb41, hb31, hb42, hb32] at h24
            have h24' : 24 * S.gCoeff 4 = 24 * (-(B : Int)) := by rw [h24, hA1]; grind
            omega
          exact ⟨hg3_m1, by omega, L2, hL2m, by omega⟩
        · have hg3_m1 : S.gCoeff 3 = -1 := by rw [hB1] at hg3_exact; grind
          have hg4_neg : S.gCoeff 4 = -(A : Int) := by
            simp only [Int.natCast_add, Int.natCast_mul] at hb4v hb41 hb42 hb31 hb32 hg4_f
            rw [hveq] at hb4v; rw [hL1e] at hb41 hb31; rw [hL2e, hB1] at hb42 hb32
            rw [hL1e, hL2e, hB1] at hg4_f
            have h24 : 24 * S.gCoeff 4 =
                (24 * (binom (card L1 + card L2 - (4 + 1) + 3) 4 : Int)) -
                (24 * (binom (card L1) 4 : Int)) - 4 * ((1 : Int) + 2) * (6 * (binom (card L1) 3 : Int)) -
                (24 * (binom (card L2) 4 : Int)) - 4 * ((A : Int) + 2) * (6 * (binom (card L2) 3 : Int)) +
                8 * (6 * (binom (card L1) 3 : Int)) + 8 * (6 * (binom (card L2) 3 : Int)) := by
              rw [hg4_f]; grind
            rw [hb4v, hb41, hb31, hb42, hb32] at h24
            have h24' : 24 * S.gCoeff 4 = 24 * (-(A : Int)) := by rw [h24, hB1]; grind
            omega
          exact ⟨hg3_m1, by omega, L1, hL1m, by omega⟩

/-- Helper for Lemma 6.2 Case B: `A * c_3 ≤ mac 3 (c_3 + A * c_2)` when `c_3 ≤ mac 2 c_2`. -/
theorem mul_le_mac3_add_mul (c2 c3 : Nat) (h23 : c3 ≤ mac 2 c2) :
    ∀ A : Nat, A * c3 ≤ mac 3 (c3 + A * c2) := by
  intro A
  induction A with
  | zero => simp
  | succ A ih =>
    have hstep := mac_add_min (d := 3) (by omega) (c3 + A * c2) c2
    simp only [show 3 - 1 = 2 by rfl] at hstep
    have hmin : c3 ≤ min (c3 + A * c2) (mac 2 c2) := by omega
    have hsum : c3 + (A + 1) * c2 = c3 + A * c2 + c2 := by rw [Nat.succ_mul]; omega
    rw [hsum, Nat.succ_mul]; omega

/-- Helper for Lemma 6.2 Case C2: if `T` has rank 4, no class of `T` drops rank on deletion
    (i.e. `si(T)` is coloopless), and `g_3(T) < 0`, then `g_4(T) < 0`. -/
theorem rank4_g4_neg_of_g3_neg {n : Nat} :
    ∀ k (T : FinMatroid n), T.rank = 4 →
      (∀ F ∈ flatsOfRank T 1, T.rk (sdiff fullSet F) = 4) →
      nonloopCount T - classCount T ≤ k →
      T.gCoeff 3 < 0 → T.gCoeff 4 < 0 := by
  intro k
  induction k with
  | zero =>
    intro T hr hsi_col hk hg3
    have hall1 : ∀ F ∈ flatsOfRank T 1, card F = 1 := by
      have hsum : sumNat ((flatsOfRank T 1).map (fun F => card F - 1)) = 0 := by
        have hadd : sumNat ((flatsOfRank T 1).map (fun F => card F - 1)) + classCount T = nonloopCount T := by
          rw [← nonloops_partition_by_classes T]; unfold classCount
          have aux : ∀ fs : List (Subset n), (∀ F ∈ fs, 1 ≤ card F) →
              sumNat (fs.map (fun F => card F - 1)) + fs.length = sumNat (fs.map card) := by
            intro fs hge; induction fs with
            | nil => rfl
            | cons F r ih =>
              simp only [List.map_cons, sumNat_cons, List.length_cons]
              have h1 := hge F List.mem_cons_self
              have h2 := ih (fun G hG => hge G (List.mem_cons_of_mem F hG)); omega
          exact aux (flatsOfRank T 1) (fun F hF => class_card_ge_one T hF)
        omega
      intro F hF
      have hge1 := class_card_ge_one T hF
      have hmem_le : ∀ (l : List (Subset n)) (G : Subset n), G ∈ l →
          card G - 1 ≤ sumNat (l.map (fun X => card X - 1)) := by
        intro l G hmG; induction l with
        | nil => exact absurd hmG List.not_mem_nil
        | cons X r ih =>
          rw [List.map_cons, sumNat_cons]; rw [List.mem_cons] at hmG
          rcases hmG with rfl | hrG; omega; have := ih hrG; omega
      have := hmem_le (flatsOfRank T 1) F hF; omega
    have hpf : depCount T 2 = 0 := by
      have hgirth2 : ∀ A : Subset n, sub A (nonloops T) → card A ≤ 1 → T.isIndep A = true := by
        intro A hAnl hAc
        rcases Nat.eq_zero_or_pos (card A) with h0 | _
        · rw [card_eq_zero_iff.mp h0]; exact indep_empty T
        · obtain ⟨e, heA, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
          have hAsing : A = sing e := (eq_of_sub_of_card_eq (fun x hx => by rw [of_decide_eq_true hx]; exact heA) (by rw [card_sing]; omega)).symm
          rw [isIndep_iff, hAsing, card_sing]; exact (not_isLoop_iff_rk_one T e).mp ((mem_nonloops_iff T e).mp (hAnl e heA))
      rw [(flat_defect_sums T (q := 2) (by omega) hgirth2).1]
      have h0 : sumNat ((flatsOfRank T 1).map (fun F => binom (card F) 2)) =
          sumNat ((flatsOfRank T 1).map (fun _ => 0)) := by
        apply sumNat_map_congr; intro F hF; rw [hall1 F hF]; rfl
      rw [h0, sumNat_map_const, Nat.mul_zero]
    have hTcol : IsColoopless T := by
      intro x hxcol; unfold IsColoop at hxcol
      by_cases hl : IsLoop T x
      · have h1 := rk_erase_of_loop T hl fullSet; rw [h1] at hxcol; change T.rank < T.rank at hxcol; omega
      · have hr1 := (not_isLoop_iff_rk_one T x).mp hl
        let F := inter (cl T (sing x)) (nonloops T)
        have hFm : F ∈ flatsOfRank T 1 := by rw [← hr1]; exact inter_cl_nonloops_mem_flatsOfRank T
        have hxF : F x = true := by unfold F inter; simp [sub_cl T (sing x) x (by simp [sing]), (mem_nonloops_iff T x).mpr hl]
        have hFeq : F = sing x := (eq_of_sub_of_card_eq (fun y hy => by rw [of_decide_eq_true hy]; exact hxF) (by rw [card_sing, hall1 F hFm])).symm
        have hsd : sdiff fullSet F = erase fullSet x := by
          apply subset_ext; intro y; unfold sdiff erase fullSet; rw [hFeq]; simp [sing]
        have h4 := hsi_col F hFm; rw [hsd] at h4; omega
    rcases simple_rank4_sign T hr hTcol hpf with hnn | ⟨_, h4, _⟩
    · omega
    · exact h4
  | succ k ih =>
    intro T hr hsi_col hk hg3
    by_cases h0 : nonloopCount T - classCount T = 0
    · exact ih T hr hsi_col (by omega) hg3
    · have hexF : ∃ F ∈ flatsOfRank T 1, 2 ≤ card F := by
        cases h : (flatsOfRank T 1).any (fun F => decide (2 ≤ card F))
        · exfalso
          have hall1 : ∀ F ∈ flatsOfRank T 1, card F = 1 := by
            intro F hF; have := class_card_ge_one T hF
            by_cases h2 : 2 ≤ card F
            · exfalso; have ht : (flatsOfRank T 1).any (fun F => decide (2 ≤ card F)) = true := by
                rw [List.any_eq_true]; exact ⟨F, hF, decide_eq_true h2⟩
              rw [h] at ht; exact Bool.noConfusion ht
            · omega
          have heq : nonloopCount T = classCount T := by
            rw [← nonloops_partition_by_classes T]; unfold classCount
            have h1 : sumNat ((flatsOfRank T 1).map card) = sumNat ((flatsOfRank T 1).map (fun _ => 1)) :=
              sumNat_map_congr hall1
            rw [h1, sumNat_map_const, Nat.mul_one]
          omega
        · rw [List.any_eq_true] at h; obtain ⟨F, hF, hc⟩ := h; exact ⟨F, hF, of_decide_eq_true hc⟩
      obtain ⟨F, hFm, hFc2⟩ := hexF
      have hFp := (mem_flatsOfRank T 1 F).mp hFm
      obtain ⟨p, hpF, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := F) (by rw [card_empty]; omega)
      have hcer := card_erase_of_true hpF
      obtain ⟨q, hqF', _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase F p) (by rw [card_empty]; omega)
      have hqF := erase_sub F p q hqF'
      have hpq : p ≠ q := by unfold erase at hqF'; intro h; subst h; simp at hqF'
      have hqnl : ¬ IsLoop T q := (mem_nonloops_iff T q).mp (hFp.1 q hqF)
      have hpnl : ¬ IsLoop T p := (mem_nonloops_iff T p).mp (hFp.1 p hpF)
      have hTcol : IsColoopless T := by
        intro x hxcol; unfold IsColoop at hxcol
        by_cases hl : IsLoop T x
        · have := rk_erase_of_loop T hl fullSet; rw [this] at hxcol; change T.rank < T.rank at hxcol; omega
        · have hr1 := (not_isLoop_iff_rk_one T x).mp hl
          let Fx := inter (cl T (sing x)) (nonloops T)
          have hFxm : Fx ∈ flatsOfRank T 1 := by rw [← hr1]; exact inter_cl_nonloops_mem_flatsOfRank T
          have hsub : sub (sdiff fullSet Fx) (erase fullSet x) := fun y hy => by
            unfold sdiff fullSet at hy; unfold erase fullSet
            have hyFx : Fx y = false := eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp hy).2
            have hne : y ≠ x := fun h => by
              subst h; have h1 : Fx y = true := by unfold Fx inter; simp [sub_cl T (sing y) y (by simp [sing]), (mem_nonloops_iff T y).mpr hl]
              rw [h1] at hyFx; exact Bool.noConfusion hyFx
            simp [hne]
          have h4 := hsi_col Fx hFxm; have hle := T.rk_mono _ _ hsub; omega
      let T' := deleteElem T q
      have hT'_rk : T'.rank = 4 := by rw [deleteElem_rank_of_not_coloop T (hTcol q), hr]
      have hT'_nl : nonloops T' = erase (nonloops T) q := by
        apply subset_ext; intro x; unfold nonloops T' erase
        by_cases hxq : x = q
        · subst hxq; rw [deleteElem_rk]
          have her : erase (sing x) x = emptySet := by apply subset_ext; intro y; unfold erase sing emptySet; by_cases h : y = x <;> simp [h]
          rw [her, rk_empty]; simp
        · rw [deleteElem_rk]
          have her : erase (sing x) q = sing x := by
            apply subset_ext; intro y; unfold erase sing
            by_cases h : y = x
            · subst h; simp [hxq]
            · simp [h]
          rw [her]; simp [hxq]
      have hT'_nlc : nonloopCount T' + 1 = nonloopCount T := by
        rw [← card_nonloops T', ← card_nonloops T, hT'_nl]; exact card_erase_of_true (hFp.1 q hqF)
      have hT'_flats : ∀ G' : Subset n, G' ∈ flatsOfRank T' 1 ↔ ∃ G ∈ flatsOfRank T 1, G' = erase G q := by
        intro G'
        constructor
        · intro hG'
          have hG'p := (mem_flatsOfRank T' 1 G').mp hG'
          have hG'q : G' q = false := by
            cases h : G' q; rfl; exfalso; have := hG'p.1 q h; rw [hT'_nl] at this; unfold erase at this; simp at this
          have herG' : erase G' q = G' := by
            apply subset_ext; intro z; unfold erase
            by_cases h : z = q
            · subst h; simp [hG'q]
            · simp [h]
          have hTrkG' : T.rk G' = 1 := by have := hG'p.2.1; unfold T' at this; rw [deleteElem_rk, herG'] at this; exact this
          let G := inter (cl T G') (nonloops T)
          have hGm : G ∈ flatsOfRank T 1 := by rw [← hTrkG']; exact inter_cl_nonloops_mem_flatsOfRank T
          refine ⟨G, hGm, ?_⟩
          apply subset_ext; intro z
          cases hzq : decide (z = q)
          · have hne : z ≠ q := of_decide_eq_false hzq
            have hzT' : nonloops T' z = nonloops T z := by rw [hT'_nl]; unfold erase; simp [hne]
            rw [← hG'p.2.2]; unfold G erase inter cl T'
            rw [deleteElem_rk, deleteElem_rk, herG']
            have her_ins : erase (ins z G') q = ins z G' := by
              apply subset_ext; intro w; unfold erase ins
              by_cases hwq : w = q
              · subst hwq; simp [hne.symm, hG'q]
              · simp [hwq]
            rw [her_ins, hzT', hzq]; simp
          · have heq := of_decide_eq_true hzq; subst heq; unfold erase; simp [hG'q]
        · rintro ⟨G, hGm, rfl⟩
          have hGp := (mem_flatsOfRank T 1 G).mp hGm
          have hsub : sub (erase G q) (nonloops T') := fun z hz => by
            rw [hT'_nl]; unfold erase at hz ⊢; have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hz
            exact (Bool.and_eq_true _ _).mpr ⟨hGp.1 z h1, h2⟩
          have hrk1 : T.rk (erase G q) = 1 := by
            cases hGq : G q
            · have her : erase G q = G := by
                apply subset_ext; intro z; unfold erase
                by_cases h : z = q
                · subst h; simp [hGq]
                · simp [h]
              rw [her]; exact hGp.2.1
            · have hGF : G = F := by
                have hr1q := (not_isLoop_iff_rk_one T q).mp hqnl
                exact Eq.trans (flat_unique_of_sub_rk T hGm (fun z hz => by rw [of_decide_eq_true hz]; exact hGq) hr1q)
                               (flat_unique_of_sub_rk T hFm (fun z hz => by rw [of_decide_eq_true hz]; exact hqF) hr1q).symm
              rw [hGF]
              have hle := T.rk_mono (erase F q) F (erase_sub F q)
              have hge := T.rk_mono (sing p) (erase F q) (fun z hz => by rw [of_decide_eq_true hz]; unfold erase; simp [hpF, hpq])
              have hr1p := (not_isLoop_iff_rk_one T p).mp hpnl; omega
          have hrkT' : T'.rk (erase G q) = 1 := by
            unfold T'; rw [deleteElem_rk]
            have her2 : erase (erase G q) q = erase G q := by
              apply subset_ext; intro z; unfold erase; cases G z <;> cases decide (z = q) <;> rfl
            rw [her2]; exact hrk1
          rw [mem_flatsOfRank]; refine ⟨hsub, hrkT', ?_⟩
          apply subset_ext; intro z
          by_cases hzq : z = q
          · subst hzq; unfold inter erase; rw [hT'_nl]; simp [erase]
          · have hzT' : nonloops T' z = nonloops T z := by rw [hT'_nl]; unfold erase; simp [hzq]
            have hcl_eq : cl T (erase G q) = cl T G := by
              apply sub_antisymm (cl_mono T (erase_sub G q))
              intro w hw; unfold cl at hw ⊢
              have hle1 := T.rk_mono (erase G q) (ins w (erase G q)) (sub_ins w _)
              have hle2 := T.rk_mono (ins w (erase G q)) (ins w G) (fun u hu => by
                unfold ins at hu ⊢; exact ((Bool.or_eq_true _ _).mp hu).elim (fun h => by simp [h]) (fun h => by simp [erase_sub G q u h]))
              have h1 := of_decide_eq_true hw; exact decide_eq_true (by omega)
            have hclT' : cl T' (erase G q) z = cl T (erase G q) z := by
              unfold cl T'; rw [deleteElem_rk, deleteElem_rk]
              have her1 : erase (ins z (erase G q)) q = ins z (erase G q) := by
                apply subset_ext; intro w; unfold erase ins
                by_cases h : w = q
                · subst h; simp [Ne.symm hzq]
                · simp [h]
              have her2 : erase (erase G q) q = erase G q := by
                apply subset_ext; intro w; unfold erase; cases G w <;> cases decide (w = q) <;> rfl
              rw [her1, her2]
            change (cl T' (erase G q) z && nonloops T' z) = (G z && !decide (z = q))
            rw [hclT', hcl_eq, hzT']
            have := congrFun hGp.2.2 z; unfold inter at this; rw [this]; simp [hzq]
      have hcc_eq : classCount T' = classCount T := by
        unfold classCount
        apply length_eq_of_nodup_bij (flatsOfRank_nodup T' 1) (flatsOfRank_nodup T 1)
          (fun G' => inter (cl T G') (nonloops T)) (fun G => erase G q)
        · intro G' hG'
          obtain ⟨G, hGm, rfl⟩ := (hT'_flats G').mp hG'
          have hG'p := (mem_flatsOfRank T' 1 (erase G q)).mp hG'
          have hrk1 : T.rk (erase G q) = 1 := by
            have := hG'p.2.1; unfold T' at this; rw [deleteElem_rk] at this
            have her2 : erase (erase G q) q = erase G q := by apply subset_ext; intro z; unfold erase; cases G z <;> cases decide (z = q) <;> rfl
            rw [her2] at this; exact this
          rw [← flat_unique_of_sub_rk T hGm (erase_sub G q) hrk1]; exact hGm
        · intro G hGm; exact (hT'_flats (erase G q)).mpr ⟨G, hGm, rfl⟩
        · intro G' hG'
          obtain ⟨G, hGm, rfl⟩ := (hT'_flats G').mp hG'
          have hG'p := (mem_flatsOfRank T' 1 (erase G q)).mp hG'
          have hrk1 : T.rk (erase G q) = 1 := by
            have := hG'p.2.1; unfold T' at this; rw [deleteElem_rk] at this
            have her2 : erase (erase G q) q = erase G q := by apply subset_ext; intro z; unfold erase; cases G z <;> cases decide (z = q) <;> rfl
            rw [her2] at this; exact this
          rw [← flat_unique_of_sub_rk T hGm (erase_sub G q) hrk1]
        · intro G hGm
          have hG' := (hT'_flats (erase G q)).mpr ⟨G, hGm, rfl⟩
          have hG'p := (mem_flatsOfRank T' 1 (erase G q)).mp hG'
          have hrk1 : T.rk (erase G q) = 1 := by
            have := hG'p.2.1; unfold T' at this; rw [deleteElem_rk] at this
            have her2 : erase (erase G q) q = erase G q := by apply subset_ext; intro z; unfold erase; cases G z <;> cases decide (z = q) <;> rfl
            rw [her2] at this; exact this
          exact (flat_unique_of_sub_rk T hGm (erase_sub G q) hrk1).symm
      have hsi_col' : ∀ G' ∈ flatsOfRank T' 1, T'.rk (sdiff fullSet G') = 4 := by
        intro G' hG'
        obtain ⟨G, hGm, rfl⟩ := (hT'_flats G').mp hG'
        have h4 := hsi_col G hGm
        unfold T'; rw [deleteElem_rk]
        by_cases hGF : G = F
        · rw [hGF] at h4 ⊢
          have heq : erase (sdiff fullSet (erase F q)) q = sdiff fullSet F := by
            apply subset_ext; intro z; unfold erase sdiff fullSet
            by_cases hzq : z = q
            · subst hzq; simp [hqF]
            · simp [hzq]
          rw [heq]; exact h4
        · have hpG : G p = false := by
            cases h : G p; rfl; exfalso
            have hr1p := (not_isLoop_iff_rk_one T p).mp hpnl
            have h1 := flat_unique_of_sub_rk T hGm (fun z hz => by rw [of_decide_eq_true hz]; exact h) hr1p
            have h2 := flat_unique_of_sub_rk T hFm (fun z hz => by rw [of_decide_eq_true hz]; exact hpF) hr1p
            exact hGF (Eq.trans h1 h2.symm)
          have hsub_cl : sub (sdiff fullSet G) (cl T (erase (sdiff fullSet (erase G q)) q)) := by
            intro z hz
            by_cases hzq : z = q
            · subst hzq
              have hp_in : erase (sdiff fullSet (erase G z)) z p = true := by
                unfold erase sdiff fullSet; simp [hpG, hpq]
              have hq_clp : cl T (sing p) z = true := by
                unfold cl; apply decide_eq_true
                have hsubF : sub (ins z (sing p)) F := fun w hw => by
                  unfold ins sing at hw; exact ((Bool.or_eq_true _ _).mp hw).elim (fun h => by rw [of_decide_eq_true h]; exact hqF) (fun h => by rw [of_decide_eq_true h]; exact hpF)
                have hle := T.rk_mono _ _ hsubF
                have hge := T.rk_mono (sing p) (ins z (sing p)) (sub_ins z _)
                have hr1p := (not_isLoop_iff_rk_one T p).mp hpnl; omega
              exact cl_mono T (fun w hw => by rw [of_decide_eq_true hw]; exact hp_in) z hq_clp
            · apply sub_cl T
              unfold sdiff fullSet at hz; unfold erase sdiff fullSet
              have hzG : G z = false := eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp hz).2
              simp [hzG, hzq]
          have hle := T.rk_mono (sdiff fullSet G) _ hsub_cl
          rw [rk_cl] at hle
          have hle4 := rk_le_rank T (erase (sdiff fullSet (erase G q)) q)
          omega
      have hT'_col : IsColoopless T' := by
        intro x hxcol; unfold IsColoop at hxcol
        by_cases hl : IsLoop T' x
        · have := rk_erase_of_loop T' hl fullSet; rw [this] at hxcol; change T'.rank < T'.rank at hxcol; omega
        · have hr1 := (not_isLoop_iff_rk_one T' x).mp hl
          let Fx := inter (cl T' (sing x)) (nonloops T')
          have hFxm : Fx ∈ flatsOfRank T' 1 := by rw [← hr1]; exact inter_cl_nonloops_mem_flatsOfRank T'
          have hsub : sub (sdiff fullSet Fx) (erase fullSet x) := fun y hy => by
            unfold sdiff fullSet at hy; unfold erase fullSet
            have hyFx : Fx y = false := eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp hy).2
            have hne : y ≠ x := fun h => by
              subst h; have h1 : Fx y = true := by unfold Fx inter; simp [sub_cl T' (sing y) y (by simp [sing]), (mem_nonloops_iff T' y).mpr hl]
              rw [h1] at hyFx; exact Bool.noConfusion hyFx
            simp [hne]
          have h4 := hsi_col' Fx hFxm; have hle := T'.rk_mono _ _ hsub; omega
      have hpnl' : ¬ IsLoop T' p := by
        rw [← mem_nonloops_iff, hT'_nl]; unfold erase; simp [hFp.1 p hpF, hpq]
      have hcon_eq : contractElem T q = contractElem T' p := by
        have hr1p := (not_isLoop_iff_rk_one T p).mp hpnl
        have hr1q := (not_isLoop_iff_rk_one T q).mp hqnl
        have hpar : T.rk (union (sing p) (sing q)) = 1 := by
          have hsub : sub (union (sing p) (sing q)) F := fun z hz => by
            unfold union sing at hz; exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by rw [of_decide_eq_true h]; exact hpF) (fun h => by rw [of_decide_eq_true h]; exact hqF)
          have hle := T.rk_mono _ _ hsub; have hge := T.rk_mono (sing p) (union (sing p) (sing q)) (sub_union_left (sing p) (sing q)); omega
        have hcl_pq : cl T (sing p) = cl T (sing q) := by
          have h1 : cl T (sing p) q = true := by
            unfold cl; apply decide_eq_true
            have hu : ins q (sing p) = union (sing p) (sing q) := by apply subset_ext; intro z; simp [ins, union, sing, Bool.or_comm]
            rw [hu, hpar, hr1p]
          have h2 : cl T (sing q) p = true := by
            unfold cl; apply decide_eq_true
            have hu : ins p (sing q) = union (sing p) (sing q) := by apply subset_ext; intro z; simp [ins, union, sing]
            rw [hu, hpar, hr1q]
          apply sub_antisymm
          · have hsub1 : sub (sing p) (cl T (sing q)) := fun z hz => by rw [of_decide_eq_true hz]; exact h2
            have := cl_mono T hsub1; rw [cl_idem] at this; exact this
          · have hsub2 : sub (sing q) (cl T (sing p)) := fun z hz => by rw [of_decide_eq_true hz]; exact h1
            have := cl_mono T hsub2; rw [cl_idem] at this; exact this
        apply finMatroid_ext; intro A
        rw [contractElem_rk, contractElem_rk]; unfold T'; rw [deleteElem_rk, deleteElem_rk]
        have hers : erase (sing p) q = sing p := by
          apply subset_ext; intro z; unfold erase sing
          by_cases h : z = p
          · subst h; simp [hpq]
          · simp [h]
        rw [hers, hr1p, hr1q]
        have hcl_A : cl T (ins q A) = cl T (erase (ins p A) q) := by
          apply sub_antisymm
          · have hsub : sub (ins q A) (cl T (erase (ins p A) q)) := fun z hz => by
              unfold ins at hz
              rcases (Bool.or_eq_true _ _).mp hz with hzq | hzA
              · rw [of_decide_eq_true hzq]
                have hq_clp : cl T (sing p) q = true := by rw [hcl_pq]; exact sub_cl T (sing q) q (by simp [sing])
                exact cl_mono T (fun w hw => by rw [of_decide_eq_true hw]; unfold erase ins; simp [hpq]) q hq_clp
              · by_cases hzq' : z = q
                · subst hzq'
                  have hq_clp : cl T (sing p) z = true := by rw [hcl_pq]; exact sub_cl T (sing z) z (by simp [sing])
                  exact cl_mono T (fun w hw => by rw [of_decide_eq_true hw]; unfold erase ins; simp [hpq]) z hq_clp
                · exact sub_cl T _ z (by unfold erase ins; simp [hzA, hzq'])
            have := cl_mono T hsub; rw [cl_idem] at this; exact this
          · have hsub : sub (erase (ins p A) q) (cl T (ins q A)) := fun z hz => by
              unfold erase ins at hz; have ⟨h1, _⟩ := (Bool.and_eq_true _ _).mp hz
              rcases (Bool.or_eq_true _ _).mp h1 with hzp | hzA
              · rw [of_decide_eq_true hzp]
                have hp_clq : cl T (sing q) p = true := by rw [← hcl_pq]; exact sub_cl T (sing p) p (by simp [sing])
                exact cl_mono T (fun w hw => by rw [of_decide_eq_true hw]; simp [ins]) p hp_clq
              · exact sub_cl T _ z (by simp [ins, hzA])
            have := cl_mono T hsub; rw [cl_idem] at this; exact this
        have hrk_eq : T.rk (ins q A) = T.rk (erase (ins p A) q) := by
          rw [← rk_cl T (ins q A), ← rk_cl T (erase (ins p A) q), hcl_A]
        rw [hrk_eq]
      have hg3_dc := gCoeff_del_contract T hqnl (hTcol q) 3
      have hg4_dc := gCoeff_del_contract T hqnl (hTcol q) 4
      simp only [show 1 ≤ 3 by omega, show 1 ≤ 4 by omega, ↓reduceIte] at hg3_dc hg4_dc
      change T.gCoeff 3 = T'.gCoeff 3 + (contractElem T q).gCoeff 2 at hg3_dc
      change T.gCoeff 4 = T'.gCoeff 4 + (contractElem T q).gCoeff 3 at hg4_dc
      have hcon_rk : (contractElem T q).rank = 3 := by have := contractElem_rank_of_not_loop T hqnl; omega
      have hcon_g2 := (rank3_coloopless_mac (contractElem T q) hcon_rk (coloopless_contractElem hTcol q)).2.1
      have hT'_g3 : T'.gCoeff 3 < 0 := by omega
      have hT'_g4 : T'.gCoeff 4 < 0 := ih T' hT'_rk hsi_col' (by omega) hT'_g3
      have hnest := rank4_coloopless_nest T' hT'_rk hT'_col hpnl' (j := 3) (by omega)
      rw [← hcon_eq] at hnest
      omega

/-- The quartic step uses only the sign of the cubic coefficient. -/
theorem rank4_quartic {n : Nat} (R : FinMatroid n) (hr : R.rank = 4)
    (hg3 : 0 ≤ R.gCoeff 3) :
    (R.gCoeff 4).toNat ≤ mac 3 (R.gCoeff 3).toNat := by
    by_cases hcol : IsColoopless R
    · by_cases hsi_col : ∀ F ∈ flatsOfRank R 1, R.rk (sdiff fullSet F) = 4
      · -- Case C: si(R) is coloopless
        have auxC : ∀ k (T : FinMatroid n), T.rank = 4 →
            (∀ F ∈ flatsOfRank T 1, T.rk (sdiff fullSet F) = 4) →
            nonloopCount T - classCount T ≤ k →
            0 ≤ T.gCoeff 3 → (T.gCoeff 4).toNat ≤ mac 3 (T.gCoeff 3).toNat := by
          intro k
          induction k with
          | zero =>
            intro T hTr hTsi hk0 hTg3
            have hall1 : ∀ F ∈ flatsOfRank T 1, card F = 1 := by
              have hsum : sumNat ((flatsOfRank T 1).map (fun F => card F - 1)) = 0 := by
                have hadd : sumNat ((flatsOfRank T 1).map (fun F => card F - 1)) + classCount T = nonloopCount T := by
                  rw [← nonloops_partition_by_classes T]; unfold classCount
                  have aux : ∀ fs : List (Subset n), (∀ F ∈ fs, 1 ≤ card F) →
                      sumNat (fs.map (fun F => card F - 1)) + fs.length = sumNat (fs.map card) := by
                    intro fs hge; induction fs with
                    | nil => rfl
                    | cons F r ih =>
                      simp only [List.map_cons, sumNat_cons, List.length_cons]
                      have h1 := hge F List.mem_cons_self
                      have h2 := ih (fun G hG => hge G (List.mem_cons_of_mem F hG)); omega
                  exact aux (flatsOfRank T 1) (fun F hF => class_card_ge_one T hF)
                omega
              intro F hF
              have hge1 := class_card_ge_one T hF
              have hmem_le : ∀ (l : List (Subset n)) (G : Subset n), G ∈ l →
                  card G - 1 ≤ sumNat (l.map (fun X => card X - 1)) := by
                intro l G hmG; induction l with
                | nil => exact absurd hmG List.not_mem_nil
                | cons X r ih =>
                  rw [List.map_cons, sumNat_cons]; rw [List.mem_cons] at hmG
                  rcases hmG with rfl | hrG; omega; have := ih hrG; omega
              have := hmem_le (flatsOfRank T 1) F hF; omega
            have hpf : depCount T 2 = 0 := by
              have hgirth2 : ∀ A : Subset n, sub A (nonloops T) → card A ≤ 1 → T.isIndep A = true := by
                intro A hAnl hAc
                rcases Nat.eq_zero_or_pos (card A) with h0 | _
                · rw [card_eq_zero_iff.mp h0]; exact indep_empty T
                · obtain ⟨e, heA, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
                  have hAsing : A = sing e := (eq_of_sub_of_card_eq (fun x hx => by rw [of_decide_eq_true hx]; exact heA) (by rw [card_sing]; omega)).symm
                  rw [isIndep_iff, hAsing, card_sing]; exact (not_isLoop_iff_rk_one T e).mp ((mem_nonloops_iff T e).mp (hAnl e heA))
              rw [(flat_defect_sums T (q := 2) (by omega) hgirth2).1]
              have h0 : sumNat ((flatsOfRank T 1).map (fun F => binom (card F) 2)) =
                  sumNat ((flatsOfRank T 1).map (fun _ => 0)) := by
                apply sumNat_map_congr; intro F hF; rw [hall1 F hF]; rfl
              rw [h0, sumNat_map_const, Nat.mul_zero]
            have hTcol : IsColoopless T := by
              intro x hxcol; unfold IsColoop at hxcol
              by_cases hl : IsLoop T x
              · have := rk_erase_of_loop T hl fullSet; rw [this] at hxcol; change T.rank < T.rank at hxcol; omega
              · have hr1 := (not_isLoop_iff_rk_one T x).mp hl
                let Fx := inter (cl T (sing x)) (nonloops T)
                have hFxm : Fx ∈ flatsOfRank T 1 := by rw [← hr1]; exact inter_cl_nonloops_mem_flatsOfRank T
                have hxF : Fx x = true := by unfold Fx inter; simp [sub_cl T (sing x) x (by simp [sing]), (mem_nonloops_iff T x).mpr hl]
                have hFeq : Fx = sing x := (eq_of_sub_of_card_eq (fun y hy => by rw [of_decide_eq_true hy]; exact hxF) (by rw [card_sing, hall1 Fx hFxm])).symm
                have hsd : sdiff fullSet Fx = erase fullSet x := by
                  apply subset_ext; intro y; unfold sdiff erase fullSet; rw [hFeq]; simp [sing]
                have h4 := hTsi Fx hFxm; rw [hsd] at h4; omega
            exact simple_g4_le_mac_g3 T (by omega) hTcol hpf hTg3
          | succ k ih =>
            intro T hTr hTsi hk hTg3
            by_cases h0 : nonloopCount T - classCount T = 0
            · exact ih T hTr hTsi (by omega) hTg3
            · have hexF : ∃ F ∈ flatsOfRank T 1, 2 ≤ card F := by
                cases h : (flatsOfRank T 1).any (fun F => decide (2 ≤ card F))
                · exfalso
                  have hall1 : ∀ F ∈ flatsOfRank T 1, card F = 1 := by
                    intro F hF; have := class_card_ge_one T hF
                    by_cases h2 : 2 ≤ card F
                    · exfalso; have ht : (flatsOfRank T 1).any (fun F => decide (2 ≤ card F)) = true := by
                        rw [List.any_eq_true]; exact ⟨F, hF, decide_eq_true h2⟩
                      rw [h] at ht; exact Bool.noConfusion ht
                    · omega
                  have heq : nonloopCount T = classCount T := by
                    rw [← nonloops_partition_by_classes T]; unfold classCount
                    have h1 : sumNat ((flatsOfRank T 1).map card) = sumNat ((flatsOfRank T 1).map (fun _ => 1)) :=
                      sumNat_map_congr hall1
                    rw [h1, sumNat_map_const, Nat.mul_one]
                  omega
                · rw [List.any_eq_true] at h; obtain ⟨F, hF, hc⟩ := h; exact ⟨F, hF, of_decide_eq_true hc⟩
              obtain ⟨F, hFm, hFc2⟩ := hexF
              have hFp := (mem_flatsOfRank T 1 F).mp hFm
              obtain ⟨p, hpF, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := F) (by rw [card_empty]; omega)
              have hcer := card_erase_of_true hpF
              obtain ⟨q, hqF', _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase F p) (by rw [card_empty]; omega)
              have hqF := erase_sub F p q hqF'
              have hpq : p ≠ q := by unfold erase at hqF'; intro h; subst h; simp at hqF'
              have hqnl : ¬ IsLoop T q := (mem_nonloops_iff T q).mp (hFp.1 q hqF)
              have hpnl : ¬ IsLoop T p := (mem_nonloops_iff T p).mp (hFp.1 p hpF)
              have hTcol : IsColoopless T := by
                intro x hxcol; unfold IsColoop at hxcol
                by_cases hl : IsLoop T x
                · have := rk_erase_of_loop T hl fullSet; rw [this] at hxcol; change T.rank < T.rank at hxcol; omega
                · have hr1 := (not_isLoop_iff_rk_one T x).mp hl
                  let Fx := inter (cl T (sing x)) (nonloops T)
                  have hFxm : Fx ∈ flatsOfRank T 1 := by rw [← hr1]; exact inter_cl_nonloops_mem_flatsOfRank T
                  have hsub : sub (sdiff fullSet Fx) (erase fullSet x) := fun y hy => by
                    unfold sdiff fullSet at hy; unfold erase fullSet
                    have hyFx : Fx y = false := eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp hy).2
                    have hne : y ≠ x := fun h => by
                      subst h; have h1 : Fx y = true := by unfold Fx inter; simp [sub_cl T (sing y) y (by simp [sing]), (mem_nonloops_iff T y).mpr hl]
                      rw [h1] at hyFx; exact Bool.noConfusion hyFx
                    simp [hne]
                  have h4 := hTsi Fx hFxm; have hle := T.rk_mono _ _ hsub; omega
              let T' := deleteElem T q
              have hT'_rk : T'.rank = 4 := by rw [deleteElem_rank_of_not_coloop T (hTcol q), hTr]
              have hT'_nl : nonloops T' = erase (nonloops T) q := by
                apply subset_ext; intro x; unfold nonloops T' erase
                by_cases hxq : x = q
                · subst hxq; rw [deleteElem_rk]
                  have her : erase (sing x) x = emptySet := by apply subset_ext; intro y; unfold erase sing emptySet; by_cases h : y = x <;> simp [h]
                  rw [her, rk_empty]; simp
                · rw [deleteElem_rk]
                  have her : erase (sing x) q = sing x := by
                    apply subset_ext; intro y; unfold erase sing
                    by_cases h : y = x
                    · subst h; simp [hxq]
                    · simp [h]
                  rw [her]; simp [hxq]
              have hT'_nlc : nonloopCount T' + 1 = nonloopCount T := by
                rw [← card_nonloops T', ← card_nonloops T, hT'_nl]; exact card_erase_of_true (hFp.1 q hqF)
              have hT'_flats : ∀ G' : Subset n, G' ∈ flatsOfRank T' 1 ↔ ∃ G ∈ flatsOfRank T 1, G' = erase G q := by
                intro G'
                constructor
                · intro hG'
                  have hG'p := (mem_flatsOfRank T' 1 G').mp hG'
                  have hG'q : G' q = false := by
                    cases h : G' q; rfl; exfalso; have := hG'p.1 q h; rw [hT'_nl] at this; unfold erase at this; simp at this
                  have herG' : erase G' q = G' := by
                    apply subset_ext; intro z; unfold erase
                    by_cases h : z = q
                    · subst h; simp [hG'q]
                    · simp [h]
                  have hTrkG' : T.rk G' = 1 := by have := hG'p.2.1; unfold T' at this; rw [deleteElem_rk, herG'] at this; exact this
                  let G := inter (cl T G') (nonloops T)
                  have hGm : G ∈ flatsOfRank T 1 := by rw [← hTrkG']; exact inter_cl_nonloops_mem_flatsOfRank T
                  refine ⟨G, hGm, ?_⟩
                  apply subset_ext; intro z
                  cases hzq : decide (z = q)
                  · have hne : z ≠ q := of_decide_eq_false hzq
                    have hzT' : nonloops T' z = nonloops T z := by rw [hT'_nl]; unfold erase; simp [hne]
                    rw [← hG'p.2.2]; unfold G erase inter cl T'
                    rw [deleteElem_rk, deleteElem_rk, herG']
                    have her_ins : erase (ins z G') q = ins z G' := by
                      apply subset_ext; intro w; unfold erase ins
                      by_cases hwq : w = q
                      · subst hwq; simp [hne.symm, hG'q]
                      · simp [hwq]
                    rw [her_ins, hzT', hzq]; simp
                  · have heq := of_decide_eq_true hzq; subst heq; unfold erase; simp [hG'q]
                · rintro ⟨G, hGm, rfl⟩
                  have hGp := (mem_flatsOfRank T 1 G).mp hGm
                  have hsub : sub (erase G q) (nonloops T') := fun z hz => by
                    rw [hT'_nl]; unfold erase at hz ⊢; have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hz
                    exact (Bool.and_eq_true _ _).mpr ⟨hGp.1 z h1, h2⟩
                  have hrk1 : T.rk (erase G q) = 1 := by
                    cases hGq : G q
                    · have her : erase G q = G := by
                        apply subset_ext; intro z; unfold erase
                        by_cases h : z = q
                        · subst h; simp [hGq]
                        · simp [h]
                      rw [her]; exact hGp.2.1
                    · have hGF : G = F := by
                        have hr1q := (not_isLoop_iff_rk_one T q).mp hqnl
                        exact Eq.trans (flat_unique_of_sub_rk T hGm (fun z hz => by rw [of_decide_eq_true hz]; exact hGq) hr1q)
                                       (flat_unique_of_sub_rk T hFm (fun z hz => by rw [of_decide_eq_true hz]; exact hqF) hr1q).symm
                      rw [hGF]
                      have hle := T.rk_mono (erase F q) F (erase_sub F q)
                      have hge := T.rk_mono (sing p) (erase F q) (fun z hz => by rw [of_decide_eq_true hz]; unfold erase; simp [hpF, hpq])
                      have hr1p := (not_isLoop_iff_rk_one T p).mp hpnl; omega
                  have hrkT' : T'.rk (erase G q) = 1 := by
                    unfold T'; rw [deleteElem_rk]
                    have her2 : erase (erase G q) q = erase G q := by
                      apply subset_ext; intro z; unfold erase; cases G z <;> cases decide (z = q) <;> rfl
                    rw [her2]; exact hrk1
                  rw [mem_flatsOfRank]; refine ⟨hsub, hrkT', ?_⟩
                  apply subset_ext; intro z
                  by_cases hzq : z = q
                  · subst hzq; unfold inter erase; rw [hT'_nl]; simp [erase]
                  · have hzT' : nonloops T' z = nonloops T z := by rw [hT'_nl]; unfold erase; simp [hzq]
                    have hcl_eq : cl T (erase G q) = cl T G := by
                      apply sub_antisymm (cl_mono T (erase_sub G q))
                      intro w hw; unfold cl at hw ⊢
                      have hle1 := T.rk_mono (erase G q) (ins w (erase G q)) (sub_ins w _)
                      have hle2 := T.rk_mono (ins w (erase G q)) (ins w G) (fun u hu => by
                        unfold ins at hu ⊢; exact ((Bool.or_eq_true _ _).mp hu).elim (fun h => by simp [h]) (fun h => by simp [erase_sub G q u h]))
                      have h1 := of_decide_eq_true hw; exact decide_eq_true (by omega)
                    have hclT' : cl T' (erase G q) z = cl T (erase G q) z := by
                      unfold cl T'; rw [deleteElem_rk, deleteElem_rk]
                      have her1 : erase (ins z (erase G q)) q = ins z (erase G q) := by
                        apply subset_ext; intro w; unfold erase ins
                        by_cases h : w = q
                        · subst h; simp [Ne.symm hzq]
                        · simp [h]
                      have her2 : erase (erase G q) q = erase G q := by
                        apply subset_ext; intro w; unfold erase; cases G w <;> cases decide (w = q) <;> rfl
                      rw [her1, her2]
                    change (cl T' (erase G q) z && nonloops T' z) = (G z && !decide (z = q))
                    rw [hclT', hcl_eq, hzT']
                    have := congrFun hGp.2.2 z; unfold inter at this; rw [this]; simp [hzq]
              have hcc_eq : classCount T' = classCount T := by
                unfold classCount
                apply length_eq_of_nodup_bij (flatsOfRank_nodup T' 1) (flatsOfRank_nodup T 1)
                  (fun G' => inter (cl T G') (nonloops T)) (fun G => erase G q)
                · intro G' hG'
                  obtain ⟨G, hGm, rfl⟩ := (hT'_flats G').mp hG'
                  have hG'p := (mem_flatsOfRank T' 1 (erase G q)).mp hG'
                  have hrk1 : T.rk (erase G q) = 1 := by
                    have := hG'p.2.1; unfold T' at this; rw [deleteElem_rk] at this
                    have her2 : erase (erase G q) q = erase G q := by apply subset_ext; intro z; unfold erase; cases G z <;> cases decide (z = q) <;> rfl
                    rw [her2] at this; exact this
                  rw [← flat_unique_of_sub_rk T hGm (erase_sub G q) hrk1]; exact hGm
                · intro G hGm; exact (hT'_flats (erase G q)).mpr ⟨G, hGm, rfl⟩
                · intro G' hG'
                  obtain ⟨G, hGm, rfl⟩ := (hT'_flats G').mp hG'
                  have hG'p := (mem_flatsOfRank T' 1 (erase G q)).mp hG'
                  have hrk1 : T.rk (erase G q) = 1 := by
                    have := hG'p.2.1; unfold T' at this; rw [deleteElem_rk] at this
                    have her2 : erase (erase G q) q = erase G q := by apply subset_ext; intro z; unfold erase; cases G z <;> cases decide (z = q) <;> rfl
                    rw [her2] at this; exact this
                  rw [← flat_unique_of_sub_rk T hGm (erase_sub G q) hrk1]
                · intro G hGm
                  have hG' := (hT'_flats (erase G q)).mpr ⟨G, hGm, rfl⟩
                  have hG'p := (mem_flatsOfRank T' 1 (erase G q)).mp hG'
                  have hrk1 : T.rk (erase G q) = 1 := by
                    have := hG'p.2.1; unfold T' at this; rw [deleteElem_rk] at this
                    have her2 : erase (erase G q) q = erase G q := by apply subset_ext; intro z; unfold erase; cases G z <;> cases decide (z = q) <;> rfl
                    rw [her2] at this; exact this
                  exact (flat_unique_of_sub_rk T hGm (erase_sub G q) hrk1).symm
              have hsi_col' : ∀ G' ∈ flatsOfRank T' 1, T'.rk (sdiff fullSet G') = 4 := by
                intro G' hG'
                obtain ⟨G, hGm, rfl⟩ := (hT'_flats G').mp hG'
                have h4 := hTsi G hGm
                unfold T'; rw [deleteElem_rk]
                by_cases hGF : G = F
                · rw [hGF] at h4 ⊢
                  have heq : erase (sdiff fullSet (erase F q)) q = sdiff fullSet F := by
                    apply subset_ext; intro z; unfold erase sdiff fullSet
                    by_cases hzq : z = q
                    · subst hzq; simp [hqF]
                    · simp [hzq]
                  rw [heq]; exact h4
                · have hpG : G p = false := by
                    cases h : G p; rfl; exfalso
                    have hr1p := (not_isLoop_iff_rk_one T p).mp hpnl
                    have h1 := flat_unique_of_sub_rk T hGm (fun z hz => by rw [of_decide_eq_true hz]; exact h) hr1p
                    have h2 := flat_unique_of_sub_rk T hFm (fun z hz => by rw [of_decide_eq_true hz]; exact hpF) hr1p
                    exact hGF (Eq.trans h1 h2.symm)
                  have hsub_cl : sub (sdiff fullSet G) (cl T (erase (sdiff fullSet (erase G q)) q)) := by
                    intro z hz
                    by_cases hzq : z = q
                    · subst hzq
                      have hp_in : erase (sdiff fullSet (erase G z)) z p = true := by
                        unfold erase sdiff fullSet; simp [hpG, hpq]
                      have hq_clp : cl T (sing p) z = true := by
                        unfold cl; apply decide_eq_true
                        have hsubF : sub (ins z (sing p)) F := fun w hw => by
                          unfold ins sing at hw; exact ((Bool.or_eq_true _ _).mp hw).elim (fun h => by rw [of_decide_eq_true h]; exact hqF) (fun h => by rw [of_decide_eq_true h]; exact hpF)
                        have hle := T.rk_mono _ _ hsubF
                        have hge := T.rk_mono (sing p) (ins z (sing p)) (sub_ins z _)
                        have hr1p := (not_isLoop_iff_rk_one T p).mp hpnl; omega
                      exact cl_mono T (fun w hw => by rw [of_decide_eq_true hw]; exact hp_in) z hq_clp
                    · apply sub_cl T
                      unfold sdiff fullSet at hz; unfold erase sdiff fullSet
                      have hzG : G z = false := eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp hz).2
                      simp [hzG, hzq]
                  have hle := T.rk_mono (sdiff fullSet G) _ hsub_cl
                  rw [rk_cl] at hle
                  have hle4 := rk_le_rank T (erase (sdiff fullSet (erase G q)) q)
                  omega
              have hT'_col : IsColoopless T' := by
                intro x hxcol; unfold IsColoop at hxcol
                by_cases hl : IsLoop T' x
                · have := rk_erase_of_loop T' hl fullSet; rw [this] at hxcol; change T'.rank < T'.rank at hxcol; omega
                · have hr1 := (not_isLoop_iff_rk_one T' x).mp hl
                  let Fx := inter (cl T' (sing x)) (nonloops T')
                  have hFxm : Fx ∈ flatsOfRank T' 1 := by rw [← hr1]; exact inter_cl_nonloops_mem_flatsOfRank T'
                  have hsub : sub (sdiff fullSet Fx) (erase fullSet x) := fun y hy => by
                    unfold sdiff fullSet at hy; unfold erase fullSet
                    have hyFx : Fx y = false := eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp hy).2
                    have hne : y ≠ x := fun h => by
                      subst h; have h1 : Fx y = true := by unfold Fx inter; simp [sub_cl T' (sing y) y (by simp [sing]), (mem_nonloops_iff T' y).mpr hl]
                      rw [h1] at hyFx; exact Bool.noConfusion hyFx
                    simp [hne]
                  have h4 := hsi_col' Fx hFxm; have hle := T'.rk_mono _ _ hsub; omega
              have hpnl' : ¬ IsLoop T' p := by
                rw [← mem_nonloops_iff, hT'_nl]; unfold erase; simp [hFp.1 p hpF, hpq]
              have hcon_eq : contractElem T q = contractElem T' p := by
                have hr1p := (not_isLoop_iff_rk_one T p).mp hpnl
                have hr1q := (not_isLoop_iff_rk_one T q).mp hqnl
                have hpar : T.rk (union (sing p) (sing q)) = 1 := by
                  have hsub : sub (union (sing p) (sing q)) F := fun z hz => by
                    unfold union sing at hz; exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by rw [of_decide_eq_true h]; exact hpF) (fun h => by rw [of_decide_eq_true h]; exact hqF)
                  have hle := T.rk_mono _ _ hsub; have hge := T.rk_mono (sing p) (union (sing p) (sing q)) (sub_union_left (sing p) (sing q)); omega
                have hcl_pq : cl T (sing p) = cl T (sing q) := by
                  have h1 : cl T (sing p) q = true := by
                    unfold cl; apply decide_eq_true
                    have hu : ins q (sing p) = union (sing p) (sing q) := by apply subset_ext; intro z; simp [ins, union, sing, Bool.or_comm]
                    rw [hu, hpar, hr1p]
                  have h2 : cl T (sing q) p = true := by
                    unfold cl; apply decide_eq_true
                    have hu : ins p (sing q) = union (sing p) (sing q) := by apply subset_ext; intro z; simp [ins, union, sing]
                    rw [hu, hpar, hr1q]
                  apply sub_antisymm
                  · have hsub1 : sub (sing p) (cl T (sing q)) := fun z hz => by rw [of_decide_eq_true hz]; exact h2
                    have := cl_mono T hsub1; rw [cl_idem] at this; exact this
                  · have hsub2 : sub (sing q) (cl T (sing p)) := fun z hz => by rw [of_decide_eq_true hz]; exact h1
                    have := cl_mono T hsub2; rw [cl_idem] at this; exact this
                apply finMatroid_ext; intro A
                rw [contractElem_rk, contractElem_rk]; unfold T'; rw [deleteElem_rk, deleteElem_rk]
                have hers : erase (sing p) q = sing p := by
                  apply subset_ext; intro z; unfold erase sing
                  by_cases h : z = p
                  · subst h; simp [hpq]
                  · simp [h]
                rw [hers, hr1p, hr1q]
                have hcl_A : cl T (ins q A) = cl T (erase (ins p A) q) := by
                  apply sub_antisymm
                  · have hsub : sub (ins q A) (cl T (erase (ins p A) q)) := fun z hz => by
                      unfold ins at hz
                      rcases (Bool.or_eq_true _ _).mp hz with hzq | hzA
                      · rw [of_decide_eq_true hzq]
                        have hq_clp : cl T (sing p) q = true := by rw [hcl_pq]; exact sub_cl T (sing q) q (by simp [sing])
                        exact cl_mono T (fun w hw => by rw [of_decide_eq_true hw]; unfold erase ins; simp [hpq]) q hq_clp
                      · by_cases hzq' : z = q
                        · subst hzq'
                          have hq_clp : cl T (sing p) z = true := by rw [hcl_pq]; exact sub_cl T (sing z) z (by simp [sing])
                          exact cl_mono T (fun w hw => by rw [of_decide_eq_true hw]; unfold erase ins; simp [hpq]) z hq_clp
                        · exact sub_cl T _ z (by unfold erase ins; simp [hzA, hzq'])
                    have := cl_mono T hsub; rw [cl_idem] at this; exact this
                  · have hsub : sub (erase (ins p A) q) (cl T (ins q A)) := fun z hz => by
                      unfold erase ins at hz; have ⟨h1, _⟩ := (Bool.and_eq_true _ _).mp hz
                      rcases (Bool.or_eq_true _ _).mp h1 with hzp | hzA
                      · rw [of_decide_eq_true hzp]
                        have hp_clq : cl T (sing q) p = true := by rw [← hcl_pq]; exact sub_cl T (sing p) p (by simp [sing])
                        exact cl_mono T (fun w hw => by rw [of_decide_eq_true hw]; simp [ins]) p hp_clq
                      · exact sub_cl T _ z (by simp [ins, hzA])
                    have := cl_mono T hsub; rw [cl_idem] at this; exact this
                have hrk_eq : T.rk (ins q A) = T.rk (erase (ins p A) q) := by
                  rw [← rk_cl T (ins q A), ← rk_cl T (erase (ins p A) q), hcl_A]
                rw [hrk_eq]
              have hg3_dc := gCoeff_del_contract T hqnl (hTcol q) 3
              have hg4_dc := gCoeff_del_contract T hqnl (hTcol q) 4
              simp only [show 1 ≤ 3 by omega, show 1 ≤ 4 by omega, ↓reduceIte] at hg3_dc hg4_dc
              change T.gCoeff 3 = T'.gCoeff 3 + (contractElem T q).gCoeff 2 at hg3_dc
              change T.gCoeff 4 = T'.gCoeff 4 + (contractElem T q).gCoeff 3 at hg4_dc
              have hcon_rk : (contractElem T q).rank = 3 := by have := contractElem_rank_of_not_loop T hqnl; omega
              have hcon_mac := rank3_coloopless_mac (contractElem T q) hcon_rk (coloopless_contractElem hTcol q)
              have hnest := rank4_coloopless_nest T' hT'_rk hT'_col hpnl' (j := 3) (by omega)
              rw [← hcon_eq] at hnest
              by_cases hT'_g3 : 0 ≤ T'.gCoeff 3
              · have hih := ih T' hT'_rk hsi_col' (by omega) hT'_g3
                have hcon_g3_mac : ((contractElem T q).gCoeff 3).toNat ≤ mac 2 ((contractElem T q).gCoeff 2).toNat :=
                  hcon_mac.2.2.2 2 (by omega) (by omega)
                have hadd := mac_add_min (d := 3) (by omega) (T'.gCoeff 3).toNat ((contractElem T q).gCoeff 2).toNat
                simp only [show 3 - 1 = 2 by rfl] at hadd
                have hsum_nat : (T.gCoeff 3).toNat = (T'.gCoeff 3).toNat + ((contractElem T q).gCoeff 2).toNat := by
                  have := hcon_mac.2.1; omega
                rw [hsum_nat]
                have hmin_ge : ((contractElem T q).gCoeff 3).toNat ≤ min (T'.gCoeff 3).toNat (mac 2 ((contractElem T q).gCoeff 2).toNat) := by
                  omega
                omega
              · have hT'_neg : T'.gCoeff 3 < 0 := by omega
                have hT'_g4 := rank4_g4_neg_of_g3_neg (nonloopCount T' - classCount T') T' hT'_rk hsi_col' (Nat.le_refl _) hT'_neg
                have hTg4_neg : T.gCoeff 4 < 0 := by omega
                have hz : (T.gCoeff 4).toNat = 0 := by omega
                rw [hz]; exact Nat.zero_le _
        exact auxC (nonloopCount R - classCount R) R hr hsi_col (Nat.le_refl _) hg3
      · -- Case B: some class F has R.rk (sdiff fullSet F) < 4 → R = V ⊕ U_{1, card F}
        have hexF : ∃ F ∈ flatsOfRank R 1, R.rk (sdiff fullSet F) < 4 := by
          cases h : (flatsOfRank R 1).any (fun F => decide (R.rk (sdiff fullSet F) < 4))
          · exfalso; apply hsi_col; intro F hF
            have hle := rk_le_rank R (sdiff fullSet F)
            by_cases hlt : R.rk (sdiff fullSet F) < 4
            · exfalso; have ht : (flatsOfRank R 1).any (fun F => decide (R.rk (sdiff fullSet F) < 4)) = true := by
                rw [List.any_eq_true]; exact ⟨F, hF, decide_eq_true hlt⟩
              rw [h] at ht; exact Bool.noConfusion ht
            · omega
          · rw [List.any_eq_true] at h; obtain ⟨F, hF, hlt⟩ := h; exact ⟨F, hF, of_decide_eq_true hlt⟩
        obtain ⟨F, hFm, hFrk_lt⟩ := hexF
        have hFp := (mem_flatsOfRank R 1 F).mp hFm
        have hsd_rk3 : R.rk (sdiff fullSet F) = 3 := by
          have hsm := R.rk_submod (sdiff fullSet F) F
          have hu : union (sdiff fullSet F) F = fullSet := by
            apply subset_ext; intro x; unfold union sdiff fullSet; cases F x <;> rfl
          rw [hu, ← FinMatroid.rank, hr, hFp.2.1] at hsm; omega
        have hFc2 : 2 ≤ card F := by
          have h1 := class_card_ge_one R hFm
          by_cases hc1 : card F = 1
          · exfalso
            obtain ⟨e, heF, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := F) (by rw [card_empty]; omega)
            have hFeq : F = sing e := (eq_of_sub_of_card_eq (fun y hy => by rw [of_decide_eq_true hy]; exact heF) (by rw [card_sing]; omega)).symm
            have hsd : sdiff fullSet F = erase fullSet e := by
              apply subset_ext; intro y; unfold sdiff erase fullSet; rw [hFeq]; simp [sing]
            rw [hsd] at hsd_rk3
            exact hcol e (by unfold IsColoop; omega)
          · omega
        let V := restrictSub R (sdiff fullSet F)
        have hV_rk : V.rank = 3 := by
          change R.rk (inter fullSet (sdiff fullSet F)) = 3
          have hi : inter fullSet (sdiff fullSet F) = sdiff fullSet F := by apply subset_ext; intro x; simp [inter, fullSet]
          rw [hi]; exact hsd_rk3
        have hR_sum_rk : ∀ X : Subset n, R.rk X = R.rk (inter X (sdiff fullSet F)) + R.rk (inter X F) := by
          intro X
          have huX : union (inter X (sdiff fullSet F)) (inter X F) = X := by
            apply subset_ext; intro z; unfold union inter sdiff fullSet; cases X z <;> cases F z <;> rfl
          have hle : R.rk X ≤ R.rk (inter X (sdiff fullSet F)) + R.rk (inter X F) := by
            have hsm := R.rk_submod (inter X (sdiff fullSet F)) (inter X F); rw [huX] at hsm; omega
          have hsm1 := R.rk_submod X (sdiff fullSet F)
          have hsm2 := R.rk_submod (union X (sdiff fullSet F)) F
          have hu2 : union (union X (sdiff fullSet F)) F = fullSet := by
            apply subset_ext; intro z; unfold union sdiff fullSet; cases X z <;> cases F z <;> rfl
          have hi2 : inter (union X (sdiff fullSet F)) F = inter X F := by
            apply subset_ext; intro z; unfold inter union sdiff fullSet; cases X z <;> cases F z <;> rfl
          rw [hu2, hi2, ← FinMatroid.rank, hr, hFp.2.1] at hsm2
          omega
        have hV_col : IsColoopless V := by
          intro x hxcol; unfold IsColoop at hxcol
          have hrer : V.rk (erase fullSet x) = R.rk (erase (sdiff fullSet F) x) := by
            rw [restrictSub_rk]; congr 1; apply subset_ext; intro z
            unfold inter erase fullSet sdiff; cases F z <;> cases decide (z = x) <;> rfl
          rw [hV_rk, hrer] at hxcol
          have hRer := hR_sum_rk (erase fullSet x)
          have hi1 : inter (erase fullSet x) (sdiff fullSet F) = erase (sdiff fullSet F) x := by
            apply subset_ext; intro z; unfold inter erase fullSet sdiff; cases F z <;> cases decide (z = x) <;> rfl
          have hi2 : R.rk (inter (erase fullSet x) F) ≤ 1 := by
            have := R.rk_mono (inter (erase fullSet x) F) F (fun z hz => ((Bool.and_eq_true _ _).mp hz).2); omega
          rw [hi1] at hRer
          exact hcol x (by unfold IsColoop; omega)
        have hdirect_g : ∀ k (G : Subset n), sub G F → 1 ≤ card G → card G ≤ k →
            let MG := restrictSub R (union (sdiff fullSet F) G)
            MG.gCoeff 3 = V.gCoeff 3 + ((card G - 1 : Nat) : Int) * V.gCoeff 2 ∧
            MG.gCoeff 4 = ((card G - 1 : Nat) : Int) * V.gCoeff 3 - V.hCoeff 3 := by
          intro k
          induction k with
          | zero => intro _ _ hc _; omega
          | succ k ih =>
            intro G hGF hGc1 hGck MG
            by_cases hG1 : card G = 1
            · obtain ⟨p, hpG, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := G) (by rw [card_empty]; omega)
              have hGeq : G = sing p := (eq_of_sub_of_card_eq (fun z hz => by rw [of_decide_eq_true hz]; exact hpG) (by rw [card_sing]; omega)).symm
              have hMG_rk : MG.rank = 4 := by
                change R.rk (inter fullSet (union (sdiff fullSet F) G)) = 4
                have hi : inter fullSet (union (sdiff fullSet F) G) = union (sdiff fullSet F) G := by
                  apply subset_ext; intro z; simp [inter, fullSet]
                rw [hi, hR_sum_rk]
                have hi1 : inter (union (sdiff fullSet F) G) (sdiff fullSet F) = sdiff fullSet F := by
                  apply subset_ext; intro z; unfold inter union sdiff fullSet; cases F z <;> cases G z <;> rfl
                have hi2 : inter (union (sdiff fullSet F) G) F = G := by
                  apply subset_ext; intro z; unfold inter union sdiff fullSet
                  cases hGz : G z
                  · cases F z <;> rfl
                  · simp [hGF z hGz]
                rw [hi1, hi2, hsd_rk3, hGeq, (not_isLoop_iff_rk_one R p).mp ((mem_nonloops_iff R p).mp (hFp.1 p (hGF p hpG)))]
              have hMG_del : deleteElem MG p = V := by
                apply finMatroid_ext; intro X
                rw [deleteElem_rk, restrictSub_rk, restrictSub_rk]
                congr 1; apply subset_ext; intro z; unfold inter erase union sdiff fullSet
                rw [hGeq]; unfold sing
                by_cases hzp : z = p
                · subst hzp; simp [hGF z hpG]
                · cases X z <;> cases F z <;> simp [hzp]
              have hp_col : IsColoop MG p := by
                unfold IsColoop
                have h1 : MG.rk (erase fullSet p) = (deleteElem MG p).rank := rfl
                rw [h1, hMG_del, hV_rk, hMG_rk]; omega
              have hg3_eq : MG.gCoeff 3 = V.gCoeff 3 := by
                rw [← hMG_del]; exact (gCoeff_deleteElem_of_coloop MG hp_col 3).symm
              have hg4_eq : MG.gCoeff 4 = -V.hCoeff 3 := by
                simp only [FinMatroid.gCoeff]
                have hz : MG.hCoeff 4 = 0 := by rw [← hMG_rk]; exact hCoeff_rank_eq_zero_of_coloop MG hp_col
                change MG.hCoeff (3 + 1) = 0 at hz
                have h3 : MG.hCoeff 3 = V.hCoeff 3 := by
                  rw [← hMG_del]; exact (hCoeff_deleteElem_of_coloop MG hp_col 3).symm
                omega
              rw [hG1]; simp [hg3_eq, hg4_eq]
            · obtain ⟨q, hqG, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := G) (by rw [card_empty]; omega)
              have hcer := card_erase_of_true hqG
              obtain ⟨p, hpG', _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase G q) (by rw [card_empty]; omega)
              have hpG := erase_sub G q p hpG'
              have hMG_del : deleteElem MG q = restrictSub R (union (sdiff fullSet F) (erase G q)) := by
                apply finMatroid_ext; intro X; rw [deleteElem_rk, restrictSub_rk, restrictSub_rk]
                congr 1; apply subset_ext; intro z; unfold inter erase union sdiff fullSet; dsimp only
                by_cases hzq : z = q
                · subst hzq; simp [hGF z hqG]
                · cases X z <;> cases F z <;> cases G z <;> simp [hzq]
              have hqnl : ¬ IsLoop MG q := by
                unfold IsLoop MG; rw [restrictSub_rk]
                have hi : inter (sing q) (union (sdiff fullSet F) G) = sing q := by
                  apply subset_ext; intro z; unfold inter sing union
                  by_cases h : z = q
                  · subst h; simp [hqG]
                  · simp [h]
                rw [hi]; exact (mem_nonloops_iff R q).mp (hFp.1 q (hGF q hqG))
              have hMG_rk : MG.rank = 4 := by
                change R.rk (inter fullSet (union (sdiff fullSet F) G)) = 4
                have hi : inter fullSet (union (sdiff fullSet F) G) = union (sdiff fullSet F) G := by
                  apply subset_ext; intro z; simp [inter, fullSet]
                rw [hi, hR_sum_rk]
                have hi1 : inter (union (sdiff fullSet F) G) (sdiff fullSet F) = sdiff fullSet F := by
                  apply subset_ext; intro z; unfold inter union sdiff fullSet; cases F z <;> cases G z <;> rfl
                have hi2 : inter (union (sdiff fullSet F) G) F = G := by
                  apply subset_ext; intro z; unfold inter union sdiff fullSet
                  cases hGz : G z
                  · cases F z <;> rfl
                  · simp [hGF z hGz]
                rw [hi1, hi2, hsd_rk3]
                have hle := R.rk_mono G F hGF
                have hge := R.rk_mono (sing q) G (fun z hz => by rw [of_decide_eq_true hz]; exact hqG)
                have hr1q := (not_isLoop_iff_rk_one R q).mp ((mem_nonloops_iff R q).mp (hFp.1 q (hGF q hqG)))
                omega
              have hqnc : ¬ IsColoop MG q := by
                intro hqc; unfold IsColoop at hqc
                have h1 : MG.rk (erase fullSet q) = (deleteElem MG q).rank := rfl
                rw [h1, hMG_del] at hqc
                have hrk4' : (restrictSub R (union (sdiff fullSet F) (erase G q))).rank = 4 := by
                  change R.rk (inter fullSet (union (sdiff fullSet F) (erase G q))) = 4
                  have hi : inter fullSet (union (sdiff fullSet F) (erase G q)) = union (sdiff fullSet F) (erase G q) := by
                    apply subset_ext; intro z; simp [inter, fullSet]
                  rw [hi, hR_sum_rk]
                  have hi1 : inter (union (sdiff fullSet F) (erase G q)) (sdiff fullSet F) = sdiff fullSet F := by
                    apply subset_ext; intro z; unfold inter union sdiff fullSet; cases F z <;> cases erase G q z <;> rfl
                  have hi2 : inter (union (sdiff fullSet F) (erase G q)) F = erase G q := by
                    apply subset_ext; intro z; unfold inter union sdiff fullSet
                    cases hGz : erase G q z
                    · cases F z <;> rfl
                    · simp [hGF z (erase_sub G q z hGz)]
                  rw [hi1, hi2, hsd_rk3]
                  have hle := R.rk_mono (erase G q) F (sub_trans (erase_sub G q) hGF)
                  have hge := R.rk_mono (sing p) (erase G q) (fun z hz => by rw [of_decide_eq_true hz]; exact hpG')
                  have hr1p := (not_isLoop_iff_rk_one R p).mp ((mem_nonloops_iff R p).mp (hFp.1 p (hGF p hpG)))
                  omega
                omega
              have hMG_con : contractElem MG q = V := by
                apply finMatroid_ext; intro X
                rw [contractElem_rk]; unfold MG V; rw [restrictSub_rk, restrictSub_rk, restrictSub_rk]
                have his : inter (sing q) (union (sdiff fullSet F) G) = sing q := by
                  apply subset_ext; intro z; unfold inter sing union
                  by_cases h : z = q
                  · subst h; simp [hqG]
                  · simp [h]
                rw [his, (not_isLoop_iff_rk_one R q).mp ((mem_nonloops_iff R q).mp (hFp.1 q (hGF q hqG)))]
                rw [hR_sum_rk (inter (ins q X) (union (sdiff fullSet F) G))]
                have hi1 : inter (inter (ins q X) (union (sdiff fullSet F) G)) (sdiff fullSet F) = inter X (sdiff fullSet F) := by
                  apply subset_ext; intro z; unfold inter ins union sdiff fullSet
                  by_cases hzq : z = q
                  · subst hzq; simp [hGF z hqG]
                  · cases X z <;> cases F z <;> cases G z <;> simp [hzq]
                have hrF1 : R.rk (inter (inter (ins q X) (union (sdiff fullSet F) G)) F) = 1 := by
                  let W := inter (inter (ins q X) (union (sdiff fullSet F) G)) F
                  have hle := R.rk_mono W F (inter_sub_right _ F)
                  have hge := R.rk_mono (sing q) W (fun z hz => by
                    rw [of_decide_eq_true hz]; unfold W inter ins union; simp [hqG, hGF q hqG])
                  have hr1q := (not_isLoop_iff_rk_one R q).mp ((mem_nonloops_iff R q).mp (hFp.1 q (hGF q hqG)))
                  change R.rk W = 1; omega
                rw [hi1, hrF1]; omega
              have hg3_dc := gCoeff_del_contract MG hqnl hqnc 3
              have hg4_dc := gCoeff_del_contract MG hqnl hqnc 4
              simp only [show 1 ≤ 3 by omega, show 1 ≤ 4 by omega, ↓reduceIte] at hg3_dc hg4_dc
              rw [hMG_del, hMG_con] at hg3_dc hg4_dc
              have hih := ih (erase G q) (sub_trans (erase_sub G q) hGF) (by omega) (by omega)
              have hsub_nat : ((card G - 1 : Nat) : Int) = ((card (erase G q) - 1 : Nat) : Int) + 1 := by omega
              rw [hsub_nat]
              exact ⟨by grind, by grind⟩
        have hMF_eq : restrictSub R (union (sdiff fullSet F) F) = R := by
          apply finMatroid_ext; intro X; rw [restrictSub_rk]
          congr 1; apply subset_ext; intro z; unfold inter union sdiff fullSet; cases X z <;> cases F z <;> rfl
        have hres := hdirect_g (card F) F (sub_refl F) (by omega) (Nat.le_refl _)
        dsimp only at hres; rw [hMF_eq] at hres
        have hV_mac := rank3_coloopless_mac V hV_rk hV_col
        by_cases hVg3 : 0 ≤ V.gCoeff 3
        · have hV_m3 : (V.gCoeff 3).toNat ≤ mac 2 (V.gCoeff 2).toNat :=
            hV_mac.2.2.2 2 (by omega) (by omega)
          have hmul := mul_le_mac3_add_mul (V.gCoeff 2).toNat (V.gCoeff 3).toNat hV_m3 (card F - 1)
          have hR3_nat : (R.gCoeff 3).toNat = (V.gCoeff 3).toNat + (card F - 1) * (V.gCoeff 2).toNat := by
            have h1 := hres.1; have h2 := hV_mac.2.1
            have hm_cast : (((card F - 1) * (V.gCoeff 2).toNat : Nat) : Int) =
                ((card F - 1 : Nat) : Int) * V.gCoeff 2 := by
              rw [Int.natCast_mul]; congr 1; omega
            omega
          have hR4_le : (R.gCoeff 4).toNat ≤ (card F - 1) * (V.gCoeff 3).toNat := by
            have h1 := hres.2; have hV3 := hCoeff_nonneg V 3
            have hm_cast : (((card F - 1) * (V.gCoeff 3).toNat : Nat) : Int) =
                ((card F - 1 : Nat) : Int) * V.gCoeff 3 := by
              rw [Int.natCast_mul]; congr 1; omega
            omega
          rw [hR3_nat]; exact Nat.le_trans hR4_le hmul
        · have hR4_neg : R.gCoeff 4 ≤ 0 := by
            have h1 := hres.2; have hV3 := hCoeff_nonneg V 3
            have hneg : 0 ≤ -V.gCoeff 3 := by omega
            have hprod : 0 ≤ ((card F - 1 : Nat) : Int) * (-V.gCoeff 3) :=
              Int.mul_nonneg (Int.natCast_nonneg _) hneg
            rw [Int.mul_neg] at hprod
            omega
          have hz : (R.gCoeff 4).toNat = 0 := by omega
          rw [hz]; exact Nat.zero_le _
    · -- Case A: R has a coloop e → R.gCoeff 4 ≤ 0!
      have hex_col : ∃ e : Fin n, IsColoop R e := by
        cases h : (List.finRange n).any (fun e => decide (R.rk (erase fullSet e) < R.rank))
        · exfalso; apply hcol; intro e he
          have ht : (List.finRange n).any (fun e => decide (R.rk (erase fullSet e) < R.rank)) = true := by
            rw [List.any_eq_true]; exact ⟨e, List.mem_finRange e, decide_eq_true (show R.rk (erase fullSet e) < R.rank from he)⟩
          rw [h] at ht; exact Bool.noConfusion ht
        · rw [List.any_eq_true] at h; obtain ⟨e, _, he⟩ := h; exact ⟨e, show R.rk (erase fullSet e) < R.rank from of_decide_eq_true he⟩
      obtain ⟨e, he⟩ := hex_col
      have hle := gCoeff_rank_nonpos_of_coloop R he
      rw [hr] at hle
      have hz : (R.gCoeff 4).toNat = 0 := by omega
      rw [hz]; exact Nat.zero_le _

/-- **Lemma 6.2 (Rank-Four `O`-Sequence Lemma)**:
    Every finite matroid `R` of rank 4 with at least 5 parallel classes and `g_3(R) ≥ 0`
    (whether coloopless or with coloops) has top-clipped `g(R)` an `O`-sequence (`IsMacSeq 4`). -/
theorem rank4_mac_lemma {n : Nat} (R : FinMatroid n) (hr : R.rank = 4)
    (hk : 5 ≤ classCount R) (hg3 : 0 ≤ R.gCoeff 3) :
    IsMacSeq 4 (fun j => (R.gCoeff j).toNat) := by
  have hm3 := mac_deg3_of_classes_ge R (by omega) (by omega)
  refine ⟨hm3.2.2.1, fun j hj1 hj4 => ?_⟩
  by_cases hj3 : j < 3
  · exact hm3.2.2.2 j hj1 hj3
  · have hj_eq : j = 3 := by omega
    subst hj_eq
    change (R.gCoeff 4).toNat ≤ mac 3 (R.gCoeff 3).toNat
    exact rank4_quartic R hr hg3

end StanleyRank5.Rank4Lemma
