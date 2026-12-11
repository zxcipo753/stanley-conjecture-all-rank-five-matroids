import StanleyRank5.SpecGate
import StanleyRank5.Macaulay
import StanleyRank5.Colex

namespace StanleyRank5.MatroidBasic

open StanleyRank5.SpecGate
open StanleyRank5.Macaulay
open StanleyRank5.Colex

/-! ## Subset and cardinality toolkit on `Fin n` -/

theorem subset_ext {n : Nat} {A B : Subset n} (h : ∀ x : Fin n, A x = B x) : A = B :=
  funext h

theorem sub_refl {n : Nat} (A : Subset n) : sub A A := fun _ h => h

theorem sub_trans {n : Nat} {A B C : Subset n} (h1 : sub A B) (h2 : sub B C) : sub A C :=
  fun x hx => h2 x (h1 x hx)

theorem sub_antisymm {n : Nat} {A B : Subset n} (h1 : sub A B) (h2 : sub B A) : A = B := by
  apply subset_ext
  intro x
  cases hAx : A x <;> cases hBx : B x
  · rfl
  · exfalso; have := h2 x hBx; rw [hAx] at this; exact Bool.noConfusion this
  · exfalso; have := h1 x hAx; rw [hBx] at this; exact Bool.noConfusion this
  · rfl

theorem sub_empty {n : Nat} (A : Subset n) : sub emptySet A := by
  intro x h; simp [emptySet] at h

theorem sub_full {n : Nat} (A : Subset n) : sub A fullSet := by
  intro _ _; rfl

theorem sub_union_left {n : Nat} (A B : Subset n) : sub A (union A B) := by
  intro x h; simp [union, h]

theorem sub_union_right {n : Nat} (A B : Subset n) : sub B (union A B) := by
  intro x h; simp [union, h]

theorem inter_sub_left {n : Nat} (A B : Subset n) : sub (inter A B) A := by
  intro x h; simp [inter] at h; exact h.1

theorem inter_sub_right {n : Nat} (A B : Subset n) : sub (inter A B) B := by
  intro x h; simp [inter] at h; exact h.2

theorem union_comm {n : Nat} (A B : Subset n) : union A B = union B A := by
  apply subset_ext; intro x; simp [union, Bool.or_comm]

theorem inter_comm {n : Nat} (A B : Subset n) : inter A B = inter B A := by
  apply subset_ext; intro x; simp [inter, Bool.and_comm]

theorem union_assoc {n : Nat} (A B C : Subset n) : union (union A B) C = union A (union B C) := by
  apply subset_ext; intro x; simp [union, Bool.or_assoc]

theorem inter_assoc {n : Nat} (A B C : Subset n) : inter (inter A B) C = inter A (inter B C) := by
  apply subset_ext; intro x; simp [inter, Bool.and_assoc]

theorem union_empty {n : Nat} (A : Subset n) : union A emptySet = A := by
  apply subset_ext; intro x; simp [union, emptySet]

theorem empty_union {n : Nat} (A : Subset n) : union emptySet A = A := by
  apply subset_ext; intro x; simp [union, emptySet]

theorem inter_full {n : Nat} (A : Subset n) : inter A fullSet = A := by
  apply subset_ext; intro x; simp [inter, fullSet]

theorem inter_empty {n : Nat} (A : Subset n) : inter A emptySet = emptySet := by
  apply subset_ext; intro x; simp [inter, emptySet]

theorem compl_compl {n : Nat} (A : Subset n) : compl (compl A) = A := by
  apply subset_ext; intro x; simp [compl]

theorem sub_ins {n : Nat} (e : Fin n) (A : Subset n) : sub A (ins e A) := by
  intro x h; unfold ins; simp [h]

theorem erase_sub {n : Nat} (A : Subset n) (e : Fin n) : sub (erase A e) A := by
  intro x h; simp [erase] at h; exact h.1

theorem ins_eq_self {n : Nat} {e : Fin n} {A : Subset n} (h : A e = true) :
    ins e A = A := by
  apply subset_ext; intro x; unfold ins
  by_cases hx : x = e
  · subst hx; simp [h]
  · simp [hx]

theorem erase_eq_self {n : Nat} {e : Fin n} {A : Subset n} (h : A e = false) :
    erase A e = A := by
  apply subset_ext; intro x; unfold erase
  by_cases hx : x = e
  · subst hx; simp [h]
  · simp [hx]

theorem ins_erase_eq {n : Nat} {e : Fin n} {A : Subset n} (h : A e = true) :
    ins e (erase A e) = A := by
  apply subset_ext; intro x; unfold ins erase
  by_cases hx : x = e
  · subst hx; simp [h]
  · simp [hx]

theorem erase_ins_eq {n : Nat} {e : Fin n} {A : Subset n} (h : A e = false) :
    erase (ins e A) e = A := by
  apply subset_ext; intro x; unfold ins erase
  by_cases hx : x = e
  · subst hx; simp [h]
  · simp [hx]

theorem countP_bool_add {α : Type} (l : List α) (p q : α → Bool) :
    l.countP (fun x => p x || q x) + l.countP (fun x => p x && q x) =
      l.countP p + l.countP q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem countP_compl_add {α : Type} (l : List α) (p : α → Bool) :
    l.countP (fun x => !p x) + l.countP p = l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem countP_mono {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x, x ∈ l → p x = true → q x = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [List.countP_cons]
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · simp; omega
    · have hq : q a = true := h a List.mem_cons_self hp
      simp [hq]; omega

theorem countP_lt_of_witness {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x, x ∈ l → p x = true → q x = true)
    {a : α} (ha : a ∈ l) (hp : p a = false) (hq : q a = true) :
    l.countP p < l.countP q := by
  induction l with
  | nil => simp at ha
  | cons x rest ih =>
    simp only [List.mem_cons] at ha
    simp only [List.countP_cons]
    have hrest : rest.countP p ≤ rest.countP q :=
      countP_mono (fun y hy => h y (List.mem_cons_of_mem x hy))
    rcases ha with rfl | hmem
    · simp [hp, hq]; omega
    · have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy)) hmem
      cases hpx : p x
      · simp; omega
      · have hqx : q x = true := h x List.mem_cons_self hpx
        simp [hqx]; omega

theorem card_empty {n : Nat} : card (emptySet (n := n)) = 0 := by
  unfold card emptySet
  rw [List.countP_eq_zero]
  intro _ _; simp

theorem card_full {n : Nat} : card (fullSet (n := n)) = n := by
  unfold card fullSet
  rw [List.countP_eq_length.mpr (fun _ _ => rfl), List.length_finRange]

theorem card_union_add_card_inter {n : Nat} (A B : Subset n) :
    card (union A B) + card (inter A B) = card A + card B :=
  countP_bool_add (List.finRange n) A B

theorem card_compl {n : Nat} (A : Subset n) : card (compl A) + card A = n := by
  unfold card compl
  rw [countP_compl_add, List.length_finRange]

theorem card_mono {n : Nat} {A B : Subset n} (h : sub A B) : card A ≤ card B :=
  countP_mono (fun x _ hx => h x hx)

theorem card_lt_of_strict_sub {n : Nat} {A B : Subset n} (h : sub A B)
    {e : Fin n} (hAe : A e = false) (hBe : B e = true) : card A < card B :=
  countP_lt_of_witness (fun x _ hx => h x hx) (List.mem_finRange e) hAe hBe

theorem card_sing {n : Nat} (e : Fin n) : card (sing e) = 1 := by
  unfold card sing
  have aux : ∀ l : List (Fin n), l.Nodup →
      l.countP (fun x => decide (x = e)) = if e ∈ l then 1 else 0 := by
    intro l hnd
    induction l with
    | nil => simp
    | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.countP_cons]
      have ih' := ih hnd.2
      by_cases ha : a = e
      · subst ha
        have hnot : a ∉ rest := hnd.1
        simp [hnot] at ih' ⊢
        omega
      · have hmem : (e ∈ a :: rest) ↔ (e ∈ rest) := by simp [List.mem_cons, Ne.symm ha]
        by_cases hr : e ∈ rest
        · have h1 : e ∈ a :: rest := List.mem_cons_of_mem a hr
          simp [ha, hr, h1] at ih' ⊢
          omega
        · have h1 : e ∉ a :: rest := fun hm => hr (hmem.mp hm)
          simp [ha, hr, h1] at ih' ⊢
          omega
  rw [aux (List.finRange n) (List.nodup_finRange n)]
  simp [List.mem_finRange]

theorem card_ins_of_false {n : Nat} {e : Fin n} {A : Subset n} (h : A e = false) :
    card (ins e A) = card A + 1 := by
  have hunion : ins e A = union (sing e) A := rfl
  have hinter : inter (sing e) A = emptySet := by
    apply subset_ext; intro x; unfold inter sing emptySet
    by_cases hx : x = e
    · subst hx; simp [h]
    · simp [hx]
  have hci := card_union_add_card_inter (sing e) A
  rw [← hunion, hinter, card_empty, card_sing] at hci
  omega

theorem card_erase_of_true {n : Nat} {e : Fin n} {A : Subset n} (h : A e = true) :
    card (erase A e) + 1 = card A := by
  have heq : ins e (erase A e) = A := ins_erase_eq h
  have hfalse : erase A e e = false := by simp [erase]
  have h1 := card_ins_of_false hfalse
  rw [heq] at h1
  omega

theorem card_eq_zero_iff {n : Nat} {A : Subset n} : card A = 0 ↔ A = emptySet := by
  constructor
  · intro h
    apply subset_ext
    intro x
    unfold card at h
    rw [List.countP_eq_zero] at h
    have hx := h x (List.mem_finRange x)
    cases hAx : A x
    · rfl
    · exfalso; exact hx hAx
  · rintro rfl; exact card_empty

theorem eq_of_sub_of_card_eq {n : Nat} {A B : Subset n} (hsub : sub A B) (hcard : card A = card B) :
    A = B := by
  apply sub_antisymm hsub
  intro x hBx
  cases hAx : A x
  · exfalso
    have := card_lt_of_strict_sub hsub hAx hBx
    omega
  · rfl

theorem exists_mem_sdiff_of_card_lt {n : Nat} {A B : Subset n} (hlt : card A < card B) :
    ∃ e : Fin n, B e = true ∧ A e = false := by
  have hnot : ¬ (∀ e : Fin n, B e = true → A e = true) := by
    intro hsub
    have := card_mono hsub
    omega
  -- Classical or constructive scan over finRange
  have aux : ∀ l : List (Fin n),
      (∃ e, e ∈ l ∧ B e = true ∧ A e = false) ∨ (∀ e, e ∈ l → B e = true → A e = true) := by
    intro l
    induction l with
    | nil => exact Or.inr (fun _ h => by simp at h)
    | cons a rest ih =>
      rcases ih with ⟨e, he, hBe, hAe⟩ | hall
      · exact Or.inl ⟨e, List.mem_cons_of_mem a he, hBe, hAe⟩
      · cases hBa : B a
        · exact Or.inr (fun x hx hBx => by
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hr
            · rw [hBa] at hBx; exact Bool.noConfusion hBx
            · exact hall x hr hBx)
        · cases hAa : A a
          · exact Or.inl ⟨a, List.mem_cons_self, hBa, hAa⟩
          · exact Or.inr (fun x hx hBx => by
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hr
              · exact hAa
              · exact hall x hr hBx)
  rcases aux (List.finRange n) with ⟨e, _, hBe, hAe⟩ | hall
  · exact ⟨e, hBe, hAe⟩
  · exfalso; exact hnot (fun e => hall e (List.mem_finRange e))

/-! ## Completeness and `Nodup` of `allSubsets n` -/

theorem consSubset_inj {n : Nat} {b1 b2 : Bool} {A1 A2 : Subset n}
    (h : consSubset b1 A1 = consSubset b2 A2) : b1 = b2 ∧ A1 = A2 := by
  constructor
  · have h0 := congrFun h ⟨0, Nat.zero_lt_succ n⟩
    exact h0
  · apply subset_ext
    intro i
    have hi := congrFun h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    exact hi

theorem mem_allSubsets : ∀ {n : Nat} (A : Subset n), A ∈ allSubsets n
  | 0, A => by
    unfold allSubsets
    simp only [List.mem_singleton]
    apply subset_ext; intro i; exact i.elim0
  | n + 1, A => by
    unfold allSubsets
    let tail : Subset n := fun i => A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have htail : tail ∈ allSubsets n := mem_allSubsets tail
    have heq : A = consSubset (A ⟨0, Nat.zero_lt_succ n⟩) tail := by
      apply subset_ext
      intro i
      cases i with
      | mk val hlt =>
        cases val with
        | zero => rfl
        | succ k => rfl
    rw [heq, List.mem_append]
    cases A ⟨0, Nat.zero_lt_succ n⟩
    · exact Or.inl (List.mem_map_of_mem htail)
    · exact Or.inr (List.mem_map_of_mem htail)

theorem allSubsets_nodup : ∀ n : Nat, (allSubsets n).Nodup
  | 0 => List.Pairwise.cons (by simp) List.Pairwise.nil
  | n + 1 => by
    unfold allSubsets
    have ih := allSubsets_nodup n
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_of_inj_on ih (fun _ _ _ _ h => (consSubset_inj h).2)
    · exact nodup_map_of_inj_on ih (fun _ _ _ _ h => (consSubset_inj h).2)
    · intro X hX1 Y hY2 hXY
      subst hXY
      simp only [List.mem_map] at hX1 hY2
      obtain ⟨A, _, rfl⟩ := hX1
      obtain ⟨B, _, hEq⟩ := hY2
      have := (consSubset_inj hEq).1
      exact Bool.noConfusion this

/-! ## Fundamental matroid properties from the 3 rank axioms -/

theorem rk_empty {n : Nat} (M : FinMatroid n) : M.rk emptySet = 0 := by
  have := M.rk_le_card emptySet
  rw [card_empty] at this
  omega

theorem rk_le_rank {n : Nat} (M : FinMatroid n) (A : Subset n) : M.rk A ≤ M.rank :=
  M.rk_mono A fullSet (sub_full A)

theorem rk_sing_le_one {n : Nat} (M : FinMatroid n) (e : Fin n) :
    M.rk (sing e) ≤ 1 := by
  have := M.rk_le_card (sing e)
  rw [card_sing] at this
  exact this

theorem rk_ins_le {n : Nat} (M : FinMatroid n) (e : Fin n) (A : Subset n) :
    M.rk (ins e A) ≤ M.rk A + 1 := by
  have hsub := M.rk_submod (sing e) A
  have hu : union (sing e) A = ins e A := rfl
  rw [hu] at hsub
  have h1 := rk_sing_le_one M e
  omega

theorem isIndep_iff {n : Nat} (M : FinMatroid n) (A : Subset n) :
    M.isIndep A = true ↔ M.rk A = card A := by
  unfold FinMatroid.isIndep
  simp

theorem indep_empty {n : Nat} (M : FinMatroid n) : M.isIndep emptySet = true := by
  rw [isIndep_iff, rk_empty, card_empty]

theorem indep_subset {n : Nat} (M : FinMatroid n) {A B : Subset n}
    (hB : M.isIndep B = true) (hAB : sub A B) : M.isIndep A = true := by
  rw [isIndep_iff] at hB ⊢
  -- Write B = A ∪ (B \ A), use submodularity
  let D := sdiff B A
  have hu : union A D = B := by
    apply subset_ext; intro x; simp only [union, D, sdiff]
    cases hAx : A x <;> cases hBx : B x
    · rfl
    · rfl
    · exfalso; have := hAB x hAx; rw [hBx] at this; exact Bool.noConfusion this
    · rfl
  have hi : inter A D = emptySet := by
    apply subset_ext; intro x; simp only [inter, D, sdiff, emptySet]
    cases A x <;> cases B x <;> rfl
  have hsm := M.rk_submod A D
  rw [hu, hi, rk_empty] at hsm
  have hc := card_union_add_card_inter A D
  rw [hu, hi, card_empty] at hc
  have hleA := M.rk_le_card A
  have hleD := M.rk_le_card D
  omega

theorem rk_union_add_step {n : Nat} (M : FinMatroid n) (A B : Subset n)
    (hstay : ∀ e : Fin n, B e = true → M.rk (ins e A) = M.rk A) :
    M.rk (union A B) = M.rk A := by
  have aux : ∀ k (X : Subset n), card X = k → sub X B → M.rk (union A X) = M.rk A := by
    intro k
    induction k with
    | zero =>
      intro X hk _
      have hX : X = emptySet := card_eq_zero_iff.mp hk
      rw [hX, union_empty]
    | succ k ih =>
      intro X hk hXB
      have hpos : card (emptySet (n := n)) < card X := by rw [card_empty]; omega
      obtain ⟨e, hXe, _⟩ := exists_mem_sdiff_of_card_lt hpos
      let X' := erase X e
      have hcard' : card X' = k := by
        have := card_erase_of_true hXe
        change card (erase X e) = k
        omega
      have hX'B : sub X' B := sub_trans (erase_sub X e) hXB
      have ih' := ih X' hcard' hX'B
      have hBe : B e = true := hXB e hXe
      have he_eq : M.rk (ins e A) = M.rk A := hstay e hBe
      have hsm := M.rk_submod (ins e A) (union A X')
      have hunion : union (ins e A) (union A X') = union A X := by
        apply subset_ext; intro y; simp only [union, ins, X', erase]
        by_cases hye : y = e
        · subst hye; simp [hXe]
        · simp [hye]
      have hinter : sub A (inter (ins e A) (union A X')) := by
        intro y hy; simp only [inter, ins, union]; simp [hy]
      have hmono1 : M.rk A ≤ M.rk (inter (ins e A) (union A X')) := M.rk_mono _ _ hinter
      have hmono2 : M.rk A ≤ M.rk (union A X) := M.rk_mono _ _ (sub_union_left A X)
      rw [hunion, he_eq, ih'] at hsm
      omega
  exact aux (card B) B rfl (sub_refl B)

/-- Augmentation (exchange) property: if `rk A < rk B`, there exists `e ∈ B \ A`
    with `rk (ins e A) = rk A + 1`. -/
theorem rk_augment {n : Nat} (M : FinMatroid n) {A B : Subset n} (hlt : M.rk A < M.rk B) :
    ∃ e : Fin n, B e = true ∧ A e = false ∧ M.rk (ins e A) = M.rk A + 1 := by
  have aux : ∀ l : List (Fin n),
      (∃ e, e ∈ l ∧ B e = true ∧ A e = false ∧ M.rk (ins e A) = M.rk A + 1) ∨
      (∀ e, e ∈ l → B e = true → M.rk (ins e A) = M.rk A) := by
    intro l
    induction l with
    | nil => exact Or.inr (fun _ h => by simp at h)
    | cons x rest ih =>
      rcases ih with ⟨e, he, hBe, hAe, hrk⟩ | hall
      · exact Or.inl ⟨e, List.mem_cons_of_mem x he, hBe, hAe, hrk⟩
      · cases hBx : B x
        · exact Or.inr (fun y hy hBy => by
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hr
            · rw [hBx] at hBy; exact Bool.noConfusion hBy
            · exact hall y hr hBy)
        · cases hAx : A x
          · have hge : M.rk A ≤ M.rk (ins x A) := M.rk_mono A (ins x A) (sub_ins x A)
            have hle : M.rk (ins x A) ≤ M.rk A + 1 := rk_ins_le M x A
            by_cases heq : M.rk (ins x A) = M.rk A
            · exact Or.inr (fun y hy hBy => by
                simp only [List.mem_cons] at hy
                rcases hy with rfl | hr
                · exact heq
                · exact hall y hr hBy)
            · exact Or.inl ⟨x, List.mem_cons_self, hBx, hAx, by omega⟩
          · exact Or.inr (fun y hy hBy => by
              simp only [List.mem_cons] at hy
              rcases hy with rfl | hr
              · rw [ins_eq_self hAx]
              · exact hall y hr hBy)
  rcases aux (List.finRange n) with ⟨e, _, hBe, hAe, hrk⟩ | hall
  · exact ⟨e, hBe, hAe, hrk⟩
  · exfalso
    have hu := rk_union_add_step M A B (fun e hBe => hall e (List.mem_finRange e) hBe)
    have hmono := M.rk_mono B (union A B) (sub_union_right A B)
    omega

/-- Independent set augmentation: if `I, J` are independent and `|I| < |J|`,
    some `e ∈ J \ I` keeps `I ∪ {e}` independent. -/
theorem indep_exchange {n : Nat} (M : FinMatroid n) {I J : Subset n}
    (hI : M.isIndep I = true) (hJ : M.isIndep J = true) (hlt : card I < card J) :
    ∃ e : Fin n, J e = true ∧ I e = false ∧ M.isIndep (ins e I) = true := by
  rw [isIndep_iff] at hI hJ
  obtain ⟨e, hJe, hIe, hrk⟩ := rk_augment M (A := I) (B := J) (by omega)
  refine ⟨e, hJe, hIe, ?_⟩
  rw [isIndep_iff, card_ins_of_false hIe, hrk, hI]

/-- Every subset `A` contains an independent subset `I ⊆ A` with `|I| = rk A`,
    extending any given independent `I0 ⊆ A`. -/
theorem exists_basis_of_subset {n : Nat} (M : FinMatroid n) (A : Subset n)
    {I0 : Subset n} (hI0_sub : sub I0 A) (hI0_ind : M.isIndep I0 = true) :
    ∃ I : Subset n, sub I0 I ∧ sub I A ∧ M.isIndep I = true ∧ card I = M.rk A := by
  have haux : ∀ gap (I : Subset n), M.rk A - card I = gap →
      sub I A → M.isIndep I = true →
      ∃ B : Subset n, sub I B ∧ sub B A ∧ M.isIndep B = true ∧ card B = M.rk A := by
    intro gap
    induction gap with
    | zero =>
      intro I hgap hIA hIind
      have hle : card I ≤ M.rk A := by
        rw [isIndep_iff] at hIind
        have := M.rk_mono I A hIA
        omega
      exact ⟨I, sub_refl I, hIA, hIind, by omega⟩
    | succ gap ih =>
      intro I hgap hIA hIind
      have hrkI : M.rk I = card I := (isIndep_iff M I).mp hIind
      have hlt : M.rk I < M.rk A := by omega
      obtain ⟨e, hAe, hIe, hrk_ins⟩ := rk_augment M hlt
      have hins_sub : sub (ins e I) A := by
        intro x hx; unfold ins at hx
        by_cases hxe : x = e
        · subst hxe; exact hAe
        · simp [hxe] at hx; exact hIA x hx
      have hins_ind : M.isIndep (ins e I) = true := by
        rw [isIndep_iff, card_ins_of_false hIe, hrk_ins, hrkI]
      have hgap' : M.rk A - card (ins e I) = gap := by
        rw [card_ins_of_false hIe]; omega
      obtain ⟨B, hIB, hBA, hBind, hBcard⟩ := ih (ins e I) hgap' hins_sub hins_ind
      exact ⟨B, sub_trans (sub_ins e I) hIB, hBA, hBind, hBcard⟩
  exact haux (M.rk A - card I0) I0 rfl hI0_sub hI0_ind

/-- Basis predicate. -/
def IsBasis {n : Nat} (M : FinMatroid n) (B : Subset n) : Prop :=
  M.isIndep B = true ∧ card B = M.rank

theorem exists_basis_extending {n : Nat} (M : FinMatroid n) {I : Subset n}
    (hI : M.isIndep I = true) : ∃ B : Subset n, sub I B ∧ IsBasis M B := by
  obtain ⟨B, hIB, _, hBind, hBcard⟩ := exists_basis_of_subset M fullSet (sub_full I) hI
  exact ⟨B, hIB, hBind, hBcard⟩

theorem exists_basis {n : Nat} (M : FinMatroid n) : ∃ B : Subset n, IsBasis M B := by
  obtain ⟨B, _, hB⟩ := exists_basis_extending M (indep_empty M)
  exact ⟨B, hB⟩

/-! ## Closure, flats, circuits, loops, coloops, simple, cogirth -/

def cl {n : Nat} (M : FinMatroid n) (A : Subset n) : Subset n :=
  fun x => decide (M.rk (ins x A) = M.rk A)

theorem sub_cl {n : Nat} (M : FinMatroid n) (A : Subset n) : sub A (cl M A) := by
  intro x hAx
  unfold cl
  rw [ins_eq_self hAx]
  simp

theorem rk_cl {n : Nat} (M : FinMatroid n) (A : Subset n) : M.rk (cl M A) = M.rk A := by
  have hu : union A (cl M A) = cl M A := by
    apply subset_ext; intro x; unfold union
    cases hAx : A x
    · simp
    · have := sub_cl M A x hAx; simp [this]
  rw [← hu]
  apply rk_union_add_step M A (cl M A)
  intro e he
  unfold cl at he
  exact of_decide_eq_true he

theorem cl_mono {n : Nat} (M : FinMatroid n) {A B : Subset n} (hAB : sub A B) :
    sub (cl M A) (cl M B) := by
  intro x hx
  unfold cl at hx ⊢
  have hxe : M.rk (ins x A) = M.rk A := of_decide_eq_true hx
  have hsm := M.rk_submod (ins x A) B
  have hu : union (ins x A) B = ins x B := by
    apply subset_ext; intro y; simp only [union, ins]
    by_cases hye : y = x
    · subst hye; simp
    · simp only [hye, decide_false, Bool.false_or]
      cases hAy : A y
      · simp
      · simp [hAB y hAy]
  have hi : sub A (inter (ins x A) B) := by
    intro y hy; simp only [inter, ins]; simp [hy, hAB y hy]
  have hmono1 := M.rk_mono A _ hi
  have hmono2 := M.rk_mono B (ins x B) (sub_ins x B)
  rw [hu, hxe] at hsm
  have : M.rk (ins x B) = M.rk B := by omega
  simp [this]

theorem cl_idem {n : Nat} (M : FinMatroid n) (A : Subset n) : cl M (cl M A) = cl M A := by
  apply sub_antisymm
  · intro x hx
    unfold cl at hx ⊢
    have h1 : M.rk (ins x (cl M A)) = M.rk (cl M A) := of_decide_eq_true hx
    rw [rk_cl] at h1
    have hle1 : M.rk A ≤ M.rk (ins x A) := M.rk_mono A (ins x A) (sub_ins x A)
    have hle2 : M.rk (ins x A) ≤ M.rk (ins x (cl M A)) := by
      apply M.rk_mono
      intro y hy; unfold ins at hy ⊢
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx] at hy ⊢; exact sub_cl M A y hy
    have : M.rk (ins x A) = M.rk A := by omega
    simp [this]
  · exact sub_cl M (cl M A)

theorem maclane_steinitz {n : Nat} (M : FinMatroid n) (A : Subset n) (x y : Fin n)
    (hyA : cl M A y = false) (hy : cl M (ins x A) y = true) :
    cl M (ins y A) x = true := by
  unfold cl at hyA hy ⊢
  have h1 : M.rk (ins y A) ≠ M.rk A := of_decide_eq_false hyA
  have h2 : M.rk (ins y (ins x A)) = M.rk (ins x A) := of_decide_eq_true hy
  have hcomm : ins y (ins x A) = ins x (ins y A) := by
    apply subset_ext; intro z; simp only [ins]; cases decide (z = y) <;> cases decide (z = x) <;> rfl
  have hle1 := rk_ins_le M y A
  have hge1 := M.rk_mono A (ins y A) (sub_ins y A)
  have hle2 := rk_ins_le M x A
  have hge2 := M.rk_mono (ins y A) (ins x (ins y A)) (sub_ins x (ins y A))
  rw [hcomm] at h2
  have : M.rk (ins x (ins y A)) = M.rk (ins y A) := by omega
  simp [this]

def IsFlat {n : Nat} (M : FinMatroid n) (F : Subset n) : Prop :=
  cl M F = F

def IsHyperplane {n : Nat} (M : FinMatroid n) (H : Subset n) : Prop :=
  IsFlat M H ∧ M.rk H + 1 = M.rank

def IsCircuit {n : Nat} (M : FinMatroid n) (C : Subset n) : Prop :=
  M.isIndep C = false ∧ ∀ x : Fin n, C x = true → M.isIndep (erase C x) = true

def IsLoop {n : Nat} (M : FinMatroid n) (e : Fin n) : Prop :=
  M.rk (sing e) = 0

def IsColoop {n : Nat} (M : FinMatroid n) (e : Fin n) : Prop :=
  M.rk (erase fullSet e) < M.rank

def IsColoopless {n : Nat} (M : FinMatroid n) : Prop :=
  ∀ e : Fin n, ¬ IsColoop M e

def IsSimple {n : Nat} (M : FinMatroid n) : Prop :=
  (∀ e : Fin n, ¬ IsLoop M e) ∧
  (∀ e f : Fin n, e ≠ f → M.rk (union (sing e) (sing f)) = 2)

/-- Parallel-free (allowing loops): every pair of distinct nonloops has rank 2. -/
def IsParallelFree {n : Nat} (M : FinMatroid n) : Prop :=
  ∀ e f : Fin n, ¬ IsLoop M e → ¬ IsLoop M f → e ≠ f →
    M.rk (union (sing e) (sing f)) = 2

/-- Cogirth at least `k`: deleting fewer than `k` elements preserves rank. -/
def CogirthGe {n : Nat} (M : FinMatroid n) (k : Nat) : Prop :=
  ∀ S : Subset n, card S < k → M.rk (compl S) = M.rank

theorem circuit_nonempty {n : Nat} {M : FinMatroid n} {C : Subset n} (hC : IsCircuit M C) :
    0 < card C := by
  rcases Nat.eq_zero_or_pos (card C) with h0 | hpos
  · exfalso
    have hCe := card_eq_zero_iff.mp h0
    have hind := indep_empty M
    rw [← hCe, hC.1] at hind
    exact Bool.noConfusion hind
  · exact hpos

theorem circuit_rk {n : Nat} {M : FinMatroid n} {C : Subset n} (hC : IsCircuit M C) :
    M.rk C + 1 = card C := by
  have hpos := circuit_nonempty hC
  obtain ⟨e, hCe, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := C) (by rw [card_empty]; exact hpos)
  have hind := (isIndep_iff M (erase C e)).mp (hC.2 e hCe)
  have hnot : M.rk C ≠ card C := by
    intro heq
    have := (isIndep_iff M C).mpr heq
    rw [hC.1] at this; exact Bool.noConfusion this
  have hle := M.rk_le_card C
  have hmono := M.rk_mono (erase C e) C (erase_sub C e)
  have hcard := card_erase_of_true hCe
  omega

/-- Every dependent set contains a circuit. -/
theorem exists_circuit_sub {n : Nat} (M : FinMatroid n) {D : Subset n}
    (hD : M.isIndep D = false) : ∃ C : Subset n, sub C D ∧ IsCircuit M C := by
  have aux : ∀ k (X : Subset n), card X = k → M.isIndep X = false →
      ∃ C : Subset n, sub C X ∧ IsCircuit M C := by
    intro k
    induction k with
    | zero =>
      intro X hk hX
      have hXe := card_eq_zero_iff.mp hk
      rw [hXe, indep_empty] at hX
      exact Bool.noConfusion hX
    | succ k ih =>
      intro X hk hX
      -- Check if removing any element leaves a dependent set
      have hscan : ∀ l : List (Fin n),
          (∃ e, e ∈ l ∧ X e = true ∧ M.isIndep (erase X e) = false) ∨
          (∀ e, e ∈ l → X e = true → M.isIndep (erase X e) = true) := by
        intro l
        induction l with
        | nil => exact Or.inr (fun _ h => by simp at h)
        | cons a rest ihr =>
          rcases ihr with ⟨e, he, hXe, hdep⟩ | hall
          · exact Or.inl ⟨e, List.mem_cons_of_mem a he, hXe, hdep⟩
          · cases hXa : X a
            · exact Or.inr (fun y hy hXy => by
                simp only [List.mem_cons] at hy
                rcases hy with rfl | hr
                · rw [hXa] at hXy; exact Bool.noConfusion hXy
                · exact hall y hr hXy)
            · cases hind : M.isIndep (erase X a)
              · exact Or.inl ⟨a, List.mem_cons_self, hXa, hind⟩
              · exact Or.inr (fun y hy hXy => by
                  simp only [List.mem_cons] at hy
                  rcases hy with rfl | hr
                  · exact hind
                  · exact hall y hr hXy)
      rcases hscan (List.finRange n) with ⟨e, _, hXe, hdep⟩ | hall
      · have hcard' : card (erase X e) = k := by have := card_erase_of_true hXe; omega
        obtain ⟨C, hCX', hC⟩ := ih (erase X e) hcard' hdep
        exact ⟨C, sub_trans hCX' (erase_sub X e), hC⟩
      · exact ⟨X, sub_refl X, hX, fun e hXe => hall e (List.mem_finRange e) hXe⟩
  exact aux (card D) D rfl hD

/-- Circuit elimination (weak): two distinct circuits meeting at `e` contain a circuit in `(C1 ∪ C2) \ {e}`. -/
theorem circuit_elim {n : Nat} (M : FinMatroid n) {C1 C2 : Subset n} {e : Fin n}
    (hC1 : IsCircuit M C1) (hC2 : IsCircuit M C2) (hne : C1 ≠ C2)
    (he1 : C1 e = true) (_he2 : C2 e = true) :
    ∃ C3 : Subset n, sub C3 (erase (union C1 C2) e) ∧ IsCircuit M C3 := by
  have hdep : M.isIndep (erase (union C1 C2) e) = false := by
    cases h : M.isIndep (erase (union C1 C2) e)
    · rfl
    · exfalso
      have hind := (isIndep_iff M _).mp h
      have hcard_er : card (erase (union C1 C2) e) + 1 = card (union C1 C2) :=
        card_erase_of_true (by simp [union, he1])
      have hmono_u : M.rk (erase (union C1 C2) e) ≤ M.rk (union C1 C2) :=
        M.rk_mono _ _ (erase_sub _ e)
      have hsm := M.rk_submod C1 C2
      have hrk1 := circuit_rk hC1
      have hrk2 := circuit_rk hC2
      have hci := card_union_add_card_inter C1 C2
      -- C1 ∩ C2 is a proper subset of C1 (or C2), hence independent!
      have hinter_ind : M.isIndep (inter C1 C2) = true := by
        -- Since C1 ≠ C2, either some x ∈ C1 \ C2 or some x ∈ C2 \ C1
        by_cases hsub1 : sub C1 C2
        · -- Then C1 ⊆ C2; since C1 ≠ C2, some y ∈ C2 \ C1, so C1 ⊆ C2 \ {y} which is indep, contradiction!
          have hlt : card C1 < card C2 := by
            rcases Nat.lt_or_eq_of_le (card_mono hsub1) with hlt | heq
            · exact hlt
            · exfalso; exact hne (eq_of_sub_of_card_eq hsub1 heq)
          obtain ⟨y, hC2y, hC1y⟩ := exists_mem_sdiff_of_card_lt hlt
          have hsub' : sub C1 (erase C2 y) := by
            intro z hz; unfold erase
            have hze : z ≠ y := by intro heq; subst heq; rw [hC1y] at hz; exact Bool.noConfusion hz
            simp [hsub1 z hz, hze]
          have := indep_subset M (hC2.2 y hC2y) hsub'
          rw [hC1.1] at this; exact Bool.noConfusion this
        · -- Some y ∈ C1 \ C2; then inter C1 C2 ⊆ erase C1 y, which is indep!
          have hnot_all : ¬ (∀ y : Fin n, C1 y = true → C2 y = true) := hsub1
          have hex : ∃ y : Fin n, C1 y = true ∧ C2 y = false := by
            have aux : ∀ l : List (Fin n),
                (∃ y, y ∈ l ∧ C1 y = true ∧ C2 y = false) ∨
                (∀ y, y ∈ l → C1 y = true → C2 y = true) := by
              intro l
              induction l with
              | nil => exact Or.inr (fun _ h => by simp at h)
              | cons a rest ihr =>
                rcases ihr with ⟨y, hy, h1, h2⟩ | hall
                · exact Or.inl ⟨y, List.mem_cons_of_mem a hy, h1, h2⟩
                · cases h1a : C1 a
                  · exact Or.inr (fun z hz h1z => by
                      simp only [List.mem_cons] at hz
                      rcases hz with rfl | hr
                      · rw [h1a] at h1z; exact Bool.noConfusion h1z
                      · exact hall z hr h1z)
                  · cases h2a : C2 a
                    · exact Or.inl ⟨a, List.mem_cons_self, h1a, h2a⟩
                    · exact Or.inr (fun z hz h1z => by
                        simp only [List.mem_cons] at hz
                        rcases hz with rfl | hr
                        · exact h2a
                        · exact hall z hr h1z)
            rcases aux (List.finRange n) with ⟨y, _, h1, h2⟩ | hall
            · exact ⟨y, h1, h2⟩
            · exfalso; exact hnot_all (fun y => hall y (List.mem_finRange y))
          obtain ⟨y, h1y, h2y⟩ := hex
          have hsub' : sub (inter C1 C2) (erase C1 y) := by
            intro z hz; unfold inter at hz; unfold erase
            have h1z : C1 z = true := (Bool.and_eq_true _ _).mp hz |>.1
            have h2z : C2 z = true := (Bool.and_eq_true _ _).mp hz |>.2
            have hne' : z ≠ y := by intro heq; subst heq; rw [h2y] at h2z; exact Bool.noConfusion h2z
            simp [h1z, hne']
          exact indep_subset M (hC1.2 y h1y) hsub'
      have hrk_int := (isIndep_iff M _).mp hinter_ind
      omega
  exact exists_circuit_sub M hdep

/-- Unique fundamental circuit in `ins e I` when `I` is independent and `ins e I` is dependent. -/
theorem fundamental_circuit {n : Nat} (M : FinMatroid n) {I : Subset n} {e : Fin n}
    (hI : M.isIndep I = true) (hdep : M.isIndep (ins e I) = false) :
    ∃ C : Subset n, sub C (ins e I) ∧ IsCircuit M C ∧ C e = true ∧
      ∀ C' : Subset n, sub C' (ins e I) → IsCircuit M C' → C' = C := by
  obtain ⟨C, hCsub, hC⟩ := exists_circuit_sub M hdep
  have hCe : C e = true := by
    cases h : C e
    · exfalso
      have hCI : sub C I := by
        intro x hx
        have h1 := hCsub x hx
        unfold ins at h1
        by_cases hxe : x = e
        · subst hxe; rw [h] at hx; exact Bool.noConfusion hx
        · simp [hxe] at h1; exact h1
      have := indep_subset M hI hCI
      rw [hC.1] at this; exact Bool.noConfusion this
    · rfl
  refine ⟨C, hCsub, hC, hCe, ?_⟩
  intro C' hC'sub hC'
  have hC'e : C' e = true := by
    cases h : C' e
    · exfalso
      have hCI : sub C' I := by
        intro x hx
        have h1 := hC'sub x hx
        unfold ins at h1
        by_cases hxe : x = e
        · subst hxe; rw [h] at hx; exact Bool.noConfusion hx
        · simp [hxe] at h1; exact h1
      have := indep_subset M hI hCI
      rw [hC'.1] at this; exact Bool.noConfusion this
    · rfl
  by_cases heq : C' = C
  · exact heq
  · exfalso
    obtain ⟨C3, hC3sub, hC3⟩ := circuit_elim M hC' hC heq hC'e hCe
    have hC3I : sub C3 I := by
      intro x hx
      have h1 := hC3sub x hx
      unfold erase union at h1
      have hne : x ≠ e := by
        have := (Bool.and_eq_true _ _).mp h1 |>.2
        intro hxe; subst hxe; simp at this
      have hor := (Bool.and_eq_true _ _).mp h1 |>.1
      rcases (Bool.or_eq_true _ _).mp hor with hC'x | hCx
      · have := hC'sub x hC'x; unfold ins at this; simp [hne] at this; exact this
      · have := hCsub x hCx; unfold ins at this; simp [hne] at this; exact this
    have := indep_subset M hI hC3I
    rw [hC3.1] at this; exact Bool.noConfusion this

/-! ## Minor constructors on `Fin n` (keeping deleted/contracted elements as loops) -/

/-- Restriction `M | A` on `Fin n` (elements outside `A` become loops). -/
def restrictSub {n : Nat} (M : FinMatroid n) (A : Subset n) : FinMatroid n where
  rk B := M.rk (inter B A)
  rk_le_card B := Nat.le_trans (M.rk_le_card (inter B A)) (card_mono (inter_sub_left B A))
  rk_mono B1 B2 h := M.rk_mono _ _ (fun x hx => by
    unfold inter at hx ⊢
    have := (Bool.and_eq_true _ _).mp hx
    simp [h x this.1, this.2])
  rk_submod B1 B2 := by
    have hu : inter (union B1 B2) A = union (inter B1 A) (inter B2 A) := by
      apply subset_ext; intro x; simp only [inter, union]; cases B1 x <;> cases B2 x <;> cases A x <;> rfl
    have hi : inter (inter B1 B2) A = inter (inter B1 A) (inter B2 A) := by
      apply subset_ext; intro x; simp only [inter]; cases B1 x <;> cases B2 x <;> cases A x <;> rfl
    rw [hu, hi]
    exact M.rk_submod (inter B1 A) (inter B2 A)

/-- Deletion `M \ X` on `Fin n` (`X` becomes loops). -/
def deleteSub {n : Nat} (M : FinMatroid n) (X : Subset n) : FinMatroid n :=
  restrictSub M (compl X)

/-- Single-element deletion `M \ e` on `Fin n`. -/
def deleteElem {n : Nat} (M : FinMatroid n) (e : Fin n) : FinMatroid n :=
  deleteSub M (sing e)

/-- Contraction `M / X` on `Fin n` (`X` becomes loops). -/
def contractSub {n : Nat} (M : FinMatroid n) (X : Subset n) : FinMatroid n where
  rk B := M.rk (union B X) - M.rk X
  rk_le_card B := by
    have hsm := M.rk_submod B X
    have hle := M.rk_le_card B
    omega
  rk_mono B1 B2 h := by
    have hm := M.rk_mono (union B1 X) (union B2 X) (fun x hx => by
      unfold union at hx ⊢
      rcases (Bool.or_eq_true _ _).mp hx with h1 | h2
      · simp [h x h1]
      · simp [h2])
    omega
  rk_submod B1 B2 := by
    have hu : union (union B1 B2) X = union (union B1 X) (union B2 X) := by
      apply subset_ext; intro x; simp only [union]; cases B1 x <;> cases B2 x <;> cases X x <;> rfl
    have hi : union (inter B1 B2) X = inter (union B1 X) (union B2 X) := by
      apply subset_ext; intro x; simp only [union, inter]; cases B1 x <;> cases B2 x <;> cases X x <;> rfl
    have hsm := M.rk_submod (union B1 X) (union B2 X)
    have h1 := M.rk_mono X (union B1 X) (sub_union_right B1 X)
    have h2 := M.rk_mono X (union B2 X) (sub_union_right B2 X)
    have h3 := M.rk_mono X (union (union B1 X) (union B2 X))
      (sub_trans (sub_union_right B1 X) (sub_union_left _ _))
    have h4 := M.rk_mono X (inter (union B1 X) (union B2 X))
      (fun x hx => by simp [inter, union, hx])
    rw [hu, hi]
    omega

/-- Single-element contraction `M / e` on `Fin n`. -/
def contractElem {n : Nat} (M : FinMatroid n) (e : Fin n) : FinMatroid n :=
  contractSub M (sing e)

/-- Dual matroid `M*` on `Fin n`. -/
def dual {n : Nat} (M : FinMatroid n) : FinMatroid n where
  rk B := card B + M.rk (compl B) - M.rank
  rk_le_card B := by
    have := rk_le_rank M (compl B)
    omega
  rk_mono B1 B2 h := by
    have hc1 := card_compl B1
    have hc2 := card_compl B2
    have hsub : sub (compl B2) (compl B1) := by
      intro x hx; unfold compl at hx ⊢
      cases h1 : B1 x
      · rfl
      · have h2 := h x h1; rw [h2] at hx; exact Bool.noConfusion hx
    have hsm := M.rk_submod (compl B2) (sdiff B2 B1)
    have hu : union (compl B2) (sdiff B2 B1) = compl B1 := by
      apply subset_ext; intro x; simp only [union, compl, sdiff]
      cases h1 : B1 x <;> cases h2 : B2 x
      · rfl
      · rfl
      · exfalso; have := h x h1; rw [h2] at this; exact Bool.noConfusion this
      · rfl
    have hi : inter (compl B2) (sdiff B2 B1) = emptySet := by
      apply subset_ext; intro x; simp only [inter, compl, sdiff, emptySet]
      cases B1 x <;> cases B2 x <;> rfl
    have hci := card_union_add_card_inter (compl B2) (sdiff B2 B1)
    rw [hu, hi, card_empty] at hci
    rw [hu, hi, rk_empty] at hsm
    have hleD := M.rk_le_card (sdiff B2 B1)
    have hge1 : M.rank ≤ card B1 + M.rk (compl B1) := by
      have hsm0 := M.rk_submod B1 (compl B1)
      have hu0 : union B1 (compl B1) = fullSet := by
        apply subset_ext; intro x; simp only [union, compl, fullSet]; cases B1 x <;> rfl
      have hi0 : inter B1 (compl B1) = emptySet := by
        apply subset_ext; intro x; simp only [inter, compl, emptySet]; cases B1 x <;> rfl
      rw [hu0, hi0, rk_empty] at hsm0
      have := M.rk_le_card B1
      unfold FinMatroid.rank
      omega
    omega
  rk_submod B1 B2 := by
    have hc := card_union_add_card_inter B1 B2
    have hcu : compl (union B1 B2) = inter (compl B1) (compl B2) := by
      apply subset_ext; intro x; simp only [compl, union, inter]; cases B1 x <;> cases B2 x <;> rfl
    have hci : compl (inter B1 B2) = union (compl B1) (compl B2) := by
      apply subset_ext; intro x; simp only [compl, union, inter]; cases B1 x <;> cases B2 x <;> rfl
    have hsm := M.rk_submod (compl B1) (compl B2)
    have hge : ∀ B : Subset n, M.rank ≤ card B + M.rk (compl B) := by
      intro B
      have hsm0 := M.rk_submod B (compl B)
      have hu0 : union B (compl B) = fullSet := by
        apply subset_ext; intro x; simp only [union, compl, fullSet]; cases B x <;> rfl
      have hi0 : inter B (compl B) = emptySet := by
        apply subset_ext; intro x; simp only [inter, compl, emptySet]; cases B x <;> rfl
      rw [hu0, hi0, rk_empty] at hsm0
      have := M.rk_le_card B
      unfold FinMatroid.rank
      omega
    have g1 := hge B1
    have g2 := hge B2
    have g3 := hge (union B1 B2)
    have g4 := hge (inter B1 B2)
    rw [hcu] at g3 ⊢
    rw [hci] at g4 ⊢
    omega

/-- Image of a subset under a function `f : Fin m → Fin n`. -/
def imgSubset {m n : Nat} (f : Fin m → Fin n) (A : Subset m) : Subset n :=
  fun y => (List.finRange m).any (fun x => A x && decide (f x = y))

theorem imgSubset_union {m n : Nat} (f : Fin m → Fin n) (A B : Subset m) :
    imgSubset f (union A B) = union (imgSubset f A) (imgSubset f B) := by
  apply subset_ext; intro y; unfold imgSubset union
  have aux : ∀ l : List (Fin m),
      l.any (fun x => (A x || B x) && decide (f x = y)) =
        (l.any (fun x => A x && decide (f x = y)) || l.any (fun x => B x && decide (f x = y))) := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.any_cons]
      rw [ih]
      cases A a <;> cases B a <;> cases decide (f a = y) <;> cases rest.any (fun x => A x && decide (f x = y)) <;> cases rest.any (fun x => B x && decide (f x = y)) <;> rfl
  exact aux (List.finRange m)

theorem imgSubset_inter_sub {m n : Nat} (f : Fin m → Fin n) (A B : Subset m) :
    sub (imgSubset f (inter A B)) (inter (imgSubset f A) (imgSubset f B)) := by
  intro y hy
  unfold imgSubset inter at hy ⊢
  rw [List.any_eq_true] at hy
  obtain ⟨x, hx, hcond⟩ := hy
  have h1 := (Bool.and_eq_true _ _).mp hcond
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true]
  exact ⟨⟨x, hx, by simp [h2.1, h1.2]⟩, ⟨x, hx, by simp [h2.2, h1.2]⟩⟩

theorem card_imgSubset_le {m n : Nat} (f : Fin m → Fin n) (A : Subset m) :
    card (imgSubset f A) ≤ card A := by
  have aux : ∀ k (X : Subset m), card X = k → card (imgSubset f X) ≤ k := by
    intro k
    induction k with
    | zero =>
      intro X hk
      have hX := card_eq_zero_iff.mp hk
      have hi : imgSubset f X = emptySet := by
        apply subset_ext; intro y; unfold imgSubset emptySet; rw [hX]
        have : ∀ l : List (Fin m), l.any (fun x => emptySet x && decide (f x = y)) = false := by
          intro l; induction l with | nil => rfl | cons _ _ _ => simp [emptySet]
        exact this (List.finRange m)
      rw [hi, card_empty]; exact Nat.le_refl 0
    | succ k ih =>
      intro X hk
      have hpos : card (emptySet (n := m)) < card X := by rw [card_empty]; omega
      obtain ⟨e, hXe, _⟩ := exists_mem_sdiff_of_card_lt hpos
      have hcard' : card (erase X e) = k := by have := card_erase_of_true hXe; omega
      have ih' := ih (erase X e) hcard'
      have hsub : sub (imgSubset f X) (ins (f e) (imgSubset f (erase X e))) := by
        intro y hy
        unfold imgSubset at hy
        rw [List.any_eq_true] at hy
        obtain ⟨x, hx, hc⟩ := hy
        have h1 := (Bool.and_eq_true _ _).mp hc
        have hfy : f x = y := of_decide_eq_true h1.2
        unfold ins
        by_cases hxe : x = e
        · subst hxe; subst hfy; simp
        · rw [Bool.or_eq_true]; right
          unfold imgSubset; rw [List.any_eq_true]
          exact ⟨x, hx, by unfold erase; simp [h1.1, hxe, hfy]⟩
      have h1 := card_mono hsub
      have h2 : card (ins (f e) (imgSubset f (erase X e))) ≤ card (imgSubset f (erase X e)) + 1 := by
        cases hfe : imgSubset f (erase X e) (f e)
        · rw [card_ins_of_false hfe]; exact Nat.le_refl _
        · rw [ins_eq_self hfe]; omega
      omega
  exact aux (card A) A rfl

/-- Pullback / reindexing of a matroid along ANY map `f : Fin m → Fin n`
    (works for injective restrictions, parallel extensions, and isomorphisms!). -/
def pullback {m n : Nat} (f : Fin m → Fin n) (M : FinMatroid n) : FinMatroid m where
  rk A := M.rk (imgSubset f A)
  rk_le_card A := Nat.le_trans (M.rk_le_card (imgSubset f A)) (card_imgSubset_le f A)
  rk_mono A B h := M.rk_mono _ _ (fun y hy => by
    unfold imgSubset at hy ⊢
    rw [List.any_eq_true] at hy ⊢
    obtain ⟨x, hx, hc⟩ := hy
    have h1 := (Bool.and_eq_true _ _).mp hc
    exact ⟨x, hx, by simp [h x h1.1, h1.2]⟩)
  rk_submod A B := by
    rw [imgSubset_union]
    have hm := M.rk_mono _ _ (imgSubset_inter_sub f A B)
    have hsm := M.rk_submod (imgSubset f A) (imgSubset f B)
    omega

end StanleyRank5.MatroidBasic
