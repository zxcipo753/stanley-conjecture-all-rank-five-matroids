import StanleyRank5.SpecGate
import StanleyRank5.Macaulay
import StanleyRank5.Colex
import StanleyRank5.MatroidBasic

namespace StanleyRank5.NestedColex

open StanleyRank5.SpecGate
open StanleyRank5.Macaulay
open StanleyRank5.Colex
open StanleyRank5.MatroidBasic

/-! ## General List counting / Int sum helpers (zero Mathlib) -/

def sumNat (l : List Nat) : Nat := l.foldl (· + ·) 0

def sumInt (l : List Int) : Int := l.foldl (· + ·) 0

theorem foldl_add_nat_shift (l : List Nat) (init : Nat) :
    l.foldl (· + ·) init = init + sumNat l := by
  unfold sumNat
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + a), ih a]
    omega

theorem foldl_add_int_shift (l : List Int) (init : Int) :
    l.foldl (· + ·) init = init + sumInt l := by
  unfold sumInt
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + a), ih a]
    omega

theorem sumNat_nil : sumNat [] = 0 := rfl

theorem sumNat_cons (a : Nat) (l : List Nat) : sumNat (a :: l) = a + sumNat l := by
  unfold sumNat; simp only [List.foldl_cons, Nat.zero_add]; exact foldl_add_nat_shift l a

theorem sumNat_append (l1 l2 : List Nat) : sumNat (l1 ++ l2) = sumNat l1 + sumNat l2 := by
  induction l1 with
  | nil => simp [sumNat_nil]
  | cons a r ih => rw [List.cons_append, sumNat_cons, sumNat_cons, ih]; omega

theorem sumInt_nil : sumInt [] = 0 := rfl

theorem sumInt_cons (a : Int) (l : List Int) : sumInt (a :: l) = a + sumInt l := by
  unfold sumInt; simp only [List.foldl_cons, Int.zero_add]; exact foldl_add_int_shift l a

theorem sumInt_append (l1 l2 : List Int) : sumInt (l1 ++ l2) = sumInt l1 + sumInt l2 := by
  induction l1 with
  | nil => simp [sumInt_nil]
  | cons a r ih => rw [List.cons_append, sumInt_cons, sumInt_cons, ih]; omega

theorem sumInt_map_add {α : Type} (l : List α) (f g : α → Int) :
    sumInt (l.map (fun x => f x + g x)) = sumInt (l.map f) + sumInt (l.map g) := by
  induction l with
  | nil => simp [sumInt_nil]
  | cons a r ih => simp only [List.map_cons, sumInt_cons, ih]; omega

theorem sumInt_map_mul_left {α : Type} (c : Int) (l : List α) (f : α → Int) :
    sumInt (l.map (fun x => c * f x)) = c * sumInt (l.map f) := by
  induction l with
  | nil => simp [sumInt_nil]
  | cons a r ih => simp only [List.map_cons, sumInt_cons, ih, Int.mul_add]

theorem sumInt_map_natCast {α : Type} (l : List α) (f : α → Nat) :
    sumInt (l.map (fun x => (f x : Int))) = (sumNat (l.map f) : Int) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, sumInt_cons, sumNat_cons, ih, Int.natCast_add]

theorem sumInt_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    sumInt (la.map (fun a => sumInt (lb.map (fun b => f a b)))) =
      sumInt (lb.map (fun b => sumInt (la.map (fun a => f a b)))) := by
  induction la with
  | nil =>
    simp only [List.map_nil, sumInt_nil]
    induction lb with
    | nil => rfl
    | cons _ r ih => simp only [List.map_cons, sumInt_cons, ← ih]; omega
  | cons a ra iha =>
    simp only [List.map_cons, sumInt_cons, iha]
    rw [← sumInt_map_add]

theorem sumInt_map_congr {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x, x ∈ l → f x = g x) : sumInt (l.map f) = sumInt (l.map g) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, sumInt_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumNat_map_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x, x ∈ l → f x = g x) : sumNat (l.map f) = sumNat (l.map g) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, sumNat_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem countP_eq_length_filter {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.countP_cons, List.filter_cons]
    cases p a <;> simp [ih]

theorem nodup_filter {α : Type} {l : List α} (hnd : l.Nodup) (p : α → Bool) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a r ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hnd.2
    · simp only [↓reduceIte]
      rw [List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, ih hnd.2⟩

theorem length_le_of_nodup_subset {α : Type} {l1 l2 : List α}
    (hnd : l1.Nodup) (hsub : ∀ x, x ∈ l1 → x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a r ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a List.mem_cons_self
    -- Split l2 around a
    have hex : ∃ p1 p2 : List α, l2 = p1 ++ a :: p2 := List.append_of_mem ha
    obtain ⟨p1, p2, rfl⟩ := hex
    have hsub' : ∀ x, x ∈ r → x ∈ p1 ++ p2 := by
      intro x hx
      have hm := hsub x (List.mem_cons_of_mem a hx)
      rw [List.mem_append, List.mem_cons] at hm
      rw [List.mem_append]
      rcases hm with h1 | rfl | h2
      · exact Or.inl h1
      · exact absurd hx hnd.1
      · exact Or.inr h2
    have hle := ih hnd.2 hsub'
    simp only [List.length_cons, List.length_append] at hle ⊢
    omega

theorem length_eq_of_nodup_bij {α β : Type} {l1 : List α} {l2 : List β}
    (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (f : α → β) (g : β → α)
    (hf : ∀ a, a ∈ l1 → f a ∈ l2)
    (hg : ∀ b, b ∈ l2 → g b ∈ l1)
    (hfg : ∀ a, a ∈ l1 → g (f a) = a)
    (hgf : ∀ b, b ∈ l2 → f (g b) = b) :
    l1.length = l2.length := by
  have hle1 : l1.length ≤ l2.length := by
    have hnd_map : (l1.map f).Nodup := nodup_map_of_inj_on hnd1 (fun a ha b hb hfab => by
      have := congrArg g hfab; rw [hfg a ha, hfg b hb] at this; exact this)
    have hsub : ∀ y, y ∈ l1.map f → y ∈ l2 := by
      intro y hy; rw [List.mem_map] at hy; obtain ⟨a, ha, rfl⟩ := hy; exact hf a ha
    have := length_le_of_nodup_subset hnd_map hsub
    simpa using this
  have hle2 : l2.length ≤ l1.length := by
    have hnd_map : (l2.map g).Nodup := nodup_map_of_inj_on hnd2 (fun a ha b hb hgab => by
      have := congrArg f hgab; rw [hgf a ha, hgf b hb] at this; exact this)
    have hsub : ∀ x, x ∈ l2.map g → x ∈ l1 := by
      intro x hx; rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx; exact hg b hb
    have := length_le_of_nodup_subset hnd_map hsub
    simpa using this
  omega

theorem countP_eq_of_unique_witness {α : Type} {l : List α} (hnd : l.Nodup)
    (p : α → Bool) (a0 : α) (ha0 : a0 ∈ l) (hp0 : p a0 = true)
    (huniq : ∀ a, a ∈ l → p a = true → a = a0) : l.countP p = 1 := by
  rw [countP_eq_length_filter]
  have hndf := nodup_filter hnd p
  have hle1 : (l.filter p).length ≤ [a0].length := by
    apply length_le_of_nodup_subset hndf
    intro x hx
    have hf := List.mem_filter.mp hx
    rw [List.mem_singleton]
    exact huniq x hf.1 hf.2
  have hle2 : [a0].length ≤ (l.filter p).length := by
    apply length_le_of_nodup_subset (List.Pairwise.cons (by simp) List.Pairwise.nil)
    intro x hx
    rw [List.mem_singleton] at hx; subst hx
    exact List.mem_filter.mpr ⟨ha0, hp0⟩
  simp at hle1 hle2
  omega

/-! ## Elementary `fCoeff`, `hCoeff`, `gCoeff`, and contraction identities -/

theorem fCoeff_zero {n : Nat} (M : FinMatroid n) : M.fCoeff 0 = 1 := by
  unfold FinMatroid.fCoeff
  apply countP_eq_of_unique_witness (allSubsets_nodup n) _ emptySet (mem_allSubsets emptySet)
  · simp [indep_empty M, card_empty]
  · intro A _ hA
    have hc : card A = 0 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hA).2
    exact card_eq_zero_iff.mp hc

theorem hCoeff_zero {n : Nat} (M : FinMatroid n) : M.hCoeff 0 = 1 := by
  unfold FinMatroid.hCoeff
  simp [binom_zero_right, negOnePow, fCoeff_zero M]

theorem gCoeff_zero {n : Nat} (M : FinMatroid n) : M.gCoeff 0 = 1 :=
  hCoeff_zero M

theorem gCoeff_sum {n : Nat} (M : FinMatroid n) (j : Nat) :
    sumInt ((List.range (j + 1)).map M.gCoeff) = M.hCoeff j := by
  induction j with
  | zero => simp [sumInt_cons, sumInt_nil, gCoeff_zero M, hCoeff_zero M]
  | succ j ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, sumInt_append,
        sumInt_cons, sumInt_nil, ih]
    change M.hCoeff j + ((M.hCoeff (j + 1) - M.hCoeff j) + 0) = M.hCoeff (j + 1)
    omega

theorem hCoeff_eq_sumInt {n : Nat} (M : FinMatroid n) (j : Nat) (hj : j ≤ M.rank) :
    M.hCoeff j =
      sumInt ((List.range (j + 1)).map
        (fun i => negOnePow (j - i) * (binom (M.rank - i) (j - i) : Int) * (M.fCoeff i : Int))) := by
  unfold FinMatroid.hCoeff
  simp only [hj, ↓reduceIte]
  have aux : ∀ (l : List Nat) (f : Nat → Int) (init : Int),
      l.foldl (fun acc i => acc + f i) init = (l.map f).foldl (· + ·) init := by
    intro l f
    induction l with
    | nil => intro _; rfl
    | cons a r ih => intro init; simp only [List.foldl_cons, List.map_cons]; exact ih (init + f a)
  exact aux (List.range (j + 1)) _ 0

theorem contractSub_rank_of_indep {n : Nat} (P : FinMatroid n) {I : Subset n}
    (hI : P.isIndep I = true) :
    (contractSub P I).rank = P.rank - card I := by
  have hu : union fullSet I = fullSet := by
    apply subset_ext; intro x; simp [union, fullSet]
  change P.rk (union fullSet I) - P.rk I = P.rk fullSet - card I
  rw [hu, (isIndep_iff P I).mp hI]

theorem contractSub_isIndep_iff {n : Nat} (P : FinMatroid n) {I : Subset n}
    (hI : P.isIndep I = true) (K : Subset n) :
    (contractSub P I).isIndep K = true ↔
      inter K I = emptySet ∧ P.isIndep (union K I) = true := by
  rw [isIndep_iff, isIndep_iff]
  have hI_rk : P.rk I = card I := (isIndep_iff P I).mp hI
  have hmono : P.rk I ≤ P.rk (union K I) := P.rk_mono I (union K I) (sub_union_right K I)
  have hci := card_union_add_card_inter K I
  have hle := P.rk_le_card (union K I)
  change P.rk (union K I) - P.rk I = card K ↔ inter K I = emptySet ∧ P.rk (union K I) = card (union K I)
  constructor
  · intro h
    have hcard0 : card (inter K I) = 0 := by omega
    exact ⟨card_eq_zero_iff.mp hcard0, by omega⟩
  · rintro ⟨hdisj, hrk⟩
    rw [hdisj, card_empty] at hci
    omega

/-! ## Option-projection image `imgOpt` and parallel-extension decomposition -/

def imgOpt {n m : Nat} (proj : Fin n → Option (Fin m)) (A : Subset n) : Subset m :=
  fun e => (List.finRange n).any (fun v => A v && decide (proj v = some e))

theorem imgOpt_mem_iff {n m : Nat} (proj : Fin n → Option (Fin m)) (A : Subset n) (e : Fin m) :
    imgOpt proj A e = true ↔ ∃ v : Fin n, A v = true ∧ proj v = some e := by
  unfold imgOpt
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, _, hc⟩
    have h := (Bool.and_eq_true _ _).mp hc
    exact ⟨v, h.1, of_decide_eq_true h.2⟩
  · rintro ⟨v, hAv, hpv⟩
    exact ⟨v, List.mem_finRange v, by simp [hAv, hpv]⟩

theorem imgOpt_empty {n m : Nat} (proj : Fin n → Option (Fin m)) :
    imgOpt proj emptySet = emptySet := by
  apply subset_ext; intro e
  cases h : imgOpt proj emptySet e
  · rfl
  · exfalso; obtain ⟨v, hv, _⟩ := (imgOpt_mem_iff proj emptySet e).mp h
    simp [emptySet] at hv

theorem imgOpt_union {n m : Nat} (proj : Fin n → Option (Fin m)) (A B : Subset n) :
    imgOpt proj (union A B) = union (imgOpt proj A) (imgOpt proj B) := by
  apply subset_ext; intro e
  cases h : imgOpt proj (union A B) e
  · cases h2 : union (imgOpt proj A) (imgOpt proj B) e
    · rfl
    · exfalso
      rcases (Bool.or_eq_true _ _).mp h2 with hA | hB
      · obtain ⟨v, hv, hp⟩ := (imgOpt_mem_iff proj A e).mp hA
        have := (imgOpt_mem_iff proj (union A B) e).mpr ⟨v, by simp [union, hv], hp⟩
        rw [h] at this; exact Bool.noConfusion this
      · obtain ⟨v, hv, hp⟩ := (imgOpt_mem_iff proj B e).mp hB
        have := (imgOpt_mem_iff proj (union A B) e).mpr ⟨v, by simp [union, hv], hp⟩
        rw [h] at this; exact Bool.noConfusion this
  · obtain ⟨v, hv, hp⟩ := (imgOpt_mem_iff proj (union A B) e).mp h
    symm; unfold union; rw [Bool.or_eq_true]
    rcases (Bool.or_eq_true _ _).mp hv with hA | hB
    · exact Or.inl ((imgOpt_mem_iff proj A e).mpr ⟨v, hA, hp⟩)
    · exact Or.inr ((imgOpt_mem_iff proj B e).mpr ⟨v, hB, hp⟩)

theorem imgOpt_sub {n m : Nat} (proj : Fin n → Option (Fin m)) {A B : Subset n} (h : sub A B) :
    sub (imgOpt proj A) (imgOpt proj B) := by
  intro e he
  obtain ⟨v, hAv, hpv⟩ := (imgOpt_mem_iff proj A e).mp he
  exact (imgOpt_mem_iff proj B e).mpr ⟨v, h v hAv, hpv⟩

theorem card_imgOpt_le {n m : Nat} (proj : Fin n → Option (Fin m)) (A : Subset n) :
    card (imgOpt proj A) ≤ card A := by
  have aux : ∀ k (X : Subset n), card X = k → card (imgOpt proj X) ≤ k := by
    intro k
    induction k with
    | zero =>
      intro X hk
      rw [card_eq_zero_iff.mp hk, imgOpt_empty, card_empty]; exact Nat.le_refl 0
    | succ k ih =>
      intro X hk
      have hpos : card (emptySet (n := n)) < card X := by rw [card_empty]; omega
      obtain ⟨v, hXv, _⟩ := exists_mem_sdiff_of_card_lt hpos
      have hcard' : card (erase X v) = k := by have := card_erase_of_true hXv; omega
      have ih' := ih (erase X v) hcard'
      cases hpv : proj v with
      | none =>
        have hsub : sub (imgOpt proj X) (imgOpt proj (erase X v)) := by
          intro e he
          obtain ⟨u, hXu, hpu⟩ := (imgOpt_mem_iff proj X e).mp he
          have hne : u ≠ v := by intro heq; subst heq; rw [hpv] at hpu; exact nomatch hpu
          exact (imgOpt_mem_iff proj (erase X v) e).mpr ⟨u, by unfold erase; simp [hXu, hne], hpu⟩
        have := card_mono hsub; omega
      | some e0 =>
        have hsub : sub (imgOpt proj X) (ins e0 (imgOpt proj (erase X v))) := by
          intro e he
          obtain ⟨u, hXu, hpu⟩ := (imgOpt_mem_iff proj X e).mp he
          unfold ins
          by_cases huv : u = v
          · subst huv; rw [hpv] at hpu; injection hpu with hee; subst hee; simp
          · rw [Bool.or_eq_true]; right
            exact (imgOpt_mem_iff proj (erase X v) e).mpr ⟨u, by unfold erase; simp [hXu, huv], hpu⟩
        have h1 := card_mono hsub
        have h2 : card (ins e0 (imgOpt proj (erase X v))) ≤ card (imgOpt proj (erase X v)) + 1 := by
          cases he0 : imgOpt proj (erase X v) e0
          · rw [card_ins_of_false he0]; exact Nat.le_refl _
          · rw [ins_eq_self he0]; omega
        omega
  exact aux (card A) A rfl

/-- If `proj` maps `S` into `some _` injectively, then `card (imgOpt proj S) = card S`. -/
theorem card_imgOpt_eq_of_inj {n m : Nat} (proj : Fin n → Option (Fin m)) (S : Subset n)
    (hsome : ∀ v : Fin n, S v = true → ∃ e : Fin m, proj v = some e)
    (hinj : ∀ u v : Fin n, S u = true → S v = true → proj u = proj v → u = v) :
    card (imgOpt proj S) = card S := by
  unfold card
  rw [countP_eq_length_filter, countP_eq_length_filter]
  by_cases hSe : S = emptySet
  · subst hSe
    rw [imgOpt_empty]
    have h1 : ((List.finRange m).filter emptySet).length = 0 := by
      rw [← countP_eq_length_filter]; exact card_empty
    have h2 : ((List.finRange n).filter emptySet).length = 0 := by
      rw [← countP_eq_length_filter]; exact card_empty
    omega
  · -- Since S ≠ emptySet, some v0 has S v0 = true, giving e0 : Fin m!
    have hpos : card (emptySet (n := n)) < card S := by
      rw [card_empty]
      rcases Nat.eq_zero_or_pos (card S) with h0 | hp
      · exact absurd (card_eq_zero_iff.mp h0) hSe
      · exact hp
    obtain ⟨v0, hSv0, _⟩ := exists_mem_sdiff_of_card_lt hpos
    obtain ⟨e0, _⟩ := hsome v0 hSv0
    let f : Fin n → Fin m := fun v =>
      match proj v with
      | some e => e
      | none => e0
    let g : Fin m → Fin n := fun e =>
      if h : ∃ v : Fin n, S v = true ∧ proj v = some e then Classical.choose h else v0
    symm
    apply length_eq_of_nodup_bij
      (nodup_filter (List.nodup_finRange n) S)
      (nodup_filter (List.nodup_finRange m) (imgOpt proj S))
      f g
    · intro v hv
      have hSv := (List.mem_filter.mp hv).2
      obtain ⟨e, he⟩ := hsome v hSv
      have hfv : f v = e := by simp [f, he]
      rw [hfv]
      exact List.mem_filter.mpr ⟨List.mem_finRange e, (imgOpt_mem_iff proj S e).mpr ⟨v, hSv, he⟩⟩
    · intro e he
      have hIe := (List.mem_filter.mp he).2
      have hex : ∃ v : Fin n, S v = true ∧ proj v = some e := (imgOpt_mem_iff proj S e).mp hIe
      have hge : g e = Classical.choose hex := by simp [g, hex]
      rw [hge]
      exact List.mem_filter.mpr ⟨List.mem_finRange _, (Classical.choose_spec hex).1⟩
    · intro v hv
      have hSv := (List.mem_filter.mp hv).2
      obtain ⟨e, he⟩ := hsome v hSv
      have hfv : f v = e := by simp [f, he]
      rw [hfv]
      have hex : ∃ u : Fin n, S u = true ∧ proj u = some e := ⟨v, hSv, he⟩
      have hge : g e = Classical.choose hex := by simp [g, hex]
      rw [hge]
      have hspec := Classical.choose_spec hex
      exact hinj _ v hspec.1 hSv (hspec.2.trans he.symm)
    · intro e he
      have hIe := (List.mem_filter.mp he).2
      have hex : ∃ v : Fin n, S v = true ∧ proj v = some e := (imgOpt_mem_iff proj S e).mp hIe
      have hge : g e = Classical.choose hex := by simp [g, hex]
      rw [hge]
      have hspec := Classical.choose_spec hex
      simp [f, hspec.2]

theorem card_imgSubset_eq_of_inj {m n : Nat} (f : Fin m → Fin n)
    (hinj : ∀ a b : Fin m, f a = f b → a = b) (K : Subset m) :
    card (imgSubset f K) = card K := by
  -- Use imgOpt with an optional left inverse, or direct bijection on filtered finRanges!
  unfold card
  rw [countP_eq_length_filter, countP_eq_length_filter]
  by_cases hKe : K = emptySet
  · subst hKe
    have hi : imgSubset f emptySet = emptySet := by
      apply subset_ext; intro y; unfold imgSubset emptySet
      have : ∀ l : List (Fin m), l.any (fun x => false && decide (f x = y)) = false := by
        intro l; induction l with | nil => rfl | cons _ _ _ => simp
      exact this (List.finRange m)
    rw [hi]
    have h1 : ((List.finRange n).filter emptySet).length = 0 := by
      rw [← countP_eq_length_filter]; exact card_empty
    have h2 : ((List.finRange m).filter emptySet).length = 0 := by
      rw [← countP_eq_length_filter]; exact card_empty
    omega
  · have hpos : card (emptySet (n := m)) < card K := by
      rw [card_empty]
      rcases Nat.eq_zero_or_pos (card K) with h0 | hp
      · exact absurd (card_eq_zero_iff.mp h0) hKe
      · exact hp
    obtain ⟨a0, _, _⟩ := exists_mem_sdiff_of_card_lt hpos
    let g : Fin n → Fin m := fun y =>
      if h : ∃ x : Fin m, K x = true ∧ f x = y then Classical.choose h else a0
    symm
    apply length_eq_of_nodup_bij
      (nodup_filter (List.nodup_finRange m) K)
      (nodup_filter (List.nodup_finRange n) (imgSubset f K))
      f g
    · intro x hx
      have hKx := (List.mem_filter.mp hx).2
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange _, ?_⟩
      unfold imgSubset; rw [List.any_eq_true]
      exact ⟨x, List.mem_finRange x, by simp [hKx]⟩
    · intro y hy
      have hIy := (List.mem_filter.mp hy).2
      unfold imgSubset at hIy; rw [List.any_eq_true] at hIy
      have hex : ∃ x : Fin m, K x = true ∧ f x = y := by
        obtain ⟨x, _, hc⟩ := hIy
        have h := (Bool.and_eq_true _ _).mp hc
        exact ⟨x, h.1, of_decide_eq_true h.2⟩
      have hgy : g y = Classical.choose hex := by simp [g, hex]
      rw [hgy]
      exact List.mem_filter.mpr ⟨List.mem_finRange _, (Classical.choose_spec hex).1⟩
    · intro x hx
      have hKx := (List.mem_filter.mp hx).2
      have hex : ∃ a : Fin m, K a = true ∧ f a = f x := ⟨x, hKx, rfl⟩
      have hgf : g (f x) = Classical.choose hex := by simp [g, hex]
      rw [hgf]
      exact hinj _ x (Classical.choose_spec hex).2
    · intro y hy
      have hIy := (List.mem_filter.mp hy).2
      unfold imgSubset at hIy; rw [List.any_eq_true] at hIy
      have hex : ∃ x : Fin m, K x = true ∧ f x = y := by
        obtain ⟨x, _, hc⟩ := hIy
        have h := (Bool.and_eq_true _ _).mp hc
        exact ⟨x, h.1, of_decide_eq_true h.2⟩
      have hgy : g y = Classical.choose hex := by simp [g, hex]
      rw [hgy]
      exact (Classical.choose_spec hex).2

/-! ## Monomial packing `(u, c, S) ↦ Monomial (vx + 1 + n)` -/

def packMono {vx n : Nat} (S : Subset n) (u : Monomial vx) (c : Nat) : Monomial (vx + 1 + n) :=
  fun i =>
    if h1 : i.val < vx then u ⟨i.val, h1⟩
    else if h2 : i.val = vx then c
    else if S ⟨i.val - (vx + 1), by omega⟩ then 1 else 0

theorem packMono_inj {vx n : Nat} {S1 S2 : Subset n} {u1 u2 : Monomial vx} {c1 c2 : Nat}
    (h : packMono S1 u1 c1 = packMono S2 u2 c2) : S1 = S2 ∧ u1 = u2 ∧ c1 = c2 := by
  refine ⟨?_, ?_, ?_⟩
  · apply subset_ext; intro v
    have hv := congrFun h ⟨vx + 1 + v.val, by omega⟩
    unfold packMono at hv
    have h1 : ¬ (vx + 1 + v.val < vx) := by omega
    have h2 : ¬ (vx + 1 + v.val = vx) := by omega
    have hsub : vx + 1 + v.val - (vx + 1) = v.val := by omega
    simp only [h1, h2, ↓reduceDIte] at hv
    have hfin : (⟨vx + 1 + v.val - (vx + 1), by omega⟩ : Fin n) = v := Fin.ext hsub
    rw [hfin] at hv
    cases hS1 : S1 v <;> cases hS2 : S2 v
    · rfl
    · rw [hS1, hS2] at hv; simp at hv
    · rw [hS1, hS2] at hv; simp at hv
    · rfl
  · funext i
    have hi := congrFun h ⟨i.val, by omega⟩
    unfold packMono at hi
    simp only [i.isLt, ↓reduceDIte] at hi
    exact hi
  · have hc := congrFun h ⟨vx, by omega⟩
    unfold packMono at hc
    have h1 : ¬ (vx < vx) := by omega
    simp only [h1, ↓reduceDIte] at hc
    exact hc

theorem monoDeg_eq_sum_finRange {m : Nat} (u : Monomial m) :
    monoDeg u = sumNat ((List.finRange m).map u) := by
  unfold monoDeg sumNat
  have aux : ∀ (l : List (Fin m)) (init : Nat),
      l.foldl (fun acc i => acc + u i) init = (l.map u).foldl (· + ·) init := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a r ih => intro init; simp only [List.foldl_cons, List.map_cons]; exact ih (init + u a)
  exact aux (List.finRange m) 0

theorem sumNat_finRange_split {a b : Nat} (f : Fin (a + b) → Nat) :
    sumNat ((List.finRange (a + b)).map f) =
      sumNat ((List.finRange a).map (fun i => f ⟨i.val, by omega⟩)) +
      sumNat ((List.finRange b).map (fun j => f ⟨a + j.val, by omega⟩)) := by
  have hsplit : List.finRange (a + b) =
      (List.finRange a).map (fun i => ⟨i.val, by omega⟩) ++
      (List.finRange b).map (fun j => ⟨a + j.val, by omega⟩) := by
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      simp only [List.getElem_finRange]
      by_cases hk : k < a
      · rw [List.getElem_append_left (by simp; omega)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_map, List.getElem_finRange, List.length_map, List.length_finRange]
        exact Fin.ext (by simp; omega)
  rw [hsplit, List.map_append, sumNat_append, List.map_map, List.map_map]
  rfl

theorem monoDeg_packMono {vx n : Nat} (S : Subset n) (u : Monomial vx) (c : Nat) :
    monoDeg (packMono S u c) = monoDeg u + c + card S := by
  rw [monoDeg_eq_sum_finRange, sumNat_finRange_split (a := vx + 1) (b := n)]
  rw [sumNat_finRange_split (a := vx) (b := 1)]
  have h1 : sumNat ((List.finRange vx).map (fun i => packMono S u c ⟨i.val, by omega⟩)) =
      monoDeg u := by
    rw [monoDeg_eq_sum_finRange]
    apply sumNat_map_congr
    intro i _
    unfold packMono
    simp [i.isLt]
  have h2 : sumNat ((List.finRange 1).map (fun j => packMono S u c ⟨vx + j.val, by omega⟩)) = c := by
    have hfr : List.finRange 1 = [⟨0, by omega⟩] := rfl
    rw [hfr]
    simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero]
    unfold packMono
    simp
  have h3 : sumNat ((List.finRange n).map (fun j => packMono S u c ⟨vx + 1 + j.val, by omega⟩)) =
      card S := by
    unfold card
    have aux : ∀ l : List (Fin n),
        sumNat (l.map (fun j => if S j then 1 else 0)) = l.countP S := by
      intro l
      induction l with
      | nil => rfl
      | cons x r ih =>
        simp only [List.map_cons, sumNat_cons, List.countP_cons, ih]
        cases S x <;> simp <;> omega
    rw [← aux (List.finRange n)]
    apply sumNat_map_congr
    intro j _
    unfold packMono
    have hlt : ¬ (vx + 1 + j.val < vx) := by omega
    have hne : ¬ (vx + 1 + j.val = vx) := by omega
    have hsub : vx + 1 + j.val - (vx + 1) = j.val := by omega
    simp only [hlt, hne, ↓reduceDIte]
    have hfin : (⟨vx + 1 + j.val - (vx + 1), by omega⟩ : Fin n) = j := Fin.ext hsub
    rw [hfin]
  rw [h1, h2, h3]

/-! ## Lemma 1 (Theorem `nested_colex_lift`): Nested Colex Parallel-Extension Lift -/

/-- Iterated contraction nesting from single-element contraction nesting:
    if `I' ⊆ I` are independent in `P`, then `g_{I, j} ≤ g_{I', j}` for all `j ≤ r - |I|`. -/
theorem contraction_nesting_sub {m : Nat} (P : FinMatroid m)
    (hnest : ∀ (I : Subset m) (e : Fin m), P.isIndep I = true → I e = false →
      P.isIndep (ins e I) = true →
      ∀ j, j < P.rank - card I → (contractSub P (ins e I)).gCoeff j ≤ (contractSub P I).gCoeff j)
    {I' I : Subset m} (hI : P.isIndep I = true) (hsub : sub I' I) :
    ∀ j, j ≤ P.rank - card I → (contractSub P I).gCoeff j ≤ (contractSub P I').gCoeff j := by
  have haux : ∀ gap (X : Subset m), card I - card X = gap →
      sub X I → ∀ j, j ≤ P.rank - card I → (contractSub P I).gCoeff j ≤ (contractSub P X).gCoeff j := by
    intro gap
    induction gap with
    | zero =>
      intro X hgap hXI j _
      have hcard : card X = card I := by have := card_mono hXI; omega
      rw [eq_of_sub_of_card_eq hXI hcard]
      exact Int.le_refl _
    | succ gap ih =>
      intro X hgap hXI j hj
      have hlt : card X < card I := by have := card_mono hXI; omega
      obtain ⟨e, hIe, hXe⟩ := exists_mem_sdiff_of_card_lt hlt
      have hX_ind : P.isIndep X = true := indep_subset P hI hXI
      have hins_sub : sub (ins e X) I := by
        intro x hx; unfold ins at hx
        by_cases hxe : x = e
        · subst hxe; exact hIe
        · simp [hxe] at hx; exact hXI x hx
      have hins_ind : P.isIndep (ins e X) = true := indep_subset P hI hins_sub
      have hI_le : card I ≤ P.rank := by
        rw [← (isIndep_iff P I).mp hI]; exact rk_le_rank P I
      have hcard_ins : card (ins e X) = card X + 1 := card_ins_of_false hXe
      have h1 := ih (ins e X) (by omega) hins_sub j hj
      have h2 := hnest X e hX_ind hXe hins_ind j (by omega)
      exact Int.le_trans h1 h2
  exact haux (card I - card I') I' rfl hsub

/-- **Lemma 1 (Nested Colex Parallel-Extension Lift)**:
    Let `P` be a finite matroid on `Fin m` of rank `r`, and let `M` on `Fin n` be obtained
    from `P` by replacing each element `e` with a nonempty parallel class and adjoining
    arbitrarily many loops (witnessed by a surjection `proj : Fin n → Option (Fin m)` with
    `M.rk A = P.rk (imgOpt proj A)`).
    If for every independent set `I` of `P` (with `d_I = r - |I|`),
    (1) `(P / I).gCoeff j ≥ 0` for all `j ≤ d_I`,
    (2) `fun j => ((P / I).gCoeff j).toNat` satisfies `IsMacSeq d_I`, and
    (3) `(P / (I ∪ {e})).gCoeff j ≤ (P / I).gCoeff j` whenever `I ∪ {e}` is independent and `j < d_I`,
    then `HasPureHVector M`. -/
theorem nested_colex_lift {n m : Nat} (M : FinMatroid n) (P : FinMatroid m)
    (proj : Fin n → Option (Fin m))
    (hsurj : ∀ e : Fin m, ∃ v : Fin n, proj v = some e)
    (hrk : ∀ A : Subset n, M.rk A = P.rk (imgOpt proj A))
    (hg_nonneg : ∀ I : Subset m, P.isIndep I = true →
      ∀ j, j ≤ P.rank - card I → 0 ≤ (contractSub P I).gCoeff j)
    (hg_mac : ∀ I : Subset m, P.isIndep I = true →
      IsMacSeq (P.rank - card I) (fun j => ((contractSub P I).gCoeff j).toNat))
    (hg_nest : ∀ (I : Subset m) (e : Fin m), P.isIndep I = true → I e = false →
      P.isIndep (ins e I) = true →
      ∀ j, j < P.rank - card I → (contractSub P (ins e I)).gCoeff j ≤ (contractSub P I).gCoeff j) :
    HasPureHVector M := by
  let r := P.rank
  -- First check M.rank = P.rank
  have hrank_eq : M.rank = r := by
    have hfull : imgOpt proj fullSet = fullSet := by
      apply subset_ext; intro e
      have : imgOpt proj fullSet e = true := by
        obtain ⟨v, hv⟩ := hsurj e
        exact (imgOpt_mem_iff proj fullSet e).mpr ⟨v, rfl, hv⟩
      exact this
    change M.rk fullSet = P.rk fullSet
    rw [hrk fullSet, hfull]
  -- Pick canonical representative for each e : Fin m
  let rep : Fin m → Fin n := fun e => Classical.choose (hsurj e)
  have hrep_proj : ∀ e : Fin m, proj (rep e) = some e := fun e => Classical.choose_spec (hsurj e)
  have hrep_inj : ∀ e1 e2 : Fin m, rep e1 = rep e2 → e1 = e2 := by
    intro e1 e2 h
    have h1 := hrep_proj e1
    rw [h, hrep_proj e2] at h1
    injection h1 with h2
    exact h2.symm
  -- Extra parallel copies: nonloops that are not canonical reps
  let isExtra : Subset n := fun v =>
    match proj v with
    | none => false
    | some e => !decide (v = rep e)
  let isValidExtra : Subset n → Bool := fun S =>
    (List.finRange n).all (fun v => !S v || isExtra v) &&
    (List.finRange n).all (fun u => (List.finRange n).all (fun v =>
      !(S u && S v && decide (proj u = proj v)) || decide (u = v))) &&
    P.isIndep (imgOpt proj S)
  have isValidExtra_iff : ∀ S : Subset n, isValidExtra S = true ↔
      (∀ v : Fin n, S v = true → isExtra v = true) ∧
      (∀ u v : Fin n, S u = true → S v = true → proj u = proj v → u = v) ∧
      P.isIndep (imgOpt proj S) = true := by
    intro S
    unfold isValidExtra
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, ?_, h3⟩
      · intro v hSv; rcases h1 v with hF | hE
        · rw [hSv] at hF; exact Bool.noConfusion hF
        · exact hE
      · intro u v hSu hSv hp
        rcases h2 u v with hF | heq
        · simp [hSu, hSv, hp] at hF
        · exact heq
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨?_, ?_⟩, h3⟩
      · intro v; cases hSv : S v
        · exact Or.inl rfl
        · exact Or.inr (h1 v hSv)
      · intro u v
        cases hSu : S u <;> cases hSv : S v
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · by_cases hp : proj u = proj v
          · exact Or.inr (h2 u v hSu hSv hp)
          · exact Or.inl (by simp [hp])
  have hvalid_props : ∀ {S : Subset n}, isValidExtra S = true →
      (∀ v, S v = true → ∃ e, proj v = some e ∧ v ≠ rep e) ∧
      card (imgOpt proj S) = card S := by
    intro S hS
    obtain ⟨hex, hinj, _⟩ := (isValidExtra_iff S).mp hS
    have hsome : ∀ v, S v = true → ∃ e, proj v = some e ∧ v ≠ rep e := by
      intro v hSv
      have he := hex v hSv
      unfold isExtra at he
      cases hp : proj v with
      | none => rw [hp] at he; exact Bool.noConfusion he
      | some e =>
        rw [hp] at he
        refine ⟨e, rfl, ?_⟩
        intro heq; subst heq; simp at he
    refine ⟨hsome, card_imgOpt_eq_of_inj proj S (fun v hv => let ⟨e, he, _⟩ := hsome v hv; ⟨e, he⟩) hinj⟩
  let validExtras : List (Subset n) := (allSubsets n).filter isValidExtra
  have hvalidExtras_nodup : validExtras.Nodup := nodup_filter (allSubsets_nodup n) isValidExtra
  -- Step 1: Exact f-vector decomposition over validExtras
  have hf_decomp : ∀ k : Nat,
      M.fCoeff k = sumNat (validExtras.map (fun S =>
        if card S ≤ k then (contractSub P (imgOpt proj S)).fCoeff (k - card S) else 0)) := by
    intro k
    unfold FinMatroid.fCoeff
    rw [countP_eq_length_filter]
    -- Build the list of all pairs (S, K) with S ∈ validExtras, K ∈ allSubsets m,
    -- (P / imgOpt proj S).isIndep K, card S + card K = k
    let pairsList : List (Subset n × Subset m) :=
      validExtras.flatMap (fun S =>
        ((allSubsets m).filter (fun K =>
          (contractSub P (imgOpt proj S)).isIndep K &&
          decide (card S + card K = k))).map (fun K => (S, K)))
    have hpairs_len : pairsList.length = sumNat (validExtras.map (fun S =>
        if card S ≤ k then (allSubsets m).countP (fun K =>
          (contractSub P (imgOpt proj S)).isIndep K && decide (card K = k - card S)) else 0)) := by
      -- Length of flatMap = sum of lengths
      have hlen_fm : ∀ (l : List (Subset n)) (f : Subset n → List (Subset n × Subset m)),
          (l.flatMap f).length = sumNat (l.map (fun S => (f S).length)) := by
        intro l f
        induction l with
        | nil => rfl
        | cons a r ih =>
          simp only [List.flatMap_cons, List.length_append, List.map_cons, sumNat_cons, ih]
      rw [hlen_fm]
      apply sumNat_map_congr
      intro S _
      simp only [List.length_map, ← countP_eq_length_filter]
      by_cases hSk : card S ≤ k
      · simp only [hSk, ↓reduceIte]
        congr 1; funext K
        by_cases hc : card S + card K = k
        · have hc' : card K = k - card S := by omega
          have hdec1 : decide (card S + card K = k) = true := decide_eq_true hc
          have hdec2 : decide (card K = k - card S) = true := decide_eq_true hc'
          rw [hdec1, hdec2]
        · have hc' : card K ≠ k - card S := by omega
          have hdec1 : decide (card S + card K = k) = false := decide_eq_false hc
          have hdec2 : decide (card K = k - card S) = false := decide_eq_false hc'
          rw [hdec1, hdec2]
      · simp only [hSk, ↓reduceIte]
        rw [List.countP_eq_zero]
        intro K _
        have : card S + card K ≠ k := by omega
        simp [this]
    have hpairs_nodup : pairsList.Nodup := by
      apply nodup_flatMap_of hvalidExtras_nodup
      · intro S _
        exact nodup_map_of_inj_on (nodup_filter (allSubsets_nodup m) _)
          (fun _ _ _ _ h => by injection h)
      · intro S1 _ S2 _ hne p hp1 hp2
        simp only [List.mem_map] at hp1 hp2
        obtain ⟨K1, _, rfl⟩ := hp1
        obtain ⟨K2, _, heq⟩ := hp2
        injection heq with hS _
        exact hne hS.symm
    rw [← hpairs_len]
    -- Define the bijection J ↔ (S, K)
    let toPair : Subset n → Subset n × Subset m := fun J =>
      (inter J isExtra, imgOpt proj (sdiff J isExtra))
    let fromPair : Subset n × Subset m → Subset n := fun p =>
      union p.1 (imgSubset rep p.2)
    have hM_indep_iff : ∀ J : Subset n, M.isIndep J = true ↔
        (∀ v : Fin n, J v = true → ∃ e : Fin m, proj v = some e) ∧
        (∀ u v : Fin n, J u = true → J v = true → proj u = proj v → u = v) ∧
        P.isIndep (imgOpt proj J) = true := by
      intro J
      rw [isIndep_iff, hrk J, isIndep_iff]
      constructor
      · intro hJ
        have hle1 := P.rk_le_card (imgOpt proj J)
        have hle2 := card_imgOpt_le proj J
        have hcard_eq : card (imgOpt proj J) = card J := by omega
        refine ⟨?_, ?_, by omega⟩
        · intro v hJv
          cases hpv : proj v with
          | some e => exact ⟨e, rfl⟩
          | none =>
            exfalso
            have hsub : sub (imgOpt proj J) (imgOpt proj (erase J v)) := by
              intro e he
              obtain ⟨u, hJu, hpu⟩ := (imgOpt_mem_iff proj J e).mp he
              have hne : u ≠ v := by intro heq; subst heq; rw [hpv] at hpu; exact nomatch hpu
              exact (imgOpt_mem_iff proj (erase J v) e).mpr ⟨u, by unfold erase; simp [hJu, hne], hpu⟩
            have h1 := card_mono hsub
            have h2 := card_imgOpt_le proj (erase J v)
            have h3 := card_erase_of_true hJv
            omega
        · intro u v hJu hJv hp
          by_cases huv : u = v
          · exact huv
          · exfalso
            have hsub : sub (imgOpt proj J) (imgOpt proj (erase J u)) := by
              intro e he
              obtain ⟨w, hJw, hpw⟩ := (imgOpt_mem_iff proj J e).mp he
              by_cases hwu : w = u
              · subst hwu
                exact (imgOpt_mem_iff proj (erase J w) e).mpr
                  ⟨v, by unfold erase; simp [hJv, Ne.symm huv], hp.symm.trans hpw⟩
              · exact (imgOpt_mem_iff proj (erase J u) e).mpr
                  ⟨w, by unfold erase; simp [hJw, hwu], hpw⟩
            have h1 := card_mono hsub
            have h2 := card_imgOpt_le proj (erase J u)
            have h3 := card_erase_of_true hJu
            omega
      · rintro ⟨hsome, hinj, hPind⟩
        rw [hPind, card_imgOpt_eq_of_inj proj J hsome hinj]
    apply length_eq_of_nodup_bij
      (nodup_filter (allSubsets_nodup n) _)
      hpairs_nodup
      toPair fromPair
    · -- toPair maps valid J to pairsList
      intro J hJ
      have hJf := (List.mem_filter.mp hJ).2
      have hJind : M.isIndep J = true := ((Bool.and_eq_true _ _).mp hJf).1
      have hJcard : card J = k := of_decide_eq_true ((Bool.and_eq_true _ _).mp hJf).2
      obtain ⟨hsome, hinj, hPind⟩ := (hM_indep_iff J).mp hJind
      let S := inter J isExtra
      let T := sdiff J isExtra
      let K := imgOpt proj T
      have hS_valid : isValidExtra S = true := by
        rw [isValidExtra_iff]
        refine ⟨fun v hv => ((Bool.and_eq_true _ _).mp hv).2,
                fun u v hu hv => hinj u v ((Bool.and_eq_true _ _).mp hu).1 ((Bool.and_eq_true _ _).mp hv).1,
                indep_subset P hPind (imgOpt_sub proj (inter_sub_left J isExtra))⟩
      have hST_union : union S T = J := by
        apply subset_ext; intro v; simp only [union, S, T, inter, sdiff]
        cases J v <;> cases isExtra v <;> rfl
      have hST_inter : inter S T = emptySet := by
        apply subset_ext; intro v; simp only [inter, S, T, sdiff, emptySet]
        cases J v <;> cases isExtra v <;> rfl
      have hcard_ST : card S + card T = card J := by
        have := card_union_add_card_inter S T
        rw [hST_union, hST_inter, card_empty] at this
        omega
      have hcard_K : card K = card T := by
        apply card_imgOpt_eq_of_inj proj T
        · intro v hv; exact hsome v ((Bool.and_eq_true _ _).mp hv).1
        · intro u v hu hv; exact hinj u v ((Bool.and_eq_true _ _).mp hu).1 ((Bool.and_eq_true _ _).mp hv).1
      have hKI_disj : inter K (imgOpt proj S) = emptySet := by
        apply subset_ext; intro e; unfold inter emptySet
        cases hKe : K e
        · rfl
        · cases hIe : imgOpt proj S e
          · rfl
          · exfalso
            obtain ⟨u, hTu, hpu⟩ := (imgOpt_mem_iff proj T e).mp hKe
            obtain ⟨v, hSv, hpv⟩ := (imgOpt_mem_iff proj S e).mp hIe
            have hJu : J u = true := ((Bool.and_eq_true _ _).mp hTu).1
            have hJv : J v = true := ((Bool.and_eq_true _ _).mp hSv).1
            have huv : u = v := hinj u v hJu hJv (hpu.trans hpv.symm)
            subst huv
            have he1 : isExtra u = true := ((Bool.and_eq_true _ _).mp hSv).2
            have he2 : (!isExtra u) = true := ((Bool.and_eq_true _ _).mp hTu).2
            rw [he1] at he2; exact Bool.noConfusion he2
      have hKU_union : union K (imgOpt proj S) = imgOpt proj J := by
        rw [← imgOpt_union, union_comm T S, hST_union]
      have hK_ind : (contractSub P (imgOpt proj S)).isIndep K = true := by
        have hIS_ind : P.isIndep (imgOpt proj S) = true := ((isValidExtra_iff S).mp hS_valid).2.2
        rw [contractSub_isIndep_iff P hIS_ind, hKU_union]
        exact ⟨hKI_disj, hPind⟩
      unfold pairsList
      rw [List.mem_flatMap]
      refine ⟨S, List.mem_filter.mpr ⟨mem_allSubsets S, hS_valid⟩, ?_⟩
      rw [List.mem_map]
      refine ⟨K, List.mem_filter.mpr ⟨mem_allSubsets K, ?_⟩, rfl⟩
      simp [hK_ind, hcard_K, hcard_ST, hJcard]
    · -- fromPair maps pairsList to valid J
      rintro ⟨S, K⟩ hp
      unfold pairsList at hp
      rw [List.mem_flatMap] at hp
      obtain ⟨S', hS', hp'⟩ := hp
      rw [List.mem_map] at hp'
      obtain ⟨K', hK', heq⟩ := hp'
      injection heq with hSeq hKeq
      subst S'; subst K'
      have hS_valid : isValidExtra S = true := (List.mem_filter.mp hS').2
      obtain ⟨hS_ex, hS_inj, hIS_ind⟩ := (isValidExtra_iff S).mp hS_valid
      obtain ⟨hS_some, _⟩ := hvalid_props hS_valid
      have hKf := (List.mem_filter.mp hK').2
      have hK_ind : (contractSub P (imgOpt proj S)).isIndep K = true := ((Bool.and_eq_true _ _).mp hKf).1
      have hcard_SK : card S + card K = k := of_decide_eq_true ((Bool.and_eq_true _ _).mp hKf).2
      obtain ⟨hKI_disj, hKU_ind⟩ := (contractSub_isIndep_iff P hIS_ind K).mp hK_ind
      let R := imgSubset rep K
      let J := union S R
      have hR_mem_iff : ∀ v : Fin n, R v = true ↔ ∃ e : Fin m, K e = true ∧ rep e = v := by
        intro v; unfold R imgSubset; rw [List.any_eq_true]
        constructor
        · rintro ⟨e, _, hc⟩
          have h := (Bool.and_eq_true _ _).mp hc
          exact ⟨e, h.1, of_decide_eq_true h.2⟩
        · rintro ⟨e, hKe, hev⟩
          exact ⟨e, List.mem_finRange e, by simp [hKe, hev]⟩
      have hSR_disj : inter S R = emptySet := by
        apply subset_ext; intro v; unfold inter emptySet
        cases hSv : S v
        · rfl
        · cases hRv : R v
          · rfl
          · exfalso
            obtain ⟨e, _, hev⟩ := (hR_mem_iff v).mp hRv
            obtain ⟨e', hpe', hne⟩ := hS_some v hSv
            rw [← hev, hrep_proj e] at hpe'
            injection hpe' with hee
            subst hee
            exact hne hev.symm
      have himgR : imgOpt proj R = K := by
        apply subset_ext; intro e
        cases hKe : K e
        · cases h : imgOpt proj R e
          · rfl
          · exfalso
            obtain ⟨v, hRv, hpv⟩ := (imgOpt_mem_iff proj R e).mp h
            obtain ⟨e', hKe', hev⟩ := (hR_mem_iff v).mp hRv
            rw [← hev, hrep_proj e'] at hpv
            injection hpv with hee; subst hee
            rw [hKe'] at hKe; exact Bool.noConfusion hKe
        · exact (imgOpt_mem_iff proj R e).mpr ⟨rep e, (hR_mem_iff (rep e)).mpr ⟨e, hKe, rfl⟩, hrep_proj e⟩
      have himgJ : imgOpt proj J = union (imgOpt proj S) K := by
        unfold J; rw [imgOpt_union, himgR]
      have hcardJ : card J = k := by
        have hci := card_union_add_card_inter S R
        rw [hSR_disj, card_empty, card_imgSubset_eq_of_inj rep hrep_inj K] at hci
        change card (union S R) = k
        omega
      have hJ_ind : M.isIndep J = true := by
        rw [hM_indep_iff]
        refine ⟨?_, ?_, ?_⟩
        · intro v hJv
          rcases (Bool.or_eq_true _ _).mp hJv with hSv | hRv
          · obtain ⟨e, he, _⟩ := hS_some v hSv; exact ⟨e, he⟩
          · obtain ⟨e, _, hev⟩ := (hR_mem_iff v).mp hRv; rw [← hev]; exact ⟨e, hrep_proj e⟩
        · intro u v hJu hJv hp
          rcases (Bool.or_eq_true _ _).mp hJu with hSu | hRu <;>
          rcases (Bool.or_eq_true _ _).mp hJv with hSv | hRv
          · exact hS_inj u v hSu hSv hp
          · exfalso
            obtain ⟨e, hKe, hev⟩ := (hR_mem_iff v).mp hRv
            rw [← hev, hrep_proj e] at hp
            have hIe : imgOpt proj S e = true := (imgOpt_mem_iff proj S e).mpr ⟨u, hSu, hp⟩
            have h0 := congrFun hKI_disj e
            simp [inter, emptySet, hKe, hIe] at h0
          · exfalso
            obtain ⟨e, hKe, heu⟩ := (hR_mem_iff u).mp hRu
            rw [← heu, hrep_proj e] at hp
            have hIe : imgOpt proj S e = true := (imgOpt_mem_iff proj S e).mpr ⟨v, hSv, hp.symm⟩
            have h0 := congrFun hKI_disj e
            simp [inter, emptySet, hKe, hIe] at h0
          · obtain ⟨e1, _, heu⟩ := (hR_mem_iff u).mp hRu
            obtain ⟨e2, _, hev⟩ := (hR_mem_iff v).mp hRv
            rw [← heu, ← hev, hrep_proj e1, hrep_proj e2] at hp
            injection hp with hee; subst hee
            rw [← heu, ← hev]
        · rw [himgJ, union_comm]; exact hKU_ind
      change J ∈ (allSubsets n).filter (fun A => M.isIndep A && decide (card A = k))
      exact List.mem_filter.mpr ⟨mem_allSubsets J, by simp [hJ_ind, hcardJ]⟩
    · -- fromPair (toPair J) = J
      intro J hJ
      have hJind : M.isIndep J = true := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hJ).2).1
      obtain ⟨hsome, _, _⟩ := (hM_indep_iff J).mp hJind
      apply subset_ext; intro v
      simp only [fromPair, toPair, union, inter, imgSubset]
      cases hJv : J v
      · simp only [Bool.false_and, Bool.false_or]
        cases h : (List.finRange m).any (fun e => imgOpt proj (sdiff J isExtra) e && decide (rep e = v))
        · rfl
        · exfalso
          rw [List.any_eq_true] at h
          obtain ⟨e, _, hc⟩ := h
          have hc' := (Bool.and_eq_true _ _).mp hc
          have hev : rep e = v := of_decide_eq_true hc'.2
          obtain ⟨u, hTu, hpu⟩ := (imgOpt_mem_iff proj (sdiff J isExtra) e).mp hc'.1
          have hJu : J u = true := ((Bool.and_eq_true _ _).mp hTu).1
          have hnotex : isExtra u = false := by
            have := ((Bool.and_eq_true _ _).mp hTu).2
            cases hex : isExtra u
            · rfl
            · rw [hex] at this; exact Bool.noConfusion this
          have hue : u = rep e := by
            dsimp only [isExtra] at hnotex
            rw [hpu] at hnotex
            dsimp only at hnotex
            cases hd : decide (u = rep e)
            · rw [hd] at hnotex; exact Bool.noConfusion hnotex
            · exact of_decide_eq_true hd
          rw [hue, hev, hJv] at hJu; exact Bool.noConfusion hJu
      · cases hex : isExtra v
        · simp only [Bool.true_and, Bool.false_or]
          obtain ⟨e, hpe⟩ := hsome v hJv
          have hve : v = rep e := by
            dsimp only [isExtra] at hex; rw [hpe] at hex; dsimp only at hex
            cases hd : decide (v = rep e)
            · rw [hd] at hex; exact Bool.noConfusion hex
            · exact of_decide_eq_true hd
          rw [List.any_eq_true]
          refine ⟨e, List.mem_finRange e, ?_⟩
          have hIe : imgOpt proj (sdiff J isExtra) e = true :=
            (imgOpt_mem_iff proj (sdiff J isExtra) e).mpr ⟨v, by unfold sdiff; simp [hJv, hex], hpe⟩
          simp [hIe, hve]
        · simp
    · -- toPair (fromPair (S, K)) = (S, K)
      rintro ⟨S, K⟩ hp
      unfold pairsList at hp
      rw [List.mem_flatMap] at hp
      obtain ⟨S', hS', hp'⟩ := hp
      rw [List.mem_map] at hp'
      obtain ⟨K', hK', heq⟩ := hp'
      injection heq with hSeq hKeq
      subst S'; subst K'
      have hS_valid : isValidExtra S = true := (List.mem_filter.mp hS').2
      obtain ⟨hS_ex, _, _⟩ := (isValidExtra_iff S).mp hS_valid
      have hR_not_ex : ∀ v : Fin n, imgSubset rep K v = true → isExtra v = false := by
        intro v hv
        unfold imgSubset at hv; rw [List.any_eq_true] at hv
        obtain ⟨e, _, hc⟩ := hv
        have hev : rep e = v := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).2
        unfold isExtra; rw [← hev, hrep_proj e]; simp
      simp only [toPair, fromPair]
      apply Prod.ext
      · apply subset_ext; intro v; simp only [inter, union]
        cases hSv : S v
        · simp only [Bool.false_or]
          cases hRv : imgSubset rep K v
          · rfl
          · simp [hR_not_ex v hRv]
        · simp [hS_ex v hSv]
      · have hsdiff : sdiff (union S (imgSubset rep K)) isExtra = imgSubset rep K := by
          apply subset_ext; intro v; simp only [sdiff, union]
          cases hSv : S v
          · simp only [Bool.false_or]
            cases hRv : imgSubset rep K v
            · rfl
            · simp [hR_not_ex v hRv]
          · cases hRv : imgSubset rep K v
            · simp [hS_ex v hSv]
            · exfalso
              have h1 := hR_not_ex v hRv
              rw [hS_ex v hSv] at h1
              exact Bool.noConfusion h1
        rw [hsdiff]
        apply subset_ext; intro e
        dsimp only
        cases hKe : K e
        · cases h : imgOpt proj (imgSubset rep K) e
          · rfl
          · exfalso
            obtain ⟨v, hRv, hpv⟩ := (imgOpt_mem_iff proj (imgSubset rep K) e).mp h
            unfold imgSubset at hRv; rw [List.any_eq_true] at hRv
            obtain ⟨e', _, hc⟩ := hRv
            have hc' := (Bool.and_eq_true _ _).mp hc
            have hev : rep e' = v := of_decide_eq_true hc'.2
            rw [← hev, hrep_proj e'] at hpv
            injection hpv with hee; subst hee
            rw [hc'.1] at hKe; exact Bool.noConfusion hKe
        · exact (imgOpt_mem_iff proj (imgSubset rep K) e).mpr
            ⟨rep e, by unfold imgSubset; rw [List.any_eq_true]; exact ⟨e, List.mem_finRange e, by simp [hKe]⟩,
              hrep_proj e⟩
  -- Step 2: Exact h-vector decomposition over validExtras
  have hh_decomp : ∀ j : Nat,
      M.hCoeff j = sumInt (validExtras.map (fun S =>
        if card S ≤ j then (contractSub P (imgOpt proj S)).hCoeff (j - card S) else 0)) := by
    intro j
    by_cases hjr : j ≤ r
    · have hjM : j ≤ M.rank := by rw [hrank_eq]; exact hjr
      rw [hCoeff_eq_sumInt M j hjM]
      have hterm : ∀ i, i ∈ List.range (j + 1) →
          negOnePow (j - i) * (binom (M.rank - i) (j - i) : Int) * (M.fCoeff i : Int) =
            sumInt (validExtras.map (fun S =>
              if card S ≤ i then
                negOnePow (j - i) * (binom (r - i) (j - i) : Int) *
                  ((contractSub P (imgOpt proj S)).fCoeff (i - card S) : Int)
              else 0)) := by
        intro i _
        rw [hf_decomp i, hrank_eq, ← sumInt_map_natCast, ← sumInt_map_mul_left]
        apply sumInt_map_congr
        intro S _
        by_cases hSi : card S ≤ i
        · simp [hSi]
        · simp [hSi]
      rw [sumInt_map_congr hterm, sumInt_swap]
      apply sumInt_map_congr
      intro S hS
      have hS_valid : isValidExtra S = true := (List.mem_filter.mp hS).2
      have hIS_ind : P.isIndep (imgOpt proj S) = true := ((isValidExtra_iff S).mp hS_valid).2.2
      have hcardI : card (imgOpt proj S) = card S := (hvalid_props hS_valid).2
      have hrk_PI : (contractSub P (imgOpt proj S)).rank = r - card S := by
        rw [contractSub_rank_of_indep P hIS_ind, hcardI]
      by_cases hSj : card S ≤ j
      · simp only [hSj, ↓reduceIte]
        have hj' : j - card S ≤ (contractSub P (imgOpt proj S)).rank := by rw [hrk_PI]; omega
        rw [hCoeff_eq_sumInt (contractSub P (imgOpt proj S)) (j - card S) hj']
        -- Split range (j + 1) into [0 .. card S - 1] (all 0) and [card S .. j] (shifted range)
        have hrange_split : List.range (j + 1) =
            List.range (card S) ++ (List.range (j - card S + 1)).map (fun t => card S + t) := by
          apply List.ext_getElem
          · simp; omega
          · intro idx h1 h2
            simp only [List.getElem_range]
            by_cases hlt : idx < card S
            · rw [List.getElem_append_left (by simp; omega)]; simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.getElem_map, List.getElem_range, List.length_range]
              omega
        rw [hrange_split, List.map_append, sumInt_append]
        have hzero_left : sumInt ((List.range (card S)).map (fun i =>
            if card S ≤ i then
              negOnePow (j - i) * (binom (r - i) (j - i) : Int) *
                ((contractSub P (imgOpt proj S)).fCoeff (i - card S) : Int)
            else 0)) = 0 := by
          have aux : ∀ l : List Nat, (∀ i, i ∈ l → ¬ (card S ≤ i)) →
              sumInt (l.map (fun i =>
                if card S ≤ i then
                  negOnePow (j - i) * (binom (r - i) (j - i) : Int) *
                    ((contractSub P (imgOpt proj S)).fCoeff (i - card S) : Int)
                else 0)) = 0 := by
            intro l hl
            induction l with
            | nil => rfl
            | cons a rest ih =>
              simp only [List.map_cons, sumInt_cons]
              have ha := hl a List.mem_cons_self
              simp only [ha, ↓reduceIte]
              rw [ih (fun x hx => hl x (List.mem_cons_of_mem a hx))]
              rfl
          exact aux (List.range (card S)) (fun i hi => by simp at hi; omega)
        rw [hzero_left, Int.zero_add, List.map_map]
        apply sumInt_map_congr
        intro t _
        simp only [Function.comp_def]
        have hle : card S ≤ card S + t := by omega
        have heq1 : j - (card S + t) = j - card S - t := by omega
        have heq2 : r - (card S + t) = (contractSub P (imgOpt proj S)).rank - t := by rw [hrk_PI]; omega
        have heq3 : card S + t - card S = t := by omega
        simp only [hle, ↓reduceIte, heq1, heq2, heq3]
      · simp only [hSj, ↓reduceIte]
        have aux : ∀ l : List Nat, (∀ i, i ∈ l → ¬ (card S ≤ i)) →
            sumInt (l.map (fun i =>
              if card S ≤ i then
                negOnePow (j - i) * (binom (r - i) (j - i) : Int) *
                  ((contractSub P (imgOpt proj S)).fCoeff (i - card S) : Int)
              else 0)) = 0 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons a rest ih =>
            simp only [List.map_cons, sumInt_cons]
            have ha := hl a List.mem_cons_self
            simp only [ha, ↓reduceIte]
            rw [ih (fun x hx => hl x (List.mem_cons_of_mem a hx))]
            rfl
        exact aux (List.range (j + 1)) (fun i hi => by simp at hi; omega)
    · -- j > r: both sides are 0!
      have hM0 : M.hCoeff j = 0 := by
        unfold FinMatroid.hCoeff
        have : ¬ (j ≤ M.rank) := by rw [hrank_eq]; exact hjr
        simp [this]
      rw [hM0]
      symm
      have hzero : ∀ S, S ∈ validExtras →
          (if card S ≤ j then (contractSub P (imgOpt proj S)).hCoeff (j - card S) else 0) = 0 := by
        intro S hS
        by_cases hSj : card S ≤ j
        · simp only [hSj, ↓reduceIte]
          have hS_valid : isValidExtra S = true := (List.mem_filter.mp hS).2
          have hIS_ind : P.isIndep (imgOpt proj S) = true := ((isValidExtra_iff S).mp hS_valid).2.2
          have hcardI : card (imgOpt proj S) = card S := (hvalid_props hS_valid).2
          have hrk_PI : (contractSub P (imgOpt proj S)).rank = r - card S := by
            rw [contractSub_rank_of_indep P hIS_ind, hcardI]
          have hI_le : card (imgOpt proj S) ≤ r := by
            rw [← (isIndep_iff P _).mp hIS_ind]; exact rk_le_rank P _
          unfold FinMatroid.hCoeff
          have hgt : ¬ (j - card S ≤ (contractSub P (imgOpt proj S)).rank) := by rw [hrk_PI]; omega
          simp [hgt]
        · simp [hSj]
      have aux : ∀ l : List (Subset n), (∀ S, S ∈ l →
          (if card S ≤ j then (contractSub P (imgOpt proj S)).hCoeff (j - card S) else 0) = 0) →
          sumInt (l.map (fun S => if card S ≤ j then (contractSub P (imgOpt proj S)).hCoeff (j - card S) else 0)) = 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a rest ih =>
          simp only [List.map_cons, sumInt_cons, hl a List.mem_cons_self, Int.zero_add]
          exact ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
      exact aux validExtras hzero
  -- Step 3: Build the pure order ideal `L` of degree `r` in `vx + 1 + n` variables!
  let vx : Nat := ((contractSub P emptySet).gCoeff 1).toNat
  have hvx_bound : ∀ I : Subset m, P.isIndep I = true →
      ((contractSub P I).gCoeff 1).toNat ≤ vx := by
    intro I hI
    by_cases h1 : 1 ≤ r - card I
    · have hle := contraction_nesting_sub P hg_nest hI (sub_empty I) 1 h1
      have h0 := hg_nonneg I hI 1 h1
      have h0e := hg_nonneg emptySet (indep_empty P) 1 (by rw [card_empty]; omega)
      omega
    · -- r - card I = 0: rank of P / I is 0, so hCoeff 1 = 0, gCoeff 1 = -1 ≤ 0, toNat = 0!
      have hrk0 : (contractSub P I).rank = 0 := by
        rw [contractSub_rank_of_indep P hI]; omega
      have hh1 : (contractSub P I).hCoeff 1 = 0 := by
        unfold FinMatroid.hCoeff; rw [hrk0]; simp
      have hg1 : (contractSub P I).gCoeff 1 = -1 := by
        change (contractSub P I).hCoeff 1 - (contractSub P I).hCoeff 0 = -1
        rw [hh1, hCoeff_zero]; rfl
      rw [hg1]; simp
  let sliceList : Subset n → List (Monomial (vx + 1 + n)) := fun S =>
    let I := imgOpt proj S
    let dI := r - card I
    let cI : Nat → Nat := fun k => ((contractSub P I).gCoeff k).toNat
    (colexIdeal vx dI cI).flatMap (fun u =>
      (List.range (dI - monoDeg u + 1)).map (fun c => packMono S u c))
  let L : List (Monomial (vx + 1 + n)) := validExtras.flatMap sliceList
  refine ⟨r, vx + 1 + n, L, ?_, ?_⟩
  · -- Prove IsPureOrderIdeal r L
    have hL_nodup : L.Nodup := by
      apply nodup_flatMap_of hvalidExtras_nodup
      · intro S hS
        have hS_valid : isValidExtra S = true := (List.mem_filter.mp hS).2
        have hIS_ind : P.isIndep (imgOpt proj S) = true := ((isValidExtra_iff S).mp hS_valid).2.2
        unfold sliceList
        apply nodup_flatMap_of (colexIdeal_nodup (hg_mac _ hIS_ind) (hvx_bound _ hIS_ind))
        · intro u _
          exact nodup_map_of_inj_on List.nodup_range (fun _ _ _ _ h => (packMono_inj h).2.2)
        · intro u1 _ u2 _ hne w hw1 hw2
          simp only [List.mem_map] at hw1 hw2
          obtain ⟨c1, _, rfl⟩ := hw1
          obtain ⟨c2, _, heq⟩ := hw2
          exact hne (packMono_inj heq).2.1.symm
      · intro S1 _ S2 _ hne w hw1 hw2
        unfold sliceList at hw1 hw2
        simp only [List.mem_flatMap, List.mem_map] at hw1 hw2
        obtain ⟨u1, _, c1, _, rfl⟩ := hw1
        obtain ⟨u2, _, c2, _, heq⟩ := hw2
        exact hne (packMono_inj heq).1.symm
    have hmem_L : ∀ w : Monomial (vx + 1 + n), w ∈ L ↔
        ∃ S u c, isValidExtra S = true ∧
          u ∈ colexIdeal vx (r - card (imgOpt proj S))
            (fun k => ((contractSub P (imgOpt proj S)).gCoeff k).toNat) ∧
          c ≤ r - card (imgOpt proj S) - monoDeg u ∧
          w = packMono S u c := by
      intro w
      unfold L sliceList
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨S, hS, u, hu, c, hc, rfl⟩
        exact ⟨S, u, c, (List.mem_filter.mp hS).2, hu, by omega, rfl⟩
      · rintro ⟨S, u, c, hSv, hu, hc, rfl⟩
        exact ⟨S, List.mem_filter.mpr ⟨mem_allSubsets S, hSv⟩, u, hu, c, by omega, rfl⟩
    refine ⟨⟨hL_nodup, ?_⟩, ?_, ?_, ?_⟩
    · -- Divisor closure
      intro w hw w' hdiv
      obtain ⟨S, u, c, hSv, hu, hc, rfl⟩ := (hmem_L w).mp hw
      have hIS_ind : P.isIndep (imgOpt proj S) = true := ((isValidExtra_iff S).mp hSv).2.2
      have hu_deg : monoDeg u ≤ r - card (imgOpt proj S) :=
        ((mem_colexIdeal_iff (hg_mac _ hIS_ind) (hvx_bound _ hIS_ind) u).mp hu).1
      -- Extract S', u', c' from w'
      let S' : Subset n := fun v => decide (w' ⟨vx + 1 + v.val, by omega⟩ = 1)
      let u' : Monomial vx := fun i => w' ⟨i.val, by omega⟩
      let c' : Nat := w' ⟨vx, by omega⟩
      have hS'_sub : sub S' S := by
        intro v hS'v
        have hw'1 : w' ⟨vx + 1 + v.val, by omega⟩ = 1 := of_decide_eq_true hS'v
        have hle := hdiv ⟨vx + 1 + v.val, by omega⟩
        unfold packMono at hle
        have h1 : ¬ (vx + 1 + v.val < vx) := by omega
        have h2 : ¬ (vx + 1 + v.val = vx) := by omega
        simp only [h1, h2, ↓reduceDIte] at hle
        have hfin : (⟨vx + 1 + v.val - (vx + 1), by omega⟩ : Fin n) = v :=
          Fin.ext (show vx + 1 + v.val - (vx + 1) = v.val by omega)
        rw [hfin, hw'1] at hle
        cases hSv' : S v
        · rw [hSv'] at hle; simp at hle
        · rfl
      have hS'_valid : isValidExtra S' = true := by
        obtain ⟨hex, hinj, hPind⟩ := (isValidExtra_iff S).mp hSv
        rw [isValidExtra_iff]
        exact ⟨fun v hv => hex v (hS'_sub v hv),
               fun a b ha hb => hinj a b (hS'_sub a ha) (hS'_sub b hb),
               indep_subset P hPind (imgOpt_sub proj hS'_sub)⟩
      have hIS'_ind : P.isIndep (imgOpt proj S') = true := ((isValidExtra_iff S').mp hS'_valid).2.2
      have hI'_sub : sub (imgOpt proj S') (imgOpt proj S) := imgOpt_sub proj hS'_sub
      have hcard_le : card (imgOpt proj S') ≤ card (imgOpt proj S) := card_mono hI'_sub
      have hd_le : r - card (imgOpt proj S) ≤ r - card (imgOpt proj S') := by omega
      have hu'_div : monoDivides u' u := by
        intro i
        have hle := hdiv ⟨i.val, by omega⟩
        unfold packMono at hle
        simp only [i.isLt, ↓reduceDIte] at hle
        exact hle
      have hu'_in_I : u' ∈ colexIdeal vx (r - card (imgOpt proj S))
          (fun k => ((contractSub P (imgOpt proj S)).gCoeff k).toNat) :=
        (colexIdeal_isOrderIdeal (hg_mac _ hIS_ind) (hvx_bound _ hIS_ind)).2 u hu u' hu'_div
      have hu'_in_I' : u' ∈ colexIdeal vx (r - card (imgOpt proj S'))
          (fun k => ((contractSub P (imgOpt proj S')).gCoeff k).toNat) := by
        apply colexIdeal_subset (hg_mac _ hIS_ind) (hvx_bound _ hIS_ind)
          (hg_mac _ hIS'_ind) (hvx_bound _ hIS'_ind) hd_le _ u' hu'_in_I
        intro k hk
        have hgn := contraction_nesting_sub P hg_nest hIS_ind hI'_sub k hk
        omega
      have hc'_le : c' ≤ c := by
        have hle := hdiv ⟨vx, by omega⟩
        unfold packMono at hle
        have h1 : ¬ (vx < vx) := by omega
        simp only [h1, ↓reduceDIte] at hle
        exact hle
      have hu'_deg_le : monoDeg u' ≤ monoDeg u := monoDeg_le_of_divides hu'_div
      have hw'_eq : w' = packMono S' u' c' := by
        funext i
        unfold packMono
        by_cases h1 : i.val < vx
        · simp only [h1, ↓reduceDIte]; rfl
        · by_cases h2 : i.val = vx
          · have hlt : ¬ (vx < vx) := by omega
            simp only [h2, hlt, ↓reduceDIte]
            exact congrArg w' (show i = ⟨vx, by omega⟩ from Fin.ext h2)
          · simp only [h1, h2, ↓reduceDIte]
            have hv_lt : i.val - (vx + 1) < n := by omega
            let v : Fin n := ⟨i.val - (vx + 1), hv_lt⟩
            have hfin : (⟨vx + 1 + v.val, by omega⟩ : Fin (vx + 1 + n)) = i :=
              Fin.ext (by dsimp only [v]; omega)
            have hle := hdiv i
            unfold packMono at hle
            simp only [h1, h2, ↓reduceDIte] at hle
            have hle1 : w' i ≤ 1 := by
              change w' i ≤ if S v then 1 else 0 at hle
              cases hSv' : S v <;> rw [hSv'] at hle <;> simp at hle <;> omega
            rcases Nat.eq_zero_or_pos (w' i) with hw0 | hwpos
            · have hS'f : S' v = false := by simp [S', hfin, hw0]
              change w' i = if S' v then 1 else 0
              simp [hS'f, hw0]
            · have hw1 : w' i = 1 := by omega
              have hS't : S' v = true := by simp [S', hfin, hw1]
              change w' i = if S' v then 1 else 0
              simp [hS't, hw1]
      exact (hmem_L w').mpr ⟨S', u', c', hS'_valid, hu'_in_I', by omega, hw'_eq⟩
    · -- L ≠ []
      intro hnil
      have he_valid : isValidExtra emptySet = true := by
        rw [isValidExtra_iff]
        exact ⟨fun _ h => by simp [emptySet] at h,
               fun _ _ h => by simp [emptySet] at h,
               by rw [imgOpt_empty]; exact indep_empty P⟩
      have h0_mem : colexMono vx 0 0 ∈ colexIdeal vx (r - card (imgOpt proj emptySet))
          (fun k => ((contractSub P (imgOpt proj emptySet)).gCoeff k).toNat) := by
        have hI0 : P.isIndep (imgOpt proj emptySet) = true := ((isValidExtra_iff _).mp he_valid).2.2
        rw [mem_colexIdeal_iff (hg_mac _ hI0) (hvx_bound _ hI0)]
        have hd0 : monoDeg (colexMono vx 0 0) = 0 := colexMono_deg (Or.inl ⟨rfl, rfl⟩)
        exact ⟨by omega, Or.inl hd0⟩
      have hm := (hmem_L (packMono emptySet (colexMono vx 0 0) 0)).mpr
        ⟨emptySet, colexMono vx 0 0, 0, he_valid, h0_mem, Nat.zero_le _, rfl⟩
      rw [hnil] at hm; simp at hm
    · -- Every element has degree ≤ r
      intro w hw
      obtain ⟨S, u, c, hSv, hu, hc, rfl⟩ := (hmem_L w).mp hw
      have hIS_ind : P.isIndep (imgOpt proj S) = true := ((isValidExtra_iff S).mp hSv).2.2
      have hcardI : card (imgOpt proj S) = card S := (hvalid_props hSv).2
      have hI_le_r : card (imgOpt proj S) ≤ r := by
        have h1 := (isIndep_iff P _).mp hIS_ind
        have h2 := rk_le_rank P (imgOpt proj S)
        omega
      have hu_deg : monoDeg u ≤ r - card (imgOpt proj S) :=
        ((mem_colexIdeal_iff (hg_mac _ hIS_ind) (hvx_bound _ hIS_ind) u).mp hu).1
      rw [monoDeg_packMono]
      omega
    · -- Every element extends to degree r in L
      intro w hw
      obtain ⟨S, u, c, hSv, hu, hc, rfl⟩ := (hmem_L w).mp hw
      have hIS_ind : P.isIndep (imgOpt proj S) = true := ((isValidExtra_iff S).mp hSv).2.2
      have hcardI : card (imgOpt proj S) = card S := (hvalid_props hSv).2
      have hI_le_r : card (imgOpt proj S) ≤ r := by
        have h1 := (isIndep_iff P _).mp hIS_ind
        have h2 := rk_le_rank P (imgOpt proj S)
        omega
      have hu_deg : monoDeg u ≤ r - card (imgOpt proj S) :=
        ((mem_colexIdeal_iff (hg_mac _ hIS_ind) (hvx_bound _ hIS_ind) u).mp hu).1
      let ctop := r - card (imgOpt proj S) - monoDeg u
      refine ⟨packMono S u ctop,
              (hmem_L _).mpr ⟨S, u, ctop, hSv, hu, Nat.le_refl _, rfl⟩,
              ?_, ?_⟩
      · rw [monoDeg_packMono]; omega
      · intro i
        unfold packMono
        by_cases h1 : i.val < vx
        · simp [h1]
        · by_cases h2 : i.val = vx
          · simp [h2]; exact hc
          · simp [h1, h2]
  · -- Prove exact layerCount L j = M.hCoeff j for all j : Nat
    intro j
    rw [hh_decomp j]
    unfold layerCount L
    rw [countP_flatMap]
    change (sumNat (validExtras.map (fun S => (sliceList S).countP (fun w => decide (monoDeg w = j)))) : Int) = _
    rw [← sumInt_map_natCast]
    apply sumInt_map_congr
    intro S hS
    have hSv : isValidExtra S = true := (List.mem_filter.mp hS).2
    have hIS_ind : P.isIndep (imgOpt proj S) = true := ((isValidExtra_iff S).mp hSv).2.2
    have hcardI : card (imgOpt proj S) = card S := (hvalid_props hSv).2
    have hI_le_r : card (imgOpt proj S) ≤ r := by
      have h1 := (isIndep_iff P _).mp hIS_ind
      have h2 := rk_le_rank P (imgOpt proj S)
      omega
    have hrk_PI : (contractSub P (imgOpt proj S)).rank = r - card S := by
      rw [contractSub_rank_of_indep P hIS_ind, hcardI]
    unfold sliceList
    let I := imgOpt proj S
    let dI := r - card I
    let cI : Nat → Nat := fun k => ((contractSub P I).gCoeff k).toNat
    rw [countP_flatMap]
    -- Evaluate inner countP for each u ∈ colexIdeal vx dI cI
    have hinner : ∀ u, u ∈ colexIdeal vx dI cI →
        ((List.range (dI - monoDeg u + 1)).map (fun c => packMono S u c)).countP
          (fun w => decide (monoDeg w = j)) =
          if card S ≤ j ∧ j ≤ r ∧ monoDeg u ≤ j - card S then 1 else 0 := by
      intro u hu
      have hu_deg : monoDeg u ≤ dI :=
        ((mem_colexIdeal_iff (hg_mac I hIS_ind) (hvx_bound I hIS_ind) u).mp hu).1
      rw [List.countP_map]
      by_cases hcond : card S ≤ j ∧ j ≤ r ∧ monoDeg u ≤ j - card S
      · simp only [hcond]
        let c0 := j - card S - monoDeg u
        apply countP_eq_of_unique_witness List.nodup_range _ c0
        · rw [List.mem_range]; dsimp only [c0, dI, I]; omega
        · simp [monoDeg_packMono]; dsimp only [c0]; omega
        · intro c _ hc
          simp only [Function.comp_def, monoDeg_packMono, decide_eq_true_eq] at hc
          dsimp only [c0]; omega
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
        rw [List.countP_eq_zero]
        intro c hc
        simp only [List.mem_range] at hc
        simp only [Function.comp_def, monoDeg_packMono, decide_eq_true_eq]
        dsimp only [dI, I] at hc hu_deg
        rw [hcardI] at hc hu_deg
        omega
    change (sumNat ((colexIdeal vx dI cI).map (fun u =>
      ((List.range (dI - monoDeg u + 1)).map (fun c => packMono S u c)).countP
        (fun w => decide (monoDeg w = j)))) : Int) = _
    rw [sumNat_map_congr hinner]
    by_cases hSj : card S ≤ j
    · by_cases hjr : j ≤ r
      · have hcount_eq : sumNat ((colexIdeal vx dI cI).map (fun u =>
            if card S ≤ j ∧ j ≤ r ∧ monoDeg u ≤ j - card S then 1 else 0)) =
            (colexIdeal vx dI cI).countP (fun u => decide (monoDeg u ≤ j - card S)) := by
          have aux : ∀ l : List (Monomial vx),
              sumNat (l.map (fun u => if card S ≤ j ∧ j ≤ r ∧ monoDeg u ≤ j - card S then 1 else 0)) =
                l.countP (fun u => decide (monoDeg u ≤ j - card S)) := by
            intro l
            induction l with
            | nil => rfl
            | cons x rest ih =>
              simp only [List.map_cons, sumNat_cons, List.countP_cons, ih]
              by_cases hx : monoDeg x ≤ j - card S
              · simp [hSj, hjr, hx]; omega
              · simp [hSj, hjr, hx]
          exact aux (colexIdeal vx dI cI)
        rw [hcount_eq]
        simp only [hSj, ↓reduceIte]
        have hlayer_sum : ∀ (l : List (Monomial vx)) (k0 : Nat),
            l.countP (fun u => decide (monoDeg u ≤ k0)) =
              sumNat ((List.range (k0 + 1)).map (fun k => layerCount l k)) := by
          intro l k0
          induction k0 with
          | zero =>
            have hr1 : List.range 1 = [0] := rfl
            rw [hr1, List.map_singleton, sumNat_cons, sumNat_nil, Nat.add_zero]
            unfold layerCount
            congr 1; funext u
            by_cases h : monoDeg u = 0 <;> simp [h] <;> omega
          | succ k0 ih =>
            rw [List.range_succ, List.map_append, List.map_singleton, sumNat_append,
                sumNat_cons, sumNat_nil, Nat.add_zero, ← ih]
            unfold layerCount
            have hadd : ∀ xs : List (Monomial vx),
                xs.countP (fun u => decide (monoDeg u ≤ k0 + 1)) =
                  xs.countP (fun u => decide (monoDeg u ≤ k0)) +
                  xs.countP (fun u => decide (monoDeg u = k0 + 1)) := by
              intro xs
              induction xs with
              | nil => rfl
              | cons a rs ihr =>
                simp only [List.countP_cons, ihr]
                by_cases h1 : monoDeg a ≤ k0
                · have h2 : monoDeg a ≤ k0 + 1 := by omega
                  have h3 : ¬ (monoDeg a = k0 + 1) := by omega
                  simp [h1, h2, h3]; omega
                · by_cases h3 : monoDeg a = k0 + 1
                  · have h2 : monoDeg a ≤ k0 + 1 := by omega
                    have h1f : decide (monoDeg a ≤ k0) = false := decide_eq_false h1
                    have h2t : decide (monoDeg a ≤ k0 + 1) = true := decide_eq_true h2
                    have h3t : decide (monoDeg a = k0 + 1) = true := decide_eq_true h3
                    rw [h1f, h2t, h3t]; simp; omega
                  · have h2 : ¬ (monoDeg a ≤ k0 + 1) := by omega
                    simp [h1, h2, h3]
            exact hadd l
        rw [hlayer_sum, ← sumInt_map_natCast, ← gCoeff_sum (contractSub P I) (j - card S)]
        apply sumInt_map_congr
        intro k hk
        simp only [List.mem_range] at hk
        rw [colexIdeal_layerCount (hg_mac I hIS_ind) (hvx_bound I hIS_ind) k]
        have hkd : k ≤ dI := by dsimp only [dI, I]; omega
        rw [ite_eq_left_iff.mpr (fun hn => absurd hkd hn)]
        have hgn := hg_nonneg I hIS_ind k hkd
        omega
      · have hl0 : sumNat ((colexIdeal vx dI cI).map (fun u =>
            if card S ≤ j ∧ j ≤ r ∧ monoDeg u ≤ j - card S then 1 else 0)) = 0 := by
          have aux : ∀ l : List (Monomial vx),
              sumNat (l.map (fun u => if card S ≤ j ∧ j ≤ r ∧ monoDeg u ≤ j - card S then 1 else 0)) = 0 := by
            intro l; induction l with
            | nil => rfl
            | cons x rest ih =>
              rw [List.map_cons, sumNat_cons]
              have hnot : ¬ (card S ≤ j ∧ j ≤ r ∧ monoDeg x ≤ j - card S) := fun h => hjr h.2.1
              rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), Nat.zero_add]
              exact ih
          exact aux _
        rw [hl0]
        simp only [hSj, ↓reduceIte]
        change (0 : Int) = (contractSub P I).hCoeff (j - card S)
        symm
        unfold FinMatroid.hCoeff
        have hgt : ¬ (j - card S ≤ (contractSub P I).rank) := by
          change ¬ (j - card S ≤ (contractSub P (imgOpt proj S)).rank)
          rw [hrk_PI]; omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hgt)]
    · have hl0 : sumNat ((colexIdeal vx dI cI).map (fun u =>
          if card S ≤ j ∧ j ≤ r ∧ monoDeg u ≤ j - card S then 1 else 0)) = 0 := by
        have aux : ∀ l : List (Monomial vx),
            sumNat (l.map (fun u => if card S ≤ j ∧ j ≤ r ∧ monoDeg u ≤ j - card S then 1 else 0)) = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons x rest ih =>
            rw [List.map_cons, sumNat_cons]
            have hnot : ¬ (card S ≤ j ∧ j ≤ r ∧ monoDeg x ≤ j - card S) := fun h => hSj h.1
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), Nat.zero_add]
            exact ih
        exact aux _
      rw [hl0]
      simp only [hSj, ↓reduceIte]
      rfl

end StanleyRank5.NestedColex
