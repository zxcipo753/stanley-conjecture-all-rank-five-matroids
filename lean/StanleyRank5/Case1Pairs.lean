import StanleyRank5.SpecGate
import StanleyRank5.Macaulay
import StanleyRank5.Colex
import StanleyRank5.MatroidBasic
import StanleyRank5.NestedColex
import StanleyRank5.CircuitAndSign
import StanleyRank5.CogirthSix
import StanleyRank5.FibrePurity

namespace StanleyRank5.Case1Pairs

open StanleyRank5.SpecGate
open StanleyRank5.Macaulay
open StanleyRank5.Colex
open StanleyRank5.MatroidBasic
open StanleyRank5.NestedColex
open StanleyRank5.CircuitAndSign
open StanleyRank5.CogirthSix
open StanleyRank5.FibrePurity

/-! # Section 1: Linear Order `ltE`, Monomial Embeddings & Small-Rank `h`-Vector Formulas -/

/-- Strict linear order on `Fin n` by nondecreasing fundamental support size `|P_i|`,
    breaking ties by `i.val`. -/
def ltE {n : Nat} (M : FinMatroid n) (B : Subset n) (i j : Fin n) : Bool :=
  decide (card (fundSupp M B i) < card (fundSupp M B j) ∨
    (card (fundSupp M B i) = card (fundSupp M B j) ∧ i.val < j.val))

theorem ltE_irrefl {n : Nat} (M : FinMatroid n) (B : Subset n) (i : Fin n) :
    ltE M B i i = false := by
  unfold ltE; apply decide_eq_false; omega

theorem ltE_asym {n : Nat} (M : FinMatroid n) (B : Subset n) {i j : Fin n}
    (h : ltE M B i j = true) : ltE M B j i = false := by
  unfold ltE at h ⊢
  have h1 := of_decide_eq_true h
  apply decide_eq_false; omega

theorem ltE_trans {n : Nat} (M : FinMatroid n) (B : Subset n) {i j k : Fin n}
    (h1 : ltE M B i j = true) (h2 : ltE M B j k = true) : ltE M B i k = true := by
  unfold ltE at h1 h2 ⊢
  have p1 := of_decide_eq_true h1
  have p2 := of_decide_eq_true h2
  apply decide_eq_true; omega

theorem ltE_total {n : Nat} (M : FinMatroid n) (B : Subset n) {i j : Fin n}
    (hne : i ≠ j) : ltE M B i j = true ∨ ltE M B j i = true := by
  unfold ltE
  have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
  by_cases h1 : card (fundSupp M B i) < card (fundSupp M B j)
  · left; exact decide_eq_true (Or.inl h1)
  · by_cases h2 : card (fundSupp M B j) < card (fundSupp M B i)
    · right; exact decide_eq_true (Or.inl h2)
    · have heq : card (fundSupp M B i) = card (fundSupp M B j) := by omega
      by_cases h3 : i.val < j.val
      · left; exact decide_eq_true (Or.inr ⟨heq, h3⟩)
      · right; exact decide_eq_true (Or.inr ⟨heq.symm, by omega⟩)

theorem card_fundSupp_le_of_ltE {n : Nat} (M : FinMatroid n) (B : Subset n) {i j : Fin n}
    (h : ltE M B i j = true) : card (fundSupp M B i) ≤ card (fundSupp M B j) := by
  unfold ltE at h
  rcases of_decide_eq_true h with h1 | ⟨h2, _⟩ <;> omega

/-- Insertion sort into strictly increasing `ltE` order. -/
def insertLt {n : Nat} (M : FinMatroid n) (B : Subset n) (x : Fin n) : List (Fin n) → List (Fin n)
  | [] => [x]
  | y :: ys => if ltE M B x y then x :: y :: ys else y :: insertLt M B x ys

def sortLt {n : Nat} (M : FinMatroid n) (B : Subset n) : List (Fin n) → List (Fin n)
  | [] => []
  | x :: xs => insertLt M B x (sortLt M B xs)

/-- Sorted list of elements of `S` in increasing `ltE M B` order. -/
def sortedElems {n : Nat} (M : FinMatroid n) (B S : Subset n) : List (Fin n) :=
  sortLt M B ((List.finRange n).filter S)

theorem mem_insertLt {n : Nat} (M : FinMatroid n) (B : Subset n) (x : Fin n) :
    ∀ (l : List (Fin n)) (z : Fin n), z ∈ insertLt M B x l ↔ z = x ∨ z ∈ l := by
  intro l; induction l with
  | nil => intro z; simp [insertLt]
  | cons y ys ih =>
    intro z; unfold insertLt
    cases ltE M B x y
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih z]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
    · simp only [↓reduceIte, List.mem_cons]

theorem mem_sortLt {n : Nat} (M : FinMatroid n) (B : Subset n) :
    ∀ (l : List (Fin n)) (z : Fin n), z ∈ sortLt M B l ↔ z ∈ l := by
  intro l; induction l with
  | nil => intro z; simp [sortLt]
  | cons x xs ih =>
    intro z; unfold sortLt; rw [mem_insertLt, ih, List.mem_cons]

theorem length_insertLt {n : Nat} (M : FinMatroid n) (B : Subset n) (x : Fin n) :
    ∀ l : List (Fin n), (insertLt M B x l).length = l.length + 1 := by
  intro l; induction l with
  | nil => rfl
  | cons y ys ih =>
    unfold insertLt; cases ltE M B x y <;> simp [ih]

theorem length_sortLt {n : Nat} (M : FinMatroid n) (B : Subset n) :
    ∀ l : List (Fin n), (sortLt M B l).length = l.length := by
  intro l; induction l with
  | nil => rfl
  | cons x xs ih => unfold sortLt; rw [length_insertLt, ih, List.length_cons]

theorem nodup_insertLt {n : Nat} (M : FinMatroid n) (B : Subset n) (x : Fin n) :
    ∀ {l : List (Fin n)}, l.Nodup → x ∉ l → (insertLt M B x l).Nodup := by
  intro l; induction l with
  | nil => intro _ _; exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | cons y ys ih =>
    intro hnd hnx
    have ⟨hny, hndys⟩ := List.nodup_cons.mp hnd
    have hxy : x ≠ y := fun h => hnx (by rw [h]; exact List.mem_cons_self)
    have hnxys : x ∉ ys := fun h => hnx (List.mem_cons_of_mem y h)
    unfold insertLt; cases ltE M B x y
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hndys hnxys⟩
      rcases (mem_insertLt M B x ys y).mp hm with rfl | hys
      · exact hxy rfl
      · exact hny hys
    · simp only [↓reduceIte]; exact List.nodup_cons.mpr ⟨hnx, hnd⟩

theorem nodup_sortLt {n : Nat} (M : FinMatroid n) (B : Subset n) :
    ∀ {l : List (Fin n)}, l.Nodup → (sortLt M B l).Nodup := by
  intro l; induction l with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro hnd
    have ⟨hnx, hndxs⟩ := List.nodup_cons.mp hnd
    exact nodup_insertLt M B x (ih hndxs) (fun hm => hnx ((mem_sortLt M B xs x).mp hm))

/-- Predicate asserting a list is strictly sorted by `ltE M B`. -/
def IsSortedLt {n : Nat} (M : FinMatroid n) (B : Subset n) : List (Fin n) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, ltE M B x y = true) ∧ IsSortedLt M B xs

theorem isSortedLt_insertLt {n : Nat} (M : FinMatroid n) (B : Subset n) (x : Fin n) :
    ∀ {l : List (Fin n)}, IsSortedLt M B l → x ∉ l → IsSortedLt M B (insertLt M B x l) := by
  intro l; induction l with
  | nil => intro _ _; exact ⟨fun _ hm => absurd hm List.not_mem_nil, trivial⟩
  | cons y ys ih =>
    intro ⟨hy_all, hys_s⟩ hnx
    have hxy : x ≠ y := fun h => hnx (by rw [h]; exact List.mem_cons_self)
    have hnxys : x ∉ ys := fun h => hnx (List.mem_cons_of_mem y h)
    unfold insertLt
    cases hlt : ltE M B x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hyx : ltE M B y x = true := by
        rcases ltE_total M B hxy with h1 | h2
        · rw [hlt] at h1; exact Bool.noConfusion h1
        · exact h2
      refine ⟨fun z hz => ?_, ih hys_s hnxys⟩
      rcases (mem_insertLt M B x ys z).mp hz with rfl | hzys
      · exact hyx
      · exact hy_all z hzys
    · simp only [↓reduceIte]
      refine ⟨fun z hz => ?_, ⟨hy_all, hys_s⟩⟩
      rw [List.mem_cons] at hz
      rcases hz with rfl | hzys
      · exact hlt
      · exact ltE_trans M B hlt (hy_all z hzys)

theorem isSortedLt_sortLt {n : Nat} (M : FinMatroid n) (B : Subset n) :
    ∀ {l : List (Fin n)}, l.Nodup → IsSortedLt M B (sortLt M B l) := by
  intro l; induction l with
  | nil => intro _; exact trivial
  | cons x xs ih =>
    intro hnd
    have ⟨hnx, hndxs⟩ := List.nodup_cons.mp hnd
    exact isSortedLt_insertLt M B x (ih hndxs) (fun hm => hnx ((mem_sortLt M B xs x).mp hm))

theorem mem_sortedElems_iff {n : Nat} (M : FinMatroid n) (B S : Subset n) (x : Fin n) :
    x ∈ sortedElems M B S ↔ S x = true := by
  unfold sortedElems
  rw [mem_sortLt, List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange x, h⟩⟩

theorem length_sortedElems {n : Nat} (M : FinMatroid n) (B S : Subset n) :
    (sortedElems M B S).length = card S := by
  unfold sortedElems card
  rw [length_sortLt, ← countP_eq_length_filter]

theorem nodup_sortedElems {n : Nat} (M : FinMatroid n) (B S : Subset n) :
    (sortedElems M B S).Nodup :=
  nodup_sortLt M B (nodup_filter (List.nodup_finRange n) S)

theorem isSortedLt_sortedElems {n : Nat} (M : FinMatroid n) (B S : Subset n) :
    IsSortedLt M B (sortedElems M B S) :=
  isSortedLt_sortLt M B (nodup_filter (List.nodup_finRange n) S)

theorem sortedElems_pair {n : Nat} (M : FinMatroid n) (B S : Subset n) (hc : card S = 2) :
    ∃ i0 i1 : Fin n, sortedElems M B S = [i0, i1] ∧ ltE M B i0 i1 = true ∧ i0 ≠ i1 ∧
      S = union (sing i0) (sing i1) := by
  have hlen : (sortedElems M B S).length = 2 := by rw [length_sortedElems, hc]
  have hs := isSortedLt_sortedElems M B S
  cases hl : sortedElems M B S with
  | nil => rw [hl] at hlen; simp at hlen
  | cons i0 r1 =>
    cases r1 with
    | nil => rw [hl] at hlen; simp at hlen
    | cons i1 r2 =>
      cases r2 with
      | cons _ _ => rw [hl] at hlen; simp at hlen
      | nil =>
        rw [hl] at hs
        have hlt : ltE M B i0 i1 = true := hs.1 i1 List.mem_cons_self
        have hne : i0 ≠ i1 := fun h => by subst h; rw [ltE_irrefl] at hlt; exact Bool.noConfusion hlt
        refine ⟨i0, i1, rfl, hlt, hne, ?_⟩
        apply subset_ext; intro x
        cases hSx : S x
        · unfold union sing
          have hnm : x ∉ sortedElems M B S := fun hm => by
            have := (mem_sortedElems_iff M B S x).mp hm; rw [hSx] at this; exact Bool.noConfusion this
          rw [hl] at hnm
          have hx0 : x ≠ i0 := fun h => hnm (by rw [h]; exact List.mem_cons_self)
          have hx1 : x ≠ i1 := fun h => hnm (by rw [h]; exact List.mem_cons_of_mem i0 List.mem_cons_self)
          simp [hx0, hx1]
        · have hm : x ∈ sortedElems M B S := (mem_sortedElems_iff M B S x).mpr hSx
          rw [hl, List.mem_cons, List.mem_singleton] at hm
          unfold union sing
          rcases hm with rfl | rfl <;> simp

theorem sortedElems_triple {n : Nat} (M : FinMatroid n) (B S : Subset n) (hc : card S = 3) :
    ∃ i0 i1 i2 : Fin n, sortedElems M B S = [i0, i1, i2] ∧
      ltE M B i0 i1 = true ∧ ltE M B i1 i2 = true ∧ ltE M B i0 i2 = true ∧
      i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧
      S = ins i0 (ins i1 (sing i2)) := by
  have hlen : (sortedElems M B S).length = 3 := by rw [length_sortedElems, hc]
  have hs := isSortedLt_sortedElems M B S
  cases hl : sortedElems M B S with
  | nil => rw [hl] at hlen; simp at hlen
  | cons i0 r1 =>
    cases r1 with
    | nil => rw [hl] at hlen; simp at hlen
    | cons i1 r2 =>
      cases r2 with
      | nil => rw [hl] at hlen; simp at hlen
      | cons i2 r3 =>
        cases r3 with
        | cons _ _ => rw [hl] at hlen; simp at hlen
        | nil =>
          rw [hl] at hs
          have h01 : ltE M B i0 i1 = true := hs.1 i1 List.mem_cons_self
          have h02 : ltE M B i0 i2 = true := hs.1 i2 (List.mem_cons_of_mem i1 List.mem_cons_self)
          have h12 : ltE M B i1 i2 = true := hs.2.1 i2 List.mem_cons_self
          have hne01 : i0 ≠ i1 := fun h => by subst h; rw [ltE_irrefl] at h01; exact Bool.noConfusion h01
          have hne02 : i0 ≠ i2 := fun h => by subst h; rw [ltE_irrefl] at h02; exact Bool.noConfusion h02
          have hne12 : i1 ≠ i2 := fun h => by subst h; rw [ltE_irrefl] at h12; exact Bool.noConfusion h12
          refine ⟨i0, i1, i2, rfl, h01, h12, h02, hne01, hne02, hne12, ?_⟩
          apply subset_ext; intro x
          cases hSx : S x
          · unfold ins sing
            have hnm : x ∉ sortedElems M B S := fun hm => by
              have := (mem_sortedElems_iff M B S x).mp hm; rw [hSx] at this; exact Bool.noConfusion this
            rw [hl] at hnm
            have hx0 : x ≠ i0 := fun h => hnm (by rw [h]; exact List.mem_cons_self)
            have hx1 : x ≠ i1 := fun h => hnm (by rw [h]; exact List.mem_cons_of_mem i0 List.mem_cons_self)
            have hx2 : x ≠ i2 := fun h => hnm (by rw [h]; exact List.mem_cons_of_mem i0 (List.mem_cons_of_mem i1 List.mem_cons_self))
            simp [hx0, hx1, hx2]
          · have hm : x ∈ sortedElems M B S := (mem_sortedElems_iff M B S x).mpr hSx
            rw [hl] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            unfold ins sing
            rcases hm with rfl | rfl | rfl <;> simp

theorem sortedElems_quad {n : Nat} (M : FinMatroid n) (B S : Subset n) (hc : card S = 4) :
    ∃ i0 i1 i2 i3 : Fin n, sortedElems M B S = [i0, i1, i2, i3] ∧
      ltE M B i0 i1 = true ∧ ltE M B i1 i2 = true ∧ ltE M B i2 i3 = true ∧
      i0 ≠ i1 ∧ i0 ≠ i2 ∧ i0 ≠ i3 ∧ i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 ∧
      S = ins i0 (ins i1 (ins i2 (sing i3))) := by
  have hlen : (sortedElems M B S).length = 4 := by rw [length_sortedElems, hc]
  have hs := isSortedLt_sortedElems M B S
  cases hl : sortedElems M B S with
  | nil => rw [hl] at hlen; simp at hlen
  | cons i0 r1 =>
    cases r1 with
    | nil => rw [hl] at hlen; simp at hlen
    | cons i1 r2 =>
      cases r2 with
      | nil => rw [hl] at hlen; simp at hlen
      | cons i2 r3 =>
        cases r3 with
        | nil => rw [hl] at hlen; simp at hlen
        | cons i3 r4 =>
          cases r4 with
          | cons _ _ => rw [hl] at hlen; simp at hlen
          | nil =>
            rw [hl] at hs
            have h01 : ltE M B i0 i1 = true := hs.1 i1 List.mem_cons_self
            have h02 : ltE M B i0 i2 = true := hs.1 i2 (List.mem_cons_of_mem i1 List.mem_cons_self)
            have h03 : ltE M B i0 i3 = true := hs.1 i3 (List.mem_cons_of_mem i1 (List.mem_cons_of_mem i2 List.mem_cons_self))
            have h12 : ltE M B i1 i2 = true := hs.2.1 i2 List.mem_cons_self
            have h13 : ltE M B i1 i3 = true := hs.2.1 i3 (List.mem_cons_of_mem i2 List.mem_cons_self)
            have h23 : ltE M B i2 i3 = true := hs.2.2.1 i3 List.mem_cons_self
            have hne01 : i0 ≠ i1 := fun h => by subst h; rw [ltE_irrefl] at h01; exact Bool.noConfusion h01
            have hne02 : i0 ≠ i2 := fun h => by subst h; rw [ltE_irrefl] at h02; exact Bool.noConfusion h02
            have hne03 : i0 ≠ i3 := fun h => by subst h; rw [ltE_irrefl] at h03; exact Bool.noConfusion h03
            have hne12 : i1 ≠ i2 := fun h => by subst h; rw [ltE_irrefl] at h12; exact Bool.noConfusion h12
            have hne13 : i1 ≠ i3 := fun h => by subst h; rw [ltE_irrefl] at h13; exact Bool.noConfusion h13
            have hne23 : i2 ≠ i3 := fun h => by subst h; rw [ltE_irrefl] at h23; exact Bool.noConfusion h23
            refine ⟨i0, i1, i2, i3, rfl, h01, h12, h23, hne01, hne02, hne03, hne12, hne13, hne23, ?_⟩
            apply subset_ext; intro x
            cases hSx : S x
            · unfold ins sing
              have hnm : x ∉ sortedElems M B S := fun hm => by
                have := (mem_sortedElems_iff M B S x).mp hm; rw [hSx] at this; exact Bool.noConfusion this
              rw [hl] at hnm
              have hx0 : x ≠ i0 := fun h => hnm (by rw [h]; exact List.mem_cons_self)
              have hx1 : x ≠ i1 := fun h => hnm (by rw [h]; exact List.mem_cons_of_mem i0 List.mem_cons_self)
              have hx2 : x ≠ i2 := fun h => hnm (by rw [h]; exact List.mem_cons_of_mem i0 (List.mem_cons_of_mem i1 List.mem_cons_self))
              have hx3 : x ≠ i3 := fun h => hnm (by rw [h]; exact List.mem_cons_of_mem i0 (List.mem_cons_of_mem i1 (List.mem_cons_of_mem i2 List.mem_cons_self)))
              simp [hx0, hx1, hx2, hx3]
            · have hm : x ∈ sortedElems M B S := (mem_sortedElems_iff M B S x).mpr hSx
              rw [hl] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              unfold ins sing
              rcases hm with rfl | rfl | rfl | rfl <;> simp

/-- Unit monomial `e_i` in `n` variables. -/
def unitMono {n : Nat} (i : Fin n) : Monomial n := fun x => if x = i then 1 else 0

theorem monoDeg_unitMono {n : Nat} (i : Fin n) : monoDeg (unitMono i) = 1 := by
  have := monoDeg_update (zeroMono (n := n)) i 1
  rw [monoDeg_zero] at this
  change monoDeg (unitMono i) + 0 = 0 + 1 at this; omega

theorem unitMono_inj {n : Nat} {i j : Fin n} (h : unitMono i = unitMono j) : i = j := by
  have h1 := congrFun h i; unfold unitMono at h1; simp at h1
  exact Classical.byContradiction fun hne => by simp [hne] at h1

theorem unitMono_ne_zero {n : Nat} (i : Fin n) : unitMono i ≠ zeroMono := by
  intro h; have := congrFun h i; unfold unitMono zeroMono at this; simp at this

/-- Embed a 2-variable monomial `(a, b)` onto distinct coordinates `(i0, i1)` in `Monomial n`. -/
def embed2 {n : Nat} (i0 i1 : Fin n) (u : Monomial 2) : Monomial n :=
  fun x => if x = i0 then u ⟨0, by decide⟩ else if x = i1 then u ⟨1, by decide⟩ else 0

theorem embed2_inj {n : Nat} {i0 i1 : Fin n} (hne : i0 ≠ i1) {u v : Monomial 2}
    (h : embed2 i0 i1 u = embed2 i0 i1 v) : u = v := by
  funext ⟨k, hk⟩
  have hc : k = 0 ∨ k = 1 := by omega
  rcases hc with rfl | rfl
  · have h0 := congrFun h i0; unfold embed2 at h0; simp at h0; exact h0
  · have h1 := congrFun h i1; unfold embed2 at h1; simp [hne.symm] at h1; exact h1

theorem monoDeg_embed2 {n : Nat} {i0 i1 : Fin n} (hne : i0 ≠ i1) (u : Monomial 2) :
    monoDeg (embed2 i0 i1 u) = monoDeg u := by
  have h1 := monoDeg_update (zeroMono (n := n)) i1 (u ⟨1, by decide⟩)
  rw [monoDeg_zero] at h1
  let v1 : Monomial n := fun x => if x = i1 then u ⟨1, by decide⟩ else 0
  have hv1_deg : monoDeg v1 = u ⟨1, by decide⟩ := by
    change monoDeg v1 + 0 = 0 + u ⟨1, by decide⟩ at h1; omega
  have h2 := monoDeg_update v1 i0 (u ⟨0, by decide⟩)
  have hv1_i0 : v1 i0 = 0 := by unfold v1; simp [hne]
  rw [hv1_i0, hv1_deg] at h2
  have heq : (fun x => if x = i0 then u ⟨0, by decide⟩ else v1 x) = embed2 i0 i1 u := by
    funext x; unfold embed2 v1; rfl
  rw [heq] at h2
  have hu2 : monoDeg u = u ⟨0, by decide⟩ + u ⟨1, by decide⟩ := by
    simp [monoDeg_eq_sumNat, List.finRange_succ, sumNat_cons, sumNat_nil]
  omega

theorem embed2_divides_iff {n : Nat} {i0 i1 : Fin n} (hne : i0 ≠ i1) (u v : Monomial 2) :
    monoDivides (embed2 i0 i1 u) (embed2 i0 i1 v) ↔ monoDivides u v := by
  constructor
  · intro h ⟨k, hk⟩
    have hc : k = 0 ∨ k = 1 := by omega
    rcases hc with rfl | rfl
    · have := h i0; unfold embed2 at this; simp at this; exact this
    · have := h i1; unfold embed2 at this; simp [hne.symm] at this; exact this
  · intro h x; unfold embed2
    by_cases h0 : x = i0
    · simp [h0]; exact h ⟨0, by decide⟩
    · by_cases h1 : x = i1
      · subst h1; simp [hne.symm]; exact h ⟨1, by decide⟩
      · simp [h0, h1]

theorem supportedOn_embed2 {n : Nat} {i0 i1 : Fin n} {S : Subset n}
    (h0 : S i0 = true) (h1 : S i1 = true) (u : Monomial 2) :
    SupportedOn S (embed2 i0 i1 u) := by
  intro x hSx; unfold embed2
  have hx0 : x ≠ i0 := fun h => by rw [h, h0] at hSx; exact Bool.noConfusion hSx
  have hx1 : x ≠ i1 := fun h => by rw [h, h1] at hSx; exact Bool.noConfusion hSx
  simp [hx0, hx1]

theorem isPureOrderIdeal_map_embed2 {n : Nat} {i0 i1 : Fin n} (hne : i0 ≠ i1)
    {d : Nat} {L : List (Monomial 2)} (hL : IsPureOrderIdeal d L) :
    IsPureOrderIdeal d (L.map (embed2 i0 i1)) ∧
    ∀ j : Nat, layerCount (L.map (embed2 i0 i1)) j = layerCount L j := by
  have hnd : (L.map (embed2 i0 i1)).Nodup :=
    nodup_map_of_inj_on hL.1.1 (fun _ _ _ _ h => embed2_inj hne h)
  have hdown : ∀ w ∈ L.map (embed2 i0 i1), ∀ v : Monomial n, monoDivides v w → v ∈ L.map (embed2 i0 i1) := by
    intro w hw v hdiv
    rw [List.mem_map] at hw ⊢
    obtain ⟨u, hu, rfl⟩ := hw
    let v2 : Monomial 2 := fun k => if k.val = 0 then v i0 else v i1
    have hv_eq : v = embed2 i0 i1 v2 := by
      funext x; unfold embed2 v2
      by_cases hx0 : x = i0
      · subst hx0; simp
      · by_cases hx1 : x = i1
        · subst hx1; simp [hx0]
        · simp [hx0, hx1]
          have h0 := hdiv x; unfold embed2 at h0; simp [hx0, hx1] at h0; exact h0
    have hdiv2 : monoDivides v2 u := by
      rw [← embed2_divides_iff hne, ← hv_eq]; exact hdiv
    exact ⟨v2, hL.1.2 u hu v2 hdiv2, hv_eq.symm⟩
  have hneL : L.map (embed2 i0 i1) ≠ [] := by
    cases L with | nil => exact absurd rfl hL.2.1 | cons _ _ => simp
  have hdeg : ∀ w ∈ L.map (embed2 i0 i1), monoDeg w ≤ d := by
    intro w hw; rw [List.mem_map] at hw; obtain ⟨u, hu, rfl⟩ := hw
    rw [monoDeg_embed2 hne]; exact hL.2.2.1 u hu
  have hpure : ∀ w ∈ L.map (embed2 i0 i1), ∃ w' ∈ L.map (embed2 i0 i1), monoDeg w' = d ∧ monoDivides w w' := by
    intro w hw; rw [List.mem_map] at hw; obtain ⟨u, hu, rfl⟩ := hw
    obtain ⟨u', hu', hdeg', hdiv'⟩ := hL.2.2.2 u hu
    exact ⟨embed2 i0 i1 u', List.mem_map.mpr ⟨u', hu', rfl⟩,
      by rw [monoDeg_embed2 hne]; exact hdeg', (embed2_divides_iff hne u u').mpr hdiv'⟩
  have hlay : ∀ j : Nat, layerCount (L.map (embed2 i0 i1)) j = layerCount L j := by
    intro j; unfold layerCount; rw [List.countP_map]
    have aux : ∀ ls : List (Monomial 2),
        ls.countP ((fun u => decide (monoDeg u = j)) ∘ embed2 i0 i1) =
        ls.countP (fun u => decide (monoDeg u = j)) := by
      intro ls; induction ls with
      | nil => rfl
      | cons u r ih => rw [List.countP_cons, List.countP_cons, ih]; simp only [Function.comp, monoDeg_embed2 hne]
    exact aux L
  exact ⟨⟨⟨hnd, hdown⟩, hneL, hdeg, hpure⟩, hlay⟩

/-- Embed a 3-variable monomial `(a, b, c)` onto distinct coordinates `(i0, i1, i2)` in `Monomial n`. -/
def embed3 {n : Nat} (i0 i1 i2 : Fin n) (a b c : Nat) : Monomial n :=
  fun x => if x = i0 then a else if x = i1 then b else if x = i2 then c else 0

theorem monoDeg_embed3 {n : Nat} {i0 i1 i2 : Fin n} (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (a b c : Nat) : monoDeg (embed3 i0 i1 i2 a b c) = a + b + c := by
  let v2 : Monomial n := fun x => if x = i2 then c else 0
  have hv2 : monoDeg v2 = c := by
    have := monoDeg_update (zeroMono (n := n)) i2 c; rw [monoDeg_zero] at this
    change monoDeg v2 + 0 = 0 + c at this; omega
  let v1 : Monomial n := fun x => if x = i1 then b else v2 x
  have hv1 : monoDeg v1 = b + c := by
    have := monoDeg_update v2 i1 b
    have hvi : v2 i1 = 0 := by unfold v2; simp [h12]
    rw [hvi, hv2] at this; change monoDeg v1 + 0 = c + b at this; omega
  have h0 := monoDeg_update v1 i0 a
  have hvi0 : v1 i0 = 0 := by unfold v1 v2; simp [h01, h02]
  rw [hvi0, hv1] at h0
  have heq : (fun x => if x = i0 then a else v1 x) = embed3 i0 i1 i2 a b c := by
    funext x; unfold embed3 v1 v2; rfl
  rw [heq] at h0; omega

/-! ### Computable Boolean helpers & Elementary `fCoeff` / `hCoeff` identities -/

/-- Computable equality test on `Monomial n`. -/
def monoEqB {n : Nat} (u v : Monomial n) : Bool :=
  (List.finRange n).all (fun x => decide (u x = v x))

theorem monoEqB_iff {n : Nat} (u v : Monomial n) : monoEqB u v = true ↔ u = v := by
  unfold monoEqB; rw [List.all_eq_true]
  constructor
  · intro h; funext x; exact of_decide_eq_true (h x (List.mem_finRange x))
  · intro h x _; rw [h]; exact decide_eq_true rfl

/-- Computable membership test in `List (Monomial n)`. -/
def memMonoB {n : Nat} (u : Monomial n) (L : List (Monomial n)) : Bool :=
  L.any (monoEqB u)

theorem memMonoB_iff {n : Nat} (u : Monomial n) (L : List (Monomial n)) :
    memMonoB u L = true ↔ u ∈ L := by
  unfold memMonoB; rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hvL, heq⟩; rw [(monoEqB_iff u v).mp heq]; exact hvL
  · intro hu; exact ⟨u, hu, (monoEqB_iff u u).mpr rfl⟩

/-- Computable equality test on `Subset n`. -/
def subEqB {n : Nat} (A B : Subset n) : Bool :=
  (List.finRange n).all (fun x => A x == B x)

theorem subEqB_iff {n : Nat} (A B : Subset n) : subEqB A B = true ↔ A = B := by
  unfold subEqB; rw [List.all_eq_true]
  constructor
  · intro h; apply subset_ext; intro x; exact beq_iff_eq.mp (h x (List.mem_finRange x))
  · intro h x _; rw [h]; exact beq_self_eq_true _

/-- Computable subset test on `Subset n`. -/
def subLeB {n : Nat} (A B : Subset n) : Bool :=
  (List.finRange n).all (fun x => !A x || B x)

theorem subLeB_iff {n : Nat} (A B : Subset n) : subLeB A B = true ↔ sub A B := by
  unfold subLeB; rw [List.all_eq_true]
  constructor
  · intro h x hx; have := h x (List.mem_finRange x); simp [hx] at this; exact this
  · intro h x _; cases hx : A x; simp; simp [h x hx]

/-- Non-loops of a finite matroid `M`. -/
def nonloops {n : Nat} (M : FinMatroid n) : Subset n :=
  fun x => decide (M.rk (sing x) ≠ 0)

theorem mem_nonloops_iff {n : Nat} (M : FinMatroid n) (x : Fin n) :
    nonloops M x = true ↔ ¬ IsLoop M x := by
  unfold nonloops IsLoop
  exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

theorem restrictSub_rk {n : Nat} (M : FinMatroid n) (A X : Subset n) :
    (restrictSub M A).rk X = M.rk (inter X A) := rfl

theorem compl_to_false {n : Nat} {B : Subset n} {x : Fin n} (h : compl B x = true) : B x = false := by
  unfold compl at h; cases hb : B x; rfl; simp [hb] at h

theorem card_lt_of_sub_ne {n : Nat} {A B : Subset n} (hsub : sub A B) (hne : A ≠ B) : card A < card B := by
  have hle := card_mono hsub
  exact Classical.byContradiction fun hge => hne (eq_of_sub_of_card_eq hsub (by omega))

private theorem nodup_length_le_of_subset {α : Type} :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1; induction l1 with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a r ih =>
    intro l2 hnd hsub
    have ⟨hna, hndr⟩ := List.nodup_cons.mp hnd
    have ha2 : a ∈ l2 := hsub a List.mem_cons_self
    have hsplit : ∀ (ys : List α), a ∈ ys → ∃ pre suf, ys = pre ++ a :: suf := by
      intro ys; induction ys with
      | nil => intro h; exact absurd h List.not_mem_nil
      | cons y r2 ih2 =>
        intro h; rw [List.mem_cons] at h
        rcases h with rfl | hr2
        · exact ⟨[], r2, rfl⟩
        · obtain ⟨p, s, heq⟩ := ih2 hr2; exact ⟨y :: p, s, by rw [heq]; rfl⟩
    obtain ⟨pre, suf, heq⟩ := hsplit l2 ha2
    have hsub' : ∀ x ∈ r, x ∈ pre ++ suf := by
      intro x hx
      have hx2 := hsub x (List.mem_cons_of_mem a hx)
      rw [heq, List.mem_append, List.mem_cons] at hx2
      rw [List.mem_append]
      rcases hx2 with hp | rfl | hs
      · exact Or.inl hp
      · exact absurd hx hna
      · exact Or.inr hs
    have hle := ih hndr hsub'
    rw [heq, List.length_append, List.length_cons, List.length_cons]
    rw [List.length_append] at hle; omega

theorem fCoeff_zero_eq_one {n : Nat} (M : FinMatroid n) : M.fCoeff 0 = 1 := by
  unfold FinMatroid.fCoeff
  have aux : ∀ l : List (Subset n), l.Nodup →
      l.countP (fun A => M.isIndep A && decide (card A = 0)) = if emptySet ∈ l then 1 else 0 := by
    intro l hnd; induction l with
    | nil => rfl
    | cons A r ih =>
      have ⟨hnA, hndr⟩ := List.nodup_cons.mp hnd
      rw [List.countP_cons, ih hndr]
      by_cases hAe : A = emptySet
      · subst hAe
        have hind : M.isIndep emptySet = true := by unfold FinMatroid.isIndep; rw [rk_empty, card_empty]; rfl
        simp [hind, card_empty, hnA]
      · have hne0 : card A ≠ 0 := fun h => hAe (card_eq_zero_iff.mp h)
        simp [hne0, Ne.symm hAe]
  rw [aux (allSubsets n) (allSubsets_nodup n)]; simp only [mem_allSubsets emptySet, ↓reduceIte]

theorem fCoeff_one_eq_card_nonloops {n : Nat} (M : FinMatroid n) :
    M.fCoeff 1 = card (nonloops M) := by
  cases n with
  | zero =>
    unfold FinMatroid.fCoeff card
    change (if M.isIndep (fun i => i.elim0) && decide (card (fun i => i.elim0) = 1) then 1 else 0) = 0
    have hc0 : card (fun i : Fin 0 => i.elim0) = 0 := rfl
    simp [hc0]
  | succ m =>
    unfold FinMatroid.fCoeff card
    rw [countP_eq_length_filter, countP_eq_length_filter]
    let dflt : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    let pick : Subset (m + 1) → Fin (m + 1) := fun A =>
      match (List.finRange (m + 1)).find? (fun x => A x) with
      | some x => x
      | none => dflt
    have hpick_sing : ∀ x : Fin (m + 1), pick (sing x) = x := by
      intro x; unfold pick
      cases hf : (List.finRange (m + 1)).find? (fun y => sing x y) with
      | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hf x (List.mem_finRange x)
        unfold sing at hnone; simp at hnone
      | some y =>
        have hy := List.find?_some hf
        unfold sing at hy; exact of_decide_eq_true hy
    have hsing_of_card1 : ∀ A : Subset (m + 1), card A = 1 → A = sing (pick A) := by
      intro A hA1
      obtain ⟨x, hxA, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
      have hAsing : A = sing x := by
        have hsub : sub (sing x) A := fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hxA
        exact (eq_of_sub_of_card_eq hsub (by rw [card_sing, hA1])).symm
      rw [hAsing, hpick_sing x]
    apply length_eq_of_nodup_bij (nodup_filter (allSubsets_nodup (m + 1)) _)
      (nodup_filter (List.nodup_finRange (m + 1)) _) pick sing
    · intro A hA
      have ⟨hAind, hAc1_b⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hA).2
      have hAc1 := of_decide_eq_true hAc1_b
      have hAs := hsing_of_card1 A hAc1
      refine List.mem_filter.mpr ⟨List.mem_finRange _, (mem_nonloops_iff M (pick A)).mpr ?_⟩
      unfold IsLoop
      have hrk := (isIndep_iff M A).mp hAind
      rw [hAs, card_sing] at hrk; omega
    · intro x hx
      have hnl := (mem_nonloops_iff M x).mp (List.mem_filter.mp hx).2
      unfold IsLoop at hnl
      have hind : M.isIndep (sing x) = true := by
        rw [isIndep_iff, card_sing]
        have hle := M.rk_le_card (sing x); rw [card_sing] at hle; omega
      exact List.mem_filter.mpr ⟨mem_allSubsets _, by rw [hind, Bool.true_and]; exact decide_eq_true (card_sing x)⟩
    · intro A hA
      have hAc1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hA).2).2
      exact (hsing_of_card1 A hAc1).symm
    · intro x _; exact hpick_sing x

theorem hCoeff_zero_eq_one {n : Nat} (M : FinMatroid n) : M.hCoeff 0 = 1 := by
  rw [hCoeff_eq_hTransform]; unfold hTransform
  simp [List.range_succ, sumInt, negOnePow, binom, fCoeff_zero_eq_one]

theorem hCoeff_one_eq {n : Nat} (M : FinMatroid n) (_hr : 1 ≤ M.rank) :
    M.hCoeff 1 = (card (nonloops M) : Int) - (M.rank : Int) := by
  rw [hCoeff_eq_hTransform]; unfold hTransform
  have hr2 : List.range 2 = [0, 1] := rfl
  rw [hr2]; simp only [List.map_cons, List.map_nil, sumInt_cons, sumInt_nil]
  rw [fCoeff_zero_eq_one, fCoeff_one_eq_card_nonloops]
  have hb1 : binom M.rank 1 = M.rank := binom_one_right M.rank
  have hb0 : binom (M.rank - 1) 0 = 1 := binom_zero_right (M.rank - 1)
  have h1 : negOnePow 1 = -1 := rfl
  have h0 : negOnePow 0 = 1 := rfl
  change negOnePow 1 * (binom M.rank 1 : Int) * 1 +
    (negOnePow 0 * (binom (M.rank - 1) 0 : Int) * (card (nonloops M) : Int) + 0) = _
  rw [h1, h0, hb1, hb0]; omega

theorem hCoeff_two_eq_of_rank2 {n : Nat} (M : FinMatroid n) (hr : M.rank = 2) :
    M.hCoeff 2 = (M.fCoeff 2 : Int) - (card (nonloops M) : Int) + 1 := by
  rw [hCoeff_eq_hTransform, hr]; unfold hTransform
  have hr3 : List.range 3 = [0, 1, 2] := rfl
  rw [hr3]; simp only [List.map_cons, List.map_nil, sumInt_cons, sumInt_nil]
  rw [fCoeff_zero_eq_one, fCoeff_one_eq_card_nonloops]
  change negOnePow 2 * (binom 2 2 : Int) * 1 +
    (negOnePow 1 * (binom 1 1 : Int) * (card (nonloops M) : Int) +
    (negOnePow 0 * (binom 0 0 : Int) * (M.fCoeff 2 : Int) + 0)) = _
  have hn2 : negOnePow 2 = 1 := rfl
  have hn1 : negOnePow 1 = -1 := rfl
  have hn0 : negOnePow 0 = 1 := rfl
  have hb2 : binom 2 2 = 1 := rfl
  have hb1 : binom 1 1 = 1 := rfl
  have hb0 : binom 0 0 = 1 := rfl
  rw [hn2, hn1, hn0, hb2, hb1, hb0]
  omega

/-- Key 3-circuit support identity: if `b ∈ B`, `b ∈ cl_M {i, j}` with `b ∉ cl_M {i}`,
    `b ∈ P_i`, and `b ∉ P_j`, then `P_i = ins b P_j`. -/
theorem fundSupp_eq_ins_of_cl_pair {n : Nat} (M : FinMatroid n) {B : Subset n} (hB : IsBasis M B)
    {i j b : Fin n} (hbB : B b = true) (hcl : cl M (union (sing i) (sing j)) b = true)
    (hb_ncl_i : cl M (sing i) b = false)
    (hbi : fundSupp M B i b = true) (hbj : fundSupp M B j b = false) :
    fundSupp M B i = ins b (fundSupp M B j) := by
  have hb_ncl_j : cl M (sing j) b = false := by
    cases h : cl M (sing j) b
    · rfl
    · exfalso
      have hcl_j : cl M (erase B b) j = true := by
        cases hc : cl M (erase B b) j
        · have := (fundSupp_iff_in_cl_erase M hB hbB).mpr hc; rw [hbj] at this; exact Bool.noConfusion this
        · rfl
      have hsub : sub (sing j) (cl M (erase B b)) := fun z hz => by
        unfold sing at hz; rw [of_decide_eq_true hz]; exact hcl_j
      have hcl_b : cl M (erase B b) b = true := by
        have := cl_mono M hsub b h; rw [cl_idem] at this; exact this
      have hr1 := of_decide_eq_true hcl_b; rw [ins_erase_eq hbB] at hr1
      have hr2 := (isIndep_iff M B).mp hB.1
      have hr3 := (isIndep_iff M _).mp (indep_subset M hB.1 (erase_sub B b))
      have hc := card_erase_of_true hbB; omega
  have hcl_ij : M.rk (union (sing i) (sing j)) = M.rk (ins b (union (sing i) (sing j))) :=
    (of_decide_eq_true hcl).symm
  have hjb_rk : M.rk (ins b (sing j)) = M.rk (sing j) + 1 := by
    have hle := rk_ins_le M b (sing j)
    have hge := M.rk_mono (sing j) (ins b (sing j)) (sub_ins b _)
    have hne : M.rk (ins b (sing j)) ≠ M.rk (sing j) := by
      intro heq; have : cl M (sing j) b = true := decide_eq_true heq
      rw [hb_ncl_j] at this; exact Bool.noConfusion this
    omega
  have hib_rk : M.rk (ins b (sing i)) = M.rk (sing i) + 1 := by
    have hle := rk_ins_le M b (sing i)
    have hge := M.rk_mono (sing i) (ins b (sing i)) (sub_ins b _)
    have hne : M.rk (ins b (sing i)) ≠ M.rk (sing i) := by
      intro heq; have : cl M (sing i) b = true := decide_eq_true heq
      rw [hb_ncl_i] at this; exact Bool.noConfusion this
    omega
  have hi_ncl_j : cl M (sing j) i = false := by
    cases h : cl M (sing j) i
    · rfl
    · exfalso
      have hsub : sub (union (sing i) (sing j)) (cl M (sing j)) := fun z hz => by
        unfold union sing at hz
        rcases (Bool.or_eq_true _ _).mp hz with hzi | hzj
        · rw [of_decide_eq_true hzi]; exact h
        · rw [of_decide_eq_true hzj]; exact sub_cl M (sing j) j (by simp [sing])
      have := cl_mono M hsub b hcl; rw [cl_idem] at this
      rw [hb_ncl_j] at this; exact Bool.noConfusion this
  have hj_ncl_i : cl M (sing i) j = false := by
    cases h : cl M (sing i) j
    · rfl
    · exfalso
      have hsub : sub (union (sing i) (sing j)) (cl M (sing i)) := fun z hz => by
        unfold union sing at hz
        rcases (Bool.or_eq_true _ _).mp hz with hzi | hzj
        · rw [of_decide_eq_true hzi]; exact sub_cl M (sing i) i (by simp [sing])
        · rw [of_decide_eq_true hzj]; exact h
      have := cl_mono M hsub b hcl; rw [cl_idem] at this
      rw [hb_ncl_i] at this; exact Bool.noConfusion this
  have hij_rk_j : M.rk (union (sing i) (sing j)) = M.rk (sing j) + 1 := by
    have heq : union (sing i) (sing j) = ins i (sing j) := by
      apply subset_ext; intro z; unfold union ins sing; rfl
    rw [heq]
    have hle := rk_ins_le M i (sing j)
    have hge := M.rk_mono (sing j) (ins i (sing j)) (sub_ins i _)
    have hne : M.rk (ins i (sing j)) ≠ M.rk (sing j) := by
      intro heq'; have : cl M (sing j) i = true := decide_eq_true heq'
      rw [hi_ncl_j] at this; exact Bool.noConfusion this
    omega
  have hij_rk_i : M.rk (union (sing i) (sing j)) = M.rk (sing i) + 1 := by
    have heq : union (sing i) (sing j) = ins j (sing i) := by
      apply subset_ext; intro z; unfold union ins sing; exact Bool.or_comm _ _
    rw [heq]
    have hle := rk_ins_le M j (sing i)
    have hge := M.rk_mono (sing i) (ins j (sing i)) (sub_ins j _)
    have hne : M.rk (ins j (sing i)) ≠ M.rk (sing i) := by
      intro heq'; have : cl M (sing i) j = true := decide_eq_true heq'
      rw [hj_ncl_i] at this; exact Bool.noConfusion this
    omega
  have hi_cl_jb : cl M (ins b (sing j)) i = true := by
    unfold cl; apply decide_eq_true
    have heq : ins i (ins b (sing j)) = ins b (union (sing i) (sing j)) := by
      apply subset_ext; intro z; unfold ins union sing
      by_cases h1 : z = i <;> by_cases h2 : z = b <;> simp [h1, h2]
    rw [heq, ← hcl_ij, hij_rk_j, hjb_rk]
  have hj_cl_ib : cl M (ins b (sing i)) j = true := by
    unfold cl; apply decide_eq_true
    have heq : ins j (ins b (sing i)) = ins b (union (sing i) (sing j)) := by
      apply subset_ext; intro z; unfold ins union sing
      by_cases h1 : z = j <;> by_cases h2 : z = b <;> by_cases h3 : z = i <;> simp [h1, h2, h3]
    rw [heq, ← hcl_ij, hij_rk_i, hib_rk]
  apply subset_ext; intro x
  unfold ins
  by_cases hxb : x = b
  · subst hxb; simp [hbi]
  · simp only [decide_eq_false hxb, Bool.false_or]
    cases hxB : B x
    · have h1 : fundSupp M B i x = false := by unfold fundSupp; simp [hxB]
      have h2 : fundSupp M B j x = false := by unfold fundSupp; simp [hxB]
      rw [h1, h2]
    · have hb_er : erase B x b = true := by unfold erase; simp [hbB, Ne.symm hxb]
      cases hPx : fundSupp M B i x
      · cases hQx : fundSupp M B j x
        · rfl
        · exfalso
          have hcl_i : cl M (erase B x) i = true := by
            cases hc : cl M (erase B x) i
            · have := (fundSupp_iff_in_cl_erase M hB hxB).mpr hc; rw [hPx] at this; exact Bool.noConfusion this
            · rfl
          have hcl_j_f : cl M (erase B x) j = false := (fundSupp_iff_in_cl_erase M hB hxB).mp hQx
          have hsub : sub (ins b (sing i)) (cl M (erase B x)) := fun z hz => by
            unfold ins sing at hz
            rcases (Bool.or_eq_true _ _).mp hz with hzb | hzi
            · rw [of_decide_eq_true hzb]; exact sub_cl M (erase B x) b hb_er
            · rw [of_decide_eq_true hzi]; exact hcl_i
          have hcl_j' := cl_mono M hsub j hj_cl_ib; rw [cl_idem] at hcl_j'
          rw [hcl_j_f] at hcl_j'; exact Bool.noConfusion hcl_j'
      · cases hQx : fundSupp M B j x
        · exfalso
          have hcl_j : cl M (erase B x) j = true := by
            cases hc : cl M (erase B x) j
            · have := (fundSupp_iff_in_cl_erase M hB hxB).mpr hc; rw [hQx] at this; exact Bool.noConfusion this
            · rfl
          have hcl_i_f : cl M (erase B x) i = false := (fundSupp_iff_in_cl_erase M hB hxB).mp hPx
          have hsub : sub (ins b (sing j)) (cl M (erase B x)) := fun z hz => by
            unfold ins sing at hz
            rcases (Bool.or_eq_true _ _).mp hz with hzb | hzj
            · rw [of_decide_eq_true hzb]; exact sub_cl M (erase B x) b hb_er
            · rw [of_decide_eq_true hzj]; exact hcl_j
          have hcl_i' := cl_mono M hsub i hi_cl_jb; rw [cl_idem] at hcl_i'
          rw [hcl_i_f] at hcl_i'; exact Bool.noConfusion hcl_i'
        · rfl

/-! # Section 2: Explicit 12-Case Descending-Lex Pair Fibre (`d ∈ {1, 2, 3}`) & 5 Membership Theorems -/

/-- Helper constructor for 2-variable monomials `x^a y^b`. -/
def m2 (a b : Nat) : Monomial 2 := fun k => if k.val = 0 then a else b

/-- Explicit descending-lex pure 2-variable order ideal for ALL 12 positive-rank corank-2
    `h`-vectors of degree `d ∈ {1, 2, 3}` (plus `[m2 0 0]` for `d = 0`). -/
def pairIdeal2D (d h1 h2 h3 : Nat) : List (Monomial 2) :=
  match d with
  | 0 => [m2 0 0]
  | 1 =>
    if h1 = 1 then [m2 0 0, m2 1 0]
    else [m2 0 0, m2 1 0, m2 0 1]
  | 2 =>
    if h1 = 1 then [m2 0 0, m2 1 0, m2 2 0]
    else if h2 = 1 then [m2 0 0, m2 1 0, m2 0 1, m2 1 1]
    else if h2 = 2 then [m2 0 0, m2 1 0, m2 0 1, m2 2 0, m2 1 1]
    else [m2 0 0, m2 1 0, m2 0 1, m2 2 0, m2 1 1, m2 0 2]
  | _ =>
    if h1 = 1 then [m2 0 0, m2 1 0, m2 2 0, m2 3 0]
    else if h2 = 2 then
      if h3 = 1 then [m2 0 0, m2 1 0, m2 0 1, m2 2 0, m2 1 1, m2 2 1]
      else [m2 0 0, m2 1 0, m2 0 1, m2 2 0, m2 1 1, m2 3 0, m2 2 1]
    else
      if h3 = 2 then [m2 0 0, m2 1 0, m2 0 1, m2 2 0, m2 1 1, m2 0 2, m2 2 1, m2 1 2]
      else if h3 = 3 then [m2 0 0, m2 1 0, m2 0 1, m2 2 0, m2 1 1, m2 0 2, m2 3 0, m2 2 1, m2 1 2]
      else [m2 0 0, m2 1 0, m2 0 1, m2 2 0, m2 1 1, m2 0 2, m2 3 0, m2 2 1, m2 1 2, m2 0 3]

/-- Predicate capturing the exact 12 valid `(d, h1, h2, h3)` tuples of 2-variable pure order ideals
    of degree `1 ≤ d ≤ 3`. -/
def IsValid2DPure (d h1 h2 h3 : Nat) : Prop :=
  (d = 1 ∧ (h1 = 1 ∨ h1 = 2) ∧ h2 = 0 ∧ h3 = 0) ∨
  (d = 2 ∧ ((h1 = 1 ∧ h2 = 1) ∨ (h1 = 2 ∧ (h2 = 1 ∨ h2 = 2 ∨ h2 = 3))) ∧ h3 = 0) ∨
  (d = 3 ∧ ((h1 = 1 ∧ h2 = 1 ∧ h3 = 1) ∨
            (h1 = 2 ∧ h2 = 2 ∧ (h3 = 1 ∨ h3 = 2)) ∨
            (h1 = 2 ∧ h2 = 3 ∧ (h3 = 2 ∨ h3 = 3 ∨ h3 = 4))))

theorem m2_eq_iff (a b c d : Nat) : m2 a b = m2 c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h0 := congrFun h ⟨0, by decide⟩
    have h1 := congrFun h ⟨1, by decide⟩
    unfold m2 at h0 h1; exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem monoDeg_m2 (a b : Nat) : monoDeg (m2 a b) = a + b := by
  simp [monoDeg_eq_sumNat, List.finRange_succ, sumNat_cons, sumNat_nil, m2]

theorem m2_eta (u : Monomial 2) : u = m2 (u ⟨0, by decide⟩) (u ⟨1, by decide⟩) := by
  funext ⟨k, hk⟩
  have hc : k = 0 ∨ k = 1 := by omega
  rcases hc with rfl | rfl <;> rfl

theorem monoDivides_m2_iff (a b c d : Nat) : monoDivides (m2 a b) (m2 c d) ↔ a ≤ c ∧ b ≤ d := by
  constructor
  · intro h; exact ⟨h ⟨0, by decide⟩, h ⟨1, by decide⟩⟩
  · rintro ⟨h1, h2⟩ ⟨k, hk⟩
    have hc : k = 0 ∨ k = 1 := by omega
    rcases hc with rfl | rfl
    · exact h1
    · exact h2

/-- Every pure 2-variable order ideal `L` of degree `d ∈ {1, 2, 3}` has its layer counts
    `(layerCount L 1, layerCount L 2, layerCount L 3)` among the 12 tuples in `IsValid2DPure`. -/
theorem isValid2DPure_of_exists {d : Nat} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {L : List (Monomial 2)} (hL : IsPureOrderIdeal d L) :
    IsValid2DPure d (layerCount L 1) (layerCount L 2) (layerCount L 3) := by
  -- Helper: layerCount L k equals count of pairs (a, b) with a + b = k and m2 a b ∈ L!
  have hlay_eq : ∀ k : Nat, layerCount L k =
      ((List.range (k + 1)).filter (fun a => memMonoB (m2 a (k - a)) L)).length := by
    intro k; unfold layerCount; rw [countP_eq_length_filter]
    apply length_eq_of_nodup_bij (nodup_filter hL.1.1 _) (nodup_filter List.nodup_range _)
      (fun u => u ⟨0, by decide⟩) (fun a => m2 a (k - a))
    · intro u hu
      have ⟨huL, hud⟩ := List.mem_filter.mp hu
      have hdk : u ⟨0, by decide⟩ + u ⟨1, by decide⟩ = k := by
        have := of_decide_eq_true hud
        rw [m2_eta u, monoDeg_m2] at this; exact this
      have hu_eq : m2 (u ⟨0, by decide⟩) (k - u ⟨0, by decide⟩) = u := by
        rw [show k - u ⟨0, by decide⟩ = u ⟨1, by decide⟩ by omega]; exact (m2_eta u).symm
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), (memMonoB_iff _ L).mpr (by rw [hu_eq]; exact huL)⟩
    · intro a ha
      have ⟨har, ham⟩ := List.mem_filter.mp ha
      have ha_le : a ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp har)
      exact List.mem_filter.mpr ⟨(memMonoB_iff _ L).mp ham, decide_eq_true (by rw [monoDeg_m2]; omega)⟩
    · intro u hu
      have hud := of_decide_eq_true (List.mem_filter.mp hu).2
      have hdk : u ⟨0, by decide⟩ + u ⟨1, by decide⟩ = k := by
        rw [m2_eta u, monoDeg_m2] at hud; exact hud
      rw [show k - u ⟨0, by decide⟩ = u ⟨1, by decide⟩ by omega]; exact (m2_eta u).symm
    · intro a _; rfl
  have hzero_in : m2 0 0 ∈ L := by
    cases hLs : L with
    | nil => exact absurd hLs hL.2.1
    | cons u _ =>
      have hu : u ∈ L := by rw [hLs]; exact List.mem_cons_self
      rw [← hLs]
      exact hL.1.2 u hu (m2 0 0) (fun k => by unfold m2; split <;> exact Nat.zero_le _)
  have hlay_gt : ∀ k : Nat, d < k → layerCount L k = 0 := by
    intro k hk; rw [hlay_eq k]
    have hz : ∀ ls : List Nat, (∀ a ∈ ls, a ≤ k) →
        ls.filter (fun a => memMonoB (m2 a (k - a)) L) = [] := by
      intro ls hls; induction ls with
      | nil => rfl
      | cons a r ih =>
        rw [List.filter_cons]
        have ha : a ≤ k := hls a List.mem_cons_self
        have hnm : m2 a (k - a) ∉ L := fun hm => by
          have := hL.2.2.1 _ hm; rw [monoDeg_m2] at this; omega
        have hmf : memMonoB (m2 a (k - a)) L = false := by
          cases h : memMonoB (m2 a (k - a)) L; rfl; exact absurd ((memMonoB_iff _ _).mp h) hnm
        rw [hmf]; exact ih (fun x hx => hls x (List.mem_cons_of_mem a hx))
    rw [hz (List.range (k + 1)) (fun a ha => Nat.lt_succ_iff.mp (List.mem_range.mp ha))]; rfl
  have htop_ne : 1 ≤ layerCount L d := by
    obtain ⟨w, hwL, hwdeg, _⟩ := hL.2.2.2 (m2 0 0) hzero_in
    unfold layerCount; rw [countP_eq_length_filter]
    have hm : w ∈ L.filter (fun u => decide (monoDeg u = d)) :=
      List.mem_filter.mpr ⟨hwL, decide_eq_true hwdeg⟩
    cases hf : L.filter (fun u => decide (monoDeg u = d)) with
    | nil => rw [hf] at hm; exact absurd hm List.not_mem_nil
    | cons _ _ => simp
  have hdown_m2 : ∀ a b c d0 : Nat, m2 c d0 ∈ L → a ≤ c → b ≤ d0 → m2 a b ∈ L :=
    fun a b c d0 hmem h1 h2 => hL.1.2 _ hmem (m2 a b) ((monoDivides_m2_iff a b c d0).mpr ⟨h1, h2⟩)
  have hpure_m2 : ∀ a b : Nat, m2 a b ∈ L → ∃ c : Nat, c ≤ d ∧ m2 c (d - c) ∈ L ∧ a ≤ c ∧ b ≤ d - c := by
    intro a b hm
    obtain ⟨w, hwL, hwdeg, hdiv⟩ := hL.2.2.2 _ hm
    have hw_sum : w ⟨0, by decide⟩ + w ⟨1, by decide⟩ = d := by
      rw [m2_eta w, monoDeg_m2] at hwdeg; exact hwdeg
    have hw_eq : m2 (w ⟨0, by decide⟩) (d - w ⟨0, by decide⟩) = w := by
      rw [show d - w ⟨0, by decide⟩ = w ⟨1, by decide⟩ by omega]; exact (m2_eta w).symm
    have ⟨h1, h2⟩ := (monoDivides_m2_iff a b (w ⟨0, by decide⟩) (d - w ⟨0, by decide⟩)).mp (by rw [hw_eq]; exact hdiv)
    exact ⟨w ⟨0, by decide⟩, by omega, by rw [hw_eq]; exact hwL, h1, h2⟩
  -- Split d = 1, 2, 3 and inspect boolean membership of the finite degree-d monomials!
  have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hd_cases with rfl | rfl | rfl
  · left
    refine ⟨rfl, ?_, hlay_gt 2 (by omega), hlay_gt 3 (by omega)⟩
    rw [hlay_eq 1] at htop_ne ⊢
    change 1 ≤ ([0, 1].filter (fun a => memMonoB (m2 a (1 - a)) L)).length at htop_ne
    change ([0, 1].filter (fun a => memMonoB (m2 a (1 - a)) L)).length = 1 ∨
      ([0, 1].filter (fun a => memMonoB (m2 a (1 - a)) L)).length = 2
    cases b0 : memMonoB (m2 0 1) L <;> cases b1 : memMonoB (m2 1 0) L <;>
      simp [b0, b1] at htop_ne ⊢
  · right; left
    refine ⟨rfl, ?_, hlay_gt 3 (by omega)⟩
    have h1_iff0 : memMonoB (m2 0 1) L = (memMonoB (m2 0 2) L || memMonoB (m2 1 1) L) := by
      apply Bool.eq_iff_iff.mpr; rw [memMonoB_iff, Bool.or_eq_true, memMonoB_iff, memMonoB_iff]
      constructor
      · intro h; obtain ⟨c, hc, hmc, _, h2⟩ := hpure_m2 0 1 h
        have hc01 : c = 0 ∨ c = 1 := by omega
        rcases hc01 with rfl | rfl; exact Or.inl hmc; exact Or.inr hmc
      · rintro (h | h); exact hdown_m2 0 1 0 2 h (by omega) (by omega); exact hdown_m2 0 1 1 1 h (by omega) (by omega)
    have h1_iff1 : memMonoB (m2 1 0) L = (memMonoB (m2 1 1) L || memMonoB (m2 2 0) L) := by
      apply Bool.eq_iff_iff.mpr; rw [memMonoB_iff, Bool.or_eq_true, memMonoB_iff, memMonoB_iff]
      constructor
      · intro h; obtain ⟨c, hc, hmc, h1, _⟩ := hpure_m2 1 0 h
        have hc12 : c = 1 ∨ c = 2 := by omega
        rcases hc12 with rfl | rfl; exact Or.inl hmc; exact Or.inr hmc
      · rintro (h | h); exact hdown_m2 1 0 1 1 h (by omega) (by omega); exact hdown_m2 1 0 2 0 h (by omega) (by omega)
    rw [hlay_eq 2] at htop_ne ⊢; rw [hlay_eq 1]
    change 1 ≤ ([0, 1, 2].filter (fun a => memMonoB (m2 a (2 - a)) L)).length at htop_ne
    change (([0, 1].filter (fun a => memMonoB (m2 a (1 - a)) L)).length = 1 ∧
        ([0, 1, 2].filter (fun a => memMonoB (m2 a (2 - a)) L)).length = 1) ∨
      (([0, 1].filter (fun a => memMonoB (m2 a (1 - a)) L)).length = 2 ∧
        (([0, 1, 2].filter (fun a => memMonoB (m2 a (2 - a)) L)).length = 1 ∨
         ([0, 1, 2].filter (fun a => memMonoB (m2 a (2 - a)) L)).length = 2 ∨
         ([0, 1, 2].filter (fun a => memMonoB (m2 a (2 - a)) L)).length = 3))
    cases c0 : memMonoB (m2 0 2) L <;> cases c1 : memMonoB (m2 1 1) L <;> cases c2 : memMonoB (m2 2 0) L <;>
      simp [h1_iff0, h1_iff1, c0, c1, c2] at htop_ne ⊢
  · right; right
    refine ⟨rfl, ?_⟩
    have h2_0 : memMonoB (m2 0 2) L = (memMonoB (m2 0 3) L || memMonoB (m2 1 2) L) := by
      apply Bool.eq_iff_iff.mpr; rw [memMonoB_iff, Bool.or_eq_true, memMonoB_iff, memMonoB_iff]
      constructor
      · intro h; obtain ⟨c, hc, hmc, _, h2⟩ := hpure_m2 0 2 h
        have : c = 0 ∨ c = 1 := by omega
        rcases this with rfl | rfl; exact Or.inl hmc; exact Or.inr hmc
      · rintro (h | h); exact hdown_m2 0 2 0 3 h (by omega) (by omega); exact hdown_m2 0 2 1 2 h (by omega) (by omega)
    have h2_1 : memMonoB (m2 1 1) L = (memMonoB (m2 1 2) L || memMonoB (m2 2 1) L) := by
      apply Bool.eq_iff_iff.mpr; rw [memMonoB_iff, Bool.or_eq_true, memMonoB_iff, memMonoB_iff]
      constructor
      · intro h; obtain ⟨c, hc, hmc, h1, h2⟩ := hpure_m2 1 1 h
        have : c = 1 ∨ c = 2 := by omega
        rcases this with rfl | rfl; exact Or.inl hmc; exact Or.inr hmc
      · rintro (h | h); exact hdown_m2 1 1 1 2 h (by omega) (by omega); exact hdown_m2 1 1 2 1 h (by omega) (by omega)
    have h2_2 : memMonoB (m2 2 0) L = (memMonoB (m2 2 1) L || memMonoB (m2 3 0) L) := by
      apply Bool.eq_iff_iff.mpr; rw [memMonoB_iff, Bool.or_eq_true, memMonoB_iff, memMonoB_iff]
      constructor
      · intro h; obtain ⟨c, hc, hmc, h1, _⟩ := hpure_m2 2 0 h
        have : c = 2 ∨ c = 3 := by omega
        rcases this with rfl | rfl; exact Or.inl hmc; exact Or.inr hmc
      · rintro (h | h); exact hdown_m2 2 0 2 1 h (by omega) (by omega); exact hdown_m2 2 0 3 0 h (by omega) (by omega)
    have h1_0 : memMonoB (m2 0 1) L = (memMonoB (m2 0 3) L || memMonoB (m2 1 2) L || memMonoB (m2 2 1) L) := by
      apply Bool.eq_iff_iff.mpr; rw [memMonoB_iff, Bool.or_eq_true, Bool.or_eq_true, memMonoB_iff, memMonoB_iff, memMonoB_iff]
      constructor
      · intro h; obtain ⟨c, hc, hmc, _, h2⟩ := hpure_m2 0 1 h
        have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact Or.inl (Or.inl hmc)
        · exact Or.inl (Or.inr hmc)
        · exact Or.inr hmc
      · rintro ((h | h) | h)
        · exact hdown_m2 0 1 0 3 h (by omega) (by omega)
        · exact hdown_m2 0 1 1 2 h (by omega) (by omega)
        · exact hdown_m2 0 1 2 1 h (by omega) (by omega)
    have h1_1 : memMonoB (m2 1 0) L = (memMonoB (m2 1 2) L || memMonoB (m2 2 1) L || memMonoB (m2 3 0) L) := by
      apply Bool.eq_iff_iff.mpr; rw [memMonoB_iff, Bool.or_eq_true, Bool.or_eq_true, memMonoB_iff, memMonoB_iff, memMonoB_iff]
      constructor
      · intro h; obtain ⟨c, hc, hmc, h1, _⟩ := hpure_m2 1 0 h
        have : c = 1 ∨ c = 2 ∨ c = 3 := by omega
        rcases this with rfl | rfl | rfl
        · exact Or.inl (Or.inl hmc)
        · exact Or.inl (Or.inr hmc)
        · exact Or.inr hmc
      · rintro ((h | h) | h)
        · exact hdown_m2 1 0 1 2 h (by omega) (by omega)
        · exact hdown_m2 1 0 2 1 h (by omega) (by omega)
        · exact hdown_m2 1 0 3 0 h (by omega) (by omega)
    rw [hlay_eq 3] at htop_ne ⊢; rw [hlay_eq 1, hlay_eq 2]
    change 1 ≤ ([0, 1, 2, 3].filter (fun a => memMonoB (m2 a (3 - a)) L)).length at htop_ne
    change (([0, 1].filter (fun a => memMonoB (m2 a (1 - a)) L)).length = 1 ∧
        ([0, 1, 2].filter (fun a => memMonoB (m2 a (2 - a)) L)).length = 1 ∧
        ([0, 1, 2, 3].filter (fun a => memMonoB (m2 a (3 - a)) L)).length = 1) ∨
      (([0, 1].filter (fun a => memMonoB (m2 a (1 - a)) L)).length = 2 ∧
        ([0, 1, 2].filter (fun a => memMonoB (m2 a (2 - a)) L)).length = 2 ∧
        (([0, 1, 2, 3].filter (fun a => memMonoB (m2 a (3 - a)) L)).length = 1 ∨
         ([0, 1, 2, 3].filter (fun a => memMonoB (m2 a (3 - a)) L)).length = 2)) ∨
      (([0, 1].filter (fun a => memMonoB (m2 a (1 - a)) L)).length = 2 ∧
        ([0, 1, 2].filter (fun a => memMonoB (m2 a (2 - a)) L)).length = 3 ∧
        (([0, 1, 2, 3].filter (fun a => memMonoB (m2 a (3 - a)) L)).length = 2 ∨
         ([0, 1, 2, 3].filter (fun a => memMonoB (m2 a (3 - a)) L)).length = 3 ∨
         ([0, 1, 2, 3].filter (fun a => memMonoB (m2 a (3 - a)) L)).length = 4))
    cases c0 : memMonoB (m2 0 3) L <;> cases c1 : memMonoB (m2 1 2) L <;> cases c2 : memMonoB (m2 2 1) L <;> cases c3 : memMonoB (m2 3 0) L <;>
      simp [h2_0, h2_1, h2_2, h1_0, h1_1, c0, c1, c2, c3] at htop_ne ⊢

/-- Helper to verify `IsPureOrderIdeal d L` and `layerCount L` for an explicit finite list of `m2` pairs. -/
private theorem isPureOrderIdeal_of_pairs (d : Nat) (ps : List (Nat × Nat))
    (hnd : ps.Nodup) (hne : ps ≠ [])
    (hdown : ∀ p ∈ ps, ∀ a b, a ≤ p.1 → b ≤ p.2 → (a, b) ∈ ps)
    (hdeg : ∀ p ∈ ps, p.1 + p.2 ≤ d)
    (hpure : ∀ p ∈ ps, ∃ q ∈ ps, q.1 + q.2 = d ∧ p.1 ≤ q.1 ∧ p.2 ≤ q.2) :
    IsPureOrderIdeal d (ps.map (fun p => m2 p.1 p.2)) := by
  have hnd' : (ps.map (fun p => m2 p.1 p.2)).Nodup :=
    nodup_map_of_inj_on hnd (fun p1 _ p2 _ h => by
      have ⟨h1, h2⟩ := (m2_eq_iff p1.1 p1.2 p2.1 p2.2).mp h; exact Prod.ext h1 h2)
  have hne' : ps.map (fun p => m2 p.1 p.2) ≠ [] := by
    cases ps with | nil => exact absurd rfl hne | cons _ _ => simp
  refine ⟨⟨hnd', fun u hu v hdiv => ?_⟩, hne', fun u hu => ?_, fun u hu => ?_⟩
  · rw [List.mem_map] at hu ⊢; obtain ⟨p, hp, rfl⟩ := hu
    rw [m2_eta v] at hdiv ⊢
    have ⟨h1, h2⟩ := (monoDivides_m2_iff _ _ _ _).mp hdiv
    exact ⟨(v ⟨0, by decide⟩, v ⟨1, by decide⟩), hdown p hp _ _ h1 h2, rfl⟩
  · rw [List.mem_map] at hu; obtain ⟨p, hp, rfl⟩ := hu; rw [monoDeg_m2]; exact hdeg p hp
  · rw [List.mem_map] at hu; obtain ⟨p, hp, rfl⟩ := hu
    obtain ⟨q, hq, hqd, h1, h2⟩ := hpure p hp
    exact ⟨m2 q.1 q.2, List.mem_map.mpr ⟨q, hq, rfl⟩, by rw [monoDeg_m2]; exact hqd, (monoDivides_m2_iff _ _ _ _).mpr ⟨h1, h2⟩⟩

private theorem layerCount_map_m2 (ps : List (Nat × Nat)) (j : Nat) :
    layerCount (ps.map (fun p => m2 p.1 p.2)) j = ps.countP (fun p => decide (p.1 + p.2 = j)) := by
  unfold layerCount; rw [List.countP_map]
  induction ps with
  | nil => rfl
  | cons p r ih => rw [List.countP_cons, List.countP_cons, ih]; simp only [Function.comp, monoDeg_m2]

/-- Verification of `pairIdeal2D` on all 12 valid tuples: pure order ideal, exact layer counts,
    and all 5 explicit degree-1/2 membership formulas! -/
theorem pairIdeal2D_spec {d h1 h2 h3 : Nat} (hv : IsValid2DPure d h1 h2 h3) :
    IsPureOrderIdeal d (pairIdeal2D d h1 h2 h3) ∧
    (layerCount (pairIdeal2D d h1 h2 h3) 0 = 1) ∧
    (layerCount (pairIdeal2D d h1 h2 h3) 1 = h1) ∧
    (layerCount (pairIdeal2D d h1 h2 h3) 2 = h2) ∧
    (layerCount (pairIdeal2D d h1 h2 h3) 3 = h3) ∧
    (∀ j, 4 ≤ j → layerCount (pairIdeal2D d h1 h2 h3) j = 0) ∧
    (m2 1 0 ∈ pairIdeal2D d h1 h2 h3) ∧
    (m2 0 1 ∈ pairIdeal2D d h1 h2 h3 ↔ h1 = 2) ∧
    (m2 1 1 ∈ pairIdeal2D d h1 h2 h3 ↔ 2 ≤ d ∧ h1 = 2) ∧
    (m2 2 0 ∈ pairIdeal2D d h1 h2 h3 ↔ 2 ≤ d ∧ (h1 = 1 ∨ 2 ≤ h2)) ∧
    (m2 0 2 ∈ pairIdeal2D d h1 h2 h3 ↔ h2 = 3) := by
  -- Helper proving all 11 goals from an explicit pair-list `ps` matching `pairIdeal2D`!
  have checkList : ∀ (d0 h10 h20 h30 : Nat) (ps : List (Nat × Nat)),
      pairIdeal2D d0 h10 h20 h30 = ps.map (fun p => m2 p.1 p.2) →
      (ps.Nodup ∧ ps ≠ [] ∧
        (∀ p ∈ ps, ∀ a b, a ≤ p.1 → b ≤ p.2 → (a, b) ∈ ps) ∧
        (∀ p ∈ ps, p.1 + p.2 ≤ d0) ∧
        (∀ p ∈ ps, ∃ q ∈ ps, q.1 + q.2 = d0 ∧ p.1 ≤ q.1 ∧ p.2 ≤ q.2)) →
      (ps.countP (fun p => decide (p.1 + p.2 = 0)) = 1 ∧
       ps.countP (fun p => decide (p.1 + p.2 = 1)) = h10 ∧
       ps.countP (fun p => decide (p.1 + p.2 = 2)) = h20 ∧
       ps.countP (fun p => decide (p.1 + p.2 = 3)) = h30 ∧
       (∀ p ∈ ps, p.1 + p.2 ≤ 3)) →
      ((1, 0) ∈ ps ∧ ((0, 1) ∈ ps ↔ h10 = 2) ∧ ((1, 1) ∈ ps ↔ 2 ≤ d0 ∧ h10 = 2) ∧
       ((2, 0) ∈ ps ↔ 2 ≤ d0 ∧ (h10 = 1 ∨ 2 ≤ h20)) ∧ ((0, 2) ∈ ps ↔ h20 = 3)) →
      IsPureOrderIdeal d0 (pairIdeal2D d0 h10 h20 h30) ∧
      (layerCount (pairIdeal2D d0 h10 h20 h30) 0 = 1) ∧
      (layerCount (pairIdeal2D d0 h10 h20 h30) 1 = h10) ∧
      (layerCount (pairIdeal2D d0 h10 h20 h30) 2 = h20) ∧
      (layerCount (pairIdeal2D d0 h10 h20 h30) 3 = h30) ∧
      (∀ j, 4 ≤ j → layerCount (pairIdeal2D d0 h10 h20 h30) j = 0) ∧
      (m2 1 0 ∈ pairIdeal2D d0 h10 h20 h30) ∧
      (m2 0 1 ∈ pairIdeal2D d0 h10 h20 h30 ↔ h10 = 2) ∧
      (m2 1 1 ∈ pairIdeal2D d0 h10 h20 h30 ↔ 2 ≤ d0 ∧ h10 = 2) ∧
      (m2 2 0 ∈ pairIdeal2D d0 h10 h20 h30 ↔ 2 ≤ d0 ∧ (h10 = 1 ∨ 2 ≤ h20)) ∧
      (m2 0 2 ∈ pairIdeal2D d0 h10 h20 h30 ↔ h20 = 3) := by
    intro d0 h10 h20 h30 ps heq ⟨hnd, hne, hdn, hdg, hpr⟩ ⟨hc0, hc1, hc2, hc3, hle3⟩ ⟨hm10, hm01, hm11, hm20, hm02⟩
    have hmem_iff : ∀ a b, m2 a b ∈ ps.map (fun p => m2 p.1 p.2) ↔ (a, b) ∈ ps := by
      intro a b; rw [List.mem_map]
      constructor
      · rintro ⟨⟨x, y⟩, hxy, heq'⟩; have ⟨h1, h2⟩ := (m2_eq_iff x y a b).mp heq'; subst h1 h2; exact hxy
      · intro h; exact ⟨(a, b), h, rfl⟩
    rw [heq]
    refine ⟨isPureOrderIdeal_of_pairs d0 ps hnd hne hdn hdg hpr,
      by rw [layerCount_map_m2]; exact hc0,
      by rw [layerCount_map_m2]; exact hc1,
      by rw [layerCount_map_m2]; exact hc2,
      by rw [layerCount_map_m2]; exact hc3,
      fun j hj => by
        rw [layerCount_map_m2]
        have aux : ∀ ls : List (Nat × Nat), (∀ p ∈ ls, p.1 + p.2 ≤ 3) → ls.countP (fun p => decide (p.1 + p.2 = j)) = 0 := by
          intro ls hls; induction ls with
          | nil => rfl
          | cons p r ih =>
            rw [List.countP_cons, ih (fun x hx => hls x (List.mem_cons_of_mem p hx))]
            have := hls p List.mem_cons_self; simp [show p.1 + p.2 ≠ j by omega]
        exact aux ps hle3,
      (hmem_iff 1 0).mpr hm10,
      by rw [hmem_iff]; exact hm01,
      by rw [hmem_iff]; exact hm11,
      by rw [hmem_iff]; exact hm20,
      by rw [hmem_iff]; exact hm02⟩
  -- Each of the 12 tuples is verified instantaneously!
  rcases hv with ⟨rfl, rfl | rfl, rfl, rfl⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩, rfl⟩ |
    ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl | rfl⟩⟩
  · exact checkList 1 1 0 0 [(0,0),(1,0)] rfl (by refine ⟨by decide, by decide, ?_, by decide, ?_⟩ <;> (intro p hp; simp at hp; rcases hp with rfl | rfl; all_goals first | (intro a b ha hb; simp; omega) | decide)) (by decide) (by decide)
  · exact checkList 1 2 0 0 [(0,0),(1,0),(0,1)] rfl (by refine ⟨by decide, by decide, ?_, by decide, ?_⟩ <;> (intro p hp; simp at hp; rcases hp with rfl | rfl | rfl; all_goals first | (intro a b ha hb; simp; omega) | decide)) (by decide) (by decide)
  · exact checkList 2 1 1 0 [(0,0),(1,0),(2,0)] rfl (by refine ⟨by decide, by decide, ?_, by decide, ?_⟩ <;> (intro p hp; simp at hp; rcases hp with rfl | rfl | rfl; all_goals first | (intro a b ha hb; simp; omega) | decide)) (by decide) (by decide)
  · exact checkList 2 2 1 0 [(0,0),(1,0),(0,1),(1,1)] rfl (by refine ⟨by decide, by decide, ?_, by decide, ?_⟩ <;> (intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl; all_goals first | (intro a b ha hb; simp; omega) | decide)) (by decide) (by decide)
  · exact checkList 2 2 2 0 [(0,0),(1,0),(0,1),(2,0),(1,1)] rfl (by refine ⟨by decide, by decide, ?_, by decide, ?_⟩ <;> (intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl; all_goals first | (intro a b ha hb; simp; omega) | decide)) (by decide) (by decide)
  · exact checkList 2 2 3 0 [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)] rfl (by refine ⟨by decide, by decide, ?_, by decide, ?_⟩ <;> (intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl; all_goals first | (intro a b ha hb; simp; omega) | decide)) (by decide) (by decide)
  · exact checkList 3 1 1 1 [(0,0),(1,0),(2,0),(3,0)] rfl (by refine ⟨by decide, by decide, ?_, by decide, ?_⟩ <;> (intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl; all_goals first | (intro a b ha hb; simp; omega) | decide)) (by decide) (by decide)
  · exact checkList 3 2 2 1 [(0,0),(1,0),(0,1),(2,0),(1,1),(2,1)] rfl (by refine ⟨by decide, by decide, ?_, by decide, ?_⟩ <;> (intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl; all_goals first | (intro a b ha hb; simp; omega) | decide)) (by decide) (by decide)
  · exact checkList 3 2 2 2 [(0,0),(1,0),(0,1),(2,0),(1,1),(3,0),(2,1)] rfl (by refine ⟨by decide, by decide, ?_, by decide, ?_⟩ <;> (intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl; all_goals first | (intro a b ha hb; simp; omega) | decide)) (by decide) (by decide)
  · exact checkList 3 2 3 2 [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2),(2,1),(1,2)] rfl (by refine ⟨by decide, by decide, ?_, by decide, ?_⟩ <;> (intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; all_goals first | (intro a b ha hb; simp; omega) | decide)) (by decide) (by decide)
  · exact checkList 3 2 3 3 [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2),(3,0),(2,1),(1,2)] rfl (by refine ⟨by decide, by decide, ?_, by decide, ?_⟩ <;> (intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; all_goals first | (intro a b ha hb; simp; omega) | decide)) (by decide) (by decide)
  · exact checkList 3 2 3 4 [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2),(3,0),(2,1),(1,2),(0,3)] rfl (by refine ⟨by decide, by decide, ?_, by decide, ?_⟩ <;> (intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; all_goals first | (intro a b ha hb; simp; omega) | decide)) (by decide) (by decide)

/-- Explicit descending-lex pair fibre for any dead pair stratum `T` (with `sortedElems M B T = [i0, i1]`). -/
def pairFibre {n : Nat} (M : FinMatroid n) (B T : Subset n) : List (Monomial n) :=
  match sortedElems M B T with
  | [i0, i1] =>
    let K := stratumK M B T
    let d := stratumDeg M B T
    (pairIdeal2D d (K.hCoeff 1).toNat (K.hCoeff 2).toNat (K.hCoeff 3).toNat).map (embed2 i0 i1)
  | _ => [zeroMono]

/-- Helper: for any dead pair `T = {i0, i1} ⊆ compl B`, `K_T` is corank-2 on `E = sdiff (stratumP M B T) (privUnion M B T)`
    with `card E = d_T + 2` and every element outside `E` is a loop of `K_T`. -/
theorem pair_stratumK_corank2 {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B T : Subset n}
    (hB : IsBasis M B) (hTB : sub T (compl B)) (hT2 : card T = 2) (hdead : isDeadB M B T = true) :
    let K := stratumK M B T
    let E := sdiff (stratumP M B T) (privUnion M B T)
    K.rank = stratumDeg M B T ∧
    stratumDeg M B T ≤ 3 ∧
    IsColoopless K ∧
    card E = K.rank + 2 ∧
    (∀ x : Fin n, E x = false → IsLoop K x) := by
  intro K E
  have ⟨hKrk, hle, hKcol⟩ := stratumK_rank_and_coloopless M hB hTB hdead
  have hP_le5 : card (stratumP M B T) ≤ 5 := by
    have := card_mono (stratumP_sub_B M B T); rw [hB.2, hr] at this; exact this
  have hT_sub_U : sub T (privUnion M B T) := fun i hTi => by
    unfold privUnion; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by unfold privBlock; simp [hTi]⟩
  have hU_ge2 : 2 ≤ card (privUnion M B T) := by have := card_mono hT_sub_U; omega
  have hd_le3 : stratumDeg M B T ≤ 3 := by omega
  -- Decompose privUnion = T ⊔ (U ∩ P), and P = E ⊔ (U ∩ P)!
  have hU_sub_A := privUnion_sub_stratumA M B T
  have hTP_disj : inter T (stratumP M B T) = emptySet := by
    apply subset_ext; intro x; unfold inter emptySet
    cases hTx : T x; rfl
    cases hPx : stratumP M B T x; rfl
    exfalso; have := hTB x hTx; unfold compl at this; rw [stratumP_sub_B M B T x hPx] at this; exact Bool.noConfusion this
  have hU_split : card (privUnion M B T) = 2 + card (inter (privUnion M B T) (stratumP M B T)) := by
    have hu : union T (inter (privUnion M B T) (stratumP M B T)) = privUnion M B T := by
      apply subset_ext; intro x; unfold union inter
      cases hTx : T x
      · cases hUx : privUnion M B T x
        · rfl
        · have hA := hU_sub_A x hUx; unfold stratumA union at hA; simp [hTx] at hA; simp [hA]
      · simp [hT_sub_U x hTx]
    have hi : inter T (inter (privUnion M B T) (stratumP M B T)) = emptySet := by
      apply subset_ext; intro x; unfold inter emptySet
      cases hTx : T x; rfl
      cases hPx : stratumP M B T x; simp
      have := congrFun hTP_disj x; unfold inter emptySet at this; rw [hTx, hPx] at this; exact Bool.noConfusion this
    have hcu := card_union_add_card_inter T (inter (privUnion M B T) (stratumP M B T))
    rw [hu, hi, card_empty, hT2] at hcu; omega
  have hP_split : card (stratumP M B T) = card E + card (inter (privUnion M B T) (stratumP M B T)) := by
    have hu : union E (inter (privUnion M B T) (stratumP M B T)) = stratumP M B T := by
      apply subset_ext; intro x; unfold union E sdiff inter
      cases stratumP M B T x <;> cases privUnion M B T x <;> rfl
    have hi : inter E (inter (privUnion M B T) (stratumP M B T)) = emptySet := by
      apply subset_ext; intro x; unfold inter E sdiff emptySet
      cases stratumP M B T x <;> cases privUnion M B T x <;> rfl
    have hcu := card_union_add_card_inter E (inter (privUnion M B T) (stratumP M B T))
    rw [hu, hi, card_empty] at hcu; omega
  have hEcard : card E = K.rank + 2 := by change card E = stratumDeg M B T + 2; omega
  have hEout : ∀ x : Fin n, E x = false → IsLoop K x := by
    intro x hxE; unfold IsLoop K stratumK
    change (restrictSub M (stratumA M B T)).rk (union (sing x) (privUnion M B T)) -
           (restrictSub M (stratumA M B T)).rk (privUnion M B T) = 0
    rw [restrictSub_rk, restrictSub_rk]
    have hEq : inter (union (sing x) (privUnion M B T)) (stratumA M B T) =
        inter (privUnion M B T) (stratumA M B T) := by
      apply subset_ext; intro z; unfold inter union sing
      by_cases hzx : z = x
      · subst hzx; simp only [decide_true, Bool.true_or, Bool.true_and]
        cases hUz : privUnion M B T z
        · cases hAz : stratumA M B T z
          · rfl
          · exfalso; unfold stratumA union at hAz
            rcases (Bool.or_eq_true _ _).mp hAz with hTz | hPz
            · have := hT_sub_U z hTz; rw [hUz] at this; exact Bool.noConfusion this
            · unfold E sdiff at hxE; rw [hPz, hUz] at hxE; exact Bool.noConfusion hxE
        · simp
      · simp [decide_eq_false hzx]
    rw [hEq]; omega
  exact ⟨rfl, hd_le3, hKcol, hEcard, hEout⟩

/-- **Pair Fibre Validity & 5 Exact Membership Formulas**:
    For EVERY dead pair `T = {i0 < i1} ⊆ compl B` with `d_T ≥ 1` (in a rank-5 matroid):
    1. `IsValidFibre M B F T` holds (for ANY `F` agreeing with `pairFibre` at `T`!);
    2. All 5 degree-1/2 membership criteria hold exactly! -/
theorem pairFibre_valid_and_mem {n : Nat} (M : FinMatroid n) (hr : M.rank = 5)
    {B T : Subset n} (hB : IsBasis M B) (hTB : sub T (compl B))
    (hT2 : card T = 2) (hdead : isDeadB M B T = true) (hd_pos : 1 ≤ stratumDeg M B T)
    (F : Subset n → List (Monomial n)) (hFT : F T = pairFibre M B T) :
    IsValidFibre M B F T ∧
    ∀ i0 i1 : Fin n, sortedElems M B T = [i0, i1] →
      let K := stratumK M B T
      (embed2 i0 i1 (m2 1 0) ∈ pairFibre M B T) ∧
      (embed2 i0 i1 (m2 0 1) ∈ pairFibre M B T ↔ K.hCoeff 1 = 2) ∧
      (embed2 i0 i1 (m2 1 1) ∈ pairFibre M B T ↔ 2 ≤ stratumDeg M B T ∧ K.hCoeff 1 = 2) ∧
      (embed2 i0 i1 (m2 2 0) ∈ pairFibre M B T ↔ 2 ≤ stratumDeg M B T ∧ (K.hCoeff 1 = 1 ∨ 2 ≤ K.hCoeff 2)) ∧
      (embed2 i0 i1 (m2 0 2) ∈ pairFibre M B T ↔ K.hCoeff 2 = 3) := by
  obtain ⟨i0, i1, hsort, _, hne, hTeq⟩ := sortedElems_pair M B T hT2
  have ⟨hKrk, hd_le3, hKcol, hEcard, hEout⟩ := pair_stratumK_corank2 M hr hB hTB hT2 hdead
  let K := stratumK M B T
  have hKrk' : K.rank = stratumDeg M B T := hKrk
  obtain ⟨L0, hL0_pure, hL0_eq⟩ := corank2_staircase_exists K hKcol hEcard hEout
  have hv0 := isValid2DPure_of_exists (d := K.rank) (by omega) (by omega) hL0_pure
  have h1_nn : (K.hCoeff 1).toNat = layerCount L0 1 := by
    have := hL0_eq 1; omega
  have h2_nn : (K.hCoeff 2).toNat = layerCount L0 2 := by
    have := hL0_eq 2; omega
  have h3_nn : (K.hCoeff 3).toNat = layerCount L0 3 := by
    have := hL0_eq 3; omega
  have hv : IsValid2DPure (stratumDeg M B T) (K.hCoeff 1).toNat (K.hCoeff 2).toNat (K.hCoeff 3).toNat := by
    rw [← hKrk, h1_nn, h2_nn, h3_nn]; exact hv0
  have hspec := pairIdeal2D_spec hv
  have hpf_eq : pairFibre M B T =
      (pairIdeal2D (stratumDeg M B T) (K.hCoeff 1).toNat (K.hCoeff 2).toNat (K.hCoeff 3).toNat).map (embed2 i0 i1) := by
    unfold pairFibre; rw [hsort]
  have ⟨hpure_pf, hlay_pf⟩ := isPureOrderIdeal_map_embed2 hne hspec.1
  have hTi0 : T i0 = true := by rw [hTeq]; unfold union sing; simp
  have hTi1 : T i1 = true := by rw [hTeq]; unfold union sing; simp
  -- Layer count matches K.hCoeff j for ALL j : Nat!
  have hlay_K : ∀ j : Nat, (layerCount (pairFibre M B T) j : Int) = K.hCoeff j := by
    intro j; rw [hpf_eq, hlay_pf j]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j) with rfl | rfl | rfl | rfl | hj4
    · rw [hspec.2.1, hCoeff_zero_eq_one K]; rfl
    · rw [hspec.2.2.1]; have := hCoeff_nonneg K 1; omega
    · rw [hspec.2.2.2.1]; have := hCoeff_nonneg K 2; omega
    · rw [hspec.2.2.2.2.1]; have := hCoeff_nonneg K 3; omega
    · rw [hspec.2.2.2.2.2.1 j hj4, hCoeff_eq_zero_of_rank_lt K (by omega)]; rfl
  -- Compatibility: proper nonempty faces of T are ONLY singletons {i0} and {i1},
  -- and for each i ∈ T, g_{{i}, T}(i) = d_T + 2 > d_T, so NO singleton EVER fires!
  have hcompat : ∀ m ∈ pairFibre M B T, ∀ U : Subset n, sub U T → U ≠ emptySet → U ≠ T →
      firesB M B U (addMono (baseline M B T) m) = true →
      isDeadB M B U = true ∧
      subMono (restrictMono U (addMono (baseline M B T) m)) (baseline M B U) ∈ F U := by
    intro m hm U hUT hUne hUneT hfireU
    exfalso
    have hUc_le : card U < card T := by
      have hle := card_mono hUT
      exact Classical.byContradiction fun hge => hUneT (eq_of_sub_of_card_eq hUT (by omega))
    have hUc_pos : 0 < card U := by
      rcases Nat.eq_zero_or_pos (card U) with hc0 | hcp
      · exact absurd (card_eq_zero_iff.mp hc0) hUne
      · exact hcp
    have hUc1 : card U = 1 := by omega
    obtain ⟨a, haU, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := U) (by rw [card_empty]; omega)
    have hUsing : U = sing a := by
      have hsub : sub (sing a) U := fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact haU
      exact (eq_of_sub_of_card_eq hsub (by rw [card_sing, hUc1])).symm
    have haT : T a = true := hUT a haU
    have hm_le : m a ≤ stratumDeg M B T := by
      have hdeg_le := hpure_pf.2.2.1 m (by rw [← hpf_eq]; exact hm)
      have ha_le : m a ≤ monoDeg m := by
        rw [monoDeg_eq_sumNat]
        have aux : ∀ l : List (Fin n), a ∈ l → m a ≤ sumNat (l.map m) := by
          intro l hl; induction l with
          | nil => exact absurd hl List.not_mem_nil
          | cons x r ih =>
            rw [List.map_cons, sumNat_cons]
            rw [List.mem_cons] at hl
            rcases hl with rfl | hr
            · omega
            · have := ih hr; omega
        exact aux (List.finRange n) (List.mem_finRange a)
      omega
    -- Compute baseline M B (sing a) a - baseline M B T a = card (inter (fundSupp i0) (fundSupp i1)) = d_T + 2!
    have hba_sing : baseline M B (sing a) a = 1 + card (fundSupp M B a) := by
      unfold baseline; simp only [sing, decide_true, ↓reduceIte]
      have hWa : privBlock M B (sing a) a = ins a (fundSupp M B a) := by
        apply subset_ext; intro x; unfold privBlock ins
        by_cases hxa : x = a
        · subst hxa; simp
        · simp only [decide_eq_false hxa, Bool.false_or]
          have hall : (List.finRange n).all (fun j => !(sing a j && !decide (j = a) && fundSupp M B j x)) = true := by
            rw [List.all_eq_true]; intro j _; unfold sing; by_cases hja : j = a <;> simp [hja]
          rw [hall, Bool.and_true]
      have hPa_f : fundSupp M B a a = false := by
        cases h : fundSupp M B a a; rfl; exfalso
        have hBa := ((Bool.and_eq_true _ _).mp h).1
        have := hTB a haT; unfold compl at this; rw [hBa] at this; exact Bool.noConfusion this
      rw [hWa, card_ins_of_false hPa_f]; omega
    -- Let b be the OTHER element of T = {a, b}!
    have hother : ∃ b : Fin n, T b = true ∧ b ≠ a ∧ T = union (sing a) (sing b) := by
      rw [hTeq] at haT; unfold union sing at haT
      rcases (Bool.or_eq_true _ _).mp haT with h0 | h1
      · have := of_decide_eq_true h0; subst this; exact ⟨i1, hTi1, hne.symm, hTeq⟩
      · have := of_decide_eq_true h1; subst this
        exact ⟨i0, hTi0, hne, by rw [hTeq]; exact union_comm _ _⟩
    obtain ⟨b, hbT, hba, hTab⟩ := hother
    have hba_T : baseline M B T a = 1 + card (sdiff (fundSupp M B a) (fundSupp M B b)) := by
      unfold baseline; simp only [haT, ↓reduceIte]
      have hWa : privBlock M B T a = ins a (sdiff (fundSupp M B a) (fundSupp M B b)) := by
        apply subset_ext; intro x; unfold privBlock ins sdiff
        by_cases hxa : x = a
        · subst hxa; simp
        · simp only [decide_eq_false hxa, Bool.false_or]
          cases hPax : fundSupp M B a x
          · simp
          · simp only [Bool.true_and]
            cases hPbx : fundSupp M B b x
            · simp only [Bool.not_false]; rw [List.all_eq_true]; intro j _
              cases hTj : T j; simp
              rw [hTab] at hTj; unfold union sing at hTj
              rcases (Bool.or_eq_true _ _).mp hTj with hja | hjb
              · simp [of_decide_eq_true hja]
              · rw [of_decide_eq_true hjb]; simp [hPbx]
            · simp only [Bool.not_true]; rw [List.all_eq_false]; refine ⟨b, List.mem_finRange b, by simp [hbT, hba, hPbx]⟩
      have hsd_f : sdiff (fundSupp M B a) (fundSupp M B b) a = false := by
        unfold sdiff; cases h : fundSupp M B a a; rfl; exfalso
        have hBa := ((Bool.and_eq_true _ _).mp h).1
        have := hTB a haT; unfold compl at this; rw [hBa] at this; exact Bool.noConfusion this
      rw [hWa, card_ins_of_false hsd_f]; omega
    -- Also sdiff (stratumP M B T) (privUnion M B T) = inter (fundSupp M B a) (fundSupp M B b)!
    have hE_eq : sdiff (stratumP M B T) (privUnion M B T) = inter (fundSupp M B a) (fundSupp M B b) := by
      apply subset_ext; intro x; unfold sdiff inter
      cases hPax : fundSupp M B a x <;> cases hPbx : fundSupp M B b x
      · have hP : stratumP M B T x = false := by
          unfold stratumP; rw [List.any_eq_false]; intro j _
          cases hTj : T j; simp
          rw [hTab] at hTj; unfold union sing at hTj
          rcases (Bool.or_eq_true _ _).mp hTj with hja | hjb
          · rw [of_decide_eq_true hja]; simp [hPax]
          · rw [of_decide_eq_true hjb]; simp [hPbx]
        simp [hP]
      · have hP : stratumP M B T x = true := by
          unfold stratumP; rw [List.any_eq_true]; exact ⟨b, List.mem_finRange b, by simp [hbT, hPbx]⟩
        have hU : privUnion M B T x = true := by
          unfold privUnion; rw [List.any_eq_true]; refine ⟨b, List.mem_finRange b, ?_⟩
          rw [hbT, Bool.true_and]; unfold privBlock; rw [Bool.or_eq_true]; right; rw [hPbx, Bool.true_and]
          rw [List.all_eq_true]; intro j _; cases hTj : T j; simp
          rw [hTab] at hTj; unfold union sing at hTj
          rcases (Bool.or_eq_true _ _).mp hTj with hja | hjb
          · rw [of_decide_eq_true hja]; simp [hPax]
          · simp [of_decide_eq_true hjb]
        simp [hP, hU]
      · have hP : stratumP M B T x = true := by
          unfold stratumP; rw [List.any_eq_true]; exact ⟨a, List.mem_finRange a, by simp [haT, hPax]⟩
        have hU : privUnion M B T x = true := by
          unfold privUnion; rw [List.any_eq_true]; refine ⟨a, List.mem_finRange a, ?_⟩
          rw [haT, Bool.true_and]; unfold privBlock; rw [Bool.or_eq_true]; right; rw [hPax, Bool.true_and]
          rw [List.all_eq_true]; intro j _; cases hTj : T j; simp
          rw [hTab] at hTj; unfold union sing at hTj
          rcases (Bool.or_eq_true _ _).mp hTj with hja | hjb
          · simp [of_decide_eq_true hja]
          · rw [of_decide_eq_true hjb]; simp [hPbx]
        simp [hP, hU]
      · have hP : stratumP M B T x = true := by
          unfold stratumP; rw [List.any_eq_true]; exact ⟨a, List.mem_finRange a, by simp [haT, hPax]⟩
        have hU : privUnion M B T x = false := by
          unfold privUnion; rw [List.any_eq_false]; intro j _
          cases hTj : T j; simp
          rw [hTab] at hTj; unfold union sing at hTj
          have hxB : B x = true := ((Bool.and_eq_true _ _).mp hPax).1
          have hxa : x ≠ a := fun h => by subst h; have := hTB x haT; unfold compl at this; rw [hxB] at this; exact Bool.noConfusion this
          have hxb : x ≠ b := fun h => by subst h; have := hTB x hbT; unfold compl at this; rw [hxB] at this; exact Bool.noConfusion this
          rcases (Bool.or_eq_true _ _).mp hTj with hja | hjb
          · rw [of_decide_eq_true hja]; unfold privBlock; simp only [Bool.true_and, decide_eq_false hxa, Bool.false_or, hPax]
            intro hall; rw [List.all_eq_true] at hall; have := hall b (List.mem_finRange b); simp [hbT, hba, hPbx] at this
          · rw [of_decide_eq_true hjb]; unfold privBlock; simp only [Bool.true_and, decide_eq_false hxb, Bool.false_or, hPbx]
            intro hall; rw [List.all_eq_true] at hall; have := hall a (List.mem_finRange a); simp [haT, Ne.symm hba, hPax] at this
        simp [hP, hU]
    have hPa_split : card (fundSupp M B a) = card (sdiff (fundSupp M B a) (fundSupp M B b)) + card (inter (fundSupp M B a) (fundSupp M B b)) := by
      have hu : union (sdiff (fundSupp M B a) (fundSupp M B b)) (inter (fundSupp M B a) (fundSupp M B b)) = fundSupp M B a := by
        apply subset_ext; intro x; unfold union sdiff inter; cases fundSupp M B a x <;> cases fundSupp M B b x <;> rfl
      have hi : inter (sdiff (fundSupp M B a) (fundSupp M B b)) (inter (fundSupp M B a) (fundSupp M B b)) = emptySet := by
        apply subset_ext; intro x; unfold inter sdiff emptySet; cases fundSupp M B a x <;> cases fundSupp M B b x <;> rfl
      have hcu := card_union_add_card_inter (sdiff (fundSupp M B a) (fundSupp M B b)) (inter (fundSupp M B a) (fundSupp M B b))
      rw [hu, hi, card_empty] at hcu; omega
    have hfire_a := (firesB_iff M B U _).mp hfireU a haU
    rw [hUsing, hba_sing] at hfire_a
    unfold addMono at hfire_a
    rw [hba_T] at hfire_a
    rw [hE_eq, hKrk] at hEcard
    omega
  have hvalid : IsValidFibre M B F T := by
    unfold IsValidFibre; rw [hFT]
    refine ⟨by rw [hpf_eq]; exact hpure_pf, fun m hm => ?_, hlay_K, hcompat⟩
    rw [hpf_eq, List.mem_map] at hm; obtain ⟨u, _, rfl⟩ := hm
    exact supportedOn_embed2 hTi0 hTi1 u
  refine ⟨hvalid, fun j0 j1 hsort' => ?_⟩
  rw [hsort] at hsort'
  injection hsort' with hj0 hrest; injection hrest with hj1 _; subst hj0 hj1
  have hmem_emb : ∀ u : Monomial 2, embed2 i0 i1 u ∈ pairFibre M B T ↔
      u ∈ pairIdeal2D (stratumDeg M B T) (K.hCoeff 1).toNat (K.hCoeff 2).toNat (K.hCoeff 3).toNat := by
    intro u; rw [hpf_eq, List.mem_map]
    exact ⟨fun ⟨v, hv, heq⟩ => by rw [embed2_inj hne heq] at hv; exact hv, fun hu => ⟨u, hu, rfl⟩⟩
  have h1nn := Int.toNat_of_nonneg (hCoeff_nonneg K 1)
  have h2nn := Int.toNat_of_nonneg (hCoeff_nonneg K 2)
  refine ⟨(hmem_emb (m2 1 0)).mpr hspec.2.2.2.2.2.2.1,
    by rw [hmem_emb, hspec.2.2.2.2.2.2.2.1]; change (K.hCoeff 1).toNat = 2 ↔ K.hCoeff 1 = 2; constructor <;> intro h <;> omega,
    by rw [hmem_emb, hspec.2.2.2.2.2.2.2.2.1]; change (2 ≤ stratumDeg M B T ∧ (K.hCoeff 1).toNat = 2) ↔ (2 ≤ stratumDeg M B T ∧ K.hCoeff 1 = 2); constructor <;> intro h <;> omega,
    by rw [hmem_emb, hspec.2.2.2.2.2.2.2.2.2.1]; change (2 ≤ stratumDeg M B T ∧ ((K.hCoeff 1).toNat = 1 ∨ 2 ≤ (K.hCoeff 2).toNat)) ↔ (2 ≤ stratumDeg M B T ∧ (K.hCoeff 1 = 1 ∨ 2 ≤ K.hCoeff 2)); constructor <;> intro h <;> omega,
    by rw [hmem_emb, hspec.2.2.2.2.2.2.2.2.2.2]; change (K.hCoeff 2).toNat = 3 ↔ K.hCoeff 2 = 3; constructor <;> intro h <;> omega⟩

/-! # Section 3: Universal Degree-1 Forbidden Analysis (`L_S`, `D_b`, Type-A Uniqueness,
    No-Collision, Intersection Bound, `λ ≤ 2` Pigeonhole & `d_S = 1` Triples) -/

/-- The loop set `L_S := {b ∈ P(S) \ U_S : b ∈ cl_M(U_S)}` of `K_S` inside `P(S) \ U_S`. -/
def loopSetS {n : Nat} (M : FinMatroid n) (B S : Subset n) : Subset n :=
  fun b => sdiff (stratumP M B S) (privUnion M B S) b && cl M (privUnion M B S) b

/-- For an independent `U = privUnion M B S` and `b ∈ cl_M(U)`, its unique minimal spanning
    subset `D_b := {x ∈ U : b ∉ cl_M(U \ {x})}` inside `U`. -/
def minSpanU {n : Nat} (M : FinMatroid n) (U : Subset n) (b : Fin n) : Subset n :=
  fun x => U x && !cl M (erase U x) b

/-- Minimal spanning subset property: for independent `U` and `b ∈ cl_M(U)`, for EVERY `X ⊆ U`,
    `b ∈ cl_M(X) ↔ minSpanU M U b ⊆ X`! -/
theorem cl_iff_minSpanU_sub {n : Nat} (M : FinMatroid n) {U : Subset n} (hUind : M.isIndep U = true)
    {b : Fin n} (hbU : cl M U b = true) {X : Subset n} (hXU : sub X U) :
    cl M X b = true ↔ sub (minSpanU M U b) X := by
  constructor
  · intro hclX x hx
    have ⟨hxU, hnotcl_b⟩ := (Bool.and_eq_true _ _).mp hx
    have hnotcl : cl M (erase U x) b = false := eq_false_of_not_eq_true hnotcl_b
    cases hXx : X x
    · exfalso
      have hX_er : sub X (erase U x) := fun z hz => by
        unfold erase; have hzx : z ≠ x := fun h => by rw [h, hXx] at hz; exact Bool.noConfusion hz
        simp [hXU z hz, hzx]
      have hcl' := cl_mono M hX_er b hclX
      rw [hnotcl] at hcl'; exact Bool.noConfusion hcl'
    · rfl
  · intro hsub
    -- Induct on card (sdiff U X): erase elements y ∈ U \ X one by one using cl_inter_of_indep_union!
    have hstep : ∀ k (Y : Subset n), sub X Y → sub Y U → card (sdiff Y X) ≤ k → cl M Y b = true → cl M X b = true := by
      intro k; induction k with
      | zero =>
        intro Y hXY _ hk0 hclY
        have hsd0 : sdiff Y X = emptySet := card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk0)
        have heq : Y = X := by
          apply subset_ext; intro z; cases hXz : X z
          · cases hYz : Y z; rfl
            exfalso; have := congrFun hsd0 z; unfold sdiff emptySet at this; simp [hYz, hXz] at this
          · exact hXY z hXz
        rw [← heq]; exact hclY
      | succ k ih =>
        intro Y hXY hYU hk hclY
        by_cases h0 : card (sdiff Y X) = 0
        · exact ih Y hXY hYU (by omega) hclY
        · obtain ⟨y, hy, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := sdiff Y X) (by rw [card_empty]; omega)
          have ⟨hyY, hyX_b⟩ := (Bool.and_eq_true _ _).mp hy
          have hyX : X y = false := eq_false_of_not_eq_true hyX_b
          have hyU : U y = true := hYU y hyY
          have hcl_erU : cl M (erase U y) b = true := by
            cases hc : cl M (erase U y) b
            · exfalso
              have hyD : minSpanU M U b y = true := by unfold minSpanU; simp [hyU, hc]
              have := hsub y hyD; rw [hyX] at this; exact Bool.noConfusion this
            · rfl
          have hcl_inter := cl_inter_of_indep_union M hUind hYU (erase_sub U y) hclY hcl_erU
          have hinter_eq : inter Y (erase U y) = erase Y y := by
            apply subset_ext; intro z; unfold inter erase
            by_cases hzy : z = y
            · subst hzy; simp
            · cases hYz : Y z
              · simp [decide_eq_false hzy]
              · simp [decide_eq_false hzy, hYU z hYz]
          rw [hinter_eq] at hcl_inter
          have hXY' : sub X (erase Y y) := fun z hz => by
            unfold erase; have hzy : z ≠ y := fun h => by rw [h, hyX] at hz; exact Bool.noConfusion hz
            simp [hXY z hz, hzy]
          have hsd_drop : card (sdiff (erase Y y) X) + 1 = card (sdiff Y X) := by
            have heq : sdiff (erase Y y) X = erase (sdiff Y X) y := by
              apply subset_ext; intro z; unfold sdiff erase
              by_cases hzy : z = y
              · subst hzy; simp
              · simp [decide_eq_false hzy]
            rw [heq]; exact card_erase_of_true hy
          exact ih (erase Y y) hXY' (sub_trans (erase_sub Y y) hYU) (by omega) hcl_inter
    exact hstep (card (sdiff U X)) U hXU (sub_refl U) (Nat.le_refl _) hbU

/-- Exact `h_1(K_S)` formula for ANY dead stratum `S` with `d_S ≥ 1`:
    `K_S.hCoeff 1 = card S - card (loopSetS M B S)`! -/
theorem stratumK_hCoeff_one_eq {n : Nat} (M : FinMatroid n) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hdead : isDeadB M B S = true)
    (hd_pos : 1 ≤ stratumDeg M B S) :
    (stratumK M B S).hCoeff 1 = (card S : Int) - (card (loopSetS M B S) : Int) := by
  have ⟨hKrk, _, _⟩ := stratumK_rank_and_coloopless M hB hSB hdead
  let K := stratumK M B S
  let P := stratumP M B S
  let U := privUnion M B S
  let E := sdiff P U
  have hS_sub_U : sub S U := fun i hSi => by
    unfold U privUnion; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by unfold privBlock; simp [hSi]⟩
  have hSP_disj : inter S P = emptySet := by
    apply subset_ext; intro x; unfold inter emptySet
    cases hSx : S x; rfl
    cases hPx : P x; rfl
    exfalso; have := hSB x hSx; unfold compl at this; rw [stratumP_sub_B M B S x hPx] at this; exact Bool.noConfusion this
  have hU_split : card U = card S + card (inter U P) := by
    have hu : union S (inter U P) = U := by
      apply subset_ext; intro x; unfold union inter
      cases hSx : S x
      · cases hUx : U x
        · rfl
        · have hA := privUnion_sub_stratumA M B S x hUx; unfold stratumA union at hA; simp [hSx] at hA; exact hA
      · simp [hS_sub_U x hSx]
    have hi : inter S (inter U P) = emptySet := by
      apply subset_ext; intro x; unfold inter emptySet
      cases hSx : S x; rfl
      cases hPx : P x; simp
      have := congrFun hSP_disj x; unfold inter emptySet at this; rw [hSx, hPx] at this; exact Bool.noConfusion this
    have hcu := card_union_add_card_inter S (inter U P)
    rw [hu, hi, card_empty] at hcu; omega
  have hP_split : card P = card E + card (inter U P) := by
    have hu : union E (inter U P) = P := by
      apply subset_ext; intro x; unfold union E sdiff inter; cases P x <;> cases U x <;> rfl
    have hi : inter E (inter U P) = emptySet := by
      apply subset_ext; intro x; unfold inter E sdiff emptySet; cases P x <;> cases U x <;> rfl
    have hcu := card_union_add_card_inter E (inter U P)
    rw [hu, hi, card_empty] at hcu; omega
  have hEcard : card E = K.rank + card S := by
    have hKrk' : stratumDeg M B S = card P - card U := hKrk
    have hUle' : card U ≤ card P := (stratumK_rank_and_coloopless M hB hSB hdead).2.1
    change card E = stratumDeg M B S + card S; omega
  -- Identify nonloops K = sdiff E (loopSetS M B S)!
  have hnl_eq : nonloops K = sdiff E (loopSetS M B S) := by
    apply subset_ext; intro x
    have hU_sub_A := privUnion_sub_stratumA M B S
    have hUA : inter U (stratumA M B S) = U := by
      apply subset_ext; intro z; unfold inter; cases h : U z; rfl; simp [hU_sub_A z h]
    cases hEx : E x
    · have hloop : IsLoop K x := by
        unfold IsLoop K stratumK
        change (restrictSub M (stratumA M B S)).rk (union (sing x) U) - (restrictSub M (stratumA M B S)).rk U = 0
        rw [restrictSub_rk, restrictSub_rk, hUA]
        have hi0 : inter (union (sing x) U) (stratumA M B S) = U := by
          apply subset_ext; intro z; unfold inter union sing
          by_cases hzx : z = x
          · subst hzx; simp only [decide_true, Bool.true_or, Bool.true_and]
            cases hUz : U z
            · cases hAz : stratumA M B S z; rfl
              exfalso; unfold stratumA union at hAz
              rcases (Bool.or_eq_true _ _).mp hAz with hSz | hPz
              · have := hS_sub_U z hSz; rw [hUz] at this; exact Bool.noConfusion this
              · unfold E sdiff at hEx; change (P z && !U z) = false at hEx; change P z = true at hPz; rw [hPz, hUz] at hEx; exact Bool.noConfusion hEx
            · simp [hU_sub_A z hUz]
          · simp only [decide_eq_false hzx, Bool.false_or]
            cases hUz : U z; simp; simp [hU_sub_A z hUz]
        rw [hi0]; omega
      have hnlf : nonloops K x = false := by
        cases h : nonloops K x; rfl; exact absurd hloop ((mem_nonloops_iff K x).mp h)
      unfold sdiff; simp [hnlf, hEx]
    · have hxA : stratumA M B S x = true := by
        unfold stratumA union; have hxP := ((Bool.and_eq_true _ _).mp hEx).1; change P x = true at hxP; unfold P at hxP; rw [hxP]; simp
      have hKrk_x : K.rk (sing x) = M.rk (ins x U) - M.rk U := by
        unfold K stratumK
        change (restrictSub M (stratumA M B S)).rk (union (sing x) U) - (restrictSub M (stratumA M B S)).rk U = _
        rw [restrictSub_rk, restrictSub_rk, hUA]
        have hEqU : inter (union (sing x) U) (stratumA M B S) = ins x U := by
          apply subset_ext; intro z; unfold inter union sing ins
          by_cases hzx : z = x
          · subst hzx; simp [hxA]
          · simp only [decide_eq_false hzx, Bool.false_or]
            cases hUz : U z; simp; simp [hU_sub_A z hUz]
        rw [hEqU]
      have hU_le : M.rk U ≤ M.rk (ins x U) := M.rk_mono U (ins x U) (sub_ins x U)
      unfold sdiff loopSetS
      have hEx' : sdiff (stratumP M B S) (privUnion M B S) x = true := hEx
      simp only [hEx, hEx', Bool.true_and]
      cases hcl : cl M U x
      · have hne : M.rk (ins x U) ≠ M.rk U := fun heq => by
          have : cl M U x = true := decide_eq_true heq; rw [hcl] at this; exact Bool.noConfusion this
        have hnl : nonloops K x = true := (mem_nonloops_iff K x).mpr (by unfold IsLoop; rw [hKrk_x]; omega)
        simp [hnl]
      · have heq := of_decide_eq_true hcl
        have hloop : IsLoop K x := by unfold IsLoop; rw [hKrk_x, heq]; omega
        have hnlf : nonloops K x = false := by
          cases h : nonloops K x; rfl; exact absurd hloop ((mem_nonloops_iff K x).mp h)
        simp [hnlf]
  have hL_sub_E : sub (loopSetS M B S) E := fun x hx => ((Bool.and_eq_true _ _).mp hx).1
  have hE_split : card (nonloops K) + card (loopSetS M B S) = card E := by
    rw [hnl_eq]
    have hu : union (sdiff E (loopSetS M B S)) (loopSetS M B S) = E := by
      apply subset_ext; intro x; unfold union sdiff; cases h : loopSetS M B S x; cases E x <;> rfl; simp [hL_sub_E x h]
    have hi : inter (sdiff E (loopSetS M B S)) (loopSetS M B S) = emptySet := by
      apply subset_ext; intro x; unfold inter sdiff emptySet; cases E x <;> cases loopSetS M B S x <;> rfl
    have hcu := card_union_add_card_inter (sdiff E (loopSetS M B S)) (loopSetS M B S)
    rw [hu, hi, card_empty] at hcu; omega
  rw [hCoeff_one_eq K (by change 1 ≤ stratumDeg M B S; exact hd_pos)]
  omega

/-- Second 3-circuit support identity: if `b ∈ B`, `b ∈ cl_M {i, j}` with `b ∉ cl_M {i}`,
    `b ∉ cl_M {j}`, and `b ∈ P_i ∩ P_j`, then `P_i = P_j`! -/
theorem fundSupp_eq_of_cl_pair_both {n : Nat} (M : FinMatroid n) {B : Subset n} (hB : IsBasis M B)
    {i j b : Fin n} (hbB : B b = true) (hcl : cl M (union (sing i) (sing j)) b = true)
    (hb_ncl_i : cl M (sing i) b = false) (hb_ncl_j : cl M (sing j) b = false)
    (hbi : fundSupp M B i b = true) (hbj : fundSupp M B j b = true) :
    fundSupp M B i = fundSupp M B j := by
  have hcl_ij : M.rk (union (sing i) (sing j)) = M.rk (ins b (union (sing i) (sing j))) :=
    (of_decide_eq_true hcl).symm
  have hjb_rk : M.rk (ins b (sing j)) = M.rk (sing j) + 1 := by
    have hle := rk_ins_le M b (sing j); have hge := M.rk_mono (sing j) (ins b (sing j)) (sub_ins b _)
    have hne : M.rk (ins b (sing j)) ≠ M.rk (sing j) := fun heq => by
      have : cl M (sing j) b = true := decide_eq_true heq; rw [hb_ncl_j] at this; exact Bool.noConfusion this
    omega
  have hib_rk : M.rk (ins b (sing i)) = M.rk (sing i) + 1 := by
    have hle := rk_ins_le M b (sing i); have hge := M.rk_mono (sing i) (ins b (sing i)) (sub_ins b _)
    have hne : M.rk (ins b (sing i)) ≠ M.rk (sing i) := fun heq => by
      have : cl M (sing i) b = true := decide_eq_true heq; rw [hb_ncl_i] at this; exact Bool.noConfusion this
    omega
  have hi_ncl_j : cl M (sing j) i = false := by
    cases h : cl M (sing j) i; rfl; exfalso
    have hsub : sub (union (sing i) (sing j)) (cl M (sing j)) := fun z hz => by
      unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with hzi | hzj
      · rw [of_decide_eq_true hzi]; exact h
      · rw [of_decide_eq_true hzj]; exact sub_cl M (sing j) j (by simp [sing])
    have := cl_mono M hsub b hcl; rw [cl_idem] at this; rw [hb_ncl_j] at this; exact Bool.noConfusion this
  have hj_ncl_i : cl M (sing i) j = false := by
    cases h : cl M (sing i) j; rfl; exfalso
    have hsub : sub (union (sing i) (sing j)) (cl M (sing i)) := fun z hz => by
      unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with hzi | hzj
      · rw [of_decide_eq_true hzi]; exact sub_cl M (sing i) i (by simp [sing])
      · rw [of_decide_eq_true hzj]; exact h
    have := cl_mono M hsub b hcl; rw [cl_idem] at this; rw [hb_ncl_i] at this; exact Bool.noConfusion this
  have hij_rk_j : M.rk (union (sing i) (sing j)) = M.rk (sing j) + 1 := by
    have heq : union (sing i) (sing j) = ins i (sing j) := by apply subset_ext; intro z; unfold union ins sing; rfl
    rw [heq]; have hle := rk_ins_le M i (sing j); have hge := M.rk_mono (sing j) (ins i (sing j)) (sub_ins i _)
    have hne : M.rk (ins i (sing j)) ≠ M.rk (sing j) := fun heq' => by
      have : cl M (sing j) i = true := decide_eq_true heq'; rw [hi_ncl_j] at this; exact Bool.noConfusion this
    omega
  have hij_rk_i : M.rk (union (sing i) (sing j)) = M.rk (sing i) + 1 := by
    have heq : union (sing i) (sing j) = ins j (sing i) := by apply subset_ext; intro z; unfold union ins sing; exact Bool.or_comm _ _
    rw [heq]; have hle := rk_ins_le M j (sing i); have hge := M.rk_mono (sing i) (ins j (sing i)) (sub_ins j _)
    have hne : M.rk (ins j (sing i)) ≠ M.rk (sing i) := fun heq' => by
      have : cl M (sing i) j = true := decide_eq_true heq'; rw [hj_ncl_i] at this; exact Bool.noConfusion this
    omega
  have hi_cl_jb : cl M (ins b (sing j)) i = true := by
    unfold cl; apply decide_eq_true
    have heq : ins i (ins b (sing j)) = ins b (union (sing i) (sing j)) := by
      apply subset_ext; intro z; unfold ins union sing; by_cases h1 : z = i <;> by_cases h2 : z = b <;> simp [h1, h2]
    rw [heq, ← hcl_ij, hij_rk_j, hjb_rk]
  have hj_cl_ib : cl M (ins b (sing i)) j = true := by
    unfold cl; apply decide_eq_true
    have heq : ins j (ins b (sing i)) = ins b (union (sing i) (sing j)) := by
      apply subset_ext; intro z; unfold ins union sing
      by_cases h1 : z = j <;> by_cases h2 : z = b <;> by_cases h3 : z = i <;> simp [h1, h2, h3]
    rw [heq, ← hcl_ij, hij_rk_i, hib_rk]
  apply subset_ext; intro x
  by_cases hxb : x = b
  · subst hxb; rw [hbi, hbj]
  · cases hxB : B x
    · have h1 : fundSupp M B i x = false := by unfold fundSupp; simp [hxB]
      have h2 : fundSupp M B j x = false := by unfold fundSupp; simp [hxB]
      rw [h1, h2]
    · have hb_er : erase B x b = true := by unfold erase; simp [hbB, Ne.symm hxb]
      cases hPx : fundSupp M B i x
      · cases hQx : fundSupp M B j x
        · rfl
        · exfalso
          have hcl_i : cl M (erase B x) i = true := by
            cases hc : cl M (erase B x) i
            · have := (fundSupp_iff_in_cl_erase M hB hxB).mpr hc; rw [hPx] at this; exact Bool.noConfusion this
            · rfl
          have hcl_j_f : cl M (erase B x) j = false := (fundSupp_iff_in_cl_erase M hB hxB).mp hQx
          have hsub : sub (ins b (sing i)) (cl M (erase B x)) := fun z hz => by
            unfold ins sing at hz; rcases (Bool.or_eq_true _ _).mp hz with hzb | hzi
            · rw [of_decide_eq_true hzb]; exact sub_cl M (erase B x) b hb_er
            · rw [of_decide_eq_true hzi]; exact hcl_i
          have hcl_j' := cl_mono M hsub j hj_cl_ib; rw [cl_idem] at hcl_j'
          rw [hcl_j_f] at hcl_j'; exact Bool.noConfusion hcl_j'
      · cases hQx : fundSupp M B j x
        · exfalso
          have hcl_j : cl M (erase B x) j = true := by
            cases hc : cl M (erase B x) j
            · have := (fundSupp_iff_in_cl_erase M hB hxB).mpr hc; rw [hQx] at this; exact Bool.noConfusion this
            · rfl
          have hcl_i_f : cl M (erase B x) i = false := (fundSupp_iff_in_cl_erase M hB hxB).mp hPx
          have hsub : sub (ins b (sing j)) (cl M (erase B x)) := fun z hz => by
            unfold ins sing at hz; rcases (Bool.or_eq_true _ _).mp hz with hzb | hzj
            · rw [of_decide_eq_true hzb]; exact sub_cl M (erase B x) b hb_er
            · rw [of_decide_eq_true hzj]; exact hcl_j
          have hcl_i' := cl_mono M hsub i hi_cl_jb; rw [cl_idem] at hcl_i'
          rw [hcl_i_f] at hcl_i'; exact Bool.noConfusion hcl_i'
        · rfl

/-- Degree-1 forbidden predicate on a dead stratum `S` relative to an assignment `F` on proper faces. -/
def isForb1 {n : Nat} (M : FinMatroid n) (B : Subset n) (F : Subset n → List (Monomial n))
    (S : Subset n) (i : Fin n) : Prop :=
  ∃ T : Subset n, sub T S ∧ T ≠ emptySet ∧ T ≠ S ∧
    firesB M B T (addMono (baseline M B S) (unitMono i)) = true ∧
    (isDeadB M B T = false ∨
      subMono (restrictMono T (addMono (baseline M B S) (unitMono i))) (baseline M B T) ∉ F T)

/-- Type-A (live gap-`e_i`) forbidden predicate for `i ∈ S`. -/
def isForbA {n : Nat} (M : FinMatroid n) (B S : Subset n) (i : Fin n) : Prop :=
  ∃ T : Subset n, sub T S ∧ T ≠ emptySet ∧ T ≠ S ∧
    firesB M B T (addMono (baseline M B S) (unitMono i)) = true ∧
    isDeadB M B T = false

/-- Zero-gap proper face `T ⊂ S`: `T ≠ ∅`, `T ≠ S`, and `baseline M B T x = baseline M B S x` for all `x ∈ T`. -/
def IsZeroGapFace {n : Nat} (M : FinMatroid n) (B S T : Subset n) : Prop :=
  sub T S ∧ T ≠ emptySet ∧ T ≠ S ∧ ∀ x : Fin n, T x = true → baseline M B T x = baseline M B S x

/-- Basic inclusion: for `T ⊆ S`, `privBlock M B S i ⊆ privBlock M B T i` whenever `i ∈ T`. -/
theorem privBlock_antitone {n : Nat} (M : FinMatroid n) (B : Subset n) {T S : Subset n}
    (hTS : sub T S) {i : Fin n} : sub (privBlock M B S i) (privBlock M B T i) := by
  intro x hx; unfold privBlock at hx ⊢
  rcases (Bool.or_eq_true _ _).mp hx with hxi | h1
  · simp [hxi]
  · rw [Bool.or_eq_true]; right; have ⟨hPi, hall⟩ := (Bool.and_eq_true _ _).mp h1
    rw [hPi, Bool.true_and]; rw [List.all_eq_true] at hall ⊢
    intro j hj
    cases hTj : T j; simp
    have := hall j hj; rw [hTS j hTj] at this; exact this

/-- A zero-gap face `T` of a dead stratum `S` has `privUnion M B T ⊆ privUnion M B S` and is dead! -/
theorem zeroGap_privUnion_sub_and_dead {n : Nat} (M : FinMatroid n) {B S T : Subset n}
    (hdeadS : isDeadB M B S = true) (hZ : IsZeroGapFace M B S T) :
    (∀ i : Fin n, T i = true → privBlock M B T i = privBlock M B S i) ∧
    sub (privUnion M B T) (privUnion M B S) ∧
    isDeadB M B T = true := by
  have hWeq : ∀ i : Fin n, T i = true → privBlock M B T i = privBlock M B S i := by
    intro i hTi
    have hsub := privBlock_antitone M B hZ.1 (i := i)
    have hbe := hZ.2.2.2 i hTi
    unfold baseline at hbe; rw [hTi, hZ.1 i hTi] at hbe; simp only [↓reduceIte] at hbe
    exact (eq_of_sub_of_card_eq hsub hbe.symm).symm
  have hUsub : sub (privUnion M B T) (privUnion M B S) := by
    intro x hx; unfold privUnion at hx ⊢; rw [List.any_eq_true] at hx ⊢
    obtain ⟨i, hi, h1⟩ := hx; have ⟨hTi, hWi⟩ := (Bool.and_eq_true _ _).mp h1
    rw [hWeq i hTi] at hWi
    exact ⟨i, hi, by simp [hZ.1 i hTi, hWi]⟩
  exact ⟨hWeq, hUsub, indep_subset M hdeadS hUsub⟩

/-- Dichotomy of degree-1 firing: if `T ⊂ S` fires `b_S + e_i` (with `S` dead, `F` having `zeroMono` on dead faces),
    then `i ∈ T` AND either `T` is Type-A (live with `b_T = b_S + e_i`) or `T` is zero-gap (`IsZeroGapFace`, dead, `unitMono i ∉ F T`)! -/
theorem forb1_dichotomy {n : Nat} (M : FinMatroid n) {B S : Subset n}
    (hdeadS : isDeadB M B S = true)
    (F : Subset n → List (Monomial n))
    (hF0 : ∀ T : Subset n, sub T S → T ≠ emptySet → T ≠ S → isDeadB M B T = true → zeroMono ∈ F T)
    {i : Fin n} (hforb : isForb1 M B F S i) :
    S i = true ∧
    (isForbA M B S i ∨ ∃ T : Subset n, IsZeroGapFace M B S T ∧ T i = true ∧ unitMono i ∉ F T) := by
  obtain ⟨T, hTS, hTne, hTneS, hfire, hbad⟩ := hforb
  have hfire' := (firesB_iff M B T _).mp hfire
  have hge_all : ∀ x : Fin n, T x = true → baseline M B S x ≤ baseline M B T x :=
    fun x hx => baseline_antitone M B hTS hx
  -- Every x ∈ T \ {i} has baseline T x = baseline S x!
  have heq_ne : ∀ x : Fin n, T x = true → x ≠ i → baseline M B T x = baseline M B S x := by
    intro x hx hxi
    have h1 := hfire' x hx; unfold addMono unitMono at h1; simp [hxi] at h1
    have h2 := hge_all x hx; omega
  by_cases hTi : T i = true
  · refine ⟨hTS i hTi, ?_⟩
    have h1 := hfire' i hTi; unfold addMono unitMono at h1; simp at h1
    have h2 := hge_all i hTi
    by_cases hstep : baseline M B T i = baseline M B S i
    · right
      have hZ : IsZeroGapFace M B S T := ⟨hTS, hTne, hTneS, fun x hx => by
        by_cases hxi : x = i; subst hxi; exact hstep; exact heq_ne x hx hxi⟩
      have hTdead := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
      rcases hbad with hlive | hnm
      · rw [hTdead] at hlive; exact Bool.noConfusion hlive
      · have hsub_eq : subMono (restrictMono T (addMono (baseline M B S) (unitMono i))) (baseline M B T) = unitMono i := by
          funext x; unfold subMono restrictMono addMono unitMono
          cases hTx : T x
          · have hxi : x ≠ i := fun h => by rw [h, hTi] at hTx; exact Bool.noConfusion hTx
            simp [hxi]
          · by_cases hxi : x = i
            · subst hxi; simp [hstep]
            · simp [hxi, heq_ne x hTx hxi]
        rw [hsub_eq] at hnm
        exact ⟨T, hZ, hTi, hnm⟩
    · left
      have hbi_eq : baseline M B T i = baseline M B S i + 1 := by omega
      rcases hbad with hlive | hnm
      · exact ⟨T, hTS, hTne, hTneS, hfire, hlive⟩
      · cases hTd : isDeadB M B T
        · exact ⟨T, hTS, hTne, hTneS, hfire, hTd⟩
        · exfalso
          have hsub_eq : subMono (restrictMono T (addMono (baseline M B S) (unitMono i))) (baseline M B T) = zeroMono := by
            funext x; unfold subMono restrictMono addMono unitMono zeroMono
            cases hTx : T x
            · simp
            · by_cases hxi : x = i
              · subst hxi; simp [hbi_eq]
              · simp [hxi, heq_ne x hTx hxi]
          rw [hsub_eq] at hnm
          exact hnm (hF0 T hTS hTne hTneS hTd)
  · exfalso
    have hTi_f : T i = false := Bool.eq_false_iff.mpr hTi
    have hZ : IsZeroGapFace M B S T := ⟨hTS, hTne, hTneS, fun x hx =>
      heq_ne x hx (fun h => by rw [h, hTi_f] at hx; exact Bool.noConfusion hx)⟩
    have hTdead := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
    rcases hbad with hlive | hnm
    · rw [hTdead] at hlive; exact Bool.noConfusion hlive
    · have hsub_eq : subMono (restrictMono T (addMono (baseline M B S) (unitMono i))) (baseline M B T) = zeroMono := by
        funext x; unfold subMono restrictMono addMono unitMono zeroMono
        cases hTx : T x
        · simp
        · have hxi : x ≠ i := fun h => by rw [h, hTi_f] at hTx; exact Bool.noConfusion hTx
          simp [hxi, heq_ne x hTx hxi]
      rw [hsub_eq] at hnm
      exact hnm (hF0 T hTS hTne hTneS hTdead)

/-- **Type-A Witness & Uniqueness Theorem**:
    If `i ∈ S` is Type-A forbidden (`isForbA M B S i`), then there exists `b ∈ loopSetS M B S`
    and a live witness face `T_A ⊂ S` such that `i` is the UNIQUE element of `minSpanU M (privUnion M B S) b`
    lying in `S` with `b ∈ fundSupp M B i`, `minSpanU M U_S b ⊆ U_{T_A} ∩ U_S`, and `∀ j ∈ T_A \ {i}, b ∉ P_j`! -/
theorem typeA_witness_unique {n : Nat} (M : FinMatroid n) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hdeadS : isDeadB M B S = true)
    {i : Fin n} (hA : isForbA M B S i) :
    ∃ b : Fin n, ∃ T_A : Subset n,
      loopSetS M B S b = true ∧
      minSpanU M (privUnion M B S) b i = true ∧
      fundSupp M B i b = true ∧
      (∀ j : Fin n, S j = true → minSpanU M (privUnion M B S) b j = true → fundSupp M B j b = true → j = i) ∧
      sub T_A S ∧ T_A ≠ emptySet ∧ T_A ≠ S ∧ isDeadB M B T_A = false ∧
      firesB M B T_A (addMono (baseline M B S) (unitMono i)) = true ∧
      T_A i = true ∧
      sub (minSpanU M (privUnion M B S) b) (inter (privUnion M B T_A) (privUnion M B S)) ∧
      (∀ j : Fin n, T_A j = true → j ≠ i → fundSupp M B j b = false) ∧
      (∀ x : Fin n, inter (privUnion M B T_A) (privUnion M B S) x = true →
        ∃ j : Fin n, T_A j = true ∧ privBlock M B S j x = true) := by
  obtain ⟨T, hTS, hTne, hTneS, hfire, hlive⟩ := hA
  have hfire' := (firesB_iff M B T _).mp hfire
  have hge_all : ∀ x : Fin n, T x = true → baseline M B S x ≤ baseline M B T x :=
    fun x hx => baseline_antitone M B hTS hx
  have heq_ne : ∀ x : Fin n, T x = true → x ≠ i → baseline M B T x = baseline M B S x := by
    intro x hx hxi
    have h1 := hfire' x hx; unfold addMono unitMono at h1; simp [hxi] at h1
    have h2 := hge_all x hx; omega
  have hTi : T i = true := by
    cases h : T i
    · exfalso
      have hZ : IsZeroGapFace M B S T := ⟨hTS, hTne, hTneS, fun x hx =>
        heq_ne x hx (fun heq => by rw [heq, h] at hx; exact Bool.noConfusion hx)⟩
      have hTd := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
      rw [hTd] at hlive; exact Bool.noConfusion hlive
    · rfl
  have hbi_eq : baseline M B T i = baseline M B S i + 1 := by
    have h1 := hfire' i hTi; unfold addMono unitMono at h1; simp at h1
    have h2 := hge_all i hTi
    by_cases heq : baseline M B T i = baseline M B S i
    · exfalso
      have hZ : IsZeroGapFace M B S T := ⟨hTS, hTne, hTneS, fun x hx => by
        by_cases hxi : x = i; subst hxi; exact heq; exact heq_ne x hx hxi⟩
      have hTd := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
      rw [hTd] at hlive; exact Bool.noConfusion hlive
    · omega
  -- So privBlock M B T i = ins b (privBlock M B S i) for a unique b ∈ P_i \ privBlock M B S i!
  have hWi_sub : sub (privBlock M B S i) (privBlock M B T i) := privBlock_antitone M B hTS
  have hWi_card : card (privBlock M B T i) = card (privBlock M B S i) + 1 := by
    unfold baseline at hbi_eq; rw [hTi, hTS i hTi] at hbi_eq; simp only [↓reduceIte] at hbi_eq; exact hbi_eq
  obtain ⟨b, hbWT, hbWS_f⟩ := exists_mem_sdiff_of_card_lt (A := privBlock M B S i) (B := privBlock M B T i) (by omega)
  have hWT_eq : privBlock M B T i = ins b (privBlock M B S i) := by
    have hsub : sub (ins b (privBlock M B S i)) (privBlock M B T i) := fun z hz => by
      unfold ins at hz; rcases (Bool.or_eq_true _ _).mp hz with hzb | hzS
      · rw [of_decide_eq_true hzb]; exact hbWT
      · exact hWi_sub z hzS
    exact (eq_of_sub_of_card_eq hsub (by rw [card_ins_of_false hbWS_f, hWi_card])).symm
  have hbi_ne : b ≠ i := fun h => by
    subst h; have : privBlock M B S b b = true := by unfold privBlock; simp
    rw [hbWS_f] at this; exact Bool.noConfusion this
  have hbPi : fundSupp M B i b = true := by
    unfold privBlock at hbWT; simp only [decide_eq_false hbi_ne, Bool.false_or] at hbWT
    exact ((Bool.and_eq_true _ _).mp hbWT).1
  have hbB : B b = true := ((Bool.and_eq_true _ _).mp hbPi).1
  have hb_allT : ∀ j : Fin n, T j = true → j ≠ i → fundSupp M B j b = false := by
    intro j hTj hji
    unfold privBlock at hbWT; simp only [decide_eq_false hbi_ne, Bool.false_or] at hbWT
    have hall := ((Bool.and_eq_true _ _).mp hbWT).2; rw [List.all_eq_true] at hall
    have hj := hall j (List.mem_finRange j); simp [hTj, hji] at hj; exact hj
  -- Also b ∉ privUnion M B S (since b ∉ W_i(S) and b ∈ P_i ⇒ b ∉ W_j(S) for j ≠ i)!
  have hb_notUS : privUnion M B S b = false := by
    unfold privUnion; rw [List.any_eq_false]; intro j _
    cases hSj : S j; simp
    by_cases hji : j = i
    · subst hji; simp [hbWS_f]
    · have hbj_ne : b ≠ j := fun h => by
        subst h; have := hSB b hSj; unfold compl at this; rw [hbB] at this; exact Bool.noConfusion this
      unfold privBlock; simp only [Bool.true_and, decide_eq_false hbj_ne, Bool.false_or]
      cases hPj : fundSupp M B j b
      · simp
      · simp only [Bool.true_and]; intro hall; rw [List.all_eq_true] at hall
        have := hall i (List.mem_finRange i); simp [hTS i hTi, Ne.symm hji, hbPi] at this
  -- For every j ∈ T \ {i}, W_j(T) = W_j(S), so U_T = ins b (U_T ∩ U_S) ⊆ ins b U_S!
  have hWj_eq : ∀ j : Fin n, T j = true → j ≠ i → privBlock M B T j = privBlock M B S j := by
    intro j hTj hji
    have hbe := heq_ne j hTj hji; unfold baseline at hbe; rw [hTj, hTS j hTj] at hbe; simp only [↓reduceIte] at hbe
    exact (eq_of_sub_of_card_eq (privBlock_antitone M B hTS) hbe.symm).symm
  have hUT_eq : privUnion M B T = ins b (inter (privUnion M B T) (privUnion M B S)) := by
    apply subset_ext; intro x; unfold ins inter
    by_cases hxb : x = b
    · subst hxb; simp only [decide_true, Bool.true_or]
      unfold privUnion; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp [hTi, hbWT]⟩
    · simp only [decide_eq_false hxb, Bool.false_or]
      cases hUTx : privUnion M B T x
      · simp
      · symm; rw [Bool.true_and]
        unfold privUnion at hUTx ⊢; rw [List.any_eq_true] at hUTx ⊢
        obtain ⟨j, hj, h1⟩ := hUTx; have ⟨hTj, hWj⟩ := (Bool.and_eq_true _ _).mp h1
        by_cases hji : j = i
        · subst hji; rw [hWT_eq] at hWj; unfold ins at hWj; simp [decide_eq_false hxb] at hWj
          exact ⟨j, hj, by simp [hTS j hTj, hWj]⟩
        · rw [hWj_eq j hTj hji] at hWj
          exact ⟨j, hj, by simp [hTS j hTj, hWj]⟩
  -- Since U_T is dependent and U_T ∩ U_S ⊆ U_S is independent, b ∈ cl M (U_T ∩ U_S) ⊆ cl M U_S!
  have hUTinter_ind : M.isIndep (inter (privUnion M B T) (privUnion M B S)) = true :=
    indep_subset M hdeadS (inter_sub_right _ _)
  have hb_cl_UTi : cl M (inter (privUnion M B T) (privUnion M B S)) b = true := by
    unfold cl; apply decide_eq_true
    have hnb : inter (privUnion M B T) (privUnion M B S) b = false := by unfold inter; simp [hb_notUS]
    have hle := rk_ins_le M b (inter (privUnion M B T) (privUnion M B S))
    have hge := M.rk_mono (inter (privUnion M B T) (privUnion M B S)) (ins b (inter (privUnion M B T) (privUnion M B S))) (sub_ins b _)
    have hdep : M.rk (ins b (inter (privUnion M B T) (privUnion M B S))) < card (ins b (inter (privUnion M B T) (privUnion M B S))) := by
      have h1 : M.isIndep (ins b (inter (privUnion M B T) (privUnion M B S))) = false := by rw [← hUT_eq]; exact hlive
      have hle' := M.rk_le_card (ins b (inter (privUnion M B T) (privUnion M B S)))
      have hne : M.rk (ins b (inter (privUnion M B T) (privUnion M B S))) ≠ card (ins b (inter (privUnion M B T) (privUnion M B S))) := fun heq => by
        have := (isIndep_iff M _).mpr heq; rw [h1] at this; exact Bool.noConfusion this
      omega
    have hrk_i := (isIndep_iff M _).mp hUTinter_ind
    have hc_i := card_ins_of_false hnb
    omega
  have hb_cl_US : cl M (privUnion M B S) b = true :=
    cl_mono M (inter_sub_right _ _) b hb_cl_UTi
  have hb_PS : stratumP M B S b = true := by
    unfold stratumP; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp [hTS i hTi, hbPi]⟩
  have hb_LS : loopSetS M B S b = true := by
    unfold loopSetS sdiff; simp [hb_PS, hb_notUS, hb_cl_US]
  -- minSpanU M U_S b ⊆ U_T ∩ U_S!
  have hDb_sub : sub (minSpanU M (privUnion M B S) b) (inter (privUnion M B T) (privUnion M B S)) :=
    (cl_iff_minSpanU_sub M hdeadS hb_cl_US (inter_sub_right _ _)).mp hb_cl_UTi
  -- Every element of (U_T ∩ U_S) \ {i} lies in cl M (erase B b), so i MUST be in minSpanU!
  have hDb_i : minSpanU M (privUnion M B S) b i = true := by
    cases h : minSpanU M (privUnion M B S) b i
    · exfalso
      have hDb_clB : sub (minSpanU M (privUnion M B S) b) (cl M (erase B b)) := by
        intro x hx
        have hxi : x ≠ i := fun heq => by rw [heq, h] at hx; exact Bool.noConfusion hx
        have hxUT := ((Bool.and_eq_true _ _).mp (hDb_sub x hx)).1
        have hxUS := ((Bool.and_eq_true _ _).mp (hDb_sub x hx)).2
        have hxb : x ≠ b := fun heq => by rw [heq, hb_notUS] at hxUS; exact Bool.noConfusion hxUS
        have hxA := privUnion_sub_stratumA M B T x hxUT
        unfold stratumA union at hxA
        rcases (Bool.or_eq_true _ _).mp hxA with hTx | hPTx
        · have hnotP := hb_allT x hTx hxi
          cases hc : cl M (erase B b) x
          · have := (fundSupp_iff_in_cl_erase M hB hbB).mpr hc; rw [hnotP] at this; exact Bool.noConfusion this
          · rfl
        · have hxB := stratumP_sub_B M B T x hPTx
          exact sub_cl M (erase B b) x (by unfold erase; simp [hxB, hxb])
      have hb_clDb : cl M (minSpanU M (privUnion M B S) b) b = true :=
        (cl_iff_minSpanU_sub M hdeadS hb_cl_US (fun z hz => ((Bool.and_eq_true _ _).mp hz).1)).mpr (sub_refl _)
      have hb_clB := cl_mono M hDb_clB b hb_clDb; rw [cl_idem] at hb_clB
      have hr1 := of_decide_eq_true hb_clB; rw [ins_erase_eq hbB] at hr1
      have hr2 := (isIndep_iff M B).mp hB.1
      have hr3 := (isIndep_iff M _).mp (indep_subset M hB.1 (erase_sub B b))
      have hc := card_erase_of_true hbB; omega
    · rfl
  -- Uniqueness: any j ∈ S with j ∈ D_b has j ∈ U_T ∩ S = T; if also b ∈ P_j then j = i (by hb_allT)!
  refine ⟨b, T, hb_LS, hDb_i, hbPi, fun j hSj hjDb hjPb => ?_,
    hTS, hTne, hTneS, hlive, hfire, hTi, hDb_sub, hb_allT, fun x hx => ?_⟩
  · have hjUT := ((Bool.and_eq_true _ _).mp (hDb_sub j hjDb)).1
    have hjT : T j = true := by
      have hjA := privUnion_sub_stratumA M B T j hjUT
      unfold stratumA union at hjA
      rcases (Bool.or_eq_true _ _).mp hjA with hTj | hPj
      · exact hTj
      · exfalso; have := hSB j hSj; unfold compl at this; rw [stratumP_sub_B M B T j hPj] at this; exact Bool.noConfusion this
    exact Classical.byContradiction fun hji => by
      have := hb_allT j hjT hji; rw [hjPb] at this; exact Bool.noConfusion this
  · have ⟨hxUT, hxUS⟩ := (Bool.and_eq_true _ _).mp hx
    have hxb : x ≠ b := fun h => by rw [h, hb_notUS] at hxUS; exact Bool.noConfusion hxUS
    unfold privUnion at hxUT; rw [List.any_eq_true] at hxUT
    obtain ⟨j, _, h1⟩ := hxUT; have ⟨hTj, hWj⟩ := (Bool.and_eq_true _ _).mp h1
    by_cases hji : j = i
    · subst hji; rw [hWT_eq] at hWj; unfold ins at hWj; simp [decide_eq_false hxb] at hWj
      exact ⟨j, hTj, hWj⟩
    · rw [hWj_eq j hTj hji] at hWj; exact ⟨j, hTj, hWj⟩

/-- Pure finite pigeonhole helper (`λ ≤ 2`): if `card L ≤ 2`, and every `x ∈ U` is paired with
    `cov x` (containing `x`) and `loopOf x ⊆ L` such that `card (cov x) = card (loopOf x)` and
    pairwise `card (inter (loopOf x) (loopOf y)) ≤ card (inter (cov x) (cov y))`,
    then `card U ≤ card L`! -/
theorem card_union_le_of_lambda_le_two {n : Nat} {L U : Subset n} (hL2 : card L ≤ 2)
    (cov : Fin n → Subset n) (loopOf : Fin n → Subset n)
    (hcov_mem : ∀ x : Fin n, U x = true → cov x x = true)
    (hloop_sub : ∀ x : Fin n, U x = true → sub (loopOf x) L)
    (hcard_eq : ∀ x : Fin n, U x = true → card (cov x) = card (loopOf x))
    (hinter_le : ∀ x y : Fin n, U x = true → U y = true →
      card (inter (loopOf x) (loopOf y)) ≤ card (inter (cov x) (cov y))) :
    card U ≤ card L := by
  have hpair_le : ∀ x y : Fin n, U x = true → U y = true →
      card (union (cov x) (cov y)) ≤ card (union (loopOf x) (loopOf y)) := by
    intro x y hx hy
    have h1 := card_union_add_card_inter (cov x) (cov y)
    have h2 := card_union_add_card_inter (loopOf x) (loopOf y)
    have hx' := hcard_eq x hx; have hy' := hcard_eq y hy; have hi := hinter_le x y hx hy; omega
  exact Classical.byContradiction fun hgt => by
    have hL_cases : card L = 0 ∨ card L = 1 ∨ card L = 2 := by omega
    rcases hL_cases with h0 | h1 | h2
    · obtain ⟨x, hxU, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := U) (by rw [card_empty]; omega)
      have hc1 : 1 ≤ card (cov x) := by
        have := card_mono (A := sing x) (B := cov x) (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hcov_mem x hxU)
        rw [card_sing] at this; exact this
      have hle := Nat.le_trans (Nat.le_of_eq (hcard_eq x hxU)) (card_mono (hloop_sub x hxU)); omega
    · obtain ⟨x, hxU, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := U) (by rw [card_empty]; omega)
      obtain ⟨y, hyU, hyx_f⟩ := exists_mem_sdiff_of_card_lt (A := sing x) (B := U) (by rw [card_sing]; omega)
      have hyx : y ≠ x := fun h => by subst h; unfold sing at hyx_f; simp at hyx_f
      have hpair_ge2 : 2 ≤ card (union (cov x) (cov y)) := by
        have hsub : sub (union (sing x) (sing y)) (union (cov x) (cov y)) := fun z hz => by
          unfold union sing at hz; unfold union
          rcases (Bool.or_eq_true _ _).mp hz with hzx | hzy
          · rw [of_decide_eq_true hzx]; simp [hcov_mem x hxU]
          · rw [of_decide_eq_true hzy]; simp [hcov_mem y hyU]
        have hc2 : card (union (sing x) (sing y)) = 2 := by
          have hi : inter (sing x) (sing y) = emptySet := by
            apply subset_ext; intro z; unfold inter sing emptySet
            by_cases h1' : z = x; subst h1'; simp [Ne.symm hyx]; simp [h1']
          have hcu := card_union_add_card_inter (sing x) (sing y)
          rw [hi, card_empty, card_sing, card_sing] at hcu; omega
        have := card_mono hsub; omega
      have hu_sub : sub (union (loopOf x) (loopOf y)) L := fun z hz => by
        unfold union at hz; exact ((Bool.or_eq_true _ _).mp hz).elim (hloop_sub x hxU z) (hloop_sub y hyU z)
      have hle := Nat.le_trans (hpair_le x y hxU hyU) (card_mono hu_sub); omega
    · obtain ⟨x, hxU, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := U) (by rw [card_empty]; omega)
      obtain ⟨y, hyU, hyx_f⟩ := exists_mem_sdiff_of_card_lt (A := sing x) (B := U) (by rw [card_sing]; omega)
      have hyx : y ≠ x := fun h => by subst h; unfold sing at hyx_f; simp at hyx_f
      have hxy_c : card (union (sing x) (sing y)) = 2 := by
        have hi : inter (sing x) (sing y) = emptySet := by
          apply subset_ext; intro w; unfold inter sing emptySet
          by_cases h1' : w = x; subst h1'; simp [Ne.symm hyx]; simp [h1']
        have hcu := card_union_add_card_inter (sing x) (sing y)
        rw [hi, card_empty, card_sing, card_sing] at hcu; omega
      obtain ⟨z, hzU, hzxy_f⟩ := exists_mem_sdiff_of_card_lt (A := union (sing x) (sing y)) (B := U) (by omega)
      have hzx : z ≠ x := fun h => by subst h; unfold union sing at hzxy_f; simp at hzxy_f
      have hzy : z ≠ y := fun h => by subst h; unfold union sing at hzxy_f; simp at hzxy_f
      have hle2 : ∀ a b : Fin n, U a = true → U b = true → card (union (cov a) (cov b)) ≤ 2 := by
        intro a b ha hb
        have hu : sub (union (loopOf a) (loopOf b)) L := fun w hw => by
          unfold union at hw; exact ((Bool.or_eq_true _ _).mp hw).elim (hloop_sub a ha w) (hloop_sub b hb w)
        exact Nat.le_trans (hpair_le a b ha hb) (by rw [← h2]; exact card_mono hu)
      have hsing_eq : ∀ a b c : Fin n, U a = true → U b = true → U c = true →
          a ≠ b → a ≠ c → b ≠ c → cov a = sing a := by
        intro a b c ha hb hc hab hac hbc
        have hsub : sub (sing a) (cov a) := fun w hw => by unfold sing at hw; rw [of_decide_eq_true hw]; exact hcov_mem a ha
        have hcard1 : card (cov a) = 1 := by
          have hge1 : 1 ≤ card (cov a) := by have := card_mono hsub; rw [card_sing] at this; exact this
          exact Classical.byContradiction fun hne1 => by
            have hge2 : 2 ≤ card (cov a) := by omega
            obtain ⟨w, hwa, hwa_ne⟩ := exists_mem_sdiff_of_card_lt (A := sing a) (B := cov a) (by rw [card_sing]; omega)
            have hwa' : w ≠ a := fun h => by subst h; unfold sing at hwa_ne; simp at hwa_ne
            have hpick : ∃ d : Fin n, U d = true ∧ d ≠ a ∧ d ≠ w := by
              by_cases hwb : w = b
              · exact ⟨c, hc, hac.symm, by rw [hwb]; exact hbc.symm⟩
              · exact ⟨b, hb, hab.symm, Ne.symm hwb⟩
            obtain ⟨d, hdU, hda, hdw⟩ := hpick
            have hsub3 : sub (ins d (union (sing a) (sing w))) (union (cov a) (cov d)) := fun u hu => by
              unfold ins union sing at hu; unfold union
              rcases (Bool.or_eq_true _ _).mp hu with h1' | h2'
              · rw [of_decide_eq_true h1']; simp [hcov_mem d hdU]
              · rcases (Bool.or_eq_true _ _).mp h2' with h3' | h4'
                · rw [of_decide_eq_true h3']; simp [hcov_mem a ha]
                · rw [of_decide_eq_true h4']; simp [hwa]
            have hc3 : card (ins d (union (sing a) (sing w))) = 3 := by
              have hnotd : union (sing a) (sing w) d = false := by unfold union sing; simp [hda, hdw]
              have haw : card (union (sing a) (sing w)) = 2 := by
                have hi : inter (sing a) (sing w) = emptySet := by
                  apply subset_ext; intro u; unfold inter sing emptySet
                  by_cases h1' : u = a; subst h1'; simp [Ne.symm hwa']; simp [h1']
                have hcu := card_union_add_card_inter (sing a) (sing w)
                rw [hi, card_empty, card_sing, card_sing] at hcu; omega
              rw [card_ins_of_false hnotd, haw]
            have h3le := card_mono hsub3; have h2ge := hle2 a d ha hdU; omega
        exact (eq_of_sub_of_card_eq hsub (by rw [card_sing, hcard1])).symm
      have hcx := hsing_eq x y z hxU hyU hzU hyx.symm hzx.symm hzy.symm
      have hcy := hsing_eq y x z hyU hxU hzU hyx hzy.symm hzx.symm
      have hcz := hsing_eq z x y hzU hxU hyU hzx hzy hyx.symm
      have hdisj : ∀ a b : Fin n, U a = true → U b = true → cov a = sing a → cov b = sing b →
          a ≠ b → inter (loopOf a) (loopOf b) = emptySet := by
        intro a b ha hb hca hcb hab
        have hci : inter (cov a) (cov b) = emptySet := by
          rw [hca, hcb]; apply subset_ext; intro w; unfold inter sing emptySet
          by_cases hwa : w = a; subst hwa; simp [hab]; simp [hwa]
        have h0 := hinter_le a b ha hb; rw [hci, card_empty] at h0
        exact card_eq_zero_iff.mp (by omega)
      have hixy := hdisj x y hxU hyU hcx hcy hyx.symm
      have hixz := hdisj x z hxU hzU hcx hcz hzx.symm
      have hiyz := hdisj y z hyU hzU hcy hcz hzy.symm
      have hlx : card (loopOf x) = 1 := by rw [← hcard_eq x hxU, hcx, card_sing]
      have hly : card (loopOf y) = 1 := by rw [← hcard_eq y hyU, hcy, card_sing]
      have hlz : card (loopOf z) = 1 := by rw [← hcard_eq z hzU, hcz, card_sing]
      have hyz_c : card (union (loopOf y) (loopOf z)) = 2 := by
        have := card_union_add_card_inter (loopOf y) (loopOf z); rw [hiyz, card_empty, hly, hlz] at this; omega
      have hix_yz : inter (loopOf x) (union (loopOf y) (loopOf z)) = emptySet := by
        apply subset_ext; intro w; unfold inter union emptySet
        cases hx' : loopOf x w; rfl
        cases hy' : loopOf y w
        · cases hz' : loopOf z w; rfl
          exfalso; have := congrFun hixz w; unfold inter emptySet at this; rw [hx', hz'] at this; exact Bool.noConfusion this
        · exfalso; have := congrFun hixy w; unfold inter emptySet at this; rw [hx', hy'] at this; exact Bool.noConfusion this
      have hxyz_c : card (union (loopOf x) (union (loopOf y) (loopOf z))) = 3 := by
        have := card_union_add_card_inter (loopOf x) (union (loopOf y) (loopOf z))
        rw [hix_yz, card_empty, hlx, hyz_c] at this; omega
      have hxyz_sub : sub (union (loopOf x) (union (loopOf y) (loopOf z))) L := fun w hw => by
        unfold union at hw
        rcases (Bool.or_eq_true _ _).mp hw with h1' | h2'
        · exact hloop_sub x hxU w h1'
        · exact ((Bool.or_eq_true _ _).mp h2').elim (hloop_sub y hyU w) (hloop_sub z hzU w)
      have hle := card_mono hxyz_sub; omega

/-! ### Non-loops, `d1Fibre`, No-Collision & Intersection Bound -/

/-- Removing loops does not reduce rank: `K.rk A = K.rk (inter A (nonloops K))`. -/
theorem rk_eq_rk_inter_nonloops {n : Nat} (K : FinMatroid n) (A : Subset n) :
    K.rk A = K.rk (inter A (nonloops K)) := by
  have aux : ∀ (k : Nat) (X : Subset n), card (sdiff X (nonloops K)) = k →
      K.rk X = K.rk (inter X (nonloops K)) := by
    intro k; induction k with
    | zero =>
      intro X hk
      have hsd := card_eq_zero_iff.mp hk
      have heq : inter X (nonloops K) = X := by
        apply subset_ext; intro z; unfold inter
        cases hXz : X z; rfl
        cases hnz : nonloops K z
        · exfalso; have := congrFun hsd z; unfold sdiff emptySet at this; rw [hXz, hnz] at this; exact Bool.noConfusion this
        · rfl
      rw [heq]
    | succ m ih =>
      intro X hk
      obtain ⟨e, he, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := sdiff X (nonloops K)) (by rw [card_empty]; omega)
      have ⟨heX, hen⟩ := (Bool.and_eq_true _ _).mp he
      have henf : nonloops K e = false := by cases h : nonloops K e; rfl; simp [h] at hen
      have heloop : K.rk (sing e) = 0 := by
        cases h : decide (K.rk (sing e) = 0)
        · exfalso
          have hnl : nonloops K e = true := (mem_nonloops_iff K e).mpr (by unfold IsLoop; exact of_decide_eq_false h)
          rw [henf] at hnl; exact Bool.noConfusion hnl
        · exact of_decide_eq_true h
      have hsubmod := K.rk_submod (sing e) (erase X e)
      have hu : union (sing e) (erase X e) = X := by
        apply subset_ext; intro z; unfold union sing erase
        by_cases hze : z = e; subst hze; simp [heX]; simp [hze]
      have hi : inter (sing e) (erase X e) = emptySet := by
        apply subset_ext; intro z; unfold inter sing erase emptySet
        by_cases hze : z = e
        · subst hze; simp
        · simp [hze]
      rw [hu, hi, rk_empty, heloop] at hsubmod
      have hge := K.rk_mono (erase X e) X (erase_sub X e)
      have hrk_eq : K.rk X = K.rk (erase X e) := by omega
      have hsd_eq : sdiff (erase X e) (nonloops K) = erase (sdiff X (nonloops K)) e := by
        apply subset_ext; intro z; unfold sdiff erase
        by_cases hze : z = e
        · subst hze; simp
        · simp [hze]
      have hcm : card (sdiff (erase X e) (nonloops K)) = m := by
        rw [hsd_eq]; have := card_erase_of_true he; omega
      have hint_eq : inter (erase X e) (nonloops K) = inter X (nonloops K) := by
        apply subset_ext; intro z; unfold inter erase
        by_cases hze : z = e
        · subst hze; simp [henf]
        · simp [hze]
      rw [hrk_eq, ih (erase X e) hcm, hint_eq]
  exact aux _ A rfl

/-- Every coloopless rank-1 matroid has at least 2 non-loops. -/
theorem coloopless_rank1_card_nonloops_ge2 {n : Nat} (K : FinMatroid n)
    (hrk : K.rank = 1) (hcol : IsColoopless K) : 2 ≤ card (nonloops K) := by
  exact Classical.byContradiction fun hlt => by
    have hc01 : card (nonloops K) = 0 ∨ card (nonloops K) = 1 := by omega
    rcases hc01 with h0 | h1
    · have hne : nonloops K = emptySet := card_eq_zero_iff.mp h0
      have hrf : K.rk fullSet = K.rk emptySet := by
        rw [rk_eq_rk_inter_nonloops K fullSet, hne]; congr 1
      unfold FinMatroid.rank at hrk; rw [hrf, rk_empty] at hrk; omega
    · obtain ⟨e, he, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := nonloops K) (by rw [card_empty]; omega)
      have hsing : nonloops K = sing e := by
        have hsub : sub (sing e) (nonloops K) := fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact he
        exact (eq_of_sub_of_card_eq hsub (by rw [card_sing, h1])).symm
      have hcol_e : IsColoop K e := by
        unfold IsColoop
        rw [rk_eq_rk_inter_nonloops K (erase fullSet e), hsing]
        have hi : inter (erase fullSet e) (sing e) = emptySet := by
          apply subset_ext; intro z; unfold inter erase fullSet sing emptySet
          by_cases hze : z = e
          · subst hze; simp
          · simp [hze]
        rw [hi, rk_empty, hrk]; omega
      exact hcol e hcol_e

/-- Universal ground-set cardinality of `K_S`: `card (sdiff (stratumP M B S) (privUnion M B S)) = stratumDeg M B S + card S`. -/
theorem card_sdiff_stratumP_privUnion {n : Nat} (M : FinMatroid n) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hdead : isDeadB M B S = true) :
    card (sdiff (stratumP M B S) (privUnion M B S)) = stratumDeg M B S + card S := by
  have ⟨hKrk, hle, _⟩ := stratumK_rank_and_coloopless M hB hSB hdead
  let P := stratumP M B S; let U := privUnion M B S; let E := sdiff P U
  have hS_sub_U : sub S U := fun i hSi => by
    unfold U privUnion; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by unfold privBlock; simp [hSi]⟩
  have hSP_disj : inter S P = emptySet := by
    apply subset_ext; intro x; unfold inter emptySet
    cases hSx : S x; rfl
    cases hPx : P x; rfl
    exfalso; have := hSB x hSx; unfold compl at this; rw [stratumP_sub_B M B S x hPx] at this; exact Bool.noConfusion this
  have hU_split : card U = card S + card (inter U P) := by
    have hu : union S (inter U P) = U := by
      apply subset_ext; intro x; unfold union inter
      cases hSx : S x
      · cases hUx : U x; rfl
        have hA := privUnion_sub_stratumA M B S x hUx; unfold stratumA union at hA; simp [hSx] at hA; exact hA
      · simp [hS_sub_U x hSx]
    have hi : inter S (inter U P) = emptySet := by
      apply subset_ext; intro x; unfold inter emptySet
      cases hSx : S x; rfl; cases hPx : P x; simp
      have := congrFun hSP_disj x; unfold inter emptySet at this; rw [hSx, hPx] at this; exact Bool.noConfusion this
    have := card_union_add_card_inter S (inter U P); rw [hu, hi, card_empty] at this; omega
  have hP_split : card P = card E + card (inter U P) := by
    have hu : union E (inter U P) = P := by apply subset_ext; intro x; unfold union E sdiff inter; cases P x <;> cases U x <;> rfl
    have hi : inter E (inter U P) = emptySet := by apply subset_ext; intro x; unfold inter E sdiff emptySet; cases P x <;> cases U x <;> rfl
    have := card_union_add_card_inter E (inter U P); rw [hu, hi, card_empty] at this; omega
  change card E = stratumDeg M B S + card S
  have hU_le_P : card U ≤ card P := hle
  have hdeg : stratumDeg M B S = card P - card U := hKrk
  omega

/-- For any zero-gap face `T` of dead `S`, `loopSetS M B T ⊆ loopSetS M B S`. -/
theorem zeroGap_loopSet_sub {n : Nat} (M : FinMatroid n) {B S T : Subset n}
    (hdeadS : isDeadB M B S = true) (hZ : IsZeroGapFace M B S T) :
    sub (loopSetS M B T) (loopSetS M B S) := by
  have ⟨_, hUsub, _⟩ := zeroGap_privUnion_sub_and_dead M hdeadS hZ
  intro b hb
  unfold loopSetS sdiff at hb ⊢
  have ⟨h1, hclT⟩ := (Bool.and_eq_true _ _).mp hb
  have ⟨hPT, hnotUT⟩ := (Bool.and_eq_true _ _).mp h1
  have hPS : stratumP M B S b = true := by
    unfold stratumP at hPT ⊢; rw [List.any_eq_true] at hPT ⊢
    obtain ⟨j, hj, h2⟩ := hPT; have ⟨hTj, hPj⟩ := (Bool.and_eq_true _ _).mp h2
    exact ⟨j, hj, by simp [hZ.1 j hTj, hPj]⟩
  have hclS : cl M (privUnion M B S) b = true := cl_mono M hUsub b hclT
  have hnotUS : privUnion M B S b = false := by
    cases h : privUnion M B S b; rfl; exfalso
    have hnotUT_f : privUnion M B T b = false := by cases h2 : privUnion M B T b; rfl; simp [h2] at hnotUT
    have hsub_er : sub (privUnion M B T) (erase (privUnion M B S) b) := fun z hz => by
      unfold erase; have hzb : z ≠ b := fun heq => by rw [heq, hnotUT_f] at hz; exact Bool.noConfusion hz
      simp [hUsub z hz, hzb]
    have hcl_er := cl_mono M hsub_er b hclT
    have hr1 := of_decide_eq_true hcl_er; rw [ins_erase_eq h] at hr1
    have hr2 := (isIndep_iff M _).mp hdeadS
    have hr3 := (isIndep_iff M _).mp (indep_subset M hdeadS (erase_sub _ b))
    have hc := card_erase_of_true h; omega
  simp [hPS, hnotUS, hclS]

/-- Set of coordinates `x ∈ T` whose unit monomial `unitMono x` is missing from `F T`. -/
def forbBSet {n : Nat} (F : Subset n → List (Monomial n)) (T : Subset n) : Subset n :=
  fun x => T x && !(memMonoB (unitMono x) (F T))

theorem mem_forbBSet_iff {n : Nat} (F : Subset n → List (Monomial n)) (T : Subset n) (x : Fin n) :
    forbBSet F T x = true ↔ T x = true ∧ unitMono x ∉ F T := by
  unfold forbBSet
  constructor
  · intro h; have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    refine ⟨h1, fun hm => ?_⟩
    have := (memMonoB_iff (unitMono x) (F T)).mpr hm; rw [this] at h2; exact Bool.noConfusion h2
  · rintro ⟨h1, h2⟩
    have hf : memMonoB (unitMono x) (F T) = false := by
      cases h : memMonoB (unitMono x) (F T); rfl; exact absurd ((memMonoB_iff _ _).mp h) h2
    simp [h1, hf]

/-- For ANY valid fibre `F T` on a dead stratum `T` (of ANY degree `d_T ≥ 0`),
    `card (forbBSet F T) = card (loopSetS M B T)`! -/
theorem card_forbBSet_eq_card_loopSetS {n : Nat} (M : FinMatroid n) {B T : Subset n}
    (hB : IsBasis M B) (hTB : sub T (compl B)) (hdeadT : isDeadB M B T = true)
    (F : Subset n → List (Monomial n)) (hV : IsValidFibre M B F T) :
    card (forbBSet F T) = card (loopSetS M B T) := by
  have hE := card_sdiff_stratumP_privUnion M hB hTB hdeadT
  by_cases hd0 : stratumDeg M B T = 0
  · -- d_T = 0: forbBSet F T = T and loopSetS M B T = sdiff (stratumP M B T) (privUnion M B T)!
    have hfb : forbBSet F T = T := by
      apply subset_ext; intro x
      cases hTx : T x
      · unfold forbBSet; simp [hTx]
      · refine (mem_forbBSet_iff F T x).mpr ⟨hTx, fun hm => ?_⟩
        have hdeg := hV.1.2.2.1 (unitMono x) hm; rw [monoDeg_unitMono, hd0] at hdeg; omega
    have hL : loopSetS M B T = sdiff (stratumP M B T) (privUnion M B T) := by
      apply subset_ext; intro x; unfold loopSetS
      cases hxE : sdiff (stratumP M B T) (privUnion M B T) x
      · simp
      · simp only [Bool.true_and]
        have hxP := ((Bool.and_eq_true _ _).mp hxE).1
        have hUsubA := privUnion_sub_stratumA M B T
        have hsubA : sub (ins x (privUnion M B T)) (stratumA M B T) := fun z hz => by
          unfold ins at hz; rcases (Bool.or_eq_true _ _).mp hz with hzx | hzU
          · rw [of_decide_eq_true hzx]; unfold stratumA union; simp [hxP]
          · exact hUsubA z hzU
        have hrkA := (stratumA_rank_and_coloopless M hB hTB).1
        have hKrk := (stratumK_rank_and_coloopless M hB hTB hdeadT).1
        have hU_rk : M.rk (privUnion M B T) = card (privUnion M B T) := (isIndep_iff M _).mp hdeadT
        have hA_rk : M.rk (stratumA M B T) = card (stratumP M B T) := by
          have := hrkA; unfold FinMatroid.rank at this; rw [restrictSub_rk] at this
          have hi : inter fullSet (stratumA M B T) = stratumA M B T := by apply subset_ext; intro z; unfold inter fullSet; rfl
          rw [hi] at this; exact this
        have hle := M.rk_mono _ _ hsubA
        have hge := M.rk_mono _ _ (sub_ins x (privUnion M B T))
        unfold cl; apply decide_eq_true; omega
    rw [hfb, hL, hE, hd0]; omega
  · -- d_T ≥ 1: layerCount (F T) 1 = card T - card (forbBSet F T) = card T - card (loopSetS M B T)!
    have hd_pos : 1 ≤ stratumDeg M B T := by omega
    have hh1 := stratumK_hCoeff_one_eq M hB hTB hdeadT hd_pos
    have hlay := hV.2.2.1 1
    -- Bijection between degree-1 monomials in F T and elements of sdiff T (forbBSet F T)!
    let keep : Subset n := fun x => T x && memMonoB (unitMono x) (F T)
    have hlay_eq : layerCount (F T) 1 = card keep := by
      unfold layerCount card; rw [countP_eq_length_filter, countP_eq_length_filter]
      cases n with
      | zero =>
        have hnil : (F T).filter (fun u => decide (monoDeg u = 1)) = [] := by
          cases hf : (F T).filter (fun u => decide (monoDeg u = 1)) with
          | nil => rfl
          | cons u _ =>
            exfalso
            have hu : u ∈ (F T).filter (fun u => decide (monoDeg u = 1)) := by rw [hf]; exact List.mem_cons_self
            have hd1 := of_decide_eq_true (List.mem_filter.mp hu).2
            have h0 : monoDeg u = 0 := by unfold monoDeg; rfl
            omega
        rw [hnil]; rfl
      | succ m =>
        let dflt : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
        let pick : Monomial (m + 1) → Fin (m + 1) := fun u =>
          match (List.finRange (m + 1)).find? (fun x => decide (u x = 1)) with
          | some x => x
          | none => dflt
        have hpick_unit : ∀ x : Fin (m + 1), pick (unitMono x) = x := by
          intro x; unfold pick
          cases hf : (List.finRange (m + 1)).find? (fun y => decide (unitMono x y = 1)) with
          | none =>
            exfalso; have := List.find?_eq_none.mp hf x (List.mem_finRange x)
            unfold unitMono at this; simp at this
          | some y =>
            have hy0 := List.find?_some hf; have hy := of_decide_eq_true hy0; unfold unitMono at hy
            exact Classical.byContradiction fun hne => by simp [hne] at hy
        have hdeg1_unit : ∀ u : Monomial (m + 1), monoDeg u = 1 → u = unitMono (pick u) := by
          intro u hu1
          have hex : ∃ x : Fin (m + 1), u x = 1 := by
            exact Classical.byContradiction fun hno => by
              have hz : ∀ x : Fin (m + 1), u x = 0 := fun x => by
                have hle : u x ≤ monoDeg u := by
                  have := monoDeg_update u x 0; omega
                have hne1 : u x ≠ 1 := fun h => hno ⟨x, h⟩; omega
              have h0 : u = zeroMono := funext hz
              rw [h0, monoDeg_zero] at hu1; omega
          obtain ⟨x, hx1⟩ := hex
          have hu_eq : u = unitMono x := by
            funext y; unfold unitMono
            by_cases hyx : y = x
            · subst hyx; simp [hx1]
            · simp only [hyx, ↓reduceIte]
              have h1 := monoDeg_update u x 0
              let u' : Monomial (m + 1) := fun z => if z = x then 0 else u z
              have hu'0 : monoDeg u' = 0 := by change monoDeg u' + u x = monoDeg u + 0 at h1; omega
              have h2 := monoDeg_update u' y 0
              have hu'y : u' y = u y := by unfold u'; simp [hyx]
              rw [hu'y, hu'0] at h2; omega
          rw [hu_eq, hpick_unit x]
        apply length_eq_of_nodup_bij (nodup_filter hV.1.1.1 _) (nodup_filter (List.nodup_finRange (m + 1)) _) pick unitMono
        · intro u hu
          have ⟨huF, hu1_b⟩ := List.mem_filter.mp hu
          have hu1 := of_decide_eq_true hu1_b
          have hu_eq := hdeg1_unit u hu1
          have hTpick : T (pick u) = true := by
            cases hTp : T (pick u)
            · exfalso
              have h0 := hV.2.1 u huF (pick u) hTp
              have h1 : unitMono (pick u) (pick u) = 0 := by rw [← hu_eq]; exact h0
              unfold unitMono at h1; simp at h1
            · rfl
          have hmem : memMonoB (unitMono (pick u)) (F T) = true :=
            (memMonoB_iff _ _).mpr (by rw [← hu_eq]; exact huF)
          exact List.mem_filter.mpr ⟨List.mem_finRange _, by unfold keep; simp [hTpick, hmem]⟩
        · intro x hx
          have hx_k := (List.mem_filter.mp hx).2; unfold keep at hx_k
          have hmem := (memMonoB_iff (unitMono x) (F T)).mp ((Bool.and_eq_true _ _).mp hx_k).2
          exact List.mem_filter.mpr ⟨hmem, decide_eq_true (monoDeg_unitMono x)⟩
        · intro u hu; exact (hdeg1_unit u (of_decide_eq_true (List.mem_filter.mp hu).2)).symm
        · intro x _; exact hpick_unit x
    have hT_split : card T = card keep + card (forbBSet F T) := by
      have hu : union keep (forbBSet F T) = T := by
        apply subset_ext; intro x; unfold union keep forbBSet
        cases T x <;> cases memMonoB (unitMono x) (F T) <;> rfl
      have hi : inter keep (forbBSet F T) = emptySet := by
        apply subset_ext; intro x; unfold inter keep forbBSet emptySet
        cases T x <;> cases memMonoB (unitMono x) (F T) <;> rfl
      have := card_union_add_card_inter keep (forbBSet F T); rw [hu, hi, card_empty] at this; omega
    omega

/-- Helper A: If `T` is a zero-gap dead face of dead `S`, `i ∈ T`, `b ∈ B`, `b ∉ U_S`, and `b ∈ cl_M (privBlock M B S i)`,
    then `ins b (privBlock M B S i) = fundCirc M B i` AND `sing i` fires live inside `T` so `unitMono i ∉ F T`! -/
theorem sing_fires_of_cl_privBlock {n : Nat} (M : FinMatroid n) {B S T : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hdeadS : isDeadB M B S = true)
    (hZ : IsZeroGapFace M B S T) {i b : Fin n} (hTi : T i = true)
    (hbB : B b = true) (hb_notUS : privUnion M B S b = false)
    (hcl : cl M (privBlock M B S i) b = true) :
    ins b (privBlock M B S i) = fundCirc M B i ∧
    firesB M B (sing i) (addMono (baseline M B T) (unitMono i)) = true := by
  have hSi : S i = true := hZ.1 i hTi
  have hWi_sub_US : sub (privBlock M B S i) (privUnion M B S) := fun z hz => by
    unfold privUnion; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp [hSi, hz]⟩
  have hb_notWi : privBlock M B S i b = false := by
    cases h : privBlock M B S i b; rfl
    exfalso; have := hWi_sub_US b h; rw [hb_notUS] at this; exact Bool.noConfusion this
  have hbi_ne : b ≠ i := fun h => by
    subst h; have : privBlock M B S b b = true := by unfold privBlock; simp
    rw [hb_notWi] at this; exact Bool.noConfusion this
  have hbPi : fundSupp M B i b = true := by
    cases h : fundSupp M B i b
    · exfalso
      have hcl_i : cl M (erase B b) i = true := by
        cases hc : cl M (erase B b) i
        · have := (fundSupp_iff_in_cl_erase M hB hbB).mpr hc; rw [h] at this; exact Bool.noConfusion this
        · rfl
      have hsub : sub (privBlock M B S i) (cl M (erase B b)) := fun z hz => by
        unfold privBlock at hz; rcases (Bool.or_eq_true _ _).mp hz with hzi | h1
        · rw [of_decide_eq_true hzi]; exact hcl_i
        · have hzB := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h1).1).1
          have hzb : z ≠ b := fun heq => by
            subst heq; have := hWi_sub_US z (by unfold privBlock; rw [Bool.or_eq_true]; right; exact h1)
            rw [hb_notUS] at this; exact Bool.noConfusion this
          exact sub_cl M (erase B b) z (by unfold erase; simp [hzB, hzb])
      have hcl_b := cl_mono M hsub b hcl; rw [cl_idem] at hcl_b
      have hr1 := of_decide_eq_true hcl_b; rw [ins_erase_eq hbB] at hr1
      have hr2 := (isIndep_iff M B).mp hB.1
      have hr3 := (isIndep_iff M _).mp (indep_subset M hB.1 (erase_sub B b))
      have hc := card_erase_of_true hbB; omega
    · rfl
  have hsubC : sub (ins b (privBlock M B S i)) (fundCirc M B i) := fun z hz => by
    unfold ins at hz; unfold fundCirc ins
    rcases (Bool.or_eq_true _ _).mp hz with hzb | hzW
    · rw [of_decide_eq_true hzb]; simp [hbPi]
    · unfold privBlock at hzW; rcases (Bool.or_eq_true _ _).mp hzW with hzi | h1
      · simp [hzi]
      · simp [((Bool.and_eq_true _ _).mp h1).1]
  have hdep : M.isIndep (ins b (privBlock M B S i)) = false := by
    have hWi_ind : M.isIndep (privBlock M B S i) = true := indep_subset M hdeadS hWi_sub_US
    have hcl' := of_decide_eq_true hcl
    have hrk : M.rk (ins b (privBlock M B S i)) = card (privBlock M B S i) := by
      rw [hcl', (isIndep_iff M _).mp hWi_ind]
    have hc := card_ins_of_false hb_notWi
    cases hi' : M.isIndep (ins b (privBlock M B S i)); rfl
    exfalso; have := (isIndep_iff M _).mp hi'; omega
  have hcirc := fundCirc_isCircuit M hB (compl_to_false (hSB i hSi))
  have heqC : ins b (privBlock M B S i) = fundCirc M B i :=
    Classical.byContradiction fun hne => by
      obtain ⟨x, hxC, hxA⟩ := exists_mem_sdiff_of_card_lt (card_lt_of_sub_ne hsubC hne)
      have hsub_er : sub (ins b (privBlock M B S i)) (erase (fundCirc M B i) x) := fun z hz => by
        unfold erase; have hzx : z ≠ x := fun h => by rw [h, hxA] at hz; exact Bool.noConfusion hz
        simp [hsubC z hz, hzx]
      have hprop := indep_subset M (hcirc.1.2 x hxC) hsub_er
      rw [hdep] at hprop; exact Bool.noConfusion hprop
  have hWsing : privBlock M B (sing i) i = fundCirc M B i := by
    apply subset_ext; intro z; unfold privBlock fundCirc ins
    by_cases hzi : z = i; subst hzi; simp
    simp only [decide_eq_false hzi, Bool.false_or]
    cases hPz : fundSupp M B i z; simp
    simp only [Bool.true_and]; rw [List.all_eq_true]; intro j _
    by_cases hji : j = i; subst hji; simp
    unfold sing; simp [hji]
  refine ⟨heqC, (firesB_iff M B (sing i) _).mpr fun x hx => ?_⟩
  unfold sing at hx; rw [of_decide_eq_true hx]
  unfold addMono unitMono; simp only [↓reduceIte]
  have hbT : baseline M B T i = baseline M B S i := hZ.2.2.2 i hTi
  rw [hbT]; unfold baseline; simp only [sing, decide_true, ↓reduceIte, hSi]
  rw [hWsing, ← heqC, card_ins_of_false hb_notWi]; omega

/-- Helper B: If `U_S = S` (every `baseline M B S x = 1`), `T` is a zero-gap dead face of `S`,
    `i, j ∈ T` (`i ≠ j`), `b ∈ B`, `cl M {i, j} b = true`, `P_i = ins b P_j`, and `b ∉ P_j`,
    then `R = {i, j}` is live and fires at `baseline M B T + unitMono i`! -/
theorem pair_fires_of_fundSupp_ins {n : Nat} (M : FinMatroid n) {B S T : Subset n}
    (hSB : sub S (compl B)) (hdeadS : isDeadB M B S = true) (hUS_eq : privUnion M B S = S)
    (hZ : IsZeroGapFace M B S T) {i j b : Fin n} (hTi : T i = true) (hTj : T j = true) (hne : i ≠ j)
    (hbB : B b = true) (hcl : cl M (union (sing i) (sing j)) b = true)
    (hPeq : fundSupp M B i = ins b (fundSupp M B j)) (hbj : fundSupp M B j b = false) :
    let R := union (sing i) (sing j)
    sub R T ∧ R ≠ emptySet ∧ R ≠ T ∧ isDeadB M B R = false ∧
    firesB M B R (addMono (baseline M B T) (unitMono i)) = true := by
  intro R
  have hRT : sub R T := fun z hz => by
    unfold R union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with hzi | hzj
    · rw [of_decide_eq_true hzi]; exact hTi
    · rw [of_decide_eq_true hzj]; exact hTj
  have hRne : R ≠ emptySet := fun h => by
    have := congrFun h i; unfold R union sing emptySet at this; simp at this
  have hbase1 : ∀ x : Fin n, S x = true → baseline M B S x = 1 := by
    intro x hSx
    have hWx : privBlock M B S x = sing x := by
      apply subset_ext; intro z; unfold sing
      by_cases hzx : z = x
      · subst hzx; unfold privBlock; simp
      · simp only [decide_eq_false hzx]
        cases hW : privBlock M B S x z; rfl
        exfalso
        have hzUS : privUnion M B S z = true := by
          unfold privUnion; rw [List.any_eq_true]; exact ⟨x, List.mem_finRange x, by simp [hSx, hW]⟩
        rw [hUS_eq] at hzUS
        unfold privBlock at hW; simp only [decide_eq_false hzx, Bool.false_or] at hW
        have hzB := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hW).1).1
        have := hSB z hzUS; unfold compl at this; rw [hzB] at this; exact Bool.noConfusion this
    unfold baseline; simp [hSx, hWx, card_sing]
  have hbi_ne : b ≠ i := fun h => by
    subst h; have := hSB b (hZ.1 b hTi); unfold compl at this; rw [hbB] at this; exact Bool.noConfusion this
  have hbj_ne : b ≠ j := fun h => by
    subst h; have := hSB b (hZ.1 b hTj); unfold compl at this; rw [hbB] at this; exact Bool.noConfusion this
  have hWiR : privBlock M B R i = ins b (sing i) := by
    apply subset_ext; intro z; unfold privBlock ins sing
    by_cases hzi : z = i; subst hzi; simp
    by_cases hzb : z = b
    · subst hzb; simp only [decide_true, Bool.true_or, decide_eq_false hbi_ne, Bool.false_or]
      rw [hPeq]; unfold ins; simp only [decide_true, Bool.true_or, Bool.true_and]
      rw [List.all_eq_true]; intro k _
      by_cases hki : k = i; subst hki; simp
      by_cases hkj : k = j; subst hkj; simp [hbj]
      unfold R union sing; simp [hki, hkj]
    · simp only [decide_eq_false hzb, decide_eq_false hzi, Bool.false_or]
      rw [hPeq]; unfold ins; simp only [decide_eq_false hzb, Bool.false_or]
      cases hPz : fundSupp M B j z; simp
      simp only [Bool.true_and]; rw [List.all_eq_false]
      exact ⟨j, List.mem_finRange j, by unfold R union sing; simp [Ne.symm hne, hPz]⟩
  have hWjR : privBlock M B R j = sing j := by
    apply subset_ext; intro z; unfold privBlock sing
    by_cases hzj : z = j; subst hzj; simp
    simp only [decide_eq_false hzj, Bool.false_or]
    cases hPz : fundSupp M B j z; simp
    simp only [Bool.true_and]; rw [List.all_eq_false]
    have hPi : fundSupp M B i z = true := by rw [hPeq]; unfold ins; simp [hPz]
    exact ⟨i, List.mem_finRange i, by unfold R union sing; simp [hne, hPi]⟩
  have hUR_eq : privUnion M B R = ins b R := by
    apply subset_ext; intro z; unfold privUnion ins
    by_cases hzb : z = b
    · subst hzb; simp only [decide_true, Bool.true_or]
      rw [List.any_eq_true]; refine ⟨i, List.mem_finRange i, ?_⟩
      rw [hWiR]; unfold R union sing ins; simp
    · simp only [decide_eq_false hzb, Bool.false_or]
      cases hRz : R z
      · rw [List.any_eq_false]; intro k _
        by_cases hki : k = i
        · rw [hki, hWiR]
          have hzi : z ≠ i := fun h => by subst h; unfold R union sing at hRz; simp at hRz
          unfold ins sing; simp [hzb, hzi]
        · by_cases hkj : k = j
          · rw [hkj, hWjR]
            have hzj : z ≠ j := fun h => by subst h; unfold R union sing at hRz; simp at hRz
            unfold sing; simp [hzj]
          · unfold R union sing; simp [hki, hkj]
      · rw [List.any_eq_true]
        unfold R union sing at hRz; rcases (Bool.or_eq_true _ _).mp hRz with hzi | hzj
        · rw [of_decide_eq_true hzi]; refine ⟨i, List.mem_finRange i, ?_⟩
          rw [hWiR]; unfold R union sing ins; simp
        · rw [of_decide_eq_true hzj]; refine ⟨j, List.mem_finRange j, ?_⟩
          rw [hWjR]; unfold R union sing; simp
  have hRlive : isDeadB M B R = false := by
    unfold isDeadB; rw [hUR_eq]
    have hb_notR : R b = false := by unfold R union sing; simp [hbi_ne, hbj_ne]
    have hcl' := of_decide_eq_true hcl
    have hle := M.rk_le_card R
    have hc := card_ins_of_false hb_notR
    cases h : M.isIndep (ins b R); rfl
    exfalso; have := (isIndep_iff M _).mp h; change M.rk (ins b R) = M.rk R at hcl'; omega
  have hTdead : isDeadB M B T = true := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
  refine ⟨hRT, hRne, fun h => by rw [h] at hRlive; exact Bool.noConfusion (hTdead.symm.trans hRlive), hRlive, ?_⟩
  · exact (firesB_iff M B R _).mpr fun x hx => by
      unfold R union sing at hx; rcases (Bool.or_eq_true _ _).mp hx with hxi | hxj
      · rw [of_decide_eq_true hxi]
        have hRi : R i = true := by unfold R union sing; simp
        unfold addMono unitMono; simp only [↓reduceIte]
        rw [hZ.2.2.2 i hTi, hbase1 i (hZ.1 i hTi)]
        unfold baseline; rw [hRi]; simp only [↓reduceIte, hWiR]
        rw [card_ins_of_false (by unfold sing; simp [hbi_ne]), card_sing]; omega
      · rw [of_decide_eq_true hxj]
        have hRj : R j = true := by unfold R union sing; simp
        unfold addMono unitMono; simp only [hne.symm, ↓reduceIte, Nat.add_zero]
        rw [hZ.2.2.2 j hTj, hbase1 j (hZ.1 j hTj)]
        unfold baseline; rw [hRj]; simp only [↓reduceIte, hWjR, card_sing]; omega



/-- Private blocks `privBlock M B S x` and `privBlock M B S y` are disjoint for distinct `x ≠ y ∈ S`. -/
theorem privBlock_disj {n : Nat} (M : FinMatroid n) {B S : Subset n} (hSB : sub S (compl B))
    {x y : Fin n} (hSx : S x = true) (hSy : S y = true) (hne : x ≠ y) :
    ∀ z : Fin n, privBlock M B S x z = true → privBlock M B S y z = true → False := by
  intro z hzx hzy
  unfold privBlock at hzx hzy
  rcases (Bool.or_eq_true _ _).mp hzx with h1 | h1
  · have hz_eq : z = x := of_decide_eq_true h1
    subst hz_eq
    rcases (Bool.or_eq_true _ _).mp hzy with h2 | h2
    · exact hne (of_decide_eq_true h2)
    · have hxB := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h2).1).1
      have := hSB z hSx; unfold compl at this; rw [hxB] at this; exact Bool.noConfusion this
  · rcases (Bool.or_eq_true _ _).mp hzy with h2 | h2
    · have hz_eq : z = y := of_decide_eq_true h2
      subst hz_eq
      have hyB := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h1).1).1
      have := hSB z hSy; unfold compl at this; rw [hyB] at this; exact Bool.noConfusion this
    · have hPx := ((Bool.and_eq_true _ _).mp h1).1
      have hall := ((Bool.and_eq_true _ _).mp h2).2; rw [List.all_eq_true] at hall
      have hx := hall x (List.mem_finRange x); simp [hSx, hne, hPx] at hx

/-- For a rank-5 matroid, any dead quadruple (`card S = 4`) with `stratumDeg M B S = 1` has `privUnion M B S = S`. -/
theorem privUnion_eq_self_of_card4_d1 {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hdeadS : isDeadB M B S = true)
    (hS4 : card S = 4) (hd1 : stratumDeg M B S = 1) :
    privUnion M B S = S := by
  have ⟨hKrk, hle, _⟩ := stratumK_rank_and_coloopless M hB hSB hdeadS
  have hP5 : card (stratumP M B S) ≤ 5 := by
    have := card_mono (stratumP_sub_B M B S); rw [hB.2, hr] at this; exact this
  have hS_sub_U : sub S (privUnion M B S) := fun x hSx => by
    unfold privUnion; rw [List.any_eq_true]; exact ⟨x, List.mem_finRange x, by unfold privBlock; simp [hSx]⟩
  have hU_ge := card_mono hS_sub_U
  have hU4 : card (privUnion M B S) = 4 := by omega
  exact (eq_of_sub_of_card_eq hS_sub_U (by omega)).symm

/-- **No-Collision Theorem (`card S = 3` or `card S = 4`, `d_S = 1`)**:
    If `i ∈ S` is Type-A with witness `(b, T_A)` from `typeA_witness_unique`, and `T` is a zero-gap
    dead face of `S` with valid fibre `F T` and `b ∈ loopSetS M B T`, then `i ∈ T` and `unitMono i ∉ F T`! -/
theorem no_collision_typeA_zeroGap {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S T : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hdeadS : isDeadB M B S = true)
    (hS34 : card S = 3 ∨ card S = 4) (hd1 : stratumDeg M B S = 1)
    (F : Subset n → List (Monomial n))
    (hZ : IsZeroGapFace M B S T) (hVT : IsValidFibre M B F T)
    {i b : Fin n} {T_A : Subset n}
    (hb_LS : loopSetS M B S b = true)
    (hDb_i : minSpanU M (privUnion M B S) b i = true)
    (hbPi : fundSupp M B i b = true)
    (hTA_sub : sub T_A S) (hTA_ne : T_A ≠ emptySet) (_hTA_neS : T_A ≠ S)
    (hTA_live : isDeadB M B T_A = false)
    (hTA_fire : firesB M B T_A (addMono (baseline M B S) (unitMono i)) = true)
    (hTA_i : T_A i = true)
    (hDb_sub_TA : sub (minSpanU M (privUnion M B S) b) (inter (privUnion M B T_A) (privUnion M B S)))
    (hb_allTA : ∀ j : Fin n, T_A j = true → j ≠ i → fundSupp M B j b = false)
    (hUTA_blocks : ∀ x : Fin n, inter (privUnion M B T_A) (privUnion M B S) x = true →
      ∃ j : Fin n, T_A j = true ∧ privBlock M B S j x = true)
    (hb_LT : loopSetS M B T b = true) :
    T i = true ∧ unitMono i ∉ F T := by
  have ⟨hWeq, hUT_sub_US, hTdead⟩ := zeroGap_privUnion_sub_and_dead M hdeadS hZ
  have hb_clUS : cl M (privUnion M B S) b = true := ((Bool.and_eq_true _ _).mp hb_LS).2
  have hb_clUT : cl M (privUnion M B T) b = true := ((Bool.and_eq_true _ _).mp hb_LT).2
  have hb_notUS : privUnion M B S b = false := by
    have h1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hb_LS).1).2
    cases h : privUnion M B S b; rfl; simp [h] at h1
  have hbB : B b = true := ((Bool.and_eq_true _ _).mp hbPi).1
  have hDb_sub_UT : sub (minSpanU M (privUnion M B S) b) (privUnion M B T) :=
    (cl_iff_minSpanU_sub M hdeadS hb_clUS hUT_sub_US).mp hb_clUT
  have hSi : S i = true := hTA_sub i hTA_i
  have hTi : T i = true := by
    have hiUT := hDb_sub_UT i hDb_i
    have hiA := privUnion_sub_stratumA M B T i hiUT
    unfold stratumA union at hiA
    rcases (Bool.or_eq_true _ _).mp hiA with h1 | h2
    · exact h1
    · exfalso; have := hSB i hSi; unfold compl at this; rw [stratumP_sub_B M B T i h2] at this; exact Bool.noConfusion this
  refine ⟨hTi, fun hmem => ?_⟩
  -- Case 1: T_A ⊆ T (then T_A ≠ T since T_A live & T dead, and T_A fires inside T at b_T + e_i!)
  by_cases hsub : sub T_A T
  · have hTA_neT : T_A ≠ T := fun h => by rw [h, hTdead] at hTA_live; exact Bool.noConfusion hTA_live
    have hfireT : firesB M B T_A (addMono (baseline M B T) (unitMono i)) = true := by
      apply (firesB_iff M B T_A _).mpr; intro x hx
      have h1 := (firesB_iff M B T_A _).mp hTA_fire x hx
      unfold addMono at h1 ⊢; rw [hZ.2.2.2 x (hsub x hx)]; exact h1
    have hdead_TA := (hVT.2.2.2 (unitMono i) hmem T_A hsub hTA_ne hTA_neT hfireT).1
    rw [hTA_live] at hdead_TA; exact Bool.noConfusion hdead_TA
  · -- Case 2: T_A ⊄ T!
    have hDb_cl : cl M (minSpanU M (privUnion M B S) b) b = true :=
      (cl_iff_minSpanU_sub M hdeadS hb_clUS (fun z hz => ((Bool.and_eq_true _ _).mp hz).1)).mpr (sub_refl _)
    have hsing_contra : cl M (privBlock M B S i) b = true → False := by
      intro hcl_Wi
      have ⟨_, hfire_sing⟩ := sing_fires_of_cl_privBlock M hB hSB hdeadS hZ hTi hbB hb_notUS hcl_Wi
      have hsub_s : sub (sing i) T := fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hTi
      have hne_s : sing i ≠ emptySet := fun h => by have := congrFun h i; unfold sing emptySet at this; simp at this
      have hlive_s := singleton_live M hB (compl_to_false (hSB i hSi))
      have hne_sT : sing i ≠ T := fun h => by rw [h, hTdead] at hlive_s; exact Bool.noConfusion hlive_s
      have hdead_s := (hVT.2.2.2 (unitMono i) hmem (sing i) hsub_s hne_s hne_sT hfire_sing).1
      rw [hlive_s] at hdead_s; exact Bool.noConfusion hdead_s
    rcases hS34 with hS3 | hS4
    · -- |S| = 3: |T| = 2, |T_A| ≤ 2, T_A ⊄ T, i ∈ T ∩ T_A ⇒ T ∩ T_A = {i} ⇒ D_b ⊆ W_i(S)!
      have hT_lt : card T < 3 := by rw [← hS3]; exact card_lt_of_sub_ne hZ.1 hZ.2.2.1
      have hTA_lt : card T_A < 3 := by rw [← hS3]; exact card_lt_of_sub_ne hTA_sub _hTA_neS
      have hR_lt : card (inter T T_A) < card T_A :=
        card_lt_of_sub_ne (inter_sub_right T T_A) fun heq => hsub (by rw [← heq]; exact inter_sub_left T T_A)
      have hR_sub1 : sub (sing i) (inter T T_A) := fun z hz => by
        unfold sing at hz; rw [of_decide_eq_true hz]; unfold inter; simp [hTi, hTA_i]
      have hR_ge1 : 1 ≤ card (inter T T_A) := by have := card_mono hR_sub1; rw [card_sing] at this; exact this
      have hR_eq : inter T T_A = sing i := (eq_of_sub_of_card_eq hR_sub1 (by rw [card_sing]; omega)).symm
      have hDb_sub_Wi : sub (minSpanU M (privUnion M B S) b) (privBlock M B S i) := by
        intro z hz
        have hzUT := hDb_sub_UT z hz
        unfold privUnion at hzUT; rw [List.any_eq_true] at hzUT
        obtain ⟨x, _, h1⟩ := hzUT; have ⟨hTx, hWx⟩ := (Bool.and_eq_true _ _).mp h1
        rw [hWeq x hTx] at hWx
        obtain ⟨y, hTAy, hWy⟩ := hUTA_blocks z (hDb_sub_TA z hz)
        have hxy : x = y := Classical.byContradiction fun hne => privBlock_disj M hSB (hZ.1 x hTx) (hTA_sub y hTAy) hne z hWx hWy
        subst hxy
        have hxR : inter T T_A x = true := by unfold inter; simp [hTx, hTAy]
        rw [hR_eq] at hxR; unfold sing at hxR; rw [of_decide_eq_true hxR] at hWx; exact hWx
      exact hsing_contra (cl_mono M hDb_sub_Wi b hDb_cl)
    · -- |S| = 4, d_S = 1 ⇒ U_S = S! And T ∩ T_A has size 1 or 2!
      have hUS_eq : privUnion M B S = S := privUnion_eq_self_of_card4_d1 M hr hB hSB hdeadS hS4 hd1
      have hTA_lt : card T_A < 4 := by rw [← hS4]; exact card_lt_of_sub_ne hTA_sub _hTA_neS
      have hR_lt : card (inter T T_A) < card T_A :=
        card_lt_of_sub_ne (inter_sub_right T T_A) fun heq => hsub (by rw [← heq]; exact inter_sub_left T T_A)
      have hDb_sub_R : sub (minSpanU M (privUnion M B S) b) (inter T T_A) := by
        intro z hz
        have hzUT := hDb_sub_UT z hz
        have hzUS := hUT_sub_US z hzUT; rw [hUS_eq] at hzUS
        have hzT : T z = true := by
          have hzA := privUnion_sub_stratumA M B T z hzUT; unfold stratumA union at hzA
          rcases (Bool.or_eq_true _ _).mp hzA with h1 | h2
          · exact h1
          · exfalso; have := hSB z hzUS; unfold compl at this; rw [stratumP_sub_B M B T z h2] at this; exact Bool.noConfusion this
        have hzTA : T_A z = true := by
          have hzUTA := ((Bool.and_eq_true _ _).mp (hDb_sub_TA z hz)).1
          have hzA := privUnion_sub_stratumA M B T_A z hzUTA; unfold stratumA union at hzA
          rcases (Bool.or_eq_true _ _).mp hzA with h1 | h2
          · exact h1
          · exfalso; have := hSB z hzUS; unfold compl at this; rw [stratumP_sub_B M B T_A z h2] at this; exact Bool.noConfusion this
        unfold inter; simp [hzT, hzTA]
      have hWi_eq : privBlock M B S i = sing i := by
        apply subset_ext; intro z; unfold sing
        by_cases hzi : z = i; subst hzi; unfold privBlock; simp
        simp only [decide_eq_false hzi]; cases hW : privBlock M B S i z; rfl; exfalso
        have hzUS : privUnion M B S z = true := by unfold privUnion; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp [hSi, hW]⟩
        rw [hUS_eq] at hzUS; unfold privBlock at hW; simp only [decide_eq_false hzi, Bool.false_or] at hW
        have hzB := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hW).1).1
        have := hSB z hzUS; unfold compl at this; rw [hzB] at this; exact Bool.noConfusion this
      have hR_sub1 : sub (sing i) (inter T T_A) := fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; unfold inter; simp [hTi, hTA_i]
      have hR_ge1 : 1 ≤ card (inter T T_A) := by have := card_mono hR_sub1; rw [card_sing] at this; exact this
      have hR12 : card (inter T T_A) = 1 ∨ card (inter T T_A) = 2 := by omega
      rcases hR12 with hR1 | hR2
      · have hR_eq : inter T T_A = sing i := (eq_of_sub_of_card_eq hR_sub1 (by rw [card_sing, hR1])).symm
        rw [← hWi_eq] at hR_eq
        exact hsing_contra (cl_mono M (by rw [← hR_eq]; exact hDb_sub_R) b hDb_cl)
      · obtain ⟨j, hjR, hji_f⟩ := exists_mem_sdiff_of_card_lt (A := sing i) (B := inter T T_A) (by rw [card_sing, hR2]; omega)
        have hji : j ≠ i := fun h => by subst h; unfold sing at hji_f; simp at hji_f
        have ⟨hTj, hTAj⟩ := (Bool.and_eq_true _ _).mp hjR
        have hR_eq : inter T T_A = union (sing i) (sing j) := by
          have hsub2 : sub (union (sing i) (sing j)) (inter T T_A) := fun z hz => by
            unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
            · rw [of_decide_eq_true h1]; unfold inter; simp [hTi, hTA_i]
            · rw [of_decide_eq_true h2]; exact hjR
          have hc2 : card (union (sing i) (sing j)) = 2 := by
            have hi : inter (sing i) (sing j) = emptySet := by
              apply subset_ext; intro z; unfold inter sing emptySet; by_cases h1 : z = i; subst h1; simp [Ne.symm hji]; simp [h1]
            have := card_union_add_card_inter (sing i) (sing j); rw [hi, card_empty, card_sing, card_sing] at this; omega
          exact (eq_of_sub_of_card_eq hsub2 (by rw [hc2, hR2])).symm
        have hcl_R : cl M (union (sing i) (sing j)) b = true := cl_mono M (by rw [← hR_eq]; exact hDb_sub_R) b hDb_cl
        cases hcli : cl M (sing i) b
        · have hbj := hb_allTA j hTAj hji
          have hPeq := fundSupp_eq_ins_of_cl_pair M hB hbB hcl_R hcli hbPi hbj
          have ⟨hRT, hRne, hRneT, hRlive, hRfire⟩ :=
            pair_fires_of_fundSupp_ins M hSB hdeadS hUS_eq hZ hTi hTj hji.symm hbB hcl_R hPeq hbj
          have hdead_R := (hVT.2.2.2 (unitMono i) hmem (union (sing i) (sing j)) hRT hRne hRneT hRfire).1
          rw [hRlive] at hdead_R; exact Bool.noConfusion hdead_R
        · exact hsing_contra (by rw [hWi_eq]; exact hcli)

/-- **Intersection Bound Theorem (`card S = 3` or `card S = 4`, `d_S = 1`)**:
    For any two zero-gap dead faces `T1, T2` of dead `S` (with `F` valid on all dead proper faces of `S`),
    `card (inter (loopSetS M B T1) (loopSetS M B T2)) ≤ card (inter (forbBSet F T1) (forbBSet F T2))`! -/
theorem intersection_bound_zeroGap {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S T1 T2 : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hdeadS : isDeadB M B S = true)
    (hS34 : card S = 3 ∨ card S = 4) (hd1 : stratumDeg M B S = 1)
    (F : Subset n → List (Monomial n))
    (hFvalid : ∀ T : Subset n, sub T S → T ≠ emptySet → T ≠ S → isDeadB M B T = true → IsValidFibre M B F T)
    (hZ1 : IsZeroGapFace M B S T1) (hZ2 : IsZeroGapFace M B S T2) :
    card (inter (loopSetS M B T1) (loopSetS M B T2)) ≤ card (inter (forbBSet F T1) (forbBSet F T2)) := by
  have ⟨hW1, hU1_sub, hT1dead⟩ := zeroGap_privUnion_sub_and_dead M hdeadS hZ1
  have ⟨hW2, hU2_sub, hT2dead⟩ := zeroGap_privUnion_sub_and_dead M hdeadS hZ2
  have hV1 := hFvalid T1 hZ1.1 hZ1.2.1 hZ1.2.2.1 hT1dead
  have hV2 := hFvalid T2 hZ2.1 hZ2.2.1 hZ2.2.2.1 hT2dead
  -- Helper: if T1 ⊆ T2, then loopSetS T1 ⊆ loopSetS T2 and forbBSet F T1 ⊆ forbBSet F T2!
  have hsub_case : ∀ (A C : Subset n), IsZeroGapFace M B S A → IsZeroGapFace M B S C → sub A C →
      card (inter (loopSetS M B A) (loopSetS M B C)) ≤ card (inter (forbBSet F A) (forbBSet F C)) := by
    intro A C hZA hZC hAC
    have ⟨_, _, hAd⟩ := zeroGap_privUnion_sub_and_dead M hdeadS hZA
    have ⟨_, _, hCd⟩ := zeroGap_privUnion_sub_and_dead M hdeadS hZC
    have hVA := hFvalid A hZA.1 hZA.2.1 hZA.2.2.1 hAd
    have hVC := hFvalid C hZC.1 hZC.2.1 hZC.2.2.1 hCd
    have hfb_sub : sub (forbBSet F A) (inter (forbBSet F A) (forbBSet F C)) := by
      intro x hx
      have ⟨hAx, hnmA⟩ := (mem_forbBSet_iff F A x).mp hx
      unfold inter; rw [hx, Bool.true_and]
      refine (mem_forbBSet_iff F C x).mpr ⟨hAC x hAx, fun hmC => ?_⟩
      by_cases hACeq : A = C
      · rw [hACeq] at hnmA; exact hnmA hmC
      · have hfireA : firesB M B A (addMono (baseline M B C) (unitMono x)) = true := by
          apply (firesB_iff M B A _).mpr; intro y hy
          unfold addMono; rw [hZA.2.2.2 y hy, hZC.2.2.2 y (hAC y hy)]; omega
        have hmemA := (hVC.2.2.2 (unitMono x) hmC A hAC hZA.2.1 hACeq hfireA).2
        have hsub_eq : subMono (restrictMono A (addMono (baseline M B C) (unitMono x))) (baseline M B A) = unitMono x := by
          funext y; unfold subMono restrictMono addMono unitMono
          cases hAy : A y
          · have hyx : y ≠ x := fun h => by rw [h, hAx] at hAy; exact Bool.noConfusion hAy
            simp [hyx]
          · rw [hZA.2.2.2 y hAy, hZC.2.2.2 y (hAC y hAy)]; by_cases hyx : y = x <;> simp [hyx]
        rw [hsub_eq] at hmemA; exact hnmA hmemA
    have h1 := card_mono (inter_sub_left (loopSetS M B A) (loopSetS M B C))
    have h2 := card_forbBSet_eq_card_loopSetS M hB (sub_trans hZA.1 hSB) hAd F hVA
    have h3 := card_mono hfb_sub; omega
  by_cases h12 : sub T1 T2
  · exact hsub_case T1 T2 hZ1 hZ2 h12
  by_cases h21 : sub T2 T1
  · have hswap1 : inter (loopSetS M B T1) (loopSetS M B T2) = inter (loopSetS M B T2) (loopSetS M B T1) := by
      apply subset_ext; intro z; unfold inter; exact Bool.and_comm _ _
    have hswap2 : inter (forbBSet F T1) (forbBSet F T2) = inter (forbBSet F T2) (forbBSet F T1) := by
      apply subset_ext; intro z; unfold inter; exact Bool.and_comm _ _
    rw [hswap1, hswap2]; exact hsub_case T2 T1 hZ2 hZ1 h21
  -- Neither T1 ⊆ T2 nor T2 ⊆ T1! Let R = T1 ∩ T2.
  let R := inter T1 T2
  have hR_lt1 : card R < card T1 := card_lt_of_sub_ne (inter_sub_left T1 T2) fun h => h12 (by rw [← h]; exact inter_sub_right T1 T2)
  have hT1_lt : card T1 < card S := card_lt_of_sub_ne hZ1.1 hZ1.2.2.1
  -- For any b ∈ L_{T1} ∩ L_{T2}: b ∈ L_S and D_b ⊆ U_{T1} ∩ U_{T2} ⊆ ⋃_{x ∈ R} W_x(S)!
  have hb_common : ∀ b : Fin n, inter (loopSetS M B T1) (loopSetS M B T2) b = true →
      loopSetS M B S b = true ∧ B b = true ∧ privUnion M B S b = false ∧
      cl M (privUnion M B S) b = true ∧
      (∀ z : Fin n, minSpanU M (privUnion M B S) b z = true →
        ∃ x : Fin n, R x = true ∧ privBlock M B S x z = true) := by
    intro b hb
    have ⟨hb1, hb2⟩ := (Bool.and_eq_true _ _).mp hb
    have hbLS := zeroGap_loopSet_sub M hdeadS hZ1 b hb1
    have hbclS : cl M (privUnion M B S) b = true := ((Bool.and_eq_true _ _).mp hbLS).2
    have hbPS := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hbLS).1).1
    have hbB := stratumP_sub_B M B S b hbPS
    have hb_notUS : privUnion M B S b = false := by
      have h1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hbLS).1).2
      cases h : privUnion M B S b; rfl; simp [h] at h1
    have hDb1 := (cl_iff_minSpanU_sub M hdeadS hbclS hU1_sub).mp ((Bool.and_eq_true _ _).mp hb1).2
    have hDb2 := (cl_iff_minSpanU_sub M hdeadS hbclS hU2_sub).mp ((Bool.and_eq_true _ _).mp hb2).2
    refine ⟨hbLS, hbB, hb_notUS, hbclS, fun z hz => ?_⟩
    have hz1 := hDb1 z hz; have hz2 := hDb2 z hz
    unfold privUnion at hz1 hz2; rw [List.any_eq_true] at hz1 hz2
    obtain ⟨x, _, hx1⟩ := hz1; have ⟨hT1x, hWx⟩ := (Bool.and_eq_true _ _).mp hx1; rw [hW1 x hT1x] at hWx
    obtain ⟨y, _, hy2⟩ := hz2; have ⟨hT2y, hWy⟩ := (Bool.and_eq_true _ _).mp hy2; rw [hW2 y hT2y] at hWy
    have hxy : x = y := Classical.byContradiction fun hne => privBlock_disj M hSB (hZ1.1 x hT1x) (hZ2.1 y hT2y) hne z hWx hWy
    subst hxy; exact ⟨x, by unfold R inter; simp [hT1x, hT2y], hWx⟩
  have hsing_forb : ∀ (u b : Fin n), R u = true → B b = true → privUnion M B S b = false →
      cl M (privBlock M B S u) b = true →
      ins b (privBlock M B S u) = fundCirc M B u ∧ inter (forbBSet F T1) (forbBSet F T2) u = true := by
    intro u b hRu hbB hb_notUS hcl
    have ⟨hT1u, hT2u⟩ := (Bool.and_eq_true _ _).mp hRu
    have ⟨heqC, hfire1⟩ := sing_fires_of_cl_privBlock M hB hSB hdeadS hZ1 hT1u hbB hb_notUS hcl
    have ⟨_, hfire2⟩ := sing_fires_of_cl_privBlock M hB hSB hdeadS hZ2 hT2u hbB hb_notUS hcl
    have hlive_s := singleton_live M hB (compl_to_false (hSB u (hZ1.1 u hT1u)))
    have hne_s : sing u ≠ emptySet := fun h => by have := congrFun h u; unfold sing emptySet at this; simp at this
    have hfb1 : forbBSet F T1 u = true := (mem_forbBSet_iff F T1 u).mpr ⟨hT1u, fun hm => by
      have hsub1 : sub (sing u) T1 := fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hT1u
      have hne1 : sing u ≠ T1 := fun h => by rw [h, hT1dead] at hlive_s; exact Bool.noConfusion hlive_s
      have hd := (hV1.2.2.2 (unitMono u) hm (sing u) hsub1 hne_s hne1 hfire1).1
      rw [hlive_s] at hd; exact Bool.noConfusion hd⟩
    have hfb2 : forbBSet F T2 u = true := (mem_forbBSet_iff F T2 u).mpr ⟨hT2u, fun hm => by
      have hsub2 : sub (sing u) T2 := fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hT2u
      have hne2 : sing u ≠ T2 := fun h => by rw [h, hT2dead] at hlive_s; exact Bool.noConfusion hlive_s
      have hd := (hV2.2.2.2 (unitMono u) hm (sing u) hsub2 hne_s hne2 hfire2).1
      rw [hlive_s] at hd; exact Bool.noConfusion hd⟩
    exact ⟨heqC, by unfold inter; simp [hfb1, hfb2]⟩
  have hR012 : card R = 0 ∨ card R = 1 ∨ (card S = 4 ∧ card R = 2) := by
    rcases hS34 with hS3 | hS4 <;> omega
  rcases hR012 with hR0 | hR1 | ⟨hS4, hR2⟩
  · -- card R = 0: L_{T1} ∩ L_{T2} = ∅!
    have hRemp : R = emptySet := card_eq_zero_iff.mp hR0
    have hLemp : inter (loopSetS M B T1) (loopSetS M B T2) = emptySet := by
      apply subset_ext; intro b; unfold emptySet
      cases hb : inter (loopSetS M B T1) (loopSetS M B T2) b; rfl; exfalso
      have ⟨_, hbB, _, hbclS, hDb⟩ := hb_common b hb
      have hDb_emp : minSpanU M (privUnion M B S) b = emptySet := by
        apply subset_ext; intro z; unfold emptySet
        cases hz : minSpanU M (privUnion M B S) b z; rfl; exfalso
        obtain ⟨x, hxR, _⟩ := hDb z hz; rw [hRemp] at hxR; exact Bool.noConfusion hxR
      have hcl_e : cl M emptySet b = true := by
        rw [← hDb_emp]
        exact (cl_iff_minSpanU_sub M hdeadS hbclS (fun z hz => ((Bool.and_eq_true _ _).mp hz).1)).mpr (sub_refl _)
      have hr1 := of_decide_eq_true hcl_e; rw [rk_empty] at hr1
      have hbind : M.isIndep (sing b) = true := indep_subset M hB.1 (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hbB)
      have hr2 := (isIndep_iff M _).mp hbind; rw [card_sing] at hr2
      have hseq : ins b emptySet = sing b := by apply subset_ext; intro z; unfold ins emptySet sing; simp
      rw [hseq, hr2] at hr1; omega
    rw [hLemp, card_empty]; omega
  · -- card R = 1: R = {u}, at most ONE b ∈ L_{T1} ∩ L_{T2}, and if any exists then u ∈ forbB1 ∩ forbB2!
    obtain ⟨u, hRu, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := R) (by rw [card_empty, hR1]; omega)
    have hReq : R = sing u := (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hRu) (by rw [card_sing, hR1])).symm
    cases hL0 : decide (card (inter (loopSetS M B T1) (loopSetS M B T2)) = 0)
    · have hLpos : 1 ≤ card (inter (loopSetS M B T1) (loopSetS M B T2)) := by have := of_decide_eq_false hL0; omega
      obtain ⟨b0, hb0, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := inter (loopSetS M B T1) (loopSetS M B T2)) (by rw [card_empty]; omega)
      have hcl_of : ∀ b : Fin n, inter (loopSetS M B T1) (loopSetS M B T2) b = true →
          ins b (privBlock M B S u) = fundCirc M B u ∧ privBlock M B S u b = false ∧
          inter (forbBSet F T1) (forbBSet F T2) u = true := by
        intro b hb
        have ⟨_, hbB, hb_notUS, hbclS, hDb⟩ := hb_common b hb
        have hDb_sub : sub (minSpanU M (privUnion M B S) b) (privBlock M B S u) := fun z hz => by
          obtain ⟨x, hxR, hWx⟩ := hDb z hz; rw [hReq] at hxR; unfold sing at hxR; rw [of_decide_eq_true hxR] at hWx; exact hWx
        have hcl_u : cl M (privBlock M B S u) b = true :=
          cl_mono M hDb_sub b ((cl_iff_minSpanU_sub M hdeadS hbclS (fun z hz => ((Bool.and_eq_true _ _).mp hz).1)).mpr (sub_refl _))
        have ⟨heqC, hfu⟩ := hsing_forb u b hRu hbB hb_notUS hcl_u
        have hnbW : privBlock M B S u b = false := by
          cases h : privBlock M B S u b; rfl; exfalso
          have : privUnion M B S b = true := by unfold privUnion; rw [List.any_eq_true]; exact ⟨u, List.mem_finRange u, by simp [hZ1.1 u ((Bool.and_eq_true _ _).mp hRu).1, h]⟩
          rw [hb_notUS] at this; exact Bool.noConfusion this
        exact ⟨heqC, hnbW, hfu⟩
      have ⟨heq0, hnb0, hfu⟩ := hcl_of b0 hb0
      have hL_sub : sub (inter (loopSetS M B T1) (loopSetS M B T2)) (sing b0) := fun b hb => by
        have ⟨heqb, hnbb, _⟩ := hcl_of b hb
        unfold sing; apply decide_eq_true
        have hmem := congrFun (heqb.trans heq0.symm) b
        unfold ins at hmem; simp only [decide_true, Bool.true_or] at hmem
        rcases (Bool.or_eq_true _ _).mp hmem.symm with h1 | h2
        · exact of_decide_eq_true h1
        · rw [hnbb] at h2; exact Bool.noConfusion h2
      have h1 := card_mono hL_sub; rw [card_sing] at h1
      have h2 := card_mono (A := sing u) (B := inter (forbBSet F T1) (forbBSet F T2)) (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hfu)
      rw [card_sing] at h2; omega
    · have := of_decide_eq_true hL0; omega
  · -- |S| = 4, |R| = 2, U_S = S! R = {x, y}!
    have hUS_eq : privUnion M B S = S := privUnion_eq_self_of_card4_d1 M hr hB hSB hdeadS hS4 hd1
    have hRS : sub R S := fun z hz => hZ1.1 z ((Bool.and_eq_true _ _).mp hz).1
    have hRne : R ≠ emptySet := fun h => by rw [h, card_empty] at hR2; omega
    have hRneS : R ≠ S := fun h => by rw [h, hS4] at hR2; omega
    have hWx_eq : ∀ w : Fin n, S w = true → privBlock M B S w = sing w := by
      intro w hSw; apply subset_ext; intro z; unfold sing
      by_cases hzw : z = w; subst hzw; unfold privBlock; simp
      simp only [decide_eq_false hzw]; cases hW : privBlock M B S w z; rfl; exfalso
      have hzUS : privUnion M B S z = true := by unfold privUnion; rw [List.any_eq_true]; exact ⟨w, List.mem_finRange w, by simp [hSw, hW]⟩
      rw [hUS_eq] at hzUS; unfold privBlock at hW; simp only [decide_eq_false hzw, Bool.false_or] at hW
      have hzB := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hW).1).1
      have := hSB z hzUS; unfold compl at this; rw [hzB] at this; exact Bool.noConfusion this
    have hbaseS1 : ∀ w : Fin n, S w = true → baseline M B S w = 1 := fun w hSw => by
      unfold baseline; simp [hSw, hWx_eq w hSw, card_sing]
    -- Case 3a: R is a zero-gap face of S!
    by_cases hRZ : IsZeroGapFace M B S R
    · have ⟨hWR, hUR_sub, hRdead⟩ := zeroGap_privUnion_sub_and_dead M hdeadS hRZ
      have hUR_eq : privUnion M B R = R := by
        apply subset_ext; intro z
        cases hRz : R z
        · cases hUz : privUnion M B R z; rfl; exfalso
          have hzS := hUR_sub z hUz; rw [hUS_eq] at hzS
          have hzA := privUnion_sub_stratumA M B R z hUz; unfold stratumA union at hzA
          rcases (Bool.or_eq_true _ _).mp hzA with h1 | h2
          · rw [hRz] at h1; exact Bool.noConfusion h1
          · have := hSB z hzS; unfold compl at this; rw [stratumP_sub_B M B R z h2] at this; exact Bool.noConfusion this
        · unfold privUnion; rw [List.any_eq_true]; exact ⟨z, List.mem_finRange z, by unfold privBlock; simp [hRz]⟩
      have hL_sub_R : sub (inter (loopSetS M B T1) (loopSetS M B T2)) (loopSetS M B R) := by
        intro b hb
        have ⟨_, hbB, hb_notUS, hbclS, hDb⟩ := hb_common b hb
        have hDb_R : sub (minSpanU M (privUnion M B S) b) R := fun z hz => by
          obtain ⟨x, hxR, hWx⟩ := hDb z hz; rw [hWx_eq x (hRS x hxR)] at hWx; unfold sing at hWx; rw [of_decide_eq_true hWx]; exact hxR
        have hclR : cl M R b = true :=
          cl_mono M hDb_R b ((cl_iff_minSpanU_sub M hdeadS hbclS (fun z hz => ((Bool.and_eq_true _ _).mp hz).1)).mpr (sub_refl _))
        have hbPR : stratumP M B R b = true := by
          cases h : stratumP M B R b; exfalso
          have hsub_er : sub R (cl M (erase B b)) := fun w hRw => by
            have hnb : fundSupp M B w b = false := by
              cases hp : fundSupp M B w b; rfl; exfalso
              have : stratumP M B R b = true := by unfold stratumP; rw [List.any_eq_true]; exact ⟨w, List.mem_finRange w, by simp [hRw, hp]⟩
              rw [h] at this; exact Bool.noConfusion this
            cases hc : cl M (erase B b) w; exfalso
            have := (fundSupp_iff_in_cl_erase M hB hbB).mpr hc; rw [hnb] at this; exact Bool.noConfusion this; rfl
          have hcl_b := cl_mono M hsub_er b hclR; rw [cl_idem] at hcl_b
          have hr1 := of_decide_eq_true hcl_b; rw [ins_erase_eq hbB] at hr1
          have hr2 := (isIndep_iff M B).mp hB.1
          have hr3 := (isIndep_iff M _).mp (indep_subset M hB.1 (erase_sub B b))
          have hc := card_erase_of_true hbB; omega
          rfl
        have hb_notR : R b = false := by
          cases h : R b; rfl; exfalso; have := hSB b (hRS b h); unfold compl at this; rw [hbB] at this; exact Bool.noConfusion this
        unfold loopSetS sdiff; rw [hUR_eq]; simp [hbPR, hb_notR, hclR]
      have hVR := hFvalid R hRS hRne hRneS hRdead
      have hfb_sub : sub (forbBSet F R) (inter (forbBSet F T1) (forbBSet F T2)) := by
        intro w hw
        have ⟨hRw, hnmR⟩ := (mem_forbBSet_iff F R w).mp hw
        have ⟨hT1w, hT2w⟩ := (Bool.and_eq_true _ _).mp hRw
        have hnot_in : ∀ (Ti : Subset n), IsZeroGapFace M B S Ti → sub R Ti → Ti ≠ R → IsValidFibre M B F Ti → unitMono w ∉ F Ti := by
          intro Ti hZi hRTi hneTi hVi hmTi
          have hfireR : firesB M B R (addMono (baseline M B Ti) (unitMono w)) = true := by
            apply (firesB_iff M B R _).mpr; intro u hu; unfold addMono; rw [hRZ.2.2.2 u hu, hZi.2.2.2 u (hRTi u hu)]; omega
          have hmemR := (hVi.2.2.2 (unitMono w) hmTi R hRTi hRne hneTi.symm hfireR).2
          have hsub_eq : subMono (restrictMono R (addMono (baseline M B Ti) (unitMono w))) (baseline M B R) = unitMono w := by
            funext u; unfold subMono restrictMono addMono unitMono
            cases hRu : R u
            · have huw : u ≠ w := fun h => by rw [h, hRw] at hRu; exact Bool.noConfusion hRu
              simp [huw]
            · rw [hRZ.2.2.2 u hRu, hZi.2.2.2 u (hRTi u hRu)]; by_cases huw : u = w <;> simp [huw]
          rw [hsub_eq] at hmemR; exact hnmR hmemR
        have hne1 : T1 ≠ R := fun h => by rw [← h] at hR_lt1; omega
        have hne2 : T2 ≠ R := fun h => by have := h21; rw [h] at this; exact this (inter_sub_left T1 T2)
        unfold inter; simp [(mem_forbBSet_iff F T1 w).mpr ⟨hT1w, hnot_in T1 hZ1 (inter_sub_left T1 T2) hne1 hV1⟩,
                            (mem_forbBSet_iff F T2 w).mpr ⟨hT2w, hnot_in T2 hZ2 (inter_sub_right T1 T2) hne2 hV2⟩]
      have h1 := card_mono hL_sub_R
      have h2 := card_forbBSet_eq_card_loopSetS M hB (sub_trans hRS hSB) hRdead F hVR
      have h3 := card_mono hfb_sub; omega
    · -- Case 3b: R = {x, y} is NOT a zero-gap face of S ⇒ P_x ≠ P_y!
      obtain ⟨x, hxR, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := R) (by rw [card_empty, hR2]; omega)
      obtain ⟨y, hyR, hyx_f⟩ := exists_mem_sdiff_of_card_lt (A := sing x) (B := R) (by rw [card_sing, hR2]; omega)
      have hxy : x ≠ y := fun h => by subst h; unfold sing at hyx_f; simp at hyx_f
      have hReq : R = union (sing x) (sing y) := by
        have hsub2 : sub (union (sing x) (sing y)) R := fun z hz => by
          unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
          · rw [of_decide_eq_true h1]; exact hxR
          · rw [of_decide_eq_true h2]; exact hyR
        have hc2 : card (union (sing x) (sing y)) = 2 := by
          have hi : inter (sing x) (sing y) = emptySet := by
            apply subset_ext; intro z; unfold inter sing emptySet; by_cases h1 : z = x; subst h1; simp [hxy]; simp [h1]
          have := card_union_add_card_inter (sing x) (sing y); rw [hi, card_empty, card_sing, card_sing] at this; omega
        exact (eq_of_sub_of_card_eq hsub2 (by rw [hc2, hR2])).symm
      have hPx_ne_Py : fundSupp M B x ≠ fundSupp M B y := by
        intro hPeq; apply hRZ; refine ⟨hRS, hRne, hRneS, fun u hu => ?_⟩
        rw [hReq] at hu; unfold union sing at hu
        have hW_sing : ∀ w : Fin n, R w = true → privBlock M B R w = sing w := by
          intro w hRw; apply subset_ext; intro z; unfold privBlock sing
          by_cases hzw : z = w; subst hzw; simp
          simp only [decide_eq_false hzw, Bool.false_or]
          cases hPw : fundSupp M B w z; simp
          simp only [Bool.true_and]; rw [List.all_eq_false]
          rw [hReq] at hRw; unfold union sing at hRw
          rcases (Bool.or_eq_true _ _).mp hRw with hwx | hwy
          · rw [of_decide_eq_true hwx] at hPw ⊢; exact ⟨y, List.mem_finRange y, by simp [hyR, hxy.symm, ← hPeq, hPw]⟩
          · rw [of_decide_eq_true hwy] at hPw ⊢; exact ⟨x, List.mem_finRange x, by simp [hxR, hxy, hPeq, hPw]⟩
        rcases (Bool.or_eq_true _ _).mp hu with hux | huy
        · rw [of_decide_eq_true hux, hbaseS1 x (hRS x hxR)]; unfold baseline; simp [hxR, hW_sing x hxR, card_sing]
        · rw [of_decide_eq_true huy, hbaseS1 y (hRS y hyR)]; unfold baseline; simp [hyR, hW_sing y hyR, card_sing]
      -- Classify EVERY b ∈ L_{T1} ∩ L_{T2}: it injects into {x, y} ∩ forbB1 ∩ forbB2!
      have hpair_forb : ∀ (a c b : Fin n), R a = true → R c = true → a ≠ c →
          B b = true → cl M (union (sing a) (sing c)) b = true →
          fundSupp M B a = ins b (fundSupp M B c) → fundSupp M B c b = false →
          inter (forbBSet F T1) (forbBSet F T2) a = true := by
        intro a c b hRa hRc hac hbB hcl hPeq hbc
        have ⟨hT1a, hT2a⟩ := (Bool.and_eq_true _ _).mp hRa
        have ⟨hT1c, hT2c⟩ := (Bool.and_eq_true _ _).mp hRc
        have ⟨hR1, hRne1, hRneT1, hRlive1, hRfire1⟩ := pair_fires_of_fundSupp_ins M hSB hdeadS hUS_eq hZ1 hT1a hT1c hac hbB hcl hPeq hbc
        have ⟨hR2, hRne2, hRneT2, hRlive2, hRfire2⟩ := pair_fires_of_fundSupp_ins M hSB hdeadS hUS_eq hZ2 hT2a hT2c hac hbB hcl hPeq hbc
        have hfb1 : forbBSet F T1 a = true := (mem_forbBSet_iff F T1 a).mpr ⟨hT1a, fun hm => by
          have hd := (hV1.2.2.2 (unitMono a) hm _ hR1 hRne1 hRneT1 hRfire1).1; rw [hRlive1] at hd; exact Bool.noConfusion hd⟩
        have hfb2 : forbBSet F T2 a = true := (mem_forbBSet_iff F T2 a).mpr ⟨hT2a, fun hm => by
          have hd := (hV2.2.2.2 (unitMono a) hm _ hR2 hRne2 hRneT2 hRfire2).1; rw [hRlive2] at hd; exact Bool.noConfusion hd⟩
        unfold inter; simp [hfb1, hfb2]
      -- Define witness map φ : b ↦ x (if b ∈ cl{x} or b ∈ P_x \ P_y) else y!
      let L12 := inter (loopSetS M B T1) (loopSetS M B T2)
      let F12 := inter (forbBSet F T1) (forbBSet F T2)
      let phi : Fin n → Fin n := fun b =>
        if cl M (sing x) b || (fundSupp M B x b && !(fundSupp M B y b)) then x else y
      have hphi_spec : ∀ b : Fin n, L12 b = true →
          F12 (phi b) = true ∧
          (phi b = x → (fundSupp M B x = sing b ∨ (fundSupp M B x = ins b (fundSupp M B y) ∧ fundSupp M B y b = false))) ∧
          (phi b = y → (fundSupp M B y = sing b ∨ (fundSupp M B y = ins b (fundSupp M B x) ∧ fundSupp M B x b = false))) := by
        intro b hb
        have ⟨_, hbB, hb_notUS, hbclS, hDb⟩ := hb_common b hb
        have hDb_R : sub (minSpanU M (privUnion M B S) b) (union (sing x) (sing y)) := fun z hz => by
          obtain ⟨w, hwR, hWw⟩ := hDb z hz; rw [hWx_eq w (hRS w hwR)] at hWw; unfold sing at hWw
          rw [of_decide_eq_true hWw]; rw [← hReq]; exact hwR
        have hcl_xy : cl M (union (sing x) (sing y)) b = true :=
          cl_mono M hDb_R b ((cl_iff_minSpanU_sub M hdeadS hbclS (fun z hz => ((Bool.and_eq_true _ _).mp hz).1)).mpr (sub_refl _))
        have hcl_yx : cl M (union (sing y) (sing x)) b = true := by
          have heq : union (sing y) (sing x) = union (sing x) (sing y) := by apply subset_ext; intro z; unfold union; exact Bool.or_comm _ _
          rw [heq]; exact hcl_xy
        have hsing_P : ∀ w : Fin n, S w = true → cl M (sing w) b = true → fundSupp M B w = sing b := by
          intro w hSw hclw
          have hwW : privBlock M B S w = sing w := hWx_eq w hSw
          have hsubC : ins b (sing w) = fundCirc M B w := by
            have hb_nw : b ≠ w := fun h => by subst h; have := hSB b hSw; unfold compl at this; rw [hbB] at this; exact Bool.noConfusion this
            have hbPw : fundSupp M B w b = true := by
              cases hp : fundSupp M B w b
              · exfalso
                have hclw_er : cl M (erase B b) w = true := by
                  cases hc : cl M (erase B b) w
                  · exfalso; have := (fundSupp_iff_in_cl_erase M hB hbB).mpr hc; rw [hp] at this; exact Bool.noConfusion this
                  · rfl
                have hclb := cl_mono M (B := cl M (erase B b)) (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hclw_er) b hclw
                rw [cl_idem] at hclb; have hr1 := of_decide_eq_true hclb; rw [ins_erase_eq hbB] at hr1
                have hr2 := (isIndep_iff M B).mp hB.1; have hr3 := (isIndep_iff M _).mp (indep_subset M hB.1 (erase_sub B b))
                have hc := card_erase_of_true hbB; omega
              · rfl
            have hsub : sub (ins b (sing w)) (fundCirc M B w) := fun z hz => by
              unfold ins sing at hz; unfold fundCirc ins
              rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
              · rw [of_decide_eq_true h1]; simp [hbPw]
              · simp [h2]
            have hdep : M.isIndep (ins b (sing w)) = false := by
              have hcl' := of_decide_eq_true hclw
              have hle := M.rk_le_card (sing w); rw [card_sing] at hle
              have hc := card_ins_of_false (show sing w b = false by unfold sing; simp [hb_nw]); rw [card_sing] at hc
              cases hi : M.isIndep (ins b (sing w)); rfl; exfalso; have := (isIndep_iff M _).mp hi; omega
            have hcirc := fundCirc_isCircuit M hB (compl_to_false (hSB w hSw))
            exact Classical.byContradiction fun hne => by
              obtain ⟨q, hqC, hqA⟩ := exists_mem_sdiff_of_card_lt (card_lt_of_sub_ne hsub hne)
              have hsub_er : sub (ins b (sing w)) (erase (fundCirc M B w) q) := fun z hz => by
                unfold erase; have hzq : z ≠ q := fun h => by rw [h, hqA] at hz; exact Bool.noConfusion hz
                simp [hsub z hz, hzq]
              have := indep_subset M (hcirc.1.2 q hqC) hsub_er; rw [hdep] at this; exact Bool.noConfusion this
          apply subset_ext; intro z; unfold sing
          have hfz := congrFun hsubC z; unfold fundCirc ins sing at hfz
          by_cases hzb : z = b
          · subst hzb; simp only [decide_true] at hfz ⊢
            have hnw : z ≠ w := fun h => by subst h; have := hSB z hSw; unfold compl at this; rw [hbB] at this; exact Bool.noConfusion this
            simp [hnw] at hfz; exact hfz
          · simp only [decide_eq_false hzb] at hfz ⊢
            by_cases hzw : z = w
            · subst hzw; have hB_f : B z = false := compl_to_false (hSB z hSw)
              unfold fundSupp; simp [hB_f]
            · simp [hzw] at hfz; exact hfz
        cases hcx : cl M (sing x) b
        · cases hcy : cl M (sing y) b
          · -- Neither cl{x} nor cl{y} contains b!
            cases hPx : fundSupp M B x b
            · cases hPy : fundSupp M B y b
              · -- Both false ⇒ x, y ∈ cl(B \ b) ⇒ b ∈ cl(B \ b), contradiction!
                exfalso
                have hclx : cl M (erase B b) x = true := by
                  cases hc : cl M (erase B b) x
                  · exfalso; have := (fundSupp_iff_in_cl_erase M hB hbB).mpr hc; rw [hPx] at this; exact Bool.noConfusion this
                  · rfl
                have hcly : cl M (erase B b) y = true := by
                  cases hc : cl M (erase B b) y
                  · exfalso; have := (fundSupp_iff_in_cl_erase M hB hbB).mpr hc; rw [hPy] at this; exact Bool.noConfusion this
                  · rfl
                have hsub : sub (union (sing x) (sing y)) (cl M (erase B b)) := fun z hz => by
                  unfold union sing at hz; rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
                  · rw [of_decide_eq_true h1]; exact hclx
                  · rw [of_decide_eq_true h2]; exact hcly
                have hclb := cl_mono M hsub b hcl_xy; rw [cl_idem] at hclb
                have hr1 := of_decide_eq_true hclb; rw [ins_erase_eq hbB] at hr1
                have hr2 := (isIndep_iff M B).mp hB.1; have hr3 := (isIndep_iff M _).mp (indep_subset M hB.1 (erase_sub B b))
                have hc := card_erase_of_true hbB; omega
              · -- b ∈ P_y \ P_x ⇒ P_y = ins b P_x, phi b = y, y ∈ F12!
                have hPeq := fundSupp_eq_ins_of_cl_pair M hB hbB hcl_yx hcy hPy hPx
                have hphi : phi b = y := by unfold phi; simp [hcx, hPx]
                rw [hphi]
                refine ⟨hpair_forb y x b hyR hxR hxy.symm hbB hcl_yx hPeq hPx,
                  fun h => absurd h hxy.symm, fun _ => Or.inr ⟨hPeq, rfl⟩⟩
            · cases hPy : fundSupp M B y b
              · -- b ∈ P_x \ P_y ⇒ P_x = ins b P_y, phi b = x, x ∈ F12!
                have hPeq := fundSupp_eq_ins_of_cl_pair M hB hbB hcl_xy hcx hPx hPy
                have hphi : phi b = x := by unfold phi; simp [hcx, hPx, hPy]
                rw [hphi]
                refine ⟨hpair_forb x y b hxR hyR hxy hbB hcl_xy hPeq hPy,
                  fun _ => Or.inr ⟨hPeq, rfl⟩, fun h => absurd h hxy⟩
              · -- b ∈ P_x ∩ P_y ⇒ P_x = P_y, contradiction!
                exfalso; exact hPx_ne_Py (fundSupp_eq_of_cl_pair_both M hB hbB hcl_xy hcx hcy hPx hPy)
          · -- cl M (sing y) b = true ⇒ P_y = sing b! Can phi b = x?
            have hPy_eq := hsing_P y (hRS y hyR) hcy
            have hPy_b : fundSupp M B y b = true := by rw [hPy_eq]; unfold sing; simp
            have hphi : phi b = y := by unfold phi; simp [hcx, hPy_b]
            rw [hphi]
            have hfy := (hsing_forb y b hyR hbB hb_notUS (by rw [hWx_eq y (hRS y hyR)]; exact hcy)).2
            exact ⟨hfy, fun h => absurd h hxy.symm, fun _ => Or.inl hPy_eq⟩
        · -- cl M (sing x) b = true ⇒ P_x = sing b, phi b = x, x ∈ F12!
          have hPx_eq := hsing_P x (hRS x hxR) hcx
          have hphi : phi b = x := by unfold phi; simp [hcx]
          rw [hphi]
          have hfx := (hsing_forb x b hxR hbB hb_notUS (by rw [hWx_eq x (hRS x hxR)]; exact hcx)).2
          exact ⟨hfx, fun _ => Or.inl hPx_eq, fun h => absurd h hxy⟩
      -- Show phi is INJECTIVE on L12!
      have hphi_inj : ∀ b1 b2 : Fin n, L12 b1 = true → L12 b2 = true → phi b1 = phi b2 → b1 = b2 := by
        intro b1 b2 hb1 hb2 heq
        have huniq : ∀ (a c : Fin n),
            (fundSupp M B a = sing b1 ∨ (fundSupp M B a = ins b1 (fundSupp M B c) ∧ fundSupp M B c b1 = false)) →
            (fundSupp M B a = sing b2 ∨ (fundSupp M B a = ins b2 (fundSupp M B c) ∧ fundSupp M B c b2 = false)) →
            S c = true → b1 = b2 := by
          intro a c h1 h2 hSc
          have hPc_ne : fundSupp M B c ≠ emptySet := by
            intro hemp
            have hind_c : M.isIndep (sing c) = true := indep_subset M hdeadS (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; rw [hUS_eq]; exact hSc)
            have hcirc := fundCirc_isCircuit M hB (compl_to_false (hSB c hSc))
            have hcf : fundCirc M B c = sing c := by
              apply subset_ext; intro z; unfold fundCirc ins sing; rw [hemp]; unfold emptySet; simp
            have hdep := hcirc.1.1; rw [hcf, hind_c] at hdep; exact Bool.noConfusion hdep
          rcases h1 with h1s | ⟨h1i, h1f⟩ <;> rcases h2 with h2s | ⟨h2i, h2f⟩
          · have := congrFun (h1s.symm.trans h2s) b1; unfold sing at this; simp at this; exact this
          · exfalso
            obtain ⟨q, hq, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := fundSupp M B c) (by
              rw [card_empty]; exact Classical.byContradiction fun h => hPc_ne (card_eq_zero_iff.mp (by omega)))
            have hqb2 : q ≠ b2 := fun h => by rw [h, h2f] at hq; exact Bool.noConfusion hq
            have hc1 : card (fundSupp M B a) = 1 := by rw [h1s, card_sing]
            have hc2 : card (fundSupp M B a) ≥ 2 := by
              rw [h2i, card_ins_of_false h2f]
              have := card_mono (A := sing q) (B := fundSupp M B c) (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hq)
              rw [card_sing] at this; omega
            omega
          · exfalso
            obtain ⟨q, hq, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := fundSupp M B c) (by
              rw [card_empty]; exact Classical.byContradiction fun h => hPc_ne (card_eq_zero_iff.mp (by omega)))
            have hc1 : card (fundSupp M B a) = 1 := by rw [h2s, card_sing]
            have hc2 : card (fundSupp M B a) ≥ 2 := by
              rw [h1i, card_ins_of_false h1f]
              have := card_mono (A := sing q) (B := fundSupp M B c) (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hq)
              rw [card_sing] at this; omega
            omega
          · have hmem := congrFun (h1i.symm.trans h2i) b1; unfold ins at hmem; simp only [decide_true, Bool.true_or] at hmem
            rcases (Bool.or_eq_true _ _).mp hmem.symm with h1' | h2'
            · exact of_decide_eq_true h1'
            · rw [h1f] at h2'; exact Bool.noConfusion h2'
        have h1 := hphi_spec b1 hb1; have h2 := hphi_spec b2 hb2
        by_cases hx1 : phi b1 = x
        · exact huniq x y (h1.2.1 hx1) (h2.2.1 (heq.symm.trans hx1)) (hRS y hyR)
        · have hy1 : phi b1 = y := by
            unfold phi at hx1 ⊢
            cases hc : (cl M (sing x) b1 || (fundSupp M B x b1 && !(fundSupp M B y b1))) <;> simp [hc] at hx1 ⊢
          exact huniq y x (h1.2.2 hy1) (h2.2.2 (heq.symm.trans hy1)) (hRS x hxR)
      -- Deduce card L12 ≤ card F12 via list injection!
      unfold card; rw [countP_eq_length_filter, countP_eq_length_filter]
      have hnd_map : (((List.finRange n).filter L12).map phi).Nodup :=
        nodup_map_of_inj_on (nodup_filter (List.nodup_finRange n) L12) fun b1 hb1 b2 hb2 heq =>
          hphi_inj b1 b2 (List.mem_filter.mp hb1).2 (List.mem_filter.mp hb2).2 heq
      have hsub_list : ∀ w ∈ ((List.finRange n).filter L12).map phi, w ∈ (List.finRange n).filter F12 := by
        intro w hw; rw [List.mem_map] at hw; obtain ⟨b, hb, rfl⟩ := hw
        exact List.mem_filter.mpr ⟨List.mem_finRange _, (hphi_spec b (List.mem_filter.mp hb).2).1⟩
      have hlen_le := nodup_length_le_of_subset hnd_map hsub_list
      rw [List.length_map] at hlen_le; exact hlen_le

/-- Computable degree-1 forbidden test on a dead stratum `S` relative to `F`. -/
def isForb1Bool {n : Nat} (M : FinMatroid n) (B : Subset n) (F : Subset n → List (Monomial n))
    (S : Subset n) (i : Fin n) : Bool :=
  (allSubsets n).any (fun T =>
    subLeB T S && !(subEqB T emptySet) && !(subEqB T S) &&
    firesB M B T (addMono (baseline M B S) (unitMono i)) &&
    (!isDeadB M B T || !(memMonoB (subMono (restrictMono T (addMono (baseline M B S) (unitMono i))) (baseline M B T)) (F T))))

theorem isForb1Bool_iff {n : Nat} (M : FinMatroid n) (B : Subset n) (F : Subset n → List (Monomial n))
    (S : Subset n) (i : Fin n) :
    isForb1Bool M B F S i = true ↔ isForb1 M B F S i := by
  unfold isForb1Bool isForb1; rw [List.any_eq_true]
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
    have hbad_b : (!isDeadB M B T || !(memMonoB (subMono (restrictMono T (addMono (baseline M B S) (unitMono i))) (baseline M B T)) (F T))) = true := by
      rcases hbad with hlive | hnm
      · rw [hlive]; rfl
      · rw [Bool.or_eq_true]; right
        cases h : memMonoB _ (F T); rfl; exact absurd ((memMonoB_iff _ _).mp h) hnm
    simp [hsub, hne0, hneS, hfire, hbad_b]

/-- Set of degree-1 forbidden elements of `S` relative to `F`. -/
def forb1Set {n : Nat} (M : FinMatroid n) (B : Subset n) (F : Subset n → List (Monomial n))
    (S : Subset n) : Subset n :=
  fun i => S i && isForb1Bool M B F S i

/-- Sorted list of allowed (non-forbidden) elements of `S` in increasing `ltE M B` order. -/
def d1Allowed {n : Nat} (M : FinMatroid n) (B : Subset n) (F : Subset n → List (Monomial n))
    (S : Subset n) : List (Fin n) :=
  (sortedElems M B S).filter (fun i => !(isForb1Bool M B F S i))

/-- Universal degree-1 fibre for ANY `d_S = 1` stratum `S`: `zeroMono` plus the first
    `card S - card (loopSetS M B S)` allowed unit monomials in increasing `ltE M B` order! -/
def d1Fibre {n : Nat} (M : FinMatroid n) (B : Subset n) (F : Subset n → List (Monomial n))
    (S : Subset n) : List (Monomial n) :=
  zeroMono :: ((d1Allowed M B F S).take (card S - card (loopSetS M B S))).map unitMono

/-- **Universal `d_S = 1` Validity & Lex-Survival Theorem**:
    For ANY dead stratum `S` with `stratumDeg M B S = 1`, if `F` contains `zeroMono` on all
    proper dead faces of `S` and `card (forb1Set M B F S) ≤ card (loopSetS M B S)`, then:
    1. `d1Fibre M B F S` is a valid compatible fibre for `S` (relative to any `G` agreeing with `F` on proper faces and giving `d1Fibre M B F S` on `S`), AND
    2. For the first element `i0` of `sortedElems M B S`, if `¬ isForb1 M B F S i0`, then `unitMono i0 ∈ d1Fibre M B F S`! -/
theorem d1Fibre_valid {n : Nat} (M : FinMatroid n) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hdeadS : isDeadB M B S = true)
    (hd1 : stratumDeg M B S = 1)
    (F G : Subset n → List (Monomial n))
    (hGS : G S = d1Fibre M B F S)
    (hGF : ∀ T : Subset n, sub T S → T ≠ emptySet → T ≠ S → G T = F T)
    (hF0 : ∀ T : Subset n, sub T S → T ≠ emptySet → T ≠ S → isDeadB M B T = true → zeroMono ∈ F T)
    (hbound : card (forb1Set M B F S) ≤ card (loopSetS M B S)) :
    IsValidFibre M B G S ∧
    (∀ i0 r, sortedElems M B S = i0 :: r → ¬ isForb1 M B F S i0 → unitMono i0 ∈ d1Fibre M B F S) := by
  have ⟨hKrk, _, hKcol⟩ := stratumK_rank_and_coloopless M hB hSB hdeadS
  have hKrk1 : (stratumK M B S).rank = 1 := hd1
  have hnl_ge2 := coloopless_rank1_card_nonloops_ge2 (stratumK M B S) hKrk1 hKcol
  have hh1 := stratumK_hCoeff_one_eq M hB hSB hdeadS (by omega)
  have hh1_alt := hCoeff_one_eq (stratumK M B S) (by omega)
  have hk_pos : 1 ≤ card S - card (loopSetS M B S) := by rw [hKrk1] at hh1_alt; omega
  have hL_lt : card (loopSetS M B S) < card S := by rw [hKrk1] at hh1_alt; omega
  let k := card S - card (loopSetS M B S)
  let allowed := d1Allowed M B F S
  let picked := allowed.take k
  have hall_len : allowed.length = card S - card (forb1Set M B F S) := by
    have hsplit : (sortedElems M B S).length =
        ((sortedElems M B S).filter (fun i => isForb1Bool M B F S i)).length +
        ((sortedElems M B S).filter (fun i => !(isForb1Bool M B F S i))).length := by
      have aux : ∀ (l : List (Fin n)) (p : Fin n → Bool),
          l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
        intro l p; induction l with
        | nil => rfl
        | cons a r ih => cases ha : p a <;> simp [ha] <;> omega
      exact aux _ _
    have hforb_len : ((sortedElems M B S).filter (fun i => isForb1Bool M B F S i)).length = card (forb1Set M B F S) := by
      unfold card; rw [countP_eq_length_filter]
      apply length_eq_of_nodup_bij (nodup_filter (nodup_sortedElems M B S) _) (nodup_filter (List.nodup_finRange n) _) id id
      · intro x hx; have ⟨hxs, hxf⟩ := List.mem_filter.mp hx
        exact List.mem_filter.mpr ⟨List.mem_finRange x, by unfold forb1Set; simp [(mem_sortedElems_iff M B S x).mp hxs, hxf]⟩
      · intro x hx; have hxf := (List.mem_filter.mp hx).2; unfold forb1Set at hxf
        have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hxf
        exact List.mem_filter.mpr ⟨(mem_sortedElems_iff M B S x).mpr h1, h2⟩
      · intro _ _; rfl
      · intro _ _; rfl
    rw [length_sortedElems, hforb_len] at hsplit; unfold allowed d1Allowed; omega
  have hk_le_all : k ≤ allowed.length := by omega
  have hpick_len : picked.length = k := List.length_take_of_le hk_le_all
  have hpick_nd : picked.Nodup :=
    List.Nodup.sublist (List.take_sublist k allowed) (nodup_filter (nodup_sortedElems M B S) _)
  have hpick_mem : ∀ x ∈ picked, S x = true ∧ ¬ isForb1 M B F S x := by
    intro x hx
    have hxa : x ∈ allowed := List.mem_of_mem_take hx
    have ⟨hxs, hxf⟩ := List.mem_filter.mp hxa
    refine ⟨(mem_sortedElems_iff M B S x).mp hxs, fun h => ?_⟩
    have := (isForb1Bool_iff M B F S x).mpr h; rw [this] at hxf; exact Bool.noConfusion hxf
  have hGS_eq : G S = zeroMono :: picked.map unitMono := hGS
  refine ⟨?_, ?_⟩
  · unfold IsValidFibre; rw [hGS_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- IsPureOrderIdeal 1 (zeroMono :: picked.map unitMono)
      rw [hd1]
      have hnd_map : (picked.map unitMono).Nodup := nodup_map_of_inj_on hpick_nd (fun _ _ _ _ h => unitMono_inj h)
      have h0_nm : zeroMono ∉ picked.map unitMono := by
        intro hm; rw [List.mem_map] at hm; obtain ⟨x, _, hx⟩ := hm; exact unitMono_ne_zero x hx
      refine ⟨⟨List.nodup_cons.mpr ⟨h0_nm, hnd_map⟩, ?_⟩, List.cons_ne_nil _ _, ?_, ?_⟩
      · intro u hu v hdiv
        rw [List.mem_cons] at hu ⊢
        rcases hu with rfl | hu'
        · left; funext x; have := hdiv x; unfold zeroMono at this ⊢; omega
        · rw [List.mem_map] at hu'; obtain ⟨i, hi, rfl⟩ := hu'
          by_cases hvi : v i = 0
          · left; funext x; have := hdiv x; unfold unitMono at this; unfold zeroMono
            by_cases hxi : x = i; subst hxi; exact hvi; simp [hxi] at this; omega
          · right; rw [List.mem_map]; refine ⟨i, hi, ?_⟩
            funext x; have := hdiv x; unfold unitMono at this ⊢
            by_cases hxi : x = i; subst hxi; simp at this ⊢; omega; simp [hxi] at this ⊢; omega
      · intro u hu; rw [List.mem_cons] at hu
        rcases hu with rfl | hu'
        · rw [monoDeg_zero]; omega
        · rw [List.mem_map] at hu'; obtain ⟨i, _, rfl⟩ := hu'; rw [monoDeg_unitMono]; exact Nat.le_refl 1
      · intro u hu; rw [List.mem_cons] at hu
        rcases hu with rfl | hu'
        · cases hp : picked with
          | nil => rw [hp] at hpick_len; simp at hpick_len; omega
          | cons i0 _ =>
            exact ⟨unitMono i0, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i0, List.mem_cons_self, rfl⟩),
              monoDeg_unitMono i0, fun x => by unfold zeroMono; omega⟩
        · rw [List.mem_map] at hu'; obtain ⟨i, hi, rfl⟩ := hu'
          exact ⟨unitMono i, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩), monoDeg_unitMono i, fun _ => Nat.le_refl _⟩
    · -- SupportedOn S
      intro u hu; rw [List.mem_cons] at hu
      rcases hu with rfl | hu'
      · intro _ _; rfl
      · rw [List.mem_map] at hu'; obtain ⟨i, hi, rfl⟩ := hu'
        intro x hSx; unfold unitMono; have hxi : x ≠ i := fun h => by rw [h, (hpick_mem i hi).1] at hSx; exact Bool.noConfusion hSx
        simp [hxi]
    · -- Layer counts = K_S.hCoeff j
      intro j
      have hlay0 : layerCount (zeroMono :: picked.map unitMono) 0 = 1 := by
        unfold layerCount; rw [List.countP_cons, monoDeg_zero]; simp only [decide_true, ↓reduceIte]
        have h0 : (picked.map unitMono).countP (fun u => decide (monoDeg u = 0)) = 0 := by
          rw [List.countP_eq_zero]; intro u hu; rw [List.mem_map] at hu; obtain ⟨i, _, rfl⟩ := hu
          rw [monoDeg_unitMono]; decide
        rw [h0]
      have hlay1 : layerCount (zeroMono :: picked.map unitMono) 1 = k := by
        unfold layerCount; rw [List.countP_cons, monoDeg_zero]
        have h1 : (picked.map unitMono).countP (fun u => decide (monoDeg u = 1)) = picked.length := by
          rw [List.countP_map]
          have aux : ∀ ls : List (Fin n), ls.countP ((fun u => decide (monoDeg u = 1)) ∘ unitMono) = ls.length := by
            intro ls; induction ls with
            | nil => rfl
            | cons a r ih => rw [List.countP_cons, ih]; simp only [Function.comp, monoDeg_unitMono, decide_true, ↓reduceIte, List.length_cons]
          exact aux picked
        rw [h1, hpick_len]; rfl
      have hlay2 : ∀ m, 2 ≤ m → layerCount (zeroMono :: picked.map unitMono) m = 0 := by
        intro m hm; unfold layerCount; rw [List.countP_eq_zero]; intro u hu
        rw [List.mem_cons] at hu
        rcases hu with rfl | hu'
        · rw [monoDeg_zero]; simp; omega
        · rw [List.mem_map] at hu'; obtain ⟨i, _, rfl⟩ := hu'; rw [monoDeg_unitMono]; simp; omega
      cases j with
      | zero => rw [hlay0, hCoeff_zero_eq_one]; rfl
      | succ j' =>
        cases j' with
        | zero =>
          rw [hlay1, hh1]
          have hk_eq : k = card S - card (loopSetS M B S) := rfl
          rw [hk_eq]; omega
        | succ j'' =>
          have hgt : (stratumK M B S).rank < j'' + 2 := by rw [hKrk1]; omega
          rw [hlay2 (j'' + 2) (by omega), hCoeff_eq_zero_of_rank_lt (stratumK M B S) hgt]; rfl
    · -- Compatibility with all proper nonempty faces T ⊂ S!
      intro u hu T hTS hTne hTneS hfire
      rw [hGF T hTS hTne hTneS]
      rw [List.mem_cons] at hu
      rcases hu with rfl | hu'
      · -- u = zeroMono ⇒ T is zero-gap ⇒ T is dead & subMono = zeroMono ∈ F T!
        have hfire' := (firesB_iff M B T _).mp hfire
        have hZ : IsZeroGapFace M B S T := ⟨hTS, hTne, hTneS, fun x hx => by
          have h1 := hfire' x hx; unfold addMono zeroMono at h1
          have h2 := baseline_antitone M B hTS hx; omega⟩
        have hTdead := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
        have hsub0 : subMono (restrictMono T (addMono (baseline M B S) zeroMono)) (baseline M B T) = zeroMono := by
          funext x; unfold subMono restrictMono addMono zeroMono
          cases hTx : T x; simp; rw [hZ.2.2.2 x hTx]; simp
        rw [hsub0]; exact ⟨hTdead, hF0 T hTS hTne hTneS hTdead⟩
      · -- u = unitMono i with i ∈ picked ⇒ ¬ isForb1 M B F S i!
        rw [List.mem_map] at hu'; obtain ⟨i, hi, rfl⟩ := hu'
        have hnotf := (hpick_mem i hi).2
        have hTdead : isDeadB M B T = true := by
          cases hTd : isDeadB M B T; exfalso; exact hnotf ⟨T, hTS, hTne, hTneS, hfire, Or.inl hTd⟩; rfl
        refine ⟨hTdead, Classical.byContradiction fun hnm => hnotf ⟨T, hTS, hTne, hTneS, hfire, Or.inr hnm⟩⟩
  · -- Lex-survival of first element i0 of sortedElems M B S when ¬ isForb1 M B F S i0!
    intro i0 r hs hnotf
    have hnf_b : isForb1Bool M B F S i0 = false := by
      cases h : isForb1Bool M B F S i0; rfl; exact absurd ((isForb1Bool_iff M B F S i0).mp h) hnotf
    have hall_cons : ∃ r', allowed = i0 :: r' := by
      unfold allowed d1Allowed; rw [hs, List.filter_cons, hnf_b]; exact ⟨_, rfl⟩
    obtain ⟨r', hr'⟩ := hall_cons
    have hi0_pick : i0 ∈ picked := by
      unfold picked; rw [hr']
      cases hk' : k with
      | zero => omega
      | succ k' => simp [List.take_succ_cons]
    exact List.mem_cons_of_mem zeroMono (List.mem_map.mpr ⟨i0, hi0_pick, rfl⟩)

/-- **Universal `λ ≤ 2` Forbidden-Count Bound (`card S = 3` or `card S = 4`, `d_S = 1`)**:
    Whenever `card (loopSetS M B S) ≤ 2` and `F` is valid on all proper dead faces of `S`,
    `card (forb1Set M B F S) ≤ card (loopSetS M B S)`! -/
theorem card_forb1Set_le_of_lambda_le_two {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hdeadS : isDeadB M B S = true)
    (hS34 : card S = 3 ∨ card S = 4) (hd1 : stratumDeg M B S = 1)
    (hL2 : card (loopSetS M B S) ≤ 2)
    (F : Subset n → List (Monomial n))
    (hFvalid : ∀ T : Subset n, sub T S → T ≠ emptySet → T ≠ S → isDeadB M B T = true → IsValidFibre M B F T) :
    card (forb1Set M B F S) ≤ card (loopSetS M B S) := by
  have hF0 : ∀ T : Subset n, sub T S → T ≠ emptySet → T ≠ S → isDeadB M B T = true → zeroMono ∈ F T := by
    intro T hTS hTne hTneS hTd
    have hV := hFvalid T hTS hTne hTneS hTd
    cases hFT : F T with
    | nil => exact absurd hFT hV.1.2.1
    | cons u _ =>
      rw [← hFT]
      exact hV.1.1.2 u (by rw [hFT]; exact List.mem_cons_self) zeroMono (fun _ => Nat.zero_le _)
  -- For each x ∈ forb1Set M B F S, pick EITHER Type-A witness (sing x, sing b) OR Type-B witness (forbBSet F T, loopSetS T)!
  have hex_pair : ∀ x : Fin n, forb1Set M B F S x = true →
      ∃ (covX loopX : Subset n),
        covX x = true ∧ sub loopX (loopSetS M B S) ∧ card covX = card loopX ∧
        ((∃ (b : Fin n) (T_A : Subset n), covX = sing x ∧ loopX = sing b ∧
            loopSetS M B S b = true ∧ minSpanU M (privUnion M B S) b x = true ∧ fundSupp M B x b = true ∧
            (∀ j : Fin n, S j = true → minSpanU M (privUnion M B S) b j = true → fundSupp M B j b = true → j = x) ∧
            sub T_A S ∧ T_A ≠ emptySet ∧ T_A ≠ S ∧ isDeadB M B T_A = false ∧
            firesB M B T_A (addMono (baseline M B S) (unitMono x)) = true ∧ T_A x = true ∧
            sub (minSpanU M (privUnion M B S) b) (inter (privUnion M B T_A) (privUnion M B S)) ∧
            (∀ j : Fin n, T_A j = true → j ≠ x → fundSupp M B j b = false) ∧
            (∀ z : Fin n, inter (privUnion M B T_A) (privUnion M B S) z = true → ∃ j : Fin n, T_A j = true ∧ privBlock M B S j z = true)) ∨
         (∃ T : Subset n, IsZeroGapFace M B S T ∧ covX = forbBSet F T ∧ loopX = loopSetS M B T)) := by
    intro x hx
    have ⟨_, hfb⟩ := (Bool.and_eq_true _ _).mp hx
    have ⟨_, hdich⟩ := forb1_dichotomy M hdeadS F hF0 ((isForb1Bool_iff M B F S x).mp hfb)
    rcases hdich with hA | ⟨T, hZ, hTx, hnm⟩
    · obtain ⟨b, T_A, hbLS, hDbi, hbPi, huniq, hTAs, hTAne, hTAneS, hTAl, hTAf, hTAi, hDbTA, hball, hblks⟩ :=
        typeA_witness_unique M hB hSB hdeadS hA
      exact ⟨sing x, sing b, by unfold sing; simp, fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hbLS,
        by rw [card_sing, card_sing], Or.inl ⟨b, T_A, rfl, rfl, hbLS, hDbi, hbPi, huniq, hTAs, hTAne, hTAneS, hTAl, hTAf, hTAi, hDbTA, hball, hblks⟩⟩
    · have hTd := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
      have hVT := hFvalid T hZ.1 hZ.2.1 hZ.2.2.1 hTd
      exact ⟨forbBSet F T, loopSetS M B T, (mem_forbBSet_iff F T x).mpr ⟨hTx, hnm⟩,
        zeroGap_loopSet_sub M hdeadS hZ, card_forbBSet_eq_card_loopSetS M hB (sub_trans hZ.1 hSB) hTd F hVT,
        Or.inr ⟨T, hZ, rfl, rfl⟩⟩
  let cov : Fin n → Subset n := fun x =>
    if h : forb1Set M B F S x = true then Classical.choose (hex_pair x h) else emptySet
  let loopOf : Fin n → Subset n := fun x =>
    if h : forb1Set M B F S x = true then Classical.choose (Classical.choose_spec (hex_pair x h)) else emptySet
  have hspec : ∀ x (h : forb1Set M B F S x = true),
      cov x x = true ∧ sub (loopOf x) (loopSetS M B S) ∧ card (cov x) = card (loopOf x) ∧
      ((∃ (b : Fin n) (T_A : Subset n), cov x = sing x ∧ loopOf x = sing b ∧
          loopSetS M B S b = true ∧ minSpanU M (privUnion M B S) b x = true ∧ fundSupp M B x b = true ∧
          (∀ j : Fin n, S j = true → minSpanU M (privUnion M B S) b j = true → fundSupp M B j b = true → j = x) ∧
          sub T_A S ∧ T_A ≠ emptySet ∧ T_A ≠ S ∧ isDeadB M B T_A = false ∧
          firesB M B T_A (addMono (baseline M B S) (unitMono x)) = true ∧ T_A x = true ∧
          sub (minSpanU M (privUnion M B S) b) (inter (privUnion M B T_A) (privUnion M B S)) ∧
          (∀ j : Fin n, T_A j = true → j ≠ x → fundSupp M B j b = false) ∧
          (∀ z : Fin n, inter (privUnion M B T_A) (privUnion M B S) z = true → ∃ j : Fin n, T_A j = true ∧ privBlock M B S j z = true)) ∨
       (∃ T : Subset n, IsZeroGapFace M B S T ∧ cov x = forbBSet F T ∧ loopOf x = loopSetS M B T)) := fun x h => by
    have h1 := Classical.choose_spec (Classical.choose_spec (hex_pair x h))
    have hc : cov x = Classical.choose (hex_pair x h) := by simp only [cov, h, ↓reduceDIte]
    have hl : loopOf x = Classical.choose (Classical.choose_spec (hex_pair x h)) := by simp only [loopOf, h, ↓reduceDIte]
    rw [hc, hl]; exact h1
  apply card_union_le_of_lambda_le_two hL2 cov loopOf
  · intro x hx; exact (hspec x hx).1
  · intro x hx; exact (hspec x hx).2.1
  · intro x hx; exact (hspec x hx).2.2.1
  · intro x y hx hy
    have hSx : S x = true := ((Bool.and_eq_true _ _).mp hx).1
    have hSy : S y = true := ((Bool.and_eq_true _ _).mp hy).1
    rcases (hspec x hx).2.2.2 with ⟨bx, TAx, hcx, hlx, hbxLS, hDbx, hbxPx, huniqX, hTAxs, hTAxne, hTAxneS, hTAxl, hTAxf, hTAxi, hDbTAx, hballx, hblksx⟩ | ⟨Tx, hZx, hcx, hlx⟩ <;>
    rcases (hspec y hy).2.2.2 with ⟨by_, TAy, hcy, hly, hbyLS, hDby, hbyPy, huniqY, hTAys, hTAyne, hTAyneS, hTAyl, hTAyf, hTAyi, hDbTAy, hbally, hblksy⟩ | ⟨Ty, hZy, hcy, hly⟩
    · -- (Type A, Type A)
      rw [hcx, hcy, hlx, hly]
      by_cases hb : bx = by_
      · subst hb
        have hxy : x = y := (huniqX y hSy hDby hbyPy).symm
        subst hxy
        have hself : ∀ u : Fin n, inter (sing u) (sing u) = sing u := fun u => by
          apply subset_ext; intro z; unfold inter sing; cases decide (z = u) <;> rfl
        rw [hself bx, hself x, card_sing, card_sing]; omega
      · have hi : inter (sing bx) (sing by_) = emptySet := by
          apply subset_ext; intro z; unfold inter sing emptySet; by_cases h1 : z = bx; subst h1; simp [hb]; simp [h1]
        rw [hi, card_empty]; omega
    · -- (Type A, Type B)
      rw [hcx, hcy, hlx, hly]
      cases hLT : loopSetS M B Ty bx
      · have hi : inter (sing bx) (loopSetS M B Ty) = emptySet := by
          apply subset_ext; intro z; unfold inter sing emptySet; by_cases h1 : z = bx; subst h1; simp [hLT]; simp [h1]
        rw [hi, card_empty]; omega
      · have hTyd := (zeroGap_privUnion_sub_and_dead M hdeadS hZy).2.2
        have hVTy := hFvalid Ty hZy.1 hZy.2.1 hZy.2.2.1 hTyd
        have ⟨hTyx, hnm⟩ := no_collision_typeA_zeroGap M hr hB hSB hdeadS hS34 hd1 F hZy hVTy
          hbxLS hDbx hbxPx hTAxs hTAxne hTAxneS hTAxl hTAxf hTAxi hDbTAx hballx hblksx hLT
        have h1 := card_mono (inter_sub_left (sing bx) (loopSetS M B Ty)); rw [card_sing] at h1
        have h2 := card_mono (A := sing x) (B := inter (sing x) (forbBSet F Ty)) (fun z hz => by
          unfold sing at hz; rw [of_decide_eq_true hz]; unfold inter sing; simp [(mem_forbBSet_iff F Ty x).mpr ⟨hTyx, hnm⟩])
        rw [card_sing] at h2; omega
    · -- (Type B, Type A)
      rw [hcx, hcy, hlx, hly]
      cases hLT : loopSetS M B Tx by_
      · have hi : inter (loopSetS M B Tx) (sing by_) = emptySet := by
          apply subset_ext; intro z; unfold inter sing emptySet; by_cases h1 : z = by_; subst h1; simp [hLT]; simp [h1]
        rw [hi, card_empty]; omega
      · have hTxd := (zeroGap_privUnion_sub_and_dead M hdeadS hZx).2.2
        have hVTx := hFvalid Tx hZx.1 hZx.2.1 hZx.2.2.1 hTxd
        have ⟨hTxy, hnm⟩ := no_collision_typeA_zeroGap M hr hB hSB hdeadS hS34 hd1 F hZx hVTx
          hbyLS hDby hbyPy hTAys hTAyne hTAyneS hTAyl hTAyf hTAyi hDbTAy hbally hblksy hLT
        have h1 := card_mono (inter_sub_right (loopSetS M B Tx) (sing by_)); rw [card_sing] at h1
        have h2 := card_mono (A := sing y) (B := inter (forbBSet F Tx) (sing y)) (fun z hz => by
          unfold sing at hz; rw [of_decide_eq_true hz]; unfold inter sing; simp [(mem_forbBSet_iff F Tx y).mpr ⟨hTxy, hnm⟩])
        rw [card_sing] at h2; omega
    · -- (Type B, Type B)
      rw [hcx, hcy, hlx, hly]
      exact intersection_bound_zeroGap M hr hB hSB hdeadS hS34 hd1 F hFvalid hZx hZy

/-- Validity of `pairFibre` on ANY dead pair `T` (covering BOTH `d_T = 0` and `d_T ≥ 1`)! -/
theorem pairFibre_valid_all {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B T : Subset n}
    (hB : IsBasis M B) (hTB : sub T (compl B)) (hT2 : card T = 2) (hdead : isDeadB M B T = true)
    (G : Subset n → List (Monomial n)) (hGT : G T = pairFibre M B T) :
    IsValidFibre M B G T := by
  by_cases hd0 : stratumDeg M B T = 0
  · obtain ⟨i0, i1, hsort, _, _, _⟩ := sortedElems_pair M B T hT2
    have hp0 : pairFibre M B T = [zeroMono] := by
      unfold pairFibre; rw [hsort, hd0]; unfold pairIdeal2D
      simp only [List.map_cons, List.map_nil]
      congr 1; funext x; unfold embed2 m2 zeroMono; split <;> simp
    apply rankZero_fibre_valid M hB hTB hdead hd0 G
    · intro R hRT hRne hRneT hRd
      exfalso
      have hRlt := card_lt_of_sub_ne hRT hRneT
      have hRpos : 1 ≤ card R := Classical.byContradiction fun h => hRne (card_eq_zero_iff.mp (by omega))
      obtain ⟨u, hu, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := R) (by rw [card_empty]; omega)
      have hReq : R = sing u := (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hu) (by rw [card_sing]; omega)).symm
      rw [hReq] at hRd; rw [singleton_live M hB (compl_to_false (hTB u (hRT u hu)))] at hRd; exact Bool.noConfusion hRd
    · rw [hGT, hp0]
  · exact (pairFibre_valid_and_mem M hr hB hTB hT2 hdead (by omega) G hGT).1

/-- Explicit `d_S = 1` triple fibre (uses `pairFibre` on proper faces, handles BOTH `|U_S| = 3` and `|U_S| = 4`!). -/
def tripleD1Fibre {n : Nat} (M : FinMatroid n) (B S : Subset n) : List (Monomial n) :=
  d1Fibre M B (pairFibre M B) S

/-- **Complete `d_S = 1` Triple Validity Theorem (BOTH `|U_S| = 3` AND `|U_S| = 4`)**:
    For EVERY dead triple `S ⊆ compl B` with `stratumDeg M B S = 1`, `tripleD1Fibre M B S` is valid,
    compatible with `pairFibre` on all proper faces, and preserves `unitMono i0` whenever `i0` is not forbidden! -/
theorem tripleD1Fibre_valid {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hS3 : card S = 3)
    (hdeadS : isDeadB M B S = true) (hd1 : stratumDeg M B S = 1)
    (G : Subset n → List (Monomial n))
    (hGS : G S = tripleD1Fibre M B S)
    (hGpairs : ∀ T : Subset n, sub T S → card T = 2 → G T = pairFibre M B T) :
    IsValidFibre M B G S ∧
    (∀ i0 r, sortedElems M B S = i0 :: r → ¬ isForb1 M B (pairFibre M B) S i0 →
      unitMono i0 ∈ tripleD1Fibre M B S) := by
  have hKrk1 : (stratumK M B S).rank = 1 := hd1
  have hKcol := (stratumK_rank_and_coloopless M hB hSB hdeadS).2.2
  have hnl_ge2 := coloopless_rank1_card_nonloops_ge2 (stratumK M B S) hKrk1 hKcol
  have hh1 := stratumK_hCoeff_one_eq M hB hSB hdeadS (by omega)
  have hh1_alt := hCoeff_one_eq (stratumK M B S) (by omega)
  have hL2 : card (loopSetS M B S) ≤ 2 := by rw [hKrk1] at hh1_alt; rw [hS3] at hh1; omega
  have hprop_card2 : ∀ T : Subset n, sub T S → T ≠ emptySet → T ≠ S → isDeadB M B T = true → card T = 2 := by
    intro T hTS hTne hTneS hTd
    have hTlt := card_lt_of_sub_ne hTS hTneS
    have hTpos : 1 ≤ card T := Classical.byContradiction fun h => hTne (card_eq_zero_iff.mp (by omega))
    by_cases h1 : card T = 1
    · exfalso
      obtain ⟨u, hu, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := T) (by rw [card_empty, h1]; omega)
      have hTeq : T = sing u := (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hu) (by rw [card_sing, h1])).symm
      rw [hTeq, singleton_live M hB (compl_to_false (hSB u (hTS u hu)))] at hTd; exact Bool.noConfusion hTd
    · omega
  have hFvalid : ∀ T : Subset n, sub T S → T ≠ emptySet → T ≠ S → isDeadB M B T = true → IsValidFibre M B (pairFibre M B) T := by
    intro T hTS hTne hTneS hTd
    exact pairFibre_valid_all M hr hB (sub_trans hTS hSB) (hprop_card2 T hTS hTne hTneS hTd) hTd (pairFibre M B) rfl
  have hF0 : ∀ T : Subset n, sub T S → T ≠ emptySet → T ≠ S → isDeadB M B T = true → zeroMono ∈ pairFibre M B T := by
    intro T hTS hTne hTneS hTd
    have hV := hFvalid T hTS hTne hTneS hTd
    cases hFT : pairFibre M B T with
    | nil => exact absurd hFT hV.1.2.1
    | cons u _ =>
      rw [← hFT]
      exact hV.1.1.2 u (by rw [hFT]; exact List.mem_cons_self) zeroMono (fun _ => Nat.zero_le _)
  have hbound := card_forb1Set_le_of_lambda_le_two M hr hB hSB hdeadS (Or.inl hS3) hd1 hL2 (pairFibre M B) hFvalid
  let G' : Subset n → List (Monomial n) := fun T => if T = S then tripleD1Fibre M B S else pairFibre M B T
  have hG'S : G' S = d1Fibre M B (pairFibre M B) S := by simp [G', tripleD1Fibre]
  have hV_p := d1Fibre_valid M hB hSB hdeadS hd1 (pairFibre M B) G' hG'S
    (fun T _ _ hTneS => by simp [G', hTneS]) hF0 hbound
  refine ⟨?_, hV_p.2⟩
  obtain ⟨hP, hSup, hLay, hComp⟩ := hV_p.1
  have hG'S2 : G' S = tripleD1Fibre M B S := by simp [G']
  rw [hG'S2] at hP hSup hLay hComp
  refine ⟨by rw [hGS]; exact hP, by rw [hGS]; exact hSup, by rw [hGS]; exact hLay, ?_⟩
  intro m hm T hTS hTne hTneS hfire
  rw [hGS] at hm
  have ⟨hTd, hmem⟩ := hComp m hm T hTS hTne hTneS hfire
  simp only [G', hTneS, ↓reduceIte] at hmem
  have hT2 := hprop_card2 T hTS hTne hTneS hTd
  rw [hGpairs T hTS hT2]; exact ⟨hTd, hmem⟩

end StanleyRank5.Case1Pairs
