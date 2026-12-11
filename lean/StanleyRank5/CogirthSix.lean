import StanleyRank5.SpecGate
import StanleyRank5.Macaulay
import StanleyRank5.Colex
import StanleyRank5.MatroidBasic
import StanleyRank5.NestedColex
import StanleyRank5.CircuitAndSign

namespace StanleyRank5.CogirthSix

open StanleyRank5.SpecGate
open StanleyRank5.Macaulay
open StanleyRank5.Colex
open StanleyRank5.MatroidBasic
open StanleyRank5.NestedColex
open StanleyRank5.CircuitAndSign

/-! ## Section 1: Binary matroids over `F_2^k` and `R8Matroid` -/

abbrev Vec (k : Nat) := Fin k → Bool

def vZero {k : Nat} : Vec k := fun _ => false

def vXor {k : Nat} (u v : Vec k) : Vec k := fun i => Bool.xor (u i) (v i)

theorem vXor_assoc {k : Nat} (u v w : Vec k) : vXor (vXor u v) w = vXor u (vXor v w) := by
  funext i; unfold vXor; cases u i <;> cases v i <;> cases w i <;> rfl

theorem vXor_comm {k : Nat} (u v : Vec k) : vXor u v = vXor v u := by
  funext i; unfold vXor; cases u i <;> cases v i <;> rfl

theorem vXor_self {k : Nat} (u : Vec k) : vXor u u = vZero := by
  funext i; unfold vXor vZero; cases u i <;> rfl

theorem vXor_zero_left {k : Nat} (u : Vec k) : vXor vZero u = u := by
  funext i; unfold vXor vZero; cases u i <;> rfl

theorem vXor_zero_right {k : Nat} (u : Vec k) : vXor u vZero = u := by
  funext i; unfold vXor vZero; cases u i <;> rfl

theorem vXor_cancel_right {k : Nat} {u v w : Vec k} (h : vXor u w = vXor v w) : u = v := by
  have := congrArg (fun x => vXor x w) h
  rw [vXor_assoc, vXor_assoc, vXor_self, vXor_zero_right, vXor_zero_right] at this
  exact this

/-- Subspace predicate on a `List (Vec k)`: duplicate-free, contains `0`, closed under `vXor`. -/
def IsSubspaceList {k : Nat} (U : List (Vec k)) : Prop :=
  U.Nodup ∧ vZero ∈ U ∧ ∀ u v, u ∈ U → v ∈ U → vXor u v ∈ U

/-- Adjoin a vector `c` to a subspace list `U` and track rank increment. -/
def spanStep {k : Nat} (st : List (Vec k) × Nat) (c : Vec k) : List (Vec k) × Nat :=
  if st.1.elem c then st
  else (st.1 ++ st.1.map (fun u => vXor u c), st.2 + 1)

theorem list_elem_iff_mem {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) :
    l.elem x = true ↔ x ∈ l := by
  induction l with
  | nil => simp
  | cons a r ih =>
    simp only [List.elem_cons, List.mem_cons]
    cases h : (x == a)
    · have hne : x ≠ a := fun heq => by subst heq; simp at h
      rw [ih]; simp [hne]
    · have heq : x = a := beq_iff_eq.mp h
      simp [heq]

theorem spanStep_inv {k : Nat} {U : List (Vec k)} {r : Nat} (c : Vec k)
    (hsub : IsSubspaceList U) (hlen : U.length = 2 ^ r) :
    let st' := spanStep (U, r) c
    IsSubspaceList st'.1 ∧
    st'.1.length = 2 ^ st'.2 ∧
    st'.2 ≤ r + 1 ∧
    (∀ v, v ∈ st'.1 ↔ v ∈ U ∨ vXor v c ∈ U) := by
  unfold spanStep
  cases he : U.elem c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hc_not : c ∉ U := fun hm => by
      have := (list_elem_iff_mem U c).mpr hm; rw [he] at this; exact Bool.noConfusion this
    have hmem_iff : ∀ v, v ∈ U ++ U.map (fun u => vXor u c) ↔ v ∈ U ∨ vXor v c ∈ U := by
      intro v; rw [List.mem_append, List.mem_map]
      constructor
      · rintro (h1 | ⟨u, hu, rfl⟩)
        · exact Or.inl h1
        · right; rw [vXor_assoc, vXor_self, vXor_zero_right]; exact hu
      · rintro (h1 | h2)
        · exact Or.inl h1
        · right; exact ⟨vXor v c, h2, by rw [vXor_assoc, vXor_self, vXor_zero_right]⟩
    have hnd_map : (U.map (fun u => vXor u c)).Nodup :=
      nodup_map_of_inj_on hsub.1 (fun _ _ _ _ h => vXor_cancel_right h)
    have hdisj : ∀ x, x ∈ U → x ∉ U.map (fun u => vXor u c) := by
      intro x hx hxm
      rw [List.mem_map] at hxm
      obtain ⟨u, hu, heq⟩ := hxm
      have hc_eq : c = vXor u x := by
        rw [← heq, ← vXor_assoc, vXor_self, vXor_zero_left]
      exact hc_not (hc_eq ▸ hsub.2.2 u x hu hx)
    have hnd_app : (U ++ U.map (fun u => vXor u c)).Nodup := by
      have aux : ∀ (l1 l2 : List (Vec k)), l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 → x ∉ l2) → (l1 ++ l2).Nodup := by
        intro l1 l2 h1 h2 hd
        induction l1 with
        | nil => exact h2
        | cons a rest ih =>
          rw [List.nodup_cons] at h1
          rw [List.cons_append, List.nodup_cons]
          refine ⟨?_, ih h1.2 (fun x hx => hd x (List.mem_cons_of_mem a hx))⟩
          intro hm
          rw [List.mem_append] at hm
          rcases hm with h1' | h2'
          · exact h1.1 h1'
          · exact hd a List.mem_cons_self h2'
      exact aux U _ hsub.1 hnd_map hdisj
    refine ⟨⟨hnd_app, List.mem_append_left _ hsub.2.1, ?_⟩, ?_, Nat.le_refl _, hmem_iff⟩
    · intro u v hu hv
      rw [hmem_iff] at hu hv ⊢
      rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
      · exact Or.inl (hsub.2.2 u v hu1 hv1)
      · right
        have heq : vXor (vXor u v) c = vXor u (vXor v c) := vXor_assoc u v c
        rw [heq]; exact hsub.2.2 u (vXor v c) hu1 hv2
      · right
        have heq : vXor (vXor u v) c = vXor (vXor u c) v := by
          rw [vXor_assoc, vXor_comm v c, ← vXor_assoc]
        rw [heq]; exact hsub.2.2 (vXor u c) v hu2 hv1
      · left
        have heq : vXor u v = vXor (vXor u c) (vXor v c) := by
          rw [vXor_assoc, vXor_comm c (vXor v c), vXor_assoc, vXor_self, vXor_zero_right]
        rw [heq]; exact hsub.2.2 (vXor u c) (vXor v c) hu2 hv2
    · rw [List.length_append, List.length_map, hlen, Nat.pow_succ]; omega
  · simp only [↓reduceIte]
    have hc_in : c ∈ U := (list_elem_iff_mem U c).mp he
    refine ⟨hsub, hlen, by omega, fun v => ⟨Or.inl, fun h => ?_⟩⟩
    rcases h with h1 | h2
    · exact h1
    · have heq : v = vXor (vXor v c) c := by rw [vXor_assoc, vXor_self, vXor_zero_right]
      rw [heq]; exact hsub.2.2 _ _ h2 hc_in

/-- Compute `(spanList, rank)` of `{cols x | x ∈ l ∧ A x = true}`. -/
def gf2SpanFold {k n : Nat} (cols : Fin n → Vec k) (A : Subset n) (l : List (Fin n)) :
    List (Vec k) × Nat :=
  l.foldl (fun st x => if A x then spanStep st (cols x) else st) ([vZero], 0)

def gf2Span {k n : Nat} (cols : Fin n → Vec k) (A : Subset n) : List (Vec k) :=
  (gf2SpanFold cols A (List.finRange n)).1

def gf2Rk {k n : Nat} (cols : Fin n → Vec k) (A : Subset n) : Nat :=
  (gf2SpanFold cols A (List.finRange n)).2

/-- Pure inductive span predicate: `InSpan cols A v` iff `v` is a finite XOR of `{cols x | A x}`. -/
inductive InSpan {k n : Nat} (cols : Fin n → Vec k) (A : Subset n) : Vec k → Prop
  | zero : InSpan cols A vZero
  | add {x : Fin n} {v : Vec k} : A x = true → InSpan cols A v → InSpan cols A (vXor v (cols x))

theorem inSpan_xor {k n : Nat} {cols : Fin n → Vec k} {A : Subset n}
    {u v : Vec k} (hu : InSpan cols A u) (hv : InSpan cols A v) :
    InSpan cols A (vXor u v) := by
  induction hv with
  | zero => rw [vXor_zero_right]; exact hu
  | add hx _ ih => rw [← vXor_assoc]; exact InSpan.add hx ih

theorem inSpan_mono {k n : Nat} {cols : Fin n → Vec k} {A B : Subset n}
    (hAB : sub A B) {v : Vec k} (hv : InSpan cols A v) : InSpan cols B v := by
  induction hv with
  | zero => exact InSpan.zero
  | add hx _ ih => exact InSpan.add (hAB _ hx) ih

theorem inSpan_union_iff {k n : Nat} {cols : Fin n → Vec k} (A B : Subset n) (w : Vec k) :
    InSpan cols (union A B) w ↔ ∃ u v, InSpan cols A u ∧ InSpan cols B v ∧ vXor u v = w := by
  constructor
  · intro hw
    induction hw with
    | zero => exact ⟨vZero, vZero, InSpan.zero, InSpan.zero, vXor_zero_left vZero⟩
    | @add x v hx _ ih =>
      obtain ⟨u1, v1, hu1, hv1, rfl⟩ := ih
      rcases (Bool.or_eq_true _ _).mp hx with hA | hB
      · refine ⟨vXor u1 (cols x), v1, InSpan.add hA hu1, hv1, ?_⟩
        rw [vXor_assoc, vXor_comm (cols x) v1, ← vXor_assoc]
      · refine ⟨u1, vXor v1 (cols x), hu1, InSpan.add hB hv1, ?_⟩
        rw [vXor_assoc]
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact inSpan_xor (inSpan_mono (sub_union_left A B) hu) (inSpan_mono (sub_union_right A B) hv)

theorem gf2SpanFold_spec {k n : Nat} (cols : Fin n → Vec k) (A : Subset n) (l : List (Fin n)) :
    let st := gf2SpanFold cols A l
    IsSubspaceList st.1 ∧
    st.1.length = 2 ^ st.2 ∧
    st.2 ≤ l.countP A ∧
    (∀ v, v ∈ st.1 ↔ ∃ (B : Subset n), (∀ x, B x = true → x ∈ l ∧ A x = true) ∧ InSpan cols B v) := by
  unfold gf2SpanFold
  have aux : ∀ (ls : List (Fin n)) (st0 : List (Vec k) × Nat),
      IsSubspaceList st0.1 → st0.1.length = 2 ^ st0.2 →
      let st := ls.foldl (fun st x => if A x then spanStep st (cols x) else st) st0
      IsSubspaceList st.1 ∧
      st.1.length = 2 ^ st.2 ∧
      st.2 ≤ st0.2 + ls.countP A ∧
      (∀ v, v ∈ st.1 ↔ ∃ u w, u ∈ st0.1 ∧
        (∃ B : Subset n, (∀ x, B x = true → x ∈ ls ∧ A x = true) ∧ InSpan cols B w) ∧
        vXor u w = v) := by
    intro ls
    induction ls with
    | nil =>
      intro st0 hsub hlen
      simp only [List.foldl_nil, List.countP_nil, Nat.add_zero]
      refine ⟨hsub, hlen, Nat.le_refl _, fun v => ⟨fun hv => ?_, ?_⟩⟩
      · exact ⟨v, vZero, hv, ⟨emptySet, fun _ hx => by simp [emptySet] at hx, InSpan.zero⟩, vXor_zero_right v⟩
      · rintro ⟨u, w, hu, ⟨B, hB, hw⟩, rfl⟩
        have hw0 : w = vZero := by
          induction hw with
          | zero => rfl
          | @add x _ hx _ _ => exfalso; exact List.not_mem_nil (hB x hx).1
        rw [hw0, vXor_zero_right]; exact hu
    | cons a r ih =>
      intro st0 hsub hlen
      simp only [List.foldl_cons, List.countP_cons]
      cases hAa : A a
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        obtain ⟨hs, hl, hle, hmem⟩ := ih st0 hsub hlen
        refine ⟨hs, hl, hle, fun v => ?_⟩
        rw [hmem]
        constructor
        · rintro ⟨u, w, hu, ⟨B, hB, hw⟩, rfl⟩
          exact ⟨u, w, hu, ⟨B, fun x hx => ⟨List.mem_cons_of_mem a (hB x hx).1, (hB x hx).2⟩, hw⟩, rfl⟩
        · rintro ⟨u, w, hu, ⟨B, hB, hw⟩, rfl⟩
          refine ⟨u, w, hu, ⟨B, fun x hx => ?_, hw⟩, rfl⟩
          have ⟨hxm, hAx⟩ := hB x hx
          rw [List.mem_cons] at hxm
          rcases hxm with rfl | hr
          · rw [hAa] at hAx; exact Bool.noConfusion hAx
          · exact ⟨hr, hAx⟩
      · simp only [↓reduceIte]
        rcases st0 with ⟨U0, r0⟩
        dsimp only at hsub hlen
        obtain ⟨hs1, hl1, hle1, hmem1⟩ := spanStep_inv (cols a) hsub hlen
        obtain ⟨hs, hl, hle, hmem⟩ := ih (spanStep (U0, r0) (cols a)) hs1 hl1
        refine ⟨hs, hl, by omega, fun v => ?_⟩
        rw [hmem]
        constructor
        · rintro ⟨u, w, hu, ⟨B, hB, hw⟩, rfl⟩
          rw [hmem1] at hu
          rcases hu with hu0 | huc
          · exact ⟨u, w, hu0, ⟨B, fun x hx => ⟨List.mem_cons_of_mem a (hB x hx).1, (hB x hx).2⟩, hw⟩, rfl⟩
          · refine ⟨vXor u (cols a), vXor w (cols a), huc, ?_, ?_⟩
            · refine ⟨ins a B, fun x hx => ?_, InSpan.add (by simp [ins]) (inSpan_mono (sub_ins a B) hw)⟩
              unfold ins at hx
              rcases (Bool.or_eq_true _ _).mp hx with hxa | hBx
              · have := of_decide_eq_true hxa; subst this; exact ⟨List.mem_cons_self, hAa⟩
              · exact ⟨List.mem_cons_of_mem a (hB x hBx).1, (hB x hBx).2⟩
            · rw [vXor_assoc, vXor_comm (cols a) (vXor w (cols a)), vXor_assoc, vXor_self, vXor_zero_right]
        · rintro ⟨u, w, hu, ⟨B, hB, hw⟩, rfl⟩
          have hsplit : ∃ w', InSpan cols (erase B a) w' ∧ (w = w' ∨ w = vXor w' (cols a)) := by
            induction hw with
            | zero => exact ⟨vZero, InSpan.zero, Or.inl rfl⟩
            | @add x v1 hx _ ihw =>
              obtain ⟨w', hw', hcase⟩ := ihw
              by_cases hxa : x = a
              · subst hxa
                rcases hcase with hweq | hweq
                · exact ⟨w', hw', Or.inr (by rw [hweq])⟩
                · exact ⟨w', hw', Or.inl (by rw [hweq, vXor_assoc, vXor_self, vXor_zero_right])⟩
              · have hxer : erase B a x = true := by unfold erase; simp [hx, hxa]
                rcases hcase with hweq | hweq
                · exact ⟨vXor w' (cols x), InSpan.add hxer hw', Or.inl (by rw [hweq])⟩
                · refine ⟨vXor w' (cols x), InSpan.add hxer hw', Or.inr ?_⟩
                  rw [hweq, vXor_assoc, vXor_comm (cols a) (cols x), ← vXor_assoc]
          obtain ⟨w', hw', hcase⟩ := hsplit
          have hBer : ∀ x, erase B a x = true → x ∈ r ∧ A x = true := by
            intro x hx
            have hne : x ≠ a := by unfold erase at hx; intro h; subst h; simp at hx
            have ⟨hxm, hAx⟩ := hB x (erase_sub B a x hx)
            rw [List.mem_cons] at hxm
            rcases hxm with rfl | hr
            · exact absurd rfl hne
            · exact ⟨hr, hAx⟩
          rcases hcase with hweq | hweq
          · exact ⟨u, w', (hmem1 u).mpr (Or.inl hu), ⟨erase B a, hBer, hw'⟩, by rw [hweq]⟩
          · refine ⟨vXor u (cols a), w', (hmem1 _).mpr (Or.inr (by rw [vXor_assoc, vXor_self, vXor_zero_right]; exact hu)),
              ⟨erase B a, hBer, hw'⟩, ?_⟩
            rw [hweq, vXor_assoc, vXor_comm (cols a) w', ← vXor_assoc]
  have hsub0 : IsSubspaceList ([vZero] : List (Vec k)) :=
    ⟨List.Pairwise.cons (by simp) List.Pairwise.nil, List.mem_cons_self, fun u v hu hv => by
      simp only [List.mem_singleton] at hu hv; subst hu; subst hv; rw [vXor_self]; exact List.mem_cons_self⟩
  obtain ⟨hs, hl, hle, hmem⟩ := aux l ([vZero], 0) hsub0 rfl
  refine ⟨hs, hl, by omega, fun v => ?_⟩
  rw [hmem]
  constructor
  · rintro ⟨u, w, hu, ⟨B, hB, hw⟩, rfl⟩
    simp only [List.mem_singleton] at hu; subst hu; rw [vXor_zero_left]
    exact ⟨B, hB, hw⟩
  · rintro ⟨B, hB, hw⟩
    exact ⟨vZero, v, List.mem_cons_self, ⟨B, hB, hw⟩, vXor_zero_left v⟩

theorem gf2Span_spec {k n : Nat} (cols : Fin n → Vec k) (A : Subset n) :
    IsSubspaceList (gf2Span cols A) ∧
    (gf2Span cols A).length = 2 ^ gf2Rk cols A ∧
    gf2Rk cols A ≤ card A ∧
    (∀ v, v ∈ gf2Span cols A ↔ InSpan cols A v) := by
  obtain ⟨hs, hl, hle, hmem⟩ := gf2SpanFold_spec cols A (List.finRange n)
  refine ⟨hs, hl, hle, fun v => ?_⟩
  unfold gf2Span
  rw [hmem]
  constructor
  · rintro ⟨B, hB, hv⟩
    exact inSpan_mono (fun x hx => (hB x hx).2) hv
  · intro hv
    exact ⟨A, fun x hx => ⟨List.mem_finRange x, hx⟩, hv⟩

theorem pow2_le_iff {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hpow : 2 ^ b < 2 ^ a := by
      have aux : ∀ d, 2 ^ b < 2 ^ (b + d + 1) := by
        intro d
        induction d with
        | zero => rw [Nat.add_zero, Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := b) (by omega); omega
        | succ d ih =>
          rw [show b + (d + 1) + 1 = (b + d + 1) + 1 by omega, Nat.pow_succ]
          omega
      have heq : a = b + (a - b - 1) + 1 := by omega
      rw [heq]; exact aux (a - b - 1)
    omega

/-- Any family of vectors `cols : Fin n → Vec k` defines a valid finite matroid over `F_2`. -/
def gf2Matroid {k n : Nat} (cols : Fin n → Vec k) : FinMatroid n where
  rk A := gf2Rk cols A
  rk_le_card A := (gf2Span_spec cols A).2.2.1
  rk_mono A B hAB := by
    obtain ⟨hAsub, hAlen, _, hAmem⟩ := gf2Span_spec cols A
    obtain ⟨_, hBlen, _, hBmem⟩ := gf2Span_spec cols B
    have hle := length_le_of_nodup_subset hAsub.1 (fun v hv => (hBmem v).mpr (inSpan_mono hAB ((hAmem v).mp hv)))
    rw [hAlen, hBlen] at hle
    exact pow2_le_iff hle
  rk_submod A B := by
    obtain ⟨hUsub, hUlen, _, hUmem⟩ := gf2Span_spec cols A
    obtain ⟨hVsub, hVlen, _, hVmem⟩ := gf2Span_spec cols B
    obtain ⟨hWsub, hWlen, _, hWmem⟩ := gf2Span_spec cols (union A B)
    obtain ⟨hIsub, hIlen, _, hImem⟩ := gf2Span_spec cols (inter A B)
    let U := gf2Span cols A
    let V := gf2Span cols B
    let W := gf2Span cols (union A B)
    let I := gf2Span cols (inter A B)
    have hI_in_U : ∀ z, z ∈ I → z ∈ U := fun z hz =>
      (hUmem z).mpr (inSpan_mono (inter_sub_left A B) ((hImem z).mp hz))
    have hI_in_V : ∀ z, z ∈ I → z ∈ V := fun z hz =>
      (hVmem z).mpr (inSpan_mono (inter_sub_right A B) ((hImem z).mp hz))
    have hfib_ge : ∀ w, w ∈ W →
        I.length ≤ sumNat (U.map (fun u => V.countP (fun v => decide (vXor u v = w)))) := by
      intro w hw
      obtain ⟨u0, v0, hu0, hv0, hxw⟩ := (inSpan_union_iff A B w).mp ((hWmem w).mp hw)
      have hu0U : u0 ∈ U := (hUmem u0).mpr hu0
      have hv0V : v0 ∈ V := (hVmem v0).mpr hv0
      have hge1 : ∀ u, u ∈ I.map (fun z => vXor u0 z) →
          1 ≤ V.countP (fun v => decide (vXor u v = w)) := by
        intro u hu
        rw [List.mem_map] at hu
        obtain ⟨z, hzI, rfl⟩ := hu
        have hv_in : vXor v0 z ∈ V := hVsub.2.2 v0 z hv0V (hI_in_V z hzI)
        have hok : vXor (vXor u0 z) (vXor v0 z) = w := by
          rw [vXor_assoc, vXor_comm z (vXor v0 z), vXor_assoc, vXor_self, vXor_zero_right, hxw]
        have hcp_pos : ∀ (l : List (Vec k)) (p : Vec k → Bool) (x : Vec k),
            x ∈ l → p x = true → 1 ≤ l.countP p := by
          intro l p x hx hpx
          induction l with
          | nil => simp at hx
          | cons a r ih =>
            simp only [List.countP_cons]
            rw [List.mem_cons] at hx
            rcases hx with rfl | hr
            · simp [hpx]
            · have := ih hr; cases p a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        exact hcp_pos V _ (vXor v0 z) hv_in (decide_eq_true hok)
      have hnd_img : (I.map (fun z => vXor u0 z)).Nodup :=
        nodup_map_of_inj_on hIsub.1 (fun z1 _ z2 _ heq => by
          have := congrArg (vXor u0) heq
          rw [← vXor_assoc, ← vXor_assoc, vXor_self, vXor_zero_left, vXor_zero_left] at this
          exact this)
      have hsub_img : ∀ u, u ∈ I.map (fun z => vXor u0 z) → u ∈ U := by
        intro u hu; rw [List.mem_map] at hu; obtain ⟨z, hz, rfl⟩ := hu
        exact hUsub.2.2 u0 z hu0U (hI_in_U z hz)
      have hsum_ge : ∀ (l1 l2 : List (Vec k)) (f : Vec k → Nat),
          l1.Nodup → (∀ x, x ∈ l1 → x ∈ l2) → (∀ x, x ∈ l1 → 1 ≤ f x) → l1.length ≤ sumNat (l2.map f) := by
        intro l1 l2 f hnd1 hsub1 h1
        have hle_cnt : l1.length ≤ l2.countP (fun x => decide (1 ≤ f x)) := by
          rw [countP_eq_length_filter]
          exact length_le_of_nodup_subset hnd1 (fun x hx => List.mem_filter.mpr ⟨hsub1 x hx, decide_eq_true (h1 x hx)⟩)
        have hcnt_le : l2.countP (fun x => decide (1 ≤ f x)) ≤ sumNat (l2.map f) := by
          rw [← sumNat_map_ite_eq_countP]
          apply sumNat_map_le; intro x _
          by_cases hf : 1 ≤ f x <;> simp [hf]
        exact Nat.le_trans hle_cnt hcnt_le
      have h := hsum_ge (I.map (fun z => vXor u0 z)) U (fun u => V.countP (fun v => decide (vXor u v = w)))
        hnd_img hsub_img hge1
      rw [List.length_map] at h
      exact h
    have hsum1 : W.length * I.length ≤
        sumNat (W.map (fun w => sumNat (U.map (fun u => V.countP (fun v => decide (vXor u v = w)))))) := by
      rw [← sumNat_map_const W I.length]
      exact sumNat_map_le (fun w hw => hfib_ge w hw)
    rw [sumNat_swap] at hsum1
    have hsum2 :
        sumNat (U.map (fun u => sumNat (W.map (fun w => V.countP (fun v => decide (vXor u v = w)))))) ≤
        U.length * V.length := by
      rw [← sumNat_map_const U V.length]
      apply sumNat_map_le
      intro u hu
      have hswap : sumNat (W.map (fun w => V.countP (fun v => decide (vXor u v = w)))) =
          sumNat (V.map (fun v => W.countP (fun w => decide (vXor u v = w)))) := by
        have h1 : ∀ w, V.countP (fun v => decide (vXor u v = w)) =
            sumNat (V.map (fun v => if vXor u v = w then 1 else 0)) := by
          intro w; rw [← sumNat_map_ite_eq_countP]
          apply sumNat_map_congr; intro v _; by_cases h : vXor u v = w <;> simp [h]
        have h2 : ∀ v, W.countP (fun w => decide (vXor u v = w)) =
            sumNat (W.map (fun w => if vXor u v = w then 1 else 0)) := by
          intro v; rw [← sumNat_map_ite_eq_countP]
          apply sumNat_map_congr; intro w _; by_cases h : vXor u v = w <;> simp [h]
        rw [sumNat_map_congr (fun w _ => h1 w), sumNat_swap, sumNat_map_congr (fun v _ => (h2 v).symm)]
      have hV1 : V.length = sumNat (V.map (fun _ => 1)) := by rw [sumNat_map_const, Nat.mul_one]
      rw [hswap, hV1]
      apply sumNat_map_le
      intro v _
      by_cases hm : vXor u v ∈ W
      · have hcnt := countP_eq_of_unique_witness hWsub.1 (fun w => decide (vXor u v = w)) (vXor u v) hm
          (by simp) (fun w _ hw => (of_decide_eq_true hw).symm)
        rw [hcnt]; exact Nat.le_refl 1
      · rw [countP_eq_length_filter]
        have hnil : W.filter (fun w => decide (vXor u v = w)) = [] := by
          cases hf : W.filter (fun w => decide (vXor u v = w)) with
          | nil => rfl
          | cons w _ =>
            exfalso
            have hmem : w ∈ W.filter (fun w => decide (vXor u v = w)) := by rw [hf]; exact List.mem_cons_self
            have h1 := List.mem_filter.mp hmem
            have heq := of_decide_eq_true h1.2
            exact hm (heq ▸ h1.1)
        rw [hnil]; simp
    have hprod := Nat.le_trans hsum1 hsum2
    change (gf2Span cols (union A B)).length * (gf2Span cols (inter A B)).length ≤
      (gf2Span cols A).length * (gf2Span cols B).length at hprod
    rw [hWlen, hIlen, hUlen, hVlen, ← Nat.pow_add, ← Nat.pow_add] at hprod
    exact pow2_le_iff hprod

/-- The 8 columns of `R_8` in `F_2^5`: unit basis `0..4` and `x=11110, y=11101, z=11011`. -/
def r8Cols : Fin 8 → Vec 5
  | ⟨0, _⟩ => fun i => decide (i.val = 0)
  | ⟨1, _⟩ => fun i => decide (i.val = 1)
  | ⟨2, _⟩ => fun i => decide (i.val = 2)
  | ⟨3, _⟩ => fun i => decide (i.val = 3)
  | ⟨4, _⟩ => fun i => decide (i.val = 4)
  | ⟨5, _⟩ => fun i => decide (i.val ≠ 4)
  | ⟨6, _⟩ => fun i => decide (i.val ≠ 3)
  | ⟨7, _⟩ => fun i => decide (i.val ≠ 2)

/-- The canonical 8-element binary obstruction `R_8` (with distinguished basis `0,1,2,3,4`). -/
def R8Matroid : FinMatroid 8 := gf2Matroid r8Cols

theorem r8_rank : R8Matroid.rank = 5 := by decide

theorem r8_simple_nonloop (i : Fin 8) : ¬ IsLoop R8Matroid i := by
  unfold IsLoop
  revert i; decide

theorem r8_simple_pair (i j : Fin 8) (h : i ≠ j) :
    R8Matroid.rk (union (sing i) (sing j)) = 2 := by
  revert i j h; decide

theorem r8_simple : IsSimple R8Matroid :=
  ⟨r8_simple_nonloop, r8_simple_pair⟩

theorem r8_coloopless : IsColoopless R8Matroid := by
  intro e; unfold IsColoop; revert e; decide

theorem r8_triangle_free (i j k : Fin 8) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    R8Matroid.rk (ins i (ins j (sing k))) = 3 := by
  revert i j k hij hik hjk; decide

theorem r8_contractElem_simple (e i j : Fin 8) (hei : i ≠ e) (hej : j ≠ e) (hij : i ≠ j) :
    (contractElem R8Matroid e).rk (union (sing i) (sing j)) = 2 := by
  revert e i j hei hej hij; decide

theorem r8_contractElem_nonloop (e i : Fin 8) (hei : i ≠ e) :
    ¬ IsLoop (contractElem R8Matroid e) i := by
  unfold IsLoop; revert e i hei; decide

/-! ## Section 2: `HasMarkedR8`, `HasSpanningR8`, `InS5`, and 7 classes in `P / e` -/

/-- Basis `B` of `M` sees a marked `R_8` restriction. -/
def HasMarkedR8 {n : Nat} (M : FinMatroid n) (B : Subset n) : Prop :=
  ∃ f : Fin 8 → Fin n,
    (∀ i j : Fin 8, f i = f j → i = j) ∧
    (∀ i : Fin 8, B (f i) = decide (i.val < 5)) ∧
    pullback f M = R8Matroid

/-- `M` contains a spanning (unmarked) restriction isomorphic to `R_8`. -/
def HasSpanningR8 {n : Nat} (M : FinMatroid n) : Prop :=
  ∃ f : Fin 8 → Fin n,
    (∀ i j : Fin 8, f i = f j → i = j) ∧
    pullback f M = R8Matroid

/-- The saturated class `S_5`: simple rank-5 matroids where every basis sees a marked `R_8`. -/
def InS5 {n : Nat} (P : FinMatroid n) : Prop :=
  IsSimple P ∧ P.rank = 5 ∧ ∀ B : Subset n, IsBasis P B → HasMarkedR8 P B

theorem hasSpanningR8_of_inS5 {n : Nat} {P : FinMatroid n} (hP : InS5 P) :
    HasSpanningR8 P := by
  obtain ⟨B, hB⟩ := exists_basis P
  obtain ⟨f, hinj, _, hpb⟩ := hP.2.2 B hB
  exact ⟨f, hinj, hpb⟩

theorem pullback_rk_sing {m n : Nat} (f : Fin m → Fin n) (M : FinMatroid n) (i : Fin m) :
    (pullback f M).rk (sing i) = M.rk (sing (f i)) := by
  change M.rk (imgSubset f (sing i)) = M.rk (sing (f i))
  congr 1; apply subset_ext; intro y
  unfold imgSubset sing
  cases h : decide (y = f i)
  · rw [List.any_eq_false]
    intro x _
    by_cases hxi : x = i
    · subst hxi; simp [show f x ≠ y by intro heq; subst heq; simp at h]
    · simp [hxi]
  · have hy : y = f i := of_decide_eq_true h
    subst hy
    rw [List.any_eq_true]
    exact ⟨i, List.mem_finRange i, by simp⟩

theorem pullback_rk_pair {m n : Nat} (f : Fin m → Fin n) (M : FinMatroid n) (i j : Fin m) :
    (pullback f M).rk (union (sing i) (sing j)) = M.rk (union (sing (f i)) (sing (f j))) := by
  change M.rk (imgSubset f (union (sing i) (sing j))) = M.rk (union (sing (f i)) (sing (f j)))
  congr 1; apply subset_ext; intro y
  rw [imgSubset_union]
  have h1 : imgSubset f (sing i) = sing (f i) := by
    apply subset_ext; intro z; unfold imgSubset sing
    cases h : decide (z = f i)
    · rw [List.any_eq_false]; intro x _
      by_cases hxi : x = i
      · subst hxi; simp [show f x ≠ z by intro heq; subst heq; simp at h]
      · simp [hxi]
    · have hz := of_decide_eq_true h; subst hz
      rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp⟩
  have h2 : imgSubset f (sing j) = sing (f j) := by
    apply subset_ext; intro z; unfold imgSubset sing
    cases h : decide (z = f j)
    · rw [List.any_eq_false]; intro x _
      by_cases hxj : x = j
      · subst hxj; simp [show f x ≠ z by intro heq; subst heq; simp at h]
      · simp [hxj]
    · have hz := of_decide_eq_true h; subst hz
      rw [List.any_eq_true]; exact ⟨j, List.mem_finRange j, by simp⟩
  rw [h1, h2]

theorem pullback_rk_triple {m n : Nat} (f : Fin m → Fin n) (M : FinMatroid n) (i j k : Fin m) :
    (pullback f M).rk (ins i (ins j (sing k))) = M.rk (ins (f i) (ins (f j) (sing (f k)))) := by
  change M.rk (imgSubset f (ins i (ins j (sing k)))) = _
  congr 1; apply subset_ext; intro y
  unfold imgSubset ins sing
  by_cases hy : y = f i ∨ y = f j ∨ y = f k
  · have hR : (decide (y = f i) || (decide (y = f j) || decide (y = f k))) = true := by
      rcases hy with rfl | rfl | rfl <;> simp
    rw [hR, List.any_eq_true]
    rcases hy with rfl | rfl | rfl
    · exact ⟨i, List.mem_finRange i, by simp⟩
    · exact ⟨j, List.mem_finRange j, by simp⟩
    · exact ⟨k, List.mem_finRange k, by simp⟩
  · have hR : (decide (y = f i) || (decide (y = f j) || decide (y = f k))) = false := by
      have h1 : y ≠ f i := fun h => hy (Or.inl h)
      have h2 : y ≠ f j := fun h => hy (Or.inr (Or.inl h))
      have h3 : y ≠ f k := fun h => hy (Or.inr (Or.inr h))
      simp [h1, h2, h3]
    rw [hR, List.any_eq_false]
    intro x _
    by_cases hxi : x = i
    · subst hxi; simp [show f x ≠ y by intro h; exact hy (Or.inl h.symm)]
    · by_cases hxj : x = j
      · subst hxj; simp [hxi, show f x ≠ y by intro h; exact hy (Or.inr (Or.inl h.symm))]
      · by_cases hxk : x = k
        · subst hxk; simp [hxi, hxj, show f x ≠ y by intro h; exact hy (Or.inr (Or.inr h.symm))]
        · simp [hxi, hxj, hxk]

/-- `M` has at least `k` pairwise non-parallel nonloop representatives. -/
def HasAtLeastClasses {n : Nat} (M : FinMatroid n) (k : Nat) : Prop :=
  ∃ g : Fin k → Fin n,
    (∀ i : Fin k, ¬ IsLoop M (g i)) ∧
    (∀ i j : Fin k, i ≠ j → M.rk (union (sing (g i)) (sing (g j))) = 2)

/-- For every `P ∈ S_5` and every `e`, `P / e` has at least 7 distinct simple parallel classes. -/
theorem inS5_contract_seven_classes {n : Nat} {P : FinMatroid n} (hP : InS5 P) (e : Fin n) :
    HasAtLeastClasses (contractElem P e) 7 := by
  have hsing_ind : P.isIndep (sing e) = true := by
    rw [isIndep_iff, card_sing]; exact (not_isLoop_iff_rk_one P e).mp (hP.1.1 e)
  obtain ⟨B, hsub, hB⟩ := exists_basis_extending P hsing_ind
  have heB : B e = true := hsub e (by simp [sing])
  obtain ⟨f, hinj, hfB, hpb⟩ := hP.2.2 B hB
  have hex : ∃ i0 : Fin 8, f i0 = e := by
    let imgB : Subset n := fun x => (List.finRange 5).any (fun k => decide (f ⟨k.val, by omega⟩ = x))
    have himg_sub : sub imgB B := by
      intro x hx; unfold imgB at hx; rw [List.any_eq_true] at hx
      obtain ⟨k, _, hfx⟩ := hx; have heq := of_decide_eq_true hfx; subst heq
      rw [hfB]; simp [k.isLt]
    have himg_card : card imgB = 5 := by
      unfold card
      rw [countP_eq_length_filter]
      have hlen5 : (List.finRange 5).length = 5 := List.length_finRange
      rw [← hlen5]
      apply length_eq_of_nodup_bij (nodup_filter (List.nodup_finRange n) _) (List.nodup_finRange 5)
        (fun x => match (List.finRange 5).find? (fun k => decide (f ⟨k.val, by omega⟩ = x)) with
                  | none => ⟨0, by omega⟩ | some k => k)
        (fun k => f ⟨k.val, by omega⟩)
      · intro _ _; exact List.mem_finRange _
      · intro k _; refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
        unfold imgB; rw [List.any_eq_true]; exact ⟨k, List.mem_finRange k, by simp⟩
      · intro x hx
        have hmx := (List.mem_filter.mp hx).2
        unfold imgB at hmx; rw [List.any_eq_true] at hmx
        obtain ⟨k, _, hfk⟩ := hmx
        cases hf : (List.finRange 5).find? (fun k => decide (f ⟨k.val, by omega⟩ = x)) with
        | none =>
          exfalso; exact List.find?_eq_none.mp hf k (List.mem_finRange k) hfk
        | some k' =>
          have hfs := List.find?_some hf; exact of_decide_eq_true hfs
      · intro k _
        cases hf : (List.finRange 5).find? (fun j => decide (f ⟨j.val, by omega⟩ = f ⟨k.val, by omega⟩)) with
        | none =>
          exfalso; exact List.find?_eq_none.mp hf k (List.mem_finRange k) (by simp)
        | some k' =>
          have hfs := List.find?_some hf
          have hfeq := hinj _ _ (of_decide_eq_true hfs)
          have hval : (⟨k'.val, by omega⟩ : Fin 8).val = (⟨k.val, by omega⟩ : Fin 8).val := congrArg Fin.val hfeq
          dsimp only at hval ⊢
          exact Fin.ext hval
    have heqB : imgB = B := eq_of_sub_of_card_eq himg_sub (by rw [himg_card, hB.2, hP.2.1])
    have he_img : imgB e = true := by rw [heqB]; exact heB
    unfold imgB at he_img; rw [List.any_eq_true] at he_img
    obtain ⟨k, _, hfk⟩ := he_img
    exact ⟨⟨k.val, by omega⟩, of_decide_eq_true hfk⟩
  obtain ⟨i0, hi0⟩ := hex
  let skip : Fin 7 → Fin 8 := fun j =>
    if j.val < i0.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
  have hskip_ne : ∀ j : Fin 7, skip j ≠ i0 := by
    intro j; unfold skip
    by_cases h : j.val < i0.val <;> simp [h, Fin.ext_iff] <;> omega
  have hskip_inj : ∀ j1 j2 : Fin 7, skip j1 = skip j2 → j1 = j2 := by
    intro j1 j2 heq; unfold skip at heq
    by_cases h1 : j1.val < i0.val <;> by_cases h2 : j2.val < i0.val <;>
      simp [h1, h2, Fin.ext_iff] at heq <;> exact Fin.ext (by omega)
  refine ⟨fun j => f (skip j), ?_, ?_⟩
  · intro j
    have hnl := r8_contractElem_nonloop i0 (skip j) (hskip_ne j)
    unfold IsLoop at hnl ⊢
    rw [contractElem_rk] at hnl ⊢
    have h1 : P.rk (sing e) = R8Matroid.rk (sing i0) := by
      rw [← hpb, pullback_rk_sing, hi0]
    have h2 : P.rk (ins e (sing (f (skip j)))) = R8Matroid.rk (ins i0 (sing (skip j))) := by
      have hu1 : ins e (sing (f (skip j))) = union (sing (f i0)) (sing (f (skip j))) := by
        rw [hi0]; apply subset_ext; intro x; simp [ins, union, sing]
      have hu2 : ins i0 (sing (skip j)) = union (sing i0) (sing (skip j)) := by
        apply subset_ext; intro x; simp [ins, union, sing]
      rw [hu1, hu2, ← hpb, pullback_rk_pair]
    rw [h1, h2]; exact hnl
  · intro j1 j2 hne
    have hsne : skip j1 ≠ skip j2 := fun h => hne (hskip_inj j1 j2 h)
    have h2 := r8_contractElem_simple i0 (skip j1) (skip j2) (hskip_ne j1) (hskip_ne j2) hsne
    rw [contractElem_rk] at h2 ⊢
    have hr1 : P.rk (sing e) = R8Matroid.rk (sing i0) := by
      rw [← hpb, pullback_rk_sing, hi0]
    have hr3 : P.rk (ins e (union (sing (f (skip j1))) (sing (f (skip j2))))) =
        R8Matroid.rk (ins i0 (union (sing (skip j1)) (sing (skip j2)))) := by
      have hu1 : ins e (union (sing (f (skip j1))) (sing (f (skip j2)))) =
          ins (f i0) (ins (f (skip j1)) (sing (f (skip j2)))) := by
        rw [hi0]; apply subset_ext; intro x; simp [ins, union, sing]
      have hu2 : ins i0 (union (sing (skip j1)) (sing (skip j2))) =
          ins i0 (ins (skip j1) (sing (skip j2))) := by
        apply subset_ext; intro x; simp [ins, union, sing]
      rw [hu1, hu2, ← hpb, pullback_rk_triple]
    rw [hr1, hr3]; exact h2

/-! ## Section 3: Pure-kernel 51-partition `RefuteTree` for `w = 5` -/

/-- Canonical representative function `Fin 5 → Fin 5` of each of the 51 nontrivial partitions of `Fin 5`. -/
def partRep (pid : Fin 51) : Fin 5 → Fin 5 :=
  match pid.val with
  | 0 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | _ => ⟨4, by decide⟩
  | 1 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
  | 2 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
  | 3 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨4, by decide⟩
  | 4 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
  | 5 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | _ => ⟨2, by decide⟩
  | 6 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | _ => ⟨4, by decide⟩
  | 7 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
  | 8 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
  | 9 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | _ => ⟨4, by decide⟩
  | 10 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
  | 11 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨2, by decide⟩
  | 12 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
  | 13 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨4, by decide⟩
  | 14 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
  | 15 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | _ => ⟨1, by decide⟩
  | 16 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩ | _ => ⟨4, by decide⟩
  | 17 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
  | 18 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
  | 19 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | _ => ⟨4, by decide⟩
  | 20 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
  | 21 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨1, by decide⟩
  | 22 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
  | 23 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨4, by decide⟩
  | 24 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
  | 25 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨0, by decide⟩ | _ => ⟨1, by decide⟩
  | 26 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨0, by decide⟩ | _ => ⟨4, by decide⟩
  | 27 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
  | 28 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
  | 29 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨1, by decide⟩ | _ => ⟨4, by decide⟩
  | 30 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
  | 31 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨1, by decide⟩
  | 32 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
  | 33 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨4, by decide⟩
  | 34 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
  | 35 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | _ => ⟨1, by decide⟩
  | 36 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | _ => ⟨2, by decide⟩
  | 37 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨0, by decide⟩ | _ => ⟨4, by decide⟩
  | 38 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
  | 39 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | _ => ⟨1, by decide⟩
  | 40 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
  | 41 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨1, by decide⟩ | _ => ⟨4, by decide⟩
  | 42 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
  | 43 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | _ => ⟨1, by decide⟩
  | 44 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩
  | 45 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨2, by decide⟩ | _ => ⟨4, by decide⟩
  | 46 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
  | 47 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨1, by decide⟩
  | 48 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨2, by decide⟩
  | 49 => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩
  | _ => fun i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | _ => ⟨4, by decide⟩

def partEq (pid : Fin 51) (i j : Fin 5) : Bool :=
  decide (partRep pid i = partRep pid j)

def isSz2 (pid : Fin 51) (i u : Fin 5) : Bool :=
  !decide (u = i) && partEq pid i u &&
    (List.finRange 5).all (fun x => !partEq pid i x || decide (x = i) || decide (x = u))

def isSz3 (pid : Fin 51) (i u v : Fin 5) : Bool :=
  !decide (u = i) && !decide (v = i) && !decide (u = v) &&
    !partEq pid i u && !partEq pid i v &&
    (List.finRange 5).all (fun x => decide (x = u) || decide (x = v) || partEq pid i x)

/-- Edge index of unordered pair `{a, b} ⊂ Fin 5` (`0..9`). -/
def edgeOf (a b : Fin 5) : Fin 10 :=
  let lo := if a.val ≤ b.val then a.val else b.val
  let hi := if a.val ≤ b.val then b.val else a.val
  match lo, hi with
  | 0, 1 => ⟨0, by decide⟩
  | 0, 2 => ⟨1, by decide⟩
  | 0, 3 => ⟨2, by decide⟩
  | 0, 4 => ⟨3, by decide⟩
  | 1, 2 => ⟨4, by decide⟩
  | 1, 3 => ⟨5, by decide⟩
  | 1, 4 => ⟨6, by decide⟩
  | 2, 3 => ⟨7, by decide⟩
  | 2, 4 => ⟨8, by decide⟩
  | _, _ => ⟨9, by decide⟩

theorem edgeOf_comm (a b : Fin 5) : edgeOf a b = edgeOf b a := by
  revert a b; decide

/-- The 10 unordered pairs of `Fin 5`. -/
def jPairs : List (Fin 5 × Fin 5) :=
  [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩),
   (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩),
   (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩),
   (⟨1, by decide⟩, ⟨4, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩),
   (⟨2, by decide⟩, ⟨4, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩)]

/-- Valid `w = 5` partition array: Transitivity across `W` + Witness rule at every `(a, i)`. -/
def ValidArray (pi : Fin 10 → Fin 51) : Prop :=
  (∀ a b c i l : Fin 5, a ≠ b → b ≠ c → a ≠ c →
    partEq (pi (edgeOf a b)) i l = true →
    partEq (pi (edgeOf b c)) i l = true →
    partEq (pi (edgeOf a c)) i l = true) ∧
  (∀ a i : Fin 5,
    ∃ b c u v : Fin 5,
      b.val < c.val ∧ b ≠ a ∧ c ≠ a ∧ u ≠ i ∧ v ≠ i ∧ u ≠ v ∧
      isSz2 (pi (edgeOf a b)) i u = true ∧
      isSz2 (pi (edgeOf a c)) i v = true ∧
      isSz3 (pi (edgeOf b c)) i u v = true)

/-- O(1)-projection precomputed partition descriptor for fast pure-kernel verification. -/
structure PartInfo where
  id : Fin 51
  r0 : Fin 5
  r1 : Fin 5
  r2 : Fin 5
  r3 : Fin 5
  r4 : Fin 5
  s2_0 : Option (Fin 5)
  s2_1 : Option (Fin 5)
  s2_2 : Option (Fin 5)
  s2_3 : Option (Fin 5)
  s2_4 : Option (Fin 5)
  s3_0 : Option (Fin 5 × Fin 5)
  s3_1 : Option (Fin 5 × Fin 5)
  s3_2 : Option (Fin 5 × Fin 5)
  s3_3 : Option (Fin 5 × Fin 5)
  s3_4 : Option (Fin 5 × Fin 5)

def PartInfo.rep (p : PartInfo) (i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => p.r0 | 1 => p.r1 | 2 => p.r2 | 3 => p.r3 | _ => p.r4

def PartInfo.eq (p : PartInfo) (i j : Fin 5) : Bool :=
  decide (p.rep i = p.rep j)

def PartInfo.sz2 (p : PartInfo) (i : Fin 5) : Option (Fin 5) :=
  match i.val with
  | 0 => p.s2_0 | 1 => p.s2_1 | 2 => p.s2_2 | 3 => p.s2_3 | _ => p.s2_4

def PartInfo.sz3 (p : PartInfo) (i : Fin 5) : Option (Fin 5 × Fin 5) :=
  match i.val with
  | 0 => p.s3_0 | 1 => p.s3_1 | 2 => p.s3_2 | 3 => p.s3_3 | _ => p.s3_4

def PartInfo.isSz2 (p : PartInfo) (i u : Fin 5) : Bool :=
  match p.sz2 i with
  | some u' => decide (u' = u)
  | none => false

def PartInfo.isSz3 (p : PartInfo) (i u v : Fin 5) : Bool :=
  match p.sz3 i with
  | some (x, y) => (decide (x = u) && decide (y = v)) || (decide (x = v) && decide (y = u))
  | none => false

def allPartInfos : List PartInfo :=
[
  ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨4, by decide⟩, none, none, none, none, none, none, none, none, none, none⟩,
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, none, none, none, none, none, none, none, none, none, none⟩,
  ⟨⟨2, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨3, by decide⟩, none, none, none, some ⟨4, by decide⟩, some ⟨3, by decide⟩, some (⟨3, by decide⟩, ⟨4, by decide⟩), some (⟨3, by decide⟩, ⟨4, by decide⟩), some (⟨3, by decide⟩, ⟨4, by decide⟩), none, none⟩,
  ⟨⟨3, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, none, none, none, none, none, some (⟨3, by decide⟩, ⟨4, by decide⟩), some (⟨3, by decide⟩, ⟨4, by decide⟩), some (⟨3, by decide⟩, ⟨4, by decide⟩), none, none⟩,
  ⟨⟨4, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, none, none, none, none, none, none, none, none, none, none⟩,
  ⟨⟨5, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, none, none, some ⟨4, by decide⟩, none, some ⟨2, by decide⟩, some (⟨2, by decide⟩, ⟨4, by decide⟩), some (⟨2, by decide⟩, ⟨4, by decide⟩), none, some (⟨2, by decide⟩, ⟨4, by decide⟩), none⟩,
  ⟨⟨6, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨4, by decide⟩, none, none, none, none, none, some (⟨2, by decide⟩, ⟨4, by decide⟩), some (⟨2, by decide⟩, ⟨4, by decide⟩), none, some (⟨2, by decide⟩, ⟨4, by decide⟩), none⟩,
  ⟨⟨7, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, none, none, some ⟨3, by decide⟩, some ⟨2, by decide⟩, none, some (⟨2, by decide⟩, ⟨3, by decide⟩), some (⟨2, by decide⟩, ⟨3, by decide⟩), none, none, some (⟨2, by decide⟩, ⟨3, by decide⟩)⟩,
  ⟨⟨8, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, some ⟨1, by decide⟩, some ⟨0, by decide⟩, none, none, none, none, none, some (⟨0, by decide⟩, ⟨1, by decide⟩), some (⟨0, by decide⟩, ⟨1, by decide⟩), some (⟨0, by decide⟩, ⟨1, by decide⟩)⟩,
  ⟨⟨9, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, some ⟨1, by decide⟩, some ⟨0, by decide⟩, some ⟨3, by decide⟩, some ⟨2, by decide⟩, none, none, none, none, none, none⟩,
  ⟨⟨10, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, none, none, none, none, none, some (⟨2, by decide⟩, ⟨3, by decide⟩), some (⟨2, by decide⟩, ⟨3, by decide⟩), none, none, some (⟨2, by decide⟩, ⟨3, by decide⟩)⟩,
  ⟨⟨11, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, some ⟨1, by decide⟩, some ⟨0, by decide⟩, some ⟨4, by decide⟩, none, some ⟨2, by decide⟩, none, none, none, none, none⟩,
  ⟨⟨12, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨3, by decide⟩, some ⟨1, by decide⟩, some ⟨0, by decide⟩, none, some ⟨4, by decide⟩, some ⟨3, by decide⟩, none, none, none, none, none⟩,
  ⟨⟨13, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, some ⟨1, by decide⟩, some ⟨0, by decide⟩, none, none, none, none, none, none, none, none⟩,
  ⟨⟨14, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, none, none, none, none, none, none, none, none, none, none⟩,
  ⟨⟨15, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, none, some ⟨4, by decide⟩, none, none, some ⟨1, by decide⟩, some (⟨1, by decide⟩, ⟨4, by decide⟩), none, some (⟨1, by decide⟩, ⟨4, by decide⟩), some (⟨1, by decide⟩, ⟨4, by decide⟩), none⟩,
  ⟨⟨16, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨4, by decide⟩, none, none, none, none, none, some (⟨1, by decide⟩, ⟨4, by decide⟩), none, some (⟨1, by decide⟩, ⟨4, by decide⟩), some (⟨1, by decide⟩, ⟨4, by decide⟩), none⟩,
  ⟨⟨17, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, none, some ⟨3, by decide⟩, none, some ⟨1, by decide⟩, none, some (⟨1, by decide⟩, ⟨3, by decide⟩), none, some (⟨1, by decide⟩, ⟨3, by decide⟩), none, some (⟨1, by decide⟩, ⟨3, by decide⟩)⟩,
  ⟨⟨18, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, some ⟨2, by decide⟩, none, some ⟨0, by decide⟩, none, none, none, some (⟨0, by decide⟩, ⟨2, by decide⟩), none, some (⟨0, by decide⟩, ⟨2, by decide⟩), some (⟨0, by decide⟩, ⟨2, by decide⟩)⟩,
  ⟨⟨19, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, some ⟨2, by decide⟩, some ⟨3, by decide⟩, some ⟨0, by decide⟩, some ⟨1, by decide⟩, none, none, none, none, none, none⟩,
  ⟨⟨20, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, none, none, none, none, none, some (⟨1, by decide⟩, ⟨3, by decide⟩), none, some (⟨1, by decide⟩, ⟨3, by decide⟩), none, some (⟨1, by decide⟩, ⟨3, by decide⟩)⟩,
  ⟨⟨21, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, some ⟨2, by decide⟩, some ⟨4, by decide⟩, some ⟨0, by decide⟩, none, some ⟨1, by decide⟩, none, none, none, none, none⟩,
  ⟨⟨22, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨3, by decide⟩, some ⟨2, by decide⟩, none, some ⟨0, by decide⟩, some ⟨4, by decide⟩, some ⟨3, by decide⟩, none, none, none, none, none⟩,
  ⟨⟨23, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, some ⟨2, by decide⟩, none, some ⟨0, by decide⟩, none, none, none, none, none, none, none⟩,
  ⟨⟨24, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, none, some ⟨2, by decide⟩, some ⟨1, by decide⟩, none, none, some (⟨1, by decide⟩, ⟨2, by decide⟩), none, none, some (⟨1, by decide⟩, ⟨2, by decide⟩), some (⟨1, by decide⟩, ⟨2, by decide⟩)⟩,
  ⟨⟨25, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, some ⟨3, by decide⟩, none, none, some ⟨0, by decide⟩, none, none, some (⟨0, by decide⟩, ⟨3, by decide⟩), some (⟨0, by decide⟩, ⟨3, by decide⟩), none, some (⟨0, by decide⟩, ⟨3, by decide⟩)⟩,
  ⟨⟨26, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨4, by decide⟩, some ⟨3, by decide⟩, some ⟨2, by decide⟩, some ⟨1, by decide⟩, some ⟨0, by decide⟩, none, none, none, none, none, none⟩,
  ⟨⟨27, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, some ⟨4, by decide⟩, none, none, none, some ⟨0, by decide⟩, none, some (⟨0, by decide⟩, ⟨4, by decide⟩), some (⟨0, by decide⟩, ⟨4, by decide⟩), some (⟨0, by decide⟩, ⟨4, by decide⟩), none⟩,
  ⟨⟨28, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, none, none, none, none, none, none, none, none, none, none⟩,
  ⟨⟨29, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, none, none, none, none, none, none, some (⟨0, by decide⟩, ⟨4, by decide⟩), some (⟨0, by decide⟩, ⟨4, by decide⟩), some (⟨0, by decide⟩, ⟨4, by decide⟩), none⟩,
  ⟨⟨30, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, some ⟨4, by decide⟩, some ⟨2, by decide⟩, some ⟨1, by decide⟩, none, some ⟨0, by decide⟩, none, none, none, none, none⟩,
  ⟨⟨31, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, none, none, none, none, none, none, some (⟨0, by decide⟩, ⟨3, by decide⟩), some (⟨0, by decide⟩, ⟨3, by decide⟩), none, some (⟨0, by decide⟩, ⟨3, by decide⟩)⟩,
  ⟨⟨32, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨3, by decide⟩, none, some ⟨2, by decide⟩, some ⟨1, by decide⟩, some ⟨4, by decide⟩, some ⟨3, by decide⟩, none, none, none, none, none⟩,
  ⟨⟨33, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, none, some ⟨2, by decide⟩, some ⟨1, by decide⟩, none, none, none, none, none, none, none⟩,
  ⟨⟨34, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, none, none, none, none, none, some (⟨1, by decide⟩, ⟨2, by decide⟩), none, none, some (⟨1, by decide⟩, ⟨2, by decide⟩), some (⟨1, by decide⟩, ⟨2, by decide⟩)⟩,
  ⟨⟨35, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, some ⟨3, by decide⟩, some ⟨4, by decide⟩, none, some ⟨0, by decide⟩, some ⟨1, by decide⟩, none, none, none, none, none⟩,
  ⟨⟨36, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, some ⟨3, by decide⟩, none, some ⟨4, by decide⟩, some ⟨0, by decide⟩, some ⟨2, by decide⟩, none, none, none, none, none⟩,
  ⟨⟨37, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨4, by decide⟩, some ⟨3, by decide⟩, none, none, some ⟨0, by decide⟩, none, none, none, none, none, none⟩,
  ⟨⟨38, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, some ⟨4, by decide⟩, some ⟨3, by decide⟩, none, some ⟨1, by decide⟩, some ⟨0, by decide⟩, none, none, none, none, none⟩,
  ⟨⟨39, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, none, none, none, none, none, none, some (⟨0, by decide⟩, ⟨2, by decide⟩), none, some (⟨0, by decide⟩, ⟨2, by decide⟩), some (⟨0, by decide⟩, ⟨2, by decide⟩)⟩,
  ⟨⟨40, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, none, some ⟨3, by decide⟩, some ⟨4, by decide⟩, some ⟨1, by decide⟩, some ⟨2, by decide⟩, none, none, none, none, none⟩,
  ⟨⟨41, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, none, some ⟨3, by decide⟩, none, some ⟨1, by decide⟩, none, none, none, none, none, none⟩,
  ⟨⟨42, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, some ⟨4, by decide⟩, none, some ⟨3, by decide⟩, some ⟨2, by decide⟩, some ⟨0, by decide⟩, none, none, none, none, none⟩,
  ⟨⟨43, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, none, some ⟨4, by decide⟩, some ⟨3, by decide⟩, some ⟨2, by decide⟩, some ⟨1, by decide⟩, none, none, none, none, none⟩,
  ⟨⟨44, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, none, none, none, none, none, none, none, some (⟨0, by decide⟩, ⟨1, by decide⟩), some (⟨0, by decide⟩, ⟨1, by decide⟩), some (⟨0, by decide⟩, ⟨1, by decide⟩)⟩,
  ⟨⟨45, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, none, none, some ⟨3, by decide⟩, some ⟨2, by decide⟩, none, none, none, none, none, none⟩,
  ⟨⟨46, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, some ⟨4, by decide⟩, none, none, none, some ⟨0, by decide⟩, none, none, none, none, none⟩,
  ⟨⟨47, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, none, some ⟨4, by decide⟩, none, none, some ⟨1, by decide⟩, none, none, none, none, none⟩,
  ⟨⟨48, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, none, none, some ⟨4, by decide⟩, none, some ⟨2, by decide⟩, none, none, none, none, none⟩,
  ⟨⟨49, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨3, by decide⟩, none, none, none, some ⟨4, by decide⟩, some ⟨3, by decide⟩, none, none, none, none, none⟩,
  ⟨⟨50, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, none, none, none, none, none, none, none, none, none, none⟩
]

def partInfoValid (p : PartInfo) : Bool :=
  (List.finRange 5).all (fun i => decide (p.rep i = partRep p.id i)) &&
  (List.finRange 5).all (fun i =>
    (List.finRange 5).all (fun u =>
      p.isSz2 i u == (!decide (u = i) && p.eq i u &&
        (List.finRange 5).all (fun x => !p.eq i x || decide (x = i) || decide (x = u))))) &&
  (List.finRange 5).all (fun i =>
    (List.finRange 5).all (fun u =>
      (List.finRange 5).all (fun v =>
        p.isSz3 i u v == (!decide (u = i) && !decide (v = i) && !decide (u = v) &&
          !p.eq i u && !p.eq i v &&
          (List.finRange 5).all (fun x => decide (x = u) || decide (x = v) || p.eq i x)))))

theorem allPartInfos_valid : allPartInfos.all partInfoValid = true := by decide

theorem allPartInfos_complete :
    (List.finRange 51).all (fun pid => allPartInfos.any (fun p => decide (p.id = pid))) = true := by
  decide

/-- Flat 10-slot domain structure storing `PartInfo` directly (O(1) read/write in kernel). -/
structure EdgeDom where
  d0 : List PartInfo
  d1 : List PartInfo
  d2 : List PartInfo
  d3 : List PartInfo
  d4 : List PartInfo
  d5 : List PartInfo
  d6 : List PartInfo
  d7 : List PartInfo
  d8 : List PartInfo
  d9 : List PartInfo

def EdgeDom.get (D : EdgeDom) (e : Fin 10) : List PartInfo :=
  match e.val with
  | 0 => D.d0 | 1 => D.d1 | 2 => D.d2 | 3 => D.d3 | 4 => D.d4
  | 5 => D.d5 | 6 => D.d6 | 7 => D.d7 | 8 => D.d8 | _ => D.d9

def EdgeDom.set (D : EdgeDom) (e : Fin 10) (l : List PartInfo) : EdgeDom :=
  match e.val with
  | 0 => { D with d0 := l } | 1 => { D with d1 := l } | 2 => { D with d2 := l }
  | 3 => { D with d3 := l } | 4 => { D with d4 := l } | 5 => { D with d5 := l }
  | 6 => { D with d6 := l } | 7 => { D with d7 := l } | 8 => { D with d8 := l }
  | _ => { D with d9 := l }

theorem EdgeDom.get_set_same (D : EdgeDom) (e : Fin 10) (l : List PartInfo) :
    (D.set e l).get e = l := by
  rcases e with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl

theorem EdgeDom.get_set_other (D : EdgeDom) (e1 e2 : Fin 10) (l : List PartInfo) (h : e1 ≠ e2) :
    (D.set e1 l).get e2 = D.get e2 := by
  rcases e1 with ⟨v1, hv1⟩; rcases e2 with ⟨v2, hv2⟩
  have hne : v1 ≠ v2 := fun heq => h (Fin.ext heq)
  match v1, v2 with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 | 8, 8 | 9, 9 => exact absurd rfl hne
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 | 0, 8 | 0, 9 => rfl
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7 | 1, 8 | 1, 9 => rfl
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7 | 2, 8 | 2, 9 => rfl
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7 | 3, 8 | 3, 9 => rfl
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7 | 4, 8 | 4, 9 => rfl
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7 | 5, 8 | 5, 9 => rfl
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7 | 6, 8 | 6, 9 => rfl
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 | 7, 8 | 7, 9 => rfl
  | 8, 0 | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 | 8, 7 | 8, 9 => rfl
  | 9, 0 | 9, 1 | 9, 2 | 9, 3 | 9, 4 | 9, 5 | 9, 6 | 9, 7 | 9, 8 => rfl

structure WitOpt where
  b : Fin 5
  c : Fin 5
  u : Fin 5
  v : Fin 5

def allWitOpts (a i : Fin 5) : List WitOpt :=
  (List.finRange 5).flatMap fun b =>
    if b = a then [] else
    (List.finRange 5).flatMap fun c =>
      if c = a || !(b.val < c.val) then [] else
      (List.finRange 5).flatMap fun u =>
        if u = i then [] else
        (List.finRange 5).flatMap fun v =>
          if v = i || v = u then [] else
          [⟨b, c, u, v⟩]

def witSurvives (D : EdgeDom) (a i : Fin 5) (w : WitOpt) : Bool :=
  (D.get (edgeOf a w.b)).any (fun p => p.isSz2 i w.u) &&
  (D.get (edgeOf a w.c)).any (fun p => p.isSz2 i w.v) &&
  (D.get (edgeOf w.b w.c)).any (fun p => p.isSz3 i w.u w.v)

def survWits (D : EdgeDom) (a i : Fin 5) : List WitOpt :=
  (allWitOpts a i).filter (witSurvives D a i)

def triFilter (D : EdgeDom) (a b c : Fin 5) : List PartInfo :=
  let d1 := D.get (edgeOf a b)
  let d2 := D.get (edgeOf a c)
  let d3 := D.get (edgeOf b c)
  let reqs := jPairs.filterMap fun (i, l) =>
    let o1 := d1.all (fun p => p.eq i l)
    let z1 := d1.all (fun p => !p.eq i l)
    let o2 := d2.all (fun p => p.eq i l)
    let z2 := d2.all (fun p => !p.eq i l)
    if o1 && o2 then some (i, l, true)
    else if (o1 && z2) || (z1 && o2) then some (i, l, false)
    else none
  d3.filter fun p => reqs.all fun (i, l, val) => p.eq i l == val

def witEdgeMatch (a i : Fin 5) (ec : Fin 10) (w : WitOpt) (p : PartInfo) : Bool :=
  if ec = edgeOf a w.b then p.isSz2 i w.u
  else if ec = edgeOf a w.c then p.isSz2 i w.v
  else if ec = edgeOf w.b w.c then p.isSz3 i w.u w.v
  else true

inductive RefuteTree
  | failTri (a b c : Fin 5)
  | failWit (a i : Fin 5)
  | tri (a b c : Fin 5) (next : RefuteTree)
  | wit (a i : Fin 5) (ec : Fin 10) (next : RefuteTree)
  | branchEdge (e : Fin 10) (children : List RefuteTree)
  | branchWit (a i : Fin 5) (children : List RefuteTree)

mutual
  def checkRefute : RefuteTree → EdgeDom → Bool
    | .failTri a b c, D =>
        !decide (a = b) && !decide (b = c) && !decide (a = c) && (triFilter D a b c).isEmpty
    | .failWit a i, D =>
        (survWits D a i).isEmpty
    | .tri a b c next, D =>
        !decide (a = b) && !decide (b = c) && !decide (a = c) &&
        checkRefute next (D.set (edgeOf b c) (triFilter D a b c))
    | .wit a i ec next, D =>
        let sw := survWits D a i
        let nd := (D.get ec).filter (fun p => sw.any (fun w => witEdgeMatch a i ec w p))
        checkRefute next (D.set ec nd)
    | .branchEdge e children, D =>
        checkEdgeBranch e (D.get e) children D
    | .branchWit a i children, D =>
        checkWitBranch a i (survWits D a i) children D

  def checkEdgeBranch (e : Fin 10) : List PartInfo → List RefuteTree → EdgeDom → Bool
    | [], [], _ => true
    | p :: ps, t :: ts, D =>
        checkRefute t (D.set e [p]) && checkEdgeBranch e ps ts D
    | _, _, _ => false

  def checkWitBranch (a i : Fin 5) : List WitOpt → List RefuteTree → EdgeDom → Bool
    | [], [], _ => true
    | w :: ws, t :: ts, D =>
        let e1 := edgeOf a w.b
        let e2 := edgeOf a w.c
        let e3 := edgeOf w.b w.c
        let D1 := D.set e1 ((D.get e1).filter (fun p => p.isSz2 i w.u))
        let D2 := D1.set e2 ((D1.get e2).filter (fun p => p.isSz2 i w.v))
        let D3 := D2.set e3 ((D2.get e3).filter (fun p => p.isSz3 i w.u w.v))
        checkRefute t D3 && checkWitBranch a i ws ts D
    | _, _, _ => false
end

def initDom : EdgeDom :=
  let all := allPartInfos
  let d01 := all.filter (fun p => p.isSz2 ⟨0, by decide⟩ ⟨1, by decide⟩)
  let d02 := all.filter (fun p => p.isSz2 ⟨0, by decide⟩ ⟨2, by decide⟩)
  let d12 := all.filter (fun p => p.isSz3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)
  ⟨d01, d02, all, all, d12, all, all, all, all, all⟩

def w5Refutation : RefuteTree :=
  .branchEdge 4 [
    .branchEdge 0 [
      .tri 1 0 2
      (.wit 1 3 5
      (.wit 1 3 6
      (.wit 1 3 9
      (.wit 1 4 5
      (.wit 1 4 6
      (.wit 1 4 9
      (.wit 2 1 7
      (.wit 2 1 8
      (.wit 2 1 9
      (.wit 3 0 9
      (.wit 3 1 1
      (.wit 3 1 2
      (.wit 4 1 3
      (.tri 1 0 3
      (.tri 1 0 4
      (.tri 1 2 3
      (.tri 1 2 4
      (.tri 2 1 3
      (.tri 2 1 4
      (.failTri 2 3 4)))))))))))))))))))),
      .tri 1 0 2
      (.wit 1 4 5
      (.wit 1 4 6
      (.wit 1 4 9
      (.wit 3 1 9
      (.wit 3 2 9
      (.wit 3 3 5
      (.wit 3 3 7
      (.wit 3 4 5
      (.wit 3 4 7
      (.wit 4 0 6
      (.wit 4 0 8
      (.wit 4 1 2
      (.wit 4 1 3
      (.failWit 4 2)))))))))))))),
      .tri 1 0 2
      (.wit 1 3 5
      (.wit 1 3 6
      (.wit 1 3 9
      (.wit 3 1 9
      (.wit 3 2 9
      (.wit 3 3 5
      (.wit 3 3 7
      (.wit 3 4 5
      (.wit 3 4 7
      (.wit 4 0 6
      (.wit 4 0 8
      (.wit 4 1 2
      (.wit 4 1 3
      (.failWit 4 2)))))))))))))),
      .tri 1 0 2
      (.wit 3 2 9
      (.branchEdge 1 [
        .wit 2 3 7
        (.wit 2 3 8
        (.wit 2 3 9
        (.wit 2 4 7
        (.wit 2 4 8
        (.wit 2 4 9
        (.wit 3 0 9
        (.failWit 3 1))))))),
        .wit 3 1 9
        (.branchWit 0 1 [
          .tri 0 2 3
          (.tri 1 0 3
          (.tri 1 2 3
          (.wit 0 3 3
          (.wit 0 4 3
          (.wit 1 0 5
          (.wit 1 1 6
          (.wit 1 1 8
          (.wit 1 2 7
          (.failWit 1 3))))))))),
          .tri 0 2 3
          (.tri 1 0 3
          (.tri 1 2 3
          (.wit 0 2 3
          (.wit 0 2 8
          (.wit 0 3 3
          (.failWit 1 0)))))),
          .tri 0 2 3
          (.tri 1 0 3
          (.tri 1 2 3
          (.wit 0 2 3
          (.wit 0 2 8
          (.wit 0 4 3
          (.failWit 1 0)))))),
          .tri 0 2 4
          (.tri 1 0 4
          (.tri 1 2 4
          (.wit 0 3 2
          (.wit 0 4 2
          (.wit 1 0 6
          (.wit 1 1 5
          (.wit 1 1 7
          (.wit 1 2 8
          (.failWit 1 3))))))))),
          .tri 0 2 4
          (.tri 1 0 4
          (.tri 1 2 4
          (.wit 0 2 2
          (.wit 0 2 7
          (.wit 0 3 2
          (.failWit 1 0)))))),
          .tri 0 2 4
          (.tri 1 0 4
          (.tri 1 2 4
          (.wit 0 2 2
          (.wit 0 2 7
          (.wit 0 4 2
          (.failWit 1 0))))))
        ])
      ])),
      .tri 1 0 2
      (.wit 1 3 5
      (.wit 1 3 6
      (.wit 1 3 9
      (.wit 1 4 5
      (.wit 1 4 6
      (.wit 1 4 9
      (.wit 3 0 9
      (.wit 3 1 9
      (.failWit 3 2)))))))))
    ],
    .branchEdge 0 [
      .tri 1 0 2
      (.wit 1 2 5
      (.wit 1 2 6
      (.wit 1 2 9
      (.wit 1 3 5
      (.wit 1 3 6
      (.wit 1 3 9
      (.failWit 1 4))))))),
      .tri 1 0 2
      (.wit 1 4 5
      (.wit 1 4 6
      (.wit 1 4 9
      (.wit 3 1 9
      (.wit 3 2 9
      (.wit 3 3 5
      (.wit 3 3 7
      (.wit 3 4 5
      (.wit 3 4 7
      (.wit 4 0 6
      (.wit 4 0 8
      (.wit 4 1 2
      (.wit 4 1 3
      (.failWit 4 2)))))))))))))),
      .tri 1 0 2
      (.wit 1 3 5
      (.wit 1 3 6
      (.wit 1 3 9
      (.wit 3 1 9
      (.wit 3 2 9
      (.wit 3 3 5
      (.wit 3 3 7
      (.wit 3 4 5
      (.wit 3 4 7
      (.wit 4 0 6
      (.wit 4 0 8
      (.wit 4 1 2
      (.wit 4 1 3
      (.failWit 4 2)))))))))))))),
      .tri 1 0 2
      (.wit 1 2 5
      (.wit 1 2 6
      (.wit 1 2 9
      (.wit 2 1 7
      (.wit 2 1 8
      (.wit 2 1 9
      (.wit 3 1 1
      (.wit 3 1 2
      (.wit 3 1 7
      (.failWit 3 2)))))))))),
      .tri 1 0 2
      (.wit 1 2 5
      (.wit 1 2 6
      (.wit 1 2 9
      (.wit 1 3 5
      (.wit 1 3 6
      (.wit 1 3 9
      (.failWit 1 4)))))))
    ]
  ]

theorem w5_refuted : checkRefute w5Refutation initDom = true := by decide

/-! ## Section 4: Soundness of `checkRefute`, Partition Completeness, and `no_valid_array` -/

theorem partInfoValid_rep {p : PartInfo} (hv : partInfoValid p = true) (i : Fin 5) :
    p.rep i = partRep p.id i := by
  unfold partInfoValid at hv
  have h1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hv).1).1
  exact of_decide_eq_true (List.all_eq_true.mp h1 i (List.mem_finRange i))

theorem partInfoValid_eq {p : PartInfo} (hv : partInfoValid p = true) (i j : Fin 5) :
    p.eq i j = partEq p.id i j := by
  unfold PartInfo.eq partEq
  rw [partInfoValid_rep hv i, partInfoValid_rep hv j]

theorem partInfoValid_isSz2 {p : PartInfo} (hv : partInfoValid p = true) (i u : Fin 5) :
    p.isSz2 i u = isSz2 p.id i u := by
  unfold partInfoValid at hv
  have h2 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hv).1).2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h2 i (List.mem_finRange i)) u (List.mem_finRange u)
  rw [beq_iff_eq.mp h1]
  unfold isSz2
  rw [partInfoValid_eq hv i u]
  congr 1
  have hall : ∀ (l : List (Fin 5)),
      l.all (fun x => !p.eq i x || decide (x = i) || decide (x = u)) =
      l.all (fun x => !partEq p.id i x || decide (x = i) || decide (x = u)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a r ih => simp only [List.all_cons, partInfoValid_eq hv i a, ih]
  exact hall (List.finRange 5)

theorem partInfoValid_isSz3 {p : PartInfo} (hv : partInfoValid p = true) (i u v : Fin 5) :
    p.isSz3 i u v = isSz3 p.id i u v := by
  unfold partInfoValid at hv
  have h3 := ((Bool.and_eq_true _ _).mp hv).2
  have h1 := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h3 i (List.mem_finRange i)) u (List.mem_finRange u))
    v (List.mem_finRange v)
  rw [beq_iff_eq.mp h1]
  unfold isSz3
  rw [partInfoValid_eq hv i u, partInfoValid_eq hv i v]
  congr 1
  have hall : ∀ (l : List (Fin 5)),
      l.all (fun x => decide (x = u) || decide (x = v) || p.eq i x) =
      l.all (fun x => decide (x = u) || decide (x = v) || partEq p.id i x) := by
    intro l
    induction l with
    | nil => rfl
    | cons a r ih => simp only [List.all_cons, partInfoValid_eq hv i a, ih]
  exact hall (List.finRange 5)

def DomSat (D : EdgeDom) (pi : Fin 10 → Fin 51) : Prop :=
  (∀ e : Fin 10, ∀ p, p ∈ D.get e → partInfoValid p = true) ∧
  (∀ e : Fin 10, ∃ p, p ∈ D.get e ∧ p.id = pi e)

theorem domSat_set_subset {D : EdgeDom} {pi : Fin 10 → Fin 51} (hD : DomSat D pi)
    (e0 : Fin 10) (l : List PartInfo)
    (hsub : ∀ p, p ∈ l → p ∈ D.get e0)
    (hkeep : ∃ p, p ∈ l ∧ p.id = pi e0) :
    DomSat (D.set e0 l) pi := by
  refine ⟨fun e p hp => ?_, fun e => ?_⟩
  · by_cases he : e = e0
    · subst he; rw [EdgeDom.get_set_same] at hp; exact hD.1 e p (hsub p hp)
    · rw [EdgeDom.get_set_other D e0 e l (Ne.symm he)] at hp; exact hD.1 e p hp
  · by_cases he : e = e0
    · subst he; rw [EdgeDom.get_set_same]; exact hkeep
    · rw [EdgeDom.get_set_other D e0 e l (Ne.symm he)]; exact hD.2 e

theorem triFilter_keeps {D : EdgeDom} {pi : Fin 10 → Fin 51}
    (hD : DomSat D pi) (hV : ValidArray pi) {a b c : Fin 5}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ p3, p3 ∈ triFilter D a b c ∧ p3.id = pi (edgeOf b c) := by
  obtain ⟨p1, hp1, hid1⟩ := hD.2 (edgeOf a b)
  obtain ⟨p2, hp2, hid2⟩ := hD.2 (edgeOf a c)
  obtain ⟨p3, hp3, hid3⟩ := hD.2 (edgeOf b c)
  have hv1 := hD.1 (edgeOf a b) p1 hp1
  have hv2 := hD.1 (edgeOf a c) p2 hp2
  have hv3 := hD.1 (edgeOf b c) p3 hp3
  refine ⟨p3, ?_, hid3⟩
  unfold triFilter
  rw [List.mem_filter]
  refine ⟨hp3, ?_⟩
  rw [List.all_eq_true]
  intro req hreq
  rcases req with ⟨i, l, val⟩
  rw [List.mem_filterMap] at hreq
  obtain ⟨⟨i0, l0⟩, _, hfm⟩ := hreq
  dsimp only at hfm
  have hba_eq : partEq (pi (edgeOf b a)) i0 l0 = partEq (pi (edgeOf a b)) i0 l0 := by
    rw [edgeOf_comm b a]
  have hcb_eq : partEq (pi (edgeOf c b)) i0 l0 = partEq (pi (edgeOf b c)) i0 l0 := by
    rw [edgeOf_comm c b]
  have hca_eq : partEq (pi (edgeOf c a)) i0 l0 = partEq (pi (edgeOf a c)) i0 l0 := by
    rw [edgeOf_comm c a]
  -- Extract the exact case from hfm
  by_cases hc1 : ((D.get (edgeOf a b)).all (fun p => p.eq i0 l0) && (D.get (edgeOf a c)).all (fun p => p.eq i0 l0)) = true
  · rw [hc1] at hfm; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfm
    obtain ⟨rfl, rfl, rfl⟩ := hfm
    dsimp only
    have ⟨ho1, ho2⟩ := (Bool.and_eq_true _ _).mp hc1
    have he1 : p1.eq i0 l0 = true := List.all_eq_true.mp ho1 p1 hp1
    have he2 : p2.eq i0 l0 = true := List.all_eq_true.mp ho2 p2 hp2
    rw [partInfoValid_eq hv1, hid1] at he1
    rw [partInfoValid_eq hv2, hid2] at he2
    have he3 : partEq (pi (edgeOf b c)) i0 l0 = true :=
      hV.1 b a c i0 l0 hab.symm hac hbc (by rw [edgeOf_comm b a]; exact he1) he2
    rw [partInfoValid_eq hv3, hid3, he3]; rfl
  · rw [Bool.eq_false_iff.mpr hc1] at hfm
    simp only [Bool.false_eq_true, ↓reduceIte] at hfm
    by_cases hc2 :
        (((D.get (edgeOf a b)).all (fun p => p.eq i0 l0) && (D.get (edgeOf a c)).all (fun p => !p.eq i0 l0)) ||
         ((D.get (edgeOf a b)).all (fun p => !p.eq i0 l0) && (D.get (edgeOf a c)).all (fun p => p.eq i0 l0))) = true
    · rw [hc2] at hfm; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfm
      obtain ⟨rfl, rfl, rfl⟩ := hfm
      dsimp only
      have he3_false : partEq (pi (edgeOf b c)) i0 l0 = false := by
        cases h3 : partEq (pi (edgeOf b c)) i0 l0
        · rfl
        · exfalso
          rcases (Bool.or_eq_true _ _).mp hc2 with hA | hB
          · have ⟨ho1, hz2⟩ := (Bool.and_eq_true _ _).mp hA
            have he1 : partEq (pi (edgeOf a b)) i0 l0 = true := by
              have := List.all_eq_true.mp ho1 p1 hp1; rwa [partInfoValid_eq hv1, hid1] at this
            have he2 : partEq (pi (edgeOf a c)) i0 l0 = false := by
              have := eq_false_of_not_eq_true (List.all_eq_true.mp hz2 p2 hp2)
              rwa [partInfoValid_eq hv2, hid2] at this
            have hcontra := hV.1 a b c i0 l0 hab hbc hac he1 h3
            rw [he2] at hcontra; exact Bool.noConfusion hcontra
          · have ⟨hz1, ho2⟩ := (Bool.and_eq_true _ _).mp hB
            have he1 : partEq (pi (edgeOf a b)) i0 l0 = false := by
              have := eq_false_of_not_eq_true (List.all_eq_true.mp hz1 p1 hp1)
              rwa [partInfoValid_eq hv1, hid1] at this
            have he2 : partEq (pi (edgeOf a c)) i0 l0 = true := by
              have := List.all_eq_true.mp ho2 p2 hp2; rwa [partInfoValid_eq hv2, hid2] at this
            have hcontra := hV.1 a c b i0 l0 hac hbc.symm hab he2 (by rw [edgeOf_comm c b]; exact h3)
            rw [he1] at hcontra; exact Bool.noConfusion hcontra
      rw [partInfoValid_eq hv3, hid3, he3_false]; rfl
    · rw [Bool.eq_false_iff.mpr hc2] at hfm; simp at hfm

theorem mem_allWitOpts {a i : Fin 5} (w : WitOpt)
    (hbc : w.b.val < w.c.val) (hba : w.b ≠ a) (hca : w.c ≠ a)
    (hui : w.u ≠ i) (hvi : w.v ≠ i) (huv : w.u ≠ w.v) :
    w ∈ allWitOpts a i := by
  unfold allWitOpts
  rw [List.mem_flatMap]; refine ⟨w.b, List.mem_finRange w.b, ?_⟩
  simp only [hba, ↓reduceIte]
  rw [List.mem_flatMap]; refine ⟨w.c, List.mem_finRange w.c, ?_⟩
  have h2 : (decide (w.c = a) || !decide (w.b.val < w.c.val)) = false := by simp [hca, hbc]
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  rw [List.mem_flatMap]; refine ⟨w.u, List.mem_finRange w.u, ?_⟩
  simp only [hui, ↓reduceIte]
  rw [List.mem_flatMap]; refine ⟨w.v, List.mem_finRange w.v, ?_⟩
  have h1 : (decide (w.v = i) || decide (w.v = w.u)) = false := by
    simp [hvi, huv.symm]
  simp only [h1, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]

theorem exists_survWit {D : EdgeDom} {pi : Fin 10 → Fin 51}
    (hD : DomSat D pi) (hV : ValidArray pi) (a i : Fin 5) :
    ∃ w : WitOpt, w ∈ survWits D a i ∧
      isSz2 (pi (edgeOf a w.b)) i w.u = true ∧
      isSz2 (pi (edgeOf a w.c)) i w.v = true ∧
      isSz3 (pi (edgeOf w.b w.c)) i w.u w.v = true := by
  obtain ⟨b, c, u, v, hbc, hba, hca, hui, hvi, huv, hs1, hs2, hs3⟩ := hV.2 a i
  let w : WitOpt := ⟨b, c, u, v⟩
  refine ⟨w, List.mem_filter.mpr ⟨mem_allWitOpts w hbc hba hca hui hvi huv, ?_⟩, hs1, hs2, hs3⟩
  obtain ⟨p1, hp1, hid1⟩ := hD.2 (edgeOf a b)
  obtain ⟨p2, hp2, hid2⟩ := hD.2 (edgeOf a c)
  obtain ⟨p3, hp3, hid3⟩ := hD.2 (edgeOf b c)
  have hv1 := hD.1 (edgeOf a b) p1 hp1
  have hv2 := hD.1 (edgeOf a c) p2 hp2
  have hv3 := hD.1 (edgeOf b c) p3 hp3
  unfold witSurvives
  rw [Bool.and_eq_true, Bool.and_eq_true, List.any_eq_true, List.any_eq_true, List.any_eq_true]
  refine ⟨⟨⟨p1, hp1, by rw [partInfoValid_isSz2 hv1, hid1]; exact hs1⟩,
           ⟨p2, hp2, by rw [partInfoValid_isSz2 hv2, hid2]; exact hs2⟩⟩,
           ⟨p3, hp3, by rw [partInfoValid_isSz3 hv3, hid3]; exact hs3⟩⟩

-- Soundness of the pure-kernel `checkRefute` certificate checker (mutual structural recursion).
mutual
  theorem checkRefute_sound : ∀ (t : RefuteTree) (D : EdgeDom),
      checkRefute t D = true → ∀ pi : Fin 10 → Fin 51, DomSat D pi → ValidArray pi → False
    | .failTri a b c, D, hck, pi, hD, hV => by
      unfold checkRefute at hck
      have h1 := (Bool.and_eq_true _ _).mp hck
      have h11 := (Bool.and_eq_true _ _).mp h1.1
      have h111 := (Bool.and_eq_true _ _).mp h11.1
      have hab : a ≠ b := of_decide_eq_false (eq_false_of_not_eq_true h111.1)
      have hbc : b ≠ c := of_decide_eq_false (eq_false_of_not_eq_true h111.2)
      have hac : a ≠ c := of_decide_eq_false (eq_false_of_not_eq_true h11.2)
      obtain ⟨p3, hp3, _⟩ := triFilter_keeps hD hV hab hbc hac
      cases htf : triFilter D a b c with
      | nil => rw [htf] at hp3; exact List.not_mem_nil hp3
      | cons _ _ => have h2 := h1.2; rw [htf] at h2; exact Bool.noConfusion h2
    | .failWit a i, D, hck, pi, hD, hV => by
      unfold checkRefute at hck
      obtain ⟨w, hw, _, _, _⟩ := exists_survWit hD hV a i
      cases hsw : survWits D a i with
      | nil => rw [hsw] at hw; exact List.not_mem_nil hw
      | cons _ _ => rw [hsw] at hck; exact Bool.noConfusion hck
    | .tri a b c next, D, hck, pi, hD, hV => by
      unfold checkRefute at hck
      have h1 := (Bool.and_eq_true _ _).mp hck
      have h11 := (Bool.and_eq_true _ _).mp h1.1
      have h111 := (Bool.and_eq_true _ _).mp h11.1
      have hab : a ≠ b := of_decide_eq_false (eq_false_of_not_eq_true h111.1)
      have hbc : b ≠ c := of_decide_eq_false (eq_false_of_not_eq_true h111.2)
      have hac : a ≠ c := of_decide_eq_false (eq_false_of_not_eq_true h11.2)
      have hsub : ∀ p, p ∈ triFilter D a b c → p ∈ D.get (edgeOf b c) := fun p hp =>
        (List.mem_filter.mp hp).1
      have hD' := domSat_set_subset hD (edgeOf b c) (triFilter D a b c) hsub
        (triFilter_keeps hD hV hab hbc hac)
      exact checkRefute_sound next _ h1.2 pi hD' hV
    | .wit a i ec next, D, hck, pi, hD, hV => by
      unfold checkRefute at hck
      dsimp only at hck
      obtain ⟨w0, hw0, hs1, hs2, hs3⟩ := exists_survWit hD hV a i
      obtain ⟨p0, hp0, hid0⟩ := hD.2 ec
      have hv0 := hD.1 ec p0 hp0
      have hmatch : witEdgeMatch a i ec w0 p0 = true := by
        unfold witEdgeMatch
        by_cases h1 : ec = edgeOf a w0.b
        · simp only [h1, ↓reduceIte]; rw [partInfoValid_isSz2 hv0, hid0, h1]; exact hs1
        · simp only [h1, ↓reduceIte]
          by_cases h2 : ec = edgeOf a w0.c
          · simp only [h2, ↓reduceIte]; rw [partInfoValid_isSz2 hv0, hid0, h2]; exact hs2
          · simp only [h2, ↓reduceIte]
            by_cases h3 : ec = edgeOf w0.b w0.c
            · simp only [h3, ↓reduceIte]; rw [partInfoValid_isSz3 hv0, hid0, h3]; exact hs3
            · simp [h3]
      have hnd_keep : p0 ∈ (D.get ec).filter (fun p => (survWits D a i).any (fun w => witEdgeMatch a i ec w p)) :=
        List.mem_filter.mpr ⟨hp0, List.any_eq_true.mpr ⟨w0, hw0, hmatch⟩⟩
      have hD' := domSat_set_subset hD ec _ (fun p hp => (List.mem_filter.mp hp).1) ⟨p0, hnd_keep, hid0⟩
      exact checkRefute_sound next _ hck pi hD' hV
    | .branchEdge e children, D, hck, pi, hD, hV => by
      unfold checkRefute at hck
      obtain ⟨p0, hp0, hid0⟩ := hD.2 e
      exact checkEdgeBranch_sound e (D.get e) children D hck pi hD hV p0 hp0 hid0 (hD.1 e p0 hp0)
    | .branchWit a i children, D, hck, pi, hD, hV => by
      unfold checkRefute at hck
      obtain ⟨w0, hw0, hs1, hs2, hs3⟩ := exists_survWit hD hV a i
      exact checkWitBranch_sound a i (survWits D a i) children D hck pi hD hV w0 hw0 hs1 hs2 hs3

  theorem checkEdgeBranch_sound : ∀ (e : Fin 10) (ps : List PartInfo) (ts : List RefuteTree) (D : EdgeDom),
      checkEdgeBranch e ps ts D = true →
      ∀ pi : Fin 10 → Fin 51, DomSat D pi → ValidArray pi →
      ∀ p0 : PartInfo, p0 ∈ ps → p0.id = pi e → partInfoValid p0 = true → False
    | _, [], [], _, _, _, _, _, _, hmem, _, _ => List.not_mem_nil hmem
    | e, p :: ps', t :: ts', D, hbr, pi, hD, hV, p0, hmem, hid0, hv0 => by
      unfold checkEdgeBranch at hbr
      have ⟨ht, hrest⟩ := (Bool.and_eq_true _ _).mp hbr
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · have hD' : DomSat (D.set e [p0]) pi := by
          refine ⟨fun e' p' hp' => ?_, fun e' => ?_⟩
          · by_cases he : e' = e
            · subst he; rw [EdgeDom.get_set_same, List.mem_singleton] at hp'; subst hp'; exact hv0
            · rw [EdgeDom.get_set_other D e e' [p0] (Ne.symm he)] at hp'; exact hD.1 e' p' hp'
          · by_cases he : e' = e
            · subst he; rw [EdgeDom.get_set_same]; exact ⟨p0, List.mem_cons_self, hid0⟩
            · rw [EdgeDom.get_set_other D e e' [p0] (Ne.symm he)]; exact hD.2 e'
        exact checkRefute_sound t (D.set e [p0]) ht pi hD' hV
      · exact checkEdgeBranch_sound e ps' ts' D hrest pi hD hV p0 htail hid0 hv0
    | _, [], _ :: _, _, hbr, _, _, _, _, _, _, _ => by unfold checkEdgeBranch at hbr; exact Bool.noConfusion hbr
    | _, _ :: _, [], _, hbr, _, _, _, _, _, _, _ => by unfold checkEdgeBranch at hbr; exact Bool.noConfusion hbr

  theorem checkWitBranch_sound : ∀ (a i : Fin 5) (ws : List WitOpt) (ts : List RefuteTree) (D : EdgeDom),
      checkWitBranch a i ws ts D = true →
      ∀ pi : Fin 10 → Fin 51, DomSat D pi → ValidArray pi →
      ∀ w0 : WitOpt, w0 ∈ ws →
        isSz2 (pi (edgeOf a w0.b)) i w0.u = true →
        isSz2 (pi (edgeOf a w0.c)) i w0.v = true →
        isSz3 (pi (edgeOf w0.b w0.c)) i w0.u w0.v = true → False
    | _, _, [], [], _, _, _, _, _, _, hmem, _, _, _ => List.not_mem_nil hmem
    | a, i, w :: ws', t :: ts', D, hbr, pi, hD, hV, w0, hmem, hs1, hs2, hs3 => by
      unfold checkWitBranch at hbr
      dsimp only at hbr
      have ⟨ht, hrest⟩ := (Bool.and_eq_true _ _).mp hbr
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · let e1 := edgeOf a w0.b
        let e2 := edgeOf a w0.c
        let e3 := edgeOf w0.b w0.c
        obtain ⟨p1, hp1, hid1⟩ := hD.2 e1
        have hD1 := domSat_set_subset hD e1 ((D.get e1).filter (fun p => p.isSz2 i w0.u))
          (fun p hp => (List.mem_filter.mp hp).1)
          ⟨p1, List.mem_filter.mpr ⟨hp1, by rw [partInfoValid_isSz2 (hD.1 e1 p1 hp1), hid1]; exact hs1⟩, hid1⟩
        let D1 := D.set e1 ((D.get e1).filter (fun p => p.isSz2 i w0.u))
        obtain ⟨p2, hp2, hid2⟩ := hD1.2 e2
        have hD2 := domSat_set_subset hD1 e2 ((D1.get e2).filter (fun p => p.isSz2 i w0.v))
          (fun p hp => (List.mem_filter.mp hp).1)
          ⟨p2, List.mem_filter.mpr ⟨hp2, by rw [partInfoValid_isSz2 (hD1.1 e2 p2 hp2), hid2]; exact hs2⟩, hid2⟩
        let D2 := D1.set e2 ((D1.get e2).filter (fun p => p.isSz2 i w0.v))
        obtain ⟨p3, hp3, hid3⟩ := hD2.2 e3
        have hD3 := domSat_set_subset hD2 e3 ((D2.get e3).filter (fun p => p.isSz3 i w0.u w0.v))
          (fun p hp => (List.mem_filter.mp hp).1)
          ⟨p3, List.mem_filter.mpr ⟨hp3, by rw [partInfoValid_isSz3 (hD2.1 e3 p3 hp3), hid3]; exact hs3⟩, hid3⟩
        exact checkRefute_sound t _ ht pi hD3 hV
      · exact checkWitBranch_sound a i ws' ts' D hrest pi hD hV w0 htail hs1 hs2 hs3
    | _, _, [], _ :: _, _, hbr, _, _, _, _, _, _, _, _ => by unfold checkWitBranch at hbr; exact Bool.noConfusion hbr
    | _, _, _ :: _, [], _, hbr, _, _, _, _, _, _, _, _ => by unfold checkWitBranch at hbr; exact Bool.noConfusion hbr
end


/-! ## Section 4B: Partition Completeness & WLOG Relabelling (`no_valid_array`) -/

def IsNontrivialEquiv (R : Fin 5 → Fin 5 → Bool) : Prop :=
  (∀ i, R i i = true) ∧
  (∀ i j, R i j = R j i) ∧
  (∀ i j k, R i j = true → R j k = true → R i k = true) ∧
  (∃ i j, R i j = false)

def canonRep (R : Fin 5 → Fin 5 → Bool) (i : Fin 5) : Fin 5 :=
  if R i ⟨0, by decide⟩ then ⟨0, by decide⟩
  else if R i ⟨1, by decide⟩ then ⟨1, by decide⟩
  else if R i ⟨2, by decide⟩ then ⟨2, by decide⟩
  else if R i ⟨3, by decide⟩ then ⟨3, by decide⟩
  else ⟨4, by decide⟩

theorem canonRep_spec {R : Fin 5 → Fin 5 → Bool} (hR : IsNontrivialEquiv R) :
    (∀ i j, R i j = decide (canonRep R i = canonRep R j)) ∧
    (∀ i : Fin 5, (canonRep R i).val ≤ i.val) ∧
    (∀ i : Fin 5, canonRep R (canonRep R i) = canonRep R i) ∧
    (∃ i : Fin 5, canonRep R i ≠ ⟨0, by decide⟩) := by
  have hmem : ∀ i : Fin 5, R i (canonRep R i) = true ∧
      ∀ j : Fin 5, R i j = true → (canonRep R i).val ≤ j.val := by
    intro i
    unfold canonRep
    cases h0 : R i ⟨0, by decide⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h1 : R i ⟨1, by decide⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h2 : R i ⟨2, by decide⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases h3 : R i ⟨3, by decide⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hi4 : i = ⟨4, by decide⟩ := by
              rcases i with ⟨iv, hiv⟩
              match iv with
              | 0 => have := hR.1 ⟨0, by decide⟩; rw [h0] at this; exact Bool.noConfusion this
              | 1 => have := hR.1 ⟨1, by decide⟩; rw [h1] at this; exact Bool.noConfusion this
              | 2 => have := hR.1 ⟨2, by decide⟩; rw [h2] at this; exact Bool.noConfusion this
              | 3 => have := hR.1 ⟨3, by decide⟩; rw [h3] at this; exact Bool.noConfusion this
              | 4 => rfl
            refine ⟨by rw [hi4]; exact hR.1 _, fun j hj => ?_⟩
            rcases j with ⟨jv, hjv⟩
            match jv with
            | 0 => rw [h0] at hj; exact Bool.noConfusion hj
            | 1 => rw [h1] at hj; exact Bool.noConfusion hj
            | 2 => rw [h2] at hj; exact Bool.noConfusion hj
            | 3 => rw [h3] at hj; exact Bool.noConfusion hj
            | 4 => exact Nat.le_refl 4
          · simp only [↓reduceIte]
            refine ⟨h3, fun j hj => ?_⟩
            rcases j with ⟨jv, hjv⟩
            match jv with
            | 0 => rw [h0] at hj; exact Bool.noConfusion hj
            | 1 => rw [h1] at hj; exact Bool.noConfusion hj
            | 2 => rw [h2] at hj; exact Bool.noConfusion hj
            | 3 | 4 => dsimp only; omega
        · simp only [↓reduceIte]
          refine ⟨h2, fun j hj => ?_⟩
          rcases j with ⟨jv, hjv⟩
          match jv with
          | 0 => rw [h0] at hj; exact Bool.noConfusion hj
          | 1 => rw [h1] at hj; exact Bool.noConfusion hj
          | 2 | 3 | 4 => dsimp only; omega
      · simp only [↓reduceIte]
        refine ⟨h1, fun j hj => ?_⟩
        rcases j with ⟨jv, hjv⟩
        match jv with
        | 0 => rw [h0] at hj; exact Bool.noConfusion hj
        | 1 | 2 | 3 | 4 => dsimp only; omega
    · simp only [↓reduceIte]
      exact ⟨h0, fun _ _ => Nat.zero_le _⟩
  have hle : ∀ i : Fin 5, (canonRep R i).val ≤ i.val := fun i => (hmem i).2 i (hR.1 i)
  have heq_iff : ∀ i j : Fin 5, R i j = true ↔ canonRep R i = canonRep R j := by
    intro i j
    constructor
    · intro hij
      have h1 : R i (canonRep R j) = true := hR.2.2.1 i j (canonRep R j) hij (hmem j).1
      have h2 : R j (canonRep R i) = true := hR.2.2.1 j i (canonRep R i) (by rw [hR.2.1]; exact hij) (hmem i).1
      have hle1 := (hmem i).2 (canonRep R j) h1
      have hle2 := (hmem j).2 (canonRep R i) h2
      exact Fin.ext (by omega)
    · intro heq
      have h1 := (hmem i).1
      have h2 := (hmem j).1
      rw [heq] at h1
      rw [hR.2.1] at h2
      exact hR.2.2.1 i (canonRep R j) j h1 h2
  have hbool : ∀ i j : Fin 5, R i j = decide (canonRep R i = canonRep R j) := by
    intro i j
    cases h : R i j
    · symm; apply decide_eq_false; intro heq
      have := (heq_iff i j).mpr heq; rw [h] at this; exact Bool.noConfusion this
    · exact (decide_eq_true ((heq_iff i j).mp h)).symm
  have hidem : ∀ i : Fin 5, canonRep R (canonRep R i) = canonRep R i := by
    intro i
    have h1 := (heq_iff i (canonRep R i)).mp (hmem i).1
    exact h1.symm
  have hnontriv : ∃ i : Fin 5, canonRep R i ≠ ⟨0, by decide⟩ := by
    obtain ⟨i, j, hfalse⟩ := hR.2.2.2
    by_cases hi : canonRep R i = ⟨0, by decide⟩
    · refine ⟨j, fun hj => ?_⟩
      have := (heq_iff i j).mpr (by rw [hi, hj])
      rw [hfalse] at this; exact Bool.noConfusion this
    · exact ⟨i, hi⟩
  exact ⟨hbool, hle, hidem, hnontriv⟩

def rgsFun (r1 : Fin 2) (r2 : Fin 3) (r3 : Fin 4) (r4 : Fin 5) : Fin 5 → Fin 5 :=
  fun i =>
    match i.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨r1.val, by omega⟩
    | 2 => ⟨r2.val, by omega⟩
    | 3 => ⟨r3.val, by omega⟩
    | _ => r4

def isCanonRGS (f : Fin 5 → Fin 5) : Bool :=
  (List.finRange 5).all (fun i => decide (f (f i) = f i)) &&
  (List.finRange 5).any (fun i => !decide (f i = ⟨0, by decide⟩))

theorem rgs_in_partRep :
    (List.finRange 2).all (fun r1 =>
      (List.finRange 3).all (fun r2 =>
        (List.finRange 4).all (fun r3 =>
          (List.finRange 5).all (fun r4 =>
            let f := rgsFun r1 r2 r3 r4
            !isCanonRGS f || (List.finRange 51).any (fun pid =>
              (List.finRange 5).all (fun i => decide (partRep pid i = f i))))))) = true := by
  decide

def findPartId (R : Fin 5 → Fin 5 → Bool) : Fin 51 :=
  match (List.finRange 51).find? (fun pid =>
    (List.finRange 5).all (fun i => (List.finRange 5).all (fun j => partEq pid i j == R i j))) with
  | none => ⟨0, by decide⟩
  | some pid => pid

theorem findPartId_spec {R : Fin 5 → Fin 5 → Bool} (hR : IsNontrivialEquiv R) :
    ∀ i j : Fin 5, partEq (findPartId R) i j = R i j := by
  obtain ⟨hbool, hle, hidem, ⟨i0, hi0⟩⟩ := canonRep_spec hR
  let r1 : Fin 2 := ⟨(canonRep R ⟨1, by decide⟩).val, by have h := hle ⟨1, by decide⟩; dsimp only at h; omega⟩
  let r2 : Fin 3 := ⟨(canonRep R ⟨2, by decide⟩).val, by have h := hle ⟨2, by decide⟩; dsimp only at h; omega⟩
  let r3 : Fin 4 := ⟨(canonRep R ⟨3, by decide⟩).val, by have h := hle ⟨3, by decide⟩; dsimp only at h; omega⟩
  let r4 : Fin 5 := canonRep R ⟨4, by decide⟩
  have hfeq : ∀ i : Fin 5, rgsFun r1 r2 r3 r4 i = canonRep R i := by
    intro i; rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 =>
      have h0 : (canonRep R ⟨0, by decide⟩).val ≤ 0 := hle ⟨0, by decide⟩
      exact Fin.ext (show (0 : Nat) = (canonRep R ⟨0, by decide⟩).val by omega)
    | 1 => exact Fin.ext rfl
    | 2 => exact Fin.ext rfl
    | 3 => exact Fin.ext rfl
    | 4 => rfl
  have hcanon : isCanonRGS (rgsFun r1 r2 r3 r4) = true := by
    unfold isCanonRGS
    rw [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    refine ⟨fun i _ => decide_eq_true (by rw [hfeq, hfeq, hidem]),
            ⟨i0, List.mem_finRange i0, by rw [hfeq, decide_eq_false hi0]; rfl⟩⟩
  have hall := List.all_eq_true.mp
    (List.all_eq_true.mp
      (List.all_eq_true.mp
        (List.all_eq_true.mp rgs_in_partRep r1 (List.mem_finRange r1))
        r2 (List.mem_finRange r2))
      r3 (List.mem_finRange r3))
    r4 (List.mem_finRange r4)
  dsimp only at hall
  rw [hcanon] at hall
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true] at hall
  obtain ⟨pid0, _, hpid0⟩ := hall
  have hpid0_eq : ∀ i j : Fin 5, partEq pid0 i j = R i j := by
    intro i j
    have hi : partRep pid0 i = canonRep R i := by
      rw [← hfeq i]; exact of_decide_eq_true (List.all_eq_true.mp hpid0 i (List.mem_finRange i))
    have hj : partRep pid0 j = canonRep R j := by
      rw [← hfeq j]; exact of_decide_eq_true (List.all_eq_true.mp hpid0 j (List.mem_finRange j))
    rw [hbool i j]; unfold partEq; rw [hi, hj]
  -- Now findPartId R must find some matching pid!
  intro i j
  unfold findPartId
  cases hf : (List.finRange 51).find? (fun pid =>
      (List.finRange 5).all (fun i => (List.finRange 5).all (fun j => partEq pid i j == R i j))) with
  | none =>
    exfalso
    have hno := List.find?_eq_none.mp hf pid0 (List.mem_finRange pid0)
    have hok : (List.finRange 5).all (fun i => (List.finRange 5).all (fun j => partEq pid0 i j == R i j)) = true := by
      rw [List.all_eq_true]; intro x _; rw [List.all_eq_true]; intro y _; simp [hpid0_eq x y]
    exact hno hok
  | some pid =>
    have hfs := List.find?_some hf
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hfs i (List.mem_finRange i)) j (List.mem_finRange j)
    exact beq_iff_eq.mp h1

def edgeVerts (e : Fin 10) : Fin 5 × Fin 5 :=
  match e.val with
  | 0 => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 1 => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | 2 => (⟨0, by decide⟩, ⟨3, by decide⟩)
  | 3 => (⟨0, by decide⟩, ⟨4, by decide⟩)
  | 4 => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | 5 => (⟨1, by decide⟩, ⟨3, by decide⟩)
  | 6 => (⟨1, by decide⟩, ⟨4, by decide⟩)
  | 7 => (⟨2, by decide⟩, ⟨3, by decide⟩)
  | 8 => (⟨2, by decide⟩, ⟨4, by decide⟩)
  | _ => (⟨3, by decide⟩, ⟨4, by decide⟩)

theorem edgeVerts_edgeOf (a b : Fin 5) (h : a ≠ b) :
    let p := edgeVerts (edgeOf a b)
    (p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a) := by
  revert a b h; decide

theorem edgeVerts_ne (e : Fin 10) : (edgeVerts e).1 ≠ (edgeVerts e).2 := by
  revert e; decide

/-- Construct a permutation of `Fin 5` fixing `0` and sending `1 ↦ x`, `2 ↦ y`. -/
def perm0 (x y : Fin 5) : Fin 5 → Fin 5 :=
  let rem := (List.finRange 5).filter (fun z => !decide (z = ⟨0, by decide⟩) && !decide (z = x) && !decide (z = y))
  fun i =>
    match i.val with
    | 0 => ⟨0, by decide⟩
    | 1 => x
    | 2 => y
    | 3 => rem.getD 0 ⟨0, by decide⟩
    | _ => rem.getD 1 ⟨0, by decide⟩

theorem perm0_spec (x y : Fin 5) (hx : x ≠ ⟨0, by decide⟩) (hy : y ≠ ⟨0, by decide⟩) (hxy : x ≠ y) :
    perm0 x y ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
    perm0 x y ⟨1, by decide⟩ = x ∧
    perm0 x y ⟨2, by decide⟩ = y ∧
    (∀ a b : Fin 5, perm0 x y a = perm0 x y b → a = b) ∧
    (∀ b : Fin 5, ∃ a : Fin 5, perm0 x y a = b) := by
  revert x y hx hy hxy; decide

theorem partEq_isNontrivialEquiv (pid : Fin 51) : IsNontrivialEquiv (partEq pid) := by
  refine ⟨fun i => by unfold partEq; simp,
          fun i j => by unfold partEq; by_cases h : partRep pid i = partRep pid j <;> simp [h, eq_comm],
          fun i j k h1 h2 => by
            unfold partEq at h1 h2 ⊢
            exact decide_eq_true (Eq.trans (of_decide_eq_true h1) (of_decide_eq_true h2)), ?_⟩
  have hex : ∀ p : Fin 51, ∃ i j : Fin 5, partEq p i j = false := by decide
  exact hex pid

theorem isSz2_of_partEq_congr {p1 p2 : Fin 51} {i u : Fin 5}
    (σ : Fin 5 → Fin 5) (hbij : (∀ a b, σ a = σ b → a = b) ∧ (∀ b, ∃ a, σ a = b))
    (hcongr : ∀ x y : Fin 5, partEq p1 x y = partEq p2 (σ x) (σ y)) :
    isSz2 p1 i u = isSz2 p2 (σ i) (σ u) := by
  unfold isSz2
  have h1 : decide (u = i) = decide (σ u = σ i) := by
    by_cases h : u = i
    · subst h; simp
    · have hne : σ u ≠ σ i := fun heq => h (hbij.1 u i heq)
      simp [h, hne]
  rw [h1, hcongr i u]
  congr 1
  cases ha : (List.finRange 5).all (fun x => !partEq p1 i x || decide (x = i) || decide (x = u))
  · symm
    cases hb : (List.finRange 5).all (fun y => !partEq p2 (σ i) y || decide (y = σ i) || decide (y = σ u))
    · rfl
    · exfalso
      have hall1 : (List.finRange 5).all (fun x => !partEq p1 i x || decide (x = i) || decide (x = u)) = true := by
        rw [List.all_eq_true]; intro x _
        have hy := List.all_eq_true.mp hb (σ x) (List.mem_finRange (σ x))
        rw [← hcongr i x] at hy
        rcases (Bool.or_eq_true _ _).mp hy with hA | hB
        · rcases (Bool.or_eq_true _ _).mp hA with hA1 | hA2
          · simp [hA1]
          · simp [hbij.1 x i (of_decide_eq_true hA2)]
        · simp [hbij.1 x u (of_decide_eq_true hB)]
      rw [ha] at hall1; exact Bool.noConfusion hall1
  · symm; rw [List.all_eq_true]; intro y _
    obtain ⟨x, rfl⟩ := hbij.2 y
    have hx := List.all_eq_true.mp ha x (List.mem_finRange x)
    rw [hcongr i x] at hx
    rcases (Bool.or_eq_true _ _).mp hx with hA | hB
    · rcases (Bool.or_eq_true _ _).mp hA with hA1 | hA2
      · simp [hA1]
      · simp [of_decide_eq_true hA2]
    · simp [of_decide_eq_true hB]

theorem isSz3_of_partEq_congr {p1 p2 : Fin 51} {i u v : Fin 5}
    (σ : Fin 5 → Fin 5) (hbij : (∀ a b, σ a = σ b → a = b) ∧ (∀ b, ∃ a, σ a = b))
    (hcongr : ∀ x y : Fin 5, partEq p1 x y = partEq p2 (σ x) (σ y)) :
    isSz3 p1 i u v = isSz3 p2 (σ i) (σ u) (σ v) := by
  unfold isSz3
  have h1 : decide (u = i) = decide (σ u = σ i) := by
    by_cases h : u = i
    · subst h; simp
    · have hne : σ u ≠ σ i := fun heq => h (hbij.1 u i heq); simp [h, hne]
  have h2 : decide (v = i) = decide (σ v = σ i) := by
    by_cases h : v = i
    · subst h; simp
    · have hne : σ v ≠ σ i := fun heq => h (hbij.1 v i heq); simp [h, hne]
  have h3 : decide (u = v) = decide (σ u = σ v) := by
    by_cases h : u = v
    · subst h; simp
    · have hne : σ u ≠ σ v := fun heq => h (hbij.1 u v heq); simp [h, hne]
  rw [h1, h2, h3, hcongr i u, hcongr i v]
  congr 1
  cases ha : (List.finRange 5).all (fun x => decide (x = u) || decide (x = v) || partEq p1 i x)
  · symm
    cases hb : (List.finRange 5).all (fun y => decide (y = σ u) || decide (y = σ v) || partEq p2 (σ i) y)
    · rfl
    · exfalso
      have hall1 : (List.finRange 5).all (fun x => decide (x = u) || decide (x = v) || partEq p1 i x) = true := by
        rw [List.all_eq_true]; intro x _
        have hy := List.all_eq_true.mp hb (σ x) (List.mem_finRange (σ x))
        rw [← hcongr i x] at hy
        rcases (Bool.or_eq_true _ _).mp hy with hA | hB
        · rcases (Bool.or_eq_true _ _).mp hA with hA1 | hA2
          · simp [hbij.1 x u (of_decide_eq_true hA1)]
          · simp [hbij.1 x v (of_decide_eq_true hA2)]
        · simp [hB]
      rw [ha] at hall1; exact Bool.noConfusion hall1
  · symm; rw [List.all_eq_true]; intro y _
    obtain ⟨x, rfl⟩ := hbij.2 y
    have hx := List.all_eq_true.mp ha x (List.mem_finRange x)
    rw [hcongr i x] at hx
    rcases (Bool.or_eq_true _ _).mp hx with hA | hB
    · rcases (Bool.or_eq_true _ _).mp hA with hA1 | hA2
      · simp [of_decide_eq_true hA1]
      · simp [of_decide_eq_true hA2]
    · simp [hB]

/-- No `w = 5` partition array can satisfy Transitivity + Witness Rule. -/
theorem no_valid_array (pi : Fin 10 → Fin 51) (hV : ValidArray pi) : False := by
  obtain ⟨b0, c0, u0, v0, hbc0, hb0, hc0, hu0, hv0, huv0, hs01, hs02, hs12⟩ :=
    hV.2 ⟨0, by decide⟩ ⟨0, by decide⟩
  have hbc_ne : b0 ≠ c0 := fun h => by subst h; omega
  let σW := perm0 b0 c0
  let σJ := perm0 u0 v0
  obtain ⟨hW0, hW1, hW2, hWinj, hWsurj⟩ := perm0_spec b0 c0 hb0 hc0 hbc_ne
  obtain ⟨hJ0, hJ1, hJ2, hJinj, hJsurj⟩ := perm0_spec u0 v0 hu0 hv0 huv0
  -- Relabelled partition array pi'
  let R' : Fin 10 → Fin 5 → Fin 5 → Bool := fun e x y =>
    partEq (pi (edgeOf (σW (edgeVerts e).1) (σW (edgeVerts e).2))) (σJ x) (σJ y)
  have hR'_equiv : ∀ e : Fin 10, IsNontrivialEquiv (R' e) := by
    intro e
    have hpe := partEq_isNontrivialEquiv (pi (edgeOf (σW (edgeVerts e).1) (σW (edgeVerts e).2)))
    refine ⟨fun x => hpe.1 (σJ x), fun x y => hpe.2.1 (σJ x) (σJ y),
            fun x y z h1 h2 => hpe.2.2.1 (σJ x) (σJ y) (σJ z) h1 h2, ?_⟩
    obtain ⟨y1, y2, hfalse⟩ := hpe.2.2.2
    obtain ⟨x1, rfl⟩ := hJsurj y1
    obtain ⟨x2, rfl⟩ := hJsurj y2
    exact ⟨x1, x2, hfalse⟩
  let pi' : Fin 10 → Fin 51 := fun e => findPartId (R' e)
  have hpi'_eq : ∀ a b x y : Fin 5, a ≠ b →
      partEq (pi' (edgeOf a b)) x y = partEq (pi (edgeOf (σW a) (σW b))) (σJ x) (σJ y) := by
    intro a b x y hab
    rw [findPartId_spec (hR'_equiv (edgeOf a b)) x y]
    unfold R'
    rcases edgeVerts_edgeOf a b hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, edgeOf_comm]
  have hV' : ValidArray pi' := by
    refine ⟨fun a b c i l hab hbc hac h1 h2 => ?_, fun a i => ?_⟩
    · rw [hpi'_eq a b i l hab] at h1
      rw [hpi'_eq b c i l hbc] at h2
      rw [hpi'_eq a c i l hac]
      exact hV.1 (σW a) (σW b) (σW c) (σJ i) (σJ l)
        (fun h => hab (hWinj a b h)) (fun h => hbc (hWinj b c h)) (fun h => hac (hWinj a c h)) h1 h2
    · obtain ⟨b1, c1, u1, v1, hbc1, hba1, hca1, hui1, hvi1, huv1, hs1, hs2, hs3⟩ := hV.2 (σW a) (σJ i)
      obtain ⟨b, rfl⟩ := hWsurj b1
      obtain ⟨c, rfl⟩ := hWsurj c1
      obtain ⟨u, rfl⟩ := hJsurj u1
      obtain ⟨v, rfl⟩ := hJsurj v1
      have hba : b ≠ a := fun h => hba1 (by rw [h])
      have hca : c ≠ a := fun h => hca1 (by rw [h])
      have hbc_ne' : b ≠ c := fun h => by rw [h] at hbc1; omega
      have hui : u ≠ i := fun h => hui1 (by rw [h])
      have hvi : v ≠ i := fun h => hvi1 (by rw [h])
      have huv : u ≠ v := fun h => huv1 (by rw [h])
      have hs1' : isSz2 (pi' (edgeOf a b)) i u = true := by
        rw [isSz2_of_partEq_congr σJ ⟨hJinj, hJsurj⟩ (fun x y => hpi'_eq a b x y hba.symm)]; exact hs1
      have hs2' : isSz2 (pi' (edgeOf a c)) i v = true := by
        rw [isSz2_of_partEq_congr σJ ⟨hJinj, hJsurj⟩ (fun x y => hpi'_eq a c x y hca.symm)]; exact hs2
      have hs3' : isSz3 (pi' (edgeOf b c)) i u v = true := by
        rw [isSz3_of_partEq_congr σJ ⟨hJinj, hJsurj⟩ (fun x y => hpi'_eq b c x y hbc_ne')]; exact hs3
      by_cases hord : b.val < c.val
      · exact ⟨b, c, u, v, hord, hba, hca, hui, hvi, huv, hs1', hs2', hs3'⟩
      · have hord' : c.val < b.val := by
          have : b.val ≠ c.val := fun h => hbc_ne' (Fin.ext h)
          omega
        have hs3_sw : isSz3 (pi' (edgeOf c b)) i v u = true := by
          rw [edgeOf_comm c b]
          unfold isSz3 at hs3' ⊢
          have hall_sw :
              (List.finRange 5).all (fun x => decide (x = v) || decide (x = u) || partEq (pi' (edgeOf b c)) i x) =
              (List.finRange 5).all (fun x => decide (x = u) || decide (x = v) || partEq (pi' (edgeOf b c)) i x) := by
            have aux : ∀ l : List (Fin 5),
                l.all (fun x => decide (x = v) || decide (x = u) || partEq (pi' (edgeOf b c)) i x) =
                l.all (fun x => decide (x = u) || decide (x = v) || partEq (pi' (edgeOf b c)) i x) := by
              intro l; induction l with
              | nil => rfl
              | cons x r ihr => simp only [List.all_cons, ihr]; cases decide (x = u) <;> cases decide (x = v) <;> rfl
            exact aux (List.finRange 5)
          simp only [decide_eq_false hui, decide_eq_false hvi, decide_eq_false huv,
                     decide_eq_false huv.symm, Bool.not_false, Bool.true_and, hall_sw] at hs3' ⊢
          rw [Bool.and_comm (!partEq (pi' (edgeOf b c)) i v)]
          exact hs3'
        exact ⟨c, b, v, u, hord', hca, hba, hvi, hui, huv.symm, hs2', hs1', hs3_sw⟩
  -- Check DomSat initDom pi' (without unfolding allPartInfos!)
  have hdom : DomSat initDom pi' := by
    have hvalid_all : ∀ p, p ∈ allPartInfos → partInfoValid p = true :=
      List.all_eq_true.mp allPartInfos_valid
    have hex_p : ∀ pid : Fin 51, ∃ p, p ∈ allPartInfos ∧ p.id = pid := by
      intro pid
      have h := List.all_eq_true.mp allPartInfos_complete pid (List.mem_finRange pid)
      rw [List.any_eq_true] at h
      obtain ⟨p, hp, heq⟩ := h
      exact ⟨p, hp, of_decide_eq_true heq⟩
    have he0 : (⟨0, by decide⟩ : Fin 10) = edgeOf ⟨0, by decide⟩ ⟨1, by decide⟩ := rfl
    have he1 : (⟨1, by decide⟩ : Fin 10) = edgeOf ⟨0, by decide⟩ ⟨2, by decide⟩ := rfl
    have he4 : (⟨4, by decide⟩ : Fin 10) = edgeOf ⟨1, by decide⟩ ⟨2, by decide⟩ := rfl
    have h01 : isSz2 (pi' ⟨0, by decide⟩) ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by
      rw [he0]
      rw [isSz2_of_partEq_congr σJ ⟨hJinj, hJsurj⟩ (fun x y => hpi'_eq ⟨0, by decide⟩ ⟨1, by decide⟩ x y (by decide))]
      dsimp only [σW, σJ]; rw [hW0, hW1, hJ0, hJ1]; exact hs01
    have h02 : isSz2 (pi' ⟨1, by decide⟩) ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by
      rw [he1]
      rw [isSz2_of_partEq_congr σJ ⟨hJinj, hJsurj⟩ (fun x y => hpi'_eq ⟨0, by decide⟩ ⟨2, by decide⟩ x y (by decide))]
      dsimp only [σW, σJ]; rw [hW0, hW2, hJ0, hJ2]; exact hs02
    have h12 : isSz3 (pi' ⟨4, by decide⟩) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ = true := by
      rw [he4]
      rw [isSz3_of_partEq_congr σJ ⟨hJinj, hJsurj⟩ (fun x y => hpi'_eq ⟨1, by decide⟩ ⟨2, by decide⟩ x y (by decide))]
      dsimp only [σW, σJ]; rw [hW1, hW2, hJ0, hJ1, hJ2]; exact hs12
    have hget0 : initDom.get ⟨0, by decide⟩ = allPartInfos.filter (fun p => p.isSz2 ⟨0, by decide⟩ ⟨1, by decide⟩) := rfl
    have hget1 : initDom.get ⟨1, by decide⟩ = allPartInfos.filter (fun p => p.isSz2 ⟨0, by decide⟩ ⟨2, by decide⟩) := rfl
    have hget4 : initDom.get ⟨4, by decide⟩ = allPartInfos.filter (fun p => p.isSz3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) := rfl
    have hget_other : ∀ e : Fin 10, e.val ≠ 0 → e.val ≠ 1 → e.val ≠ 4 → initDom.get e = allPartInfos := by
      intro ⟨ev, hev⟩ h0 h1 h4
      match ev with
      | 0 => exact absurd rfl h0
      | 1 => exact absurd rfl h1
      | 4 => exact absurd rfl h4
      | 2 | 3 | 5 | 6 | 7 | 8 | 9 => rfl
    refine ⟨fun e p hp => ?_, fun e => ?_⟩
    · by_cases he0 : e.val = 0
      · have : e = ⟨0, by decide⟩ := Fin.ext he0; rw [this, hget0] at hp; exact hvalid_all p (List.mem_filter.mp hp).1
      · by_cases he1 : e.val = 1
        · have : e = ⟨1, by decide⟩ := Fin.ext he1; rw [this, hget1] at hp; exact hvalid_all p (List.mem_filter.mp hp).1
        · by_cases he4 : e.val = 4
          · have : e = ⟨4, by decide⟩ := Fin.ext he4; rw [this, hget4] at hp; exact hvalid_all p (List.mem_filter.mp hp).1
          · rw [hget_other e he0 he1 he4] at hp; exact hvalid_all p hp
    · obtain ⟨p, hp, hid⟩ := hex_p (pi' e)
      have hv := hvalid_all p hp
      by_cases he0 : e.val = 0
      · have heq : e = ⟨0, by decide⟩ := Fin.ext he0
        rw [heq, hget0]; refine ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, by rw [← heq]; exact hid⟩
        rw [partInfoValid_isSz2 hv, hid, heq]; exact h01
      · by_cases he1 : e.val = 1
        · have heq : e = ⟨1, by decide⟩ := Fin.ext he1
          rw [heq, hget1]; refine ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, by rw [← heq]; exact hid⟩
          rw [partInfoValid_isSz2 hv, hid, heq]; exact h02
        · by_cases he4 : e.val = 4
          · have heq : e = ⟨4, by decide⟩ := Fin.ext he4
            rw [heq, hget4]; refine ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, by rw [← heq]; exact hid⟩
            rw [partInfoValid_isSz3 hv, hid, heq]; exact h12
          · rw [hget_other e he0 he1 he4]; exact ⟨p, hp, hid⟩
  exact checkRefute_sound w5Refutation initDom w5_refuted pi' hdom hV'

/-! ## Section 5: Hyperplane Complement Analysis (`w ≤ 4`, `w = 5`) and `cogirth_ge_six_of_inS5` -/

def basis5 : Subset 8 := fun i => decide (i.val < 5)

def r8LowB1 (k : Fin 5) : Fin 8 :=
  match k.val with | 2 => ⟨5, by decide⟩ | 3 => ⟨5, by decide⟩ | _ => ⟨6, by decide⟩

def r8LowB2 (k : Fin 5) : Fin 8 :=
  match k.val with | 2 => ⟨6, by decide⟩ | 3 => ⟨7, by decide⟩ | _ => ⟨7, by decide⟩

def r8LowZ (k : Fin 5) : Fin 8 :=
  match k.val with | 2 => ⟨7, by decide⟩ | 3 => ⟨6, by decide⟩ | _ => ⟨5, by decide⟩

def r8LowU1 (k : Fin 5) : Fin 5 :=
  match k.val with | 2 => ⟨4, by decide⟩ | 3 => ⟨4, by decide⟩ | _ => ⟨3, by decide⟩

def r8LowU2 (k : Fin 5) : Fin 5 :=
  match k.val with | 2 => ⟨3, by decide⟩ | 3 => ⟨2, by decide⟩ | _ => ⟨2, by decide⟩

/-- Finite `R_8` witness properties for high-incidence basis elements `k ∈ {0, 1}`. -/
theorem r8_high_props (k : Fin 5) (hk : k.val < 2) :
    let kf : Fin 8 := ⟨k.val, by omega⟩
    let b1 : Fin 8 := ⟨5, by decide⟩
    let b2 : Fin 8 := ⟨6, by decide⟩
    let b3 : Fin 8 := ⟨7, by decide⟩
    let u1 : Fin 5 := ⟨4, by decide⟩
    let u2 : Fin 5 := ⟨3, by decide⟩
    let u3 : Fin 5 := ⟨2, by decide⟩
    R8Matroid.rk (ins b1 (erase basis5 kf)) = 5 ∧
    R8Matroid.rk (ins b2 (erase basis5 kf)) = 5 ∧
    R8Matroid.rk (ins b3 (erase basis5 kf)) = 5 ∧
    (∀ l : Fin 5, l ≠ k →
      (R8Matroid.rk (ins b1 (erase basis5 ⟨l.val, by omega⟩)) = 5 ↔ l ≠ u1) ∧
      (R8Matroid.rk (ins b2 (erase basis5 ⟨l.val, by omega⟩)) = 5 ↔ l ≠ u2) ∧
      (R8Matroid.rk (ins b3 (erase basis5 ⟨l.val, by omega⟩)) = 5 ↔ l ≠ u3) ∧
      (R8Matroid.rk (ins b1 (ins b2 (erase (erase basis5 kf) ⟨l.val, by omega⟩))) = 5 ↔ l = u1 ∨ l = u2) ∧
      (R8Matroid.rk (ins b1 (ins b3 (erase (erase basis5 kf) ⟨l.val, by omega⟩))) = 5 ↔ l = u1 ∨ l = u3) ∧
      (R8Matroid.rk (ins b2 (ins b3 (erase (erase basis5 kf) ⟨l.val, by omega⟩))) = 5 ↔ l = u2 ∨ l = u3)) := by
  revert k hk; decide

/-- Finite `R_8` witness properties for low-incidence basis elements `k ∈ {2, 3, 4}`. -/
theorem r8_low_props (k : Fin 5) (hk : 2 ≤ k.val) :
    let kf : Fin 8 := ⟨k.val, by omega⟩
    let b1 := r8LowB1 k
    let b2 := r8LowB2 k
    let z := r8LowZ k
    let u1 := r8LowU1 k
    let u2 := r8LowU2 k
    b1 ≠ b2 ∧ 5 ≤ b1.val ∧ 5 ≤ b2.val ∧ 5 ≤ z.val ∧
    u1 ≠ k ∧ u2 ≠ k ∧ u1 ≠ u2 ∧
    R8Matroid.rk (ins b1 (erase basis5 kf)) = 5 ∧
    R8Matroid.rk (ins b2 (erase basis5 kf)) = 5 ∧
    (∀ l : Fin 5, l ≠ k →
      (R8Matroid.rk (ins b1 (erase basis5 ⟨l.val, by omega⟩)) = 5 ↔ l ≠ u1) ∧
      (R8Matroid.rk (ins b2 (erase basis5 ⟨l.val, by omega⟩)) = 5 ↔ l ≠ u2) ∧
      (R8Matroid.rk (ins b1 (ins b2 (erase (erase basis5 kf) ⟨l.val, by omega⟩))) = 5 ↔ l = u1 ∨ l = u2)) ∧
    R8Matroid.rk (ins z (erase basis5 kf)) = 4 ∧
    (∀ x : Fin 8, ins z (erase basis5 kf) x = true →
      R8Matroid.rk (erase (ins z (erase basis5 kf)) x) = 4) := by
  revert k hk; decide

theorem imgSubset_ins {m n : Nat} (f : Fin m → Fin n) (a : Fin m) (A : Subset m) :
    imgSubset f (ins a A) = ins (f a) (imgSubset f A) := by
  apply subset_ext; intro y; unfold imgSubset ins
  cases h : decide (y = f a)
  · simp only [Bool.false_or]
    have aux : ∀ l : List (Fin m),
        l.any (fun x => (decide (x = a) || A x) && decide (f x = y)) =
        l.any (fun x => A x && decide (f x = y)) := by
      intro l; induction l with
      | nil => rfl
      | cons x r ih =>
        simp only [List.any_cons, ih]
        by_cases hxa : x = a
        · subst hxa; have hne : f x ≠ y := fun heq => by subst heq; simp at h
          simp [hne]
        · simp [hxa]
    exact aux (List.finRange m)
  · simp only [Bool.true_or]
    have hy : y = f a := of_decide_eq_true h
    subst hy
    rw [List.any_eq_true]
    exact ⟨a, List.mem_finRange a, by simp⟩

theorem imgSubset_erase_of_inj {m n : Nat} {f : Fin m → Fin n}
    (hinj : ∀ i j : Fin m, f i = f j → i = j) (A : Subset m) (a : Fin m) :
    imgSubset f (erase A a) = erase (imgSubset f A) (f a) := by
  apply subset_ext; intro y; unfold imgSubset erase
  by_cases hy : y = f a
  · subst hy
    simp only [decide_true, Bool.not_true, Bool.and_false]
    rw [List.any_eq_false]
    intro x _
    by_cases hxa : x = a
    · subst hxa; simp
    · have hne : f x ≠ f a := fun heq => hxa (hinj x a heq); simp [hxa, hne]
  · simp only [decide_eq_false hy, Bool.not_false, Bool.and_true]
    have aux : ∀ l : List (Fin m),
        l.any (fun x => (A x && !decide (x = a)) && decide (f x = y)) =
        l.any (fun x => A x && decide (f x = y)) := by
      intro l; induction l with
      | nil => rfl
      | cons x r ih =>
        simp only [List.any_cons, ih]
        by_cases hxa : x = a
        · subst hxa; simp [Ne.symm hy]
        · simp [hxa]
    exact aux (List.finRange m)

theorem card_imgSubset_of_inj {m n : Nat} {f : Fin m → Fin n}
    (hinj : ∀ i j : Fin m, f i = f j → i = j) (A : Subset m) :
    card (imgSubset f A) = card A := by
  cases m with
  | zero =>
    have h0 : imgSubset f A = emptySet := by
      apply subset_ext; intro y; rfl
    rw [h0, card_empty]; rfl
  | succ m' =>
    unfold card
    rw [countP_eq_length_filter, countP_eq_length_filter]
    apply length_eq_of_nodup_bij (nodup_filter (List.nodup_finRange n) _) (nodup_filter (List.nodup_finRange (m' + 1)) _)
      (fun y => match (List.finRange (m' + 1)).find? (fun x => decide (f x = y)) with
                | none => ⟨0, Nat.zero_lt_succ m'⟩
                | some x => x)
      f
    · intro y hy
      have hmy := (List.mem_filter.mp hy).2
      unfold imgSubset at hmy; rw [List.any_eq_true] at hmy
      obtain ⟨x, _, hxc⟩ := hmy
      have ⟨hAx, hfx⟩ := (Bool.and_eq_true _ _).mp hxc
      cases hf : (List.finRange (m' + 1)).find? (fun x => decide (f x = y)) with
      | none => exfalso; exact List.find?_eq_none.mp hf x (List.mem_finRange x) hfx
      | some x' =>
        have hfs := List.find?_some hf
        have heq : x' = x := hinj x' x (Eq.trans (of_decide_eq_true hfs) (of_decide_eq_true hfx).symm)
        subst heq; exact List.mem_filter.mpr ⟨List.mem_finRange x', hAx⟩
    · intro x hx
      have hAx := (List.mem_filter.mp hx).2
      refine List.mem_filter.mpr ⟨List.mem_finRange (f x), ?_⟩
      unfold imgSubset; rw [List.any_eq_true]; exact ⟨x, List.mem_finRange x, by simp [hAx]⟩
    · intro y hy
      have hmy := (List.mem_filter.mp hy).2
      unfold imgSubset at hmy; rw [List.any_eq_true] at hmy
      obtain ⟨x, _, hxc⟩ := hmy
      have hfx := ((Bool.and_eq_true _ _).mp hxc).2
      cases hf : (List.finRange (m' + 1)).find? (fun x => decide (f x = y)) with
      | none => exfalso; exact List.find?_eq_none.mp hf x (List.mem_finRange x) hfx
      | some x' =>
        have hfs := List.find?_some hf; exact of_decide_eq_true hfs
    · intro x _
      cases hf : (List.finRange (m' + 1)).find? (fun x' => decide (f x' = f x)) with
      | none => exfalso; exact List.find?_eq_none.mp hf x (List.mem_finRange x) (by simp)
      | some x' =>
        have hfs := List.find?_some hf; exact hinj x' x (of_decide_eq_true hfs)

/-- Support size `|D_{ab}(I)|` for `a, b ∈ W` relative to basis `I` of `H`. -/
def suppSize {n : Nat} (P : FinMatroid n) (I : Subset n) (a b : Fin n) : Nat :=
  card (fun x => I x && decide (P.rk (ins a (ins b (erase I x))) = 5))

theorem suppSize_comm {n : Nat} (P : FinMatroid n) (I : Subset n) (a b : Fin n) :
    suppSize P I a b = suppSize P I b a := by
  unfold suppSize
  congr 1; funext x
  have hcomm : ins a (ins b (erase I x)) = ins b (ins a (erase I x)) := by
    apply subset_ext; intro y; unfold ins
    cases decide (y = a) <;> cases decide (y = b) <;> rfl
  rw [hcomm]

/-- Witness extraction at basis `ins a I` (for hyperplane `H` with basis `I` and `a ∉ H`). -/
theorem witness_at_basis {n : Nat} {P : FinMatroid n} (hP : InS5 P)
    {H I : Subset n} (hH : IsHyperplane P H)
    (hI_ind : P.isIndep I = true) (hI_card : card I = 4) (hI_sub : sub I H)
    {a : Fin n} (haW : compl H a = true) :
    (∃ b1 b2 b3 u1 u2 u3 : Fin n,
      b1 ≠ a ∧ b2 ≠ a ∧ b3 ≠ a ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
      compl H b1 = true ∧ compl H b2 = true ∧ compl H b3 = true ∧
      I u1 = true ∧ I u2 = true ∧ I u3 = true ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧
      (∀ x : Fin n, I x = true → (P.rk (ins a (ins b1 (erase I x))) = 5 ↔ x ≠ u1)) ∧
      (∀ x : Fin n, I x = true → (P.rk (ins a (ins b2 (erase I x))) = 5 ↔ x ≠ u2)) ∧
      (∀ x : Fin n, I x = true → (P.rk (ins a (ins b3 (erase I x))) = 5 ↔ x ≠ u3)) ∧
      (∀ x : Fin n, I x = true → (P.rk (ins b1 (ins b2 (erase I x))) = 5 ↔ x = u1 ∨ x = u2)) ∧
      (∀ x : Fin n, I x = true → (P.rk (ins b1 (ins b3 (erase I x))) = 5 ↔ x = u1 ∨ x = u3)) ∧
      (∀ x : Fin n, I x = true → (P.rk (ins b2 (ins b3 (erase I x))) = 5 ↔ x = u2 ∨ x = u3))) ∨
    (∃ b1 b2 u1 u2 : Fin n, ∃ J : Subset n,
      b1 ≠ a ∧ b2 ≠ a ∧ b1 ≠ b2 ∧
      compl H b1 = true ∧ compl H b2 = true ∧
      I u1 = true ∧ I u2 = true ∧ u1 ≠ u2 ∧
      (∀ x : Fin n, I x = true → (P.rk (ins a (ins b1 (erase I x))) = 5 ↔ x ≠ u1)) ∧
      (∀ x : Fin n, I x = true → (P.rk (ins a (ins b2 (erase I x))) = 5 ↔ x ≠ u2)) ∧
      (∀ x : Fin n, I x = true → (P.rk (ins b1 (ins b2 (erase I x))) = 5 ↔ x = u1 ∨ x = u2)) ∧
      sub J H ∧ card J = 5 ∧ IsCircuit P J) := by
  have haH : H a = false := by unfold compl at haW; exact eq_false_of_not_eq_true haW
  have haI : I a = false := by
    cases h : I a
    · rfl
    · exfalso; have := hI_sub a h; rw [haH] at this; exact Bool.noConfusion this
  have hclI : cl P I = H := by
    have hcl_sub : sub (cl P I) H := by
      have h1 := cl_mono P hI_sub; rw [hH.1] at h1; exact h1
    apply subset_ext; intro x
    cases hHx : H x
    · cases hcx : cl P I x
      · rfl
      · exfalso; have := hcl_sub x hcx; rw [hHx] at this; exact Bool.noConfusion this
    · unfold cl; apply decide_eq_true
      have hle := P.rk_mono (ins x I) H (fun y hy => by
        unfold ins at hy; rcases (Bool.or_eq_true _ _).mp hy with h1 | hIy
        · rw [of_decide_eq_true h1]; exact hHx
        · exact hI_sub y hIy)
      have hge := P.rk_mono I (ins x I) (sub_ins x I)
      have hrI := (isIndep_iff P I).mp hI_ind
      have hrH := hH.2
      rw [hP.2.1] at hrH
      omega
  have ha_rk : P.rk (ins a I) = 5 := by
    have hnot : cl P I a = false := by rw [hclI]; exact haH
    unfold cl at hnot
    have hne : P.rk (ins a I) ≠ P.rk I := of_decide_eq_false hnot
    have hrI := (isIndep_iff P I).mp hI_ind
    have hle := rk_le_rank P (ins a I)
    have hge := P.rk_mono I (ins a I) (sub_ins a I)
    rw [hP.2.1] at hle
    omega
  have hB : IsBasis P (ins a I) := by
    refine ⟨(isIndep_iff P _).mpr ?_, ?_⟩
    · rw [ha_rk, card_ins_of_false haI, hI_card]
    · rw [card_ins_of_false haI, hI_card, hP.2.1]
  obtain ⟨f, hinj, hfB, hpb⟩ := hP.2.2 (ins a I) hB
  -- imgSubset f basis5 = ins a I
  have himgB : imgSubset f basis5 = ins a I := by
    have hsub : sub (imgSubset f basis5) (ins a I) := by
      intro y hy; unfold imgSubset basis5 at hy; rw [List.any_eq_true] at hy
      obtain ⟨i, _, hc⟩ := hy
      have ⟨hi, hfy⟩ := (Bool.and_eq_true _ _).mp hc
      have heq := of_decide_eq_true hfy; subst heq
      rw [hfB i]; exact hi
    have hcard_b5 : card basis5 = 5 := by decide
    have hcard : card (imgSubset f basis5) = card (ins a I) := by
      rw [card_imgSubset_of_inj hinj, hcard_b5, card_ins_of_false haI, hI_card]
    exact eq_of_sub_of_card_eq hsub hcard
  -- Find k : Fin 5 with f k = a
  have ha_mem : imgSubset f basis5 a = true := by rw [himgB]; simp [ins]
  unfold imgSubset basis5 at ha_mem
  rw [List.any_eq_true] at ha_mem
  obtain ⟨kf, _, hkc⟩ := ha_mem
  have hkf_lt : kf.val < 5 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hkc).1
  have hfk_eq : f kf = a := of_decide_eq_true ((Bool.and_eq_true _ _).mp hkc).2
  let k : Fin 5 := ⟨kf.val, hkf_lt⟩
  have hfk : f ⟨k.val, by omega⟩ = a := hfk_eq
  have himgI : imgSubset f (erase basis5 ⟨k.val, by omega⟩) = I := by
    rw [imgSubset_erase_of_inj hinj, himgB, hfk, erase_ins_of_false haI]
  have h5inj : ∀ {x y : Fin 5}, f ⟨x.val, by omega⟩ = f ⟨y.val, by omega⟩ → x = y := by
    intro x y h
    have h8 := hinj _ _ h
    exact Fin.ext (show (⟨x.val, by omega⟩ : Fin 8).val = (⟨y.val, by omega⟩ : Fin 8).val from congrArg Fin.val h8)
  -- Helper: any y with I y = true equals f l for a unique l : Fin 5, l ≠ k
  have hI_pre : ∀ y : Fin n, I y = true → ∃ l : Fin 5, l ≠ k ∧ f ⟨l.val, by omega⟩ = y := by
    intro y hy
    rw [← himgI] at hy
    unfold imgSubset erase basis5 at hy
    rw [List.any_eq_true] at hy
    obtain ⟨i, _, hic⟩ := hy
    have ⟨hi1, hfy⟩ := (Bool.and_eq_true _ _).mp hic
    have ⟨hi_lt, hi_ne⟩ := (Bool.and_eq_true _ _).mp hi1
    have hlt5 : i.val < 5 := of_decide_eq_true hi_lt
    have hne_k : (⟨i.val, hlt5⟩ : Fin 5) ≠ k := by
      intro heq
      have hval : (⟨i.val, hlt5⟩ : Fin 5).val = k.val := congrArg Fin.val heq
      have h1 : i = ⟨k.val, by omega⟩ := Fin.ext hval
      rw [h1] at hi_ne; simp at hi_ne
    exact ⟨⟨i.val, hlt5⟩, hne_k, of_decide_eq_true hfy⟩
  -- Helper: f l ∈ I when l ≠ k
  have hf_in_I : ∀ l : Fin 5, l ≠ k → I (f ⟨l.val, by omega⟩) = true := by
    intro l hlk
    rw [← himgI]; unfold imgSubset erase basis5
    rw [List.any_eq_true]
    refine ⟨⟨l.val, by omega⟩, List.mem_finRange _, ?_⟩
    have hne : (⟨l.val, by omega⟩ : Fin 8) ≠ ⟨k.val, by omega⟩ := fun h =>
      hlk (Fin.ext (show (⟨l.val, by omega⟩ : Fin 8).val = (⟨k.val, by omega⟩ : Fin 8).val from congrArg Fin.val h))
    simp [l.isLt, hne]
  -- Helper: rk of ins (f b) I = 5 implies compl H (f b) = true
  have hmemW : ∀ b : Fin 8, R8Matroid.rk (ins b (erase basis5 ⟨k.val, by omega⟩)) = 5 →
      compl H (f b) = true := by
    intro b hr5
    have hrP : P.rk (ins (f b) I) = 5 := by
      have h1 : (pullback f P).rk (ins b (erase basis5 ⟨k.val, by omega⟩)) = 5 := by rw [hpb]; exact hr5
      change P.rk (imgSubset f (ins b (erase basis5 ⟨k.val, by omega⟩))) = 5 at h1
      rw [imgSubset_ins, himgI] at h1; exact h1
    unfold compl
    cases hHfb : H (f b)
    · rfl
    · exfalso
      have hsub' : sub (ins (f b) I) H := fun y hy => by
        unfold ins at hy; rcases (Bool.or_eq_true _ _).mp hy with h1 | h2
        · rw [of_decide_eq_true h1]; exact hHfb
        · exact hI_sub y h2
      have hle := P.rk_mono _ _ hsub'
      have hrH := hH.2; rw [hP.2.1] at hrH
      omega
  -- Helper: P.rk (ins a (ins (f b) (erase I (f l)))) = R8Matroid.rk (ins b (erase basis5 l))
  have hrk_ab : ∀ (b : Fin 8) (l : Fin 5), l ≠ k →
      P.rk (ins a (ins (f b) (erase I (f ⟨l.val, by omega⟩)))) =
      R8Matroid.rk (ins b (erase basis5 ⟨l.val, by omega⟩)) := by
    intro b l hlk
    rw [← hpb]; change P.rk _ = P.rk (imgSubset f (ins b (erase basis5 ⟨l.val, by omega⟩)))
    congr 1
    rw [imgSubset_ins, imgSubset_erase_of_inj hinj, himgB]
    have hne : f ⟨l.val, by omega⟩ ≠ a := fun h => hlk (h5inj (Eq.trans h hfk.symm))
    apply subset_ext; intro y; unfold ins erase
    by_cases hya : y = a
    · simp [hya]; exact Or.inr hne.symm
    · by_cases hyb : y = f b
      · simp [hyb]
      · by_cases hyl : y = f ⟨l.val, by omega⟩
        · simp [hyl]; exact fun h => absurd h hne
        · simp [hya, hyb, hyl]
  -- Helper: P.rk (ins (f b1) (ins (f b2) (erase I (f l)))) = R8Matroid.rk (ins b1 (ins b2 (erase (erase basis5 k) l)))
  have hrk_bc : ∀ (b1 b2 : Fin 8) (l : Fin 5),
      P.rk (ins (f b1) (ins (f b2) (erase I (f ⟨l.val, by omega⟩)))) =
      R8Matroid.rk (ins b1 (ins b2 (erase (erase basis5 ⟨k.val, by omega⟩) ⟨l.val, by omega⟩))) := by
    intro b1 b2 l
    rw [← hpb]
    change P.rk _ = P.rk (imgSubset f (ins b1 (ins b2 (erase (erase basis5 ⟨k.val, by omega⟩) ⟨l.val, by omega⟩))))
    congr 1
    rw [imgSubset_ins, imgSubset_ins, imgSubset_erase_of_inj hinj, himgI]
  by_cases hk2 : k.val < 2
  · left
    obtain ⟨hr1, hr2, hr3, hall⟩ := r8_high_props k hk2
    refine ⟨f ⟨5, by decide⟩, f ⟨6, by decide⟩, f ⟨7, by decide⟩,
            f ⟨4, by decide⟩, f ⟨3, by decide⟩, f ⟨2, by decide⟩,
            ?_, ?_, ?_, ?_, ?_, ?_,
            hmemW _ hr1, hmemW _ hr2, hmemW _ hr3,
            hf_in_I ⟨4, by decide⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
            hf_in_I ⟨3, by decide⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
            hf_in_I ⟨2, by decide⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
            fun h => by have := hinj _ _ h; simp at this,
            fun h => by have := hinj _ _ h; simp at this,
            fun h => by have := hinj _ _ h; simp at this,
            ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have := hinj _ _ (Eq.trans h hfk.symm); have := congrArg Fin.val this; dsimp at this; omega
    · intro h; have := hinj _ _ (Eq.trans h hfk.symm); have := congrArg Fin.val this; dsimp at this; omega
    · intro h; have := hinj _ _ (Eq.trans h hfk.symm); have := congrArg Fin.val this; dsimp at this; omega
    · intro h; have := hinj _ _ h; simp at this
    · intro h; have := hinj _ _ h; simp at this
    · intro h; have := hinj _ _ h; simp at this
    · intro x hx; obtain ⟨l, hlk, rfl⟩ := hI_pre x hx
      rw [hrk_ab ⟨5, by decide⟩ l hlk, (hall l hlk).1]
      exact ⟨fun hne heq => hne (h5inj heq), fun hne heq => hne (by rw [heq])⟩
    · intro x hx; obtain ⟨l, hlk, rfl⟩ := hI_pre x hx
      rw [hrk_ab ⟨6, by decide⟩ l hlk, (hall l hlk).2.1]
      exact ⟨fun hne heq => hne (h5inj heq), fun hne heq => hne (by rw [heq])⟩
    · intro x hx; obtain ⟨l, hlk, rfl⟩ := hI_pre x hx
      rw [hrk_ab ⟨7, by decide⟩ l hlk, (hall l hlk).2.2.1]
      exact ⟨fun hne heq => hne (h5inj heq), fun hne heq => hne (by rw [heq])⟩
    · intro x hx; obtain ⟨l, hlk, rfl⟩ := hI_pre x hx
      rw [hrk_bc ⟨5, by decide⟩ ⟨6, by decide⟩ l, (hall l hlk).2.2.2.1]
      exact ⟨fun h => h.elim (fun e => Or.inl (by rw [e])) (fun e => Or.inr (by rw [e])),
             fun h => h.elim (fun e => Or.inl (h5inj e)) (fun e => Or.inr (h5inj e))⟩
    · intro x hx; obtain ⟨l, hlk, rfl⟩ := hI_pre x hx
      rw [hrk_bc ⟨5, by decide⟩ ⟨7, by decide⟩ l, (hall l hlk).2.2.2.2.1]
      exact ⟨fun h => h.elim (fun e => Or.inl (by rw [e])) (fun e => Or.inr (by rw [e])),
             fun h => h.elim (fun e => Or.inl (h5inj e)) (fun e => Or.inr (h5inj e))⟩
    · intro x hx; obtain ⟨l, hlk, rfl⟩ := hI_pre x hx
      rw [hrk_bc ⟨6, by decide⟩ ⟨7, by decide⟩ l, (hall l hlk).2.2.2.2.2]
      exact ⟨fun h => h.elim (fun e => Or.inl (by rw [e])) (fun e => Or.inr (by rw [e])),
             fun h => h.elim (fun e => Or.inl (h5inj e)) (fun e => Or.inr (h5inj e))⟩
  · right
    have hk_ge : 2 ≤ k.val := by omega
    obtain ⟨hb12, hb1ge, hb2ge, hzge, hu1k, hu2k, hu12, hr1, hr2, hall, hrz, hcircz⟩ := r8_low_props k hk_ge
    let b1 := r8LowB1 k; let b2 := r8LowB2 k; let z := r8LowZ k
    let u1 := r8LowU1 k; let u2 := r8LowU2 k
    let J := ins (f z) I
    have hJz : J = imgSubset f (ins z (erase basis5 ⟨k.val, by omega⟩)) := by
      rw [imgSubset_ins, himgI]
    have hfzI : I (f z) = false := by
      cases h : I (f z)
      · rfl
      · exfalso
        have h1 : ins a I (f z) = true := by unfold ins; simp [h]
        rw [hfB z] at h1; have := of_decide_eq_true h1; omega
    have hJ_card : card J = 5 := by rw [card_ins_of_false hfzI, hI_card]
    have hJ_rk : P.rk J = 4 := by
      have h1 : (pullback f P).rk (ins z (erase basis5 ⟨k.val, by omega⟩)) = 4 := by rw [hpb]; exact hrz
      change P.rk (imgSubset f (ins z (erase basis5 ⟨k.val, by omega⟩))) = 4 at h1
      rw [← hJz] at h1; exact h1
    have hJ_sub : sub J H := by
      intro y hy; unfold J ins at hy
      rcases (Bool.or_eq_true _ _).mp hy with hyz | hyI
      · have heq := of_decide_eq_true hyz; subst heq
        rw [← hclI]; unfold cl; apply decide_eq_true
        rw [← (show J = ins (f z) I from rfl), hJ_rk, (isIndep_iff P I).mp hI_ind, hI_card]
      · exact hI_sub y hyI
    have hJ_circ : IsCircuit P J := by
      refine ⟨?_, ?_⟩
      · unfold FinMatroid.isIndep; rw [hJ_rk, hJ_card]; rfl
      · intro y hy
        rw [hJz] at hy
        unfold imgSubset at hy; rw [List.any_eq_true] at hy
        obtain ⟨x, _, hxc⟩ := hy
        have ⟨hxJ, hfx⟩ := (Bool.and_eq_true _ _).mp hxc
        have heq := of_decide_eq_true hfx; subst heq
        have hfx_in_J : J (f x) = true := by
          rw [hJz]; unfold imgSubset; rw [List.any_eq_true]; exact ⟨x, List.mem_finRange x, by simp [hxJ]⟩
        have hcer : card (erase J (f x)) = 4 := by
          have := card_erase_of_true hfx_in_J; omega
        have hr4P : P.rk (erase J (f x)) = 4 := by
          have h1 : (pullback f P).rk (erase (ins z (erase basis5 ⟨k.val, by omega⟩)) x) = 4 := by
            rw [hpb]; exact hcircz x hxJ
          change P.rk (imgSubset f (erase (ins z (erase basis5 ⟨k.val, by omega⟩)) x)) = 4 at h1
          rw [imgSubset_erase_of_inj hinj, ← hJz] at h1; exact h1
        rw [isIndep_iff, hcer, hr4P]
    refine ⟨f b1, f b2, f ⟨u1.val, by omega⟩, f ⟨u2.val, by omega⟩, J,
            fun h => by have := congrArg Fin.val (hinj _ _ (Eq.trans h hfk.symm)); dsimp at this; omega,
            fun h => by have := congrArg Fin.val (hinj _ _ (Eq.trans h hfk.symm)); dsimp at this; omega,
            fun h => hb12 (hinj _ _ h),
            hmemW b1 hr1, hmemW b2 hr2,
            hf_in_I u1 hu1k, hf_in_I u2 hu2k,
            fun h => hu12 (h5inj h),
            ?_, ?_, ?_, hJ_sub, hJ_card, hJ_circ⟩
    · intro x hx; obtain ⟨l, hlk, rfl⟩ := hI_pre x hx
      rw [hrk_ab b1 l hlk, (hall l hlk).1]
      exact ⟨fun hne heq => hne (h5inj heq), fun hne heq => hne (by rw [heq])⟩
    · intro x hx; obtain ⟨l, hlk, rfl⟩ := hI_pre x hx
      rw [hrk_ab b2 l hlk, (hall l hlk).2.1]
      exact ⟨fun hne heq => hne (h5inj heq), fun hne heq => hne (by rw [heq])⟩
    · intro x hx; obtain ⟨l, hlk, rfl⟩ := hI_pre x hx
      rw [hrk_bc b1 b2 l, (hall l hlk).2.2]
      exact ⟨fun h => h.elim (fun e => Or.inl (by rw [e])) (fun e => Or.inr (by rw [e])),
             fun h => h.elim (fun e => Or.inl (h5inj e)) (fun e => Or.inr (h5inj e))⟩

/-- Exact cardinality helper when `P.rk ... = 5 ↔ x ≠ u` on a 4-set `I`. -/
theorem suppSize_eq_three_of_omit {n : Nat} {P : FinMatroid n} {I : Subset n} {a b u : Fin n}
    (hI_card : card I = 4) (hu : I u = true)
    (h : ∀ x : Fin n, I x = true → (P.rk (ins a (ins b (erase I x))) = 5 ↔ x ≠ u)) :
    suppSize P I a b = 3 := by
  unfold suppSize
  have heq : (fun x => I x && decide (P.rk (ins a (ins b (erase I x))) = 5)) = erase I u := by
    apply subset_ext; intro x; unfold erase
    cases hIx : I x
    · simp
    · simp only [Bool.true_and]
      by_cases hxu : x = u
      · subst hxu; simp only [decide_true, Bool.not_true]
        apply decide_eq_false; intro h5; exact (h x hIx).mp h5 rfl
      · simp only [decide_eq_false hxu, Bool.not_false]
        exact decide_eq_true ((h x hIx).mpr hxu)
  rw [heq]
  have := card_erase_of_true hu
  omega

/-- Exact cardinality helper when `P.rk ... = 5 ↔ x = u1 ∨ x = u2` on `I`. -/
theorem suppSize_eq_two_of_pair {n : Nat} {P : FinMatroid n} {I : Subset n} {b1 b2 u1 u2 : Fin n}
    (hu1 : I u1 = true) (hu2 : I u2 = true) (hneq : u1 ≠ u2)
    (h : ∀ x : Fin n, I x = true → (P.rk (ins b1 (ins b2 (erase I x))) = 5 ↔ x = u1 ∨ x = u2)) :
    suppSize P I b1 b2 = 2 := by
  unfold suppSize
  have heq : (fun x => I x && decide (P.rk (ins b1 (ins b2 (erase I x))) = 5)) = ins u1 (sing u2) := by
    apply subset_ext; intro x
    cases hIx : I x
    · simp only [Bool.false_and]
      have h1 : x ≠ u1 := fun e => by subst e; rw [hIx] at hu1; exact Bool.noConfusion hu1
      have h2 : x ≠ u2 := fun e => by subst e; rw [hIx] at hu2; exact Bool.noConfusion hu2
      unfold ins sing; simp [h1, h2]
    · simp only [Bool.true_and]
      by_cases h1 : x = u1
      · subst h1; rw [decide_eq_true ((h x hIx).mpr (Or.inl rfl))]; unfold ins; simp
      · by_cases h2 : x = u2
        · subst h2; rw [decide_eq_true ((h x hIx).mpr (Or.inr rfl))]; unfold ins sing; simp
        · rw [decide_eq_false (fun h5 => (h x hIx).mp h5 |>.elim h1 h2)]
          unfold ins sing; simp [h1, h2]
  rw [heq, card_ins_of_false (by unfold sing; simp [hneq]), card_sing]

/-- Enumerate any `k`-element subset `S` of `Fin n` bijectively by `Fin k → Fin n`. -/
theorem exists_enum_subset {n k : Nat} {S : Subset n} (hcard : card S = k) :
    ∃ g : Fin k → Fin n,
      (∀ i j : Fin k, g i = g j → i = j) ∧
      (∀ i : Fin k, S (g i) = true) ∧
      (∀ x : Fin n, S x = true → ∃ i : Fin k, g i = x) := by
  let L := (List.finRange n).filter S
  have hlen : L.length = k := by rw [← countP_eq_length_filter]; exact hcard
  have hnd : L.Nodup := nodup_filter (List.nodup_finRange n) S
  refine ⟨fun i => L.get ⟨i.val, by omega⟩, ?_, ?_, ?_⟩
  · intro i j heq
    have hnodup_get : ∀ (l : List (Fin n)), l.Nodup → ∀ (a b : Fin l.length), l.get a = l.get b → a = b := by
      intro l hnd'
      induction l with
      | nil => intro a; exact Fin.elim0 a
      | cons hd tl ih =>
        rw [List.nodup_cons] at hnd'
        intro a b hab
        rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
        match av, bv with
        | 0, 0 => rfl
        | 0, b' + 1 =>
          exfalso; apply hnd'.1
          have hmem : tl.get ⟨b', Nat.lt_of_succ_lt_succ hb⟩ ∈ tl := List.get_mem tl _
          change hd = tl.get ⟨b', Nat.lt_of_succ_lt_succ hb⟩ at hab
          rw [hab]; exact hmem
        | a' + 1, 0 =>
          exfalso; apply hnd'.1
          have hmem : tl.get ⟨a', Nat.lt_of_succ_lt_succ ha⟩ ∈ tl := List.get_mem tl _
          change tl.get ⟨a', Nat.lt_of_succ_lt_succ ha⟩ = hd at hab
          rw [← hab]; exact hmem
        | a' + 1, b' + 1 =>
          have h1 := ih hnd'.2 ⟨a', Nat.lt_of_succ_lt_succ ha⟩ ⟨b', Nat.lt_of_succ_lt_succ hb⟩ hab
          exact Fin.ext (congrArg (· + 1) (congrArg Fin.val h1))
    have h1 := hnodup_get L hnd ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ heq
    exact Fin.ext (show (⟨i.val, by omega⟩ : Fin L.length).val = (⟨j.val, by omega⟩ : Fin L.length).val from congrArg Fin.val h1)
  · intro i
    have hmem : L.get ⟨i.val, by omega⟩ ∈ L := List.get_mem L _
    exact (List.mem_filter.mp hmem).2
  · intro x hx
    have hmem : x ∈ L := List.mem_filter.mpr ⟨List.mem_finRange x, hx⟩
    have hex_idx : ∀ (l : List (Fin n)), x ∈ l → ∃ idx : Fin l.length, l.get idx = x := by
      intro l hl
      induction l with
      | nil => exact absurd hl List.not_mem_nil
      | cons hd tl ih =>
        rw [List.mem_cons] at hl
        rcases hl with rfl | htl
        · exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
        · obtain ⟨⟨idx, hidx⟩, heq⟩ := ih htl
          exact ⟨⟨idx + 1, Nat.succ_lt_succ hidx⟩, heq⟩
    obtain ⟨idx, hidx⟩ := hex_idx L hmem
    exact ⟨⟨idx.val, by omega⟩, hidx⟩

/-- For a spanning 5-circuit `J ⊆ H` and distinct `a, b ∈ compl H`, the equivalence relation
    `rel a b i l ↔ i = l ∨ rk((J \ {j i, j l}) ∪ {a, b}) < 5` is a nontrivial equivalence on `Fin 5`. -/
theorem circuit_pair_rel_equiv {n : Nat} {P : FinMatroid n} (hP : InS5 P)
    {H J : Subset n} (hH : IsHyperplane P H)
    (hJ_sub : sub J H) (hJ_card : card J = 5) (hJ_circ : IsCircuit P J)
    (j : Fin 5 → Fin n) (hj_inj : ∀ x y, j x = j y → x = y)
    (hj_mem : ∀ x, J (j x) = true) (hj_surj : ∀ y, J y = true → ∃ x, j x = y)
    {a b : Fin n} (haW : compl H a = true) (hbW : compl H b = true) (hab : a ≠ b) :
    let rel : Fin 5 → Fin 5 → Bool := fun i l =>
      decide (i = l) || decide (P.rk (ins a (ins b (erase (erase J (j i)) (j l)))) < 5)
    IsNontrivialEquiv rel := by
  intro rel
  have haH : H a = false := by unfold compl at haW; exact eq_false_of_not_eq_true haW
  have hbH : H b = false := by unfold compl at hbW; exact eq_false_of_not_eq_true hbW
  have hQ_rk_ab : P.rk (union (sing a) (sing b)) = 2 := hP.1.2 a b hab
  let Q := contractSub P (union (sing a) (sing b))
  have hQ_rk : ∀ A : Subset n, Q.rk A = P.rk (ins a (ins b A)) - 2 := by
    intro A
    have hu : union A (union (sing a) (sing b)) = ins a (ins b A) := by
      apply subset_ext; intro x; simp only [union, sing, ins]
      cases A x <;> cases decide (x = a) <;> cases decide (x = b) <;> rfl
    change P.rk (union A (union (sing a) (sing b))) - P.rk (union (sing a) (sing b)) = _
    rw [hu, hQ_rk_ab]
  -- Every 4-element subset erase J (j i) is a basis of H, so ins a (erase J (j i)) has rank 5!
  have hrk_er1 : ∀ i : Fin 5, P.rk (ins a (ins b (erase J (j i)))) = 5 := by
    intro i
    have hind := (isIndep_iff P (erase J (j i))).mp (hJ_circ.2 (j i) (hj_mem i))
    have hcer : card (erase J (j i)) = 4 := by have := card_erase_of_true (hj_mem i); omega
    have hsubH : sub (erase J (j i)) H := sub_trans (erase_sub J (j i)) hJ_sub
    have hclH : cl P (erase J (j i)) = H := by
      have h1 := cl_mono P hsubH; rw [hH.1] at h1
      apply subset_ext; intro x
      cases hHx : H x
      · cases hcx : cl P (erase J (j i)) x
        · rfl
        · exfalso; have := h1 x hcx; rw [hHx] at this; exact Bool.noConfusion this
      · unfold cl; apply decide_eq_true
        have hle := P.rk_mono (ins x (erase J (j i))) H (fun y hy => by
          unfold ins at hy; rcases (Bool.or_eq_true _ _).mp hy with h1' | h2'
          · rw [of_decide_eq_true h1']; exact hHx
          · exact hsubH y h2')
        have hge := P.rk_mono (erase J (j i)) (ins x (erase J (j i))) (sub_ins x _)
        have hrH := hH.2; rw [hP.2.1] at hrH; omega
    have hnot : cl P (erase J (j i)) a = false := by rw [hclH]; exact haH
    unfold cl at hnot
    have hne : P.rk (ins a (erase J (j i))) ≠ P.rk (erase J (j i)) := of_decide_eq_false hnot
    have hge1 := P.rk_mono (erase J (j i)) (ins a (erase J (j i))) (sub_ins a _)
    have hge2 := P.rk_mono (ins a (erase J (j i))) (ins a (ins b (erase J (j i))))
      (fun y hy => by unfold ins at hy ⊢; exact ((Bool.or_eq_true _ _).mp hy).elim (fun h1' => by simp [h1']) (fun h2' => by simp [h2']))
    have hle := rk_le_rank P (ins a (ins b (erase J (j i))))
    rw [hP.2.1] at hle
    omega
  have hQ_er1 : ∀ i : Fin 5, Q.rk (erase J (j i)) = 3 := by
    intro i; rw [hQ_rk, hrk_er1 i]
  have hQ_J : Q.rk J = 3 := by
    have hge := Q.rk_mono (erase J (j ⟨0, by decide⟩)) J (erase_sub J _)
    have hle : Q.rk J ≤ 3 := by rw [hQ_rk]; have := rk_le_rank P (ins a (ins b J)); rw [hP.2.1] at this; omega
    rw [hQ_er1] at hge; omega
  refine ⟨fun i => by simp [rel], fun i l => ?_, fun i l m h1 h2 => ?_, ?_⟩
  · unfold rel
    have heq1 : decide (i = l) = decide (l = i) := by by_cases h : i = l <;> simp [h, eq_comm]
    have heq2 : erase (erase J (j i)) (j l) = erase (erase J (j l)) (j i) := by
      apply subset_ext; intro x; unfold erase
      cases J x <;> cases decide (x = j i) <;> cases decide (x = j l) <;> rfl
    rw [heq1, heq2]
  · -- Transitivity of rel on J by 6-line submodularity of Q!
    by_cases him : i = m
    · subst him; simp [rel]
    · by_cases hil : i = l
      · subst hil; exact h2
      · by_cases hlm : l = m
        · subst hlm; exact h1
        · unfold rel at h1 h2 ⊢
          simp only [decide_eq_false hil, decide_eq_false hlm, decide_eq_false him, Bool.false_or] at h1 h2 ⊢
          have hlt1 : P.rk (ins a (ins b (erase (erase J (j i)) (j l)))) < 5 := of_decide_eq_true h1
          have hlt2 : P.rk (ins a (ins b (erase (erase J (j l)) (j m)))) < 5 := of_decide_eq_true h2
          have hQ1 : Q.rk (erase (erase J (j i)) (j l)) ≤ 2 := by rw [hQ_rk]; omega
          have hQ2 : Q.rk (erase (erase J (j l)) (j m)) ≤ 2 := by rw [hQ_rk]; omega
          have hsm := Q.rk_submod (erase (erase J (j i)) (j l)) (erase (erase J (j l)) (j m))
          have hu : union (erase (erase J (j i)) (j l)) (erase (erase J (j l)) (j m)) = erase J (j l) := by
            apply subset_ext; intro x; unfold union erase
            cases hJx : J x
            · simp
            · by_cases hxl : x = j l
              · subst hxl; simp
              · by_cases hxi : x = j i
                · subst hxi
                  have hne : j i ≠ j m := fun h => him (hj_inj i m h)
                  simp [hxl, hne]
                · simp [hxl, hxi]
          have hi : inter (erase (erase J (j i)) (j l)) (erase (erase J (j l)) (j m)) =
              erase (erase (erase J (j i)) (j l)) (j m) := by
            apply subset_ext; intro x; unfold inter erase
            cases J x <;> cases decide (x = j i) <;> cases decide (x = j l) <;> cases decide (x = j m) <;> rfl
          rw [hu, hi, hQ_er1 l] at hsm
          have hQ_sub : sub (erase (erase J (j i)) (j m))
              (ins (j l) (erase (erase (erase J (j i)) (j l)) (j m))) := by
            intro x hx; unfold erase at hx; unfold ins erase
            have h1' := (Bool.and_eq_true _ _).mp hx
            have h2' := (Bool.and_eq_true _ _).mp h1'.1
            by_cases hxl : x = j l
            · simp [hxl]
            · simp [hxl, h2'.1, h2'.2, h1'.2]
          have hQ3 := Nat.le_trans (Q.rk_mono _ _ hQ_sub) (rk_ins_le Q (j l) _)
          have hge2 : 2 ≤ P.rk (ins a (ins b (erase (erase J (j i)) (j m)))) := by
            have := P.rk_mono (union (sing a) (sing b)) (ins a (ins b (erase (erase J (j i)) (j m))))
              (fun y hy => by unfold union sing at hy; unfold ins; exact ((Bool.or_eq_true _ _).mp hy).elim (fun h1' => by simp [h1']) (fun h2' => by simp [h2']))
            omega
          rw [hQ_rk] at hQ3
          exact decide_eq_true (by omega)
  · -- Nontriviality: Q has rank 3 on J, so J contains a 3-element independent subset of Q!
    obtain ⟨B3, _, hB3sub, hB3ind, hB3card⟩ := exists_basis_of_subset Q J (sub_empty J) (indep_empty Q)
    rw [hQ_J] at hB3card
    have hsd_card : card (sdiff J B3) = 2 := by
      have hu : union (sdiff J B3) B3 = J := by
        apply subset_ext; intro x; unfold union sdiff
        cases hJx : J x
        · cases hBx : B3 x
          · rfl
          · exfalso; have := hB3sub x hBx; rw [hJx] at this; exact Bool.noConfusion this
        · cases B3 x <;> rfl
      have hi : inter (sdiff J B3) B3 = emptySet := by
        apply subset_ext; intro x; unfold inter sdiff emptySet; cases J x <;> cases B3 x <;> rfl
      have hci := card_union_add_card_inter (sdiff J B3) B3
      rw [hu, hi, card_empty, hJ_card, hB3card] at hci; omega
    obtain ⟨x1, hx1, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := sdiff J B3) (by rw [card_empty]; omega)
    have hcer1 : card (erase (sdiff J B3) x1) = 1 := by have := card_erase_of_true hx1; omega
    obtain ⟨x2, hx2, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase (sdiff J B3) x1) (by rw [card_empty]; omega)
    have hx12 : x1 ≠ x2 := by unfold erase at hx2; intro h; subst h; simp at hx2
    have hx1J : J x1 = true := ((Bool.and_eq_true _ _).mp hx1).1
    have hx2J : J x2 = true := ((Bool.and_eq_true _ _).mp (erase_sub _ x1 x2 hx2)).1
    obtain ⟨i1, rfl⟩ := hj_surj x1 hx1J
    obtain ⟨i2, rfl⟩ := hj_surj x2 hx2J
    have hi12 : i1 ≠ i2 := fun h => hx12 (by rw [h])
    have hB3_eq : B3 = erase (erase J (j i1)) (j i2) := by
      have hsub' : sub B3 (erase (erase J (j i1)) (j i2)) := by
        intro y hy
        have hyJ := hB3sub y hy
        have hne1 : y ≠ j i1 := fun h => by
          subst h; have hnb := ((Bool.and_eq_true _ _).mp hx1).2; rw [hy] at hnb; simp at hnb
        have hne2 : y ≠ j i2 := fun h => by
          subst h; have hnb := ((Bool.and_eq_true _ _).mp (erase_sub _ (j i1) (j i2) hx2)).2
          rw [hy] at hnb; simp at hnb
        unfold erase; simp [hyJ, hne1, hne2]
      have hcard_er2 : card (erase (erase J (j i1)) (j i2)) = 3 := by
        have h1 := card_erase_of_true hx1J
        have h2 := card_erase_of_true (A := erase J (j i1)) (e := j i2) (by unfold erase; simp [hx2J, hx12.symm])
        omega
      exact eq_of_sub_of_card_eq hsub' (by omega)
    have hrk3 : Q.rk (erase (erase J (j i1)) (j i2)) = 3 := by
      rw [← hB3_eq, (isIndep_iff Q B3).mp hB3ind, hB3card]
    rw [hQ_rk] at hrk3
    refine ⟨i1, i2, ?_⟩
    unfold rel
    simp only [decide_eq_false hi12, Bool.false_or]
    exact decide_eq_false (by omega)

/-- **Theorem 4.1 (Cogirth ≥ 6)**: Every matroid `P ∈ S_5` has cogirth at least 6. -/
theorem cogirth_ge_six_of_inS5 {n : Nat} {P : FinMatroid n} (hP : InS5 P) :
    CogirthGe P 6 := by
  intro S hScard
  by_cases hfull : P.rk (compl S) = P.rank
  · exact hfull
  · exfalso
    have hlt5 : P.rk (compl S) < 5 := by
      have := rk_le_rank P (compl S); rw [hP.2.1] at this hfull; omega
    -- Build a hyperplane H ⊇ compl S with basis I of size 4
    obtain ⟨I0, _, hI0sub, hI0ind, hI0card⟩ := exists_basis_of_subset P (compl S) (sub_empty (compl S)) (indep_empty P)
    obtain ⟨B0, hI0B0, hB0⟩ := exists_basis_extending P hI0ind
    have hI0_lt : card I0 < card B0 := by rw [hB0.2, hP.2.1]; omega
    obtain ⟨x0, hx0B0, hx0I0⟩ := exists_mem_sdiff_of_card_lt hI0_lt
    let I := erase B0 x0
    have hI_ind : P.isIndep I = true := indep_subset P hB0.1 (erase_sub B0 x0)
    have hI_card : card I = 4 := by
      have := card_erase_of_true hx0B0; rw [hB0.2, hP.2.1] at this; change card (erase B0 x0) = 4; omega
    have hI0I : sub I0 I := by
      intro y hy; unfold I erase
      have hne : y ≠ x0 := fun h => by subst h; rw [hx0I0] at hy; exact Bool.noConfusion hy
      simp [hI0B0 y hy, hne]
    let H := cl P I
    have hH : IsHyperplane P H := by
      refine ⟨cl_idem P I, ?_⟩
      rw [rk_cl, (isIndep_iff P I).mp hI_ind, hI_card, hP.2.1]
    have hI_sub : sub I H := sub_cl P I
    have hcS_sub_H : sub (compl S) H := by
      have h1 : sub (compl S) (cl P I0) := by
        intro y hy; unfold cl; apply decide_eq_true
        have hle := P.rk_mono (ins y I0) (compl S) (fun z hz => by
          unfold ins at hz; rcases (Bool.or_eq_true _ _).mp hz with h1' | h2'
          · rw [of_decide_eq_true h1']; exact hy
          · exact hI0sub z h2')
        have hge := P.rk_mono I0 (ins y I0) (sub_ins y I0)
        have hrI0 := (isIndep_iff P I0).mp hI0ind
        omega
      exact sub_trans h1 (cl_mono P hI0I)
    let W := compl H
    have hW_sub_S : sub W S := by
      intro y hy; unfold W compl at hy
      cases hSy : S y
      · exfalso
        have hcSy : compl S y = true := by unfold compl; simp [hSy]
        have hHy := hcS_sub_H y hcSy
        rw [hHy] at hy; exact Bool.noConfusion hy
      · rfl
    have hW_le5 : card W ≤ 5 := by have := card_mono hW_sub_S; omega
    -- W is nonempty (since rk H = 4 < 5)
    have hW_pos : 0 < card W := by
      rcases Nat.eq_zero_or_pos (card W) with h0 | hpos
      · exfalso
        have hWe := card_eq_zero_iff.mp h0
        have hHf : H = fullSet := by
          apply subset_ext; intro y; unfold fullSet
          have hy := congrFun hWe y; unfold W compl emptySet at hy
          cases hHy : H y
          · rw [hHy] at hy; exact Bool.noConfusion hy
          · rfl
        have hrH := hH.2; rw [hHf] at hrH; unfold FinMatroid.rank at hrH; omega
      · exact hpos
    -- Basic degree fact at ANY basis I' of H: every a ∈ W has ≥ 2 neighbors in W \ {a} with suppSize = 3,
    -- and two of them have suppSize = 2!
    have hdeg2 : ∀ (I' : Subset n), P.isIndep I' = true → card I' = 4 → sub I' H →
        ∀ a : Fin n, W a = true →
          ∃ b1 b2 : Fin n, b1 ≠ a ∧ b2 ≠ a ∧ b1 ≠ b2 ∧ W b1 = true ∧ W b2 = true ∧
            suppSize P I' a b1 = 3 ∧ suppSize P I' a b2 = 3 ∧ suppSize P I' b1 b2 = 2 := by
      intro I' h1 h2 h3 a haW
      rcases witness_at_basis hP hH h1 h2 h3 haW with
        ⟨b1, b2, _, u1, u2, _, hb1a, hb2a, _, hb12, _, _, hb1W, hb2W, _, hu1, hu2, _, hu12, _, _, hI1, hI2, _, hI12, _, _⟩ |
        ⟨b1, b2, u1, u2, _, hb1a, hb2a, hb12, hb1W, hb2W, hu1, hu2, hu12, hI1, hI2, hI12, _, _, _⟩
      · exact ⟨b1, b2, hb1a, hb2a, hb12, hb1W, hb2W,
               suppSize_eq_three_of_omit h2 hu1 hI1,
               suppSize_eq_three_of_omit h2 hu2 hI2,
               suppSize_eq_two_of_pair hu1 hu2 hu12 hI12⟩
      · exact ⟨b1, b2, hb1a, hb2a, hb12, hb1W, hb2W,
               suppSize_eq_three_of_omit h2 hu1 hI1,
               suppSize_eq_three_of_omit h2 hu2 hI2,
               suppSize_eq_two_of_pair hu1 hu2 hu12 hI12⟩
    -- Helper: cardinality of W ≥ 3
    obtain ⟨a0, ha0W, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := W) (by rw [card_empty]; exact hW_pos)
    obtain ⟨b01, b02, hb01a, hb02a, hb012, hb01W, hb02W, _, _, _⟩ := hdeg2 I hI_ind hI_card hI_sub a0 ha0W
    have hW_ge3 : 3 ≤ card W := by
      have hsub3 : sub (ins a0 (ins b01 (sing b02))) W := by
        intro x hx; unfold ins sing at hx
        rcases (Bool.or_eq_true _ _).mp hx with h1 | h2
        · rw [of_decide_eq_true h1]; exact ha0W
        · rcases (Bool.or_eq_true _ _).mp h2 with h21 | h22
          · rw [of_decide_eq_true h21]; exact hb01W
          · rw [of_decide_eq_true h22]; exact hb02W
      have hc3 : card (ins a0 (ins b01 (sing b02))) = 3 := by
        rw [card_ins_of_false (by unfold ins sing; simp [hb01a.symm, hb02a.symm]),
            card_ins_of_false (by unfold sing; simp [hb012]), card_sing]
      have := card_mono hsub3; omega
    -- Case split on card W ∈ {3, 4, 5}!
    by_cases hw3 : card W = 3
    · -- w = 3: W = {a0, b01, b02}, with suppSize b01 b02 = 2, so b01 has ≤ 1 neighbor in W!
      obtain ⟨b1, b2, hb1a, hb2a, hb12, hb1W, hb2W, hs1, hs2, hs12⟩ := hdeg2 I hI_ind hI_card hI_sub a0 ha0W
      have hWeq : W = ins a0 (ins b1 (sing b2)) := by
        have hsub3 : sub (ins a0 (ins b1 (sing b2))) W := by
          intro x hx; unfold ins sing at hx
          rcases (Bool.or_eq_true _ _).mp hx with h1 | h2
          · rw [of_decide_eq_true h1]; exact ha0W
          · rcases (Bool.or_eq_true _ _).mp h2 with h21 | h22
            · rw [of_decide_eq_true h21]; exact hb1W
            · rw [of_decide_eq_true h22]; exact hb2W
        have hc3 : card (ins a0 (ins b1 (sing b2))) = 3 := by
          rw [card_ins_of_false (by unfold ins sing; simp [hb1a.symm, hb2a.symm]),
              card_ins_of_false (by unfold sing; simp [hb12]), card_sing]
        exact (eq_of_sub_of_card_eq hsub3 (by omega)).symm
      obtain ⟨c1, c2, hc1b1, hc2b1, hc12, hc1W, hc2W, hsc1, hsc2, _⟩ := hdeg2 I hI_ind hI_card hI_sub b1 hb1W
      rw [hWeq] at hc1W hc2W
      unfold ins sing at hc1W hc2W
      have hc1_a0 : c1 = a0 := by
        rcases (Bool.or_eq_true _ _).mp hc1W with h1 | h2
        · exact of_decide_eq_true h1
        · rcases (Bool.or_eq_true _ _).mp h2 with h21 | h22
          · exact absurd (of_decide_eq_true h21) hc1b1
          · exfalso; rw [of_decide_eq_true h22] at hsc1; omega
      have hc2_a0 : c2 = a0 := by
        rcases (Bool.or_eq_true _ _).mp hc2W with h1 | h2
        · exact of_decide_eq_true h1
        · rcases (Bool.or_eq_true _ _).mp h2 with h21 | h22
          · exact absurd (of_decide_eq_true h21) hc2b1
          · exfalso; rw [of_decide_eq_true h22] at hsc2; omega
      exact hc12 (Eq.trans hc1_a0 hc2_a0.symm)
    · by_cases hw4 : card W = 4
      · -- w = 4: No vertex can be high-incidence, so H contains a spanning 5-circuit J,
        -- and double counting edges across the 5 bases I_i = erase J (j i) gives 40 ≤ 24!
        have hnot_high : ∀ a : Fin n, W a = true →
            ∃ J : Subset n, sub J H ∧ card J = 5 ∧ IsCircuit P J := by
          intro a haW
          rcases witness_at_basis hP hH hI_ind hI_card hI_sub haW with
            ⟨b1, b2, b3, u1, u2, u3, hb1a, hb2a, hb3a, hb12, hb13, hb23, hb1W, hb2W, hb3W,
             hu1, hu2, hu3, hu12, hu13, hu23, _, _, _, hI12, hI13, _⟩ |
            ⟨_, _, _, _, J, _, _, _, _, _, _, _, _, _, _, _, hJs, hJc, hJci⟩
          · exfalso
            have hWeq : W = ins a (ins b1 (ins b2 (sing b3))) := by
              have hsub4 : sub (ins a (ins b1 (ins b2 (sing b3)))) W := by
                intro x hx; unfold ins sing at hx
                rcases (Bool.or_eq_true _ _).mp hx with h1 | h2
                · rw [of_decide_eq_true h1]; exact haW
                · rcases (Bool.or_eq_true _ _).mp h2 with h21 | h22
                  · rw [of_decide_eq_true h21]; exact hb1W
                  · rcases (Bool.or_eq_true _ _).mp h22 with h31 | h32
                    · rw [of_decide_eq_true h31]; exact hb2W
                    · rw [of_decide_eq_true h32]; exact hb3W
              have hc4 : card (ins a (ins b1 (ins b2 (sing b3)))) = 4 := by
                rw [card_ins_of_false (by unfold ins sing; simp [hb1a.symm, hb2a.symm, hb3a.symm]),
                    card_ins_of_false (by unfold ins sing; simp [hb12, hb13]),
                    card_ins_of_false (by unfold sing; simp [hb23]), card_sing]
              exact (eq_of_sub_of_card_eq hsub4 (by omega)).symm
            have hs12 := suppSize_eq_two_of_pair hu1 hu2 hu12 hI12
            have hs13 := suppSize_eq_two_of_pair hu1 hu3 hu13 hI13
            obtain ⟨c1, c2, hc1b1, hc2b1, hc12, hc1W, hc2W, hsc1, hsc2, _⟩ := hdeg2 I hI_ind hI_card hI_sub b1 hb1W
            rw [hWeq] at hc1W hc2W; unfold ins sing at hc1W hc2W
            have hc1_a : c1 = a := by
              rcases (Bool.or_eq_true _ _).mp hc1W with h1 | h2
              · exact of_decide_eq_true h1
              · rcases (Bool.or_eq_true _ _).mp h2 with h21 | h22
                · exact absurd (of_decide_eq_true h21) hc1b1
                · rcases (Bool.or_eq_true _ _).mp h22 with h31 | h32
                  · exfalso; rw [of_decide_eq_true h31] at hsc1; omega
                  · exfalso; rw [of_decide_eq_true h32] at hsc1; omega
            have hc2_a : c2 = a := by
              rcases (Bool.or_eq_true _ _).mp hc2W with h1 | h2
              · exact of_decide_eq_true h1
              · rcases (Bool.or_eq_true _ _).mp h2 with h21 | h22
                · exact absurd (of_decide_eq_true h21) hc2b1
                · rcases (Bool.or_eq_true _ _).mp h22 with h31 | h32
                  · exfalso; rw [of_decide_eq_true h31] at hsc2; omega
                  · exfalso; rw [of_decide_eq_true h32] at hsc2; omega
            exact hc12 (Eq.trans hc1_a hc2_a.symm)
          · exact ⟨J, hJs, hJc, hJci⟩
        obtain ⟨J, hJ_sub, hJ_card, hJ_circ⟩ := hnot_high a0 ha0W
        obtain ⟨j, hj_inj, hj_mem, hj_surj⟩ := exists_enum_subset hJ_card
        obtain ⟨w, hw_inj, hw_mem, hw_surj⟩ := exists_enum_subset hw4
        -- For every i : Fin 5 and distinct a, b : Fin 4, suppSize P (erase J (j i)) (w a) (w b) ∈ {2, 3}!
        have hsz23 : ∀ (i : Fin 5) (a b : Fin 4), a ≠ b →
            suppSize P (erase J (j i)) (w a) (w b) = 3 ∨ suppSize P (erase J (j i)) (w a) (w b) = 2 := by
          intro i a b hab
          let Ii := erase J (j i)
          have hIi_ind : P.isIndep Ii = true := hJ_circ.2 (j i) (hj_mem i)
          have hIi_card : card Ii = 4 := by have := card_erase_of_true (hj_mem i); change card (erase J (j i)) = 4; omega
          have hIi_sub : sub Ii H := sub_trans (erase_sub J (j i)) hJ_sub
          obtain ⟨x1, x2, hx1a, hx2a, hx12, hx1W, hx2W, hs1, hs2, hs12⟩ := hdeg2 Ii hIi_ind hIi_card hIi_sub (w a) (hw_mem a)
          by_cases hb1 : w b = x1
          · left; rw [hb1]; exact hs1
          · by_cases hb2 : w b = x2
            · left; rw [hb2]; exact hs2
            · -- w b is the 4th element of W = {w a, x1, x2, w b}!
              have hWeq : W = ins (w a) (ins x1 (ins x2 (sing (w b)))) := by
                have hsub4 : sub (ins (w a) (ins x1 (ins x2 (sing (w b))))) W := by
                  intro z hz; unfold ins sing at hz
                  rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
                  · rw [of_decide_eq_true h1]; exact hw_mem a
                  · rcases (Bool.or_eq_true _ _).mp h2 with h21 | h22
                    · rw [of_decide_eq_true h21]; exact hx1W
                    · rcases (Bool.or_eq_true _ _).mp h22 with h31 | h32
                      · rw [of_decide_eq_true h31]; exact hx2W
                      · rw [of_decide_eq_true h32]; exact hw_mem b
                have hwa_wb : w a ≠ w b := fun h => hab (hw_inj a b h)
                have hc4 : card (ins (w a) (ins x1 (ins x2 (sing (w b))))) = 4 := by
                  rw [card_ins_of_false (by unfold ins sing; simp [hx1a.symm, hx2a.symm, hwa_wb]),
                      card_ins_of_false (by unfold ins sing; simp [hx12, Ne.symm hb1]),
                      card_ins_of_false (by unfold sing; simp [Ne.symm hb2]), card_sing]
                exact (eq_of_sub_of_card_eq hsub4 (by omega)).symm
              -- Now x1 has 2 nonadjacent neighbors in W \ {x1} = {w a, x2, w b}; since suppSize x1 x2 = 2,
              -- those two nonadjacent neighbors MUST be {w a, w b}, giving suppSize (w a) (w b) = 2!
              obtain ⟨y1, y2, hy1, hy2, hy12, hy1W, hy2W, hsy1, hsy2, hsy12⟩ := hdeg2 Ii hIi_ind hIi_card hIi_sub x1 hx1W
              rw [hWeq] at hy1W hy2W; unfold ins sing at hy1W hy2W
              have hy1_ab : y1 = w a ∨ y1 = w b := by
                rcases (Bool.or_eq_true _ _).mp hy1W with h1 | h2
                · exact Or.inl (of_decide_eq_true h1)
                · rcases (Bool.or_eq_true _ _).mp h2 with h21 | h22
                  · exact absurd (of_decide_eq_true h21) hy1
                  · rcases (Bool.or_eq_true _ _).mp h22 with h31 | h32
                    · exfalso; rw [of_decide_eq_true h31] at hsy1; omega
                    · exact Or.inr (of_decide_eq_true h32)
              have hy2_ab : y2 = w a ∨ y2 = w b := by
                rcases (Bool.or_eq_true _ _).mp hy2W with h1 | h2
                · exact Or.inl (of_decide_eq_true h1)
                · rcases (Bool.or_eq_true _ _).mp h2 with h21 | h22
                  · exact absurd (of_decide_eq_true h21) hy2
                  · rcases (Bool.or_eq_true _ _).mp h22 with h31 | h32
                    · exfalso; rw [of_decide_eq_true h31] at hsy2; omega
                    · exact Or.inr (of_decide_eq_true h32)
              right
              rcases hy1_ab with rfl | rfl <;> rcases hy2_ab with rfl | rfl
              · exact absurd rfl hy12
              · exact hsy12
              · rw [suppSize_comm]; exact hsy12
              · exact absurd rfl hy12
        -- Now double count ordered triples (i, a, b) with a ≠ b and suppSize = 3!
        let f : Fin 5 → Fin 4 → Fin 4 → Nat := fun i a b =>
          if a ≠ b ∧ suppSize P (erase J (j i)) (w a) (w b) = 3 then 1 else 0
        -- Lower bound: for each i : Fin 5 and a : Fin 4, at least 2 values of b give 1 → total ≥ 5 * 4 * 2 = 40
        have hLB : 40 ≤ sumNat ((List.finRange 5).map (fun i =>
            sumNat ((List.finRange 4).map (fun a => sumNat ((List.finRange 4).map (fun b => f i a b)))))) := by
          have hstep : ∀ i : Fin 5, 8 ≤ sumNat ((List.finRange 4).map (fun a => sumNat ((List.finRange 4).map (fun b => f i a b)))) := by
            intro i
            have hstepA : ∀ a : Fin 4, 2 ≤ sumNat ((List.finRange 4).map (fun b => f i a b)) := by
              intro a
              let Ii := erase J (j i)
              have hIi_ind : P.isIndep Ii = true := hJ_circ.2 (j i) (hj_mem i)
              have hIi_card : card Ii = 4 := by have := card_erase_of_true (hj_mem i); change card (erase J (j i)) = 4; omega
              have hIi_sub : sub Ii H := sub_trans (erase_sub J (j i)) hJ_sub
              obtain ⟨x1, x2, hx1a, hx2a, hx12, hx1W, hx2W, hs1, hs2, _⟩ := hdeg2 Ii hIi_ind hIi_card hIi_sub (w a) (hw_mem a)
              obtain ⟨b1, rfl⟩ := hw_surj x1 hx1W
              obtain ⟨b2, rfl⟩ := hw_surj x2 hx2W
              have hb12 : b1 ≠ b2 := fun h => hx12 (by rw [h])
              have hab1 : a ≠ b1 := fun h => hx1a (by rw [h])
              have hab2 : a ≠ b2 := fun h => hx2a (by rw [h])
              dsimp only [Ii] at hs1 hs2
              have h1 : f i a b1 = 1 := by simp [f, hab1, hs1]
              have h2 : f i a b2 = 1 := by simp [f, hab2, hs2]
              have hge2 : ∀ (l : List (Fin 4)) (g : Fin 4 → Nat), l.Nodup → b1 ∈ l → b2 ∈ l → g b1 = 1 → g b2 = 1 → 2 ≤ sumNat (l.map g) := by
                intro l g hnd h1' h2' hg1 hg2
                induction l with
                | nil => simp at h1'
                | cons x r ih =>
                  rw [List.nodup_cons] at hnd
                  simp only [List.map_cons, sumNat_cons]
                  rw [List.mem_cons] at h1' h2'
                  rcases h1' with rfl | hr1 <;> rcases h2' with rfl | hr2
                  · exact absurd rfl hb12
                  · have : 1 ≤ sumNat (r.map g) := by
                      clear ih hg1 hnd; induction r with
                      | nil => simp at hr2
                      | cons y t iht =>
                        simp only [List.map_cons, sumNat_cons]; rw [List.mem_cons] at hr2
                        rcases hr2 with rfl | ht; omega; have := iht ht; omega
                    omega
                  · have : 1 ≤ sumNat (r.map g) := by
                      clear ih hg2 hnd; induction r with
                      | nil => simp at hr1
                      | cons y t iht =>
                        simp only [List.map_cons, sumNat_cons]; rw [List.mem_cons] at hr1
                        rcases hr1 with rfl | ht; omega; have := iht ht; omega
                    omega
                  · have := ih hnd.2 hr1 hr2; omega
              exact hge2 (List.finRange 4) (fun b => f i a b) (List.nodup_finRange 4)
                (List.mem_finRange b1) (List.mem_finRange b2) h1 h2
            have h := sumNat_map_le (l := List.finRange 4) (fun a _ => hstepA a)
            rw [sumNat_map_const, List.length_finRange] at h; exact h
          have h := sumNat_map_le (l := List.finRange 5) (fun i _ => hstep i)
          rw [sumNat_map_const, List.length_finRange] at h; exact h
        -- Upper bound: for each fixed a ≠ b, rel a b is an equivalence relation on Fin 5 with every block size ∈ {2, 3}!
        -- Any partition of 5 into parts of size 2 or 3 has at most 2 elements in size-2 blocks!
        have hUB_pair : ∀ a b : Fin 4, sumNat ((List.finRange 5).map (fun i => f i a b)) ≤ if a ≠ b then 2 else 0 := by
          intro a b
          by_cases hab : a ≠ b
          · rw [ite_eq_left_iff.mpr (fun h => absurd hab h)]
            have habw : w a ≠ w b := fun h => hab (hw_inj a b h)
            have heq_rel := circuit_pair_rel_equiv hP hH hJ_sub hJ_card hJ_circ j hj_inj hj_mem hj_surj
              (hw_mem a) (hw_mem b) habw
            let rel : Fin 5 → Fin 5 → Bool := fun i l =>
              decide (i = l) || decide (P.rk (ins (w a) (ins (w b) (erase (erase J (j i)) (j l)))) < 5)
            -- Link suppSize P (erase J (j i)) (w a) (w b) to the block size of i in rel!
            have hblk_sz : ∀ i : Fin 5,
                (List.finRange 5).countP (fun l => rel i l) + suppSize P (erase J (j i)) (w a) (w b) = 5 := by
              intro i
              have hcomp : suppSize P (erase J (j i)) (w a) (w b) = (List.finRange 5).countP (fun l => !rel i l) := by
                unfold suppSize card
                rw [countP_eq_length_filter, countP_eq_length_filter]
                apply length_eq_of_nodup_bij
                  (nodup_filter (List.nodup_finRange n) _) (nodup_filter (List.nodup_finRange 5) _)
                  (fun y => match (List.finRange 5).find? (fun l => decide (j l = y)) with
                            | none => ⟨0, by decide⟩ | some l => l)
                  j
                · intro y hy
                  have hc := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hy).2
                  have hJy : J y = true := erase_sub J (j i) y hc.1
                  have hyi : y ≠ j i := by unfold erase at hc; intro h; subst h; simp at hc
                  have hr5 : P.rk (ins (w a) (ins (w b) (erase (erase J (j i)) y))) = 5 := of_decide_eq_true hc.2
                  obtain ⟨l, rfl⟩ := hj_surj y hJy
                  cases hf : (List.finRange 5).find? (fun l' => decide (j l' = j l)) with
                  | none => exfalso; exact List.find?_eq_none.mp hf l (List.mem_finRange l) (by simp)
                  | some l' =>
                    have hfs := List.find?_some hf
                    have heq : l' = l := hj_inj l' l (of_decide_eq_true hfs)
                    subst heq
                    refine List.mem_filter.mpr ⟨List.mem_finRange l', ?_⟩
                    unfold rel
                    have hne : i ≠ l' := fun h => hyi (by rw [h])
                    simp [hne, hr5]
                · intro l hl
                  have hrel := eq_false_of_not_eq_true (List.mem_filter.mp hl).2
                  unfold rel at hrel
                  have hne : i ≠ l := by intro h; subst h; simp at hrel
                  simp only [decide_eq_false hne, Bool.false_or] at hrel
                  have hge5 : 5 ≤ P.rk (ins (w a) (ins (w b) (erase (erase J (j i)) (j l)))) :=
                    by have := of_decide_eq_false hrel; omega
                  have hle5 : P.rk (ins (w a) (ins (w b) (erase (erase J (j i)) (j l)))) ≤ 5 := by
                    have := rk_le_rank P (ins (w a) (ins (w b) (erase (erase J (j i)) (j l)))); rw [hP.2.1] at this; exact this
                  refine List.mem_filter.mpr ⟨List.mem_finRange (j l), ?_⟩
                  rw [Bool.and_eq_true]
                  have hne_li : j l ≠ j i := fun h => hne (hj_inj l i h).symm
                  refine ⟨by unfold erase; simp [hj_mem l, hne_li], decide_eq_true (by omega)⟩
                · intro y hy
                  have hJy : J y = true := erase_sub J (j i) y ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hy).2).1
                  obtain ⟨l, rfl⟩ := hj_surj y hJy
                  cases hf : (List.finRange 5).find? (fun l' => decide (j l' = j l)) with
                  | none => exfalso; exact List.find?_eq_none.mp hf l (List.mem_finRange l) (by simp)
                  | some l' => have hfs := List.find?_some hf; exact of_decide_eq_true hfs
                · intro l _
                  cases hf : (List.finRange 5).find? (fun l' => decide (j l' = j l)) with
                  | none => exfalso; exact List.find?_eq_none.mp hf l (List.mem_finRange l) (by simp)
                  | some l' => have hfs := List.find?_some hf; exact hj_inj l' l (of_decide_eq_true hfs)
              rw [hcomp]
              have htot : ∀ (ls : List (Fin 5)) (p : Fin 5 → Bool), ls.countP p + ls.countP (fun x => !p x) = ls.length := by
                intro ls p; induction ls with | nil => rfl | cons x r ih => simp only [List.countP_cons, List.length_cons]; cases p x <;> simp <;> omega
              rw [htot (List.finRange 5) (fun l => rel i l), List.length_finRange]
            -- Translate via pid := findPartId rel and verify by decide on Fin 51!
            let pid := findPartId rel
            have hpid := findPartId_spec heq_rel
            have hall23 : ∀ i : Fin 5,
                (List.finRange 5).countP (fun l => partEq pid i l) = 2 ∨
                (List.finRange 5).countP (fun l => partEq pid i l) = 3 := by
              intro i
              have hc_eq : (List.finRange 5).countP (fun l => partEq pid i l) = (List.finRange 5).countP (fun l => rel i l) := by
                have aux : ∀ ls : List (Fin 5), ls.countP (fun l => partEq pid i l) = ls.countP (fun l => rel i l) := by
                  intro ls; induction ls with | nil => rfl | cons x r ih => rw [List.countP_cons, List.countP_cons, hpid i x, ih]
                exact aux (List.finRange 5)
              rw [hc_eq]
              have h5 := hblk_sz i
              rcases hsz23 i a b hab with h3 | h2
              · left; omega
              · right; omega
            have hfin51_bound : ∀ p : Fin 51,
                (∀ i : Fin 5, (List.finRange 5).countP (fun l => partEq p i l) = 2 ∨
                              (List.finRange 5).countP (fun l => partEq p i l) = 3) →
                (List.finRange 5).countP (fun i => decide ((List.finRange 5).countP (fun l => partEq p i l) = 2)) ≤ 2 := by
              decide
            have hb2 := hfin51_bound pid hall23
            have hsum_eq : sumNat ((List.finRange 5).map (fun i => f i a b)) =
                (List.finRange 5).countP (fun i => decide ((List.finRange 5).countP (fun l => partEq pid i l) = 2)) := by
              rw [← sumNat_map_ite_eq_countP]
              apply sumNat_map_congr; intro i _
              have hc_eq : (List.finRange 5).countP (fun l => partEq pid i l) = (List.finRange 5).countP (fun l => rel i l) := by
                have aux : ∀ ls : List (Fin 5), ls.countP (fun l => partEq pid i l) = ls.countP (fun l => rel i l) := by
                  intro ls; induction ls with | nil => rfl | cons x r ih => rw [List.countP_cons, List.countP_cons, hpid i x, ih]
                exact aux (List.finRange 5)
              have h5 := hblk_sz i
              unfold f
              by_cases h3 : suppSize P (erase J (j i)) (w a) (w b) = 3
              · simp [hab, h3, hc_eq, show (List.finRange 5).countP (fun l => rel i l) = 2 by omega]
              · simp [hab, h3, hc_eq, show (List.finRange 5).countP (fun l => rel i l) ≠ 2 by omega]
            rw [hsum_eq]; exact hb2
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hab)]
            have h0 : sumNat ((List.finRange 5).map (fun i => f i a b)) = sumNat ((List.finRange 5).map (fun _ => 0)) := by
              apply sumNat_map_congr; intro i _; simp [f, hab]
            rw [h0, sumNat_map_const, Nat.mul_zero]; exact Nat.le_refl 0
        -- Swap triple sum and bound by 24!
        have hUB : sumNat ((List.finRange 5).map (fun i =>
            sumNat ((List.finRange 4).map (fun a => sumNat ((List.finRange 4).map (fun b => f i a b)))))) ≤ 24 := by
          rw [sumNat_swap]
          have h1 : sumNat ((List.finRange 4).map (fun a =>
              sumNat ((List.finRange 5).map (fun i => sumNat ((List.finRange 4).map (fun b => f i a b)))))) =
              sumNat ((List.finRange 4).map (fun a =>
                sumNat ((List.finRange 4).map (fun b => sumNat ((List.finRange 5).map (fun i => f i a b)))))) := by
            apply sumNat_map_congr; intro a _; rw [sumNat_swap]
          rw [h1]
          have h2 : sumNat ((List.finRange 4).map (fun a =>
              sumNat ((List.finRange 4).map (fun b => sumNat ((List.finRange 5).map (fun i => f i a b)))))) ≤
              sumNat ((List.finRange 4).map (fun a =>
                sumNat ((List.finRange 4).map (fun b => if a ≠ b then 2 else 0)))) := by
            apply sumNat_map_le; intro a _; apply sumNat_map_le; intro b _; exact hUB_pair a b
          have h24 : sumNat ((List.finRange 4).map (fun a =>
              sumNat ((List.finRange 4).map (fun b => if a ≠ b then 2 else 0)))) = 24 := by decide
          omega
        omega
      · -- w = 5!
        have hw5 : card W = 5 := by omega
        -- Step 1: H contains a spanning 5-circuit J (if every a ∈ W were high-incidence, pigeonhole contradiction!)
        have hexJ : ∃ J : Subset n, sub J H ∧ card J = 5 ∧ IsCircuit P J := by
          rcases witness_at_basis hP hH hI_ind hI_card hI_sub ha0W with
            ⟨b1, b2, b3, u1, u2, u3, hb1a, hb2a, hb3a, hb12, hb13, hb23, hb1W, hb2W, hb3W,
             hu1, hu2, hu3, hu12, hu13, hu23, _, _, _, hI12, hI13, _⟩ |
            ⟨_, _, _, _, J, _, _, _, _, _, _, _, _, _, _, _, hJs, hJc, hJci⟩
          · -- a0 is high-incidence with 3 pairwise nonadjacent neighbors b1, b2, b3.
            -- Check b1: if b1 were ALSO high-incidence, its 3 neighbors in W \ {b1, b2, b3} would need size ≥ 3,
            -- contradicting card (W \ {b1, b2, b3}) = 5 - 3 = 2!
            rcases witness_at_basis hP hH hI_ind hI_card hI_sub hb1W with
              ⟨c1, c2, c3, v1, v2, v3, hc1b1, hc2b1, hc3b1, hc12, hc13, hc23, hc1W, hc2W, hc3W,
               hv1, hv2, hv3, _, _, _, hIc1, hIc2, hIc3, _, _, _⟩ |
              ⟨_, _, _, _, J, _, _, _, _, _, _, _, _, _, _, _, hJs, hJc, hJci⟩
            · exfalso
              have hs12 := suppSize_eq_two_of_pair hu1 hu2 hu12 hI12
              have hs13 := suppSize_eq_two_of_pair hu1 hu3 hu13 hI13
              have hsc1 := suppSize_eq_three_of_omit hI_card hv1 hIc1
              have hsc2 := suppSize_eq_three_of_omit hI_card hv2 hIc2
              have hsc3 := suppSize_eq_three_of_omit hI_card hv3 hIc3
              have hne : ∀ c, suppSize P I b1 c = 3 → c ≠ b1 ∧ c ≠ b2 ∧ c ≠ b3 := by
                intro c hsc
                refine ⟨fun h => by
                  subst h
                  -- suppSize P I c c = 0 (since ins c (ins c _) has rank ≤ 5 and ins c (erase I x) ⊆ ins c I has card 4!)
                  unfold suppSize at hsc
                  have h0 : card (fun x => I x && decide (P.rk (ins c (ins c (erase I x))) = 5)) = 0 := by
                    rw [card_eq_zero_iff]; apply subset_ext; intro x; unfold emptySet
                    cases hIx : I x
                    · rfl
                    · simp only [Bool.true_and]; apply decide_eq_false
                      have hle := P.rk_le_card (ins c (ins c (erase I x)))
                      have hins_idem : ins c (ins c (erase I x)) = ins c (erase I x) := by
                        apply subset_ext; intro y; unfold ins; cases decide (y = c) <;> rfl
                      rw [hins_idem] at hle ⊢
                      have hcer := card_erase_of_true hIx
                      have hc_ins : card (ins c (erase I x)) ≤ card (erase I x) + 1 := by
                        cases hc_er : erase I x c
                        · rw [card_ins_of_false hc_er]; exact Nat.le_refl _
                        · rw [ins_eq_self hc_er]; omega
                      omega
                  omega,
                  fun h => by subst h; omega, fun h => by subst h; omega⟩
              have ⟨_, hc1b2, hc1b3⟩ := hne c1 hsc1
              have ⟨_, hc2b2, hc2b3⟩ := hne c2 hsc2
              have ⟨_, hc3b2, hc3b3⟩ := hne c3 hsc3
              -- Now {b1, b2, b3, c1, c2, c3} are 6 distinct elements of W, contradicting card W = 5!
              have hsub6 : sub (ins b1 (ins b2 (ins b3 (ins c1 (ins c2 (sing c3)))))) W := by
                intro x hx; unfold ins sing at hx
                rcases (Bool.or_eq_true _ _).mp hx with h1 | hx
                · rw [of_decide_eq_true h1]; exact hb1W
                · rcases (Bool.or_eq_true _ _).mp hx with h2 | hx
                  · rw [of_decide_eq_true h2]; exact hb2W
                  · rcases (Bool.or_eq_true _ _).mp hx with h3 | hx
                    · rw [of_decide_eq_true h3]; exact hb3W
                    · rcases (Bool.or_eq_true _ _).mp hx with h4 | hx
                      · rw [of_decide_eq_true h4]; exact hc1W
                      · rcases (Bool.or_eq_true _ _).mp hx with h5 | h6
                        · rw [of_decide_eq_true h5]; exact hc2W
                        · rw [of_decide_eq_true h6]; exact hc3W
              have hc6 : card (ins b1 (ins b2 (ins b3 (ins c1 (ins c2 (sing c3)))))) = 6 := by
                rw [card_ins_of_false (by unfold ins sing; simp [hb12, hb13, hc1b1.symm, hc2b1.symm, hc3b1.symm]),
                    card_ins_of_false (by unfold ins sing; simp [hb23, hc1b2.symm, hc2b2.symm, hc3b2.symm]),
                    card_ins_of_false (by unfold ins sing; simp [hc1b3.symm, hc2b3.symm, hc3b3.symm]),
                    card_ins_of_false (by unfold ins sing; simp [hc12, hc13]),
                    card_ins_of_false (by unfold sing; simp [hc23]), card_sing]
              have := card_mono hsub6; omega
            · exact ⟨J, hJs, hJc, hJci⟩
          · exact ⟨J, hJs, hJc, hJci⟩
        obtain ⟨J, hJ_sub, hJ_card, hJ_circ⟩ := hexJ
        obtain ⟨j, hj_inj, hj_mem, hj_surj⟩ := exists_enum_subset hJ_card
        obtain ⟨w, hw_inj, hw_mem, hw_surj⟩ := exists_enum_subset hw5
        -- Step 2: Build the partition array pi : Fin 10 → Fin 51 and verify ValidArray pi!
        let rel : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Bool := fun a b i l =>
          decide (i = l) || decide (P.rk (ins (w a) (ins (w b) (erase (erase J (j i)) (j l)))) < 5)
        have hrel_comm : ∀ a b i l : Fin 5, rel a b i l = rel b a i l := by
          intro a b i l; unfold rel
          have hcomm : ins (w a) (ins (w b) (erase (erase J (j i)) (j l))) =
              ins (w b) (ins (w a) (erase (erase J (j i)) (j l))) := by
            apply subset_ext; intro x; unfold ins; cases decide (x = w a) <;> cases decide (x = w b) <;> rfl
          rw [hcomm]
        have hrel_equiv : ∀ a b : Fin 5, a ≠ b → IsNontrivialEquiv (rel a b) := fun a b hab =>
          circuit_pair_rel_equiv hP hH hJ_sub hJ_card hJ_circ j hj_inj hj_mem hj_surj
            (hw_mem a) (hw_mem b) (fun h => hab (hw_inj a b h))
        let pi : Fin 10 → Fin 51 := fun e => findPartId (rel (edgeVerts e).1 (edgeVerts e).2)
        have hpi_eq : ∀ a b i l : Fin 5, a ≠ b → partEq (pi (edgeOf a b)) i l = rel a b i l := by
          intro a b i l hab
          have he := edgeVerts_ne (edgeOf a b)
          rw [findPartId_spec (hrel_equiv _ _ he) i l]
          rcases edgeVerts_edgeOf a b hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, hrel_comm]
        -- Verify ValidArray pi!
        have hV : ValidArray pi := by
          refine ⟨fun a b c i l hab hbc hac h1 h2 => ?_, fun a i => ?_⟩
          · -- Transitivity across W via 5-line submodularity in N = P / (J \ {j i, j l})!
            rw [hpi_eq a b i l hab] at h1
            rw [hpi_eq b c i l hbc] at h2
            rw [hpi_eq a c i l hac]
            by_cases hil : i = l
            · subst hil; simp [rel]
            · unfold rel at h1 h2 ⊢
              simp only [decide_eq_false hil, Bool.false_or] at h1 h2 ⊢
              let T := erase (erase J (j i)) (j l)
              have hT_ind : P.isIndep T = true := indep_subset P (hJ_circ.2 (j i) (hj_mem i)) (erase_sub _ _)
              have hT_card : card T = 3 := by
                have h1' := card_erase_of_true (hj_mem i)
                have hne_li : j l ≠ j i := fun h => hil (hj_inj l i h).symm
                have h2' := card_erase_of_true (A := erase J (j i)) (e := j l)
                  (by unfold erase; simp [hj_mem l, hne_li])
                change card (erase (erase J (j i)) (j l)) = 3
                omega
              have hT_rk : P.rk T = 3 := by rw [(isIndep_iff P T).mp hT_ind, hT_card]
              have hT_sub_H : sub T H := sub_trans (erase_sub _ _) (sub_trans (erase_sub J _) hJ_sub)
              -- In N := contractSub P T, each w x has rank 1 (since w x ∉ H ⊇ cl T)!
              let N := contractSub P T
              have hN_sing : ∀ x : Fin 5, N.rk (sing (w x)) = 1 := by
                intro x
                have hcl : sub (cl P T) H := by have := cl_mono P hT_sub_H; rw [hH.1] at this; exact this
                have hnotH : H (w x) = false := eq_false_of_not_eq_true (hw_mem x)
                have hnotcl : cl P T (w x) = false := by
                  cases hc : cl P T (w x); rfl; exfalso; have := hcl _ hc; rw [hnotH] at this; exact Bool.noConfusion this
                unfold cl at hnotcl
                have hne : P.rk (ins (w x) T) ≠ P.rk T := of_decide_eq_false hnotcl
                have hge := P.rk_mono T (ins (w x) T) (sub_ins (w x) T)
                have hle := rk_ins_le P (w x) T
                change P.rk (union (sing (w x)) T) - P.rk T = 1
                have hu : union (sing (w x)) T = ins (w x) T := by
                  apply subset_ext; intro y; simp [union, sing, ins]
                rw [hu]; omega
              have hN_pair : ∀ x y : Fin 5, N.rk (union (sing (w x)) (sing (w y))) = P.rk (ins (w x) (ins (w y) T)) - 3 := by
                intro x y
                change P.rk (union (union (sing (w x)) (sing (w y))) T) - P.rk T = _
                have hu : union (union (sing (w x)) (sing (w y))) T = ins (w x) (ins (w y) T) := by
                  apply subset_ext; intro z; unfold union sing ins
                  cases decide (z = w x) <;> cases decide (z = w y) <;> cases T z <;> rfl
                rw [hu, hT_rk]
              have hlt1 : P.rk (ins (w a) (ins (w b) T)) < 5 := of_decide_eq_true h1
              have hlt2 : P.rk (ins (w b) (ins (w c) T)) < 5 := of_decide_eq_true h2
              have hNab : N.rk (union (sing (w a)) (sing (w b))) ≤ 1 := by rw [hN_pair]; omega
              have hNbc : N.rk (union (sing (w b)) (sing (w c))) ≤ 1 := by rw [hN_pair]; omega
              have hsm := N.rk_submod (union (sing (w a)) (sing (w b))) (union (sing (w b)) (sing (w c)))
              have hsub_i : sub (sing (w b)) (inter (union (sing (w a)) (sing (w b))) (union (sing (w b)) (sing (w c)))) := by
                intro z hz; unfold sing at hz; unfold inter union sing; rw [of_decide_eq_true hz]; simp
              have hsub_u : sub (union (sing (w a)) (sing (w c)))
                  (union (union (sing (w a)) (sing (w b))) (union (sing (w b)) (sing (w c)))) := by
                intro z hz; unfold union at hz ⊢; exact ((Bool.or_eq_true _ _).mp hz).elim (fun h1' => by simp [h1']) (fun h2' => by simp [h2'])
              have hge_b : 1 ≤ N.rk (inter (union (sing (w a)) (sing (w b))) (union (sing (w b)) (sing (w c)))) := by
                rw [← hN_sing b]; exact N.rk_mono _ _ hsub_i
              have hle_ac := N.rk_mono _ _ hsub_u
              rw [hN_pair a c] at hle_ac
              have hlt3 : P.rk (ins (w a) (ins (w c) T)) < 5 := by omega
              exact decide_eq_true hlt3
          · -- Witness rule at (a, i) via witness_at_basis on Ii := erase J (j i)!
            let Ii := erase J (j i)
            have hIi_ind : P.isIndep Ii = true := hJ_circ.2 (j i) (hj_mem i)
            have hIi_card : card Ii = 4 := by have := card_erase_of_true (hj_mem i); change card (erase J (j i)) = 4; omega
            have hIi_sub : sub Ii H := sub_trans (erase_sub J (j i)) hJ_sub
            -- Extract two witness points b1, b2 ∈ W \ {w a} and u1, u2 ∈ Ii (whether high or low!)
            have hpair : ∃ b1 b2 u1 u2 : Fin n,
                b1 ≠ w a ∧ b2 ≠ w a ∧ b1 ≠ b2 ∧ W b1 = true ∧ W b2 = true ∧
                Ii u1 = true ∧ Ii u2 = true ∧ u1 ≠ u2 ∧
                (∀ x : Fin n, Ii x = true → (P.rk (ins (w a) (ins b1 (erase Ii x))) = 5 ↔ x ≠ u1)) ∧
                (∀ x : Fin n, Ii x = true → (P.rk (ins (w a) (ins b2 (erase Ii x))) = 5 ↔ x ≠ u2)) ∧
                (∀ x : Fin n, Ii x = true → (P.rk (ins b1 (ins b2 (erase Ii x))) = 5 ↔ x = u1 ∨ x = u2)) := by
              rcases witness_at_basis hP hH hIi_ind hIi_card hIi_sub (hw_mem a) with
                ⟨b1, b2, _, u1, u2, _, h1, h2, _, h3, _, _, h4, h5, _, h6, h7, _, h8, _, _, h9, h10, _, h11, _, _⟩ |
                ⟨b1, b2, u1, u2, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, _, _⟩
              · exact ⟨b1, b2, u1, u2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
              · exact ⟨b1, b2, u1, u2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
            obtain ⟨b1, b2, u1, u2, hb1a, hb2a, hb12, hb1W, hb2W, hu1Ii, hu2Ii, hu12, hI1, hI2, hI12⟩ := hpair
            obtain ⟨b, rfl⟩ := hw_surj b1 hb1W
            obtain ⟨c, rfl⟩ := hw_surj b2 hb2W
            obtain ⟨u, rfl⟩ := hj_surj u1 (erase_sub J (j i) u1 hu1Ii)
            obtain ⟨v, rfl⟩ := hj_surj u2 (erase_sub J (j i) u2 hu2Ii)
            have hba : b ≠ a := fun h => hb1a (by rw [h])
            have hca : c ≠ a := fun h => hb2a (by rw [h])
            have hbc_ne : b ≠ c := fun h => hb12 (by rw [h])
            have hui : u ≠ i := by unfold Ii erase at hu1Ii; intro h; subst h; simp at hu1Ii
            have hvi : v ≠ i := by unfold Ii erase at hu2Ii; intro h; subst h; simp at hu2Ii
            have huv : u ≠ v := fun h => hu12 (by rw [h])
            have hmk_sz2 : ∀ (x y : Fin 5) (hxa : x ≠ a) (hyi : y ≠ i),
                (∀ z : Fin n, Ii z = true → (P.rk (ins (w a) (ins (w x) (erase Ii z))) = 5 ↔ z ≠ j y)) →
                isSz2 (pi (edgeOf a x)) i y = true := by
              intro x y hxa hyi hcond
              unfold isSz2
              rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true]
              have hmem_l : ∀ l : Fin 5, l ≠ i → Ii (j l) = true := fun l hli => by
                have hne : j l ≠ j i := fun h => hli (hj_inj l i h)
                unfold Ii erase; simp [hj_mem l, hne]
              have hrel_iff : ∀ l : Fin 5, l ≠ i → (partEq (pi (edgeOf a x)) i l = true ↔ l = y) := by
                intro l hli
                rw [hpi_eq a x i l hxa.symm]
                unfold rel; simp only [decide_eq_false hli.symm, Bool.false_or]
                have hle5 : P.rk (ins (w a) (ins (w x) (erase (erase J (j i)) (j l)))) ≤ 5 := by
                  have := rk_le_rank P (ins (w a) (ins (w x) (erase (erase J (j i)) (j l)))); rw [hP.2.1] at this; exact this
                have hiff := hcond (j l) (hmem_l l hli)
                dsimp only [Ii] at hiff
                constructor
                · intro hlt
                  have hlt' := of_decide_eq_true hlt
                  by_cases hly : l = y
                  · exact hly
                  · exfalso; have := hiff.mpr (fun h => hly (hj_inj l y h)); omega
                · intro hly; subst hly
                  apply decide_eq_true
                  by_cases h5 : P.rk (ins (w a) (ins (w x) (erase (erase J (j i)) (j l)))) = 5
                  · exfalso; exact hiff.mp h5 rfl
                  · omega
              refine ⟨⟨by simp [hyi], (hrel_iff y hyi).mpr rfl⟩, fun l _ => ?_⟩
              by_cases hli : l = i
              · simp [hli]
              · by_cases hly : l = y
                · simp [hly]
                · cases hp : partEq (pi (edgeOf a x)) i l
                  · simp
                  · exfalso; exact hly ((hrel_iff l hli).mp hp)
            have hs1 : isSz2 (pi (edgeOf a b)) i u = true := hmk_sz2 b u hba hui hI1
            have hs2 : isSz2 (pi (edgeOf a c)) i v = true := hmk_sz2 c v hca hvi hI2
            have hs3 : isSz3 (pi (edgeOf b c)) i u v = true := by
              unfold isSz3
              have hmem_l : ∀ l : Fin 5, l ≠ i → Ii (j l) = true := fun l hli => by
                have hne : j l ≠ j i := fun h => hli (hj_inj l i h)
                unfold Ii erase; simp [hj_mem l, hne]
              have hrel_iff : ∀ l : Fin 5, l ≠ i → (partEq (pi (edgeOf b c)) i l = false ↔ l = u ∨ l = v) := by
                intro l hli
                rw [hpi_eq b c i l hbc_ne]
                unfold rel; simp only [decide_eq_false hli.symm, Bool.false_or]
                have hle5 : P.rk (ins (w b) (ins (w c) (erase (erase J (j i)) (j l)))) ≤ 5 := by
                  have := rk_le_rank P (ins (w b) (ins (w c) (erase (erase J (j i)) (j l)))); rw [hP.2.1] at this; exact this
                have hiff := hI12 (j l) (hmem_l l hli)
                dsimp only [Ii] at hiff
                constructor
                · intro hf
                  have hge5 : 5 ≤ P.rk (ins (w b) (ins (w c) (erase (erase J (j i)) (j l)))) := by
                    have := of_decide_eq_false hf; omega
                  rcases hiff.mp (by omega) with heq | heq
                  · exact Or.inl (hj_inj l u heq)
                  · exact Or.inr (hj_inj l v heq)
                · intro hor
                  apply decide_eq_false
                  have h5 := hiff.mpr (hor.elim (fun e => Or.inl (by rw [e])) (fun e => Or.inr (by rw [e])))
                  omega
              have hfu : partEq (pi (edgeOf b c)) i u = false := (hrel_iff u hui).mpr (Or.inl rfl)
              have hfv : partEq (pi (edgeOf b c)) i v = false := (hrel_iff v hvi).mpr (Or.inr rfl)
              simp only [decide_eq_false hui, decide_eq_false hvi, decide_eq_false huv, hfu, hfv,
                         Bool.not_false, Bool.true_and, List.all_eq_true]
              intro l _
              by_cases hlu : l = u
              · simp [hlu]
              · by_cases hlv : l = v
                · simp [hlv]
                · by_cases hli : l = i
                  · subst hli; simp [partEq]
                  · cases hp : partEq (pi (edgeOf b c)) i l
                    · exfalso; rcases (hrel_iff l hli).mp hp with rfl | rfl
                      · exact hlu rfl
                      · exact hlv rfl
                    · simp
            by_cases hord : b.val < c.val
            · exact ⟨b, c, u, v, hord, hba, hca, hui, hvi, huv, hs1, hs2, hs3⟩
            · have hord' : c.val < b.val := by have : b.val ≠ c.val := fun h => hbc_ne (Fin.ext h); omega
              have hs3' : isSz3 (pi (edgeOf c b)) i v u = true := by
                rw [edgeOf_comm c b]
                unfold isSz3 at hs3 ⊢
                have hall_sw :
                    (List.finRange 5).all (fun x => decide (x = v) || decide (x = u) || partEq (pi (edgeOf b c)) i x) =
                    (List.finRange 5).all (fun x => decide (x = u) || decide (x = v) || partEq (pi (edgeOf b c)) i x) := by
                  have aux : ∀ l : List (Fin 5),
                      l.all (fun x => decide (x = v) || decide (x = u) || partEq (pi (edgeOf b c)) i x) =
                      l.all (fun x => decide (x = u) || decide (x = v) || partEq (pi (edgeOf b c)) i x) := by
                    intro l; induction l with
                    | nil => rfl
                    | cons x r ihr => simp only [List.all_cons, ihr]; cases decide (x = u) <;> cases decide (x = v) <;> rfl
                  exact aux (List.finRange 5)
                simp only [decide_eq_false hui, decide_eq_false hvi, decide_eq_false huv,
                           decide_eq_false huv.symm, Bool.not_false, Bool.true_and, hall_sw] at hs3 ⊢
                rw [Bool.and_comm (!partEq (pi (edgeOf b c)) i v)]
                exact hs3
              exact ⟨c, b, v, u, hord', hca, hba, hvi, hui, huv.symm, hs2, hs1, hs3'⟩
        exact no_valid_array pi hV

end StanleyRank5.CogirthSix

