import StanleyRank5.SpecGate
import StanleyRank5.Macaulay
import StanleyRank5.Colex
import StanleyRank5.MatroidBasic
import StanleyRank5.NestedColex
import StanleyRank5.CircuitAndSign
import StanleyRank5.Rank4Lemma

namespace StanleyRank5.FibrePurity

open StanleyRank5.SpecGate
open StanleyRank5.Macaulay
open StanleyRank5.Colex
open StanleyRank5.MatroidBasic
open StanleyRank5.NestedColex
open StanleyRank5.CircuitAndSign
open StanleyRank5.Rank4Lemma

private theorem ofNat_add (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by omega

private theorem ofNat_zero : ((0 : Nat) : Int) = 0 := rfl

private theorem ofNat_one : ((1 : Nat) : Int) = 1 := rfl

private theorem ofNat_mul (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ofNat_add, ih, ofNat_add, ofNat_one, Int.add_mul, Int.one_mul]

/-- Cardinality of `consSubset b S`. -/
private theorem card_consSubset {m : Nat} (b : Bool) (S : Subset m) :
    card (consSubset b S) = (if b then 1 else 0) + card S := by
  unfold card
  have hfr : List.finRange (m + 1) = (0 : Fin (m + 1)) :: (List.finRange m).map Fin.succ := by
    rw [List.finRange_succ]
  rw [hfr, List.countP_cons, List.countP_map]
  have h0 : consSubset b S (0 : Fin (m + 1)) = b := rfl
  have hs : (consSubset b S) ∘ Fin.succ = S := by
    funext i; rfl
  rw [h0, hs]
  cases b <;> simp <;> omega

/-- Bijection preserves `sumInt` over nodup lists. -/
private theorem sumInt_map_eq_of_nodup_bij {α β : Type} {l1 : List α} {l2 : List β}
    (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (toB : α → β) (toA : β → α)
    (h1 : ∀ a ∈ l1, toB a ∈ l2)
    (h2 : ∀ b ∈ l2, toA b ∈ l1)
    (h3 : ∀ a ∈ l1, toA (toB a) = a)
    (h4 : ∀ b ∈ l2, toB (toA b) = b)
    {f : α → Int} {g : β → Int}
    (hfg : ∀ a ∈ l1, f a = g (toB a)) :
    sumInt (l1.map f) = sumInt (l2.map g) := by
  classical
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b _ => exact absurd (h2 b List.mem_cons_self) List.not_mem_nil
  | cons a r ih =>
    have ⟨hna, hndr⟩ := List.nodup_cons.mp hnd1
    have hba : toB a ∈ l2 := h1 a List.mem_cons_self
    let l2' := l2.filter (fun y => decide (y ≠ toB a))
    have hsplit : sumInt (l2.map g) = g (toB a) + sumInt (l2'.map g) := by
      have aux : ∀ l : List β, l.Nodup → toB a ∈ l →
          sumInt (l.map g) = g (toB a) + sumInt ((l.filter (fun y => decide (y ≠ toB a))).map g) := by
        intro l hnd hm
        induction l with
        | nil => exact absurd hm List.not_mem_nil
        | cons x xs ihx =>
          have ⟨hnx, hndxs⟩ := List.nodup_cons.mp hnd
          rw [List.map_cons, sumInt_cons, List.filter_cons]
          rw [List.mem_cons] at hm
          rcases hm with rfl | hmem
          · have hflt : xs.filter (fun y => decide (y ≠ toB a)) = xs := by
              apply List.filter_eq_self.mpr
              intro y hy
              exact decide_eq_true (fun heq => hnx (heq ▸ hy))
            have hdec : decide (toB a ≠ toB a) = false := decide_eq_false (fun h => h rfl)
            rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hflt]
          · have hne : x ≠ toB a := fun heq => hnx (heq ▸ hmem)
            have hdec : decide (x ≠ toB a) = true := decide_eq_true hne
            rw [hdec]; simp only [↓reduceIte, List.map_cons, sumInt_cons]
            rw [ihx hndxs hmem]; omega
      exact aux l2 hnd2 hba
    rw [List.map_cons, sumInt_cons, hsplit, hfg a List.mem_cons_self]
    congr 1
    apply ih hndr (nodup_filter hnd2 _)
    · intro x hx
      refine List.mem_filter.mpr ⟨h1 x (List.mem_cons_of_mem a hx), decide_eq_true ?_⟩
      intro heq
      have hxa : x = a := by
        have := congrArg toA heq
        rw [h3 x (List.mem_cons_of_mem a hx), h3 a List.mem_cons_self] at this
        exact this
      exact hna (hxa ▸ hx)
    · intro y hy
      have ⟨hyl2, hyne⟩ := List.mem_filter.mp hy
      have hmem := h2 y hyl2
      rw [List.mem_cons] at hmem
      rcases hmem with heq | hr
      · exfalso
        have : y = toB a := by rw [← h4 y hyl2, heq]
        exact (of_decide_eq_true hyne) this
      · exact hr
    · intro x hx; exact h3 x (List.mem_cons_of_mem a hx)
    · intro y hy; exact h4 y (List.mem_filter.mp hy).1
    · intro x hx; exact hfg x (List.mem_cons_of_mem a hx)

private theorem hTransform_congr (r : Nat) (f g : Nat → Int) (h : ∀ i, f i = g i) (j : Nat) :
    hTransform r f j = hTransform r g j := by
  unfold hTransform
  apply sumInt_map_congr; intro i _; rw [h i]

private theorem hTransform_zero_fn (r j : Nat) :
    hTransform r (fun _ => (0 : Int)) j = 0 := by
  unfold hTransform
  apply sumInt_map_zero; intro i _; simp

private theorem hTransform_scale (r : Nat) (c : Int) (f : Nat → Int) (j : Nat) :
    hTransform r (fun i => c * f i) j = c * hTransform r f j := by
  unfold hTransform
  have hmul : ∀ l : List Int, c * sumInt l = sumInt (l.map (fun x => c * x)) := by
    intro l; induction l with
    | nil => simp [sumInt]
    | cons x xs ih => simp only [sumInt_cons, List.map_cons, Int.mul_add, ih]
  rw [hmul, List.map_map]
  apply sumInt_map_congr; intro i _
  change negOnePow (j - i) * (binom (r - i) (j - i) : Int) * (c * f i) =
    c * (negOnePow (j - i) * (binom (r - i) (j - i) : Int) * f i)
  rw [← Int.mul_assoc, Int.mul_comm (negOnePow (j - i) * (binom (r - i) (j - i) : Int)) c, Int.mul_assoc]

private theorem hTransform_neg_fn (r : Nat) (f : Nat → Int) (j : Nat) :
    hTransform r (fun i => -f i) j = -hTransform r f j := by
  have h1 : hTransform r (fun i => -f i) j = hTransform r (fun i => (-1 : Int) * f i) j :=
    hTransform_congr r _ _ (fun i => by omega) j
  rw [h1, hTransform_scale]; omega

private theorem hTransform_delta_top (m : Nat) (c : Int) (j : Nat) :
    hTransform m (fun i => if i = m then c else 0) j = if j = m then c else 0 := by
  unfold hTransform
  by_cases hjm : j = m
  · rw [hjm]
    simp only [↓reduceIte]
    have hz : ∀ t : Nat, t ≤ m →
        sumInt ((List.range t).map (fun i => negOnePow (m - i) * (binom (m - i) (m - i) : Int) * (if i = m then c else 0))) = 0 := by
      intro t ht; induction t with
      | zero => rfl
      | succ t iht =>
        rw [List.range_succ, List.map_append, sumInt_append, List.map_singleton, sumInt_cons, sumInt_nil, iht (by omega)]
        simp [show t ≠ m by omega]
    rw [List.range_succ, List.map_append, sumInt_append, List.map_singleton, sumInt_cons, sumInt_nil, hz m (Nat.le_refl m)]
    simp [negOnePow, binom]
  · simp only [hjm, ↓reduceIte]
    apply sumInt_map_zero; intro i hi
    rw [List.mem_range] at hi
    by_cases him : i = m
    · subst him
      have hlt : i - i < j - i := by omega
      rw [binom_eq_zero_of_lt hlt]; simp
    · simp [him]

/-! # Section 1: Monomial Box Arithmetic & Finite Inclusion-Exclusion -/

/-- Zero monomial in `n` variables. -/
def zeroMono {n : Nat} : Monomial n := fun _ => 0

/-- Coordinatewise sum of two monomials. -/
def addMono {n : Nat} (u v : Monomial n) : Monomial n := fun i => u i + v i

/-- Coordinatewise difference `u - v` (truncated at 0). -/
def subMono {n : Nat} (u v : Monomial n) : Monomial n := fun i => u i - v i

/-- Restrict a monomial `u` to coordinates in `S` (zero outside `S`). -/
def restrictMono {n : Nat} (S : Subset n) (u : Monomial n) : Monomial n :=
  fun i => if S i then u i else 0

/-- Predicate asserting `u` is supported on `S` (`u i = 0` for `i ∉ S`). -/
def SupportedOn {n : Nat} (S : Subset n) (u : Monomial n) : Prop :=
  ∀ i : Fin n, S i = false → u i = 0

/-- Decidable Boolean check that `u` is supported on `S`. -/
def supportedOnB {n : Nat} (S : Subset n) (u : Monomial n) : Bool :=
  (List.finRange n).all (fun i => S i || decide (u i = 0))

theorem supportedOnB_iff {n : Nat} (S : Subset n) (u : Monomial n) :
    supportedOnB S u = true ↔ SupportedOn S u := by
  unfold supportedOnB SupportedOn
  rw [List.all_eq_true]
  constructor
  · intro h i hSi
    have h1 := h i (List.mem_finRange i)
    rw [hSi, Bool.false_or] at h1
    exact of_decide_eq_true h1
  · intro h i _
    cases hSi : S i
    · simp [h i hSi]
    · simp

theorem monoDeg_eq_sumNat {n : Nat} (u : Monomial n) :
    monoDeg u = sumNat ((List.finRange n).map u) := by
  unfold monoDeg
  have aux : ∀ (l : List (Fin n)) (acc : Nat),
      l.foldl (fun a i => a + u i) acc = acc + sumNat (l.map u) := by
    intro l
    induction l with
    | nil => intro acc; simp [sumNat]
    | cons x r ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, sumNat_cons]
      rw [ih (acc + u x)]; omega
  have h := aux (List.finRange n) 0
  omega

theorem monoDeg_zero {n : Nat} : monoDeg (zeroMono (n := n)) = 0 := by
  rw [monoDeg_eq_sumNat]
  have aux : ∀ l : List (Fin n), sumNat (l.map (zeroMono (n := n))) = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons _ r ih => simp [List.map_cons, sumNat_cons, zeroMono, ih]
  exact aux (List.finRange n)

theorem monoDeg_add {n : Nat} (u v : Monomial n) :
    monoDeg (addMono u v) = monoDeg u + monoDeg v := by
  rw [monoDeg_eq_sumNat, monoDeg_eq_sumNat, monoDeg_eq_sumNat]
  have aux : ∀ l : List (Fin n),
      sumNat (l.map (addMono u v)) = sumNat (l.map u) + sumNat (l.map v) := by
    intro l; induction l with
    | nil => rfl
    | cons x r ih => simp only [List.map_cons, sumNat_cons, addMono, ih]; omega
  exact aux (List.finRange n)

theorem monoDeg_le_of_divides {n : Nat} {u v : Monomial n} (h : monoDivides u v) :
    monoDeg u ≤ monoDeg v := by
  rw [monoDeg_eq_sumNat, monoDeg_eq_sumNat]
  have aux : ∀ l : List (Fin n), sumNat (l.map u) ≤ sumNat (l.map v) := by
    intro l; induction l with
    | nil => exact Nat.le_refl 0
    | cons x r ih =>
      simp only [List.map_cons, sumNat_cons]
      have hx := h x; omega
  exact aux (List.finRange n)

theorem monoDeg_split_subset {n : Nat} (S : Subset n) (u : Monomial n) :
    monoDeg u = monoDeg (restrictMono S u) + monoDeg (restrictMono (compl S) u) := by
  have heq : u = addMono (restrictMono S u) (restrictMono (compl S) u) := by
    funext i; unfold addMono restrictMono compl
    cases S i <;> simp
  have h := monoDeg_add (restrictMono S u) (restrictMono (compl S) u)
  rw [← heq] at h; exact h

theorem monoDeg_update {n : Nat} (u : Monomial n) (i : Fin n) (k : Nat) :
    monoDeg (fun x => if x = i then k else u x) + u i = monoDeg u + k := by
  rw [monoDeg_eq_sumNat, monoDeg_eq_sumNat]
  have aux : ∀ l : List (Fin n), l.Nodup → i ∈ l →
      sumNat (l.map (fun x => if x = i then k else u x)) + u i = sumNat (l.map u) + k := by
    intro l hnd hmem
    induction l with
    | nil => exact absurd hmem List.not_mem_nil
    | cons a r ih =>
      have ⟨hna, hndr⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, sumNat_cons]
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hr
      · have hrest : r.map (fun x => if x = i then k else u x) = r.map u := by
          apply List.map_congr_left
          intro x hx
          have hne : x ≠ i := fun h => hna (by rw [← h]; exact hx)
          simp [hne]
        rw [hrest]; simp; omega
      · have hne : a ≠ i := fun h => hna (by rw [h]; exact hr)
        simp only [hne, ↓reduceIte]
        have := ih hndr hr; omega
  exact aux (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)

theorem monoDeg_indicator {n : Nat} (A : Subset n) :
    monoDeg (fun i => if A i then 1 else 0) = card A := by
  rw [monoDeg_eq_sumNat]; unfold card
  have aux : ∀ l : List (Fin n), sumNat (l.map (fun i => if A i then 1 else 0)) = l.countP A := by
    intro l; induction l with
    | nil => rfl
    | cons x r ih =>
      rw [List.map_cons, sumNat_cons, List.countP_cons, ih]
      cases A x <;> simp <;> omega
  exact aux (List.finRange n)

/-- Product box of monomials supported on a duplicate-free list `l` with `u i < bound i` for `i ∈ l`. -/
def boxMonosAux {n : Nat} (bound : Fin n → Nat) : List (Fin n) → List (Monomial n)
  | [] => [zeroMono]
  | i :: rest =>
    (List.range (bound i)).flatMap (fun k =>
      (boxMonosAux bound rest).map (fun u => fun x => if x = i then k else u x))

/-- All monomials supported on `Q` strictly bounded coordinatewise by `bound`. -/
def boxMonos {n : Nat} (Q : Subset n) (bound : Fin n → Nat) : List (Monomial n) :=
  boxMonosAux bound ((List.finRange n).filter Q)

theorem mem_boxMonosAux_iff {n : Nat} (bound : Fin n → Nat) :
    ∀ (l : List (Fin n)), l.Nodup → ∀ (u : Monomial n),
      u ∈ boxMonosAux bound l ↔ (∀ i, i ∈ l → u i < bound i) ∧ (∀ i, i ∉ l → u i = 0) := by
  intro l hnd
  induction l with
  | nil =>
    intro u; unfold boxMonosAux; simp only [List.mem_singleton, List.not_mem_nil, false_implies, implies_true, true_and]
    constructor
    · rintro rfl i _; rfl
    · intro h; funext i; exact h i (by simp)
  | cons a r ih =>
    have ⟨hna, hndr⟩ := List.nodup_cons.mp hnd
    intro u; unfold boxMonosAux
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨k, hk, hmem⟩
      rw [List.mem_range] at hk
      rw [List.mem_map] at hmem
      obtain ⟨v, hv, rfl⟩ := hmem
      have ⟨hv1, hv2⟩ := (ih hndr v).mp hv
      refine ⟨fun i hi => ?_, fun i hni => ?_⟩
      · rw [List.mem_cons] at hi
        rcases hi with rfl | hir
        · simp [hk]
        · have hne : i ≠ a := fun h => hna (by rw [← h]; exact hir)
          simp [hne, hv1 i hir]
      · have hne : i ≠ a := fun h => hni (by rw [h]; exact List.mem_cons_self)
        have hnr : i ∉ r := fun h => hni (List.mem_cons_of_mem a h)
        simp [hne, hv2 i hnr]
    · rintro ⟨hu1, hu2⟩
      refine ⟨u a, List.mem_range.mpr (hu1 a List.mem_cons_self), ?_⟩
      rw [List.mem_map]
      let v : Monomial n := fun x => if x = a then 0 else u x
      refine ⟨v, (ih hndr v).mpr ⟨fun i hi => ?_, fun i hni => ?_⟩, ?_⟩
      · have hne : i ≠ a := fun h => hna (by rw [← h]; exact hi)
        unfold v; simp [hne, hu1 i (List.mem_cons_of_mem a hi)]
      · unfold v
        by_cases hia : i = a
        · simp [hia]
        · simp [hia, hu2 i (by intro h; rw [List.mem_cons] at h; exact h.elim hia hni)]
      · funext x; unfold v; by_cases hxa : x = a <;> simp [hxa]

theorem nodup_boxMonosAux {n : Nat} (bound : Fin n → Nat) :
    ∀ (l : List (Fin n)), l.Nodup → (boxMonosAux bound l).Nodup := by
  intro l hnd
  induction l with
  | nil => unfold boxMonosAux; exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | cons a r ih =>
    have ⟨hna, hndr⟩ := List.nodup_cons.mp hnd
    unfold boxMonosAux
    have hnd_r := ih hndr
    -- flatMap over range (bound a) of disjoint nodup maps
    have aux : ∀ ks : List Nat, ks.Nodup →
        (ks.flatMap (fun k => (boxMonosAux bound r).map (fun u => fun x => if x = a then k else u x))).Nodup := by
      intro ks hks
      induction ks with
      | nil => exact List.nodup_nil
      | cons k rest ihr =>
        have ⟨hnk, hnd_rest⟩ := List.nodup_cons.mp hks
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ihr hnd_rest, ?_⟩
        · apply nodup_map_of_inj_on hnd_r
          intro u hu v hv heq
          have hu0 := ((mem_boxMonosAux_iff bound r hndr u).mp hu).2 a hna
          have hv0 := ((mem_boxMonosAux_iff bound r hndr v).mp hv).2 a hna
          funext x
          by_cases hxa : x = a
          · subst hxa; omega
          · have hx := congrFun heq x; simp [hxa] at hx; exact hx
        · intro w1 hw1 w2 hw2 heq; subst heq
          rw [List.mem_map] at hw1; obtain ⟨u, _, rfl⟩ := hw1
          rw [List.mem_flatMap] at hw2; obtain ⟨k', hk', hw2'⟩ := hw2
          rw [List.mem_map] at hw2'; obtain ⟨v, _, hv⟩ := hw2'
          have ha := congrFun hv a; simp at ha
          exact hnk (by rw [← ha]; exact hk')
    exact aux (List.range (bound a)) List.nodup_range

theorem mem_boxMonos_iff {n : Nat} (Q : Subset n) (bound : Fin n → Nat) (u : Monomial n) :
    u ∈ boxMonos Q bound ↔ (∀ i, Q i = true → u i < bound i) ∧ SupportedOn Q u := by
  unfold boxMonos SupportedOn
  have hnd : ((List.finRange n).filter Q).Nodup := nodup_filter (List.nodup_finRange n) Q
  rw [mem_boxMonosAux_iff bound _ hnd u]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => h1 i (List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩), fun i hQi => ?_⟩
    apply h2 i; intro hm; have := (List.mem_filter.mp hm).2; rw [hQi] at this; exact Bool.noConfusion this
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => h1 i (List.mem_filter.mp hi).2, fun i hni => ?_⟩
    apply h2 i; cases hQi : Q i; rfl; exfalso; exact hni (List.mem_filter.mpr ⟨List.mem_finRange i, hQi⟩)

theorem nodup_boxMonos {n : Nat} (Q : Subset n) (bound : Fin n → Nat) :
    (boxMonos Q bound).Nodup :=
  nodup_boxMonosAux bound _ (nodup_filter (List.nodup_finRange n) Q)

/-- Degree-`j` layer count of `boxMonos Q bound`. -/
def boxLayerCount {n : Nat} (Q : Subset n) (bound : Fin n → Nat) (j : Nat) : Nat :=
  layerCount (boxMonos Q bound) j

/-- Convolution of two `Nat → Int` sequences at degree `j`. -/
def convInt (a b : Nat → Int) (j : Nat) : Int :=
  sumInt ((List.range (j + 1)).map (fun k => a k * b (j - k)))

theorem convInt_comm (a b : Nat → Int) (j : Nat) :
    convInt a b j = convInt b a j := by
  unfold convInt
  have aux : ∀ m : Nat,
      sumInt ((List.range (m + 1)).map (fun k => a k * b (m - k))) =
      sumInt ((List.range (m + 1)).map (fun k => b k * a (m - k))) := by
    intro m
    have hrev : ((List.range (m + 1)).map (fun k => a k * b (m - k))).reverse =
        (List.range (m + 1)).map (fun k => b k * a (m - k)) := by
      have hlen : (((List.range (m + 1)).map (fun k => a k * b (m - k))).reverse).length =
          ((List.range (m + 1)).map (fun k => b k * a (m - k))).length := by simp
      apply List.ext_getElem hlen
      intro i h1 h2
      simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map, List.length_range] at h1 h2 ⊢
      have hm : m - (m + 1 - 1 - i) = i := by omega
      have hm2 : m + 1 - 1 - i = m - i := by omega
      rw [hm, hm2, Int.mul_comm]
    have hsum_rev : ∀ l : List Int, sumInt l.reverse = sumInt l := by
      intro l; induction l with
      | nil => rfl
      | cons x r ih =>
        rw [List.reverse_cons, sumInt_append, sumInt_cons, sumInt_cons, sumInt_nil, ih]; omega
    rw [← hrev, hsum_rev]
  exact aux j

theorem convInt_assoc (a b c : Nat → Int) (j : Nat) :
    convInt (convInt a b) c j = convInt a (convInt b c) j := by
  -- Expand both sides as double sums over k1 + k2 + k3 = j
  unfold convInt
  have hL : sumInt ((List.range (j + 1)).map (fun s =>
      sumInt ((List.range (s + 1)).map (fun k => a k * b (s - k))) * c (j - s))) =
      sumInt ((List.range (j + 1)).map (fun s =>
        sumInt ((List.range (s + 1)).map (fun k => a k * (b (s - k) * c (j - s)))))) := by
    apply sumInt_map_congr; intro s _
    have hmul : ∀ l : List Int, ∀ z : Int, sumInt l * z = sumInt (l.map (fun x => x * z)) := by
      intro l z; induction l with
      | nil => simp [sumInt]
      | cons x r ih => simp only [sumInt_cons, List.map_cons, Int.add_mul, ih]
    rw [hmul, List.map_map]
    apply sumInt_map_congr; intro k _; exact Int.mul_assoc _ _ _
  have hR : sumInt ((List.range (j + 1)).map (fun k =>
      a k * sumInt ((List.range (j - k + 1)).map (fun t => b t * c (j - k - t))))) =
      sumInt ((List.range (j + 1)).map (fun k =>
        sumInt ((List.range (j - k + 1)).map (fun t => a k * (b t * c (j - k - t)))))) := by
    apply sumInt_map_congr; intro k _
    have hmul : ∀ l : List Int, ∀ z : Int, z * sumInt l = sumInt (l.map (fun x => z * x)) := by
      intro l z; induction l with
      | nil => simp [sumInt]
      | cons x r ih => simp only [sumInt_cons, List.map_cons, Int.mul_add, ih]
    rw [hmul, List.map_map]; rfl
  rw [hL, hR]
  -- Standard triangle-sum interchange by induction on j
  have tri : ∀ (N : Nat) (F : Nat → Nat → Int),
      sumInt ((List.range (N + 1)).map (fun s => sumInt ((List.range (s + 1)).map (fun k => F k (s - k))))) =
      sumInt ((List.range (N + 1)).map (fun k => sumInt ((List.range (N - k + 1)).map (fun t => F k t)))) := by
    intro N
    induction N with
    | zero => intro F; simp [List.range_succ, sumInt]
    | succ N ih =>
      intro F
      have hR1 : List.range (N + 1 + 1) = List.range (N + 1) ++ [N + 1] := List.range_succ
      rw [hR1, List.map_append, sumInt_append, List.map_singleton, sumInt_cons, sumInt_nil]
      rw [ih F]
      rw [List.map_append, sumInt_append, List.map_singleton, sumInt_cons, sumInt_nil]
      have hlast : sumInt ((List.range (N + 1 - (N + 1) + 1)).map (fun t => F (N + 1) t)) = F (N + 1) 0 := by
        simp [sumInt, List.range_succ]
      rw [hlast]
      -- Split the last term k = N + 1 off the diagonal sum on LHS
      rw [hR1, List.map_append, sumInt_append, List.map_singleton, sumInt_cons, sumInt_nil]
      have hdiag_last : N + 1 - (N + 1) = 0 := by omega
      rw [hdiag_last]
      -- Now match each k ∈ 0..N on RHS: range (N + 1 - k + 1) = range (N - k + 1) ++ [N + 1 - k]!
      have hsplit : sumInt ((List.range (N + 1)).map (fun k => sumInt ((List.range (N + 1 - k + 1)).map (fun t => F k t)))) =
          sumInt ((List.range (N + 1)).map (fun k => sumInt ((List.range (N - k + 1)).map (fun t => F k t)))) +
          sumInt ((List.range (N + 1)).map (fun k => F k (N + 1 - k))) := by
        rw [← sumInt_map_add]
        apply sumInt_map_congr; intro k hk
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
        have hstep : N + 1 - k + 1 = (N - k + 1) + 1 := by omega
        rw [hstep, List.range_succ, List.map_append, sumInt_append, List.map_singleton, sumInt_cons, sumInt_nil]
        have heq : N - k + 1 = N + 1 - k := by omega
        rw [heq]; omega
      rw [hsplit]; omega
  have htri := tri j (fun k t => a k * (b t * c (j - (k + t))))
  have h1 : sumInt ((List.range (j + 1)).map (fun s =>
      sumInt ((List.range (s + 1)).map (fun k => a k * (b (s - k) * c (j - s)))))) =
      sumInt ((List.range (j + 1)).map (fun s =>
        sumInt ((List.range (s + 1)).map (fun k => a k * (b (s - k) * c (j - (k + (s - k)))))))) := by
    apply sumInt_map_congr; intro s _
    apply sumInt_map_congr; intro k hk
    have hks : k ≤ s := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
    rw [show k + (s - k) = s by omega]
  have h2 : sumInt ((List.range (j + 1)).map (fun k =>
      sumInt ((List.range (j - k + 1)).map (fun t => a k * (b t * c (j - (k + t))))))) =
      sumInt ((List.range (j + 1)).map (fun k =>
        sumInt ((List.range (j - k + 1)).map (fun t => a k * (b t * c (j - k - t)))))) := by
    apply sumInt_map_congr; intro k _
    apply sumInt_map_congr; intro t _
    rw [Nat.sub_add_eq]
  rw [h1, htri, h2]

theorem convInt_unit_left (b : Nat → Int) (j : Nat) :
    convInt (fun k => if k = 0 then 1 else 0) b j = b j := by
  unfold convInt
  have h0 : List.range (j + 1) = 0 :: (List.range j).map (· + 1) := by
    induction j with
    | zero => rfl
    | succ m ih =>
      calc List.range (m + 1 + 1)
          = List.range (m + 1) ++ [m + 1] := List.range_succ
        _ = (0 :: (List.range m).map (· + 1)) ++ [m + 1] := by rw [ih]
        _ = 0 :: ((List.range m ++ [m]).map (· + 1)) := by simp
        _ = 0 :: (List.range (m + 1)).map (· + 1) := by rw [← List.range_succ]
  rw [h0, List.map_cons, sumInt_cons]
  have hz : sumInt (((List.range j).map (· + 1)).map (fun k => (if k = 0 then (1 : Int) else 0) * b (j - k))) = 0 := by
    rw [List.map_map]
    have aux : ∀ l : List Nat, sumInt (l.map (fun x => (if x + 1 = 0 then (1 : Int) else 0) * b (j - (x + 1)))) = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons a r ih => rw [List.map_cons, sumInt_cons, ih]; simp
    exact aux (List.range j)
  rw [hz]; simp

/-- Layer count of a direct-product list of monomials supported on disjoint subsets. -/
theorem layerCount_disjoint_prod {n : Nat} {S1 S2 : Subset n} (hdisj : inter S1 S2 = emptySet)
    (L1 L2 L : List (Monomial n))
    (hnd1 : L1.Nodup) (hnd2 : L2.Nodup) (hnd : L.Nodup)
    (hsup1 : ∀ u ∈ L1, SupportedOn S1 u) (hsup2 : ∀ v ∈ L2, SupportedOn S2 v)
    (hiff : ∀ w : Monomial n, w ∈ L ↔ ∃ u ∈ L1, ∃ v ∈ L2, w = addMono u v)
    (j : Nat) :
    (layerCount L j : Int) = convInt (fun k => (layerCount L1 k : Int)) (fun k => (layerCount L2 k : Int)) j := by
  -- Bijection between L.filter (deg = j) and flatMap_{k=0..j} (L1_k × L2_{j-k})
  let pairs := (List.range (j + 1)).flatMap (fun k =>
    (L1.filter (fun u => decide (monoDeg u = k))).flatMap (fun u =>
      (L2.filter (fun v => decide (monoDeg v = j - k))).map (fun v => (u, v))))
  have hadd_inj : ∀ u1 ∈ L1, ∀ v1 ∈ L2, ∀ u2 ∈ L1, ∀ v2 ∈ L2,
      addMono u1 v1 = addMono u2 v2 → u1 = u2 ∧ v1 = v2 := by
    intro u1 hu1 v1 hv1 u2 hu2 v2 hv2 heq
    constructor
    · funext i
      cases h1 : S1 i
      · rw [hsup1 u1 hu1 i h1, hsup1 u2 hu2 i h1]
      · have h2 : S2 i = false := by
          have := congrFun hdisj i; unfold inter emptySet at this; rw [h1] at this; simp at this; exact this
        have h := congrFun heq i; unfold addMono at h
        rw [hsup2 v1 hv1 i h2, hsup2 v2 hv2 i h2] at h; omega
    · funext i
      cases h2 : S2 i
      · rw [hsup2 v1 hv1 i h2, hsup2 v2 hv2 i h2]
      · have h1 : S1 i = false := by
          have := congrFun hdisj i; unfold inter emptySet at this; rw [h2] at this; simp at this; exact this
        have h := congrFun heq i; unfold addMono at h
        rw [hsup1 u1 hu1 i h1, hsup1 u2 hu2 i h1] at h; omega
  have hpairs_nodup : pairs.Nodup := by
    unfold pairs
    have aux_r : ∀ ks : List Nat, ks.Nodup →
        (ks.flatMap (fun k => (L1.filter (fun u => decide (monoDeg u = k))).flatMap (fun u =>
          (L2.filter (fun v => decide (monoDeg v = j - k))).map (fun v => (u, v))))).Nodup := by
      intro ks hks
      induction ks with
      | nil => exact List.nodup_nil
      | cons k rest ih =>
        have ⟨hnk, hnd_rest⟩ := List.nodup_cons.mp hks
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hnd_rest, ?_⟩
        · have aux_u : ∀ us : List (Monomial n), us.Nodup →
              (us.flatMap (fun u => (L2.filter (fun v => decide (monoDeg v = j - k))).map (fun v => (u, v)))).Nodup := by
            intro us hus; induction us with
            | nil => exact List.nodup_nil
            | cons u r ihu =>
              have ⟨hnu, hndr⟩ := List.nodup_cons.mp hus
              rw [List.flatMap_cons, List.nodup_append]
              refine ⟨nodup_map_of_inj_on (nodup_filter hnd2 _) (fun _ _ _ _ h => (Prod.mk.inj h).2), ihu hndr, ?_⟩
              intro ab1 hm1 ab2 hm2 heq; subst heq
              rw [List.mem_map] at hm1; obtain ⟨v, _, h1⟩ := hm1
              rw [List.mem_flatMap] at hm2; obtain ⟨u', hu', hm2'⟩ := hm2
              rw [List.mem_map] at hm2'; obtain ⟨v', _, h2⟩ := hm2'
              have ha : u = u' := by rw [← h1] at h2; exact (Prod.mk.inj h2).1.symm
              exact hnu (by rw [ha]; exact hu')
          exact aux_u _ (nodup_filter hnd1 _)
        · intro uv1 hm1 uv2 hm2 heq; subst heq
          rw [List.mem_flatMap] at hm1; obtain ⟨u1, hu1, hm1'⟩ := hm1
          rw [List.mem_map] at hm1'; obtain ⟨v1, _, h1⟩ := hm1'
          rw [List.mem_flatMap] at hm2; obtain ⟨k', hk', hm2'⟩ := hm2
          rw [List.mem_flatMap] at hm2'; obtain ⟨u2, hu2, hm2''⟩ := hm2'
          rw [List.mem_map] at hm2''; obtain ⟨v2, _, h2⟩ := hm2''
          have ha : u1 = u2 := by rw [← h1] at h2; exact (Prod.mk.inj h2).1.symm
          have hd1 := of_decide_eq_true (List.mem_filter.mp hu1).2
          have hd2 := of_decide_eq_true (List.mem_filter.mp hu2).2
          have hkk : k = k' := by rw [← hd1, ← hd2, ha]
          exact hnk (by rw [hkk]; exact hk')
    exact aux_r (List.range (j + 1)) List.nodup_range
  have hpairs_len : (pairs.length : Int) = convInt (fun k => (layerCount L1 k : Int)) (fun k => (layerCount L2 k : Int)) j := by
    unfold pairs convInt
    have aux_len : ∀ ks : List Nat,
        ((ks.flatMap (fun k => (L1.filter (fun u => decide (monoDeg u = k))).flatMap (fun u =>
          (L2.filter (fun v => decide (monoDeg v = j - k))).map (fun v => (u, v))))).length : Int) =
        sumInt (ks.map (fun k => (layerCount L1 k : Int) * (layerCount L2 (j - k) : Int))) := by
      intro ks; induction ks with
      | nil => rfl
      | cons k rest ih =>
        rw [List.flatMap_cons, List.length_append, ofNat_add, ih, List.map_cons, sumInt_cons]
        congr 1
        have hflat : ∀ (us : List (Monomial n)) (vs : List (Monomial n)),
            (us.flatMap (fun u => vs.map (fun v => (u, v)))).length = us.length * vs.length := by
          intro us vs; induction us with
          | nil => simp
          | cons u r ihu => rw [List.flatMap_cons, List.length_append, List.length_map, ihu, List.length_cons, Nat.succ_mul, Nat.add_comm]
        rw [hflat, ← countP_eq_length_filter, ← countP_eq_length_filter]; rfl
    exact aux_len (List.range (j + 1))
  have hbij_len : (L.filter (fun w => decide (monoDeg w = j))).length = pairs.length := by
    apply length_eq_of_nodup_bij (nodup_filter hnd _) hpairs_nodup
      (fun w => (restrictMono S1 w, restrictMono S2 w))
      (fun uv => addMono uv.1 uv.2)
    · intro w hw
      have ⟨hwL, hwd⟩ := List.mem_filter.mp hw
      have hwdeg := of_decide_eq_true hwd
      obtain ⟨u, hu, v, hv, rfl⟩ := (hiff w).mp hwL
      have hr1 : restrictMono S1 (addMono u v) = u := by
        funext i; unfold restrictMono addMono
        cases h1 : S1 i
        · simp [hsup1 u hu i h1]
        · have h2 : S2 i = false := by
            have := congrFun hdisj i; unfold inter emptySet at this; rw [h1] at this; simp at this; exact this
          simp [hsup2 v hv i h2]
      have hr2 : restrictMono S2 (addMono u v) = v := by
        funext i; unfold restrictMono addMono
        cases h2 : S2 i
        · simp [hsup2 v hv i h2]
        · have h1 : S1 i = false := by
            have := congrFun hdisj i; unfold inter emptySet at this; rw [h2] at this; simp at this; exact this
          simp [hsup1 u hu i h1]
      rw [hr1, hr2]
      have hadd_deg := monoDeg_add u v
      unfold pairs
      rw [List.mem_flatMap]; refine ⟨monoDeg u, List.mem_range.mpr (by omega), ?_⟩
      rw [List.mem_flatMap]; refine ⟨u, List.mem_filter.mpr ⟨hu, by simp⟩, ?_⟩
      rw [List.mem_map]; exact ⟨v, List.mem_filter.mpr ⟨hv, by apply decide_eq_true; omega⟩, rfl⟩
    · intro ⟨u, v⟩ hp
      unfold pairs at hp
      rw [List.mem_flatMap] at hp; obtain ⟨k, hk, hp⟩ := hp
      rw [List.mem_flatMap] at hp; obtain ⟨u', hu', hp⟩ := hp
      rw [List.mem_map] at hp; obtain ⟨v', hv', heq⟩ := hp
      injection heq with hu_eq hv_eq; subst hu_eq hv_eq
      have ⟨huL, hud⟩ := List.mem_filter.mp hu'
      have ⟨hvL, hvd⟩ := List.mem_filter.mp hv'
      have hk_le : k ≤ j := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
      refine List.mem_filter.mpr ⟨(hiff _).mpr ⟨u', huL, v', hvL, rfl⟩, ?_⟩
      apply decide_eq_true; rw [monoDeg_add, of_decide_eq_true hud, of_decide_eq_true hvd]; omega
    · intro w hw
      have ⟨hwL, _⟩ := List.mem_filter.mp hw
      obtain ⟨u, hu, v, hv, rfl⟩ := (hiff w).mp hwL
      funext i; unfold addMono restrictMono
      cases h1 : S1 i
      · cases h2 : S2 i
        · simp [h1, h2, hsup1 u hu i h1, hsup2 v hv i h2]
        · simp [h1, h2, hsup1 u hu i h1]
      · have h2 : S2 i = false := by
          have := congrFun hdisj i; unfold inter emptySet at this; rw [h1] at this; simp at this; exact this
        simp [h1, h2, hsup2 v hv i h2]
    · intro ⟨u, v⟩ hp
      unfold pairs at hp
      rw [List.mem_flatMap] at hp; obtain ⟨k, _, hp⟩ := hp
      rw [List.mem_flatMap] at hp; obtain ⟨u', hu', hp⟩ := hp
      rw [List.mem_map] at hp; obtain ⟨v', hv', heq⟩ := hp
      injection heq with hu_eq hv_eq; subst hu_eq hv_eq
      have huL := (List.mem_filter.mp hu').1
      have hvL := (List.mem_filter.mp hv').1
      apply Prod.ext
      · funext i; unfold restrictMono addMono
        cases h1 : S1 i
        · simp [h1, hsup1 u' huL i h1]
        · have h2 : S2 i = false := by
            have := congrFun hdisj i; unfold inter emptySet at this; rw [h1] at this; simp at this; exact this
          simp [h1, hsup2 v' hvL i h2]
      · funext i; unfold restrictMono addMono
        cases h2 : S2 i
        · simp [h2, hsup2 v' hvL i h2]
        · have h1 : S1 i = false := by
            have := congrFun hdisj i; unfold inter emptySet at this; rw [h2] at this; simp at this; exact this
          simp [h2, hsup1 u' huL i h1]
  rw [← hpairs_len, ← hbij_len]
  unfold layerCount
  rw [countP_eq_length_filter]

theorem boxLayerCount_empty {n : Nat} (bound : Fin n → Nat) (j : Nat) :
    (boxLayerCount (emptySet (n := n)) bound j : Int) = if j = 0 then 1 else 0 := by
  have heq : boxMonos (emptySet (n := n)) bound = [zeroMono] := by
    unfold boxMonos
    have hf : (List.finRange n).filter (emptySet (n := n)) = [] := by
      have aux : ∀ l : List (Fin n), l.filter (emptySet (n := n)) = [] := by
        intro l; induction l with | nil => rfl | cons _ r ih => simp [emptySet, ih]
      exact aux (List.finRange n)
    rw [hf]; rfl
  unfold boxLayerCount layerCount
  rw [heq, List.countP_cons, List.countP_nil, monoDeg_zero]
  by_cases hj : j = 0
  · subst hj; rfl
  · have hne : (0 : Nat) ≠ j := Ne.symm hj; simp [hne, hj]

theorem boxLayerCount_sing {n : Nat} (i : Fin n) (bound : Fin n → Nat) (j : Nat) :
    (boxLayerCount (sing i) bound j : Int) = if j < bound i then 1 else 0 := by
  have hmem_iff : ∀ u : Monomial n,
      u ∈ boxMonos (sing i) bound ↔ (u i < bound i ∧ ∀ x, x ≠ i → u x = 0) := by
    intro u; rw [mem_boxMonos_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1 i (by simp [sing]), fun x hx => h2 x (by unfold sing; simp [hx])⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx => by rw [of_decide_eq_true hx]; exact h1, fun x hx => h2 x (of_decide_eq_false hx)⟩
  let f : Nat → Monomial n := fun k x => if x = i then k else 0
  have hbij : (boxMonos (sing i) bound).filter (fun u => decide (monoDeg u = j)) =
      if j < bound i then [f j] else [] := by
    by_cases hj : j < bound i
    · simp only [hj, ↓reduceIte]
      have hnd := nodup_filter (nodup_boxMonos (sing i) bound) (fun u => decide (monoDeg u = j))
      have hfj_deg : monoDeg (f j) = j := by
        have := monoDeg_update (zeroMono (n := n)) i j
        rw [monoDeg_zero] at this; change monoDeg (f j) + 0 = 0 + j at this; omega
      have hfj_in : f j ∈ (boxMonos (sing i) bound).filter (fun u => decide (monoDeg u = j)) :=
        List.mem_filter.mpr ⟨(hmem_iff (f j)).mpr ⟨by unfold f; simp [hj], fun x hx => by unfold f; simp [hx]⟩,
          decide_eq_true hfj_deg⟩
      have hall : ∀ u, u ∈ (boxMonos (sing i) bound).filter (fun u => decide (monoDeg u = j)) → u = f j := by
        intro u hu
        have ⟨hmb, hmd⟩ := List.mem_filter.mp hu
        have ⟨_, hu0⟩ := (hmem_iff u).mp hmb
        have hdeg : monoDeg u = u i := by
          have heq : u = f (u i) := by
            funext x; unfold f; by_cases hxi : x = i
            · subst hxi; simp
            · simp [hxi, hu0 x hxi]
          have hfd : monoDeg (f (u i)) = u i := by
            have := monoDeg_update (zeroMono (n := n)) i (u i)
            rw [monoDeg_zero] at this; change monoDeg (f (u i)) + 0 = 0 + u i at this; omega
          calc monoDeg u = monoDeg (f (u i)) := congrArg monoDeg heq
            _ = u i := hfd
        have hui : u i = j := by rw [← hdeg]; exact of_decide_eq_true hmd
        funext x; unfold f; by_cases hxi : x = i
        · subst hxi; simp [hui]
        · simp [hxi, hu0 x hxi]
      cases hfl : (boxMonos (sing i) bound).filter (fun u => decide (monoDeg u = j)) with
      | nil => rw [hfl] at hfj_in; exact absurd hfj_in List.not_mem_nil
      | cons a rest =>
        rw [hfl] at hnd
        have ha : a = f j := hall a (by rw [hfl]; exact List.mem_cons_self)
        subst ha
        cases rest with
        | nil => rfl
        | cons b rest' =>
          have hb : b = f j := hall b (by rw [hfl]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          have hna := (List.nodup_cons.mp hnd).1
          exact absurd (by rw [← hb]; exact List.mem_cons_self) hna
    · simp only [hj, ↓reduceIte]
      cases hfl : (boxMonos (sing i) bound).filter (fun u => decide (monoDeg u = j)) with
      | nil => rfl
      | cons u rest =>
        exfalso
        have hu : u ∈ (boxMonos (sing i) bound).filter (fun u => decide (monoDeg u = j)) := by
          rw [hfl]; exact List.mem_cons_self
        have ⟨hmb, hmd⟩ := List.mem_filter.mp hu
        have ⟨hlt, hu0⟩ := (hmem_iff u).mp hmb
        have hdeg : monoDeg u = u i := by
          have heq : u = f (u i) := by
            funext x; unfold f; by_cases hxi : x = i
            · subst hxi; simp
            · simp [hxi, hu0 x hxi]
          have hfd : monoDeg (f (u i)) = u i := by
            have := monoDeg_update (zeroMono (n := n)) i (u i)
            rw [monoDeg_zero] at this; change monoDeg (f (u i)) + 0 = 0 + u i at this; omega
          calc monoDeg u = monoDeg (f (u i)) := congrArg monoDeg heq
            _ = u i := hfd
        have hui := of_decide_eq_true hmd
        omega
  unfold boxLayerCount layerCount
  rw [countP_eq_length_filter, hbij]
  split <;> rfl

theorem boxLayerCount_ins {n : Nat} {Q : Subset n} {i : Fin n} (hQi : Q i = false)
    (bound : Fin n → Nat) (j : Nat) :
    (boxLayerCount (ins i Q) bound j : Int) =
      convInt (fun k => (boxLayerCount (sing i) bound k : Int))
              (fun k => (boxLayerCount Q bound k : Int)) j := by
  have hdisj : inter (sing i) Q = emptySet := by
    apply subset_ext; intro x; unfold inter sing emptySet
    by_cases hxi : x = i
    · subst hxi; simp [hQi]
    · simp [hxi]
  apply layerCount_disjoint_prod hdisj (boxMonos (sing i) bound) (boxMonos Q bound) (boxMonos (ins i Q) bound)
    (nodup_boxMonos _ _) (nodup_boxMonos _ _) (nodup_boxMonos _ _)
    (fun u hu => ((mem_boxMonos_iff _ _ u).mp hu).2)
    (fun v hv => ((mem_boxMonos_iff _ _ v).mp hv).2)
  intro w; rw [mem_boxMonos_iff]
  constructor
  · rintro ⟨hb, hsup⟩
    refine ⟨restrictMono (sing i) w, ?_, restrictMono Q w, ?_, ?_⟩
    · rw [mem_boxMonos_iff]
      refine ⟨fun x hx => by unfold restrictMono; rw [hx]; exact hb x (by unfold ins; rw [of_decide_eq_true hx]; simp),
        fun x hx => by unfold restrictMono; simp [hx]⟩
    · rw [mem_boxMonos_iff]
      refine ⟨fun x hx => by unfold restrictMono; rw [hx]; exact hb x (by unfold ins; simp [hx]),
        fun x hx => by unfold restrictMono; simp [hx]⟩
    · funext x; unfold addMono restrictMono sing
      by_cases hxi : x = i
      · subst hxi; simp [hQi]
      · cases hQx : Q x
        · simp [hxi, hsup x (by unfold ins; simp [hxi, hQx])]
        · simp [hxi]
  · rintro ⟨u, hu, v, hv, rfl⟩
    have ⟨hu1, hu2⟩ := (mem_boxMonos_iff _ _ u).mp hu
    have ⟨hv1, hv2⟩ := (mem_boxMonos_iff _ _ v).mp hv
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · unfold ins at hx; unfold addMono
      rcases (Bool.or_eq_true _ _).mp hx with hxi | hQx
      · have hxe := of_decide_eq_true hxi; subst hxe
        rw [hv2 x hQi, Nat.add_zero]; exact hu1 x (by simp [sing])
      · have hne : x ≠ i := fun h => by subst h; rw [hQi] at hQx; exact Bool.noConfusion hQx
        rw [hu2 x (by unfold sing; simp [hne]), Nat.zero_add]; exact hv1 x hQx
    · unfold ins at hx; unfold addMono
      have hne : x ≠ i := by intro h; subst h; simp at hx
      have hQx : Q x = false := by cases h : Q x; rfl; simp [h] at hx
      rw [hu2 x (by unfold sing; simp [hne]), hv2 x hQx]

/-- Alternating sum over nonempty subsets of `A`: equals `1` if `A ≠ emptySet`, else `0`. -/
theorem sumInt_alt_nonempty_sub {n : Nat} (A : Subset n) :
    sumInt ((allSubsets n).map (fun L =>
      if decide (sub L A) && !decide (L = emptySet) then negOnePow (card L - 1) else 0)) =
    if A = emptySet then 0 else 1 := by
  have aux : ∀ k (X : Subset n), card X = k →
      sumInt ((allSubsets n).map (fun L =>
        if decide (sub L X) && !decide (L = emptySet) then negOnePow (card L - 1) else 0)) =
      if X = emptySet then 0 else 1 := by
    intro k
    induction k with
    | zero =>
      intro X hX0
      have hXe := card_eq_zero_iff.mp hX0
      subst hXe
      simp only [↓reduceIte]
      have hz : ∀ l : List (Subset n),
          sumInt (l.map (fun L => if decide (sub L emptySet) && !decide (L = emptySet) then negOnePow (card L - 1) else 0)) = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons L r ih =>
          rw [List.map_cons, sumInt_cons, ih]
          by_cases hL : sub L emptySet ∧ L ≠ emptySet
          · exfalso; apply hL.2; apply subset_ext; intro z; unfold emptySet
            cases hLz : L z; rfl; exact absurd (hL.1 z hLz) Bool.noConfusion
          · have hf : (decide (sub L emptySet) && !decide (L = emptySet)) = false := by
              cases h1 : decide (sub L emptySet)
              · rfl
              · cases h2 : decide (L = emptySet)
                · exfalso; exact hL ⟨of_decide_eq_true h1, of_decide_eq_false h2⟩
                · rfl
            simp [hf]
      exact hz (allSubsets n)
    | succ k ih =>
      intro X hXk
      have hXne : X ≠ emptySet := fun h => by rw [h, card_empty] at hXk; omega
      simp only [hXne, ↓reduceIte]
      obtain ⟨e, hXe, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := X) (by rw [card_empty]; omega)
      let X' := erase X e
      have hX'c : card X' = k := by have := card_erase_of_true hXe; change card X' + 1 = card X at this; omega
      -- Split L ⊆ X into (L e = false, i.e. L ⊆ X') and (L e = true, i.e. L = ins e L' with L' ⊆ X')!
      let fAll : Subset n → Int := fun L =>
        if decide (sub L X) && !decide (L = emptySet) then negOnePow (card L - 1) else 0
      let fNoE : Subset n → Int := fun L =>
        if !L e then fAll L else 0
      let fHasE : Subset n → Int := fun L =>
        if L e then fAll L else 0
      have hsplit : sumInt ((allSubsets n).map fAll) =
          sumInt ((allSubsets n).map fNoE) + sumInt ((allSubsets n).map fHasE) := by
        rw [← sumInt_map_add]
        apply sumInt_map_congr; intro L _
        unfold fNoE fHasE; cases L e <;> simp
      rw [hsplit]
      have hNoE_eq : sumInt ((allSubsets n).map fNoE) =
          sumInt ((allSubsets n).map (fun L =>
            if decide (sub L X') && !decide (L = emptySet) then negOnePow (card L - 1) else 0)) := by
        apply sumInt_map_congr; intro L _
        unfold fNoE fAll
        cases hLe : L e
        · simp only [Bool.not_false, ↓reduceIte]
          have hiff : sub L X ↔ sub L X' := by
            constructor
            · intro h z hz; unfold X' erase; have hne : z ≠ e := fun h' => by subst h'; rw [hLe] at hz; exact Bool.noConfusion hz
              simp [h z hz, hne]
            · intro h z hz; exact erase_sub X e z (h z hz)
          by_cases hs : sub L X
          · simp [hs, hiff.mp hs]
          · simp [hs, mt hiff.mpr hs]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hns : ¬ sub L X' := fun h => by
            have := h e hLe; unfold X' erase at this; simp at this
          simp [hns]
      -- Bijection L ↦ erase L e from {L : L e = true} to {L' : L' e = false}
      have hHasE_eq : sumInt ((allSubsets n).map fHasE) =
          1 - sumInt ((allSubsets n).map (fun L =>
            if decide (sub L X') && !decide (L = emptySet) then negOnePow (card L - 1) else 0)) := by
        -- Pair via involution flipE L := fun z => if z = e then !L z else L z
        let flipE : Subset n → Subset n := fun L z => if z = e then !L z else L z
        have hflip_inv : ∀ L : Subset n, flipE (flipE L) = L := by
          intro L; apply subset_ext; intro z; unfold flipE; by_cases h : z = e <;> simp [h]
        have hperm : sumInt ((allSubsets n).map fHasE) = sumInt ((allSubsets n).map (fun L => fHasE (flipE L))) := by
          exact sumInt_map_eq_of_nodup_bij (allSubsets_nodup n) (allSubsets_nodup n) flipE flipE
            (fun L _ => mem_allSubsets _) (fun L _ => mem_allSubsets _)
            (fun L _ => hflip_inv L) (fun L _ => hflip_inv L) (fun L _ => by rw [hflip_inv])
        rw [hperm]
        -- Separate L = emptySet (gives flipE emptySet = sing e → +1) from L ≠ emptySet (gives -fNoE L)!
        let gSing : Subset n → Int := fun L => if L = emptySet then 1 else 0
        let gNeg : Subset n → Int := fun L =>
          if decide (sub L X') && !decide (L = emptySet) then -negOnePow (card L - 1) else 0
        have hpt : ∀ L ∈ allSubsets n, fHasE (flipE L) = gSing L + gNeg L := by
          intro L _
          unfold fHasE fAll gSing gNeg
          cases hLe : L e
          · have hfe : flipE L e = true := by unfold flipE; simp [hLe]
            have hflip_eq : flipE L = ins e L := by
              apply subset_ext; intro z; unfold flipE ins
              by_cases hze : z = e
              · subst hze; simp [hLe]
              · simp [hze]
            have hne_ins : ins e L ≠ emptySet := fun h => by
              have := congrFun h e; simp [ins, emptySet] at this
            have hsub_iff : sub (ins e L) X ↔ sub L X' := by
              constructor
              · intro h z hz; unfold X' erase
                have hne : z ≠ e := fun h' => by subst h'; rw [hLe] at hz; exact Bool.noConfusion hz
                simp [h z (by unfold ins; simp [hz]), hne]
              · intro h z hz; unfold ins at hz
                rcases (Bool.or_eq_true _ _).mp hz with hze | hLz
                · rw [of_decide_eq_true hze]; exact hXe
                · exact erase_sub X e z (h z hLz)
            rw [hfe, hflip_eq]; simp only [↓reduceIte, hne_ins, decide_false, Bool.not_false, Bool.and_true]
            by_cases hL0 : L = emptySet
            · subst hL0
              have hs0 : sub (ins e emptySet) X := hsub_iff.mpr (sub_empty X')
              have hc1 : card (ins e emptySet) = 1 := by rw [card_ins_of_false (by rfl), card_empty]
              simp [hs0, hc1, negOnePow]
            · simp only [hL0, ↓reduceIte, decide_false, Bool.not_false, Bool.and_true]
              by_cases hs : sub L X'
              · have hs' := hsub_iff.mpr hs
                simp only [hs, hs', decide_true, ↓reduceIte]
                have hcL : card (ins e L) = card L + 1 := card_ins_of_false hLe
                have hpos : 1 ≤ card L := by
                  rcases Nat.eq_zero_or_pos (card L) with hc0 | hcp
                  · exact absurd (card_eq_zero_iff.mp hc0) hL0
                  · exact hcp
                rw [hcL]
                have hsub1 : card L + 1 - 1 = (card L - 1) + 1 := by omega
                rw [hsub1]; unfold negOnePow
                by_cases hpar : (card L - 1) % 2 = 0
                · have hpar' : ((card L - 1) + 1) % 2 ≠ 0 := by omega
                  simp [hpar, hpar']
                · have hpar' : ((card L - 1) + 1) % 2 = 0 := by omega
                  simp [hpar, hpar']
              · have hs' : ¬ sub (ins e L) X := mt hsub_iff.mp hs
                simp [hs, hs']
          · have hfe : flipE L e = false := by unfold flipE; simp [hLe]
            have hLne : L ≠ emptySet := fun h => by rw [h] at hLe; exact Bool.noConfusion hLe
            have hns : ¬ sub L X' := fun h => by have := h e hLe; unfold X' erase at this; simp at this
            simp [hfe, hLne, hns]
        rw [sumInt_map_congr hpt, sumInt_map_add]
        have hsum_sing : sumInt ((allSubsets n).map gSing) = 1 := by
          have aux1 : ∀ l : List (Subset n), l.Nodup →
              sumInt (l.map gSing) = if emptySet ∈ l then 1 else 0 := by
            intro l hnd; induction l with
            | nil => simp [sumInt]
            | cons a r ihr =>
              have ⟨hna, hndr⟩ := List.nodup_cons.mp hnd
              rw [List.map_cons, sumInt_cons, ihr hndr]
              unfold gSing
              by_cases ha : a = emptySet
              · subst ha; simp [hna]
              · simp [ha, Ne.symm ha]
          rw [aux1 (allSubsets n) (allSubsets_nodup n)]; simp [mem_allSubsets]
        have hsum_neg : sumInt ((allSubsets n).map gNeg) =
            -sumInt ((allSubsets n).map (fun L =>
              if decide (sub L X') && !decide (L = emptySet) then negOnePow (card L - 1) else 0)) := by
          have aux2 : ∀ l : List (Subset n), sumInt (l.map gNeg) =
              -sumInt (l.map (fun L => if decide (sub L X') && !decide (L = emptySet) then negOnePow (card L - 1) else 0)) := by
            intro l; induction l with
            | nil => simp [sumInt]
            | cons a r ihr =>
              rw [List.map_cons, sumInt_cons, List.map_cons, sumInt_cons, ihr]
              unfold gNeg; split <;> omega
          exact aux2 (allSubsets n)
        rw [hsum_sing, hsum_neg]; omega
      rw [hNoE_eq, hHasE_eq]; omega
  exact aux (card A) A rfl

/-- General finite inclusion-exclusion: counting elements of `xs` satisfying AT LEAST ONE
    property `P i` for `i ∈ Q`. -/
theorem ie_count_some {α : Type} {n : Nat} (xs : List α) (Q : Subset n) (P : Fin n → α → Bool) :
    (xs.countP (fun x => (List.finRange n).any (fun i => Q i && P i x)) : Int) =
    sumInt ((allSubsets n).map (fun L =>
      if decide (sub L Q) && !decide (L = emptySet) then
        negOnePow (card L - 1) * (xs.countP (fun x => (List.finRange n).all (fun i => !L i || P i x)) : Int)
      else 0)) := by
  induction xs with
  | nil =>
    simp only [List.countP_nil, ofNat_zero]
    have hz : ∀ ls : List (Subset n),
        sumInt (ls.map (fun L => if decide (sub L Q) && !decide (L = emptySet) then negOnePow (card L - 1) * (0 : Int) else 0)) = 0 := by
      intro ls; induction ls with
      | nil => rfl
      | cons L r ih => rw [List.map_cons, sumInt_cons, ih]; split <;> simp
    exact (hz (allSubsets n)).symm
  | cons a r ih =>
    rw [List.countP_cons, ofNat_add, ih]
    let A : Subset n := fun i => Q i && P i a
    have hsplit : sumInt ((allSubsets n).map (fun L =>
        if decide (sub L Q) && !decide (L = emptySet) then
          negOnePow (card L - 1) * ((a :: r).countP (fun x => (List.finRange n).all (fun i => !L i || P i x)) : Int)
        else 0)) =
        sumInt ((allSubsets n).map (fun L =>
          if decide (sub L Q) && !decide (L = emptySet) then
            negOnePow (card L - 1) * (r.countP (fun x => (List.finRange n).all (fun i => !L i || P i x)) : Int)
          else 0)) +
        sumInt ((allSubsets n).map (fun L =>
          if decide (sub L A) && !decide (L = emptySet) then negOnePow (card L - 1) else 0)) := by
      rw [← sumInt_map_add]
      apply sumInt_map_congr; intro L _
      rw [List.countP_cons, ofNat_add]
      have hsubA : sub L A ↔ (sub L Q ∧ (List.finRange n).all (fun i => !L i || P i a) = true) := by
        rw [List.all_eq_true]; unfold sub A
        constructor
        · intro h
          refine ⟨fun i hi => ((Bool.and_eq_true _ _).mp (h i hi)).1, fun i _ => ?_⟩
          cases hLi : L i
          · simp
          · simp [((Bool.and_eq_true _ _).mp (h i hLi)).2]
        · rintro ⟨hLQ, hall⟩ i hLi
          have h1 := hall i (List.mem_finRange i); rw [hLi, Bool.not_true, Bool.false_or] at h1
          simp [hLQ i hLi, h1]
      by_cases hLne : L = emptySet
      · simp [hLne]
      · by_cases hLQ : sub L Q
        · cases hall : (List.finRange n).all (fun i => !L i || P i a)
          · have hns : ¬ sub L A := fun h => by have := (hsubA.mp h).2; rw [hall] at this; exact Bool.noConfusion this
            simp [hLne, hLQ, hns]
          · have hs : sub L A := hsubA.mpr ⟨hLQ, hall⟩
            simp only [hLne, hLQ, hs, decide_true, decide_false, Bool.not_false, Bool.and_true, ↓reduceIte,
              ofNat_one, Int.mul_add, Int.mul_one]
        · have hns : ¬ sub L A := fun h => hLQ (hsubA.mp h).1
          simp [hLne, hLQ, hns]
    rw [hsplit, sumInt_alt_nonempty_sub A]
    have hany_iff : ((List.finRange n).any (fun i => Q i && P i a) = true) ↔ A ≠ emptySet := by
      rw [List.any_eq_true]; unfold A
      constructor
      · rintro ⟨i, _, hi⟩ h0; have := congrFun h0 i; unfold emptySet at this; rw [hi] at this; exact Bool.noConfusion this
      · intro hne
        exact Classical.byContradiction fun hall => hne (by
          apply subset_ext; intro i; unfold emptySet
          cases hAi : Q i && P i a
          · rfl
          · exfalso; exact hall ⟨i, List.mem_finRange i, hAi⟩)
    cases h : (List.finRange n).any (fun i => Q i && P i a)
    · have hA0 : A = emptySet := Classical.byContradiction fun hne => by
        have := hany_iff.mpr hne; rw [h] at this; exact Bool.noConfusion this
      simp [hA0]
    · have hAne : A ≠ emptySet := hany_iff.mp h
      simp [hAne]

/-! # Section 2: Fundamental Circuits, Strata, Private Blocks, and Lemma 2.1 -/

/-- Fundamental circuit basis support `P_i = C_i \ {i}` for `i ∉ B` relative to basis `B`. -/
def fundSupp {n : Nat} (M : FinMatroid n) (B : Subset n) (i : Fin n) : Subset n :=
  fun x => B x && decide (M.rk (ins i (erase B x)) = M.rank)

/-- Fundamental circuit `C_i = {i} ∪ P_i` for `i ∉ B`. -/
def fundCirc {n : Nat} (M : FinMatroid n) (B : Subset n) (i : Fin n) : Subset n :=
  ins i (fundSupp M B i)

/-- Closure intersection identity inside any independent set `B`:
    if `X, Y ⊆ B` and `i ∈ cl_M(X)` and `i ∈ cl_M(Y)`, then `i ∈ cl_M(X ∩ Y)`. -/
theorem cl_inter_of_indep_union {n : Nat} (M : FinMatroid n) {B X Y : Subset n}
    (hB : M.isIndep B = true) (hXB : sub X B) (hYB : sub Y B) {i : Fin n}
    (hX : cl M X i = true) (hY : cl M Y i = true) :
    cl M (inter X Y) i = true := by
  have hXY_sub : sub (union X Y) B := fun z hz => by
    unfold union at hz; exact ((Bool.or_eq_true _ _).mp hz).elim (hXB z) (hYB z)
  have hX_ind := indep_subset M hB hXB
  have hY_ind := indep_subset M hB hYB
  have hU_ind := indep_subset M hB hXY_sub
  have hI_ind := indep_subset M hB (sub_trans (inter_sub_left X Y) hXB)
  have hsm := M.rk_submod (ins i X) (ins i Y)
  have hu : union (ins i X) (ins i Y) = ins i (union X Y) := by
    apply subset_ext; intro z; unfold union ins; by_cases h : z = i
    · subst h; cases X z <;> cases Y z <;> simp
    · simp [decide_eq_false h]
  have hi : inter (ins i X) (ins i Y) = ins i (inter X Y) := by
    apply subset_ext; intro z; unfold inter ins; by_cases h : z = i
    · subst h; cases X z <;> cases Y z <;> simp
    · simp [decide_eq_false h]
  rw [hu, hi] at hsm
  have hrX : M.rk (ins i X) = card X := by rw [of_decide_eq_true hX, (isIndep_iff M X).mp hX_ind]
  have hrY : M.rk (ins i Y) = card Y := by rw [of_decide_eq_true hY, (isIndep_iff M Y).mp hY_ind]
  have hrU_ge : card (union X Y) ≤ M.rk (ins i (union X Y)) := by
    rw [← (isIndep_iff M _).mp hU_ind]; exact M.rk_mono (union X Y) (ins i (union X Y)) (sub_ins i _)
  have hrI_ge : card (inter X Y) ≤ M.rk (ins i (inter X Y)) := by
    rw [← (isIndep_iff M _).mp hI_ind]; exact M.rk_mono (inter X Y) (ins i (inter X Y)) (sub_ins i _)
  have hcu := card_union_add_card_inter X Y
  unfold cl; apply decide_eq_true; rw [(isIndep_iff M _).mp hI_ind]; omega

/-- For any basis `B` and `i ∉ B`, `fundCirc M B i` is a circuit of `M` (and the unique circuit in `ins i B`). -/
theorem fundCirc_isCircuit {n : Nat} (M : FinMatroid n) {B : Subset n} (hB : IsBasis M B)
    {i : Fin n} (hiB : B i = false) :
    IsCircuit M (fundCirc M B i) ∧
    ∀ C : Subset n, sub C (ins i B) → IsCircuit M C → C = fundCirc M B i := by
  let P := fundSupp M B i
  let C := fundCirc M B i
  have hPB : sub P B := fun x hx => ((Bool.and_eq_true _ _).mp hx).1
  have hP_ind : M.isIndep P = true := indep_subset M hB.1 hPB
  have hPi_false : P i = false := by cases h : P i; rfl; exfalso; have := hPB i h; rw [hiB] at this; exact Bool.noConfusion this
  -- Step 1: i ∈ cl M P by iterating cl_inter_of_indep_union over y ∈ B \ P
  have hi_clP : cl M P i = true := by
    have hstep : ∀ k (X : Subset n), sub P X → sub X B → card (sdiff X P) ≤ k → cl M X i = true → cl M P i = true := by
      intro k; induction k with
      | zero =>
        intro X hPX _ h0 hclX
        have heq : X = P := by
          have hs0 := card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
          apply subset_ext; intro z
          cases hPz : P z
          · cases hXz : X z; rfl; exfalso
            have := congrFun hs0 z; unfold sdiff emptySet at this; simp [hXz, hPz] at this
          · exact hPX z hPz
        rw [← heq]; exact hclX
      | succ k ih =>
        intro X hPX hXB hk hclX
        by_cases h0 : card (sdiff X P) = 0
        · exact ih X hPX hXB (by omega) hclX
        · obtain ⟨y, hy, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := sdiff X P) (by rw [card_empty]; omega)
          have ⟨hyX, hyP_b⟩ := (Bool.and_eq_true _ _).mp hy
          have hyP : P y = false := eq_false_of_not_eq_true hyP_b
          have hyB : B y = true := hXB y hyX
          have hclBy : cl M (erase B y) i = true := by
            unfold P fundSupp at hyP; rw [hyB, Bool.true_and] at hyP
            have hne : M.rk (ins i (erase B y)) ≠ M.rank := of_decide_eq_false hyP
            have hle := rk_le_rank M (ins i (erase B y))
            have her_rk : M.rk (erase B y) = M.rank - 1 := by
              have hind := indep_subset M hB.1 (erase_sub B y)
              rw [(isIndep_iff M _).mp hind]; have := card_erase_of_true hyB; have := hB.2; omega
            have hge := M.rk_mono (erase B y) (ins i (erase B y)) (sub_ins i _)
            unfold cl; apply decide_eq_true; omega
          have hcl_er := cl_inter_of_indep_union M hB.1 hXB (erase_sub B y) hclX hclBy
          have hinter_eq : inter X (erase B y) = erase X y := by
            apply subset_ext; intro z; unfold inter erase
            cases hXz : X z
            · rfl
            · simp [hXB z hXz]
          rw [hinter_eq] at hcl_er
          have hPX' : sub P (erase X y) := fun z hz => by
            unfold erase; have hne : z ≠ y := fun h => by subst h; rw [hyP] at hz; exact Bool.noConfusion hz
            simp [hPX z hz, hne]
          have hsd_drop : card (sdiff (erase X y) P) + 1 = card (sdiff X P) := by
            have heq : sdiff (erase X y) P = erase (sdiff X P) y := by
              apply subset_ext; intro z; unfold sdiff erase; by_cases h : z = y
              · subst h; cases X z <;> cases P z <;> simp
              · simp [decide_eq_false h]
            rw [heq]; exact card_erase_of_true hy
          exact ih (erase X y) hPX' (sub_trans (erase_sub X y) hXB) (by omega) hcl_er
    have hclB : cl M B i = true := by
      unfold cl; apply decide_eq_true
      have hrB : M.rk B = M.rank := by rw [(isIndep_iff M B).mp hB.1, hB.2]
      have hge := M.rk_mono B (ins i B) (sub_ins i B)
      have hle := rk_le_rank M (ins i B); omega
    exact hstep (card (sdiff B P)) B hPB (sub_refl B) (Nat.le_refl _) hclB
  -- Step 2: C is dependent, and every proper deletion erase C x is independent!
  have hC_dep : M.isIndep C = false := by
    cases hi : M.isIndep C
    · rfl
    · exfalso
      have h1 := (isIndep_iff M C).mp hi
      have h2 := of_decide_eq_true hi_clP
      have h3 := (isIndep_iff M P).mp hP_ind
      have h4 := card_ins_of_false hPi_false
      change M.rk (ins i P) = card (ins i P) at h1; omega
  have hC_min : ∀ x : Fin n, C x = true → M.isIndep (erase C x) = true := by
    intro x hxC
    by_cases hxi : x = i
    · subst hxi
      have her : erase C x = P := by
        apply subset_ext; intro z; dsimp only [C, P]; unfold erase fundCirc ins
        by_cases hzx : z = x
        · rw [hzx]; simp; exact hPi_false
        · simp [decide_eq_false hzx]
      rw [her]; exact hP_ind
    · have hxP : P x = true := by
        unfold C fundCirc ins at hxC; simp [hxi] at hxC; exact hxC
      have ⟨hxB, hrk_full⟩ := (Bool.and_eq_true _ _).mp hxP
      have hP_er_ind : M.isIndep (erase P x) = true := indep_subset M hP_ind (erase_sub P x)
      have herC : erase C x = ins i (erase P x) := by
        apply subset_ext; intro z; dsimp only [C, P]; unfold erase fundCirc ins
        by_cases hzx : z = x
        · rw [hzx]; simp [decide_eq_false hxi]
        · simp [decide_eq_false hzx]
      rw [herC, isIndep_iff]
      have hge : M.rk (ins i (erase P x)) = card (erase P x) + 1 := by
        have hle := rk_ins_le M i (erase P x)
        have hge0 := M.rk_mono (erase P x) (ins i (erase P x)) (sub_ins i _)
        rw [(isIndep_iff M _).mp hP_er_ind] at hle hge0
        by_cases heq : M.rk (ins i (erase P x)) = card (erase P x)
        · exfalso
          have hcl1 : cl M (erase P x) i = true := by
            unfold cl; apply decide_eq_true; rw [(isIndep_iff M _).mp hP_er_ind]; exact heq
          have hsub_er : sub (erase P x) (erase B x) := by
            intro z hz; unfold erase at hz ⊢; have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hz; simp [hPB z h1, h2]
          have hcl2 := cl_mono M hsub_er i hcl1
          have h2 := of_decide_eq_true hcl2
          have h3 : M.rk (erase B x) = M.rank - 1 := by
            have := (isIndep_iff M _).mp (indep_subset M hB.1 (erase_sub B x))
            have := card_erase_of_true hxB; have := hB.2; omega
          have h4 := of_decide_eq_true hrk_full
          have hpos : 0 < M.rank := by
            have := card_erase_of_true hxB; have := hB.2; omega
          omega
        · omega
      have hni : erase P x i = false := by unfold erase; simp [hPi_false]
      rw [card_ins_of_false hni, hge]
  have hCcirc : IsCircuit M C := ⟨hC_dep, hC_min⟩
  refine ⟨hCcirc, fun C' hC'sub hC' => ?_⟩
  have hdep_iB : M.isIndep (ins i B) = false := by
    cases h : M.isIndep (ins i B)
    · rfl
    · exfalso; have := (isIndep_iff M _).mp h; have := rk_le_rank M (ins i B)
      have := card_ins_of_false hiB; have := hB.2; omega
  obtain ⟨C0, _, _, _, huniq⟩ := fundamental_circuit M hB.1 hdep_iB
  have hCsub : sub C (ins i B) := by
    intro z hz; dsimp only [C] at hz; unfold fundCirc ins at hz; unfold ins
    exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by simp [h]) (fun h => by simp [hPB z h])
  have h1 := huniq C hCsub hCcirc
  have h2 := huniq C' hC'sub hC'
  rw [h2, ← h1]

theorem fundSupp_iff_in_cl_erase {n : Nat} (M : FinMatroid n) {B : Subset n} (hB : IsBasis M B)
    {i x : Fin n} (hxB : B x = true) :
    fundSupp M B i x = true ↔ cl M (erase B x) i = false := by
  unfold fundSupp cl
  rw [hxB, Bool.true_and]
  have her_rk : M.rk (erase B x) = M.rank - 1 := by
    have := (isIndep_iff M _).mp (indep_subset M hB.1 (erase_sub B x))
    have := card_erase_of_true hxB; have := hB.2; omega
  have hpos : 0 < M.rank := by have := card_erase_of_true hxB; have := hB.2; omega
  have hge := M.rk_mono (erase B x) (ins i (erase B x)) (sub_ins i _)
  have hle := rk_le_rank M (ins i (erase B x))
  constructor
  · intro h; have h1 := of_decide_eq_true h; apply decide_eq_false; omega
  · intro h; have h1 := of_decide_eq_false h; apply decide_eq_true; omega

/-- Basis support of a stratum `S ⊆ compl B`: `P(S) = ⋃_{i ∈ S} P_i`. -/
def stratumP {n : Nat} (M : FinMatroid n) (B S : Subset n) : Subset n :=
  fun x => (List.finRange n).any (fun i => S i && fundSupp M B i x)

/-- Ambient restriction set `A_S = S ∪ P(S)`. -/
def stratumA {n : Nat} (M : FinMatroid n) (B S : Subset n) : Subset n :=
  union S (stratumP M B S)

/-- Private block `W_i(S) = {i} ∪ {x ∈ P_i : ∀ j ∈ S \ {i}, x ∉ P_j}`. -/
def privBlock {n : Nat} (M : FinMatroid n) (B S : Subset n) (i : Fin n) : Subset n :=
  fun x => decide (x = i) ||
    (fundSupp M B i x && (List.finRange n).all (fun j => !(S j && !decide (j = i) && fundSupp M B j x)))

/-- Disjoint union of private blocks `U_S = ⋃_{i ∈ S} W_i(S)`. -/
def privUnion {n : Nat} (M : FinMatroid n) (B S : Subset n) : Subset n :=
  fun x => (List.finRange n).any (fun i => S i && privBlock M B S i x)

/-- Baseline vector `b_S` (supported on `S`): `b_S(i) = |W_i(S)|` for `i ∈ S`, else `0`. -/
def baseline {n : Nat} (M : FinMatroid n) (B S : Subset n) : Monomial n :=
  fun i => if S i then card (privBlock M B S i) else 0

/-- A stratum `S` is dead iff `U_S` is independent in `M`. -/
def isDeadB {n : Nat} (M : FinMatroid n) (B S : Subset n) : Bool :=
  M.isIndep (privUnion M B S)

/-- Stratum minor `K_S = (M | A_S) / U_S`. -/
def stratumK {n : Nat} (M : FinMatroid n) (B S : Subset n) : FinMatroid n :=
  contractSub (restrictSub M (stratumA M B S)) (privUnion M B S)

/-- Degree `d_S = rank(K_S)`. -/
def stratumDeg {n : Nat} (M : FinMatroid n) (B S : Subset n) : Nat :=
  (stratumK M B S).rank

/-- Gap `g_{T, S} = b_T - b_S|_T` (supported on `T`). -/
def stratumGap {n : Nat} (M : FinMatroid n) (B T S : Subset n) : Monomial n :=
  fun i => if T i then baseline M B T i - baseline M B S i else 0

/-- Whether monomial `a` fires stratum `T` (`∀ i ∈ T, b_T(i) ≤ a(i)`). -/
def firesB {n : Nat} (M : FinMatroid n) (B T : Subset n) (a : Monomial n) : Bool :=
  (List.finRange n).all (fun i => !T i || decide (baseline M B T i ≤ a i))

theorem firesB_iff {n : Nat} (M : FinMatroid n) (B T : Subset n) (a : Monomial n) :
    firesB M B T a = true ↔ ∀ i : Fin n, T i = true → baseline M B T i ≤ a i := by
  unfold firesB; rw [List.all_eq_true]
  constructor
  · intro h i hTi; have h1 := h i (List.mem_finRange i); rw [hTi, Bool.not_true, Bool.false_or] at h1
    exact of_decide_eq_true h1
  · intro h i _; cases hTi : T i
    · simp
    · simp [h i hTi]

theorem stratumP_sub_B {n : Nat} (M : FinMatroid n) (B S : Subset n) :
    sub (stratumP M B S) B := by
  intro x hx; unfold stratumP at hx; rw [List.any_eq_true] at hx
  obtain ⟨i, _, hi⟩ := hx
  exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hi).2).1

theorem privBlock_sub_fundCirc {n : Nat} (M : FinMatroid n) (B S : Subset n) (i : Fin n) :
    sub (privBlock M B S i) (fundCirc M B i) := by
  intro x hx; unfold privBlock at hx; unfold fundCirc ins
  rcases (Bool.or_eq_true _ _).mp hx with h1 | h2
  · simp [h1]
  · simp [((Bool.and_eq_true _ _).mp h2).1]

theorem privBlock_antitone {n : Nat} (M : FinMatroid n) (B : Subset n) {T S : Subset n}
    (hTS : sub T S) (i : Fin n) :
    sub (privBlock M B S i) (privBlock M B T i) := by
  intro x hx; unfold privBlock at hx ⊢
  rcases (Bool.or_eq_true _ _).mp hx with h1 | h2
  · simp [h1]
  · have ⟨hPi, hall⟩ := (Bool.and_eq_true _ _).mp h2
    rw [List.all_eq_true] at hall
    rw [Bool.or_eq_true]; right; rw [Bool.and_eq_true]; refine ⟨hPi, ?_⟩
    rw [List.all_eq_true]; intro j hj
    have h1 := hall j hj
    cases hTj : T j
    · simp
    · have hSj := hTS j hTj; rw [hSj] at h1; exact h1

theorem baseline_antitone {n : Nat} (M : FinMatroid n) (B : Subset n) {T S : Subset n}
    (hTS : sub T S) {i : Fin n} (hTi : T i = true) :
    baseline M B S i ≤ baseline M B T i := by
  unfold baseline; rw [hTi, hTS i hTi]; simp only [↓reduceIte]
  exact card_mono (privBlock_antitone M B hTS i)

theorem baseline_pos {n : Nat} (M : FinMatroid n) (B S : Subset n) {i : Fin n} (hSi : S i = true) :
    1 ≤ baseline M B S i := by
  unfold baseline; rw [hSi]; simp only [↓reduceIte]
  have h1 : sub (sing i) (privBlock M B S i) := fun x hx => by
    rw [of_decide_eq_true hx]; unfold privBlock; simp
  have := card_mono h1; rw [card_sing] at this; exact this

theorem fires_union {n : Nat} (M : FinMatroid n) (B T1 T2 : Subset n) (a : Monomial n)
    (h1 : firesB M B T1 a = true) (h2 : firesB M B T2 a = true) :
    firesB M B (union T1 T2) a = true := by
  rw [firesB_iff] at h1 h2 ⊢
  intro i hi; unfold union at hi
  rcases (Bool.or_eq_true _ _).mp hi with ht1 | ht2
  · exact Nat.le_trans (baseline_antitone M B (sub_union_left T1 T2) ht1) (h1 i ht1)
  · exact Nat.le_trans (baseline_antitone M B (sub_union_right T1 T2) ht2) (h2 i ht2)

theorem privBlock_disjoint {n : Nat} (M : FinMatroid n) {B S : Subset n} (hSB : sub S (compl B))
    {i j : Fin n} (hSi : S i = true) (hSj : S j = true) (hij : i ≠ j) :
    inter (privBlock M B S i) (privBlock M B S j) = emptySet := by
  apply subset_ext; intro x; unfold inter emptySet
  cases h1 : privBlock M B S i x
  · rfl
  · cases h2 : privBlock M B S j x
    · rfl
    · exfalso
      unfold privBlock at h1 h2
      rcases (Bool.or_eq_true _ _).mp h1 with hxi | h1'
      · have hx := of_decide_eq_true hxi; subst hx
        rcases (Bool.or_eq_true _ _).mp h2 with hxj | h2'
        · exact hij (of_decide_eq_true hxj)
        · have hxB : B x = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h2').1).1
          have hxC := hSB x hSi; unfold compl at hxC; rw [hxB] at hxC; exact Bool.noConfusion hxC
      · rcases (Bool.or_eq_true _ _).mp h2 with hxj | h2'
        · have hx := of_decide_eq_true hxj; subst hx
          have hxB : B x = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h1').1).1
          have hxC := hSB x hSj; unfold compl at hxC; rw [hxB] at hxC; exact Bool.noConfusion hxC
        · have ⟨hPi, halli⟩ := (Bool.and_eq_true _ _).mp h1'
          have ⟨hPj, _⟩ := (Bool.and_eq_true _ _).mp h2'
          rw [List.all_eq_true] at halli
          have hbad := halli j (List.mem_finRange j)
          simp [hSj, hij.symm, hPj] at hbad

theorem card_privUnion_eq_monoDeg_baseline {n : Nat} (M : FinMatroid n) {B S : Subset n}
    (hSB : sub S (compl B)) :
    card (privUnion M B S) = monoDeg (baseline M B S) := by
  rw [monoDeg_eq_sumNat]
  -- Partition privUnion M B S across i ∈ filter S (finRange n)
  let W : Fin n → Subset n := privBlock M B S
  have hsum : ∀ l : List (Fin n), l.Nodup → (∀ i ∈ l, S i = true) →
      card (fun x => l.any (fun i => W i x)) = sumNat (l.map (fun i => card (W i))) := by
    intro l hnd hS
    induction l with
    | nil =>
      change card emptySet = 0; exact card_empty
    | cons a r ih =>
      have ⟨hna, hndr⟩ := List.nodup_cons.mp hnd
      have hSa := hS a List.mem_cons_self
      have hSr : ∀ i ∈ r, S i = true := fun i hi => hS i (List.mem_cons_of_mem a hi)
      have hu : (fun x => (a :: r).any (fun i => W i x)) = union (W a) (fun x => r.any (fun i => W i x)) := by
        apply subset_ext; intro x; simp [List.any_cons, union]
      have hi : inter (W a) (fun x => r.any (fun i => W i x)) = emptySet := by
        apply subset_ext; intro x; unfold inter emptySet
        cases h1 : W a x
        · simp
        · cases h2 : r.any (fun i => W i x)
          · simp [h2]
          · exfalso; rw [List.any_eq_true] at h2; obtain ⟨j, hjr, hjx⟩ := h2
            have haj : a ≠ j := fun h => hna (by rw [h]; exact hjr)
            have hd := congrFun (privBlock_disjoint M hSB hSa (hSr j hjr) haj) x
            unfold inter emptySet at hd; simp [W] at h1 hjx; rw [h1, hjx] at hd; exact Bool.noConfusion hd
      have hcu := card_union_add_card_inter (W a) (fun x => r.any (fun i => W i x))
      rw [← hu, hi, card_empty] at hcu
      rw [List.map_cons, sumNat_cons, ← ih hndr hSr]; omega
  have hU_eq : privUnion M B S = fun x => ((List.finRange n).filter S).any (fun i => W i x) := by
    apply subset_ext; intro x; unfold privUnion W
    have aux : ∀ l : List (Fin n), l.any (fun i => S i && privBlock M B S i x) =
        (l.filter S).any (fun i => privBlock M B S i x) := by
      intro l; induction l with
      | nil => rfl
      | cons a r ih =>
        rw [List.any_cons, List.filter_cons]
        cases hSa : S a
        · simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, ih]
        · simp only [Bool.true_and, ↓reduceIte, List.any_cons]; rw [ih]
    exact aux (List.finRange n)
  rw [hU_eq, hsum _ (nodup_filter (List.nodup_finRange n) S) (fun i hi => (List.mem_filter.mp hi).2)]
  have hmap_eq : ∀ l : List (Fin n),
      sumNat ((l.filter S).map (fun i => card (W i))) = sumNat (l.map (baseline M B S)) := by
    intro l; induction l with
    | nil => rfl
    | cons a r ih =>
      rw [List.filter_cons, List.map_cons, sumNat_cons]
      cases hSa : S a
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]; unfold baseline; simp [hSa]
      · simp only [↓reduceIte, List.map_cons, sumNat_cons, ih]; unfold baseline; dsimp only [W]; simp [hSa]
  exact hmap_eq (List.finRange n)

theorem privUnion_sub_stratumA {n : Nat} (M : FinMatroid n) (B S : Subset n) :
    sub (privUnion M B S) (stratumA M B S) := by
  intro x hx; unfold privUnion at hx; rw [List.any_eq_true] at hx
  obtain ⟨i, _, hi⟩ := hx; have ⟨hSi, hWi⟩ := (Bool.and_eq_true _ _).mp hi
  unfold privBlock at hWi; unfold stratumA union
  rcases (Bool.or_eq_true _ _).mp hWi with h1 | h2
  · rw [of_decide_eq_true h1]; simp [hSi]
  · rw [Bool.or_eq_true]; right; unfold stratumP; rw [List.any_eq_true]
    exact ⟨i, List.mem_finRange i, by simp [hSi, ((Bool.and_eq_true _ _).mp h2).1]⟩

/-- **Lemma 2.1(1a)**: Every singleton `{i}` (`i ∉ B`) is live. -/
theorem singleton_live {n : Nat} (M : FinMatroid n) {B : Subset n} (hB : IsBasis M B)
    {i : Fin n} (hiB : B i = false) :
    isDeadB M B (sing i) = false := by
  unfold isDeadB
  have hU : privUnion M B (sing i) = fundCirc M B i := by
    apply subset_ext; intro x; unfold privUnion fundCirc ins
    cases h1 : (List.finRange n).any (fun j => sing i j && privBlock M B (sing i) j x)
    · cases h2 : decide (x = i) || fundSupp M B i x
      · rfl
      · exfalso
        have ht : (List.finRange n).any (fun j => sing i j && privBlock M B (sing i) j x) = true := by
          rw [List.any_eq_true]; refine ⟨i, List.mem_finRange i, ?_⟩
          rw [Bool.and_eq_true]; refine ⟨by simp [sing], ?_⟩
          unfold privBlock
          rcases (Bool.or_eq_true _ _).mp h2 with hxi | hPi
          · simp [hxi]
          · rw [Bool.or_eq_true]; right; rw [Bool.and_eq_true]; refine ⟨hPi, ?_⟩
            rw [List.all_eq_true]; intro j _; unfold sing; by_cases hji : j = i <;> simp [hji]
        rw [h1] at ht; exact Bool.noConfusion ht
    · rw [List.any_eq_true] at h1; obtain ⟨j, _, hj⟩ := h1
      have ⟨hji, hWj⟩ := (Bool.and_eq_true _ _).mp hj
      have heq := of_decide_eq_true hji; subst heq
      unfold privBlock at hWj
      rcases (Bool.or_eq_true _ _).mp hWj with hxi | hPi
      · simp [hxi]
      · simp [((Bool.and_eq_true _ _).mp hPi).1]
  rw [hU]
  exact (fundCirc_isCircuit M hB hiB).1.1

/-- **Lemma 2.1(1b)**: `rank(M | A_S) = card(P(S))` and `M | A_S` is coloopless; hence for dead `S`,
    `K_S = (M | A_S) / U_S` is coloopless of rank `card(P(S)) - card(U_S)`. -/
theorem stratumA_rank_and_coloopless {n : Nat} (M : FinMatroid n) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) :
    (restrictSub M (stratumA M B S)).rank = card (stratumP M B S) ∧
    IsColoopless (restrictSub M (stratumA M B S)) := by
  let A := stratumA M B S
  let P := stratumP M B S
  have hPA : sub P A := sub_union_right S P
  have hP_ind : M.isIndep P = true := indep_subset M hB.1 (stratumP_sub_B M B S)
  -- Every x ∈ A lies in cl M P!
  have hA_clP : sub A (cl M P) := by
    intro x hx; unfold A stratumA union at hx
    rcases (Bool.or_eq_true _ _).mp hx with hSx | hPx
    · have hxB : B x = false := eq_false_of_not_eq_true (hSB x hSx)
      have hCx := (fundCirc_isCircuit M hB hxB).1
      have hPx_sub : sub (fundSupp M B x) P := fun y hy => by
        unfold P stratumP; rw [List.any_eq_true]; exact ⟨x, List.mem_finRange x, by simp [hSx, hy]⟩
      have hx_clPx : cl M (fundSupp M B x) x = true := by
        unfold cl; apply decide_eq_true
        have h1 := circuit_rk hCx
        have hPi : fundSupp M B x x = false := by
          cases h : fundSupp M B x x; rfl; exfalso
          have := ((Bool.and_eq_true _ _).mp h).1; rw [hxB] at this; exact Bool.noConfusion this
        have hc := card_ins_of_false hPi
        have hPx_sub_B : sub (fundSupp M B x) B := fun y hy => ((Bool.and_eq_true _ _).mp hy).1
        have hind := indep_subset M hB.1 hPx_sub_B
        have h2 := (isIndep_iff M _).mp hind
        change M.rk (ins x (fundSupp M B x)) + 1 = card (ins x (fundSupp M B x)) at h1; omega
      exact cl_mono M hPx_sub x hx_clPx
    · exact sub_cl M P x hPx
  have hAr : (restrictSub M A).rank = card P := by
    change M.rk (inter fullSet A) = card P
    rw [inter_comm, inter_full]
    have hge : card P ≤ M.rk A := by rw [← (isIndep_iff M P).mp hP_ind]; exact M.rk_mono P A hPA
    have hle : M.rk A ≤ card P := by
      have := M.rk_mono A (cl M P) hA_clP; rw [rk_cl, (isIndep_iff M P).mp hP_ind] at this; exact this
    omega
  refine ⟨hAr, ?_⟩
  -- Colooplessness: every x ∈ A belongs to a circuit C_i ⊆ A!
  intro x hxcol
  unfold IsColoop at hxcol; rw [hAr] at hxcol
  change M.rk (inter (erase fullSet x) A) < card P at hxcol
  have hi : inter (erase fullSet x) A = erase A x := by
    apply subset_ext; intro z; unfold inter erase fullSet; cases A z <;> cases decide (z = x) <;> rfl
  rw [hi] at hxcol
  cases hAx : A x
  · rw [erase_eq_self hAx] at hxcol
    have hge : card P ≤ M.rk A := by rw [← (isIndep_iff M P).mp hP_ind]; exact M.rk_mono P A hPA
    omega
  · -- x ∈ A = S ∪ P: find i ∈ S with x ∈ fundCirc M B i ⊆ A!
    have hex_circ : ∃ i : Fin n, S i = true ∧ fundCirc M B i x = true := by
      unfold A stratumA union at hAx
      rcases (Bool.or_eq_true _ _).mp hAx with hSx | hPx
      · exact ⟨x, hSx, by unfold fundCirc ins; simp⟩
      · unfold stratumP at hPx; rw [List.any_eq_true] at hPx
        obtain ⟨i, _, hi'⟩ := hPx; have ⟨hSi, hPi⟩ := (Bool.and_eq_true _ _).mp hi'
        exact ⟨i, hSi, by unfold fundCirc ins; simp [hPi]⟩
    obtain ⟨i, hSi, hxCi⟩ := hex_circ
    have hiB : B i = false := eq_false_of_not_eq_true (hSB i hSi)
    have hCi := (fundCirc_isCircuit M hB hiB).1
    have hCi_sub : sub (fundCirc M B i) A := fun z hz => by
      unfold fundCirc ins at hz; unfold A stratumA union
      rcases (Bool.or_eq_true _ _).mp hz with hzi | hPz
      · rw [of_decide_eq_true hzi]; simp [hSi]
      · rw [Bool.or_eq_true]; right; unfold stratumP; rw [List.any_eq_true]
        exact ⟨i, List.mem_finRange i, by simp [hSi, hPz]⟩
    -- Since x ∈ C_i ⊆ A and C_i is a circuit, x ∈ cl M (erase C_i x) ⊆ cl M (erase A x)!
    have hx_clC : cl M (erase (fundCirc M B i) x) x = true := by
      unfold cl; apply decide_eq_true
      rw [ins_erase_eq hxCi]
      have h1 := circuit_rk hCi
      have h2 := (isIndep_iff M _).mp (hCi.2 x hxCi)
      have h3 := card_erase_of_true hxCi; omega
    have hx_clA : cl M (erase A x) x = true :=
      cl_mono M (fun z hz => by unfold erase at hz ⊢; have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hz; simp [hCi_sub z h1, h2]) x hx_clC
    have hrk_eq : M.rk (erase A x) = M.rk A := by
      have h1 := of_decide_eq_true hx_clA; rw [ins_erase_eq hAx] at h1; exact h1.symm
    have hge : card P ≤ M.rk A := by rw [← (isIndep_iff M P).mp hP_ind]; exact M.rk_mono P A hPA
    omega

theorem stratumK_rank_and_coloopless {n : Nat} (M : FinMatroid n) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hdead : isDeadB M B S = true) :
    stratumDeg M B S = card (stratumP M B S) - card (privUnion M B S) ∧
    card (privUnion M B S) ≤ card (stratumP M B S) ∧
    IsColoopless (stratumK M B S) := by
  have ⟨hAr, hAcol⟩ := stratumA_rank_and_coloopless M hB hSB
  have hUA := privUnion_sub_stratumA M B S
  have hU_rk : (restrictSub M (stratumA M B S)).rk (privUnion M B S) = card (privUnion M B S) := by
    rw [restrictSub_rk]
    have hi : inter (privUnion M B S) (stratumA M B S) = privUnion M B S := by
      apply subset_ext; intro z; unfold inter; cases h : privUnion M B S z; rfl; simp [hUA z h]
    rw [hi]; exact (isIndep_iff M _).mp hdead
  have hle : card (privUnion M B S) ≤ card (stratumP M B S) := by
    rw [← hU_rk, ← hAr]; exact rk_le_rank _ _
  have hrk : stratumDeg M B S = card (stratumP M B S) - card (privUnion M B S) := by
    unfold stratumDeg stratumK
    change (restrictSub M (stratumA M B S)).rk (union fullSet (privUnion M B S)) -
           (restrictSub M (stratumA M B S)).rk (privUnion M B S) = _
    have hu : union fullSet (privUnion M B S) = fullSet := by apply subset_ext; intro z; simp [union, fullSet]
    rw [hu, hU_rk]; exact congrArg (· - card (privUnion M B S)) hAr
  exact ⟨hrk, hle, coloopless_contractSub hAcol (privUnion M B S)⟩

/-- Validity of a single fibre `F_S` at a dead stratum `S` relative to an assignment `F` on proper faces. -/
def IsValidFibre {n : Nat} (M : FinMatroid n) (B : Subset n) (F : Subset n → List (Monomial n))
    (S : Subset n) : Prop :=
  IsPureOrderIdeal (stratumDeg M B S) (F S) ∧
  (∀ m ∈ F S, SupportedOn S m) ∧
  (∀ j : Nat, (layerCount (F S) j : Int) = (stratumK M B S).hCoeff j) ∧
  (∀ m ∈ F S, ∀ T : Subset n, sub T S → T ≠ emptySet → T ≠ S →
    firesB M B T (addMono (baseline M B S) m) = true →
    isDeadB M B T = true ∧
    subMono (restrictMono T (addMono (baseline M B S) m)) (baseline M B T) ∈ F T)

/-- A complete Oh fibre system on `(M, B)`: assigns a valid fibre to every dead stratum `S ⊆ compl B`. -/
def IsFibreSystem {n : Nat} (M : FinMatroid n) (B : Subset n) (F : Subset n → List (Monomial n)) : Prop :=
  ∀ S : Subset n, sub S (compl B) → S ≠ emptySet → isDeadB M B S = true → IsValidFibre M B F S

/-- **Lemma 2.1(2)**: If `S` is dead with `d_S = 0`, then `[zeroMono]` is ALWAYS a valid fibre
    regardless of the fibres on dead proper substrata (so long as every dead proper substratum contains `zeroMono`). -/
theorem rankZero_fibre_valid {n : Nat} (M : FinMatroid n) {B S : Subset n}
    (_hB : IsBasis M B) (_hSB : sub S (compl B)) (hdead : isDeadB M B S = true)
    (hd0 : stratumDeg M B S = 0)
    (F : Subset n → List (Monomial n))
    (hF0 : ∀ T : Subset n, sub T S → T ≠ emptySet → T ≠ S → isDeadB M B T = true → zeroMono ∈ F T)
    (hFS : F S = [zeroMono]) :
    IsValidFibre M B F S := by
  unfold IsValidFibre; rw [hFS]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- IsPureOrderIdeal 0 [zeroMono]
    rw [hd0]
    refine ⟨⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun u hu v hdiv => ?_⟩, List.cons_ne_nil _ _, ?_, ?_⟩
    · rw [List.mem_singleton] at hu; subst hu
      rw [List.mem_singleton]; funext i; have := hdiv i; unfold zeroMono at this ⊢; omega
    · intro u hu; rw [List.mem_singleton] at hu; subst hu; rw [monoDeg_zero]; exact Nat.le_refl 0
    · intro u hu; rw [List.mem_singleton] at hu; subst hu
      exact ⟨zeroMono, List.mem_singleton_self _, monoDeg_zero, fun _ => Nat.le_refl 0⟩
  · intro m hm; rw [List.mem_singleton] at hm; subst hm; intro _ _; rfl
  · intro j
    have hK0 : (stratumK M B S).rank = 0 := hd0
    have hK_h : (stratumK M B S).hCoeff j = if j = 0 then 1 else 0 := by
      cases j with
      | zero => rw [hCoeff_zero]; rfl
      | succ k =>
        unfold FinMatroid.hCoeff; rw [hK0]
        simp
    rw [hK_h]; unfold layerCount
    rw [List.countP_cons, List.countP_nil, monoDeg_zero]
    by_cases hj : j = 0
    · subst hj; rfl
    · have hne : (0 : Nat) ≠ j := Ne.symm hj; simp [hne, hj]
  · intro m hm T hTS hTne hTneS hfire
    rw [List.mem_singleton] at hm; subst hm
    have hadd0 : addMono (baseline M B S) zeroMono = baseline M B S := by funext i; unfold addMono zeroMono; omega
    rw [hadd0] at hfire ⊢
    -- b_S|_T ≥ b_T and b_T ≥ b_S|_T → b_T = b_S|_T → privBlock equality on T → U_T ⊆ U_S → T dead!
    have hfire' := (firesB_iff M B T (baseline M B S)).mp hfire
    have hb_eq : ∀ i : Fin n, T i = true → baseline M B T i = baseline M B S i := fun i hTi =>
      Nat.le_antisymm (hfire' i hTi) (baseline_antitone M B hTS hTi)
    have hUT_sub_US : sub (privUnion M B T) (privUnion M B S) := by
      intro x hx; unfold privUnion at hx ⊢; rw [List.any_eq_true] at hx ⊢
      obtain ⟨i, _, hi⟩ := hx; have ⟨hTi, hWiT⟩ := (Bool.and_eq_true _ _).mp hi
      have hSi := hTS i hTi
      have hsubW := privBlock_antitone M B hTS i
      have hcardW : card (privBlock M B S i) = card (privBlock M B T i) := by
        have := hb_eq i hTi; unfold baseline at this; rw [hTi, hSi] at this; simp only [↓reduceIte] at this; exact this.symm
      have hWeq := eq_of_sub_of_card_eq hsubW hcardW
      rw [← hWeq] at hWiT
      exact ⟨i, List.mem_finRange i, by simp [hSi, hWiT]⟩
    have hTdead : isDeadB M B T = true := indep_subset M hdead hUT_sub_US
    have hres0 : subMono (restrictMono T (baseline M B S)) (baseline M B T) = zeroMono := by
      funext i; unfold subMono restrictMono zeroMono
      cases hTi : T i
      · simp
      · have := hb_eq i hTi; simp; omega
    rw [hres0]
    exact ⟨hTdead, hF0 T hTS hTne hTneS hTdead⟩

/-- **Lemma 2.1(3)**: Peak-only compatibility test: if every maximal (degree-`d_S`) element of a pure
    order ideal `F_S` passes all proper-face tests, then EVERY element of `F_S` passes all proper-face tests. -/
theorem fibre_compat_of_peaks {n : Nat} (M : FinMatroid n) (B : Subset n)
    (F : Subset n → List (Monomial n)) (S : Subset n)
    (hpure : IsPureOrderIdeal (stratumDeg M B S) (F S))
    (hF_ideal : ∀ T : Subset n, sub T S → T ≠ emptySet → T ≠ S → isDeadB M B T = true → IsOrderIdeal (F T))
    (hpeaks : ∀ m ∈ F S, monoDeg m = stratumDeg M B S →
      ∀ T : Subset n, sub T S → T ≠ emptySet → T ≠ S →
        firesB M B T (addMono (baseline M B S) m) = true →
        isDeadB M B T = true ∧
        subMono (restrictMono T (addMono (baseline M B S) m)) (baseline M B T) ∈ F T) :
    ∀ m ∈ F S, ∀ T : Subset n, sub T S → T ≠ emptySet → T ≠ S →
      firesB M B T (addMono (baseline M B S) m) = true →
      isDeadB M B T = true ∧
      subMono (restrictMono T (addMono (baseline M B S) m)) (baseline M B T) ∈ F T := by
  intro m hm T hTS hTne hTneS hfire
  obtain ⟨m', hm', hm'_deg, hdiv⟩ := hpure.2.2.2 m hm
  have hfire' : firesB M B T (addMono (baseline M B S) m') = true := by
    rw [firesB_iff] at hfire ⊢
    intro i hTi; have := hfire i hTi; have := hdiv i; unfold addMono at *; omega
  have ⟨hTdead, hm'_in⟩ := hpeaks m' hm' hm'_deg T hTS hTne hTneS hfire'
  refine ⟨hTdead, (hF_ideal T hTS hTne hTneS hTdead).2 _ hm'_in _ ?_⟩
  intro i; unfold subMono restrictMono addMono
  cases hTi : T i
  · simp
  · have := hdiv i; simp; omega

/-! # Section 3: Theorem 2.2 (Fibre-System Purity Theorem — General Rank `r ≥ 0`) -/

/-- Decidable Boolean equality on `Monomial n`. -/
def monoEqB {n : Nat} (u v : Monomial n) : Bool :=
  (List.finRange n).all (fun i => decide (u i = v i))

theorem monoEqB_iff {n : Nat} (u v : Monomial n) :
    monoEqB u v = true ↔ u = v := by
  unfold monoEqB; rw [List.all_eq_true]
  constructor
  · intro h; funext i; exact of_decide_eq_true (h i (List.mem_finRange i))
  · rintro rfl i _; simp

/-- Decidable membership of a monomial in `P*(F)` restricted to `Q ⊆ compl B`. -/
def inPStarB {n : Nat} (M : FinMatroid n) (B : Subset n)
    (F : Subset n → List (Monomial n)) (Q : Subset n) (a : Monomial n) : Bool :=
  (allSubsets n).all (fun T =>
    !(decide (sub T Q) && !decide (T = emptySet) && firesB M B T a) ||
    (isDeadB M B T && (F T).any (monoEqB (subMono (restrictMono T a) (baseline M B T)))))

/-- Explicit finite list `P*_Q(F)` of monomials in the based ideal restricted to `Q ⊆ compl B`. -/
def pStar {n : Nat} (M : FinMatroid n) (B : Subset n)
    (F : Subset n → List (Monomial n)) (Q : Subset n) : List (Monomial n) :=
  (boxMonos Q (fun i => card (fundCirc M B i))).filter (inPStarB M B F Q)

theorem baseline_sing_eq_card_fundCirc {n : Nat} (M : FinMatroid n) (B : Subset n) (i : Fin n) :
    baseline M B (sing i) i = card (fundCirc M B i) := by
  unfold baseline; simp only [sing, decide_true, ↓reduceIte]
  congr 1; apply subset_ext; intro x; unfold privBlock fundCirc ins
  cases hxi : decide (x = i)
  · simp only [Bool.false_or]
    cases hPi : fundSupp M B i x
    · rfl
    · simp only [Bool.true_and]; rw [List.all_eq_true]
      intro j _; unfold sing; by_cases hji : j = i <;> simp [hji]
  · rfl

theorem mem_pStar_iff {n : Nat} (M : FinMatroid n) {B : Subset n} (hB : IsBasis M B)
    (F : Subset n → List (Monomial n)) {Q : Subset n} (hQB : sub Q (compl B)) (a : Monomial n) :
    a ∈ pStar M B F Q ↔
      SupportedOn Q a ∧
      ∀ T : Subset n, sub T Q → T ≠ emptySet → firesB M B T a = true →
        isDeadB M B T = true ∧ subMono (restrictMono T a) (baseline M B T) ∈ F T := by
  unfold pStar
  rw [List.mem_filter, mem_boxMonos_iff]
  have hin_iff : inPStarB M B F Q a = true ↔
      ∀ T : Subset n, sub T Q → T ≠ emptySet → firesB M B T a = true →
        isDeadB M B T = true ∧ subMono (restrictMono T a) (baseline M B T) ∈ F T := by
    unfold inPStarB; rw [List.all_eq_true]
    constructor
    · intro h T hTQ hTne hfire
      have h1 := h T (mem_allSubsets T)
      simp only [hTQ, decide_true, hTne, decide_false, Bool.not_false, hfire, Bool.and_true,
        Bool.not_true, Bool.false_or] at h1
      have ⟨hdead, hany⟩ := (Bool.and_eq_true _ _).mp h1
      rw [List.any_eq_true] at hany; obtain ⟨v, hv, heq⟩ := hany
      rw [(monoEqB_iff _ _).mp heq]; exact ⟨hdead, hv⟩
    · intro h T _
      cases h1 : decide (sub T Q) && !decide (T = emptySet) && firesB M B T a
      · simp
      · simp only [Bool.not_true, Bool.false_or]
        have ⟨h12, hfire⟩ := (Bool.and_eq_true _ _).mp h1
        have ⟨hTQ_b, hTne_b⟩ := (Bool.and_eq_true _ _).mp h12
        have ⟨hdead, hmem⟩ := h T (of_decide_eq_true hTQ_b) (of_decide_eq_false (eq_false_of_not_eq_true hTne_b)) hfire
        rw [Bool.and_eq_true, List.any_eq_true]
        exact ⟨hdead, _, hmem, (monoEqB_iff _ _).mpr rfl⟩
  rw [hin_iff]
  constructor
  · rintro ⟨⟨_, hsup⟩, hall⟩; exact ⟨hsup, hall⟩
  · rintro ⟨hsup, hall⟩
    refine ⟨⟨fun i hQi => ?_, hsup⟩, hall⟩
    exact Classical.byContradiction fun hge => by
      have hiB : B i = false := eq_false_of_not_eq_true (hQB i hQi)
      have hfire_i : firesB M B (sing i) a = true := by
        rw [firesB_iff]; intro x hx; rw [of_decide_eq_true hx, baseline_sing_eq_card_fundCirc]; omega
      have hsub_i : sub (sing i) Q := fun x hx => by rw [of_decide_eq_true hx]; exact hQi
      have hne_i : sing i ≠ emptySet := fun h => by have := congrFun h i; simp [sing, emptySet] at this
      have hdead := (hall (sing i) hsub_i hne_i hfire_i).1
      rw [singleton_live M hB hiB] at hdead; exact Bool.noConfusion hdead

/-- **Step 1 of Theorem 2.2**: `pStar M B F Q` is a finite order ideal containing `zeroMono`. -/
theorem pStar_isOrderIdeal {n : Nat} (M : FinMatroid n) {B : Subset n} (hB : IsBasis M B)
    (F : Subset n → List (Monomial n)) (hF : IsFibreSystem M B F)
    {Q : Subset n} (hQB : sub Q (compl B)) :
    IsOrderIdeal (pStar M B F Q) ∧ zeroMono ∈ pStar M B F Q := by
  refine ⟨⟨nodup_filter (nodup_boxMonos Q _) _, fun u hu v hdiv => ?_⟩, ?_⟩
  · rw [mem_pStar_iff M hB F hQB] at hu ⊢
    refine ⟨fun i hQi => by have := hu.1 i hQi; have := hdiv i; omega, fun T hTQ hTne hfire => ?_⟩
    have hfire_u : firesB M B T u = true := by
      rw [firesB_iff] at hfire ⊢; intro i hTi; have := hfire i hTi; have := hdiv i; omega
    have ⟨hdead, huT⟩ := hu.2 T hTQ hTne hfire_u
    have hideal := (hF T (sub_trans hTQ hQB) hTne hdead).1.1
    refine ⟨hdead, hideal.2 _ huT _ fun i => ?_⟩
    unfold subMono restrictMono; cases T i
    · simp
    · have := hdiv i; simp; omega
  · rw [mem_pStar_iff M hB F hQB]
    refine ⟨fun _ _ => rfl, fun T _ hTne hfire => ?_⟩
    exfalso
    have hpos : 0 < card T := by
      rcases Nat.eq_zero_or_pos (card T) with hc0 | hcp
      · exact absurd (card_eq_zero_iff.mp hc0) hTne
      · exact hcp
    obtain ⟨i, hTi, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := T) (by rw [card_empty]; omega)
    have h1 := (firesB_iff M B T zeroMono).mp hfire i hTi
    have h2 := baseline_pos M B T hTi
    unfold zeroMono at h1; omega

/-! ### Step 2 Helpers: Series-Class Property, Free Matroid, and `hTransform` Convolution -/

/-- **Equation (3) (`eq:series-class`)**: In `N = M | (B ∪ Q)`, every circuit meeting `W_i(Q)`
    contains all of `W_i(Q)`. -/
theorem series_class_property {n : Nat} (M : FinMatroid n) {B Q : Subset n}
    (hB : IsBasis M B) (_hQB : sub Q (compl B)) {i : Fin n} (hQi : Q i = true)
    {C : Subset n} (hC : IsCircuit (restrictSub M (union B Q)) C) :
    ∀ x : Fin n, privBlock M B Q i x = true → (C x = true ↔ C i = true) := by
  let N := restrictSub M (union B Q)
  intro x hxW
  by_cases hxi : x = i
  · subst hxi; exact Iff.rfl
  · -- x ∈ W_i(Q) \ {i}, so x ∈ P_i ⊆ B and ∀ j ∈ Q \ {i}, x ∉ P_j!
    have hx_info : fundSupp M B i x = true ∧ ∀ j : Fin n, Q j = true → j ≠ i → fundSupp M B j x = false := by
      unfold privBlock at hxW
      rw [decide_eq_false hxi, Bool.false_or] at hxW
      have ⟨hPi, hall⟩ := (Bool.and_eq_true _ _).mp hxW
      rw [List.all_eq_true] at hall
      refine ⟨hPi, fun j hQj hji => ?_⟩
      have h1 := hall j (List.mem_finRange j)
      cases hPj : fundSupp M B j x
      · rfl
      · simp [hQj, hji, hPj] at h1
    have hxB : B x = true := ((Bool.and_eq_true _ _).mp hx_info.1).1
    have hxU : union B Q x = true := by unfold union; simp [hxB]
    have hiU : union B Q i = true := by unfold union; simp [hQi]
    -- Every element of C lies in union B Q whenever C meets {x, i} (since loops outside union B Q form 1-circuits)
    have hC_sub_of : ∀ a : Fin n, union B Q a = true → C a = true → sub C (union B Q) := by
      intro a haU haC z hzC
      cases hzu : union B Q z
      · exfalso
        have hza : z ≠ a := fun h => by subst h; rw [haU] at hzu; exact Bool.noConfusion hzu
        have hloop : N.isIndep (sing z) = false := by
          unfold FinMatroid.isIndep N; rw [restrictSub_rk]
          have hi0 : inter (sing z) (union B Q) = emptySet := by
            apply subset_ext; intro w; unfold inter sing emptySet
            by_cases hw : w = z; subst hw; simp [hzu]; simp [hw]
          rw [hi0, rk_empty, card_sing]; rfl
        have hsub : sub (sing z) (erase C a) := fun w hw => by
          rw [of_decide_eq_true hw]; unfold erase; simp [hzC, hza]
        have hind := indep_subset N (hC.2 a haC) hsub
        rw [hloop] at hind; exact Bool.noConfusion hind
      · rfl
    -- Every element of (union B Q) \ {x, i} lies in cl M (erase B x)!
    have hH_cl : ∀ z : Fin n, union B Q z = true → z ≠ x → z ≠ i → cl M (erase B x) z = true := by
      intro z hzU hzx hzi
      unfold union at hzU
      rcases (Bool.or_eq_true _ _).mp hzU with hzB | hzQ
      · exact sub_cl M (erase B x) z (by unfold erase; simp [hzB, hzx])
      · have hPj := hx_info.2 z hzQ hzi
        cases hcl : cl M (erase B x) z
        · exfalso; have := (fundSupp_iff_in_cl_erase M hB hxB).mpr hcl; rw [hPj] at this; exact Bool.noConfusion this
        · rfl
    constructor
    · intro hxC
      cases hiC : C i
      · exfalso
        have hCsub := hC_sub_of x hxU hxC
        have hCM : IsCircuit M C := by
          refine ⟨?_, fun y hy => ?_⟩
          · have h1 := hC.1; unfold FinMatroid.isIndep at h1; rw [restrictSub_rk] at h1
            have hi0 : inter C (union B Q) = C := by
              apply subset_ext; intro z; unfold inter; cases h : C z; rfl; simp [hCsub z h]
            rw [hi0] at h1; exact h1
          · have h1 := hC.2 y hy; unfold FinMatroid.isIndep at h1; rw [restrictSub_rk] at h1
            have hi0 : inter (erase C y) (union B Q) = erase C y := by
              apply subset_ext; intro z; unfold inter; cases h : erase C y z; rfl; simp [hCsub z (erase_sub C y z h)]
            rw [hi0] at h1; exact h1
        have her_sub : sub (erase C x) (cl M (erase B x)) := fun z hz => by
          have hzC := erase_sub C x z hz
          have hzx : z ≠ x := by unfold erase at hz; intro h; subst h; simp at hz
          have hzi : z ≠ i := fun h => by subst h; rw [hiC] at hzC; exact Bool.noConfusion hzC
          exact hH_cl z (hCsub z hzC) hzx hzi
        have hx_clC : cl M (erase C x) x = true := by
          unfold cl; apply decide_eq_true; rw [ins_erase_eq hxC]
          have h1 := circuit_rk hCM; have h2 := (isIndep_iff M _).mp (hCM.2 x hxC)
          have h3 := card_erase_of_true hxC; omega
        have hx_clB : cl M (erase B x) x = true := by
          have := cl_mono M her_sub x hx_clC; rw [cl_idem] at this; exact this
        have h1 := of_decide_eq_true hx_clB; rw [ins_erase_eq hxB] at h1
        have h2 := (isIndep_iff M B).mp hB.1
        have h3 := (isIndep_iff M _).mp (indep_subset M hB.1 (erase_sub B x))
        have h4 := card_erase_of_true hxB; omega
      · rfl
    · intro hiC
      cases hxC : C x
      · exfalso
        have hCsub := hC_sub_of i hiU hiC
        have hCM : IsCircuit M C := by
          refine ⟨?_, fun y hy => ?_⟩
          · have h1 := hC.1; unfold FinMatroid.isIndep at h1; rw [restrictSub_rk] at h1
            have hi0 : inter C (union B Q) = C := by
              apply subset_ext; intro z; unfold inter; cases h : C z; rfl; simp [hCsub z h]
            rw [hi0] at h1; exact h1
          · have h1 := hC.2 y hy; unfold FinMatroid.isIndep at h1; rw [restrictSub_rk] at h1
            have hi0 : inter (erase C y) (union B Q) = erase C y := by
              apply subset_ext; intro z; unfold inter; cases h : erase C y z; rfl; simp [hCsub z (erase_sub C y z h)]
            rw [hi0] at h1; exact h1
        have her_sub : sub (erase C i) (cl M (erase B x)) := fun z hz => by
          have hzC := erase_sub C i z hz
          have hzi : z ≠ i := by unfold erase at hz; intro h; subst h; simp at hz
          have hzx : z ≠ x := fun h => by subst h; rw [hxC] at hzC; exact Bool.noConfusion hzC
          exact hH_cl z (hCsub z hzC) hzx hzi
        have hi_clC : cl M (erase C i) i = true := by
          unfold cl; apply decide_eq_true; rw [ins_erase_eq hiC]
          have h1 := circuit_rk hCM; have h2 := (isIndep_iff M _).mp (hCM.2 i hiC)
          have h3 := card_erase_of_true hiC; omega
        have hi_clB : cl M (erase B x) i = true := by
          have := cl_mono M her_sub i hi_clC; rw [cl_idem] at this; exact this
        have hfalse := (fundSupp_iff_in_cl_erase M hB hxB).mp hx_info.1
        rw [hi_clB] at hfalse; exact Bool.noConfusion hfalse
      · rfl

/-- `hTransform` of the binomial sequence `i ↦ binom r i` (free matroid of rank `r`) is `1` at `0`, `0` elsewhere. -/
theorem hTransform_binom (r j : Nat) :
    hTransform r (fun i => (binom r i : Int)) j = if j = 0 then 1 else 0 := by
  induction r generalizing j with
  | zero =>
    have hf : ∀ i, (binom 0 i : Int) = if i = 0 then 1 else 0 := by
      intro i; cases i <;> simp [binom]
    rw [hTransform_congr 0 _ _ hf j, hTransform_delta_top 0 1 j]
  | succ r ih =>
    -- binom (r + 1) i = binom r i + (if 1 ≤ i then binom r (i - 1) else 0)
    have hsplit : ∀ i : Nat, (binom (r + 1) i : Int) =
        (binom r i : Int) + (if 1 ≤ i then (binom r (i - 1) : Int) else 0) := by
      intro i; cases i with
      | zero => simp [binom]
      | succ k => simp [binom]; omega
    have heq : hTransform (r + 1) (fun i => (binom (r + 1) i : Int)) j =
        hTransform (r + 1) (fun i => (binom r i : Int) + (if 1 ≤ i then (binom r (i - 1) : Int) else 0)) j :=
      hTransform_congr (r + 1) _ _ hsplit j
    rw [heq, hTransform_add]
    have h1 := hTransform_rank_succ r (fun i => (binom r i : Int))
      (fun i hi => by rw [binom_eq_zero_of_lt hi]; rfl) j
    have h2 := hTransform_shift (r + 1) 1 (by omega) (fun i => (binom r i : Int)) j
    have h2_eq : hTransform (r + 1) (fun i => if 1 ≤ i then (binom r (i - 1) : Int) else 0) j =
        if 1 ≤ j then hTransform r (fun i => (binom r i : Int)) (j - 1) else 0 := by
      simpa using h2
    rw [h1, h2_eq]
    cases j with
    | zero => rw [ih 0]; simp
    | succ k =>
      simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih (k + 1), ih k]
      cases k with
      | zero => simp
      | succ m => simp

/-- `hTransform` of a truncated binomial sequence `t ↦ if t < w then binom w t else 0` in rank `w - 1`
    equals `1` for `j < w` and `0` for `j ≥ w` (i.e., `[w]_t = 1 + t + ... + t^{w-1}`). -/
theorem hTransform_incomplete_block (w : Nat) (hw : 1 ≤ w) (j : Nat) :
    hTransform (w - 1) (fun t => if t < w then (binom w t : Int) else 0) j =
    if j < w then 1 else 0 := by
  induction w generalizing j with
  | zero => omega
  | succ w ih =>
    cases w with
    | zero =>
      have hf : ∀ t, (if t < 1 then (binom 1 t : Int) else 0) = if t = 0 then 1 else 0 := by
        intro t; cases t <;> simp [binom]
      change hTransform 0 (fun t => if t < 1 then (binom 1 t : Int) else 0) j = if j < 1 then 1 else 0
      rw [hTransform_congr 0 _ _ hf j, hTransform_delta_top 0 1 j]
      cases j <;> simp
    | succ m =>
      -- w' = m + 1 ≥ 1, target rank = m + 1, target w = m + 2
      have hdecomp : ∀ t : Nat,
          (if t < m + 2 then (binom (m + 2) t : Int) else 0) =
          (binom (m + 1) t : Int) +
          (if 1 ≤ t then (if t - 1 < m + 1 then (binom (m + 1) (t - 1) : Int) else 0) else 0) := by
        intro t
        cases t with
        | zero => simp [binom]
        | succ k =>
          by_cases hk : k < m + 1
          · simp only [show k + 1 < m + 2 by omega, show 1 ≤ k + 1 by omega, Nat.add_sub_cancel, hk, ↓reduceIte]
            simp [binom]; omega
          · have hk_gt : m + 1 < k + 1 := by omega
            have h1 : binom (m + 1) (k + 1) = 0 := binom_eq_zero_of_lt hk_gt
            simp only [show 1 ≤ k + 1 by omega, Nat.add_sub_cancel, hk, ↓reduceIte, h1, ofNat_zero, Int.add_zero]
            have hlt : ¬ (k + 1 < m + 2) := by omega
            simp [hlt]
      have heq : hTransform (m + 1) (fun t => if t < m + 2 then (binom (m + 2) t : Int) else 0) j =
          hTransform (m + 1) (fun t => (binom (m + 1) t : Int) +
            (if 1 ≤ t then (if t - 1 < m + 1 then (binom (m + 1) (t - 1) : Int) else 0) else 0)) j :=
        hTransform_congr (m + 1) _ _ hdecomp j
      change hTransform (m + 1) (fun t => if t < m + 2 then (binom (m + 2) t : Int) else 0) j = _
      rw [heq, hTransform_add, hTransform_binom (m + 1) j]
      have hsh := hTransform_shift (m + 1) 1 (by omega)
        (fun t => if t < m + 1 then (binom (m + 1) t : Int) else 0) j
      have hsh' : hTransform (m + 1)
          (fun t => if 1 ≤ t then (if t - 1 < m + 1 then (binom (m + 1) (t - 1) : Int) else 0) else 0) j =
          if 1 ≤ j then hTransform m (fun t => if t < m + 1 then (binom (m + 1) t : Int) else 0) (j - 1) else 0 := by
        simpa using hsh
      rw [hsh']
      cases j with
      | zero => simp
      | succ k =>
        simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
        have hih := ih (by omega) k
        change hTransform m (fun t => if t < m + 1 then (binom (m + 1) t : Int) else 0) k = if k < m + 1 then 1 else 0 at hih
        rw [hih]
        by_cases hk : k < m + 1
        · simp [hk, show k + 1 < m + 2 by omega]
        · simp [hk, show ¬ (k + 1 < m + 2) by omega]

/-- Helper: `hTransform (r1 + r2) (convInt (δ_i) f2) j = convInt (hTransform r1 δ_i) (hTransform r2 f2) j`. -/
theorem hTransform_conv_delta (r1 r2 i : Nat) (hi : i ≤ r1)
    (f2 : Nat → Int) (hf2 : ∀ k, r2 < k → f2 k = 0) (j : Nat) :
    let δ : Nat → Int := fun t => if t = i then 1 else 0
    hTransform (r1 + r2) (convInt δ f2) j = convInt (hTransform r1 δ) (hTransform r2 f2) j := by
  intro δ
  -- Induct on d := r1 - i!
  have aux : ∀ d : Nat, ∀ j : Nat,
      hTransform ((i + d) + r2) (convInt δ f2) j = convInt (hTransform (i + d) δ) (hTransform r2 f2) j := by
    intro d
    induction d with
    | zero =>
      intro j
      -- Base d = 0: hTransform i δ k = if k = i then 1 else 0; convInt δ f2 k = if i ≤ k then f2 (k - i) else 0!
      have hconv_L : ∀ k : Nat, convInt δ f2 k = if i ≤ k then f2 (k - i) else 0 := by
        intro k; unfold convInt δ
        have aux1 : ∀ m : Nat, sumInt ((List.range m).map (fun t => (if t = i then (1 : Int) else 0) * f2 (k - t))) =
            if i < m then f2 (k - i) else 0 := by
          intro m; induction m with
          | zero => simp [sumInt]
          | succ m ihm =>
            rw [List.range_succ, List.map_append, sumInt_append, List.map_singleton, sumInt_cons, sumInt_nil, ihm]
            by_cases hm : m = i
            · subst hm; simp
            · by_cases hlt : i < m
              · simp [hlt, show i < m + 1 by omega, hm]
              · simp [hlt, show ¬ (i < m + 1) by omega, hm]
        rw [aux1 (k + 1)]
        by_cases hle : i ≤ k
        · simp [hle, show i < k + 1 by omega]
        · simp [hle, show ¬ (i < k + 1) by omega]
      have htr_d : ∀ k : Nat, hTransform i δ k = if k = i then 1 else 0 :=
        fun k => hTransform_delta_top i 1 k
      have hL : hTransform (i + 0 + r2) (convInt δ f2) j = if i ≤ j then hTransform r2 f2 (j - i) else 0 := by
        have h1 : hTransform (i + r2) (convInt δ f2) j = hTransform (i + r2) (fun k => if i ≤ k then f2 (k - i) else 0) j :=
          hTransform_congr (i + r2) _ _ hconv_L j
        have h2 := hTransform_shift (i + r2) i (by omega) f2 j
        rw [show i + 0 + r2 = i + r2 by omega, h1, h2]
        have hsub : i + r2 - i = r2 := by omega
        rw [hsub]
      have hR : convInt (hTransform (i + 0) δ) (hTransform r2 f2) j = if i ≤ j then hTransform r2 f2 (j - i) else 0 := by
        unfold convInt; rw [Nat.add_zero]
        have h1 : sumInt ((List.range (j + 1)).map (fun k => hTransform i δ k * hTransform r2 f2 (j - k))) =
            sumInt ((List.range (j + 1)).map (fun k => (if k = i then (1 : Int) else 0) * hTransform r2 f2 (j - k))) := by
          apply sumInt_map_congr; intro k _; rw [htr_d k]
        rw [h1]
        have aux1 : ∀ m : Nat, sumInt ((List.range m).map (fun t => (if t = i then (1 : Int) else 0) * hTransform r2 f2 (j - t))) =
            if i < m then hTransform r2 f2 (j - i) else 0 := by
          intro m; induction m with
          | zero => simp [sumInt]
          | succ m ihm =>
            rw [List.range_succ, List.map_append, sumInt_append, List.map_singleton, sumInt_cons, sumInt_nil, ihm]
            by_cases hm : m = i
            · subst hm; simp
            · by_cases hlt : i < m
              · simp [hlt, show i < m + 1 by omega, hm]
              · simp [hlt, show ¬ (i < m + 1) by omega, hm]
        rw [aux1 (j + 1)]
        by_cases hle : i ≤ j
        · simp [hle, show i < j + 1 by omega]
        · simp [hle, show ¬ (i < j + 1) by omega]
      rw [hL, hR]
    | succ d ihd =>
      intro j
      -- Multiplying by (1 - t): hTransform (R + 1) F j = hTransform R F j - (if 1 ≤ j then hTransform R F (j - 1) else 0)!
      have hconv_zero : ∀ k, (i + d) + r2 < k → convInt δ f2 k = 0 := by
        intro k hk; unfold convInt δ
        have aux0 : ∀ l : List Nat, (∀ t ∈ l, t ≤ k) →
            sumInt (l.map (fun t => (if t = i then (1 : Int) else 0) * f2 (k - t))) = 0 := by
          intro l hl; induction l with
          | nil => rfl
          | cons t r ihr =>
            rw [List.map_cons, sumInt_cons, ihr (fun x hx => hl x (List.mem_cons_of_mem t hx))]
            by_cases ht : t = i
            · subst ht; rw [hf2 (k - t) (by omega)]; simp
            · simp [ht]
        exact aux0 (List.range (k + 1)) (fun t ht => Nat.lt_succ_iff.mp (List.mem_range.mp ht))
      have hL : hTransform ((i + d) + r2 + 1) (convInt δ f2) j =
          hTransform ((i + d) + r2) (convInt δ f2) j -
            (if 1 ≤ j then hTransform ((i + d) + r2) (convInt δ f2) (j - 1) else 0) := by
        rw [hTransform_rank_succ ((i + d) + r2) (convInt δ f2) hconv_zero j]
        cases j <;> simp
      have hR1 : ∀ k, hTransform (i + d + 1) δ k =
          hTransform (i + d) δ k - (if 1 ≤ k then hTransform (i + d) δ (k - 1) else 0) := by
        intro k
        rw [hTransform_rank_succ (i + d) δ (fun t ht => by unfold δ; simp [show t ≠ i by omega]) k]
        cases k <;> simp
      have hr_eq : i + (d + 1) + r2 = (i + d + r2) + 1 := by omega
      rw [hr_eq, hL, ihd j]
      have hsub_j : (if 1 ≤ j then hTransform (i + d + r2) (convInt δ f2) (j - 1) else 0) =
          if 1 ≤ j then convInt (hTransform (i + d) δ) (hTransform r2 f2) (j - 1) else 0 := by
        by_cases hj1 : 1 ≤ j
        · simp only [hj1, ↓reduceIte]; exact ihd (j - 1)
        · simp [hj1]
      rw [hsub_j]
      -- Expand convInt (hTransform (i+d+1) δ) (hTransform r2 f2) j using hR1!
      have hR_exp : convInt (hTransform (i + (d + 1)) δ) (hTransform r2 f2) j =
          convInt (hTransform (i + d) δ) (hTransform r2 f2) j -
          (if 1 ≤ j then convInt (hTransform (i + d) δ) (hTransform r2 f2) (j - 1) else 0) := by
        unfold convInt
        have hstep : sumInt ((List.range (j + 1)).map (fun k => hTransform (i + (d + 1)) δ k * hTransform r2 f2 (j - k))) =
            sumInt ((List.range (j + 1)).map (fun k => hTransform (i + d) δ k * hTransform r2 f2 (j - k))) -
            sumInt ((List.range (j + 1)).map (fun k => (if 1 ≤ k then hTransform (i + d) δ (k - 1) else 0) * hTransform r2 f2 (j - k))) := by
          rw [← sumInt_map_sub]
          apply sumInt_map_congr; intro k _
          have hk := hR1 k
          have heq' : i + (d + 1) = i + d + 1 := by omega
          rw [heq', hk, Int.sub_mul]
        rw [hstep]; congr 1
        cases j with
        | zero => simp [List.range_succ, sumInt]
        | succ m =>
          simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
          have h0 : List.range (m + 2) = 0 :: (List.range (m + 1)).map (· + 1) := by
            clear hstep hR1 hsub_j hL hconv_zero
            induction m with
            | zero => rfl
            | succ k ihk =>
              calc List.range (k + 1 + 2)
                  = List.range (k + 2) ++ [k + 2] := List.range_succ
                _ = (0 :: (List.range (k + 1)).map (· + 1)) ++ [k + 2] := by rw [ihk]
                _ = 0 :: ((List.range (k + 1) ++ [k + 1]).map (· + 1)) := by simp
                _ = 0 :: (List.range (k + 2)).map (· + 1) := by rw [← List.range_succ]
          rw [h0, List.map_cons, sumInt_cons, List.map_map]
          have h0t : (if 1 ≤ 0 then hTransform (i + d) δ (0 - 1) else 0) = 0 := rfl
          rw [h0t, Int.zero_mul, Int.zero_add]
          apply sumInt_map_congr; intro k _
          dsimp only [Function.comp]
          simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
          rw [show m + 1 - (k + 1) = m - k by omega]
      rw [hR_exp]
  have h := aux (r1 - i) j
  rw [show i + (r1 - i) = r1 by omega] at h
  exact h

/-- Multiplicativity of `hTransform` under convolution:
    `hTransform (r1 + r2) (convInt f1 f2) j = convInt (hTransform r1 f1) (hTransform r2 f2) j`. -/
theorem hTransform_conv (r1 r2 : Nat) (f1 f2 : Nat → Int)
    (hf1 : ∀ i, r1 < i → f1 i = 0) (hf2 : ∀ k, r2 < k → f2 k = 0) (j : Nat) :
    hTransform (r1 + r2) (convInt f1 f2) j = convInt (hTransform r1 f1) (hTransform r2 f2) j := by
  -- Express f1 as ∑_{i=0}^{r1} f1 i * δ_i and use linearity!
  have hf1_eq : ∀ t : Nat, f1 t = sumInt ((List.range (r1 + 1)).map (fun i => f1 i * (if t = i then 1 else 0))) := by
    intro t
    have aux : ∀ m : Nat, sumInt ((List.range m).map (fun i => f1 i * (if t = i then 1 else 0))) =
        if t < m then f1 t else 0 := by
      intro m; induction m with
      | zero => simp [sumInt]
      | succ m ih =>
        rw [List.range_succ, List.map_append, sumInt_append, List.map_singleton, sumInt_cons, sumInt_nil, ih]
        by_cases htm : t = m
        · subst htm; simp
        · by_cases hlt : t < m
          · simp [hlt, show t < m + 1 by omega, htm]
          · simp [hlt, show ¬ (t < m + 1) by omega, htm]
    rw [aux (r1 + 1)]
    by_cases ht : t ≤ r1
    · simp [show t < r1 + 1 by omega]
    · simp [show ¬ (t < r1 + 1) by omega, hf1 t (by omega)]
  have hconv_sum : ∀ k : Nat, convInt f1 f2 k =
      sumInt ((List.range (r1 + 1)).map (fun i => f1 i * convInt (fun t => if t = i then 1 else 0) f2 k)) := by
    intro k; unfold convInt
    have h1 : sumInt ((List.range (k + 1)).map (fun t => f1 t * f2 (k - t))) =
        sumInt ((List.range (k + 1)).map (fun t =>
          sumInt ((List.range (r1 + 1)).map (fun i => f1 i * ((if t = i then (1 : Int) else 0) * f2 (k - t)))))) := by
      apply sumInt_map_congr; intro t _
      rw [hf1_eq t]
      have hmul : ∀ l : List Int, ∀ z : Int, sumInt l * z = sumInt (l.map (fun x => x * z)) := by
        intro l z; induction l with
        | nil => simp [sumInt]
        | cons x r ih => simp only [sumInt_cons, List.map_cons, Int.add_mul, ih]
      rw [hmul, List.map_map]
      apply sumInt_map_congr; intro i _; exact Int.mul_assoc _ _ _
    rw [h1]
    -- Swap finite double sum sum_t sum_i = sum_i sum_t
    have hswap : ∀ (ls1 ls2 : List Nat) (G : Nat → Nat → Int),
        sumInt (ls1.map (fun t => sumInt (ls2.map (fun i => G t i)))) =
        sumInt (ls2.map (fun i => sumInt (ls1.map (fun t => G t i)))) := by
      intro ls1 ls2 G; induction ls1 with
      | nil =>
        have hz : ∀ l : List Nat, sumInt (l.map (fun _ => (0 : Int))) = 0 := by
          intro l; induction l with | nil => rfl | cons _ r ihr => simp [sumInt_cons, ihr]
        exact (hz ls2).symm
      | cons t r ih =>
        rw [List.map_cons, sumInt_cons, ih, ← sumInt_map_add]
        apply sumInt_map_congr; intro i _; rw [List.map_cons, sumInt_cons]
    rw [hswap]
    apply sumInt_map_congr; intro i _
    have hmul : ∀ l : List Int, ∀ z : Int, z * sumInt l = sumInt (l.map (fun x => z * x)) := by
      intro l z; induction l with
      | nil => simp [sumInt]
      | cons x r ih => simp only [sumInt_cons, List.map_cons, Int.mul_add, ih]
    rw [hmul, List.map_map]; rfl
  have htr_scale : ∀ (r : Nat) (c : Int) (g : Nat → Int) (k : Nat),
      hTransform r (fun t => c * g t) k = c * hTransform r g k := hTransform_scale
  have hL : hTransform (r1 + r2) (convInt f1 f2) j =
      sumInt ((List.range (r1 + 1)).map (fun i =>
        f1 i * hTransform (r1 + r2) (convInt (fun t => if t = i then 1 else 0) f2) j)) := by
    have h1 : hTransform (r1 + r2) (convInt f1 f2) j =
        hTransform (r1 + r2) (fun k => sumInt ((List.range (r1 + 1)).map
          (fun i => f1 i * convInt (fun t => if t = i then 1 else 0) f2 k))) j :=
      hTransform_congr (r1 + r2) _ _ hconv_sum j
    rw [h1, hTransform_sum]
    apply sumInt_map_congr; intro i _; exact htr_scale (r1 + r2) (f1 i) _ j
  have hR : convInt (hTransform r1 f1) (hTransform r2 f2) j =
      sumInt ((List.range (r1 + 1)).map (fun i =>
        f1 i * convInt (hTransform r1 (fun t => if t = i then 1 else 0)) (hTransform r2 f2) j)) := by
    have hf1_tr : ∀ k : Nat, hTransform r1 f1 k =
        sumInt ((List.range (r1 + 1)).map (fun i => f1 i * hTransform r1 (fun t => if t = i then 1 else 0) k)) := by
      intro k
      have h1 : hTransform r1 f1 k =
          hTransform r1 (fun t => sumInt ((List.range (r1 + 1)).map (fun i => f1 i * (if t = i then 1 else 0)))) k :=
        hTransform_congr r1 _ _ hf1_eq k
      rw [h1, hTransform_sum]
      apply sumInt_map_congr; intro i _; exact htr_scale r1 (f1 i) _ k
    unfold convInt
    have h1 : sumInt ((List.range (j + 1)).map (fun k => hTransform r1 f1 k * hTransform r2 f2 (j - k))) =
        sumInt ((List.range (j + 1)).map (fun k =>
          sumInt ((List.range (r1 + 1)).map (fun i =>
            f1 i * (hTransform r1 (fun t => if t = i then 1 else 0) k * hTransform r2 f2 (j - k)))))) := by
      apply sumInt_map_congr; intro k _
      rw [hf1_tr k]
      have hmul : ∀ l : List Int, ∀ z : Int, sumInt l * z = sumInt (l.map (fun x => x * z)) := by
        intro l z; induction l with
        | nil => simp [sumInt]
        | cons x r ih => simp only [sumInt_cons, List.map_cons, Int.add_mul, ih]
      rw [hmul, List.map_map]; apply sumInt_map_congr; intro i _; exact Int.mul_assoc _ _ _
    rw [h1]
    have hswap : ∀ (ls1 ls2 : List Nat) (G : Nat → Nat → Int),
        sumInt (ls1.map (fun t => sumInt (ls2.map (fun i => G t i)))) =
        sumInt (ls2.map (fun i => sumInt (ls1.map (fun t => G t i)))) := by
      intro ls1 ls2 G; induction ls1 with
      | nil =>
        have hz : ∀ l : List Nat, sumInt (l.map (fun _ => (0 : Int))) = 0 := by
          intro l; induction l with | nil => rfl | cons _ r ihr => simp [sumInt_cons, ihr]
        exact (hz ls2).symm
      | cons t r ih =>
        rw [List.map_cons, sumInt_cons, ih, ← sumInt_map_add]
        apply sumInt_map_congr; intro i _; rw [List.map_cons, sumInt_cons]
    rw [hswap]
    apply sumInt_map_congr; intro i _
    have hmul : ∀ l : List Int, ∀ z : Int, z * sumInt l = sumInt (l.map (fun x => z * x)) := by
      intro l z; induction l with
      | nil => simp [sumInt]
      | cons x r ih => simp only [sumInt_cons, List.map_cons, Int.mul_add, ih]
    rw [hmul, List.map_map]; rfl
  rw [hL, hR]
  apply sumInt_map_congr; intro i hi
  have hi_le : i ≤ r1 := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
  rw [hTransform_conv_delta r1 r2 i hi_le f2 hf2 j]

/-- Deleting a subset `C` of coloops of `N` preserves `hCoeff` and drops rank by `card C`. -/
theorem deleteSub_coloops_hCoeff {n : Nat} : ∀ (k : Nat) (N : FinMatroid n) (C : Subset n),
    card C = k → (∀ x : Fin n, C x = true → IsColoop N x) →
    (deleteSub N C).rank + card C = N.rank ∧ ∀ j : Nat, (deleteSub N C).hCoeff j = N.hCoeff j := by
  intro k
  induction k with
  | zero =>
    intro N C hc0 _
    have hCe := card_eq_zero_iff.mp hc0; subst hCe
    have heq : deleteSub N emptySet = N := by
      apply finMatroid_ext; intro X; unfold deleteSub; rw [restrictSub_rk]
      congr 1; apply subset_ext; intro z; simp [inter, compl, emptySet]
    rw [heq, card_empty]; exact ⟨by omega, fun _ => rfl⟩
  | succ k ih =>
    intro N C hck hcol
    obtain ⟨e, heC, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := C) (by rw [card_empty]; omega)
    let C' := erase C e
    have hC'c : card C' = k := by have := card_erase_of_true heC; change card C' + 1 = card C at this; omega
    have hN_eq : deleteSub N C = deleteSub (deleteElem N e) C' := by
      apply finMatroid_ext; intro X; unfold deleteElem; unfold deleteSub
      rw [restrictSub_rk, restrictSub_rk, restrictSub_rk]
      congr 1; apply subset_ext; intro z; unfold inter compl C' erase sing
      by_cases hze : z = e
      · subst hze; simp [heC]
      · simp [hze]
    have hcol' : ∀ x : Fin n, C' x = true → IsColoop (deleteElem N e) x := by
      intro x hxC'
      have hxC := erase_sub C e x hxC'
      have hxe : x ≠ e := by unfold C' erase at hxC'; intro h; subst h; simp at hxC'
      have hcol_e := hcol e heC
      have hcol_x := hcol x hxC
      have hrk_e := deleteElem_rank_of_coloop N hcol_e
      unfold IsColoop at hcol_x ⊢
      rw [deleteElem_rk]
      -- In N, e is a coloop and x is a coloop, so N.rk (fullSet \ {x, e}) = N.rank - 2 < N.rank - 1 = (N \ e).rank!
      have hsub1 : N.rk (erase (erase fullSet x) e) + 1 ≤ N.rk (erase fullSet x) := by
        -- e is a coloop of N and e ∈ erase fullSet x, so erasing e drops rank by 1!
        have hsm := N.rk_submod (erase fullSet e) (erase fullSet x)
        have hu : union (erase fullSet e) (erase fullSet x) = fullSet := by
          apply subset_ext; intro z; unfold union erase fullSet
          by_cases h : z = e; subst h; simp [hxe.symm]; simp [h]
        have hi : inter (erase fullSet e) (erase fullSet x) = erase (erase fullSet x) e := by
          apply subset_ext; intro z; unfold inter erase fullSet; by_cases h1 : z = e <;> by_cases h2 : z = x <;> simp [h1, h2]
        rw [hu, hi] at hsm
        have hlt_e : N.rk (erase fullSet e) < N.rank := hcol_e
        change N.rank + _ ≤ _ at hsm; omega
      omega
    have ⟨hrk_ih, hh_ih⟩ := ih (deleteElem N e) C' hC'c hcol'
    have hrk_e := deleteElem_rank_of_coloop N (hcol e heC)
    have hh_e := hCoeff_deleteElem_of_coloop N (hcol e heC)
    rw [hN_eq]
    refine ⟨by omega, fun j => by rw [hh_ih j, hh_e j]⟩

/-- **Step 2 of Theorem 2.2**: For every `Q ⊆ compl B` and every `j : Nat`,
    `(layerCount (pStar M B F Q) j : Int) = (restrictSub M (union B Q)).hCoeff j`. -/
theorem layerCount_pStar_eq_hCoeff {n : Nat} (M : FinMatroid n) {B : Subset n} (hB : IsBasis M B)
    (F : Subset n → List (Monomial n)) (hF : IsFibreSystem M B F) :
    ∀ k (Q : Subset n), sub Q (compl B) → card Q ≤ k →
      ∀ j : Nat, (layerCount (pStar M B F Q) j : Int) = (restrictSub M (union B Q)).hCoeff j := by
  intro k
  induction k with
  | zero =>
    intro Q hQB hk0 j
    have hQe : Q = emptySet := card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk0)
    subst hQe
    -- LHS: pStar ... emptySet = [zeroMono]
    have hp_eq : pStar M B F emptySet = [zeroMono] := by
      have hmem : ∀ a : Monomial n, a ∈ pStar M B F emptySet ↔ a = zeroMono := by
        intro a; rw [mem_pStar_iff M hB F hQB]
        constructor
        · rintro ⟨hsup, _⟩; funext i; exact hsup i rfl
        · rintro rfl; refine ⟨fun _ _ => rfl, fun T hT hTne _ => ?_⟩
          exfalso; apply hTne; apply subset_ext; intro z; unfold emptySet
          cases hTz : T z; rfl; exact absurd (hT z hTz) Bool.noConfusion
      have hnd := (pStar_isOrderIdeal M hB F hF hQB).1.1
      have hz := (pStar_isOrderIdeal M hB F hF hQB).2
      cases hp : pStar M B F emptySet with
      | nil => rw [hp] at hz; exact absurd hz List.not_mem_nil
      | cons a rest =>
        rw [hp] at hnd
        have ha : a = zeroMono := (hmem a).mp (by rw [hp]; exact List.mem_cons_self)
        subst ha
        cases rest with
        | nil => rfl
        | cons b _ =>
          have hb : b = zeroMono := (hmem b).mp (by rw [hp]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          exact absurd (by rw [← hb]; exact List.mem_cons_self) (List.nodup_cons.mp hnd).1
    have hL : (layerCount (pStar M B F emptySet) j : Int) = if j = 0 then 1 else 0 := by
      rw [hp_eq]; unfold layerCount; rw [List.countP_cons, List.countP_nil, monoDeg_zero]
      by_cases hj : j = 0
      · subst hj; rfl
      · have hne : (0 : Nat) ≠ j := Ne.symm hj; simp [hne, hj]
    -- RHS: N = restrictSub M B is a free matroid of rank card B
    have hu : union B emptySet = B := union_empty B
    rw [hu, hCoeff_eq_hTransform]
    have hNrk : (restrictSub M B).rank = card B := by
      change M.rk (inter fullSet B) = card B; rw [inter_comm, inter_full, (isIndep_iff M B).mp hB.1]
    have hNf : ∀ i : Nat, ((restrictSub M B).fCoeff i : Int) = (binom (card B) i : Int) := by
      intro i; unfold FinMatroid.fCoeff
      have heq_p : (allSubsets n).countP (fun A => (restrictSub M B).isIndep A && decide (card A = i)) =
          (allSubsets n).countP (fun A => decide (sub A B) && decide (card A = i)) := by
        have aux : ∀ l : List (Subset n),
            l.countP (fun A => (restrictSub M B).isIndep A && decide (card A = i)) =
            l.countP (fun A => decide (sub A B) && decide (card A = i)) := by
          intro l; induction l with
          | nil => rfl
          | cons A r ihr =>
            rw [List.countP_cons, List.countP_cons, ihr]
            have hiff : (restrictSub M B).isIndep A = decide (sub A B) := by
              unfold FinMatroid.isIndep; rw [restrictSub_rk]
              have hind := indep_subset M hB.1 (inter_sub_right A B)
              rw [(isIndep_iff M _).mp hind]
              by_cases hAB : sub A B
              · have hi : inter A B = A := by apply subset_ext; intro z; unfold inter; cases h : A z; rfl; simp [hAB z h]
                rw [hi]; simp [hAB]
              · simp only [hAB, decide_false]
                apply decide_eq_false
                intro hceq
                apply hAB
                have heqA := eq_of_sub_of_card_eq (inter_sub_left A B) hceq
                intro z hz; rw [← heqA] at hz; exact ((Bool.and_eq_true _ _).mp hz).2
            rw [hiff]
        exact aux (allSubsets n)
      rw [heq_p]
      -- count of i-element subsets of B is binom (card B) i
      have hcnt : ∀ (m : Nat) (S : Subset m) (t : Nat),
          (allSubsets m).countP (fun A => decide (sub A S) && decide (card A = t)) = binom (card S) t := by
        intro m; induction m with
        | zero =>
          intro S t; have hS0 : card S = 0 := rfl; rw [hS0]
          cases t with
          | zero =>
            change (if decide (sub (fun i => i.elim0) S) && decide (card (fun i => i.elim0) = 0) then 1 else 0) = 1
            have h1 : sub (fun i : Fin 0 => i.elim0) S := fun i => i.elim0
            have h2 : card (fun i : Fin 0 => i.elim0) = 0 := rfl
            simp [h1, h2]
          | succ t' =>
            change (if decide (sub (fun i => i.elim0) S) && decide (card (fun i => i.elim0) = t' + 1) then 1 else 0) = 0
            have h2 : card (fun i : Fin 0 => i.elim0) = 0 := rfl
            simp [h2]
        | succ m ihm =>
          intro S t
          let S' : Subset m := fun i => S i.succ
          have hall : allSubsets (m + 1) = (allSubsets m).map (consSubset false) ++ (allSubsets m).map (consSubset true) := rfl
          rw [hall, List.countP_append, List.countP_map, List.countP_map]
          have hcardS : card S = (if S 0 then 1 else 0) + card S' := by
            have hSeq : card S = card (consSubset (S 0) S') := congrArg card (by
              apply subset_ext; intro i; cases i using Fin.cases with
              | zero => rfl
              | succ j => rfl)
            rw [hSeq, card_consSubset]
          have hsub_f : ∀ A : Subset m, sub (consSubset false A) S ↔ sub A S' := by
            intro A; constructor
            · intro h i hi; exact h i.succ hi
            · intro h i hi; cases i using Fin.cases with
              | zero => exact Bool.noConfusion hi
              | succ j => exact h j hi
          have hsub_t : ∀ A : Subset m, sub (consSubset true A) S ↔ (S 0 = true ∧ sub A S') := by
            intro A; constructor
            · intro h; exact ⟨h 0 rfl, fun i hi => h i.succ hi⟩
            · rintro ⟨h0, h⟩ i hi; cases i using Fin.cases with
              | zero => exact h0
              | succ j => exact h j hi
          have hf_eq : (allSubsets m).countP ((fun A => decide (sub A S) && decide (card A = t)) ∘ consSubset false) =
              binom (card S') t := by
            rw [← ihm S' t]
            have aux1 : ∀ l : List (Subset m),
                l.countP ((fun A => decide (sub A S) && decide (card A = t)) ∘ consSubset false) =
                l.countP (fun A => decide (sub A S') && decide (card A = t)) := by
              intro l; induction l with
              | nil => rfl
              | cons A r ihr =>
                rw [List.countP_cons, List.countP_cons, ihr]; dsimp only [Function.comp]
                simp only [card_consSubset, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                by_cases h : sub A S'
                · simp [h, (hsub_f A).mpr h]
                · simp [h, mt (hsub_f A).mp h]
            exact aux1 (allSubsets m)
          rw [hf_eq]
          cases hS0 : S 0
          · have h0 : (allSubsets m).countP ((fun A => decide (sub A S) && decide (card A = t)) ∘ consSubset true) = 0 := by
              have aux1 : ∀ l : List (Subset m),
                  l.countP ((fun A => decide (sub A S) && decide (card A = t)) ∘ consSubset true) = 0 := by
                intro l; induction l with
                | nil => rfl
                | cons A r ihr =>
                  rw [List.countP_cons, ihr]; dsimp only [Function.comp]
                  have hns : ¬ sub (consSubset true A) S := fun h => by
                    have := (hsub_t A).mp h |>.1; rw [hS0] at this; exact Bool.noConfusion this
                  simp [hns]
              exact aux1 (allSubsets m)
            rw [h0, hcardS, hS0]; simp
          · cases t with
            | zero =>
              have h0 : (allSubsets m).countP ((fun A => decide (sub A S) && decide (card A = 0)) ∘ consSubset true) = 0 := by
                have aux1 : ∀ l : List (Subset m),
                    l.countP ((fun A => decide (sub A S) && decide (card A = 0)) ∘ consSubset true) = 0 := by
                  intro l; induction l with
                  | nil => rfl
                  | cons A r ihr =>
                    rw [List.countP_cons, ihr]; dsimp only [Function.comp]
                    simp only [card_consSubset, ↓reduceIte]; simp
                exact aux1 (allSubsets m)
              rw [h0, hcardS, hS0]; simp [binom]
            | succ t' =>
              have ht_eq : (allSubsets m).countP ((fun A => decide (sub A S) && decide (card A = t' + 1)) ∘ consSubset true) =
                  binom (card S') t' := by
                rw [← ihm S' t']
                have aux1 : ∀ l : List (Subset m),
                    l.countP ((fun A => decide (sub A S) && decide (card A = t' + 1)) ∘ consSubset true) =
                    l.countP (fun A => decide (sub A S') && decide (card A = t')) := by
                  intro l; induction l with
                  | nil => rfl
                  | cons A r ihr =>
                    rw [List.countP_cons, List.countP_cons, ihr]; dsimp only [Function.comp]
                    simp only [card_consSubset, ↓reduceIte, Nat.add_comm 1 (card A), Nat.add_right_cancel_iff]
                    by_cases h : sub A S'
                    · simp [h, (hsub_t A).mpr ⟨hS0, h⟩]
                    · have hnt : ¬ sub (consSubset true A) S := fun h' => h ((hsub_t A).mp h').2; simp [h, hnt]
                exact aux1 (allSubsets m)
              rw [ht_eq, hcardS, hS0]; simp only [↓reduceIte, Nat.add_comm 1 (card S')]; change binom (card S') (t' + 1) + binom (card S') t' = binom (card S' + 1) (t' + 1); simp [binom]; omega
      rw [hcnt n B i]
    rw [hL, hNrk]
    have htr_eq : hTransform (card B) (fun i => ((restrictSub M B).fCoeff i : Int)) j =
        hTransform (card B) (fun i => (binom (card B) i : Int)) j :=
      hTransform_congr (card B) _ _ hNf j
    rw [htr_eq, hTransform_binom (card B) j]
  | succ k ih =>
    intro Q hQB hk j
    by_cases hQ0 : card Q = 0
    · exact ih Q hQB (by omega) j
    · have hQne : Q ≠ emptySet := fun h => by rw [h, card_empty] at hQ0; exact hQ0 rfl
      let w : Fin n → Nat := baseline M B Q
      let JQ : Nat → Int := fun t =>
        if isDeadB M B Q then
          if card (privUnion M B Q) ≤ t then (stratumK M B Q).hCoeff (t - card (privUnion M B Q)) else 0
        else 0
      -- =====================================================================
      -- PART A: IDEAL SIDE — Eq. (2) (`eq:ie-fib`) for `pStar M B F Q`!
      -- =====================================================================
      have hIdeal : (layerCount (pStar M B F Q) j : Int) =
          JQ j + sumInt ((allSubsets n).map (fun L =>
            if decide (sub L Q) && !decide (L = emptySet) then
              negOnePow (card L - 1) *
                convInt (fun t => (boxLayerCount L w t : Int))
                        (fun t => (layerCount (pStar M B F (sdiff Q L)) t : Int)) j
            else 0)) := by
        let Ps := (pStar M B F Q).filter (fun a => decide (monoDeg a = j))
        have hPs_len : (Ps.length : Int) = (layerCount (pStar M B F Q) j : Int) := by
          unfold Ps layerCount; rw [countP_eq_length_filter]
        -- Partition Ps into {a : fires Q} and {a : ∃ i ∈ Q, a i < w i}
        let ltW : Fin n → Monomial n → Bool := fun i a => decide (a i < w i)
        have hpart : (Ps.length : Int) =
            (Ps.countP (fun a => firesB M B Q a) : Int) +
            (Ps.countP (fun a => (List.finRange n).any (fun i => Q i && ltW i a)) : Int) := by
          have aux : ∀ l : List (Monomial n),
              l.length = l.countP (fun a => firesB M B Q a) +
                         l.countP (fun a => (List.finRange n).any (fun i => Q i && ltW i a)) := by
            intro l; induction l with
            | nil => rfl
            | cons a r ihr =>
              rw [List.length_cons, List.countP_cons, List.countP_cons, ihr]
              cases hf : firesB M B Q a
              · have hany : (List.finRange n).any (fun i => Q i && ltW i a) = true :=
                  Classical.byContradiction fun hfalse => by
                    have hall : firesB M B Q a = true := by
                      rw [firesB_iff]; intro i hQi
                      exact Classical.byContradiction fun hlt => hfalse (by
                        rw [List.any_eq_true]
                        exact ⟨i, List.mem_finRange i, by unfold ltW w; simp [hQi, show a i < baseline M B Q i by omega]⟩)
                    rw [hf] at hall; exact Bool.noConfusion hall
                simp [hany]; omega
              · have hnone : (List.finRange n).any (fun i => Q i && ltW i a) = false := by
                  rw [List.any_eq_false]; intro i _
                  cases hQi : Q i
                  · simp
                  · have hge := (firesB_iff M B Q a).mp hf i hQi
                    unfold ltW w; simp [show ¬ (a i < baseline M B Q i) by omega]
                simp [hnone]; omega
          have := aux Ps; omega
        -- Piece 1: vectors firing Q contribute JQ j!
        have hFire_eq : (Ps.countP (fun a => firesB M B Q a) : Int) = JQ j := by
          unfold JQ
          cases hdead : isDeadB M B Q
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hz : ∀ l : List (Monomial n), (∀ a ∈ l, a ∈ pStar M B F Q) →
                l.countP (fun a => firesB M B Q a) = 0 := by
              intro l hl; induction l with
              | nil => rfl
              | cons a r ihr =>
                rw [List.countP_cons, ihr (fun x hx => hl x (List.mem_cons_of_mem a hx))]
                cases hf : firesB M B Q a
                · simp
                · exfalso
                  have ha := (mem_pStar_iff M hB F hQB a).mp (hl a List.mem_cons_self)
                  have hd := (ha.2 Q (sub_refl Q) hQne hf).1
                  rw [hdead] at hd; exact Bool.noConfusion hd
            rw [hz Ps (fun a ha => (List.mem_filter.mp ha).1)]; rfl
          · simp only [↓reduceIte]
            have hFQ := hF Q hQB hQne hdead
            have hb_deg : monoDeg (baseline M B Q) = card (privUnion M B Q) :=
              (card_privUnion_eq_monoDeg_baseline M hQB).symm
            by_cases hjU : card (privUnion M B Q) ≤ j
            · simp only [hjU, ↓reduceIte, ← hFQ.2.2.1 (j - card (privUnion M B Q))]
              -- Bijection between Ps.filter (fires Q) and (F Q).filter (deg = j - |U_Q|) via a ↦ a - b_Q and m ↦ b_Q + m!
              have hlen_eq : (Ps.filter (fun a => firesB M B Q a)).length =
                  ((F Q).filter (fun m => decide (monoDeg m = j - card (privUnion M B Q)))).length := by
                apply length_eq_of_nodup_bij
                  (nodup_filter (nodup_filter (pStar_isOrderIdeal M hB F hF hQB).1.1 _) _)
                  (nodup_filter hFQ.1.1.1 _)
                  (fun a => subMono (restrictMono Q a) (baseline M B Q))
                  (fun m => addMono (baseline M B Q) m)
                · intro a ha
                  have ⟨haPs, hfire⟩ := List.mem_filter.mp ha
                  have ⟨haP, hadeg⟩ := List.mem_filter.mp haPs
                  have haP' := (mem_pStar_iff M hB F hQB a).mp haP
                  have hm := (haP'.2 Q (sub_refl Q) hQne hfire).2
                  refine List.mem_filter.mpr ⟨hm, decide_eq_true ?_⟩
                  have hrec : addMono (baseline M B Q) (subMono (restrictMono Q a) (baseline M B Q)) = a := by
                    funext i; unfold addMono subMono restrictMono
                    cases hQi : Q i
                    · unfold baseline; simp [hQi, haP'.1 i hQi]
                    · have hle := (firesB_iff M B Q a).mp hfire i hQi; simp; omega
                  have hadd := monoDeg_add (baseline M B Q) (subMono (restrictMono Q a) (baseline M B Q))
                  rw [hrec, hb_deg, of_decide_eq_true hadeg] at hadd; omega
                · intro m hm
                  have ⟨hmF, hmdeg⟩ := List.mem_filter.mp hm
                  have hbm_deg : monoDeg (addMono (baseline M B Q) m) = j := by
                    rw [monoDeg_add, hb_deg, of_decide_eq_true hmdeg]; omega
                  have hbm_fire : firesB M B Q (addMono (baseline M B Q) m) = true := by
                    rw [firesB_iff]; intro i _; unfold addMono; omega
                  have hbm_in : addMono (baseline M B Q) m ∈ pStar M B F Q := by
                    rw [mem_pStar_iff M hB F hQB]
                    refine ⟨fun i hQi => by unfold addMono baseline; rw [hFQ.2.1 m hmF i hQi]; simp [hQi],
                      fun T hTQ hTne hfireT => ?_⟩
                    by_cases hTeq : T = Q
                    · subst hTeq
                      have hsub_eq : subMono (restrictMono T (addMono (baseline M B T) m)) (baseline M B T) = m := by
                        funext i; unfold subMono restrictMono addMono
                        cases hTi : T i
                        · simp [hFQ.2.1 m hmF i hTi]
                        · simp
                      rw [hsub_eq]; exact ⟨hdead, hmF⟩
                    · exact hFQ.2.2.2 m hmF T hTQ hTne hTeq hfireT
                  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hbm_in, decide_eq_true hbm_deg⟩, hbm_fire⟩
                · intro a ha
                  have ⟨haPs, hfire⟩ := List.mem_filter.mp ha
                  have haP := (mem_pStar_iff M hB F hQB a).mp (List.mem_filter.mp haPs).1
                  funext i; unfold addMono subMono restrictMono
                  cases hQi : Q i
                  · unfold baseline; simp [hQi, haP.1 i hQi]
                  · have hle := (firesB_iff M B Q a).mp hfire i hQi; simp; omega
                · intro m hm
                  have hmF := (List.mem_filter.mp hm).1
                  funext i; unfold subMono restrictMono addMono
                  cases hQi : Q i
                  · simp [hFQ.2.1 m hmF i hQi]
                  · simp
              unfold layerCount
              rw [countP_eq_length_filter, countP_eq_length_filter]
              exact congrArg Int.ofNat hlen_eq
            · simp only [hjU, ↓reduceIte]
              have hz : ∀ l : List (Monomial n), (∀ a ∈ l, monoDeg a = j) →
                  l.countP (fun a => firesB M B Q a) = 0 := by
                intro l hl; induction l with
                | nil => rfl
                | cons a r ihr =>
                  rw [List.countP_cons, ihr (fun x hx => hl x (List.mem_cons_of_mem a hx))]
                  cases hf : firesB M B Q a
                  · simp
                  · exfalso
                    have hdiv : monoDivides (baseline M B Q) a := by
                      intro i; unfold baseline; cases hQi : Q i
                      · simp
                      · have hle0 := (firesB_iff M B Q a).mp hf i hQi; unfold baseline at hle0; simp only [hQi, ↓reduceIte] at hle0 ⊢; exact hle0
                    have hle := monoDeg_le_of_divides hdiv
                    rw [hb_deg, hl a List.mem_cons_self] at hle; omega
              rw [hz Ps (fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2)]; rfl
        -- Piece 2: Inclusion-exclusion on {a ∈ Ps : ∃ i ∈ Q, a i < w i}!
        have hIE := ie_count_some Ps Q ltW
        rw [← hPs_len, hpart, hFire_eq, hIE]
        congr 1
        apply sumInt_map_congr; intro L _
        by_cases hLQ : sub L Q ∧ L ≠ emptySet
        · simp only [hLQ.1, decide_true, hLQ.2, decide_false, Bool.not_false, Bool.and_true, ↓reduceIte]
          congr 1
          -- Show Ps.countP (∀ i ∈ L, a i < w i) = layerCount (filtered pStar) j = convInt (boxLayerCount L w) (layerCount (pStar (Q\L))) j!
          let PL := (pStar M B F Q).filter (fun a => (List.finRange n).all (fun i => !L i || ltW i a))
          have hcnt_eq : (Ps.countP (fun a => (List.finRange n).all (fun i => !L i || ltW i a)) : Int) =
              (layerCount PL j : Int) := by
            unfold Ps PL layerCount
            rw [countP_eq_length_filter, countP_eq_length_filter]
            have hfeq : ((pStar M B F Q).filter (fun a => decide (monoDeg a = j))).filter
                  (fun a => (List.finRange n).all (fun i => !L i || ltW i a)) =
                ((pStar M B F Q).filter (fun a => (List.finRange n).all (fun i => !L i || ltW i a))).filter
                  (fun a => decide (monoDeg a = j)) := by
              rw [List.filter_filter, List.filter_filter]
              congr 1; funext a; exact Bool.and_comm _ _
            rw [hfeq]
          rw [hcnt_eq]
          have hdisj : inter L (sdiff Q L) = emptySet := by
            apply subset_ext; intro i; unfold inter sdiff emptySet; cases Q i <;> cases L i <;> rfl
          have hQLB : sub (sdiff Q L) (compl B) := fun i hi => hQB i ((Bool.and_eq_true _ _).mp hi).1
          apply layerCount_disjoint_prod hdisj (boxMonos L w) (pStar M B F (sdiff Q L)) PL
            (nodup_boxMonos L w) (pStar_isOrderIdeal M hB F hF hQLB).1.1
            (nodup_filter (pStar_isOrderIdeal M hB F hF hQB).1.1 _)
            (fun u hu => ((mem_boxMonos_iff L w u).mp hu).2)
            (fun v hv => ((mem_pStar_iff M hB F hQLB v).mp hv).1)
          intro a; unfold PL
          rw [List.mem_filter, mem_pStar_iff M hB F hQB, List.all_eq_true]
          constructor
          · rintro ⟨⟨hsupQ, hallT⟩, hltL⟩
            have ha_lt : ∀ i, L i = true → a i < w i := fun i hLi => by
              have h1 := hltL i (List.mem_finRange i); rw [hLi, Bool.not_true, Bool.false_or] at h1
              exact of_decide_eq_true h1
            refine ⟨restrictMono L a, ?_, restrictMono (sdiff Q L) a, ?_, ?_⟩
            · rw [mem_boxMonos_iff]
              refine ⟨fun i hLi => by unfold restrictMono; rw [hLi]; exact ha_lt i hLi,
                fun i hLi => by unfold restrictMono; simp [hLi]⟩
            · rw [mem_pStar_iff M hB F hQLB]
              refine ⟨fun i hi => by unfold restrictMono; simp [hi], fun T hTQL hTne hfireT => ?_⟩
              have hTQ : sub T Q := fun i hi => ((Bool.and_eq_true _ _).mp (hTQL i hi)).1
              have hfire_a : firesB M B T a = true := by
                rw [firesB_iff] at hfireT ⊢; intro i hTi
                have := hfireT i hTi; unfold restrictMono at this; rw [hTQL i hTi] at this; exact this
              have ⟨hdeadT, hmT⟩ := hallT T hTQ hTne hfire_a
              have hres_eq : restrictMono T (restrictMono (sdiff Q L) a) = restrictMono T a := by
                funext i; unfold restrictMono; cases hTi : T i
                · simp
                · simp [hTQL i hTi]
              rw [hres_eq]; exact ⟨hdeadT, hmT⟩
            · funext i; unfold addMono restrictMono sdiff
              cases hLi : L i
              · cases hQi : Q i
                · simp [hsupQ i hQi]
                · simp
              · simp
          · rintro ⟨u, hu, v, hv, rfl⟩
            have ⟨hu1, hu2⟩ := (mem_boxMonos_iff L w u).mp hu
            have ⟨hv1, hv2⟩ := (mem_pStar_iff M hB F hQLB v).mp hv
            have halt_uv : ∀ i, L i = true → addMono u v i < w i := fun i hLi => by
              unfold addMono
              have hv0 : v i = 0 := hv1 i (by unfold sdiff; simp [hLi])
              rw [hv0, Nat.add_zero]; exact hu1 i hLi
            refine ⟨⟨fun i hQi => ?_, fun T hTQ hTne hfireT => ?_⟩, fun i _ => ?_⟩
            · unfold addMono
              have hLi : L i = false := by cases h : L i; rfl; exfalso; have := hLQ.1 i h; rw [hQi] at this; exact Bool.noConfusion this
              have hQLi : sdiff Q L i = false := by unfold sdiff; simp [hQi]
              rw [hu2 i hLi, hv1 i hQLi]
            · -- Any stratum T ⊆ Q fired by u + v must be disjoint from L (since u_i < w_i ≤ b_T(i) for i ∈ L ∩ T)!
              have hT_disj : sub T (sdiff Q L) := fun i hTi => by
                unfold sdiff; rw [hTQ i hTi, Bool.true_and]
                cases hLi : L i
                · rfl
                · exfalso
                  have h1 := (firesB_iff M B T (addMono u v)).mp hfireT i hTi
                  have h2 := baseline_antitone M B hTQ hTi
                  have h3 := halt_uv i hLi
                  unfold w at h3; omega
              have hfire_v : firesB M B T v = true := by
                rw [firesB_iff] at hfireT ⊢; intro i hTi
                have hLi : L i = false := eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp (hT_disj i hTi)).2
                have h1 := hfireT i hTi; unfold addMono at h1; rw [hu2 i hLi, Nat.zero_add] at h1; exact h1
              have ⟨hdeadT, hmT⟩ := hv2 T hT_disj hTne hfire_v
              have hres_eq : restrictMono T (addMono u v) = restrictMono T v := by
                funext i; unfold restrictMono addMono
                cases hTi : T i
                · simp
                · have hLi : L i = false := eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp (hT_disj i hTi)).2
                  simp [hu2 i hLi]
              rw [hres_eq]; exact ⟨hdeadT, hmT⟩
            · cases hLi : L i
              · simp
              · simp [ltW, halt_uv i hLi]
        · have hf : (decide (sub L Q) && !decide (L = emptySet)) = false := by
            cases h1 : decide (sub L Q)
            · rfl
            · cases h2 : decide (L = emptySet)
              · exfalso; exact hLQ ⟨of_decide_eq_true h1, of_decide_eq_false h2⟩
              · rfl
          simp [hf]
      -- =====================================================================
      -- PART B: MATROID SIDE — Eq. (2) (`eq:ie-fib`) for `N = M | (B ∪ Q)`!
      -- =====================================================================
      have hMatroid : (restrictSub M (union B Q)).hCoeff j =
          JQ j + sumInt ((allSubsets n).map (fun L =>
            if decide (sub L Q) && !decide (L = emptySet) then
              negOnePow (card L - 1) *
                convInt (fun t => (boxLayerCount L w t : Int))
                        (fun t => (restrictSub M (union B (sdiff Q L))).hCoeff t) j
            else 0)) := by
        let N := restrictSub M (union B Q)
        have hN_rk : N.rank = M.rank := by
          change M.rk (inter fullSet (union B Q)) = M.rank
          rw [inter_comm, inter_full]
          have hge : M.rank ≤ M.rk (union B Q) := by
            rw [← hB.2, ← (isIndep_iff M B).mp hB.1]; exact M.rk_mono B (union B Q) (sub_union_left B Q)
          have hle := rk_le_rank M (union B Q); omega
        -- For every independent set I of N, either U_Q ⊆ I or ∃ i ∈ Q with ¬ W_i(Q) ⊆ I!
        let missW : Fin n → Subset n → Bool := fun i I => !decide (sub (privBlock M B Q i) I)
        let fFull : Nat → Int := fun s =>
          ((allSubsets n).countP (fun I => N.isIndep I && decide (card I = s) && decide (sub (privUnion M B Q) I)) : Int)
        let fMissL : Subset n → Nat → Int := fun L s =>
          ((allSubsets n).countP (fun I => N.isIndep I && decide (card I = s) &&
            (List.finRange n).all (fun i => !L i || missW i I)) : Int)
        -- Step B1: Inclusion-exclusion on N.fCoeff s!
        have hf_ie : ∀ s : Nat, (N.fCoeff s : Int) =
            fFull s + sumInt ((allSubsets n).map (fun L =>
              if decide (sub L Q) && !decide (L = emptySet) then negOnePow (card L - 1) * fMissL L s else 0)) := by
          intro s
          let Is := (allSubsets n).filter (fun I => N.isIndep I && decide (card I = s))
          have hIs_len : (Is.length : Int) = (N.fCoeff s : Int) := by
            unfold Is FinMatroid.fCoeff; rw [countP_eq_length_filter]
          have hpart : (Is.length : Int) =
              (Is.countP (fun I => decide (sub (privUnion M B Q) I)) : Int) +
              (Is.countP (fun I => (List.finRange n).any (fun i => Q i && missW i I)) : Int) := by
            have aux : ∀ l : List (Subset n),
                l.length = l.countP (fun I => decide (sub (privUnion M B Q) I)) +
                           l.countP (fun I => (List.finRange n).any (fun i => Q i && missW i I)) := by
              intro l; induction l with
              | nil => rfl
              | cons I r ihr =>
                rw [List.length_cons, List.countP_cons, List.countP_cons, ihr]
                have hiff_U : sub (privUnion M B Q) I ↔ ∀ i : Fin n, Q i = true → sub (privBlock M B Q i) I := by
                  constructor
                  · intro h i hQi x hx; exact h x (by unfold privUnion; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp [hQi, hx]⟩)
                  · intro h x hx; unfold privUnion at hx; rw [List.any_eq_true] at hx
                    obtain ⟨i, _, hi⟩ := hx; have ⟨hQi, hWi⟩ := (Bool.and_eq_true _ _).mp hi
                    exact h i hQi x hWi
                cases hsU : decide (sub (privUnion M B Q) I)
                · have hany : (List.finRange n).any (fun i => Q i && missW i I) = true :=
                    Classical.byContradiction fun hfalse => of_decide_eq_false hsU (hiff_U.mpr fun i hQi =>
                      Classical.byContradiction fun hns => hfalse (by
                        rw [List.any_eq_true]
                        exact ⟨i, List.mem_finRange i, by unfold missW; simp [hQi, hns]⟩))
                  simp [hany]; omega
                · have hnone : (List.finRange n).any (fun i => Q i && missW i I) = false := by
                    rw [List.any_eq_false]; intro i _
                    cases hQi : Q i
                    · simp
                    · unfold missW; simp [hiff_U.mp (of_decide_eq_true hsU) i hQi]
                  simp [hnone]; omega
            have := aux Is; omega
          have hIE := ie_count_some Is Q missW
          have hcnt_filt : ∀ P : Subset n → Bool,
              Is.countP P = (allSubsets n).countP (fun I => N.isIndep I && decide (card I = s) && P I) := by
            intro P; unfold Is; rw [countP_eq_length_filter, countP_eq_length_filter, List.filter_filter]
            congr 1; congr 1; funext I; exact Bool.and_comm _ _
          rw [← hIs_len, hpart, hIE, hcnt_filt]
          congr 1; apply sumInt_map_congr; intro L _
          by_cases hL : sub L Q ∧ L ≠ emptySet
          · simp only [hL.1, decide_true, hL.2, decide_false, Bool.not_false, Bool.and_true, ↓reduceIte]
            rw [hcnt_filt]
          · have hf : (decide (sub L Q) && !decide (L = emptySet)) = false := by
              cases h1 : decide (sub L Q); rfl
              cases h2 : decide (L = emptySet); exact absurd ⟨of_decide_eq_true h1, of_decide_eq_false h2⟩ hL; rfl
            simp [hf]
        -- Apply hTransform N.rank to hf_ie!
        rw [hCoeff_eq_hTransform N j]
        have htr_eq : hTransform N.rank (fun s => (N.fCoeff s : Int)) j =
            hTransform N.rank fFull j +
            sumInt ((allSubsets n).map (fun L =>
              if decide (sub L Q) && !decide (L = emptySet) then
                negOnePow (card L - 1) * hTransform N.rank (fMissL L) j
              else 0)) := by
          have h1 : hTransform N.rank (fun s => (N.fCoeff s : Int)) j =
              hTransform N.rank (fun s => fFull s + sumInt ((allSubsets n).map (fun L =>
                if decide (sub L Q) && !decide (L = emptySet) then negOnePow (card L - 1) * fMissL L s else 0))) j :=
            hTransform_congr N.rank _ _ hf_ie j
          rw [h1, hTransform_add, hTransform_sum]
          congr 1; apply sumInt_map_congr; intro L _
          by_cases hL : sub L Q ∧ L ≠ emptySet
          · simp only [hL.1, decide_true, hL.2, decide_false, Bool.not_false, Bool.and_true, ↓reduceIte]
            exact hTransform_scale N.rank (negOnePow (card L - 1)) (fMissL L) j
          · have hf : (decide (sub L Q) && !decide (L = emptySet)) = false := by
              cases h1' : decide (sub L Q); rfl
              cases h2' : decide (L = emptySet); exact absurd ⟨of_decide_eq_true h1', of_decide_eq_false h2'⟩ hL; rfl
            simp only [hf, Bool.false_eq_true, ↓reduceIte]
            exact hTransform_zero_fn N.rank j
        rw [htr_eq]
        -- Step B2: Identify hTransform N.rank fFull j = JQ j!
        have hFull_eq : hTransform N.rank fFull j = JQ j := by
          unfold JQ
          have hU_sub_BQ : sub (privUnion M B Q) (union B Q) := fun x hx => by
            have h1 := privUnion_sub_stratumA M B Q x hx
            unfold stratumA union at h1; unfold union
            rcases (Bool.or_eq_true _ _).mp h1 with hQx | hPx
            · simp [hQx]
            · simp [stratumP_sub_B M B Q x hPx]
          cases hdead : isDeadB M B Q
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hf0 : ∀ s : Nat, fFull s = 0 := by
              intro s; unfold fFull
              have hz : ∀ l : List (Subset n),
                  l.countP (fun I => N.isIndep I && decide (card I = s) && decide (sub (privUnion M B Q) I)) = 0 := by
                intro l; induction l with
                | nil => rfl
                | cons I r ihr =>
                  rw [List.countP_cons, ihr]
                  cases h1 : N.isIndep I && decide (card I = s) && decide (sub (privUnion M B Q) I)
                  · simp
                  · exfalso
                    have ⟨h12, hUI⟩ := (Bool.and_eq_true _ _).mp h1
                    have hIind := ((Bool.and_eq_true _ _).mp h12).1
                    have hUind_N := indep_subset N hIind (of_decide_eq_true hUI)
                    have hUind_M : M.isIndep (privUnion M B Q) = true := by
                      unfold FinMatroid.isIndep N at hUind_N; rw [restrictSub_rk] at hUind_N
                      have hi0 : inter (privUnion M B Q) (union B Q) = privUnion M B Q := by
                        apply subset_ext; intro z; unfold inter; cases h : privUnion M B Q z; rfl; simp [hU_sub_BQ z h]
                      rw [hi0] at hUind_N; exact hUind_N
                    change M.isIndep (privUnion M B Q) = false at hdead
                    rw [hUind_M] at hdead; exact Bool.noConfusion hdead
              rw [hz (allSubsets n)]; rfl
            rw [hTransform_congr N.rank fFull (fun _ => 0) hf0 j, hTransform_zero_fn]
          · simp only [↓reduceIte]
            let U := privUnion M B Q
            let NU := contractSub N U
            have hU_ind_N : N.isIndep U = true := by
              unfold FinMatroid.isIndep N; rw [restrictSub_rk]
              have hi0 : inter U (union B Q) = U := by
                apply subset_ext; intro z; unfold inter; cases h : U z; rfl; simp [hU_sub_BQ z h]
              rw [hi0]; exact hdead
            have hU_le_N : card U ≤ N.rank := by
              rw [← (isIndep_iff N U).mp hU_ind_N]; exact rk_le_rank N U
            have hNU_rk : NU.rank = N.rank - card U := by
              unfold NU; change N.rk (union fullSet U) - N.rk U = N.rank - card U
              have hu0 : union fullSet U = fullSet := by apply subset_ext; intro z; simp [union, fullSet]
              rw [hu0, (isIndep_iff N U).mp hU_ind_N]; rfl
            -- Bijection: I indep in N with U ⊆ I ↔ I = union U J with J indep in NU and J ∩ U = ∅!
            have hfFull_eq : ∀ s : Nat, fFull s = if card U ≤ s then (NU.fCoeff (s - card U) : Int) else 0 := by
              intro s
              by_cases hs : card U ≤ s
              · simp only [hs, ↓reduceIte]; unfold fFull FinMatroid.fCoeff
                congr 1; rw [countP_eq_length_filter, countP_eq_length_filter]
                apply length_eq_of_nodup_bij (nodup_filter (allSubsets_nodup n) _) (nodup_filter (allSubsets_nodup n) _)
                  (fun I => sdiff I U) (fun J => union U J)
                · intro I hI
                  have ⟨_, hcond⟩ := List.mem_filter.mp hI
                  have ⟨h12, hUI_b⟩ := (Bool.and_eq_true _ _).mp hcond
                  have ⟨hIind, hIc_b⟩ := (Bool.and_eq_true _ _).mp h12
                  have hUI := of_decide_eq_true hUI_b
                  have hIc := of_decide_eq_true hIc_b
                  have hu_sd : union (sdiff I U) U = I := by
                    apply subset_ext; intro z; unfold union sdiff; cases hUz : U z
                    · cases I z <;> rfl
                    · simp [hUI z hUz]
                  have hi_sd : inter (sdiff I U) U = emptySet := by
                    apply subset_ext; intro z; unfold inter sdiff emptySet; cases I z <;> cases U z <;> rfl
                  have hcu := card_union_add_card_inter (sdiff I U) U
                  rw [hu_sd, hi_sd, card_empty] at hcu
                  have hJind : NU.isIndep (sdiff I U) = true := by
                    rw [isIndep_iff]; unfold NU; change N.rk (union (sdiff I U) U) - N.rk U = card (sdiff I U)
                    rw [hu_sd, (isIndep_iff N I).mp hIind, (isIndep_iff N U).mp hU_ind_N]; omega
                  exact List.mem_filter.mpr ⟨mem_allSubsets _, by simp [hJind, show card (sdiff I U) = s - card U by omega]⟩
                · intro J hJ
                  have ⟨_, hcond⟩ := List.mem_filter.mp hJ
                  have ⟨hJind, hJc_b⟩ := (Bool.and_eq_true _ _).mp hcond
                  have hJc := of_decide_eq_true hJc_b
                  -- J is indep in NU = N / U, so J ∩ U = ∅ (elements of U are loops of NU)!
                  have hJU_disj : inter J U = emptySet := by
                    apply subset_ext; intro z; unfold inter emptySet
                    cases hJz : J z
                    · rfl
                    · cases hUz : U z
                      · rfl
                      · exfalso
                        have hloop : NU.rk (sing z) = 0 := by
                          unfold NU; change N.rk (union (sing z) U) - N.rk U = 0
                          have hu0 : union (sing z) U = U := by
                            apply subset_ext; intro w; unfold union sing; by_cases hw : w = z; subst hw; simp [hUz]; simp [hw]
                          rw [hu0]; omega
                        have hsub : sub (sing z) J := fun w hw => by rw [of_decide_eq_true hw]; exact hJz
                        have h1 := (isIndep_iff NU _).mp (indep_subset NU hJind hsub)
                        rw [card_sing] at h1; omega
                  have hcu := card_union_add_card_inter U J
                  rw [inter_comm, hJU_disj, card_empty] at hcu
                  have hUJ_ind : N.isIndep (union U J) = true := by
                    rw [isIndep_iff]
                    have h1 := (isIndep_iff NU J).mp hJind
                    unfold NU at h1; change N.rk (union J U) - N.rk U = card J at h1
                    rw [union_comm] at h1
                    have hleU := N.rk_mono U (union U J) (sub_union_left U J)
                    rw [(isIndep_iff N U).mp hU_ind_N] at h1 hleU; omega
                  have hsubU : sub (privUnion M B Q) (union U J) := sub_union_left U J
                  exact List.mem_filter.mpr ⟨mem_allSubsets _, by
                    simp only [hUJ_ind, decide_eq_true (show card (union U J) = s by omega), decide_eq_true hsubU, Bool.and_true]⟩
                · intro I hI
                  have hUI := of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hI).2).2
                  apply subset_ext; intro z; unfold union sdiff; cases hUz : U z
                  · cases I z <;> rfl
                  · simp [hUI z hUz]
                · intro J hJ
                  have hJind := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hJ).2).1
                  apply subset_ext; intro z; unfold sdiff union
                  cases hUz : U z
                  · simp
                  · simp only [Bool.not_true, Bool.and_false]
                    cases hJz : J z
                    · rfl
                    · exfalso
                      have hloop : NU.rk (sing z) = 0 := by
                        unfold NU; change N.rk (union (sing z) U) - N.rk U = 0
                        have hu0 : union (sing z) U = U := by
                          apply subset_ext; intro w; unfold union sing; by_cases hw : w = z; subst hw; simp [hUz]; simp [hw]
                        rw [hu0]; omega
                      have hsubz : sub (sing z) J := fun w hw => by unfold sing at hw; rw [of_decide_eq_true hw]; exact hJz
                      have h1 := (isIndep_iff NU _).mp (indep_subset NU hJind hsubz)
                      rw [card_sing] at h1; omega
              · simp only [hs, ↓reduceIte]; unfold fFull
                have hz : ∀ l : List (Subset n),
                    l.countP (fun I => N.isIndep I && decide (card I = s) && decide (sub U I)) = 0 := by
                  intro l; induction l with
                  | nil => rfl
                  | cons I r ihr =>
                    rw [List.countP_cons, ihr]
                    cases h : N.isIndep I && decide (card I = s) && decide (sub U I)
                    · simp
                    · exfalso
                      have ⟨h12, hUI⟩ := (Bool.and_eq_true _ _).mp h
                      have hIc := of_decide_eq_true ((Bool.and_eq_true _ _).mp h12).2
                      have := card_mono (of_decide_eq_true hUI); omega
                rw [hz (allSubsets n)]; rfl
            -- Now hTransform_shift converts fFull to NU.hCoeff (j - card U)!
            have htr_sh : hTransform N.rank fFull j =
                if card U ≤ j then NU.hCoeff (j - card U) else 0 := by
              have h1 : hTransform N.rank fFull j =
                  hTransform N.rank (fun s => if card U ≤ s then (NU.fCoeff (s - card U) : Int) else 0) j :=
                hTransform_congr N.rank _ _ hfFull_eq j
              rw [h1, hTransform_shift N.rank (card U) hU_le_N (fun s => (NU.fCoeff s : Int)) j, ← hNU_rk, ← hCoeff_eq_hTransform NU]
            rw [htr_sh]
            -- Finally: elements of B \ P(Q) are coloops of NU, and deleting them gives K_Q!
            let Ccol := sdiff B (stratumP M B Q)
            have hCcol_is : ∀ x : Fin n, Ccol x = true → IsColoop NU x := by
              intro x hxC
              have ⟨hxB, hxP_b⟩ := (Bool.and_eq_true _ _).mp hxC
              have hxP : stratumP M B Q x = false := eq_false_of_not_eq_true hxP_b
              -- Every z ∈ (union B Q) \ {x} lies in cl M (erase B x)!
              have hsub_cl : sub (erase (union B Q) x) (cl M (erase B x)) := by
                intro z hz
                have hzx : z ≠ x := by unfold erase at hz; intro h; subst h; simp at hz
                have hzU := erase_sub (union B Q) x z hz
                unfold union at hzU
                rcases (Bool.or_eq_true _ _).mp hzU with hzB | hzQ
                · exact sub_cl M (erase B x) z (by unfold erase; simp [hzB, hzx])
                · have hPzx : fundSupp M B z x = false := by
                    cases h : fundSupp M B z x; rfl; exfalso
                    have ht : stratumP M B Q x = true := by
                      unfold stratumP; rw [List.any_eq_true]; exact ⟨z, List.mem_finRange z, by simp [hzQ, h]⟩
                    rw [hxP] at ht; exact Bool.noConfusion ht
                  cases hcl : cl M (erase B x) z
                  · exfalso; have := (fundSupp_iff_in_cl_erase M hB hxB).mpr hcl; rw [hPzx] at this; exact Bool.noConfusion this
                  · rfl
              have hx_not_U : U x = false := by
                cases h : U x; rfl; exfalso
                have h1 := privUnion_sub_stratumA M B Q x h
                unfold stratumA union at h1
                rcases (Bool.or_eq_true _ _).mp h1 with hQx | hPx
                · have := hQB x hQx; unfold compl at this; rw [hxB] at this; exact Bool.noConfusion this
                · rw [hxP] at hPx; exact Bool.noConfusion hPx
              have her_rk : N.rk (erase fullSet x) ≤ M.rank - 1 := by
                change M.rk (inter (erase fullSet x) (union B Q)) ≤ M.rank - 1
                have hi0 : inter (erase fullSet x) (union B Q) = erase (union B Q) x := by
                  apply subset_ext; intro z; unfold inter erase fullSet; cases union B Q z <;> cases decide (z = x) <;> rfl
                rw [hi0]
                have h1 := M.rk_mono _ _ hsub_cl; rw [rk_cl] at h1
                have h2 := (isIndep_iff M _).mp (indep_subset M hB.1 (erase_sub B x))
                have h3 := card_erase_of_true hxB; have h4 := hB.2; omega
              have hpos : 0 < M.rank := by have := card_erase_of_true hxB; have := hB.2; omega
              unfold IsColoop; rw [hNU_rk, hN_rk]
              unfold NU; change N.rk (union (erase fullSet x) U) - N.rk U < M.rank - card U
              have hu0 : union (erase fullSet x) U = erase fullSet x := by
                apply subset_ext; intro z; unfold union erase fullSet
                by_cases hzx : z = x; subst hzx; simp [hx_not_U]; simp [hzx]
              rw [hu0, (isIndep_iff N U).mp hU_ind_N]
              -- Also card U ≤ M.rank - 1 since U ⊆ erase (union B Q) x!
              have hU_le : card U ≤ M.rank - 1 := by
                have hUsub : sub U (erase (union B Q) x) := fun z hz => by
                  unfold erase; have hne : z ≠ x := fun h => by subst h; rw [hx_not_U] at hz; exact Bool.noConfusion hz
                  simp [hU_sub_BQ z hz, hne]
                have h1 := M.rk_mono _ _ hUsub; have h2 := (isIndep_iff M U).mp hdead
                have h3 := M.rk_mono _ _ hsub_cl; rw [rk_cl] at h3
                have h4 := (isIndep_iff M _).mp (indep_subset M hB.1 (erase_sub B x))
                have h5 := card_erase_of_true hxB; have h6 := hB.2; omega
              omega
            have hdel_eq : deleteSub NU Ccol = stratumK M B Q := by
              apply finMatroid_ext; intro X
              unfold deleteSub NU stratumK N Ccol
              rw [restrictSub_rk]
              change M.rk (inter (union (inter X (compl (sdiff B (stratumP M B Q)))) U) (union B Q)) -
                     M.rk (inter U (union B Q)) =
                     M.rk (inter (union X U) (stratumA M B Q)) -
                     M.rk (inter U (stratumA M B Q))
              have h1 : inter (union (inter X (compl (sdiff B (stratumP M B Q)))) U) (union B Q) =
                  inter (union X U) (stratumA M B Q) := by
                apply subset_ext; intro z; unfold stratumA; unfold inter union compl sdiff; dsimp only
                cases hXz : X z <;> cases hUz : U z <;> cases hBz : B z <;> cases hQz : Q z <;> cases hPz : stratumP M B Q z
                all_goals first
                  | rfl
                  | (exfalso; have := stratumP_sub_B M B Q z hPz; rw [hBz] at this; exact Bool.noConfusion this)
                  | (exfalso; have := hQB z hQz; unfold compl at this; rw [hBz] at this; exact Bool.noConfusion this)
                  | (exfalso; have hU' : privUnion M B Q z = true := hUz; have := privUnion_sub_stratumA M B Q z hU'; unfold stratumA union at this; simp [hQz, hPz] at this)
              have h2 : inter U (union B Q) = inter U (stratumA M B Q) := by
                apply subset_ext; intro z; unfold inter
                cases hUz : U z
                · rfl
                · simp [hU_sub_BQ z hUz, privUnion_sub_stratumA M B Q z hUz]
              rw [h1, h2]
            have hh_eq := (deleteSub_coloops_hCoeff (card Ccol) NU Ccol rfl hCcol_is).2
            rw [hdel_eq] at hh_eq
            change (if card U ≤ j then NU.hCoeff (j - card U) else 0) =
              if card U ≤ j then (stratumK M B Q).hCoeff (j - card U) else 0
            by_cases hjU : card U ≤ j
            · simp only [hjU, ↓reduceIte]; exact (hh_eq (j - card U)).symm
            · simp [hjU]
        -- Step B3: For each nonempty L ⊆ Q, prove hTransform N.rank (fMissL L) j =
        --   convInt (boxLayerCount L w) ((restrictSub M (union B (sdiff Q L))).hCoeff) j!
        rw [hFull_eq]
        congr 1; apply sumInt_map_congr; intro L _
        by_cases hL : sub L Q ∧ L ≠ emptySet
        · simp only [hL.1, decide_true, hL.2, decide_false, Bool.not_false, Bool.and_true, ↓reduceIte]
          congr 1
          -- Let W_L := ⋃_{i ∈ L} W_i(Q), N' := deleteSub N W_L!
          -- By series_class_property, I is indep in N with (∀ i ∈ L, ¬ W_i ⊆ I)
          -- iff I = I' ⊔ ⨆_{i ∈ L} S_i with I' indep in N' and each S_i ⊂neq W_i!
          let WL : Subset n := fun x => (List.finRange n).any (fun i => L i && privBlock M B Q i x)
          let N' := deleteSub N WL
          -- Also N' is obtained from N_{Q\L} by deleting the coloops (WL \ L)!
          let NQL := restrictSub M (union B (sdiff Q L))
          let WLcol := sdiff WL L
          -- Prove: every x ∈ WLcol is a coloop of NQL, and deleteSub NQL WLcol = N'!
          have hWL_sub_BQ : sub WL (union B Q) := fun x hx => by
            unfold WL at hx; rw [List.any_eq_true] at hx; obtain ⟨i, _, hi⟩ := hx
            have ⟨hLi, hWi⟩ := (Bool.and_eq_true _ _).mp hi
            have hQi := hL.1 i hLi
            have hU : privUnion M B Q x = true := by unfold privUnion; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp [hQi, hWi]⟩
            have hA := privUnion_sub_stratumA M B Q x hU
            unfold stratumA union at hA; unfold union
            rcases (Bool.or_eq_true _ _).mp hA with hQx | hPx
            · simp [hQx]
            · simp [stratumP_sub_B M B Q x hPx]
          have hWLcol_sub_B : sub WLcol B := fun x hx => by
            have ⟨hWLx, hLx_b⟩ := (Bool.and_eq_true _ _).mp hx
            have hLx : L x = false := eq_false_of_not_eq_true hLx_b
            unfold WL at hWLx; rw [List.any_eq_true] at hWLx; obtain ⟨i, _, hi⟩ := hWLx
            have ⟨hLi, hWi⟩ := (Bool.and_eq_true _ _).mp hi
            unfold privBlock at hWi
            rcases (Bool.or_eq_true _ _).mp hWi with hxi | hPi
            · rw [of_decide_eq_true hxi] at hLx; rw [hLi] at hLx; exact Bool.noConfusion hLx
            · exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hPi).1).1
          have hWLcol_is_col : ∀ x : Fin n, WLcol x = true → IsColoop NQL x := by
            intro x hx
            have hxB := hWLcol_sub_B x hx
            have ⟨hWLx, hLx_b⟩ := (Bool.and_eq_true _ _).mp hx
            have hLx : L x = false := eq_false_of_not_eq_true hLx_b
            unfold WL at hWLx; rw [List.any_eq_true] at hWLx; obtain ⟨i, _, hi⟩ := hWLx
            have ⟨hLi, hWi⟩ := (Bool.and_eq_true _ _).mp hi
            have hxi : x ≠ i := fun h => by subst h; rw [hLi] at hLx; exact Bool.noConfusion hLx
            unfold privBlock at hWi; rw [decide_eq_false hxi, Bool.false_or] at hWi
            have ⟨_, hall⟩ := (Bool.and_eq_true _ _).mp hWi; rw [List.all_eq_true] at hall
            -- Every z ∈ union B (sdiff Q L) \ {x} lies in cl M (erase B x)!
            have hsub_cl : sub (erase (union B (sdiff Q L)) x) (cl M (erase B x)) := by
              intro z hz
              have hzx : z ≠ x := by unfold erase at hz; intro h; subst h; simp at hz
              have hzU := erase_sub (union B (sdiff Q L)) x z hz
              unfold union at hzU
              rcases (Bool.or_eq_true _ _).mp hzU with hzB | hzQL
              · exact sub_cl M (erase B x) z (by unfold erase; simp [hzB, hzx])
              · have ⟨hzQ, hzL_b⟩ := (Bool.and_eq_true _ _).mp hzQL
                have hzi : z ≠ i := fun h => by subst h; rw [hLi] at hzL_b; exact Bool.noConfusion hzL_b
                have hPz : fundSupp M B z x = false := by
                  have h1 := hall z (List.mem_finRange z)
                  cases h : fundSupp M B z x; rfl; simp [hzQ, hzi, h] at h1
                cases hcl : cl M (erase B x) z
                · exfalso; have := (fundSupp_iff_in_cl_erase M hB hxB).mpr hcl; rw [hPz] at this; exact Bool.noConfusion this
                · rfl
            have hNQL_rk : NQL.rank = M.rank := by
              unfold NQL; change M.rk (inter fullSet (union B (sdiff Q L))) = M.rank
              rw [inter_comm, inter_full]
              have hge : M.rank ≤ M.rk (union B (sdiff Q L)) := by
                rw [← hB.2, ← (isIndep_iff M B).mp hB.1]; exact M.rk_mono B _ (sub_union_left B _)
              have hle := rk_le_rank M (union B (sdiff Q L)); omega
            unfold IsColoop; rw [hNQL_rk]
            unfold NQL; change M.rk (inter (erase fullSet x) (union B (sdiff Q L))) < M.rank
            have hi0 : inter (erase fullSet x) (union B (sdiff Q L)) = erase (union B (sdiff Q L)) x := by
              apply subset_ext; intro z; unfold inter erase fullSet; cases union B (sdiff Q L) z <;> cases decide (z = x) <;> rfl
            rw [hi0]
            have h1 := M.rk_mono _ _ hsub_cl; rw [rk_cl] at h1
            have h2 := (isIndep_iff M _).mp (indep_subset M hB.1 (erase_sub B x))
            have h3 := card_erase_of_true hxB; have h4 := hB.2; omega
          have hN'_eq : deleteSub NQL WLcol = N' := by
            apply finMatroid_ext; intro X
            dsimp only [NQL, N', N, WLcol]; unfold deleteSub; rw [restrictSub_rk, restrictSub_rk, restrictSub_rk, restrictSub_rk]
            congr 1; apply subset_ext; intro z; unfold inter compl sdiff union; dsimp only
            have hL_imp_WL : L z = true → WL z = true := fun hLz => by
              unfold WL; rw [List.any_eq_true]; exact ⟨z, List.mem_finRange z, by unfold privBlock; simp [hLz]⟩
            cases hXz : X z <;> cases hBz : B z <;> cases hQz : Q z <;> cases hLz : L z <;> cases hWLz : WL z
            all_goals first
              | rfl
              | (exfalso; have := hL_imp_WL hLz; rw [hWLz] at this; exact Bool.noConfusion this)
              | (exfalso; have := hL.1 z hLz; rw [hQz] at this; exact Bool.noConfusion this)
              | (exfalso; have := hQB z hQz; unfold compl at this; rw [hBz] at this; exact Bool.noConfusion this)
              | (exfalso; have := hWL_sub_BQ z hWLz; unfold union at this; simp [hBz, hQz] at this)
          have hdel_col := deleteSub_coloops_hCoeff (card WLcol) NQL WLcol rfl hWLcol_is_col
          rw [hN'_eq] at hdel_col
          have hNQL_rk : NQL.rank = M.rank := by
            unfold NQL; change M.rk (inter fullSet (union B (sdiff Q L))) = M.rank
            rw [inter_comm, inter_full]
            have hge : M.rank ≤ M.rk (union B (sdiff Q L)) := by
              rw [← hB.2, ← (isIndep_iff M B).mp hB.1]; exact M.rk_mono B _ (sub_union_left B _)
            have hle := rk_le_rank M (union B (sdiff Q L)); omega
          have hN'_rk : N'.rank + card WLcol = N.rank := by rw [hN_rk, ← hNQL_rk]; exact hdel_col.1
          -- Calculate card WLcol = sum_{i ∈ L} (w i - 1)!
          have hWL_card : card WL = sumNat (((List.finRange n).filter L).map w) ∧
              card WLcol + card L = card WL := by
            -- Partition WL across disjoint privBlock M B Q i for i ∈ filter L (finRange n)
            have hsum : ∀ l : List (Fin n), l.Nodup → (∀ i ∈ l, L i = true) →
                card (fun x => l.any (fun i => privBlock M B Q i x)) = sumNat (l.map w) := by
              intro l hnd hl; induction l with
              | nil => change card emptySet = 0; exact card_empty
              | cons a r ihr =>
                have ⟨hna, hndr⟩ := List.nodup_cons.mp hnd
                have hLa := hl a List.mem_cons_self
                have hLr : ∀ i ∈ r, L i = true := fun i hi => hl i (List.mem_cons_of_mem a hi)
                have hu0 : (fun x => (a :: r).any (fun i => privBlock M B Q i x)) =
                    union (privBlock M B Q a) (fun x => r.any (fun i => privBlock M B Q i x)) := by
                  apply subset_ext; intro x; simp [List.any_cons, union]
                have hi0 : inter (privBlock M B Q a) (fun x => r.any (fun i => privBlock M B Q i x)) = emptySet := by
                  apply subset_ext; intro x; unfold inter emptySet
                  cases h1 : privBlock M B Q a x
                  · simp
                  · cases h2 : r.any (fun i => privBlock M B Q i x)
                    · simp [h2]
                    · exfalso; rw [List.any_eq_true] at h2; obtain ⟨i, hir, hix⟩ := h2
                      have hai : a ≠ i := fun h => hna (by rw [h]; exact hir)
                      have hd := congrFun (privBlock_disjoint M hQB (hL.1 a hLa) (hL.1 i (hLr i hir)) hai) x
                      unfold inter emptySet at hd; rw [h1, hix] at hd; exact Bool.noConfusion hd
                have hcu := card_union_add_card_inter (privBlock M B Q a) (fun x => r.any (fun i => privBlock M B Q i x))
                rw [← hu0, hi0, card_empty] at hcu
                have hwa : w a = card (privBlock M B Q a) := by unfold w baseline; rw [hL.1 a hLa]; rfl
                rw [List.map_cons, sumNat_cons, hwa, ← ihr hndr hLr]; omega
            have hWLeq : WL = fun x => ((List.finRange n).filter L).any (fun i => privBlock M B Q i x) := by
              apply subset_ext; intro x; unfold WL
              have aux : ∀ l : List (Fin n), l.any (fun i => L i && privBlock M B Q i x) =
                  (l.filter L).any (fun i => privBlock M B Q i x) := by
                intro l; induction l with
                | nil => rfl
                | cons a r ihr =>
                  rw [List.any_cons, List.filter_cons]
                  cases hLa : L a
                  · simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, ihr]
                  · simp only [Bool.true_and, ↓reduceIte, List.any_cons]; rw [ihr]
              exact aux (List.finRange n)
            have hc1 : card WL = sumNat (((List.finRange n).filter L).map w) := by
              rw [hWLeq]; exact hsum _ (nodup_filter (List.nodup_finRange n) L) (fun i hi => (List.mem_filter.mp hi).2)
            have hL_sub_WL : sub L WL := fun i hLi => by
              unfold WL; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by unfold privBlock; simp [hLi]⟩
            have hu1 : union WLcol L = WL := by
              apply subset_ext; intro x; unfold union WLcol sdiff
              cases hLx : L x
              · cases WL x <;> rfl
              · simp [hL_sub_WL x hLx]
            have hi1 : inter WLcol L = emptySet := by
              apply subset_ext; intro x; unfold inter WLcol sdiff emptySet; cases WL x <;> cases L x <;> rfl
            have hcu1 := card_union_add_card_inter WLcol L
            rw [hu1, hi1, card_empty] at hcu1
            exact ⟨hc1, by omega⟩
          -- Prove the key product formula for fMissL L:
          -- fMissL L = convInt (fBlocks L) (fun s => (N'.fCoeff s : Int))
          -- where fBlocks L counts tuples of proper subsets (S_i ⊂neq W_i(Q))_{i ∈ L} of total size s!
          -- Even cleaner: prove by induction on l ⊆ L (for any subset R ⊆ L)!
          have hblock_ind : ∀ (m : Nat) (R : Subset n), sub R L → card R = m →
              let WR : Subset n := fun x => (List.finRange n).any (fun i => R i && privBlock M B Q i x)
              let gR : Nat → Int := fun s =>
                ((allSubsets n).countP (fun I => decide (sub I WR) && decide (card I = s) &&
                  (List.finRange n).all (fun i => !R i || missW i I)) : Int)
              (∀ s, card (sdiff WR R) < s → gR s = 0) ∧
              ∀ t, hTransform (card (sdiff WR R)) gR t = (boxLayerCount R w t : Int) := by
            intro m; induction m with
            | zero =>
              intro R _ hR0
              have hRe := card_eq_zero_iff.mp hR0; subst hRe
              intro WR gR
              have hWR0 : WR = emptySet := by
                apply subset_ext; intro x; unfold WR emptySet
                have aux : ∀ l : List (Fin n), l.any (fun i => emptySet i && privBlock M B Q i x) = false := by
                  intro l; induction l with | nil => rfl | cons _ _ _ => simp [emptySet]
                exact aux (List.finRange n)
              have hsd0 : card (sdiff WR emptySet) = 0 := by rw [hWR0]; exact card_empty
              have hgR : ∀ s, gR s = if s = 0 then 1 else 0 := by
                intro s; unfold gR; rw [hWR0]
                have hcnt : (allSubsets n).countP (fun I => decide (sub I emptySet) && decide (card I = s) &&
                    (List.finRange n).all (fun i => !emptySet i || missW i I)) =
                    (allSubsets n).countP (fun I => decide (I = emptySet) && decide (card I = s)) := by
                  have aux : ∀ l : List (Subset n),
                      l.countP (fun I => decide (sub I emptySet) && decide (card I = s) &&
                        (List.finRange n).all (fun i => !emptySet i || missW i I)) =
                      l.countP (fun I => decide (I = emptySet) && decide (card I = s)) := by
                    intro l; induction l with
                    | nil => rfl
                    | cons I r ihr =>
                      rw [List.countP_cons, List.countP_cons, ihr]
                      have hall1 : (List.finRange n).all (fun i => !emptySet i || missW i I) = true := by
                        rw [List.all_eq_true]; intro i _; simp [emptySet]
                      have hs_iff : sub I emptySet ↔ I = emptySet := by
                        constructor
                        · intro h; apply subset_ext; intro z; unfold emptySet; cases hIz : I z; rfl; exact absurd (h z hIz) Bool.noConfusion
                        · rintro rfl; exact sub_empty _
                      rw [hall1, Bool.and_true]
                      by_cases hI0 : I = emptySet
                      · subst hI0; simp [sub_empty]
                      · simp [hI0, mt hs_iff.mp hI0]
                  exact aux (allSubsets n)
                rw [hcnt]
                have hsingle : ∀ l : List (Subset n), l.Nodup →
                    l.countP (fun I => decide (I = emptySet) && decide (card I = s)) =
                    if emptySet ∈ l ∧ s = 0 then 1 else 0 := by
                  intro l hnd; induction l with
                  | nil => simp
                  | cons I r ihr =>
                    have ⟨hnI, hndr⟩ := List.nodup_cons.mp hnd
                    rw [List.countP_cons, ihr hndr]
                    by_cases hI0 : I = emptySet
                    · subst hI0; simp only [decide_true, Bool.true_and, card_empty, List.mem_cons_self, true_and, hnI, false_and, ↓reduceIte, Nat.zero_add]
                      by_cases hs0 : s = 0
                      · subst hs0; rfl
                      · simp [hs0, Ne.symm hs0]
                    · simp only [hI0, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                      by_cases hm : emptySet ∈ r
                      · simp [hm]
                      · simp [hm, Ne.symm hI0]
                rw [hsingle (allSubsets n) (allSubsets_nodup n)]
                by_cases hs0 : s = 0
                · simp [hs0, mem_allSubsets]
                · simp [hs0]
              refine ⟨fun s hs => by rw [hgR s]; simp [show s ≠ 0 by omega], fun t => ?_⟩
              rw [hsd0, boxLayerCount_empty]
              rw [hTransform_congr 0 gR (fun s => if s = 0 then 1 else 0) hgR t, hTransform_delta_top 0 1 t]
            | succ m ihm =>
              intro R hRL hRm WR gR
              obtain ⟨a, haR, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := R) (by rw [card_empty]; omega)
              let R' := erase R a
              have hR'c : card R' = m := by have := card_erase_of_true haR; change card R' + 1 = card R at this; omega
              have hR'L : sub R' L := sub_trans (erase_sub R a) hRL
              have hReq : R = ins a R' := (ins_erase_eq haR).symm
              have hR'a : R' a = false := by unfold R' erase; simp
              have hQa : Q a = true := hL.1 a (hRL a haR)
              have hwa : w a = card (privBlock M B Q a) := by unfold w baseline; rw [hQa]; rfl
              have hwa_pos : 1 ≤ w a := baseline_pos M B Q hQa
              have ⟨ih_zero, ih_ht⟩ := ihm R' hR'L hR'c
              let WR' : Subset n := fun x => (List.finRange n).any (fun i => R' i && privBlock M B Q i x)
              let Wa := privBlock M B Q a
              have hWR_eq : WR = union Wa WR' := by
                apply subset_ext; intro x; unfold WR Wa WR' union
                cases h1 : (List.finRange n).any (fun i => R i && privBlock M B Q i x)
                · cases h2 : privBlock M B Q a x || (List.finRange n).any (fun i => R' i && privBlock M B Q i x)
                  · rfl
                  · exfalso
                    have ht : (List.finRange n).any (fun i => R i && privBlock M B Q i x) = true := by
                      rw [List.any_eq_true]
                      rcases (Bool.or_eq_true _ _).mp h2 with hWa | hWR'x
                      · exact ⟨a, List.mem_finRange a, by simp [haR, hWa]⟩
                      · rw [List.any_eq_true] at hWR'x; obtain ⟨i, _, hi⟩ := hWR'x
                        have ⟨hR'i, hWi⟩ := (Bool.and_eq_true _ _).mp hi
                        exact ⟨i, List.mem_finRange i, by simp [erase_sub R a i hR'i, hWi]⟩
                    rw [h1] at ht; exact Bool.noConfusion ht
                · rw [List.any_eq_true] at h1; obtain ⟨i, _, hi⟩ := h1
                  have ⟨hRi, hWi⟩ := (Bool.and_eq_true _ _).mp hi
                  dsimp only [Wa, WR']
                  by_cases hia : i = a
                  · subst hia; simp [hWi]
                  · symm; rw [Bool.or_eq_true]; right; rw [List.any_eq_true]
                    exact ⟨i, List.mem_finRange i, by unfold R' erase; simp [hRi, hia, hWi]⟩
              have hWR_disj : inter Wa WR' = emptySet := by
                apply subset_ext; intro x; unfold inter Wa WR' emptySet
                cases h1 : privBlock M B Q a x
                · rfl
                · cases h2 : (List.finRange n).any (fun i => R' i && privBlock M B Q i x)
                  · rfl
                  · exfalso; rw [List.any_eq_true] at h2; obtain ⟨i, _, hi⟩ := h2
                    have ⟨hR'i, hWi⟩ := (Bool.and_eq_true _ _).mp hi
                    have hai : a ≠ i := fun h => by subst h; rw [hR'a] at hR'i; exact Bool.noConfusion hR'i
                    have hd := congrFun (privBlock_disjoint M hQB hQa (hL.1 i (hR'L i hR'i)) hai) x
                    unfold inter emptySet at hd; rw [h1, hWi] at hd; exact Bool.noConfusion hd
              -- Rank additivity: card (sdiff WR R) = (w a - 1) + card (sdiff WR' R')!
              have hsd_add : card (sdiff WR R) = (w a - 1) + card (sdiff WR' R') := by
                have hWa_a : Wa a = true := by unfold Wa privBlock; simp
                have hsd_eq : sdiff WR R = union (erase Wa a) (sdiff WR' R') := by
                  apply subset_ext; intro x; rw [hWR_eq, hReq]; unfold sdiff union erase ins
                  have h1 : Wa x = true → WR' x = false := fun h => by
                    have := congrFun hWR_disj x; unfold inter emptySet at this; rw [h] at this; exact this
                  have h2 : R' x = true → WR' x = true := fun h => by
                    unfold WR'; rw [List.any_eq_true]; exact ⟨x, List.mem_finRange x, by unfold privBlock; simp [h]⟩
                  cases hWax : Wa x
                  · by_cases hxa : x = a
                    · exfalso; subst hxa; rw [hWa_a] at hWax; exact Bool.noConfusion hWax
                    · cases hWR'x : WR' x <;> cases hR'x : R' x <;> simp [hxa, hWR'x, hR'x]
                  · have hWR'x := h1 hWax
                    have hR'x : R' x = false := by cases h : R' x; rfl; exfalso; have := h2 h; rw [hWR'x] at this; exact Bool.noConfusion this
                    simp [hWR'x, hR'x]
                have hsd_disj : inter (erase Wa a) (sdiff WR' R') = emptySet := by
                  apply subset_ext; intro x; unfold inter erase sdiff emptySet
                  cases hWax : Wa x
                  · rfl
                  · have hWR'x : WR' x = false := by
                      have := congrFun hWR_disj x; unfold inter emptySet at this; rw [hWax] at this; exact this
                    simp [hWR'x]
                have hcu := card_union_add_card_inter (erase Wa a) (sdiff WR' R')
                rw [← hsd_eq, hsd_disj, card_empty] at hcu
                have hera := card_erase_of_true hWa_a
                have hwa_c : w a = card Wa := hwa
                omega
              -- Convolution identity: gR = convInt (fun k => if k < w a then binom (w a) k else 0) gR'!
              let ga : Nat → Int := fun k => if k < w a then (binom (w a) k : Int) else 0
              let gR' : Nat → Int := fun s =>
                ((allSubsets n).countP (fun I => decide (sub I WR') && decide (card I = s) &&
                  (List.finRange n).all (fun i => !R' i || missW i I)) : Int)
              have hgR_conv : ∀ s : Nat, gR s = convInt ga gR' s := by
                intro s
                -- Every subset I of WR = Wa ⊔ WR' splits uniquely as I1 ⊔ I2 (I1 ⊆ Wa, I2 ⊆ WR'),
                -- with missW a I ↔ card I1 < w a, and (∀ i ∈ R', missW i I) ↔ (∀ i ∈ R', missW i I2)!
                have hsplit_I : ∀ I : Subset n, sub I WR →
                    ((List.finRange n).all (fun i => !R i || missW i I) = true ↔
                      card (inter I Wa) < w a ∧ (List.finRange n).all (fun i => !R' i || missW i (inter I WR')) = true) := by
                  intro I _
                  rw [List.all_eq_true, List.all_eq_true]
                  have hmiss_a : missW a I = true ↔ card (inter I Wa) < w a := by
                    unfold missW
                    constructor
                    · intro hm
                      have hns : ¬ sub Wa I := of_decide_eq_false (eq_false_of_not_eq_true hm)
                      have hle := card_mono (inter_sub_right I Wa)
                      have hwa_c : w a = card Wa := hwa
                      exact Classical.byContradiction fun hge => hns (by
                        have heq := eq_of_sub_of_card_eq (inter_sub_right I Wa) (by omega)
                        intro z hz; rw [← heq] at hz; exact ((Bool.and_eq_true _ _).mp hz).1)
                    · intro hlt
                      have hwa_c : w a = card Wa := hwa
                      have hns : ¬ sub (privBlock M B Q a) I := fun hs => by
                        have heq : inter I Wa = Wa := by
                          apply subset_ext; intro z; unfold inter
                          cases h : Wa z
                          · simp
                          · simp [hs z h]
                        rw [heq] at hlt; omega
                      rw [decide_eq_false hns]; rfl
                  have hmiss_R' : ∀ i : Fin n, R' i = true → (missW i I = missW i (inter I WR')) := by
                    intro i hR'i; unfold missW; congr 1
                    have hWi_sub : sub (privBlock M B Q i) WR' := fun z hz => by
                      unfold WR'; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp [hR'i, hz]⟩
                    by_cases h1 : sub (privBlock M B Q i) I
                    · have h2 : sub (privBlock M B Q i) (inter I WR') := fun z hz => by unfold inter; simp [h1 z hz, hWi_sub z hz]
                      simp [h1, h2]
                    · have h2 : ¬ sub (privBlock M B Q i) (inter I WR') := fun hs => h1 (sub_trans hs (inter_sub_left I WR'))
                      simp [h1, h2]
                  constructor
                  · intro hall
                    refine ⟨hmiss_a.mp (by have := hall a (List.mem_finRange a); rw [haR, Bool.not_true, Bool.false_or] at this; exact this),
                      fun i _ => ?_⟩
                    cases hR'i : R' i
                    · simp
                    · have h1 := hall i (List.mem_finRange i)
                      rw [erase_sub R a i hR'i, Bool.not_true, Bool.false_or] at h1
                      rw [← hmiss_R' i hR'i]; simp [h1]
                  · rintro ⟨hlt, hall'⟩ i _
                    cases hRi : R i
                    · simp
                    · by_cases hia : i = a
                      · subst hia; simp [hmiss_a.mpr hlt]
                      · have hR'i : R' i = true := by unfold R' erase; simp [hRi, hia]
                        have h1 := hall' i (List.mem_finRange i); rw [hR'i, Bool.not_true, Bool.false_or] at h1
                        rw [hmiss_R' i hR'i]; simp [h1]
                -- Express countP over allSubsets n as sum over k = 0..s of (subsets of Wa of size k) × (valid subsets of WR' of size s - k)!
                let L1 := fun k => (allSubsets n).filter (fun I1 => decide (sub I1 Wa) && decide (card I1 = k) && decide (k < w a))
                let L2 := fun k => (allSubsets n).filter (fun I2 => decide (sub I2 WR') && decide (card I2 = s - k) &&
                  (List.finRange n).all (fun i => !R' i || missW i I2))
                let pairs := (List.range (s + 1)).flatMap (fun k => (L1 k).flatMap (fun I1 => (L2 k).map (fun I2 => (I1, I2))))
                have hpairs_nd : pairs.Nodup := by
                  unfold pairs
                  have aux_r : ∀ ks : List Nat, ks.Nodup →
                      (ks.flatMap (fun k => (L1 k).flatMap (fun I1 => (L2 k).map (fun I2 => (I1, I2))))).Nodup := by
                    intro ks hks; induction ks with
                    | nil => exact List.nodup_nil
                    | cons k rest ihk =>
                      have ⟨hnk, hnd_rest⟩ := List.nodup_cons.mp hks
                      rw [List.flatMap_cons, List.nodup_append]
                      refine ⟨?_, ihk hnd_rest, ?_⟩
                      · have aux_u : ∀ us : List (Subset n), us.Nodup →
                            (us.flatMap (fun I1 => (L2 k).map (fun I2 => (I1, I2)))).Nodup := by
                          intro us hus; induction us with
                          | nil => exact List.nodup_nil
                          | cons u r ihu =>
                            have ⟨hnu, hndr⟩ := List.nodup_cons.mp hus
                            rw [List.flatMap_cons, List.nodup_append]
                            refine ⟨nodup_map_of_inj_on (nodup_filter (allSubsets_nodup n) _) (fun _ _ _ _ h => (Prod.mk.inj h).2), ihu hndr, ?_⟩
                            intro xy1 hm1 xy2 hm2 heq; subst heq
                            rw [List.mem_map] at hm1; obtain ⟨_, _, h1⟩ := hm1
                            rw [List.mem_flatMap] at hm2; obtain ⟨u', hu', hm2'⟩ := hm2
                            rw [List.mem_map] at hm2'; obtain ⟨_, _, h2⟩ := hm2'
                            have hx : u = u' := by rw [← h1] at h2; exact (Prod.mk.inj h2).1.symm
                            exact hnu (by rw [hx]; exact hu')
                        exact aux_u _ (nodup_filter (allSubsets_nodup n) _)
                      · intro xy1 hm1 xy2 hm2 heq; subst heq
                        rw [List.mem_flatMap] at hm1; obtain ⟨I1, hI1, hm1'⟩ := hm1
                        rw [List.mem_map] at hm1'; obtain ⟨_, _, h1⟩ := hm1'
                        rw [List.mem_flatMap] at hm2; obtain ⟨k', hk', hm2'⟩ := hm2
                        rw [List.mem_flatMap] at hm2'; obtain ⟨I1', hI1', hm2''⟩ := hm2'
                        rw [List.mem_map] at hm2''; obtain ⟨_, _, h2⟩ := hm2''
                        have hx : I1 = I1' := by rw [← h1] at h2; exact (Prod.mk.inj h2).1.symm
                        have hc1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hI1).2).1).2
                        have hc2 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hI1').2).1).2
                        have hkk : k = k' := by rw [← hc1, ← hc2, hx]
                        exact hnk (by rw [hkk]; exact hk')
                  exact aux_r (List.range (s + 1)) List.nodup_range
                have hbij : ((allSubsets n).filter (fun I => decide (sub I WR) && decide (card I = s) &&
                    (List.finRange n).all (fun i => !R i || missW i I))).length = pairs.length := by
                  apply length_eq_of_nodup_bij (nodup_filter (allSubsets_nodup n) _) hpairs_nd
                    (fun I => (inter I Wa, inter I WR')) (fun p => union p.1 p.2)
                  · intro I hI
                    have ⟨h12, hall⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hI).2
                    have ⟨hIWR_b, hIc_b⟩ := (Bool.and_eq_true _ _).mp h12
                    have hIWR := of_decide_eq_true hIWR_b
                    have hIc := of_decide_eq_true hIc_b
                    have ⟨hlt, hall'⟩ := (hsplit_I I hIWR).mp hall
                    have hu : union (inter I Wa) (inter I WR') = I := by
                      apply subset_ext; intro z; unfold union inter
                      cases hIz : I z
                      · rfl
                      · have := hIWR z hIz; rw [hWR_eq] at this; unfold union at this; simp [this]
                    have hi : inter (inter I Wa) (inter I WR') = emptySet := by
                      apply subset_ext; intro z; unfold inter emptySet
                      cases hIz : I z; rfl
                      have := congrFun hWR_disj z; unfold inter emptySet at this; cases hWax : Wa z; rfl; simp [hWax] at this; simp [this]
                    have hcu := card_union_add_card_inter (inter I Wa) (inter I WR')
                    rw [hu, hi, card_empty] at hcu
                    unfold pairs; rw [List.mem_flatMap]
                    refine ⟨card (inter I Wa), List.mem_range.mpr (by omega), ?_⟩
                    rw [List.mem_flatMap]
                    refine ⟨inter I Wa, List.mem_filter.mpr ⟨mem_allSubsets _, by simp [inter_sub_right I Wa, hlt]⟩, ?_⟩
                    rw [List.mem_map]
                    exact ⟨inter I WR', List.mem_filter.mpr ⟨mem_allSubsets _, by
                      simp [inter_sub_right I WR', show card (inter I WR') = s - card (inter I Wa) by omega, hall']⟩, rfl⟩
                  · intro ⟨I1, I2⟩ hp
                    unfold pairs at hp
                    rw [List.mem_flatMap] at hp; obtain ⟨k, hk, hp⟩ := hp
                    rw [List.mem_flatMap] at hp; obtain ⟨I1', hI1', hp⟩ := hp
                    rw [List.mem_map] at hp; obtain ⟨I2', hI2', heq⟩ := hp
                    injection heq with h1 h2; subst h1 h2
                    have ⟨h1a, hlt_b⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hI1').2
                    have ⟨hsub1_b, hc1_b⟩ := (Bool.and_eq_true _ _).mp h1a
                    have ⟨h2a, hall2⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hI2').2
                    have ⟨hsub2_b, hc2_b⟩ := (Bool.and_eq_true _ _).mp h2a
                    have hsub1 := of_decide_eq_true hsub1_b
                    have hsub2 := of_decide_eq_true hsub2_b
                    have hk_le : k ≤ s := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
                    have hdisj12 : inter I1' I2' = emptySet := by
                      apply subset_ext; intro z; unfold inter emptySet
                      cases h1z : I1' z; rfl; cases h2z : I2' z; rfl
                      exfalso; have := congrFun hWR_disj z; unfold inter emptySet at this
                      rw [hsub1 z h1z, hsub2 z h2z] at this; exact Bool.noConfusion this
                    have hcu := card_union_add_card_inter I1' I2'
                    rw [hdisj12, card_empty, of_decide_eq_true hc1_b, of_decide_eq_true hc2_b] at hcu
                    have hUsub : sub (union I1' I2') WR := fun z hz => by
                      rw [hWR_eq]; unfold union at hz ⊢
                      exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by simp [hsub1 z h]) (fun h => by simp [hsub2 z h])
                    have hi1 : inter (union I1' I2') Wa = I1' := by
                      apply subset_ext; intro z; unfold inter union
                      cases h1z : I1' z
                      · cases h2z : I2' z; rfl
                        have := congrFun hWR_disj z; unfold inter emptySet at this; rw [hsub2 z h2z] at this; simp at this; simp [this]
                      · simp [hsub1 z h1z]
                    have hi2 : inter (union I1' I2') WR' = I2' := by
                      apply subset_ext; intro z; unfold inter union
                      cases h2z : I2' z
                      · cases h1z : I1' z; rfl
                        have := congrFun hWR_disj z; unfold inter emptySet at this; rw [hsub1 z h1z] at this; simp at this; simp [this]
                      · simp [hsub2 z h2z]
                    have hallU := (hsplit_I (union I1' I2') hUsub).mpr ⟨by rw [hi1, of_decide_eq_true hc1_b]; exact of_decide_eq_true hlt_b, by rw [hi2]; exact hall2⟩
                    exact List.mem_filter.mpr ⟨mem_allSubsets _, by simp [hUsub, show card (union I1' I2') = s by omega, hallU]⟩
                  · intro I hI
                    have hIWR := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hI).2).1).1
                    apply subset_ext; intro z; unfold union inter
                    cases hIz : I z
                    · simp [hIz]
                    · have := hIWR z hIz; rw [hWR_eq] at this; unfold union at this; simp [hIz, this]
                  · intro ⟨I1, I2⟩ hp
                    unfold pairs at hp
                    rw [List.mem_flatMap] at hp; obtain ⟨_, _, hp⟩ := hp
                    rw [List.mem_flatMap] at hp; obtain ⟨I1', hI1', hp⟩ := hp
                    rw [List.mem_map] at hp; obtain ⟨I2', hI2', heq⟩ := hp
                    injection heq with h1 h2; subst h1 h2
                    have hsub1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hI1').2).1).1
                    have hsub2 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hI2').2).1).1
                    apply Prod.ext
                    · apply subset_ext; intro z; unfold inter union
                      cases h1z : I1' z
                      · cases h2z : I2' z
                        · simp [h1z, h2z]
                        · have := congrFun hWR_disj z; unfold inter emptySet at this; rw [hsub2 z h2z] at this; simp at this; simp [h1z, h2z, this]
                      · simp [h1z, hsub1 z h1z]
                    · apply subset_ext; intro z; unfold inter union
                      cases h2z : I2' z
                      · cases h1z : I1' z
                        · simp [h1z, h2z]
                        · have := congrFun hWR_disj z; unfold inter emptySet at this; rw [hsub1 z h1z] at this; simp at this; simp [h1z, h2z, this]
                      · simp [h2z, hsub2 z h2z]
                -- Count subsets of Wa of size k is binom (w a) k!
                have hL1_len : ∀ k : Nat, ((L1 k).length : Int) = ga k := by
                  intro k; unfold L1 ga
                  by_cases hk : k < w a
                  · simp only [hk, decide_true, Bool.and_true, ↓reduceIte]
                    rw [← countP_eq_length_filter]
                    -- Reuse subset count = binom (card Wa) k
                    have hcnt : ∀ (m0 : Nat) (S : Subset m0) (t : Nat),
                        (allSubsets m0).countP (fun A => decide (sub A S) && decide (card A = t)) = binom (card S) t := by
                      intro m0; induction m0 with
                      | zero =>
                        intro S t; have hS0 : card S = 0 := rfl; rw [hS0]
                        cases t with
                        | zero =>
                          change (if decide (sub (fun i => i.elim0) S) && decide (card (fun i => i.elim0) = 0) then 1 else 0) = 1
                          have h1 : sub (fun i : Fin 0 => i.elim0) S := fun i => i.elim0
                          have h2 : card (fun i : Fin 0 => i.elim0) = 0 := rfl
                          simp [h1, h2]
                        | succ t' =>
                          change (if decide (sub (fun i => i.elim0) S) && decide (card (fun i => i.elim0) = t' + 1) then 1 else 0) = 0
                          have h2 : card (fun i : Fin 0 => i.elim0) = 0 := rfl
                          simp [h2]
                      | succ m0 ihm0 =>
                        intro S t
                        let S' : Subset m0 := fun i => S i.succ
                        have hall : allSubsets (m0 + 1) = (allSubsets m0).map (consSubset false) ++ (allSubsets m0).map (consSubset true) := rfl
                        rw [hall, List.countP_append, List.countP_map, List.countP_map]
                        have hcardS : card S = (if S 0 then 1 else 0) + card S' := by
                          have hSeq : card S = card (consSubset (S 0) S') := congrArg card (by
                            apply subset_ext; intro i; cases i using Fin.cases with | zero => rfl | succ j => rfl)
                          rw [hSeq, card_consSubset]
                        have hsub_f : ∀ A : Subset m0, sub (consSubset false A) S ↔ sub A S' := by
                          intro A; constructor
                          · intro h i hi; exact h i.succ hi
                          · intro h i hi; cases i using Fin.cases with | zero => exact Bool.noConfusion hi | succ j => exact h j hi
                        have hsub_t : ∀ A : Subset m0, sub (consSubset true A) S ↔ (S 0 = true ∧ sub A S') := by
                          intro A; constructor
                          · intro h; exact ⟨h 0 rfl, fun i hi => h i.succ hi⟩
                          · rintro ⟨h0, h⟩ i hi; cases i using Fin.cases with | zero => exact h0 | succ j => exact h j hi
                        have hf_eq : (allSubsets m0).countP ((fun A => decide (sub A S) && decide (card A = t)) ∘ consSubset false) =
                            binom (card S') t := by
                          rw [← ihm0 S' t]
                          have aux1 : ∀ l : List (Subset m0),
                              l.countP ((fun A => decide (sub A S) && decide (card A = t)) ∘ consSubset false) =
                              l.countP (fun A => decide (sub A S') && decide (card A = t)) := by
                            intro l; induction l with
                            | nil => rfl
                            | cons A r ihr =>
                              rw [List.countP_cons, List.countP_cons, ihr]; dsimp only [Function.comp]
                              simp only [card_consSubset, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                              by_cases h : sub A S'; simp [h, (hsub_f A).mpr h]; simp [h, mt (hsub_f A).mp h]
                          exact aux1 (allSubsets m0)
                        rw [hf_eq]
                        cases hS0 : S 0
                        · have h0 : (allSubsets m0).countP ((fun A => decide (sub A S) && decide (card A = t)) ∘ consSubset true) = 0 := by
                            have aux1 : ∀ l : List (Subset m0),
                                l.countP ((fun A => decide (sub A S) && decide (card A = t)) ∘ consSubset true) = 0 := by
                              intro l; induction l with
                              | nil => rfl
                              | cons A r ihr =>
                                rw [List.countP_cons, ihr]; dsimp only [Function.comp]
                                have hns : ¬ sub (consSubset true A) S := fun h => by
                                  have := (hsub_t A).mp h |>.1; rw [hS0] at this; exact Bool.noConfusion this
                                simp [hns]
                            exact aux1 (allSubsets m0)
                          rw [h0, hcardS, hS0]; simp
                        · cases t with
                          | zero =>
                            have h0 : (allSubsets m0).countP ((fun A => decide (sub A S) && decide (card A = 0)) ∘ consSubset true) = 0 := by
                              have aux1 : ∀ l : List (Subset m0),
                                  l.countP ((fun A => decide (sub A S) && decide (card A = 0)) ∘ consSubset true) = 0 := by
                                intro l; induction l with
                                | nil => rfl
                                | cons A r ihr =>
                                  rw [List.countP_cons, ihr]; dsimp only [Function.comp]; simp only [card_consSubset, ↓reduceIte]; simp
                              exact aux1 (allSubsets m0)
                            rw [h0, hcardS, hS0]; simp [binom]
                          | succ t' =>
                            have ht_eq : (allSubsets m0).countP ((fun A => decide (sub A S) && decide (card A = t' + 1)) ∘ consSubset true) =
                                binom (card S') t' := by
                              rw [← ihm0 S' t']
                              have aux1 : ∀ l : List (Subset m0),
                                  l.countP ((fun A => decide (sub A S) && decide (card A = t' + 1)) ∘ consSubset true) =
                                  l.countP (fun A => decide (sub A S') && decide (card A = t')) := by
                                intro l; induction l with
                                | nil => rfl
                                | cons A r ihr =>
                                  rw [List.countP_cons, List.countP_cons, ihr]; dsimp only [Function.comp]
                                  simp only [card_consSubset, ↓reduceIte, Nat.add_comm 1 (card A), Nat.add_right_cancel_iff]
                                  by_cases h : sub A S'
                                  · simp [h, (hsub_t A).mpr ⟨hS0, h⟩]
                                  · have hnt : ¬ sub (consSubset true A) S := fun h' => h ((hsub_t A).mp h').2; simp [h, hnt]
                              exact aux1 (allSubsets m0)
                            rw [ht_eq, hcardS, hS0]; simp only [↓reduceIte, Nat.add_comm 1 (card S')]; change binom (card S') (t' + 1) + binom (card S') t' = binom (card S' + 1) (t' + 1); simp [binom]; omega
                    rw [hcnt n Wa k, hwa]
                  · simp only [hk, decide_false, Bool.and_false, ↓reduceIte]
                    have hf0 : ∀ l : List (Subset n), l.filter (fun _ => false) = [] := by
                      intro l; induction l with | nil => rfl | cons _ _ ihr => exact ihr
                    rw [hf0]; rfl
                have hpairs_len : (pairs.length : Int) = convInt ga gR' s := by
                  unfold pairs convInt
                  have aux_len : ∀ ks : List Nat,
                      ((ks.flatMap (fun k => (L1 k).flatMap (fun I1 => (L2 k).map (fun I2 => (I1, I2))))).length : Int) =
                      sumInt (ks.map (fun k => ga k * gR' (s - k))) := by
                    intro ks; induction ks with
                    | nil => rfl
                    | cons k rest ihk =>
                      rw [List.flatMap_cons, List.length_append, ofNat_add, ihk, List.map_cons, sumInt_cons]
                      congr 1
                      have hflat : ∀ (us vs : List (Subset n)),
                          (us.flatMap (fun u => vs.map (fun v => (u, v)))).length = us.length * vs.length := by
                        intro us vs; induction us with
                        | nil => simp
                        | cons u r ihu => rw [List.flatMap_cons, List.length_append, List.length_map, ihu, List.length_cons, Nat.succ_mul, Nat.add_comm]
                      rw [hflat, ofNat_mul, hL1_len k]; unfold L2 gR'; rw [← countP_eq_length_filter]
                  exact aux_len (List.range (s + 1))
                unfold gR; rw [countP_eq_length_filter, hbij, hpairs_len]
              have hga_zero : ∀ k, w a - 1 < k → ga k = 0 := fun k hk => by unfold ga; simp [show ¬ (k < w a) by omega]
              refine ⟨fun s hs => ?_, fun t => ?_⟩
              · rw [hgR_conv s]; unfold convInt
                have aux0 : ∀ l : List Nat, (∀ k ∈ l, k ≤ s) → sumInt (l.map (fun k => ga k * gR' (s - k))) = 0 := by
                  intro l hl; induction l with
                  | nil => rfl
                  | cons k r ihr =>
                    rw [List.map_cons, sumInt_cons, ihr (fun x hx => hl x (List.mem_cons_of_mem k hx))]
                    by_cases hka : w a - 1 < k
                    · rw [hga_zero k hka]; simp
                    · have hgt : card (sdiff WR' R') < s - k := by omega
                      have h0 : gR' (s - k) = 0 := ih_zero (s - k) hgt
                      rw [h0]; simp
                exact aux0 (List.range (s + 1)) (fun k hk => Nat.lt_succ_iff.mp (List.mem_range.mp hk))
              · have htr_eq1 : hTransform (card (sdiff WR R)) gR t =
                    hTransform ((w a - 1) + card (sdiff WR' R')) (convInt ga gR') t := by
                  rw [hsd_add]; exact hTransform_congr (w a - 1 + card (sdiff WR' R')) _ _ hgR_conv t
                rw [htr_eq1, hTransform_conv (w a - 1) (card (sdiff WR' R')) ga gR' hga_zero ih_zero t]
                have hconv_eq : convInt (hTransform (w a - 1) ga) (hTransform (card (sdiff WR' R')) gR') t =
                    convInt (fun k => (boxLayerCount (sing a) w k : Int)) (fun k => (boxLayerCount R' w k : Int)) t := by
                  unfold convInt; apply sumInt_map_congr; intro k _
                  rw [hTransform_incomplete_block (w a) hwa_pos k, ← boxLayerCount_sing a w k, ih_ht (t - k)]
                rw [hconv_eq, ← boxLayerCount_ins hR'a w t, ← hReq]
          -- Finally, apply hTransform_conv to fMissL L = convInt gL (fun s => (N'.fCoeff s : Int))!
          have ⟨hgL_zero, hgL_ht⟩ := hblock_ind (card L) L (sub_refl L) rfl
          let gL : Nat → Int := fun s =>
            ((allSubsets n).countP (fun I => decide (sub I WL) && decide (card I = s) &&
              (List.finRange n).all (fun i => !L i || missW i I)) : Int)
          -- Core independence equivalence from series_class_property:
          -- For I1 ⊆ WL (missing ≥1 elem of each W_i, i ∈ L) and I2 ⊆ compl WL:
          -- N.isIndep (union I1 I2) = true ↔ N'.isIndep I2 = true!
          have hind_split : ∀ I1 I2 : Subset n, sub I1 WL → sub I2 (compl WL) →
              (List.finRange n).all (fun i => !L i || missW i I1) = true →
              (N.isIndep (union I1 I2) = true ↔ N'.isIndep I2 = true) := by
            intro I1 I2 hI1W hI2C hmiss1
            rw [List.all_eq_true] at hmiss1
            have hN'_eq_I2 : N'.isIndep I2 = N.isIndep I2 := by
              unfold FinMatroid.isIndep N' deleteSub; rw [restrictSub_rk]
              have hi0 : inter I2 (compl WL) = I2 := by apply subset_ext; intro z; unfold inter; cases h : I2 z; rfl; simp [hI2C z h]
              rw [hi0]
            rw [hN'_eq_I2]
            constructor
            · intro h; exact indep_subset N h (sub_union_right I1 I2)
            · intro hI2
              cases hU : N.isIndep (union I1 I2)
              · exfalso
                obtain ⟨C, hCsub, hCcirc⟩ := exists_circuit_sub N hU
                -- Every element of C lies in I2 (if C met WL at x ∈ W_i(Q) for i ∈ L, series_class_property forces W_i ⊆ C ⊆ union I1 I2, hence W_i ⊆ I1, contradicting missW i I1)!
                have hCI2 : sub C I2 := fun x hxC => by
                  have hxU := hCsub x hxC; unfold union at hxU
                  rcases (Bool.or_eq_true _ _).mp hxU with hx1 | hx2
                  · exfalso
                    have hxWL := hI1W x hx1; unfold WL at hxWL; rw [List.any_eq_true] at hxWL
                    obtain ⟨i, _, hi⟩ := hxWL; have ⟨hLi, hWix⟩ := (Bool.and_eq_true _ _).mp hi
                    have hQi := hL.1 i hLi
                    have hCi : C i = true := (series_class_property M hB hQB hQi hCcirc x hWix).mp hxC
                    have hWi_sub_I1 : sub (privBlock M B Q i) I1 := fun y hy => by
                      have hCy : C y = true := (series_class_property M hB hQB hQi hCcirc y hy).mpr hCi
                      have hyU := hCsub y hCy; unfold union at hyU
                      rcases (Bool.or_eq_true _ _).mp hyU with hy1 | hy2
                      · exact hy1
                      · exfalso
                        have hyWL : WL y = true := by unfold WL; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp [hLi, hy]⟩
                        have hyC := hI2C y hy2; unfold compl at hyC; rw [hyWL] at hyC; exact Bool.noConfusion hyC
                    have hm := hmiss1 i (List.mem_finRange i); rw [hLi, Bool.not_true, Bool.false_or] at hm
                    unfold missW at hm; simp [hWi_sub_I1] at hm
                  · exact hx2
                have := indep_subset N hI2 hCI2; rw [hCcirc.1] at this; exact Bool.noConfusion this
              · rfl
          have hfMissL_conv : ∀ s : Nat, fMissL L s = convInt gL (fun t => (N'.fCoeff t : Int)) s := by
            intro s
            let L1 := fun k => (allSubsets n).filter (fun I1 => decide (sub I1 WL) && decide (card I1 = k) &&
              (List.finRange n).all (fun i => !L i || missW i I1))
            let L2 := fun k => (allSubsets n).filter (fun I2 => N'.isIndep I2 && decide (card I2 = s - k))
            let pairs := (List.range (s + 1)).flatMap (fun k => (L1 k).flatMap (fun I1 => (L2 k).map (fun I2 => (I1, I2))))
            have hI2_subC : ∀ k I2, I2 ∈ L2 k → sub I2 (compl WL) := by
              intro k I2 hI2; have hI2ind := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hI2).2).1
              intro z hz; unfold compl; cases hWLz : WL z; rfl; exfalso
              have hloop : N'.rk (sing z) = 0 := by
                unfold N' deleteSub; rw [restrictSub_rk]
                have hi0 : inter (sing z) (compl WL) = emptySet := by
                  apply subset_ext; intro w; unfold inter sing compl emptySet; by_cases hw : w = z; subst hw; simp [hWLz]; simp [hw]
                rw [hi0, rk_empty]
              have hsubz : sub (sing z) I2 := fun w hw => by unfold sing at hw; rw [of_decide_eq_true hw]; exact hz
              have h1 := (isIndep_iff N' _).mp (indep_subset N' hI2ind hsubz)
              rw [card_sing] at h1; omega
            have hpairs_nd : pairs.Nodup := by
              unfold pairs
              have aux_r : ∀ ks : List Nat, ks.Nodup →
                  (ks.flatMap (fun k => (L1 k).flatMap (fun I1 => (L2 k).map (fun I2 => (I1, I2))))).Nodup := by
                intro ks hks; induction ks with
                | nil => exact List.nodup_nil
                | cons k rest ihk =>
                  have ⟨hnk, hnd_rest⟩ := List.nodup_cons.mp hks
                  rw [List.flatMap_cons, List.nodup_append]
                  refine ⟨?_, ihk hnd_rest, ?_⟩
                  · have aux_u : ∀ us : List (Subset n), us.Nodup →
                        (us.flatMap (fun I1 => (L2 k).map (fun I2 => (I1, I2)))).Nodup := by
                      intro us hus; induction us with
                      | nil => exact List.nodup_nil
                      | cons u r ihu =>
                        have ⟨hnu, hndr⟩ := List.nodup_cons.mp hus
                        rw [List.flatMap_cons, List.nodup_append]
                        refine ⟨nodup_map_of_inj_on (nodup_filter (allSubsets_nodup n) _) (fun _ _ _ _ h => (Prod.mk.inj h).2), ihu hndr, ?_⟩
                        intro xy1 hm1 xy2 hm2 heq; subst heq
                        rw [List.mem_map] at hm1; obtain ⟨_, _, h1⟩ := hm1
                        rw [List.mem_flatMap] at hm2; obtain ⟨u', hu', hm2'⟩ := hm2
                        rw [List.mem_map] at hm2'; obtain ⟨_, _, h2⟩ := hm2'
                        have hx : u = u' := by rw [← h1] at h2; exact (Prod.mk.inj h2).1.symm
                        exact hnu (hx ▸ hu')
                    exact aux_u _ (nodup_filter (allSubsets_nodup n) _)
                  · intro xy1 hm1 xy2 hm2 heq; subst heq
                    rw [List.mem_flatMap] at hm1; obtain ⟨I1, hI1, hm1'⟩ := hm1
                    rw [List.mem_map] at hm1'; obtain ⟨_, _, h1⟩ := hm1'
                    rw [List.mem_flatMap] at hm2; obtain ⟨k', hk', hm2'⟩ := hm2
                    rw [List.mem_flatMap] at hm2'; obtain ⟨I1', hI1', hm2''⟩ := hm2'
                    rw [List.mem_map] at hm2''; obtain ⟨_, _, h2⟩ := hm2''
                    have hx : I1 = I1' := by rw [← h1] at h2; exact (Prod.mk.inj h2).1.symm
                    have hc1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hI1).2).1).2
                    have hc2 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hI1').2).1).2
                    have hkk : k = k' := by rw [← hc1, ← hc2, hx]
                    exact hnk (hkk ▸ hk')
              exact aux_r (List.range (s + 1)) List.nodup_range
            have hmiss_inter : ∀ I : Subset n, ∀ i : Fin n, L i = true → missW i I = missW i (inter I WL) := by
              intro I i hLi; unfold missW; congr 1
              have hWi_sub : sub (privBlock M B Q i) WL := fun z hz => by
                unfold WL; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp [hLi, hz]⟩
              by_cases h1 : sub (privBlock M B Q i) I
              · have h2 : sub (privBlock M B Q i) (inter I WL) := fun z hz => by unfold inter; simp [h1 z hz, hWi_sub z hz]
                simp [h1, h2]
              · have h2 : ¬ sub (privBlock M B Q i) (inter I WL) := fun hs => h1 (sub_trans hs (inter_sub_left I WL))
                simp [h1, h2]
            have hbij : ((allSubsets n).filter (fun I => N.isIndep I && decide (card I = s) &&
                (List.finRange n).all (fun i => !L i || missW i I))).length = pairs.length := by
              apply length_eq_of_nodup_bij (nodup_filter (allSubsets_nodup n) _) hpairs_nd
                (fun I => (inter I WL, inter I (compl WL))) (fun p => union p.1 p.2)
              · intro I hI
                have ⟨h12, hall⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hI).2
                have ⟨hIind, hIc_b⟩ := (Bool.and_eq_true _ _).mp h12
                have hIc := of_decide_eq_true hIc_b
                have hu : union (inter I WL) (inter I (compl WL)) = I := by
                  apply subset_ext; intro z; unfold union inter compl; cases I z <;> cases WL z <;> rfl
                have hi : inter (inter I WL) (inter I (compl WL)) = emptySet := by
                  apply subset_ext; intro z; unfold inter compl emptySet; cases I z <;> cases WL z <;> rfl
                have hcu := card_union_add_card_inter (inter I WL) (inter I (compl WL))
                rw [hu, hi, card_empty] at hcu
                have hall1 : (List.finRange n).all (fun i => !L i || missW i (inter I WL)) = true := by
                  rw [List.all_eq_true] at hall ⊢; intro i hi'
                  cases hLi : L i; simp
                  have h1 := hall i hi'; rw [hLi, Bool.not_true, Bool.false_or] at h1
                  rw [← hmiss_inter I i hLi]; simp [h1]
                have hI2ind : N'.isIndep (inter I (compl WL)) = true :=
                  (hind_split (inter I WL) (inter I (compl WL)) (inter_sub_right I WL) (inter_sub_right I (compl WL)) hall1).mp (by rw [hu]; exact hIind)
                unfold pairs; rw [List.mem_flatMap]
                refine ⟨card (inter I WL), List.mem_range.mpr (by omega), ?_⟩
                rw [List.mem_flatMap]
                refine ⟨inter I WL, List.mem_filter.mpr ⟨mem_allSubsets _, by simp [inter_sub_right I WL, hall1]⟩, ?_⟩
                rw [List.mem_map]
                exact ⟨inter I (compl WL), List.mem_filter.mpr ⟨mem_allSubsets _, by
                  simp [hI2ind, show card (inter I (compl WL)) = s - card (inter I WL) by omega]⟩, rfl⟩
              · intro ⟨I1, I2⟩ hp
                unfold pairs at hp
                rw [List.mem_flatMap] at hp; obtain ⟨k, hk, hp⟩ := hp
                rw [List.mem_flatMap] at hp; obtain ⟨I1', hI1', hp⟩ := hp
                rw [List.mem_map] at hp; obtain ⟨I2', hI2', heq⟩ := hp
                injection heq with h1 h2; subst h1 h2
                have ⟨h1a, hall1⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hI1').2
                have ⟨hsub1_b, hc1_b⟩ := (Bool.and_eq_true _ _).mp h1a
                have ⟨hI2ind, hc2_b⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hI2').2
                have hsub1 := of_decide_eq_true hsub1_b
                have hsub2 := hI2_subC k I2' hI2'
                have hk_le : k ≤ s := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
                have hdisj12 : inter I1' I2' = emptySet := by
                  apply subset_ext; intro z; unfold inter emptySet
                  cases h1z : I1' z; rfl; cases h2z : I2' z; rfl
                  exfalso; have hC := hsub2 z h2z; unfold compl at hC; rw [hsub1 z h1z] at hC; exact Bool.noConfusion hC
                have hcu := card_union_add_card_inter I1' I2'
                rw [hdisj12, card_empty, of_decide_eq_true hc1_b, of_decide_eq_true hc2_b] at hcu
                have hUind := (hind_split I1' I2' hsub1 hsub2 hall1).mpr hI2ind
                have hi1 : inter (union I1' I2') WL = I1' := by
                  apply subset_ext; intro z; unfold inter union
                  cases h1z : I1' z
                  · cases h2z : I2' z; rfl
                    have hC := hsub2 z h2z; unfold compl at hC; simp [eq_false_of_not_eq_true hC]
                  · simp [hsub1 z h1z]
                have hallU : (List.finRange n).all (fun i => !L i || missW i (union I1' I2')) = true := by
                  rw [List.all_eq_true] at hall1 ⊢; intro i hi'
                  cases hLi : L i; simp
                  have h1 := hall1 i hi'; rw [hLi, Bool.not_true, Bool.false_or] at h1
                  rw [hmiss_inter (union I1' I2') i hLi, hi1]; simp [h1]
                exact List.mem_filter.mpr ⟨mem_allSubsets _, by simp [hUind, show card (union I1' I2') = s by omega, hallU]⟩
              · intro I _; apply subset_ext; intro z; unfold union inter compl; cases hIz : I z <;> cases hWLz : WL z <;> simp [hIz, hWLz]
              · intro ⟨I1, I2⟩ hp
                unfold pairs at hp
                rw [List.mem_flatMap] at hp; obtain ⟨k, _, hp⟩ := hp
                rw [List.mem_flatMap] at hp; obtain ⟨I1', hI1', hp⟩ := hp
                rw [List.mem_map] at hp; obtain ⟨I2', hI2', heq⟩ := hp
                injection heq with h1 h2; subst h1 h2
                have hsub1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hI1').2).1).1
                have hsub2 := hI2_subC k I2' hI2'
                apply Prod.ext
                · apply subset_ext; intro z; unfold inter union
                  cases h1z : I1' z
                  · cases h2z : I2' z
                    · simp [h1z, h2z]
                    · have hC := hsub2 z h2z; unfold compl at hC; simp [h1z, h2z, eq_false_of_not_eq_true hC]
                  · simp [h1z, hsub1 z h1z]
                · apply subset_ext; intro z; unfold inter union compl
                  cases h2z : I2' z
                  · cases h1z : I1' z
                    · simp [h1z, h2z]
                    · simp [h1z, h2z, hsub1 z h1z]
                  · have hC := hsub2 z h2z; unfold compl at hC; simp [h2z, eq_false_of_not_eq_true hC]
            have hpairs_len : (pairs.length : Int) = convInt gL (fun t => (N'.fCoeff t : Int)) s := by
              unfold pairs convInt
              have aux_len : ∀ ks : List Nat,
                  ((ks.flatMap (fun k => (L1 k).flatMap (fun I1 => (L2 k).map (fun I2 => (I1, I2))))).length : Int) =
                  sumInt (ks.map (fun k => gL k * (N'.fCoeff (s - k) : Int))) := by
                intro ks; induction ks with
                | nil => rfl
                | cons k rest ihk =>
                  rw [List.flatMap_cons, List.length_append, ofNat_add, ihk, List.map_cons, sumInt_cons]
                  congr 1
                  have hflat : ∀ (us vs : List (Subset n)),
                      (us.flatMap (fun u => vs.map (fun v => (u, v)))).length = us.length * vs.length := by
                    intro us vs; induction us with
                    | nil => simp
                    | cons u r ihu => rw [List.flatMap_cons, List.length_append, List.length_map, ihu, List.length_cons, Nat.succ_mul, Nat.add_comm]
                  rw [hflat, ofNat_mul]
                  unfold L1 L2 gL FinMatroid.fCoeff
                  rw [← countP_eq_length_filter, ← countP_eq_length_filter]
              exact aux_len (List.range (s + 1))
            unfold fMissL; rw [countP_eq_length_filter, hbij, hpairs_len]
          have hN'_fzero : ∀ t, N'.rank < t → (N'.fCoeff t : Int) = 0 := by
            intro t ht; unfold FinMatroid.fCoeff
            have hz : ∀ l : List (Subset n), l.countP (fun I => N'.isIndep I && decide (card I = t)) = 0 := by
              intro l; induction l with
              | nil => rfl
              | cons I r ihr =>
                rw [List.countP_cons, ihr]
                cases h : N'.isIndep I && decide (card I = t)
                · simp
                · exfalso; have ⟨hi, hc⟩ := (Bool.and_eq_true _ _).mp h
                  have := (isIndep_iff N' I).mp hi; have := rk_le_rank N' I; have := of_decide_eq_true hc; omega
            rw [hz (allSubsets n)]; rfl
          have htr_L : hTransform N.rank (fMissL L) j =
              hTransform (card WLcol + N'.rank) (convInt gL (fun t => (N'.fCoeff t : Int))) j := by
            have hr_eq : N.rank = card WLcol + N'.rank := by omega
            rw [hr_eq]; exact hTransform_congr (card WLcol + N'.rank) _ _ hfMissL_conv j
          rw [htr_L, hTransform_conv (card WLcol) N'.rank gL (fun t => (N'.fCoeff t : Int)) hgL_zero hN'_fzero j]
          unfold convInt; apply sumInt_map_congr; intro t _
          rw [hgL_ht t, ← hCoeff_eq_hTransform N' (j - t), hdel_col.2 (j - t)]
        · have hf : (decide (sub L Q) && !decide (L = emptySet)) = false := by
            cases h1' : decide (sub L Q); rfl
            cases h2' : decide (L = emptySet); exact absurd ⟨of_decide_eq_true h1', of_decide_eq_false h2'⟩ hL; rfl
          simp [hf]
      -- =====================================================================
      -- PART C: Match Ideal Side and Matroid Side by Induction Hypothesis!
      -- =====================================================================
      rw [hIdeal, hMatroid]
      congr 1; apply sumInt_map_congr; intro L _
      by_cases hL : sub L Q ∧ L ≠ emptySet
      · simp only [hL.1, decide_true, hL.2, decide_false, Bool.not_false, Bool.and_true, ↓reduceIte]
        congr 1; unfold convInt; apply sumInt_map_congr; intro t _
        congr 1
        have hQL_sub : sub (sdiff Q L) (compl B) := fun i hi => hQB i ((Bool.and_eq_true _ _).mp hi).1
        have hQL_card : card (sdiff Q L) ≤ k := by
          have hLpos : 1 ≤ card L := by
            rcases Nat.eq_zero_or_pos (card L) with hc0 | hcp
            · exact absurd (card_eq_zero_iff.mp hc0) hL.2
            · exact hcp
          have hu : union (sdiff Q L) L = Q := by
            apply subset_ext; intro i; unfold union sdiff; cases hLi : L i; cases Q i <;> rfl; simp [hL.1 i hLi]
          have hi : inter (sdiff Q L) L = emptySet := by
            apply subset_ext; intro i; unfold inter sdiff emptySet; cases Q i <;> cases L i <;> rfl
          have hcu := card_union_add_card_inter (sdiff Q L) L
          rw [hu, hi, card_empty] at hcu; omega
        exact ih (sdiff Q L) hQL_sub hQL_card (j - t)
      · have hf : (decide (sub L Q) && !decide (L = emptySet)) = false := by
          cases h1' : decide (sub L Q); rfl
          cases h2' : decide (L = emptySet); exact absurd ⟨of_decide_eq_true h1', of_decide_eq_false h2'⟩ hL; rfl
        simp [hf]

/-- **Step 3 of Theorem 2.2 (Purity via Stratum-Product & Permutation-Box Decomposition)**:
    `pStar M B F (compl B)` is a pure order ideal of degree `d = card (stratumP M B (compl B))`. -/
theorem pStar_isPureOrderIdeal {n : Nat} (M : FinMatroid n) {B : Subset n} (hB : IsBasis M B)
    (F : Subset n → List (Monomial n)) (hF : IsFibreSystem M B F) :
    IsPureOrderIdeal (card (stratumP M B (compl B))) (pStar M B F (compl B)) := by
  let R := compl B
  have hRB : sub R (compl B) := sub_refl R
  have ⟨hIdeal, hZero⟩ := pStar_isOrderIdeal M hB F hF hRB
  have hne : pStar M B F R ≠ [] := fun h => by rw [h] at hZero; exact List.not_mem_nil hZero
  -- Helper: given a ∈ pStar M B F R, construct maximal fired stratum S and exterior permutation peak α!
  have h_stratum_box : ∀ a : Monomial n, a ∈ pStar M B F R →
      monoDeg a ≤ card (stratumP M B R) ∧
      ∃ a' : Monomial n, a' ∈ pStar M B F R ∧ monoDeg a' = card (stratumP M B R) ∧ monoDivides a a' := by
    intro a ha
    have haP := (mem_pStar_iff M hB F hRB a).mp ha
    -- Unique largest fired stratum S ⊆ R: union of all nonempty T ⊆ R fired by a!
    let S : Subset n := fun i => (allSubsets n).any (fun T =>
      decide (sub T R) && !decide (T = emptySet) && firesB M B T a && T i)
    have hSR : sub S R := fun i hi => by
      unfold S at hi; rw [List.any_eq_true] at hi; obtain ⟨T, _, hT⟩ := hi
      have ⟨h123, hTi⟩ := (Bool.and_eq_true _ _).mp hT
      have ⟨h12, _⟩ := (Bool.and_eq_true _ _).mp h123
      exact of_decide_eq_true ((Bool.and_eq_true _ _).mp h12).1 i hTi
    have hfired_sub_S : ∀ T : Subset n, sub T R → T ≠ emptySet → firesB M B T a = true → sub T S := by
      intro T hTR hTne hfire i hTi
      unfold S; rw [List.any_eq_true]
      exact ⟨T, mem_allSubsets T, by simp [hTR, hTne, hfire, hTi]⟩
    have hS_fires : S ≠ emptySet → firesB M B S a = true := by
      intro hSne
      rw [firesB_iff]; intro i hSi
      unfold S at hSi; rw [List.any_eq_true] at hSi; obtain ⟨T, _, hT⟩ := hSi
      have ⟨h123, hTi⟩ := (Bool.and_eq_true _ _).mp hT
      have ⟨h12, hfireT⟩ := (Bool.and_eq_true _ _).mp h123
      have ⟨hTR_b, hTne_b⟩ := (Bool.and_eq_true _ _).mp h12
      have hTS := hfired_sub_S T (of_decide_eq_true hTR_b) (of_decide_eq_false (eq_false_of_not_eq_true hTne_b)) hfireT
      exact Nat.le_trans (baseline_antitone M B hTS hTi) ((firesB_iff M B T a).mp hfireT i hTi)
    -- Interior coordinates on S: (a_S, a'_S) supported on S with a|_S ≤ a'_S, monoDeg a'_S = card (stratumP M B S)
    have hinterior : ∃ aS' : Monomial n,
        SupportedOn S aS' ∧
        monoDivides (restrictMono S a) aS' ∧
        monoDeg (restrictMono S a) ≤ card (stratumP M B S) ∧
        monoDeg aS' = card (stratumP M B S) ∧
        (S ≠ emptySet → isDeadB M B S = true ∧ firesB M B S aS' = true ∧
          subMono aS' (baseline M B S) ∈ F S) := by
      by_cases hS0 : S = emptySet
      · refine ⟨zeroMono, fun _ _ => rfl, ?_, ?_, ?_, fun h => absurd hS0 h⟩
        · intro i; unfold restrictMono zeroMono; rw [hS0]; simp [emptySet]
        · have hr0 : restrictMono S a = zeroMono := by funext i; unfold restrictMono zeroMono; rw [hS0]; simp [emptySet]
          rw [hr0, monoDeg_zero]; exact Nat.zero_le _
        · rw [monoDeg_zero, hS0]
          have hP0 : stratumP M B emptySet = emptySet := by
            apply subset_ext; intro x; unfold stratumP emptySet
            have aux : ∀ l : List (Fin n), l.any (fun i => emptySet i && fundSupp M B i x) = false := by
              intro l; induction l with | nil => rfl | cons _ _ _ => simp [emptySet]
            exact aux (List.finRange n)
          rw [hP0, card_empty]
      · have hfireS := hS_fires hS0
        have ⟨hdeadS, hmS⟩ := haP.2 S hSR hS0 hfireS
        have hFS := hF S hSR hS0 hdeadS
        have ⟨hdS_eq, hU_le_P, _⟩ := stratumK_rank_and_coloopless M hB hSR hdeadS
        obtain ⟨m', hm'F, hm'deg, hdiv_m⟩ := hFS.1.2.2.2 _ hmS
        let aS' := addMono (baseline M B S) m'
        have hsup_b : SupportedOn S (baseline M B S) := fun i hSi => by unfold baseline; simp [hSi]
        have hsup_m' := hFS.2.1 m' hm'F
        have hrec : restrictMono S a = addMono (baseline M B S) (subMono (restrictMono S a) (baseline M B S)) := by
          funext i; unfold restrictMono addMono subMono
          cases hSi : S i
          · simp [hSi, hsup_b i hSi]
          · have := (firesB_iff M B S a).mp hfireS i hSi; simp [hSi]; omega
        have hb_deg := (card_privUnion_eq_monoDeg_baseline M hSR).symm
        refine ⟨aS', fun i hSi => by unfold aS' addMono; rw [hsup_b i hSi, hsup_m' i hSi], ?_, ?_, ?_, fun _ => ?_⟩
        · intro i; rw [hrec]; unfold aS' addMono; have := hdiv_m i; omega
        · rw [hrec, monoDeg_add, hb_deg]
          have hle := hFS.1.2.2.1 _ hmS; omega
        · unfold aS'; rw [monoDeg_add, hb_deg, hm'deg, hdS_eq]; omega
        · refine ⟨hdeadS, ?_, ?_⟩
          · rw [firesB_iff]; intro i _; unfold aS' addMono; omega
          · have hsub : subMono aS' (baseline M B S) = m' := by
              funext i; unfold subMono aS' addMono; omega
            rw [hsub]; exact hm'F
    obtain ⟨aS', hsup_aS', hdiv_aS', hdeg_aS_le, hdeg_aS'_eq, haS'_prop⟩ := hinterior
    -- Exterior coordinates on V := sdiff R S: greedy permutation-box construction!
    let V := sdiff R S
    let XS := sdiff (stratumP M B R) (stratumP M B S)
    -- For Q ⊆ V and i ∈ Q: ℓ_Q(i) = |{x ∈ XS : x ∈ P_i ∧ ∀ j ∈ Q \ {i}, x ∉ P_j}| = baseline (S ∪ Q) i - 1!
    let ell : Subset n → Fin n → Nat := fun Q i =>
      card (fun x => XS x && fundSupp M B i x && (List.finRange n).all (fun j => !(Q j && !decide (j = i) && fundSupp M B j x)))
    have hbase_SUQ : ∀ Q : Subset n, sub Q V → ∀ i : Fin n, Q i = true →
        baseline M B (union S Q) i = 1 + ell Q i := by
      intro Q hQV i hQi
      have hQiR : R i = true := ((Bool.and_eq_true _ _).mp (hQV i hQi)).1
      have hQiS : S i = false := eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp (hQV i hQi)).2
      unfold baseline; rw [show union S Q i = true by unfold union; simp [hQi]]; simp only [↓reduceIte]
      let Lset : Subset n := fun x => XS x && fundSupp M B i x && (List.finRange n).all (fun j => !(Q j && !decide (j = i) && fundSupp M B j x))
      have hWi_eq : privBlock M B (union S Q) i = ins i Lset := by
        apply subset_ext; intro x; unfold privBlock ins Lset XS sdiff
        by_cases hxi : x = i
        · subst hxi; simp
        · simp only [decide_eq_false hxi, Bool.false_or]
          cases hPi : fundSupp M B i x
          · simp
          · simp only [Bool.true_and, Bool.and_true]
            have hPR : stratumP M B R x = true := by
              unfold stratumP; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp [hQiR, hPi]⟩
            rw [hPR, Bool.true_and]
            cases h1 : (List.finRange n).all (fun j => !(union S Q j && !decide (j = i) && fundSupp M B j x))
            · cases h2 : !stratumP M B S x && (List.finRange n).all (fun j => !(Q j && !decide (j = i) && fundSupp M B j x))
              · rfl
              · exfalso
                have ⟨hnPS, hallQ⟩ := (Bool.and_eq_true _ _).mp h2
                have hPSf := eq_false_of_not_eq_true hnPS
                rw [List.all_eq_true] at hallQ
                have ht : (List.finRange n).all (fun j => !(union S Q j && !decide (j = i) && fundSupp M B j x)) = true := by
                  rw [List.all_eq_true]; intro j hj
                  unfold union
                  cases hSj : S j
                  · simp only [Bool.false_or]; exact hallQ j hj
                  · cases hPj : fundSupp M B j x
                    · simp
                    · exfalso; have : stratumP M B S x = true := by
                        unfold stratumP; rw [List.any_eq_true]; exact ⟨j, List.mem_finRange j, by simp [hSj, hPj]⟩
                      rw [hPSf] at this; exact Bool.noConfusion this
                rw [h1] at ht; exact Bool.noConfusion ht
            · rw [List.all_eq_true] at h1
              have hPSf : stratumP M B S x = false := by
                cases h : stratumP M B S x; rfl; exfalso
                unfold stratumP at h; rw [List.any_eq_true] at h; obtain ⟨j, _, hj⟩ := h
                have ⟨hSj, hPj⟩ := (Bool.and_eq_true _ _).mp hj
                have hji : j ≠ i := fun heq => by subst heq; rw [hQiS] at hSj; exact Bool.noConfusion hSj
                have hbad := h1 j (List.mem_finRange j); unfold union at hbad; simp [hSj, hji, hPj] at hbad
              have hallQ : (List.finRange n).all (fun j => !(Q j && !decide (j = i) && fundSupp M B j x)) = true := by
                rw [List.all_eq_true]; intro j hj
                have hbad := h1 j hj; unfold union at hbad
                cases hQj : Q j
                · simp
                · simp [hQj] at hbad; simp [hbad]
              rw [hPSf, hallQ]; rfl
      have hLi_false : Lset i = false := by
        unfold Lset; cases hPi : fundSupp M B i i; simp
        exfalso; have hxB := ((Bool.and_eq_true _ _).mp hPi).1
        have := hQiR; unfold R compl at this; rw [hxB] at this; exact Bool.noConfusion this
      rw [hWi_eq, card_ins_of_false hLi_false]; change card Lset + 1 = 1 + card Lset; omega
    -- Exterior property of a|_V: for every nonempty Q ⊆ V, ∃ i ∈ Q with a i ≤ ell Q i!
    have ha_ext : ∀ Q : Subset n, sub Q V → Q ≠ emptySet → ∃ i : Fin n, Q i = true ∧ a i ≤ ell Q i := by
      intro Q hQV hQne
      exact Classical.byContradiction fun hall => by
        -- Then a fires union S Q (contradicting maximality of S)!
        have hfire_SQ : firesB M B (union S Q) a = true := by
          rw [firesB_iff]; intro i hi; unfold union at hi
          rcases (Bool.or_eq_true _ _).mp hi with hSi | hQi
          · have hSne : S ≠ emptySet := fun h => by rw [h] at hSi; exact Bool.noConfusion hSi
            exact Nat.le_trans (baseline_antitone M B (sub_union_left S Q) hSi) ((firesB_iff M B S a).mp (hS_fires hSne) i hSi)
          · rw [hbase_SUQ Q hQV i hQi]
            exact Classical.byContradiction fun hlt => hall ⟨i, hQi, by omega⟩
        have hU_ne : union S Q ≠ emptySet := fun h => hQne (by
          apply subset_ext; intro z; unfold emptySet; cases hQz : Q z; rfl
          have := congrFun h z; unfold union emptySet at this; simp [hQz] at this)
        have hU_sub_R : sub (union S Q) R := fun z hz => by
          unfold union at hz; exact ((Bool.or_eq_true _ _).mp hz).elim (hSR z) (fun h => ((Bool.and_eq_true _ _).mp (hQV z h)).1)
        have hU_sub_S := hfired_sub_S (union S Q) hU_sub_R hU_ne hfire_SQ
        have hpos : 0 < card Q := by
          rcases Nat.eq_zero_or_pos (card Q) with hc0 | hcp
          · exact absurd (card_eq_zero_iff.mp hc0) hQne
          · exact hcp
        obtain ⟨i, hQi, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := Q) (by rw [card_empty]; omega)
        have hSi := hU_sub_S i (by unfold union; simp [hQi])
        have hnotS := ((Bool.and_eq_true _ _).mp (hQV i hQi)).2
        rw [hSi] at hnotS; exact Bool.noConfusion hnotS
    -- Greedy permutation induction on Q ⊆ V: build α supported on Q with:
    -- (1) a|_Q ≤ α, (2) monoDeg α = |{x ∈ XS : ∃ i ∈ Q, x ∈ P_i}|, (3) ∀ ∅ ≠ Q' ⊆ Q, ∃ i ∈ Q', α i ≤ ell Q' i!
    have hperm : ∀ m (Q : Subset n), sub Q V → card Q = m →
        ∃ α : Monomial n,
          SupportedOn Q α ∧
          monoDivides (restrictMono Q a) α ∧
          monoDeg α = card (fun x => XS x && (List.finRange n).any (fun i => Q i && fundSupp M B i x)) ∧
          ∀ Q' : Subset n, sub Q' Q → Q' ≠ emptySet → ∃ i : Fin n, Q' i = true ∧ α i ≤ ell Q' i := by
      intro m; induction m with
      | zero =>
        intro Q _ hQ0
        have hQe := card_eq_zero_iff.mp hQ0; subst hQe
        refine ⟨zeroMono, fun _ _ => rfl, fun i => by unfold restrictMono zeroMono; simp [emptySet], ?_, ?_⟩
        · rw [monoDeg_zero]
          have he : (fun x => XS x && (List.finRange n).any (fun i => emptySet i && fundSupp M B i x)) = emptySet := by
            apply subset_ext; intro x; unfold emptySet
            have aux : ∀ l : List (Fin n), l.any (fun i => emptySet i && fundSupp M B i x) = false := by
              intro l; induction l with | nil => rfl | cons _ _ _ => simp [emptySet]
            simp
          rw [he, card_empty]
        · intro Q' hQ' hne; exfalso; apply hne; apply subset_ext; intro z; unfold emptySet
          cases h : Q' z; rfl; exact absurd (hQ' z h) Bool.noConfusion
      | succ m ihm =>
        intro Q hQV hQm
        have hQne : Q ≠ emptySet := fun h => by rw [h, card_empty] at hQm; omega
        obtain ⟨i0, hi0Q, hai0⟩ := ha_ext Q hQV hQne
        let Q1 := erase Q i0
        have hQ1c : card Q1 = m := by have := card_erase_of_true hi0Q; change card Q1 + 1 = card Q at this; omega
        have hQ1V : sub Q1 V := sub_trans (erase_sub Q i0) hQV
        obtain ⟨α1, hsup1, hdiv1, hdeg1, hbox1⟩ := ihm Q1 hQ1V hQ1c
        let α : Monomial n := fun i => if i = i0 then ell Q i0 else α1 i
        have hα1_i0 : α1 i0 = 0 := hsup1 i0 (by unfold Q1 erase; simp)
        have hdeg_α : monoDeg α = ell Q i0 + monoDeg α1 := by
          have := monoDeg_update α1 i0 (ell Q i0); rw [hα1_i0] at this; change monoDeg α + 0 = _ at this; omega
        -- Count partition: {x ∈ XS : ∃ i ∈ Q, x ∈ P_i} = {x ∈ XS : Γ(x) ∩ Q = {i0}} ⊔ {x ∈ XS : ∃ i ∈ Q1, x ∈ P_i}!
        have hpart_XS : card (fun x => XS x && (List.finRange n).any (fun i => Q i && fundSupp M B i x)) =
            ell Q i0 + card (fun x => XS x && (List.finRange n).any (fun i => Q1 i && fundSupp M B i x)) := by
          let A0 : Subset n := fun x => XS x && fundSupp M B i0 x && (List.finRange n).all (fun j => !(Q j && !decide (j = i0) && fundSupp M B j x))
          let A1 : Subset n := fun x => XS x && (List.finRange n).any (fun i => Q1 i && fundSupp M B i x)
          have hu : union A0 A1 = fun x => XS x && (List.finRange n).any (fun i => Q i && fundSupp M B i x) := by
            apply subset_ext; intro x; unfold union A0 A1
            cases hX : XS x
            · simp
            · simp only [Bool.true_and]
              cases hA1 : (List.finRange n).any (fun i => Q1 i && fundSupp M B i x)
              · simp only [Bool.or_false]
                cases hPi0 : fundSupp M B i0 x
                · simp only [Bool.false_and]
                  symm; rw [List.any_eq_false]; intro j _
                  by_cases hj0 : j = i0
                  · subst hj0; simp [hPi0]
                  · cases hQj : Q j; simp
                    cases hPj : fundSupp M B j x; simp
                    exfalso; have ht : (List.finRange n).any (fun i => Q1 i && fundSupp M B i x) = true := by
                      rw [List.any_eq_true]; exact ⟨j, List.mem_finRange j, by unfold Q1 erase; simp [hQj, hj0, hPj]⟩
                    rw [hA1] at ht; exact Bool.noConfusion ht
                · simp only [Bool.true_and]
                  have hall : (List.finRange n).all (fun j => !(Q j && !decide (j = i0) && fundSupp M B j x)) = true := by
                    rw [List.all_eq_true]; intro j _
                    cases hQj : Q j; simp; by_cases hj0 : j = i0; simp [hj0]
                    cases hPj : fundSupp M B j x; simp
                    exfalso; have ht : (List.finRange n).any (fun i => Q1 i && fundSupp M B i x) = true := by
                      rw [List.any_eq_true]; exact ⟨j, List.mem_finRange j, by unfold Q1 erase; simp [hQj, hj0, hPj]⟩
                    rw [hA1] at ht; exact Bool.noConfusion ht
                  have hany : (List.finRange n).any (fun i => Q i && fundSupp M B i x) = true := by
                    rw [List.any_eq_true]; exact ⟨i0, List.mem_finRange i0, by simp [hi0Q, hPi0]⟩
                  rw [hall, hany]
              · simp only [Bool.or_true]; symm
                rw [List.any_eq_true] at hA1 ⊢; obtain ⟨j, _, hj⟩ := hA1
                have ⟨hQ1j, hPj⟩ := (Bool.and_eq_true _ _).mp hj
                exact ⟨j, List.mem_finRange j, by simp [erase_sub Q i0 j hQ1j, hPj]⟩
          have hi : inter A0 A1 = emptySet := by
            apply subset_ext; intro x; unfold inter A0 A1 emptySet
            cases h1 : XS x && fundSupp M B i0 x && (List.finRange n).all (fun j => !(Q j && !decide (j = i0) && fundSupp M B j x))
            · rfl
            · cases h2 : XS x && (List.finRange n).any (fun i => Q1 i && fundSupp M B i x)
              · rfl
              · exfalso
                have hall := ((Bool.and_eq_true _ _).mp h1).2; rw [List.all_eq_true] at hall
                have hany := ((Bool.and_eq_true _ _).mp h2).2; rw [List.any_eq_true] at hany
                obtain ⟨j, _, hj⟩ := hany; have ⟨hQ1j, hPj⟩ := (Bool.and_eq_true _ _).mp hj
                have hQj := erase_sub Q i0 j hQ1j
                have hj0 : j ≠ i0 := by unfold Q1 erase at hQ1j; intro h; subst h; simp at hQ1j
                have hbad := hall j (List.mem_finRange j); simp [hQj, hj0, hPj] at hbad
          have hcu := card_union_add_card_inter A0 A1
          rw [hu, hi, card_empty] at hcu; unfold ell; omega
        refine ⟨α, ?_, ?_, by rw [hdeg_α, hdeg1, hpart_XS], ?_⟩
        · intro i hQi; unfold α
          have hne : i ≠ i0 := fun h => by subst h; rw [hi0Q] at hQi; exact Bool.noConfusion hQi
          simp only [hne, ↓reduceIte]; exact hsup1 i (by unfold Q1 erase; simp [hQi])
        · intro i; unfold α restrictMono
          by_cases hi0 : i = i0
          · subst hi0; simp [hi0Q, hai0]
          · simp only [hi0, ↓reduceIte]
            cases hQi : Q i
            · simp
            · have hQ1i : Q1 i = true := by unfold Q1 erase; simp [hQi, hi0]
              have h1 := hdiv1 i; unfold restrictMono at h1; rw [hQ1i] at h1; exact h1
        · intro Q' hQ'Q hQ'ne
          by_cases hi0' : Q' i0 = true
          · refine ⟨i0, hi0', ?_⟩
            unfold α; simp only [↓reduceIte]; unfold ell
            apply card_mono; intro x hx
            have ⟨h1, hallQ⟩ := (Bool.and_eq_true _ _).mp hx
            rw [Bool.and_eq_true]; refine ⟨h1, ?_⟩
            rw [List.all_eq_true] at hallQ ⊢; intro j hj
            cases hQ'j : Q' j; simp
            have hQj := hQ'Q j hQ'j; have hbad := hallQ j hj; rw [hQj] at hbad; exact hbad
          · have hQ'Q1 : sub Q' Q1 := fun j hj => by
              unfold Q1 erase; have hne : j ≠ i0 := fun h => by subst h; exact hi0' hj
              simp [hQ'Q j hj, hne]
            obtain ⟨j, hjQ', hj_le⟩ := hbox1 Q' hQ'Q1 hQ'ne
            have hne : j ≠ i0 := fun h => by subst h; exact hi0' hjQ'
            exact ⟨j, hjQ', by unfold α; simp [hne, hj_le]⟩
    obtain ⟨α, hsup_α, hdiv_α, hdeg_α, hbox_α⟩ := hperm (card V) V (sub_refl V) rfl
    -- Show {x ∈ XS : ∃ i ∈ V, x ∈ P_i} = XS (since every x ∈ P(R) \ P(S) is used by some i ∈ R \ S = V)!
    have hXS_eq : (fun x => XS x && (List.finRange n).any (fun i => V i && fundSupp M B i x)) = XS := by
      apply subset_ext; intro x
      cases hX : XS x
      · simp
      · simp only [Bool.true_and]; rw [List.any_eq_true]
        have ⟨hPR, hnPS⟩ := (Bool.and_eq_true _ _).mp hX
        have hPSf := eq_false_of_not_eq_true hnPS
        unfold stratumP at hPR; rw [List.any_eq_true] at hPR; obtain ⟨i, _, hi⟩ := hPR
        have ⟨hRi, hPi⟩ := (Bool.and_eq_true _ _).mp hi
        have hSi : S i = false := by
          cases h : S i; rfl; exfalso
          have ht : stratumP M B S x = true := by unfold stratumP; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp [h, hPi]⟩
          rw [hPSf] at ht; exact Bool.noConfusion ht
        exact ⟨i, List.mem_finRange i, by unfold V sdiff; simp [hRi, hSi, hPi]⟩
    rw [hXS_eq] at hdeg_α
    have hXS_card : card (stratumP M B S) + card XS = card (stratumP M B R) := by
      have hPS_sub : sub (stratumP M B S) (stratumP M B R) := fun x hx => by
        unfold stratumP at hx ⊢; rw [List.any_eq_true] at hx ⊢
        obtain ⟨i, _, hi⟩ := hx; have ⟨hSi, hPi⟩ := (Bool.and_eq_true _ _).mp hi
        exact ⟨i, List.mem_finRange i, by simp [hSR i hSi, hPi]⟩
      have hu : union (stratumP M B S) XS = stratumP M B R := by
        apply subset_ext; intro x; unfold union XS sdiff
        cases hPS : stratumP M B S x
        · cases stratumP M B R x <;> rfl
        · simp [hPS_sub x hPS]
      have hi : inter (stratumP M B S) XS = emptySet := by
        apply subset_ext; intro x; unfold inter XS sdiff emptySet; cases stratumP M B R x <;> cases stratumP M B S x <;> rfl
      have hcu := card_union_add_card_inter (stratumP M B S) XS
      rw [hu, hi, card_empty] at hcu; omega
    -- Assemble a' := addMono aS' α!
    let a' := addMono aS' α
    have ha_split : a = addMono (restrictMono S a) (restrictMono V a) := by
      funext i; unfold addMono restrictMono V sdiff
      cases hSi : S i
      · cases hRi : R i
        · simp [haP.1 i hRi]
        · simp
      · simp
    have hdiv_aa' : monoDivides a a' := by
      intro i; rw [ha_split]; unfold a' addMono
      have h1 := hdiv_aS' i; have h2 := hdiv_α i; omega
    have hdeg_a' : monoDeg a' = card (stratumP M B R) := by
      unfold a'; rw [monoDeg_add, hdeg_aS'_eq, hdeg_α, hXS_card]
    have hdeg_a_le : monoDeg a ≤ card (stratumP M B R) := by
      rw [← hdeg_a']; exact monoDeg_le_of_divides hdiv_aa'
    have ha'_in : a' ∈ pStar M B F R := by
      rw [mem_pStar_iff M hB F hRB]
      refine ⟨fun i hRi => by
        unfold a' addMono
        have hSi : S i = false := by cases h : S i; rfl; exfalso; have := hSR i h; rw [hRi] at this; exact Bool.noConfusion this
        have hVi : V i = false := by unfold V sdiff; simp [hRi]
        rw [hsup_aS' i hSi, hsup_α i hVi],
        fun T hTR hTne hfireT => ?_⟩
      -- If T ⊈ S, then Q' := sdiff T S ⊆ V is nonempty, and a' would fire S ∪ Q', contradicting hbox_α!
      by_cases hTS : sub T S
      · have hSne : S ≠ emptySet := fun h => hTne (by
          apply subset_ext; intro z; unfold emptySet; cases hTz : T z; rfl; have := hTS z hTz; rw [h] at this; exact Bool.noConfusion this)
        have ⟨hdeadS, hfireS', hm'S⟩ := haS'_prop hSne
        have hFS := hF S hSR hSne hdeadS
        have ha'_on_S : ∀ i, S i = true → a' i = aS' i := fun i hSi => by
          unfold a' addMono; rw [hsup_α i (by unfold V sdiff; simp [hSi]), Nat.add_zero]
        have haS'_eq : addMono (baseline M B S) (subMono aS' (baseline M B S)) = aS' := by
          funext i; unfold addMono subMono
          cases hSi : S i
          · unfold baseline; simp [hSi, hsup_aS' i hSi]
          · have := (firesB_iff M B S aS').mp hfireS' i hSi; omega
        by_cases hTeqS : T = S
        · subst hTeqS
          have hres : restrictMono S a' = aS' := by
            funext i; unfold restrictMono; cases hSi : S i
            · simp [hsup_aS' i hSi]
            · exact ha'_on_S i hSi
          rw [hres]; exact ⟨hdeadS, hm'S⟩
        · have hfireT_S : firesB M B T (addMono (baseline M B S) (subMono aS' (baseline M B S))) = true := by
            rw [haS'_eq, firesB_iff]; intro i hTi
            have := (firesB_iff M B T a').mp hfireT i hTi; rw [ha'_on_S i (hTS i hTi)] at this; exact this
          have hres : restrictMono T a' = restrictMono T (addMono (baseline M B S) (subMono aS' (baseline M B S))) := by
            rw [haS'_eq]; funext i; unfold restrictMono; cases hTi : T i; rfl; exact ha'_on_S i (hTS i hTi)
          rw [hres]; exact hFS.2.2.2 _ hm'S T hTS hTne hTeqS hfireT_S
      · exfalso
        let Q' := sdiff T S
        have hQ'ne : Q' ≠ emptySet := fun h0 => hTS (fun z hz => by
          cases hSz : S z
          · exfalso; have := congrFun h0 z; unfold Q' sdiff emptySet at this; simp [hz, hSz] at this
          · rfl)
        have hQ'V : sub Q' V := fun z hz => by
          have ⟨hTz, hSz⟩ := (Bool.and_eq_true _ _).mp hz; unfold V sdiff; simp [hTR z hTz, hSz]
        obtain ⟨i, hiQ', hα_le⟩ := hbox_α Q' hQ'V hQ'ne
        have ⟨hiT, hiS_b⟩ := (Bool.and_eq_true _ _).mp hiQ'
        have hiS : S i = false := eq_false_of_not_eq_true hiS_b
        have h1 := (firesB_iff M B T a').mp hfireT i hiT
        have hT_sub_SUQ : sub T (union S Q') := fun z hz => by
          unfold union Q' sdiff; cases S z <;> simp [hz]
        have h2 := baseline_antitone M B hT_sub_SUQ hiT
        have h3 := hbase_SUQ Q' hQ'V i hiQ'
        have ha'i : a' i = α i := by unfold a' addMono; rw [hsup_aS' i hiS, Nat.zero_add]
        omega
    exact ⟨hdeg_a_le, a', ha'_in, hdeg_a', hdiv_aa'⟩
  exact ⟨hIdeal, hne, fun a ha => (h_stratum_box a ha).1, fun a ha => (h_stratum_box a ha).2⟩

/-- **Theorem 2.2 (Fibre-System Purity Theorem, General Rank `r ≥ 0`)**:
    Every finite matroid `M` carrying an Oh fibre system on some basis `B` satisfies `HasPureHVector M`. -/
theorem hasPureHVector_of_fibreSystem {n : Nat} (M : FinMatroid n) {B : Subset n} (hB : IsBasis M B)
    (F : Subset n → List (Monomial n)) (hF : IsFibreSystem M B F) :
    HasPureHVector M := by
  refine ⟨card (stratumP M B (compl B)), n, pStar M B F (compl B),
    pStar_isPureOrderIdeal M hB F hF, fun j => ?_⟩
  have h1 := layerCount_pStar_eq_hCoeff M hB F hF (card (compl B)) (compl B) (sub_refl _) (Nat.le_refl _) j
  have hu : union B (compl B) = fullSet := by apply subset_ext; intro z; unfold union compl fullSet; cases B z <;> rfl
  have hr : restrictSub M fullSet = M := by
    apply finMatroid_ext; intro X; rw [restrictSub_rk, inter_full]
  rw [hu, hr] at h1
  exact h1

/-! # Section 4: Proposition 2.3 (Explicit Corank-2 Staircase Pure Order Ideal) -/

/-- Second backward difference `Δ² f(j) = f(j) - 2 f(j-1) + f(j-2)` (coefficient of `t^j` in `(1-t)^2 F(t)`). -/
def diff2 (f : Nat → Int) (j : Nat) : Int :=
  match j with
  | 0 => f 0
  | 1 => f 1 - 2 * f 0
  | k + 2 => f (k + 2) - 2 * f (k + 1) + f k

theorem eq_of_diff2_eq {f g : Nat → Int} (h : ∀ j, diff2 f j = diff2 g j) :
    ∀ j, f j = g j := by
  intro j
  have aux : ∀ k, f k = g k ∧ f (k + 1) = g (k + 1) := by
    intro k; induction k with
    | zero =>
      have h0 := h 0; have h1 := h 1
      change f 0 = g 0 at h0; change f (0 + 1) - 2 * f 0 = g (0 + 1) - 2 * g 0 at h1
      exact ⟨h0, by omega⟩
    | succ m ih =>
      have h2 := h (m + 2)
      change f (m + 1 + 1) - 2 * f (m + 1) + f m = g (m + 1 + 1) - 2 * g (m + 1) + g m at h2
      exact ⟨ih.2, by omega⟩
  exact (aux j).1

theorem diff2_add (f g : Nat → Int) (j : Nat) :
    diff2 (fun k => f k + g k) j = diff2 f j + diff2 g j := by
  cases j with
  | zero => rfl
  | succ j1 =>
    cases j1 with
    | zero => simp only [diff2]; omega
    | succ k => simp only [diff2]; omega

theorem diff2_sum {α : Type} (l : List α) (F : α → Nat → Int) (j : Nat) :
    diff2 (fun k => sumInt (l.map (fun a => F a k))) j = sumInt (l.map (fun a => diff2 (F a) j)) := by
  induction l with
  | nil =>
    cases j with
    | zero => rfl
    | succ j1 => cases j1 <;> rfl
  | cons a r ih =>
    have hfun : (fun k => sumInt ((a :: r).map (fun x => F x k))) =
        (fun k => F a k + sumInt (r.map (fun x => F x k))) := by funext k; simp [sumInt_cons]
    rw [hfun, diff2_add, ih, List.map_cons, sumInt_cons]

theorem hTransform_rank_add_two (r : Nat) (f : Nat → Int) (hf : ∀ i, r < i → f i = 0) (j : Nat) :
    hTransform (r + 2) f j = diff2 (hTransform r f) j := by
  have hf1 : ∀ i, r + 1 < i → f i = 0 := fun i hi => hf i (by omega)
  have h2 := hTransform_rank_succ (r + 1) f hf1 j
  have h1 := hTransform_rank_succ r f hf j
  cases j with
  | zero =>
    rw [h2, h1]; simp [diff2]
  | succ j1 =>
    cases j1 with
    | zero =>
      have h10 := hTransform_rank_succ r f hf 0
      rw [h2]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [h1, h10]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      change hTransform r f 1 - hTransform r f 0 - (hTransform r f 0 - 0) = hTransform r f 1 - 2 * hTransform r f 0
      omega
    | succ k =>
      have h1p := hTransform_rank_succ r f hf (k + 1)
      rw [h2]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [h1, h1p]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      change hTransform r f (k + 2) - hTransform r f (k + 1) - (hTransform r f (k + 1) - hTransform r f k) =
        hTransform r f (k + 2) - 2 * hTransform r f (k + 1) + hTransform r f k
      omega

/-- Second difference of the degree count of a 2D rectangle `[A, B) × [0, H)` (`A ≤ B`). -/
theorem diff2_rect_count (A B H : Nat) (hAB : A ≤ B) (j : Nat) :
    let f : Nat → Int := fun k =>
      (((List.range B).filter (fun a => decide (A ≤ a))).countP (fun a => decide (a ≤ k ∧ k < a + H)) : Int)
    diff2 f j = (if j = A then 1 else 0) - (if j = B then 1 else 0) -
                (if j = A + H then 1 else 0) + (if j = B + H then 1 else 0) := by
  intro f
  -- First compute f k explicitly as a clean Nat expression!
  have hf_eq : ∀ k : Nat, f k =
      ((if A ≤ k then min (k + 1) B - A else 0) : Int) -
      ((if A + H ≤ k then min (k + 1 - H) B - A else 0) : Int) := by
    intro k; unfold f
    -- First show: for any M, ((List.range M).filter (A ≤ ·)).countP (a ≤ k ∧ k < a + H)
    -- = (if A ≤ k then min (k + 1) M - A else 0) - (if A + H ≤ k then min (k + 1 - H) M - A else 0) (when A ≤ M)!
    have hM : ∀ M : Nat, A ≤ M →
        ((((List.range M).filter (fun a => decide (A ≤ a))).countP (fun a => decide (a ≤ k ∧ k < a + H)) : Nat) : Int) =
        ((if A ≤ k then min (k + 1) M - A else 0) : Int) -
        ((if A + H ≤ k then min (k + 1 - H) M - A else 0) : Int) := by
      intro M hAM
      -- Induct on d := M - A
      have aux : ∀ d : Nat,
          ((((List.range (A + d)).filter (fun a => decide (A ≤ a))).countP (fun a => decide (a ≤ k ∧ k < a + H)) : Nat) : Int) =
          ((if A ≤ k then min (k + 1) (A + d) - A else 0) : Int) -
          ((if A + H ≤ k then min (k + 1 - H) (A + d) - A else 0) : Int) := by
        intro d; induction d with
        | zero =>
          have hfil : (List.range A).filter (fun a => decide (A ≤ a)) = [] := by
            have aux0 : ∀ l : List Nat, (∀ x ∈ l, x < A) → l.filter (fun a => decide (A ≤ a)) = [] := by
              intro l hl; induction l with
              | nil => rfl
              | cons x r ihr =>
                rw [List.filter_cons, decide_eq_false (by have := hl x List.mem_cons_self; omega)]
                exact ihr (fun y hy => hl y (List.mem_cons_of_mem x hy))
            exact aux0 (List.range A) (fun x hx => List.mem_range.mp hx)
          rw [Nat.add_zero, hfil, List.countP_nil]; simp; split <;> split <;> omega
        | succ d ihd =>
          have hstep : A + (d + 1) = (A + d) + 1 := by omega
          rw [hstep, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
          simp only [show A ≤ A + d by omega, decide_true, ↓reduceIte, List.countP_append,
            List.countP_cons, List.countP_nil, Nat.zero_add, ofNat_add, ihd]
          by_cases h1 : A + d ≤ k ∧ k < A + d + H
          · simp only [h1, and_self, decide_true, ↓reduceIte]; split <;> split <;> omega
          · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; split <;> split <;> omega
      have h := aux (M - A); rw [show A + (M - A) = M by omega] at h; exact h
    exact hM B hAB
  -- Ultra-clean zero-warning universal ramp second difference via omega!
  have hramp : ∀ (a b : Nat), a ≤ b → ∀ (x : Nat),
      diff2 (fun k => ((if a ≤ k then min (k + 1) b - a else 0 : Nat) : Int)) x =
      (if x = a then 1 else 0) - (if x = b then 1 else 0) := by
    intro a b hab x
    have hstep : ∀ t : Nat, ((if a ≤ t then min (t + 1) b - a else 0 : Nat) : Int) =
        if b ≤ t then ((b - a : Nat) : Int) else if a ≤ t then ((t + 1 - a : Nat) : Int) else 0 := by
      intro t; simp only [Nat.min_def]
      by_cases h2 : b ≤ t
      · simp only [show a ≤ t by omega, h2, show ¬ (t + 1 ≤ b) by omega, ↓reduceIte]
      · by_cases h1 : a ≤ t
        · simp only [h1, h2, show t + 1 ≤ b by omega, ↓reduceIte]
        · simp only [h1, h2, ↓reduceIte]; rfl
    cases x with
    | zero =>
      change ((if a ≤ 0 then min 1 b - a else 0 : Nat) : Int) = (if 0 = a then 1 else 0) - (if 0 = b then 1 else 0)
      rw [hstep 0]; omega
    | succ x1 =>
      cases x1 with
      | zero =>
        change ((if a ≤ 1 then min 2 b - a else 0 : Nat) : Int) -
          2 * ((if a ≤ 0 then min 1 b - a else 0 : Nat) : Int) =
          (if 1 = a then 1 else 0) - (if 1 = b then 1 else 0)
        rw [hstep 1, hstep 0]; omega
      | succ k =>
        change ((if a ≤ k + 2 then min (k + 3) b - a else 0 : Nat) : Int) -
          2 * ((if a ≤ k + 1 then min (k + 2) b - a else 0 : Nat) : Int) +
          ((if a ≤ k then min (k + 1) b - a else 0 : Nat) : Int) =
          (if k + 2 = a then 1 else 0) - (if k + 2 = b then 1 else 0)
        rw [hstep (k + 2), hstep (k + 1), hstep k]; omega
  have hf_nat : ∀ k : Nat, f k =
      ((if A ≤ k then min (k + 1) B - A else 0 : Nat) : Int) -
      ((if A + H ≤ k then min (k + 1) (B + H) - (A + H) else 0 : Nat) : Int) := by
    intro k; rw [hf_eq k]
    have h1eq : (if A ≤ k then ((min (k + 1) B : Nat) : Int) - (A : Int) else 0) =
        ((if A ≤ k then min (k + 1) B - A else 0 : Nat) : Int) := by
      by_cases h1 : A ≤ k
      · simp only [h1, ↓reduceIte, Nat.min_def]
        by_cases hlt : k + 1 ≤ B
        · simp only [hlt, ↓reduceIte]; omega
        · simp only [hlt, ↓reduceIte]; omega
      · simp only [h1, ↓reduceIte]; rfl
    have h2eq : (if A + H ≤ k then ((min (k + 1 - H) B : Nat) : Int) - (A : Int) else 0) =
        ((if A + H ≤ k then min (k + 1) (B + H) - (A + H) else 0 : Nat) : Int) := by
      by_cases h2 : A + H ≤ k
      · simp only [h2, ↓reduceIte, Nat.min_def]
        by_cases hlt : k + 1 ≤ B + H
        · simp only [hlt, show k + 1 - H ≤ B by omega, ↓reduceIte]; omega
        · simp only [hlt, show ¬ (k + 1 - H ≤ B) by omega, ↓reduceIte]; omega
      · simp only [h2, ↓reduceIte]; rfl
    rw [h1eq, h2eq]
  have hdiff_split : diff2 f j =
      diff2 (fun k => ((if A ≤ k then min (k + 1) B - A else 0 : Nat) : Int)) j -
      diff2 (fun k => ((if A + H ≤ k then min (k + 1) (B + H) - (A + H) else 0 : Nat) : Int)) j := by
    cases j with
    | zero =>
      change f 0 = ((if A ≤ 0 then min (0 + 1) B - A else 0 : Nat) : Int) -
        ((if A + H ≤ 0 then min (0 + 1) (B + H) - (A + H) else 0 : Nat) : Int)
      exact hf_nat 0
    | succ j1 =>
      cases j1 with
      | zero =>
        change f 1 - 2 * f 0 =
          (((if A ≤ 1 then min (1 + 1) B - A else 0 : Nat) : Int) - 2 * ((if A ≤ 0 then min (0 + 1) B - A else 0 : Nat) : Int)) -
          (((if A + H ≤ 1 then min (1 + 1) (B + H) - (A + H) else 0 : Nat) : Int) - 2 * ((if A + H ≤ 0 then min (0 + 1) (B + H) - (A + H) else 0 : Nat) : Int))
        rw [hf_nat 1, hf_nat 0]; omega
      | succ k =>
        change f (k + 2) - 2 * f (k + 1) + f k =
          (((if A ≤ k + 2 then min (k + 2 + 1) B - A else 0 : Nat) : Int) -
            2 * ((if A ≤ k + 1 then min (k + 1 + 1) B - A else 0 : Nat) : Int) +
            ((if A ≤ k then min (k + 1) B - A else 0 : Nat) : Int)) -
          (((if A + H ≤ k + 2 then min (k + 2 + 1) (B + H) - (A + H) else 0 : Nat) : Int) -
            2 * ((if A + H ≤ k + 1 then min (k + 1 + 1) (B + H) - (A + H) else 0 : Nat) : Int) +
            ((if A + H ≤ k then min (k + 1) (B + H) - (A + H) else 0 : Nat) : Int))
        rw [hf_nat (k + 2), hf_nat (k + 1), hf_nat k]; omega
  rw [hdiff_split, hramp A B hAB j, hramp (A + H) (B + H) (by omega) j]; omega

/-- Explicit 2-variable staircase pure order ideal for a list of positive dual parallel-class sizes
    `ns = [n_1, ..., n_k]` with `k ≥ 2` and `sumNat ns = d + 2`. -/
def staircaseStrips (m : Nat) : Nat → List Nat → List (Monomial 2)
  | _, [] => []
  | _, [_] => []
  | s, n1 :: n2 :: rest =>
    let s' := s + n1
    let strip := ((List.range s').filter (fun a => decide (s ≤ a))).flatMap (fun a =>
      (List.range (m - s')).map (fun b => fun idx : Fin 2 => if idx.val = 0 then a else b))
    strip ++ staircaseStrips m s' (n2 :: rest)

/-- **Proposition 2.3 (Explicit Corank-2 Staircase Pure Order Ideal)**:
    Every coloopless matroid `K` of rank `d` whose active ground set `E` has size `d + 2`
    (all elements outside `E` are loops of `K`) admits an explicit pure 2-variable order ideal
    of degree `d` realizing `K.hCoeff`. -/
theorem corank2_staircase_exists {n : Nat} (K : FinMatroid n) (hcol : IsColoopless K)
    {E : Subset n} (hEcard : card E = K.rank + 2)
    (hEout : ∀ x : Fin n, E x = false → IsLoop K x) :
    ∃ L : List (Monomial 2), IsPureOrderIdeal K.rank L ∧ ∀ j : Nat, (layerCount L j : Int) = K.hCoeff j := by
  let d := K.rank
  let m := d + 2
  -- Rank-2 dual D := restrictSub (dual K) E
  let D := restrictSub (dual K) E
  have hK_interE : ∀ A : Subset n, K.rk A = K.rk (inter A E) := by
    intro A
    have h1 := rk_eq_rk_inter_nonloops K A
    have h2 := rk_eq_rk_inter_nonloops K (inter A E)
    have hnlE : sub (nonloops K) E := fun x hx => by
      cases hEx : E x
      · exfalso; exact (mem_nonloops_iff K x).mp hx (hEout x hEx)
      · rfl
    have heq : inter A (nonloops K) = inter (inter A E) (nonloops K) := by
      apply subset_ext; intro x; unfold inter
      cases hnx : nonloops K x
      · simp
      · simp [hnlE x hnx]
    rw [h1, h2, heq]
  have hD_rk_sub : ∀ A : Subset n, sub A E → D.rk A = card A + K.rk (sdiff E A) - d := by
    intro A hAE; unfold D; rw [restrictSub_rk]
    have hi : inter A E = A := by apply subset_ext; intro z; unfold inter; cases h : A z; rfl; simp [hAE z h]
    rw [hi]; change card A + K.rk (compl A) - d = card A + K.rk (sdiff E A) - d
    rw [hK_interE (compl A)]
    have hs : inter (compl A) E = sdiff E A := by
      apply subset_ext; intro z; unfold inter compl sdiff; cases E z <;> cases A z <;> rfl
    rw [hs]
  have hD_rank : D.rank = 2 := by
    change D.rk fullSet = 2
    have h1 : D.rk fullSet = D.rk E := by dsimp only [D]; rw [restrictSub_rk, restrictSub_rk]; congr 1; apply subset_ext; intro z; unfold inter fullSet; cases E z <;> rfl
    rw [h1, hD_rk_sub E (sub_refl E)]
    have hsd : sdiff E E = emptySet := by apply subset_ext; intro z; unfold sdiff emptySet; cases E z <;> rfl
    rw [hsd, rk_empty, hEcard]; omega
  have hD_sing : ∀ x : Fin n, E x = true → D.rk (sing x) = 1 := by
    intro x hxE
    rw [hD_rk_sub (sing x) (fun z hz => by rw [of_decide_eq_true hz]; exact hxE), card_sing]
    have hnc := hcol x; unfold IsColoop at hnc
    have hle := rk_le_rank K (erase fullSet x)
    have her_rk : K.rk (erase fullSet x) = d := by omega
    rw [hK_interE (erase fullSet x)] at her_rk
    have hs : inter (erase fullSet x) E = sdiff E (sing x) := by
      apply subset_ext; intro z; unfold inter erase fullSet sdiff sing; cases E z <;> cases decide (z = x) <;> rfl
    rw [hs] at her_rk; rw [her_rk]; omega
  -- Key equivalence: for A ⊆ E, K.isIndep (sdiff E A) = true ↔ D.rk A = 2!
  have hK_indep_iff_D2 : ∀ A : Subset n, sub A E → (K.isIndep (sdiff E A) = true ↔ D.rk A = 2) := by
    intro A hAE
    have hDrk := hD_rk_sub A hAE
    have hsd_card : card (sdiff E A) + card A = m := by
      have hu : union (sdiff E A) A = E := by
        apply subset_ext; intro z; unfold union sdiff; cases hAz : A z; cases E z <;> rfl; simp [hAE z hAz]
      have hi : inter (sdiff E A) A = emptySet := by
        apply subset_ext; intro z; unfold inter sdiff emptySet; cases E z <;> cases A z <;> rfl
      have hcu := card_union_add_card_inter (sdiff E A) A
      rw [hu, hi, card_empty, hEcard] at hcu; omega
    have hle_d : K.rk (sdiff E A) ≤ d := rk_le_rank K (sdiff E A)
    have hle_c : K.rk (sdiff E A) ≤ card (sdiff E A) := K.rk_le_card (sdiff E A)
    have hge_d : d ≤ card A + K.rk (sdiff E A) := by
      have hsm := K.rk_submod A (sdiff E A)
      have hu : union A (sdiff E A) = E := by
        apply subset_ext; intro z; unfold union sdiff; cases hAz : A z; cases E z <;> rfl; simp [hAE z hAz]
      have hi : inter A (sdiff E A) = emptySet := by
        apply subset_ext; intro z; unfold inter sdiff emptySet; cases E z <;> cases A z <;> rfl
      rw [hu, hi, rk_empty] at hsm
      have hKE : K.rk E = d := by have := hK_interE fullSet; rw [inter_comm, inter_full] at this; exact this.symm
      have hAc := K.rk_le_card A; omega
    have hDle2 : D.rk A ≤ 2 := by rw [← hD_rank]; exact rk_le_rank D A
    rw [isIndep_iff]; omega
  -- Partition E into parallel classes of D!
  let cls : Fin n → Subset n := fun x y => E y && decide (D.rk (union (sing x) (sing y)) = 1)
  have hcls_self : ∀ x : Fin n, E x = true → cls x x = true := fun x hxE => by
    unfold cls; have hu : union (sing x) (sing x) = sing x := by apply subset_ext; intro z; unfold union sing; cases decide (z = x) <;> rfl
    rw [hu, hD_sing x hxE]; simp [hxE]
  have hcls_subE : ∀ x : Fin n, sub (cls x) E := fun x y hy => ((Bool.and_eq_true _ _).mp hy).1
  have hcls_rk1 : ∀ x : Fin n, E x = true → D.rk (cls x) = 1 := by
    intro x hxE
    have hge1 : 1 ≤ D.rk (cls x) := by
      rw [← hD_sing x hxE]; exact D.rk_mono (sing x) (cls x) (fun z hz => by rw [of_decide_eq_true hz]; exact hcls_self x hxE)
    -- Every y ∈ cls x lies in cl D (sing x), so D.rk (cls x) ≤ D.rk (cl D (sing x)) = 1!
    have hsub_cl : sub (cls x) (cl D (sing x)) := fun y hy => by
      have ⟨_, h1⟩ := (Bool.and_eq_true _ _).mp hy
      unfold cl; apply decide_eq_true
      have hu : ins y (sing x) = union (sing x) (sing y) := by apply subset_ext; intro z; unfold ins union sing; exact Bool.or_comm _ _
      rw [hu, of_decide_eq_true h1, hD_sing x hxE]
    have hle1 := D.rk_mono _ _ hsub_cl; rw [rk_cl, hD_sing x hxE] at hle1; omega
  have hcls_eq_or_disj : ∀ x y : Fin n, E x = true → E y = true →
      cls x = cls y ∨ inter (cls x) (cls y) = emptySet := by
    intro x y hxE hyE
    by_cases hpar : D.rk (union (sing x) (sing y)) = 1
    · left; apply subset_ext; intro z; unfold cls
      cases hEz : E z
      · rfl
      · simp only [Bool.true_and]
        have hiff : D.rk (union (sing x) (sing z)) = 1 ↔ D.rk (union (sing y) (sing z)) = 1 := by
          have h1 : ∀ a b c : Fin n, E a = true → E b = true → E c = true →
              D.rk (union (sing a) (sing b)) = 1 → D.rk (union (sing a) (sing c)) = 1 →
              D.rk (union (sing b) (sing c)) = 1 := by
            intro a b c haE hbE hcE hab hac
            have hsm := D.rk_submod (union (sing a) (sing b)) (union (sing a) (sing c))
            have hge1 : 1 ≤ D.rk (inter (union (sing a) (sing b)) (union (sing a) (sing c))) := by
              rw [← hD_sing a haE]
              exact D.rk_mono (sing a) _ (fun w hw => by rw [of_decide_eq_true hw]; unfold inter union sing; simp)
            have hsub : sub (union (sing b) (sing c)) (union (union (sing a) (sing b)) (union (sing a) (sing c))) := fun w hw => by
              unfold union sing at hw ⊢; rcases (Bool.or_eq_true _ _).mp hw with h | h <;> simp [h]
            have hle := D.rk_mono _ _ hsub
            have hge := D.rk_mono (sing b) (union (sing b) (sing c)) (sub_union_left _ _)
            rw [hD_sing b hbE] at hge; omega
          have hcomm : union (sing y) (sing x) = union (sing x) (sing y) := union_comm _ _
          exact ⟨fun h => h1 x y z hxE hyE hEz hpar h, fun h => h1 y x z hyE hxE hEz (by rw [hcomm]; exact hpar) h⟩
        by_cases h : D.rk (union (sing x) (sing z)) = 1
        · simp [h, hiff.mp h]
        · simp [h, mt hiff.mpr h]
    · right; apply subset_ext; intro z; unfold inter emptySet
      cases h1 : cls x z; rfl; cases h2 : cls y z; rfl; exfalso
      have ⟨hzE, hxz⟩ := (Bool.and_eq_true _ _).mp h1
      have ⟨_, hyz⟩ := (Bool.and_eq_true _ _).mp h2
      have hsm := D.rk_submod (union (sing x) (sing z)) (union (sing y) (sing z))
      have hge1 : 1 ≤ D.rk (inter (union (sing x) (sing z)) (union (sing y) (sing z))) := by
        rw [← hD_sing z hzE]; exact D.rk_mono (sing z) _ (fun w hw => by rw [of_decide_eq_true hw]; unfold inter union sing; simp)
      have hsub : sub (union (sing x) (sing y)) (union (union (sing x) (sing z)) (union (sing y) (sing z))) := fun w hw => by
        unfold union sing at hw ⊢; rcases (Bool.or_eq_true _ _).mp hw with h | h <;> simp [h]
      have hle := D.rk_mono _ _ hsub
      have hge := D.rk_mono (sing x) (union (sing x) (sing y)) (sub_union_left _ _)
      rw [hD_sing x hxE] at hge; rw [of_decide_eq_true hxz, of_decide_eq_true hyz] at hsm; omega
  -- Deduplicate the list of parallel classes across E!
  have hpart_exists : ∃ Cs : List (Subset n),
      Cs.Nodup ∧ 2 ≤ Cs.length ∧
      (∀ C ∈ Cs, sub C E ∧ 1 ≤ card C ∧ D.rk C = 1) ∧
      (∀ C1 ∈ Cs, ∀ C2 ∈ Cs, C1 ≠ C2 → inter C1 C2 = emptySet) ∧
      (∀ x : Fin n, E x = true → ∃ C ∈ Cs, C x = true) ∧
      (∀ A : Subset n, sub A E → (D.rk A ≤ 1 ↔ A = emptySet ∨ ∃ C ∈ Cs, sub A C)) := by
    let dedup : List (Subset n) → List (Subset n) :=
      List.foldr (fun C acc => if acc.any (fun C' => decide (C' = C)) then acc else C :: acc) []
    let Cs := dedup (((List.finRange n).filter E).map cls)
    have hdedup_mem : ∀ (ls : List (Subset n)) (C : Subset n), C ∈ dedup ls ↔ C ∈ ls := by
      intro ls; induction ls with
      | nil => intro C; simp [dedup]
      | cons a r ih =>
        intro C; simp only [dedup, List.foldr_cons]
        change C ∈ (if (dedup r).any (fun C' => decide (C' = a)) then dedup r else a :: dedup r) ↔ _
        cases hany : (dedup r).any (fun C' => decide (C' = a))
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih C]
        · simp only [↓reduceIte, List.mem_cons, ih C]
          rw [List.any_eq_true] at hany; obtain ⟨C', hC', heq⟩ := hany
          have ha_in : a ∈ r := (ih a).mp (by rw [← of_decide_eq_true heq]; exact hC')
          constructor
          · exact Or.inr
          · rintro (rfl | hr); exact ha_in; exact hr
    have hdedup_nd : ∀ ls : List (Subset n), (dedup ls).Nodup := by
      intro ls; induction ls with
      | nil => exact List.nodup_nil
      | cons a r ih =>
        simp only [dedup, List.foldr_cons]
        change (if (dedup r).any (fun C' => decide (C' = a)) then dedup r else a :: dedup r).Nodup
        cases hany : (dedup r).any (fun C' => decide (C' = a))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine List.nodup_cons.mpr ⟨fun hm => ?_, ih⟩
          have ht : (dedup r).any (fun C' => decide (C' = a)) = true := by
            rw [List.any_eq_true]; exact ⟨a, hm, by simp⟩
          rw [hany] at ht; exact Bool.noConfusion ht
        · exact ih
    have hCs_iff : ∀ C : Subset n, C ∈ Cs ↔ ∃ x : Fin n, E x = true ∧ cls x = C := by
      intro C; unfold Cs; rw [hdedup_mem, List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, (List.mem_filter.mp hx).2, rfl⟩
      · rintro ⟨x, hxE, rfl⟩; exact ⟨x, List.mem_filter.mpr ⟨List.mem_finRange x, hxE⟩, rfl⟩
    have hCs_props : ∀ C ∈ Cs, sub C E ∧ 1 ≤ card C ∧ D.rk C = 1 := by
      intro C hC; obtain ⟨x, hxE, rfl⟩ := (hCs_iff C).mp hC
      refine ⟨hcls_subE x, ?_, hcls_rk1 x hxE⟩
      have h1 : sub (sing x) (cls x) := fun z hz => by rw [of_decide_eq_true hz]; exact hcls_self x hxE
      have := card_mono h1; rw [card_sing] at this; exact this
    have hCs_disj : ∀ C1 ∈ Cs, ∀ C2 ∈ Cs, C1 ≠ C2 → inter C1 C2 = emptySet := by
      intro C1 h1 C2 h2 hne
      obtain ⟨x, hxE, rfl⟩ := (hCs_iff C1).mp h1
      obtain ⟨y, hyE, rfl⟩ := (hCs_iff C2).mp h2
      rcases hcls_eq_or_disj x y hxE hyE with heq | hdisj
      · exact absurd heq hne
      · exact hdisj
    have hCs_cov : ∀ x : Fin n, E x = true → ∃ C ∈ Cs, C x = true := fun x hxE =>
      ⟨cls x, (hCs_iff (cls x)).mpr ⟨x, hxE, rfl⟩, hcls_self x hxE⟩
    have hCs_rk1_iff : ∀ A : Subset n, sub A E → (D.rk A ≤ 1 ↔ A = emptySet ∨ ∃ C ∈ Cs, sub A C) := by
      intro A hAE
      constructor
      · intro hle1
        by_cases hA0 : A = emptySet
        · exact Or.inl hA0
        · right
          have hpos : 0 < card A := by
            rcases Nat.eq_zero_or_pos (card A) with hc0 | hcp; exact absurd (card_eq_zero_iff.mp hc0) hA0; exact hcp
          obtain ⟨x, hxA, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
          refine ⟨cls x, (hCs_iff (cls x)).mpr ⟨x, hAE x hxA, rfl⟩, fun y hyA => ?_⟩
          unfold cls; rw [hAE y hyA, Bool.true_and]; apply decide_eq_true
          have hsub : sub (union (sing x) (sing y)) A := fun z hz => by
            unfold union sing at hz; exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by rw [of_decide_eq_true h]; exact hxA) (fun h => by rw [of_decide_eq_true h]; exact hyA)
          have hle := D.rk_mono _ _ hsub
          have hge := D.rk_mono (sing x) (union (sing x) (sing y)) (sub_union_left _ _)
          rw [hD_sing x (hAE x hxA)] at hge; omega
      · rintro (rfl | ⟨C, hC, hAC⟩)
        · rw [rk_empty]; exact Nat.zero_le 1
        · have := D.rk_mono A C hAC; have := (hCs_props C hC).2.2; omega
    have hCs_len2 : 2 ≤ Cs.length := Classical.byContradiction fun hlt => by
      have hcases : Cs = [] ∨ ∃ C, Cs = [C] := by
        cases h : Cs with
        | nil => exact Or.inl rfl
        | cons C r =>
          cases r with
          | nil => exact Or.inr ⟨C, rfl⟩
          | cons _ _ => rw [h] at hlt; simp at hlt
      rcases hcases with h0 | ⟨C, h1⟩
      · have hEpos : 0 < card E := by omega
        obtain ⟨x, hxE, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := E) (by rw [card_empty]; omega)
        obtain ⟨C, hC, _⟩ := hCs_cov x hxE; rw [h0] at hC; exact List.not_mem_nil hC
      · have hEC : sub E C := fun x hxE => by
          obtain ⟨C', hC', hxC'⟩ := hCs_cov x hxE; rw [h1, List.mem_singleton] at hC'; subst hC'; exact hxC'
        have hDE : D.rk E ≤ 1 := (hCs_rk1_iff E (sub_refl E)).mpr (Or.inr ⟨C, by rw [h1]; exact List.mem_cons_self, hEC⟩)
        have hDrkE : D.rk E = 2 := by
          rw [← hD_rank]; unfold FinMatroid.rank; dsimp only [D]; rw [restrictSub_rk, restrictSub_rk]; congr 1; apply subset_ext; intro z; unfold inter fullSet; cases E z <;> rfl
        omega
    exact ⟨Cs, hdedup_nd _, hCs_len2, hCs_props, hCs_disj, hCs_cov, hCs_rk1_iff⟩
  obtain ⟨Cs, hCs_nd, hCs_len2, hCs_props, hCs_disj, hCs_cov, hCs_rk1⟩ := hpart_exists
  -- Sum of class sizes = card E = m = d + 2!
  have hCs_sum : sumNat (Cs.map card) = m := by
    have haux : ∀ ls : List (Subset n), ls.Nodup →
        (∀ C ∈ ls, sub C E) → (∀ C1 ∈ ls, ∀ C2 ∈ ls, C1 ≠ C2 → inter C1 C2 = emptySet) →
        card (fun x => ls.any (fun C => C x)) = sumNat (ls.map card) := by
      intro ls hnd hsub hdisj; induction ls with
      | nil => change card emptySet = 0; exact card_empty
      | cons C r ihr =>
        have ⟨hnC, hndr⟩ := List.nodup_cons.mp hnd
        have hu : (fun x => (C :: r).any (fun X => X x)) = union C (fun x => r.any (fun X => X x)) := by
          apply subset_ext; intro x; simp [List.any_cons, union]
        have hi : inter C (fun x => r.any (fun X => X x)) = emptySet := by
          apply subset_ext; intro x; unfold inter emptySet
          cases h1 : C x
          · simp
          · cases h2 : r.any (fun X => X x)
            · simp [h2]
            · exfalso
              rw [List.any_eq_true] at h2; obtain ⟨C2, hC2r, hC2x⟩ := h2
              have hne : C ≠ C2 := fun h => hnC (by rw [h]; exact hC2r)
              have hd := congrFun (hdisj C List.mem_cons_self C2 (List.mem_cons_of_mem C hC2r) hne) x
              unfold inter emptySet at hd; rw [h1, hC2x] at hd; exact Bool.noConfusion hd
        have hcu := card_union_add_card_inter C (fun x => r.any (fun X => X x))
        rw [← hu, hi, card_empty] at hcu
        rw [List.map_cons, sumNat_cons, ← ihr hndr (fun X hX => hsub X (List.mem_cons_of_mem C hX))
          (fun X1 h1 X2 h2 => hdisj X1 (List.mem_cons_of_mem C h1) X2 (List.mem_cons_of_mem C h2))]; omega
    have hEeq : (fun x => Cs.any (fun C => C x)) = E := by
      apply subset_ext; intro x
      cases hEx : E x
      · rw [List.any_eq_false]; intro C hC
        cases hCx : C x
        · simp
        · exfalso; have := (hCs_props C hC).1 x hCx; rw [hEx] at this; exact Bool.noConfusion this
      · rw [List.any_eq_true]; exact hCs_cov x hEx
    have := haux Cs hCs_nd (fun C hC => (hCs_props C hC).1) hCs_disj
    rw [hEeq, hEcard] at this; exact this.symm
  -- Step 1: Compute diff2 (K.hCoeff) j = (j=0) - ∑_{C ∈ Cs} (j = m - card C) + (k - 1)*(j = m)!
  have hK_diff2 : ∀ j : Nat, diff2 K.hCoeff j =
      (if j = 0 then 1 else 0) - sumInt (Cs.map (fun C => if j = m - card C then 1 else 0)) +
      (if j = m then ((Cs.length - 1 : Nat) : Int) else 0) := by
    intro j
    have hKf_zero : ∀ i, d < i → (K.fCoeff i : Int) = 0 := by
      intro i hi; unfold FinMatroid.fCoeff
      have hz : ∀ l : List (Subset n), l.countP (fun I => K.isIndep I && decide (card I = i)) = 0 := by
        intro l; induction l with | nil => rfl | cons I r ihr =>
          rw [List.countP_cons, ihr]; cases h : K.isIndep I && decide (card I = i); simp
          exfalso; have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
          have := (isIndep_iff K I).mp h1; have := rk_le_rank K I; have := of_decide_eq_true h2; omega
      rw [hz (allSubsets n)]; rfl
    have hD2 : diff2 K.hCoeff j = hTransform m (fun i => (K.fCoeff i : Int)) j := by
      have heq : diff2 K.hCoeff j = diff2 (hTransform d (fun i => (K.fCoeff i : Int))) j := by
        change diff2 K.hCoeff j = diff2 (hTransform K.rank (fun i => (K.fCoeff i : Int))) j
        cases j with
        | zero => change K.hCoeff 0 = hTransform K.rank (fun i => (K.fCoeff i : Int)) 0; exact hCoeff_eq_hTransform K 0
        | succ j1 =>
          cases j1 with
          | zero =>
            change K.hCoeff 1 - 2 * K.hCoeff 0 = hTransform K.rank _ 1 - 2 * hTransform K.rank _ 0
            rw [hCoeff_eq_hTransform, hCoeff_eq_hTransform]
          | succ k =>
            change K.hCoeff (k + 2) - 2 * K.hCoeff (k + 1) + K.hCoeff k =
              hTransform K.rank _ (k + 2) - 2 * hTransform K.rank _ (k + 1) + hTransform K.rank _ k
            rw [hCoeff_eq_hTransform, hCoeff_eq_hTransform, hCoeff_eq_hTransform]
      rw [heq, ← hTransform_rank_add_two d _ hKf_zero j]
    rw [hD2]
    -- Exact formula for K.fCoeff i for ALL i : Nat!
    have hKf_exact : ∀ i : Nat, (K.fCoeff i : Int) =
        (binom m i : Int) - sumInt (Cs.map (fun C => if m - card C ≤ i then (binom (card C) (i - (m - card C)) : Int) else 0)) +
        (if i = m then ((Cs.length - 1 : Nat) : Int) else 0) := by
      intro i
      -- Helper: number of t-subsets of S is binom (card S) t
      have hcnt : ∀ (m0 : Nat) (S : Subset m0) (t : Nat),
          (allSubsets m0).countP (fun A => decide (sub A S) && decide (card A = t)) = binom (card S) t := by
        intro m0; induction m0 with
        | zero =>
          intro S t; have hS0 : card S = 0 := rfl; rw [hS0]
          cases t with
          | zero =>
            change (if decide (sub (fun i => i.elim0) S) && decide (card (fun i => i.elim0) = 0) then 1 else 0) = 1
            have h1 : sub (fun i : Fin 0 => i.elim0) S := fun i => i.elim0
            have h2 : card (fun i : Fin 0 => i.elim0) = 0 := rfl
            simp [h1, h2]
          | succ t' =>
            change (if decide (sub (fun i => i.elim0) S) && decide (card (fun i => i.elim0) = t' + 1) then 1 else 0) = 0
            have h2 : card (fun i : Fin 0 => i.elim0) = 0 := rfl
            simp [h2]
        | succ m0 ihm0 =>
          intro S t
          let S' : Subset m0 := fun x => S x.succ
          have hall : allSubsets (m0 + 1) = (allSubsets m0).map (consSubset false) ++ (allSubsets m0).map (consSubset true) := rfl
          rw [hall, List.countP_append, List.countP_map, List.countP_map]
          have hcardS : card S = (if S 0 then 1 else 0) + card S' := by
            have hSeq : card S = card (consSubset (S 0) S') := congrArg card (by
              apply subset_ext; intro x; cases x using Fin.cases with | zero => rfl | succ y => rfl)
            rw [hSeq, card_consSubset]
          have hsub_f : ∀ A : Subset m0, sub (consSubset false A) S ↔ sub A S' := by
            intro A; constructor
            · intro h x hx; exact h x.succ hx
            · intro h x hx; cases x using Fin.cases with | zero => exact Bool.noConfusion hx | succ y => exact h y hx
          have hsub_t : ∀ A : Subset m0, sub (consSubset true A) S ↔ (S 0 = true ∧ sub A S') := by
            intro A; constructor
            · intro h; exact ⟨h 0 rfl, fun x hx => h x.succ hx⟩
            · rintro ⟨h0, h⟩ x hx; cases x using Fin.cases with | zero => exact h0 | succ y => exact h y hx
          have hf_eq : (allSubsets m0).countP ((fun A => decide (sub A S) && decide (card A = t)) ∘ consSubset false) = binom (card S') t := by
            rw [← ihm0 S' t]
            have aux1 : ∀ l : List (Subset m0),
                l.countP ((fun A => decide (sub A S) && decide (card A = t)) ∘ consSubset false) =
                l.countP (fun A => decide (sub A S') && decide (card A = t)) := by
              intro l; induction l with
              | nil => rfl
              | cons A r ihr =>
                rw [List.countP_cons, List.countP_cons, ihr]; dsimp only [Function.comp]
                simp only [card_consSubset, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                by_cases h : sub A S'; simp [h, (hsub_f A).mpr h]; simp [h, mt (hsub_f A).mp h]
            exact aux1 (allSubsets m0)
          rw [hf_eq]
          cases hS0 : S 0
          · have h0 : (allSubsets m0).countP ((fun A => decide (sub A S) && decide (card A = t)) ∘ consSubset true) = 0 := by
              have aux1 : ∀ l : List (Subset m0), l.countP ((fun A => decide (sub A S) && decide (card A = t)) ∘ consSubset true) = 0 := by
                intro l; induction l with
                | nil => rfl
                | cons A r ihr =>
                  rw [List.countP_cons, ihr]; dsimp only [Function.comp]
                  have hns : ¬ sub (consSubset true A) S := fun h => by have := (hsub_t A).mp h |>.1; rw [hS0] at this; exact Bool.noConfusion this
                  simp [hns]
              exact aux1 (allSubsets m0)
            rw [h0, hcardS, hS0]; simp
          · cases t with
            | zero =>
              have h0 : (allSubsets m0).countP ((fun A => decide (sub A S) && decide (card A = 0)) ∘ consSubset true) = 0 := by
                have aux1 : ∀ l : List (Subset m0), l.countP ((fun A => decide (sub A S) && decide (card A = 0)) ∘ consSubset true) = 0 := by
                  intro l; induction l with | nil => rfl | cons A r ihr => rw [List.countP_cons, ihr]; dsimp only [Function.comp]; simp only [card_consSubset, ↓reduceIte]; simp
                exact aux1 (allSubsets m0)
              rw [h0, hcardS, hS0]; simp [binom]
            | succ t' =>
              have ht_eq : (allSubsets m0).countP ((fun A => decide (sub A S) && decide (card A = t' + 1)) ∘ consSubset true) = binom (card S') t' := by
                rw [← ihm0 S' t']
                have aux1 : ∀ l : List (Subset m0),
                    l.countP ((fun A => decide (sub A S) && decide (card A = t' + 1)) ∘ consSubset true) =
                    l.countP (fun A => decide (sub A S') && decide (card A = t')) := by
                  intro l; induction l with
                  | nil => rfl
                  | cons A r ihr =>
                    rw [List.countP_cons, List.countP_cons, ihr]; dsimp only [Function.comp]
                    simp only [card_consSubset, ↓reduceIte, Nat.add_comm 1 (card A), Nat.add_right_cancel_iff]
                    by_cases h : sub A S'
                    · simp [h, (hsub_t A).mpr ⟨hS0, h⟩]
                    · have hnt : ¬ sub (consSubset true A) S := fun h' => h ((hsub_t A).mp h').2; simp [h, hnt]
                exact aux1 (allSubsets m0)
              rw [ht_eq, hcardS, hS0]; simp only [↓reduceIte, Nat.add_comm 1 (card S')]; change binom (card S') (t' + 1) + binom (card S') t' = binom (card S' + 1) (t' + 1); simp [binom]; omega
      -- Helper: binom c (m - i) = if m - c ≤ i then binom c (i - (m - c)) else 0 (by symmetry binom c k = binom c (c - k))!
      have hbinom_symm : ∀ (c k : Nat), k ≤ c → binom c k = binom c (c - k) := by
        intro c; induction c with
        | zero => intro k hk; have := Nat.eq_zero_of_le_zero hk; subst this; rfl
        | succ c ihc =>
          intro k hk
          cases k with
          | zero => simp [binom, binom_self]
          | succ k' =>
            by_cases hke : k' + 1 = c + 1
            · rw [hke, Nat.sub_self, binom_self]; rfl
            · have hle1 : k' ≤ c := by omega
              have hle2 : k' + 1 ≤ c := by omega
              have hsub : c + 1 - (k' + 1) = (c - (k' + 1)) + 1 := by omega
              rw [hsub]; unfold binom
              rw [ihc k' hle1, ihc (k' + 1) hle2, show c - k' = c - (k' + 1) + 1 by omega]; omega
      by_cases hi_gt : m < i
      · rw [hKf_zero i (by omega), binom_eq_zero_of_lt hi_gt]
        simp only [show i ≠ m by omega, ↓reduceIte, ofNat_zero, Int.add_zero]
        have hz : ∀ ls : List (Subset n), (∀ C ∈ ls, card C ≤ m) →
            sumInt (ls.map (fun C => if m - card C ≤ i then (binom (card C) (i - (m - card C)) : Int) else 0)) = 0 := by
          intro ls hls; induction ls with
          | nil => rfl
          | cons C r ihr =>
            rw [List.map_cons, sumInt_cons, ihr (fun X hX => hls X (List.mem_cons_of_mem C hX))]
            have hCm := hls C List.mem_cons_self
            simp only [show m - card C ≤ i by omega, ↓reduceIte, binom_eq_zero_of_lt (show card C < i - (m - card C) by omega)]; rfl
        rw [hz Cs (fun C hC => by have := card_mono (hCs_props C hC).1; omega)]; rfl
      · by_cases hi_m : i = m
        · subst hi_m
          rw [hKf_zero m (by omega), binom_self]
          have hsum1 : ∀ ls : List (Subset n), (∀ C ∈ ls, card C ≤ m) →
              sumInt (ls.map (fun C => if m - card C ≤ m then (binom (card C) (m - (m - card C)) : Int) else 0)) = (ls.length : Int) := by
            intro ls hls; induction ls with
            | nil => rfl
            | cons C r ihr =>
              rw [List.map_cons, sumInt_cons, List.length_cons, ofNat_add, ihr (fun X hX => hls X (List.mem_cons_of_mem C hX))]
              have hCm := hls C List.mem_cons_self
              simp only [show m - card C ≤ m by omega, ↓reduceIte, show m - (m - card C) = card C by omega, binom_self]; omega
          rw [hsum1 Cs (fun C hC => by have := card_mono (hCs_props C hC).1; omega)]
          simp only [↓reduceIte]; omega
        · by_cases hi_d1 : i = d + 1
          · subst hi_d1
            rw [hKf_zero (d + 1) (by omega)]
            have hbm : binom m (d + 1) = m := by
              have h1 := hbinom_symm m (d + 1) (by omega)
              rw [h1, show m - (d + 1) = 1 by omega]; exact binom_one_right m
            have hsum_c : ∀ ls : List (Subset n), (∀ C ∈ ls, 1 ≤ card C ∧ card C ≤ m) →
                sumInt (ls.map (fun C => if m - card C ≤ d + 1 then (binom (card C) (d + 1 - (m - card C)) : Int) else 0)) =
                (sumNat (ls.map card) : Int) := by
              intro ls hls; induction ls with
              | nil => rfl
              | cons C r ihr =>
                rw [List.map_cons, sumInt_cons, List.map_cons, sumNat_cons, ofNat_add,
                    ihr (fun X hX => hls X (List.mem_cons_of_mem C hX))]
                have ⟨h1, h2⟩ := hls C List.mem_cons_self
                simp only [show m - card C ≤ d + 1 by omega, ↓reduceIte]
                have hbc : binom (card C) (d + 1 - (m - card C)) = card C := by
                  have := hbinom_symm (card C) (d + 1 - (m - card C)) (by omega)
                  rw [this, show card C - (d + 1 - (m - card C)) = 1 by omega]; exact binom_one_right (card C)
                rw [hbc]
            rw [hbm, hsum_c Cs (fun C hC => ⟨(hCs_props C hC).2.1, by have := card_mono (hCs_props C hC).1; omega⟩), hCs_sum]
            simp only [show d + 1 ≠ m by omega, ↓reduceIte]; omega
          · -- Main range i ≤ d: m - i ≥ 2, so A ⊆ E with |A| = m - i is nonempty and lies in AT MOST ONE C ∈ Cs!
            have hi_le_d : i ≤ d := by omega
            simp only [show i ≠ m by omega, ↓reduceIte, Int.add_zero]
            -- Bijection between K.isIndep I ∧ card I = i and sub A E ∧ card A = m - i ∧ D.rk A = 2 via A = sdiff E I!
            have hK_eq_A : K.fCoeff i = (allSubsets n).countP (fun A => decide (sub A E) && decide (card A = m - i) && decide (D.rk A = 2)) := by
              unfold FinMatroid.fCoeff; rw [countP_eq_length_filter, countP_eq_length_filter]
              apply length_eq_of_nodup_bij (nodup_filter (allSubsets_nodup n) _) (nodup_filter (allSubsets_nodup n) _)
                (fun I => sdiff E I) (fun A => sdiff E A)
              · intro I hI
                have ⟨hIind, hIc_b⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hI).2
                have hIc := of_decide_eq_true hIc_b
                have hIE : sub I E := fun z hz => by
                  cases hEz : E z
                  · exfalso; have hl := hEout z hEz
                    have hsubz : sub (sing z) I := fun w hw => by unfold sing at hw; rw [of_decide_eq_true hw]; exact hz
                    have h1 := (isIndep_iff K _).mp (indep_subset K hIind hsubz)
                    rw [card_sing] at h1; unfold IsLoop at hl; omega
                  · rfl
                have hsd_sd : sdiff E (sdiff E I) = I := by
                  apply subset_ext; intro z; unfold sdiff; cases hIz : I z
                  · cases E z <;> rfl
                  · simp [hIE z hIz]
                have hAsub : sub (sdiff E I) E := fun z hz => ((Bool.and_eq_true _ _).mp hz).1
                have hD2 := (hK_indep_iff_D2 (sdiff E I) hAsub).mp (by rw [hsd_sd]; exact hIind)
                have hcu : card (sdiff E I) + card I = m := by
                  have hu : union (sdiff E I) I = E := by apply subset_ext; intro z; unfold union sdiff; cases hIz : I z; cases E z <;> rfl; simp [hIE z hIz]
                  have hi0 : inter (sdiff E I) I = emptySet := by apply subset_ext; intro z; unfold inter sdiff emptySet; cases E z <;> cases I z <;> rfl
                  have := card_union_add_card_inter (sdiff E I) I; rw [hu, hi0, card_empty, hEcard] at this; omega
                exact List.mem_filter.mpr ⟨mem_allSubsets _, by simp [hAsub, show card (sdiff E I) = m - i by omega, hD2]⟩
              · intro A hA
                have ⟨h12, hD2_b⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hA).2
                have ⟨hAE_b, hAc_b⟩ := (Bool.and_eq_true _ _).mp h12
                have hAE := of_decide_eq_true hAE_b
                have hAc := of_decide_eq_true hAc_b
                have hIind := (hK_indep_iff_D2 A hAE).mpr (of_decide_eq_true hD2_b)
                have hcu : card (sdiff E A) + card A = m := by
                  have hu : union (sdiff E A) A = E := by apply subset_ext; intro z; unfold union sdiff; cases hAz : A z; cases E z <;> rfl; simp [hAE z hAz]
                  have hi0 : inter (sdiff E A) A = emptySet := by apply subset_ext; intro z; unfold inter sdiff emptySet; cases E z <;> cases A z <;> rfl
                  have := card_union_add_card_inter (sdiff E A) A; rw [hu, hi0, card_empty, hEcard] at this; omega
                exact List.mem_filter.mpr ⟨mem_allSubsets _, by simp [hIind, show card (sdiff E A) = i by omega]⟩
              · intro I hI
                have hIind := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hI).2).1
                have hIE : sub I E := fun z hz => by
                  cases hEz : E z
                  · exfalso; have hl := hEout z hEz
                    have hsubz : sub (sing z) I := fun w hw => by unfold sing at hw; rw [of_decide_eq_true hw]; exact hz
                    have h1 := (isIndep_iff K _).mp (indep_subset K hIind hsubz)
                    rw [card_sing] at h1; unfold IsLoop at hl; omega
                  · rfl
                apply subset_ext; intro z; unfold sdiff; cases hIz : I z; cases E z <;> rfl; simp [hIE z hIz]
              · intro A hA
                have hAE := of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hA).2).1).1
                apply subset_ext; intro z; unfold sdiff; cases hAz : A z; cases E z <;> rfl; simp [hAE z hAz]
            -- Split all (m - i)-subsets of E into D.rk A = 2 and D.rk A ≤ 1 (= ⊔_{C ∈ Cs} (m-i)-subsets of C)!
            have htot : (allSubsets n).countP (fun A => decide (sub A E) && decide (card A = m - i)) =
                (allSubsets n).countP (fun A => decide (sub A E) && decide (card A = m - i) && decide (D.rk A = 2)) +
                (allSubsets n).countP (fun A => decide (sub A E) && decide (card A = m - i) && decide (D.rk A ≤ 1)) := by
              have aux : ∀ l : List (Subset n),
                  l.countP (fun A => decide (sub A E) && decide (card A = m - i)) =
                  l.countP (fun A => decide (sub A E) && decide (card A = m - i) && decide (D.rk A = 2)) +
                  l.countP (fun A => decide (sub A E) && decide (card A = m - i) && decide (D.rk A ≤ 1)) := by
                intro l; induction l with
                | nil => rfl
                | cons A r ihr =>
                  rw [List.countP_cons, List.countP_cons, List.countP_cons, ihr]
                  have hle2 : D.rk A ≤ 2 := by rw [← hD_rank]; exact rk_le_rank D A
                  cases h : decide (sub A E) && decide (card A = m - i)
                  · simp
                  · by_cases hr2 : D.rk A = 2
                    · simp [hr2]; omega
                    · simp [hr2, show D.rk A ≤ 1 by omega]; omega
              exact aux (allSubsets n)
            have hle1_sum : ((allSubsets n).countP (fun A => decide (sub A E) && decide (card A = m - i) && decide (D.rk A ≤ 1)) : Int) =
                sumInt (Cs.map (fun C => (binom (card C) (m - i) : Int))) := by
              have hpartC : (allSubsets n).countP (fun A => decide (sub A E) && decide (card A = m - i) && decide (D.rk A ≤ 1)) =
                  sumNat (Cs.map (fun C => (allSubsets n).countP (fun A => decide (sub A C) && decide (card A = m - i)))) := by
                apply countP_eq_sumNat_of_partition (allSubsets n) Cs hCs_nd
                  (fun A => decide (sub A E) && decide (card A = m - i) && decide (D.rk A ≤ 1))
                  (fun C A => decide (sub A C) && decide (card A = m - i))
                · intro A _ hA
                  have ⟨h12, hle1_b⟩ := (Bool.and_eq_true _ _).mp hA
                  have ⟨hAE_b, hAc_b⟩ := (Bool.and_eq_true _ _).mp h12
                  have hAE := of_decide_eq_true hAE_b
                  have hAc := of_decide_eq_true hAc_b
                  have hAne : A ≠ emptySet := fun h => by rw [h, card_empty] at hAc; omega
                  rcases (hCs_rk1 A hAE).mp (of_decide_eq_true hle1_b) with h0 | ⟨C, hCm, hAC⟩
                  · exact absurd h0 hAne
                  · refine ⟨C, hCm, by simp [hAC, hAc], fun C' hC'm h' => ?_⟩
                    have hAC' := of_decide_eq_true ((Bool.and_eq_true _ _).mp h').1
                    exact Classical.byContradiction fun hne => by
                      obtain ⟨x, hxA, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
                      have hd := congrFun (hCs_disj C' hC'm C hCm hne) x
                      unfold inter emptySet at hd; rw [hAC' x hxA, hAC x hxA] at hd; exact Bool.noConfusion hd
                · intro C hCm A _ hCA
                  have ⟨hAC_b, hAc_b⟩ := (Bool.and_eq_true _ _).mp hCA
                  have hAC := of_decide_eq_true hAC_b
                  have hAE := sub_trans hAC (hCs_props C hCm).1
                  have hle1 := (hCs_rk1 A hAE).mpr (Or.inr ⟨C, hCm, hAC⟩)
                  simp [hAE, of_decide_eq_true hAc_b, hle1]
              rw [hpartC]
              have aux : ∀ ls : List (Subset n),
                  (sumNat (ls.map (fun C => (allSubsets n).countP (fun A => decide (sub A C) && decide (card A = m - i)))) : Int) =
                  sumInt (ls.map (fun C => (binom (card C) (m - i) : Int))) := by
                intro ls; induction ls with
                | nil => rfl
                | cons C r ihr => rw [List.map_cons, sumNat_cons, ofNat_add, List.map_cons, sumInt_cons, hcnt n C (m - i), ihr]
              exact aux Cs
            have htot_eq : (allSubsets n).countP (fun A => decide (sub A E) && decide (card A = m - i)) = binom m i := by
              rw [hcnt n E (m - i), hEcard, hbinom_symm m (m - i) (by omega), show m - (m - i) = i by omega]
            have hsum_symm : sumInt (Cs.map (fun C => (binom (card C) (m - i) : Int))) =
                sumInt (Cs.map (fun C => if m - card C ≤ i then (binom (card C) (i - (m - card C)) : Int) else 0)) := by
              apply sumInt_map_congr; intro C hC
              have hCm : card C ≤ m := by have := card_mono (hCs_props C hC).1; omega
              by_cases hle : m - card C ≤ i
              · simp only [hle, ↓reduceIte]
                have := hbinom_symm (card C) (m - i) (by omega)
                rw [this, show card C - (m - i) = i - (m - card C) by omega]
              · simp only [hle, ↓reduceIte]
                rw [binom_eq_zero_of_lt (by omega)]; rfl
            rw [hK_eq_A]; omega
    -- Apply hTransform m to hKf_exact!
    have htr_eq : hTransform m (fun i => (K.fCoeff i : Int)) j =
        hTransform m (fun i => (binom m i : Int)) j -
        sumInt (Cs.map (fun C => hTransform m (fun i => if m - card C ≤ i then (binom (card C) (i - (m - card C)) : Int) else 0) j)) +
        hTransform m (fun i => if i = m then ((Cs.length - 1 : Nat) : Int) else 0) j := by
      have h1 : hTransform m (fun i => (K.fCoeff i : Int)) j =
          hTransform m (fun i =>
            ((binom m i : Int) +
              sumInt (Cs.map (fun C => -(if m - card C ≤ i then (binom (card C) (i - (m - card C)) : Int) else 0)))) +
            (if i = m then ((Cs.length - 1 : Nat) : Int) else 0)) j := by
        apply hTransform_congr; intro i
        have hneg : ∀ ls : List (Subset n),
            sumInt (ls.map (fun C => -(if m - card C ≤ i then (binom (card C) (i - (m - card C)) : Int) else 0))) =
            -sumInt (ls.map (fun C => if m - card C ≤ i then (binom (card C) (i - (m - card C)) : Int) else 0)) := by
          intro ls; induction ls with | nil => rfl | cons C r ihr => rw [List.map_cons, sumInt_cons, List.map_cons, sumInt_cons, ihr]; omega
        rw [hneg Cs, hKf_exact i]; omega
      rw [h1, hTransform_add, hTransform_add, hTransform_sum]
      have hneg2 : ∀ ls : List (Subset n),
          sumInt (ls.map (fun C => hTransform m (fun i => -(if m - card C ≤ i then (binom (card C) (i - (m - card C)) : Int) else 0)) j)) =
          -sumInt (ls.map (fun C => hTransform m (fun i => if m - card C ≤ i then (binom (card C) (i - (m - card C)) : Int) else 0) j)) := by
        intro ls; induction ls with
        | nil => rfl
        | cons C r ihr =>
          rw [List.map_cons, sumInt_cons, List.map_cons, sumInt_cons, ihr]
          have htr_neg : hTransform m (fun i => -(if m - card C ≤ i then (binom (card C) (i - (m - card C)) : Int) else 0)) j =
              -hTransform m (fun i => if m - card C ≤ i then (binom (card C) (i - (m - card C)) : Int) else 0) j :=
            hTransform_neg_fn m _ j
          rw [htr_neg]; omega
      rw [hneg2 Cs]; omega
    rw [htr_eq, hTransform_binom m j]
    have htr_Cs : sumInt (Cs.map (fun C => hTransform m (fun i => if m - card C ≤ i then (binom (card C) (i - (m - card C)) : Int) else 0) j)) =
        sumInt (Cs.map (fun C => if j = m - card C then 1 else 0)) := by
      apply sumInt_map_congr; intro C hC
      have hCm : card C ≤ m := by have := card_mono (hCs_props C hC).1; omega
      rw [hTransform_shift m (m - card C) (by omega) (fun t => (binom (card C) t : Int)) j,
          show m - (m - card C) = card C by omega, hTransform_binom (card C) (j - (m - card C))]
      by_cases hjeq : j = m - card C
      · subst hjeq; simp
      · by_cases hle : m - card C ≤ j
        · simp [hle, hjeq, show j - (m - card C) ≠ 0 by omega]
        · simp [hle, hjeq]
    have htr_top : hTransform m (fun i => if i = m then ((Cs.length - 1 : Nat) : Int) else 0) j =
        if j = m then ((Cs.length - 1 : Nat) : Int) else 0 :=
      hTransform_delta_top m ((Cs.length - 1 : Nat) : Int) j
    rw [htr_Cs, htr_top]
  -- Step 2: Build explicit staircase ideal L := staircaseStrips m 0 (Cs.map card) and verify IsPureOrderIdeal d L and diff2!
  let ns := Cs.map card
  let L := staircaseStrips m 0 ns
  have hns_pos : ∀ x ∈ ns, 1 ≤ x := fun x hx => by
    unfold ns at hx; rw [List.mem_map] at hx; obtain ⟨C, hC, rfl⟩ := hx; exact (hCs_props C hC).2.1
  have hns_len : 2 ≤ ns.length := by unfold ns; rw [List.length_map]; exact hCs_len2
  have hns_sum : sumNat ns = m := hCs_sum
  -- Prove structural properties of staircaseStrips m s ws for any s and ws with s + sumNat ws = m, ∀ x ∈ ws, 1 ≤ x, 2 ≤ ws.length!
  have hstair_props : ∀ (ws : List Nat) (s : Nat),
      2 ≤ ws.length → (∀ x ∈ ws, 1 ≤ x) → s + sumNat ws = m →
      let Ls := staircaseStrips m s ws
      Ls.Nodup ∧
      (∀ u ∈ Ls, s ≤ u ⟨0, by decide⟩ ∧ u ⟨0, by decide⟩ + u ⟨1, by decide⟩ ≤ d ∧
        ∃ v ∈ Ls, monoDeg v = d ∧ monoDivides u v) ∧
      (∀ u ∈ Ls, ∀ v : Monomial 2, monoDivides v u → s ≤ v ⟨0, by decide⟩ → v ∈ Ls) ∧
      (∀ j : Nat, diff2 (fun k => (layerCount Ls k : Int)) j =
        (if j = s then 1 else 0) - sumInt (ws.map (fun w => if j = m - w then 1 else 0)) +
        (if j = m then ((ws.length - 1 : Nat) : Int) else 0)) := by
    intro ws
    induction ws with
    | nil => intro s hlen; simp at hlen
    | cons n1 r ih =>
      intro s hlen hpos hsum
      cases r with
      | nil => simp at hlen
      | cons n2 rest =>
        intro Ls
        have hn1 : 1 ≤ n1 := hpos n1 List.mem_cons_self
        have hn2 : 1 ≤ n2 := hpos n2 (List.mem_cons_of_mem n1 List.mem_cons_self)
        let s' := s + n1
        let strip : List (Monomial 2) := ((List.range s').filter (fun a => decide (s ≤ a))).flatMap (fun a =>
          (List.range (m - s')).map (fun b => fun idx : Fin 2 => if idx.val = 0 then a else b))
        have hLs_eq : Ls = strip ++ staircaseStrips m s' (n2 :: rest) := rfl
        have hdeg2 : ∀ u : Monomial 2, monoDeg u = u ⟨0, by decide⟩ + u ⟨1, by decide⟩ := by
          intro u; simp [monoDeg_eq_sumNat, List.finRange_succ, sumNat_cons, sumNat_nil]
        have hmem_strip : ∀ u : Monomial 2, u ∈ strip ↔ s ≤ u ⟨0, by decide⟩ ∧ u ⟨0, by decide⟩ < s' ∧ u ⟨1, by decide⟩ < m - s' := by
          intro u; unfold strip; rw [List.mem_flatMap]
          constructor
          · rintro ⟨a, ha, hm⟩
            have ⟨ha1, ha2⟩ := List.mem_filter.mp ha
            rw [List.mem_map] at hm; obtain ⟨b, hb, rfl⟩ := hm
            exact ⟨of_decide_eq_true ha2, List.mem_range.mp ha1, List.mem_range.mp hb⟩
          · rintro ⟨h1, h2, h3⟩
            refine ⟨u ⟨0, by decide⟩, List.mem_filter.mpr ⟨List.mem_range.mpr h2, decide_eq_true h1⟩, ?_⟩
            rw [List.mem_map]; refine ⟨u ⟨1, by decide⟩, List.mem_range.mpr h3, ?_⟩
            funext ⟨idx, hidx⟩
            have hc : idx = 0 ∨ idx = 1 := by omega
            rcases hc with rfl | rfl <;> rfl
        have hnd_strip : strip.Nodup := by
          unfold strip
          have aux : ∀ as : List Nat, as.Nodup →
              (as.flatMap (fun a => (List.range (m - s')).map (fun b => fun idx : Fin 2 => if idx.val = 0 then a else b))).Nodup := by
            intro as has; induction as with
            | nil => exact List.nodup_nil
            | cons a ar iha =>
              have ⟨hna, hndr⟩ := List.nodup_cons.mp has
              rw [List.flatMap_cons, List.nodup_append]
              refine ⟨nodup_map_of_inj_on List.nodup_range (fun b1 _ b2 _ h => by have := congrFun h ⟨1, by decide⟩; exact this), iha hndr, ?_⟩
              intro u1 h1 u2 h2 heq; subst heq
              rw [List.mem_map] at h1; obtain ⟨b1, _, rfl⟩ := h1
              rw [List.mem_flatMap] at h2; obtain ⟨a2, ha2, h2'⟩ := h2
              rw [List.mem_map] at h2'; obtain ⟨b2, _, heq⟩ := h2'
              have h0 := congrFun heq ⟨0, by decide⟩; simp at h0
              exact hna (by rw [← h0]; exact ha2)
          exact aux _ (nodup_filter List.nodup_range _)
        have hstrip_layer : ∀ k : Nat, (layerCount strip k : Int) =
            (((List.range s').filter (fun a => decide (s ≤ a))).countP (fun a => decide (a ≤ k ∧ k < a + (m - s'))) : Int) := by
          intro k; unfold layerCount; rw [countP_eq_length_filter, countP_eq_length_filter]
          congr 1
          apply length_eq_of_nodup_bij (nodup_filter hnd_strip _) (nodup_filter (nodup_filter List.nodup_range _) _)
            (fun u => u ⟨0, by decide⟩) (fun a => fun idx : Fin 2 => if idx.val = 0 then a else k - a)
          · intro u hu
            have ⟨hus, hud⟩ := List.mem_filter.mp hu
            have ⟨h1, h2, h3⟩ := (hmem_strip u).mp hus
            rw [hdeg2] at hud; have hdk := of_decide_eq_true hud
            exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr h2, decide_eq_true h1⟩, decide_eq_true ⟨by omega, by omega⟩⟩
          · intro a ha
            have ⟨ha1, ha2⟩ := List.mem_filter.mp ha
            have ⟨har, hge⟩ := List.mem_filter.mp ha1
            have ⟨h1, h2⟩ := of_decide_eq_true ha2
            refine List.mem_filter.mpr ⟨(hmem_strip _).mpr ⟨by simp; exact of_decide_eq_true hge, by simp; exact List.mem_range.mp har, by simp; omega⟩, ?_⟩
            rw [hdeg2]; apply decide_eq_true; simp; omega
          · intro u hu
            have hud := of_decide_eq_true (List.mem_filter.mp hu).2; rw [hdeg2] at hud
            funext ⟨idx, hidx⟩; have hc : idx = 0 ∨ idx = 1 := by omega
            rcases hc with rfl | rfl
            · simp
            · change k - u ⟨0, by decide⟩ = u ⟨1, by decide⟩; omega
          · intro a _; rfl
        have hstrip_diff2 : ∀ j : Nat, diff2 (fun k => (layerCount strip k : Int)) j =
            (if j = s then 1 else 0) - (if j = s' then 1 else 0) -
            (if j = m - n1 then 1 else 0) + (if j = m then 1 else 0) := by
          intro j
          have heq : diff2 (fun k => (layerCount strip k : Int)) j =
              diff2 (fun k => (((List.range s').filter (fun a => decide (s ≤ a))).countP (fun a => decide (a ≤ k ∧ k < a + (m - s'))) : Int)) j := by
            cases j with
            | zero => simp only [diff2, hstrip_layer]
            | succ j1 => cases j1 <;> simp only [diff2, hstrip_layer]
          rw [heq, diff2_rect_count s s' (m - s') (by omega) j]
          have hs'_le : s' ≤ m := by rw [← hsum]; simp [sumNat_cons]; omega
          rw [show s + (m - s') = m - n1 by omega, show s' + (m - s') = m by omega]
        cases rest with
        | nil =>
          -- Base case ws = [n1, n2]: staircaseStrips m s' [n2] = []!
          have hLs_strip : Ls = strip := by rw [hLs_eq]; unfold staircaseStrips; simp
          have hs'_eq : s' = m - n2 := by rw [← hsum]; simp [sumNat_cons, sumNat_nil]; omega
          have hm_s'_pos : 1 ≤ m - s' := by omega
          rw [hLs_strip]
          refine ⟨hnd_strip, ?_, ?_, ?_⟩
          · intro u hu; have ⟨h1, h2, h3⟩ := (hmem_strip u).mp hu
            refine ⟨h1, by omega, fun idx : Fin 2 => if idx.val = 0 then s' - 1 else m - s' - 1, ?_, ?_, ?_⟩
            · rw [hmem_strip]; simp; omega
            · rw [hdeg2]; simp; omega
            · intro ⟨idx, hidx⟩; have hc : idx = 0 ∨ idx = 1 := by omega
              rcases hc with rfl | rfl
              · change u ⟨0, by decide⟩ ≤ s' - 1; omega
              · change u ⟨1, by decide⟩ ≤ m - s' - 1; omega
          · intro u hu v hdiv hv0
            have ⟨_, h2, h3⟩ := (hmem_strip u).mp hu
            rw [hmem_strip]; exact ⟨hv0, Nat.lt_of_le_of_lt (hdiv ⟨0, by decide⟩) h2, Nat.lt_of_le_of_lt (hdiv ⟨1, by decide⟩) h3⟩
          · intro j; rw [hstrip_diff2 j, hs'_eq]
            simp only [List.map_cons, List.map_nil, sumInt_cons, sumInt_nil, List.length_cons, List.length_nil]
            omega
        | cons n3 rest' =>
          -- Recursive step: ws = n1 :: n2 :: n3 :: rest'
          have hih := ih s' (by simp) (fun x hx => hpos x (List.mem_cons_of_mem n1 hx)) (by rw [← hsum]; simp [sumNat_cons]; omega)
          let tail := staircaseStrips m s' (n2 :: n3 :: rest')
          have hnd_tail := hih.1
          have hprop_tail := hih.2.1
          have hdown_tail := hih.2.2.1
          have hdiff_tail := hih.2.2.2
          have hLs_app : Ls = strip ++ tail := rfl
          have hdisj_st : ∀ u ∈ strip, ∀ v ∈ tail, u ≠ v := fun u hu v hv heq => by
            subst heq
            have h1 := ((hmem_strip u).mp hu).2.1
            have h2 := (hprop_tail u hv).1
            omega
          have hnd_Ls : Ls.Nodup := by
            rw [hLs_app, List.nodup_append]; exact ⟨hnd_strip, hnd_tail, hdisj_st⟩
          have hsum_tail_pos : 2 ≤ m - s' := by
            have hn3 : 1 ≤ n3 := hpos n3 (List.mem_cons_of_mem n1 (List.mem_cons_of_mem n2 List.mem_cons_self))
            rw [← hsum]; simp [sumNat_cons]; omega
          refine ⟨hnd_Ls, ?_, ?_, ?_⟩
          · intro u hu; rw [hLs_app, List.mem_append] at hu
            rcases hu with hus | hut
            · have ⟨h1, h2, h3⟩ := (hmem_strip u).mp hus
              refine ⟨h1, by omega, fun idx : Fin 2 => if idx.val = 0 then s' - 1 else m - s' - 1, ?_, ?_, ?_⟩
              · rw [hLs_app, List.mem_append]; left; rw [hmem_strip]; simp; omega
              · rw [hdeg2]; simp; omega
              · intro ⟨idx, hidx⟩; have hc : idx = 0 ∨ idx = 1 := by omega
                rcases hc with rfl | rfl
                · change u ⟨0, by decide⟩ ≤ s' - 1; omega
                · change u ⟨1, by decide⟩ ≤ m - s' - 1; omega
            · obtain ⟨h1, h2, v, hv, hvdeg, hdiv⟩ := hprop_tail u hut
              exact ⟨by omega, h2, v, by rw [hLs_app, List.mem_append]; exact Or.inr hv, hvdeg, hdiv⟩
          · intro u hu v hdiv hv0
            rw [hLs_app, List.mem_append] at hu ⊢
            rcases hu with hus | hut
            · left; have ⟨_, h2, h3⟩ := (hmem_strip u).mp hus
              rw [hmem_strip]; exact ⟨hv0, Nat.lt_of_le_of_lt (hdiv ⟨0, by decide⟩) h2, Nat.lt_of_le_of_lt (hdiv ⟨1, by decide⟩) h3⟩
            · by_cases hvs' : s' ≤ v ⟨0, by decide⟩
              · exact Or.inr (hdown_tail u hut v hdiv hvs')
              · left; rw [hmem_strip]
                have ⟨hu1, hu2, _⟩ := hprop_tail u hut
                have hvb := hdiv ⟨1, by decide⟩
                exact ⟨hv0, by omega, by omega⟩
          · intro j
            have hlay_add : ∀ k : Nat, (layerCount Ls k : Int) = (layerCount strip k : Int) + (layerCount tail k : Int) := by
              intro k; rw [hLs_app]; unfold layerCount; rw [List.countP_append, ofNat_add]
            have hdiff_eq : diff2 (fun k => (layerCount Ls k : Int)) j =
                diff2 (fun k => (layerCount strip k : Int)) j + diff2 (fun k => (layerCount tail k : Int)) j := by
              rw [← diff2_add]
              cases j with
              | zero => simp only [diff2, hlay_add]
              | succ j1 => cases j1 <;> simp only [diff2, hlay_add]
            rw [hdiff_eq, hstrip_diff2 j, hdiff_tail j]
            simp only [List.map_cons, sumInt_cons, List.length_cons]
            split <;> omega
  have ⟨hL_nd, hL_prop, hL_down, hL_diff2⟩ := hstair_props ns 0 hns_len hns_pos (by rw [Nat.zero_add]; exact hns_sum)
  have hL_ne : L ≠ [] := by
    intro h0
    have hz : (fun _ : Fin 2 => 0) ∈ L := by
      cases hns : ns with
      | nil => rw [hns] at hns_len; simp at hns_len
      | cons n1 r =>
        cases r with
        | nil => rw [hns] at hns_len; simp at hns_len
        | cons n2 rest =>
          have hn1 : 1 ≤ n1 := hns_pos n1 (by rw [hns]; exact List.mem_cons_self)
          have hn2 : 1 ≤ n2 := hns_pos n2 (by rw [hns]; exact List.mem_cons_of_mem n1 List.mem_cons_self)
          have hsum_eq : n1 + (n2 + sumNat rest) = m := by rw [← hns_sum, hns]; simp [sumNat_cons]
          change (fun _ : Fin 2 => 0) ∈ staircaseStrips m 0 ns
          rw [hns]; unfold staircaseStrips; rw [List.mem_append]; left; rw [List.mem_flatMap]
          refine ⟨0, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp⟩, ?_⟩
          rw [List.mem_map]; refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
          funext ⟨idx, hidx⟩; split <;> rfl
    rw [h0] at hz; exact List.not_mem_nil hz
  have hL_pure : IsPureOrderIdeal d L := by
    refine ⟨⟨hL_nd, fun u hu v hdiv => hL_down u hu v hdiv (Nat.zero_le _)⟩, hL_ne, ?_, ?_⟩
    · intro u hu; have hdeg2 : monoDeg u = u ⟨0, by decide⟩ + u ⟨1, by decide⟩ := by simp [monoDeg_eq_sumNat, List.finRange_succ, sumNat_cons, sumNat_nil]
      rw [hdeg2]; exact (hL_prop u hu).2.1
    · intro u hu; exact (hL_prop u hu).2.2
  have hL_eq_K : ∀ j : Nat, (layerCount L j : Int) = K.hCoeff j := by
    apply eq_of_diff2_eq
    intro j; rw [hL_diff2 j, hK_diff2 j]
    unfold ns; rw [List.length_map, List.map_map]; rfl
  exact ⟨L, hL_pure, hL_eq_K⟩

end StanleyRank5.FibrePurity

