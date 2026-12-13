import StanleyRank5.HarrisRange

namespace StanleyRank5.FullPaper

open StanleyRank5.SpecGate StanleyRank5.MatroidBasic StanleyRank5.NestedColex
open StanleyRank5.Macaulay StanleyRank5.Colex StanleyRank5.CircuitAndSign
open StanleyRank5.Rank4Lemma StanleyRank5.TriangleSplitAndCase2

variable {n : Nat}

/-- The priority range has spare room for explicit witness orders.
    All injections into this range are counted with equal weight. -/
abbrev OrderMap (n : Nat) := Fin n → Fin (4 * n + 1)

def orders (n : Nat) : List (OrderMap n) :=
  (allTuplesOn (fullSet (n := n)) (4 * n)).filter isInjB

theorem all_priorities (N d : Nat) :
    let l := allTuplesOn (fullSet (n := d)) N
    l.Nodup ∧ ∀ u, u ∈ l := by
  induction d with
  | zero =>
    constructor
    · exact List.Pairwise.cons (by simp) List.Pairwise.nil
    · intro u
      change u ∈ [fun i : Fin 0 => i.elim0]
      rw [List.mem_singleton]; funext i; exact i.elim0
  | succ d ih =>
    let t := allTuplesOn (fullSet (n := d)) N
    change (allTuplesOn (fullSet (n := d + 1)) N).Nodup ∧
      ∀ u, u ∈ allTuplesOn (fullSet (n := d + 1)) N
    rw [allTuplesOn_succ, ite_eq_left (show (fullSet (n := d + 1)) ⟨0, by omega⟩ = true by rfl)]
    change ((List.finRange (N + 1)).flatMap (fun a => t.map (consTuple a))).Nodup ∧
      ∀ u, u ∈ (List.finRange (N + 1)).flatMap (fun a => t.map (consTuple a))
    constructor
    · apply nodup_flatMap_of (List.nodup_finRange _)
      · intro a _
        apply nodup_map_of_inj_on ih.1
        intro u _ v _ h
        funext i
        exact congrFun h i.succ
      · intro a _ b _ hne w ha hb
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨v, _, hv⟩ := List.mem_map.mp hb
        exact hne (congrFun hv.symm ⟨0, by omega⟩)
    · intro u
      let v := fun i : Fin d => u i.succ
      refine List.mem_flatMap.mpr ⟨u ⟨0, by omega⟩, List.mem_finRange _, ?_⟩
      refine List.mem_map.mpr ⟨v, ih.2 v, ?_⟩
      funext i
      rcases i with ⟨k, hk⟩
      cases k <;> rfl

theorem mem_orders {u : OrderMap n} :
    u ∈ orders n ↔ ∀ x y, u x = u y → x = y := by
  unfold orders
  rw [List.mem_filter, isInjB_iff]
  exact ⟨fun h => h.2, fun h => ⟨(all_priorities _ _).2 u, h⟩⟩

theorem orders_nodup (n : Nat) : (orders n).Nodup :=
  nodup_filter (all_priorities _ _).1 _

theorem orders_pos (n : Nat) : 0 < (orders n).length := by
  let u : OrderMap n := fun x => ⟨x.val, by omega⟩
  have h : u ∈ orders n := mem_orders.mpr (fun x y he => by
    have hv := congrArg Fin.val he
    exact Fin.ext (by simpa [u] using hv))
  obtain ⟨p, s, he⟩ := List.append_of_mem h
  rw [he, List.length_append, List.length_cons]; omega

def flipAt (b x y : Fin n) : Fin n :=
  if y = b then x else if y = x then b else y

theorem flip_twice (b x y : Fin n) : flipAt b x (flipAt b x y) = y := by
  by_cases h : b = x
  · subst x; by_cases h' : y = b <;> simp [flipAt, h']
  · by_cases hy : y = b
    · subst y; simp [flipAt, Ne.symm h]
    · by_cases hx : y = x
      · subst y; simp [flipAt, Ne.symm h]
      · simp [flipAt, hy, hx]

def swap (b x : Fin n) (u : OrderMap n) : OrderMap n := fun y => u (flipAt b x y)

theorem swap_left (b x : Fin n) (u : OrderMap n) : swap b x u b = u x := by
  simp [swap, flipAt]

theorem swap_right {b x : Fin n} (h : x ≠ b) (u : OrderMap n) : swap b x u x = u b := by
  simp [swap, flipAt, h]

theorem swap_other {b x y : Fin n} (hb : y ≠ b) (hx : y ≠ x) (u : OrderMap n) :
    swap b x u y = u y := by
  simp [swap, flipAt, hb, hx]

theorem swap_twice (b x : Fin n) (u : OrderMap n) : swap b x (swap b x u) = u := by
  funext y; simp [swap, flip_twice]

theorem swap_mem (b x : Fin n) {u : OrderMap n} (h : u ∈ orders n) : swap b x u ∈ orders n := by
  apply mem_orders.mpr
  intro y z hy
  have he := mem_orders.mp h (flipAt b x y) (flipAt b x z) hy
  have := congrArg (flipAt b x) he
  simpa only [flip_twice] using this

theorem swap_count (b x : Fin n) (p : OrderMap n → Bool) :
    (orders n).countP (fun u => p (swap b x u)) = (orders n).countP p := by
  rw [countP_eq_length_filter, countP_eq_length_filter]
  apply length_eq_of_nodup_bij (nodup_filter (orders_nodup _) _) (nodup_filter (orders_nodup _) _)
    (swap b x) (swap b x)
  · intro u hu
    have h := List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨swap_mem _ _ h.1, h.2⟩
  · intro u hu
    have h := List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨swap_mem _ _ h.1, by rw [swap_twice]; exact h.2⟩
  · exact fun u _ => swap_twice b x u
  · exact fun u _ => swap_twice b x u

theorem ia_iff (M : FinMatroid n) (B : Subset n) (u : OrderMap n) (b : Fin n) :
    iaSet M u B b = true ↔ B b = true ∧
      ∀ y, replSet M B b y = true → (u b).val < (u y).val := by
  unfold iaSet
  rw [isIA_iff_lt_minOn, lt_minOn_iff _ _ (u b).isLt]

theorem outside {M : FinMatroid n} {B : Subset n} {b x : Fin n}
    (h : replSet M B b x = true) : B x = false :=
  eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp h).1

theorem exchange_rank {M : FinMatroid n} {B : Subset n} {b x : Fin n}
    (h : replSet M B b x = true) : M.rk (ins x (erase B b)) = M.rank := by
  unfold replSet at h
  exact of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2

theorem out_ne {M : FinMatroid n} {B : Subset n} {b x d : Fin n}
    (h : replSet M B b x = true) (hd : B d = true) : x ≠ d := by
  intro he; subst d; have := outside h; rw [hd] at this; contradiction

theorem no_active {M : FinMatroid n} {B : Subset n} {u : OrderMap n} :
    iaCount M u B = 0 ↔ ∀ d, iaSet M u B d = true → False := by
  unfold iaCount
  rw [card_eq_zero_iff]
  constructor
  · intro he d hd; rw [he] at hd; contradiction
  · intro h
    apply subset_ext; intro d
    exact Bool.eq_false_iff.mpr (h d)

def solo (M : FinMatroid n) (B : Subset n) (b : Fin n) (u : OrderMap n) : Bool :=
  decide (iaSet M u B = sing b)

theorem solo_iff {M : FinMatroid n} {B : Subset n} {b : Fin n} {u : OrderMap n} :
    solo M B b u = true ↔ iaSet M u B b = true ∧ ∀ d, iaSet M u B d = true → d = b := by
  unfold solo
  rw [decide_eq_true_eq]
  constructor
  · intro he
    rw [he]
    exact ⟨by simp [sing], fun _ hd => of_decide_eq_true hd⟩
  · rintro ⟨hb, h⟩
    apply subset_ext; intro d
    by_cases he : d = b
    · subst d; simp [sing, hb]
    · have hd : iaSet M u B d = false := Bool.eq_false_iff.mpr (fun hd => he (h d hd))
      simp [sing, hd, he]

def First (R : Subset n) (u : OrderMap n) (x : Fin n) : Prop :=
  ∀ y, R y = true → y ≠ x → (u x).val < (u y).val

/-- A reversed exchange has a unique possible partner, the first replacement. -/
theorem swap_image {M : FinMatroid n} {B : Subset n} {b x : Fin n} {u : OrderMap n}
    (hx : replSet M B b x = true) (hs : solo M B b (swap b x u) = true) :
    iaCount M u B = 0 ∧ First (replSet M B b) u x := by
  obtain ⟨hact, honly⟩ := solo_iff.mp hs
  obtain ⟨hb, hmin⟩ := (ia_iff _ _ _ _).mp hact
  have hxb := out_ne hx hb
  have hlt : (u x).val < (u b).val := by
    have ht := hmin x hx
    rw [swap_left, swap_right hxb] at ht
    exact ht
  constructor
  · apply no_active.mpr
    intro d hd
    obtain ⟨hbd, hm⟩ := (ia_iff _ _ _ _).mp hd
    have hdb : d ≠ b := by
      intro he; subst d; have := hm x hx; omega
    apply hdb
    apply honly
    apply (ia_iff _ _ _ _).mpr
    refine ⟨hbd, ?_⟩
    intro y hy
    have h := hm y hy
    have hdx := Ne.symm (out_ne hx hbd)
    have hyb := out_ne hy hb
    by_cases he : y = x
    · subst y
      rw [swap_other hdb hdx, swap_right hxb]
      omega
    · rw [swap_other hdb hdx, swap_other hyb he]
      exact h
  · intro y hy hyx
    have hyb := out_ne hy hb
    have ht := hmin y hy
    rw [swap_left, swap_other hyb hyx] at ht
    exact ht

def Separate (M : FinMatroid n) (B : Subset n) (b : Fin n) : Prop :=
  ∀ x, replSet M B b x = true → ∀ d, B d = true → replSet M B d x = true → d = b

theorem first_exists {u : OrderMap n} (hu : u ∈ orders n) {R : Subset n} (hp : 0 < card R) :
    ∃ x, R x = true ∧ First R u x := by
  have aux : ∀ k, (∃ x, R x = true ∧ (u x).val ≤ k) →
      ∃ x, R x = true ∧ First R u x := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rintro ⟨x, hx, hle⟩
      by_cases h : ∃ y, R y = true ∧ (u y).val < (u x).val
      · obtain ⟨y, hy, ht⟩ := h
        exact ih (u y).val (by omega) ⟨y, hy, Nat.le_refl _⟩
      · refine ⟨x, hx, ?_⟩
        intro y hy hne
        have hn : ¬ (u y).val < (u x).val := fun ht => h ⟨y, hy, ht⟩
        have hne' : (u y).val ≠ (u x).val := fun he => hne (mem_orders.mp hu y x (Fin.ext he))
        omega
  obtain ⟨x, hx, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := R) (by rw [card_empty]; omega)
  exact aux _ ⟨x, hx, Nat.le_refl _⟩

theorem reverse_swap {M : FinMatroid n} {B : Subset n} {b : Fin n} {u : OrderMap n}
    (hb : B b = true) (hp : 0 < card (replSet M B b)) (hsep : Separate M B b)
    (hu : u ∈ orders n) (h0 : iaCount M u B = 0) :
    ∃ x, replSet M B b x = true ∧ solo M B b (swap b x u) = true := by
  obtain ⟨x, hx, hf⟩ := first_exists hu hp
  have hxb := out_ne hx hb
  have hlt : (u x).val < (u b).val := by
    by_cases h : (u x).val < (u b).val
    · exact h
    · have he : (u x).val ≠ (u b).val := fun hh => hxb (mem_orders.mp hu x b (Fin.ext hh))
      exfalso
      apply no_active.mp h0 b
      apply (ia_iff _ _ _ _).mpr
      refine ⟨hb, ?_⟩
      intro y hy
      by_cases hyx : y = x
      · subst y; omega
      · have := hf y hy hyx; omega
  refine ⟨x, hx, solo_iff.mpr ⟨(ia_iff _ _ _ _).mpr ⟨hb, ?_⟩, ?_⟩⟩
  · intro y hy
    have hyb := out_ne hy hb
    by_cases h : y = x
    · subst y; rw [swap_left, swap_right hxb]; exact hlt
    · rw [swap_left, swap_other hyb h]; exact hf y hy h
  · intro d hd
    by_cases hdb : d = b
    · exact hdb
    obtain ⟨hbd, hm⟩ := (ia_iff _ _ _ _).mp hd
    have hdx := Ne.symm (out_ne hx hbd)
    exfalso
    apply no_active.mp h0 d
    apply (ia_iff _ _ _ _).mpr
    refine ⟨hbd, ?_⟩
    intro y hy
    have hyb := out_ne hy hb
    have hyx : y ≠ x := by intro h; subst y; exact hdb (hsep x hx d hbd hy)
    have ht := hm y hy
    rw [swap_other hdb hdx, swap_other hyb hyx] at ht
    exact ht


/-- Put x first, then d, then all remaining outsiders and finally the basis. -/
def witnessOrder (B : Subset n) (x d : Fin n) : OrderMap n :=
  fun y => ⟨if y = x then y.val else if y = d then n + y.val else
    if B y then 3 * n + y.val else 2 * n + y.val, by
      split
      · omega
      · split
        · omega
        · split <;> omega⟩

theorem witness_first (B : Subset n) (x d : Fin n) :
    (witnessOrder B x d x).val = x.val := by simp [witnessOrder]

theorem witness_second (B : Subset n) {x d : Fin n} (h : d ≠ x) :
    (witnessOrder B x d d).val = n + d.val := by simp [witnessOrder, h]

theorem witness_inside {B : Subset n} {x d y : Fin n} (hx : y ≠ x) (hd : y ≠ d)
    (hy : B y = true) : (witnessOrder B x d y).val = 3 * n + y.val := by
  simp [witnessOrder, hx, hd, hy]

theorem witness_outside {B : Subset n} {x d y : Fin n} (hx : y ≠ x) (hd : y ≠ d)
    (hy : B y = false) : (witnessOrder B x d y).val = 2 * n + y.val := by
  simp [witnessOrder, hx, hd, hy]

theorem witness_value (B : Subset n) (x d y : Fin n) :
    let a := (witnessOrder B x d y).val
    a = y.val ∨ a = n + y.val ∨ a = 3 * n + y.val ∨ a = 2 * n + y.val := by
  by_cases h : y = x
  · subst y; exact Or.inl (witness_first B x d)
  by_cases h' : y = d
  · subst y; exact Or.inr (Or.inl (witness_second B h))
  cases hy : B y
  · exact Or.inr (Or.inr (Or.inr (witness_outside h h' hy)))
  · exact Or.inr (Or.inr (Or.inl (witness_inside h h' hy)))

theorem witness_mem (B : Subset n) (x d : Fin n) : witnessOrder B x d ∈ orders n := by
  apply mem_orders.mpr
  intro i j he
  have h := congrArg Fin.val he
  apply Fin.ext
  have hi := witness_value B x d i
  have hj := witness_value B x d j
  rcases hi with hi | hi | hi | hi <;> rcases hj with hj | hj | hj | hj <;> omega

theorem earlier_outside {B : Subset n} {x d y z : Fin n} (hx : B x = false)
    (hy : B y = false) (hz : B z = true) (hd : z ≠ d) :
    (witnessOrder B x d y).val < (witnessOrder B x d z).val := by
  have hzx : z ≠ x := by intro he; subst z; rw [hx] at hz; contradiction
  rw [witness_inside hzx hd hz]
  by_cases h : y = x
  · subst y; rw [witness_first]; omega
  by_cases h' : y = d
  · subst y; rw [witness_second B h]; omega
  rw [witness_outside h h' hy]; omega

theorem witness_zero {M : FinMatroid n} {B : Subset n} {x d : Fin n}
    (hB : IsBasis M B) (hc : CogirthGe M 2) (hx : B x = false)
    (hd : B d = true → replSet M B d x = true) :
    iaCount M (witnessOrder B x d) B = 0 := by
  apply no_active.mpr
  intro z hz
  obtain ⟨hb, hm⟩ := (ia_iff _ _ _ _).mp hz
  by_cases h : z = d
  · subst z
    have hdx : d ≠ x := Ne.symm (out_ne (hd hb) hb)
    have ht := hm x (hd hb)
    rw [witness_second B hdx, witness_first] at ht
    omega
  · have hge := replSet_card_ge M hc hB hb
    obtain ⟨y, hy, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := replSet M B z)
      (by rw [card_empty]; omega)
    have := earlier_outside hx (outside hy) hb h
    have := hm y hy
    omega

def reachable (M : FinMatroid n) (B : Subset n) (b : Fin n) (u : OrderMap n) : Bool :=
  ((List.finRange n).filter (replSet M B b)).any (fun x => solo M B b (swap b x u))

theorem reachable_iff {M : FinMatroid n} {B : Subset n} {b : Fin n} {u : OrderMap n} :
    reachable M B b u = true ↔ ∃ x, replSet M B b x = true ∧ solo M B b (swap b x u) = true := by
  simp [reachable, List.any_eq_true]

theorem all_reachable_separate {M : FinMatroid n} {B : Subset n} {b : Fin n}
    (hB : IsBasis M B) (hb : B b = true) (hc : CogirthGe M 2)
    (h : ∀ u ∈ orders n, iaCount M u B = 0 → reachable M B b u = true) :
    Separate M B b := by
  intro x hx d hd hdx
  let u := witnessOrder B x d
  have hu : iaCount M u B = 0 := witness_zero hB hc (outside hx) (fun _ => hdx)
  obtain ⟨y, hy, hs⟩ := reachable_iff.mp (h u (witness_mem _ _ _) hu)
  have heq : y = x := by
    by_cases he : y = x
    · exact he
    · have ht := (swap_image hy hs).2 x hx (Ne.symm he)
      have hyd := out_ne hy hd
      unfold u at ht
      rw [witness_outside he hyd (outside hy), witness_first] at ht
      omega
  subst y
  by_cases he : d = b
  · exact he
  apply (solo_iff.mp hs).2
  apply (ia_iff _ _ _ _).mpr
  refine ⟨hd, ?_⟩
  intro z hz
  have hzb := out_ne hz hb
  have hzd := out_ne hz hd
  have hxb := out_ne hx hb
  have hxd := out_ne hx hd
  by_cases hzx : z = x
  · subst z
    rw [swap_other he (Ne.symm hxd), swap_right hxb]
    unfold u
    rw [witness_second B (Ne.symm hxd), witness_inside (Ne.symm hxb) (Ne.symm he) hb]
    omega
  · rw [swap_other he (Ne.symm hxd), swap_other hzb hzx]
    unfold u
    rw [witness_second B (Ne.symm hxd), witness_outside hzx hzd (outside hz)]
    omega

theorem reachable_count (M : FinMatroid n) (B : Subset n) (b : Fin n) :
    (orders n).countP (reachable M B b) =
      card (replSet M B b) * (orders n).countP (solo M B b) := by
  let xs := (List.finRange n).filter (replSet M B b)
  have he : xs.length = card (replSet M B b) := (countP_eq_length_filter _ _).symm
  rw [countP_eq_sumNat_of_partition (orders n) xs (nodup_filter (List.nodup_finRange _) _)
    (reachable M B b) (fun x u => solo M B b (swap b x u))]
  · rw [← he, ← sumNat_map_const]
    apply sumNat_map_congr
    intro x _
    exact swap_count b x (solo M B b)
  · intro u _ hu
    obtain ⟨x, hx, hs⟩ := reachable_iff.mp hu
    refine ⟨x, List.mem_filter.mpr ⟨List.mem_finRange _, hx⟩, hs, ?_⟩
    intro y hy hs'
    have hy' := (List.mem_filter.mp hy).2
    by_cases h : y = x
    · exact h
    · have := (swap_image hx hs).2 y hy' h
      have := (swap_image hy' hs').2 x hx (Ne.symm h)
      omega
  · intro x hx u _ hu
    exact reachable_iff.mpr ⟨x, (List.mem_filter.mp hx).2, hu⟩

def actCount (M : FinMatroid n) (B : Subset n) (i : Nat) :=
  (orders n).countP (fun u => decide (iaCount M u B = i))

theorem exchange_count {M : FinMatroid n} {c : Nat} (hc : 2 ≤ c) (hg : CogirthGe M c)
    {B : Subset n} (hB : IsBasis M B) {b : Fin n} (hb : B b = true) :
    let a := (c - 1) * (orders n).countP (solo M B b)
    let z := actCount M B 0
    a ≤ z ∧ (a = z ↔ card (replSet M B b) + 1 = c ∧ Separate M B b) := by
  let p := reachable M B b
  let q := fun u : OrderMap n => decide (iaCount M u B = 0)
  have hge := replSet_card_ge M hg hB hb
  have hp : ∀ u ∈ orders n, p u = true → q u = true := by
    intro u _ hu
    obtain ⟨x, hx, hs⟩ := reachable_iff.mp hu
    exact decide_eq_true (swap_image hx hs).1
  have hbnd := countP_mono hp
  have hid : (orders n).countP p = card (replSet M B b) * (orders n).countP (solo M B b) :=
    reachable_count M B b
  have hl := Nat.mul_le_mul_right ((orders n).countP (solo M B b))
    (show c - 1 ≤ card (replSet M B b) by omega)
  change _ ≤ (orders n).countP q ∧ (_ = (orders n).countP q ↔ _)
  refine ⟨by omega, ?_, ?_⟩
  · intro he
    have hpos : 0 < (orders n).countP q := by
      obtain ⟨x, hx, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := replSet M B b)
        (by rw [card_empty]; omega)
      have hu := witness_zero (d := x) hB (cogirthGe_mono hc hg) (outside hx)
        (fun h => by rw [outside hx] at h; contradiction)
      have hmem : witnessOrder B x x ∈ (orders n).filter q :=
        List.mem_filter.mpr ⟨witness_mem _ _ _, decide_eq_true hu⟩
      rw [countP_eq_length_filter]
      obtain ⟨l, s, ht⟩ := List.append_of_mem hmem
      rw [ht, List.length_append, List.length_cons]; omega
    have hsolo : 0 < (orders n).countP (solo M B b) := by
      rcases Nat.eq_zero_or_pos ((orders n).countP (solo M B b)) with hz | hz
      · rw [hz, Nat.mul_zero] at he; omega
      · exact hz
    have hl' : card (replSet M B b) ≤ c - 1 :=
      Nat.le_of_mul_le_mul_right (by omega) hsolo
    refine ⟨by omega, all_reachable_separate hB hb (cogirthGe_mono hc hg) ?_⟩
    intro u hu h0
    by_cases h : p u = true
    · exact h
    · have := countP_lt_of_witness hp hu (Bool.eq_false_iff.mpr h) (decide_eq_true h0)
      omega
  · rintro ⟨hsize, hs⟩
    have hrev : (orders n).countP q ≤ (orders n).countP p := by
      apply countP_mono
      intro u hu hq
      exact reachable_iff.mpr (reverse_swap hb (by omega) hs hu (of_decide_eq_true hq))
    rw [show c - 1 = card (replSet M B b) by omega]; omega


theorem separate_iff {M : FinMatroid n} {B : Subset n} (hB : IsBasis M B)
    {b : Fin n} (hb : B b = true) :
    Separate M B b ↔ ∀ x, replSet M B b x = true → M.rk (union (sing b) (sing x)) = 1 := by
  have hnl := (mem_nonloops_iff M b).mp (sub_nonloops_of_isIndep M hB.1 b hb)
  have hr1 := (not_isLoop_iff_rk_one M b).mp hnl
  constructor
  · intro hs x hx
    have hxb := out_ne hx hb
    have hdep : M.isIndep (ins x B) = false := by
      have hle := rk_le_rank M (ins x B)
      exact decide_eq_false (by rw [card_ins_of_false (outside hx), hB.2]; omega)
    obtain ⟨C, hsub, hC, hcx, _⟩ := fundamental_circuit M hB.1 hdep
    have hpair : sub C (union (sing b) (sing x)) := by
      intro y hy
      by_cases h : y = x
      · simp [union, sing, h]
      · have hby := hsub y hy
        simp [ins, h] at hby
        have hrepl := mem_replSet_of_circuit M hB (outside hx) hC hsub hy h
        have hyb := hs x hx y hby hrepl
        simp [union, sing, hyb]
    have hxn : ¬ IsLoop M x := by
      intro hl
      have h := exchange_rank hx
      rw [rk_ins_of_loop M hl] at h
      have ht := M.rk_le_card (erase B b)
      have he := card_erase_of_true hb
      rw [hB.2] at he; omega
    have h2 := circuit_card_ge_two_of_nonloop M hxn hC hcx
    have hc : card (union (sing b) (sing x)) = 2 := by
      change card (ins b (sing x)) = 2
      rw [card_ins_of_false (show sing x b = false by simp [sing, Ne.symm hxb]), card_sing]
    have hle := card_mono hpair
    have he := eq_of_sub_of_card_eq hpair (by omega)
    have ht := circuit_rk hC
    rw [← he]; omega
  · intro hp x hx d hd hdx
    by_cases h : d = b
    · exact h
    · have hsub : sub (sing b) (erase B d) := by
        intro y hy
        rw [of_decide_eq_true hy]; simp [erase, hb, Ne.symm h]
      have hxcl : cl M (sing b) x = true := by
        unfold cl
        apply decide_eq_true
        rw [← union_sing_eq_ins, hp x hx, hr1]
      have hflat : M.rk (ins x (erase B d)) = M.rk (erase B d) :=
        of_decide_eq_true (cl_mono M hsub x hxcl)
      have hm := exchange_rank hdx
      have hc := card_erase_of_true hd
      rw [hB.2] at hc
      have := M.rk_le_card (erase B d)
      omega

theorem tight_sum_nat {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) :
    sumNat (l.map f) = sumNat (l.map g) ↔ ∀ x ∈ l, f x = g x := by
  constructor
  · intro he x hx
    have h' : ∀ y ∈ l, (f y : Int) ≤ (g y : Int) := fun y hy => by have := h y hy; omega
    have ht := sum_tight_int h' (by rw [sumInt_map_natCast, sumInt_map_natCast, he]) x hx
    omega
  · exact fun h' => sumNat_map_congr h'

theorem count_swap {α β : Type} (l : List α) (s : List β) (p : α → β → Bool) :
    sumNat (l.map (fun x => s.countP (p x))) =
      sumNat (s.map (fun y => l.countP (fun x => p x y))) := by
  have he : ∀ x ∈ l, s.countP (p x) =
      sumNat (s.map (fun y => if p x y then 1 else 0)) :=
    fun x _ => (sumNat_map_ite_eq_countP s (p x)).symm
  rw [sumNat_map_congr he, sumNat_swap]
  apply sumNat_map_congr
  intro y _
  exact sumNat_map_ite_eq_countP _ (fun x => p x y)

theorem solo_sum (M : FinMatroid n) (B : Subset n) :
    actCount M B 1 = sumNat (((List.finRange n).filter B).map
      (fun b => (orders n).countP (solo M B b))) := by
  unfold actCount
  apply countP_eq_sumNat_of_partition _ _ (nodup_filter (List.nodup_finRange _) _) _ (solo M B)
  · intro u _ hu
    have hc : card (iaSet M u B) = 1 := of_decide_eq_true hu
    obtain ⟨b, hb, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := iaSet M u B)
      (by rw [card_empty]; omega)
    have he : iaSet M u B = sing b := (eq_of_sub_of_card_eq (A := sing b) (B := iaSet M u B)
      (fun x hx => by rw [of_decide_eq_true hx]; exact hb) (by rw [card_sing, hc])).symm
    refine ⟨b, List.mem_filter.mpr ⟨List.mem_finRange _, ((ia_iff _ _ _ _).mp hb).1⟩,
      decide_eq_true he, ?_⟩
    intro y _ hy
    exact ((solo_iff.mp hy).2 b hb).symm
  · intro b _ u _ hs
    have he : iaSet M u B = sing b := of_decide_eq_true hs
    apply decide_eq_true
    unfold iaCount
    rw [he, card_sing]

theorem exchange_basis {M : FinMatroid n} {c : Nat} (hc : 2 ≤ c) (hg : CogirthGe M c)
    {B : Subset n} (hB : IsBasis M B) :
    (c - 1) * actCount M B 1 ≤ M.rank * actCount M B 0 ∧
    ((c - 1) * actCount M B 1 = M.rank * actCount M B 0 ↔
      ∀ b, B b = true → card (replSet M B b) + 1 = c ∧
        ∀ x, replSet M B b x = true → M.rk (union (sing b) (sing x)) = 1) := by
  let bs := (List.finRange n).filter B
  have he : bs.length = M.rank := (countP_eq_length_filter _ B).symm.trans hB.2
  have hle : ∀ b ∈ bs, (c - 1) * (orders n).countP (solo M B b) ≤ actCount M B 0 :=
    fun _ hb => (exchange_count hc hg hB (List.mem_filter.mp hb).2).1
  have h1 := sumNat_map_le hle
  have h2 := tight_sum_nat hle
  rw [sumNat_map_mul_left, sumNat_map_const, he] at h1 h2
  rw [solo_sum]
  refine ⟨h1, h2.trans ?_⟩
  constructor
  · intro h b hb
    have hmem : b ∈ bs := List.mem_filter.mpr ⟨List.mem_finRange _, hb⟩
    have hs := (exchange_count hc hg hB hb).2.mp (h b hmem)
    exact ⟨hs.1, (separate_iff hB hb).mp hs.2⟩
  · intro h b hmem
    have hb := (List.mem_filter.mp hmem).2
    have hs := h b hb
    exact (exchange_count hc hg hB hb).2.mpr ⟨hs.1, (separate_iff hB hb).mpr hs.2⟩

theorem total_activity (M : FinMatroid n) {i k : Nat} (hk : k ≤ M.rank) (hi : M.rank - k = i) :
    sumNat ((allBases M).map (fun B => actCount M B i)) =
      (orders n).length * (M.hCoeff k).toNat := by
  unfold actCount
  rw [count_swap (allBases M) (orders n) (fun B u => decide (iaCount M u B = i)),
    ← sumNat_map_const]
  apply sumNat_map_congr
  intro u hu
  rw [hCoeff_eq_iaCount M (mem_orders.mp hu) hk, hi]
  omega

/-- In each basis the fundamental cocircuit of each point consists of that
    point and its parallel copies. This describes the direct sum after loop removal. -/
def ParallelReplacements {n : Nat} (M : FinMatroid n) (c : Nat) : Prop :=
  ∀ B, IsBasis M B → ∀ b, B b = true →
    card (replSet M B b) + 1 = c ∧
    ∀ x, replSet M B b x = true → M.rk (union (sing b) (sing x)) = 1

theorem harris_swaps_iff {M : FinMatroid n} {c : Nat} (hr : 1 ≤ M.rank) (hc : 2 ≤ c)
    (hg : CogirthGe M c) : HarrisTight M c M.rank ↔ ParallelReplacements M c := by
  have hle : ∀ B ∈ allBases M, (c - 1) * actCount M B 1 ≤ M.rank * actCount M B 0 :=
    fun _ h => (exchange_basis hc hg ((mem_allBases _ _).mp h)).1
  have hsum := tight_sum_nat hle
  have hx (a b d : Nat) : a * (b * d) = b * (a * d) := by
    rw [← Nat.mul_assoc, Nat.mul_comm a b, Nat.mul_assoc]
  rw [sumNat_map_mul_left, sumNat_map_mul_left,
    total_activity M (k := M.rank - 1) (by omega) (show M.rank - (M.rank - 1) = 1 by omega),
    total_activity M (k := M.rank) (by omega) (Nat.sub_self M.rank),
    hx (c - 1) (orders n).length, hx M.rank (orders n).length] at hsum
  have ht : HarrisTight M c M.rank ↔
      (c - 1) * (M.hCoeff (M.rank - 1)).toNat = M.rank * (M.hCoeff M.rank).toNat := by
    unfold HarrisTight
    have he1 : ((c - 1 : Nat) : Int) * M.hCoeff (M.rank - 1) =
        (((c - 1) * (M.hCoeff (M.rank - 1)).toNat : Nat) : Int) := by
      rw [Int.natCast_mul]; congr 1; have := hCoeff_nonneg M (M.rank - 1); omega
    have he2 : (M.rank : Int) * M.hCoeff M.rank =
        ((M.rank * (M.hCoeff M.rank).toNat : Nat) : Int) := by
      rw [Int.natCast_mul]; congr 1; have := hCoeff_nonneg M M.rank; omega
    rw [he1, he2]; omega
  rw [ht]
  constructor
  · intro h B hb
    apply (exchange_basis hc hg hb).2.mp
    exact hsum.mp (by rw [h]) B ((mem_allBases _ _).mpr hb)
  · intro h
    have he := hsum.mpr (fun B hB => (exchange_basis hc hg ((mem_allBases _ _).mp hB)).2.mpr
      (h B ((mem_allBases _ _).mp hB)))
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq he) (orders_pos n))
      (Nat.le_of_mul_le_mul_left (Nat.le_of_eq he.symm) (orders_pos n))

end StanleyRank5.FullPaper
