import StanleyRank5.SpecGate

namespace StanleyRank5.Macaulay

open StanleyRank5.SpecGate

/-! ## Basic properties of `binom` -/

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_zero_left (k : Nat) : binom 0 (k + 1) = 0 := rfl

theorem binom_succ_succ (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_one_right : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by
    rw [binom_succ_succ, binom_zero_right, binom_one_right n]
    omega

theorem binom_eq_zero_of_lt : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
    rw [binom_succ_succ, binom_eq_zero_of_lt h1, binom_eq_zero_of_lt h2]
  | _, 0, h => absurd h (Nat.not_lt_zero _)

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [binom_succ_succ, binom_self n, binom_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem binom_pos_of_le : ∀ {n k : Nat}, k ≤ n → 0 < binom n k
  | _, 0, _ => by rw [binom_zero_right]; omega
  | n + 1, k + 1, h => by
    have h1 : k ≤ n := Nat.le_of_succ_le_succ h
    rw [binom_succ_succ]
    have := binom_pos_of_le h1
    omega
  | 0, k + 1, h => by omega

theorem binom_mono_left_step (n k : Nat) : binom n k ≤ binom (n + 1) k := by
  cases k with
  | zero => rw [binom_zero_right, binom_zero_right]; exact Nat.le_refl 1
  | succ k => rw [binom_succ_succ]; omega

theorem binom_mono_left {n m k : Nat} (h : n ≤ m) : binom n k ≤ binom m k := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans ih (binom_mono_left_step m k)

theorem binom_lt_succ_of_le {n d : Nat} (hd : 1 ≤ d) (h : d - 1 ≤ n) :
    binom n d < binom (n + 1) d := by
  cases d with
  | zero => omega
  | succ d' =>
    rw [binom_succ_succ]
    have hpos : 0 < binom n d' := binom_pos_of_le (by omega)
    omega

theorem binom_strict_mono_left {n m d : Nat} (hd : 1 ≤ d) (hn : d - 1 ≤ n) (h : n < m) :
    binom n d < binom m d := by
  induction h with
  | refl => exact binom_lt_succ_of_le hd hn
  | @step m hnm ih =>
    have hle : d - 1 ≤ m := Nat.le_trans hn (Nat.le_of_lt hnm)
    exact Nat.lt_trans ih (binom_lt_succ_of_le hd hle)

theorem lt_binom_add : ∀ (d a : Nat), 1 ≤ d → a < binom (a + d) d
  | 0, _, h => by omega
  | 1, a, _ => by rw [binom_one_right]; omega
  | d + 2, 0, _ => by
    have : 0 + (d + 2) = d + 2 := Nat.zero_add _
    rw [this, binom_self]
    omega
  | d + 2, a + 1, _ => by
    have heq : (a + 1) + (d + 2) = (a + (d + 2)) + 1 := by omega
    rw [heq, binom_succ_succ]
    have h1 : 0 < binom (a + (d + 2)) (d + 1) := binom_pos_of_le (by omega)
    have h2 : a < binom (a + (d + 2)) (d + 2) := lt_binom_add (d + 2) a (by omega)
    have heq2 : d + 1 + 1 = d + 2 := rfl
    rw [heq2]
    omega

theorem binom_two_mul (n : Nat) : 2 * binom n 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binom_succ_succ, binom_one_right]
    cases n with
    | zero => rfl
    | succ k =>
      have h1 : 2 * (k + 1 + binom (k + 1) 2) = 2 * (k + 1) + 2 * binom (k + 1) 2 := by omega
      rw [h1, ih]
      simp only [Nat.add_sub_cancel]
      have h2 : (k + 1 + 1) * (k + 1) = (k + 1) * (k + 1) + (k + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have h3 : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      omega

theorem binom_three_mul (n : Nat) : 6 * binom (n + 1) 3 = (n + 1) * n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binom_succ_succ]
    have h2 := binom_two_mul (n + 1)
    have hsplit : 6 * (binom (n + 1) 2 + binom (n + 1) 3) =
        3 * (2 * binom (n + 1) 2) + 6 * binom (n + 1) 3 := by omega
    rw [hsplit, h2, ih]
    simp only [Nat.add_sub_cancel]
    cases n with
    | zero => rfl
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hl : 3 * ((k + 2) * (k + 1)) + (k + 2) * (k + 1) * k =
          (k + 2) * (k + 1) * (k + 3) := by
        rw [Nat.mul_comm 3 ((k + 2) * (k + 1)), ← Nat.mul_add]
        have : 3 + k = k + 3 := by omega
        rw [this]
      have hr : (k + 3) * (k + 2) * (k + 1) = (k + 2) * (k + 1) * (k + 3) := by
        rw [Nat.mul_assoc, Nat.mul_comm (k + 3) ((k + 2) * (k + 1))]
      have h1 : k + 1 + 1 = k + 2 := rfl
      have h2' : k + 1 + 1 + 1 = k + 3 := rfl
      rw [h1, h2', hl, hr]

/-! ## Greedy leading parameter `findLead` and Macaulay operator `mac` -/

/-- Largest `u ≤ hi` with `binom u d ≤ a`. -/
def findLeadDown (d a : Nat) : Nat → Nat
  | 0 => 0
  | u + 1 => if binom (u + 1) d ≤ a then u + 1 else findLeadDown d a u

/-- Unique `u ≥ d - 1` satisfying `binom u d ≤ a < binom (u + 1) d` (for `d ≥ 1`). -/
def findLead (d a : Nat) : Nat :=
  findLeadDown d a (a + d)

theorem findLeadDown_le {d a hi : Nat} (hd : 1 ≤ d) :
    binom (findLeadDown d a hi) d ≤ a := by
  induction hi with
  | zero =>
    cases d with
    | zero => omega
    | succ d' => simp [findLeadDown, binom_zero_left]
  | succ u ih =>
    unfold findLeadDown
    split
    · assumption
    · exact ih

theorem findLeadDown_lt_succ {d a hi : Nat} (hhi : a < binom (hi + 1) d) :
    a < binom (findLeadDown d a hi + 1) d := by
  induction hi with
  | zero => exact hhi
  | succ u ih =>
    unfold findLeadDown
    split
    · exact hhi
    · next hnot =>
      have hlt : a < binom (u + 1) d := Nat.lt_of_not_ge hnot
      exact ih hlt

theorem findLead_le {d a : Nat} (hd : 1 ≤ d) :
    binom (findLead d a) d ≤ a :=
  findLeadDown_le hd

theorem findLead_lt_succ {d a : Nat} (hd : 1 ≤ d) :
    a < binom (findLead d a + 1) d := by
  unfold findLead
  apply findLeadDown_lt_succ
  exact Nat.lt_of_lt_of_le (lt_binom_add d a hd) (binom_mono_left_step (a + d) d)

theorem findLead_ge_pred {d a : Nat} (hd : 1 ≤ d) :
    d - 1 ≤ findLead d a := by
  rcases Nat.lt_or_ge (findLead d a) (d - 1) with hlt | hge
  · have h1 : findLead d a + 1 < d := by omega
    have h2 := findLead_lt_succ (a := a) hd
    rw [binom_eq_zero_of_lt h1] at h2
    omega
  · exact hge

theorem findLead_ge_of_pos {d a : Nat} (hd : 1 ≤ d) (ha : 0 < a) :
    d ≤ findLead d a := by
  rcases Nat.lt_or_ge (findLead d a) d with hlt | hge
  · have h1 : findLead d a + 1 ≤ d := hlt
    have h2 := findLead_lt_succ (a := a) hd
    have h3 : binom (findLead d a + 1) d ≤ binom d d := binom_mono_left h1
    rw [binom_self] at h3
    omega
  · exact hge

theorem findLead_eq_of_bounds {d a u : Nat} (hd : 1 ≤ d) (_hu : d - 1 ≤ u)
    (hle : binom u d ≤ a) (hlt : a < binom (u + 1) d) :
    findLead d a = u := by
  have hfl_le : binom (findLead d a) d ≤ a := findLead_le hd
  have hfl_lt : a < binom (findLead d a + 1) d := findLead_lt_succ hd
  rcases Nat.lt_trichotomy (findLead d a) u with h1 | h2 | h3
  · have := binom_mono_left (k := d) (show findLead d a + 1 ≤ u from h1)
    omega
  · exact h2
  · have := binom_mono_left (k := d) (show u + 1 ≤ findLead d a from h3)
    omega

/-- Macaulay's `d`-th raising operator `F_d(a) = a^{\langle d \rangle}`. -/
def mac : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | d + 1, a + 1 =>
    binom (findLead (d + 1) (a + 1) + 1) (d + 2) +
      mac d ((a + 1) - binom (findLead (d + 1) (a + 1)) (d + 1))

theorem mac_zero_left (a : Nat) : mac 0 a = 0 := rfl

theorem mac_zero_right (d : Nat) : mac d 0 = 0 := by
  cases d <;> rfl

theorem mac_succ_succ (d a : Nat) :
    mac (d + 1) (a + 1) =
      binom (findLead (d + 1) (a + 1) + 1) (d + 2) +
        mac d ((a + 1) - binom (findLead (d + 1) (a + 1)) (d + 1)) := rfl

theorem mac_one (a : Nat) : mac 1 a = binom (a + 1) 2 := by
  cases a with
  | zero => rfl
  | succ a =>
    rw [mac_succ_succ]
    have hu : findLead 1 (a + 1) = a + 1 := by
      apply findLead_eq_of_bounds (by omega) (by omega)
      · rw [binom_one_right]; exact Nat.le_refl _
      · rw [binom_one_right]; omega
    rw [hu, mac_zero_left]
    simp [Nat.add_zero]

theorem mac_binom {d u : Nat} (hd : 1 ≤ d) (hu : d ≤ u) :
    mac d (binom u d) = binom (u + 1) (d + 1) := by
  cases d with
  | zero => omega
  | succ d' =>
    have hpos : 0 < binom u (d' + 1) := binom_pos_of_le hu
    cases hval : binom u (d' + 1) with
    | zero => omega
    | succ k =>
      rw [mac_succ_succ]
      have hfl : findLead (d' + 1) (k + 1) = u := by
        apply findLead_eq_of_bounds (by omega) (by omega)
        · rw [hval]; exact Nat.le_refl _
        · rw [← hval]; exact binom_lt_succ_of_le (by omega) (by omega)
      rw [hfl, hval, Nat.sub_self, mac_zero_right, Nat.add_zero]

theorem mac_add_binom_lt {d u r : Nat} (hd : 1 ≤ d) (hu : d + 1 ≤ u)
    (hr : r < binom u d) :
    mac (d + 1) (binom u (d + 1) + r) = binom (u + 1) (d + 2) + mac d r := by
  have hpos : 0 < binom u (d + 1) := binom_pos_of_le hu
  cases hval : binom u (d + 1) + r with
  | zero => omega
  | succ k =>
    rw [mac_succ_succ]
    have hfl : findLead (d + 1) (k + 1) = u := by
      apply findLead_eq_of_bounds (by omega) (by omega)
      · rw [← hval]; omega
      · rw [← hval, binom_succ_succ]; omega
    rw [hfl]
    have hsub : k + 1 - binom u (d + 1) = r := by omega
    rw [hsub]

theorem mac_add_binom_le {d u r : Nat} (hd : 1 ≤ d) (hu : d ≤ u)
    (hr0 : 0 < r) (hr : r ≤ binom u d) :
    mac (d + 1) (binom u (d + 1) + r) = binom (u + 1) (d + 2) + mac d r := by
  rcases Nat.lt_or_eq_of_le hr with hlt | heq
  · have hu' : d + 1 ≤ u := by
      rcases Nat.lt_or_ge u (d + 1) with h1 | h2
      · have hueq : u = d := by omega
        subst hueq
        rw [binom_self] at hlt
        omega
      · exact h2
    exact mac_add_binom_lt hd hu' hlt
  · rw [heq]
    have hsum : binom u (d + 1) + binom u d = binom (u + 1) (d + 1) := by
      rw [binom_succ_succ]; omega
    rw [hsum, mac_binom (by omega) (by omega), mac_binom hd hu, binom_succ_succ]
    grind

theorem mac_add_binom_closed {d u r : Nat} (hd : 1 ≤ d) (hu : d + 1 ≤ u)
    (hr : r ≤ binom u d) :
    mac (d + 1) (binom u (d + 1) + r) = binom (u + 1) (d + 2) + mac d r := by
  cases r with
  | zero =>
    simp only [Nat.add_zero, mac_zero_right]
    exact mac_binom (by omega) hu
  | succ r' =>
    exact mac_add_binom_le hd (by omega) (by omega) hr

theorem mac_lt_binom_of_lt {d u a : Nat} (hd : 1 ≤ d) (hu : d ≤ u) (ha : a < binom u d) :
    mac d a < binom (u + 1) (d + 1) := by
  induction d generalizing u a with
  | zero => omega
  | succ d' ih =>
    cases d' with
    | zero =>
      rw [mac_one]
      rw [binom_one_right] at ha
      exact binom_strict_mono_left (by omega) (by omega) (by omega)
    | succ d'' =>
      cases a with
      | zero =>
        rw [mac_zero_right]
        exact binom_pos_of_le (by omega)
      | succ a' =>
        let v := findLead (d'' + 2) (a' + 1)
        let r := (a' + 1) - binom v (d'' + 2)
        have hfl_ge : d'' + 2 ≤ v := findLead_ge_of_pos (by omega) (by omega)
        have hfl_le : binom v (d'' + 2) ≤ a' + 1 := findLead_le (by omega)
        have hfl_lt_u : v < u := by
          rcases Nat.lt_or_ge v u with hlt | hge
          · exact hlt
          · have := binom_mono_left (k := d'' + 2) hge
            grind
        have hr_lt : r < binom v (d'' + 1) := by
          have hlt' := findLead_lt_succ (d := d'' + 2) (a := a' + 1) (by omega)
          rw [binom_succ_succ] at hlt'
          grind
        have hdecomp : a' + 1 = binom v (d'' + 2) + r := by
          change a' + 1 = binom v (d'' + 2) + ((a' + 1) - binom v (d'' + 2))
          omega
        rw [hdecomp, mac_add_binom_lt (by omega) hfl_ge hr_lt]
        have hrec := ih (by omega) (u := v) (by omega) hr_lt
        have hmono : binom (v + 2) (d'' + 3) ≤ binom (u + 1) (d'' + 3) :=
          binom_mono_left (by omega)
        have hpas : binom (v + 2) (d'' + 3) = binom (v + 1) (d'' + 2) + binom (v + 1) (d'' + 3) :=
          binom_succ_succ (v + 1) (d'' + 2)
        grind

theorem mac_strict_mono {d a b : Nat} (hd : 1 ≤ d) (h : a < b) :
    mac d a < mac d b := by
  induction d generalizing a b with
  | zero => omega
  | succ d' ih =>
    cases d' with
    | zero =>
      rw [mac_one, mac_one]
      exact binom_strict_mono_left (by omega) (by omega) (by omega)
    | succ d'' =>
      cases b with
      | zero => omega
      | succ b' =>
        cases a with
        | zero =>
          rw [mac_zero_right, mac_succ_succ]
          have hpos : 0 < binom (findLead (d'' + 2) (b' + 1) + 1) (d'' + 3) :=
            binom_pos_of_le (by have := findLead_ge_of_pos (d := d'' + 2) (a := b' + 1) (by omega) (by omega); omega)
          grind
        | succ a' =>
          let ua := findLead (d'' + 2) (a' + 1)
          let ub := findLead (d'' + 2) (b' + 1)
          have hua_ge : d'' + 2 ≤ ua := findLead_ge_of_pos (by omega) (by omega)
          have hub_ge : d'' + 2 ≤ ub := findLead_ge_of_pos (by omega) (by omega)
          have hua_le : binom ua (d'' + 2) ≤ a' + 1 := findLead_le (by omega)
          have hub_le : binom ub (d'' + 2) ≤ b' + 1 := findLead_le (by omega)
          have hua_lt : a' + 1 < binom (ua + 1) (d'' + 2) := findLead_lt_succ (by omega)
          have hub_lt : b' + 1 < binom (ub + 1) (d'' + 2) := findLead_lt_succ (by omega)
          have hub_ge_ua : ua ≤ ub := by
            rcases Nat.lt_or_ge ub ua with hgt | hle
            · have := binom_mono_left (k := d'' + 2) (show ub + 1 ≤ ua from hgt)
              grind
            · exact hle
          rcases Nat.lt_or_eq_of_le hub_ge_ua with hult | hueq
          · have ha_lt_ub : a' + 1 < binom ub (d'' + 2) :=
              Nat.lt_of_lt_of_le hua_lt (binom_mono_left hult)
            have h1 := mac_lt_binom_of_lt (d := d'' + 2) (u := ub) (by omega) hub_ge ha_lt_ub
            have h2 : binom (ub + 1) (d'' + 3) ≤ mac (d'' + 2) (b' + 1) := by
              rw [mac_succ_succ]
              exact Nat.le_add_right _ _
            exact Nat.lt_of_lt_of_le h1 h2
          · let ra := (a' + 1) - binom ua (d'' + 2)
            let rb := (b' + 1) - binom ub (d'' + 2)
            have hra_lt : ra < binom ua (d'' + 1) := by
              rw [binom_succ_succ] at hua_lt
              grind
            have hrb_lt : rb < binom ub (d'' + 1) := by
              rw [binom_succ_succ] at hub_lt
              grind
            have hda : a' + 1 = binom ua (d'' + 2) + ra := by grind
            have hdb : b' + 1 = binom ub (d'' + 2) + rb := by grind
            rw [hda, hdb, mac_add_binom_lt (by omega) hua_ge hra_lt,
                mac_add_binom_lt (by omega) hub_ge hrb_lt, hueq]
            have hrl : ra < rb := by grind
            have := ih (by omega) hrl
            grind

theorem mac_mono {d a b : Nat} (h : a ≤ b) : mac d a ≤ mac d b := by
  cases d with
  | zero => exact Nat.le_refl 0
  | succ d' =>
    rcases Nat.lt_or_eq_of_le h with hlt | heq
    · exact Nat.le_of_lt (mac_strict_mono (by omega) hlt)
    · rw [heq]; exact Nat.le_refl _

theorem mac_add_ge {d a r : Nat} (hd : 1 ≤ d) :
    mac d a + r ≤ mac d (a + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hlt := mac_strict_mono hd (a := a + r) (b := a + r + 1) (by omega)
    have : a + (r + 1) = a + r + 1 := by omega
    rw [this]
    omega

/-! ## Lemma 5.1: Macaulay superadditivity and capped inequality (`mac_super`, `mac_cap`) -/

/-- Find largest `w ≥ d - 1` with `binom w d < b` (for `b > 0`, `d ≥ 1`). -/
def findStrictLead (d b : Nat) : Nat :=
  findLead d (b - 1)

theorem findStrictLead_props {d b : Nat} (hd : 1 ≤ d) (hb : 0 < b) :
    d - 1 ≤ findStrictLead d b ∧
    binom (findStrictLead d b) d < b ∧
    b ≤ binom (findStrictLead d b + 1) d := by
  unfold findStrictLead
  refine ⟨findLead_ge_pred hd, ?_, ?_⟩
  · have := findLead_le (d := d) (a := b - 1) hd; omega
  · have := findLead_lt_succ (d := d) (a := b - 1) hd; omega

/-- Simultaneous proof of `mac_super` and `mac_cap` by induction on `d`. -/
theorem mac_super_and_cap (d : Nat) (hd : 1 ≤ d) :
    (∀ a b, mac d a + mac d b ≤ mac d (a + b)) ∧
    (∀ s a b, d ≤ s → a ≤ binom s d → b ≤ binom s d → binom s d ≤ a + b →
      mac d a + mac d b ≤ mac d (binom s d) + mac d (a + b - binom s d)) := by
  induction d with
  | zero => omega
  | succ d' ih =>
    cases d' with
    | zero =>
      have hstep : ∀ a b, b ≤ a → 1 ≤ b →
          mac 1 a + mac 1 b ≤ mac 1 (a + 1) + mac 1 (b - 1) := by
        intro a b hba hb
        rw [mac_one, mac_one, mac_one, mac_one]
        have heq : b - 1 + 1 = b := by omega
        rw [heq]
        have hdiff1 : binom (a + 2) 2 = binom (a + 1) 1 + binom (a + 1) 2 :=
          binom_succ_succ (a + 1) 1
        have hdiff2 : binom (b + 1) 2 = binom b 1 + binom b 2 :=
          binom_succ_succ b 1
        rw [binom_one_right] at hdiff1 hdiff2
        have h1 : a + 1 + 1 = a + 2 := rfl
        rw [h1]
        omega
      have hsuper : ∀ a b, mac 1 a + mac 1 b ≤ mac 1 (a + b) := by
        have aux2 : ∀ b a, b ≤ a → mac 1 a + mac 1 b ≤ mac 1 (a + b) := by
          intro b
          induction b with
          | zero => intro a _; simp [mac_zero_right]
          | succ b ihb =>
            intro a hba
            have h1 := hstep a (b + 1) hba (by omega)
            have h2 := ihb (a + 1) (by omega)
            have heq : a + 1 + b = a + (b + 1) := by omega
            have heq2 : b + 1 - 1 = b := by omega
            rw [heq] at h2; rw [heq2] at h1
            omega
        intro a b
        rcases Nat.le_total b a with hba | hab
        · exact aux2 b a hba
        · rw [Nat.add_comm (mac 1 a), Nat.add_comm a b]; exact aux2 a b hab
      have hcap : ∀ s a b, 1 ≤ s → a ≤ binom s 1 → b ≤ binom s 1 → binom s 1 ≤ a + b →
          mac 1 a + mac 1 b ≤ mac 1 (binom s 1) + mac 1 (a + b - binom s 1) := by
        intro s a b hs ha hb hab
        have haux : ∀ gap a b, binom s 1 - a = gap → a ≤ binom s 1 → b ≤ a → binom s 1 ≤ a + b →
            mac 1 a + mac 1 b ≤ mac 1 (binom s 1) + mac 1 (a + b - binom s 1) := by
          intro gap
          induction gap with
          | zero =>
            intro a b hgap ha _ _
            have haeq : a = binom s 1 := by omega
            have hsub : binom s 1 + b - binom s 1 = b := by omega
            rw [haeq, hsub]
            exact Nat.le_refl _
          | succ gap ihg =>
            intro a b hgap ha hba hab
            have hb1 : 1 ≤ b := by omega
            have h1 := hstep a b hba hb1
            have h2 := ihg (a + 1) (b - 1) (by omega) (by omega) (by omega) (by omega)
            have heq : a + 1 + (b - 1) = a + b := by omega
            rw [heq] at h2
            omega
        rcases Nat.le_total b a with hba | hab'
        · exact haux (binom s 1 - a) a b rfl ha hba hab
        · rw [Nat.add_comm (mac 1 a), Nat.add_comm a b]
          exact haux (binom s 1 - b) b a rfl hb hab' (by omega)
      exact ⟨hsuper, hcap⟩
    | succ d'' =>
      let d1 := d'' + 1
      have hd1 : 1 ≤ d1 := Nat.succ_le_succ (Nat.zero_le _)
      obtain ⟨ih_super, ih_cap⟩ := ih hd1
      have hpush : ∀ a b, 0 < b → b ≤ a →
          ∃ a' b', a < a' ∧ a' + b' = a + b ∧
            mac (d1 + 1) a + mac (d1 + 1) b ≤ mac (d1 + 1) a' + mac (d1 + 1) b' ∧
            (∀ s, d1 + 1 ≤ s → a < binom s (d1 + 1) → a' ≤ binom s (d1 + 1)) := by
        intro a b hb hba
        have ha_pos : 0 < a := by omega
        let u := findLead (d1 + 1) a
        let A := a - binom u (d1 + 1)
        have hu_ge : d1 + 1 ≤ u := findLead_ge_of_pos (by omega) ha_pos
        have hu_le : binom u (d1 + 1) ≤ a := findLead_le (by omega)
        have hu_lt : a < binom (u + 1) (d1 + 1) := findLead_lt_succ (by omega)
        have hA_lt : A < binom u d1 := by
          rw [binom_succ_succ] at hu_lt
          change a - binom u (d1 + 1) < binom u d1
          omega
        have ha_eq : a = binom u (d1 + 1) + A := by
          change a = binom u (d1 + 1) + (a - binom u (d1 + 1))
          omega
        let w := findStrictLead (d1 + 1) b
        let B := b - binom w (d1 + 1)
        obtain ⟨hw_ge, hw_lt, hw_le⟩ := findStrictLead_props (d := d1 + 1) (b := b) (by omega) hb
        have hB_pos : 0 < B := by grind
        have hB_le : B ≤ binom w d1 := by
          rw [binom_succ_succ] at hw_le
          grind
        have hb_eq : b = binom w (d1 + 1) + B := by grind
        have hw_le_u : w ≤ u := by
          rcases Nat.lt_or_ge u w with hgt | hle
          · have := binom_mono_left (k := d1 + 1) (show u + 1 ≤ w from hgt)
            grind
          · exact hle
        let m0 := binom u d1
        have hB_le_m0 : B ≤ m0 := Nat.le_trans hB_le (binom_mono_left hw_le_u)
        have hma : mac (d1 + 1) a = binom (u + 1) (d1 + 2) + mac d1 A := by
          rw [ha_eq, mac_add_binom_lt hd1 hu_ge hA_lt]
        have hmb : mac (d1 + 1) b = binom (w + 1) (d1 + 2) + mac d1 B := by
          rw [hb_eq, mac_add_binom_le hd1 (by omega) hB_pos hB_le]
        have hbound_u1 : ∀ s, d1 + 1 ≤ s → a < binom s (d1 + 1) →
            binom (u + 1) (d1 + 1) ≤ binom s (d1 + 1) := by
          intro s _ has
          have hu_lt_s : u < s := by
            rcases Nat.lt_or_ge u s with hlt | hge
            · exact hlt
            · have := binom_mono_left (k := d1 + 1) hge
              omega
          exact binom_mono_left hu_lt_s
        by_cases hAB : A + B < m0
        · refine ⟨a + B, binom w (d1 + 1), by omega, by omega, ?_, ?_⟩
          · have ha'eq : a + B = binom u (d1 + 1) + (A + B) := by omega
            rw [ha'eq, mac_add_binom_lt hd1 hu_ge hAB]
            have hmb' : mac (d1 + 1) (binom w (d1 + 1)) = binom (w + 1) (d1 + 2) := by
              by_cases hw_eq : w = d1
              · rw [hw_eq, binom_eq_zero_of_lt (by omega), mac_zero_right, binom_eq_zero_of_lt (by omega)]
              · exact mac_binom (by omega) (by omega)
            rw [hmb', hma, hmb]
            have := ih_super A B
            grind
          · intro s hs has
            have hlt' : a + B < binom (u + 1) (d1 + 1) := by rw [binom_succ_succ]; omega
            exact Nat.le_trans (Nat.le_of_lt hlt') (hbound_u1 s hs has)
        · let r := A + B - m0
          have hr_lt_B : r < B := by grind
          have hr_lt_w : r < binom w d1 := Nat.lt_of_lt_of_le hr_lt_B hB_le
          refine ⟨binom (u + 1) (d1 + 1), binom w (d1 + 1) + r, hu_lt, ?_, ?_, hbound_u1⟩
          · have hpas : binom (u + 1) (d1 + 1) = binom u d1 + binom u (d1 + 1) := binom_succ_succ u d1
            grind
          · have hma' : mac (d1 + 1) (binom (u + 1) (d1 + 1)) =
                binom (u + 1) (d1 + 2) + mac d1 m0 := by
              rw [mac_binom (by omega) (by omega), mac_binom hd1 (by omega), binom_succ_succ]
              grind
            have hmb' : mac (d1 + 1) (binom w (d1 + 1) + r) =
                binom (w + 1) (d1 + 2) + mac d1 r := by
              cases hr0 : r with
              | zero =>
                simp only [Nat.add_zero, mac_zero_right]
                by_cases hw_eq : w = d1
                · rw [hw_eq, binom_eq_zero_of_lt (by omega), mac_zero_right, binom_eq_zero_of_lt (by omega)]
                · exact mac_binom (by omega) (by omega)
              | succ r' =>
                rw [← hr0]
                exact mac_add_binom_le hd1 (by omega) (by omega) (Nat.le_of_lt hr_lt_w)
            rw [hma', hmb', hma, hmb]
            have hcap_d1 := ih_cap u A B (by omega) (Nat.le_of_lt hA_lt) hB_le_m0 (by grind)
            grind
      have hsuper : ∀ a b, mac (d1 + 1) a + mac (d1 + 1) b ≤ mac (d1 + 1) (a + b) := by
        have aux : ∀ b a, mac (d1 + 1) a + mac (d1 + 1) b ≤ mac (d1 + 1) (a + b) := by
          intro b
          induction b using Nat.strongRecOn with
          | ind b ihb =>
            intro a
            cases b with
            | zero => simp [mac_zero_right]
            | succ b' =>
              rcases Nat.le_total (b' + 1) a with hba | hab
              · obtain ⟨a', b'', ha', hsum, hmac, _⟩ := hpush a (b' + 1) (by omega) hba
                have hlt_b : b'' < b' + 1 := by omega
                have hrec := ihb b'' hlt_b a'
                rw [hsum] at hrec
                omega
              · by_cases ha0 : a = 0
                · subst ha0; simp [mac_zero_right]
                · obtain ⟨a', b'', ha', hsum, hmac, _⟩ := hpush (b' + 1) a (by omega) hab
                  have hlt_b : b'' < b' + 1 := by omega
                  have hrec := ihb b'' hlt_b a'
                  rw [hsum, Nat.add_comm (b' + 1) a] at hrec
                  omega
        intro a b; exact aux b a
      have hcap : ∀ s a b, d1 + 1 ≤ s → a ≤ binom s (d1 + 1) → b ≤ binom s (d1 + 1) →
          binom s (d1 + 1) ≤ a + b →
          mac (d1 + 1) a + mac (d1 + 1) b ≤
            mac (d1 + 1) (binom s (d1 + 1)) + mac (d1 + 1) (a + b - binom s (d1 + 1)) := by
        intro s a b hs
        let m := binom s (d1 + 1)
        have aux : ∀ gap a b, m - a = gap → a ≤ m → b ≤ a → m ≤ a + b →
            mac (d1 + 1) a + mac (d1 + 1) b ≤ mac (d1 + 1) m + mac (d1 + 1) (a + b - m) := by
          intro gap
          induction gap using Nat.strongRecOn with
          | ind gap ihg =>
            intro a b hgap ha hba hab
            cases gap with
            | zero =>
              have haeq : a = m := by omega
              have hsub : m + b - m = b := by omega
              rw [haeq, hsub]
              exact Nat.le_refl _
            | succ gap' =>
              have ha_lt : a < m := by omega
              have hb_pos : 0 < b := by omega
              obtain ⟨a', b', ha', hsum, hmac, ha'_le⟩ := hpush a b hb_pos hba
              have ha'_le_m : a' ≤ m := ha'_le s hs ha_lt
              have hgap' : m - a' < gap' + 1 := by omega
              have hrec := ihg (m - a') hgap' a' b' rfl ha'_le_m (by omega) (by omega)
              rw [hsum] at hrec
              omega
        intro ha hb hab
        rcases Nat.le_total b a with hba | hab'
        · exact aux (m - a) a b rfl ha hba hab
        · rw [Nat.add_comm (mac (d1 + 1) a), Nat.add_comm a b]
          exact aux (m - b) b a rfl hb hab' (by omega)
      exact ⟨hsuper, hcap⟩

theorem mac_super {d : Nat} (hd : 1 ≤ d) (a b : Nat) :
    mac d a + mac d b ≤ mac d (a + b) :=
  (mac_super_and_cap d hd).1 a b

theorem mac_cap {d s a b : Nat} (hd : 1 ≤ d) (hs : d ≤ s)
    (ha : a ≤ binom s d) (hb : b ≤ binom s d) (hab : binom s d ≤ a + b) :
    mac d a + mac d b ≤ mac d (binom s d) + mac d (a + b - binom s d) :=
  (mac_super_and_cap d hd).2 s a b hs ha hb hab

/-! ## Upper-shadow deficit `phi` and its subadditivity & single-block bound -/

def phi (v j D : Nat) : Nat :=
  binom (v + j) (j + 1) - mac j (binom (v + j - 1) j - D)

theorem mac_le_binom_top {v j D : Nat} (hv : 1 ≤ v) (hj : 1 ≤ j) :
    mac j (binom (v + j - 1) j - D) ≤ binom (v + j) (j + 1) := by
  have h1 : binom (v + j - 1) j - D ≤ binom (v + j - 1) j := Nat.sub_le _ _
  have h2 := mac_mono (d := j) h1
  have h3 : mac j (binom (v + j - 1) j) = binom (v + j) (j + 1) := by
    have heq : v + j - 1 + 1 = v + j := by omega
    rw [mac_binom hj (by omega), heq]
  omega

theorem phi_subadd {v j D1 D2 : Nat} (hv : 1 ≤ v) (hj : 1 ≤ j)
    (hsum : D1 + D2 ≤ binom (v + j - 1) j) :
    phi v j (D1 + D2) ≤ phi v j D1 + phi v j D2 := by
  unfold phi
  let m := binom (v + j - 1) j
  let top := binom (v + j) (j + 1)
  have htop : mac j m = top := by
    have heq : v + j - 1 + 1 = v + j := by omega
    rw [mac_binom hj (by omega), heq]
  have hcap := mac_cap hj (s := v + j - 1) (by omega)
    (a := m - D1) (b := m - D2) (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega)
  have heq : (m - D1) + (m - D2) - m = m - (D1 + D2) := by omega
  rw [heq, htop] at hcap
  have h1 := mac_le_binom_top (D := D1) hv hj
  have h2 := mac_le_binom_top (D := D2) hv hj
  have h3 := mac_le_binom_top (D := D1 + D2) hv hj
  grind

/-- Pure arithmetic step lemma: for `j ≥ 1`, `u ≥ j`, `a ≤ binom u j`,
    `mac j a + a + binom u (j - 1) ≤ mac j (a + binom u (j - 1))`. -/
theorem mac_step_binom : ∀ (j u a : Nat), 1 ≤ j → j ≤ u → a ≤ binom u j →
    mac j a + a + binom u (j - 1) ≤ mac j (a + binom u (j - 1))
  | 0, _, _, hj, _, _ => by omega
  | 1, u, a, _, _, _ => by
    rw [binom_zero_right, mac_one, mac_one]
    have hpas : binom (a + 1 + 1) 2 = binom (a + 1) 1 + binom (a + 1) 2 := binom_succ_succ (a + 1) 1
    rw [binom_one_right] at hpas
    omega
  | j + 2, u, a, _, hu, ha => by
    have haux : ∀ k u a, u = (j + 2) + k → a ≤ binom u (j + 2) →
        mac (j + 2) a + a + binom u (j + 1) ≤ mac (j + 2) (a + binom u (j + 1)) := by
      intro k
      induction k with
      | zero =>
        intro u a hu_eq ha'
        subst hu_eq
        simp only [Nat.add_zero] at ha' ⊢
        rw [binom_self] at ha'
        cases a with
        | zero =>
          rw [mac_zero_right]
          have hge := mac_add_ge (d := j + 2) (a := 0) (r := binom (j + 2) (j + 1)) (by omega)
          rw [mac_zero_right] at hge
          omega
        | succ a' =>
          have ha1 : a' = 0 := by omega
          subst ha1
          have hsum : 1 + binom (j + 2) (j + 1) = binom (j + 3) (j + 2) := by
            rw [binom_succ_succ (j + 2) (j + 1), binom_self]; omega
          rw [hsum, mac_binom (by omega) (by omega)]
          have hm1 : mac (j + 2) 1 = 1 := by
            have h1 := mac_binom (d := j + 2) (u := j + 2) (by omega) (Nat.le_refl _)
            rw [binom_self, binom_self] at h1
            exact h1
          rw [hm1]
          have htop : binom (j + 4) (j + 3) = binom (j + 3) (j + 2) + binom (j + 3) (j + 3) :=
            binom_succ_succ (j + 3) (j + 2)
          rw [binom_self] at htop
          grind
      | succ k ihk =>
        intro u a hu_eq ha'
        let u0 := (j + 2) + k
        have hu_succ : u = u0 + 1 := by omega
        rw [hu_succ] at ha' ⊢
        rcases Nat.lt_or_eq_of_le ha' with ha_lt | ha_eq
        · by_cases hge : binom u0 (j + 2) ≤ a
          · let A := a - binom u0 (j + 2)
            have hA_lt : A < binom u0 (j + 1) := by
              rw [binom_succ_succ] at ha_lt
              change a - binom u0 (j + 2) < binom u0 (j + 1)
              have : binom u0 (j + 1 + 1) = binom u0 (j + 2) := rfl
              rw [this] at ha_lt
              omega
            have ha_decomp : a = binom u0 (j + 2) + A := by
              change a = binom u0 (j + 2) + (a - binom u0 (j + 2)); omega
            have hma : mac (j + 2) a = binom (u0 + 1) (j + 3) + mac (j + 1) A := by
              rw [ha_decomp, mac_add_binom_lt (by omega) (by omega) hA_lt]
            have hsum_eq : a + binom (u0 + 1) (j + 1) =
                binom (u0 + 1) (j + 2) + (A + binom u0 j) := by
              rw [binom_succ_succ u0 (j + 1), binom_succ_succ u0 j]
              have : binom u0 (j + 1 + 1) = binom u0 (j + 2) := rfl
              rw [this]
              omega
            have hrem_lt : A + binom u0 j < binom (u0 + 1) (j + 1) := by
              rw [binom_succ_succ u0 j]; omega
            have hma_sum : mac (j + 2) (a + binom (u0 + 1) (j + 1)) =
                binom (u0 + 2) (j + 3) + mac (j + 1) (A + binom u0 j) := by
              rw [hsum_eq, mac_add_binom_lt (by omega) (by omega) hrem_lt]
            have houter := mac_step_binom (j + 1) u0 A (by omega) (by omega) (Nat.le_of_lt hA_lt)
            simp only [Nat.add_sub_cancel] at houter
            have hpascal1 : binom (u0 + 2) (j + 3) = binom (u0 + 1) (j + 2) + binom (u0 + 1) (j + 3) :=
              binom_succ_succ (u0 + 1) (j + 2)
            rw [hma, hma_sum, hpascal1]
            have hpas2 : binom (u0 + 1) (j + 2) = binom u0 (j + 1) + binom u0 (j + 2) :=
              binom_succ_succ u0 (j + 1)
            have hpas3 : binom (u0 + 1) (j + 1) = binom u0 j + binom u0 (j + 1) :=
              binom_succ_succ u0 j
            omega
          · have ha_le0 : a ≤ binom u0 (j + 2) := Nat.le_of_lt (Nat.lt_of_not_ge hge)
            have hinner := ihk u0 a rfl ha_le0
            have hsplit : a + binom (u0 + 1) (j + 1) = (a + binom u0 (j + 1)) + binom u0 j := by
              rw [binom_succ_succ]; omega
            have hstep := mac_add_ge (d := j + 2) (a := a + binom u0 (j + 1)) (r := binom u0 j) (by omega)
            rw [hsplit]
            omega
        · rw [ha_eq]
          have hsum : binom (u0 + 1) (j + 2) + binom (u0 + 1) (j + 1) = binom (u0 + 2) (j + 2) := by
            rw [binom_succ_succ (u0 + 1) (j + 1)]; grind
          rw [hsum, mac_binom (by omega) (by omega), mac_binom (by omega) (by omega)]
          have hpascal : binom (u0 + 3) (j + 3) = binom (u0 + 2) (j + 2) + binom (u0 + 2) (j + 3) :=
            binom_succ_succ (u0 + 2) (j + 2)
          grind
    have hsub : j + 2 - 1 = j + 1 := rfl
    rw [hsub]
    exact haux (u - (j + 2)) u a (by omega) ha

theorem phi_step_v {v j D : Nat} (hv : 1 ≤ v) (hj : 1 ≤ j) (hD : D ≤ binom (v + j - 1) j) :
    phi (v + 1) j D ≤ phi v j D + D := by
  unfold phi
  let u := v + j - 1
  let a := binom u j - D
  have hu : j ≤ u := by omega
  have ha : a ≤ binom u j := Nat.sub_le _ _
  have hstep := mac_step_binom j u a hj hu ha
  have hu1 : v + 1 + j - 1 = u + 1 := by omega
  have hu2 : v + 1 + j = u + 2 := by omega
  have hu0 : v + j = u + 1 := by omega
  rw [hu1, hu2, hu0]
  have hsum_a : a + binom u (j - 1) = binom (u + 1) j - D := by
    cases j with
    | zero => omega
    | succ j' =>
      rw [binom_succ_succ]
      grind
  rw [hsum_a] at hstep
  have htop : binom (u + 2) (j + 1) = binom (u + 1) j + binom (u + 1) (j + 1) :=
    binom_succ_succ (u + 1) j
  have hle1 : mac j a ≤ binom (u + 1) (j + 1) := by
    have := mac_le_binom_top (v := v) (j := j) (D := D) hv hj
    rw [hu0] at this
    exact this
  have hle2 : mac j (binom (u + 1) j - D) ≤ binom (u + 2) (j + 1) := by
    have := mac_le_binom_top (v := v + 1) (j := j) (D := D) (by omega) hj
    rw [hu1, hu2] at this
    exact this
  change binom (u + 2) (j + 1) - mac j (binom (u + 1) j - D) ≤
    binom (u + 1) (j + 1) - mac j a + D
  omega

/-- Pure-arithmetic single-block upper-shadow bound (replaces forward Macaulay minimality!):
    `phi v j (binom s j) ≤ (v + j - s) * binom s j + binom s (j + 1)`
    for all `j ≥ 1`, `s ≥ j`, `v ≥ 1`, and `s - j + 1 ≤ v`. -/
theorem phi_binom_bound {v j s : Nat} (hv : 1 ≤ v) (hj : 1 ≤ j) (hs : j ≤ s)
    (hvs : s ≤ v + j - 1) :
    phi v j (binom s j) ≤ (v + j - s) * binom s j + binom s (j + 1) := by
  have haux : ∀ k v', v' = (s + 1 - j) + k →
      phi v' j (binom s j) ≤ (v' + j - s) * binom s j + binom s (j + 1) := by
    intro k
    induction k with
    | zero =>
      intro v' hv_eq
      unfold phi
      have heq1 : v' + j - 1 = s := by omega
      have heq2 : v' + j = s + 1 := by omega
      have heq3 : v' + j - s = 1 := by omega
      rw [heq1, heq2]
      have hsub1 : s + 1 - s = 1 := by omega
      rw [hsub1, Nat.sub_self, mac_zero_right, Nat.sub_zero, Nat.one_mul, binom_succ_succ]
      exact Nat.le_refl _
    | succ k ihk =>
      intro v' hv_eq
      let v0 := (s + 1 - j) + k
      have hv_succ : v' = v0 + 1 := by omega
      have hv0_pos : 1 ≤ v0 := by omega
      have hD : binom s j ≤ binom (v0 + j - 1) j := binom_mono_left (by omega)
      have h1 := phi_step_v hv0_pos hj hD
      have h2 := ihk v0 rfl
      rw [hv_succ]
      have hmul : (v0 + 1 + j - s) * binom s j = (v0 + j - s) * binom s j + binom s j := by
        have : v0 + 1 + j - s = (v0 + j - s) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      omega
  exact haux (v - (s + 1 - j)) v (by omega)

/-! ## 2-term shift, degree-2 triangle arithmetic, and 3-term shift -/

/-- 2-term Macaulay shift: `mac d a + min a (mac (d - 1) b) ≤ mac d (a + b)` for `d ≥ 2`. -/
theorem mac_add_min {d : Nat} (hd : 2 ≤ d) (a b : Nat) :
    mac d a + min a (mac (d - 1) b) ≤ mac d (a + b) := by
  cases d with
  | zero => omega
  | succ d' =>
    cases d' with
    | zero => omega
    | succ d'' =>
      let d1 := d'' + 1
      have hd1 : 1 ≤ d1 := Nat.succ_le_succ (Nat.zero_le _)
      change mac (d1 + 1) a + min a (mac (d1 + 1 - 1) b) ≤ mac (d1 + 1) (a + b)
      simp only [Nat.add_sub_cancel]
      cases a with
      | zero => simp [mac_zero_right]
      | succ a' =>
        let a := a' + 1
        let u := findLead (d1 + 1) a
        let A := a - binom u (d1 + 1)
        have hu_ge : d1 + 1 ≤ u := findLead_ge_of_pos (by omega) (by omega)
        have hu_le : binom u (d1 + 1) ≤ a := findLead_le (by omega)
        have hu_lt : a < binom (u + 1) (d1 + 1) := findLead_lt_succ (by omega)
        have hA_lt : A < binom u d1 := by
          rw [binom_succ_succ] at hu_lt
          change a - binom u (d1 + 1) < binom u d1
          omega
        have ha_eq : a = binom u (d1 + 1) + A := by
          change a = binom u (d1 + 1) + (a - binom u (d1 + 1))
          omega
        have hma : mac (d1 + 1) a = binom (u + 1) (d1 + 2) + mac d1 A := by
          rw [ha_eq, mac_add_binom_lt hd1 hu_ge hA_lt]
        let m0 := binom u d1
        by_cases hb_ge : m0 ≤ b
        · have hle_sum : binom (u + 1) (d1 + 1) + A ≤ a + b := by
            rw [binom_succ_succ]; omega
          have hmono := mac_mono (d := d1 + 1) hle_sum
          have hA_lt2 : A < binom (u + 1) d1 :=
            Nat.lt_of_lt_of_le hA_lt (binom_mono_left_step u d1)
          rw [mac_add_binom_lt hd1 (by omega) hA_lt2] at hmono
          have hpascal : binom (u + 2) (d1 + 2) = binom (u + 1) (d1 + 1) + binom (u + 1) (d1 + 2) :=
            binom_succ_succ (u + 1) (d1 + 1)
          have hmin : min a (mac d1 b) ≤ a := Nat.min_le_left _ _
          have h1 : u + 1 + 1 = u + 2 := rfl
          rw [h1] at hmono
          grind
        · have hb_lt : b < m0 := Nat.lt_of_not_ge hb_ge
          have hmin : min a (mac d1 b) ≤ mac d1 b := Nat.min_le_right _ _
          by_cases hAB : A + b < m0
          · have hsum_eq : a + b = binom u (d1 + 1) + (A + b) := by omega
            rw [hsum_eq, mac_add_binom_lt hd1 hu_ge hAB, hma]
            have := mac_super hd1 A b
            omega
          · let r := A + b - m0
            have hr_lt : r < binom (u + 1) d1 := by
              have : r < m0 := by change A + b - m0 < m0; omega
              exact Nat.lt_of_lt_of_le this (binom_mono_left_step u d1)
            have hsum_eq : a + b = binom (u + 1) (d1 + 1) + r := by
              rw [binom_succ_succ]; change a + b = binom u d1 + binom u (d1 + 1) + (A + b - m0); omega
            rw [hsum_eq, mac_add_binom_lt hd1 (by omega) hr_lt, hma]
            have hcap := mac_cap hd1 (s := u) (by omega)
              (Nat.le_of_lt hA_lt) (Nat.le_of_lt hb_lt) (by omega)
            rw [mac_binom hd1 (by omega)] at hcap
            have hpascal : binom (u + 2) (d1 + 2) = binom (u + 1) (d1 + 1) + binom (u + 1) (d1 + 2) :=
              binom_succ_succ (u + 1) (d1 + 1)
            have h1 : u + 1 + 1 = u + 2 := rfl
            rw [h1]
            grind

/-- Exact single-step jump of `mac 2`: for `y = binom v 2 + B` (`v ≥ 2`, `B < v`),
    `mac 2 (y + 1) = mac 2 y + (B + 1)`. -/
theorem mac_two_step (v B : Nat) (hv : 2 ≤ v) (hB : B < v) :
    mac 2 (binom v 2 + B + 1) = mac 2 (binom v 2 + B) + (B + 1) := by
  have h1 := mac_add_binom_lt (d := 1) (u := v) (r := B) (by omega) hv (by rw [binom_one_right]; exact hB)
  have h2 := mac_add_binom_le (d := 1) (u := v) (r := B + 1) (by omega) (by omega) (by omega)
    (by rw [binom_one_right]; omega)
  have heq : binom v 2 + B + 1 = binom v 2 + (B + 1) := by omega
  change mac (1 + 1) (binom v (1 + 1) + B + 1) = mac (1 + 1) (binom v (1 + 1) + B) + (B + 1)
  rw [heq, h2, h1, mac_one, mac_one]
  have hp : binom (B + 2) 2 = binom (B + 1) 1 + binom (B + 1) 2 := binom_succ_succ (B + 1) 1
  rw [binom_one_right] at hp
  have hb2 : B + 1 + 1 = B + 2 := rfl
  rw [hb2]
  omega

/-- Degree-2 triangle-split arithmetic: `mac 2 a + min a (mac 1 b) + b ≤ mac 2 (a + b + 1)`. -/
theorem mac_tri_deg2 (a b : Nat) :
    mac 2 a + min a (mac 1 b) + b ≤ mac 2 (a + b + 1) := by
  cases a with
  | zero =>
    simp only [mac_zero_right, Nat.zero_min, Nat.zero_add]
    have hge := mac_add_ge (d := 2) (a := 0) (r := b + 1) (by omega)
    rw [mac_zero_right, Nat.zero_add] at hge
    omega
  | succ a' =>
    let a := a' + 1
    by_cases hle : mac 1 (b + 1) ≤ a
    · have h2 := mac_add_min (d := 2) (by omega) a (b + 1)
      have hmin1 : min a (mac 1 (b + 1)) = mac 1 (b + 1) := Nat.min_eq_right hle
      have hmin2 : min a (mac 1 b) ≤ mac 1 b := Nat.min_le_right _ _
      have hstep : mac 1 (b + 1) = mac 1 b + (b + 1) := by
        rw [mac_one, mac_one, binom_succ_succ, binom_one_right]; grind
      have heq : a + (b + 1) = a + b + 1 := by omega
      rw [hmin1, heq] at h2
      grind
    · have hlt : a < mac 1 (b + 1) := Nat.lt_of_not_ge hle
      let u := findLead 2 a
      let A := a - binom u 2
      have hu_ge : 2 ≤ u := findLead_ge_of_pos (by omega) (by omega)
      have hu_le : binom u 2 ≤ a := findLead_le (by omega)
      have hu_lt : a < binom (u + 1) 2 := findLead_lt_succ (by omega)
      have hA_lt : A < u := by
        rw [binom_succ_succ, binom_one_right] at hu_lt
        grind
      have ha_eq : a = binom u 2 + A := by grind
      have hb_ge : u ≤ b + 1 := by
        rcases Nat.lt_or_ge (b + 1) u with h2 | h1
        · rw [mac_one] at hlt
          have h3 : binom (b + 2) 2 ≤ binom u 2 := binom_mono_left h2
          grind
        · exact h1
      let r := b + 1 - u
      have hb_eq : b + 1 = u + r := by grind
      have hma : mac 2 a = binom (u + 1) 3 + mac 1 A := by
        rw [ha_eq]
        exact mac_add_binom_lt (d := 1) (by omega) hu_ge (by rw [binom_one_right]; exact hA_lt)
      have hma_shift : mac 2 (binom (u + 1) 2 + A) = mac 2 a + binom (u + 1) 2 := by
        rw [mac_add_binom_lt (d := 1) (by omega) (by omega) (by rw [binom_one_right]; omega), hma]
        have hp : binom (u + 2) 3 = binom (u + 1) 2 + binom (u + 1) 3 := binom_succ_succ (u + 1) 2
        grind
      cases hr0 : r with
      | zero =>
        have hbu : b + 1 = u := by omega
        have hsum_eq : a + b + 1 = binom (u + 1) 2 + A := by
          rw [binom_succ_succ, binom_one_right]; grind
        change mac 2 a + min a (mac 1 b) + b ≤ mac 2 (a + b + 1)
        rw [hsum_eq, hma_shift]
        have hmin : min a (mac 1 b) ≤ mac 1 b := Nat.min_le_right _ _
        have hfb : mac 1 b + b < binom (u + 1) 2 := by
          rw [mac_one, hbu]
          have hp : binom (u + 1) 2 = binom u 1 + binom u 2 := binom_succ_succ u 1
          rw [binom_one_right] at hp
          omega
        omega
      | succ r' =>
        have hsum_eq : a + b + 1 = (binom (u + 1) 2 + A + 1) + r' := by
          rw [binom_succ_succ, binom_one_right]; grind
        change mac 2 a + min a (mac 1 b) + b ≤ mac 2 (a + b + 1)
        rw [hsum_eq]
        have h1 := mac_add_ge (d := 2) (a := binom (u + 1) 2 + A + 1) (r := r') (by omega)
        have h2 := mac_two_step (u + 1) A (by omega) (by omega)
        have hmin : min a (mac 1 b) ≤ a := Nat.min_le_left _ _
        have hp : binom (u + 1) 2 = u + binom u 2 := by
          rw [binom_succ_succ, binom_one_right]
        omega

/-- 3-term Macaulay shift: for all `d ≥ 3` and `a, b, c : Nat`,
    `mac d a + min a (mac (d - 1) b) + min b (mac (d - 2) c) ≤ mac d (a + b + c)`. -/
theorem mac_add_min3 {d : Nat} (hd : 3 ≤ d) (a b c : Nat) :
    mac d a + min a (mac (d - 1) b) + min b (mac (d - 2) c) ≤ mac d (a + b + c) := by
  cases d with
  | zero => omega
  | succ d1 =>
    cases d1 with
    | zero => omega
    | succ d2 =>
      cases d2 with
      | zero => omega
      | succ d3 =>
        let j := d3 + 1
        have hj : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le _)
        change mac (j + 2) a + min a (mac (j + 1) b) + min b (mac j c) ≤ mac (j + 2) (a + b + c)
        cases a with
        | zero =>
          simp only [mac_zero_right, Nat.zero_min, Nat.zero_add]
          have h1 : min b (mac j c) ≤ b := Nat.min_le_left _ _
          have h2 := mac_add_ge (d := j + 2) (a := 0) (r := b + c) (by omega)
          rw [mac_zero_right, Nat.zero_add] at h2
          omega
        | succ a' =>
          let a := a' + 1
          let u := findLead (j + 2) a
          let q := binom u (j + 2)
          let A := a - q
          let m := binom u (j + 1)
          let p := binom (u - 1) (j + 1)
          let ell := binom (u - 1) j
          have hu_ge : j + 2 ≤ u := findLead_ge_of_pos (by omega) (by omega)
          have hq_le : q ≤ a := findLead_le (by omega)
          have ha_lt : a < binom (u + 1) (j + 2) := findLead_lt_succ (by omega)
          have hA_lt : A < m := by
            rw [binom_succ_succ] at ha_lt
            change a - q < binom u (j + 1)
            have : binom u (j + 1 + 1) = q := rfl
            rw [this] at ha_lt
            omega
          have ha_eq : a = q + A := by change a = q + (a - q); omega
          have hm_split : m = p + ell := by
            have hu1 : u = (u - 1) + 1 := by omega
            have htmp := binom_succ_succ (u - 1) j
            rw [← hu1] at htmp
            change binom u (j + 1) = binom (u - 1) (j + 1) + binom (u - 1) j
            omega
          have hhell : mac j ell = m := by
            have hu1 : u - 1 + 1 = u := by omega
            have := mac_binom (d := j) (u := u - 1) hj (by omega)
            rw [hu1] at this
            exact this
          have hgm : mac (j + 1) m = q + m := by
            rw [mac_binom (by omega) (by omega), binom_succ_succ]
            have : binom u (j + 1 + 1) = q := rfl
            rw [this]
            omega
          have hfa : mac (j + 2) a = binom (u + 1) (j + 3) + mac (j + 1) A := by
            rw [ha_eq]
            exact mac_add_binom_lt (d := j + 1) (by omega) hu_ge hA_lt
          have hcore : ∀ b0 c0, b0 ≤ m → c0 ≤ ell →
              mac (j + 2) a + min a (mac (j + 1) b0) + min b0 (mac j c0) ≤
                mac (j + 2) (a + b0 + c0) := by
            intro b0 c0 hb0 hc0
            by_cases hsum : b0 + c0 ≤ m
            · let x := b0 + c0
              have hfx : mac (j + 2) a + mac (j + 1) x ≤ mac (j + 2) (a + x) := by
                by_cases hAx : A + x ≤ m
                · have hax : a + x = q + (A + x) := by omega
                  rw [hax, mac_add_binom_closed (d := j + 1) (by omega) hu_ge hAx, hfa]
                  have := mac_super (d := j + 1) (by omega) A x
                  grind
                · let R := A + x - m
                  have hR_le : R ≤ binom (u + 1) (j + 1) := by
                    have : R ≤ m := by grind
                    exact Nat.le_trans this (binom_mono_left_step u (j + 1))
                  have hax : a + x = binom (u + 1) (j + 2) + R := by
                    rw [binom_succ_succ]; grind
                  rw [hax, mac_add_binom_closed (d := j + 1) (by omega) (by omega) hR_le, hfa]
                  have hcap := mac_cap (d := j + 1) (by omega) (s := u) (by omega)
                    (Nat.le_of_lt hA_lt) hsum (by omega)
                  have hpascal : binom (u + 2) (j + 3) =
                      binom (u + 1) (j + 2) + binom (u + 1) (j + 3) :=
                    binom_succ_succ (u + 1) (j + 2)
                  rw [mac_binom (by omega) (by omega)] at hcap
                  grind
              have h2 := mac_add_min (d := j + 1) (by omega) b0 c0
              simp only [Nat.add_sub_cancel] at h2
              have hmin1 : min a (mac (j + 1) b0) ≤ mac (j + 1) b0 := Nat.min_le_right _ _
              have hassoc : a + b0 + c0 = a + x := by omega
              rw [hassoc]
              grind
            · let B := b0 - p
              let E := b0 + c0 - m
              have hB_le : B ≤ ell := by change b0 - p ≤ ell; omega
              have hb0_eq : b0 = p + B := by change b0 = p + (b0 - p); omega
              have hgb0 : mac (j + 1) b0 = q + mac j B := by
                have hu1 : u - 1 + 1 = u := by omega
                have htmp := mac_add_binom_closed (d := j) (u := u - 1) (r := B) hj (by omega) hB_le
                rw [hu1] at htmp
                rw [hb0_eq]
                exact htmp
              have hclip : min A (mac j B) + mac j c0 ≤ mac j ell + min A (mac j E) := by
                have h1 : min A (mac j B) + mac j c0 ≤ A + mac j ell := by
                  have := Nat.min_le_left A (mac j B)
                  have := mac_mono (d := j) hc0
                  omega
                have h2 : min A (mac j B) + mac j c0 ≤ mac j ell + mac j E := by
                  have hml := Nat.min_le_right A (mac j B)
                  have hcap := mac_cap hj (s := u - 1) (by omega) hB_le hc0 (by omega)
                  have hsub : B + c0 - ell = E := by grind
                  rw [hsub] at hcap
                  grind
                omega
              have hmin_a : min a (mac (j + 1) b0) = q + min A (mac j B) := by
                rw [ha_eq, hgb0]; omega
              have hmin_b : min b0 (mac j c0) ≤ mac j c0 := Nat.min_le_right _ _
              have hshift := mac_add_min (d := j + 1) (by omega) A E
              simp only [Nat.add_sub_cancel] at hshift
              have hAE_le : A + E ≤ binom (u + 1) (j + 1) := by
                have hE_le : E ≤ ell := by change b0 + c0 - m ≤ ell; omega
                have hell_le : ell ≤ binom u j := binom_mono_left (by omega)
                rw [binom_succ_succ u j]
                omega
              have hsum_eq : a + b0 + c0 = binom (u + 1) (j + 2) + (A + E) := by
                rw [binom_succ_succ u (j + 1)]
                have : binom u (j + 1 + 1) = q := rfl
                rw [this]
                change a + b0 + c0 = m + q + (A + (b0 + c0 - m))
                omega
              rw [hsum_eq, mac_add_binom_closed (d := j + 1) (by omega) (by omega) hAE_le, hfa, hmin_a]
              have hpascal : binom (u + 2) (j + 3) =
                  binom (u + 1) (j + 2) + binom (u + 1) (j + 3) :=
                binom_succ_succ (u + 1) (j + 2)
              have hq_ell : q + mac j ell = binom (u + 1) (j + 2) := by
                rw [hhell, binom_succ_succ]
                have : binom u (j + 1 + 1) = q := rfl
                rw [this]
                omega
              have h1 : u + 1 + 1 = u + 2 := rfl
              have h2 : j + 1 + 2 = j + 3 := rfl
              rw [h1, h2]
              omega
          let b0 := min b m
          let c0 := min c ell
          have hb0_le : b0 ≤ m := Nat.min_le_right _ _
          have hc0_le : c0 ≤ ell := Nat.min_le_right _ _
          have hbase := hcore b0 c0 hb0_le hc0_le
          have hmin1_eq : min a (mac (j + 1) b) = min a (mac (j + 1) b0) := by
            by_cases hbm : b ≤ m
            · have : b0 = b := Nat.min_eq_left hbm; rw [this]
            · have hmb : m ≤ b := by omega
              have hb0m : b0 = m := Nat.min_eq_right hmb
              rw [hb0m]
              have h1 : a ≤ mac (j + 1) m := by rw [hgm]; omega
              have h2 : a ≤ mac (j + 1) b := Nat.le_trans h1 (mac_mono hmb)
              rw [Nat.min_eq_left h2, Nat.min_eq_left h1]
          have hmin2_diff : min b (mac j c) ≤ min b0 (mac j c0) + (b - b0) := by
            by_cases hce : c ≤ ell
            · have : c0 = c := Nat.min_eq_left hce; rw [this]; omega
            · have hel : ell ≤ c := by omega
              have hc0e : c0 = ell := Nat.min_eq_right hel
              rw [hc0e]
              have h1 : b0 ≤ mac j ell := by rw [hhell]; exact hb0_le
              have h2 : min b0 (mac j ell) = b0 := Nat.min_eq_left h1
              rw [h2]
              have : min b (mac j c) ≤ b := Nat.min_le_left _ _
              omega
          have hstep_rhs : mac (j + 2) (a + b0 + c0) + (b - b0) ≤ mac (j + 2) (a + b + c) := by
            have hle1 : a + b0 + c0 + (b - b0) ≤ a + b + c := by omega
            exact Nat.le_trans (mac_add_ge (by omega)) (mac_mono hle1)
          grind

/-! ## Elementary rank-3 3-class arithmetic (eliminating Swartz 2003 completely!) -/

theorem int_sq_nonneg (t : Int) : 0 ≤ t * t := by
  rcases Int.le_total 0 t with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -t := Int.neg_nonneg_of_nonpos h
    have hmul := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-- Exact 3-variable AM-GM polynomial identity over `Nat`: `27 * x * y * z ≤ (x + y + z)^3`. -/
theorem amgm3_nat (x y z : Nat) : 27 * (x * y * z) ≤ (x + y + z) * (x + y + z) * (x + y + z) := by
  have hInt : (27 : Int) * ((x : Int) * y * z) ≤ ((x : Int) + y + z) * (x + y + z) * (x + y + z) := by
    let X : Int := x
    let Y : Int := y
    let Z : Int := z
    have hX : 0 ≤ X := Int.natCast_nonneg x
    have hY : 0 ≤ Y := Int.natCast_nonneg y
    have hZ : 0 ≤ Z := Int.natCast_nonneg z
    have hsq1 : 0 ≤ (X - Y) * (X - Y) := int_sq_nonneg (X - Y)
    have hsq2 : 0 ≤ (Y - Z) * (Y - Z) := int_sq_nonneg (Y - Z)
    have hsq3 : 0 ≤ (Z - X) * (Z - X) := int_sq_nonneg (Z - X)
    have ht1 : 0 ≤ (X + Y + Z) * ((X - Y) * (X - Y) + (Y - Z) * (Y - Z) + (Z - X) * (Z - X)) :=
      Int.mul_nonneg (by omega) (by omega)
    have ht2 : 0 ≤ X * ((Y - Z) * (Y - Z)) := Int.mul_nonneg hX hsq2
    have ht3 : 0 ≤ Y * ((Z - X) * (Z - X)) := Int.mul_nonneg hY hsq3
    have ht4 : 0 ≤ Z * ((X - Y) * (X - Y)) := Int.mul_nonneg hZ hsq1
    have hid : 2 * ((X + Y + Z) * (X + Y + Z) * (X + Y + Z) - 27 * (X * Y * Z)) =
        (X + Y + Z) * ((X - Y) * (X - Y) + (Y - Z) * (Y - Z) + (Z - X) * (Z - X)) +
        6 * (X * ((Y - Z) * (Y - Z)) + Y * ((Z - X) * (Z - X)) + Z * ((X - Y) * (X - Y))) := by
      grind
    grind
  have hl : ((27 * (x * y * z) : Nat) : Int) = (27 : Int) * ((x : Int) * y * z) := by
    simp [Int.natCast_mul]
  have hr : (((x + y + z) * (x + y + z) * (x + y + z) : Nat) : Int) =
      ((x : Int) + y + z) * (x + y + z) * (x + y + z) := by
    simp [Int.natCast_mul, Int.natCast_add]
  exact Int.ofNat_le.mp (by rw [hl, hr]; exact hInt)

/-- Elementary proof of `g_3 ≤ F_2(g_2)` for 3-class coloopless rank-3 matroids
    `U_{1, A+1} ⊕ U_{1, B+1} ⊕ U_{1, C+1}` (`A, B, C ≥ 1`). -/
theorem rank3_three_class_mac (A B C : Nat) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hg3 : A * B + B * C + C * A < A * B * C) :
    A * B * C - (A * B + B * C + C * A) ≤
      mac 2 (A * B + B * C + C * A - (A + B + C)) := by
  have hA2 : 2 ≤ A := by
    rcases Nat.lt_or_ge A 2 with h | h
    · have h1 : A = 1 := by omega
      subst h1; simp only [Nat.one_mul] at hg3; omega
    · exact h
  have hB2 : 2 ≤ B := by
    rcases Nat.lt_or_ge B 2 with h | h
    · have h1 : B = 1 := by omega
      subst h1; simp only [Nat.mul_one, Nat.one_mul] at hg3
      have : A * C = C * A := Nat.mul_comm A C
      omega
    · exact h
  have hC2 : 2 ≤ C := by
    rcases Nat.lt_or_ge C 2 with h | h
    · have h1 : C = 1 := by omega
      subst h1; simp only [Nat.mul_one, Nat.one_mul] at hg3; omega
    · exact h
  let a := A - 1
  let b := B - 1
  let c := C - 1
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hc1 : 1 ≤ c := by omega
  let g2 := A * B + B * C + C * A - (A + B + C)
  let g3 := A * B * C - (A * B + B * C + C * A)
  have hA_eq : A = a + 1 := by omega
  have hB_eq : B = b + 1 := by omega
  have hC_eq : C = c + 1 := by omega
  have hAB : A * B = a * b + a + b + 1 := by
    rw [hA_eq, hB_eq]; simp [Nat.add_mul, Nat.mul_add]; omega
  have hBC : B * C = b * c + b + c + 1 := by
    rw [hB_eq, hC_eq]; simp [Nat.add_mul, Nat.mul_add]; omega
  have hCA : C * A = c * a + c + a + 1 := by
    rw [hC_eq, hA_eq]; simp [Nat.add_mul, Nat.mul_add]; omega
  have hg2_eq : g2 = a * b + b * c + c * a + (a + b + c) := by
    change A * B + B * C + C * A - (A + B + C) = a * b + b * c + c * a + (a + b + c)
    omega
  have hg3_lt : g3 < a * b * c := by
    have hABC : A * B * C = a * b * c + (a * b + b * c + c * a) + (a + b + c) + 1 := by
      rw [hA_eq, hB_eq, hC_eq]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have : c * a = a * c := Nat.mul_comm c a
      omega
    change A * B * C - (A * B + B * C + C * A) < a * b * c
    omega
  have hp2_le : a * b + b * c + c * a ≤ g2 := by omega
  have hamgm := amgm3_nat (a * b) (b * c) (c * a)
  have hprod : (a * b) * (b * c) * (c * a) = (a * b * c) * (a * b * c) := by grind
  have h27 : 27 * (g3 * g3) ≤ g2 * g2 * g2 := by
    have h1 : g3 * g3 ≤ (a * b * c) * (a * b * c) :=
      Nat.mul_le_mul (Nat.le_of_lt hg3_lt) (Nat.le_of_lt hg3_lt)
    have h2 : 27 * (g3 * g3) ≤ 27 * ((a * b) * (b * c) * (c * a)) := by
      rw [hprod]; exact Nat.mul_le_mul_left 27 h1
    have h3 : (a * b + b * c + c * a) * (a * b + b * c + c * a) * (a * b + b * c + c * a) ≤
        g2 * g2 * g2 :=
      Nat.mul_le_mul (Nat.mul_le_mul hp2_le hp2_le) hp2_le
    exact Nat.le_trans h2 (Nat.le_trans hamgm h3)
  have hg2_pos : 0 < g2 := by
    have : 1 ≤ a * b := Nat.mul_pos ha1 hb1
    omega
  let k := findLead 2 g2
  have hk_ge : 2 ≤ k := findLead_ge_of_pos (by omega) hg2_pos
  have hk_le : binom k 2 ≤ g2 := findLead_le (by omega)
  have hk_lt : g2 < binom (k + 1) 2 := findLead_lt_succ (by omega)
  have h2g2_le : 2 * g2 ≤ (k + 1) * k := by
    have := binom_two_mul (k + 1)
    simp only [Nat.add_sub_cancel] at this
    omega
  have h8g2 : 8 * (g2 * g2 * g2) ≤ ((k + 1) * k) * ((k + 1) * k) * ((k + 1) * k) := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul h2g2_le h2g2_le) h2g2_le
    have h2 : (2 * g2) * (2 * g2) * (2 * g2) = 8 * (g2 * g2 * g2) := by
      have s1 : (2 * g2) * (2 * g2) = 4 * (g2 * g2) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc g2 2 g2, Nat.mul_comm g2 2, Nat.mul_assoc 2 g2 g2, ← Nat.mul_assoc]
      rw [s1, Nat.mul_assoc, ← Nat.mul_assoc (g2 * g2) 2 g2, Nat.mul_comm (g2 * g2) 2,
          Nat.mul_assoc 2 (g2 * g2) g2, ← Nat.mul_assoc]
    rw [h2] at h1
    exact h1
  have hquad : (k + 1) * k ≤ 6 * ((k - 1) * (k - 1)) := by
    let m := k - 2
    have hkm : k = m + 2 := by omega
    rw [hkm]
    have hsub1 : m + 2 - 1 = m + 1 := by omega
    rw [hsub1]
    have h1 : (m + 2 + 1) * (m + 2) = m * m + 5 * m + 6 := by
      simp [Nat.add_mul, Nat.mul_add]; omega
    have h2 : 6 * ((m + 1) * (m + 1)) = 6 * (m * m) + 12 * m + 6 := by
      simp [Nat.add_mul, Nat.mul_add]; omega
    omega
  have hcube : ((k + 1) * k) * ((k + 1) * k) * ((k + 1) * k) ≤
      6 * (((k + 1) * k * (k - 1)) * ((k + 1) * k * (k - 1))) := by
    have h1 := Nat.mul_le_mul_left (((k + 1) * k) * ((k + 1) * k)) hquad
    let P := (k + 1) * k
    let Q := k - 1
    have hr : P * P * (6 * (Q * Q)) = 6 * ((P * Q) * (P * Q)) := by grind
    exact Nat.le_trans h1 (Nat.le_of_eq hr)
  have hsq : (6 * g3) * (6 * g3) ≤ (6 * binom (k + 1) 3) * (6 * binom (k + 1) 3) := by
    rw [binom_three_mul k]
    have h6 : 6 * ((6 * g3) * (6 * g3)) = 8 * (27 * (g3 * g3)) := by grind
    have hchain : 6 * ((6 * g3) * (6 * g3)) ≤
        6 * (((k + 1) * k * (k - 1)) * ((k + 1) * k * (k - 1))) := by
      rw [h6]
      exact Nat.le_trans (Nat.mul_le_mul_left 8 h27) (Nat.le_trans h8g2 hcube)
    exact Nat.le_of_mul_le_mul_left hchain (by omega)
  have hle_lead : g3 ≤ binom (k + 1) 3 := by
    rcases Nat.lt_or_ge (binom (k + 1) 3) g3 with hgt | hle
    · have hlt : 6 * binom (k + 1) 3 < 6 * g3 := by omega
      have hlt2 : (6 * binom (k + 1) 3) * (6 * binom (k + 1) 3) < (6 * g3) * (6 * g3) :=
        Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      omega
    · exact hle
  have hlead_mac : binom (k + 1) 3 ≤ mac 2 g2 := by
    have := mac_mono (d := 2) hk_le
    rw [mac_binom (by omega) hk_ge] at this
    exact this
  exact Nat.le_trans hle_lead hlead_mac

end StanleyRank5.Macaulay
