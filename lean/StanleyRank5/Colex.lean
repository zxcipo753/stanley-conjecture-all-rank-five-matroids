import StanleyRank5.SpecGate
import StanleyRank5.Macaulay

namespace StanleyRank5.Colex

open StanleyRank5.SpecGate
open StanleyRank5.Macaulay

/-! ## Pure Macaulay-sequence predicate and colex tuple encoding -/

/-- A nonnegative sequence `c : Nat → Nat` of top degree `d` satisfies Macaulay's growth
    inequalities (`c 0 = 1` and `c (j + 1) ≤ mac j (c j)` for `1 ≤ j < d`). -/
def IsMacSeq (d : Nat) (c : Nat → Nat) : Prop :=
  c 0 = 1 ∧ ∀ j, 1 ≤ j → j < d → c (j + 1) ≤ mac j (c j)

/-- Strictly decreasing list of natural numbers. -/
def StrictlyDec : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => y < x ∧ StrictlyDec (y :: rest)

/-- Weakly decreasing list of natural numbers. -/
def WeaklyDec : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => y ≤ x ∧ WeaklyDec (y :: rest)

/-- Colex rank of a strictly decreasing tuple `b = [b_j, ..., b_1]`:
    `∑_{t=1}^j binom b_t t`. -/
def encodeTuple : List Nat → Nat
  | [] => 0
  | u :: rest => binom u (rest.length + 1) + encodeTuple rest

/-- Inverse of `encodeTuple`: unique strictly decreasing tuple of length `j` with rank `k`. -/
def decodeTuple : Nat → Nat → List Nat
  | 0, _ => []
  | j + 1, k =>
    findLead (j + 1) k :: decodeTuple j (k - binom (findLead (j + 1) k) (j + 1))

theorem decodeTuple_length : ∀ j k, (decodeTuple j k).length = j
  | 0, _ => rfl
  | j + 1, k => by
    unfold decodeTuple
    simp [decodeTuple_length j]

theorem decodeTuple_head_lt {j k bound : Nat} (hj : 1 ≤ j) (hk : k < binom bound j) :
    ∀ u rest, decodeTuple j k = u :: rest → u < bound := by
  cases j with
  | zero => omega
  | succ j' =>
    intro u rest hdec
    unfold decodeTuple at hdec
    injection hdec with hu _
    subst hu
    have hle : binom (findLead (j' + 1) k) (j' + 1) ≤ k := findLead_le (by omega)
    rcases Nat.lt_or_ge (findLead (j' + 1) k) bound with hlt | hge
    · exact hlt
    · have := binom_mono_left (k := j' + 1) hge
      omega

theorem decodeTuple_strictlyDec : ∀ j k, StrictlyDec (decodeTuple j k)
  | 0, _ => trivial
  | 1, _ => trivial
  | j + 2, k => by
    unfold decodeTuple
    let u := findLead (j + 2) k
    let r := k - binom u (j + 2)
    have hlt_succ : k < binom (u + 1) (j + 2) := findLead_lt_succ (by omega)
    have hle : binom u (j + 2) ≤ k := findLead_le (by omega)
    have hr_lt : r < binom u (j + 1) := by
      rw [binom_succ_succ] at hlt_succ; grind
    have ih := decodeTuple_strictlyDec (j + 1) r
    cases hsub : decodeTuple (j + 1) r with
    | nil =>
      have := decodeTuple_length (j + 1) r
      rw [hsub] at this; simp at this
    | cons v rest =>
      have hv_lt : v < u := decodeTuple_head_lt (by omega) hr_lt v rest hsub
      rw [hsub] at ih
      exact ⟨hv_lt, ih⟩

theorem encode_decode : ∀ j k, (1 ≤ j ∨ k = 0) → encodeTuple (decodeTuple j k) = k
  | 0, k, h => by
    rcases h with h1 | h2
    · omega
    · subst h2; rfl
  | 1, k, _ => by
    unfold decodeTuple encodeTuple
    have hfl : findLead 1 k = k := by
      apply findLead_eq_of_bounds (by omega) (by omega)
      · rw [binom_one_right]; exact Nat.le_refl _
      · rw [binom_one_right]; omega
    rw [hfl]
    simp [binom_one_right, encodeTuple, decodeTuple]
  | j + 2, k, _ => by
    unfold decodeTuple encodeTuple
    rw [decodeTuple_length, encode_decode (j + 1) _ (Or.inl (by omega))]
    have hle : binom (findLead (j + 2) k) (j + 2) ≤ k := findLead_le (by omega)
    grind

theorem strictlyDec_head_ge_length : ∀ {u : Nat} {rest : List Nat},
    StrictlyDec (u :: rest) → rest.length ≤ u
  | _, [], _ => Nat.zero_le _
  | u, v :: rest, ⟨hvu, hrest⟩ => by
    have ih := strictlyDec_head_ge_length hrest
    simp only [List.length_cons]
    omega

theorem encodeTuple_lt_of_head_lt : ∀ {u : Nat} {rest : List Nat} {bound : Nat},
    StrictlyDec (u :: rest) → u < bound →
    encodeTuple (u :: rest) < binom bound (rest.length + 1)
  | u, [], bound, _, hub => by
    simp only [encodeTuple, List.length_nil, Nat.zero_add, binom_one_right, Nat.add_zero]
    exact hub
  | u, v :: rest, bound, ⟨hvu, hrest⟩, hub => by
    have ih := encodeTuple_lt_of_head_lt hrest hvu
    unfold encodeTuple
    have hpas : binom (u + 1) (rest.length + 2) =
        binom u (rest.length + 1) + binom u (rest.length + 2) :=
      binom_succ_succ u (rest.length + 1)
    have hmono : binom (u + 1) (rest.length + 2) ≤ binom bound (rest.length + 2) :=
      binom_mono_left hub
    simp only [List.length_cons] at ih ⊢
    grind

theorem decode_encode : ∀ {b : List Nat}, StrictlyDec b →
    decodeTuple b.length (encodeTuple b) = b
  | [], _ => rfl
  | [u], _ => by
    simp only [List.length_singleton, encodeTuple, List.length_nil, Nat.zero_add, binom_one_right, Nat.add_zero]
    unfold decodeTuple
    have hfl : findLead 1 u = u := by
      apply findLead_eq_of_bounds (by omega) (by omega)
      · rw [binom_one_right]; exact Nat.le_refl _
      · rw [binom_one_right]; omega
    rw [hfl]
    simp [decodeTuple]
  | u :: v :: rest, ⟨hvu, hrest⟩ => by
    have hlt := encodeTuple_lt_of_head_lt hrest hvu
    have hge := strictlyDec_head_ge_length (u := u) (rest := v :: rest) ⟨hvu, hrest⟩
    have hfl : findLead (rest.length + 2) (encodeTuple (u :: v :: rest)) = u := by
      apply findLead_eq_of_bounds (by omega) (by simp at hge; omega)
      · unfold encodeTuple; simp only [List.length_cons]; grind
      · unfold encodeTuple; simp only [List.length_cons]; rw [binom_succ_succ]; grind
    simp only [List.length_cons]
    unfold decodeTuple
    have hlen : rest.length + 1 + 1 = rest.length + 2 := rfl
    rw [hlen, hfl]
    have hsub : encodeTuple (u :: v :: rest) - binom u (rest.length + 2) = encodeTuple (v :: rest) := by
      change binom u (rest.length + 2) + encodeTuple (v :: rest) - binom u (rest.length + 2) =
        encodeTuple (v :: rest)
      omega
    rw [hsub]
    have ih := decode_encode hrest
    simp only [List.length_cons] at ih
    rw [ih]

theorem encodeTuple_eq_zero_of_head_eq : ∀ {u : Nat} {rest : List Nat},
    StrictlyDec (u :: rest) → u = rest.length → encodeTuple (u :: rest) = 0
  | _, [], _, h => by simp [encodeTuple, h, binom_one_right]
  | u, v :: rest, ⟨hvu, hrest⟩, h => by
    have hv_ge := strictlyDec_head_ge_length hrest
    have hv_eq : v = rest.length := by simp only [List.length_cons] at h; omega
    have ih := encodeTuple_eq_zero_of_head_eq hrest hv_eq
    unfold encodeTuple
    simp only [List.length_cons] at h ⊢
    rw [binom_eq_zero_of_lt (by omega), ih]

theorem encodeTuple_append_zero : ∀ b : List Nat,
    encodeTuple (b ++ [0]) = encodeTuple (b.map (· + 1)) - encodeTuple (b.map (· + 1)) +
      (match b with | [] => 0 | _ => encodeTuple (b ++ [0])) := by
  intro b; cases b <;> simp [encodeTuple, binom_one_right]

/-- Exact shift-up identity connecting `mac` and `encodeTuple`:
    for every nonempty strictly decreasing `b`,
    `mac b.length (encodeTuple b) = encodeTuple (b.map (· + 1) ++ [0])`. -/
theorem mac_encodeTuple : ∀ {b : List Nat}, StrictlyDec b → b ≠ [] →
    mac b.length (encodeTuple b) = encodeTuple (b.map (· + 1) ++ [0])
  | [], _, hne => absurd rfl hne
  | [u], _, _ => by
    simp [encodeTuple, binom_one_right, mac_one]
  | u :: v :: rest, ⟨hvu, hrest⟩, _ => by
    have hge := strictlyDec_head_ge_length (u := u) (rest := v :: rest) ⟨hvu, hrest⟩
    simp only [List.length_cons] at hge ⊢
    rcases Nat.eq_or_lt_of_le hge with heq | hlt
    · have hz1 : encodeTuple (u :: v :: rest) = 0 :=
        encodeTuple_eq_zero_of_head_eq ⟨hvu, hrest⟩ (by simp [heq])
      have hsd2 : StrictlyDec ((u :: v :: rest).map (· + 1) ++ [0]) := by
        have aux : ∀ l : List Nat, StrictlyDec l → StrictlyDec (l.map (· + 1) ++ [0]) := by
          intro l
          induction l with
          | nil => intro _; trivial
          | cons a l' ihl =>
            cases l' with
            | nil =>
              intro _
              change 0 < a + 1 ∧ True
              exact ⟨by omega, trivial⟩
            | cons b' l'' =>
              intro ⟨hba, hl'⟩
              have ih' := ihl hl'
              change b' + 1 < a + 1 ∧ StrictlyDec ((b' + 1) :: (l''.map (· + 1) ++ [0]))
              exact ⟨by omega, ih'⟩
        exact aux (u :: v :: rest) ⟨hvu, hrest⟩
      have hz2 : encodeTuple ((u :: v :: rest).map (· + 1) ++ [0]) = 0 := by
        simp only [List.map_cons, List.cons_append] at hsd2 ⊢
        apply encodeTuple_eq_zero_of_head_eq hsd2
        simp [heq]
      rw [hz1, mac_zero_right, hz2]
    · have hr_lt := encodeTuple_lt_of_head_lt hrest hvu
      have ih := mac_encodeTuple hrest (List.cons_ne_nil v rest)
      simp only [List.length_cons] at hr_lt ih
      have hdec : encodeTuple (u :: v :: rest) =
          binom u (rest.length + 2) + encodeTuple (v :: rest) := rfl
      rw [hdec]
      have hmac := mac_add_binom_lt (d := rest.length + 1) (u := u) (r := encodeTuple (v :: rest))
        (by omega) (by omega) hr_lt
      have hlen2 : rest.length + 1 + 1 = rest.length + 2 := rfl
      rw [hlen2, hmac, ih]
      simp only [List.map_cons, List.cons_append, encodeTuple, List.length_append, List.length_map,
        List.length_cons, List.length_nil]

inductive ListLe : List Nat → List Nat → Prop
  | nil : ListLe [] []
  | cons {a b : Nat} {l1 l2 : List Nat} : a ≤ b → ListLe l1 l2 → ListLe (a :: l1) (b :: l2)

theorem listLe_length_eq : ∀ {l1 l2 : List Nat}, ListLe l1 l2 → l1.length = l2.length
  | _, _, ListLe.nil => rfl
  | _, _, ListLe.cons _ h => by simp [listLe_length_eq h]

theorem encodeTuple_mono_listLe : ∀ {b1 b2 : List Nat},
    ListLe b1 b2 → encodeTuple b1 ≤ encodeTuple b2
  | [], [], ListLe.nil => Nat.le_refl 0
  | u1 :: r1, u2 :: r2, ListLe.cons hu hrest => by
    have hlen : r1.length = r2.length := listLe_length_eq hrest
    have h1 : binom u1 (r1.length + 1) ≤ binom u2 (r2.length + 1) := by
      rw [hlen]; exact binom_mono_left hu
    have h2 := encodeTuple_mono_listLe hrest
    unfold encodeTuple
    omega

theorem encodeTuple_append_le : ∀ (p : List Nat) (a b : Nat),
    a ≤ b → encodeTuple (p ++ [a]) ≤ encodeTuple (p ++ [b])
  | [], a, b, hab => by simp [encodeTuple, binom_one_right, hab]
  | u :: rest, a, b, hab => by
    simp only [List.cons_append, encodeTuple, List.length_append, List.length_cons, List.length_nil]
    have := encodeTuple_append_le rest a b hab
    omega

/-! ## Bijection between `Monomial m` and bounded weakly decreasing lists -/

/-- Shift a weakly decreasing list `[i_{j-1}, ..., i_0]` up to strictly decreasing
    `[i_{j-1} + (j - 1), ..., i_0 + 0]`. -/
def shiftUp : List Nat → List Nat
  | [] => []
  | x :: rest => (x + rest.length) :: shiftUp rest

/-- Inverse of `shiftUp`. -/
def shiftDown : List Nat → List Nat
  | [] => []
  | x :: rest => (x - rest.length) :: shiftDown rest

theorem shiftUp_length : ∀ w : List Nat, (shiftUp w).length = w.length
  | [] => rfl
  | _ :: rest => by simp [shiftUp, shiftUp_length rest]

theorem shiftDown_length : ∀ b : List Nat, (shiftDown b).length = b.length
  | [] => rfl
  | _ :: rest => by simp [shiftDown, shiftDown_length rest]

theorem shiftDown_shiftUp : ∀ w : List Nat, shiftDown (shiftUp w) = w
  | [] => rfl
  | x :: rest => by
    simp only [shiftUp, shiftDown, shiftUp_length, Nat.add_sub_cancel]
    rw [shiftDown_shiftUp rest]

theorem shiftUp_shiftDown : ∀ {b : List Nat}, StrictlyDec b → shiftUp (shiftDown b) = b
  | [], _ => rfl
  | [x], _ => by simp [shiftDown, shiftUp]
  | x :: y :: rest, ⟨hyx, hrest⟩ => by
    have hge := strictlyDec_head_ge_length (u := x) (rest := y :: rest) ⟨hyx, hrest⟩
    have ih := shiftUp_shiftDown hrest
    change ((x - (y :: rest).length) + (shiftDown (y :: rest)).length) :: shiftUp (shiftDown (y :: rest)) =
      x :: y :: rest
    rw [shiftDown_length, ih]
    simp only [List.length_cons] at hge ⊢
    have hsub : x - (rest.length + 1) + (rest.length + 1) = x := by omega
    rw [hsub]

theorem shiftUp_strictlyDec : ∀ {w : List Nat}, WeaklyDec w → StrictlyDec (shiftUp w)
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: rest, ⟨hyx, hrest⟩ => by
    have ih := shiftUp_strictlyDec hrest
    simp only [shiftUp, List.length_cons] at ih ⊢
    exact ⟨by omega, ih⟩

theorem shiftDown_weaklyDec : ∀ {b : List Nat}, StrictlyDec b → WeaklyDec (shiftDown b)
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: rest, ⟨hyx, hrest⟩ => by
    have hge := strictlyDec_head_ge_length hrest
    have ih := shiftDown_weaklyDec hrest
    simp only [shiftDown, List.length_cons] at ih ⊢
    exact ⟨by omega, ih⟩

/-- Build the weakly decreasing list of variable indices of a monomial `u : Monomial m`,
    scanning indices downward from `k - 1` to `0`. -/
def monoToWeakAux {m : Nat} (u : Monomial m) : (k : Nat) → k ≤ m → List Nat
  | 0, _ => []
  | k + 1, hk =>
    List.replicate (u ⟨k, hk⟩) k ++ monoToWeakAux u k (Nat.le_of_lt hk)

def monoToWeak {m : Nat} (u : Monomial m) : List Nat :=
  monoToWeakAux u m (Nat.le_refl m)

/-- Recover a monomial `Monomial m` from a list of variable indices by counting occurrences. -/
def weakToMono (m : Nat) (w : List Nat) : Monomial m :=
  fun i => w.count i.val

theorem monoToWeakAux_lt {m : Nat} (u : Monomial m) :
    ∀ (k : Nat) (hk : k ≤ m) (x : Nat), x ∈ monoToWeakAux u k hk → x < k
  | 0, _, _, hx => by simp [monoToWeakAux] at hx
  | k + 1, hk, x, hx => by
    simp only [monoToWeakAux, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hrec
    · exact Nat.lt_succ_self _
    · exact Nat.lt_trans (monoToWeakAux_lt u k (Nat.le_of_lt hk) x hrec) (Nat.lt_succ_self k)

theorem monoToWeak_lt {m : Nat} (u : Monomial m) {x : Nat} (hx : x ∈ monoToWeak u) : x < m :=
  monoToWeakAux_lt u m (Nat.le_refl m) x hx

theorem weaklyDec_replicate_append (k n : Nat) (rest : List Nat)
    (hrest : WeaklyDec rest) (hlt : ∀ x, x ∈ rest → x ≤ k) :
    WeaklyDec (List.replicate n k ++ rest) := by
  induction n with
  | zero => exact hrest
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append]
    cases h : List.replicate n k ++ rest with
    | nil => trivial
    | cons y ys =>
      rw [h] at ih
      have hy : y ≤ k := by
        have hmem : y ∈ List.replicate n k ++ rest := by rw [h]; exact List.mem_cons_self
        rw [List.mem_append, List.mem_replicate] at hmem
        rcases hmem with ⟨_, rfl⟩ | hr
        · exact Nat.le_refl _
        · exact hlt y hr
      exact ⟨hy, ih⟩

theorem monoToWeakAux_weaklyDec {m : Nat} (u : Monomial m) :
    ∀ (k : Nat) (hk : k ≤ m), WeaklyDec (monoToWeakAux u k hk)
  | 0, _ => trivial
  | k + 1, hk => by
    unfold monoToWeakAux
    apply weaklyDec_replicate_append
    · exact monoToWeakAux_weaklyDec u k (Nat.le_of_lt hk)
    · intro x hx
      exact Nat.le_of_lt (monoToWeakAux_lt u k (Nat.le_of_lt hk) x hx)

theorem monoToWeak_weaklyDec {m : Nat} (u : Monomial m) : WeaklyDec (monoToWeak u) :=
  monoToWeakAux_weaklyDec u m (Nat.le_refl m)

theorem monoToWeakAux_count {m : Nat} (u : Monomial m) :
    ∀ (k : Nat) (hk : k ≤ m) (i : Fin m),
      (monoToWeakAux u k hk).count i.val = if i.val < k then u i else 0
  | 0, _, i => by simp [monoToWeakAux]
  | k + 1, hk, i => by
    unfold monoToWeakAux
    rw [List.count_append, List.count_replicate, monoToWeakAux_count u k (Nat.le_of_lt hk) i]
    by_cases heq : i.val = k
    · have hfin : i = ⟨k, hk⟩ := Fin.ext heq
      subst hfin
      simp
    · by_cases hlt : i.val < k
      · have hne : (k == i.val) = false := by
          cases h : (k == i.val)
          · rfl
          · exfalso; exact heq (Eq.symm (LawfulBEq.eq_of_beq h))
        have hlt2 : i.val < k + 1 := Nat.lt_trans hlt (Nat.lt_succ_self k)
        simp [hlt, hlt2, hne]
      · have hne : (k == i.val) = false := by
          cases h : (k == i.val)
          · rfl
          · exfalso; exact heq (Eq.symm (LawfulBEq.eq_of_beq h))
        have hnot2 : ¬ (i.val < k + 1) := by omega
        simp [hlt, hnot2, hne]

theorem weakToMono_monoToWeak {m : Nat} (u : Monomial m) :
    weakToMono m (monoToWeak u) = u := by
  funext i
  unfold weakToMono monoToWeak
  rw [monoToWeakAux_count u m (Nat.le_refl m) i]
  simp [i.isLt]

theorem weaklyDec_head_ge_mem : ∀ {x : Nat} {rest : List Nat},
    WeaklyDec (x :: rest) → ∀ y, y ∈ rest → y ≤ x
  | _, [], _, _, hy => by simp at hy
  | x, z :: rest, ⟨hzx, hrest⟩, y, hy => by
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hr
    · exact hzx
    · exact Nat.le_trans (weaklyDec_head_ge_mem hrest y hr) hzx

theorem weaklyDec_eq_of_count_eq : ∀ {w1 w2 : List Nat},
    WeaklyDec w1 → WeaklyDec w2 → (∀ x, w1.count x = w2.count x) → w1 = w2
  | [], [], _, _, _ => rfl
  | [], y :: r2, _, _, hc => by
    have := hc y
    simp at this
  | x :: r1, [], _, _, hc => by
    have := hc x
    simp at this
  | x :: r1, y :: r2, hw1, hw2, hc => by
    have hx_in : x ∈ y :: r2 := by
      have hpos : 0 < (y :: r2).count x := by
        rw [← hc x]; simp
      exact List.count_pos_iff.mp hpos
    have hy_in : y ∈ x :: r1 := by
      have hpos : 0 < (x :: r1).count y := by
        rw [hc y]; simp
      exact List.count_pos_iff.mp hpos
    have hxy : x ≤ y := by
      simp only [List.mem_cons] at hx_in
      rcases hx_in with rfl | hr
      · exact Nat.le_refl x
      · exact weaklyDec_head_ge_mem hw2 x hr
    have hyx : y ≤ x := by
      simp only [List.mem_cons] at hy_in
      rcases hy_in with rfl | hr
      · exact Nat.le_refl y
      · exact weaklyDec_head_ge_mem hw1 y hr
    have heq : x = y := Nat.le_antisymm hxy hyx
    subst heq
    have hw1' : WeaklyDec r1 := by cases r1 with | nil => trivial | cons _ _ => exact hw1.2
    have hw2' : WeaklyDec r2 := by cases r2 with | nil => trivial | cons _ _ => exact hw2.2
    have hc' : ∀ z, r1.count z = r2.count z := by
      intro z
      have hz := hc z
      simp only [List.count_cons] at hz
      omega
    rw [weaklyDec_eq_of_count_eq hw1' hw2' hc']

theorem monoToWeak_weakToMono {m : Nat} {w : List Nat}
    (hw : WeaklyDec w) (hlt : ∀ x, x ∈ w → x < m) :
    monoToWeak (weakToMono m w) = w := by
  apply weaklyDec_eq_of_count_eq (monoToWeak_weaklyDec _) hw
  intro x
  by_cases hxm : x < m
  · let i : Fin m := ⟨x, hxm⟩
    have h1 := monoToWeakAux_count (weakToMono m w) m (Nat.le_refl m) i
    change (monoToWeak (weakToMono m w)).count x = if x < m then w.count x else 0 at h1
    simp [hxm] at h1
    exact h1
  · have hnot1 : x ∉ monoToWeak (weakToMono m w) := fun hm => hxm (monoToWeak_lt _ hm)
    have hnot2 : x ∉ w := fun hm => hxm (hlt x hm)
    rw [List.count_eq_zero.mpr hnot1, List.count_eq_zero.mpr hnot2]

theorem foldl_add_shift {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

theorem finRange_sum_eq_aux {m : Nat} (u : Monomial m) :
    ∀ (k : Nat) (hk : k ≤ m),
      ((List.finRange m).take k).foldl (fun acc i => acc + u i) 0 =
        (monoToWeakAux u k hk).length
  | 0, _ => rfl
  | k + 1, hk => by
    have htake : (List.finRange m).take (k + 1) =
        (List.finRange m).take k ++ [⟨k, hk⟩] := by
      apply List.ext_getElem
      · simp [List.length_take]; omega
      · intro idx h1 h2
        simp only [List.getElem_take, List.getElem_finRange]
        by_cases hlt : idx < k
        · have hlen : ((List.finRange m).take k).length = k := by simp; omega
          rw [List.getElem_append_left (by omega)]
          simp
        · have heq : idx = k := by simp [List.length_take] at h1; omega
          have hlen : ((List.finRange m).take k).length = k := by simp; omega
          rw [List.getElem_append_right (by omega)]
          simp [heq]
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil,
        finRange_sum_eq_aux u k (Nat.le_of_lt hk)]
    change (monoToWeakAux u k (Nat.le_of_lt hk)).length + u ⟨k, hk⟩ =
      (List.replicate (u ⟨k, hk⟩) k ++ monoToWeakAux u k (Nat.le_of_lt hk)).length
    simp [Nat.add_comm]

theorem monoToWeak_length {m : Nat} (u : Monomial m) :
    (monoToWeak u).length = monoDeg u := by
  unfold monoToWeak monoDeg
  have := finRange_sum_eq_aux u m (Nat.le_refl m)
  rw [List.take_of_length_le (by simp)] at this
  exact this.symm

theorem monoDeg_weakToMono {m : Nat} {w : List Nat}
    (hw : WeaklyDec w) (hlt : ∀ x, x ∈ w → x < m) :
    monoDeg (weakToMono m w) = w.length := by
  rw [← monoToWeak_length, monoToWeak_weakToMono hw hlt]

/-! ## Sublist shadow step and constructive Macaulay colex compression -/

/-- Drop the last element of a list (returns `[]` on empty or singleton). -/
def dropLastAux : List Nat → List Nat
  | [] => []
  | [_] => []
  | x :: y :: rest => x :: dropLastAux (y :: rest)

theorem dropLastAux_length : ∀ l : List Nat, (dropLastAux l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => by
    simp only [dropLastAux, List.length_cons]
    rw [dropLastAux_length (y :: rest)]
    simp only [List.length_cons]
    omega

theorem dropLastAux_append_last : ∀ {l : List Nat}, l ≠ [] →
    ∃ last, l = dropLastAux l ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨x, rfl⟩
  | x :: y :: rest, _ => by
    obtain ⟨last, h⟩ := dropLastAux_append_last (l := y :: rest) (List.cons_ne_nil y rest)
    refine ⟨last, ?_⟩
    simp only [dropLastAux, List.cons_append]
    rw [← h]

theorem dropLastAux_strictlyDec_ge1 : ∀ {b : List Nat},
    StrictlyDec b → ∀ x, x ∈ dropLastAux b → 1 ≤ x
  | [], _, _, hx => by simp [dropLastAux] at hx
  | [_], _, _, hx => by simp [dropLastAux] at hx
  | a :: b :: rest, ⟨hba, hrest⟩, x, hx => by
    simp only [dropLastAux, List.mem_cons] at hx
    rcases hx with rfl | hr
    · omega
    · exact dropLastAux_strictlyDec_ge1 hrest x hr

theorem dropLastAux_map_pred_strictlyDec : ∀ {b : List Nat},
    StrictlyDec b → StrictlyDec ((dropLastAux b).map (· - 1))
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | a :: b :: c :: rest, ⟨hba, hcb, hrest⟩ => by
    have ih := dropLastAux_map_pred_strictlyDec (b := b :: c :: rest) ⟨hcb, hrest⟩
    simp only [dropLastAux, List.map_cons] at ih ⊢
    exact ⟨by omega, ih⟩

theorem shiftUp_tail_le_dropLast_pred : ∀ {x : Nat} {rest : List Nat},
    WeaklyDec (x :: rest) →
    ListLe (shiftUp rest) ((dropLastAux (shiftUp (x :: rest))).map (· - 1))
  | _, [], _ => ListLe.nil
  | x, y :: rest, ⟨hyx, hrest⟩ => by
    have ih := shiftUp_tail_le_dropLast_pred hrest
    simp only [shiftUp, dropLastAux, List.map_cons, List.length_cons] at ih ⊢
    exact ListLe.cons (by omega) ih

/-- Key 1-step shadow lemma: deleting one element from a weakly decreasing list `w`
    produces a weakly decreasing list `w'` whose `shiftUp` is entrywise `≤`
    `(dropLastAux (shiftUp w)).map (· - 1)`. -/
theorem sublist_one_shiftUp_le : ∀ {w w' : List Nat},
    WeaklyDec w → List.Sublist w' w → w'.length + 1 = w.length →
    ListLe (shiftUp w') ((dropLastAux (shiftUp w)).map (· - 1))
  | [], _, _, _, hlen => by simp at hlen
  | x :: rest, w', hw, hsub, hlen => by
    cases hsub with
    | cons _ hsub' =>
      have heq_len : w'.length = rest.length := by simp at hlen; omega
      have hweq : w' = rest := List.Sublist.eq_of_length hsub' heq_len
      subst hweq
      exact shiftUp_tail_le_dropLast_pred hw
    | cons_cons _ hsub' =>
      rename_i r'
      cases rest with
      | nil =>
        simp at hlen
      | cons y r2 =>
        have hw' : WeaklyDec (y :: r2) := hw.2
        have ih := sublist_one_shiftUp_le hw' hsub' (by simp only [List.length_cons] at hlen ⊢; omega)
        simp only [shiftUp, dropLastAux, List.map_cons, List.length_cons] at ih ⊢
        have hlen_r' : r'.length = r2.length := by simp only [List.length_cons] at hlen; omega
        exact ListLe.cons (by omega) ih

theorem monoToWeakAux_sublist_of_le {m : Nat} {v u : Monomial m} (hdiv : monoDivides v u) :
    ∀ (k : Nat) (hk : k ≤ m),
      List.Sublist (monoToWeakAux v k hk) (monoToWeakAux u k hk)
  | 0, _ => List.Sublist.slnil
  | k + 1, hk => by
    unfold monoToWeakAux
    have hrep : List.Sublist (List.replicate (v ⟨k, hk⟩) k) (List.replicate (u ⟨k, hk⟩) k) := by
      have hle : v ⟨k, hk⟩ ≤ u ⟨k, hk⟩ := hdiv ⟨k, hk⟩
      have aux : ∀ a b : Nat, a ≤ b → List.Sublist (List.replicate a k) (List.replicate b k) := by
        intro a b hab
        induction hab with
        | refl => exact List.Sublist.refl _
        | @step b' _ ih => exact List.Sublist.cons k ih
      exact aux _ _ hle
    exact List.Sublist.append hrep (monoToWeakAux_sublist_of_le hdiv k (Nat.le_of_lt hk))

theorem monoToWeak_sublist_of_divides {m : Nat} {v u : Monomial m} (hdiv : monoDivides v u) :
    List.Sublist (monoToWeak v) (monoToWeak u) :=
  monoToWeakAux_sublist_of_le hdiv m (Nat.le_refl m)

/-- Core constructive Macaulay shadow step: if `monoDeg u = j + 1`, `j ≥ 1`,
    `encodeTuple (shiftUp (monoToWeak u)) < mac j a`, and `v` divides `u` with `monoDeg v = j`,
    then `encodeTuple (shiftUp (monoToWeak v)) < a`. -/
theorem colex_div_step {m j a : Nat} (hj : 1 ≤ j) {u v : Monomial m}
    (hu : monoDeg u = j + 1) (hv : monoDeg v = j) (hdiv : monoDivides v u)
    (hrank : encodeTuple (shiftUp (monoToWeak u)) < mac j a) :
    encodeTuple (shiftUp (monoToWeak v)) < a := by
  let bu := shiftUp (monoToWeak u)
  let bv := shiftUp (monoToWeak v)
  have hsub := monoToWeak_sublist_of_divides hdiv
  have hlen_u : (monoToWeak u).length = j + 1 := by rw [monoToWeak_length, hu]
  have hlen_v : (monoToWeak v).length = j := by rw [monoToWeak_length, hv]
  have hf2 := sublist_one_shiftUp_le (monoToWeak_weaklyDec u) hsub (by omega)
  have hle1 : encodeTuple bv ≤ encodeTuple ((dropLastAux bu).map (· - 1)) :=
    encodeTuple_mono_listLe hf2
  have hsd_u : StrictlyDec bu := shiftUp_strictlyDec (monoToWeak_weaklyDec u)
  have hbu_len : bu.length = j + 1 := by rw [shiftUp_length, hlen_u]
  have hbu_ne : bu ≠ [] := by intro h; rw [h] at hbu_len; simp at hbu_len
  obtain ⟨last, hbu_split⟩ := dropLastAux_append_last hbu_ne
  let cdrop := (dropLastAux bu).map (· - 1)
  have hcdrop_len : cdrop.length = j := by
    simp [cdrop, dropLastAux_length, hbu_len]
  have hcdrop_ne : cdrop ≠ [] := by intro h; rw [h] at hcdrop_len; simp at hcdrop_len; omega
  have hcdrop_sd : StrictlyDec cdrop := dropLastAux_map_pred_strictlyDec hsd_u
  have hmap_back : cdrop.map (· + 1) = dropLastAux bu := by
    have hge1 := dropLastAux_strictlyDec_ge1 hsd_u
    have aux : ∀ l : List Nat, (∀ x, x ∈ l → 1 ≤ x) → (l.map (· - 1)).map (· + 1) = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons]
        have hx : 1 ≤ x := hl x List.mem_cons_self
        have h1 : x - 1 + 1 = x := by omega
        rw [h1, ih (fun y hy => hl y (List.mem_cons_of_mem x hy))]
    exact aux (dropLastAux bu) hge1
  have hmac_cdrop : mac j (encodeTuple cdrop) = encodeTuple (dropLastAux bu ++ [0]) := by
    have h1 := mac_encodeTuple hcdrop_sd hcdrop_ne
    rw [hcdrop_len, hmap_back] at h1
    exact h1
  have hle2 : encodeTuple (dropLastAux bu ++ [0]) ≤ encodeTuple bu := by
    conv => rhs; rw [hbu_split]
    exact encodeTuple_append_le (dropLastAux bu) 0 last (Nat.zero_le last)
  have hmac_lt : mac j (encodeTuple cdrop) < mac j a := by
    rw [hmac_cdrop]
    exact Nat.lt_of_le_of_lt hle2 hrank
  have hcdrop_lt_a : encodeTuple cdrop < a := by
    rcases Nat.lt_or_ge (encodeTuple cdrop) a with hlt | hge
    · exact hlt
    · have := mac_mono (d := j) hge
      omega
  exact Nat.lt_of_le_of_lt hle1 hcdrop_lt_a

/-! ## Compressed colex order ideal `colexIdeal` and nesting -/

/-- `k`-th degree-`j` monomial in colex order on `m` variables. -/
def colexMono (m j k : Nat) : Monomial m :=
  weakToMono m (shiftDown (decodeTuple j k))

/-- First `cnt` degree-`j` monomials in colex order on `m` variables. -/
def colexLayer (m j cnt : Nat) : List (Monomial m) :=
  (List.range cnt).map (colexMono m j)

/-- Compressed colex order ideal for `(c 0, c 1, ..., c d)` on `m` variables. -/
def colexIdeal (m d : Nat) (c : Nat → Nat) : List (Monomial m) :=
  (List.range (d + 1)).flatMap (fun j => colexLayer m j (c j))

theorem isMacSeq_le_binom {m d : Nat} {c : Nat → Nat} (hmac : IsMacSeq d c) (hm : c 1 ≤ m) :
    ∀ j, 1 ≤ j → j ≤ d → c j ≤ binom (m + j - 1) j := by
  intro j hj hjd
  induction j with
  | zero => omega
  | succ j' ih =>
    cases j' with
    | zero =>
      have h1 : m + 1 - 1 = m := by omega
      rw [h1, binom_one_right]
      exact hm
    | succ j'' =>
      have hstep := hmac.2 (j'' + 1) (by omega) (by omega)
      have hprev := ih (by omega) (by omega)
      have hmono := mac_mono (d := j'' + 1) hprev
      by_cases hm0 : m = 0
      · subst hm0
        have hc1 : c 1 = 0 := by omega
        have hcz : ∀ t, 1 ≤ t → t ≤ d → c t = 0 := by
          intro t ht htd
          induction t with
          | zero => omega
          | succ t' iht =>
            cases t' with
            | zero => exact hc1
            | succ t'' =>
              have := hmac.2 (t'' + 1) (by omega) (by omega)
              rw [iht (by omega) (by omega), mac_zero_right] at this
              omega
        rw [hcz (j'' + 2) (by omega) hjd]
        exact Nat.zero_le _
      · have hmb : mac (j'' + 1) (binom (m + (j'' + 1) - 1) (j'' + 1)) =
            binom (m + (j'' + 2) - 1) (j'' + 2) := by
          have heq : m + (j'' + 1) - 1 + 1 = m + (j'' + 2) - 1 := by omega
          rw [mac_binom (by omega) (by omega), heq]
        grind

theorem shiftDown_decode_lt {m j k : Nat} (hj : 1 ≤ j) (hk : k < binom (m + j - 1) j) :
    ∀ x, x ∈ shiftDown (decodeTuple j k) → x < m := by
  have hsd := decodeTuple_strictlyDec j k
  have hlen := decodeTuple_length j k
  have hwd := shiftDown_weaklyDec hsd
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · subst hm0
      rw [Nat.zero_add, binom_eq_zero_of_lt (by omega)] at hk
      omega
    · exact hmpos
  cases hdec : decodeTuple j k with
  | nil => rw [hdec] at hlen; simp at hlen; omega
  | cons u rest =>
    have hu_lt : u < m + j - 1 := decodeTuple_head_lt hj hk u rest hdec
    have hrlen : rest.length = j - 1 := by rw [hdec] at hlen; simp at hlen; omega
    intro x hx
    simp only [shiftDown, List.mem_cons] at hx
    rcases hx with rfl | hr
    · omega
    · rw [hdec] at hwd
      simp only [shiftDown] at hwd
      have hle := weaklyDec_head_ge_mem hwd x hr
      omega

theorem colexMono_deg {m j k : Nat} (h : (j = 0 ∧ k = 0) ∨ (1 ≤ j ∧ k < binom (m + j - 1) j)) :
    monoDeg (colexMono m j k) = j := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hj, hk⟩
  · unfold colexMono decodeTuple shiftDown weakToMono monoDeg
    have aux : ∀ l : List (Fin m), l.foldl (fun acc (_ : Fin m) => acc + 0) 0 = 0 := by
      intro l; induction l with | nil => rfl | cons _ xs ih => simpa using ih
    simpa [List.count] using aux (List.finRange m)
  · unfold colexMono
    rw [monoDeg_weakToMono (shiftDown_weaklyDec (decodeTuple_strictlyDec j k))
      (shiftDown_decode_lt hj hk), shiftDown_length, decodeTuple_length]

theorem colexMono_encode {m j k : Nat} (hj : 1 ≤ j) (hk : k < binom (m + j - 1) j) :
    encodeTuple (shiftUp (monoToWeak (colexMono m j k))) = k := by
  unfold colexMono
  rw [monoToWeak_weakToMono (shiftDown_weaklyDec (decodeTuple_strictlyDec j k))
        (shiftDown_decode_lt hj hk),
      shiftUp_shiftDown (decodeTuple_strictlyDec j k),
      encode_decode j k (Or.inl hj)]

theorem colexMono_of_mono {m : Nat} (u : Monomial m) :
    colexMono m (monoDeg u) (encodeTuple (shiftUp (monoToWeak u))) = u := by
  unfold colexMono
  have hsd := shiftUp_strictlyDec (monoToWeak_weaklyDec u)
  have hlen : (shiftUp (monoToWeak u)).length = monoDeg u := by
    rw [shiftUp_length, monoToWeak_length]
  rw [← hlen, decode_encode hsd, shiftDown_shiftUp, weakToMono_monoToWeak]

theorem mono_encode_lt_binom {m : Nat} (u : Monomial m) (hpos : 1 ≤ monoDeg u) :
    encodeTuple (shiftUp (monoToWeak u)) < binom (m + monoDeg u - 1) (monoDeg u) := by
  have hlen : (monoToWeak u).length = monoDeg u := monoToWeak_length u
  have hwd := monoToWeak_weaklyDec u
  cases hw : monoToWeak u with
  | nil => rw [hw] at hlen; simp at hlen; omega
  | cons x rest =>
    have hx_lt : x < m := monoToWeak_lt u (by rw [hw]; exact List.mem_cons_self)
    have hrlen : rest.length = monoDeg u - 1 := by rw [hw] at hlen; simp at hlen; omega
    have hsd : StrictlyDec (shiftUp (x :: rest)) := by rw [← hw]; exact shiftUp_strictlyDec hwd
    simp only [shiftUp] at hsd ⊢
    have hlt := encodeTuple_lt_of_head_lt hsd (bound := m + monoDeg u - 1) (by omega)
    rw [shiftUp_length] at hlt
    have heq : rest.length + 1 = monoDeg u := by omega
    rw [heq] at hlt
    exact hlt

theorem colexMono_zero_eq {m : Nat} (u : Monomial m) (h0 : monoDeg u = 0) :
    u = colexMono m 0 0 := by
  have := colexMono_of_mono u
  have hw : monoToWeak u = [] := by
    have hlen := monoToWeak_length u
    rw [h0] at hlen
    exact List.eq_nil_of_length_eq_zero hlen
  rw [h0, hw] at this
  exact this.symm

theorem mem_colexIdeal_iff {m d : Nat} {c : Nat → Nat} (hmac : IsMacSeq d c) (hm : c 1 ≤ m)
    (u : Monomial m) :
    u ∈ colexIdeal m d c ↔
      monoDeg u ≤ d ∧
      (monoDeg u = 0 ∨ encodeTuple (shiftUp (monoToWeak u)) < c (monoDeg u)) := by
  unfold colexIdeal colexLayer
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨j, hjd, k, hkc, rfl⟩
    cases j with
    | zero =>
      have hk0 : k = 0 := by have := hmac.1; omega
      subst hk0
      have hd0 : monoDeg (colexMono m 0 0) = 0 := colexMono_deg (Or.inl ⟨rfl, rfl⟩)
      exact ⟨by omega, Or.inl hd0⟩
    | succ j' =>
      have hcb := isMacSeq_le_binom hmac hm (j' + 1) (by omega) (by omega)
      have hk_lt : k < binom (m + (j' + 1) - 1) (j' + 1) := Nat.lt_of_lt_of_le hkc hcb
      have hdeg := colexMono_deg (Or.inr ⟨by omega, hk_lt⟩)
      have henc := colexMono_encode (m := m) (j := j' + 1) (k := k) (by omega) hk_lt
      rw [hdeg]
      exact ⟨by omega, Or.inr (by rw [henc]; exact hkc)⟩
  · rintro ⟨hdeg, hcond⟩
    rcases hcond with h0 | hlt
    · refine ⟨0, by omega, 0, by have := hmac.1; omega, (colexMono_zero_eq u h0).symm⟩
    · refine ⟨monoDeg u, by omega, encodeTuple (shiftUp (monoToWeak u)), hlt, colexMono_of_mono u⟩

/-- Every divisor of a monomial can be reached by decrementing one coordinate at a time. -/
theorem mono_step_of_divides_lt {m : Nat} {v u : Monomial m}
    (hdiv : monoDivides v u) (hlt : monoDeg v < monoDeg u) :
    ∃ w : Monomial m, monoDivides v w ∧ monoDivides w u ∧ monoDeg w + 1 = monoDeg u := by
  -- Find an index i with v i < u i
  have hex : ∃ i : Fin m, v i < u i := by
    have aux : ∀ l : List (Fin m),
        (∀ i, i ∈ l → v i ≤ u i) →
        l.foldl (fun acc i => acc + v i) 0 < l.foldl (fun acc i => acc + u i) 0 →
        ∃ i, i ∈ l ∧ v i < u i := by
      intro l
      induction l with
      | nil => intro _ h; simp at h
      | cons a rest ih =>
        intro hle hsum
        rw [List.foldl_cons, List.foldl_cons, Nat.zero_add, Nat.zero_add,
            foldl_add_shift v rest (v a), foldl_add_shift u rest (u a)] at hsum
        have ha : v a ≤ u a := hle a List.mem_cons_self
        rcases Nat.lt_or_eq_of_le ha with hlt_a | heq_a
        · exact ⟨a, List.mem_cons_self, hlt_a⟩
        · have hrest : rest.foldl (fun acc i => acc + v i) 0 <
              rest.foldl (fun acc i => acc + u i) 0 := by omega
          obtain ⟨i, hi, hlt_i⟩ := ih (fun x hx => hle x (List.mem_cons_of_mem a hx)) hrest
          exact ⟨i, List.mem_cons_of_mem a hi, hlt_i⟩
    obtain ⟨i, _, hlt_i⟩ := aux (List.finRange m) (fun x _ => hdiv x) hlt
    exact ⟨i, hlt_i⟩
  obtain ⟨i0, hi0⟩ := hex
  let w : Monomial m := fun i => if i = i0 then u i0 - 1 else u i
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i
    dsimp only [w]
    by_cases h : i = i0
    · subst h; simp; omega
    · simp [h]; exact hdiv i
  · intro i
    dsimp only [w]
    by_cases h : i = i0
    · subst h; simp
    · simp [h]
  · -- monoDeg w + 1 = monoDeg u
    have hsum_eq : ∀ l : List (Fin m), l.Nodup →
        l.foldl (fun acc i => acc + w i) 0 + (if i0 ∈ l then 1 else 0) =
          l.foldl (fun acc i => acc + u i) 0 := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, List.foldl_cons, Nat.zero_add, Nat.zero_add,
            foldl_add_shift w rest (w a), foldl_add_shift u rest (u a)]
        have ih' := ih hnd.2
        by_cases ha : a = i0
        · subst ha
          have hnot : a ∉ rest := hnd.1
          simp [hnot] at ih'
          have hmem : a ∈ a :: rest := List.mem_cons_self
          simp [hmem]
          have hw_a : w a = u a - 1 := by simp [w]
          rw [hw_a]
          omega
        · have hmem : (i0 ∈ a :: rest) ↔ (i0 ∈ rest) := by
            simp [List.mem_cons, Ne.symm ha]
          have hw_a : w a = u a := by simp [w, ha]
          rw [hw_a]
          by_cases hr : i0 ∈ rest
          · have h1 : i0 ∈ a :: rest := List.mem_cons_of_mem a hr
            simp only [hr, h1, ↓reduceIte] at ih' ⊢
            omega
          · have h1 : i0 ∉ a :: rest := fun hm => hr (hmem.mp hm)
            simp only [hr, h1, ↓reduceIte, Nat.add_zero] at ih' ⊢
            omega
    have := hsum_eq (List.finRange m) (List.nodup_finRange m)
    have hmem : i0 ∈ List.finRange m := List.mem_finRange i0
    simp only [hmem, ↓reduceIte] at this
    exact this

theorem monoDeg_le_of_divides {m : Nat} {v u : Monomial m} (hdiv : monoDivides v u) :
    monoDeg v ≤ monoDeg u := by
  have aux : ∀ l : List (Fin m),
      l.foldl (fun acc i => acc + v i) 0 ≤ l.foldl (fun acc i => acc + u i) 0 := by
    intro l
    induction l with
    | nil => exact Nat.le_refl 0
    | cons a rest ih =>
      rw [List.foldl_cons, List.foldl_cons, Nat.zero_add, Nat.zero_add,
          foldl_add_shift v rest (v a), foldl_add_shift u rest (u a)]
      have := hdiv a
      omega
  exact aux (List.finRange m)

theorem mono_eq_of_divides_deg_eq {m : Nat} {v u : Monomial m}
    (hdiv : monoDivides v u) (hdeg : monoDeg v = monoDeg u) : v = u := by
  funext i
  rcases Nat.lt_or_eq_of_le (hdiv i) with hlt | heq
  · exfalso
    have aux : ∀ l : List (Fin m), i ∈ l →
        l.foldl (fun acc x => acc + v x) 0 < l.foldl (fun acc x => acc + u x) 0 := by
      intro l hi
      induction l with
      | nil => simp at hi
      | cons a rest ih =>
        rw [List.foldl_cons, List.foldl_cons, Nat.zero_add, Nat.zero_add,
            foldl_add_shift v rest (v a), foldl_add_shift u rest (u a)]
        simp only [List.mem_cons] at hi
        have hle_rest : rest.foldl (fun acc x => acc + v x) 0 ≤
            rest.foldl (fun acc x => acc + u x) 0 := by
          clear ih hi
          induction rest with
          | nil => exact Nat.le_refl 0
          | cons b rs ihr =>
            rw [List.foldl_cons, List.foldl_cons, Nat.zero_add, Nat.zero_add,
                foldl_add_shift v rs (v b), foldl_add_shift u rs (u b)]
            have := hdiv b; omega
        rcases hi with rfl | hr
        · omega
        · have := ih hr; have := hdiv a; omega
    have hlt_deg : monoDeg v < monoDeg u := aux (List.finRange m) (List.mem_finRange i)
    omega
  · exact heq

theorem nodup_map_of_inj_on {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    rintro ⟨b, hb, hfb⟩
    have heq := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hfb
    subst heq
    exact hnd.1 hb

theorem nodup_flatMap_of {α β : Type} {f : α → List β} {l : List α}
    (hnd : l.Nodup)
    (heach : ∀ a, a ∈ l → (f a).Nodup)
    (hdisj : ∀ a, a ∈ l → ∀ b, b ∈ l → a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨heach a List.mem_cons_self,
            ih hnd.2 (fun b hb => heach b (List.mem_cons_of_mem a hb))
              (fun b hb c hc => hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc)),
            ?_⟩
    intro x hxa y hy hxy
    subst hxy
    rw [List.mem_flatMap] at hy
    obtain ⟨b, hb, hxb⟩ := hy
    have hne : a ≠ b := fun heq => hnd.1 (heq ▸ hb)
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hne x hxa hxb

theorem colexLayer_nodup {m j cnt : Nat}
    (h : (j = 0 ∧ cnt ≤ 1) ∨ (1 ≤ j ∧ cnt ≤ binom (m + j - 1) j)) :
    (colexLayer m j cnt).Nodup := by
  unfold colexLayer
  apply nodup_map_of_inj_on List.nodup_range
  intro k1 hk1 k2 hk2 heq
  simp only [List.mem_range] at hk1 hk2
  rcases h with ⟨rfl, h1⟩ | ⟨hj, hcb⟩
  · omega
  · have h1 := colexMono_encode (m := m) (j := j) (k := k1) hj (Nat.lt_of_lt_of_le hk1 hcb)
    have h2 := colexMono_encode (m := m) (j := j) (k := k2) hj (Nat.lt_of_lt_of_le hk2 hcb)
    rw [heq] at h1
    omega

theorem colexIdeal_nodup {m d : Nat} {c : Nat → Nat} (hmac : IsMacSeq d c) (hm : c 1 ≤ m) :
    (colexIdeal m d c).Nodup := by
  unfold colexIdeal
  apply nodup_flatMap_of List.nodup_range
  · intro j hj
    simp only [List.mem_range] at hj
    cases j with
    | zero => exact colexLayer_nodup (Or.inl ⟨rfl, by have := hmac.1; omega⟩)
    | succ j' =>
      exact colexLayer_nodup (Or.inr ⟨by omega, isMacSeq_le_binom hmac hm (j' + 1) (by omega) (by omega)⟩)
  · intro i1 hi1 i2 hi2 hne u hu1 hu2
    simp only [List.mem_range] at hi1 hi2
    unfold colexLayer at hu1 hu2
    simp only [List.mem_map, List.mem_range] at hu1 hu2
    obtain ⟨k1, hk1, rfl⟩ := hu1
    obtain ⟨k2, hk2, heq⟩ := hu2
    have hdeg1 : monoDeg (colexMono m i1 k1) = i1 := by
      cases i1 with
      | zero =>
        have : k1 = 0 := by have := hmac.1; omega
        subst this; exact colexMono_deg (Or.inl ⟨rfl, rfl⟩)
      | succ i1' =>
        have hcb := isMacSeq_le_binom hmac hm (i1' + 1) (by omega) (by omega)
        exact colexMono_deg (Or.inr ⟨by omega, Nat.lt_of_lt_of_le hk1 hcb⟩)
    have hdeg2 : monoDeg (colexMono m i2 k2) = i2 := by
      cases i2 with
      | zero =>
        have : k2 = 0 := by have := hmac.1; omega
        subst this; exact colexMono_deg (Or.inl ⟨rfl, rfl⟩)
      | succ i2' =>
        have hcb := isMacSeq_le_binom hmac hm (i2' + 1) (by omega) (by omega)
        exact colexMono_deg (Or.inr ⟨by omega, Nat.lt_of_lt_of_le hk2 hcb⟩)
    rw [← heq] at hdeg1
    omega

/-- Constructive Macaulay's Theorem: `colexIdeal m d c` is a valid finite order ideal
    whenever `IsMacSeq d c` and `c 1 ≤ m`. -/
theorem colexIdeal_isOrderIdeal {m d : Nat} {c : Nat → Nat}
    (hmac : IsMacSeq d c) (hm : c 1 ≤ m) :
    IsOrderIdeal (colexIdeal m d c) := by
  refine ⟨colexIdeal_nodup hmac hm, ?_⟩
  -- Prove divisor closure by induction on `monoDeg u - monoDeg v`
  have hstep : ∀ u v : Monomial m, u ∈ colexIdeal m d c →
      monoDivides v u → monoDeg v + 1 = monoDeg u → v ∈ colexIdeal m d c := by
    intro u v hu hdiv hdeg
    rw [mem_colexIdeal_iff hmac hm] at hu ⊢
    obtain ⟨hud, hcond⟩ := hu
    refine ⟨by omega, ?_⟩
    cases hv0 : monoDeg v with
    | zero => exact Or.inl rfl
    | succ j' =>
      right
      have hu_pos : monoDeg u = (j' + 1) + 1 := by omega
      rcases hcond with hu0 | hlt
      · omega
      · have hmac_step : c (j' + 2) ≤ mac (j' + 1) (c (j' + 1)) :=
          hmac.2 (j' + 1) (by omega) (by omega)
        rw [hu_pos] at hlt
        exact colex_div_step (j := j' + 1) (a := c (j' + 1)) (by omega) hu_pos hv0 hdiv
          (Nat.lt_of_lt_of_le hlt hmac_step)
  intro u hu v hdiv
  have haux2 : ∀ gap u v, u ∈ colexIdeal m d c → monoDivides v u →
      monoDeg u - monoDeg v = gap → v ∈ colexIdeal m d c := by
    intro gap
    induction gap with
    | zero =>
      intro u v hu hdv hgap
      have hdeq : monoDeg v = monoDeg u := by have := monoDeg_le_of_divides hdv; omega
      rw [mono_eq_of_divides_deg_eq hdv hdeq]
      exact hu
    | succ gap ih =>
      intro u v hu hdv hgap
      have hlt : monoDeg v < monoDeg u := by have := monoDeg_le_of_divides hdv; omega
      obtain ⟨w, hvw, hwu, hdeg_w⟩ := mono_step_of_divides_lt hdv hlt
      have hw_mem : w ∈ colexIdeal m d c := hstep u w hu hwu hdeg_w
      exact ih w v hw_mem hvw (by omega)
  exact haux2 (monoDeg u - monoDeg v) u v hu hdiv rfl

theorem countP_flatMap {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).countP p = (l.map (fun a => (f a).countP p)).foldl (· + ·) 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.foldl_cons, Nat.zero_add]
    rw [ih]
    have hshift : ∀ (xs : List Nat) (init : Nat),
        xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
      intro xs
      induction xs with
      | nil => intro init; simp
      | cons y ys ihy =>
        intro init
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ihy (init + y), ihy y]
        omega
    rw [hshift (rest.map (fun a => (f a).countP p)) ((f a).countP p)]

/-- Exact layer counts of `colexIdeal m d c`: `c j` for `j ≤ d`, `0` for `j > d`. -/
theorem colexIdeal_layerCount {m d : Nat} {c : Nat → Nat}
    (hmac : IsMacSeq d c) (hm : c 1 ≤ m) (j : Nat) :
    layerCount (colexIdeal m d c) j = if j ≤ d then c j else 0 := by
  unfold layerCount colexIdeal
  rw [countP_flatMap]
  have hlayer : ∀ i, i < d + 1 →
      (colexLayer m i (c i)).countP (fun u => decide (monoDeg u = j)) =
        if i = j then c i else 0 := by
    intro i hid
    unfold colexLayer
    rw [List.countP_map]
    have hall : ∀ k, k ∈ List.range (c i) →
        monoDeg (colexMono m i k) = i := by
      intro k hk
      simp only [List.mem_range] at hk
      cases i with
      | zero =>
        have hk0 : k = 0 := by have := hmac.1; omega
        subst hk0; exact colexMono_deg (Or.inl ⟨rfl, rfl⟩)
      | succ i' =>
        have hcb := isMacSeq_le_binom hmac hm (i' + 1) (by omega) (by omega)
        exact colexMono_deg (Or.inr ⟨by omega, Nat.lt_of_lt_of_le hk hcb⟩)
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hconst : ∀ k, k ∈ List.range (c i) →
          ((fun u => decide (monoDeg u = i)) ∘ colexMono m i) k = true := by
        intro k hk; simp [hall k hk]
      rw [List.countP_eq_length.mpr hconst, List.length_range]
    · simp only [hij, ↓reduceIte]
      rw [List.countP_eq_zero]
      intro k hk
      simp [hall k hk, hij]
  -- Sum of delta function over `List.range (d + 1)`
  have hsum : ∀ n, n ≤ d + 1 →
      ((List.range n).map (fun i => (colexLayer m i (c i)).countP (fun u => decide (monoDeg u = j)))).foldl (· + ·) 0 =
        if j < n then c j else 0 := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
          List.foldl_nil, ih (by omega), hlayer n (by omega)]
      by_cases hjn : j = n
      · subst hjn; simp
      · by_cases hlt : j < n
        · have hlt2 : j < n + 1 := by omega
          have hne : ¬ (n = j) := by omega
          simp [hlt, hlt2, hne]
        · have hnot2 : ¬ (j < n + 1) := by omega
          have hne : ¬ (n = j) := by omega
          simp [hlt, hnot2, hne]
  rw [hsum (d + 1) (Nat.le_refl _)]
  by_cases hjd : j ≤ d
  · have hlt : j < d + 1 := by omega
    simp [hjd, hlt]
  · have hnot : ¬ (j < d + 1) := by omega
    simp [hjd, hnot]

/-- Automatic nesting of compressed colex ideals! -/
theorem colexIdeal_subset {m d1 d2 : Nat} {c1 c2 : Nat → Nat}
    (hmac1 : IsMacSeq d1 c1) (hm1 : c1 1 ≤ m)
    (hmac2 : IsMacSeq d2 c2) (hm2 : c2 1 ≤ m)
    (hd : d1 ≤ d2) (hle : ∀ j, j ≤ d1 → c1 j ≤ c2 j) :
    ∀ u, u ∈ colexIdeal m d1 c1 → u ∈ colexIdeal m d2 c2 := by
  intro u hu
  rw [mem_colexIdeal_iff hmac1 hm1] at hu
  rw [mem_colexIdeal_iff hmac2 hm2]
  refine ⟨Nat.le_trans hu.1 hd, ?_⟩
  rcases hu.2 with h0 | hlt
  · exact Or.inl h0
  · exact Or.inr (Nat.lt_of_lt_of_le hlt (hle (monoDeg u) hu.1))

end StanleyRank5.Colex
