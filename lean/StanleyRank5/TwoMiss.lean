import StanleyRank5.Incidence

namespace StanleyRank5.FullPaper

open StanleyRank5.SpecGate StanleyRank5.MatroidBasic StanleyRank5.NestedColex
open StanleyRank5.Macaulay StanleyRank5.Colex StanleyRank5.CircuitAndSign
open StanleyRank5.Rank4Lemma StanleyRank5.TriangleSplitAndCase2

variable {n : Nat}

theorem mul_right_le {a b k : Int} (h : a ≤ b) (hk : 0 ≤ k) : a * k ≤ b * k := by
  rw [Int.mul_comm a k, Int.mul_comm b k]
  exact Int.mul_le_mul_of_nonneg_left h hk

/-- At the only two exceptional ranks in the circuit expansion we need
    just the extension count and the number of remaining points. -/
theorem two_layer_estimate {N m c k : Int} (hm : 4 ≤ m)
    (hc : 5 ≤ c) (hk : c + 1 ≤ k) (hkm : k ≤ m + 1)
    (h : 2 * N ≤ (c - 2) * m + c) {b : Int} (hb : (c - 2) * k + 2 ≤ 2 * b) :
    N * (k - 2) ≤ (m - 1) * b ∧
    (N * (k - 2) = (m - 1) * b → 2 * N = (c - 2) * m + c) := by
  have h1 := mul_right_le h (show 0 ≤ k - 2 by omega)
  have h2 := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ m - 1 by omega)
  have h3 := Int.mul_nonneg (show 0 ≤ c - 1 by omega) (show 0 ≤ m + 1 - k by omega)
  have he : (m - 1) * ((c - 2) * k + 2) =
      ((c - 2) * m + c) * (k - 2) + 2 * ((c - 1) * (m + 1 - k)) := by grind
  have h4 : 2 * N * (k - 2) = 2 * (N * (k - 2)) := Int.mul_assoc _ _ _
  have h5 : (m - 1) * (2 * b) = 2 * ((m - 1) * b) := by grind
  constructor
  · omega
  · intro ht
    by_cases hx : 2 * N < (c - 2) * m + c
    · have hx' := mul_right_le
        (show 2 * N + 1 ≤ (c - 2) * m + c by omega) (show 0 ≤ k - 2 by omega)
      rw [Int.add_mul, Int.one_mul] at hx'
      omega
    · omega

theorem one_layer_estimate {N m c k : Int} (hm : 4 ≤ m) (hc : 5 ≤ c)
    (hk : c ≤ k) (h : 2 * N ≤ (c - 2) * m + c) :
    N < (m - 1) * (k - 1) := by
  have h1 := Int.mul_nonneg (show 0 ≤ c by omega) (show 0 ≤ m - 3 by omega)
  have h2 := Int.mul_le_mul_of_nonneg_left (show c - 1 ≤ k - 1 by omega)
    (show 0 ≤ m - 1 by omega)
  have he : 2 * ((m - 1) * (c - 1)) =
      (c - 2) * m + c + c * (m - 3) + 2 := by grind
  omega

theorem rank_two_lower (M : FinMatroid n) {c : Nat} (hc : CogirthGe M c)
    (hr : M.rank = 2) : ((c : Int) - 2) * (nonloopCount M : Int) + 2 ≤ 2 * M.hCoeff 2 := by
  have h := bases_lower M hc (by omega)
  rw [hr, show 2 - 1 = 1 by rfl, fCoeff_one_eq] at h
  have hmul : (c : Int) * (nonloopCount M : Int) ≤ 2 * (M.fCoeff 2 : Int) := by
    rw [← Int.natCast_mul]; omega
  rw [hCoeff_two_eq M (by omega), fCoeff_one_eq, hr]
  rw [Int.sub_mul]
  change _ ≤ 2 * ((M.fCoeff 2 : Int) - 1 * (nonloopCount M : Int) + 1)
  rw [Int.one_mul]
  omega

def NearLong (M : FinMatroid n) : Prop :=
  SmallSets M (M.rank - 2)

def TwoThreshold (r m c : Nat) : Prop :=
  2 * r ≤ (c - 4) * m + c ∨ (r = 6 ∧ m = 6 ∧ c = 5)

theorem circuit_points_le {M : FinMatroid n} {C : Subset n} (hs : sub C (nonloops M)) :
    nonloopCount (contractSub M C) + card C ≤ nonloopCount M := by
  have hsub : sub (nonloops (contractSub M C)) (sdiff (nonloops M) C) := by
    intro x hx
    have he := (mem_nonloops_iff _ _).mp hx
    have hn : ¬ IsLoop M x := by
      intro hl; apply he
      change M.rk (ins x C) - M.rk C = 0
      rw [rk_ins_of_loop M hl, Nat.sub_self]
    have hout : C x = false := by
      apply Bool.eq_false_iff.mpr
      intro hin; apply he
      change M.rk (ins x C) - M.rk C = 0
      rw [ins_eq_self hin, Nat.sub_self]
    simp [sdiff, hout, (mem_nonloops_iff M x).mpr hn]
  have h := card_mono hsub
  have h' := card_diff_of_sub hs
  rw [card_nonloops] at h h'
  omega

theorem circuit_nonloops {M : FinMatroid n} {C : Subset n} {e : Fin n}
    (he : ¬ IsLoop M e) (hc : IsCircuit M C) (hce : C e = true) :
    sub C (nonloops M) := by
  intro y hy
  by_cases h : y = e
  · subst y; exact (mem_nonloops_iff _ _).mpr he
  · exact sub_nonloops_of_isIndep M (hc.2 e hce) y (by simp [erase, hy, h])

def shiftedH (M : FinMatroid n) (j : Nat) (C : Subset n) : Int :=
  if card C - 1 ≤ j then (contractSub M C).hCoeff (j - (card C - 1)) else 0

theorem two_local {M : FinMatroid n} {m c : Nat} (hr : 3 ≤ M.rank)
    (hm : nonloopCount M = M.rank + m) (hs : NearLong M) (hg : CogirthGe M c)
    (hc : 5 ≤ c) (ht : TwoThreshold M.rank m c)
    {C : Subset n} (hC : IsCircuit M C) (hn : sub C (nonloops M)) :
    let a := (nonloopCount M : Int) * shiftedH M (M.rank - 1) C
    let b := ((m : Int) - 1) * shiftedH M M.rank C
    a ≤ b ∧ (a = b → card C = M.rank - 1 ∧
      (2 * M.rank = (c - 4) * m + c ∨ M.rank = 6 ∧ m = 6 ∧ c = 5)) := by
  have hcard : M.rank - 1 ≤ card C := by
    by_cases h : card C ≤ M.rank - 2
    · have := hs C hn h
      rw [hC.1] at this; contradiction
    · omega
  have hrk := circuit_rk hC
  have hle := rk_le_rank M C
  have hl := circuit_points_le (M := M) hn
  have hmc := corank_bound (M := M) (by omega) hg
  let T := contractSub M C
  have htr : T.rank = M.rank - (card C - 1) := contractSub_circuit_rank M hC
  have hg' : CogirthGe T c := cogirthGe_contractSub hg C
  have hnat : ((c - 4 : Nat) : Int) * (m : Int) = (((c - 4) * m : Nat) : Int) :=
    (Int.natCast_mul _ _).symm
  have hscale : ((c : Int) - 2) * (m : Int) = (((c - 4) * m : Nat) : Int) + 2 * (m : Int) := by
    rw [← hnat, show (c : Int) - 2 = ((c - 4 : Nat) : Int) + 2 by omega, Int.add_mul]
  have hmain : 2 * M.rank ≤ (c - 4) * m + c →
      2 * (nonloopCount M : Int) ≤ ((c : Int) - 2) * (m : Int) + (c : Int) := by omega
  dsimp only [shiftedH]
  rw [ite_eq_left (show card C - 1 ≤ M.rank by omega)]
  have hcases : card C = M.rank + 1 ∨ card C = M.rank ∨ card C = M.rank - 1 := by omega
  rcases hcases with h | h | h
  · rw [ite_eq_right (show ¬ card C - 1 ≤ M.rank - 1 by omega),
      show M.rank - (card C - 1) = 0 by omega, hCoeff_zero, Int.mul_zero, Int.mul_one]
    omega
  · rw [ite_eq_left (show card C - 1 ≤ M.rank - 1 by omega),
      show M.rank - 1 - (card C - 1) = 0 by omega,
      show M.rank - (card C - 1) = 1 by omega, hCoeff_zero, Int.mul_one]
    have hk := corank_bound (M := T) (by omega) hg'
    rw [hCoeff_one_eq T (by omega), fCoeff_one_eq, show T.rank = 1 by omega, Int.natCast_one]
    have hlt : (nonloopCount M : Int) < ((m : Int) - 1) * ((nonloopCount T : Int) - 1) := by
      rcases ht with hth | ⟨hr6, hm6, hc5⟩
      · exact one_layer_estimate (c := (c : Int)) (by omega) (by omega) (by omega) (hmain hth)
      · rw [hm6]
        change (nonloopCount M : Int) < 5 * ((nonloopCount T : Int) - 1)
        omega
    exact ⟨by omega, fun he => by exfalso; omega⟩
  · rw [ite_eq_left (show card C - 1 ≤ M.rank - 1 by omega),
      show M.rank - 1 - (card C - 1) = 1 by omega,
      show M.rank - (card C - 1) = 2 by omega]
    have hk := corank_bound (M := T) (by omega) hg'
    have ht2 : T.rank = 2 := by omega
    have hb := rank_two_lower T hg' ht2
    have hkl : nonloopCount T ≤ m + 1 := by unfold T; omega
    rw [hCoeff_one_eq T (by omega), fCoeff_one_eq, ht2]
    rcases ht with hth | ⟨hr6, hm6, hc5⟩
    · have hp := two_layer_estimate (N := (nonloopCount M : Int)) (m := (m : Int))
        (c := (c : Int)) (k := (nonloopCount T : Int)) (by omega) (by omega)
        (by omega) (by omega) (hmain hth) hb
      refine ⟨hp.1, fun he => ⟨h, Or.inl ?_⟩⟩
      have := hp.2 he
      omega
    · refine ⟨?_, fun _ => ⟨h, Or.inr ⟨hr6, hm6, hc5⟩⟩⟩
      rw [hc5] at hb
      change 3 * (nonloopCount T : Int) + 2 ≤ 2 * T.hCoeff 2 at hb
      rw [show nonloopCount M = 12 by omega, hm6]
      change 12 * ((nonloopCount T : Int) - 2) ≤ 5 * T.hCoeff 2
      by_cases h7 : nonloopCount T = 7 <;> omega


theorem positive_product {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) (show 0 ≤ a by omega)
  rw [Int.mul_one] at h
  omega

theorem balance {N r m a b : Int} (hn : N = r + m) (hp : 2 ≤ N)
    (hle : N * (N * a - (a + r * b)) ≤ (m - 1) * (N * b)) :
    a ≤ b ∧ (a = b → N * (N * a - (a + r * b)) = (m - 1) * (N * b)) := by
  have he : N * (N * a - (a + r * b)) - (m - 1) * (N * b) =
      (N * (N - 1)) * (a - b) := by rw [hn]; grind
  constructor
  · by_cases h : b < a
    · have := positive_product (positive_product (show 0 < N by omega)
        (show 0 < N - 1 by omega)) (show 0 < a - b by omega)
      omega
    · omega
  · intro hab
    rw [hab]
    rw [hab, Int.sub_self, Int.mul_zero] at he
    omega

/-- Sum the circuit expansion at both degrees over all marked nonloops.
    Equality descends to each individual circuit. -/
theorem two_global {M : FinMatroid n} {m c : Nat} (hr : 3 ≤ M.rank)
    (hm : nonloopCount M = M.rank + m) (hs : NearLong M) (hg : CogirthGe M c)
    (hc : 5 ≤ c) (ht : TwoThreshold M.rank m c) :
    M.hCoeff (M.rank - 1) ≤ M.hCoeff M.rank ∧
    (M.hCoeff (M.rank - 1) = M.hCoeff M.rank →
      ∀ C, IsCircuit M C → sub C (nonloops M) → card C = M.rank - 1 ∧
        (2 * M.rank = (c - 4) * m + c ∨ M.rank = 6 ∧ m = 6 ∧ c = 5)) := by
  let a := fun C => (nonloopCount M : Int) * shiftedH M (M.rank - 1) C
  let b := fun C => ((m : Int) - 1) * shiftedH M M.rank C
  let row := fun (f : Subset n → Int) e => sumInt ((circuitsThrough M e).map f)
  have hle : ∀ e ∈ points M, ∀ C ∈ circuitsThrough M e, a C ≤ b C := by
    intro e he C hC
    obtain ⟨hi, hce⟩ := (mem_circuitsThrough _ _ _).mp hC
    exact (two_local hr hm hs hg hc ht hi (circuit_nonloops (mem_points.mp he) hi hce)).1
  have hrow : ∀ e ∈ points M, row a e ≤ row b e :=
    fun e he => sum_le_int (hle e he)
  have hA : sumInt ((points M).map (row a)) =
      (nonloopCount M : Int) * ((nonloopCount M : Int) * M.hCoeff (M.rank - 1) -
        (M.hCoeff (M.rank - 1) + (M.rank : Int) * M.hCoeff M.rank)) := by
    rw [← contractions_top M (by omega), ← points_length M,
      ← sum_const_int (points M) (M.hCoeff (M.rank - 1)),
      ← sumInt_map_sub, ← sumInt_map_mul_left]
    apply sumInt_map_congr
    intro e he
    unfold row a
    simp only [sumInt_map_mul_left, points_length, circuit_decomp_h M (mem_points.mp he), shiftedH]
  have hB : sumInt ((points M).map (row b)) =
      ((m : Int) - 1) * ((nonloopCount M : Int) * M.hCoeff M.rank) := by
    rw [← points_length M, ← sum_const_int, ← sumInt_map_mul_left]
    apply sumInt_map_congr
    intro e he
    have hen := mem_points.mp he
    have hcr := contractElem_rank_of_not_loop M hen
    have hd := circuit_decomp_h M hen M.rank
    rw [hCoeff_eq_zero_of_rank_lt _ (show (contractElem M e).rank < M.rank by omega), Int.sub_zero] at hd
    unfold row b
    simp only [sumInt_map_mul_left, hd, shiftedH]
  have hsum := sum_le_int hrow
  rw [hA, hB] at hsum
  have hres := balance (N := (nonloopCount M : Int)) (r := (M.rank : Int))
    (m := (m : Int)) (by omega) (by omega) hsum
  refine ⟨hres.1, ?_⟩
  intro heq C hC hn
  obtain ⟨e, he, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := C)
    (by rw [card_empty]; exact circuit_nonempty hC)
  have hen : e ∈ points M := mem_points.mpr ((mem_nonloops_iff _ _).mp (hn e he))
  have htotal : sumInt ((points M).map (row a)) = sumInt ((points M).map (row b)) := by
    rw [hA, hB]; exact hres.2 heq
  have he' := sum_tight_int hrow htotal e hen
  have heC := sum_tight_int (hle e hen) he' C ((mem_circuitsThrough _ _ _).mpr ⟨hC, he⟩)
  exact (two_local hr hm hs hg hc ht hC hn).2 heC

theorem unique_circuit_of_excess_one {M : FinMatroid n} {A : Subset n}
    (h : card A = M.rk A + 1) :
    ∃ C, IsCircuit M C ∧ sub C A ∧ ∀ D, IsCircuit M D → sub D A → D = C := by
  obtain ⟨I, _, hi, hind, hh⟩ := exists_basis_of_subset M A (sub_empty A) (indep_empty M)
  obtain ⟨x, hx, hix⟩ := exists_mem_sdiff_of_card_lt (A := I) (B := A) (by omega)
  have he : ins x I = A := by
    apply eq_of_sub_of_card_eq
    · intro y hy
      rcases (Bool.or_eq_true _ _).mp hy with hxy | hy'
      · rw [of_decide_eq_true hxy]; exact hx
      · exact hi y hy'
    · rw [card_ins_of_false hix]; omega
  have hd : M.isIndep (ins x I) = false := by
    rw [he]; exact decide_eq_false (show M.rk A ≠ card A by omega)
  obtain ⟨C, hs, hc, _, hu⟩ := fundamental_circuit M hind hd
  rw [he] at hs hu
  exact ⟨C, hc, hs, fun D hD hsub => hu D hsub hD⟩

/-- On any r+2 nonloops, the complements of the circuits partition the
    points into triples if all circuits have size r-1 and the corank is c. -/
theorem partition_triples {M : FinMatroid n} {c : Nat} (hr : 3 ≤ M.rank)
    (hm : nonloopCount M = M.rank + c) (hg : CogirthGe M c) (hc : 5 ≤ c)
    (hall : ∀ C, IsCircuit M C → sub C (nonloops M) → card C = M.rank - 1) :
    ∃ k, M.rank + 2 = k * 3 := by
  obtain ⟨T, _, ht, hsize⟩ := fill_to (sub_empty (nonloops M)) (k := M.rank + 2)
    (by rw [card_empty]; omega) (by rw [card_nonloops]; omega)
  let cs := (allSubsets n).filter (fun C => isCircuitB M C && decide (sub C T))
  have hmem : ∀ C, C ∈ cs ↔ IsCircuit M C ∧ sub C T := by
    intro C
    simp [cs, mem_allSubsets, isCircuitB_iff]
  have he : card T = sumNat (cs.map (fun C => card (sdiff T C))) := by
    apply countP_eq_sumNat_of_partition (List.finRange n) cs (nodup_filter (allSubsets_nodup n) _)
      T (fun C => sdiff T C)
    · intro x _ hx
      have hx' := card_erase_of_true hx
      have hsp : M.rk (erase T x) = M.rank := by
        have hle := rk_le_rank M (erase T x)
        by_cases h : M.rk (erase T x) < M.rank
        · have := cut_bound hg (sub_trans (erase_sub T x) ht) h; omega
        · omega
      obtain ⟨C, hi, hs, hu⟩ := unique_circuit_of_excess_one (M := M) (A := erase T x) (by omega)
      have hxC : C x = false := by
        apply Bool.eq_false_iff.mpr
        intro h; have := hs x h; simp [erase] at this
      refine ⟨C, (hmem _).mpr ⟨hi, sub_trans hs (erase_sub _ _)⟩,
        by simp [sdiff, hx, hxC], ?_⟩
      intro D hd hh
      obtain ⟨hD, hDT⟩ := (hmem D).mp hd
      apply hu D hD
      intro y hy
      have hne : y ≠ x := by
        intro he; subst y; simp [sdiff, hy] at hh
      simp [erase, hDT y hy, hne]
    · intro C _ x _ hx; exact ((Bool.and_eq_true _ _).mp hx).1
  have hthree : ∀ C ∈ cs, card (sdiff T C) = 3 := by
    intro C hC
    obtain ⟨hi, hs⟩ := (hmem _).mp hC
    have := hall C hi (sub_trans hs ht)
    have := card_diff_of_sub hs
    omega
  rw [sumNat_map_congr hthree, sumNat_map_const, hsize] at he
  exact ⟨cs.length, he⟩

theorem two_miss_nonloops {M : FinMatroid n} {m c : Nat} (hr : 3 ≤ M.rank)
    (hm : nonloopCount M = M.rank + m) (hs : NearLong M) (hg : CogirthGe M c)
    (hc : 5 ≤ c) (ht : 2 * M.rank ≤ (c - 4) * m + c) :
    M.hCoeff (M.rank - 1) ≤ M.hCoeff M.rank ∧
    (2 * M.rank < (c - 4) * m + c ∨ m = c → M.hCoeff (M.rank - 1) < M.hCoeff M.rank) := by
  obtain ⟨hle, heq⟩ := two_global hr hm hs hg hc (Or.inl ht)
  refine ⟨hle, ?_⟩
  intro hstrict
  by_cases he : M.hCoeff (M.rank - 1) = M.hCoeff M.rank
  · exfalso
    have hall := heq he
    have hd : M.isIndep (nonloops M) = false := by
      have := rk_le_rank M (nonloops M)
      have := corank_bound (by omega) hg
      exact decide_eq_false (by rw [card_nonloops]; omega)
    obtain ⟨C, hsC, hC⟩ := exists_circuit_sub M hd
    have hbound : 2 * M.rank = (c - 4) * m + c := by
      rcases (hall C hC hsC).2 with h | ⟨a, b, d⟩
      · exact h
      · rw [a, b, d] at ht; omega
    have hmc : m = c := by omega
    subst m
    obtain ⟨k, hk⟩ := partition_triples hr hm hg hc (fun D hi hD => (hall D hi hD).1)
    have hec : (c - 4) * c + c = (c - 3) * c := by
      rw [show c - 3 = c - 4 + 1 by omega, Nat.add_mul, Nat.one_mul]
    rw [hec] at hbound
    have hrem : ((c - 3) * c) % 3 = 0 ∨ ((c - 3) * c) % 3 = 1 := by
      rw [Nat.mul_mod]
      have hm3 : (c - 3) % 3 = c % 3 := by omega
      rw [hm3]
      have : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
      rcases this with h | h | h <;> rw [h] <;> decide
    rw [← hbound] at hrem
    omega
  · omega

theorem lem_twomiss : Lemma5_4_Statement := by
  intro n M m c hl hr hm hs hg hc ht
  have hcount := (loopless_count hl).trans hm
  exact two_miss_nonloops hr hcount (fun A _ ha => small_indep hs A (by omega)) hg hc ht

end StanleyRank5.FullPaper
