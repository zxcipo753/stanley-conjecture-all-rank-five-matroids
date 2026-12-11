import StanleyRank5.SpecGate
import StanleyRank5.Macaulay
import StanleyRank5.Colex
import StanleyRank5.MatroidBasic
import StanleyRank5.NestedColex
import StanleyRank5.CircuitAndSign
import StanleyRank5.CogirthSix
import StanleyRank5.Rank4Lemma

/-!
# StanleyRank5.TriangleSplitAndCase2

Sections 7 and 8 (Case 2) of the paper:
- Lemma 7.2 (`triangle_split_mac`): triangle splitting `H_T = H_A + t H_B + t^2 H_V`
  with closure-preserving injective circuit matching `D ↦ C`, proving `g_i(A) ≥ g_i(B)`
  (`0 ≤ i ≤ 4`), `g_i(B) ≥ g_i(V)` (`0 ≤ i ≤ 3`), and pure-arithmetic `IsMacSeq 5` lifting.
- Proposition 7.3 (`r8_core_sign_cert`): binary-core rank comparison `rk_K ≥ rk_{K_bin}`,
  4-orbit table on all 28 pairs of `R_8`, uncollapsed-pair bound `L' ≤ L + (u - u')`,
  `g_3(K \ q) ≥ 0`, `g_3(K) ≥ 0`, `≥ 5` classes, persistence in arbitrary spanning
  extensions (including the `{h, h'}` coloop case via `c^*(M_6) ≥ 3`), and `g_4(U) ≥ 2`.
- Theorem 7.4 (`quintic_mac_of_spanning_r8`): quintic Macaulay bound for every simple
  rank-5 matroid containing a spanning `R_8`.
- Case 2 Main Theorem (`stanley_rank5_case2_S5`): every finite rank-5 matroid `M` whose
  simplification `P = si(M)` lies in `S_5` satisfies `HasPureHVector M`.

Zero Mathlib, zero external packages, pure kernel proofs throughout.
-/

namespace StanleyRank5.TriangleSplitAndCase2

open StanleyRank5.SpecGate
open StanleyRank5.Macaulay
open StanleyRank5.Colex
open StanleyRank5.MatroidBasic
open StanleyRank5.NestedColex
open StanleyRank5.CircuitAndSign
open StanleyRank5.CogirthSix
open StanleyRank5.Rank4Lemma

/-! ## Section 1: Closure-Preserving Contraction & Lemma 7.2 (Triangle Splitting) -/

/-- Two subsets with the same closure produce identical contracted matroids. -/
theorem contractSub_eq_of_cl_eq {n : Nat} (M : FinMatroid n) {A B : Subset n}
    (hcl : cl M A = cl M B) :
    contractSub M A = contractSub M B := by
  have hrkAB : M.rk A = M.rk B := by rw [← rk_cl M A, ← rk_cl M B, hcl]
  have hcl_u : ∀ X : Subset n, cl M (union X A) = cl M (union X B) := by
    intro X
    apply sub_antisymm
    · have hsub : sub (union X A) (cl M (union X B)) := fun z hz => by
        unfold union at hz
        rcases (Bool.or_eq_true _ _).mp hz with hX | hA
        · exact sub_cl M (union X B) z (by unfold union; simp [hX])
        · have h1 : cl M B z = true := by rw [← hcl]; exact sub_cl M A z hA
          exact cl_mono M (sub_union_right X B) z h1
      have := cl_mono M hsub; rw [cl_idem] at this; exact this
    · have hsub : sub (union X B) (cl M (union X A)) := fun z hz => by
        unfold union at hz
        rcases (Bool.or_eq_true _ _).mp hz with hX | hB
        · exact sub_cl M (union X A) z (by unfold union; simp [hX])
        · have h1 : cl M A z = true := by rw [hcl]; exact sub_cl M B z hB
          exact cl_mono M (sub_union_right X A) z h1
      have := cl_mono M hsub; rw [cl_idem] at this; exact this
  apply finMatroid_ext; intro X
  change M.rk (union X A) - M.rk A = M.rk (union X B) - M.rk B
  have hru : M.rk (union X A) = M.rk (union X B) := by
    rw [← rk_cl M (union X A), ← rk_cl M (union X B), hcl_u X]
  rw [hru, hrkAB]

/-- For parallel nonloops `p ≠ q` in `M`, `(M \ q) / p = M / q`. -/
theorem contractElem_deleteElem_of_parallel {n : Nat} (M : FinMatroid n) {p q : Fin n}
    (hpq : p ≠ q) (hp : ¬ IsLoop M p) (hq : ¬ IsLoop M q)
    (hpar : M.rk (union (sing p) (sing q)) = 1) :
    contractElem (deleteElem M q) p = contractElem M q := by
  have hr1p := (not_isLoop_iff_rk_one M p).mp hp
  have hr1q := (not_isLoop_iff_rk_one M q).mp hq
  have hcl_pq : cl M (sing p) = cl M (sing q) := by
    have h1 : cl M (sing p) q = true := by
      unfold cl; apply decide_eq_true
      have hu : ins q (sing p) = union (sing p) (sing q) := by
        apply subset_ext; intro z; unfold ins union sing; exact Bool.or_comm _ _
      rw [hu, hpar, hr1p]
    have h2 : cl M (sing q) p = true := by
      unfold cl; apply decide_eq_true
      have hu : ins p (sing q) = union (sing p) (sing q) := by
        apply subset_ext; intro z; simp [ins, union, sing]
      rw [hu, hpar, hr1q]
    apply sub_antisymm
    · have hsub1 : sub (sing p) (cl M (sing q)) := fun z hz => by rw [of_decide_eq_true hz]; exact h2
      have := cl_mono M hsub1; rw [cl_idem] at this; exact this
    · have hsub2 : sub (sing q) (cl M (sing p)) := fun z hz => by rw [of_decide_eq_true hz]; exact h1
      have := cl_mono M hsub2; rw [cl_idem] at this; exact this
  apply finMatroid_ext; intro A
  rw [contractElem_rk, contractElem_rk, deleteElem_rk, deleteElem_rk]
  have hers : erase (sing p) q = sing p := by
    apply subset_ext; intro z; unfold erase sing
    by_cases h : z = p
    · subst h; simp [hpq]
    · simp [h]
  rw [hers, hr1p, hr1q]
  have hcl_A : cl M (erase (ins p A) q) = cl M (ins q A) := by
    apply sub_antisymm
    · have hsub : sub (erase (ins p A) q) (cl M (ins q A)) := fun z hz => by
        unfold erase ins at hz
        have ⟨h1, _⟩ := (Bool.and_eq_true _ _).mp hz
        rcases (Bool.or_eq_true _ _).mp h1 with hzp | hzA
        · rw [of_decide_eq_true hzp]
          have hp_clq : cl M (sing q) p = true := by rw [← hcl_pq]; exact sub_cl M (sing p) p (by simp [sing])
          exact cl_mono M (fun w hw => by rw [of_decide_eq_true hw]; simp [ins]) p hp_clq
        · exact sub_cl M _ z (by simp [ins, hzA])
      have := cl_mono M hsub; rw [cl_idem] at this; exact this
    · have hsub : sub (ins q A) (cl M (erase (ins p A) q)) := fun z hz => by
        unfold ins at hz
        rcases (Bool.or_eq_true _ _).mp hz with hzq | hzA
        · rw [of_decide_eq_true hzq]
          have hq_clp : cl M (sing p) q = true := by rw [hcl_pq]; exact sub_cl M (sing q) q (by simp [sing])
          exact cl_mono M (fun w hw => by rw [of_decide_eq_true hw]; unfold erase ins; simp [hpq]) q hq_clp
        · by_cases hzq' : z = q
          · subst hzq'
            have hq_clp : cl M (sing p) z = true := by rw [hcl_pq]; exact sub_cl M (sing z) z (by simp [sing])
            exact cl_mono M (fun w hw => by rw [of_decide_eq_true hw]; unfold erase ins; simp [hpq]) z hq_clp
          · exact sub_cl M _ z (by unfold erase ins; simp [hzA, hzq'])
      have := cl_mono M hsub; rw [cl_idem] at this; exact this
  have hrk_eq : M.rk (erase (ins p A) q) = M.rk (ins q A) := by
    rw [← rk_cl M (erase (ins p A) q), ← rk_cl M (ins q A), hcl_A]
  rw [hrk_eq]

/-- Injective matching comparison for `sumInt` when all target entries are nonnegative. -/
theorem sumInt_le_of_inj_match {α β : Type} [DecidableEq β]
    (l1 : List α) (l2 : List β) (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (f : α → β) (g1 : α → Int) (g2 : β → Int)
    (hinj : ∀ x ∈ l1, ∀ y ∈ l1, f x = f y → x = y)
    (hmem : ∀ x ∈ l1, f x ∈ l2)
    (heq : ∀ x ∈ l1, g1 x = g2 (f x))
    (hnn : ∀ y ∈ l2, 0 ≤ g2 y) :
    sumInt (l1.map g1) ≤ sumInt (l2.map g2) := by
  induction l1 generalizing l2 with
  | nil =>
    change 0 ≤ sumInt (l2.map g2)
    exact sumInt_map_nonneg l2 g2 hnn
  | cons a r ih =>
    rw [List.nodup_cons] at hnd1
    rw [List.map_cons, sumInt_cons]
    let y0 := f a
    have hy0_mem : y0 ∈ l2 := hmem a List.mem_cons_self
    -- Split l2 by filtering out y0!
    let l2' := l2.filter (fun y => !decide (y = y0))
    have hsplit : sumInt (l2.map g2) = g2 y0 + sumInt (l2'.map g2) := by
      have aux : ∀ l : List β, l.Nodup → y0 ∈ l →
          sumInt (l.map g2) = g2 y0 + sumInt ((l.filter (fun y => !decide (y = y0))).map g2) := by
        intro l hnd hm
        induction l with
        | nil => exact absurd hm List.not_mem_nil
        | cons z rest ihr =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, sumInt_cons, List.filter_cons]
          rw [List.mem_cons] at hm
          rcases hm with rfl | hrest
          · simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hfilt : ∀ l : List β, y0 ∉ l → l.filter (fun y => !decide (y = y0)) = l := by
              intro l hnm; induction l with
              | nil => rfl
              | cons w t iht =>
                rw [List.filter_cons]
                have hwz : w ≠ y0 := fun h => hnm (by rw [h]; exact List.mem_cons_self)
                simp only [decide_eq_false hwz, Bool.not_false, ↓reduceIte]
                congr 1; exact iht (fun hm' => hnm (List.mem_cons_of_mem w hm'))
            rw [hfilt rest hnd.1]
          · have hzy : z ≠ y0 := fun h => hnd.1 (by rw [h]; exact hrest)
            simp only [decide_eq_false hzy, Bool.not_false, ↓reduceIte, List.map_cons, sumInt_cons]
            rw [ihr hnd.2 hrest]; omega
      exact aux l2 hnd2 hy0_mem
    have hnd2' : l2'.Nodup := nodup_filter hnd2 _
    have hmem' : ∀ x ∈ r, f x ∈ l2' := fun x hx => by
      refine List.mem_filter.mpr ⟨hmem x (List.mem_cons_of_mem a hx), ?_⟩
      have hne : f x ≠ y0 := fun h => by
        have hxa := hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self h
        subst hxa; exact hnd1.1 hx
      simp [hne]
    have hrec := ih l2' hnd1.2 hnd2'
      (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
      hmem'
      (fun x hx => heq x (List.mem_cons_of_mem a hx))
      (fun y hy => hnn y (List.mem_filter.mp hy).1)
    have hga : g1 a = g2 y0 := heq a List.mem_cons_self
    rw [hsplit, hga]; omega

/-- Contraction of a single element followed by a subset equals contracting their union. -/
theorem contractSub_contractElem_eq {n : Nat} (M : FinMatroid n) (e : Fin n) (D : Subset n) :
    contractSub (contractElem M e) D = contractSub M (ins e D) := by
  apply finMatroid_ext; intro X
  change (contractElem M e).rk (union X D) - (contractElem M e).rk D =
         M.rk (union X (ins e D)) - M.rk (ins e D)
  rw [contractElem_rk, contractElem_rk]
  have hu : ins e (union X D) = union X (ins e D) := by
    apply subset_ext; intro z; unfold ins union; dsimp only
    cases decide (z = e) <;> cases X z <;> cases D z <;> rfl
  have hle1 : M.rk (sing e) ≤ M.rk (ins e D) :=
    M.rk_mono (sing e) (ins e D) (fun z hz => by rw [of_decide_eq_true hz]; simp [ins])
  have hle2 : M.rk (ins e D) ≤ M.rk (ins e (union X D)) :=
    M.rk_mono (ins e D) (ins e (union X D)) (fun z hz => by
      unfold ins at hz ⊢; exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by simp [h]) (fun h => by unfold union; simp [h]))
  rw [hu] at hle2 ⊢; omega

/-- **Lemma 7.2 (Triangle nesting & splitting via injective circuit matching)**:
    Let `T` be parallel-free on nonloops (`depCount T 2 = 0`), coloopless, of rank 5,
    with a triangle `{e, p, q}` (distinct nonloops of rank 2).
    Put `A = T \ e`, `B = (T / e) \ q`, `V = (T / e) / q`. Then:
    1. `g_i(B) ≤ g_i(A)` for `0 ≤ i ≤ 4`, and `g_i(V) ≤ g_i(B)` for `0 ≤ i ≤ 3`.
    2. If `0 ≤ g_4(A)`, `0 ≤ g_3(B)`, and top-clipped `g(A)`, `g(B)`, `g(V)` satisfy
       `IsMacSeq 5`, `IsMacSeq 4`, `IsMacSeq 3`, then top-clipped `g(T)` satisfies `IsMacSeq 5`. -/
theorem triangle_split_mac {n : Nat} (T : FinMatroid n) (hr : T.rank = 5)
    (hcol : IsColoopless T) (hpf : depCount T 2 = 0)
    {e p q : Fin n} (hep : e ≠ p) (heq : e ≠ q) (hpq : p ≠ q)
    (he_nl : ¬ IsLoop T e) (hp_nl : ¬ IsLoop T p) (hq_nl : ¬ IsLoop T q)
    (htri : T.rk (ins e (ins p (sing q))) = 2) :
    let A := deleteElem T e
    let B := deleteElem (contractElem T e) q
    let V := contractElem (contractElem T e) q
    (∀ i, i ≤ 4 → B.gCoeff i ≤ A.gCoeff i) ∧
    (∀ i, i ≤ 3 → V.gCoeff i ≤ B.gCoeff i) ∧
    (0 ≤ A.gCoeff 4 → 0 ≤ B.gCoeff 3 →
     IsMacSeq 5 (fun j => (A.gCoeff j).toNat) →
     IsMacSeq 4 (fun j => (B.gCoeff j).toNat) →
     IsMacSeq 3 (fun j => (V.gCoeff j).toNat) →
     IsMacSeq 5 (fun j => (T.gCoeff j).toNat)) := by
  intro A B V
  -- Every pair of distinct nonloops of T has rank 2
  have hpair2 : ∀ x y : Fin n, ¬ IsLoop T x → ¬ IsLoop T y → x ≠ y →
      T.rk (union (sing x) (sing y)) = 2 := by
    intro x y hx hy hxy
    let P2 := union (sing x) (sing y)
    have hP2_nl : sub P2 (nonloops T) := fun z hz => by
      unfold P2 union sing at hz
      exact ((Bool.or_eq_true _ _).mp hz).elim
        (fun h => by rw [of_decide_eq_true h]; exact (mem_nonloops_iff T x).mpr hx)
        (fun h => by rw [of_decide_eq_true h]; exact (mem_nonloops_iff T y).mpr hy)
    have hP2_c : card P2 = 2 := by
      have hu : P2 = ins x (sing y) := by apply subset_ext; intro z; simp [P2, union, ins, sing]
      rw [hu, card_ins_of_false (by unfold sing; simp [hxy]), card_sing]
    have hP2_ind : T.isIndep P2 = true := by
      cases hi : T.isIndep P2
      · exfalso
        have hge1 : 1 ≤ depCount T 2 := by
          unfold depCount
          have aux : ∀ l : List (Subset n), P2 ∈ l →
              1 ≤ l.countP (fun X => decide (sub X (nonloops T)) && !T.isIndep X && decide (card X = 2)) := by
            intro l hml; induction l with
            | nil => exact absurd hml List.not_mem_nil
            | cons X r ih =>
              rw [List.countP_cons]; rw [List.mem_cons] at hml
              rcases hml with rfl | hr'
              · simp [hP2_nl, hi, hP2_c]
              · have := ih hr'; omega
          exact aux (allSubsets n) (mem_allSubsets P2)
        omega
      · rfl
    rw [(isIndep_iff T P2).mp hP2_ind, hP2_c]
  have hr1e := (not_isLoop_iff_rk_one T e).mp he_nl
  have hr1p := (not_isLoop_iff_rk_one T p).mp hp_nl
  have hr1q := (not_isLoop_iff_rk_one T q).mp hq_nl
  have hTe_rk : (contractElem T e).rank = 4 := by have := contractElem_rank_of_not_loop T he_nl; omega
  have hTe_col : IsColoopless (contractElem T e) := coloopless_contractElem hcol e
  -- p and q are nonloops and parallel in T / e!
  have hp_nl_Te : ¬ IsLoop (contractElem T e) p := by
    unfold IsLoop; rw [contractElem_rk, hr1e]
    have hu : ins e (sing p) = union (sing e) (sing p) := by apply subset_ext; intro z; simp [ins, union, sing]
    rw [hu, hpair2 e p he_nl hp_nl hep]; omega
  have hq_nl_Te : ¬ IsLoop (contractElem T e) q := by
    unfold IsLoop; rw [contractElem_rk, hr1e]
    have hu : ins e (sing q) = union (sing e) (sing q) := by apply subset_ext; intro z; simp [ins, union, sing]
    rw [hu, hpair2 e q he_nl hq_nl heq]; omega
  have hpq_par_Te : (contractElem T e).rk (union (sing p) (sing q)) = 1 := by
    rw [contractElem_rk, hr1e]
    have hu : ins e (union (sing p) (sing q)) = ins e (ins p (sing q)) := by
      apply subset_ext; intro z; simp [ins, union, sing]
    rw [hu, htri]
  have hq_nc_Te : ¬ IsColoop (contractElem T e) q := hTe_col q
  have hB_rk : B.rank = 4 := by rw [deleteElem_rank_of_not_coloop (contractElem T e) hq_nc_Te, hTe_rk]
  have hV_rk : V.rank = 3 := by
    have := contractElem_rank_of_not_loop (contractElem T e) hq_nl_Te
    change V.rank + 1 = (contractElem T e).rank at this; omega
  have hV_col : IsColoopless V := coloopless_contractElem hTe_col q
  -- Step 1: B / p = V and g_i(V) ≤ g_i(B) for 0 ≤ i ≤ 3!
  have hBp_eq_V : contractElem B p = V :=
    contractElem_deleteElem_of_parallel (contractElem T e) hpq hp_nl_Te hq_nl_Te hpq_par_Te
  have hp_nl_B : ¬ IsLoop B p := by
    unfold IsLoop B; rw [deleteElem_rk]
    have her : erase (sing p) q = sing p := by
      apply subset_ext; intro z; unfold erase sing
      by_cases h : z = p
      · subst h; simp [hpq]
      · simp [h]
    rw [her]; exact hp_nl_Te
  have hBV_nest : ∀ i, i ≤ 3 → V.gCoeff i ≤ B.gCoeff i := by
    intro i hi
    by_cases hp_col : IsColoop B p
    · have h1 := gCoeff_contractElem_of_coloop B hp_col i
      rw [hBp_eq_V] at h1; omega
    · -- Any x ≠ p cannot be a coloop of B (otherwise q ∈ cl_{T/e}(erase fullSet x \ {q}) makes x a coloop of T/e)!
      have hB_col : IsColoopless B := by
        intro x hxcol
        by_cases hxp : x = p
        · subst hxp; exact hp_col hxcol
        · by_cases hxq : x = q
          · subst hxq
            have hql : IsLoop B x := by
              unfold IsLoop B; rw [deleteElem_rk]
              have her : erase (sing x) x = emptySet := by
                apply subset_ext; intro z; unfold erase sing emptySet; by_cases h : z = x <;> simp [h]
              rw [her, rk_empty]
            exact not_isLoop_of_coloop B hxcol hql
          · -- x ≠ p, x ≠ q: p ∈ erase (erase fullSet x) q, and q ∈ cl_{T/e} {p}!
            unfold IsColoop at hxcol; rw [hB_rk] at hxcol
            have hBer : B.rk (erase fullSet x) = (contractElem T e).rk (erase (erase fullSet x) q) := rfl
            rw [hBer] at hxcol
            have hq_cl : cl (contractElem T e) (erase (erase fullSet x) q) q = true := by
              have h1 : cl (contractElem T e) (sing p) q = true := by
                unfold cl; apply decide_eq_true
                have hu : ins q (sing p) = union (sing p) (sing q) := by
                  apply subset_ext; intro z; unfold ins union sing; exact Bool.or_comm _ _
                rw [hu, hpq_par_Te, (not_isLoop_iff_rk_one (contractElem T e) p).mp hp_nl_Te]
              exact cl_mono (contractElem T e) (fun z hz => by
                rw [of_decide_eq_true hz]; unfold erase fullSet; simp [Ne.symm hxp, hpq]) q h1
            have hins_eq : ins q (erase (erase fullSet x) q) = erase fullSet x := by
              apply subset_ext; intro z; unfold ins erase fullSet
              by_cases hzq : z = q
              · subst hzq; simp [Ne.symm hxq]
              · simp [hzq]
            have hrk_er : (contractElem T e).rk (erase fullSet x) = (contractElem T e).rk (erase (erase fullSet x) q) := by
              have h1 := of_decide_eq_true hq_cl
              rw [hins_eq] at h1; exact h1
            exact hTe_col x (by unfold IsColoop; omega)
      have hnest := rank4_coloopless_nest B hB_rk hB_col hp_nl_B hi
      rw [hBp_eq_V] at hnest; exact hnest
  -- Step 2: Closure-preserving injective circuit matching D ↦ C giving g_i(B) ≤ g_i(A) for 0 ≤ i ≤ 4!
  -- First express A.gCoeff i - B.gCoeff i via circuit_decomp_g!
  -- Note: A.gCoeff i - ((T/e).gCoeff i - (if 1 ≤ i then (T/e).gCoeff (i - 1) else 0))
  --       = T.gCoeff i - (T/e).gCoeff i = sum_C g_{i - (|C| - 1)}(T / C)
  -- Wait: T.gCoeff i = A.gCoeff i + (if 1 ≤ i then (T/e).gCoeff (i - 1) else 0),
  --       so A.gCoeff i = T.gCoeff i - (if 1 ≤ i then (T/e).gCoeff (i - 1) else 0),
  --       and B.gCoeff i = (T/e).gCoeff i - (if 1 ≤ i then V.gCoeff (i - 1) else 0)!
  --       Therefore:
  --       A.gCoeff i - B.gCoeff i = (T.gCoeff i - (T/e).gCoeff i)
  --                               - (if 1 ≤ i then (T/e).gCoeff (i - 1) - V.gCoeff (i - 1) else 0)!
  have hAB_diff : ∀ i : Nat,
      A.gCoeff i - B.gCoeff i =
        sumInt ((circuitsThrough T e).map (fun C =>
          if card C - 1 ≤ i then (contractSub T C).gCoeff (i - (card C - 1)) else 0)) -
        sumInt ((circuitsThrough (contractElem T e) q).map (fun D =>
          if card D ≤ i then (contractSub (contractElem T e) D).gCoeff (i - card D) else 0)) := by
    intro i
    have hT_dc := gCoeff_del_contract T he_nl (hcol e) i
    have hTe_dc := gCoeff_del_contract (contractElem T e) hq_nl_Te hq_nc_Te i
    have hcT := circuit_decomp_g T he_nl i
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, Int.add_zero] at hT_dc hTe_dc
      change T.gCoeff 0 = A.gCoeff 0 at hT_dc
      change (contractElem T e).gCoeff 0 = B.gCoeff 0 at hTe_dc
      -- At i = 0: every circuit D ∈ circuitsThrough (T/e) q has card D ≥ 2 > 0, so D-sum = 0!
      have hD0 : sumInt ((circuitsThrough (contractElem T e) q).map (fun D =>
          if card D ≤ 0 then (contractSub (contractElem T e) D).gCoeff (0 - card D) else 0)) = 0 := by
        apply sumInt_map_zero; intro D hD
        have ⟨hDc, hDq⟩ := (mem_circuitsThrough (contractElem T e) q D).mp hD
        have hge2 := circuit_card_ge_two_of_nonloop (contractElem T e) hq_nl_Te hDc hDq
        simp [show ¬(card D ≤ 0) by omega]
      rw [hD0]; omega
    · simp only [show 1 ≤ i by omega, ↓reduceIte] at hT_dc hTe_dc
      change T.gCoeff i = A.gCoeff i + (contractElem T e).gCoeff (i - 1) at hT_dc
      change (contractElem T e).gCoeff i = B.gCoeff i + V.gCoeff (i - 1) at hTe_dc
      have hcTe := circuit_decomp_g (contractElem T e) hq_nl_Te (i - 1)
      have hD_eq : sumInt ((circuitsThrough (contractElem T e) q).map (fun D =>
            if card D - 1 ≤ i - 1 then (contractSub (contractElem T e) D).gCoeff ((i - 1) - (card D - 1)) else 0)) =
          sumInt ((circuitsThrough (contractElem T e) q).map (fun D =>
            if card D ≤ i then (contractSub (contractElem T e) D).gCoeff (i - card D) else 0)) := by
        apply sumInt_map_congr; intro D hD
        have ⟨hDc, hDq⟩ := (mem_circuitsThrough (contractElem T e) q D).mp hD
        have hge2 := circuit_card_ge_two_of_nonloop (contractElem T e) hq_nl_Te hDc hDq
        by_cases hle : card D ≤ i
        · have hle' : card D - 1 ≤ i - 1 := by omega
          simp only [hle, hle', ↓reduceIte]
          congr 1; omega
        · have hle' : ¬(card D - 1 ≤ i - 1) := by omega
          simp [hle, hle']
      change (contractElem T e).gCoeff (i - 1) - V.gCoeff (i - 1) = _ at hcTe
      rw [hD_eq] at hcTe
      omega
  -- Define the matching map matchCirc : Subset n → Subset n!
  let matchCirc : Subset n → Subset n := fun D =>
    if T.isIndep D then ins e D else ins e (ins p (erase D q))
  -- Prove all 4 properties of matchCirc on circuitsThrough (T / e) q!
  have hmatch_props : ∀ D ∈ circuitsThrough (contractElem T e) q,
      matchCirc D ∈ circuitsThrough T e ∧
      card (matchCirc D) - 1 = card D ∧
      contractSub T (matchCirc D) = contractSub (contractElem T e) D ∧
      (matchCirc D q = T.isIndep D) ∧
      (T.isIndep D = false → matchCirc D p = true ∧ D p = false) := by
    intro D hD
    have ⟨hDcirc, hDq⟩ := (mem_circuitsThrough (contractElem T e) q D).mp hD
    have hDge2 := circuit_card_ge_two_of_nonloop (contractElem T e) hq_nl_Te hDcirc hDq
    -- e ∉ D (since e is a loop of T / e, while D is a circuit of size ≥ 2 in T / e!)
    have hDe : D e = false := by
      cases h : D e
      · rfl
      · exfalso
        have hcer := card_erase_of_true h
        obtain ⟨y, hy, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase D e) (by rw [card_empty]; omega)
        have hyD := erase_sub D e y hy
        have hey : e ≠ y := by unfold erase at hy; intro heq'; subst heq'; simp at hy
        have hsub_e : sub (sing e) (erase D y) := fun z hz => by
          rw [of_decide_eq_true hz]; unfold erase; simp [h, hey]
        have hind_e := (isIndep_iff (contractElem T e) (sing e)).mp (indep_subset (contractElem T e) (hDcirc.2 y hyD) hsub_e)
        rw [contractElem_rk] at hind_e
        have hu : ins e (sing e) = sing e := by apply subset_ext; intro z; simp [ins, sing]
        rw [hu, card_sing] at hind_e; omega
    have hD_rk_Te : (contractElem T e).rk D = card D - 1 := by have := circuit_rk hDcirc; omega
    rw [contractElem_rk, hr1e] at hD_rk_Te
    have hTe_ins_ge : 1 ≤ T.rk (ins e D) := by
      have := T.rk_mono (sing e) (ins e D) (fun z hz => by rw [of_decide_eq_true hz]; simp [ins]); omega
    have hT_eD_rk : T.rk (ins e D) = card D := by omega
    have hT_er_rk : ∀ x : Fin n, D x = true → T.rk (ins e (erase D x)) = card D := by
      intro x hxD
      have h1 := (isIndep_iff (contractElem T e) (erase D x)).mp (hDcirc.2 x hxD)
      rw [contractElem_rk, hr1e] at h1
      have hcer := card_erase_of_true hxD
      have hge1 : 1 ≤ T.rk (ins e (erase D x)) := by
        have := T.rk_mono (sing e) (ins e (erase D x)) (fun z hz => by rw [of_decide_eq_true hz]; simp [ins]); omega
      omega
    cases hDind : T.isIndep D
    · -- Case 2: D is dependent in T!
      -- Every proper subset of D is independent in T / e, hence independent in T!
      -- So D is a circuit of T with T.rk D = card D - 1, T.rk (ins e D) = card D (so e ∉ cl_T D)!
      -- Also p ∉ D (otherwise {p, q} ⊆ D would be a 2-circuit of T / e, forcing D = {p, q}, which IS independent in T!).
      have hD_sub_ind : ∀ x : Fin n, D x = true → T.isIndep (erase D x) = true := by
        intro x hxD
        have h1 := hT_er_rk x hxD
        have hcer := card_erase_of_true hxD
        have hle1 := rk_ins_le T e (erase D x)
        have hle2 := T.rk_le_card (erase D x)
        rw [isIndep_iff]; omega
      have hD_circ_T : IsCircuit T D := ⟨hDind, hD_sub_ind⟩
      have hD_rk_T : T.rk D = card D - 1 := by have := circuit_rk hD_circ_T; omega
      have hDp : D p = false := by
        cases h : D p
        · rfl
        · exfalso
          have hsub2 : sub (union (sing p) (sing q)) D := fun z hz => by
            unfold union sing at hz
            exact ((Bool.or_eq_true _ _).mp hz).elim (fun h1 => by rw [of_decide_eq_true h1]; exact h)
                                                    (fun h2 => by rw [of_decide_eq_true h2]; exact hDq)
          by_cases h2 : card D = 2
          · have hc2 : card (union (sing p) (sing q)) = 2 := by
              have hu : union (sing p) (sing q) = ins p (sing q) := by apply subset_ext; intro z; simp [union, ins, sing]
              rw [hu, card_ins_of_false (by unfold sing; simp [hpq]), card_sing]
            have hDeq : D = union (sing p) (sing q) := (eq_of_sub_of_card_eq hsub2 (by omega)).symm
            have hr2 := hpair2 p q hp_nl hq_nl hpq
            rw [hDeq, hr2, ← hDeq, h2] at hD_rk_T; omega
          · obtain ⟨z, hzD, hz2⟩ := exists_mem_sdiff_of_card_lt (A := union (sing p) (sing q)) (B := D)
              (by have hc2 : card (union (sing p) (sing q)) = 2 := by
                    have hu : union (sing p) (sing q) = ins p (sing q) := by apply subset_ext; intro w; simp [union, ins, sing]
                    rw [hu, card_ins_of_false (by unfold sing; simp [hpq]), card_sing]
                  omega)
            have hsub_er : sub (union (sing p) (sing q)) (erase D z) := fun w hw => by
              unfold erase; have hne : w ≠ z := fun he => by subst he; rw [hz2] at hw; exact Bool.noConfusion hw
              simp [hsub2 w hw, hne]
            have hind2 := (isIndep_iff (contractElem T e) (union (sing p) (sing q))).mp
              (indep_subset (contractElem T e) (hDcirc.2 z hzD) hsub_er)
            have hc2 : card (union (sing p) (sing q)) = 2 := by
              have hu : union (sing p) (sing q) = ins p (sing q) := by apply subset_ext; intro w; simp [union, ins, sing]
              rw [hu, card_ins_of_false (by unfold sing; simp [hpq]), card_sing]
            rw [hpq_par_Te, hc2] at hind2; omega
      let X := erase D q
      let C := ins e (ins p X)
      have hmatch_eq : matchCirc D = C := by unfold matchCirc; simp [hDind, C, X]
      have hX_card : card X = card D - 1 := by
        have := card_erase_of_true hDq; change card X + 1 = card D at this; omega
      have hXe : X e = false := by unfold X erase; simp [hDe]
      have hXp : X p = false := by unfold X erase; simp [hDp]
      have hXq : X q = false := by unfold X erase; simp
      have hC_card : card C = card D + 1 := by
        unfold C
        rw [card_ins_of_false (by unfold ins; simp [hep, hXe]), card_ins_of_false hXp]; omega
      have hCq : C q = false := by unfold C ins; simp [heq.symm, hpq.symm, hXq]
      have hCp : C p = true := by unfold C ins; simp
      -- Triangle closures: each of {e, p, q} lies in the closure of the other two!
      have htri_cl_p : cl T (union (sing e) (sing q)) p = true := by
        unfold cl; apply decide_eq_true
        have hu : ins p (union (sing e) (sing q)) = ins e (ins p (sing q)) := by
          apply subset_ext; intro z; unfold ins union sing
          cases decide (z = e) <;> cases decide (z = p) <;> cases decide (z = q) <;> rfl
        rw [hu, htri, hpair2 e q he_nl hq_nl heq]
      have htri_cl_q : cl T (union (sing e) (sing p)) q = true := by
        unfold cl; apply decide_eq_true
        have hu : ins q (union (sing e) (sing p)) = ins e (ins p (sing q)) := by
          apply subset_ext; intro z; unfold ins union sing
          cases decide (z = e) <;> cases decide (z = p) <;> cases decide (z = q) <;> rfl
        rw [hu, htri, hpair2 e p he_nl hp_nl hep]
      have htri_cl_e : cl T (union (sing p) (sing q)) e = true := by
        unfold cl; apply decide_eq_true
        have hu : ins e (union (sing p) (sing q)) = ins e (ins p (sing q)) := by
          apply subset_ext; intro z; simp [ins, union, sing]
        rw [hu, htri, hpair2 p q hp_nl hq_nl hpq]
      -- q ∈ cl_T X (since D = ins q X is a circuit of T!)
      have hq_clX : cl T X q = true := by
        unfold cl; apply decide_eq_true
        have hu : ins q X = D := by
          apply subset_ext; intro z; unfold ins X erase
          by_cases hzq : z = q
          · subst hzq; simp [hDq]
          · simp [hzq]
        have hrX : T.rk X = card D - 1 := by rw [(isIndep_iff T X).mp (hD_sub_ind q hDq), hX_card]
        rw [hu, hD_rk_T, hrX]
      -- Closure equality: cl T C = cl T (ins e D)!
      have hcl_eq : cl T C = cl T (ins e D) := by
        apply sub_antisymm
        · have hsub : sub C (cl T (ins e D)) := fun z hz => by
            unfold C ins at hz
            rcases (Bool.or_eq_true _ _).mp hz with hze | hz2
            · rw [of_decide_eq_true hze]; exact sub_cl T _ e (by simp [ins])
            · rcases (Bool.or_eq_true _ _).mp hz2 with hzp | hzX
              · rw [of_decide_eq_true hzp]
                exact cl_mono T (fun w hw => by
                  unfold union sing at hw; unfold ins
                  exact ((Bool.or_eq_true _ _).mp hw).elim (fun h => by simp [h]) (fun h => by rw [of_decide_eq_true h]; simp [hDq])) p htri_cl_p
              · exact sub_cl T _ z (by unfold ins; simp [erase_sub D q z hzX])
          have := cl_mono T hsub; rw [cl_idem] at this; exact this
        · have hsub : sub (ins e D) (cl T C) := fun z hz => by
            unfold ins at hz
            rcases (Bool.or_eq_true _ _).mp hz with hze | hzD
            · rw [of_decide_eq_true hze]; exact sub_cl T C e (by unfold C ins; simp)
            · by_cases hzq : z = q
              · subst hzq
                exact cl_mono T (fun w hw => by
                  unfold union sing at hw; unfold C ins
                  exact ((Bool.or_eq_true _ _).mp hw).elim (fun h => by simp [h]) (fun h => by simp [h])) z htri_cl_q
              · exact sub_cl T C z (by unfold C ins X erase; simp [hzD, hzq])
          have := cl_mono T hsub; rw [cl_idem] at this; exact this
      have hCrk : T.rk C = card D := by rw [← rk_cl T C, hcl_eq, rk_cl, hT_eD_rk]
      -- Prove C is a circuit of T!
      have hC_circ : IsCircuit T C := by
        refine ⟨by unfold FinMatroid.isIndep; rw [hCrk, hC_card]; exact decide_eq_false (by omega), fun z hzC => ?_⟩
        rw [isIndep_iff]
        have hcer_C : card (erase C z) = card D := by have := card_erase_of_true hzC; omega
        rw [hcer_C]
        by_cases hze : z = e
        · rw [hze]
          have her : erase C e = ins p X := by
            apply subset_ext; intro w; unfold erase C ins
            by_cases hwz : w = e
            · rw [hwz]; simp [hep, hXe]
            · simp [hwz]
          rw [her]
          -- X ∪ {p} is independent: if p ∈ cl_T X = cl_T D, then e ∈ cl_T {p, q} ⊆ cl_T D, contradicting T.rk (ins e D) = card D > card D - 1 = T.rk D!
          have hrX : T.rk X = card D - 1 := by rw [(isIndep_iff T X).mp (hD_sub_ind q hDq), hX_card]
          have hge := T.rk_mono X (ins p X) (sub_ins p X)
          have hle := rk_ins_le T p X
          by_cases hlt : T.rk (ins p X) = card D - 1
          · exfalso
            have hp_clX : cl T X p = true := by unfold cl; apply decide_eq_true; omega
            have hp_clD : cl T D p = true := cl_mono T (erase_sub D q) p hp_clX
            have he_clD : cl T D e = true := by
              have hsub_pq : sub (union (sing p) (sing q)) (cl T D) := fun w hw => by
                unfold union sing at hw
                exact ((Bool.or_eq_true _ _).mp hw).elim (fun h => by rw [of_decide_eq_true h]; exact hp_clD)
                                                        (fun h => by rw [of_decide_eq_true h]; exact sub_cl T D q hDq)
              have := cl_mono T hsub_pq e htri_cl_e; rw [cl_idem] at this; exact this
            have h1 := of_decide_eq_true he_clD
            omega
          · omega
        · by_cases hzp : z = p
          · rw [hzp]
            have her : erase C p = ins e X := by
              apply subset_ext; intro w; unfold erase C ins
              by_cases hwz : w = p
              · rw [hwz]; simp [hep.symm, hXp]
              · simp [hwz]
            rw [her]; exact hT_er_rk q hDq
          · -- z ∈ X: put J = erase X z; show T.rk (ins e (ins p J)) = card D!
            have hzX : X z = true := by
              unfold C ins at hzC
              rcases (Bool.or_eq_true _ _).mp hzC with h1 | hz2
              · exact absurd (of_decide_eq_true h1) hze
              · rcases (Bool.or_eq_true _ _).mp hz2 with h2 | h3
                · exact absurd (of_decide_eq_true h2) hzp
                · exact h3
            let J := erase X z
            have her : erase C z = ins e (ins p J) := by
              apply subset_ext; intro w; unfold J erase C ins
              by_cases hwz : w = z
              · rw [hwz]; simp [hze, hzp]
              · simp [hwz]
            rw [her]
            -- J ∪ {e} is independent of rank card D - 1 (since J ∪ {e} ⊆ ins e (erase D q), which is indep of card D)!
            have hJe_ind : T.isIndep (ins e J) = true := by
              have hsub_eX : sub (ins e J) (ins e X) := fun w hw => by
                unfold ins at hw ⊢; exact ((Bool.or_eq_true _ _).mp hw).elim (fun h => by simp [h]) (fun h => by simp [erase_sub X z w h])
              have heX_ind : T.isIndep (ins e X) = true := by
                rw [isIndep_iff, hT_er_rk q hDq, card_ins_of_false hXe, hX_card]; omega
              exact indep_subset T heX_ind hsub_eX
            have hJe_card : card (ins e J) = card D - 1 := by
              have hJe : J e = false := by unfold J erase; simp [hXe]
              have hcerX : card J + 1 = card X := card_erase_of_true hzX
              rw [card_ins_of_false hJe]; omega
            have hJe_rk : T.rk (ins e J) = card D - 1 := by rw [(isIndep_iff T _).mp hJe_ind, hJe_card]
            have hge := T.rk_mono (ins e J) (ins e (ins p J)) (fun w hw => by
              unfold ins at hw ⊢; exact ((Bool.or_eq_true _ _).mp hw).elim (fun h => by simp [h]) (fun h => by simp [h]))
            have hle : T.rk (ins e (ins p J)) ≤ card D := by
              have := T.rk_mono (ins e (ins p J)) C (fun w hw => by
                unfold ins at hw; unfold C ins
                rcases (Bool.or_eq_true _ _).mp hw with h1 | hw2
                · simp [h1]
                · rcases (Bool.or_eq_true _ _).mp hw2 with h2 | h3
                  · simp [h2]
                  · simp [erase_sub X z w h3])
              omega
            by_cases hlt : T.rk (ins e (ins p J)) = card D - 1
            · exfalso
              -- p ∈ cl_T (ins e J) → q ∈ cl_T (ins e J)!
              have hp_cl : cl T (ins e J) p = true := by
                unfold cl; apply decide_eq_true
                have hu : ins p (ins e J) = ins e (ins p J) := by
                  apply subset_ext; intro w; unfold ins; cases decide (w = p) <;> cases decide (w = e) <;> rfl
                rw [hu, hlt, hJe_rk]
              have hq_cl : cl T (ins e J) q = true := by
                have hsub_ep : sub (union (sing e) (sing p)) (cl T (ins e J)) := fun w hw => by
                  unfold union sing at hw
                  exact ((Bool.or_eq_true _ _).mp hw).elim (fun h => by rw [of_decide_eq_true h]; exact sub_cl T _ e (by simp [ins]))
                                                          (fun h => by rw [of_decide_eq_true h]; exact hp_cl)
                have := cl_mono T hsub_ep q htri_cl_q; rw [cl_idem] at this; exact this
              -- Since J ∪ {q} = erase D z is independent of size card D - 1 (as z ∈ D),
              -- T.rk (ins q J) = card D - 1 = T.rk (ins e J), AND q ∈ cl_T (ins e J) gives T.rk (ins q (ins e J)) = card D - 1!
              -- Hence T.rk (ins e (ins q J)) = card D - 1 = T.rk (ins q J), so e ∈ cl_T (ins q J) ⊆ cl_T D — CONTRADICTION!
              have hzD : D z = true := erase_sub D q z hzX
              have hqJ_eq : ins q J = erase D z := by
                apply subset_ext; intro w; unfold ins J X erase
                by_cases hwq : w = q
                · rw [hwq]
                  have hne : q ≠ z := fun h => by subst h; rw [hXq] at hzX; exact Bool.noConfusion hzX
                  simp [hDq, hne]
                · simp [hwq]
              have hrk_qJ : T.rk (ins q J) = card D - 1 := by
                rw [hqJ_eq, (isIndep_iff T _).mp (hD_sub_ind z hzD)]
                have := card_erase_of_true hzD; omega
              have hrk_eqJ : T.rk (ins e (ins q J)) = card D - 1 := by
                have hu : ins e (ins q J) = ins q (ins e J) := by
                  apply subset_ext; intro w; unfold ins; cases decide (w = e) <;> cases decide (w = q) <;> rfl
                rw [hu, of_decide_eq_true hq_cl, hJe_rk]
              have he_cl_qJ : cl T (ins q J) e = true := by unfold cl; apply decide_eq_true; omega
              have he_clD : cl T D e = true := cl_mono T (by rw [hqJ_eq]; exact erase_sub D z) e he_cl_qJ
              have h1 := of_decide_eq_true he_clD
              omega
            · omega
      rw [hmatch_eq]
      refine ⟨(mem_circuitsThrough T e C).mpr ⟨hC_circ, by unfold C ins; simp⟩,
              by omega,
              by rw [contractSub_contractElem_eq T e D]; exact contractSub_eq_of_cl_eq T hcl_eq,
              hCq,
              fun _ => ⟨hCp, hDp⟩⟩
    · -- Case 1: D is independent in T! Then C = ins e D is a circuit of T!
      let C := ins e D
      have hmatch_eq : matchCirc D = C := by unfold matchCirc; simp [hDind, C]
      have hC_card : card C = card D + 1 := card_ins_of_false hDe
      have hC_circ : IsCircuit T C := by
        refine ⟨by unfold FinMatroid.isIndep; rw [hT_eD_rk, hC_card]; exact decide_eq_false (by omega), fun z hzC => ?_⟩
        rw [isIndep_iff]
        have hcer : card (erase C z) = card D := by have := card_erase_of_true hzC; omega
        rw [hcer]
        by_cases hze : z = e
        · subst hze
          have her : erase C z = D := erase_ins_of_false hDe
          rw [her]; exact (isIndep_iff T D).mp hDind
        · have hzD : D z = true := by
            unfold C ins at hzC
            exact ((Bool.or_eq_true _ _).mp hzC).elim (fun h => absurd (of_decide_eq_true h) hze) id
          have her : erase C z = ins e (erase D z) := by
            apply subset_ext; intro w; unfold erase C ins; dsimp only
            by_cases hwz : w = z
            · rw [hwz]; simp [hze]
            · simp [hwz]
          rw [her]; exact hT_er_rk z hzD
      rw [hmatch_eq]
      refine ⟨(mem_circuitsThrough T e C).mpr ⟨hC_circ, by unfold C ins; simp⟩,
              by omega,
              by rw [contractSub_contractElem_eq T e D],
              by unfold C ins; simp [hDq],
              fun hf => Bool.noConfusion hf⟩
  -- Prove matchCirc is injective on circuitsThrough (T / e) q!
  have hmatch_inj : ∀ D1 ∈ circuitsThrough (contractElem T e) q, ∀ D2 ∈ circuitsThrough (contractElem T e) q,
      matchCirc D1 = matchCirc D2 → D1 = D2 := by
    intro D1 hD1 D2 hD2 heq_m
    have hp1 := hmatch_props D1 hD1
    have hp2 := hmatch_props D2 hD2
    have hDq1 := ((mem_circuitsThrough (contractElem T e) q D1).mp hD1).2
    have hDq2 := ((mem_circuitsThrough (contractElem T e) q D2).mp hD2).2
    have hind_eq : T.isIndep D1 = T.isIndep D2 := by rw [← hp1.2.2.2.1, ← hp2.2.2.2.1, heq_m]
    -- Helper: e ∉ D for any D ∈ circuitsThrough (T / e) q
    have hDe_fn : ∀ D ∈ circuitsThrough (contractElem T e) q, D e = false := by
      intro D hD
      have ⟨hDc, hDq⟩ := (mem_circuitsThrough (contractElem T e) q D).mp hD
      have hDge2 := circuit_card_ge_two_of_nonloop (contractElem T e) hq_nl_Te hDc hDq
      cases h : D e
      · rfl
      · exfalso
        have hcer := card_erase_of_true h
        obtain ⟨y, hy, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase D e) (by rw [card_empty]; omega)
        have hyD := erase_sub D e y hy
        have hey : e ≠ y := by unfold erase at hy; intro heq'; subst heq'; simp at hy
        have hsub_e : sub (sing e) (erase D y) := fun z hz => by
          rw [of_decide_eq_true hz]; unfold erase; simp [h, hey]
        have hind_e := (isIndep_iff (contractElem T e) (sing e)).mp (indep_subset (contractElem T e) (hDc.2 y hyD) hsub_e)
        rw [contractElem_rk] at hind_e
        have hu : ins e (sing e) = sing e := by apply subset_ext; intro z; simp [ins, sing]
        rw [hu, card_sing] at hind_e; omega
    have hDe1 := hDe_fn D1 hD1
    have hDe2 := hDe_fn D2 hD2
    cases h1 : T.isIndep D1
    · have h2 : T.isIndep D2 = false := by rw [← hind_eq, h1]
      have hDp1 := (hp1.2.2.2.2 h1).2
      have hDp2 := (hp2.2.2.2.2 h2).2
      unfold matchCirc at heq_m; simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at heq_m
      apply subset_ext; intro z
      by_cases hze : z = e
      · subst hze; rw [hDe1, hDe2]
      · by_cases hzp : z = p
        · subst hzp; rw [hDp1, hDp2]
        · by_cases hzq : z = q
          · subst hzq; rw [hDq1, hDq2]
          · have h := congrFun heq_m z
            unfold ins erase at h; simp [hze, hzp, hzq] at h; exact h
    · have h2 : T.isIndep D2 = true := by rw [← hind_eq, h1]
      unfold matchCirc at heq_m; simp only [h1, h2, ↓reduceIte] at heq_m
      apply subset_ext; intro z
      by_cases hze : z = e
      · subst hze; rw [hDe1, hDe2]
      · have h := congrFun heq_m z
        unfold ins at h; simp [hze] at h; exact h
  -- Prove g_i(B) ≤ g_i(A) for all 0 ≤ i ≤ 4!
  have hAB_nest : ∀ i, i ≤ 4 → B.gCoeff i ≤ A.gCoeff i := by
    intro i hi
    have hd := hAB_diff i
    suffices hle :
        sumInt ((circuitsThrough (contractElem T e) q).map (fun D =>
          if card D ≤ i then (contractSub (contractElem T e) D).gCoeff (i - card D) else 0)) ≤
        sumInt ((circuitsThrough T e).map (fun C =>
          if card C - 1 ≤ i then (contractSub T C).gCoeff (i - (card C - 1)) else 0)) by omega
    apply sumInt_le_of_inj_match (circuitsThrough (contractElem T e) q) (circuitsThrough T e)
      (circuitsThrough_nodup _ _) (circuitsThrough_nodup _ _) matchCirc _ _
      hmatch_inj (fun D hD => (hmatch_props D hD).1)
      (fun D hD => by
        have hp := hmatch_props D hD
        rw [hp.2.1, hp.2.2.1])
      (fun C hC => by
        have ⟨hCcirc, hCe⟩ := (mem_circuitsThrough T e C).mp hC
        by_cases hle : card C - 1 ≤ i
        · simp only [hle, ↓reduceIte]
          -- Since T is parallel-free on nonloops and C is a circuit through nonloop e, card C ≥ 3!
          have hCge2 := circuit_card_ge_two_of_nonloop T he_nl hCcirc hCe
          have hCnl : sub C (nonloops T) := fun x hx => by
            rw [mem_nonloops_iff]; intro hl
            have hcer := card_erase_of_true hx
            obtain ⟨y, hy, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase C x) (by rw [card_empty]; omega)
            have hyC := erase_sub C x y hy
            have hxy : x ≠ y := by unfold erase at hy; intro h'; subst h'; simp at hy
            have hsub_s : sub (sing x) (erase C y) := fun z hz => by rw [of_decide_eq_true hz]; unfold erase; simp [hx, hxy]
            have hind := (isIndep_iff T (sing x)).mp (indep_subset T (hCcirc.2 y hyC) hsub_s)
            rw [hl, card_sing] at hind; omega
          have hCge3 : 3 ≤ card C := by
            by_cases h2 : card C = 2
            · exfalso
              obtain ⟨x, hx, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := C) (by rw [card_empty]; omega)
              have hcer := card_erase_of_true hx
              obtain ⟨y, hy, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase C x) (by rw [card_empty]; omega)
              have hyC := erase_sub C x y hy
              have hxy : x ≠ y := by unfold erase at hy; intro h'; subst h'; simp at hy
              have hC2 : C = union (sing x) (sing y) := by
                have hsub : sub (union (sing x) (sing y)) C := fun z hz => by
                  unfold union sing at hz
                  exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by rw [of_decide_eq_true h]; exact hx)
                                                          (fun h => by rw [of_decide_eq_true h]; exact hyC)
                have hc : card (union (sing x) (sing y)) = 2 := by
                  have hu : union (sing x) (sing y) = ins x (sing y) := by apply subset_ext; intro z; simp [union, ins, sing]
                  rw [hu, card_ins_of_false (by unfold sing; simp [hxy]), card_sing]
                exact (eq_of_sub_of_card_eq hsub (by omega)).symm
              have hrk := circuit_rk hCcirc
              have hr2 := hpair2 x y ((mem_nonloops_iff T x).mp (hCnl x hx)) ((mem_nonloops_iff T y).mp (hCnl y hyC)) hxy
              rw [h2] at hrk; rw [hC2, hr2] at hrk; omega
            · omega
          have hCcol : IsColoopless (contractSub T C) := coloopless_contractSub hcol C
          have hCrk : (contractSub T C).rank = 5 - (card C - 1) := by
            rw [contractSub_circuit_rank T hCcirc, hr]
          let k := i - (card C - 1)
          have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hk_cases with hk0 | hk1 | hk2
          · change 0 ≤ (contractSub T C).gCoeff k; rw [hk0]; simp only [FinMatroid.gCoeff]; rw [hCoeff_zero]; omega
          · change 0 ≤ (contractSub T C).gCoeff k; rw [hk1]
            exact gCoeff_one_nonneg_of_coloopless (contractSub T C) (by omega) hCcol
          · change 0 ≤ (contractSub T C).gCoeff k; rw [hk2]
            have hCr3 : (contractSub T C).rank = 3 := by omega
            exact (rank3_coloopless_mac (contractSub T C) hCr3 hCcol).2.1
        · simp [hle])
  -- Step 3: Pure-arithmetic IsMacSeq 5 lift using mac_tri_deg2 and mac_add_min3!
  refine ⟨hAB_nest, hBV_nest, ?_⟩
  intro hAg4 hBg3 hAmac hBmac hVmac
  -- First record the triangle-split gCoeff identities:
  -- T.gCoeff j = A.gCoeff j + (if 1 ≤ j then B.gCoeff (j - 1) else 0) + (if 2 ≤ j then V.gCoeff (j - 2) else 0)!
  have hg_split : ∀ j : Nat,
      T.gCoeff j = A.gCoeff j +
        (if 1 ≤ j then B.gCoeff (j - 1) else 0) +
        (if 2 ≤ j then V.gCoeff (j - 2) else 0) := by
    intro j
    have h1 := gCoeff_del_contract T he_nl (hcol e) j
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp at h1 ⊢; exact h1
    · simp only [show 1 ≤ j by omega, ↓reduceIte] at h1 ⊢
      change T.gCoeff j = A.gCoeff j + (contractElem T e).gCoeff (j - 1) at h1
      have h2 := gCoeff_del_contract (contractElem T e) hq_nl_Te hq_nc_Te (j - 1)
      by_cases hj2 : 2 ≤ j
      · have hjm : 1 ≤ j - 1 := by omega
        have hjm2 : j - 1 - 1 = j - 2 := by omega
        simp only [hjm, ↓reduceIte, hjm2] at h2
        change (contractElem T e).gCoeff (j - 1) = B.gCoeff (j - 1) + V.gCoeff (j - 2) at h2
        simp only [hj2, ↓reduceIte]; omega
      · have hjm : ¬(1 ≤ j - 1) := by omega
        simp only [hjm, ↓reduceIte, Int.add_zero] at h2
        change (contractElem T e).gCoeff (j - 1) = B.gCoeff (j - 1) at h2
        simp only [hj2, ↓reduceIte, Int.add_zero]; omega
  -- Nonnegativity of low-degree gCoeffs:
  -- V is coloopless rank 3 → 0 ≤ V.gCoeff 1, 0 ≤ V.gCoeff 2!
  -- By nesting V ≤ B ≤ A: 0 ≤ B.gCoeff 1, 0 ≤ B.gCoeff 2, 0 ≤ A.gCoeff 1, 0 ≤ A.gCoeff 2, 0 ≤ A.gCoeff 3!
  have hV_low := rank3_coloopless_mac V hV_rk hV_col
  have hVg0 : V.gCoeff 0 = 1 := by simp only [FinMatroid.gCoeff]; exact hCoeff_zero V
  have hBg0 : B.gCoeff 0 = 1 := by simp only [FinMatroid.gCoeff]; exact hCoeff_zero B
  have hVg1 : 0 ≤ V.gCoeff 1 := hV_low.1
  have hVg2 : 0 ≤ V.gCoeff 2 := hV_low.2.1
  have hBg1 : 0 ≤ B.gCoeff 1 := Int.le_trans hVg1 (hBV_nest 1 (by omega))
  have hBg2 : 0 ≤ B.gCoeff 2 := Int.le_trans hVg2 (hBV_nest 2 (by omega))
  have hAg1 : 0 ≤ A.gCoeff 1 := Int.le_trans hBg1 (hAB_nest 1 (by omega))
  have hAg2 : 0 ≤ A.gCoeff 2 := Int.le_trans hBg2 (hAB_nest 2 (by omega))
  have hAg3 : 0 ≤ A.gCoeff 3 := Int.le_trans hBg3 (hAB_nest 3 (by omega))
  refine ⟨by change (T.hCoeff 0).toNat = 1; rw [hCoeff_zero T]; rfl, ?_⟩
  intro j hj1 hj5
  have hcases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · -- j = 1: T.gCoeff 2 ≤ mac 1 (T.gCoeff 1)
    have hTg1 : 0 ≤ T.gCoeff 1 := by have := hg_split 1; simp at this; omega
    exact gCoeff_two_le_mac_one T (by omega) hTg1
  · -- j = 2: use mac_tri_deg2!
    dsimp only
    have hs2 := hg_split 2; simp only [show 1 ≤ 2 by omega, show 2 ≤ 2 by omega, ↓reduceIte] at hs2
    have hs3 := hg_split 3; simp only [show 1 ≤ 3 by omega, show 2 ≤ 3 by omega, ↓reduceIte] at hs3
    have h21 : 2 - 1 = 1 := rfl; have h22 : 2 - 2 = 0 := rfl
    have h31 : 3 - 1 = 2 := rfl; have h32 : 3 - 2 = 1 := rfl
    rw [h21, h22, hVg0] at hs2; rw [h31, h32] at hs3
    have hT2_nat : (T.gCoeff 2).toNat = (A.gCoeff 2).toNat + (B.gCoeff 1).toNat + 1 := by omega
    have hT3_nat : (T.gCoeff 3).toNat = (A.gCoeff 3).toNat + (B.gCoeff 2).toNat + (V.gCoeff 1).toNat := by omega
    have hA23 : (A.gCoeff 3).toNat ≤ mac 2 (A.gCoeff 2).toNat := hAmac.2 2 (by omega) (by omega)
    have hB12 : (B.gCoeff 2).toNat ≤ mac 1 (B.gCoeff 1).toNat := hBmac.2 1 (by omega) (by omega)
    have hB2_le_A2 : (B.gCoeff 2).toNat ≤ (A.gCoeff 2).toNat := by have := hAB_nest 2 (by omega); omega
    have hV1_le_B1 : (V.gCoeff 1).toNat ≤ (B.gCoeff 1).toNat := by have := hBV_nest 1 (by omega); omega
    have htri2 := mac_tri_deg2 (A.gCoeff 2).toNat (B.gCoeff 1).toNat
    rw [hT2_nat, hT3_nat]; omega
  · -- j = 3: use mac_add_min3 (j := 1)!
    dsimp only
    have hs3 := hg_split 3; simp only [show 1 ≤ 3 by omega, show 2 ≤ 3 by omega, ↓reduceIte] at hs3
    have hs4 := hg_split 4; simp only [show 1 ≤ 4 by omega, show 2 ≤ 4 by omega, ↓reduceIte] at hs4
    have h31 : 3 - 1 = 2 := rfl; have h32 : 3 - 2 = 1 := rfl
    have h41 : 4 - 1 = 3 := rfl; have h42 : 4 - 2 = 2 := rfl
    rw [h31, h32] at hs3; rw [h41, h42] at hs4
    have hT3_nat : (T.gCoeff 3).toNat = (A.gCoeff 3).toNat + (B.gCoeff 2).toNat + (V.gCoeff 1).toNat := by omega
    have hT4_nat : (T.gCoeff 4).toNat = (A.gCoeff 4).toNat + (B.gCoeff 3).toNat + (V.gCoeff 2).toNat := by omega
    have hA34 : (A.gCoeff 4).toNat ≤ mac 3 (A.gCoeff 3).toNat := hAmac.2 3 (by omega) (by omega)
    have hB23 : (B.gCoeff 3).toNat ≤ mac 2 (B.gCoeff 2).toNat := hBmac.2 2 (by omega) (by omega)
    have hV12 : (V.gCoeff 2).toNat ≤ mac 1 (V.gCoeff 1).toNat := hVmac.2 1 (by omega) (by omega)
    have hB3_le_A3 : (B.gCoeff 3).toNat ≤ (A.gCoeff 3).toNat := by have := hAB_nest 3 (by omega); omega
    have hV2_le_B2 : (V.gCoeff 2).toNat ≤ (B.gCoeff 2).toNat := by have := hBV_nest 2 (by omega); omega
    have hm3 := mac_add_min3 (d := 3) (by omega) (A.gCoeff 3).toNat (B.gCoeff 2).toNat (V.gCoeff 1).toNat
    simp only [show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl] at hm3
    rw [hT3_nat, hT4_nat]; omega
  · -- j = 4: use mac_add_min3 (d := 4)!
    dsimp only
    have hs4 := hg_split 4; simp only [show 1 ≤ 4 by omega, show 2 ≤ 4 by omega, ↓reduceIte] at hs4
    have hs5 := hg_split 5; simp only [show 1 ≤ 5 by omega, show 2 ≤ 5 by omega, ↓reduceIte] at hs5
    have h41 : 4 - 1 = 3 := rfl; have h42 : 4 - 2 = 2 := rfl
    have h51 : 5 - 1 = 4 := rfl; have h52 : 5 - 2 = 3 := rfl
    rw [h41, h42] at hs4; rw [h51, h52] at hs5
    have hT4_nat : (T.gCoeff 4).toNat = (A.gCoeff 4).toNat + (B.gCoeff 3).toNat + (V.gCoeff 2).toNat := by omega
    have hT5_le : (T.gCoeff 5).toNat ≤ (A.gCoeff 5).toNat + (B.gCoeff 4).toNat + (V.gCoeff 3).toNat := by omega
    have hA45 : (A.gCoeff 5).toNat ≤ mac 4 (A.gCoeff 4).toNat := hAmac.2 4 (by omega) (by omega)
    have hB34 : (B.gCoeff 4).toNat ≤ mac 3 (B.gCoeff 3).toNat := hBmac.2 3 (by omega) (by omega)
    have hV23 : (V.gCoeff 3).toNat ≤ mac 2 (V.gCoeff 2).toNat := hVmac.2 2 (by omega) (by omega)
    have hB4_le_A4 : (B.gCoeff 4).toNat ≤ (A.gCoeff 4).toNat := by have := hAB_nest 4 (by omega); omega
    have hV3_le_B3 : (V.gCoeff 3).toNat ≤ (B.gCoeff 3).toNat := by have := hBV_nest 3 (by omega); omega
    have hm4 := mac_add_min3 (d := 4) (by omega) (A.gCoeff 4).toNat (B.gCoeff 3).toNat (V.gCoeff 2).toNat
    simp only [show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl] at hm4
    change (T.gCoeff 5).toNat ≤ mac 4 (T.gCoeff 4).toNat
    rw [hT4_nat]; omega

/-! ## Section 2: Binary-Core Sign Certificate & Persistence (Proposition 7.3) -/

/-- The 9-column binary extension of `R_8` adjoining `b = r8Cols p ⊕ r8Cols q` at index 8. -/
def kbinCols (p q : Fin 8) : Fin 9 → Vec 5 :=
  fun i => if h : i.val < 8 then r8Cols ⟨i.val, h⟩ else vXor (r8Cols p) (r8Cols q)

/-- The binary projection `K_bin = (R_8 + b) / b` on `Fin 8`. -/
def kbinMatroid (p q : Fin 8) : FinMatroid 8 :=
  pullback (fun i : Fin 8 => ⟨i.val, by omega⟩)
    (contractElem (gf2Matroid (kbinCols p q)) ⟨8, by decide⟩)

/-- Fast 5-bit XOR pair-hit test `r8Cols p ⊕ r8Cols q = r8Cols s ⊕ r8Cols t`. -/
def kbinPairHit (p q s t : Fin 8) : Bool :=
  decide (vXor (r8Cols p) (r8Cols q) = vXor (r8Cols s) (r8Cols t))

/-- Fast 5-bit XOR triple-hit test `r8Cols p ⊕ r8Cols q = r8Cols a ⊕ r8Cols b ⊕ r8Cols c`. -/
def kbinTriHit (p q a b c : Fin 8) : Bool :=
  decide (vXor (r8Cols p) (r8Cols q) = vXor (vXor (r8Cols a) (r8Cols b)) (r8Cols c))

/-- All 2-subsets `{s, t} ⊆ erase fullSet q` listed canonically with `s.val < t.val`. -/
def pairs8 (q : Fin 8) : List (Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap (fun s =>
    if s = q then []
    else ((List.finRange 8).filter (fun t => decide (s.val < t.val) && !decide (t = q))).map (fun t => (s, t)))

/-- All 3-subsets `{a, b, c} ⊆ erase fullSet q` listed canonically with `a.val < b.val < c.val`. -/
def triples8 (q : Fin 8) : List (Fin 8 × Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap (fun a =>
    if a = q then []
    else (List.finRange 8).flatMap (fun b =>
      if !(a.val < b.val) || b = q then []
      else ((List.finRange 8).filter (fun c => decide (b.val < c.val) && !decide (c = q))).map (fun c => (a, b, c))))

/-- Binary parallel-pair count `u` in `K_bin \ q`. -/
def uBinFast (p q : Fin 8) : Nat :=
  (pairs8 q).countP (fun st => kbinPairHit p q st.1 st.2)

/-- Binary independent-pair dependent-triple count `L` in `K_bin \ q`. -/
def lBinFast (p q : Fin 8) : Nat :=
  (triples8 q).countP (fun abc =>
    kbinTriHit p q abc.1 abc.2.1 abc.2.2 &&
    !kbinPairHit p q abc.1 abc.2.1 &&
    !kbinPairHit p q abc.1 abc.2.2 &&
    !kbinPairHit p q abc.2.1 abc.2.2)

theorem r8_pair_xor_ne_zero (p q : Fin 8) (hpq : p ≠ q) :
    vXor (r8Cols p) (r8Cols q) ≠ vZero := by
  revert p q hpq; decide

theorem r8_xor_pair_ne_col (p q s : Fin 8) (hpq : p ≠ q) :
    vXor (r8Cols p) (r8Cols q) ≠ r8Cols s := by
  revert p q s hpq; decide

/-- All 70 ordered 4-subsets of `Fin 8`. -/
def quads8 : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap (fun a =>
    (List.finRange 8).flatMap (fun b =>
      if !(a.val < b.val) then []
      else (List.finRange 8).flatMap (fun c =>
        if !(b.val < c.val) then []
        else ((List.finRange 8).filter (fun d => decide (c.val < d.val))).map (fun d => (a, b, c, d)))))

theorem quads8_nodup : quads8.Nodup := by decide

theorem mem_quads8_iff (a b c d : Fin 8) :
    (a, b, c, d) ∈ quads8 ↔ a.val < b.val ∧ b.val < c.val ∧ c.val < d.val := by
  unfold quads8
  constructor
  · intro h
    rw [List.mem_flatMap] at h; obtain ⟨a', _, h⟩ := h
    rw [List.mem_flatMap] at h; obtain ⟨b', _, h⟩ := h
    by_cases hab : a'.val < b'.val
    · simp only [hab, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      rw [List.mem_flatMap] at h; obtain ⟨c', _, h⟩ := h
      by_cases hbc : b'.val < c'.val
      · simp only [hbc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        rw [List.mem_map] at h; obtain ⟨d', hd', heq⟩ := h
        have hcd := of_decide_eq_true (List.mem_filter.mp hd').2
        injection heq with ha h1; injection h1 with hb h2; injection h2 with hc hd
        subst ha hb hc hd; exact ⟨hab, hbc, hcd⟩
      · simp only [hbc, decide_false, Bool.not_false, ↓reduceIte] at h; exact absurd h List.not_mem_nil
    · simp only [hab, decide_false, Bool.not_false, ↓reduceIte] at h; exact absurd h List.not_mem_nil
  · rintro ⟨hab, hbc, hcd⟩
    rw [List.mem_flatMap]; refine ⟨a, List.mem_finRange a, ?_⟩
    rw [List.mem_flatMap]; refine ⟨b, List.mem_finRange b, ?_⟩
    simp only [hab, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [List.mem_flatMap]; refine ⟨c, List.mem_finRange c, ?_⟩
    simp only [hbc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [List.mem_map]; exact ⟨d, List.mem_filter.mpr ⟨List.mem_finRange d, decide_eq_true hcd⟩, rfl⟩

/-- Fast 5-bit XOR 4-circuit predicate on `R_8`: `a ⊕ b ⊕ c ⊕ d = 0`. -/
def r8QuadXorZero (a b c d : Fin 8) : Bool :=
  decide (vXor (vXor (r8Cols a) (r8Cols b)) (vXor (r8Cols c) (r8Cols d)) = vZero)

theorem r8_quad_xor_count :
    quads8.countP (fun q => r8QuadXorZero q.1 q.2.1 q.2.2.1 q.2.2.2) = 3 := by
  decide

theorem r8_quad_xor_classify (a b c d : Fin 8)
    (hab : a.val < b.val) (hbc : b.val < c.val) (hcd : c.val < d.val)
    (h : r8QuadXorZero a b c d = true) :
    (a.val = 3 ∧ b.val = 4 ∧ c.val = 5 ∧ d.val = 6) ∨
    (a.val = 2 ∧ b.val = 4 ∧ c.val = 5 ∧ d.val = 7) ∨
    (a.val = 2 ∧ b.val = 3 ∧ c.val = 6 ∧ d.val = 7) := by
  revert a b c d hab hbc hcd h; decide

/-- None of the 3 four-circuits of `R_8` spans `r8Cols 0 ⊕ r8Cols 1`. -/
theorem r8_4circ_not_span_01 :
    (gf2Span r8Cols (ins ⟨3, by decide⟩ (ins ⟨4, by decide⟩ (ins ⟨5, by decide⟩ (sing ⟨6, by decide⟩))))).elem
      (vXor (r8Cols ⟨0, by decide⟩) (r8Cols ⟨1, by decide⟩)) = false ∧
    (gf2Span r8Cols (ins ⟨2, by decide⟩ (ins ⟨4, by decide⟩ (ins ⟨5, by decide⟩ (sing ⟨7, by decide⟩))))).elem
      (vXor (r8Cols ⟨0, by decide⟩) (r8Cols ⟨1, by decide⟩)) = false ∧
    (gf2Span r8Cols (ins ⟨2, by decide⟩ (ins ⟨3, by decide⟩ (ins ⟨6, by decide⟩ (sing ⟨7, by decide⟩))))).elem
      (vXor (r8Cols ⟨0, by decide⟩) (r8Cols ⟨1, by decide⟩)) = false := by
  decide

/-- `InSpan cols (ins a J) w` iff `w` or `w ⊕ cols a` lies in `InSpan cols J`. -/
theorem inSpan_ins_iff {k n : Nat} (cols : Fin n → Vec k) (a : Fin n) (J : Subset n) (w : Vec k) :
    InSpan cols (ins a J) w ↔ InSpan cols J w ∨ InSpan cols J (vXor w (cols a)) := by
  have hins : ins a J = union (sing a) J := by
    apply subset_ext; intro z; unfold ins union sing; rfl
  rw [hins, inSpan_union_iff]
  have hsing : ∀ u : Vec k, InSpan cols (sing a) u ↔ u = vZero ∨ u = cols a := by
    intro u; constructor
    · intro hu; induction hu with
      | zero => exact Or.inl rfl
      | @add x v hx _ ih =>
        have hxa : x = a := of_decide_eq_true hx
        subst hxa
        rcases ih with rfl | rfl
        · exact Or.inr (vXor_zero_left _)
        · exact Or.inl (vXor_self _)
    · rintro (rfl | rfl)
      · exact InSpan.zero
      · rw [← vXor_zero_left (cols a)]; exact InSpan.add (by simp [sing]) InSpan.zero
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    rcases (hsing u).mp hu with rfl | rfl
    · left; rw [vXor_zero_left]; exact hv
    · right; rw [vXor_comm (cols a) v, vXor_assoc, vXor_self, vXor_zero_right]; exact hv
  · rintro (hw | hwa)
    · exact ⟨vZero, w, InSpan.zero, hw, vXor_zero_left w⟩
    · refine ⟨cols a, vXor w (cols a), (hsing (cols a)).mpr (Or.inr rfl), hwa, ?_⟩
      rw [vXor_comm (cols a) (vXor w (cols a)), vXor_assoc, vXor_self, vXor_zero_right]

/-- Rank equality `gf2Rk cols (ins x J) = gf2Rk cols J` implies `cols x ∈ InSpan cols J`. -/
theorem inSpan_of_gf2Rk_ins_eq {k n : Nat} (cols : Fin n → Vec k) (x : Fin n) (J : Subset n)
    (h : gf2Rk cols (ins x J) = gf2Rk cols J) : InSpan cols J (cols x) := by
  obtain ⟨hJsub, hJlen, _, hJmem⟩ := gf2Span_spec cols J
  obtain ⟨hIsub, hIlen, _, hImem⟩ := gf2Span_spec cols (ins x J)
  have hsub : ∀ v, v ∈ gf2Span cols J → v ∈ gf2Span cols (ins x J) := fun v hv =>
    (hImem v).mpr (inSpan_mono (sub_ins x J) ((hJmem v).mp hv))
  have hlen_eq : (gf2Span cols (ins x J)).length = (gf2Span cols J).length := by
    rw [hIlen, hJlen, h]
  have hall : ∀ v, v ∈ gf2Span cols (ins x J) → v ∈ gf2Span cols J := by
    intro v hv
    by_cases hvm : v ∈ gf2Span cols J
    · exact hvm
    · exfalso
      have hnd_cons : (v :: gf2Span cols J).Nodup := List.nodup_cons.mpr ⟨hvm, hJsub.1⟩
      have hsub_cons : ∀ w, w ∈ v :: gf2Span cols J → w ∈ gf2Span cols (ins x J) := by
        intro w hw; rw [List.mem_cons] at hw
        rcases hw with rfl | hrest
        · exact hv
        · exact hsub w hrest
      have hle := length_le_of_nodup_subset hnd_cons hsub_cons
      simp only [List.length_cons] at hle; omega
  have hx_in : cols x ∈ gf2Span cols (ins x J) :=
    (hImem (cols x)).mpr (by rw [← vXor_zero_left (cols x)]; exact InSpan.add (by simp [ins]) InSpan.zero)
  exact (hJmem (cols x)).mp (hall (cols x) hx_in)

/-- Converse: `cols x ∈ InSpan cols J` implies `gf2Rk cols (ins x J) = gf2Rk cols J`. -/
theorem gf2Rk_ins_eq_of_inSpan {k n : Nat} (cols : Fin n → Vec k) (x : Fin n) (J : Subset n)
    (hx : InSpan cols J (cols x)) : gf2Rk cols (ins x J) = gf2Rk cols J := by
  obtain ⟨hJsub, hJlen, _, hJmem⟩ := gf2Span_spec cols J
  obtain ⟨hIsub, hIlen, _, hImem⟩ := gf2Span_spec cols (ins x J)
  have hle1 : gf2Rk cols J ≤ gf2Rk cols (ins x J) :=
    (gf2Matroid cols).rk_mono J (ins x J) (sub_ins x J)
  have hsub2 : ∀ v, v ∈ gf2Span cols (ins x J) → v ∈ gf2Span cols J := fun v hv => by
    rw [hJmem]; have h1 := (hImem v).mp hv
    rcases (inSpan_ins_iff cols x J v).mp h1 with hJ | hJx
    · exact hJ
    · have := inSpan_xor hJx hx; rw [vXor_assoc, vXor_self, vXor_zero_right] at this; exact this
  have hle2 := length_le_of_nodup_subset hIsub.1 hsub2
  rw [hIlen, hJlen] at hle2
  have := pow2_le_iff hle2; omega

theorem r8_col_ne_zero (a : Fin 8) : r8Cols a ≠ vZero := by
  revert a; decide

/-- A 4-subset `{a, b, c, d}` of `R_8` is dependent iff `a ⊕ b ⊕ c ⊕ d = 0`. -/
theorem r8_quad_dep_iff (a b c d : Fin 8)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (!R8Matroid.isIndep (ins a (ins b (ins c (sing d))))) = r8QuadXorZero a b c d := by
  let Q := ins a (ins b (ins c (sing d)))
  let T := ins b (ins c (sing d))
  have hcQ : card Q = 4 := by
    unfold Q
    rw [card_ins_of_false (by unfold ins sing; simp [hab, hac, had]),
        card_ins_of_false (by unfold ins sing; simp [hbc, hbd]),
        card_ins_of_false (by unfold sing; simp [hcd]), card_sing]
  have hrT : R8Matroid.rk T = 3 := r8_triangle_free b c d hbc hbd hcd
  have hge3 : 3 ≤ R8Matroid.rk Q := by
    have := R8Matroid.rk_mono T Q (sub_ins a T); omega
  have hle4 : R8Matroid.rk Q ≤ 4 := by have := R8Matroid.rk_le_card Q; omega
  have hdep_iff_rk3 : ((!R8Matroid.isIndep Q) = true) ↔ R8Matroid.rk Q = 3 := by
    unfold FinMatroid.isIndep; rw [hcQ]
    constructor
    · intro h; have hne := of_decide_eq_false (eq_false_of_not_eq_true h); omega
    · intro h; rw [h]; decide
  have hinSpan_iff : InSpan r8Cols T (r8Cols a) ↔ r8QuadXorZero a b c d = true := by
    have hT_eq : T = ins b (ins c (ins d emptySet)) := by
      apply subset_ext; intro z; unfold T ins sing emptySet; simp
    rw [hT_eq, inSpan_ins_iff, inSpan_ins_iff, inSpan_ins_iff, inSpan_ins_iff,
        inSpan_ins_iff, inSpan_ins_iff, inSpan_ins_iff]
    have hemp : ∀ v : Vec 5, InSpan r8Cols emptySet v ↔ v = vZero := by
      intro v; constructor
      · intro hv; induction hv with
        | zero => rfl
        | @add x _ hx _ _ => simp [emptySet] at hx
      · rintro rfl; exact InSpan.zero
    rw [hemp, hemp, hemp, hemp, hemp, hemp, hemp, hemp]
    have hsolve1 : ∀ u v : Vec 5, vXor u v = vZero → u = v := fun u v h0 => by
      have := congrArg (fun x => vXor x v) h0
      rw [vXor_assoc, vXor_self, vXor_zero_right, vXor_zero_left] at this; exact this
    unfold r8QuadXorZero
    constructor
    · intro h
      rcases h with ((h1 | h2) | (h3 | h4)) | ((h5 | h6) | (h7 | h8))
      · exact absurd h1 (r8_col_ne_zero a)
      · exact absurd h2 (r8_pair_xor_ne_zero a d had)
      · exact absurd h3 (r8_pair_xor_ne_zero a c hac)
      · exfalso; rw [vXor_assoc] at h4; exact r8_xor_pair_ne_col c d a hcd (hsolve1 _ _ h4).symm
      · exact absurd h5 (r8_pair_xor_ne_zero a b hab)
      · exfalso; rw [vXor_assoc] at h6; exact r8_xor_pair_ne_col b d a hbd (hsolve1 _ _ h6).symm
      · exfalso; rw [vXor_assoc] at h7; exact r8_xor_pair_ne_col b c a hbc (hsolve1 _ _ h7).symm
      · apply decide_eq_true
        funext i; have hi := congrFun h8 i; unfold vXor vZero at hi ⊢
        cases h1 : r8Cols a i <;> cases h2 : r8Cols b i <;> cases h3 : r8Cols c i <;> cases h4 : r8Cols d i <;> simp [h1, h2, h3, h4] at hi ⊢
    · intro hhit
      have heq := of_decide_eq_true hhit
      right; right; right
      funext i; have hi := congrFun heq i; unfold vXor vZero at hi ⊢
      cases h1 : r8Cols a i <;> cases h2 : r8Cols b i <;> cases h3 : r8Cols c i <;> cases h4 : r8Cols d i <;> simp [h1, h2, h3, h4] at hi ⊢
  have hiff : ((!R8Matroid.isIndep Q) = true) ↔ (r8QuadXorZero a b c d = true) := by
    rw [hdep_iff_rk3, ← hinSpan_iff]
    constructor
    · intro hr3; exact inSpan_of_gf2Rk_ins_eq r8Cols a T (by change R8Matroid.rk Q = R8Matroid.rk T; omega)
    · intro hin; have := gf2Rk_ins_eq_of_inSpan r8Cols a T hin; change R8Matroid.rk Q = R8Matroid.rk T at this; omega
  cases h1 : !R8Matroid.isIndep Q <;> cases h2 : r8QuadXorZero a b c d
  · rfl
  · exfalso; have := hiff.mpr h2; rw [h1] at this; exact Bool.noConfusion this
  · exfalso; have := hiff.mp h1; rw [h2] at this; exact Bool.noConfusion this
  · rfl

theorem r8_rk3_card_le_four (A : Subset 8) (h : R8Matroid.rk A ≤ 3) :
    card A ≤ 4 := by
  by_cases hle : card A ≤ 4
  · exact hle
  · exfalso
    -- Extract 5 sorted elements of A: filter A (finRange 8) has length ≥ 5!
    have hlen : 5 ≤ ((List.finRange 8).filter A).length := by
      unfold card at hle; rw [← countP_eq_length_filter]; omega
    have hpw : ((List.finRange 8).filter A).Pairwise (fun x y : Fin 8 => x.val < y.val) := by
      have hfin : (List.finRange 8).Pairwise (fun x y : Fin 8 => x.val < y.val) := by decide
      exact List.Pairwise.filter A hfin
    match hf : (List.finRange 8).filter A with
    | a :: b :: c :: d :: e :: _ =>
      rw [hf] at hpw
      have hmemA : ∀ x : Fin 8, x ∈ [a, b, c, d, e] → A x = true := fun x hx => by
        have hm : x ∈ (List.finRange 8).filter A := by
          rw [hf]; rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_of_mem a List.mem_cons_self
            · rcases List.mem_cons.mp hx2 with rfl | hx3
              · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self)
              · rcases List.mem_cons.mp hx3 with rfl | hx4
                · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_of_mem c List.mem_cons_self))
                · rw [List.mem_singleton] at hx4; subst hx4
                  exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_of_mem c (List.mem_cons_of_mem d List.mem_cons_self)))
        exact (List.mem_filter.mp hm).2
      have h1 := List.pairwise_cons.mp hpw
      have h2 := List.pairwise_cons.mp h1.2
      have h3 := List.pairwise_cons.mp h2.2
      have h4 := List.pairwise_cons.mp h3.2
      have hab : a.val < b.val := h1.1 b List.mem_cons_self
      have hbc : b.val < c.val := h2.1 c List.mem_cons_self
      have hcd : c.val < d.val := h3.1 d List.mem_cons_self
      have hde : d.val < e.val := h4.1 e List.mem_cons_self
      -- Both Q1 = {a, b, c, d} and Q2 = {a, b, c, e} are subsets of A, hence dependent in R8Matroid!
      have hQ1_dep : r8QuadXorZero a b c d = true := by
        rw [← r8_quad_dep_iff a b c d (by intro h'; subst h'; omega) (by intro h'; subst h'; omega)
            (by intro h'; subst h'; omega) (by intro h'; subst h'; omega) (by intro h'; subst h'; omega)
            (by intro h'; subst h'; omega)]
        have hsub : sub (ins a (ins b (ins c (sing d)))) A := fun z hz => by
          unfold ins sing at hz
          rcases (Bool.or_eq_true _ _).mp hz with h' | hz
          · rw [of_decide_eq_true h']; exact hmemA a List.mem_cons_self
          · rcases (Bool.or_eq_true _ _).mp hz with h' | hz
            · rw [of_decide_eq_true h']; exact hmemA b (List.mem_cons_of_mem a List.mem_cons_self)
            · rcases (Bool.or_eq_true _ _).mp hz with h' | h'
              · rw [of_decide_eq_true h']; exact hmemA c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
              · rw [of_decide_eq_true h']; exact hmemA d (List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_of_mem c List.mem_cons_self)))
        have hle' := R8Matroid.rk_mono _ A hsub
        have hc4 : card (ins a (ins b (ins c (sing d)))) = 4 := by
          rw [card_ins_of_false (by unfold ins sing; simp [show a ≠ b by omega, show a ≠ c by omega, show a ≠ d by omega]),
              card_ins_of_false (by unfold ins sing; simp [show b ≠ c by omega, show b ≠ d by omega]),
              card_ins_of_false (by unfold sing; simp [show c ≠ d by omega]), card_sing]
        cases hi : R8Matroid.isIndep (ins a (ins b (ins c (sing d))))
        · rfl
        · exfalso; have := (isIndep_iff R8Matroid _).mp hi; omega
      have hQ2_dep : r8QuadXorZero a b c e = true := by
        rw [← r8_quad_dep_iff a b c e (by intro h'; subst h'; omega) (by intro h'; subst h'; omega)
            (by intro h'; subst h'; omega) (by intro h'; subst h'; omega) (by intro h'; subst h'; omega)
            (by intro h'; subst h'; omega)]
        have hsub : sub (ins a (ins b (ins c (sing e)))) A := fun z hz => by
          unfold ins sing at hz
          rcases (Bool.or_eq_true _ _).mp hz with h' | hz
          · rw [of_decide_eq_true h']; exact hmemA a List.mem_cons_self
          · rcases (Bool.or_eq_true _ _).mp hz with h' | hz
            · rw [of_decide_eq_true h']; exact hmemA b (List.mem_cons_of_mem a List.mem_cons_self)
            · rcases (Bool.or_eq_true _ _).mp hz with h' | h'
              · rw [of_decide_eq_true h']; exact hmemA c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
              · rw [of_decide_eq_true h']; exact hmemA e (List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_of_mem c (List.mem_cons_of_mem d List.mem_cons_self))))
        have hle' := R8Matroid.rk_mono _ A hsub
        have hc4 : card (ins a (ins b (ins c (sing e)))) = 4 := by
          rw [card_ins_of_false (by unfold ins sing; simp [show a ≠ b by omega, show a ≠ c by omega, show a ≠ e by omega]),
              card_ins_of_false (by unfold ins sing; simp [show b ≠ c by omega, show b ≠ e by omega]),
              card_ins_of_false (by unfold sing; simp [show c ≠ e by omega]), card_sing]
        cases hi : R8Matroid.isIndep (ins a (ins b (ins c (sing e))))
        · rfl
        · exfalso; have := (isIndep_iff R8Matroid _).mp hi; omega
      have hc1 := r8_quad_xor_classify a b c d hab hbc hcd hQ1_dep
      have hc2 := r8_quad_xor_classify a b c e hab hbc (by omega) hQ2_dep
      omega
    | [] => rw [hf] at hlen; simp at hlen
    | [_] => rw [hf] at hlen; simp at hlen
    | [_, _] => rw [hf] at hlen; simp at hlen
    | [_, _, _] => rw [hf] at hlen; simp at hlen
    | [_, _, _, _] => rw [hf] at hlen; simp at hlen

theorem r8_quad_dep_count :
    quads8.countP (fun q => !R8Matroid.isIndep (ins q.1 (ins q.2.1 (ins q.2.2.1 (sing q.2.2.2))))) = 3 := by
  rw [← r8_quad_xor_count]
  have aux : ∀ l : List (Fin 8 × Fin 8 × Fin 8 × Fin 8),
      (∀ q ∈ l, q.1.val < q.2.1.val ∧ q.2.1.val < q.2.2.1.val ∧ q.2.2.1.val < q.2.2.2.val) →
      l.countP (fun q => !R8Matroid.isIndep (ins q.1 (ins q.2.1 (ins q.2.2.1 (sing q.2.2.2))))) =
      l.countP (fun q => r8QuadXorZero q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    intro l hlt; induction l with
    | nil => rfl
    | cons q r ih =>
      rw [List.countP_cons, List.countP_cons, ih (fun x hx => hlt x (List.mem_cons_of_mem q hx))]
      have ⟨h1, h2, h3⟩ := hlt q List.mem_cons_self
      rw [r8_quad_dep_iff q.1 q.2.1 q.2.2.1 q.2.2.2
        (by intro h; rw [h] at h1; omega) (by intro h; rw [h] at h1; omega)
        (by intro h; rw [h] at h1; omega) (by intro h; rw [h] at h2; omega)
        (by intro h; rw [h] at h2; omega) (by intro h; rw [h] at h3; omega)]
  exact aux quads8 (fun ⟨a, b, c, d⟩ hm => (mem_quads8_iff a b c d).mp hm)

theorem r8_g4_eq_two : R8Matroid.gCoeff 4 = 2 := by
  have hnl : nonloops R8Matroid = fullSet := by
    apply subset_ext; intro i; unfold nonloops fullSet
    have h1 := (not_isLoop_iff_rk_one R8Matroid i).mp (r8_simple.1 i); simp [h1]
  have hnlc : nonloopCount R8Matroid = 8 := by rw [← card_nonloops, hnl]; decide
  have hd2 : depCount R8Matroid 2 = 0 := by
    unfold depCount
    have aux : ∀ l : List (Subset 8),
        l.countP (fun A => decide (sub A (nonloops R8Matroid)) && !R8Matroid.isIndep A && decide (card A = 2)) = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons A r ih =>
        rw [List.countP_cons, ih]
        cases hc : decide (card A = 2)
        · simp
        · have hAc2 := of_decide_eq_true hc
          obtain ⟨a, ha, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
          have hcer := card_erase_of_true ha
          obtain ⟨b, hb, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase A a) (by rw [card_empty]; omega)
          have hbA := erase_sub A a b hb
          have hab : a ≠ b := by unfold erase at hb; intro h; subst h; simp at hb
          have hAeq : A = union (sing a) (sing b) := by
            have hsub : sub (union (sing a) (sing b)) A := fun z hz => by
              unfold union sing at hz
              exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by rw [of_decide_eq_true h]; exact ha)
                                                      (fun h => by rw [of_decide_eq_true h]; exact hbA)
            have hc2 : card (union (sing a) (sing b)) = 2 := by
              have hu : union (sing a) (sing b) = ins a (sing b) := by apply subset_ext; intro z; simp [union, ins, sing]
              rw [hu, card_ins_of_false (by unfold sing; simp [hab]), card_sing]
            exact (eq_of_sub_of_card_eq hsub (by omega)).symm
          have hind : R8Matroid.isIndep A = true := by rw [isIndep_iff, hAc2, hAeq]; exact r8_simple.2 a b hab
          simp [hind]
    exact aux (allSubsets 8)
  have hd3 : depCount R8Matroid 3 = 0 := by
    unfold depCount
    have aux : ∀ l : List (Subset 8),
        l.countP (fun A => decide (sub A (nonloops R8Matroid)) && !R8Matroid.isIndep A && decide (card A = 3)) = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons A r ih =>
        rw [List.countP_cons, ih]
        cases hc : decide (card A = 3)
        · simp
        · have hAc3 := of_decide_eq_true hc
          obtain ⟨a, ha, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
          have h1 := card_erase_of_true ha
          obtain ⟨b, hb', _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase A a) (by rw [card_empty]; omega)
          have h2 := card_erase_of_true hb'
          obtain ⟨c, hc', _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase (erase A a) b) (by rw [card_empty]; omega)
          have hbA := erase_sub A a b hb'
          have hc1 := erase_sub (erase A a) b c hc'
          have hcA := erase_sub A a c hc1
          have hab : a ≠ b := by unfold erase at hb'; intro h; subst h; simp at hb'
          have hcb : c ≠ b := by unfold erase at hc'; intro h; subst h; simp at hc'
          have hca : c ≠ a := by unfold erase at hc1; intro h; subst h; simp at hc1
          have hAeq : A = ins a (ins b (sing c)) := by
            have hsub : sub (ins a (ins b (sing c))) A := fun z hz => by
              unfold ins sing at hz
              rcases (Bool.or_eq_true _ _).mp hz with h1' | hz2
              · rw [of_decide_eq_true h1']; exact ha
              · exact ((Bool.or_eq_true _ _).mp hz2).elim (fun h => by rw [of_decide_eq_true h]; exact hbA)
                                                          (fun h => by rw [of_decide_eq_true h]; exact hcA)
            have hc3' : card (ins a (ins b (sing c))) = 3 := by
              rw [card_ins_of_false (by unfold ins sing; simp [hab, hca.symm]),
                  card_ins_of_false (by unfold sing; simp [hcb.symm]), card_sing]
            exact (eq_of_sub_of_card_eq hsub (by omega)).symm
          have hind : R8Matroid.isIndep A = true := by
            rw [isIndep_iff, hAc3, hAeq]; exact r8_triangle_free a b c hab hca.symm hcb.symm
          simp [hind]
    exact aux (allSubsets 8)
  have hd4 : depCount R8Matroid 4 = 3 := by
    rw [← r8_quad_dep_count]; unfold depCount
    rw [countP_eq_length_filter, countP_eq_length_filter]
    let toQ : Subset 8 → Fin 8 × Fin 8 × Fin 8 × Fin 8 := fun A =>
      match (List.finRange 8).filter A with
      | a :: b :: c :: d :: _ => (a, b, c, d)
      | _ => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)
    let ofQ : Fin 8 × Fin 8 × Fin 8 × Fin 8 → Subset 8 := fun q =>
      ins q.1 (ins q.2.1 (ins q.2.2.1 (sing q.2.2.2)))
    have hfilt4 : ∀ A : Subset 8, card A = 4 →
        ∃ a b c d : Fin 8, (List.finRange 8).filter A = [a, b, c, d] ∧
          a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧ A = ins a (ins b (ins c (sing d))) := by
      intro A hc
      have hlen : ((List.finRange 8).filter A).length = 4 := by rw [← countP_eq_length_filter]; exact hc
      have hpw : ((List.finRange 8).filter A).Pairwise (fun x y : Fin 8 => x.val < y.val) := by
        have hfin : (List.finRange 8).Pairwise (fun x y : Fin 8 => x.val < y.val) := by decide
        exact List.Pairwise.filter A hfin
      match hf : (List.finRange 8).filter A with
      | [a, b, c, d] =>
        rw [hf] at hpw
        have hab := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
        have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 c List.mem_cons_self
        have hcd := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 d List.mem_cons_self
        have hAeq : A = ins a (ins b (ins c (sing d))) := by
          apply subset_ext; intro z; unfold ins sing
          cases hAz : A z
          · have hnm : z ∉ (List.finRange 8).filter A := fun hm => by
              have := (List.mem_filter.mp hm).2; rw [hAz] at this; exact Bool.noConfusion this
            rw [hf] at hnm
            have hza : z ≠ a := fun h => hnm (by rw [h]; exact List.mem_cons_self)
            have hzb : z ≠ b := fun h => hnm (by rw [h]; exact List.mem_cons_of_mem a List.mem_cons_self)
            have hzc : z ≠ c := fun h => hnm (by rw [h]; exact List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
            have hzd : z ≠ d := fun h => hnm (by rw [h]; exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_of_mem c List.mem_cons_self)))
            simp [hza, hzb, hzc, hzd]
          · have hm : z ∈ (List.finRange 8).filter A := List.mem_filter.mpr ⟨List.mem_finRange z, hAz⟩
            rw [hf, List.mem_cons, List.mem_cons, List.mem_cons, List.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl <;> simp
        exact ⟨a, b, c, d, rfl, hab, hbc, hcd, hAeq⟩
      | [] => rw [hf] at hlen; simp at hlen
      | [_] => rw [hf] at hlen; simp at hlen
      | [_, _] => rw [hf] at hlen; simp at hlen
      | [_, _, _] => rw [hf] at hlen; simp at hlen
      | _ :: _ :: _ :: _ :: _ :: _ => rw [hf] at hlen; simp at hlen
    apply length_eq_of_nodup_bij (nodup_filter (allSubsets_nodup 8) _) (nodup_filter quads8_nodup _) toQ ofQ
    · intro A hA
      have ⟨h12, hc⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hA).2
      have ⟨_, hdep⟩ := (Bool.and_eq_true _ _).mp h12
      obtain ⟨a, b, c, d, hfl, hab, hbc, hcd, hAeq⟩ := hfilt4 A (of_decide_eq_true hc)
      have hto : toQ A = (a, b, c, d) := by unfold toQ; rw [hfl]
      rw [hto]; refine List.mem_filter.mpr ⟨(mem_quads8_iff a b c d).mpr ⟨hab, hbc, hcd⟩, ?_⟩
      dsimp only; rw [← hAeq]; exact hdep
    · intro ⟨a, b, c, d⟩ hq
      have ⟨hm, hp⟩ := List.mem_filter.mp hq
      have ⟨hab, hbc, hcd⟩ := (mem_quads8_iff a b c d).mp hm
      have hc4 : card (ofQ (a, b, c, d)) = 4 := by
        unfold ofQ
        rw [card_ins_of_false (by unfold ins sing; simp [show a ≠ b by omega, show a ≠ c by omega, show a ≠ d by omega]),
            card_ins_of_false (by unfold ins sing; simp [show b ≠ c by omega, show b ≠ d by omega]),
            card_ins_of_false (by unfold sing; simp [show c ≠ d by omega]), card_sing]
      refine List.mem_filter.mpr ⟨mem_allSubsets _, ?_⟩
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨decide_eq_true (fun z _ => by rw [hnl]; rfl), hp⟩, decide_eq_true hc4⟩
    · intro A hA
      have hc := of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hA).2).2
      obtain ⟨a, b, c, d, hfl, _, _, _, hAeq⟩ := hfilt4 A hc
      unfold toQ ofQ; rw [hfl]; exact hAeq.symm
    · intro ⟨a, b, c, d⟩ hq
      have ⟨hm, _⟩ := List.mem_filter.mp hq
      have ⟨hab, hbc, hcd⟩ := (mem_quads8_iff a b c d).mp hm
      have hc4 : card (ofQ (a, b, c, d)) = 4 := by
        unfold ofQ
        rw [card_ins_of_false (by unfold ins sing; simp [show a ≠ b by omega, show a ≠ c by omega, show a ≠ d by omega]),
            card_ins_of_false (by unfold ins sing; simp [show b ≠ c by omega, show b ≠ d by omega]),
            card_ins_of_false (by unfold sing; simp [show c ≠ d by omega]), card_sing]
      obtain ⟨w, x, y, z, hfl, hwx, hxy, hyz, heq⟩ := hfilt4 (ofQ (a, b, c, d)) hc4
      have hmem4 : ∀ u : Fin 8, ofQ (a, b, c, d) u = true → u = a ∨ u = b ∨ u = c ∨ u = d := by
        intro u hu; unfold ofQ ins sing at hu
        rcases (Bool.or_eq_true _ _).mp hu with h1 | hu2
        · exact Or.inl (of_decide_eq_true h1)
        · rcases (Bool.or_eq_true _ _).mp hu2 with h2 | hu3
          · exact Or.inr (Or.inl (of_decide_eq_true h2))
          · exact ((Bool.or_eq_true _ _).mp hu3).elim (fun h => Or.inr (Or.inr (Or.inl (of_decide_eq_true h))))
                                                      (fun h => Or.inr (Or.inr (Or.inr (of_decide_eq_true h))))
      have hw := hmem4 w (by rw [heq]; simp [ins])
      have hx := hmem4 x (by rw [heq]; simp [ins])
      have hy := hmem4 y (by rw [heq]; simp [ins])
      have hz := hmem4 z (by rw [heq]; simp [ins, sing])
      have h4eq : w = a ∧ x = b ∧ y = c ∧ z = d := by
        rcases hw with rfl | rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl, rfl⟩ | omega
      unfold toQ; rw [hfl, h4eq.1, h4eq.2.1, h4eq.2.2.1, h4eq.2.2.2]
  have hg4 := gCoeff_four_eq_of_d2_zero R8Matroid (by rw [r8_rank]; omega) (by rw [r8_rank, hnlc]; omega) hd2
  dsimp only at hg4
  rw [r8_rank, hnlc, hd3, hd4] at hg4
  have hb54 : binom (8 - (5 + 1) + 3) 4 = 5 := rfl
  rw [hb54] at hg4; omega

theorem r8_coloop_pair_unique (p q : Fin 8) (hpq : p ≠ q)
    (h : R8Matroid.rk (erase (erase fullSet p) q) ≤ 4) :
    (p.val = 0 ∧ q.val = 1) ∨ (p.val = 1 ∧ q.val = 0) := by
  revert p q hpq h; decide

theorem kbin_orbit_table_fast (p q : Fin 8) (hpq : p ≠ q) :
    2 * uBinFast p q + lBinFast p q ≤ 4 ∧ uBinFast p q ≤ 2 := by
  revert p q hpq; decide

theorem kbin_pair_hit_props (p q s t : Fin 8) (hpq : p ≠ q) (hst : s ≠ t)
    (hsq : s ≠ q) (htq : t ≠ q) (hhit : kbinPairHit p q s t = true) :
    s ≠ p ∧ t ≠ p ∧ R8Matroid.rk (ins p (ins q (union (sing s) (sing t)))) = 3 := by
  revert p q s t hpq hst hsq htq hhit; decide

theorem kbin_01_m6_flat_bound_raw (A : Subset 8)
    (_h0 : A ⟨0, by decide⟩ = false) (_h1 : A ⟨1, by decide⟩ = false)
    (hrk : (if (gf2Span r8Cols A).elem (vXor (r8Cols ⟨0, by decide⟩) (r8Cols ⟨1, by decide⟩))
            then R8Matroid.rk A - 1 else R8Matroid.rk A) ≤ 2) :
    card A ≤ 3 := by
  by_cases hle : card A ≤ 3
  · exact hle
  · exfalso
    have hR3 : R8Matroid.rk A ≤ 3 := by
      split at hrk <;> omega
    have hAc_le4 := r8_rk3_card_le_four A hR3
    have hAc4 : card A = 4 := by omega
    have hlen : ((List.finRange 8).filter A).length = 4 := by rw [← countP_eq_length_filter]; exact hAc4
    have hpw : ((List.finRange 8).filter A).Pairwise (fun x y : Fin 8 => x.val < y.val) := by
      have hfin : (List.finRange 8).Pairwise (fun x y : Fin 8 => x.val < y.val) := by decide
      exact List.Pairwise.filter A hfin
    match hf : (List.finRange 8).filter A with
    | [a, b, c, d] =>
      rw [hf] at hpw
      have hab := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
      have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 c List.mem_cons_self
      have hcd := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 d List.mem_cons_self
      have hAeq : A = ins a (ins b (ins c (sing d))) := by
        apply subset_ext; intro z; unfold ins sing
        cases hAz : A z
        · have hnm : z ∉ (List.finRange 8).filter A := fun hm => by
            have := (List.mem_filter.mp hm).2; rw [hAz] at this; exact Bool.noConfusion this
          rw [hf] at hnm
          have hza : z ≠ a := fun h => hnm (by rw [h]; exact List.mem_cons_self)
          have hzb : z ≠ b := fun h => hnm (by rw [h]; exact List.mem_cons_of_mem a List.mem_cons_self)
          have hzc : z ≠ c := fun h => hnm (by rw [h]; exact List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
          have hzd : z ≠ d := fun h => hnm (by rw [h]; exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_of_mem c List.mem_cons_self)))
          simp [hza, hzb, hzc, hzd]
        · have hm : z ∈ (List.finRange 8).filter A := List.mem_filter.mpr ⟨List.mem_finRange z, hAz⟩
          rw [hf, List.mem_cons, List.mem_cons, List.mem_cons, List.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl <;> simp
      have hdep : r8QuadXorZero a b c d = true := by
        rw [← r8_quad_dep_iff a b c d (by intro h'; subst h'; omega) (by intro h'; subst h'; omega)
            (by intro h'; subst h'; omega) (by intro h'; subst h'; omega) (by intro h'; subst h'; omega)
            (by intro h'; subst h'; omega)]
        cases hi : R8Matroid.isIndep (ins a (ins b (ins c (sing d))))
        · rfl
        · exfalso; rw [← hAeq] at hi; have := (isIndep_iff R8Matroid A).mp hi; omega
      have hT3 : R8Matroid.rk A = 3 := by
        have hsub : sub (ins b (ins c (sing d))) A := fun z hz => by rw [hAeq]; exact sub_ins a _ z hz
        have := R8Matroid.rk_mono _ A hsub
        have := r8_triangle_free b c d (by intro h'; subst h'; omega) (by intro h'; subst h'; omega) (by intro h'; subst h'; omega)
        omega
      have hcls := r8_quad_xor_classify a b c d hab hbc hcd hdep
      have hnot_span : (gf2Span r8Cols A).elem (vXor (r8Cols ⟨0, by decide⟩) (r8Cols ⟨1, by decide⟩)) = false := by
        rw [hAeq]
        rcases hcls with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
        · have ha' : a = ⟨3, by decide⟩ := Fin.ext ha; have hb' : b = ⟨4, by decide⟩ := Fin.ext hb
          have hc' : c = ⟨5, by decide⟩ := Fin.ext hc; have hd' : d = ⟨6, by decide⟩ := Fin.ext hd
          rw [ha', hb', hc', hd']; exact r8_4circ_not_span_01.1
        · have ha' : a = ⟨2, by decide⟩ := Fin.ext ha; have hb' : b = ⟨4, by decide⟩ := Fin.ext hb
          have hc' : c = ⟨5, by decide⟩ := Fin.ext hc; have hd' : d = ⟨7, by decide⟩ := Fin.ext hd
          rw [ha', hb', hc', hd']; exact r8_4circ_not_span_01.2.1
        · have ha' : a = ⟨2, by decide⟩ := Fin.ext ha; have hb' : b = ⟨3, by decide⟩ := Fin.ext hb
          have hc' : c = ⟨6, by decide⟩ := Fin.ext hc; have hd' : d = ⟨7, by decide⟩ := Fin.ext hd
          rw [ha', hb', hc', hd']; exact r8_4circ_not_span_01.2.2
      rw [hnot_span, hT3] at hrk; simp at hrk
    | [] => rw [hf] at hlen; simp at hlen
    | [_] => rw [hf] at hlen; simp at hlen
    | [_, _] => rw [hf] at hlen; simp at hlen
    | [_, _, _] => rw [hf] at hlen; simp at hlen
    | _ :: _ :: _ :: _ :: _ :: _ => rw [hf] at hlen; simp at hlen

/-- `List.finRange 9` splits into `0..7` followed by `8`. -/
theorem finRange_nine_split :
    List.finRange 9 = (List.finRange 8).map (fun i : Fin 8 => (⟨i.val, by omega⟩ : Fin 9)) ++ [⟨8, by decide⟩] := by
  decide

/-- Exact rank formula for `kbinMatroid p q`: rank drops by 1 iff `r8Cols p ⊕ r8Cols q ∈ span(A)`. -/
theorem kbin_rk_formula (p q : Fin 8) (hpq : p ≠ q) (A : Subset 8) :
    (kbinMatroid p q).rk A =
      if (gf2Span r8Cols A).elem (vXor (r8Cols p) (r8Cols q)) then R8Matroid.rk A - 1 else R8Matroid.rk A := by
  let emb : Fin 8 → Fin 9 := fun i => ⟨i.val, by omega⟩
  let e8 : Fin 9 := ⟨8, by decide⟩
  let b := vXor (r8Cols p) (r8Cols q)
  have hsing8 : (gf2Matroid (kbinCols p q)).rk (sing e8) = 1 := by
    change (gf2SpanFold (kbinCols p q) (sing e8) (List.finRange 9)).2 = 1
    unfold gf2SpanFold
    rw [finRange_nine_split, List.foldl_append]
    have hpref : ∀ l : List (Fin 8),
        (l.map emb).foldl (fun st x => if sing e8 x then spanStep st (kbinCols p q x) else st) ([vZero], 0) = ([vZero], 0) := by
      intro l; induction l with
      | nil => rfl
      | cons a r ih =>
        simp only [List.map_cons, List.foldl_cons]
        have hne : emb a ≠ e8 := by intro h; have := congrArg Fin.val h; dsimp only [emb, e8] at this; omega
        simp only [sing, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
        exact ih
    rw [hpref (List.finRange 8)]
    simp only [List.foldl_cons, List.foldl_nil]
    have hse8 : sing e8 e8 = true := by unfold sing; simp
    rw [hse8]; simp only [↓reduceIte]
    unfold spanStep
    have hkb8 : kbinCols p q e8 = b := by unfold kbinCols; simp [e8, b]
    rw [hkb8]
    have hnot : ([vZero] : List (Vec 5)).elem b = false := by
      cases h : ([vZero] : List (Vec 5)).elem b
      · rfl
      · exfalso
        have hm := (list_elem_iff_mem [vZero] b).mp h
        simp only [List.mem_singleton] at hm
        exact r8_pair_xor_ne_zero p q hpq hm
    rw [hnot]; rfl
  have hprefA : (List.finRange 8).map emb |>
      fun l => l.foldl (fun st x => if ins e8 (imgSubset emb A) x then spanStep st (kbinCols p q x) else st) ([vZero], 0) =
      gf2SpanFold r8Cols A (List.finRange 8) := by
    have aux : ∀ (l : List (Fin 8)) (st : List (Vec 5) × Nat),
        (l.map emb).foldl (fun st x => if ins e8 (imgSubset emb A) x then spanStep st (kbinCols p q x) else st) st =
        l.foldl (fun st x => if A x then spanStep st (r8Cols x) else st) st := by
      intro l; induction l with
      | nil => intro st; rfl
      | cons a r ih =>
        intro st
        simp only [List.map_cons, List.foldl_cons]
        have hne : emb a ≠ e8 := by intro h; have := congrArg Fin.val h; dsimp only [emb, e8] at this; omega
        have hkb : kbinCols p q (emb a) = r8Cols a := by
          unfold kbinCols; dsimp only [emb]; simp [a.isLt]
        have hmem : ins e8 (imgSubset emb A) (emb a) = A a := by
          unfold ins imgSubset
          simp only [decide_eq_false hne, Bool.false_or]
          cases hAa : A a
          · cases hex : (List.finRange 8).any (fun x => A x && decide (emb x = emb a))
            · rfl
            · exfalso; rw [List.any_eq_true] at hex; obtain ⟨x, _, hxc⟩ := hex
              have ⟨hAx, hxeq⟩ := (Bool.and_eq_true _ _).mp hxc
              have hxaeq : x = a := Fin.ext (congrArg Fin.val (of_decide_eq_true hxeq))
              subst hxaeq; rw [hAa] at hAx; exact Bool.noConfusion hAx
          · rw [List.any_eq_true]; exact ⟨a, List.mem_finRange a, by simp [hAa]⟩
        rw [hmem, hkb]
        exact ih _
    exact aux (List.finRange 8) ([vZero], 0)
  change (contractElem (gf2Matroid (kbinCols p q)) e8).rk (imgSubset emb A) = _
  rw [contractElem_rk, hsing8]
  change (gf2SpanFold (kbinCols p q) (ins e8 (imgSubset emb A)) (List.finRange 9)).2 - 1 = _
  unfold gf2SpanFold
  rw [finRange_nine_split, List.foldl_append, hprefA]
  simp only [List.foldl_cons, List.foldl_nil]
  have hi8 : ins e8 (imgSubset emb A) e8 = true := by unfold ins; simp
  rw [hi8]; simp only [↓reduceIte]
  have hkb8 : kbinCols p q e8 = b := by unfold kbinCols; simp [e8, b]
  rw [hkb8]
  unfold spanStep gf2Span R8Matroid gf2Matroid gf2Rk
  dsimp only
  cases he : (gf2SpanFold r8Cols A (List.finRange 8)).1.elem b
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.add_sub_cancel _ 1
  · simp only [↓reduceIte]

/-- **Eq. (14) (Binary-core rank comparison)**:
    If `T` is parallel-free on nonloops of rank 5, `f : Fin 8 → Fin n` embeds `R_8`, `e ∉ im(f)`
    is a nonloop of `T`, and `p ≠ q` are parallel in `K = pullback f (T / e)`, then
    `(kbinMatroid p q).rk J ≤ K.rk J` for every `J ⊆ Fin 8`. -/
theorem k_rk_ge_kbin {n : Nat} (T : FinMatroid n) (hpf : depCount T 2 = 0)
    (f : Fin 8 → Fin n) (hf_pb : pullback f T = R8Matroid)
    (e : Fin n) (he_nl : ¬ IsLoop T e) (he_out : ∀ i : Fin 8, f i ≠ e)
    {p q : Fin 8} (hpq : p ≠ q)
    (hpar : (pullback f (contractElem T e)).rk (union (sing p) (sing q)) = 1) :
    ∀ J : Subset 8, (kbinMatroid p q).rk J ≤ (pullback f (contractElem T e)).rk J := by
  have hr1e := (not_isLoop_iff_rk_one T e).mp he_nl
  have hpair2 : ∀ x y : Fin n, ¬ IsLoop T x → ¬ IsLoop T y → x ≠ y →
      T.rk (union (sing x) (sing y)) = 2 := by
    intro x y hx hy hxy
    let P2 := union (sing x) (sing y)
    have hP2_nl : sub P2 (nonloops T) := fun z hz => by
      unfold P2 union sing at hz
      exact ((Bool.or_eq_true _ _).mp hz).elim
        (fun h => by rw [of_decide_eq_true h]; exact (mem_nonloops_iff T x).mpr hx)
        (fun h => by rw [of_decide_eq_true h]; exact (mem_nonloops_iff T y).mpr hy)
    have hP2_c : card P2 = 2 := by
      have hu : P2 = ins x (sing y) := by apply subset_ext; intro z; simp [P2, union, ins, sing]
      rw [hu, card_ins_of_false (by unfold sing; simp [hxy]), card_sing]
    have hP2_ind : T.isIndep P2 = true := by
      cases hi : T.isIndep P2
      · exfalso
        have hge1 : 1 ≤ depCount T 2 := by
          unfold depCount
          have aux : ∀ l : List (Subset n), P2 ∈ l →
              1 ≤ l.countP (fun X => decide (sub X (nonloops T)) && !T.isIndep X && decide (card X = 2)) := by
            intro l hml; induction l with
            | nil => exact absurd hml List.not_mem_nil
            | cons X r ih =>
              rw [List.countP_cons]; rw [List.mem_cons] at hml
              rcases hml with rfl | hr'
              · simp [hP2_nl, hi, hP2_c]
              · have := ih hr'; omega
          exact aux (allSubsets n) (mem_allSubsets P2)
        omega
      · rfl
    rw [(isIndep_iff T P2).mp hP2_ind, hP2_c]
  have hf_nl : ∀ i : Fin 8, ¬ IsLoop T (f i) := by
    intro i hl; have h1 := r8_simple.1 i; unfold IsLoop at h1
    rw [← hf_pb, pullback_rk_sing] at h1; exact h1 hl
  -- Triangle {e, f p, f q} has rank 2 in T!
  have himg_pq : imgSubset f (union (sing p) (sing q)) = union (sing (f p)) (sing (f q)) := by
    apply subset_ext; intro y; unfold imgSubset union sing
    by_cases hyp : y = f p
    · subst hyp; simp only [decide_true, Bool.true_or]; rw [List.any_eq_true]; exact ⟨p, List.mem_finRange p, by simp⟩
    · by_cases hyq : y = f q
      · subst hyq; simp only [decide_true, Bool.or_true]; rw [List.any_eq_true]; exact ⟨q, List.mem_finRange q, by simp⟩
      · simp only [decide_eq_false hyp, decide_eq_false hyq, Bool.or_self]
        cases hex : (List.finRange 8).any (fun x => (decide (x = p) || decide (x = q)) && decide (f x = y))
        · rfl
        · exfalso; rw [List.any_eq_true] at hex; obtain ⟨x, _, hxc⟩ := hex
          have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hxc
          rcases (Bool.or_eq_true _ _).mp h1 with hxp | hxq
          · rw [of_decide_eq_true hxp] at h2; exact hyp (of_decide_eq_true h2).symm
          · rw [of_decide_eq_true hxq] at h2; exact hyq (of_decide_eq_true h2).symm
  have htri_rk : T.rk (ins e (union (sing (f p)) (sing (f q)))) = 2 := by
    change (contractElem T e).rk (imgSubset f (union (sing p) (sing q))) = 1 at hpar
    rw [contractElem_rk, himg_pq, hr1e] at hpar
    have hge := T.rk_mono (sing e) (ins e (union (sing (f p)) (sing (f q)))) (fun z hz => by rw [of_decide_eq_true hz]; simp [ins])
    omega
  have hfq_cl_ep : cl T (union (sing e) (sing (f p))) (f q) = true := by
    unfold cl; apply decide_eq_true
    have hu : ins (f q) (union (sing e) (sing (f p))) = ins e (union (sing (f p)) (sing (f q))) := by
      apply subset_ext; intro z; unfold ins union sing
      cases decide (z = f q) <;> cases decide (z = e) <;> cases decide (z = f p) <;> rfl
    rw [hu, htri_rk, hpair2 e (f p) he_nl (hf_nl p) (Ne.symm (he_out p))]
  have hfp_cl_eq : cl T (union (sing e) (sing (f q))) (f p) = true := by
    unfold cl; apply decide_eq_true
    have hu : ins (f p) (union (sing e) (sing (f q))) = ins e (union (sing (f p)) (sing (f q))) := by
      apply subset_ext; intro z; unfold ins union sing
      cases decide (z = f p) <;> cases decide (z = e) <;> cases decide (z = f q) <;> rfl
    rw [hu, htri_rk, hpair2 e (f q) he_nl (hf_nl q) (Ne.symm (he_out q))]
  -- Helper: imgSubset f (ins i A) = ins (f i) (imgSubset f A)
  have himg_ins : ∀ (i : Fin 8) (A : Subset 8), imgSubset f (ins i A) = ins (f i) (imgSubset f A) := by
    intro i A; apply subset_ext; intro y; unfold imgSubset ins
    by_cases hy : y = f i
    · subst hy; simp only [decide_true, Bool.true_or]; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp⟩
    · simp only [decide_eq_false hy, Bool.false_or]
      cases h1 : (List.finRange 8).any (fun x => A x && decide (f x = y))
      · cases h2 : (List.finRange 8).any (fun x => (decide (x = i) || A x) && decide (f x = y))
        · rfl
        · exfalso; rw [List.any_eq_true] at h2; obtain ⟨x, _, hxc⟩ := h2
          have ⟨hxa, hfx⟩ := (Bool.and_eq_true _ _).mp hxc
          rcases (Bool.or_eq_true _ _).mp hxa with hxi | hAx
          · rw [of_decide_eq_true hxi] at hfx; exact hy (of_decide_eq_true hfx).symm
          · have ht : (List.finRange 8).any (fun x => A x && decide (f x = y)) = true := by
              rw [List.any_eq_true]; exact ⟨x, List.mem_finRange x, by simp [hAx, hfx]⟩
            rw [h1] at ht; exact Bool.noConfusion ht
      · rw [List.any_eq_true] at h1 ⊢; obtain ⟨x, _, hxc⟩ := h1
        have ⟨hAx, hfx⟩ := (Bool.and_eq_true _ _).mp hxc
        exact ⟨x, List.mem_finRange x, by simp [hAx, hfx]⟩
  intro J
  rw [kbin_rk_formula p q hpq J]
  change _ ≤ (contractElem T e).rk (imgSubset f J)
  rw [contractElem_rk, hr1e]
  have hrJ : T.rk (imgSubset f J) = R8Matroid.rk J := by
    rw [← hf_pb]; rfl
  have hge := T.rk_mono (imgSubset f J) (ins e (imgSubset f J)) (sub_ins e _)
  have hle := rk_ins_le T e (imgSubset f J)
  by_cases hdrop : T.rk (ins e (imgSubset f J)) = R8Matroid.rk J
  · -- e ∈ cl_T (imgSubset f J) → prove r8Cols p ⊕ r8Cols q ∈ gf2Span r8Cols J!
    have he_clJ : cl T (imgSubset f J) e = true := by unfold cl; apply decide_eq_true; omega
    have hq_cl_pJ : cl T (imgSubset f (ins p J)) (f q) = true := by
      have hsub : sub (union (sing e) (sing (f p))) (cl T (imgSubset f (ins p J))) := fun z hz => by
        unfold union sing at hz
        rcases (Bool.or_eq_true _ _).mp hz with hze | hzp
        · rw [of_decide_eq_true hze]
          exact cl_mono T (by rw [himg_ins]; exact sub_ins (f p) _) e he_clJ
        · rw [of_decide_eq_true hzp]
          exact sub_cl T _ (f p) (by rw [himg_ins]; simp [ins])
      have := cl_mono T hsub (f q) hfq_cl_ep; rw [cl_idem] at this; exact this
    have hp_cl_qJ : cl T (imgSubset f (ins q J)) (f p) = true := by
      have hsub : sub (union (sing e) (sing (f q))) (cl T (imgSubset f (ins q J))) := fun z hz => by
        unfold union sing at hz
        rcases (Bool.or_eq_true _ _).mp hz with hze | hzq
        · rw [of_decide_eq_true hze]
          exact cl_mono T (by rw [himg_ins]; exact sub_ins (f q) _) e he_clJ
        · rw [of_decide_eq_true hzq]
          exact sub_cl T _ (f q) (by rw [himg_ins]; simp [ins])
      have := cl_mono T hsub (f p) hfp_cl_eq; rw [cl_idem] at this; exact this
    have hq_in_pJ : InSpan r8Cols (ins p J) (r8Cols q) := by
      apply inSpan_of_gf2Rk_ins_eq r8Cols q (ins p J)
      change R8Matroid.rk (ins q (ins p J)) = R8Matroid.rk (ins p J)
      rw [← hf_pb]; change T.rk (imgSubset f (ins q (ins p J))) = T.rk (imgSubset f (ins p J))
      rw [himg_ins]; exact of_decide_eq_true hq_cl_pJ
    have hp_in_qJ : InSpan r8Cols (ins q J) (r8Cols p) := by
      apply inSpan_of_gf2Rk_ins_eq r8Cols p (ins q J)
      change R8Matroid.rk (ins p (ins q J)) = R8Matroid.rk (ins q J)
      rw [← hf_pb]; change T.rk (imgSubset f (ins p (ins q J))) = T.rk (imgSubset f (ins q J))
      rw [himg_ins]; exact of_decide_eq_true hp_cl_qJ
    have hb_in : InSpan r8Cols J (vXor (r8Cols p) (r8Cols q)) := by
      rcases (inSpan_ins_iff r8Cols p J (r8Cols q)).mp hq_in_pJ with hqJ | hqpJ
      · rcases (inSpan_ins_iff r8Cols q J (r8Cols p)).mp hp_in_qJ with hpJ | hpqJ
        · exact inSpan_xor hpJ hqJ
        · exact hpqJ
      · rw [vXor_comm]; exact hqpJ
    have hel : (gf2Span r8Cols J).elem (vXor (r8Cols p) (r8Cols q)) = true :=
      (list_elem_iff_mem _ _).mpr (((gf2Span_spec r8Cols J).2.2.2 _).mpr hb_in)
    simp only [hel, ↓reduceIte]; omega
  · -- T.rk (ins e (imgSubset f J)) = R8Matroid.rk J + 1, so RHS = R8Matroid.rk J ≥ LHS!
    have h1 : T.rk (ins e (imgSubset f J)) = R8Matroid.rk J + 1 := by omega
    rw [h1, Nat.add_sub_cancel]
    split <;> omega

/-- Every 2-subset `{s, t}` of `kbinMatroid p q` is dependent iff `kbinPairHit p q s t = true`. -/
theorem kbin_pair_dep_iff (p q s t : Fin 8) (hpq : p ≠ q) (hst : s ≠ t) :
    (kbinMatroid p q).rk (union (sing s) (sing t)) = 1 ↔ kbinPairHit p q s t = true := by
  rw [kbin_rk_formula p q hpq (union (sing s) (sing t))]
  have hr2 : R8Matroid.rk (union (sing s) (sing t)) = 2 := r8_simple.2 s t hst
  rw [hr2]
  have helem_iff : (gf2Span r8Cols (union (sing s) (sing t))).elem (vXor (r8Cols p) (r8Cols q)) = true ↔
      kbinPairHit p q s t = true := by
    rw [list_elem_iff_mem, (gf2Span_spec r8Cols _).2.2.2]
    have hu : union (sing s) (sing t) = ins s (ins t emptySet) := by
      apply subset_ext; intro z; simp [union, ins, sing, emptySet]
    rw [hu, inSpan_ins_iff, inSpan_ins_iff, inSpan_ins_iff]
    have hemp : ∀ v : Vec 5, InSpan r8Cols emptySet v ↔ v = vZero := by
      intro v; constructor
      · intro hv; induction hv with
        | zero => rfl
        | @add x _ hx _ _ => simp [emptySet] at hx
      · rintro rfl; exact InSpan.zero
    rw [hemp, hemp, hemp, hemp]
    have hne0 := r8_pair_xor_ne_zero p q hpq
    have hnes := r8_xor_pair_ne_col p q s hpq
    have hnet := r8_xor_pair_ne_col p q t hpq
    unfold kbinPairHit
    constructor
    · rintro ((h1 | h2) | (h3 | h4))
      · exact absurd h1 hne0
      · exfalso; apply hnet; have := congrArg (fun x => vXor x (r8Cols t)) h2
        rw [vXor_assoc, vXor_self, vXor_zero_right, vXor_zero_left] at this; exact this
      · exfalso; apply hnes; have := congrArg (fun x => vXor x (r8Cols s)) h3
        rw [vXor_assoc, vXor_self, vXor_zero_right, vXor_zero_left] at this; exact this
      · apply decide_eq_true
        have := congrArg (fun x => vXor x (vXor (r8Cols s) (r8Cols t))) h4
        rw [vXor_zero_left] at this
        rw [← this, vXor_assoc, vXor_assoc, ← vXor_assoc (r8Cols t), vXor_comm (r8Cols t) (r8Cols s),
            vXor_assoc (r8Cols s), vXor_self, vXor_zero_right, vXor_assoc, vXor_self, vXor_zero_right]
    · intro hhit
      have heq := of_decide_eq_true hhit
      right; right
      rw [heq]; funext i; unfold vXor vZero; cases r8Cols s i <;> cases r8Cols t i <;> rfl
  cases he : (gf2Span r8Cols (union (sing s) (sing t))).elem (vXor (r8Cols p) (r8Cols q))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h; omega
    · intro h; have := helem_iff.mpr h; rw [he] at this; exact Bool.noConfusion this
  · simp only [↓reduceIte]
    exact ⟨fun _ => helem_iff.mp he, fun _ => trivial⟩

/-- Every 3-subset `{a, b, c}` of `kbinMatroid p q` with all pairs independent is dependent iff `kbinTriHit`. -/
theorem kbin_tri_dep_iff (p q a b c : Fin 8) (hpq : p ≠ q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpab : kbinPairHit p q a b = false) (hpac : kbinPairHit p q a c = false)
    (hpbc : kbinPairHit p q b c = false) :
    (kbinMatroid p q).rk (ins a (ins b (sing c))) = 2 ↔ kbinTriHit p q a b c = true := by
  rw [kbin_rk_formula p q hpq (ins a (ins b (sing c)))]
  have hr3 : R8Matroid.rk (ins a (ins b (sing c))) = 3 := r8_triangle_free a b c hab hac hbc
  rw [hr3]
  have helem_iff : (gf2Span r8Cols (ins a (ins b (sing c)))).elem (vXor (r8Cols p) (r8Cols q)) = true ↔
      kbinTriHit p q a b c = true := by
    rw [list_elem_iff_mem, (gf2Span_spec r8Cols _).2.2.2]
    have hu : ins a (ins b (sing c)) = ins a (ins b (ins c emptySet)) := by
      apply subset_ext; intro z; simp [ins, sing, emptySet]
    rw [hu, inSpan_ins_iff, inSpan_ins_iff, inSpan_ins_iff, inSpan_ins_iff, inSpan_ins_iff, inSpan_ins_iff, inSpan_ins_iff]
    have hemp : ∀ v : Vec 5, InSpan r8Cols emptySet v ↔ v = vZero := by
      intro v; constructor
      · intro hv; induction hv with
        | zero => rfl
        | @add x _ hx _ _ => simp [emptySet] at hx
      · rintro rfl; exact InSpan.zero
    rw [hemp, hemp, hemp, hemp, hemp, hemp, hemp, hemp]
    have hne0 := r8_pair_xor_ne_zero p q hpq
    have hnea := r8_xor_pair_ne_col p q a hpq
    have hneb := r8_xor_pair_ne_col p q b hpq
    have hnec := r8_xor_pair_ne_col p q c hpq
    have hne_ab : vXor (r8Cols p) (r8Cols q) ≠ vXor (r8Cols a) (r8Cols b) := of_decide_eq_false hpab
    have hne_ac : vXor (r8Cols p) (r8Cols q) ≠ vXor (r8Cols a) (r8Cols c) := of_decide_eq_false hpac
    have hne_bc : vXor (r8Cols p) (r8Cols q) ≠ vXor (r8Cols b) (r8Cols c) := of_decide_eq_false hpbc
    unfold kbinTriHit
    constructor
    · intro h
      have hsolve1 : ∀ u v : Vec 5, vXor u v = vZero → u = v := fun u v h0 => by
        have := congrArg (fun x => vXor x v) h0
        rw [vXor_assoc, vXor_self, vXor_zero_right, vXor_zero_left] at this; exact this
      rcases h with ((h1 | h2) | (h3 | h4)) | ((h5 | h6) | (h7 | h8))
      · exact absurd h1 hne0
      · exact absurd (hsolve1 _ _ h2) hnec
      · exact absurd (hsolve1 _ _ h3) hneb
      · exfalso; apply hne_bc; rw [vXor_assoc] at h4; exact hsolve1 _ _ h4
      · exact absurd (hsolve1 _ _ h5) hnea
      · exfalso; apply hne_ac; rw [vXor_assoc] at h6; exact hsolve1 _ _ h6
      · exfalso; apply hne_ab; rw [vXor_assoc] at h7; exact hsolve1 _ _ h7
      · apply decide_eq_true
        rw [vXor_assoc (vXor (r8Cols p) (r8Cols q)) (r8Cols a) (r8Cols b), vXor_assoc] at h8
        have := hsolve1 _ _ h8
        rw [this, vXor_assoc]
    · intro hhit
      have heq := of_decide_eq_true hhit
      right; right; right
      rw [heq]; funext i; unfold vXor vZero; cases r8Cols a i <;> cases r8Cols b i <;> cases r8Cols c i <;> rfl
  cases he : (gf2Span r8Cols (ins a (ins b (sing c)))).elem (vXor (r8Cols p) (r8Cols q))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h; omega
    · intro h; have := helem_iff.mpr h; rw [he] at this; exact Bool.noConfusion this
  · simp only [↓reduceIte]
    exact ⟨fun _ => helem_iff.mp he, fun _ => trivial⟩

/-- `classCount` does not decrease when extending a matroid from a restriction `S0`. -/
theorem classCount_le_of_restrictSub {n : Nat} (U : FinMatroid n) (S0 : Subset n) :
    classCount (restrictSub U S0) ≤ classCount U := by
  unfold classCount
  let R := restrictSub U S0
  have hmap_in : ∀ F ∈ flatsOfRank R 1, inter (cl U F) (nonloops U) ∈ flatsOfRank U 1 := by
    intro F hF
    have hFp := (mem_flatsOfRank R 1 F).mp hF
    have hF_S0 : sub F S0 := fun x hx => by
      have hnl := (mem_nonloops_iff R x).mp (hFp.1 x hx)
      unfold IsLoop R at hnl; rw [restrictSub_rk] at hnl
      cases hSx : S0 x
      · exfalso
        have hi : inter (sing x) S0 = emptySet := by
          apply subset_ext; intro w; unfold inter sing emptySet
          by_cases h : w = x
          · subst h; simp [hSx]
          · simp [h]
        rw [hi, rk_empty] at hnl; exact hnl rfl
      · rfl
    have hUF_rk : U.rk F = 1 := by
      have hi : inter F S0 = F := by
        apply subset_ext; intro w; unfold inter; cases hFw : F w; rfl; simp [hF_S0 w hFw]
      have h1 := hFp.2.1; unfold R at h1; rw [restrictSub_rk, hi] at h1; exact h1
    rw [← hUF_rk]; exact inter_cl_nonloops_mem_flatsOfRank U
  have hmap_inj : ∀ F1 ∈ flatsOfRank R 1, ∀ F2 ∈ flatsOfRank R 1,
      inter (cl U F1) (nonloops U) = inter (cl U F2) (nonloops U) → F1 = F2 := by
    intro F1 hF1 F2 hF2 heq
    have h1p := (mem_flatsOfRank R 1 F1).mp hF1
    have h2p := (mem_flatsOfRank R 1 F2).mp hF2
    have hF1_S0 : sub F1 S0 := fun x hx => by
      have hnl := (mem_nonloops_iff R x).mp (h1p.1 x hx)
      unfold IsLoop R at hnl; rw [restrictSub_rk] at hnl
      cases hSx : S0 x
      · exfalso
        have hi : inter (sing x) S0 = emptySet := by
          apply subset_ext; intro w; unfold inter sing emptySet
          by_cases h : w = x
          · subst h; simp [hSx]
          · simp [h]
        rw [hi, rk_empty] at hnl; exact hnl rfl
      · rfl
    have hF1_nlU : sub F1 (nonloops U) := fun x hx => by
      have hnl := (mem_nonloops_iff R x).mp (h1p.1 x hx)
      rw [mem_nonloops_iff]; unfold IsLoop at hnl ⊢; unfold R at hnl; rw [restrictSub_rk] at hnl
      have hi : inter (sing x) S0 = sing x := by
        apply subset_ext; intro w; unfold inter sing
        by_cases h : w = x
        · rw [h]; simp [hF1_S0 x hx]
        · simp [h]
      rw [hi] at hnl; exact hnl
    have hsub12 : sub F1 F2 := fun x hx => by
      have h1 : inter (cl U F1) (nonloops U) x = true := by
        unfold inter; simp [sub_cl U F1 x hx, hF1_nlU x hx]
      rw [heq] at h1
      have hcl2 := ((Bool.and_eq_true _ _).mp h1).1
      have hF2_S0 : sub F2 S0 := fun y hy => by
        have hnl := (mem_nonloops_iff R y).mp (h2p.1 y hy)
        unfold IsLoop R at hnl; rw [restrictSub_rk] at hnl
        cases hSy : S0 y
        · exfalso
          have hi : inter (sing y) S0 = emptySet := by
            apply subset_ext; intro w; unfold inter sing emptySet
            by_cases h : w = y
            · subst h; simp [hSy]
            · simp [h]
          rw [hi, rk_empty] at hnl; exact hnl rfl
        · rfl
      have hclR2 : cl R F2 x = true := by
        unfold cl R; rw [restrictSub_rk, restrictSub_rk]
        have hi1 : inter (ins x F2) S0 = ins x F2 := by
          apply subset_ext; intro w; unfold inter ins
          by_cases hwx : w = x
          · subst hwx; simp [hF1_S0 w hx]
          · cases hFw : F2 w; simp [hwx]; simp [hF2_S0 w hFw]
        have hi2 : inter F2 S0 = F2 := by
          apply subset_ext; intro w; unfold inter; cases hFw : F2 w; rfl; simp [hF2_S0 w hFw]
        rw [hi1, hi2]; exact hcl2
      rw [← h2p.2.2]; unfold inter; simp [hclR2, h1p.1 x hx]
    exact Eq.trans (flat_unique_of_sub_rk R hF1 (sub_refl F1) h1p.2.1)
      (flat_unique_of_sub_rk R hF2 hsub12 h1p.2.1).symm
  have hnd_img := nodup_map_of_inj_on (flatsOfRank_nodup R 1) hmap_inj
  have hle := length_le_of_nodup_subset hnd_img (fun G hG => by
    rw [List.mem_map] at hG; obtain ⟨F, hFm, rfl⟩ := hG; exact hmap_in F hFm)
  rw [List.length_map] at hle; exact hle

/-- Canonical `pairs8` membership and `Nodup` properties. -/
theorem pairs8_nodup (q : Fin 8) : (pairs8 q).Nodup := by
  revert q; decide

theorem triples8_nodup (q : Fin 8) : (triples8 q).Nodup := by
  revert q; decide

theorem mem_pairs8_iff (q s t : Fin 8) :
    (s, t) ∈ pairs8 q ↔ s.val < t.val ∧ s ≠ q ∧ t ≠ q := by
  revert q s t; decide

theorem mem_triples8_iff (q a b c : Fin 8) :
    (a, b, c) ∈ triples8 q ↔ a.val < b.val ∧ b.val < c.val ∧ a ≠ q ∧ b ≠ q ∧ c ≠ q := by
  revert q a b c; decide

/-- **Proposition 7.3 (Core Sign Certificate on `Fin 8`)**:
    For `T` parallel-free on nonloops of rank 5, `f : Fin 8 → Fin n` embedding `R_8`,
    and `e ∉ im(f)` a nonloop of `T`, put `K8 := pullback f (contractElem T e)`. Then:
    1. `K8` has rank 4, is coloopless, has `nonloops K8 = fullSet`, `5 ≤ classCount K8`, `0 ≤ K8.gCoeff 3`.
    2. For every distinct `p ≠ q` parallel in `K8`, `deleteElem K8 q` has rank 4,
       `5 ≤ classCount (deleteElem K8 q)`, `0 ≤ (deleteElem K8 q).gCoeff 3`, and if `deleteElem K8 q`
       is NOT coloopless then `{p, q} = {0, 1}`, its unique coloop is `p`, and
       `CogirthGe (restrictSub K8 (erase (erase fullSet p) q)) 3`. -/
theorem r8_core_fin8_cert {n : Nat} (T : FinMatroid n) (hr : T.rank = 5) (hpf : depCount T 2 = 0)
    (f : Fin 8 → Fin n) (_hf_inj : ∀ i j : Fin 8, f i = f j → i = j) (hf_pb : pullback f T = R8Matroid)
    (e : Fin n) (he_nl : ¬ IsLoop T e) (he_out : ∀ i : Fin 8, f i ≠ e) :
    let K8 := pullback f (contractElem T e)
    K8.rank = 4 ∧
    IsColoopless K8 ∧
    nonloops K8 = fullSet ∧
    5 ≤ classCount K8 ∧
    0 ≤ K8.gCoeff 3 ∧
    (∀ p q : Fin 8, p ≠ q → K8.rk (union (sing p) (sing q)) = 1 →
      let M := deleteElem K8 q
      M.rank = 4 ∧
      5 ≤ classCount M ∧
      0 ≤ M.gCoeff 3 ∧
      (∀ x : Fin 8, IsColoop M x → x = p) ∧
      (IsColoop M p →
        ((p.val = 0 ∧ q.val = 1) ∨ (p.val = 1 ∧ q.val = 0)) ∧
        CogirthGe (restrictSub K8 (erase (erase fullSet p) q)) 3)) := by
  intro K8
  have hr1e := (not_isLoop_iff_rk_one T e).mp he_nl
  have hf_nl : ∀ i : Fin 8, ¬ IsLoop T (f i) := by
    intro i hl; have h1 := r8_simple.1 i; unfold IsLoop at h1
    rw [← hf_pb, pullback_rk_sing] at h1; exact h1 hl
  have hpair2 : ∀ x y : Fin n, ¬ IsLoop T x → ¬ IsLoop T y → x ≠ y →
      T.rk (union (sing x) (sing y)) = 2 := by
    intro x y hx hy hxy
    let P2 := union (sing x) (sing y)
    have hP2_nl : sub P2 (nonloops T) := fun z hz => by
      unfold P2 union sing at hz
      exact ((Bool.or_eq_true _ _).mp hz).elim
        (fun h => by rw [of_decide_eq_true h]; exact (mem_nonloops_iff T x).mpr hx)
        (fun h => by rw [of_decide_eq_true h]; exact (mem_nonloops_iff T y).mpr hy)
    have hP2_c : card P2 = 2 := by
      have hu : P2 = ins x (sing y) := by apply subset_ext; intro z; simp [P2, union, ins, sing]
      rw [hu, card_ins_of_false (by unfold sing; simp [hxy]), card_sing]
    have hP2_ind : T.isIndep P2 = true := by
      cases hi : T.isIndep P2
      · exfalso
        have hge1 : 1 ≤ depCount T 2 := by
          unfold depCount
          have aux : ∀ l : List (Subset n), P2 ∈ l →
              1 ≤ l.countP (fun X => decide (sub X (nonloops T)) && !T.isIndep X && decide (card X = 2)) := by
            intro l hml; induction l with
            | nil => exact absurd hml List.not_mem_nil
            | cons X r ih =>
              rw [List.countP_cons]; rw [List.mem_cons] at hml
              rcases hml with rfl | hr'
              · simp [hP2_nl, hi, hP2_c]
              · have := ih hr'; omega
          exact aux (allSubsets n) (mem_allSubsets P2)
        omega
      · rfl
    rw [(isIndep_iff T P2).mp hP2_ind, hP2_c]
  -- Basic facts about K8: rk(A) ≤ R8.rk(A) ≤ rk(A) + 1
  have hK8_rk_bounds : ∀ A : Subset 8, R8Matroid.rk A ≤ K8.rk A + 1 ∧ K8.rk A ≤ R8Matroid.rk A := by
    intro A
    have h1 : R8Matroid.rk A = T.rk (imgSubset f A) := by rw [← hf_pb]; rfl
    have h2 : K8.rk A = T.rk (ins e (imgSubset f A)) - 1 := by
      change (contractElem T e).rk (imgSubset f A) = _; rw [contractElem_rk, hr1e]
    have hge := T.rk_mono (imgSubset f A) (ins e (imgSubset f A)) (sub_ins e _)
    have hle := rk_ins_le T e (imgSubset f A)
    have hge1 : 1 ≤ T.rk (ins e (imgSubset f A)) := by
      have := T.rk_mono (sing e) (ins e (imgSubset f A)) (fun z hz => by rw [of_decide_eq_true hz]; simp [ins]); omega
    omega
  have hK8_rk4 : K8.rank = 4 := by
    change (contractElem T e).rk (imgSubset f fullSet) = 4
    rw [contractElem_rk]
    have h5 : T.rk (imgSubset f fullSet) = 5 := by
      change (pullback f T).rank = 5; rw [hf_pb]; exact r8_rank
    have hge := T.rk_mono (imgSubset f fullSet) (ins e (imgSubset f fullSet)) (sub_ins e _)
    have hle := rk_le_rank T (ins e (imgSubset f fullSet))
    omega
  have hK8_col : IsColoopless K8 := by
    intro i hi; unfold IsColoop at hi; rw [hK8_rk4] at hi
    have h5 : R8Matroid.rk (erase fullSet i) = 5 := by
      have hnc := r8_coloopless i; unfold IsColoop at hnc
      have hle := rk_le_rank R8Matroid (erase fullSet i); rw [r8_rank] at hnc hle; omega
    have := (hK8_rk_bounds (erase fullSet i)).1; omega
  have hK8_nl : nonloops K8 = fullSet := by
    apply subset_ext; intro i; unfold nonloops fullSet
    have h1 : K8.rk (sing i) = 1 := by
      rw [pullback_rk_sing, contractElem_rk, hr1e]
      have hu : ins e (sing (f i)) = union (sing e) (sing (f i)) := by
        apply subset_ext; intro z; simp [ins, union, sing]
      rw [hu, hpair2 e (f i) he_nl (hf_nl i) (Ne.symm (he_out i))]
    simp [h1]
  have hK8_nlc : nonloopCount K8 = 8 := by rw [← card_nonloops, hK8_nl]; decide
  -- Flat bounds in K8: rank-1 flats have size ≤ 2, rank-2 flats have size ≤ 4!
  have hK8_rk1_le2 : ∀ A : Subset 8, K8.rk A ≤ 1 → card A ≤ 2 := by
    intro A hA
    have hR2 : R8Matroid.rk A ≤ 2 := by have := (hK8_rk_bounds A).1; omega
    by_cases hc : card A ≤ 2
    · exact hc
    · exfalso
      obtain ⟨a, ha, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
      have hca := card_erase_of_true ha
      obtain ⟨b, hb, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase A a) (by rw [card_empty]; omega)
      have hcb := card_erase_of_true hb
      obtain ⟨c, hc', _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase (erase A a) b) (by rw [card_empty]; omega)
      have hbA := erase_sub A a b hb
      have hc1 := erase_sub (erase A a) b c hc'
      have hcA := erase_sub A a c hc1
      have hab : a ≠ b := by unfold erase at hb; intro h; subst h; simp at hb
      have hcb_ne : c ≠ b := by unfold erase at hc'; intro h; subst h; simp at hc'
      have hca_ne : c ≠ a := by unfold erase at hc1; intro h; subst h; simp at hc1
      have hsub : sub (ins a (ins b (sing c))) A := fun z hz => by
        unfold ins sing at hz
        rcases (Bool.or_eq_true _ _).mp hz with h1 | hz2
        · rw [of_decide_eq_true h1]; exact ha
        · exact ((Bool.or_eq_true _ _).mp hz2).elim (fun h => by rw [of_decide_eq_true h]; exact hbA)
                                                    (fun h => by rw [of_decide_eq_true h]; exact hcA)
      have h3 := r8_triangle_free a b c hab hca_ne.symm hcb_ne.symm
      have hle := R8Matroid.rk_mono _ _ hsub; omega
  have hK8_rk2_le4 : ∀ A : Subset 8, K8.rk A ≤ 2 → card A ≤ 4 := by
    intro A hA; exact r8_rk3_card_le_four A (by have := (hK8_rk_bounds A).1; omega)
  -- Helper: canonical 2-subset & 3-subset conversion
  have himg_ins : ∀ (i : Fin 8) (A : Subset 8), imgSubset f (ins i A) = ins (f i) (imgSubset f A) := by
    intro i A; apply subset_ext; intro y; unfold imgSubset ins
    by_cases hy : y = f i
    · subst hy; simp only [decide_true, Bool.true_or]; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp⟩
    · simp only [decide_eq_false hy, Bool.false_or]
      cases h1 : (List.finRange 8).any (fun x => A x && decide (f x = y))
      · cases h2 : (List.finRange 8).any (fun x => (decide (x = i) || A x) && decide (f x = y))
        · rfl
        · exfalso; rw [List.any_eq_true] at h2; obtain ⟨x, _, hxc⟩ := h2
          have ⟨hxa, hfx⟩ := (Bool.and_eq_true _ _).mp hxc
          rcases (Bool.or_eq_true _ _).mp hxa with hxi | hAx
          · rw [of_decide_eq_true hxi] at hfx; exact hy (of_decide_eq_true hfx).symm
          · have ht : (List.finRange 8).any (fun x => A x && decide (f x = y)) = true := by
              rw [List.any_eq_true]; exact ⟨x, List.mem_finRange x, by simp [hAx, hfx]⟩
            rw [h1] at ht; exact Bool.noConfusion ht
      · rw [List.any_eq_true] at h1 ⊢; obtain ⟨x, _, hxc⟩ := h1
        have ⟨hAx, hfx⟩ := (Bool.and_eq_true _ _).mp hxc
        exact ⟨x, List.mem_finRange x, by simp [hAx, hfx]⟩
  -- Prove Part (2) first for any parallel pair (p, q) in K8!
  have hpart2 : ∀ p q : Fin 8, p ≠ q → K8.rk (union (sing p) (sing q)) = 1 →
      let M := deleteElem K8 q
      M.rank = 4 ∧
      5 ≤ classCount M ∧
      0 ≤ M.gCoeff 3 ∧
      (∀ x : Fin 8, IsColoop M x → x = p) ∧
      (IsColoop M p →
        ((p.val = 0 ∧ q.val = 1) ∨ (p.val = 1 ∧ q.val = 0)) ∧
        CogirthGe (restrictSub K8 (erase (erase fullSet p) q)) 3) := by
    intro p q hpq hpar M
    have hq_nl : ¬ IsLoop K8 q := (mem_nonloops_iff K8 q).mp (by rw [hK8_nl]; rfl)
    have hp_nl : ¬ IsLoop K8 p := (mem_nonloops_iff K8 p).mp (by rw [hK8_nl]; rfl)
    have hM_rk4 : M.rank = 4 := by
      rw [deleteElem_rank_of_not_coloop K8 (hK8_col q), hK8_rk4]
    have hM_nl : nonloops M = erase fullSet q := by
      apply subset_ext; intro z; unfold nonloops M erase fullSet
      by_cases hzq : z = q
      · subst hzq; rw [deleteElem_rk]
        have her : erase (sing z) z = emptySet := by
          apply subset_ext; intro w; unfold erase sing emptySet; by_cases h : w = z <;> simp [h]
        rw [her, rk_empty]; simp
      · rw [deleteElem_rk]
        have her : erase (sing z) q = sing z := by
          apply subset_ext; intro w; unfold erase sing
          by_cases h : w = z
          · subst h; simp [hzq]
          · simp [h]
        rw [her]
        have hz1 : K8.rk (sing z) = 1 := (not_isLoop_iff_rk_one K8 z).mp ((mem_nonloops_iff K8 z).mp (by rw [hK8_nl]; rfl))
        simp [hz1, hzq]
    have hM_nlc : nonloopCount M = 7 := by
      rw [← card_nonloops, hM_nl]
      have hcer := card_erase_of_true (A := fullSet) (e := q) rfl
      have hf8 : card (fullSet : Subset 8) = 8 := by decide
      omega
    have hM_rk_eq : ∀ A : Subset 8, A q = false → M.rk A = K8.rk A := by
      intro A hAq; unfold M; rw [deleteElem_rk]
      have her : erase A q = A := by
        apply subset_ext; intro z; unfold erase
        by_cases h : z = q
        · subst h; simp [hAq]
        · simp [h]
      rw [her]
    have hcmp := k_rk_ge_kbin T hpf f hf_pb e he_nl he_out hpq hpar
    -- Count parallel pairs u' and independent-pair dependent triples L' in M using pairs8 q and triples8 q!
    let pairPred : Fin 8 × Fin 8 → Bool := fun st => !M.isIndep (union (sing st.1) (sing st.2))
    let triPred : Fin 8 × Fin 8 × Fin 8 → Bool := fun abc =>
      !M.isIndep (ins abc.1 (ins abc.2.1 (sing abc.2.2))) &&
      M.isIndep (union (sing abc.1) (sing abc.2.1)) &&
      M.isIndep (union (sing abc.1) (sing abc.2.2)) &&
      M.isIndep (union (sing abc.2.1) (sing abc.2.2))
    let u' := (pairs8 q).countP pairPred
    let L' := (triples8 q).countP triPred
    -- Step A: Every parallel pair of M is a binary parallel pair → u' ≤ uBinFast p q ≤ 2!
    have hpair_imp : ∀ st ∈ pairs8 q, pairPred st = true → kbinPairHit p q st.1 st.2 = true := by
      intro ⟨s, t⟩ hm hp
      have ⟨hlt, hsq, htq⟩ := (mem_pairs8_iff q s t).mp hm
      have hst : s ≠ t := fun h => by subst h; omega
      have hAq : union (sing s) (sing t) q = false := by unfold union sing; simp [Ne.symm hsq, Ne.symm htq]
      have hc2 : card (union (sing s) (sing t)) = 2 := by
        have hu : union (sing s) (sing t) = ins s (sing t) := by apply subset_ext; intro z; simp [union, ins, sing]
        rw [hu, card_ins_of_false (by unfold sing; simp [hst]), card_sing]
      have hdep : M.isIndep (union (sing s) (sing t)) = false := eq_false_of_not_eq_true hp
      have hMrk_le1 : K8.rk (union (sing s) (sing t)) ≤ 1 := by
        rw [← hM_rk_eq _ hAq]
        have hne2 : M.rk (union (sing s) (sing t)) ≠ 2 := by
          intro h2; have := (isIndep_iff M (union (sing s) (sing t))).mpr (by omega); rw [hdep] at this; exact Bool.noConfusion this
        have hle2 := M.rk_le_card (union (sing s) (sing t)); omega
      have hkb_le1 := Nat.le_trans (hcmp (union (sing s) (sing t))) hMrk_le1
      have hkb_ge1 : 1 ≤ (kbinMatroid p q).rk (union (sing s) (sing t)) := by
        rw [kbin_rk_formula p q hpq, r8_simple.2 s t hst]; split <;> omega
      exact (kbin_pair_dep_iff p q s t hpq hst).mp (by omega)
    have hu'_le_u : u' ≤ uBinFast p q := by
      unfold u' uBinFast
      have aux : ∀ l : List (Fin 8 × Fin 8), (∀ st ∈ l, pairPred st = true → kbinPairHit p q st.1 st.2 = true) →
          l.countP pairPred ≤ l.countP (fun st => kbinPairHit p q st.1 st.2) := by
        intro l himp; induction l with
        | nil => exact Nat.le_refl 0
        | cons a r ih =>
          rw [List.countP_cons, List.countP_cons]
          have ihr := ih (fun x hx => himp x (List.mem_cons_of_mem a hx))
          cases h1 : pairPred a
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
          · have h2 := himp a List.mem_cons_self h1
            simp only [h2, ↓reduceIte]; omega
      exact aux (pairs8 q) hpair_imp
    have horbit := kbin_orbit_table_fast p q hpq
    -- Step B: depCount M 2 = u' and depCount M 3 = 5 * u' + L'!
    -- Bijection between 2-subsets of erase fullSet q and pairs8 q:
    have hdep2_eq : depCount M 2 = u' := by
      unfold depCount u'
      rw [countP_eq_length_filter, countP_eq_length_filter]
      let toPair : Subset 8 → Fin 8 × Fin 8 := fun A =>
        let ls := (List.finRange 8).filter A
        match ls with
        | a :: b :: _ => (a, b)
        | _ => (⟨0, by decide⟩, ⟨0, by decide⟩)
      let ofPair : Fin 8 × Fin 8 → Subset 8 := fun st => union (sing st.1) (sing st.2)
      -- Helper: for any subset A with card A = 2, filter A (finRange 8) = [a, b] with a.val < b.val!
      have hfilt2 : ∀ A : Subset 8, card A = 2 →
          ∃ a b : Fin 8, (List.finRange 8).filter A = [a, b] ∧ a.val < b.val ∧ A = union (sing a) (sing b) := by
        intro A hc
        have hlen : ((List.finRange 8).filter A).length = 2 := by
          rw [← countP_eq_length_filter]; exact hc
        have hpw : ((List.finRange 8).filter A).Pairwise (fun x y : Fin 8 => x.val < y.val) := by
          have hfin : (List.finRange 8).Pairwise (fun x y : Fin 8 => x.val < y.val) := by decide
          exact List.Pairwise.filter A hfin
        match hf : (List.finRange 8).filter A with
        | [a, b] =>
          rw [hf] at hpw
          have hlt : a.val < b.val := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
          have hAeq : A = union (sing a) (sing b) := by
            apply subset_ext; intro z; unfold union sing
            cases hAz : A z
            · have hnm : z ∉ (List.finRange 8).filter A := fun hm => by
                have := (List.mem_filter.mp hm).2; rw [hAz] at this; exact Bool.noConfusion this
              rw [hf] at hnm
              have hza : z ≠ a := fun h => hnm (by rw [h]; exact List.mem_cons_self)
              have hzb : z ≠ b := fun h => hnm (by rw [h]; exact List.mem_cons_of_mem a List.mem_cons_self)
              simp [hza, hzb]
            · have hm : z ∈ (List.finRange 8).filter A := List.mem_filter.mpr ⟨List.mem_finRange z, hAz⟩
              rw [hf, List.mem_cons, List.mem_singleton] at hm
              rcases hm with rfl | rfl <;> simp
          exact ⟨a, b, rfl, hlt, hAeq⟩
        | [] => rw [hf] at hlen; simp at hlen
        | [_] => rw [hf] at hlen; simp at hlen
        | _ :: _ :: _ :: _ => rw [hf] at hlen; simp at hlen
      apply length_eq_of_nodup_bij (nodup_filter (allSubsets_nodup 8) _) (nodup_filter (pairs8_nodup q) _) toPair ofPair
      · intro A hA
        have ⟨h12, hc⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hA).2
        have ⟨hsub, hdep⟩ := (Bool.and_eq_true _ _).mp h12
        obtain ⟨a, b, hfl, hlt, hAeq⟩ := hfilt2 A (of_decide_eq_true hc)
        have hto : toPair A = (a, b) := by unfold toPair; rw [hfl]
        rw [hto]; refine List.mem_filter.mpr ⟨(mem_pairs8_iff q a b).mpr ?_, ?_⟩
        · have haA : A a = true := by rw [hAeq]; unfold union sing; simp
          have hbA : A b = true := by rw [hAeq]; unfold union sing; simp
          have ha_nl := of_decide_eq_true hsub a haA; rw [hM_nl] at ha_nl
          have hb_nl := of_decide_eq_true hsub b hbA; rw [hM_nl] at hb_nl
          unfold erase fullSet at ha_nl hb_nl
          exact ⟨hlt, of_decide_eq_false (eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp ha_nl).2),
                      of_decide_eq_false (eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp hb_nl).2)⟩
        · unfold pairPred; rw [← hAeq]; exact hdep
      · intro ⟨s, t⟩ hst
        have ⟨hm, hp⟩ := List.mem_filter.mp hst
        have ⟨hlt, hsq, htq⟩ := (mem_pairs8_iff q s t).mp hm
        have hne : s ≠ t := fun h => by subst h; omega
        refine List.mem_filter.mpr ⟨mem_allSubsets _, ?_⟩
        rw [Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨decide_eq_true ?_, hp⟩, decide_eq_true ?_⟩
        · intro z hz; rw [hM_nl]; unfold ofPair union sing at hz; unfold erase fullSet
          rcases (Bool.or_eq_true _ _).mp hz with h1 | h2
          · rw [of_decide_eq_true h1]; simp [hsq]
          · rw [of_decide_eq_true h2]; simp [htq]
        · have hu : ofPair (s, t) = ins s (sing t) := by apply subset_ext; intro z; simp [ofPair, union, ins, sing]
          rw [hu, card_ins_of_false (by unfold sing; simp [hne]), card_sing]
      · intro A hA
        have hc := of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hA).2).2
        obtain ⟨a, b, hfl, _, hAeq⟩ := hfilt2 A hc
        unfold toPair ofPair; rw [hfl]; exact hAeq.symm
      · intro ⟨s, t⟩ hst
        have ⟨hm, _⟩ := List.mem_filter.mp hst
        have ⟨hlt, _, _⟩ := (mem_pairs8_iff q s t).mp hm
        have hne : s ≠ t := fun h => by subst h; omega
        have hc : card (ofPair (s, t)) = 2 := by
          have hu : ofPair (s, t) = ins s (sing t) := by apply subset_ext; intro z; simp [ofPair, union, ins, sing]
          rw [hu, card_ins_of_false (by unfold sing; simp [hne]), card_sing]
        obtain ⟨a, b, hfl, hlt', heq⟩ := hfilt2 (ofPair (s, t)) hc
        have has : a = s ∨ a = t := by
          have ha : ofPair (s, t) a = true := by rw [heq]; unfold union sing; simp
          unfold ofPair union sing at ha
          exact ((Bool.or_eq_true _ _).mp ha).elim (fun h => Or.inl (of_decide_eq_true h)) (fun h => Or.inr (of_decide_eq_true h))
        have hbs : b = s ∨ b = t := by
          have hb : ofPair (s, t) b = true := by rw [heq]; unfold union sing; simp
          unfold ofPair union sing at hb
          exact ((Bool.or_eq_true _ _).mp hb).elim (fun h => Or.inl (of_decide_eq_true h)) (fun h => Or.inr (of_decide_eq_true h))
        have hab_eq : a = s ∧ b = t := by
          rcases has with rfl | rfl <;> rcases hbs with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | omega
        unfold toPair; rw [hfl, hab_eq.1, hab_eq.2]
    -- Step C: depCount M 3 = 5 * u' + L'!
    -- First, bijection between 3-subsets of erase fullSet q and triples8 q gives
    -- depCount M 3 = (triples8 q).countP (fun abc => !M.isIndep {a, b, c})!
    let triDepPred : Fin 8 × Fin 8 × Fin 8 → Bool := fun abc =>
      !M.isIndep (ins abc.1 (ins abc.2.1 (sing abc.2.2)))
    have hdep3_tri : depCount M 3 = (triples8 q).countP triDepPred := by
      unfold depCount
      rw [countP_eq_length_filter, countP_eq_length_filter]
      let toTri : Subset 8 → Fin 8 × Fin 8 × Fin 8 := fun A =>
        match (List.finRange 8).filter A with
        | a :: b :: c :: _ => (a, b, c)
        | _ => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)
      let ofTri : Fin 8 × Fin 8 × Fin 8 → Subset 8 := fun abc => ins abc.1 (ins abc.2.1 (sing abc.2.2))
      have hfilt3 : ∀ A : Subset 8, card A = 3 →
          ∃ a b c : Fin 8, (List.finRange 8).filter A = [a, b, c] ∧ a.val < b.val ∧ b.val < c.val ∧
            A = ins a (ins b (sing c)) := by
        intro A hc
        have hlen : ((List.finRange 8).filter A).length = 3 := by rw [← countP_eq_length_filter]; exact hc
        have hpw : ((List.finRange 8).filter A).Pairwise (fun x y : Fin 8 => x.val < y.val) := by
          have hfin : (List.finRange 8).Pairwise (fun x y : Fin 8 => x.val < y.val) := by decide
          exact List.Pairwise.filter A hfin
        match hf : (List.finRange 8).filter A with
        | [a, b, c] =>
          rw [hf] at hpw
          have hab := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
          have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 c List.mem_cons_self
          have hAeq : A = ins a (ins b (sing c)) := by
            apply subset_ext; intro z; unfold ins sing
            cases hAz : A z
            · have hnm : z ∉ (List.finRange 8).filter A := fun hm => by
                have := (List.mem_filter.mp hm).2; rw [hAz] at this; exact Bool.noConfusion this
              rw [hf] at hnm
              have hza : z ≠ a := fun h => hnm (by rw [h]; exact List.mem_cons_self)
              have hzb : z ≠ b := fun h => hnm (by rw [h]; exact List.mem_cons_of_mem a List.mem_cons_self)
              have hzc : z ≠ c := fun h => hnm (by rw [h]; exact List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
              simp [hza, hzb, hzc]
            · have hm : z ∈ (List.finRange 8).filter A := List.mem_filter.mpr ⟨List.mem_finRange z, hAz⟩
              rw [hf, List.mem_cons, List.mem_cons, List.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl <;> simp
          exact ⟨a, b, c, rfl, hab, hbc, hAeq⟩
        | [] => rw [hf] at hlen; simp at hlen
        | [_] => rw [hf] at hlen; simp at hlen
        | [_, _] => rw [hf] at hlen; simp at hlen
        | _ :: _ :: _ :: _ :: _ => rw [hf] at hlen; simp at hlen
      apply length_eq_of_nodup_bij (nodup_filter (allSubsets_nodup 8) _) (nodup_filter (triples8_nodup q) _) toTri ofTri
      · intro A hA
        have ⟨h12, hc⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hA).2
        have ⟨hsub, hdep⟩ := (Bool.and_eq_true _ _).mp h12
        obtain ⟨a, b, c, hfl, hab, hbc, hAeq⟩ := hfilt3 A (of_decide_eq_true hc)
        have hto : toTri A = (a, b, c) := by unfold toTri; rw [hfl]
        rw [hto]; refine List.mem_filter.mpr ⟨(mem_triples8_iff q a b c).mpr ?_, ?_⟩
        · have haA : A a = true := by rw [hAeq]; simp [ins]
          have hbA : A b = true := by rw [hAeq]; simp [ins]
          have hcA : A c = true := by rw [hAeq]; simp [ins, sing]
          have ha_nl := of_decide_eq_true hsub a haA; rw [hM_nl] at ha_nl
          have hb_nl := of_decide_eq_true hsub b hbA; rw [hM_nl] at hb_nl
          have hc_nl := of_decide_eq_true hsub c hcA; rw [hM_nl] at hc_nl
          unfold erase fullSet at ha_nl hb_nl hc_nl
          exact ⟨hab, hbc,
            of_decide_eq_false (eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp ha_nl).2),
            of_decide_eq_false (eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp hb_nl).2),
            of_decide_eq_false (eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp hc_nl).2)⟩
        · unfold triDepPred; rw [← hAeq]; exact hdep
      · intro ⟨a, b, c⟩ habc
        have ⟨hm, hp⟩ := List.mem_filter.mp habc
        have ⟨hab, hbc, haq, hbq, hcq⟩ := (mem_triples8_iff q a b c).mp hm
        have hne_ab : a ≠ b := fun h => by subst h; omega
        have hne_ac : a ≠ c := fun h => by subst h; omega
        have hne_bc : b ≠ c := fun h => by subst h; omega
        refine List.mem_filter.mpr ⟨mem_allSubsets _, ?_⟩
        rw [Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨decide_eq_true ?_, hp⟩, decide_eq_true ?_⟩
        · intro z hz; rw [hM_nl]; unfold ofTri ins sing at hz; unfold erase fullSet
          rcases (Bool.or_eq_true _ _).mp hz with h1 | hz2
          · rw [of_decide_eq_true h1]; simp [haq]
          · rcases (Bool.or_eq_true _ _).mp hz2 with h2 | h3
            · rw [of_decide_eq_true h2]; simp [hbq]
            · rw [of_decide_eq_true h3]; simp [hcq]
        · unfold ofTri
          rw [card_ins_of_false (by unfold ins sing; simp [hne_ab, hne_ac]),
              card_ins_of_false (by unfold sing; simp [hne_bc]), card_sing]
      · intro A hA
        have hc := of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hA).2).2
        obtain ⟨a, b, c, hfl, _, _, hAeq⟩ := hfilt3 A hc
        unfold toTri ofTri; rw [hfl]; exact hAeq.symm
      · intro ⟨a, b, c⟩ habc
        have ⟨hm, _⟩ := List.mem_filter.mp habc
        have ⟨hab, hbc, _, _, _⟩ := (mem_triples8_iff q a b c).mp hm
        have hne_ab : a ≠ b := fun h => by subst h; omega
        have hne_ac : a ≠ c := fun h => by subst h; omega
        have hne_bc : b ≠ c := fun h => by subst h; omega
        have hc : card (ofTri (a, b, c)) = 3 := by
          unfold ofTri
          rw [card_ins_of_false (by unfold ins sing; simp [hne_ab, hne_ac]),
              card_ins_of_false (by unfold sing; simp [hne_bc]), card_sing]
        obtain ⟨x, y, z, hfl, hxy, hyz, heq⟩ := hfilt3 (ofTri (a, b, c)) hc
        have hmem_abc : ∀ w : Fin 8, ofTri (a, b, c) w = true → w = a ∨ w = b ∨ w = c := by
          intro w hw; unfold ofTri ins sing at hw
          rcases (Bool.or_eq_true _ _).mp hw with h1 | hw2
          · exact Or.inl (of_decide_eq_true h1)
          · exact ((Bool.or_eq_true _ _).mp hw2).elim (fun h => Or.inr (Or.inl (of_decide_eq_true h)))
                                                      (fun h => Or.inr (Or.inr (of_decide_eq_true h)))
        have hx := hmem_abc x (by rw [heq]; simp [ins])
        have hy := hmem_abc y (by rw [heq]; simp [ins])
        have hz := hmem_abc z (by rw [heq]; simp [ins, sing])
        have hxyz_eq : x = a ∧ y = b ∧ z = c := by
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
            first | exact ⟨rfl, rfl, rfl⟩ | omega
        unfold toTri; rw [hfl, hxyz_eq.1, hxyz_eq.2.1, hxyz_eq.2.2]
    -- Partition dependent triples into those containing a parallel pair of M (count = 5 * u') and L'!
    let hasParPred : Fin 8 × Fin 8 × Fin 8 → Bool := fun abc =>
      !M.isIndep (union (sing abc.1) (sing abc.2.1)) ||
      !M.isIndep (union (sing abc.1) (sing abc.2.2)) ||
      !M.isIndep (union (sing abc.2.1) (sing abc.2.2))
    have hsplit3 : (triples8 q).countP triDepPred = (triples8 q).countP hasParPred + L' := by
      unfold L'
      have aux : ∀ l : List (Fin 8 × Fin 8 × Fin 8),
          (∀ abc ∈ l, hasParPred abc = true → triDepPred abc = true) →
          l.countP triDepPred = l.countP hasParPred + l.countP triPred := by
        intro l himp; induction l with
        | nil => rfl
        | cons x r ih =>
          rw [List.countP_cons, List.countP_cons, List.countP_cons,
              ih (fun y hy => himp y (List.mem_cons_of_mem x hy))]
          cases hp : hasParPred x
          · have htri_eq : triPred x = triDepPred x := by
              dsimp only [triPred, triDepPred, hasParPred] at hp ⊢
              cases h1 : M.isIndep (union (sing x.1) (sing x.2.1)) <;>
              cases h2 : M.isIndep (union (sing x.1) (sing x.2.2)) <;>
              cases h3 : M.isIndep (union (sing x.2.1) (sing x.2.2)) <;> simp [h1, h2, h3] at hp ⊢
            rw [htri_eq]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
          · have htd := himp x List.mem_cons_self hp
            have htf : triPred x = false := by
              dsimp only [triPred, hasParPred] at hp ⊢
              cases h1 : M.isIndep (union (sing x.1) (sing x.2.1)) <;>
              cases h2 : M.isIndep (union (sing x.1) (sing x.2.2)) <;>
              cases h3 : M.isIndep (union (sing x.2.1) (sing x.2.2)) <;> simp [h1, h2, h3] at hp ⊢
            simp only [htd, htf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
      apply aux (triples8 q)
      intro ⟨a, b, c⟩ hm hp
      unfold triDepPred; cases hi : M.isIndep (ins a (ins b (sing c)))
      · rfl
      · exfalso
        have hsub_ab : sub (union (sing a) (sing b)) (ins a (ins b (sing c))) := fun z hz => by
          unfold union sing at hz; unfold ins
          exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by simp [h]) (fun h => by simp [h])
        have hsub_ac : sub (union (sing a) (sing c)) (ins a (ins b (sing c))) := fun z hz => by
          unfold union sing at hz; unfold ins sing
          exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by simp [h]) (fun h => by simp [h])
        have hsub_bc : sub (union (sing b) (sing c)) (ins a (ins b (sing c))) := fun z hz => by
          unfold union sing at hz; unfold ins sing
          exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by simp [h]) (fun h => by simp [h])
        have hi1 := indep_subset M hi hsub_ab
        have hi2 := indep_subset M hi hsub_ac
        have hi3 := indep_subset M hi hsub_bc
        unfold hasParPred at hp; simp [hi1, hi2, hi3] at hp
    -- Every triple in triples8 q can contain AT MOST ONE parallel pair of M (since rank-1 flats of K8 have size ≤ 2)!
    -- So (triples8 q).countP hasParPred = 5 * u'!
    have hhasPar_eq : (triples8 q).countP hasParPred = 5 * u' := by
      let pairInTri : (Fin 8 × Fin 8) → (Fin 8 × Fin 8 × Fin 8) → Bool := fun st abc =>
        pairPred st &&
        ((decide (st.1 = abc.1) && decide (st.2 = abc.2.1)) ||
         (decide (st.1 = abc.1) && decide (st.2 = abc.2.2)) ||
         (decide (st.1 = abc.2.1) && decide (st.2 = abc.2.2)))
      have huniq_par : ∀ a b c : Fin 8, a ≠ q → b ≠ q → c ≠ q → a ≠ b → a ≠ c → b ≠ c →
          M.isIndep (union (sing a) (sing b)) = false → M.isIndep (union (sing a) (sing c)) = false → False := by
        intro a b c haq hbq hcq hab hac hbc h1 h2
        have hAq1 : union (sing a) (sing b) q = false := by unfold union sing; simp [Ne.symm haq, Ne.symm hbq]
        have hAq2 : union (sing a) (sing c) q = false := by unfold union sing; simp [Ne.symm haq, Ne.symm hcq]
        have hc2_ab : card (union (sing a) (sing b)) = 2 := by
          have hu : union (sing a) (sing b) = ins a (sing b) := by apply subset_ext; intro z; simp [union, ins, sing]
          rw [hu, card_ins_of_false (by unfold sing; simp [hab]), card_sing]
        have hc2_ac : card (union (sing a) (sing c)) = 2 := by
          have hu : union (sing a) (sing c) = ins a (sing c) := by apply subset_ext; intro z; simp [union, ins, sing]
          rw [hu, card_ins_of_false (by unfold sing; simp [hac]), card_sing]
        have hrk_ab : K8.rk (union (sing a) (sing b)) = 1 := by
          rw [← hM_rk_eq _ hAq1]
          have hne2 : M.rk (union (sing a) (sing b)) ≠ 2 := fun h => by
            have := (isIndep_iff M (union (sing a) (sing b))).mpr (by omega); rw [h1] at this; exact Bool.noConfusion this
          have hle2 := M.rk_le_card (union (sing a) (sing b))
          have hge1 : 1 ≤ K8.rk (union (sing a) (sing b)) := by
            have := K8.rk_mono (sing a) (union (sing a) (sing b)) (sub_union_left _ _)
            have ha1 := (not_isLoop_iff_rk_one K8 a).mp ((mem_nonloops_iff K8 a).mp (by rw [hK8_nl]; rfl))
            omega
          rw [← hM_rk_eq _ hAq1] at hge1; omega
        have hrk_ac : K8.rk (union (sing a) (sing c)) = 1 := by
          rw [← hM_rk_eq _ hAq2]
          have hne2 : M.rk (union (sing a) (sing c)) ≠ 2 := fun h => by
            have := (isIndep_iff M (union (sing a) (sing c))).mpr (by omega); rw [h2] at this; exact Bool.noConfusion this
          have hle2 := M.rk_le_card (union (sing a) (sing c))
          have hge1 : 1 ≤ K8.rk (union (sing a) (sing c)) := by
            have := K8.rk_mono (sing a) (union (sing a) (sing c)) (sub_union_left _ _)
            have ha1 := (not_isLoop_iff_rk_one K8 a).mp ((mem_nonloops_iff K8 a).mp (by rw [hK8_nl]; rfl))
            omega
          rw [← hM_rk_eq _ hAq2] at hge1; omega
        have hsm := K8.rk_submod (union (sing a) (sing b)) (union (sing a) (sing c))
        have hu3 : union (union (sing a) (sing b)) (union (sing a) (sing c)) = ins a (ins b (sing c)) := by
          apply subset_ext; intro z; unfold union ins sing
          cases decide (z = a) <;> cases decide (z = b) <;> cases decide (z = c) <;> rfl
        have hi1 : 1 ≤ K8.rk (inter (union (sing a) (sing b)) (union (sing a) (sing c))) := by
          have := K8.rk_mono (sing a) (inter (union (sing a) (sing b)) (union (sing a) (sing c)))
            (fun z hz => by rw [of_decide_eq_true hz]; unfold inter union sing; simp)
          have ha1 := (not_isLoop_iff_rk_one K8 a).mp ((mem_nonloops_iff K8 a).mp (by rw [hK8_nl]; rfl))
          omega
        rw [hu3, hrk_ab, hrk_ac] at hsm
        have hc3 : card (ins a (ins b (sing c))) = 3 := by
          rw [card_ins_of_false (by unfold ins sing; simp [hab, hac]),
              card_ins_of_false (by unfold sing; simp [hbc]), card_sing]
        have hle2 := hK8_rk1_le2 (ins a (ins b (sing c))) (by omega); omega
      have hpart := countP_eq_sumNat_of_partition (triples8 q) (pairs8 q) (pairs8_nodup q) hasParPred pairInTri
        (fun ⟨a, b, c⟩ hm hp => by
          have ⟨hab, hbc, haq, hbq, hcq⟩ := (mem_triples8_iff q a b c).mp hm
          have hne_ab : a ≠ b := fun h => by subst h; omega
          have hne_ac : a ≠ c := fun h => by subst h; omega
          have hne_bc : b ≠ c := fun h => by subst h; omega
          have hcomm_par : ∀ x y : Fin 8, M.isIndep (union (sing x) (sing y)) = M.isIndep (union (sing y) (sing x)) := by
            intro x y; congr 1; apply subset_ext; intro z; unfold union; exact Bool.or_comm _ _
          unfold hasParPred at hp
          cases h1 : M.isIndep (union (sing a) (sing b))
          · refine ⟨(a, b), (mem_pairs8_iff q a b).mpr ⟨hab, haq, hbq⟩, by unfold pairInTri pairPred; simp [h1], ?_⟩
            intro ⟨s, t⟩ hst hpit
            unfold pairInTri pairPred at hpit
            have ⟨hpst, hor⟩ := (Bool.and_eq_true _ _).mp hpit
            have hdep_st := eq_false_of_not_eq_true hpst
            rcases (Bool.or_eq_true _ _).mp hor with hor1 | h3
            · rcases (Bool.or_eq_true _ _).mp hor1 with h1' | h2'
              · have ⟨hs, ht⟩ := (Bool.and_eq_true _ _).mp h1'
                exact Prod.ext (of_decide_eq_true hs) (of_decide_eq_true ht)
              · exfalso; have ⟨hs, ht⟩ := (Bool.and_eq_true _ _).mp h2'
                rw [of_decide_eq_true hs, of_decide_eq_true ht] at hdep_st
                exact huniq_par a b c haq hbq hcq hne_ab hne_ac hne_bc h1 hdep_st
            · exfalso; have ⟨hs, ht⟩ := (Bool.and_eq_true _ _).mp h3
              rw [of_decide_eq_true hs, of_decide_eq_true ht] at hdep_st
              rw [hcomm_par a b] at h1
              exact huniq_par b a c hbq haq hcq hne_ab.symm hne_bc hne_ac h1 hdep_st
          · cases h2 : M.isIndep (union (sing a) (sing c))
            · refine ⟨(a, c), (mem_pairs8_iff q a c).mpr ⟨by omega, haq, hcq⟩, by unfold pairInTri pairPred; simp [h2], ?_⟩
              intro ⟨s, t⟩ hst hpit
              unfold pairInTri pairPred at hpit
              have ⟨hpst, hor⟩ := (Bool.and_eq_true _ _).mp hpit
              have hdep_st := eq_false_of_not_eq_true hpst
              rcases (Bool.or_eq_true _ _).mp hor with hor1 | h3
              · rcases (Bool.or_eq_true _ _).mp hor1 with h1' | h2'
                · exfalso; have ⟨hs, ht⟩ := (Bool.and_eq_true _ _).mp h1'
                  rw [of_decide_eq_true hs, of_decide_eq_true ht, h1] at hdep_st; exact Bool.noConfusion hdep_st
                · have ⟨hs, ht⟩ := (Bool.and_eq_true _ _).mp h2'
                  exact Prod.ext (of_decide_eq_true hs) (of_decide_eq_true ht)
              · exfalso; have ⟨hs, ht⟩ := (Bool.and_eq_true _ _).mp h3
                rw [of_decide_eq_true hs, of_decide_eq_true ht] at hdep_st
                rw [hcomm_par a c] at h2; rw [hcomm_par b c] at hdep_st
                exact huniq_par c a b hcq haq hbq hne_ac.symm hne_bc.symm hne_ab h2 hdep_st
            · cases h3 : M.isIndep (union (sing b) (sing c))
              · refine ⟨(b, c), (mem_pairs8_iff q b c).mpr ⟨hbc, hbq, hcq⟩, by unfold pairInTri pairPred; simp [h3], ?_⟩
                intro ⟨s, t⟩ hst hpit
                unfold pairInTri pairPred at hpit
                have ⟨hpst, hor⟩ := (Bool.and_eq_true _ _).mp hpit
                have hdep_st := eq_false_of_not_eq_true hpst
                rcases (Bool.or_eq_true _ _).mp hor with hor1 | h3'
                · rcases (Bool.or_eq_true _ _).mp hor1 with h1' | h2'
                  · exfalso; have ⟨hs, ht⟩ := (Bool.and_eq_true _ _).mp h1'
                    rw [of_decide_eq_true hs, of_decide_eq_true ht, h1] at hdep_st; exact Bool.noConfusion hdep_st
                  · exfalso; have ⟨hs, ht⟩ := (Bool.and_eq_true _ _).mp h2'
                    rw [of_decide_eq_true hs, of_decide_eq_true ht, h2] at hdep_st; exact Bool.noConfusion hdep_st
                · have ⟨hs, ht⟩ := (Bool.and_eq_true _ _).mp h3'
                  exact Prod.ext (of_decide_eq_true hs) (of_decide_eq_true ht)
              · simp [h1, h2, h3] at hp)
        (fun ⟨s, t⟩ _ ⟨a, b, c⟩ _ hpit => by
          unfold pairInTri pairPred at hpit; unfold hasParPred
          have ⟨hpst, hor⟩ := (Bool.and_eq_true _ _).mp hpit
          rcases (Bool.or_eq_true _ _).mp hor with hor1 | h3
          · rcases (Bool.or_eq_true _ _).mp hor1 with h1 | h2
            · have ⟨hs, ht⟩ := (Bool.and_eq_true _ _).mp h1; rw [of_decide_eq_true hs, of_decide_eq_true ht] at hpst; simp [hpst]
            · have ⟨hs, ht⟩ := (Bool.and_eq_true _ _).mp h2; rw [of_decide_eq_true hs, of_decide_eq_true ht] at hpst; simp [hpst]
          · have ⟨hs, ht⟩ := (Bool.and_eq_true _ _).mp h3; rw [of_decide_eq_true hs, of_decide_eq_true ht] at hpst; simp [hpst])
      rw [hpart]
      have hcnt5 : ∀ q0 s0 t0 : Fin 8, (s0, t0) ∈ pairs8 q0 →
          (triples8 q0).countP (fun abc =>
            (decide (s0 = abc.1) && decide (t0 = abc.2.1)) ||
            (decide (s0 = abc.1) && decide (t0 = abc.2.2)) ||
            (decide (s0 = abc.2.1) && decide (t0 = abc.2.2))) = 5 := by
        decide
      have hsum_eq : sumNat ((pairs8 q).map (fun st => (triples8 q).countP (pairInTri st))) =
          sumNat ((pairs8 q).map (fun st => if pairPred st then 5 else 0)) := by
        apply sumNat_map_congr; intro ⟨s, t⟩ hst
        cases hp : pairPred (s, t)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h0 : ∀ l : List (Fin 8 × Fin 8 × Fin 8), l.countP (fun abc => pairInTri (s, t) abc) = 0 := by
            intro l; induction l with
            | nil => rfl
            | cons x r ih => rw [List.countP_cons, ih]; unfold pairInTri; simp [hp]
          exact h0 (triples8 q)
        · simp only [↓reduceIte]
          have heq_f : pairInTri (s, t) = (fun abc =>
              (decide (s = abc.1) && decide (t = abc.2.1)) ||
              (decide (s = abc.1) && decide (t = abc.2.2)) ||
              (decide (s = abc.2.1) && decide (t = abc.2.2))) := by
            funext abc; unfold pairInTri; simp [hp]
          rw [heq_f]; exact hcnt5 q s t hst
      rw [hsum_eq]
      have h5cp : ∀ l : List (Fin 8 × Fin 8), sumNat (l.map (fun st => if pairPred st then 5 else 0)) = 5 * l.countP pairPred := by
        intro l; induction l with
        | nil => rfl
        | cons x r ih =>
          rw [List.map_cons, sumNat_cons, List.countP_cons, ih]
          cases pairPred x <;> simp <;> omega
      exact h5cp (pairs8 q)
    -- Step D: Prove Eq. (15): L' ≤ lBinFast p q + (uBinFast p q - u')!
    let lBinPred : Fin 8 × Fin 8 × Fin 8 → Bool := fun abc =>
      kbinTriHit p q abc.1 abc.2.1 abc.2.2 &&
      !kbinPairHit p q abc.1 abc.2.1 &&
      !kbinPairHit p q abc.1 abc.2.2 &&
      !kbinPairHit p q abc.2.1 abc.2.2
    let extraPred : Fin 8 × Fin 8 × Fin 8 → Bool := fun abc => triPred abc && !lBinPred abc
    let uncollPred : Fin 8 × Fin 8 → Bool := fun st => kbinPairHit p q st.1 st.2 && !pairPred st
    -- Every triple counted by extraPred contains p and its remaining 2 elements form an uncollapsed binary pair!
    have hextra_prop : ∀ abc ∈ triples8 q, extraPred abc = true →
        ∃ st : Fin 8 × Fin 8, st ∈ pairs8 q ∧ uncollPred st = true ∧
          ins abc.1 (ins abc.2.1 (sing abc.2.2)) = ins p (union (sing st.1) (sing st.2)) := by
      intro ⟨a, b, c⟩ hm hex
      have ⟨hab, hbc, haq, hbq, hcq⟩ := (mem_triples8_iff q a b c).mp hm
      have hne_ab : a ≠ b := fun h => by subst h; omega
      have hne_ac : a ≠ c := fun h => by subst h; omega
      have hne_bc : b ≠ c := fun h => by subst h; omega
      have ⟨htp, hnlb⟩ := (Bool.and_eq_true _ _).mp hex
      unfold triPred at htp
      have ⟨h123, hi_bc⟩ := (Bool.and_eq_true _ _).mp htp
      have ⟨h12, hi_ac⟩ := (Bool.and_eq_true _ _).mp h123
      have ⟨hdep3_b, hi_ab⟩ := (Bool.and_eq_true _ _).mp h12
      have hdep3 : M.isIndep (ins a (ins b (sing c))) = false := eq_false_of_not_eq_true hdep3_b
      have hAq3 : ins a (ins b (sing c)) q = false := by unfold ins sing; simp [Ne.symm haq, Ne.symm hbq, Ne.symm hcq]
      have hc3 : card (ins a (ins b (sing c))) = 3 := by
        rw [card_ins_of_false (by unfold ins sing; simp [hne_ab, hne_ac]),
            card_ins_of_false (by unfold sing; simp [hne_bc]), card_sing]
      have hK8_rk2 : K8.rk (ins a (ins b (sing c))) = 2 := by
        rw [← hM_rk_eq _ hAq3]
        have hne3 : M.rk (ins a (ins b (sing c))) ≠ 3 := fun h => by
          have := (isIndep_iff M (ins a (ins b (sing c)))).mpr (by omega); rw [hdep3] at this; exact Bool.noConfusion this
        have hle3 := M.rk_le_card (ins a (ins b (sing c)))
        have hge2 : 2 ≤ M.rk (ins a (ins b (sing c))) := by
          have h1 := (isIndep_iff M (union (sing a) (sing b))).mp hi_ab
          have hc2 : card (union (sing a) (sing b)) = 2 := by
            have hu : union (sing a) (sing b) = ins a (sing b) := by apply subset_ext; intro z; simp [union, ins, sing]
            rw [hu, card_ins_of_false (by unfold sing; simp [hne_ab]), card_sing]
          have hmono := M.rk_mono (union (sing a) (sing b)) (ins a (ins b (sing c))) (fun z hz => by
            unfold union sing at hz; unfold ins
            exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by simp [h]) (fun h => by simp [h]))
          omega
        omega
      -- By Eq. (14), kbinMatroid p q has rk ≤ 2 on {a, b, c}!
      have hkb_le2 : (kbinMatroid p q).rk (ins a (ins b (sing c))) ≤ 2 := by
        change (pullback f (contractElem T e)).rk (ins a (ins b (sing c))) = 2 at hK8_rk2
        exact Nat.le_trans (hcmp (ins a (ins b (sing c)))) (by omega)
      -- At least one pair among {a, b}, {a, c}, {b, c} must satisfy kbinPairHit (otherwise kbin_tri_dep_iff gives lBinPred = true)!
      have hsome_hit : kbinPairHit p q a b = true ∨ kbinPairHit p q a c = true ∨ kbinPairHit p q b c = true := by
        cases h1 : kbinPairHit p q a b
        · cases h2 : kbinPairHit p q a c
          · cases h3 : kbinPairHit p q b c
            · exfalso
              have hkb_ge2 : 2 ≤ (kbinMatroid p q).rk (ins a (ins b (sing c))) := by
                rw [kbin_rk_formula p q hpq, r8_triangle_free a b c hne_ab hne_ac hne_bc]; split <;> omega
              have hhit3 := (kbin_tri_dep_iff p q a b c hpq hne_ab hne_ac hne_bc h1 h2 h3).mp (by omega)
              have hlb : lBinPred (a, b, c) = true := by unfold lBinPred; simp [hhit3, h1, h2, h3]
              rw [hlb] at hnlb; exact Bool.noConfusion hnlb
            · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      -- Common helper: if pair (s, t) ⊂ {a, b, c} hits kbinPairHit, is indep in M, and w is the 3rd element, then w = p!
      have hforce_p : ∀ s t w : Fin 8, s ≠ t → s ≠ w → t ≠ w → s ≠ q → t ≠ q → w ≠ q →
          kbinPairHit p q s t = true → M.isIndep (union (sing s) (sing t)) = true →
          ins a (ins b (sing c)) = ins w (union (sing s) (sing t)) → w = p := by
        intro s t w hst hsw htw hsq htq hwq hhit hist hset_eq
        have ⟨hsp, htp, hR3⟩ := kbin_pair_hit_props p q s t hpq hst hsq htq hhit
        have hst_q : union (sing s) (sing t) q = false := by unfold union sing; simp [Ne.symm hsq, Ne.symm htq]
        have hst_c2 : card (union (sing s) (sing t)) = 2 := by
          have hu : union (sing s) (sing t) = ins s (sing t) := by apply subset_ext; intro z; simp [union, ins, sing]
          rw [hu, card_ins_of_false (by unfold sing; simp [hst]), card_sing]
        have hK8_st2 : K8.rk (union (sing s) (sing t)) = 2 := by
          rw [← hM_rk_eq _ hst_q, (isIndep_iff M _).mp hist, hst_c2]
        -- T.rk {e, f s, f t} = 3, T.rk {e, f s, f t, f w} = 3, and T.rk {e, f p, f q, f s, f t} = 3!
        let Est := ins e (imgSubset f (union (sing s) (sing t)))
        have hEst_rk : T.rk Est = 3 := by
          change (contractElem T e).rk (imgSubset f (union (sing s) (sing t))) = 2 at hK8_st2
          rw [contractElem_rk, hr1e] at hK8_st2
          have hge1 : 1 ≤ T.rk Est := by
            have := T.rk_mono (sing e) Est (fun z hz => by rw [of_decide_eq_true hz]; simp [Est, ins]); omega
          change T.rk Est - 1 = 2 at hK8_st2; omega
        have hEstw_rk : T.rk (ins (f w) Est) = 3 := by
          have hu : ins (f w) Est = ins e (imgSubset f (ins a (ins b (sing c)))) := by
            rw [hset_eq, himg_ins]; apply subset_ext; intro z; unfold Est ins
            cases decide (z = f w) <;> cases decide (z = e) <;> rfl
          rw [hu]
          change (contractElem T e).rk (imgSubset f (ins a (ins b (sing c)))) = 2 at hK8_rk2
          rw [contractElem_rk, hr1e] at hK8_rk2
          have hge1 : 1 ≤ T.rk (ins e (imgSubset f (ins a (ins b (sing c))))) := by
            have := T.rk_mono (sing e) (ins e (imgSubset f (ins a (ins b (sing c)))))
              (fun z hz => by rw [of_decide_eq_true hz]; simp [ins])
            omega
          omega
        have hfw_clEst : cl T Est (f w) = true := by unfold cl; apply decide_eq_true; omega
        -- e ∈ cl_T {f p, f q} ⊆ cl_T {f p, f q, f s, f t}!
        let PQST := ins p (ins q (union (sing s) (sing t)))
        have he_clPQST : cl T (imgSubset f PQST) e = true := by
          have he_cl_pq : cl T (imgSubset f (union (sing p) (sing q))) e = true := by
            unfold cl; apply decide_eq_true
            have h2 : T.rk (imgSubset f (union (sing p) (sing q))) = 2 := by
              change (pullback f T).rk (union (sing p) (sing q)) = 2; rw [hf_pb]; exact r8_simple.2 p q hpq
            change (contractElem T e).rk (imgSubset f (union (sing p) (sing q))) = 1 at hpar
            rw [contractElem_rk, hr1e] at hpar
            have hge1 : 1 ≤ T.rk (ins e (imgSubset f (union (sing p) (sing q)))) := by
              have := T.rk_mono (sing e) (ins e (imgSubset f (union (sing p) (sing q))))
                (fun z hz => by rw [of_decide_eq_true hz]; simp [ins])
              omega
            omega
          exact cl_mono T (fun z hz => by
            unfold imgSubset at hz ⊢; rw [List.any_eq_true] at hz ⊢
            obtain ⟨x, _, hxc⟩ := hz; have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hxc
            refine ⟨x, List.mem_finRange x, (Bool.and_eq_true _ _).mpr ⟨?_, h2⟩⟩
            unfold union sing at h1; unfold PQST ins
            exact ((Bool.or_eq_true _ _).mp h1).elim (fun h => by simp [h]) (fun h => by simp [h])) e he_cl_pq
        have hEst_sub_cl : sub Est (cl T (imgSubset f PQST)) := fun z hz => by
          unfold Est ins at hz
          rcases (Bool.or_eq_true _ _).mp hz with hze | hst'
          · rw [of_decide_eq_true hze]; exact he_clPQST
          · apply sub_cl T
            unfold imgSubset at hst' ⊢; rw [List.any_eq_true] at hst' ⊢
            obtain ⟨x, _, hxc⟩ := hst'; have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hxc
            exact ⟨x, List.mem_finRange x, (Bool.and_eq_true _ _).mpr ⟨by unfold PQST ins; simp [h1], h2⟩⟩
        have hfw_clPQST : cl T (imgSubset f PQST) (f w) = true := by
          have := cl_mono T hEst_sub_cl (f w) hfw_clEst; rw [cl_idem] at this; exact this
        have hR5_rk3 : R8Matroid.rk (ins w PQST) = 3 := by
          rw [← hf_pb]; change T.rk (imgSubset f (ins w PQST)) = 3
          rw [himg_ins, of_decide_eq_true hfw_clPQST]
          change (pullback f T).rk PQST = 3; rw [hf_pb]; exact hR3
        have hc5_le4 := r8_rk3_card_le_four (ins w PQST) (by omega)
        have hcPQST : card PQST = 4 := by
          unfold PQST
          rw [card_ins_of_false (by unfold ins union sing; simp [hpq, hsp.symm, htp.symm]),
              card_ins_of_false (by unfold union sing; simp [hsq.symm, htq.symm]), hst_c2]
        by_cases hwp : w = p
        · exact hwp
        · exfalso
          have hwn : PQST w = false := by unfold PQST ins union sing; simp [hwp, hwq, hsw.symm, htw.symm]
          have := card_ins_of_false hwn; omega
      rcases hsome_hit with h1 | h2 | h3
      · have hcp := hforce_p a b c hne_ab hne_ac hne_bc haq hbq hcq h1 hi_ab (by
          apply subset_ext; intro z; unfold ins union sing
          cases decide (z = a) <;> cases decide (z = b) <;> cases decide (z = c) <;> rfl)
        refine ⟨(a, b), (mem_pairs8_iff q a b).mpr ⟨hab, haq, hbq⟩, by unfold uncollPred pairPred; simp [h1, hi_ab], ?_⟩
        rw [← hcp]; apply subset_ext; intro z; unfold ins union sing
        cases decide (z = a) <;> cases decide (z = b) <;> cases decide (z = c) <;> rfl
      · have hbp := hforce_p a c b hne_ac hne_ab hne_bc.symm haq hcq hbq h2 hi_ac (by
          apply subset_ext; intro z; unfold ins union sing
          cases decide (z = a) <;> cases decide (z = b) <;> cases decide (z = c) <;> rfl)
        refine ⟨(a, c), (mem_pairs8_iff q a c).mpr ⟨by omega, haq, hcq⟩, by unfold uncollPred pairPred; simp [h2, hi_ac], ?_⟩
        rw [← hbp]; apply subset_ext; intro z; unfold ins union sing
        cases decide (z = a) <;> cases decide (z = b) <;> cases decide (z = c) <;> rfl
      · have hap := hforce_p b c a hne_bc hne_ab.symm hne_ac.symm hbq hcq haq h3 hi_bc (by
          apply subset_ext; intro z; unfold ins union sing
          cases decide (z = a) <;> cases decide (z = b) <;> cases decide (z = c) <;> rfl)
        refine ⟨(b, c), (mem_pairs8_iff q b c).mpr ⟨hbc, hbq, hcq⟩, by unfold uncollPred pairPred; simp [h3, hi_bc], ?_⟩
        rw [← hap]; apply subset_ext; intro z; unfold ins union sing
        cases decide (z = a) <;> cases decide (z = b) <;> cases decide (z = c) <;> rfl
    -- Map extraPred triples injectively into uncollapsed binary pairs (card = uBinFast p q - u')!
    have hextra_le : (triples8 q).countP extraPred ≤ (pairs8 q).countP uncollPred := by
      rw [countP_eq_length_filter, countP_eq_length_filter]
      let fpair : Fin 8 × Fin 8 × Fin 8 → Fin 8 × Fin 8 := fun abc =>
        if abc.1 = p then (abc.2.1, abc.2.2)
        else if abc.2.1 = p then (abc.1, abc.2.2)
        else (abc.1, abc.2.1)
      have hf_in : ∀ abc ∈ (triples8 q).filter extraPred, fpair abc ∈ (pairs8 q).filter uncollPred := by
        intro ⟨a, b, c⟩ hmem
        have ⟨hm, hex⟩ := List.mem_filter.mp hmem
        have ⟨hab, hbc, haq, hbq, hcq⟩ := (mem_triples8_iff q a b c).mp hm
        obtain ⟨⟨s, t⟩, hst_m, huncoll, hset_eq⟩ := hextra_prop (a, b, c) hm hex
        have ⟨hst_lt, hsq, htq⟩ := (mem_pairs8_iff q s t).mp hst_m
        have hhit_st := ((Bool.and_eq_true _ _).mp huncoll).1
        have ⟨hsp, htp, _⟩ := kbin_pair_hit_props p q s t hpq (by intro h; subst h; omega) hsq htq hhit_st
        have hfp_eq : fpair (a, b, c) = (s, t) := by
          have hp_in : ins a (ins b (sing c)) p = true := by rw [hset_eq]; simp [ins]
          have hs_in : ins a (ins b (sing c)) s = true := by rw [hset_eq]; unfold ins union sing; simp
          have ht_in : ins a (ins b (sing c)) t = true := by rw [hset_eq]; unfold ins union sing; simp
          have hmem3 : ∀ w : Fin 8, ins a (ins b (sing c)) w = true → w = a ∨ w = b ∨ w = c := by
            intro w hw; unfold ins sing at hw
            rcases (Bool.or_eq_true _ _).mp hw with h1 | hw2
            · exact Or.inl (of_decide_eq_true h1)
            · exact ((Bool.or_eq_true _ _).mp hw2).elim (fun h => Or.inr (Or.inl (of_decide_eq_true h)))
                                                        (fun h => Or.inr (Or.inr (of_decide_eq_true h)))
          have hp3 := hmem3 p hp_in
          have hs3 := hmem3 s hs_in
          have ht3 := hmem3 t ht_in
          unfold fpair; dsimp only
          rcases hp3 with hpa | hpb | hpc
          · rw [← hpa]; simp only [↓reduceIte]
            rcases hs3 with h1 | rfl | rfl
            · exact absurd (Eq.trans h1 hpa.symm) hsp
            · rcases ht3 with h2 | h2 | rfl
              · exact absurd (Eq.trans h2 hpa.symm) htp
              · omega
              · rfl
            · rcases ht3 with h2 | h2 | h2
              · exact absurd (Eq.trans h2 hpa.symm) htp
              · omega
              · omega
          · have hap : a ≠ p := by intro h; rw [hpb] at h; omega
            simp only [hap, hpb.symm, ↓reduceIte]
            rcases hs3 with rfl | h1 | rfl
            · rcases ht3 with h2 | h2 | rfl
              · omega
              · exact absurd (Eq.trans h2 hpb.symm) htp
              · rfl
            · exact absurd (Eq.trans h1 hpb.symm) hsp
            · rcases ht3 with h2 | h2 | h2
              · omega
              · exact absurd (Eq.trans h2 hpb.symm) htp
              · omega
          · have hap : a ≠ p := by intro h; rw [hpc] at h; omega
            have hbp : b ≠ p := by intro h; rw [hpc] at h; omega
            simp only [hap, hbp, ↓reduceIte]
            rcases hs3 with rfl | rfl | h1
            · rcases ht3 with h2 | rfl | h2
              · omega
              · rfl
              · exact absurd (Eq.trans h2 hpc.symm) htp
            · rcases ht3 with h2 | h2 | h2
              · omega
              · omega
              · exact absurd (Eq.trans h2 hpc.symm) htp
            · exact absurd (Eq.trans h1 hpc.symm) hsp
        rw [hfp_eq]; exact List.mem_filter.mpr ⟨hst_m, huncoll⟩
      have hf_inj_on : ∀ x ∈ (triples8 q).filter extraPred, ∀ y ∈ (triples8 q).filter extraPred,
          fpair x = fpair y → x = y := by
        intro ⟨a1, b1, c1⟩ hx ⟨a2, b2, c2⟩ hy hfeq
        have ⟨hm1, hex1⟩ := List.mem_filter.mp hx
        have ⟨hm2, hex2⟩ := List.mem_filter.mp hy
        have ⟨hab1, hbc1, _, _, _⟩ := (mem_triples8_iff q a1 b1 c1).mp hm1
        have ⟨hab2, hbc2, _, _, _⟩ := (mem_triples8_iff q a2 b2 c2).mp hm2
        obtain ⟨st1, _, _, hset1⟩ := hextra_prop (a1, b1, c1) hm1 hex1
        obtain ⟨st2, _, _, hset2⟩ := hextra_prop (a2, b2, c2) hm2 hex2
        have hfp1_set : ins a1 (ins b1 (sing c1)) = ins p (union (sing (fpair (a1, b1, c1)).1) (sing (fpair (a1, b1, c1)).2)) := by
          have hp_in : ins a1 (ins b1 (sing c1)) p = true := by rw [hset1]; simp [ins]
          unfold fpair; dsimp only
          by_cases h1 : a1 = p
          · subst h1; simp only [↓reduceIte]; apply subset_ext; intro z; unfold ins union sing
            cases decide (z = a1) <;> cases decide (z = b1) <;> cases decide (z = c1) <;> rfl
          · by_cases h2 : b1 = p
            · subst h2; simp only [h1, ↓reduceIte]; apply subset_ext; intro z; unfold ins union sing
              cases decide (z = a1) <;> cases decide (z = b1) <;> cases decide (z = c1) <;> rfl
            · have h3 : c1 = p := by
                unfold ins sing at hp_in
                rcases (Bool.or_eq_true _ _).mp hp_in with ha | hbc
                · exact absurd (of_decide_eq_true ha).symm h1
                · rcases (Bool.or_eq_true _ _).mp hbc with hb | hc
                  · exact absurd (of_decide_eq_true hb).symm h2
                  · exact (of_decide_eq_true hc).symm
              subst h3; simp only [h1, h2, ↓reduceIte]; apply subset_ext; intro z; unfold ins union sing
              cases decide (z = a1) <;> cases decide (z = b1) <;> cases decide (z = c1) <;> rfl
        have hfp2_set : ins a2 (ins b2 (sing c2)) = ins p (union (sing (fpair (a2, b2, c2)).1) (sing (fpair (a2, b2, c2)).2)) := by
          have hp_in : ins a2 (ins b2 (sing c2)) p = true := by rw [hset2]; simp [ins]
          unfold fpair; dsimp only
          by_cases h1 : a2 = p
          · subst h1; simp only [↓reduceIte]; apply subset_ext; intro z; unfold ins union sing
            cases decide (z = a2) <;> cases decide (z = b2) <;> cases decide (z = c2) <;> rfl
          · by_cases h2 : b2 = p
            · subst h2; simp only [h1, ↓reduceIte]; apply subset_ext; intro z; unfold ins union sing
              cases decide (z = a2) <;> cases decide (z = b2) <;> cases decide (z = c2) <;> rfl
            · have h3 : c2 = p := by
                unfold ins sing at hp_in
                rcases (Bool.or_eq_true _ _).mp hp_in with ha | hbc
                · exact absurd (of_decide_eq_true ha).symm h1
                · rcases (Bool.or_eq_true _ _).mp hbc with hb | hc
                  · exact absurd (of_decide_eq_true hb).symm h2
                  · exact (of_decide_eq_true hc).symm
              subst h3; simp only [h1, h2, ↓reduceIte]; apply subset_ext; intro z; unfold ins union sing
              cases decide (z = a2) <;> cases decide (z = b2) <;> cases decide (z = c2) <;> rfl
        have hsets : ins a1 (ins b1 (sing c1)) = ins a2 (ins b2 (sing c2)) := by
          rw [hfp1_set, hfeq, ← hfp2_set]
        have hmem2 : ∀ w : Fin 8, ins a1 (ins b1 (sing c1)) w = true → w = a2 ∨ w = b2 ∨ w = c2 := by
          intro w hw; rw [hsets] at hw; unfold ins sing at hw
          rcases (Bool.or_eq_true _ _).mp hw with h1 | hw2
          · exact Or.inl (of_decide_eq_true h1)
          · exact ((Bool.or_eq_true _ _).mp hw2).elim (fun h => Or.inr (Or.inl (of_decide_eq_true h)))
                                                      (fun h => Or.inr (Or.inr (of_decide_eq_true h)))
        have ha1' := hmem2 a1 (by simp [ins])
        have hb1' := hmem2 b1 (by simp [ins])
        have hc1' := hmem2 c1 (by simp [ins, sing])
        rcases ha1' with rfl | rfl | rfl <;> rcases hb1' with rfl | rfl | rfl <;> rcases hc1' with rfl | rfl | rfl <;>
          first | rfl | omega
      have hnd_map := nodup_map_of_inj_on (nodup_filter (triples8_nodup q) extraPred) hf_inj_on
      have hle := length_le_of_nodup_subset hnd_map (fun y hy => by
        rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact hf_in x hx)
      rw [List.length_map] at hle; exact hle
    have huncoll_eq : (pairs8 q).countP uncollPred + u' = uBinFast p q := by
      unfold u' uBinFast
      have aux : ∀ l : List (Fin 8 × Fin 8), (∀ st ∈ l, pairPred st = true → kbinPairHit p q st.1 st.2 = true) →
          l.countP uncollPred + l.countP pairPred = l.countP (fun st => kbinPairHit p q st.1 st.2) := by
        intro l himp; induction l with
        | nil => rfl
        | cons x r ih =>
          rw [List.countP_cons, List.countP_cons, List.countP_cons]
          have ihr := ih (fun y hy => himp y (List.mem_cons_of_mem x hy))
          cases hp : pairPred x
          · have hu_eq : uncollPred x = kbinPairHit p q x.1 x.2 := by unfold uncollPred; simp [hp]
            rw [hu_eq]
            cases hk : kbinPairHit p q x.1 x.2 <;> simp <;> omega
          · have hk := himp x List.mem_cons_self hp
            have hu_eq : uncollPred x = false := by unfold uncollPred; simp [hp]
            rw [hu_eq, hk]; simp; omega
      exact aux (pairs8 q) hpair_imp
    have hL'_le : L' ≤ lBinFast p q + (uBinFast p q - u') := by
      have hsplitL : L' ≤ (triples8 q).countP lBinPred + (triples8 q).countP extraPred := by
        unfold L'
        have aux : ∀ l : List (Fin 8 × Fin 8 × Fin 8),
            l.countP triPred ≤ l.countP lBinPred + l.countP extraPred := by
          intro l; induction l with
          | nil => exact Nat.le_refl 0
          | cons x r ih =>
            rw [List.countP_cons, List.countP_cons, List.countP_cons]
            cases ht : triPred x
            · have he : extraPred x = false := by unfold extraPred; simp [ht]
              rw [he]; simp; omega
            · cases hl : lBinPred x
              · have he : extraPred x = true := by unfold extraPred; simp [ht, hl]
                rw [he]; simp; omega
              · have he : extraPred x = false := by unfold extraPred; simp [ht, hl]
                rw [he]; simp; omega
        exact aux (triples8 q)
      have hl_eq : (triples8 q).countP lBinPred = lBinFast p q := rfl
      omega
    -- Step E: Plug into gCoeff_three_eq M to get 0 ≤ M.gCoeff 3!
    have hM_g3_nn : 0 ≤ M.gCoeff 3 := by
      have hg3 := gCoeff_three_eq M (by omega) (by omega)
      dsimp only at hg3
      rw [hM_rk4, hM_nlc, hdep2_eq, hdep3_tri, hsplit3, hhasPar_eq] at hg3
      have hb43 : binom (7 - (4 + 1) + 2) 3 = 4 := rfl
      rw [hb43] at hg3
      omega
    -- Step F: classCount M ≥ 5 (since nonloopCount M = 7, every rank-1 flat of M has size ≤ 2,
    -- and card-2 rank-1 flats are counted by u' ≤ 2)!
    have hM_cc5 : 5 ≤ classCount M := by
      have hpart_nl := nonloops_partition_by_classes M
      have hsum_le : nonloopCount M ≤ classCount M + u' := by
        rw [← hpart_nl, ← hdep2_eq]
        -- sum_F card F = classCount M + sum_F (card F - 1), and for every rank-1 flat F of M,
        -- card F ≤ 2, so card F - 1 = binom (card F) 2!
        have hle2_flat : ∀ F ∈ flatsOfRank M 1, 1 ≤ card F ∧ card F ≤ 2 := by
          intro F hF
          have hFp := (mem_flatsOfRank M 1 F).mp hF
          have hFq : F q = false := by
            cases h : F q; rfl; exfalso
            have := hFp.1 q h; rw [hM_nl] at this; unfold erase at this; simp at this
          have hK8F : K8.rk F ≤ 1 := by rw [← hM_rk_eq F hFq, hFp.2.1]; exact Nat.le_refl 1
          exact ⟨class_card_ge_one M hF, hK8_rk1_le2 F hK8F⟩
        have hd2_sum : depCount M 2 = sumNat ((flatsOfRank M 1).map (fun F => binom (card F) 2)) := by
          have hsum := flat_defect_sums M (q := 2) (by omega) (fun A hAnl hc1 => by
            rcases Nat.eq_zero_or_pos (card A) with hc0 | hcpos
            · rw [card_eq_zero_iff.mp hc0]; exact indep_empty M
            · obtain ⟨x, hx, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
              have hA1 : A = sing x := (eq_of_sub_of_card_eq (fun z hz => by rw [of_decide_eq_true hz]; exact hx) (by rw [card_sing]; omega)).symm
              rw [hA1, isIndep_iff, card_sing]; exact (not_isLoop_iff_rk_one M x).mp ((mem_nonloops_iff M x).mp (hAnl x hx)))
          exact hsum.1
        rw [hd2_sum]; unfold classCount
        have aux : ∀ fs : List (Subset 8), (∀ F ∈ fs, 1 ≤ card F ∧ card F ≤ 2) →
            sumNat (fs.map card) = fs.length + sumNat (fs.map (fun F => binom (card F) 2)) := by
          intro fs hfs; induction fs with
          | nil => rfl
          | cons F r ih =>
            simp only [List.map_cons, sumNat_cons, List.length_cons]
            have ⟨h1, h2⟩ := hfs F List.mem_cons_self
            have ihr := ih (fun G hG => hfs G (List.mem_cons_of_mem F hG))
            have hcases : card F = 1 ∨ card F = 2 := by omega
            rcases hcases with hc1 | hc2
            · rw [hc1]; change 1 + sumNat _ = _ + (0 + _); omega
            · rw [hc2]; change 2 + sumNat _ = _ + (1 + _); omega
        have := aux (flatsOfRank M 1) hle2_flat; omega
      omega
    -- Step G: Unique possible coloop of M is p, and if p is a coloop then {p, q} = {0, 1} and CogirthGe M_6 3!
    have hM_col_uniq : ∀ x : Fin 8, IsColoop M x → x = p := by
      intro x hxcol
      by_cases hxp : x = p
      · exact hxp
      · exfalso
        by_cases hxq : x = q
        · subst hxq
          have hql : IsLoop M x := by
            unfold IsLoop M; rw [deleteElem_rk]
            have her : erase (sing x) x = emptySet := by
              apply subset_ext; intro w; unfold erase sing emptySet; by_cases h : w = x <;> simp [h]
            rw [her, rk_empty]
          exact not_isLoop_of_coloop M hxcol hql
        · unfold IsColoop at hxcol; rw [hM_rk4] at hxcol
          have hMer : M.rk (erase fullSet x) = K8.rk (erase (erase fullSet x) q) := rfl
          rw [hMer] at hxcol
          have hq_cl : cl K8 (erase (erase fullSet x) q) q = true := by
            have h1 : cl K8 (sing p) q = true := by
              unfold cl; apply decide_eq_true
              have hu : ins q (sing p) = union (sing p) (sing q) := by
                apply subset_ext; intro z; unfold ins union sing; exact Bool.or_comm _ _
              rw [hu, hpar, (not_isLoop_iff_rk_one K8 p).mp hp_nl]
            exact cl_mono K8 (fun z hz => by
              rw [of_decide_eq_true hz]; unfold erase fullSet; simp [Ne.symm hxp, hpq]) q h1
          have hins_eq : ins q (erase (erase fullSet x) q) = erase fullSet x := by
            apply subset_ext; intro z; unfold ins erase fullSet
            by_cases hzq : z = q
            · subst hzq; simp [Ne.symm hxq]
            · simp [hzq]
          have hrk_er : K8.rk (erase fullSet x) = K8.rk (erase (erase fullSet x) q) := by
            have h1 := of_decide_eq_true hq_cl
            rw [hins_eq] at h1; exact h1
          exact hK8_col x (by unfold IsColoop; omega)
    have hM_col_p : IsColoop M p →
        ((p.val = 0 ∧ q.val = 1) ∨ (p.val = 1 ∧ q.val = 0)) ∧
        CogirthGe (restrictSub K8 (erase (erase fullSet p) q)) 3 := by
      intro hpcol
      unfold IsColoop at hpcol; rw [hM_rk4] at hpcol
      have hK8_pq_le3 : K8.rk (erase (erase fullSet p) q) ≤ 3 := by
        have h1 : M.rk (erase fullSet p) = K8.rk (erase (erase fullSet p) q) := rfl; omega
      have hR8_pq_le4 : R8Matroid.rk (erase (erase fullSet p) q) ≤ 4 := by
        have := (hK8_rk_bounds (erase (erase fullSet p) q)).1; omega
      have hpq01 := r8_coloop_pair_unique p q hpq hR8_pq_le4
      refine ⟨hpq01, ?_⟩
      -- Prove CogirthGe M6 3 where M6 := restrictSub K8 (erase (erase fullSet p) q)
      let M6set := erase (erase fullSet p) q
      let M6 := restrictSub K8 M6set
      have hM6_rk3 : M6.rank = 3 := by
        have hi : inter fullSet M6set = M6set := by apply subset_ext; intro z; simp [inter, fullSet]
        change K8.rk (inter fullSet M6set) = 3; rw [hi]
        have hge3 : 3 ≤ K8.rk M6set := by
          have h1 := M.rk_mono (erase fullSet p) fullSet (erase_sub fullSet p)
          have h2 : M.rk fullSet = M.rk (ins p (erase fullSet p)) := by
            congr 1; apply subset_ext; intro z; unfold fullSet ins erase; by_cases h : z = p <;> simp [h]
          have h3 := rk_ins_le M p (erase fullSet p)
          change M.rank = _ at h2; rw [hM_rk4] at h2
          have h4 : M.rk (erase fullSet p) = K8.rk M6set := rfl; omega
        change K8.rk M6set ≤ 3 at hK8_pq_le3; omega
      intro S hSc
      have hle_rk : M6.rk (compl S) ≤ 3 := by rw [← hM6_rk3]; exact rk_le_rank M6 (compl S)
      by_cases hlt : M6.rk (compl S) < 3
      · exfalso
        let A := inter (compl S) M6set
        have hA_rk2 : K8.rk A ≤ 2 := by
          change K8.rk A < 3 at hlt; omega
        have hA0 : A ⟨0, by decide⟩ = false := by
          unfold A M6set inter erase; rcases hpq01 with ⟨hp0, hq1⟩ | ⟨hp1, hq0⟩
          · have hp' : p = ⟨0, by decide⟩ := Fin.ext hp0; rw [hp']; simp
          · have hq' : q = ⟨0, by decide⟩ := Fin.ext hq0; rw [hq']; simp
        have hA1 : A ⟨1, by decide⟩ = false := by
          unfold A M6set inter erase; rcases hpq01 with ⟨hp0, hq1⟩ | ⟨hp1, hq0⟩
          · have hq' : q = ⟨1, by decide⟩ := Fin.ext hq1; rw [hq']; simp
          · have hp' : p = ⟨1, by decide⟩ := Fin.ext hp1; rw [hp']; simp
        have hkb_A : (kbinMatroid p q).rk A ≤ 2 := Nat.le_trans (hcmp A) hA_rk2
        rw [kbin_rk_formula p q hpq A] at hkb_A
        have hxor_eq : vXor (r8Cols p) (r8Cols q) = vXor (r8Cols ⟨0, by decide⟩) (r8Cols ⟨1, by decide⟩) := by
          rcases hpq01 with ⟨hp0, hq1⟩ | ⟨hp1, hq0⟩
          · have hp' : p = ⟨0, by decide⟩ := Fin.ext hp0
            have hq' : q = ⟨1, by decide⟩ := Fin.ext hq1
            rw [hp', hq']
          · have hp' : p = ⟨1, by decide⟩ := Fin.ext hp1
            have hq' : q = ⟨0, by decide⟩ := Fin.ext hq0
            rw [hp', hq', vXor_comm]
        rw [hxor_eq] at hkb_A
        have hAc_le3 := kbin_01_m6_flat_bound_raw A hA0 hA1 hkb_A
        -- Meanwhile card M6set = 6 and M6set \ A ⊆ S, so card M6set ≤ card A + card S ≤ 3 + 2 = 5 — CONTRADICTION!
        have hM6c : card M6set = 6 := by
          unfold M6set
          have h1 := card_erase_of_true (A := fullSet) (e := p) rfl
          have h2 := card_erase_of_true (A := erase fullSet p) (e := q) (by unfold erase fullSet; simp [hpq.symm])
          have hf8 : card (fullSet : Subset 8) = 8 := by decide
          omega
        have hu_sub : sub M6set (union A S) := fun z hz => by
          unfold A union inter compl; cases hSz : S z <;> simp [hz]
        have hle1 := card_mono hu_sub
        have hle2 := card_union_add_card_inter A S
        omega
      · change M6.rk (compl S) = M6.rank; rw [hM6_rk3]; omega
    exact ⟨hM_rk4, hM_cc5, hM_g3_nn, hM_col_uniq, hM_col_p⟩
  -- Now finish Part (1) of r8_core_fin8_cert (simple K8 vs parallel-pair K8)!
  have hK8_part1 : 5 ≤ classCount K8 ∧ 0 ≤ K8.gCoeff 3 := by
    by_cases hpfK : depCount K8 2 = 0
    · -- K8 is simple (8 nonloops, depCount K8 2 = 0) → classCount K8 = 8, and simple_rank4_sign excludes 5-point lines!
      have hcc8 : classCount K8 = 8 := by
        have hpart := nonloops_partition_by_classes K8
        have hall1 : ∀ F ∈ flatsOfRank K8 1, card F = 1 := by
          intro F hF
          have hFp := (mem_flatsOfRank K8 1 F).mp hF
          have hge1 := class_card_ge_one K8 hF
          by_cases h2 : 2 ≤ card F
          · exfalso
            obtain ⟨x, hx, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := F) (by rw [card_empty]; omega)
            have hcer := card_erase_of_true hx
            obtain ⟨y, hy, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase F x) (by rw [card_empty]; omega)
            have hyF := erase_sub F x y hy
            have hxy : x ≠ y := by unfold erase at hy; intro h; subst h; simp at hy
            let P2 := union (sing x) (sing y)
            have hP2_sub : sub P2 F := fun z hz => by
              unfold P2 union sing at hz
              exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by rw [of_decide_eq_true h]; exact hx)
                                                      (fun h => by rw [of_decide_eq_true h]; exact hyF)
            have hP2_c : card P2 = 2 := by
              have hu : P2 = ins x (sing y) := by apply subset_ext; intro z; simp [P2, union, ins, sing]
              rw [hu, card_ins_of_false (by unfold sing; simp [hxy]), card_sing]
            have hP2_dep : K8.isIndep P2 = false := by
              have hle := K8.rk_mono P2 F hP2_sub
              cases hi : K8.isIndep P2; rfl; exfalso; have := (isIndep_iff K8 P2).mp hi; omega
            have hge1' : 1 ≤ depCount K8 2 := by
              unfold depCount
              have aux : ∀ l : List (Subset 8), P2 ∈ l →
                  1 ≤ l.countP (fun X => decide (sub X (nonloops K8)) && !K8.isIndep X && decide (card X = 2)) := by
                intro l hml; induction l with
                | nil => exact absurd hml List.not_mem_nil
                | cons X r ih =>
                  rw [List.countP_cons]; rw [List.mem_cons] at hml
                  rcases hml with rfl | hr'
                  · simp [sub_trans hP2_sub hFp.1, hP2_dep, hP2_c]
                  · have := ih hr'; omega
              exact aux (allSubsets 8) (mem_allSubsets P2)
            omega
          · omega
        have aux : ∀ fs : List (Subset 8), (∀ F ∈ fs, card F = 1) → sumNat (fs.map card) = fs.length := by
          intro fs hfs; induction fs with
          | nil => rfl
          | cons F r ih =>
            simp only [List.map_cons, sumNat_cons, List.length_cons, hfs F List.mem_cons_self,
                       ih (fun G hG => hfs G (List.mem_cons_of_mem F hG))]; omega
        have hsum_eq := aux (flatsOfRank K8 1) hall1
        unfold classCount; omega
      have hg3_nn : 0 ≤ K8.gCoeff 3 := by
        rcases simple_rank4_sign K8 hK8_rk4 hK8_col hpfK with hok | ⟨_, _, L, hLm, hLc⟩
        · exact hok
        · exfalso
          have hLp := (mem_flatsOfRank K8 2 L).mp hLm
          have hle4 := hK8_rk2_le4 L (by omega)
          rw [hK8_nlc] at hLc; omega
      exact ⟨by omega, hg3_nn⟩
    · -- depCount K8 2 ≠ 0: pick a parallel pair p ≠ q in K8!
      have hex_par : ∃ p q : Fin 8, p ≠ q ∧ K8.rk (union (sing p) (sing q)) = 1 := by
        have hpos : 0 < depCount K8 2 := by omega
        unfold depCount at hpos
        have hex_sub : ∃ A ∈ allSubsets 8,
            (decide (sub A (nonloops K8)) && !K8.isIndep A && decide (card A = 2)) = true := by
          have aux : ∀ l : List (Subset 8), ∀ P : Subset 8 → Bool, 0 < l.countP P → ∃ x ∈ l, P x = true := by
            intro l P h; induction l with
            | nil => simp at h
            | cons a r ih =>
              rw [List.countP_cons] at h
              cases hPa : P a
              · simp only [hPa, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
                obtain ⟨x, hx, hPx⟩ := ih h; exact ⟨x, List.mem_cons_of_mem a hx, hPx⟩
              · exact ⟨a, List.mem_cons_self, hPa⟩
          exact aux (allSubsets 8) _ hpos
        obtain ⟨A, _, hAp⟩ := hex_sub
        have ⟨h12, hc⟩ := (Bool.and_eq_true _ _).mp hAp
        have ⟨_, hdep⟩ := (Bool.and_eq_true _ _).mp h12
        have hAc2 : card A = 2 := of_decide_eq_true hc
        obtain ⟨p, hp, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
        have hcer := card_erase_of_true hp
        obtain ⟨q, hq, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase A p) (by rw [card_empty]; omega)
        have hqA := erase_sub A p q hq
        have hpq : p ≠ q := by unfold erase at hq; intro h; subst h; simp at hq
        have hAeq : A = union (sing p) (sing q) := by
          have hsub : sub (union (sing p) (sing q)) A := fun z hz => by
            unfold union sing at hz
            exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by rw [of_decide_eq_true h]; exact hp)
                                                    (fun h => by rw [of_decide_eq_true h]; exact hqA)
          have hc2 : card (union (sing p) (sing q)) = 2 := by
            have hu : union (sing p) (sing q) = ins p (sing q) := by apply subset_ext; intro z; simp [union, ins, sing]
            rw [hu, card_ins_of_false (by unfold sing; simp [hpq]), card_sing]
          exact (eq_of_sub_of_card_eq hsub (by omega)).symm
        have hK8_rk1 : K8.rk (union (sing p) (sing q)) = 1 := by
          have hne2 : K8.rk A ≠ 2 := fun h2 => by
            have := (isIndep_iff K8 A).mpr (by omega); rw [eq_false_of_not_eq_true hdep] at this; exact Bool.noConfusion this
          have hle2 := K8.rk_le_card A
          have hge1 : 1 ≤ K8.rk A := by
            have := K8.rk_mono (sing p) A (fun z hz => by rw [of_decide_eq_true hz]; exact hp)
            have hp1 := (not_isLoop_iff_rk_one K8 p).mp ((mem_nonloops_iff K8 p).mp (by rw [hK8_nl]; rfl))
            omega
          rw [← hAeq]; omega
        exact ⟨p, q, hpq, hK8_rk1⟩
      obtain ⟨p, q, hpq, hpar⟩ := hex_par
      have hp2 := hpart2 p q hpq hpar
      have hcc_le : classCount (deleteElem K8 q) ≤ classCount K8 := by
        have heq_del : deleteElem K8 q = restrictSub K8 (erase fullSet q) := by
          apply finMatroid_ext; intro X; rw [deleteElem_rk, restrictSub_rk]; rfl
        rw [heq_del]; exact classCount_le_of_restrictSub K8 (erase fullSet q)
      have hq_nl : ¬ IsLoop K8 q := (mem_nonloops_iff K8 q).mp (by rw [hK8_nl]; rfl)
      have hdc := gCoeff_del_contract K8 hq_nl (hK8_col q) 3
      simp only [show 1 ≤ 3 by omega, ↓reduceIte] at hdc
      have hcon_rk3 : (contractElem K8 q).rank = 3 := by
        have := contractElem_rank_of_not_loop K8 hq_nl; omega
      have hcon_g2 := (rank3_coloopless_mac (contractElem K8 q) hcon_rk3 (coloopless_contractElem hK8_col q)).2.1
      change K8.gCoeff 3 = (deleteElem K8 q).gCoeff 3 + (contractElem K8 q).gCoeff 2 at hdc
      exact ⟨by omega, by omega⟩
  exact ⟨hK8_rk4, hK8_col, hK8_nl, hK8_part1.1, hK8_part1.2, hpart2⟩

/-- Helper: `pullback f M` and `restrictSub M (imgSubset f fullSet)` have identical `rank`, `fCoeff`,
    `hCoeff`, `gCoeff`, and `classCount`, for any injective `f : Fin m → Fin n` (`m ≥ 1`). -/
theorem stats_and_classes_pullback_restrictSub {m n : Nat} (hm : 0 < m)
    (M : FinMatroid n) (f : Fin m → Fin n) (hf_inj : ∀ i j : Fin m, f i = f j → i = j) :
    let P := pullback f M
    let R := restrictSub M (imgSubset f fullSet)
    P.rank = R.rank ∧ (∀ j, P.gCoeff j = R.gCoeff j) ∧ classCount P = classCount R := by
  intro P R
  let S0 := imgSubset f fullSet
  have hS0_iff : ∀ y : Fin n, S0 y = true ↔ ∃ i : Fin m, f i = y := by
    intro y; unfold S0 imgSubset fullSet; rw [List.any_eq_true]
    constructor
    · rintro ⟨i, _, hi⟩; exact ⟨i, of_decide_eq_true ((Bool.and_eq_true _ _).mp hi).2⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, List.mem_finRange i, by simp⟩
  let g : Fin n → Fin m := fun y =>
    match (List.finRange m).find? (fun i => decide (f i = y)) with
    | none => ⟨0, hm⟩
    | some i => i
  have hgf : ∀ i : Fin m, g (f i) = i := by
    intro i; unfold g
    cases hf : (List.finRange m).find? (fun j => decide (f j = f i)) with
    | none => exfalso; exact List.find?_eq_none.mp hf i (List.mem_finRange i) (by simp)
    | some j =>
      have hfs := List.find?_some hf
      exact hf_inj j i (of_decide_eq_true hfs)
  have hfg : ∀ y : Fin n, S0 y = true → f (g y) = y := by
    intro y hy
    obtain ⟨i, rfl⟩ := (hS0_iff y).mp hy
    rw [hgf i]
  have himg_sub : ∀ A : Subset m, sub (imgSubset f A) S0 := fun A y hy => by
    unfold imgSubset at hy; rw [List.any_eq_true] at hy
    obtain ⟨i, _, hi⟩ := hy; exact (hS0_iff y).mpr ⟨i, of_decide_eq_true ((Bool.and_eq_true _ _).mp hi).2⟩
  have hrk_eq : ∀ A : Subset m, P.rk A = R.rk (imgSubset f A) := by
    intro A; change M.rk (imgSubset f A) = M.rk (inter (imgSubset f A) S0)
    congr 1; apply subset_ext; intro y; unfold inter
    cases hy : imgSubset f A y; rfl; simp [himg_sub A y hy]
  have hnl_R_sub : sub (nonloops R) S0 := fun y hy => by
    have hnl := (mem_nonloops_iff R y).mp hy
    unfold IsLoop R at hnl; rw [restrictSub_rk] at hnl
    cases hSy : S0 y
    · exfalso
      have hi : inter (sing y) S0 = emptySet := by
        apply subset_ext; intro z; unfold inter sing emptySet
        by_cases h : z = y
        · subst h; simp [hSy]
        · simp [h]
      rw [hi, rk_empty] at hnl; exact hnl rfl
    · rfl
  have hnl_f : ∀ i : Fin m, nonloops P i = true → nonloops R (f i) = true := by
    intro i hi
    have hnl := (mem_nonloops_iff P i).mp hi
    rw [mem_nonloops_iff]; unfold IsLoop at hnl ⊢; unfold P at hnl; unfold R
    rw [pullback_rk_sing] at hnl; rw [restrictSub_rk]
    have hi1 : inter (sing (f i)) S0 = sing (f i) := by
      apply subset_ext; intro z; unfold inter sing
      by_cases h : z = f i
      · subst h; simp [(hS0_iff (f i)).mpr ⟨i, rfl⟩]
      · simp [h]
    rw [hi1]; exact hnl
  have hnl_g : ∀ y : Fin n, nonloops R y = true → nonloops P (g y) = true := by
    intro y hy
    have hSy := hnl_R_sub y hy
    have hnl := (mem_nonloops_iff R y).mp hy
    rw [mem_nonloops_iff]; unfold IsLoop at hnl ⊢; unfold R at hnl; unfold P
    rw [pullback_rk_sing, hfg y hSy]; rw [restrictSub_rk] at hnl
    have hi1 : inter (sing y) S0 = sing y := by
      apply subset_ext; intro z; unfold inter sing
      by_cases h : z = y
      · subst h; simp [hSy]
      · simp [h]
    rw [hi1] at hnl; exact hnl
  have hstats := stats_eq_of_nonloop_bij P R f g
    (fun i hi => ⟨hnl_f i hi, hgf i⟩)
    (fun y hy => ⟨hnl_g y hy, hfg y (hnl_R_sub y hy)⟩)
    (fun A _ => (hrk_eq A).symm)
  -- Also classCount P = classCount R via F ↦ imgSubset f F and G ↦ fun i => G (f i)!
  have hcc : classCount P = classCount R := by
    unfold classCount
    let pull : Subset n → Subset m := fun G i => G (f i)
    have hpull_img : ∀ A : Subset m, pull (imgSubset f A) = A := by
      intro A; apply subset_ext; intro i; unfold pull imgSubset
      cases hAi : A i
      · cases hex : (List.finRange m).any (fun x => A x && decide (f x = f i))
        · rfl
        · exfalso; rw [List.any_eq_true] at hex; obtain ⟨x, _, hxc⟩ := hex
          have ⟨hAx, hfx⟩ := (Bool.and_eq_true _ _).mp hxc
          have := hf_inj x i (of_decide_eq_true hfx); subst this; rw [hAi] at hAx; exact Bool.noConfusion hAx
      · rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp [hAi]⟩
    have himg_pull : ∀ G : Subset n, sub G S0 → imgSubset f (pull G) = G := by
      intro G hG; apply subset_ext; intro y; unfold imgSubset pull
      cases hGy : G y
      · cases hex : (List.finRange m).any (fun x => G (f x) && decide (f x = y))
        · rfl
        · exfalso; rw [List.any_eq_true] at hex; obtain ⟨x, _, hxc⟩ := hex
          have ⟨hGx, hfx⟩ := (Bool.and_eq_true _ _).mp hxc
          rw [of_decide_eq_true hfx] at hGx; rw [hGy] at hGx; exact Bool.noConfusion hGx
      · rw [List.any_eq_true]; obtain ⟨i, hi⟩ := (hS0_iff y).mp (hG y hGy)
        exact ⟨i, List.mem_finRange i, by simp [hi, hGy]⟩
    have himg_ins : ∀ (i : Fin m) (A : Subset m), imgSubset f (ins i A) = ins (f i) (imgSubset f A) := by
      intro i A; apply subset_ext; intro y; unfold imgSubset ins
      by_cases hy : y = f i
      · subst hy; simp only [decide_true, Bool.true_or]; rw [List.any_eq_true]; exact ⟨i, List.mem_finRange i, by simp⟩
      · simp only [decide_eq_false hy, Bool.false_or]
        cases h1 : (List.finRange m).any (fun x => A x && decide (f x = y))
        · cases h2 : (List.finRange m).any (fun x => (decide (x = i) || A x) && decide (f x = y))
          · rfl
          · exfalso; rw [List.any_eq_true] at h2; obtain ⟨x, _, hxc⟩ := h2
            have ⟨hxa, hfx⟩ := (Bool.and_eq_true _ _).mp hxc
            rcases (Bool.or_eq_true _ _).mp hxa with hxi | hAx
            · rw [of_decide_eq_true hxi] at hfx; exact hy (of_decide_eq_true hfx).symm
            · have ht : (List.finRange m).any (fun x => A x && decide (f x = y)) = true := by
                rw [List.any_eq_true]; exact ⟨x, List.mem_finRange x, by simp [hAx, hfx]⟩
              rw [h1] at ht; exact Bool.noConfusion ht
        · rw [List.any_eq_true] at h1 ⊢; obtain ⟨x, _, hxc⟩ := h1
          have ⟨hAx, hfx⟩ := (Bool.and_eq_true _ _).mp hxc
          exact ⟨x, List.mem_finRange x, by simp [hAx, hfx]⟩
    apply length_eq_of_nodup_bij (flatsOfRank_nodup P 1) (flatsOfRank_nodup R 1) (imgSubset f) pull
    · intro F hF
      have hFp := (mem_flatsOfRank P 1 F).mp hF
      rw [mem_flatsOfRank]
      refine ⟨fun y hy => by
        unfold imgSubset at hy; rw [List.any_eq_true] at hy
        obtain ⟨i, _, hi⟩ := hy; have ⟨hFi, hfi⟩ := (Bool.and_eq_true _ _).mp hi
        rw [← of_decide_eq_true hfi]; exact hnl_f i (hFp.1 i hFi),
        by rw [← hrk_eq F]; exact hFp.2.1, ?_⟩
      apply subset_ext; intro y; unfold inter
      cases hSy : S0 y
      · have hnlF : nonloops R y = false := by
          cases h : nonloops R y; rfl; exfalso; have := hnl_R_sub y h; rw [hSy] at this; exact Bool.noConfusion this
        have himgF : imgSubset f F y = false := by
          cases h : imgSubset f F y; rfl; exfalso; have := himg_sub F y h; rw [hSy] at this; exact Bool.noConfusion this
        simp [hnlF, himgF]
      · obtain ⟨i, rfl⟩ := (hS0_iff y).mp hSy
        have hcl_eq : cl R (imgSubset f F) (f i) = cl P F i := by
          unfold cl; rw [← himg_ins i F, ← hrk_eq (ins i F), ← hrk_eq F]
        have hnl_eq : nonloops R (f i) = nonloops P i := by
          cases h1 : nonloops P i
          · cases h2 : nonloops R (f i); rfl; exfalso
            have := hnl_g (f i) h2; rw [hgf i, h1] at this; exact Bool.noConfusion this
          · exact hnl_f i h1
        have himg_i : imgSubset f F (f i) = F i := by
          have := congrFun (hpull_img F) i; exact this
        rw [hcl_eq, hnl_eq, himg_i]
        exact congrFun hFp.2.2 i
    · intro G hG
      have hGp := (mem_flatsOfRank R 1 G).mp hG
      have hG_S0 : sub G S0 := sub_trans hGp.1 hnl_R_sub
      have hG_img : imgSubset f (pull G) = G := himg_pull G hG_S0
      rw [mem_flatsOfRank]
      refine ⟨fun i hi => by
        have h1 := hnl_g (f i) (hGp.1 (f i) hi); rw [hgf i] at h1; exact h1,
        by rw [hrk_eq (pull G), hG_img]; exact hGp.2.1, ?_⟩
      apply subset_ext; intro i; unfold inter
      have hcl_eq : cl P (pull G) i = cl R G (f i) := by
        unfold cl; rw [hrk_eq (ins i (pull G)), hrk_eq (pull G), himg_ins i (pull G), hG_img]
      have hnl_eq : nonloops P i = nonloops R (f i) := by
        cases h1 : nonloops P i
        · cases h2 : nonloops R (f i); rfl; exfalso
          have := hnl_g (f i) h2; rw [hgf i, h1] at this; exact Bool.noConfusion this
        · exact (hnl_f i h1).symm
      rw [hcl_eq, hnl_eq]
      exact congrFun hGp.2.2 (f i)
    · intro F _; exact hpull_img F
    · intro G hG; exact himg_pull G (sub_trans ((mem_flatsOfRank R 1 G).mp hG).1 hnl_R_sub)
  exact ⟨hstats.1, hstats.2.2.2, hcc⟩

/-- **Proposition 7.3 (Parts 1 & 2 with full persistence)**:
    For `T` parallel-free on nonloops of rank 5, `f : Fin 8 → Fin n` embedding `R_8`,
    and `e ∉ im(f)` a nonloop of `T`, put `Nset := imgSubset f fullSet` and `Te := contractElem T e`:
    1. Every rank-4 spanning extension `U` of `restrictSub Te Nset` has `5 ≤ classCount U` and `0 ≤ U.gCoeff 3`.
    2. If `p ≠ q` in `Fin 8` are parallel in `pullback f Te`, then every rank-4 spanning extension `U`
       of `restrictSub (deleteElem Te (f q)) (erase Nset (f q))` has `5 ≤ classCount U` and `0 ≤ U.gCoeff 3`. -/
theorem r8_core_sign_cert {n : Nat} (T : FinMatroid n) (hr : T.rank = 5) (hpf : depCount T 2 = 0)
    (f : Fin 8 → Fin n) (hf_inj : ∀ i j : Fin 8, f i = f j → i = j) (hf_pb : pullback f T = R8Matroid)
    (e : Fin n) (he_nl : ¬ IsLoop T e) (he_out : ∀ i : Fin 8, f i ≠ e) :
    let Nset := imgSubset f fullSet
    let Te := contractElem T e
    (∀ U : FinMatroid n, U.rank = 4 → restrictSub U Nset = restrictSub Te Nset →
      5 ≤ classCount U ∧ 0 ≤ U.gCoeff 3) ∧
    (∀ p q : Fin 8, p ≠ q → (pullback f Te).rk (union (sing p) (sing q)) = 1 →
      ∀ U : FinMatroid n, U.rank = 4 →
        restrictSub U (erase Nset (f q)) = restrictSub (deleteElem Te (f q)) (erase Nset (f q)) →
        5 ≤ classCount U ∧ 0 ≤ U.gCoeff 3) := by
  intro Nset Te
  have hcert := r8_core_fin8_cert T hr hpf f hf_inj hf_pb e he_nl he_out
  let K8 := pullback f Te
  have hK8_rk4 : K8.rank = 4 := hcert.1
  have hK8_col : IsColoopless K8 := hcert.2.1
  have hK8_nl : nonloops K8 = fullSet := hcert.2.2.1
  have hK8_cc5 : 5 ≤ classCount K8 := hcert.2.2.2.1
  have hK8_g3 : 0 ≤ K8.gCoeff 3 := hcert.2.2.2.2.1
  have hK8_p2 := hcert.2.2.2.2.2
  have hNset_iff : ∀ y : Fin n, Nset y = true ↔ ∃ i : Fin 8, f i = y := by
    intro y; unfold Nset imgSubset fullSet; rw [List.any_eq_true]
    constructor
    · rintro ⟨i, _, hi⟩; exact ⟨i, of_decide_eq_true ((Bool.and_eq_true _ _).mp hi).2⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, List.mem_finRange i, by simp⟩
  have himg_erase : ∀ (q : Fin 8) (A : Subset 8), imgSubset f (erase A q) = erase (imgSubset f A) (f q) := by
    intro q A; apply subset_ext; intro y; unfold imgSubset erase
    by_cases hy : y = f q
    · subst hy; simp only [decide_true, Bool.not_true, Bool.and_false]
      rw [List.any_eq_false]; intro i _
      by_cases hi : i = q
      · subst hi; simp
      · have hne : f i ≠ f q := fun h => hi (hf_inj i q h)
        simp [hne]
    · simp only [decide_eq_false hy, Bool.not_false, Bool.and_true]
      cases h1 : (List.finRange 8).any (fun x => A x && decide (f x = y))
      · cases h2 : (List.finRange 8).any (fun x => (A x && !decide (x = q)) && decide (f x = y))
        · rfl
        · exfalso; rw [List.any_eq_true] at h2; obtain ⟨x, _, hxc⟩ := h2
          have ⟨h12, hfx⟩ := (Bool.and_eq_true _ _).mp hxc
          have ⟨hAx, _⟩ := (Bool.and_eq_true _ _).mp h12
          have ht : (List.finRange 8).any (fun x => A x && decide (f x = y)) = true := by
            rw [List.any_eq_true]; exact ⟨x, List.mem_finRange x, by simp [hAx, hfx]⟩
          rw [h1] at ht; exact Bool.noConfusion ht
      · rw [List.any_eq_true] at h1 ⊢; obtain ⟨x, _, hxc⟩ := h1
        have ⟨hAx, hfx⟩ := (Bool.and_eq_true _ _).mp hxc
        have hxq : x ≠ q := fun h => by subst h; exact hy (of_decide_eq_true hfx).symm
        exact ⟨x, List.mem_finRange x, by simp [hAx, hxq, hfx]⟩
  -- Part 1:
  have hpart1 : ∀ U : FinMatroid n, U.rank = 4 → restrictSub U Nset = restrictSub Te Nset →
      5 ≤ classCount U ∧ 0 ≤ U.gCoeff 3 := by
    intro U hUr hUeq
    have hst := stats_and_classes_pullback_restrictSub (by decide) Te f hf_inj
    have hccU : 5 ≤ classCount U := by
      have h1 := classCount_le_of_restrictSub U Nset
      rw [hUeq, ← hst.2.2] at h1; exact Nat.le_trans hK8_cc5 h1
    have hUN_rk : U.rk Nset = 4 := by
      have h1 : (restrictSub U Nset).rank = 4 := by
        rw [hUeq, ← hst.1]; exact hK8_rk4
      change U.rk (inter fullSet Nset) = 4 at h1
      have hi : inter fullSet Nset = Nset := by apply subset_ext; intro z; simp [inter, fullSet]
      rw [hi] at h1; exact h1
    have hUN_col : IsColoopless (restrictSub U Nset) := by
      rw [hUeq]; intro x hxcol; unfold IsColoop at hxcol
      have hRrk : (restrictSub Te Nset).rank = 4 := by rw [← hst.1]; exact hK8_rk4
      rw [hRrk] at hxcol
      cases hNx : Nset x
      · have hi : inter (erase fullSet x) Nset = Nset := by
          apply subset_ext; intro z; unfold inter erase fullSet
          by_cases hzx : z = x
          · subst hzx; simp [hNx]
          · simp [hzx]
        change Te.rk (inter (erase fullSet x) Nset) < 4 at hxcol
        rw [hi] at hxcol
        have h4 : Te.rk Nset = 4 := by
          have hr1 : (restrictSub Te Nset).rank = 4 := hRrk
          change Te.rk (inter fullSet Nset) = 4 at hr1
          have hi0 : inter fullSet Nset = Nset := by apply subset_ext; intro z; simp [inter, fullSet]
          rw [hi0] at hr1; exact hr1
        omega
      · obtain ⟨i, rfl⟩ := (hNset_iff x).mp hNx
        have hi : inter (erase fullSet (f i)) Nset = imgSubset f (erase fullSet i) := by
          rw [himg_erase]; apply subset_ext; intro z
          show ((true && !decide (z = f i)) && Nset z) = (Nset z && !decide (z = f i))
          cases Nset z <;> cases decide (z = f i) <;> rfl
        change Te.rk (inter (erase fullSet (f i)) Nset) < 4 at hxcol
        rw [hi] at hxcol
        have hK8_4 : K8.rk (erase fullSet i) = 4 := by
          have hnc := hK8_col i; unfold IsColoop at hnc
          have hle := rk_le_rank K8 (erase fullSet i); omega
        change Te.rk (imgSubset f (erase fullSet i)) = 4 at hK8_4; omega
    have hge := rank4_g3_ge_of_spanning_sub U hUr Nset hUN_rk hUN_col
    rw [hUeq, ← hst.2.1 3] at hge
    exact ⟨hccU, Int.le_trans hK8_g3 hge⟩
  -- Part 2:
  have hpart2 : ∀ p q : Fin 8, p ≠ q → K8.rk (union (sing p) (sing q)) = 1 →
      ∀ U : FinMatroid n, U.rank = 4 →
        restrictSub U (erase Nset (f q)) = restrictSub (deleteElem Te (f q)) (erase Nset (f q)) →
        5 ≤ classCount U ∧ 0 ≤ U.gCoeff 3 := by
    intro p q hpq hpar U hUr hUeq
    obtain ⟨hM_rk4, hM_cc5, hM_g3, hM_col_uniq, hM_col_p⟩ := hK8_p2 p q hpq hpar
    let M := deleteElem K8 q
    let S7 := erase Nset (f q)
    -- Relate M = deleteElem K8 q to restrictSub (deleteElem Te (f q)) S7 via pullback f (deleteElem Te (f q))!
    have hM_eq_pb : M = pullback f (deleteElem Te (f q)) := by
      apply finMatroid_ext; intro A
      change K8.rk (erase A q) = (deleteElem Te (f q)).rk (imgSubset f A)
      rw [deleteElem_rk]; change Te.rk (imgSubset f (erase A q)) = Te.rk (erase (imgSubset f A) (f q))
      rw [himg_erase]
    have hR7_eq : restrictSub (deleteElem Te (f q)) Nset = restrictSub (deleteElem Te (f q)) S7 := by
      apply finMatroid_ext; intro X; rw [restrictSub_rk, restrictSub_rk, deleteElem_rk, deleteElem_rk]
      congr 1; apply subset_ext; intro z
      show ((X z && Nset z) && !decide (z = f q)) = ((X z && (Nset z && !decide (z = f q))) && !decide (z = f q))
      cases X z <;> cases Nset z <;> cases decide (z = f q) <;> rfl
    have hst7 := stats_and_classes_pullback_restrictSub (by decide) (deleteElem Te (f q)) f hf_inj
    rw [← hM_eq_pb, hR7_eq] at hst7
    have hccU : 5 ≤ classCount U := by
      have h1 := classCount_le_of_restrictSub U S7
      rw [hUeq, ← hst7.2.2] at h1; exact Nat.le_trans hM_cc5 h1
    have hUS7_rk : U.rk S7 = 4 := by
      have h1 : (restrictSub U S7).rank = 4 := by rw [hUeq, ← hst7.1]; exact hM_rk4
      change U.rk (inter fullSet S7) = 4 at h1
      have hi : inter fullSet S7 = S7 := by apply subset_ext; intro z; simp [inter, fullSet]
      rw [hi] at h1; exact h1
    -- Helper: for any x ≠ f p, U.rk (erase S7 x) = 4!
    have hS7_er_rk4 : ∀ x : Fin n, x ≠ f p → U.rk (erase S7 x) = 4 := by
      intro x hxp
      have h1 : U.rk (erase S7 x) = (restrictSub (deleteElem Te (f q)) S7).rk (erase fullSet x) := by
        rw [← hUeq, restrictSub_rk]; congr 1; apply subset_ext; intro z
        show (S7 z && !decide (z = x)) = ((true && !decide (z = x)) && S7 z)
        cases S7 z <;> cases decide (z = x) <;> rfl
      rw [h1, ← hR7_eq, restrictSub_rk, deleteElem_rk]
      cases hNx : Nset x
      · have hi : erase (inter (erase fullSet x) Nset) (f q) = S7 := by
          apply subset_ext; intro z
          show (((true && !decide (z = x)) && Nset z) && !decide (z = f q)) = (Nset z && !decide (z = f q))
          by_cases hzx : z = x
          · subst hzx; simp [hNx]
          · simp [hzx]
        rw [hi]
        have h4 : Te.rk S7 = 4 := by
          have : (restrictSub (deleteElem Te (f q)) S7).rank = 4 := by rw [← hst7.1]; exact hM_rk4
          change Te.rk (erase (inter fullSet S7) (f q)) = 4 at this
          have hi2 : erase (inter fullSet S7) (f q) = S7 := by
            apply subset_ext; intro z; unfold S7 erase inter fullSet; dsimp only; cases Nset z <;> cases decide (z = f q) <;> rfl
          rw [hi2] at this; exact this
        exact h4
      · obtain ⟨i, rfl⟩ := (hNset_iff x).mp hNx
        have hip : i ≠ p := fun h => hxp (by rw [h])
        have hnc : ¬ IsColoop M i := fun hcol => hip (hM_col_uniq i hcol)
        unfold IsColoop at hnc; rw [hM_rk4] at hnc
        have hle := rk_le_rank M (erase fullSet i); rw [hM_rk4] at hle
        have hM4 : M.rk (erase fullSet i) = 4 := by omega
        change Te.rk (imgSubset f (erase (erase fullSet i) q)) = 4 at hM4
        rw [himg_erase, himg_erase] at hM4
        have hi : erase (inter (erase fullSet (f i)) Nset) (f q) = erase (erase Nset (f i)) (f q) := by
          apply subset_ext; intro z; unfold erase inter fullSet Nset; dsimp only; cases imgSubset f fullSet z <;> cases decide (z = f i) <;> cases decide (z = f q) <;> rfl
        rw [hi]; exact hM4
    -- Check whether M has coloop p!
    by_cases hpcol : IsColoop M p
    · -- {p, q} = {0, 1}, and CogirthGe M6 3 where M6 := restrictSub K8 (erase (erase fullSet p) q)!
      have ⟨_, hM6_cog⟩ := hM_col_p hpcol
      -- Induct on number of extra nonloops of U outside S7!
      have hind : ∀ k (W : FinMatroid n), W.rank = 4 →
          restrictSub W S7 = restrictSub (deleteElem Te (f q)) S7 →
          card (sdiff (nonloops W) S7) ≤ k → 0 ≤ W.gCoeff 3 := by
        intro k
        induction k with
        | zero =>
          intro W hWr hWeq hk0
          have hsub_nl : sub (nonloops W) S7 := by
            intro z hz
            have he := card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk0)
            have h0 := congrFun he z; unfold sdiff emptySet at h0
            cases hSz : S7 z
            · simp [hz, hSz] at h0
            · rfl
          have hW_eq_R : W = restrictSub W S7 := by
            apply finMatroid_ext; intro X; rw [restrictSub_rk]
            rw [rk_eq_rk_inter_nonloops W X, rk_eq_rk_inter_nonloops W (inter X S7)]
            congr 1; apply subset_ext; intro z; unfold inter
            cases hXz : X z
            · rfl
            · cases hnz : nonloops W z
              · simp
              · simp [hsub_nl z hnz]
          rw [hW_eq_R, hWeq, ← hst7.2.1 3]; exact hM_g3
        | succ k ih =>
          intro W hWr hWeq hk
          by_cases h0 : card (sdiff (nonloops W) S7) = 0
          · exact ih W hWr hWeq (by omega)
          · obtain ⟨y, hy, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := sdiff (nonloops W) S7)
              (by rw [card_empty]; omega)
            unfold sdiff at hy
            have ⟨hynl_b, hy_not_S7_b⟩ := (Bool.and_eq_true _ _).mp hy
            have hynl : ¬ IsLoop W y := (mem_nonloops_iff W y).mp hynl_b
            have hyS7 : S7 y = false := eq_false_of_not_eq_true hy_not_S7_b
            let W' := deleteElem W y
            have hW'_eq : restrictSub W' S7 = restrictSub (deleteElem Te (f q)) S7 := by
              rw [← hWeq]; apply finMatroid_ext; intro X; rw [restrictSub_rk, restrictSub_rk, deleteElem_rk]
              congr 1; apply subset_ext; intro z; unfold erase inter
              by_cases hzy : z = y
              · subst hzy; simp [hyS7]
              · simp [hzy]
            have hWS7_rk : W.rk S7 = 4 := by
              have h1 : (restrictSub W S7).rank = 4 := by rw [hWeq, ← hst7.1]; exact hM_rk4
              change W.rk (inter fullSet S7) = 4 at h1
              have hi : inter fullSet S7 = S7 := by apply subset_ext; intro z; simp [inter, fullSet]
              rw [hi] at h1; exact h1
            have hync : ¬ IsColoop W y := by
              intro hyc; unfold IsColoop at hyc; rw [hWr] at hyc
              have hsub : sub S7 (erase fullSet y) := fun z hz => by
                unfold erase fullSet; have hne : z ≠ y := fun h => by subst h; rw [hyS7] at hz; exact Bool.noConfusion hz
                simp [hne]
              have hle := W.rk_mono S7 (erase fullSet y) hsub; omega
            have hW'_rk : W'.rank = 4 := by rw [deleteElem_rank_of_not_coloop W hync, hWr]
            have hW'_nl : nonloops W' = erase (nonloops W) y := by
              apply subset_ext; intro z; unfold nonloops W' erase
              by_cases hzy : z = y
              · subst hzy; rw [deleteElem_rk]
                have her : erase (sing z) z = emptySet := by
                  apply subset_ext; intro w; unfold erase sing emptySet; by_cases h : w = z <;> simp [h]
                rw [her, rk_empty]; simp
              · rw [deleteElem_rk]
                have her : erase (sing z) y = sing z := by
                  apply subset_ext; intro w; unfold erase sing
                  by_cases h : w = z
                  · subst h; simp [hzy]
                  · simp [h]
                rw [her]; simp [hzy]
            have hcard_drop : card (sdiff (nonloops W') S7) + 1 = card (sdiff (nonloops W) S7) := by
              have heq : sdiff (nonloops W') S7 = erase (sdiff (nonloops W) S7) y := by
                apply subset_ext; intro z; rw [hW'_nl]; unfold sdiff erase; dsimp only
                cases nonloops W z <;> cases S7 z <;> cases decide (z = y) <;> rfl
              rw [heq]; exact card_erase_of_true (by unfold sdiff; simp [hynl_b, hyS7])
            have hW'_g3 : 0 ≤ W'.gCoeff 3 := ih W' hW'_rk hW'_eq (by omega)
            -- Check whether f p is a coloop of W!
            by_cases hfp_col : IsColoop W (f p)
            · -- f p is a coloop of W (and hence of W' too, since W' = W \ y and y ≠ f p)!
              have hyp : y ≠ f p := by
                intro h; subst h
                have hfp_S7 : S7 (f p) = true := by
                  have hne_pq : f p ≠ f q := fun h => hpq (hf_inj p q h)
                  unfold S7 erase; simp [(hNset_iff (f p)).mpr ⟨p, rfl⟩, hne_pq]
                rw [hyS7] at hfp_S7; exact Bool.noConfusion hfp_S7
              have hfp_col' : IsColoop W' (f p) := by
                unfold IsColoop at hfp_col ⊢; rw [hWr] at hfp_col; rw [hW'_rk]
                have hle := W.rk_mono (erase (erase fullSet (f p)) y) (erase fullSet (f p)) (erase_sub _ y)
                change W.rk (erase (erase fullSet (f p)) y) < 4; omega
              let W3 := deleteElem W (f p)
              let W3' := deleteElem W' (f p)
              have hW3'_eq : W3' = deleteElem W3 y := by
                apply finMatroid_ext; intro X; unfold W3' W3 W'
                rw [deleteElem_rk, deleteElem_rk, deleteElem_rk, deleteElem_rk]
                congr 1; apply subset_ext; intro z; unfold erase; cases X z <;> cases decide (z = f p) <;> cases decide (z = y) <;> rfl
              have hW_g3_eq : W.gCoeff 3 = W3.gCoeff 3 := (gCoeff_deleteElem_of_coloop W hfp_col 3).symm
              have hW'_g3_eq : W'.gCoeff 3 = W3'.gCoeff 3 := (gCoeff_deleteElem_of_coloop W' hfp_col' 3).symm
              have hW3_rk : W3.rank = 3 := by
                have := deleteElem_rank_of_coloop W hfp_col
                change W3.rank + 1 = W.rank at this; omega
              -- Prove CogirthGe W3 3 from hM6_cog!
              have hW3_cog3 : CogirthGe W3 3 := by
                intro S hSc
                have hle3 := rk_le_rank W3 (compl S); rw [hW3_rk] at hle3
                by_cases hlt : W3.rk (compl S) < 3
                · exfalso
                  -- Pull back S to Fin 8 via S8 i := S (f i)
                  let S8 : Subset 8 := fun i => S (f i)
                  have hS8_card : card S8 < 3 := by
                    have hle_c : card S8 ≤ card S := by
                      unfold card; rw [countP_eq_length_filter, countP_eq_length_filter]
                      have hnd_img := nodup_map_of_inj_on (nodup_filter (List.nodup_finRange 8) S8)
                        (fun i _ j _ h => hf_inj i j h)
                      have hle' := length_le_of_nodup_subset hnd_img (fun z hz => by
                        rw [List.mem_map] at hz; obtain ⟨i, hi, rfl⟩ := hz
                        exact List.mem_filter.mpr ⟨List.mem_finRange (f i), (List.mem_filter.mp hi).2⟩)
                      rw [List.length_map] at hle'; exact hle'
                    omega
                  have hM6_full := hM6_cog S8 hS8_card
                  let M6set := erase (erase fullSet p) q
                  have hM6_rk3 : (restrictSub K8 M6set).rank = 3 := by
                    have hi : inter fullSet M6set = M6set := by apply subset_ext; intro z; simp [inter, fullSet]
                    change K8.rk (inter fullSet M6set) = 3; rw [hi]
                    have hM3 : M.rk (erase fullSet p) = 3 := by
                      have h1 := deleteElem_rank_of_coloop M hpcol; rw [hM_rk4] at h1; exact Nat.succ.inj h1
                    exact hM3
                  rw [hM6_rk3] at hM6_full
                  -- Show (restrictSub K8 M6set).rk (compl S8) ≤ W3.rk (compl S) < 3!
                  have hle_W3 : (restrictSub K8 M6set).rk (compl S8) ≤ W3.rk (compl S) := by
                    change K8.rk (inter (compl S8) M6set) ≤ W.rk (erase (compl S) (f p))
                    have hsub_S7 : sub (imgSubset f (inter (compl S8) M6set)) S7 := fun z hz => by
                      unfold imgSubset at hz; rw [List.any_eq_true] at hz
                      obtain ⟨i, _, hi⟩ := hz; have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hi
                      have hM6i := ((Bool.and_eq_true _ _).mp h1).2
                      unfold M6set erase fullSet at hM6i
                      have hiq : i ≠ q := of_decide_eq_false (eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp hM6i).2)
                      have hne_iq : f i ≠ f q := fun h => hiq (hf_inj i q h)
                      rw [← of_decide_eq_true h2]
                      unfold S7 erase; simp [(hNset_iff (f i)).mpr ⟨i, rfl⟩, hne_iq]
                    have heq_rk : K8.rk (inter (compl S8) M6set) = W.rk (imgSubset f (inter (compl S8) M6set)) := by
                      have h1 : (restrictSub W S7).rk (imgSubset f (inter (compl S8) M6set)) =
                          (restrictSub (deleteElem Te (f q)) S7).rk (imgSubset f (inter (compl S8) M6set)) := by
                        rw [hWeq]
                      rw [restrictSub_rk, restrictSub_rk, deleteElem_rk] at h1
                      have hi1 : inter (imgSubset f (inter (compl S8) M6set)) S7 = imgSubset f (inter (compl S8) M6set) := by
                        apply subset_ext; intro z
                        show (imgSubset f (inter (compl S8) M6set) z && S7 z) = imgSubset f (inter (compl S8) M6set) z
                        cases h : imgSubset f (inter (compl S8) M6set) z
                        · rfl
                        · simp [hsub_S7 z h]
                      have hi2 : erase (imgSubset f (inter (compl S8) M6set)) (f q) = imgSubset f (inter (compl S8) M6set) := by
                        apply subset_ext; intro z; unfold erase
                        by_cases hzq : z = f q
                        · subst hzq; simp; cases h : imgSubset f (inter (compl S8) M6set) (f q); rfl; exfalso
                          have := hsub_S7 (f q) h; unfold S7 erase at this; simp at this
                        · simp [hzq]
                      rw [hi1, hi2] at h1; exact h1.symm
                    rw [heq_rk]
                    apply W.rk_mono; intro z hz
                    unfold imgSubset at hz; rw [List.any_eq_true] at hz
                    obtain ⟨i, _, hi⟩ := hz; have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hi
                    have ⟨hSc8, hM6i⟩ := (Bool.and_eq_true _ _).mp h1
                    have hSi : S (f i) = false := eq_false_of_not_eq_true hSc8
                    unfold M6set erase fullSet at hM6i
                    have hip : i ≠ p := of_decide_eq_false (eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hM6i).1).2)
                    have hne_ip : f i ≠ f p := fun h => hip (hf_inj i p h)
                    rw [← of_decide_eq_true h2]
                    unfold erase compl; simp [hSi, hne_ip]
                  change (restrictSub K8 M6set).rk (compl S8) = 3 at hM6_full
                  omega
                · change W3.rk (compl S) = W3.rank; rw [hW3_rk]; omega
              have hW3_col : IsColoopless W3 := (cogirthGe_two_iff_coloopless W3).mp (cogirthGe_mono (by omega) hW3_cog3)
              have hy_nl3 : ¬ IsLoop W3 y := by
                unfold IsLoop W3; rw [deleteElem_rk]
                have her : erase (sing y) (f p) = sing y := by
                  apply subset_ext; intro z; unfold erase sing
                  by_cases h : z = y
                  · subst h; simp [hyp]
                  · simp [h]
                rw [her]; exact hynl
              have hdc3 := gCoeff_del_contract W3 hy_nl3 (hW3_col y) 3
              simp only [show 1 ≤ 3 by omega, ↓reduceIte] at hdc3
              rw [← hW3'_eq] at hdc3
              have hcon_rk2 : (contractElem W3 y).rank = 2 := by
                have := contractElem_rank_of_not_loop W3 hy_nl3; omega
              have hcon_g2 : 0 ≤ (contractElem W3 y).gCoeff 2 :=
                gCoeff_nonneg_of_cogirth (contractElem W3 y) (by omega) (by omega) (by omega)
                  (cogirthGe_contractElem hW3_cog3 y)
              change W3.gCoeff 3 = W3'.gCoeff 3 + (contractElem W3 y).gCoeff 2 at hdc3
              omega
            · -- f p is NOT a coloop of W, AND every x ≠ f p already has W.rk (erase S7 x) = 4, so W IS coloopless!
              have hW_col : IsColoopless W := by
                intro x hxcol
                by_cases hxp : x = f p
                · subst hxp; exact hfp_col hxcol
                · unfold IsColoop at hxcol; rw [hWr] at hxcol
                  have h4 : W.rk (erase S7 x) = 4 := by
                    have h1 : (restrictSub W S7).rk (erase fullSet x) = (restrictSub U S7).rk (erase fullSet x) := by
                      rw [hWeq, hUeq]
                    rw [restrictSub_rk, restrictSub_rk] at h1
                    have hi : inter (erase fullSet x) S7 = erase S7 x := by
                      apply subset_ext; intro z; unfold inter erase fullSet; cases S7 z <;> cases decide (z = x) <;> rfl
                    rw [hi] at h1; rw [h1]; exact hS7_er_rk4 x hxp
                  have hle := W.rk_mono (erase S7 x) (erase fullSet x) (fun z hz => by
                    unfold erase at hz; unfold erase fullSet; simp [((Bool.and_eq_true _ _).mp hz).2])
                  omega
              have hdc := gCoeff_del_contract W hynl (hW_col y) 3
              simp only [show 1 ≤ 3 by omega, ↓reduceIte] at hdc
              have hcon_rk3 : (contractElem W y).rank = 3 := by
                have := contractElem_rank_of_not_loop W hynl; omega
              have hcon_g2 := (rank3_coloopless_mac (contractElem W y) hcon_rk3 (coloopless_contractElem hW_col y)).2.1
              change W.gCoeff 3 = W'.gCoeff 3 + (contractElem W y).gCoeff 2 at hdc
              omega
      exact ⟨hccU, hind (card (sdiff (nonloops U) S7)) U hUr hUeq (Nat.le_refl _)⟩
    · -- M is coloopless! Then restrictSub U S7 is coloopless of rank 4 → rank4_g3_ge_of_spanning_sub!
      have hUS7_col : IsColoopless (restrictSub U S7) := by
        intro x hxcol
        have hS7_4 : U.rk (erase S7 x) = 4 := by
          by_cases hxp : x = f p
          · subst hxp
            have hM4 : M.rk (erase fullSet p) = 4 := by
              unfold IsColoop at hpcol; rw [hM_rk4] at hpcol
              have hle := rk_le_rank M (erase fullSet p); rw [hM_rk4] at hle; omega
            change Te.rk (imgSubset f (erase (erase fullSet p) q)) = 4 at hM4
            rw [himg_erase, himg_erase] at hM4
            have h1 : (restrictSub U S7).rk (erase fullSet (f p)) =
                (restrictSub (deleteElem Te (f q)) S7).rk (erase fullSet (f p)) := by rw [hUeq]
            rw [restrictSub_rk, restrictSub_rk, deleteElem_rk] at h1
            have hi1 : inter (erase fullSet (f p)) S7 = erase S7 (f p) := by
              apply subset_ext; intro z; unfold inter erase fullSet; cases S7 z <;> cases decide (z = f p) <;> rfl
            have hi2 : erase (erase S7 (f p)) (f q) = erase (erase Nset (f p)) (f q) := by
              apply subset_ext; intro z; unfold S7 erase; cases Nset z <;> cases decide (z = f p) <;> cases decide (z = f q) <;> rfl
            rw [hi1, hi2] at h1; rw [h1]; exact hM4
          · exact hS7_er_rk4 x hxp
        unfold IsColoop at hxcol
        have hRk : (restrictSub U S7).rank = 4 := by rw [hUeq, ← hst7.1]; exact hM_rk4
        rw [hRk] at hxcol
        change U.rk (inter (erase fullSet x) S7) < 4 at hxcol
        have hi : inter (erase fullSet x) S7 = erase S7 x := by
          apply subset_ext; intro z; unfold inter erase fullSet; cases S7 z <;> cases decide (z = x) <;> rfl
        rw [hi] at hxcol; omega
      have hge := rank4_g3_ge_of_spanning_sub U hUr S7 hUS7_rk hUS7_col
      rw [hUeq, ← hst7.2.1 3] at hge
      exact ⟨hccU, Int.le_trans hM_g3 hge⟩
  exact ⟨hpart1, hpart2⟩

/-- **Proposition 7.3 (Part 3)**:
    Every rank-5 parallel-free matroid `U` containing a spanning `R_8` is coloopless and has `2 ≤ U.gCoeff 4`. -/
theorem r8_spanning_ext_g4_ge_two {n : Nat} (U : FinMatroid n) (hr : U.rank = 5)
    (hpf : depCount U 2 = 0) (hr8 : HasSpanningR8 U) :
    IsColoopless U ∧ 2 ≤ U.gCoeff 4 := by
  obtain ⟨f, hf_inj, hf_pb⟩ := hr8
  let Nset := imgSubset f fullSet
  have hNset_iff : ∀ y : Fin n, Nset y = true ↔ ∃ i : Fin 8, f i = y := by
    intro y; unfold Nset imgSubset fullSet; rw [List.any_eq_true]
    constructor
    · rintro ⟨i, _, hi⟩; exact ⟨i, of_decide_eq_true ((Bool.and_eq_true _ _).mp hi).2⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, List.mem_finRange i, by simp⟩
  have himg_erase : ∀ (q : Fin 8) (A : Subset 8), imgSubset f (erase A q) = erase (imgSubset f A) (f q) := by
    intro q A; apply subset_ext; intro y; unfold imgSubset erase
    by_cases hy : y = f q
    · subst hy; simp only [decide_true, Bool.not_true, Bool.and_false]
      rw [List.any_eq_false]; intro i _
      by_cases hi : i = q
      · subst hi; simp
      · have hne : f i ≠ f q := fun h => hi (hf_inj i q h)
        simp [hne]
    · simp only [decide_eq_false hy, Bool.not_false, Bool.and_true]
      cases h1 : (List.finRange 8).any (fun x => A x && decide (f x = y))
      · cases h2 : (List.finRange 8).any (fun x => (A x && !decide (x = q)) && decide (f x = y))
        · rfl
        · exfalso; rw [List.any_eq_true] at h2; obtain ⟨x, _, hxc⟩ := h2
          have ⟨h12, hfx⟩ := (Bool.and_eq_true _ _).mp hxc
          have ⟨hAx, _⟩ := (Bool.and_eq_true _ _).mp h12
          have ht : (List.finRange 8).any (fun x => A x && decide (f x = y)) = true := by
            rw [List.any_eq_true]; exact ⟨x, List.mem_finRange x, by simp [hAx, hfx]⟩
          rw [h1] at ht; exact Bool.noConfusion ht
      · rw [List.any_eq_true] at h1 ⊢; obtain ⟨x, _, hxc⟩ := h1
        have ⟨hAx, hfx⟩ := (Bool.and_eq_true _ _).mp hxc
        have hxq : x ≠ q := fun h => by subst h; exact hy (of_decide_eq_true hfx).symm
        exact ⟨x, List.mem_finRange x, by simp [hAx, hxq, hfx]⟩
  have hcol_aux : ∀ W : FinMatroid n, W.rank = 5 → pullback f W = R8Matroid → IsColoopless W := by
    intro W hWr hWpb x hxcol; unfold IsColoop at hxcol; rw [hWr] at hxcol
    cases hNx : Nset x
    · have hsub : sub Nset (erase fullSet x) := fun z hz => by
        unfold erase fullSet; have hne : z ≠ x := fun h => by subst h; rw [hNx] at hz; exact Bool.noConfusion hz
        simp [hne]
      have h5 : W.rk Nset = 5 := by change (pullback f W).rank = 5; rw [hWpb]; exact r8_rank
      have hle := W.rk_mono Nset (erase fullSet x) hsub; omega
    · obtain ⟨i, rfl⟩ := (hNset_iff x).mp hNx
      have h5 : R8Matroid.rk (erase fullSet i) = 5 := by
        have hnc := r8_coloopless i; unfold IsColoop at hnc
        have hle := rk_le_rank R8Matroid (erase fullSet i); rw [r8_rank] at hnc hle; omega
      have hW5 : W.rk (erase Nset (f i)) = 5 := by
        rw [← himg_erase]; change (pullback f W).rk (erase fullSet i) = 5; rw [hWpb]; exact h5
      have hle := W.rk_mono (erase Nset (f i)) (erase fullSet (f i)) (fun z hz => by
        unfold erase at hz; unfold erase fullSet; simp [((Bool.and_eq_true _ _).mp hz).2])
      omega
  have hind : ∀ k (W : FinMatroid n), W.rank = 5 → depCount W 2 = 0 → pullback f W = R8Matroid →
      card (sdiff (nonloops W) Nset) ≤ k → 2 ≤ W.gCoeff 4 := by
    intro k
    induction k with
    | zero =>
      intro W hWr _ hWpb hk0
      have hsub_nl : sub (nonloops W) Nset := fun z hz => by
        have he := card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk0)
        have h0 := congrFun he z; unfold sdiff emptySet at h0
        cases hNz : Nset z
        · simp [hz, hNz] at h0
        · rfl
      have hW_eq : W = restrictSub W Nset := by
        apply finMatroid_ext; intro X; rw [restrictSub_rk]
        rw [rk_eq_rk_inter_nonloops W X, rk_eq_rk_inter_nonloops W (inter X Nset)]
        congr 1; apply subset_ext; intro z; unfold inter
        cases X z
        · rfl
        · cases hnz : nonloops W z; simp; simp [hsub_nl z hnz]
      have hst := stats_and_classes_pullback_restrictSub (by decide) W f hf_inj
      rw [hWpb, ← hW_eq] at hst
      rw [← hst.2.1 4, r8_g4_eq_two]; omega
    | succ k ih =>
      intro W hWr hWpf hWpb hk
      by_cases h0 : card (sdiff (nonloops W) Nset) = 0
      · exact ih W hWr hWpf hWpb (by omega)
      · obtain ⟨e, he, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := sdiff (nonloops W) Nset)
          (by rw [card_empty]; omega)
        unfold sdiff at he
        have ⟨henl_b, he_not_N_b⟩ := (Bool.and_eq_true _ _).mp he
        have henl : ¬ IsLoop W e := (mem_nonloops_iff W e).mp henl_b
        have heN : Nset e = false := eq_false_of_not_eq_true he_not_N_b
        have he_out : ∀ i : Fin 8, f i ≠ e := fun i h => by
          have ht := (hNset_iff e).mpr ⟨i, h⟩; rw [heN] at ht; exact Bool.noConfusion ht
        have hWcol := hcol_aux W hWr hWpb
        let W' := deleteElem W e
        have hW'_rk : W'.rank = 5 := by rw [deleteElem_rank_of_not_coloop W (hWcol e), hWr]
        have hW'_pb : pullback f W' = R8Matroid := by
          rw [← hWpb]; apply finMatroid_ext; intro A
          change W.rk (erase (imgSubset f A) e) = W.rk (imgSubset f A)
          congr 1; apply subset_ext; intro z; unfold erase
          by_cases hze : z = e
          · subst hze; simp; cases h : imgSubset f A z; rfl; exfalso
            unfold imgSubset at h; rw [List.any_eq_true] at h; obtain ⟨i, _, hi⟩ := h
            exact he_out i (of_decide_eq_true ((Bool.and_eq_true _ _).mp hi).2)
          · simp [hze]
        have hW'_nl : nonloops W' = erase (nonloops W) e := by
          apply subset_ext; intro z; unfold nonloops W' erase
          by_cases hze : z = e
          · subst hze; rw [deleteElem_rk]
            have her : erase (sing z) z = emptySet := by
              apply subset_ext; intro w; unfold erase sing emptySet; by_cases h : w = z <;> simp [h]
            rw [her, rk_empty]; simp
          · rw [deleteElem_rk]
            have her : erase (sing z) e = sing z := by
              apply subset_ext; intro w; unfold erase sing
              by_cases h : w = z
              · subst h; simp [hze]
              · simp [h]
            rw [her]; simp [hze]
        have hW'_pf : depCount W' 2 = 0 := by
          unfold depCount
          have hle : (allSubsets n).countP (fun A => decide (sub A (nonloops W')) && !W'.isIndep A && decide (card A = 2)) ≤
              (allSubsets n).countP (fun A => decide (sub A (nonloops W)) && !W.isIndep A && decide (card A = 2)) := by
            have aux : ∀ l : List (Subset n),
                l.countP (fun A => decide (sub A (nonloops W')) && !W'.isIndep A && decide (card A = 2)) ≤
                l.countP (fun A => decide (sub A (nonloops W)) && !W.isIndep A && decide (card A = 2)) := by
              intro l; induction l with
              | nil => exact Nat.le_refl 0
              | cons A r ihr =>
                rw [List.countP_cons, List.countP_cons]
                cases h1 : decide (sub A (nonloops W')) && !W'.isIndep A && decide (card A = 2)
                · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
                · have ⟨h12, hc⟩ := (Bool.and_eq_true _ _).mp h1
                  have ⟨hsub', hdep'⟩ := (Bool.and_eq_true _ _).mp h12
                  have hAe : A e = false := by
                    cases h : A e; rfl; exfalso
                    have := of_decide_eq_true hsub' e h; rw [hW'_nl] at this; unfold erase at this; simp at this
                  have hsubW : sub A (nonloops W) := fun z hz => by
                    have := of_decide_eq_true hsub' z hz; rw [hW'_nl] at this; exact erase_sub (nonloops W) e z this
                  have herA : erase A e = A := by
                    apply subset_ext; intro z; unfold erase
                    by_cases h : z = e
                    · subst h; simp [hAe]
                    · simp [h]
                  have hind_eq : W'.isIndep A = W.isIndep A := by
                    unfold FinMatroid.isIndep W'; rw [deleteElem_rk, herA]
                  rw [hind_eq] at hdep'
                  have h2 : (decide (sub A (nonloops W)) && !W.isIndep A && decide (card A = 2)) = true := by
                    simp [hsubW, hdep', of_decide_eq_true hc]
                  simp only [h2, ↓reduceIte]; omega
            exact aux (allSubsets n)
          unfold depCount at hWpf; omega
        have hcard_drop : card (sdiff (nonloops W') Nset) + 1 = card (sdiff (nonloops W) Nset) := by
          have heq : sdiff (nonloops W') Nset = erase (sdiff (nonloops W) Nset) e := by
            apply subset_ext; intro z; rw [hW'_nl]; unfold sdiff erase; dsimp only
            cases nonloops W z <;> cases Nset z <;> cases decide (z = e) <;> rfl
          rw [heq]; exact card_erase_of_true (by unfold sdiff; simp [henl_b, heN])
        have hW'_g4 : 2 ≤ W'.gCoeff 4 := ih W' hW'_rk hW'_pf hW'_pb (by omega)
        have hWe_rk : (contractElem W e).rank = 4 := by
          have := contractElem_rank_of_not_loop W henl; omega
        have hWe_g3 := ((r8_core_sign_cert W hWr hWpf f hf_inj hWpb e henl he_out).1
          (contractElem W e) hWe_rk rfl).2
        have hdc := gCoeff_del_contract W henl (hWcol e) 4
        simp only [show 1 ≤ 4 by omega, ↓reduceIte] at hdc
        change W.gCoeff 4 = W'.gCoeff 4 + (contractElem W e).gCoeff 3 at hdc
        omega
  exact ⟨hcol_aux U hr hf_pb, hind (card (sdiff (nonloops U) Nset)) U hr hpf hf_pb (Nat.le_refl _)⟩

/-! ## Section 3: Theorem 7.4 (Quintic Growth) & Case 2 Main Theorem -/

/-- General rank formula for subset contraction: `(contractSub M A).rank = M.rank - M.rk A`. -/
theorem contractSub_rank_eq {n : Nat} (M : FinMatroid n) (A : Subset n) :
    (contractSub M A).rank = M.rank - M.rk A := rfl

/-- **Theorem 7.4 (Quintic growth for parallel-free spanning extensions of `R_8`)**:
    Every rank-5 matroid `T` with `depCount T 2 = 0` and `HasSpanningR8 T` satisfies
    `IsMacSeq 5 (fun j => (T.gCoeff j).toNat)`. -/
theorem quintic_mac_of_spanning_r8 {n : Nat} (T : FinMatroid n) (hr : T.rank = 5)
    (hpf : depCount T 2 = 0) (hr8 : HasSpanningR8 T) :
    IsMacSeq 5 (fun j => (T.gCoeff j).toNat) := by
  obtain ⟨f, hf_inj, hf_pb⟩ := hr8
  let Nset := imgSubset f fullSet
  have hNset_iff : ∀ y : Fin n, Nset y = true ↔ ∃ i : Fin 8, f i = y := by
    intro y; unfold Nset imgSubset fullSet; rw [List.any_eq_true]
    constructor
    · rintro ⟨i, _, hi⟩; exact ⟨i, of_decide_eq_true ((Bool.and_eq_true _ _).mp hi).2⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, List.mem_finRange i, by simp⟩
  have hind : ∀ k (W : FinMatroid n), W.rank = 5 → depCount W 2 = 0 → pullback f W = R8Matroid →
      card (sdiff (nonloops W) Nset) ≤ k → IsMacSeq 5 (fun j => (W.gCoeff j).toNat) := by
    intro k
    induction k with
    | zero =>
      -- Base case: W has only the 8 nonloops of R_8 (triangle-free!)
      intro W hWr hWpf hWpb hk0
      have hsub_nl : sub (nonloops W) Nset := fun z hz => by
        have he := card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk0)
        have h0 := congrFun he z; unfold sdiff emptySet at h0
        cases hNz : Nset z
        · simp [hz, hNz] at h0
        · rfl
      have hW_eq : W = restrictSub W Nset := by
        apply finMatroid_ext; intro X; rw [restrictSub_rk]
        rw [rk_eq_rk_inter_nonloops W X, rk_eq_rk_inter_nonloops W (inter X Nset)]
        congr 1; apply subset_ext; intro z; unfold inter
        cases X z
        · rfl
        · cases hnz : nonloops W z; simp; simp [hsub_nl z hnz]
      have hst := stats_and_classes_pullback_restrictSub (by decide) W f hf_inj
      rw [hWpb, ← hW_eq] at hst
      -- R_8 is triangle-free of rank 5 with 8 nonloops and g_4 = 2!
      have hR8_nl : nonloops R8Matroid = fullSet := by
        apply subset_ext; intro i; unfold nonloops fullSet
        have h1 := (not_isLoop_iff_rk_one R8Matroid i).mp (r8_simple.1 i); simp [h1]
      have hR8_nlc : nonloopCount R8Matroid = 8 := by rw [← card_nonloops, hR8_nl]; decide
      have hR8_d2 : depCount R8Matroid 2 = 0 := by
        unfold depCount
        have aux : ∀ l : List (Subset 8),
            l.countP (fun A => decide (sub A (nonloops R8Matroid)) && !R8Matroid.isIndep A && decide (card A = 2)) = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons A r ihr =>
            rw [List.countP_cons, ihr]
            cases hc : decide (card A = 2)
            · simp
            · have hAc2 := of_decide_eq_true hc
              obtain ⟨a, ha, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
              have hcer := card_erase_of_true ha
              obtain ⟨b, hb, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase A a) (by rw [card_empty]; omega)
              have hbA := erase_sub A a b hb
              have hab : a ≠ b := by unfold erase at hb; intro h; subst h; simp at hb
              have hAeq : A = union (sing a) (sing b) := by
                have hsub : sub (union (sing a) (sing b)) A := fun z hz => by
                  unfold union sing at hz
                  exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by rw [of_decide_eq_true h]; exact ha)
                                                          (fun h => by rw [of_decide_eq_true h]; exact hbA)
                have hc2 : card (union (sing a) (sing b)) = 2 := by
                  have hu : union (sing a) (sing b) = ins a (sing b) := by apply subset_ext; intro z; simp [union, ins, sing]
                  rw [hu, card_ins_of_false (by unfold sing; simp [hab]), card_sing]
                exact (eq_of_sub_of_card_eq hsub (by omega)).symm
              have hind : R8Matroid.isIndep A = true := by rw [isIndep_iff, hAc2, hAeq]; exact r8_simple.2 a b hab
              simp [hind]
        exact aux (allSubsets 8)
      have hR8_d3 : depCount R8Matroid 3 = 0 := by
        unfold depCount
        have aux : ∀ l : List (Subset 8),
            l.countP (fun A => decide (sub A (nonloops R8Matroid)) && !R8Matroid.isIndep A && decide (card A = 3)) = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons A r ihr =>
            rw [List.countP_cons, ihr]
            cases hc : decide (card A = 3)
            · simp
            · have hAc3 := of_decide_eq_true hc
              obtain ⟨a, ha, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
              have h1 := card_erase_of_true ha
              obtain ⟨b, hb', _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase A a) (by rw [card_empty]; omega)
              have h2 := card_erase_of_true hb'
              obtain ⟨c, hc', _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase (erase A a) b) (by rw [card_empty]; omega)
              have hbA := erase_sub A a b hb'
              have hc1 := erase_sub (erase A a) b c hc'
              have hcA := erase_sub A a c hc1
              have hab : a ≠ b := by unfold erase at hb'; intro h; subst h; simp at hb'
              have hcb : c ≠ b := by unfold erase at hc'; intro h; subst h; simp at hc'
              have hca : c ≠ a := by unfold erase at hc1; intro h; subst h; simp at hc1
              have hAeq : A = ins a (ins b (sing c)) := by
                have hsub : sub (ins a (ins b (sing c))) A := fun z hz => by
                  unfold ins sing at hz
                  rcases (Bool.or_eq_true _ _).mp hz with h1' | hz2
                  · rw [of_decide_eq_true h1']; exact ha
                  · exact ((Bool.or_eq_true _ _).mp hz2).elim (fun h => by rw [of_decide_eq_true h]; exact hbA)
                                                              (fun h => by rw [of_decide_eq_true h]; exact hcA)
                have hc3' : card (ins a (ins b (sing c))) = 3 := by
                  rw [card_ins_of_false (by unfold ins sing; simp [hab, hca.symm]),
                      card_ins_of_false (by unfold sing; simp [hcb.symm]), card_sing]
                exact (eq_of_sub_of_card_eq hsub (by omega)).symm
              have hind : R8Matroid.isIndep A = true := by
                rw [isIndep_iff, hAc3, hAeq]; exact r8_triangle_free a b c hab hca.symm hcb.symm
              simp [hind]
        exact aux (allSubsets 8)
      have hR8_mac : IsMacSeq 5 (fun j => (R8Matroid.gCoeff j).toNat) := by
        have hm8 : R8Matroid.rank + 1 ≤ nonloopCount R8Matroid := by rw [r8_rank, hR8_nlc]; omega
        have hg1 := gCoeff_one_eq R8Matroid (by rw [r8_rank]; omega)
        have hg2 := gCoeff_two_eq R8Matroid (by rw [r8_rank]; omega) hm8
        have hg3 := gCoeff_three_eq R8Matroid (by rw [r8_rank]; omega) hm8
        dsimp only at hg2 hg3
        rw [r8_rank, hR8_nlc] at hg1 hg2 hg3
        rw [hR8_d2] at hg2 hg3
        rw [hR8_d3] at hg3
        have hg1_v : R8Matroid.gCoeff 1 = 2 := by omega
        have hg2_v : R8Matroid.gCoeff 2 = 3 := by
          have hb32 : binom (8 - (5 + 1) + 1) 2 = 3 := rfl; rw [hb32] at hg2; omega
        have hg3_v : R8Matroid.gCoeff 3 = 4 := by
          have hb43 : binom (8 - (5 + 1) + 2) 3 = 4 := rfl; rw [hb43] at hg3; omega
        have hmac5 := mac_defect_bound R8Matroid (q := 4) (Or.inr (Or.inr rfl)) (by rw [r8_rank]; omega) hm8
          (fun A hAnl hc3 => by
            have hcases : card A = 0 ∨ card A = 1 ∨ card A = 2 ∨ card A = 3 := by omega
            rcases hcases with hc0 | hc1 | hc2 | hc3'
            · rw [card_eq_zero_iff.mp hc0]; exact indep_empty R8Matroid
            · obtain ⟨a, ha, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
              have hAeq : A = sing a := (eq_of_sub_of_card_eq (fun z hz => by rw [of_decide_eq_true hz]; exact ha) (by rw [card_sing]; omega)).symm
              rw [isIndep_iff, hc1, hAeq]; exact (not_isLoop_iff_rk_one R8Matroid a).mp (r8_simple.1 a)
            · obtain ⟨a, ha, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
              have h1 := card_erase_of_true ha
              obtain ⟨b, hb', _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase A a) (by rw [card_empty]; omega)
              have hbA := erase_sub A a b hb'
              have hab : a ≠ b := by unfold erase at hb'; intro h; subst h; simp at hb'
              have hAeq : A = union (sing a) (sing b) := by
                have hsub : sub (union (sing a) (sing b)) A := fun z hz => by
                  unfold union sing at hz
                  exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by rw [of_decide_eq_true h]; exact ha)
                                                          (fun h => by rw [of_decide_eq_true h]; exact hbA)
                have h2c : card (union (sing a) (sing b)) = 2 := by
                  have hu : union (sing a) (sing b) = ins a (sing b) := by apply subset_ext; intro z; simp [union, ins, sing]
                  rw [hu, card_ins_of_false (by unfold sing; simp [hab]), card_sing]
                exact (eq_of_sub_of_card_eq hsub (by omega)).symm
              rw [isIndep_iff, hc2, hAeq]; exact r8_simple.2 a b hab
            · obtain ⟨a, ha, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
              have h1 := card_erase_of_true ha
              obtain ⟨b, hb', _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase A a) (by rw [card_empty]; omega)
              have h2 := card_erase_of_true hb'
              obtain ⟨c, hc', _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase (erase A a) b) (by rw [card_empty]; omega)
              have hbA := erase_sub A a b hb'
              have hc1 := erase_sub (erase A a) b c hc'
              have hcA := erase_sub A a c hc1
              have hab : a ≠ b := by unfold erase at hb'; intro h; subst h; simp at hb'
              have hcb : c ≠ b := by unfold erase at hc'; intro h; subst h; simp at hc'
              have hca : c ≠ a := by unfold erase at hc1; intro h; subst h; simp at hc1
              have hAeq : A = ins a (ins b (sing c)) := by
                have hsub : sub (ins a (ins b (sing c))) A := fun z hz => by
                  unfold ins sing at hz
                  rcases (Bool.or_eq_true _ _).mp hz with h1' | hz2
                  · rw [of_decide_eq_true h1']; exact ha
                  · exact ((Bool.or_eq_true _ _).mp hz2).elim (fun h => by rw [of_decide_eq_true h]; exact hbA)
                                                              (fun h => by rw [of_decide_eq_true h]; exact hcA)
                have hc3'' : card (ins a (ins b (sing c))) = 3 := by
                  rw [card_ins_of_false (by unfold ins sing; simp [hab, hca.symm]),
                      card_ins_of_false (by unfold sing; simp [hcb.symm]), card_sing]
                exact (eq_of_sub_of_card_eq hsub (by omega)).symm
              rw [isIndep_iff, hc3', hAeq]; exact r8_triangle_free a b c hab hca.symm hcb.symm)
          (fun F hF => by
            have hFp := (mem_flatsOfRank R8Matroid 3 F).mp hF
            have hle4 := r8_rk3_card_le_four F (by omega)
            rw [r8_rank, hR8_nlc]; omega)
          (by rw [r8_g4_eq_two]; omega)
        refine ⟨by change (R8Matroid.hCoeff 0).toNat = 1; rw [hCoeff_zero]; rfl, fun j hj1 hj5 => ?_⟩
        have hc : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        rcases hc with rfl | rfl | rfl | rfl
        · dsimp only; rw [hg1_v, hg2_v]; decide
        · dsimp only; rw [hg2_v, hg3_v]; decide
        · dsimp only; rw [hg3_v, r8_g4_eq_two]; decide
        · exact hmac5
      refine ⟨by dsimp only; rw [← hst.2.1 0]; exact hR8_mac.1, fun j hj1 hj5 => ?_⟩
      dsimp only; rw [← hst.2.1 j, ← hst.2.1 (j + 1)]
      exact hR8_mac.2 j hj1 hj5
    | succ k ih =>
      intro W hWr hWpf hWpb hk
      have ⟨hWcol, hWg4⟩ := r8_spanning_ext_g4_ge_two W hWr hWpf ⟨f, hf_inj, hWpb⟩
      have hN_sub_nl : sub Nset (nonloops W) := fun z hz => by
        obtain ⟨i, rfl⟩ := (hNset_iff z).mp hz
        rw [mem_nonloops_iff]; intro hl
        have h1 := r8_simple.1 i; unfold IsLoop at h1; rw [← hWpb, pullback_rk_sing] at h1; exact h1 hl
      have hW_nlc_ge8 : 8 ≤ nonloopCount W := by
        rw [← card_nonloops]
        have hN8 : card Nset = 8 := by
          have := card_imgSubset_of_inj hf_inj fullSet
          change card Nset = card (fullSet : Subset 8) at this
          have hf8 : card (fullSet : Subset 8) = 8 := by decide
          omega
        have hle := card_mono hN_sub_nl; omega
      by_cases hd3 : depCount W 3 = 0
      · -- Triangle-free case: use mac_defect_bound W (q := 4) + direct low degrees!
        have hm := show W.rank + 1 ≤ nonloopCount W by omega
        have hfl_le : ∀ F ∈ flatsOfRank W 3, card F ≤ nonloopCount W - (W.rank + 1) + 4 - 1 := by
          intro F hF
          have hFp := (mem_flatsOfRank W 3 F).mp hF
          have hCF_rk : (contractSub W F).rank = 2 := by
            rw [contractSub_rank_eq, hWr, hFp.2.1]
          have hCF_col : IsColoopless (contractSub W F) := coloopless_contractSub hWcol F
          have hCF_g1 : 0 ≤ (contractSub W F).gCoeff 1 :=
            gCoeff_one_nonneg_of_coloopless (contractSub W F) (by omega) hCF_col
          have hCF_nlc : 3 ≤ nonloopCount (contractSub W F) := by
            have hg1 := gCoeff_one_eq (contractSub W F) (by omega)
            rw [hCF_rk] at hg1; omega
          -- Every nonloop of W / F is a nonloop of W outside F!
          have hsub_out : sub (nonloops (contractSub W F)) (sdiff (nonloops W) F) := fun z hz => by
            have hnl := (mem_nonloops_iff (contractSub W F) z).mp hz
            unfold IsLoop at hnl
            have h1 : (contractSub W F).rk (sing z) = W.rk (ins z F) - W.rk F := rfl
            rw [h1] at hnl
            have hznl : nonloops W z = true := by
              rw [mem_nonloops_iff]; intro hl
              have := rk_ins_of_loop W hl F; omega
            have hzF : F z = false := by
              cases h : F z; rfl; exfalso
              have hins : ins z F = F := by
                apply subset_ext; intro w; unfold ins; by_cases hw : w = z; subst hw; simp [h]; simp [hw]
              rw [hins] at hnl; omega
            unfold sdiff; simp [hznl, hzF]
          have hle1 := card_mono hsub_out
          have hsd : card (sdiff (nonloops W) F) + card F = nonloopCount W := by
            rw [← card_nonloops]
            have hu : union (sdiff (nonloops W) F) F = nonloops W := by
              apply subset_ext; intro z; unfold union sdiff
              cases hFz : F z
              · cases nonloops W z <;> rfl
              · simp [hFp.1 z hFz]
            have hi : inter (sdiff (nonloops W) F) F = emptySet := by
              apply subset_ext; intro z; unfold inter sdiff emptySet; cases nonloops W z <;> cases F z <;> rfl
            have := card_union_add_card_inter (sdiff (nonloops W) F) F
            rw [hu, hi, card_empty] at this; omega
          rw [card_nonloops] at hle1; omega
        have hgirth4 : ∀ A : Subset n, sub A (nonloops W) → card A ≤ 3 → W.isIndep A = true := by
          intro A hAnl hAc3
          have hcases : card A = 0 ∨ card A = 1 ∨ card A = 2 ∨ card A = 3 := by omega
          rcases hcases with hc0 | hc1 | hc2 | hc3
          · rw [card_eq_zero_iff.mp hc0]; exact indep_empty W
          · obtain ⟨a, ha, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
            have hAeq : A = sing a := (eq_of_sub_of_card_eq (fun z hz => by rw [of_decide_eq_true hz]; exact ha) (by rw [card_sing]; omega)).symm
            rw [isIndep_iff, hc1, hAeq]; exact (not_isLoop_iff_rk_one W a).mp ((mem_nonloops_iff W a).mp (hAnl a ha))
          · cases hi : W.isIndep A
            · exfalso
              have hge1 : 1 ≤ depCount W 2 := by
                unfold depCount
                have aux : ∀ l : List (Subset n), A ∈ l →
                    1 ≤ l.countP (fun X => decide (sub X (nonloops W)) && !W.isIndep X && decide (card X = 2)) := by
                  intro l hml; induction l with
                  | nil => exact absurd hml List.not_mem_nil
                  | cons X r ihr =>
                    rw [List.countP_cons]; rw [List.mem_cons] at hml
                    rcases hml with rfl | hr'
                    · simp [hAnl, hi, hc2]
                    · have := ihr hr'; omega
                exact aux (allSubsets n) (mem_allSubsets A)
              omega
            · rfl
          · cases hi : W.isIndep A
            · exfalso
              have hge1 : 1 ≤ depCount W 3 := by
                unfold depCount
                have aux : ∀ l : List (Subset n), A ∈ l →
                    1 ≤ l.countP (fun X => decide (sub X (nonloops W)) && !W.isIndep X && decide (card X = 3)) := by
                  intro l hml; induction l with
                  | nil => exact absurd hml List.not_mem_nil
                  | cons X r ihr =>
                    rw [List.countP_cons]; rw [List.mem_cons] at hml
                    rcases hml with rfl | hr'
                    · simp [hAnl, hi, hc3]
                    · have := ihr hr'; omega
                exact aux (allSubsets n) (mem_allSubsets A)
              omega
            · rfl
        have hmac5 := mac_defect_bound W (q := 4) (Or.inr (Or.inr rfl)) (by omega) hm hgirth4 hfl_le (by omega)
        let v := nonloopCount W - 6
        have hv2_ge : 2 ≤ v := by omega
        have hv_eq :
            W.gCoeff 1 = (v : Int) ∧
            W.gCoeff 2 = (binom (v + 1) 2 : Int) ∧
            W.gCoeff 3 = (binom (v + 2) 3 : Int) ∧
            W.gCoeff 4 ≤ (binom (v + 3) 4 : Int) := by
          have hg1 := gCoeff_one_eq W (by omega)
          have hg2 := gCoeff_two_eq W (by omega) hm
          have hg3 := gCoeff_three_eq W (by omega) hm
          have hg4 := gCoeff_four_eq_of_d2_zero W (by omega) hm hWpf
          dsimp only at hg2 hg3 hg4
          rw [hWr] at hg1 hg2 hg3 hg4
          rw [hWpf] at hg2 hg3
          rw [hd3] at hg3 hg4
          have h6 : nonloopCount W - (5 + 1) = v := rfl
          rw [h6] at hg2 hg3 hg4
          refine ⟨by omega, by omega, by omega, by omega⟩
        have hv1 : (W.gCoeff 1).toNat = v := by have := hv_eq.1; omega
        have hv2 : (W.gCoeff 2).toNat = binom (v + 1) 2 := by have := hv_eq.2.1; omega
        have hv3 : (W.gCoeff 3).toNat = binom (v + 2) 3 := by have := hv_eq.2.2.1; omega
        have hv4 : (W.gCoeff 4).toNat ≤ binom (v + 3) 4 := by have := hv_eq.2.2.2; omega
        refine ⟨by change (W.hCoeff 0).toNat = 1; rw [hCoeff_zero W]; rfl, fun j hj1 hj5 => ?_⟩
        have hc : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        rcases hc with rfl | rfl | rfl | rfl
        · dsimp only; rw [hv1, hv2, mac_one]; exact Nat.le_refl _
        · dsimp only; rw [hv2, hv3]
          have := mac_binom (d := 2) (u := v + 1) (by omega) (by omega)
          rw [show v + 1 + 1 = v + 2 by omega] at this; rw [this]; exact Nat.le_refl _
        · dsimp only; rw [hv3]
          have := mac_binom (d := 3) (u := v + 2) (by omega) (by omega)
          rw [show v + 2 + 1 = v + 3 by omega] at this; rw [this]; exact hv4
        · exact hmac5
      · -- Triangle case: pick a dependent 3-subset X of nonloops W!
        have hex_tri : ∃ X ∈ allSubsets n,
            (decide (sub X (nonloops W)) && !W.isIndep X && decide (card X = 3)) = true := by
          have hpos : 0 < depCount W 3 := by omega
          unfold depCount at hpos
          have aux : ∀ l : List (Subset n), ∀ P : Subset n → Bool, 0 < l.countP P → ∃ x ∈ l, P x = true := by
            intro l P h; induction l with
            | nil => simp at h
            | cons a r ihr =>
              rw [List.countP_cons] at h
              cases hPa : P a
              · simp only [hPa, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
                obtain ⟨x, hx, hPx⟩ := ihr h; exact ⟨x, List.mem_cons_of_mem a hx, hPx⟩
              · exact ⟨a, List.mem_cons_self, hPa⟩
          exact aux (allSubsets n) _ hpos
        obtain ⟨X, _, hXp⟩ := hex_tri
        have ⟨h12, hXc_b⟩ := (Bool.and_eq_true _ _).mp hXp
        have ⟨hXnl_b, hXdep_b⟩ := (Bool.and_eq_true _ _).mp h12
        have hXnl : sub X (nonloops W) := of_decide_eq_true hXnl_b
        have hXdep : W.isIndep X = false := eq_false_of_not_eq_true hXdep_b
        have hXc3 : card X = 3 := of_decide_eq_true hXc_b
        obtain ⟨x1, hx1, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := X) (by rw [card_empty]; omega)
        have hc1 := card_erase_of_true hx1
        obtain ⟨x2, hx2', _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase X x1) (by rw [card_empty]; omega)
        have hc2 := card_erase_of_true hx2'
        obtain ⟨x3, hx3', _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase (erase X x1) x2) (by rw [card_empty]; omega)
        have hx2 := erase_sub X x1 x2 hx2'
        have hx3_1 := erase_sub (erase X x1) x2 x3 hx3'
        have hx3 := erase_sub X x1 x3 hx3_1
        have h12_ne : x1 ≠ x2 := by unfold erase at hx2'; intro h; subst h; simp at hx2'
        have h32_ne : x3 ≠ x2 := by unfold erase at hx3'; intro h; subst h; simp at hx3'
        have h31_ne : x3 ≠ x1 := by unfold erase at hx3_1; intro h; subst h; simp at hx3_1
        have hXeq : X = ins x1 (ins x2 (sing x3)) := by
          have hsub : sub (ins x1 (ins x2 (sing x3))) X := fun z hz => by
            unfold ins sing at hz
            rcases (Bool.or_eq_true _ _).mp hz with h1 | hz2
            · rw [of_decide_eq_true h1]; exact hx1
            · exact ((Bool.or_eq_true _ _).mp hz2).elim (fun h => by rw [of_decide_eq_true h]; exact hx2)
                                                        (fun h => by rw [of_decide_eq_true h]; exact hx3)
          have hc3' : card (ins x1 (ins x2 (sing x3))) = 3 := by
            rw [card_ins_of_false (by unfold ins sing; simp [h12_ne, h31_ne.symm]),
                card_ins_of_false (by unfold sing; simp [h32_ne.symm]), card_sing]
          exact (eq_of_sub_of_card_eq hsub (by omega)).symm
        -- Every pair of distinct nonloops of W has rank 2, so W.rk X = 2!
        have hpair2W : ∀ a b : Fin n, ¬ IsLoop W a → ¬ IsLoop W b → a ≠ b →
            W.rk (union (sing a) (sing b)) = 2 := by
          intro a b ha hb hab
          let P2 := union (sing a) (sing b)
          have hP2_nl : sub P2 (nonloops W) := fun z hz => by
            unfold P2 union sing at hz
            exact ((Bool.or_eq_true _ _).mp hz).elim
              (fun h => by rw [of_decide_eq_true h]; exact (mem_nonloops_iff W a).mpr ha)
              (fun h => by rw [of_decide_eq_true h]; exact (mem_nonloops_iff W b).mpr hb)
          have hP2_c : card P2 = 2 := by
            have hu : P2 = ins a (sing b) := by apply subset_ext; intro z; simp [P2, union, ins, sing]
            rw [hu, card_ins_of_false (by unfold sing; simp [hab]), card_sing]
          have hP2_ind : W.isIndep P2 = true := by
            cases hi : W.isIndep P2
            · exfalso
              have hge1 : 1 ≤ depCount W 2 := by
                unfold depCount
                have aux : ∀ l : List (Subset n), P2 ∈ l →
                    1 ≤ l.countP (fun Y => decide (sub Y (nonloops W)) && !W.isIndep Y && decide (card Y = 2)) := by
                  intro l hml; induction l with
                  | nil => exact absurd hml List.not_mem_nil
                  | cons Y r ihr =>
                    rw [List.countP_cons]; rw [List.mem_cons] at hml
                    rcases hml with rfl | hr'
                    · simp [hP2_nl, hi, hP2_c]
                    · have := ihr hr'; omega
                exact aux (allSubsets n) (mem_allSubsets P2)
              omega
            · rfl
          rw [(isIndep_iff W P2).mp hP2_ind, hP2_c]
        have hXrk2 : W.rk X = 2 := by
          have hne3 : W.rk X ≠ 3 := fun h3 => by
            have := (isIndep_iff W X).mpr (by omega); rw [hXdep] at this; exact Bool.noConfusion this
          have hle3 := W.rk_le_card X
          have hge2 : 2 ≤ W.rk X := by
            have h1 := hpair2W x1 x2 ((mem_nonloops_iff W x1).mp (hXnl x1 hx1)) ((mem_nonloops_iff W x2).mp (hXnl x2 hx2)) h12_ne
            have hsub2 : sub (union (sing x1) (sing x2)) X := fun z hz => by
              unfold union sing at hz
              exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by rw [of_decide_eq_true h]; exact hx1)
                                                      (fun h => by rw [of_decide_eq_true h]; exact hx2)
            have := W.rk_mono _ _ hsub2; omega
          omega
        -- Not all three of x1, x2, x3 can lie in Nset (since R8Matroid is triangle-free)!
        have hnot_all_N : Nset x1 = false ∨ Nset x2 = false ∨ Nset x3 = false := by
          cases h1 : Nset x1
          · exact Or.inl rfl
          · cases h2 : Nset x2
            · exact Or.inr (Or.inl rfl)
            · cases h3 : Nset x3
              · exact Or.inr (Or.inr rfl)
              · exfalso
                obtain ⟨i1, rfl⟩ := (hNset_iff x1).mp h1
                obtain ⟨i2, rfl⟩ := (hNset_iff x2).mp h2
                obtain ⟨i3, rfl⟩ := (hNset_iff x3).mp h3
                have hi12 : i1 ≠ i2 := fun h => h12_ne (by rw [h])
                have hi13 : i1 ≠ i3 := fun h => h31_ne.symm (by rw [h])
                have hi23 : i2 ≠ i3 := fun h => h32_ne.symm (by rw [h])
                have himg3 : imgSubset f (ins i1 (ins i2 (sing i3))) = X := by
                  rw [hXeq]; apply subset_ext; intro y; unfold imgSubset ins sing
                  by_cases hy1 : y = f i1
                  · subst hy1; simp only [decide_true, Bool.true_or]; rw [List.any_eq_true]; exact ⟨i1, List.mem_finRange i1, by simp⟩
                  · by_cases hy2 : y = f i2
                    · subst hy2; simp only [decide_true, Bool.true_or, Bool.or_true]; rw [List.any_eq_true]; exact ⟨i2, List.mem_finRange i2, by simp⟩
                    · by_cases hy3 : y = f i3
                      · subst hy3; simp only [decide_true, Bool.or_true]; rw [List.any_eq_true]; exact ⟨i3, List.mem_finRange i3, by simp⟩
                      · simp only [decide_eq_false hy1, decide_eq_false hy2, decide_eq_false hy3, Bool.or_self]
                        rw [List.any_eq_false]; intro j _
                        cases hj1 : decide (j = i1)
                        · cases hj2 : decide (j = i2)
                          · cases hj3 : decide (j = i3)
                            · simp
                            · rw [of_decide_eq_true hj3]; simp [Ne.symm hy3]
                          · rw [of_decide_eq_true hj2]; simp [Ne.symm hy2]
                        · rw [of_decide_eq_true hj1]; simp [Ne.symm hy1]
                have h3' := r8_triangle_free i1 i2 i3 hi12 hi13 hi23
                rw [← hWpb] at h3'; change W.rk (imgSubset f (ins i1 (ins i2 (sing i3)))) = 3 at h3'
                rw [himg3] at h3'; omega
        -- Orient the triangle as (e, p, q) with e ∉ Nset, and q ∉ Nset if either of {p, q} is outside Nset!
        have horient : ∃ e p q : Fin n,
            e ≠ p ∧ e ≠ q ∧ p ≠ q ∧
            ¬ IsLoop W e ∧ ¬ IsLoop W p ∧ ¬ IsLoop W q ∧
            W.rk (ins e (ins p (sing q))) = 2 ∧
            Nset e = false ∧ (Nset q = false ∨ (Nset p = true ∧ Nset q = true)) := by
          have htri_perm : ∀ a b c : Fin n,
              ins a (ins b (sing c)) = X → W.rk (ins a (ins b (sing c))) = 2 := fun a b c heq => by rw [heq]; exact hXrk2
          have hnl1 : ¬ IsLoop W x1 := (mem_nonloops_iff W x1).mp (hXnl x1 hx1)
          have hnl2 : ¬ IsLoop W x2 := (mem_nonloops_iff W x2).mp (hXnl x2 hx2)
          have hnl3 : ¬ IsLoop W x3 := (mem_nonloops_iff W x3).mp (hXnl x3 hx3)
          have hchoose : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
              ¬ IsLoop W a → ¬ IsLoop W b → ¬ IsLoop W c →
              W.rk (ins a (ins b (sing c))) = 2 → Nset a = false →
              ∃ e p q : Fin n, e ≠ p ∧ e ≠ q ∧ p ≠ q ∧ ¬ IsLoop W e ∧ ¬ IsLoop W p ∧ ¬ IsLoop W q ∧
                W.rk (ins e (ins p (sing q))) = 2 ∧ Nset e = false ∧ (Nset q = false ∨ (Nset p = true ∧ Nset q = true)) := by
            intro a b c hab hac hbc ha hb hc hr2 haN
            cases hcN : Nset c
            · exact ⟨a, b, c, hab, hac, hbc, ha, hb, hc, hr2, haN, Or.inl hcN⟩
            · cases hbN : Nset b
              · refine ⟨a, c, b, hac, hab, hbc.symm, ha, hc, hb, ?_, haN, Or.inl hbN⟩
                have heq : ins a (ins c (sing b)) = ins a (ins b (sing c)) := by
                  apply subset_ext; intro z; unfold ins sing
                  cases decide (z = a) <;> cases decide (z = b) <;> cases decide (z = c) <;> rfl
                rw [heq]; exact hr2
              · exact ⟨a, b, c, hab, hac, hbc, ha, hb, hc, hr2, haN, Or.inr ⟨hbN, hcN⟩⟩
          rcases hnot_all_N with h1 | h2 | h3
          · exact hchoose x1 x2 x3 h12_ne h31_ne.symm h32_ne.symm hnl1 hnl2 hnl3 (by rw [← hXeq]; exact hXrk2) h1
          · exact hchoose x2 x1 x3 h12_ne.symm h32_ne.symm h31_ne.symm hnl2 hnl1 hnl3 (htri_perm x2 x1 x3 (by
              rw [hXeq]; apply subset_ext; intro z; unfold ins sing
              cases decide (z = x1) <;> cases decide (z = x2) <;> cases decide (z = x3) <;> rfl)) h2
          · exact hchoose x3 x1 x2 h31_ne h32_ne h12_ne hnl3 hnl1 hnl2 (htri_perm x3 x1 x2 (by
              rw [hXeq]; apply subset_ext; intro z; unfold ins sing
              cases decide (z = x1) <;> cases decide (z = x2) <;> cases decide (z = x3) <;> rfl)) h3
        obtain ⟨e, p, q, hep, heq, hpq, he_nl, hp_nl, hq_nl, htri, heN, hq_cases⟩ := horient
        have he_out : ∀ i : Fin 8, f i ≠ e := fun i h => by
          have ht := (hNset_iff e).mpr ⟨i, h⟩; rw [heN] at ht; exact Bool.noConfusion ht
        -- Form A = W \ e, B = (W / e) \ q, V = (W / e) / q and apply triangle_split_mac!
        let A := deleteElem W e
        let B := deleteElem (contractElem W e) q
        let V := contractElem (contractElem W e) q
        have hA_rk : A.rank = 5 := by rw [deleteElem_rank_of_not_coloop W (hWcol e), hWr]
        have hA_pb : pullback f A = R8Matroid := by
          rw [← hWpb]; apply finMatroid_ext; intro S
          change W.rk (erase (imgSubset f S) e) = W.rk (imgSubset f S)
          congr 1; apply subset_ext; intro z; unfold erase
          by_cases hze : z = e
          · subst hze; simp; cases h : imgSubset f S z; rfl; exfalso
            unfold imgSubset at h; rw [List.any_eq_true] at h; obtain ⟨i, _, hi⟩ := h
            exact he_out i (of_decide_eq_true ((Bool.and_eq_true _ _).mp hi).2)
          · simp [hze]
        have hA_nl : nonloops A = erase (nonloops W) e := by
          apply subset_ext; intro z; unfold nonloops A erase
          by_cases hze : z = e
          · subst hze; rw [deleteElem_rk]
            have her : erase (sing z) z = emptySet := by
              apply subset_ext; intro w; unfold erase sing emptySet; by_cases h : w = z <;> simp [h]
            rw [her, rk_empty]; simp
          · rw [deleteElem_rk]
            have her : erase (sing z) e = sing z := by
              apply subset_ext; intro w; unfold erase sing
              by_cases h : w = z
              · subst h; simp [hze]
              · simp [h]
            rw [her]; simp [hze]
        have hA_pf : depCount A 2 = 0 := by
          unfold depCount
          have aux : ∀ l : List (Subset n),
              l.countP (fun S => decide (sub S (nonloops A)) && !A.isIndep S && decide (card S = 2)) ≤
              l.countP (fun S => decide (sub S (nonloops W)) && !W.isIndep S && decide (card S = 2)) := by
            intro l; induction l with
            | nil => exact Nat.le_refl 0
            | cons S r ihr =>
              rw [List.countP_cons, List.countP_cons]
              cases h1 : decide (sub S (nonloops A)) && !A.isIndep S && decide (card S = 2)
              · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
              · have ⟨h12, hc⟩ := (Bool.and_eq_true _ _).mp h1
                have ⟨hsubA, hdepA⟩ := (Bool.and_eq_true _ _).mp h12
                have hSe : S e = false := by
                  cases h : S e; rfl; exfalso
                  have := of_decide_eq_true hsubA e h; rw [hA_nl] at this; unfold erase at this; simp at this
                have hsubW : sub S (nonloops W) := fun z hz => by
                  have := of_decide_eq_true hsubA z hz; rw [hA_nl] at this; exact erase_sub (nonloops W) e z this
                have herS : erase S e = S := by
                  apply subset_ext; intro z; unfold erase
                  by_cases h : z = e
                  · subst h; simp [hSe]
                  · simp [h]
                have hind_eq : A.isIndep S = W.isIndep S := by
                  unfold FinMatroid.isIndep A; rw [deleteElem_rk, herS]
                rw [hind_eq] at hdepA
                have h2 : (decide (sub S (nonloops W)) && !W.isIndep S && decide (card S = 2)) = true := by
                  simp [hsubW, hdepA, of_decide_eq_true hc]
                simp only [h2, ↓reduceIte]; omega
          have := aux (allSubsets n); unfold depCount at hWpf; omega
        have hA_drop : card (sdiff (nonloops A) Nset) + 1 = card (sdiff (nonloops W) Nset) := by
          have heq' : sdiff (nonloops A) Nset = erase (sdiff (nonloops W) Nset) e := by
            apply subset_ext; intro z; rw [hA_nl]; unfold sdiff erase; dsimp only
            cases nonloops W z <;> cases Nset z <;> cases decide (z = e) <;> rfl
          rw [heq']; exact card_erase_of_true (by unfold sdiff; simp [(mem_nonloops_iff W e).mpr he_nl, heN])
        have hA_mac : IsMacSeq 5 (fun j => (A.gCoeff j).toNat) := ih A hA_rk hA_pf hA_pb (by omega)
        have hA_g4 : 0 ≤ A.gCoeff 4 := by
          have := (r8_spanning_ext_g4_ge_two A hA_rk hA_pf ⟨f, hf_inj, hA_pb⟩).2; omega
        -- Check B and V!
        have hWe_rk : (contractElem W e).rank = 4 := by have := contractElem_rank_of_not_loop W he_nl; omega
        have hWe_col : IsColoopless (contractElem W e) := coloopless_contractElem hWcol e
        have hB_rk : B.rank = 4 := by rw [deleteElem_rank_of_not_coloop (contractElem W e) (hWe_col q), hWe_rk]
        have hq_nl_We : ¬ IsLoop (contractElem W e) q := by
          unfold IsLoop; rw [contractElem_rk, (not_isLoop_iff_rk_one W e).mp he_nl]
          have hu : ins e (sing q) = union (sing e) (sing q) := by apply subset_ext; intro z; simp [ins, union, sing]
          rw [hu, hpair2W e q he_nl hq_nl heq]; omega
        have hV_rk : V.rank = 3 := by
          have := contractElem_rank_of_not_loop (contractElem W e) hq_nl_We
          change V.rank + 1 = (contractElem W e).rank at this; omega
        have hV_col : IsColoopless V := coloopless_contractElem hWe_col q
        have hV_mac : IsMacSeq 3 (fun j => (V.gCoeff j).toNat) := (rank3_coloopless_mac V hV_rk hV_col).2.2
        have hB_cert : 5 ≤ classCount B ∧ 0 ≤ B.gCoeff 3 := by
          have hcore := r8_core_sign_cert W hWr hWpf f hf_inj hWpb e he_nl he_out
          rcases hq_cases with hqN | ⟨hpN, hqN⟩
          · apply hcore.1 B hB_rk
            apply finMatroid_ext; intro S; unfold B; rw [restrictSub_rk, restrictSub_rk, deleteElem_rk]
            congr 1; apply subset_ext; intro z
            show ((S z && Nset z) && !decide (z = q)) = (S z && Nset z)
            by_cases hzq : z = q
            · subst hzq; simp [hqN]
            · simp [hzq]
          · obtain ⟨p0, rfl⟩ := (hNset_iff p).mp hpN
            obtain ⟨q0, rfl⟩ := (hNset_iff q).mp hqN
            have hpq0 : p0 ≠ q0 := fun h => hpq (by rw [h])
            have hpar0 : (pullback f (contractElem W e)).rk (union (sing p0) (sing q0)) = 1 := by
              change (contractElem W e).rk (imgSubset f (union (sing p0) (sing q0))) = 1
              rw [contractElem_rk]
              have himg_pq : imgSubset f (union (sing p0) (sing q0)) = union (sing (f p0)) (sing (f q0)) := by
                apply subset_ext; intro y; unfold imgSubset union sing
                by_cases hyp : y = f p0
                · subst hyp; simp only [decide_true, Bool.true_or]; rw [List.any_eq_true]; exact ⟨p0, List.mem_finRange p0, by simp⟩
                · by_cases hyq : y = f q0
                  · subst hyq; simp only [decide_true, Bool.or_true]; rw [List.any_eq_true]; exact ⟨q0, List.mem_finRange q0, by simp⟩
                  · simp only [decide_eq_false hyp, decide_eq_false hyq, Bool.or_self]
                    rw [List.any_eq_false]; intro j _
                    cases h1 : decide (j = p0)
                    · cases h2 : decide (j = q0)
                      · simp
                      · rw [of_decide_eq_true h2]; simp [Ne.symm hyq]
                    · rw [of_decide_eq_true h1]; simp [Ne.symm hyp]
              have hu : ins e (union (sing (f p0)) (sing (f q0))) = ins e (ins (f p0) (sing (f q0))) := by
                apply subset_ext; intro z; simp [ins, union, sing]
              rw [himg_pq, hu, htri, (not_isLoop_iff_rk_one W e).mp he_nl]
            exact hcore.2 p0 q0 hpq0 hpar0 B hB_rk rfl
        have hB_mac : IsMacSeq 4 (fun j => (B.gCoeff j).toNat) :=
          rank4_mac_lemma B hB_rk hB_cert.1 hB_cert.2
        exact (triangle_split_mac W hWr hWcol hWpf hep heq hpq he_nl hp_nl hq_nl htri).2.2
          hA_g4 hB_cert.2 hA_mac hB_mac hV_mac
  exact hind (card (sdiff (nonloops T) Nset)) T hr hpf hf_pb (Nat.le_refl _)

/-- **Case 2 Main Theorem (Simple Saturated Class `S_5` + Arbitrary Parallel Extensions & Loops)**:
    Every finite rank-5 matroid `M` for which every basis sees a marked `R_8` restriction
    (equivalently `si(M) ∈ S_5`) satisfies `HasPureHVector M`. -/
theorem stanley_rank5_case2_of_all_bases_r8 {n : Nat} (M : FinMatroid n) (hr : M.rank = 5)
    (hall : ∀ B : Subset n, IsBasis M B → HasMarkedR8 M B) :
    HasPureHVector M := by
  obtain ⟨m, P, proj, hP_simple, hP_rank, hsurj, hrk, hbasis_iff, hbasis_lift⟩ := simplification_exists M
  rw [hr] at hP_rank
  have hP_inS5 : InS5 P := by
    refine ⟨hP_simple, hP_rank, fun BP hBP => ?_⟩
    obtain ⟨B, hBM, hBeq⟩ := hbasis_lift BP hBP
    have hiff := (hbasis_iff B hBM).2
    rw [hBeq] at hiff
    exact hiff.mp (hall B hBM)
  have hP_cog6 : CogirthGe P 6 := cogirth_ge_six_of_inS5 hP_inS5
  have hP_pf : depCount P 2 = 0 := by
    unfold depCount
    have aux : ∀ l : List (Subset m),
        l.countP (fun A => decide (sub A (nonloops P)) && !P.isIndep A && decide (card A = 2)) = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons A r ih =>
        rw [List.countP_cons, ih]
        cases hc : decide (card A = 2)
        · simp
        · have hAc2 : card A = 2 := of_decide_eq_true hc
          obtain ⟨a, ha, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := A) (by rw [card_empty]; omega)
          have hcer := card_erase_of_true ha
          obtain ⟨b, hb, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := erase A a) (by rw [card_empty]; omega)
          have hbA := erase_sub A a b hb
          have hab : a ≠ b := by unfold erase at hb; intro h; subst h; simp at hb
          have hAeq : A = union (sing a) (sing b) := by
            have hsub : sub (union (sing a) (sing b)) A := fun z hz => by
              unfold union sing at hz
              exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by rw [of_decide_eq_true h]; exact ha)
                                                      (fun h => by rw [of_decide_eq_true h]; exact hbA)
            have hc2 : card (union (sing a) (sing b)) = 2 := by
              have hu : union (sing a) (sing b) = ins a (sing b) := by apply subset_ext; intro z; simp [union, ins, sing]
              rw [hu, card_ins_of_false (by unfold sing; simp [hab]), card_sing]
            exact (eq_of_sub_of_card_eq hsub (by omega)).symm
          have hind : P.isIndep A = true := by
            rw [isIndep_iff, hAc2, hAeq]; exact hP_simple.2 a b hab
          simp [hind]
    exact aux (allSubsets m)
  apply nested_colex_lift M P proj hsurj hrk
  · -- Condition 1: 0 ≤ (contractSub P I).gCoeff j for all independent I and j ≤ P.rank - card I
    intro I hI j hj
    have hPI_rk : (contractSub P I).rank = 5 - card I := by
      rw [contractSub_rank_of_indep P hI, hP_rank]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [gCoeff_zero]; omega
    · apply gCoeff_nonneg_of_cogirth (contractSub P I) (by omega) hj1 (by omega)
      exact cogirthGe_mono (by omega) (cogirthGe_contractSub hP_cog6 I)
  · -- Condition 2: IsMacSeq (P.rank - card I) for every independent I
    intro I hI
    have hPI_rk : (contractSub P I).rank = 5 - card I := by
      rw [contractSub_rank_of_indep P hI, hP_rank]
    have hI_le5 : card I ≤ 5 := by
      have := (isIndep_iff P I).mp hI; have := rk_le_rank P I; omega
    have hPI_cog6 : CogirthGe (contractSub P I) 6 := cogirthGe_contractSub hP_cog6 I
    have hPI_col : IsColoopless (contractSub P I) :=
      (cogirthGe_two_iff_coloopless _).mp (cogirthGe_mono (by omega) hPI_cog6)
    rw [hP_rank]
    have hcases : card I = 5 ∨ card I = 4 ∨ card I = 3 ∨ card I = 2 ∨ card I = 1 ∨ card I = 0 := by omega
    rcases hcases with hc5 | hc4 | hc3 | hc2 | hc1 | hc0
    · rw [hc5]; refine ⟨by change ((contractSub P I).hCoeff 0).toNat = 1; rw [hCoeff_zero]; rfl, fun j hj1 hj0 => by omega⟩
    · rw [hc4]; refine ⟨by change ((contractSub P I).hCoeff 0).toNat = 1; rw [hCoeff_zero]; rfl, fun j hj1 hj0 => by omega⟩
    · rw [hc3]; refine ⟨by change ((contractSub P I).hCoeff 0).toNat = 1; rw [hCoeff_zero]; rfl, fun j hj1 hj2 => ?_⟩
      have hj_eq : j = 1 := by omega
      subst hj_eq
      have hg1 : 0 ≤ (contractSub P I).gCoeff 1 :=
        gCoeff_nonneg_of_cogirth (contractSub P I) (by omega) (by omega) (by omega) (cogirthGe_mono (by omega) hPI_cog6)
      exact gCoeff_two_le_mac_one (contractSub P I) (by omega) hg1
    · rw [hc2]; exact (rank3_coloopless_mac (contractSub P I) (by omega) hPI_col).2.2
    · rw [hc1]
      obtain ⟨e, heI, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := I) (by rw [card_empty]; omega)
      have hIeq : I = sing e := (eq_of_sub_of_card_eq (fun z hz => by rw [of_decide_eq_true hz]; exact heI) (by rw [card_sing]; omega)).symm
      rw [hIeq]
      have hcon_eq : contractSub P (sing e) = contractElem P e := rfl
      rw [hcon_eq]
      have h7 := inS5_contract_seven_classes hP_inS5 e
      have hcc7 := classCount_ge_of_hasAtLeastClasses h7
      have hg3 : 0 ≤ (contractElem P e).gCoeff 3 :=
        gCoeff_nonneg_of_cogirth (contractElem P e) (by rw [← hcon_eq, ← hIeq]; omega) (by omega) (by rw [← hcon_eq, ← hIeq]; omega)
          (cogirthGe_mono (by omega) (cogirthGe_contractElem hP_cog6 e))
      exact rank4_mac_lemma (contractElem P e) (by rw [← hcon_eq, ← hIeq]; omega) (by omega) hg3
    · rw [hc0]
      have hIeq : I = emptySet := card_eq_zero_iff.mp hc0
      have hcon_eq : contractSub P I = P := by
        rw [hIeq]; apply finMatroid_ext; intro X
        change P.rk (union X emptySet) - P.rk emptySet = P.rk X
        rw [rk_empty, Nat.sub_zero]; congr 1; apply subset_ext; intro z; simp [union, emptySet]
      rw [hcon_eq]
      exact quintic_mac_of_spanning_r8 P hP_rank hP_pf (hasSpanningR8_of_inS5 hP_inS5)
  · -- Condition 3: Contraction nesting (P / (ins e I)).gCoeff j ≤ (P / I).gCoeff j
    intro I e hI heI hIe j hj
    have hPI_rk : (contractSub P I).rank = 5 - card I := by
      rw [contractSub_rank_of_indep P hI, hP_rank]
    have hcon_eq : contractSub P (ins e I) = contractElem (contractSub P I) e := by
      apply finMatroid_ext; intro X
      rw [contractElem_rk]
      change P.rk (union X (ins e I)) - P.rk (ins e I) =
        (P.rk (union (ins e X) I) - P.rk I) - (P.rk (union (sing e) I) - P.rk I)
      have hu1 : union X (ins e I) = union (ins e X) I := by
        apply subset_ext; intro z; unfold union ins; cases X z <;> cases I z <;> cases decide (z = e) <;> rfl
      have hu2 : union (sing e) I = ins e I := by
        apply subset_ext; intro z; unfold union sing ins; rfl
      have hle1 : P.rk I ≤ P.rk (ins e I) := P.rk_mono I (ins e I) (sub_ins e I)
      have hle2 : P.rk (ins e I) ≤ P.rk (union (ins e X) I) := P.rk_mono (ins e I) (union (ins e X) I) (fun z hz => by
        unfold ins at hz; unfold union ins
        exact ((Bool.or_eq_true _ _).mp hz).elim (fun h => by simp [h]) (fun h => by simp [h]))
      rw [hu1, hu2]; omega
    rw [hcon_eq]
    have he_nl : ¬ IsLoop (contractSub P I) e := by
      unfold IsLoop
      change P.rk (union (sing e) I) - P.rk I ≠ 0
      have hu : union (sing e) I = ins e I := by apply subset_ext; intro z; unfold union sing ins; rfl
      rw [hu, (isIndep_iff P (ins e I)).mp hIe, (isIndep_iff P I).mp hI, card_ins_of_false heI]; omega
    exact gCoeff_contractElem_le_of_cogirth (contractSub P I) he_nl (by omega)
      (cogirthGe_mono (by omega) (cogirthGe_contractSub hP_cog6 I))

end StanleyRank5.TriangleSplitAndCase2
