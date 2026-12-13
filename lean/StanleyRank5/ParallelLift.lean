import StanleyRank5.GeneralRank

namespace StanleyRank5.FullPaper

open StanleyRank5.SpecGate StanleyRank5.MatroidBasic StanleyRank5.NestedColex
open StanleyRank5.Macaulay StanleyRank5.Colex StanleyRank5.CircuitAndSign
open StanleyRank5.Rank4Lemma StanleyRank5.TriangleSplitAndCase2

variable {n : Nat}

variable {m : Nat}

theorem extension_rank {P : FinMatroid m} {M : FinMatroid n}
    (h : ParallelExtension P M) : M.rank = P.rank := by
  obtain ⟨π, hs, hr⟩ := h
  have he : imgOpt π fullSet = fullSet := by
    apply subset_ext
    intro e
    obtain ⟨v, hv⟩ := hs e
    exact (imgOpt_mem_iff _ _ _).mpr ⟨v, rfl, hv⟩
  unfold FinMatroid.rank
  rw [hr, he]

theorem extension_contract {P : FinMatroid m} {M : FinMatroid n}
    (h : ParallelExtension P M) (J : Subset n) :
    ∃ I, ParallelExtension (contractSub P I) (contractSub M J) := by
  obtain ⟨π, hs, hr⟩ := h
  refine ⟨imgOpt π J, π, hs, ?_⟩
  intro A
  change M.rk (union A J) - M.rk J =
    P.rk (union (imgOpt π A) (imgOpt π J)) - P.rk (imgOpt π J)
  rw [hr, hr, imgOpt_union]

theorem contract_count_le (M : FinMatroid n) (C : Subset n) :
    nonloopCount (contractSub M C) ≤ nonloopCount M := by
  rw [← card_nonloops, ← card_nonloops]
  apply card_mono
  intro x hx
  rw [mem_nonloops_iff] at hx ⊢
  intro hl
  apply hx
  change M.rk (union (sing x) C) - M.rk C = 0
  change M.rk (ins x C) - M.rk C = 0
  rw [rk_ins_of_loop M hl, Nat.sub_self]

theorem projection_sing (π : Fin n → Option (Fin m)) {x : Fin n} {e : Fin m}
    (hx : π x = some e) : imgOpt π (sing x) = sing e := by
  apply subset_ext
  intro y
  apply Bool.eq_iff_iff.mpr
  rw [imgOpt_mem_iff]
  constructor
  · rintro ⟨v, hv, he⟩
    have h : v = x := of_decide_eq_true hv
    subst v
    rw [hx] at he
    injection he with hey
    exact decide_eq_true hey.symm
  · intro hy
    have h : y = e := of_decide_eq_true hy
    subst y
    exact ⟨x, by simp [sing], hx⟩

theorem point_image {P : FinMatroid m} {M : FinMatroid n} {π : Fin n → Option (Fin m)}
    (hr : ∀ A, M.rk A = P.rk (imgOpt π A)) {x : Fin n} (hx : ¬ IsLoop M x) :
    ∃ e, π x = some e ∧ ¬ IsLoop P e := by
  cases h : π x with
  | none =>
    have he : imgOpt π (sing x) = emptySet := by
      apply subset_ext
      intro y
      apply Bool.eq_iff_iff.mpr
      rw [imgOpt_mem_iff]
      simp [sing, h, emptySet]
    exfalso
    apply hx
    unfold IsLoop
    rw [hr, he, rk_empty]
  | some e =>
    refine ⟨e, rfl, ?_⟩
    unfold IsLoop at hx
    rw [hr, projection_sing π h] at hx
    exact hx

theorem projection_stats {P : FinMatroid m} {M : FinMatroid n} {π : Fin n → Option (Fin m)}
    (hs : ∀ e, ∃ v, π v = some e) (hr : ∀ A, M.rk A = P.rk (imgOpt π A))
    (hu : ∀ x y, ¬ IsLoop M x → π x = π y → x = y)
    (hp : 0 < P.rank) : ∀ j, P.gCoeff j = M.gCoeff j := by
  obtain ⟨a, _⟩ := exists_nonloop_of_rank_pos P hp
  let f : Fin m → Fin n := fun e => Classical.choose (hs e)
  let g : Fin n → Fin m := fun x => (π x).getD a
  have hf : ∀ e, π (f e) = some e := fun e => Classical.choose_spec (hs e)
  have hfg : ∀ e, nonloops P e = true → nonloops M (f e) = true ∧ g (f e) = e := by
    intro e he
    rw [mem_nonloops_iff] at he ⊢
    unfold IsLoop
    rw [hr, projection_sing π (hf e)]
    exact ⟨he, by simp [g, hf]⟩
  have hgf : ∀ x, nonloops M x = true → nonloops P (g x) = true ∧ f (g x) = x := by
    intro x hx
    rw [mem_nonloops_iff] at hx
    obtain ⟨e, he, hn⟩ := point_image hr hx
    have hg : g x = e := by simp [g, he]
    rw [hg, mem_nonloops_iff]
    exact ⟨hn, (hu x (f e) hx (he.trans (hf e).symm)).symm⟩
  have hi : ∀ A, sub A (nonloops P) → M.rk (imgSubset f A) = P.rk A := by
    intro A _
    rw [hr]
    congr 1
    apply subset_ext
    intro y
    apply Bool.eq_iff_iff.mpr
    rw [imgOpt_mem_iff]
    constructor
    · rintro ⟨x, hx, he⟩
      unfold imgSubset at hx
      rw [List.any_eq_true] at hx
      obtain ⟨z, _, hz⟩ := hx
      have h := (Bool.and_eq_true _ _).mp hz
      rw [← of_decide_eq_true h.2, hf] at he
      injection he with hzy
      rw [← hzy]; exact h.1
    · intro hy
      refine ⟨f y, ?_, hf y⟩
      unfold imgSubset
      rw [List.any_eq_true]
      exact ⟨y, List.mem_finRange _, by simp [hy]⟩
  exact (stats_eq_of_nonloop_bij P M f g hfg hgf hi).2.2.2

/-- Deleting a duplicate retains a surjective projection on the same ground type. -/
theorem drop_copy {P : FinMatroid m} {M : FinMatroid n} {π : Fin n → Option (Fin m)}
    (hs : ∀ e, ∃ v, π v = some e) (hr : ∀ A, M.rk A = P.rk (imgOpt π A))
    {p q : Fin n} (hpq : p ≠ q) (he : π p = π q) :
    ParallelExtension P (deleteElem M q) := by
  let ρ := fun x => if x = q then none else π x
  refine ⟨ρ, ?_, ?_⟩
  · intro e
    obtain ⟨v, hv⟩ := hs e
    by_cases h : v = q
    · subst v; exact ⟨p, by simp [ρ, hpq, he, hv]⟩
    · exact ⟨v, by simp [ρ, h, hv]⟩
  · intro A
    rw [deleteElem_rk, hr]
    congr 1
    apply subset_ext
    intro e
    apply Bool.eq_iff_iff.mpr
    rw [imgOpt_mem_iff, imgOpt_mem_iff]
    constructor
    · rintro ⟨v, hv, h⟩
      simp [erase] at hv
      exact ⟨v, hv.1, by simp [ρ, hv.2, h]⟩
    · rintro ⟨v, hv, h⟩
      by_cases heq : v = q
      · simp [ρ, heq] at h
      · exact ⟨v, by simp [erase, hv, heq], by simpa [ρ, heq] using h⟩

/-- The numerical form of adjoining the monomials x times a nested ideal. -/
theorem add_copy_mac {M T U : FinMatroid n} (ht : T.rank = M.rank)
    (hu : U.rank + 1 = M.rank) (ho : HasOSequenceGVector T)
    (ho' : HasOSequenceGVector U) (hn : ∀ i, i < T.rank → U.gCoeff i ≤ T.gCoeff i)
    (hd : ∀ i, M.gCoeff (i + 1) = T.gCoeff (i + 1) + U.gCoeff i) :
    HasOSequenceGVector M ∧ ∀ i, i ≤ M.rank → T.gCoeff i ≤ M.gCoeff i := by
  have hle : ∀ i, i ≤ M.rank → T.gCoeff i ≤ M.gCoeff i := by
    intro i hi
    cases i with
    | zero => rw [gCoeff_zero, gCoeff_zero]; omega
    | succ i => have := ho'.1 i (by omega); rw [hd]; omega
  have hnn : ∀ i, i ≤ M.rank → 0 ≤ M.gCoeff i :=
    fun i hi => Int.le_trans (ho.1 i (by omega)) (hle i hi)
  have he : ∀ i, i < M.rank → (M.gCoeff (i + 1)).toNat =
      (T.gCoeff (i + 1)).toNat + (U.gCoeff i).toNat := by
    intro i hi
    have := ho.1 (i + 1) (by omega)
    have := ho'.1 i (by omega)
    rw [hd]; omega
  refine ⟨⟨hnn, by simp [gCoeff_zero], ?_⟩, hle⟩
  intro j hj hlt
  by_cases h1 : j = 1
  · subst j; exact gCoeff_two_le_mac_one M (by omega) (hnn 1 (by omega))
  have hT := ho.2.2 j hj (by omega)
  have hU := ho'.2.2 (j - 1) (by omega) (by omega)
  rw [show j - 1 + 1 = j by omega] at hU
  dsimp only at hT hU
  have hn' := hn j (by omega)
  have hb : (U.gCoeff j).toNat ≤ min (T.gCoeff j).toNat (mac (j - 1) (U.gCoeff (j - 1)).toNat) :=
    by rw [Nat.min_def]; split <;> omega
  have hmac := mac_add_min (d := j) (by omega) (T.gCoeff j).toNat (U.gCoeff (j - 1)).toNat
  have he' := he (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at he'
  dsimp only
  rw [he j hlt, he']
  omega

theorem extension_g {P : FinMatroid m} {M : FinMatroid n} (hp : ParallelExtension P M)
    (hg : ∀ I, HasOSequenceGVector (contractSub P I)) :
    HasOSequenceGVector M ∧ ∀ j, j ≤ M.rank → P.gCoeff j ≤ M.gCoeff j := by
  have aux : ∀ k (T : FinMatroid n) (Q : FinMatroid m), nonloopCount T ≤ k →
      ParallelExtension Q T → (∀ I, HasOSequenceGVector (contractSub Q I)) →
      HasOSequenceGVector T ∧ ∀ j, j ≤ T.rank → Q.gCoeff j ≤ T.gCoeff j := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro T Q hk he hQ
      have ht := extension_rank he
      by_cases hz : Q.rank = 0
      · have h0 : T.rank = 0 := by omega
        refine ⟨⟨?_, by simp [gCoeff_zero], ?_⟩, ?_⟩
        · intro i hi; rw [show i = 0 by omega, gCoeff_zero]; omega
        · intro i _ hi; omega
        · intro i hi; rw [show i = 0 by omega, gCoeff_zero, gCoeff_zero]; omega
      obtain ⟨π, hs, hr⟩ := he
      by_cases hdup : ∃ p q, p ≠ q ∧ ¬ IsLoop T p ∧ π p = π q
      · obtain ⟨p, q, hpq, hpn, hπ⟩ := hdup
        obtain ⟨e, hpe, hne⟩ := point_image hr hpn
        have hqe := hπ.symm.trans hpe
        have hqn : ¬ IsLoop T q := by
          unfold IsLoop; rw [hr, projection_sing π hqe]; exact hne
        have hpar : T.rk (union (sing p) (sing q)) = 1 := by
          rw [hr, imgOpt_union, projection_sing π hpe, projection_sing π hqe]
          have hu : union (sing e) (sing e) = sing e := by
            apply subset_ext; intro x; simp [union]
          rw [hu]; exact (not_isLoop_iff_rk_one _ _).mp hne
        let D := deleteElem T q
        have hd : ParallelExtension Q D := drop_copy hs hr hpq hπ
        have hdr : D.rank = T.rank := (extension_rank hd).trans ht.symm
        have hnc : ¬ IsColoop T q := by
          intro hc
          have hd' : D.rank + 1 = T.rank := deleteElem_rank_of_coloop T hc
          omega
        have hpd : ¬ IsLoop D p := by
          unfold IsLoop D
          rw [deleteElem_rk, erase_eq_self (show sing p q = false by simp [sing, Ne.symm hpq])]
          exact hpn
        have hlt : nonloopCount D < k := Nat.lt_of_lt_of_le (nonloopCount_deleteElem_lt T hqn) hk
        have idel := ih _ hlt D Q (Nat.le_refl _) hd hQ
        have hall : ∀ C, HasOSequenceGVector (contractSub D C) := by
          intro C
          obtain ⟨I, hi⟩ := extension_contract hd C
          refine (ih _ hlt (contractSub D C) (contractSub Q I) (contract_count_le D C) hi ?_).1
          intro J
          rw [contract_union]; exact hQ _
        have hstep : ∀ j, j < D.rank → (contractElem D p).gCoeff j ≤ D.gCoeff j :=
          fun _ hj => contraction_step hpd hj (fun C _ _ => (hall C).1)
        have hcr := contractElem_rank_of_not_loop D hpd
        have heq : contractElem D p = contractElem T q :=
          contractElem_deleteElem_of_parallel T hpq hpn hqn hpar
        have hsum : ∀ i, T.gCoeff (i + 1) = D.gCoeff (i + 1) + (contractElem D p).gCoeff i := by
          intro i
          rw [heq, gCoeff_del_contract T hqn hnc, ite_eq_left (show 1 ≤ i + 1 by omega), Nat.add_sub_cancel]
        have hres := add_copy_mac (U := contractElem D p) hdr (by omega) idel.1 (hall (sing p)) hstep hsum
        exact ⟨hres.1, fun i hi => Int.le_trans (idel.2 i (by omega)) (hres.2 i hi)⟩
      · have hu : ∀ x y, ¬ IsLoop T x → π x = π y → x = y := by
          intro x y hx hxy
          by_cases h : x = y
          · exact h
          · exact False.elim (hdup ⟨x, y, h, hx, hxy⟩)
        have heq := projection_stats hs hr hu (by omega)
        have ho := hQ emptySet
        rw [contract_empty] at ho
        constructor
        · unfold HasOSequenceGVector
          rw [ht, ← funext heq]; exact ho
        · intro j _; rw [heq]; exact Int.le_refl _
  exact aux _ M P (Nat.le_refl _) hp hg

theorem lift_all {P : FinMatroid m} {M : FinMatroid n} (h : LiftConditions P)
    (he : ParallelExtension P M) :
    ExtensionConclusion M ∧ (PositiveContractions P → PositiveContractions M) := by
  have hall : ∀ I, HasOSequenceGVector (contractSub P I) := by
    intro I
    obtain ⟨A, hi, heq⟩ := contract_basis P I
    rw [heq]; exact (h A hi).2.1
  have hsub : ∀ I J, HasOSequenceGVector (contractSub (contractSub P I) J) := by
    intro I J; rw [contract_union]; exact hall _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨π, hs, hr⟩ := he
    apply nested_colex_lift M P π hs hr
    · intro I hi j hj
      apply (hall I).1
      rw [contractSub_rank_of_indep P hi]; exact hj
    · intro I hi
      rw [← contractSub_rank_of_indep P hi]; exact (hall I).2
    · exact fun I e hi => (h I hi).2.2 e
  · intro J
    obtain ⟨I, hi⟩ := extension_contract he J
    exact (extension_g hi (hsub I)).1
  · intro hpos J j hj
    obtain ⟨I, hi⟩ := extension_contract he J
    have hr := extension_rank hi
    have hpositive := hpos I j (by omega)
    have hbound := (extension_g hi (hsub I)).2 j hj
    omega

theorem lem_lift_strengthened : Lemma8_1_Statement :=
  fun _ _ _ h _ _ he => (lift_all h he).1

end StanleyRank5.FullPaper
