import StanleyRank5.ActivitySwap

namespace StanleyRank5.FullPaper

open StanleyRank5.SpecGate StanleyRank5.MatroidBasic StanleyRank5.NestedColex
open StanleyRank5.Macaulay StanleyRank5.Colex StanleyRank5.CircuitAndSign
open StanleyRank5.Rank4Lemma StanleyRank5.TriangleSplitAndCase2

variable {n : Nat}

theorem point_class {M : FinMatroid n} {x : Fin n} (hx : nonloops M x = true) :
    ∃ F, F ∈ flatsOfRank M 1 ∧ F x = true ∧
      ∀ G ∈ flatsOfRank M 1, G x = true → G = F := by
  have h1 := (not_isLoop_iff_rk_one _ _).mp ((mem_nonloops_iff _ _).mp hx)
  refine ⟨inter (cl M (sing x)) (nonloops M), ?_, ?_, ?_⟩
  · rw [← h1]; exact inter_cl_nonloops_mem_flatsOfRank M
  · simp [inter, sub_cl M (sing x) x (by simp [sing]), hx]
  · intro G hg hgx
    exact flat_unique_of_sub_rk M hg (A := sing x) (fun y hy => by rw [of_decide_eq_true hy]; exact hgx) h1

theorem basis_class_count {M : FinMatroid n} {B : Subset n} (hB : IsBasis M B) :
    M.rank = classCount M ↔ ∀ F ∈ flatsOfRank M 1, ∃ x, B x = true ∧ F x = true := by
  have he : card B = sumNat ((flatsOfRank M 1).map (fun F => card (inter B F))) := by
    apply countP_eq_sumNat_of_partition (List.finRange n) (flatsOfRank M 1) (flatsOfRank_nodup M 1)
      B (fun F => inter B F)
    · intro x _ hx
      obtain ⟨F, hf, hfx, hu⟩ := point_class (sub_nonloops_of_isIndep M hB.1 x hx)
      exact ⟨F, hf, by simp [inter, hx, hfx], fun G hg h => hu G hg (inter_sub_right B G x h)⟩
    · exact fun F _ x _ h => inter_sub_left B F x h
  have hle : ∀ F ∈ flatsOfRank M 1, card (inter B F) ≤ 1 := by
    intro F hF
    have hr := ((mem_flatsOfRank _ _ _).mp hF).2.1
    have h := (isIndep_iff _ _).mp (indep_subset M hB.1 (inter_sub_left B F))
    have := M.rk_mono _ _ (inter_sub_right B F)
    omega
  have ht := tight_sum_nat hle
  rw [← he, hB.2, sumNat_map_const, Nat.mul_one] at ht
  apply Iff.trans ht
  constructor
  · intro h F hf
    obtain ⟨x, hx, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := inter B F)
      (by rw [card_empty, h F hf]; omega)
    exact ⟨x, (Bool.and_eq_true _ _).mp hx⟩
  · intro h F hf
    obtain ⟨x, hb, hx⟩ := h F hf
    have he' := card_erase_of_true (A := inter B F) (e := x) (by simp [inter, hb, hx])
    have := hle F hf
    omega

theorem covered_by_basis {M : FinMatroid n} {B : Subset n} (hB : IsBasis M B)
    {x : Fin n} (hx : nonloops M x = true) (ho : B x = false) :
    ∃ b, B b = true ∧ replSet M B b x = true := by
  have hd : M.isIndep (ins x B) = false := by
    have := rk_le_rank M (ins x B)
    exact decide_eq_false (by rw [card_ins_of_false ho, hB.2]; omega)
  obtain ⟨C, hs, hc, hcx, _⟩ := fundamental_circuit M hB.1 hd
  have h2 := circuit_card_ge_two_of_nonloop M ((mem_nonloops_iff _ _).mp hx) hc hcx
  obtain ⟨b, hb, hne⟩ := exists_mem_sdiff_of_card_lt (A := sing x) (B := C)
    (by rw [card_sing]; omega)
  have hbx : b ≠ x := of_decide_eq_false hne
  exact ⟨b, by simpa [ins, hbx] using hs b hb, mem_replSet_of_circuit M hB ho hc hs hb hbx⟩

theorem same_class_meets {M : FinMatroid n} {B F : Subset n} (hB : IsBasis M B)
    (hf : F ∈ flatsOfRank M 1) {x b : Fin n} (hx : F x = true) (hb : B b = true)
    (hp : M.rk (union (sing b) (sing x)) = 1) : F b = true := by
  have hn := sub_nonloops_of_isIndep M hB.1 b hb
  have hxn := ((mem_flatsOfRank _ _ _).mp hf).1 x hx
  have hr := (not_isLoop_iff_rk_one _ _).mp ((mem_nonloops_iff _ _).mp hxn)
  have he := flat_unique_of_sub_rk M hf (A := sing x)
    (fun y hy => by rw [of_decide_eq_true hy]; exact hx) hr
  have hc : cl M (sing x) b = true := decide_eq_true
    (show M.rk (ins b (sing x)) = M.rk (sing x) from hp.trans hr.symm)
  rw [he]
  simp [inter, hc, hn]

theorem replacement_unique_class {M : FinMatroid n} {B F : Subset n} (hB : IsBasis M B)
    (hf : F ∈ flatsOfRank M 1) {b d x : Fin n} (hb : B b = true)
    (hfb : F b = true) (hx : F x = true) (hd : B d = true) (hr : replSet M B d x = true) :
    b = d := by
  by_cases h : b = d
  · exact h
  have hn := (mem_nonloops_iff M b).mp (sub_nonloops_of_isIndep M hB.1 b hb)
  have he := flat_unique_of_sub_rk M hf (A := sing b)
    (fun y hy => by rw [of_decide_eq_true hy]; exact hfb) ((not_isLoop_iff_rk_one _ _).mp hn)
  rw [he] at hx
  have hsub : sub (sing b) (erase B d) :=
    fun y hy => by rw [of_decide_eq_true hy]; simp [erase, hb, h]
  have hcl : M.rk (ins x (erase B d)) = M.rk (erase B d) :=
    of_decide_eq_true (cl_mono M hsub x ((Bool.and_eq_true _ _).mp hx).1)
  have htop := exchange_rank hr
  have hsize := card_erase_of_true hd
  rw [hB.2] at hsize
  have := M.rk_le_card (erase B d)
  omega

theorem basis_class_subset {M : FinMatroid n} {B F : Subset n} (hB : IsBasis M B)
    (hf : F ∈ flatsOfRank M 1) {b : Fin n} (hb : B b = true) (hfb : F b = true) :
    sub F (ins b (replSet M B b)) := by
  intro x hx
  by_cases h : x = b
  · simp [ins, h]
  have ho : B x = false := by
    apply Bool.eq_false_iff.mpr
    intro hbx
    have hi : sub (ins x (sing b)) B := by
      intro y hy; simp [ins, sing] at hy
      rcases hy with rfl | rfl <;> assumption
    have hj : sub (ins x (sing b)) F := by
      intro y hy; simp [ins, sing] at hy
      rcases hy with rfl | rfl <;> assumption
    have he := (isIndep_iff M _).mp (indep_subset M hB.1 hi)
    rw [card_ins_of_false (show sing b x = false by simp [sing, h]), card_sing] at he
    have := M.rk_mono _ _ hj
    have := ((mem_flatsOfRank _ _ _).mp hf).2.1
    omega
  obtain ⟨d, hd, hr⟩ := covered_by_basis hB (((mem_flatsOfRank _ _ _).mp hf).1 x hx) ho
  have he := replacement_unique_class hB hf hb hfb hx hd hr
  subst d
  simp [ins, hr]

theorem replacements_iff_classes {M : FinMatroid n} {c : Nat} (hg : CogirthGe M c) :
    ParallelReplacements M c ↔ RankOneSum M c := by
  constructor
  · intro hp
    obtain ⟨B, hb⟩ := exists_basis M
    have hall : ∀ F ∈ flatsOfRank M 1, ∃ b, B b = true ∧ F b = true := by
      intro F hf
      obtain ⟨x, hx, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := F)
        (by rw [card_empty]; exact class_card_ge_one M hf)
      cases ho : B x
      · obtain ⟨b, hbb, hr⟩ := covered_by_basis hb (((mem_flatsOfRank _ _ _).mp hf).1 x hx) ho
        exact ⟨b, hbb, same_class_meets hb hf hx hbb ((hp B hb b hbb).2 x hr)⟩
      · exact ⟨x, ho, hx⟩
    have hcount : classCount M = M.rank := ((basis_class_count hb).mpr hall).symm
    have hs : ∀ F ∈ flatsOfRank M 1, card F = c := by
      intro F hf
      obtain ⟨b, hbb, hfb⟩ := hall F hf
      have he : F = ins b (replSet M B b) := by
        apply sub_antisymm (basis_class_subset hb hf hbb hfb)
        intro x hx
        rcases (Bool.or_eq_true _ _).mp hx with h | h
        · rw [of_decide_eq_true h]; exact hfb
        · have hp' := (hp B hb b hbb).2 x h
          have hn := (mem_nonloops_iff _ _).mp (sub_nonloops_of_isIndep M hb.1 b hbb)
          have hr := (not_isLoop_iff_rk_one _ _).mp hn
          have hxnl : nonloops M x = true := by
            rw [mem_nonloops_iff]
            intro hl
            have ht := exchange_rank h
            rw [rk_ins_of_loop M hl] at ht
            have := M.rk_le_card (erase B b)
            have he' := card_erase_of_true hbb
            rw [hb.2] at he'; omega
          have he' := flat_unique_of_sub_rk M hf (A := sing b)
            (fun y hy => by rw [of_decide_eq_true hy]; exact hfb) hr
          have hxcl : cl M (sing b) x = true := by
            unfold cl; apply decide_eq_true; rw [← union_sing_eq_ins, hp', hr]
          rw [he']; simp [inter, hxcl, hxnl]
      rw [he, card_ins_of_false (show replSet M B b b = false by simp [replSet, hbb])]
      exact (hp B hb b hbb).1
    refine ⟨hcount, hs, ?_⟩
    rw [← nonloops_partition_by_classes, sumNat_map_congr hs, sumNat_map_const]
    exact congrArg (fun k => k * c) hcount
  · rintro ⟨hc, hs, _⟩ B hb b hbb
    have hall := (basis_class_count hb).mp hc.symm
    obtain ⟨F, hf, hfb, hu⟩ := point_class (sub_nonloops_of_isIndep M hb.1 b hbb)
    have hxF : ∀ x, replSet M B b x = true → F x = true := by
      intro x hx
      have hxnl : nonloops M x = true := by
        rw [mem_nonloops_iff]
        intro hl
        have ht := exchange_rank hx
        rw [rk_ins_of_loop M hl] at ht
        have := M.rk_le_card (erase B b)
        have he := card_erase_of_true hbb
        rw [hb.2] at he; omega
      obtain ⟨G, hg', hGx, _⟩ := point_class hxnl
      obtain ⟨d, hd, hgd⟩ := hall G hg'
      have he := replacement_unique_class hb hg' hd hgd hGx hbb hx
      subst d
      rw [← hu G hg' hgd]; exact hGx
    constructor
    · have hsub : sub (ins b (replSet M B b)) F := by
        intro x hx
        rcases (Bool.or_eq_true _ _).mp hx with h | h
        · rw [of_decide_eq_true h]; exact hfb
        · exact hxF x h
      have hle := card_mono hsub
      rw [card_ins_of_false (show replSet M B b b = false by simp [replSet, hbb]), hs F hf] at hle
      have := replSet_card_ge M hg hb hbb
      omega
    · intro x hx
      have he := flat_unique_of_sub_rk M hf (A := sing b)
        (fun y hy => by rw [of_decide_eq_true hy]; exact hfb)
        ((not_isLoop_iff_rk_one _ _).mp ((mem_nonloops_iff _ _).mp (sub_nonloops_of_isIndep M hb.1 b hbb)))
      have hh := hxF x hx
      rw [he] at hh
      have heq : M.rk (ins x (sing b)) = M.rk (sing b) :=
        of_decide_eq_true ((Bool.and_eq_true _ _).mp hh).1
      rw [union_sing_eq_ins, heq]
      exact (not_isLoop_iff_rk_one _ _).mp ((mem_nonloops_iff _ _).mp (sub_nonloops_of_isIndep M hb.1 b hbb))

theorem thm_harris_top_equality (M : FinMatroid n) {c : Nat} (hr : 1 ≤ M.rank) (hc : 2 ≤ c)
    (hg : CogirthGe M c) : HarrisTight M c M.rank ↔ RankOneSum M c :=
  (harris_swaps_iff hr hc hg).trans (replacements_iff_classes hg)

theorem thm_harris_equality (M : FinMatroid n) {c : Nat} (hr : 1 ≤ M.rank) (hc : 2 ≤ c)
    (hg : M.HasCogirth c) :
    (HarrisTight M c M.rank ↔ RankOneSum M c) ∧
    ∀ j, 1 ≤ j → j < M.rank → (HarrisTight M c j ↔ j = 1 ∧ UniformOnNonloops M) :=
  ⟨thm_harris_top_equality M hr hc hg.1,
    fun _ hj hlt => harris_below hc hg hj hlt⟩

theorem thm_harris : Theorem5_2_Statement :=
  fun _ M _ hr hc => ⟨fun hg => thm_harris_full M hc hg, thm_harris_equality M hr hc⟩

end StanleyRank5.FullPaper
