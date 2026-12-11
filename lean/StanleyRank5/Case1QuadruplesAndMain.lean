import StanleyRank5.SpecGate
import StanleyRank5.Macaulay
import StanleyRank5.Colex
import StanleyRank5.MatroidBasic
import StanleyRank5.NestedColex
import StanleyRank5.CircuitAndSign
import StanleyRank5.CogirthSix
import StanleyRank5.Rank4Lemma
import StanleyRank5.TriangleSplitAndCase2
import StanleyRank5.FibrePurity
import StanleyRank5.Case1Pairs
import StanleyRank5.Case1TriplesD2

namespace StanleyRank5.Case1QuadruplesAndMain

open StanleyRank5.SpecGate
open StanleyRank5.Macaulay
open StanleyRank5.Colex
open StanleyRank5.MatroidBasic
open StanleyRank5.NestedColex
open StanleyRank5.CircuitAndSign
open StanleyRank5.CogirthSix
open StanleyRank5.Rank4Lemma
open StanleyRank5.TriangleSplitAndCase2
open StanleyRank5.FibrePurity
open StanleyRank5.Case1Pairs
open StanleyRank5.Case1TriplesD2

/-! # Section 1: Explicit Rank-5 Fibre System Definitions -/

/-- Fibre assignment on all strata of size `< 4` (pairs and triples). -/
def subQuadFibre {n : Nat} (M : FinMatroid n) (B S : Subset n) : List (Monomial n) :=
  if card S = 2 then pairFibre M B S
  else if card S = 3 then
    if stratumDeg M B S = 0 then [zeroMono]
    else if stratumDeg M B S = 1 then tripleD1Fibre M B S
    else tripleD2Fibre M B S
  else [zeroMono]

/-- Complete explicit fibre system for any rank-5 matroid `(M, B)` avoiding `R_8`. -/
def rank5Fibre {n : Nat} (M : FinMatroid n) (B S : Subset n) : List (Monomial n) :=
  if card S = 2 then pairFibre M B S
  else if card S = 3 then
    if stratumDeg M B S = 0 then [zeroMono]
    else if stratumDeg M B S = 1 then tripleD1Fibre M B S
    else tripleD2Fibre M B S
  else if card S = 4 ∧ stratumDeg M B S = 1 then
    d1Fibre M B (subQuadFibre M B) S
  else [zeroMono]

theorem rank5Fibre_eq_subQuad_of_lt4 {n : Nat} (M : FinMatroid n) (B T : Subset n)
    (hlt : card T < 4) : rank5Fibre M B T = subQuadFibre M B T := by
  unfold rank5Fibre subQuadFibre
  by_cases h2 : card T = 2
  · simp [h2]
  · by_cases h3 : card T = 3
    · simp [h3]
    · have hne4 : ¬ (card T = 4 ∧ stratumDeg M B T = 1) := fun h => by omega
      simp [h2, h3, hne4]

/-! # Section 2: Small Combinatorial Helpers & the `(|S|=4, |L|=3)` Star Lemma -/

private theorem card_pair_of_ne {n : Nat} {x y : Fin n} (hne : x ≠ y) :
    card (union (sing x) (sing y)) = 2 := by
  have hi : inter (sing x) (sing y) = emptySet := by
    apply subset_ext; intro z; unfold inter sing emptySet
    by_cases h : z = x
    · subst h; simp [hne]
    · simp [h]
  have h := card_union_add_card_inter (sing x) (sing y)
  rw [hi, card_empty, card_sing, card_sing] at h; omega

private theorem pair_comm {n : Nat} (x y : Fin n) :
    union (sing x) (sing y) = union (sing y) (sing x) := by
  apply subset_ext; intro z; unfold union; exact Bool.or_comm _ _

private theorem mem_pair_iff {n : Nat} {x y z : Fin n} :
    union (sing x) (sing y) z = true ↔ z = x ∨ z = y := by
  unfold union sing
  rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]

private theorem extract_three {n : Nat} {L : Subset n} (hL3 : card L = 3) :
    ∃ l1 l2 l3 : Fin n,
      L l1 = true ∧ L l2 = true ∧ L l3 = true ∧
      l1 ≠ l2 ∧ l1 ≠ l3 ∧ l2 ≠ l3 ∧
      ∀ z : Fin n, L z = true ↔ z = l1 ∨ z = l2 ∨ z = l3 := by
  obtain ⟨l1, hl1, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := L) (by rw [card_empty, hL3]; omega)
  obtain ⟨l2, hl2, hl21_f⟩ := exists_mem_sdiff_of_card_lt (A := sing l1) (B := L) (by rw [card_sing, hL3]; omega)
  have hne12 : l1 ≠ l2 := fun h => by subst h; unfold sing at hl21_f; simp at hl21_f
  have hc12 := card_pair_of_ne hne12
  obtain ⟨l3, hl3, hl3_f⟩ := exists_mem_sdiff_of_card_lt (A := union (sing l1) (sing l2)) (B := L) (by rw [hc12, hL3]; omega)
  have hne13 : l1 ≠ l3 := fun h => by subst h; unfold union sing at hl3_f; simp at hl3_f
  have hne23 : l2 ≠ l3 := fun h => by subst h; unfold union sing at hl3_f; simp at hl3_f
  have hsub : sub (ins l3 (union (sing l1) (sing l2))) L := fun z hz => by
    unfold ins union sing at hz
    rcases (Bool.or_eq_true _ _).mp hz with h | h
    · rw [of_decide_eq_true h]; exact hl3
    · rcases (Bool.or_eq_true _ _).mp h with h | h <;> rw [of_decide_eq_true h] <;> assumption
  have hL_eq : ins l3 (union (sing l1) (sing l2)) = L :=
    eq_of_sub_of_card_eq hsub (by rw [card_ins_of_false hl3_f, hc12, hL3])
  refine ⟨l1, l2, l3, hl1, hl2, hl3, hne12, hne13, hne23, fun z => ?_⟩
  rw [← hL_eq]; unfold ins union sing
  constructor
  · intro h
    rcases (Bool.or_eq_true _ _).mp h with h3 | h12
    · exact Or.inr (Or.inr (of_decide_eq_true h3))
    · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
      · exact Or.inl (of_decide_eq_true h1)
      · exact Or.inr (Or.inl (of_decide_eq_true h2))
  · rintro (rfl | rfl | rfl) <;> simp

private theorem extract_four {n : Nat} {S : Subset n} (hS4 : card S = 4) :
    ∃ s0 s1 s2 s3 : Fin n,
      S s0 = true ∧ S s1 = true ∧ S s2 = true ∧ S s3 = true ∧
      s0 ≠ s1 ∧ s0 ≠ s2 ∧ s0 ≠ s3 ∧ s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3 := by
  obtain ⟨s0, hs0, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := S) (by rw [card_empty, hS4]; omega)
  obtain ⟨s1, hs1, h10⟩ := exists_mem_sdiff_of_card_lt (A := sing s0) (B := S) (by rw [card_sing, hS4]; omega)
  have hne01 : s0 ≠ s1 := fun h => by subst h; unfold sing at h10; simp at h10
  have hc01 := card_pair_of_ne hne01
  obtain ⟨s2, hs2, h2⟩ := exists_mem_sdiff_of_card_lt (A := union (sing s0) (sing s1)) (B := S) (by rw [hc01, hS4]; omega)
  have hne02 : s0 ≠ s2 := fun h => by subst h; unfold union sing at h2; simp at h2
  have hne12 : s1 ≠ s2 := fun h => by subst h; unfold union sing at h2; simp at h2
  have hc012 : card (ins s2 (union (sing s0) (sing s1))) = 3 := by rw [card_ins_of_false h2, hc01]
  obtain ⟨s3, hs3, h3⟩ := exists_mem_sdiff_of_card_lt (A := ins s2 (union (sing s0) (sing s1))) (B := S) (by rw [hc012, hS4]; omega)
  have hne03 : s0 ≠ s3 := fun h => by subst h; unfold ins union sing at h3; simp at h3
  have hne13 : s1 ≠ s3 := fun h => by subst h; unfold ins union sing at h3; simp at h3
  have hne23 : s2 ≠ s3 := fun h => by subst h; unfold ins union sing at h3; simp at h3
  exact ⟨s0, s1, s2, s3, hs0, hs1, hs2, hs3, hne01, hne02, hne03, hne12, hne13, hne23⟩

/-- Helper: in any set-cover system `(cov, loopOf)` with `|S| = 4`, `L = {p, q, r}` (`|L| = 3`),
    `∀ x ∈ S, x ∈ cov x ⊆ S ∧ loopOf x ⊆ L ∧ |cov x| = |loopOf x|`, and `|L_x ∩ L_y| ≤ |C_x ∩ C_y|`,
    the 2-subset `{q, r}` MUST appear as `loopOf x` for some `x ∈ S`. -/
private theorem exists_loopOf_pair {n : Nat} {S L : Subset n}
    (hS4 : card S = 4)
    {p q r : Fin n} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hL_iff : ∀ z : Fin n, L z = true ↔ z = p ∨ z = q ∨ z = r)
    (cov loopOf : Fin n → Subset n)
    (hmem : ∀ x : Fin n, S x = true → cov x x = true)
    (hLsub : ∀ x : Fin n, S x = true → sub (loopOf x) L)
    (hcard : ∀ x : Fin n, S x = true → card (cov x) = card (loopOf x))
    (hinter : ∀ x y : Fin n, S x = true → S y = true →
      card (inter (loopOf x) (loopOf y)) ≤ card (inter (cov x) (cov y)))
    (hle2 : ∀ x : Fin n, S x = true → card (loopOf x) ≤ 2) :
    ∃ x : Fin n, S x = true ∧ loopOf x = union (sing q) (sing r) := by
  exact Classical.byContradiction fun hno_qr => by
    -- Helper: if card (loopOf x) = 1, then loopOf x = sing z for some z ∈ {p, q, r}
    have hsing_of_c1 : ∀ x : Fin n, S x = true → card (loopOf x) = 1 →
        loopOf x = sing p ∨ loopOf x = sing q ∨ loopOf x = sing r := fun x hx hc1 => by
      obtain ⟨z, hz, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := loopOf x) (by rw [card_empty, hc1]; omega)
      have heq : loopOf x = sing z := (eq_of_sub_of_card_eq (fun w hw => by unfold sing at hw; rw [of_decide_eq_true hw]; exact hz) (by rw [card_sing, hc1])).symm
      rcases (hL_iff z).mp (hLsub x hx z hz) with rfl | rfl | rfl
      · exact Or.inl heq
      · exact Or.inr (Or.inl heq)
      · exact Or.inr (Or.inr heq)
    -- Helper: if card (loopOf x) = 2, then loopOf x = {p, q} or {p, r} (since ≠ {q, r})
    have hpair_of_c2 : ∀ x : Fin n, S x = true → card (loopOf x) = 2 →
        loopOf x = union (sing p) (sing q) ∨ loopOf x = union (sing p) (sing r) := fun x hx hc2 => by
      obtain ⟨z1, hz1, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := loopOf x) (by rw [card_empty, hc2]; omega)
      obtain ⟨z2, hz2, h21⟩ := exists_mem_sdiff_of_card_lt (A := sing z1) (B := loopOf x) (by rw [card_sing, hc2]; omega)
      have hne12 : z1 ≠ z2 := fun h => by subst h; unfold sing at h21; simp at h21
      have heq : loopOf x = union (sing z1) (sing z2) :=
        (eq_of_sub_of_card_eq (fun w hw => by rcases mem_pair_iff.mp hw with rfl | rfl <;> assumption)
          (by rw [card_pair_of_ne hne12, hc2])).symm
      rcases (hL_iff z1).mp (hLsub x hx z1 hz1) with h1 | h1 | h1 <;>
      rcases (hL_iff z2).mp (hLsub x hx z2 hz2) with h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) hne12
      · rw [h1, h2] at heq; exact Or.inl heq
      · rw [h1, h2] at heq; exact Or.inr heq
      · rw [h1, h2] at heq; exact Or.inl (heq.trans (pair_comm q p))
      · exact absurd (h1.trans h2.symm) hne12
      · rw [h1, h2] at heq; exact absurd ⟨x, hx, heq⟩ hno_qr
      · rw [h1, h2] at heq; exact Or.inr (heq.trans (pair_comm r p))
      · rw [h1, h2] at heq; exact absurd ⟨x, hx, heq.trans (pair_comm r q)⟩ hno_qr
      · exact absurd (h1.trans h2.symm) hne12
    -- Helper: if loopOf x = loopOf y and S x, S y, then cov x = cov y
    have hcov_eq_of_loop_eq : ∀ x y : Fin n, S x = true → S y = true → loopOf x = loopOf y → cov x = cov y := by
      intro x y hx hy hle
      have hi : inter (loopOf x) (loopOf y) = loopOf x := by
        apply subset_ext; intro z; unfold inter; rw [hle]; cases loopOf y z <;> rfl
      have h1 := hinter x y hx hy; rw [hi, ← hcard x hx] at h1
      have h2 := card_mono (inter_sub_left (cov x) (cov y))
      have h3 := eq_of_sub_of_card_eq (inter_sub_left (cov x) (cov y)) (by omega)
      have h4 := eq_of_sub_of_card_eq (inter_sub_right (cov x) (cov y)) (by rw [hcard y hy, ← hle, ← hcard x hx]; omega)
      exact h3.symm.trans h4
    -- Helper: if card (loopOf w) = 1 and loopOf w ⊆ loopOf u, then cov u w = true!
    have hmem_of_sing_sub : ∀ w u : Fin n, S w = true → S u = true → card (loopOf w) = 1 →
        sub (loopOf w) (loopOf u) → cov u w = true := by
      intro w u hw hu hc1 hsub
      have hi : inter (loopOf w) (loopOf u) = loopOf w := by
        apply subset_ext; intro z; unfold inter; cases h : loopOf w z; rfl; simp [hsub z h]
      have h1 := hinter w u hw hu; rw [hi, hc1] at h1
      have hcw1 : card (cov w) = 1 := by rw [hcard w hw, hc1]
      have hcw_eq : cov w = sing w :=
        (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hmem w hw) (by rw [card_sing, hcw1])).symm
      rw [hcw_eq] at h1
      cases hcuw : cov u w
      · exfalso
        have hemp : inter (sing w) (cov u) = emptySet := by
          apply subset_ext; intro z; unfold inter sing emptySet
          by_cases h : z = w; subst h; simp [hcuw]; simp [h]
        rw [hemp, card_empty] at h1; omega
      · rfl
    -- Helper: if card (loopOf x) = 0 is impossible
    have hpos : ∀ x : Fin n, S x = true → 1 ≤ card (loopOf x) := fun x hx => by
      rw [← hcard x hx]
      have := card_mono (A := sing x) (B := cov x) (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hmem x hx)
      rw [card_sing] at this; exact this
    -- Now split on whether {p, q} and {p, r} appear!
    by_cases hex_pq : ∃ u : Fin n, S u = true ∧ loopOf u = union (sing p) (sing q)
    · obtain ⟨u, hu, hLu⟩ := hex_pq
      have hcu2 : card (cov u) = 2 := by rw [hcard u hu, hLu, card_pair_of_ne hpq]
      by_cases hex_pr : ∃ v : Fin n, S v = true ∧ loopOf v = union (sing p) (sing r)
      · obtain ⟨v, hv, hLv⟩ := hex_pr
        have hcv2 : card (cov v) = 2 := by rw [hcard v hv, hLv, card_pair_of_ne hpr]
        have hiL : 1 ≤ card (inter (loopOf u) (loopOf v)) := by
          have hsubp : sub (sing p) (inter (loopOf u) (loopOf v)) := fun z hz => by
            unfold sing at hz; rw [of_decide_eq_true hz]; unfold inter; rw [hLu, hLv]; unfold union sing; simp
          have := card_mono hsubp; rw [card_sing] at this; exact this
        have hiC := hinter u v hu hv
        have hunion_le3 : card (union (cov u) (cov v)) ≤ 3 := by
          have := card_union_add_card_inter (cov u) (cov v); omega
        obtain ⟨w, hwS, hw_not⟩ := exists_mem_sdiff_of_card_lt (A := union (cov u) (cov v)) (B := S) (by omega)
        have hwu_f : cov u w = false := by cases h : cov u w; rfl; exfalso; unfold union at hw_not; rw [h] at hw_not; simp at hw_not
        have hwv_f : cov v w = false := by cases h : cov v w; rfl; exfalso; unfold union at hw_not; rw [h] at hw_not; simp at hw_not
        have hc1_or2 : card (loopOf w) = 1 ∨ card (loopOf w) = 2 := by have := hpos w hwS; have := hle2 w hwS; omega
        rcases hc1_or2 with hc1 | hc2
        · rcases hsing_of_c1 w hwS hc1 with hwp | hwq | hwr
          · have hsub : sub (loopOf w) (loopOf u) := by rw [hwp, hLu]; intro z hz; unfold sing at hz; rw [of_decide_eq_true hz]; unfold union sing; simp
            have := hmem_of_sing_sub w u hwS hu hc1 hsub; rw [hwu_f] at this; exact Bool.noConfusion this
          · have hsub : sub (loopOf w) (loopOf u) := by rw [hwq, hLu]; intro z hz; unfold sing at hz; rw [of_decide_eq_true hz]; unfold union sing; simp
            have := hmem_of_sing_sub w u hwS hu hc1 hsub; rw [hwu_f] at this; exact Bool.noConfusion this
          · have hsub : sub (loopOf w) (loopOf v) := by rw [hwr, hLv]; intro z hz; unfold sing at hz; rw [of_decide_eq_true hz]; unfold union sing; simp
            have := hmem_of_sing_sub w v hwS hv hc1 hsub; rw [hwv_f] at this; exact Bool.noConfusion this
        · rcases hpair_of_c2 w hwS hc2 with hwpq | hwpr
          · have hce := hcov_eq_of_loop_eq w u hwS hu (hwpq.trans hLu.symm)
            have := hmem w hwS; rw [hce, hwu_f] at this; exact Bool.noConfusion this
          · have hce := hcov_eq_of_loop_eq w v hwS hv (hwpr.trans hLv.symm)
            have := hmem w hwS; rw [hce, hwv_f] at this; exact Bool.noConfusion this
      · -- Only {p, q} appears (not {p, r}, not {q, r}): pick 2 distinct elements v, w ∈ S \ cov u!
        obtain ⟨v, hvS, hvu_f⟩ := exists_mem_sdiff_of_card_lt (A := cov u) (B := S) (by omega)
        obtain ⟨w, hwS, hw_not⟩ := exists_mem_sdiff_of_card_lt (A := ins v (cov u)) (B := S) (by rw [card_ins_of_false hvu_f, hcu2, hS4]; omega)
        have hwu_f : cov u w = false := by cases h : cov u w; rfl; exfalso; unfold ins at hw_not; rw [h] at hw_not; simp at hw_not
        have hvw : v ≠ w := fun h => by subst h; unfold ins at hw_not; simp at hw_not
        have hforce_r : ∀ y : Fin n, S y = true → cov u y = false → loopOf y = sing r := fun y hy hyu => by
          have hc1_or2 : card (loopOf y) = 1 ∨ card (loopOf y) = 2 := by have := hpos y hy; have := hle2 y hy; omega
          rcases hc1_or2 with hc1 | hc2
          · rcases hsing_of_c1 y hy hc1 with hyp | hyq | hyr
            · have hsub : sub (loopOf y) (loopOf u) := by rw [hyp, hLu]; intro z hz; unfold sing at hz; rw [of_decide_eq_true hz]; unfold union sing; simp
              have := hmem_of_sing_sub y u hy hu hc1 hsub; rw [hyu] at this; exact Bool.noConfusion this
            · have hsub : sub (loopOf y) (loopOf u) := by rw [hyq, hLu]; intro z hz; unfold sing at hz; rw [of_decide_eq_true hz]; unfold union sing; simp
              have := hmem_of_sing_sub y u hy hu hc1 hsub; rw [hyu] at this; exact Bool.noConfusion this
            · exact hyr
          · exfalso
            rcases hpair_of_c2 y hy hc2 with hypq | hypr
            · have hce := hcov_eq_of_loop_eq y u hy hu (hypq.trans hLu.symm)
              have := hmem y hy; rw [hce, hyu] at this; exact Bool.noConfusion this
            · exact hex_pr ⟨y, hy, hypr⟩
        have hLv := hforce_r v hvS hvu_f
        have hLw := hforce_r w hwS hwu_f
        have hce := hcov_eq_of_loop_eq v w hvS hwS (hLv.trans hLw.symm)
        have hcv1 : card (cov v) = 1 := by rw [hcard v hvS, hLv, card_sing]
        have hcv_eq : cov v = sing v :=
          (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hmem v hvS) (by rw [card_sing, hcv1])).symm
        have hwm := hmem w hwS; rw [← hce, hcv_eq] at hwm; unfold sing at hwm
        exact hvw (of_decide_eq_true hwm).symm
    · -- {p, q} does NOT appear! Check if {p, r} appears!
      by_cases hex_pr : ∃ u : Fin n, S u = true ∧ loopOf u = union (sing p) (sing r)
      · obtain ⟨u, hu, hLu⟩ := hex_pr
        have hcu2 : card (cov u) = 2 := by rw [hcard u hu, hLu, card_pair_of_ne hpr]
        obtain ⟨v, hvS, hvu_f⟩ := exists_mem_sdiff_of_card_lt (A := cov u) (B := S) (by omega)
        obtain ⟨w, hwS, hw_not⟩ := exists_mem_sdiff_of_card_lt (A := ins v (cov u)) (B := S) (by rw [card_ins_of_false hvu_f, hcu2, hS4]; omega)
        have hwu_f : cov u w = false := by cases h : cov u w; rfl; exfalso; unfold ins at hw_not; rw [h] at hw_not; simp at hw_not
        have hvw : v ≠ w := fun h => by subst h; unfold ins at hw_not; simp at hw_not
        have hforce_q : ∀ y : Fin n, S y = true → cov u y = false → loopOf y = sing q := fun y hy hyu => by
          have hc1_or2 : card (loopOf y) = 1 ∨ card (loopOf y) = 2 := by have := hpos y hy; have := hle2 y hy; omega
          rcases hc1_or2 with hc1 | hc2
          · rcases hsing_of_c1 y hy hc1 with hyp | hyq | hyr
            · have hsub : sub (loopOf y) (loopOf u) := by rw [hyp, hLu]; intro z hz; unfold sing at hz; rw [of_decide_eq_true hz]; unfold union sing; simp
              have := hmem_of_sing_sub y u hy hu hc1 hsub; rw [hyu] at this; exact Bool.noConfusion this
            · exact hyq
            · have hsub : sub (loopOf y) (loopOf u) := by rw [hyr, hLu]; intro z hz; unfold sing at hz; rw [of_decide_eq_true hz]; unfold union sing; simp
              have := hmem_of_sing_sub y u hy hu hc1 hsub; rw [hyu] at this; exact Bool.noConfusion this
          · exfalso
            rcases hpair_of_c2 y hy hc2 with hypq | hypr
            · exact hex_pq ⟨y, hy, hypq⟩
            · have hce := hcov_eq_of_loop_eq y u hy hu (hypr.trans hLu.symm)
              have := hmem y hy; rw [hce, hyu] at this; exact Bool.noConfusion this
        have hLv := hforce_q v hvS hvu_f
        have hLw := hforce_q w hwS hwu_f
        have hce := hcov_eq_of_loop_eq v w hvS hwS (hLv.trans hLw.symm)
        have hcv1 : card (cov v) = 1 := by rw [hcard v hvS, hLv, card_sing]
        have hcv_eq : cov v = sing v :=
          (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hmem v hvS) (by rw [card_sing, hcv1])).symm
        have hwm := hmem w hwS; rw [← hce, hcv_eq] at hwm; unfold sing at hwm
        exact hvw (of_decide_eq_true hwm).symm
      · -- NEITHER {p, q} NOR {p, r} NOR {q, r} appears ⇒ EVERY x ∈ S has card (loopOf x) = 1!
        -- Pigeonhole on 4 distinct elements of S into 3 singletons {p}, {q}, {r}!
        have hall1 : ∀ x : Fin n, S x = true → loopOf x = sing p ∨ loopOf x = sing q ∨ loopOf x = sing r := fun x hx => by
          have h12 : card (loopOf x) = 1 ∨ card (loopOf x) = 2 := by have := hpos x hx; have := hle2 x hx; omega
          rcases h12 with hc1 | hc2
          · exact hsing_of_c1 x hx hc1
          · exfalso; rcases hpair_of_c2 x hx hc2 with h | h; exact hex_pq ⟨x, hx, h⟩; exact hex_pr ⟨x, hx, h⟩
        have hinj : ∀ x y : Fin n, S x = true → S y = true → loopOf x = loopOf y → x = y := fun x y hx hy heq => by
          have hc1 : card (loopOf x) = 1 := by rcases hall1 x hx with h | h | h <;> rw [h, card_sing]
          have hce := hcov_eq_of_loop_eq x y hx hy heq
          have hcx1 : card (cov x) = 1 := by rw [hcard x hx, hc1]
          have hcx_eq : cov x = sing x :=
            (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hmem x hx) (by rw [card_sing, hcx1])).symm
          have hym := hmem y hy; rw [← hce, hcx_eq] at hym; unfold sing at hym; exact (of_decide_eq_true hym).symm
        obtain ⟨s0, s1, s2, s3, hs0, hs1, hs2, hs3, h01, h02, h03, h12, h13, h23⟩ := extract_four hS4
        rcases hall1 s0 hs0 with e0 | e0 | e0 <;>
        rcases hall1 s1 hs1 with e1 | e1 | e1 <;>
        rcases hall1 s2 hs2 with e2 | e2 | e2 <;>
        rcases hall1 s3 hs3 with e3 | e3 | e3
        all_goals first
          | exact h01 (hinj s0 s1 hs0 hs1 (e0.trans e1.symm))
          | exact h02 (hinj s0 s2 hs0 hs2 (e0.trans e2.symm))
          | exact h03 (hinj s0 s3 hs0 hs3 (e0.trans e3.symm))
          | exact h12 (hinj s1 s2 hs1 hs2 (e1.trans e2.symm))
          | exact h13 (hinj s1 s3 hs1 hs3 (e1.trans e3.symm))
          | exact h23 (hinj s2 s3 hs2 hs3 (e2.trans e3.symm))

/-- **The Star Lemma for `(|S| = 4, |L| = 3)`**:
    Any set-cover system `(cov, loopOf)` covering all 4 elements of `S` with `|L| = 3` and
    pairwise intersection bound `|L_x ∩ L_y| ≤ |C_x ∩ C_y|` must contain a `K_{1,3}` star
    `{a, b}, {a, c}, {a, d}` matching the three 2-subsets `{l2, l3}, {l1, l3}, {l1, l2}` of `L`! -/
theorem star_cover_of_card4_lambda3 {n : Nat} {S L : Subset n}
    (hS4 : card S = 4) (hL3 : card L = 3)
    (cov loopOf : Fin n → Subset n)
    (hmem : ∀ x : Fin n, S x = true → cov x x = true)
    (hCsub : ∀ x : Fin n, S x = true → sub (cov x) S)
    (hLsub : ∀ x : Fin n, S x = true → sub (loopOf x) L)
    (hcard : ∀ x : Fin n, S x = true → card (cov x) = card (loopOf x))
    (hinter : ∀ x y : Fin n, S x = true → S y = true →
      card (inter (loopOf x) (loopOf y)) ≤ card (inter (cov x) (cov y))) :
    ∃ (a b c d l1 l2 l3 x1 x2 x3 : Fin n),
      S a = true ∧ S b = true ∧ S c = true ∧ S d = true ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      S x1 = true ∧ S x2 = true ∧ S x3 = true ∧
      L l1 = true ∧ L l2 = true ∧ L l3 = true ∧
      l1 ≠ l2 ∧ l1 ≠ l3 ∧ l2 ≠ l3 ∧
      cov x1 = union (sing a) (sing b) ∧ loopOf x1 = union (sing l2) (sing l3) ∧
      cov x2 = union (sing a) (sing c) ∧ loopOf x2 = union (sing l1) (sing l3) ∧
      cov x3 = union (sing a) (sing d) ∧ loopOf x3 = union (sing l1) (sing l2) := by
  obtain ⟨l1, l2, l3, hl1, hl2, hl3, hne12, hne13, hne23, hL_iff⟩ := extract_three hL3
  -- First prove ∀ x ∈ S, card (loopOf x) ≤ 2!
  have hle2 : ∀ x : Fin n, S x = true → card (loopOf x) ≤ 2 := fun x hx =>
    Classical.byContradiction fun hgt => by
      have hle3 : card (loopOf x) ≤ 3 := by rw [← hL3]; exact card_mono (hLsub x hx)
      have hc3 : card (loopOf x) = 3 := by omega
      have hLx_eq : loopOf x = L := eq_of_sub_of_card_eq (hLsub x hx) (by omega)
      have hCx3 : card (cov x) = 3 := by rw [hcard x hx, hc3]
      obtain ⟨y, hyS, hy_not⟩ := exists_mem_sdiff_of_card_lt (A := cov x) (B := S) (by omega)
      have hiL : inter (loopOf x) (loopOf y) = loopOf y := by
        apply subset_ext; intro z; unfold inter; rw [hLx_eq]; cases h : loopOf y z; simp; simp [hLsub y hyS z h]
      have h1 := hinter x y hx hyS; rw [hiL, ← hcard y hyS] at h1
      have hsub_er : sub (inter (cov x) (cov y)) (erase (cov y) y) := fun z hz => by
        have ⟨hzx, hzy⟩ := (Bool.and_eq_true _ _).mp hz
        unfold erase; have hzy_ne : z ≠ y := fun h => by rw [h, hy_not] at hzx; exact Bool.noConfusion hzx
        simp [hzy, hzy_ne]
      have h2 := card_mono hsub_er
      have h3 := card_erase_of_true (hmem y hyS)
      omega
  -- Apply exists_loopOf_pair three times (for {l2, l3}, {l1, l3}, {l1, l2})!
  obtain ⟨x1, hx1, hLx1⟩ := exists_loopOf_pair hS4 hne12 hne13 hne23 hL_iff cov loopOf hmem hLsub hcard hinter hle2
  obtain ⟨x2, hx2, hLx2⟩ := exists_loopOf_pair hS4 hne12.symm hne23 hne13
    (fun z => by rw [hL_iff z]; constructor <;> rintro (h | h | h) <;> simp [h]) cov loopOf hmem hLsub hcard hinter hle2
  obtain ⟨x3, hx3, hLx3⟩ := exists_loopOf_pair hS4 hne13.symm hne23.symm hne12
    (fun z => by rw [hL_iff z]; constructor <;> rintro (h | h | h) <;> simp [h]) cov loopOf hmem hLsub hcard hinter hle2
  have hc1 : card (cov x1) = 2 := by rw [hcard x1 hx1, hLx1, card_pair_of_ne hne23]
  have hc2 : card (cov x2) = 2 := by rw [hcard x2 hx2, hLx2, card_pair_of_ne hne13]
  have hc3 : card (cov x3) = 2 := by rw [hcard x3 hx3, hLx3, card_pair_of_ne hne12]
  -- Pairwise intersections of cov x1, cov x2, cov x3 are ≥ 1!
  have hi12 : 1 ≤ card (inter (cov x1) (cov x2)) := by
    have hsub : sub (sing l3) (inter (loopOf x1) (loopOf x2)) := fun z hz => by
      unfold sing at hz; rw [of_decide_eq_true hz]; unfold inter; rw [hLx1, hLx2]; unfold union sing; simp
    have := card_mono hsub; rw [card_sing] at this; have := hinter x1 x2 hx1 hx2; omega
  have hi13 : 1 ≤ card (inter (cov x1) (cov x3)) := by
    have hsub : sub (sing l2) (inter (loopOf x1) (loopOf x3)) := fun z hz => by
      unfold sing at hz; rw [of_decide_eq_true hz]; unfold inter; rw [hLx1, hLx3]; unfold union sing; simp
    have := card_mono hsub; rw [card_sing] at this; have := hinter x1 x3 hx1 hx3; omega
  have hi23 : 1 ≤ card (inter (cov x2) (cov x3)) := by
    have hsub : sub (sing l1) (inter (loopOf x2) (loopOf x3)) := fun z hz => by
      unfold sing at hz; rw [of_decide_eq_true hz]; unfold inter; rw [hLx2, hLx3]; unfold union sing; simp
    have := card_mono hsub; rw [card_sing] at this; have := hinter x2 x3 hx2 hx3; omega
  -- Helper: cov x1 ∪ cov x2 ∪ cov x3 = S!
  have hcov_all : ∀ w : Fin n, S w = true → cov x1 w = true ∨ cov x2 w = true ∨ cov x3 w = true := fun w hw =>
    Classical.byContradiction fun hno => by
      have h1f : cov x1 w = false := by cases h : cov x1 w; rfl; exact absurd (Or.inl h) hno
      have h2f : cov x2 w = false := by cases h : cov x2 w; rfl; exact absurd (Or.inr (Or.inl h)) hno
      have h3f : cov x3 w = false := by cases h : cov x3 w; rfl; exact absurd (Or.inr (Or.inr h)) hno
      have hposw : 1 ≤ card (loopOf w) := by
        rw [← hcard w hw]
        have := card_mono (A := sing w) (B := cov w) (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hmem w hw)
        rw [card_sing] at this; exact this
      have h12w : card (loopOf w) = 1 ∨ card (loopOf w) = 2 := by have := hle2 w hw; omega
      have hbad_sub : ∀ (xk : Fin n), S xk = true → cov xk w = false → sub (loopOf w) (loopOf xk) → False := by
        intro xk hxk hfk hsub
        have hi : inter (loopOf w) (loopOf xk) = loopOf w := by
          apply subset_ext; intro z; unfold inter; cases h : loopOf w z; rfl; simp [hsub z h]
        have h1 := hinter w xk hw hxk; rw [hi, ← hcard w hw] at h1
        have hsub_er : sub (inter (cov w) (cov xk)) (erase (cov w) w) := fun z hz => by
          have ⟨hzw, hzk⟩ := (Bool.and_eq_true _ _).mp hz
          unfold erase; have hne : z ≠ w := fun h => by rw [h, hfk] at hzk; exact Bool.noConfusion hzk
          simp [hzw, hne]
        have h2 := card_mono hsub_er; have h3 := card_erase_of_true (hmem w hw); omega
      rcases h12w with hc1w | hc2w
      · obtain ⟨z, hz, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := loopOf w) (by rw [card_empty, hc1w]; omega)
        have hweq : loopOf w = sing z := (eq_of_sub_of_card_eq (fun u hu => by unfold sing at hu; rw [of_decide_eq_true hu]; exact hz) (by rw [card_sing, hc1w])).symm
        rcases (hL_iff z).mp (hLsub w hw z hz) with rfl | rfl | rfl
        · exact hbad_sub x2 hx2 h2f (by rw [hweq, hLx2]; intro u hu; unfold sing at hu; rw [of_decide_eq_true hu]; unfold union sing; simp)
        · exact hbad_sub x1 hx1 h1f (by rw [hweq, hLx1]; intro u hu; unfold sing at hu; rw [of_decide_eq_true hu]; unfold union sing; simp)
        · exact hbad_sub x1 hx1 h1f (by rw [hweq, hLx1]; intro u hu; unfold sing at hu; rw [of_decide_eq_true hu]; unfold union sing; simp)
      · obtain ⟨z1, hz1, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := loopOf w) (by rw [card_empty, hc2w]; omega)
        obtain ⟨z2, hz2, h21⟩ := exists_mem_sdiff_of_card_lt (A := sing z1) (B := loopOf w) (by rw [card_sing, hc2w]; omega)
        have hne_z : z1 ≠ z2 := fun h => by subst h; unfold sing at h21; simp at h21
        have hweq : loopOf w = union (sing z1) (sing z2) :=
          (eq_of_sub_of_card_eq (fun u hu => by rcases mem_pair_iff.mp hu with rfl | rfl <;> assumption) (by rw [card_pair_of_ne hne_z, hc2w])).symm
        rcases (hL_iff z1).mp (hLsub w hw z1 hz1) with rfl | rfl | rfl <;>
        rcases (hL_iff z2).mp (hLsub w hw z2 hz2) with rfl | rfl | rfl
        · exact absurd rfl hne_z
        · exact hbad_sub x3 hx3 h3f (by rw [hweq, hLx3]; exact sub_refl _)
        · exact hbad_sub x2 hx2 h2f (by rw [hweq, hLx2]; exact sub_refl _)
        · exact hbad_sub x3 hx3 h3f (by rw [hweq, hLx3, pair_comm]; exact sub_refl _)
        · exact absurd rfl hne_z
        · exact hbad_sub x1 hx1 h1f (by rw [hweq, hLx1]; exact sub_refl _)
        · exact hbad_sub x2 hx2 h2f (by rw [hweq, hLx2, pair_comm]; exact sub_refl _)
        · exact hbad_sub x1 hx1 h1f (by rw [hweq, hLx1, pair_comm]; exact sub_refl _)
        · exact absurd rfl hne_z
  -- cov x1 ≠ cov x2 (else cov x1 ∪ cov x2 ∪ cov x3 = cov x1 ∪ cov x3 has size ≤ 3 < 4)!
  have hneC12 : cov x1 ≠ cov x2 := fun heq => by
    have hsubS : sub S (union (cov x1) (cov x3)) := fun w hw => by
      unfold union; rcases hcov_all w hw with h | h | h
      · simp [h]
      · rw [← heq] at h; simp [h]
      · simp [h]
    have hle := card_mono hsubS
    have hu := card_union_add_card_inter (cov x1) (cov x3); omega
  -- So |cov x1 ∩ cov x2| = 1! Pick a ∈ cov x1 ∩ cov x2, b ∈ cov x1 \ {a}, c ∈ cov x2 \ {a}!
  have hi12_lt : card (inter (cov x1) (cov x2)) < 2 := by
    exact Classical.byContradiction fun hge => by
      have hle := card_mono (inter_sub_left (cov x1) (cov x2))
      have h1 := eq_of_sub_of_card_eq (inter_sub_left (cov x1) (cov x2)) (by omega)
      have h2 := eq_of_sub_of_card_eq (inter_sub_right (cov x1) (cov x2)) (by omega)
      exact hneC12 (h1.symm.trans h2)
  have hi12_eq1 : card (inter (cov x1) (cov x2)) = 1 := by omega
  obtain ⟨a, ha12, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := inter (cov x1) (cov x2)) (by rw [card_empty, hi12_eq1]; omega)
  have ⟨ha1, ha2⟩ := (Bool.and_eq_true _ _).mp ha12
  obtain ⟨b, hb1, hba_f⟩ := exists_mem_sdiff_of_card_lt (A := sing a) (B := cov x1) (by rw [card_sing, hc1]; omega)
  have hab : a ≠ b := fun h => by subst h; unfold sing at hba_f; simp at hba_f
  obtain ⟨c, hc2m, hca_f⟩ := exists_mem_sdiff_of_card_lt (A := sing a) (B := cov x2) (by rw [card_sing, hc2]; omega)
  have hac : a ≠ c := fun h => by subst h; unfold sing at hca_f; simp at hca_f
  have hC1_eq : cov x1 = union (sing a) (sing b) :=
    (eq_of_sub_of_card_eq (fun z hz => by rcases mem_pair_iff.mp hz with rfl | rfl <;> assumption) (by rw [card_pair_of_ne hab, hc1])).symm
  have hC2_eq : cov x2 = union (sing a) (sing c) :=
    (eq_of_sub_of_card_eq (fun z hz => by rcases mem_pair_iff.mp hz with rfl | rfl <;> assumption) (by rw [card_pair_of_ne hac, hc2])).symm
  have hbc : b ≠ c := fun h => by
    subst h; exact hneC12 (hC1_eq.trans hC2_eq.symm)
  -- Pick d ∈ S \ (cov x1 ∪ cov x2)!
  have hu12_c : card (union (cov x1) (cov x2)) = 3 := by
    have := card_union_add_card_inter (cov x1) (cov x2); omega
  obtain ⟨d, hdS, hd_not⟩ := exists_mem_sdiff_of_card_lt (A := union (cov x1) (cov x2)) (B := S) (by omega)
  have hd1_f : cov x1 d = false := by cases h : cov x1 d; rfl; exfalso; unfold union at hd_not; rw [h] at hd_not; simp at hd_not
  have hd2_f : cov x2 d = false := by cases h : cov x2 d; rfl; exfalso; unfold union at hd_not; rw [h] at hd_not; simp at hd_not
  have hd3 : cov x3 d = true := by
    rcases hcov_all d hdS with h | h | h
    · rw [hd1_f] at h; exact Bool.noConfusion h
    · rw [hd2_f] at h; exact Bool.noConfusion h
    · exact h
  have had : a ≠ d := fun h => by subst h; rw [hd1_f] at ha1; exact Bool.noConfusion ha1
  have hbd : b ≠ d := fun h => by subst h; rw [hd1_f] at hb1; exact Bool.noConfusion hb1
  have hcd : c ≠ d := fun h => by subst h; rw [hd2_f] at hc2m; exact Bool.noConfusion hc2m
  -- The other element z of cov x3 must meet BOTH cov x1 = {a, b} and cov x2 = {a, c}, so z = a!
  obtain ⟨z, hz3, hzd_f⟩ := exists_mem_sdiff_of_card_lt (A := sing d) (B := cov x3) (by rw [card_sing, hc3]; omega)
  have hzd : z ≠ d := fun h => by subst h; unfold sing at hzd_f; simp at hzd_f
  have hC3_zd : cov x3 = union (sing z) (sing d) :=
    (eq_of_sub_of_card_eq (fun w hw => by rcases mem_pair_iff.mp hw with rfl | rfl <;> assumption) (by rw [card_pair_of_ne hzd, hc3])).symm
  obtain ⟨u1, hu1, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := inter (cov x1) (cov x3)) (by rw [card_empty]; omega)
  have ⟨hu1_1, hu1_3⟩ := (Bool.and_eq_true _ _).mp hu1
  rw [hC3_zd] at hu1_3
  have hz1 : cov x1 z = true := by
    rcases mem_pair_iff.mp hu1_3 with rfl | rfl; exact hu1_1; rw [hd1_f] at hu1_1; exact Bool.noConfusion hu1_1
  obtain ⟨u2, hu2, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := inter (cov x2) (cov x3)) (by rw [card_empty]; omega)
  have ⟨hu2_2, hu2_3⟩ := (Bool.and_eq_true _ _).mp hu2
  rw [hC3_zd] at hu2_3
  have hz2 : cov x2 z = true := by
    rcases mem_pair_iff.mp hu2_3 with rfl | rfl; exact hu2_2; rw [hd2_f] at hu2_2; exact Bool.noConfusion hu2_2
  rw [hC1_eq] at hz1; rw [hC2_eq] at hz2
  have hza : z = a := by
    rcases mem_pair_iff.mp hz1 with rfl | rfl; rfl
    rcases mem_pair_iff.mp hz2 with rfl | rfl; rfl; exact absurd rfl hbc
  subst z
  exact ⟨a, b, c, d, l1, l2, l3, x1, x2, x3,
    hCsub x1 hx1 a ha1, hCsub x1 hx1 b hb1, hCsub x2 hx2 c hc2m, hdS,
    hab, hac, had, hbc, hbd, hcd,
    hx1, hx2, hx3, hl1, hl2, hl3, hne12, hne13, hne23,
    hC1_eq, hLx1, hC2_eq, hLx2, hC3_zd, hLx3⟩

/-! # Section 3: Analytic Elimination of `λ = 3` Dead `d_S = 1` Quadruples -/

/-- For a zero-gap face `T` of a dead `d_S = 1` quadruple `S` (so `privUnion M B S = S`),
    we have `privUnion M B T = T`, `∀ x ∈ T, baseline M B T x = 1`, and for every `b ∈ B`,
    `loopSetS M B T b = true ↔ cl M T b = true`. -/
private theorem zeroGap_quad_props {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S T : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hdeadS : isDeadB M B S = true)
    (hS4 : card S = 4) (hd1 : stratumDeg M B S = 1) (hZ : IsZeroGapFace M B S T) :
    privUnion M B T = T ∧
    (∀ x : Fin n, T x = true → baseline M B T x = 1) ∧
    (∀ b : Fin n, B b = true → (loopSetS M B T b = true ↔ cl M T b = true)) := by
  have hUS_eq := privUnion_eq_self_of_card4_d1 M hr hB hSB hdeadS hS4 hd1
  have ⟨_, hUT_sub_US, _⟩ := zeroGap_privUnion_sub_and_dead M hdeadS hZ
  have hT_sub_UT : sub T (privUnion M B T) := fun x hx => by
    unfold privUnion; rw [List.any_eq_true]; exact ⟨x, List.mem_finRange x, by unfold privBlock; simp [hx]⟩
  have hUT_sub_T : sub (privUnion M B T) T := fun x hx => by
    have hxA := privUnion_sub_stratumA M B T x hx
    unfold stratumA union at hxA
    rcases (Bool.or_eq_true _ _).mp hxA with hT | hP
    · exact hT
    · exfalso
      have hxS : S x = true := by rw [← hUS_eq]; exact hUT_sub_US x hx
      have := hSB x hxS; unfold compl at this; rw [stratumP_sub_B M B T x hP] at this; exact Bool.noConfusion this
  have hUT_eq : privUnion M B T = T := subset_ext fun x => by
    cases h1 : privUnion M B T x
    · cases h2 : T x; rfl; exfalso; have := hT_sub_UT x h2; rw [h1] at this; exact Bool.noConfusion this
    · exact (hUT_sub_T x h1).symm
  have hbase1 : ∀ x : Fin n, T x = true → baseline M B T x = 1 := fun x hx => by
    have hWx : privBlock M B T x = sing x := by
      apply subset_ext; intro z; unfold sing
      by_cases hzx : z = x
      · subst hzx; unfold privBlock; simp
      · simp only [decide_eq_false hzx]
        cases hW : privBlock M B T x z; rfl; exfalso
        have hzU : privUnion M B T z = true := by unfold privUnion; rw [List.any_eq_true]; exact ⟨x, List.mem_finRange x, by simp [hx, hW]⟩
        rw [hUT_eq] at hzU
        unfold privBlock at hW; simp only [decide_eq_false hzx, Bool.false_or] at hW
        have hzB := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hW).1).1
        have := hSB z (hZ.1 z hzU); unfold compl at this; rw [hzB] at this; exact Bool.noConfusion this
    unfold baseline; simp [hx, hWx, card_sing]
  refine ⟨hUT_eq, hbase1, fun b hbB => ?_⟩
  constructor
  · intro hbL; have hcl := ((Bool.and_eq_true _ _).mp hbL).2; rw [hUT_eq] at hcl; exact hcl
  · intro hclT
    have hb_notT : T b = false := by cases h : T b; rfl; exfalso; have := hSB b (hZ.1 b h); unfold compl at this; rw [hbB] at this; exact Bool.noConfusion this
    -- Show b ∈ stratumP M B T (since b ∈ cl M T ⊆ cl M (stratumA M B T) = cl M (stratumP M B T) and B is independent)!
    have hPT_sub_B := stratumP_sub_B M B T
    have hA_rk : M.rk (stratumA M B T) = card (stratumP M B T) := by
      have h1 := (stratumA_rank_and_coloopless M hB (sub_trans hZ.1 hSB)).1
      unfold FinMatroid.rank at h1; rw [Case1Pairs.restrictSub_rk] at h1
      have hif : inter fullSet (stratumA M B T) = stratumA M B T := subset_ext fun z => by unfold inter fullSet; simp
      rw [hif] at h1; exact h1
    have hPT_ind : M.isIndep (stratumP M B T) = true := indep_subset M hB.1 hPT_sub_B
    have hPT_rk : M.rk (stratumP M B T) = card (stratumP M B T) := (isIndep_iff M _).mp hPT_ind
    have hT_sub_A : sub T (stratumA M B T) := fun z hz => by unfold stratumA union; simp [hz]
    have hb_clA : cl M (stratumA M B T) b = true := cl_mono M hT_sub_A b hclT
    have hb_PT : stratumP M B T b = true := by
      cases h : stratumP M B T b
      · exfalso
        have hsub1 : sub (ins b (stratumP M B T)) B := fun z hz => by
          unfold ins at hz; rcases (Bool.or_eq_true _ _).mp hz with h' | h'
          · rw [of_decide_eq_true h']; exact hbB
          · exact hPT_sub_B z h'
        have hind1 : M.isIndep (ins b (stratumP M B T)) = true := indep_subset M hB.1 hsub1
        have hrk1 : M.rk (ins b (stratumP M B T)) = card (stratumP M B T) + 1 := by
          rw [(isIndep_iff M _).mp hind1, card_ins_of_false h]
        have hsub2 : sub (ins b (stratumP M B T)) (ins b (stratumA M B T)) := fun z hz => by
          unfold ins at hz ⊢; rcases (Bool.or_eq_true _ _).mp hz with h' | h'
          · simp [h']
          · unfold stratumA union; simp [h']
        have hle := M.rk_mono _ _ hsub2
        have hclA_eq : M.rk (ins b (stratumA M B T)) = M.rk (stratumA M B T) := of_decide_eq_true hb_clA
        omega
      · rfl
    unfold loopSetS sdiff; rw [hUT_eq]; simp [hb_PT, hb_notT, hclT]

/-- If `x ∈ S` (where `S` is dead and independent) survives at degree 1 in a valid fibre `F T`
    of a zero-gap face `T` of `S`, then `2 ≤ card (fundSupp M B x)`. -/
private theorem card_fundSupp_ge_two_of_surv {n : Nat} (M : FinMatroid n) (hr : M.rank = 5)
    {B S T : Subset n} (hB : IsBasis M B) (hSB : sub S (compl B)) (hdeadS : isDeadB M B S = true)
    (hS4 : card S = 4) (hd1 : stratumDeg M B S = 1) (hZ : IsZeroGapFace M B S T)
    (F : Subset n → List (Monomial n)) (hVT : IsValidFibre M B F T)
    {x : Fin n} (hTx : T x = true) (hmem : unitMono x ∈ F T) :
    2 ≤ card (fundSupp M B x) := by
  have ⟨hUT_eq, hbase1, _⟩ := zeroGap_quad_props M hr hB hSB hdeadS hS4 hd1 hZ
  have hSx : S x = true := hZ.1 x hTx
  have hxB : B x = false := compl_to_false (hSB x hSx)
  have hTdead := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
  have hTind : M.isIndep T = true := by rw [← hUT_eq]; exact hTdead
  have hfc := (fundCirc_isCircuit M hB hxB).1
  have hP_pos : 1 ≤ card (fundSupp M B x) := by
    exact Classical.byContradiction fun h0 => by
      have hemp : fundSupp M B x = emptySet := card_eq_zero_iff.mp (by omega)
      have hfc_eq : fundCirc M B x = sing x := by
        unfold fundCirc; rw [hemp]; apply subset_ext; intro z; unfold ins sing emptySet; simp
      have hind_x : M.isIndep (sing x) = true :=
        indep_subset M hTind (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hTx)
      rw [hfc_eq] at hfc; rw [hfc.1] at hind_x; exact Bool.noConfusion hind_x
  exact Classical.byContradiction fun hlt => by
    have hc1 : card (fundSupp M B x) = 1 := by omega
    have hnot_in : fundSupp M B x x = false := by
      cases h : fundSupp M B x x; rfl; exfalso
      have := ((Bool.and_eq_true _ _).mp h).1; rw [hxB] at this; exact Bool.noConfusion this
    have hfc2 : card (fundCirc M B x) = 2 := by unfold fundCirc; rw [card_ins_of_false hnot_in, hc1]
    have hfire : firesB M B (sing x) (addMono (baseline M B T) (unitMono x)) = true := by
      apply (firesB_iff M B (sing x) _).mpr; intro z hz
      unfold sing at hz; rw [of_decide_eq_true hz]
      rw [baseline_sing_eq_card_fundCirc, hfc2]
      unfold addMono unitMono; rw [hbase1 x hTx]; simp
    have hsub_s : sub (sing x) T := fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hTx
    have hne_s : sing x ≠ emptySet := fun h => by have := congrFun h x; unfold sing emptySet at this; simp at this
    have hlive_s := singleton_live M hB hxB
    have hne_sT : sing x ≠ T := fun h => by rw [h, hTdead] at hlive_s; exact Bool.noConfusion hlive_s
    have hdead_s := (hVT.2.2.2 (unitMono x) hmem (sing x) hsub_s hne_s hne_sT hfire).1
    rw [hlive_s] at hdead_s; exact Bool.noConfusion hdead_s

/-- If `a` lies in three zero-gap faces `T1, T2, T3` of `S` whose loop sets have empty
    triple intersection, then `2 ≤ card (fundSupp M B a)`. -/
private theorem card_fundSupp_ge_two_of_disj_loops {n : Nat} (M : FinMatroid n) (hr : M.rank = 5)
    {B S T1 T2 T3 : Subset n} (hB : IsBasis M B) (hSB : sub S (compl B)) (hdeadS : isDeadB M B S = true)
    (hS4 : card S = 4) (hd1 : stratumDeg M B S = 1)
    (hZ1 : IsZeroGapFace M B S T1) (hZ2 : IsZeroGapFace M B S T2) (hZ3 : IsZeroGapFace M B S T3)
    {a : Fin n} (ha1 : T1 a = true) (ha2 : T2 a = true) (ha3 : T3 a = true)
    (hdisj : ∀ q : Fin n, loopSetS M B T1 q = true → loopSetS M B T2 q = true → loopSetS M B T3 q = true → False) :
    2 ≤ card (fundSupp M B a) := by
  have hUS_eq := privUnion_eq_self_of_card4_d1 M hr hB hSB hdeadS hS4 hd1
  have hSind : M.isIndep S = true := by rw [← hUS_eq]; exact hdeadS
  have hSa : S a = true := hZ1.1 a ha1
  have haB : B a = false := compl_to_false (hSB a hSa)
  have hfc := (fundCirc_isCircuit M hB haB).1
  have hind_a : M.isIndep (sing a) = true :=
    indep_subset M hSind (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hSa)
  have hrk_a : M.rk (sing a) = 1 := by rw [(isIndep_iff M _).mp hind_a, card_sing]
  have hP_pos : 1 ≤ card (fundSupp M B a) := Classical.byContradiction fun h0 => by
    have hemp : fundSupp M B a = emptySet := card_eq_zero_iff.mp (by omega)
    have hfc_eq : fundCirc M B a = sing a := by
      unfold fundCirc; rw [hemp]; apply subset_ext; intro z; unfold ins sing emptySet; simp
    rw [hfc_eq] at hfc; rw [hfc.1] at hind_a; exact Bool.noConfusion hind_a
  exact Classical.byContradiction fun hlt => by
    have hc1 : card (fundSupp M B a) = 1 := by omega
    obtain ⟨q, hqP, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := fundSupp M B a) (by rw [card_empty, hc1]; omega)
    have hqB : B q = true := ((Bool.and_eq_true _ _).mp hqP).1
    have hP_eq : fundSupp M B a = sing q :=
      (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hqP) (by rw [card_sing, hc1])).symm
    have haq : a ≠ q := fun h => by rw [h, hqB] at haB; exact Bool.noConfusion haB
    have hfc_eq : fundCirc M B a = ins q (sing a) := by
      unfold fundCirc; rw [hP_eq]; apply subset_ext; intro z; unfold ins sing; exact Bool.or_comm _ _
    have hfc_c2 : card (ins q (sing a)) = 2 := by rw [card_ins_of_false (by unfold sing; simp [haq.symm]), card_sing]
    have hfc_lt2 : M.rk (ins q (sing a)) < 2 := by
      have hle := M.rk_le_card (ins q (sing a)); rw [hfc_c2] at hle
      have hne : M.rk (ins q (sing a)) ≠ 2 := fun heq => by
        have hind' : M.isIndep (fundCirc M B a) = true := (isIndep_iff M _).mpr (by rw [hfc_eq, hfc_c2, heq])
        rw [hfc.1] at hind'; exact Bool.noConfusion hind'
      omega
    have hfc_ge1 : 1 ≤ M.rk (ins q (sing a)) := by
      have := M.rk_mono (sing a) (ins q (sing a)) (sub_ins q (sing a)); omega
    have hcl_a : cl M (sing a) q = true := by unfold cl; apply decide_eq_true; omega
    have h1 := ((zeroGap_quad_props M hr hB hSB hdeadS hS4 hd1 hZ1).2.2 q hqB).mpr
      (cl_mono M (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact ha1) q hcl_a)
    have h2 := ((zeroGap_quad_props M hr hB hSB hdeadS hS4 hd1 hZ2).2.2 q hqB).mpr
      (cl_mono M (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact ha2) q hcl_a)
    have h3 := ((zeroGap_quad_props M hr hB hSB hdeadS hS4 hd1 hZ3).2.2 q hqB).mpr
      (cl_mono M (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact ha3) q hcl_a)
    exact hdisj q h1 h2 h3

/-- In a zero-gap dead triple `T` with `d_T = 1`, `|L_T| = 2`, and `∀ x ∈ T, 2 ≤ |P_x|`,
    if the `ltE`-smallest element `t0` fails to survive in `tripleD1Fibre M B T`, then
    there exists `y ∈ T \ {t0}` that also fails to survive with `P_{t0} = P_y = L_T`! -/
private theorem triple_d1_t0_fail_forces_P_eq {n : Nat} (M : FinMatroid n) (hr : M.rank = 5)
    {B S T : Subset n} (hB : IsBasis M B) (hSB : sub S (compl B)) (hdeadS : isDeadB M B S = true)
    (hS4 : card S = 4) (hd1S : stratumDeg M B S = 1) (hZ : IsZeroGapFace M B S T)
    (hT3 : card T = 3) (hd1T : stratumDeg M B T = 1) (hLT2 : card (loopSetS M B T) = 2)
    {t0 t1 t2 : Fin n} (hsort : sortedElems M B T = [t0, t1, t2])
    (hPge2 : ∀ x : Fin n, T x = true → 2 ≤ card (fundSupp M B x))
    (hnm0 : unitMono t0 ∉ tripleD1Fibre M B T) :
    ∃ y : Fin n, T y = true ∧ y ≠ t0 ∧ unitMono y ∉ tripleD1Fibre M B T ∧
      fundSupp M B t0 = loopSetS M B T ∧ fundSupp M B y = loopSetS M B T := by
  have ⟨hUT_eq, hbase1, _⟩ := zeroGap_quad_props M hr hB hSB hdeadS hS4 hd1S hZ
  have hTdead := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
  have hTB : sub T (compl B) := sub_trans hZ.1 hSB
  have ⟨hVT_d1, hsurv0⟩ := tripleD1Fibre_valid M hr hB hTB hT3 hTdead hd1T
    (fun X => if X = T then tripleD1Fibre M B T else pairFibre M B X) (by simp)
    (fun R hRT hR2 => by
      have hne : R ≠ T := fun h => by rw [h, hT3] at hR2; omega
      simp [hne])
  have hforb0 : isForb1 M B (pairFibre M B) T t0 :=
    Classical.byContradiction fun hnf => hnm0 (hsurv0 t0 [t1, t2] hsort hnf)
  have hF0 : ∀ R : Subset n, sub R T → R ≠ emptySet → R ≠ T → isDeadB M B R = true → zeroMono ∈ pairFibre M B R := by
    intro R hRT hRne hRneT hRd
    have hRlt := card_lt_of_sub_ne hRT hRneT
    have hRpos : 1 ≤ card R := Classical.byContradiction fun h => hRne (card_eq_zero_iff.mp (by omega))
    have hR2 : card R = 2 := by
      by_cases h1 : card R = 1
      · exfalso
        obtain ⟨u, hu, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := R) (by rw [card_empty, h1]; omega)
        have hReq : R = sing u := (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hu) (by rw [card_sing, h1])).symm
        rw [hReq, singleton_live M hB (compl_to_false (hTB u (hRT u hu)))] at hRd; exact Bool.noConfusion hRd
      · omega
    have hVR := pairFibre_valid_all M hr hB (sub_trans hRT hTB) hR2 hRd (pairFibre M B) rfl
    cases hp : pairFibre M B R with
    | nil => exact absurd hp hVR.1.2.1
    | cons u _ =>
      rw [← hp]; exact hVR.1.1.2 u (by rw [hp]; exact List.mem_cons_self) zeroMono (fun _ => Nat.zero_le _)
  have ⟨hTt0, hdich⟩ := forb1_dichotomy M hTdead (pairFibre M B) hF0 hforb0
  have hs := isSortedLt_sortedElems M B T; rw [hsort] at hs
  rcases hdich with hA | ⟨R, hZR, hRt0, hnmR⟩
  · -- Type A is impossible since 2 ≤ |P_{t0}| and t0 is ltE-minimal in T!
    exfalso
    obtain ⟨b, TA, _, _, hbPt0, _, hTAs, hTAne, hTAneT, _, hTAf, hTAt0, _, hball, _⟩ :=
      typeA_witness_unique M hB hTB hTdead hA
    have hTAlt : card TA < 3 := by rw [← hT3]; exact card_lt_of_sub_ne hTAs hTAneT
    have hTApos : 1 ≤ card TA := Classical.byContradiction fun h => hTAne (card_eq_zero_iff.mp (by omega))
    have h12 : card TA = 1 ∨ card TA = 2 := by omega
    rcases h12 with hc1 | hc2
    · have hTAeq : TA = sing t0 :=
        (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hTAt0) (by rw [card_sing, hc1])).symm
      rw [hTAeq] at hTAf
      have h1 := (firesB_iff M B (sing t0) _).mp hTAf t0 (by unfold sing; simp)
      rw [baseline_sing_eq_card_fundCirc] at h1
      have ht0B : B t0 = false := compl_to_false (hTB t0 hTt0)
      have hnt0 : fundSupp M B t0 t0 = false := by cases h : fundSupp M B t0 t0; rfl; exfalso; have := ((Bool.and_eq_true _ _).mp h).1; rw [ht0B] at this; exact Bool.noConfusion this
      have hfc_c : card (fundCirc M B t0) = card (fundSupp M B t0) + 1 := by unfold fundCirc; rw [card_ins_of_false hnt0]
      unfold addMono unitMono at h1; rw [hbase1 t0 hTt0] at h1; simp at h1
      have := hPge2 t0 hTt0; omega
    · obtain ⟨j, hjTA, hjt0_f⟩ := exists_mem_sdiff_of_card_lt (A := sing t0) (B := TA) (by rw [card_sing, hc2]; omega)
      have hjt0 : j ≠ t0 := fun h => by subst h; unfold sing at hjt0_f; simp at hjt0_f
      have hTAeq : TA = union (sing t0) (sing j) :=
        (eq_of_sub_of_card_eq (fun z hz => by rcases mem_pair_iff.mp hz with rfl | rfl <;> assumption)
          (by rw [card_pair_of_ne hjt0.symm, hc2])).symm
      -- Show P_j ⊆ P_{t0} (since baseline M B TA j ≤ 1 ⇒ privBlock M B TA j = sing j)!
      have hfj := (firesB_iff M B TA _).mp hTAf j hjTA
      unfold addMono unitMono at hfj; simp [hjt0] at hfj; rw [hbase1 j (hTAs j hjTA)] at hfj
      have hPj_sub : sub (fundSupp M B j) (fundSupp M B t0) := fun z hz => by
        cases hzt0 : fundSupp M B t0 z
        · exfalso
          have hzB : B z = true := ((Bool.and_eq_true _ _).mp hz).1
          have hzj : z ≠ j := fun h => by subst h; have := hTB z (hTAs z hjTA); unfold compl at this; rw [hzB] at this; exact Bool.noConfusion this
          have hzW : privBlock M B TA j z = true := by
            unfold privBlock; rw [Bool.or_eq_true]; right; rw [hz, Bool.true_and]
            rw [List.all_eq_true]; intro w _
            cases hTAw : TA w; simp
            by_cases hwj : w = j; subst hwj; simp
            rw [hTAeq] at hTAw; rcases mem_pair_iff.mp hTAw with rfl | rfl
            · simp [hzt0]
            · exact absurd rfl hwj
          have hsub2 : sub (union (sing j) (sing z)) (privBlock M B TA j) := fun u hu => by
            rcases mem_pair_iff.mp hu with rfl | rfl
            · unfold privBlock; simp
            · exact hzW
          have hge2 := card_mono hsub2; rw [card_pair_of_ne hzj.symm] at hge2
          unfold baseline at hfj; simp [hjTA] at hfj; omega
        · rfl
      have hPj_ne : fundSupp M B j ≠ fundSupp M B t0 := fun heq => by
        have := hball j hjTA hjt0; rw [heq, hbPt0] at this; exact Bool.noConfusion this
      have hPj_lt := card_lt_of_sub_ne hPj_sub hPj_ne
      have hjmem : j ∈ sortedElems M B T := (mem_sortedElems_iff M B T j).mpr (hTAs j hjTA)
      rw [hsort] at hjmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hjmem
      have hlt_t0j : ltE M B t0 j = true := by
        rcases hjmem with h0 | h1 | h2
        · exact absurd h0 hjt0
        · rw [h1]; exact hs.1 t1 List.mem_cons_self
        · rw [h2]; exact hs.1 t2 (List.mem_cons_of_mem _ List.mem_cons_self)
      have hle := card_fundSupp_le_of_ltE M B hlt_t0j; omega
  · -- Type B: R is a zero-gap dead pair {t0, y} ⊂ T with unitMono t0 ∉ pairFibre M B R!
    have ⟨_, hUR_sub_UT, hRdead⟩ := zeroGap_privUnion_sub_and_dead M hTdead hZR
    have hRlt : card R < 3 := by rw [← hT3]; exact card_lt_of_sub_ne hZR.1 hZR.2.2.1
    have hRpos : 1 ≤ card R := Classical.byContradiction fun h => hZR.2.1 (card_eq_zero_iff.mp (by omega))
    have hR2 : card R = 2 := by
      by_cases h1 : card R = 1
      · exfalso
        obtain ⟨u, hu, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := R) (by rw [card_empty, h1]; omega)
        have hReq : R = sing u := (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hu) (by rw [card_sing, h1])).symm
        rw [hReq, singleton_live M hB (compl_to_false (hTB u (hZR.1 u hu)))] at hRdead; exact Bool.noConfusion hRdead
      · omega
    obtain ⟨y, hyR, hyt0_f⟩ := exists_mem_sdiff_of_card_lt (A := sing t0) (B := R) (by rw [card_sing, hR2]; omega)
    have hyt0 : y ≠ t0 := fun h => by subst h; unfold sing at hyt0_f; simp at hyt0_f
    have hReq : R = union (sing t0) (sing y) :=
      (eq_of_sub_of_card_eq (fun z hz => by rcases mem_pair_iff.mp hz with rfl | rfl <;> assumption)
        (by rw [card_pair_of_ne hyt0.symm, hR2])).symm
    have hTy : T y = true := hZR.1 y hyR
    -- sortedElems M B R = [t0, y]!
    have hlt_t0y : ltE M B t0 y = true := by
      have hymem : y ∈ sortedElems M B T := (mem_sortedElems_iff M B T y).mpr hTy
      rw [hsort] at hymem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hymem
      rcases hymem with h0 | h1 | h2
      · exact absurd h0 hyt0
      · rw [h1]; exact hs.1 t1 List.mem_cons_self
      · rw [h2]; exact hs.1 t2 (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨r0, r1, hsortR, hr01, _, hR_r01⟩ := sortedElems_pair M B R hR2
    have hsortR_eq : sortedElems M B R = [t0, y] := by
      have hr0R : R r0 = true := by rw [hR_r01]; unfold union sing; simp
      have hr1R : R r1 = true := by rw [hR_r01]; unfold union sing; simp
      rw [hReq] at hr0R hr1R
      rcases mem_pair_iff.mp hr0R with rfl | rfl <;> rcases mem_pair_iff.mp hr1R with rfl | rfl
      · rw [ltE_irrefl] at hr01; exact Bool.noConfusion hr01
      · exact hsortR
      · rw [ltE_asym M B hlt_t0y] at hr01; exact Bool.noConfusion hr01
      · rw [ltE_irrefl] at hr01; exact Bool.noConfusion hr01
    -- stratumDeg M B R = 0 (if ≥ 1, pairFibre_valid_and_mem gives unitMono t0 ∈ pairFibre M B R!)
    have hd0R : stratumDeg M B R = 0 := Classical.byContradiction fun hne0 => by
      have hm := ((pairFibre_valid_and_mem M hr hB (sub_trans hZR.1 hTB) hR2 hRdead (by omega) (pairFibre M B) rfl).2 t0 y hsortR_eq).1
      have heq_u : embed2 t0 y (m2 1 0) = unitMono t0 := by
        funext z; unfold embed2 m2 unitMono; by_cases h1 : z = t0
        · subst h1; simp
        · by_cases h2 : z = y
          · subst h2; simp [hyt0]
          · simp [h1, h2]
      rw [heq_u] at hm; exact hnmR hm
    -- privUnion M B R = R (size 2) ⇒ card (stratumP M B R) = 2!
    have hUR_eq : privUnion M B R = R := by
      have hsub1 : sub R (privUnion M B R) := fun z hz => by unfold privUnion; rw [List.any_eq_true]; exact ⟨z, List.mem_finRange z, by unfold privBlock; simp [hz]⟩
      have hsub2 : sub (privUnion M B R) R := fun z hz => by
        have hzA := privUnion_sub_stratumA M B R z hz; unfold stratumA union at hzA
        rcases (Bool.or_eq_true _ _).mp hzA with h1 | h2
        · exact h1
        · exfalso; have hzT : T z = true := by rw [← hUT_eq]; exact hUR_sub_UT z hz
          have := hTB z hzT; unfold compl at this; rw [stratumP_sub_B M B R z h2] at this; exact Bool.noConfusion this
      exact subset_ext fun z => by
        cases h1 : privUnion M B R z
        · cases h2 : R z; rfl; exfalso; have := hsub1 z h2; rw [h1] at this; exact Bool.noConfusion this
        · exact (hsub2 z h1).symm
    have ⟨hKR_rk, hKR_le, _⟩ := stratumK_rank_and_coloopless M hB (sub_trans hZR.1 hTB) hRdead
    have hPR2 : card (stratumP M B R) = 2 := by rw [hUR_eq, hR2, hd0R] at hKR_rk; rw [hUR_eq, hR2] at hKR_le; omega
    have hPt0_sub : sub (fundSupp M B t0) (stratumP M B R) := fun z hz => by
      unfold stratumP; rw [List.any_eq_true]; exact ⟨t0, List.mem_finRange t0, by simp [hRt0, hz]⟩
    have hPy_sub : sub (fundSupp M B y) (stratumP M B R) := fun z hz => by
      unfold stratumP; rw [List.any_eq_true]; exact ⟨y, List.mem_finRange y, by simp [hyR, hz]⟩
    have hPt0_eq : fundSupp M B t0 = stratumP M B R :=
      eq_of_sub_of_card_eq hPt0_sub (by have := card_mono hPt0_sub; have := hPge2 t0 hTt0; omega)
    have hPy_eq : fundSupp M B y = stratumP M B R :=
      eq_of_sub_of_card_eq hPy_sub (by have := card_mono hPy_sub; have := hPge2 y hTy; omega)
    -- Show loopSetS M B R = stratumP M B R (size 2), hence loopSetS M B R = loopSetS M B T!
    have hLR_eq_PR : loopSetS M B R = stratumP M B R := by
      apply subset_ext; intro q
      unfold loopSetS sdiff; rw [hUR_eq]
      cases hqP : stratumP M B R q
      · simp
      · have hqB := stratumP_sub_B M B R q hqP
        have hq_notR : R q = false := by cases h : R q; rfl; exfalso; have := hTB q (hZR.1 q h); unfold compl at this; rw [hqB] at this; exact Bool.noConfusion this
        have hRind : M.isIndep R = true := by rw [← hUR_eq]; exact hRdead
        have hRrk2 : M.rk R = 2 := by rw [(isIndep_iff M R).mp hRind, hR2]
        have hArk2 : M.rk (stratumA M B R) = 2 := by
          have h1 := (stratumA_rank_and_coloopless M hB (sub_trans hZR.1 hTB)).1
          unfold FinMatroid.rank at h1; rw [Case1Pairs.restrictSub_rk] at h1
          have hif : inter fullSet (stratumA M B R) = stratumA M B R := subset_ext fun z => by unfold inter fullSet; simp
          rw [hif] at h1; omega
        have hsubA : sub (ins q R) (stratumA M B R) := fun z hz => by
          unfold ins at hz; unfold stratumA union
          rcases (Bool.or_eq_true _ _).mp hz with h | h
          · rw [of_decide_eq_true h]; simp [hqP]
          · simp [h]
        have hle := M.rk_mono _ _ hsubA
        have hge := M.rk_mono R (ins q R) (sub_ins q R)
        have hcl : cl M R q = true := by unfold cl; apply decide_eq_true; omega
        simp [hq_notR, hcl]
    have hLR_sub := zeroGap_loopSet_sub M hTdead hZR
    have hLR_eq_LT : loopSetS M B R = loopSetS M B T :=
      eq_of_sub_of_card_eq hLR_sub (by rw [hLR_eq_PR, hPR2, hLT2])
    -- Also unitMono y ∉ tripleD1Fibre M B T!
    have hnm_y : unitMono y ∉ tripleD1Fibre M B T := fun hmy => by
      have hfireR : firesB M B R (addMono (baseline M B T) (unitMono y)) = true := by
        apply (firesB_iff M B R _).mpr; intro z hz; unfold addMono; rw [hZR.2.2.2 z hz]; omega
      have hmemR := (hVT_d1.2.2.2 (unitMono y) (by simp [hmy]) R hZR.1 hZR.2.1 hZR.2.2.1 hfireR).2
      have hRneT : R ≠ T := hZR.2.2.1
      simp only [hRneT, ↓reduceIte] at hmemR
      have hsub_eq : subMono (restrictMono R (addMono (baseline M B T) (unitMono y))) (baseline M B R) = unitMono y := by
        funext z; unfold subMono restrictMono addMono unitMono
        cases hRz : R z
        · have hzy : z ≠ y := fun h => by rw [h, hyR] at hRz; exact Bool.noConfusion hRz
          simp [hzy]
        · rw [hZR.2.2.2 z hRz]; by_cases hzy : z = y <;> simp [hzy]
      rw [hsub_eq] at hmemR
      have hVR := pairFibre_valid_all M hr hB (sub_trans hZR.1 hTB) hR2 hRdead (pairFibre M B) rfl
      have hdeg := hVR.1.2.2.1 (unitMono y) hmemR
      rw [monoDeg_unitMono, hd0R] at hdeg; omega
    exact ⟨y, hTy, hyt0, hnm_y, hPt0_eq.trans (hLR_eq_PR.symm.trans hLR_eq_LT), hPy_eq.trans (hLR_eq_PR.symm.trans hLR_eq_LT)⟩

/-- No zero-gap dead triple `T` (with `privUnion M B T = T`) can contain two distinct elements
    `x, y ∈ T` with `fundSupp M B x = P0` and `fundSupp M B y = P0` of size `card P0 = 2`. -/
private theorem no_two_equal_P2_in_zeroGap_triple {n : Nat} (M : FinMatroid n) {B T P0 : Subset n}
    (hB : IsBasis M B) (hTB : sub T (compl B)) (hTdead : isDeadB M B T = true)
    (hUT_eq : privUnion M B T = T) (hT3 : card T = 3)
    {x y : Fin n} (hTx : T x = true) (hTy : T y = true) (hxy : x ≠ y)
    (hPx : fundSupp M B x = P0) (hPy : fundSupp M B y = P0) (hP0_2 : card P0 = 2) : False := by
  have hcxy := card_pair_of_ne hxy
  obtain ⟨z, hTz, hz_not⟩ := exists_mem_sdiff_of_card_lt (A := union (sing x) (sing y)) (B := T) (by rw [hcxy, hT3]; omega)
  have hzx : z ≠ x := fun h => by subst h; unfold union sing at hz_not; simp at hz_not
  have hzy : z ≠ y := fun h => by subst h; unfold union sing at hz_not; simp at hz_not
  have hT_eq : T = ins z (union (sing x) (sing y)) :=
    (eq_of_sub_of_card_eq (fun u hu => by
      unfold ins at hu; rcases (Bool.or_eq_true _ _).mp hu with h | h
      · rw [of_decide_eq_true h]; exact hTz
      · rcases mem_pair_iff.mp h with rfl | rfl <;> assumption) (by rw [card_ins_of_false hz_not, hcxy, hT3])).symm
  have hPz_sub : sub (fundSupp M B z) P0 := fun q hq => by
    cases hq0 : P0 q
    · exfalso
      have hqB : B q = true := ((Bool.and_eq_true _ _).mp hq).1
      have hqW : privBlock M B T z q = true := by
        unfold privBlock; rw [Bool.or_eq_true]; right; rw [hq, Bool.true_and]
        rw [List.all_eq_true]; intro w _
        cases hTw : T w; simp
        by_cases hwz : w = z; subst hwz; simp
        rw [hT_eq] at hTw; unfold ins at hTw; simp only [decide_eq_false hwz, Bool.false_or] at hTw
        rcases mem_pair_iff.mp hTw with rfl | rfl
        · simp [hPx, hq0]
        · simp [hPy, hq0]
      have hqU : privUnion M B T q = true := by unfold privUnion; rw [List.any_eq_true]; exact ⟨z, List.mem_finRange z, by simp [hTz, hqW]⟩
      rw [hUT_eq] at hqU; have := hTB q hqU; unfold compl at this; rw [hqB] at this; exact Bool.noConfusion this
    · rfl
  have hPT_sub : sub (stratumP M B T) P0 := fun q hq => by
    unfold stratumP at hq; rw [List.any_eq_true] at hq
    obtain ⟨w, _, hw⟩ := hq; have ⟨hTw, hqw⟩ := (Bool.and_eq_true _ _).mp hw
    rw [hT_eq] at hTw; unfold ins at hTw
    rcases (Bool.or_eq_true _ _).mp hTw with h1 | h2
    · rw [of_decide_eq_true h1] at hqw; exact hPz_sub q hqw
    · rcases mem_pair_iff.mp h2 with rfl | rfl
      · rw [hPx] at hqw; exact hqw
      · rw [hPy] at hqw; exact hqw
  have hle1 := card_mono hPT_sub
  have hle2 := (stratumK_rank_and_coloopless M hB hTB hTdead).2.1
  rw [hUT_eq, hT3] at hle2; omega

/-- Helper: two distinct elements satisfying `p` in a `Nodup` list imply `2 ≤ countP p`. -/
private theorem two_le_countP_of_two_mem {α : Type} {l : List α} {p : α → Bool} {u v : α}
    (hnd : l.Nodup) (hu : u ∈ l) (hv : v ∈ l) (huv : u ≠ v) (hpu : p u = true) (hpv : p v = true) :
    2 ≤ l.countP p := by
  induction l with
  | nil => exact absurd hu List.not_mem_nil
  | cons a r ih =>
    have ⟨hna, hndr⟩ := List.nodup_cons.mp hnd
    rw [List.countP_cons]
    have hpos : ∀ {x : α}, x ∈ r → p x = true → 1 ≤ r.countP p := fun hx hpx => by
      have : 0 < r.countP p := List.countP_pos_iff.mpr ⟨_, hx, hpx⟩; omega
    rw [List.mem_cons] at hu hv
    rcases hu with rfl | hur <;> rcases hv with rfl | hvr
    · exact absurd rfl huv
    · simp only [hpu, ↓reduceIte]; have := hpos hvr hpv; omega
    · simp only [hpv, ↓reduceIte]; have := hpos hur hpu; omega
    · have := ih hndr hur hvr; cases p a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- **Core Analytic `λ = 3` Quadruple Theorem**:
    For every dead `d_S = 1` quadruple `S ⊆ compl B` with `card (loopSetS M B S) = 3`
    in a rank-5 matroid avoiding `R_8`, `card (forb1Set M B (subQuadFibre M B) S) ≤ 3`! -/
theorem quad_lambda3_forb_le_three {n : Nat} (M : FinMatroid n) (hr : M.rank = 5) {B S : Subset n}
    (hB : IsBasis M B) (hSB : sub S (compl B)) (hS4 : card S = 4)
    (hdeadS : isDeadB M B S = true) (hd1 : stratumDeg M B S = 1)
    (hL3 : card (loopSetS M B S) = 3) (hnoR8 : ¬ HasMarkedR8 M B) :
    card (forb1Set M B (subQuadFibre M B) S) ≤ 3 := by
  let F := subQuadFibre M B
  -- First establish validity of F on all proper dead faces of S!
  have hFvalid : ∀ T : Subset n, sub T S → T ≠ emptySet → T ≠ S → isDeadB M B T = true → IsValidFibre M B F T := by
    intro T hTS hTne hTneS hTd
    have hTB : sub T (compl B) := sub_trans hTS hSB
    have hTlt : card T < 4 := by rw [← hS4]; exact card_lt_of_sub_ne hTS hTneS
    have hTpos : 1 ≤ card T := Classical.byContradiction fun h => hTne (card_eq_zero_iff.mp (by omega))
    have hT23 : card T = 2 ∨ card T = 3 := by
      by_cases h1 : card T = 1
      · exfalso
        obtain ⟨u, hu, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := T) (by rw [card_empty, h1]; omega)
        have hTeq : T = sing u := (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hu) (by rw [card_sing, h1])).symm
        rw [hTeq, singleton_live M hB (compl_to_false (hTB u hu))] at hTd; exact Bool.noConfusion hTd
      · omega
    rcases hT23 with hT2 | hT3
    · exact pairFibre_valid_all M hr hB hTB hT2 hTd F (by unfold F subQuadFibre; simp [hT2])
    · have hPT5 : card (stratumP M B T) ≤ 5 := by have := card_mono (stratumP_sub_B M B T); rw [hB.2, hr] at this; exact this
      have hUT3 : 3 ≤ card (privUnion M B T) := by
        have := card_mono (A := T) (B := privUnion M B T) (fun z hz => by unfold privUnion; rw [List.any_eq_true]; exact ⟨z, List.mem_finRange z, by unfold privBlock; simp [hz]⟩)
        omega
      have ⟨hdk, _, _⟩ := stratumK_rank_and_coloopless M hB hTB hTd
      have hd_le2 : stratumDeg M B T ≤ 2 := by omega
      have h012 : stratumDeg M B T = 0 ∨ stratumDeg M B T = 1 ∨ stratumDeg M B T = 2 := by omega
      have hFp : ∀ R : Subset n, sub R T → card R = 2 → F R = pairFibre M B R := fun R _ hR2 => by unfold F subQuadFibre; simp [hR2]
      rcases h012 with hd0 | hd1' | hd2'
      · apply rankZero_fibre_valid M hB hTB hTd hd0 F
        · intro R hRT hRne hRneT hRd
          have hRlt : card R < 3 := by rw [← hT3]; exact card_lt_of_sub_ne hRT hRneT
          have hRpos : 1 ≤ card R := Classical.byContradiction fun h => hRne (card_eq_zero_iff.mp (by omega))
          have hR2 : card R = 2 := by
            by_cases h1 : card R = 1
            · exfalso
              obtain ⟨u, hu, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := R) (by rw [card_empty, h1]; omega)
              have hReq : R = sing u := (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hu) (by rw [card_sing, h1])).symm
              rw [hReq, singleton_live M hB (compl_to_false (hTB u (hRT u hu)))] at hRd; exact Bool.noConfusion hRd
            · omega
          have hVR := pairFibre_valid_all M hr hB (sub_trans hRT hTB) hR2 hRd F (hFp R hRT hR2)
          cases hp : F R with
          | nil => exact absurd hp hVR.1.2.1
          | cons u _ => rw [← hp]; exact hVR.1.1.2 u (by rw [hp]; exact List.mem_cons_self) zeroMono (fun _ => Nat.zero_le _)
        · unfold F subQuadFibre; simp [hT3, hd0]
      · exact (tripleD1Fibre_valid M hr hB hTB hT3 hTd hd1' F (by unfold F subQuadFibre; simp [hT3, hd1']) hFp).1
      · exact (tripleD2Fibre_valid M hr hB hTB hT3 hTd hd2' hnoR8 F (by unfold F subQuadFibre; simp [hT3, hd2']) hFp).1
  have hF0 : ∀ T : Subset n, sub T S → T ≠ emptySet → T ≠ S → isDeadB M B T = true → zeroMono ∈ F T := by
    intro T hTS hTne hTneS hTd
    have hV := hFvalid T hTS hTne hTneS hTd
    cases hFT : F T with
    | nil => exact absurd hFT hV.1.2.1
    | cons u _ => rw [← hFT]; exact hV.1.1.2 u (by rw [hFT]; exact List.mem_cons_self) zeroMono (fun _ => Nat.zero_le _)
  -- Assume by contradiction card (forb1Set M B F S) ≥ 4, i.e., EVERY x ∈ S is forbidden!
  exact Classical.byContradiction fun hgt3 => by
    have hsubS : sub (forb1Set M B F S) S := fun x hx => ((Bool.and_eq_true _ _).mp hx).1
    have hle4 : card (forb1Set M B F S) ≤ 4 := by rw [← hS4]; exact card_mono hsubS
    have hgt3' : ¬ card (forb1Set M B F S) ≤ 3 := hgt3
    have heq4 : card (forb1Set M B F S) = 4 := by omega
    have hforb_eq_S : forb1Set M B F S = S := eq_of_sub_of_card_eq hsubS (by omega)
    -- Build the (cov, loopOf) cover system on S (exactly as in card_forb1Set_le_of_lambda_le_two)!
    have hex_pair : ∀ x : Fin n, S x = true →
        ∃ (covX loopX : Subset n),
          covX x = true ∧ sub covX S ∧ sub loopX (loopSetS M B S) ∧ card covX = card loopX ∧
          ((∃ (b : Fin n) (T_A : Subset n), covX = sing x ∧ loopX = sing b ∧
              loopSetS M B S b = true ∧ minSpanU M (privUnion M B S) b x = true ∧ fundSupp M B x b = true ∧
              (∀ j : Fin n, S j = true → minSpanU M (privUnion M B S) b j = true → fundSupp M B j b = true → j = x) ∧
              sub T_A S ∧ T_A ≠ emptySet ∧ T_A ≠ S ∧ isDeadB M B T_A = false ∧
              firesB M B T_A (addMono (baseline M B S) (unitMono x)) = true ∧ T_A x = true ∧
              sub (minSpanU M (privUnion M B S) b) (inter (privUnion M B T_A) (privUnion M B S)) ∧
              (∀ j : Fin n, T_A j = true → j ≠ x → fundSupp M B j b = false) ∧
              (∀ z : Fin n, inter (privUnion M B T_A) (privUnion M B S) z = true → ∃ j : Fin n, T_A j = true ∧ privBlock M B S j z = true)) ∨
           (∃ T : Subset n, IsZeroGapFace M B S T ∧ covX = forbBSet F T ∧ loopX = loopSetS M B T)) := by
      intro x hxS
      have hfx : forb1Set M B F S x = true := by rw [hforb_eq_S]; exact hxS
      have ⟨_, hfb⟩ := (Bool.and_eq_true _ _).mp hfx
      have ⟨_, hdich⟩ := forb1_dichotomy M hdeadS F hF0 ((isForb1Bool_iff M B F S x).mp hfb)
      rcases hdich with hA | ⟨T, hZ, hTx, hnm⟩
      · obtain ⟨b, T_A, hbLS, hDbi, hbPi, huniq, hTAs, hTAne, hTAneS, hTAl, hTAf, hTAi, hDbTA, hball, hblks⟩ :=
          typeA_witness_unique M hB hSB hdeadS hA
        exact ⟨sing x, sing b, by unfold sing; simp,
          fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hxS,
          fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hbLS,
          by rw [card_sing, card_sing],
          Or.inl ⟨b, T_A, rfl, rfl, hbLS, hDbi, hbPi, huniq, hTAs, hTAne, hTAneS, hTAl, hTAf, hTAi, hDbTA, hball, hblks⟩⟩
      · have hTd := (zeroGap_privUnion_sub_and_dead M hdeadS hZ).2.2
        have hVT := hFvalid T hZ.1 hZ.2.1 hZ.2.2.1 hTd
        exact ⟨forbBSet F T, loopSetS M B T, (mem_forbBSet_iff F T x).mpr ⟨hTx, hnm⟩,
          fun z hz => hZ.1 z ((mem_forbBSet_iff F T z).mp hz).1,
          zeroGap_loopSet_sub M hdeadS hZ, card_forbBSet_eq_card_loopSetS M hB (sub_trans hZ.1 hSB) hTd F hVT,
          Or.inr ⟨T, hZ, rfl, rfl⟩⟩
    let cov : Fin n → Subset n := fun x => if h : S x = true then Classical.choose (hex_pair x h) else emptySet
    let loopOf : Fin n → Subset n := fun x => if h : S x = true then Classical.choose (Classical.choose_spec (hex_pair x h)) else emptySet
    have hspec : ∀ x (h : S x = true),
        cov x x = true ∧ sub (cov x) S ∧ sub (loopOf x) (loopSetS M B S) ∧ card (cov x) = card (loopOf x) ∧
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
    have hinter : ∀ x y : Fin n, S x = true → S y = true →
        card (inter (loopOf x) (loopOf y)) ≤ card (inter (cov x) (cov y)) := by
      intro x y hx hy
      rcases (hspec x hx).2.2.2.2 with ⟨bx, TAx, hcx, hlx, hbxLS, hDbx, hbxPx, huniqX, hTAxs, hTAxne, hTAxneS, hTAxl, hTAxf, hTAxi, hDbTAx, hballx, hblksx⟩ | ⟨Tx, hZx, hcx, hlx⟩ <;>
      rcases (hspec y hy).2.2.2.2 with ⟨by_, TAy, hcy, hly, hbyLS, hDby, hbyPy, huniqY, hTAys, hTAyne, hTAyneS, hTAyl, hTAyf, hTAyi, hDbTAy, hbally, hblksy⟩ | ⟨Ty, hZy, hcy, hly⟩
      · rw [hcx, hcy, hlx, hly]
        by_cases hb : bx = by_
        · subst hb; have hxy : x = y := (huniqX y hy hDby hbyPy).symm; subst hxy
          have hself : ∀ u : Fin n, inter (sing u) (sing u) = sing u := fun u => by apply subset_ext; intro z; unfold inter sing; cases decide (z = u) <;> rfl
          rw [hself bx, hself x, card_sing, card_sing]; omega
        · have hi : inter (sing bx) (sing by_) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h1 : z = bx; subst h1; simp [hb]; simp [h1]
          rw [hi, card_empty]; omega
      · rw [hcx, hcy, hlx, hly]
        cases hLT : loopSetS M B Ty bx
        · have hi : inter (sing bx) (loopSetS M B Ty) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h1 : z = bx; subst h1; simp [hLT]; simp [h1]
          rw [hi, card_empty]; omega
        · have hTyd := (zeroGap_privUnion_sub_and_dead M hdeadS hZy).2.2
          have hVTy := hFvalid Ty hZy.1 hZy.2.1 hZy.2.2.1 hTyd
          have ⟨hTyx, hnm⟩ := no_collision_typeA_zeroGap M hr hB hSB hdeadS (Or.inr hS4) hd1 F hZy hVTy
            hbxLS hDbx hbxPx hTAxs hTAxne hTAxneS hTAxl hTAxf hTAxi hDbTAx hballx hblksx hLT
          have h1 := card_mono (inter_sub_left (sing bx) (loopSetS M B Ty)); rw [card_sing] at h1
          have h2 := card_mono (A := sing x) (B := inter (sing x) (forbBSet F Ty)) (fun z hz => by
            unfold sing at hz; rw [of_decide_eq_true hz]; unfold inter sing; simp [(mem_forbBSet_iff F Ty x).mpr ⟨hTyx, hnm⟩])
          rw [card_sing] at h2; omega
      · rw [hcx, hcy, hlx, hly]
        cases hLT : loopSetS M B Tx by_
        · have hi : inter (loopSetS M B Tx) (sing by_) = emptySet := by apply subset_ext; intro z; unfold inter sing emptySet; by_cases h1 : z = by_; subst h1; simp [hLT]; simp [h1]
          rw [hi, card_empty]; omega
        · have hTxd := (zeroGap_privUnion_sub_and_dead M hdeadS hZx).2.2
          have hVTx := hFvalid Tx hZx.1 hZx.2.1 hZx.2.2.1 hTxd
          have ⟨hTxy, hnm⟩ := no_collision_typeA_zeroGap M hr hB hSB hdeadS (Or.inr hS4) hd1 F hZx hVTx
            hbyLS hDby hbyPy hTAys hTAyne hTAyneS hTAyl hTAyf hTAyi hDbTAy hbally hblksy hLT
          have h1 := card_mono (inter_sub_right (loopSetS M B Tx) (sing by_)); rw [card_sing] at h1
          have h2 := card_mono (A := sing y) (B := inter (forbBSet F Tx) (sing y)) (fun z hz => by
            unfold sing at hz; rw [of_decide_eq_true hz]; unfold inter sing; simp [(mem_forbBSet_iff F Tx y).mpr ⟨hTxy, hnm⟩])
          rw [card_sing] at h2; omega
      · rw [hcx, hcy, hlx, hly]
        exact intersection_bound_zeroGap M hr hB hSB hdeadS (Or.inr hS4) hd1 F hFvalid hZx hZy
    -- Apply the Star Lemma!
    obtain ⟨a, b, c, d, l1, l2, l3, x1, x2, x3,
      hSa, hSb, hSc, hSd, hab, hac, had, hbc, hbd, hcd,
      hx1, hx2, hx3, hl1, hl2, hl3, hne12, hne13, hne23,
      hC1, hL1, hC2, hL2, hC3, hL3'⟩ :=
      star_cover_of_card4_lambda3 hS4 hL3 cov loopOf
        (fun x hx => (hspec x hx).1) (fun x hx => (hspec x hx).2.1)
        (fun x hx => (hspec x hx).2.2.1) (fun x hx => (hspec x hx).2.2.2.1) hinter
    -- Each of x1, x2, x3 has |cov| = 2, so MUST be Type B (zero-gap faces T1, T2, T3)!
    have hgetT : ∀ (xk u v p q : Fin n), S xk = true → u ≠ v →
        cov xk = union (sing u) (sing v) → loopOf xk = union (sing p) (sing q) →
        ∃ T : Subset n, IsZeroGapFace M B S T ∧ forbBSet F T = union (sing u) (sing v) ∧ loopSetS M B T = union (sing p) (sing q) := by
      intro xk u v p q hxk huv hCk hLk
      rcases (hspec xk hxk).2.2.2.2 with ⟨_, _, hcs, _⟩ | ⟨T, hZ, hCT, hLT⟩
      · exfalso; have hc2 := card_pair_of_ne huv; rw [← hCk, hcs, card_sing] at hc2; omega
      · exact ⟨T, hZ, hCT.symm.trans hCk, hLT.symm.trans hLk⟩
    obtain ⟨T1, hZ1, hFB1, hLT1⟩ := hgetT x1 a b l2 l3 hx1 hab hC1 hL1
    obtain ⟨T2, hZ2, hFB2, hLT2⟩ := hgetT x2 a c l1 l3 hx2 hac hC2 hL2
    obtain ⟨T3, hZ3, hFB3, hLT3⟩ := hgetT x3 a d l1 l2 hx3 had hC3 hL3'
    -- Extract the cyclic triple structure: |T1| = |T2| = |T3| = 3!
    have hUS_eq := privUnion_eq_self_of_card4_d1 M hr hB hSB hdeadS hS4 hd1
    have hSind : M.isIndep S = true := by rw [← hUS_eq]; exact hdeadS
    have ha1 : T1 a = true := ((mem_forbBSet_iff F T1 a).mp (by rw [hFB1]; unfold union sing; simp)).1
    have hb1 : T1 b = true := ((mem_forbBSet_iff F T1 b).mp (by rw [hFB1]; unfold union sing; simp)).1
    have ha2 : T2 a = true := ((mem_forbBSet_iff F T2 a).mp (by rw [hFB2]; unfold union sing; simp)).1
    have hc2 : T2 c = true := ((mem_forbBSet_iff F T2 c).mp (by rw [hFB2]; unfold union sing; simp)).1
    have ha3 : T3 a = true := ((mem_forbBSet_iff F T3 a).mp (by rw [hFB3]; unfold union sing; simp)).1
    have hd3 : T3 d = true := ((mem_forbBSet_iff F T3 d).mp (by rw [hFB3]; unfold union sing; simp)).1
    have hlB : ∀ l : Fin n, loopSetS M B S l = true → B l = true := fun l hl =>
      stratumP_sub_B M B S l ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hl).1).1
    -- For each l_k, find y_k ∈ (T_j ∩ T_m) \ T_k using minSpanU M S l_k!
    have hfind_y : ∀ (l : Fin n) (Ta Tb Tc : Subset n),
        loopSetS M B S l = true →
        IsZeroGapFace M B S Ta → IsZeroGapFace M B S Tb → IsZeroGapFace M B S Tc →
        loopSetS M B Ta l = false → loopSetS M B Tb l = true → loopSetS M B Tc l = true →
        ∃ y : Fin n, S y = true ∧ Ta y = false ∧ Tb y = true ∧ Tc y = true := by
      intro l Ta Tb Tc hlLS hZa hZb hZc hna hlb hlc
      have hlB' := hlB l hlLS
      have hclS : cl M S l = true := by rw [← hUS_eq]; exact ((Bool.and_eq_true _ _).mp hlLS).2
      have hcl_b := ((zeroGap_quad_props M hr hB hSB hdeadS hS4 hd1 hZb).2.2 l hlB').mp hlb
      have hcl_c := ((zeroGap_quad_props M hr hB hSB hdeadS hS4 hd1 hZc).2.2 l hlB').mp hlc
      have hsub_b := (cl_iff_minSpanU_sub M hSind hclS hZb.1).mp hcl_b
      have hsub_c := (cl_iff_minSpanU_sub M hSind hclS hZc.1).mp hcl_c
      have hnot_sub_a : ¬ sub (minSpanU M S l) Ta := fun hs => by
        have hcl_a := (cl_iff_minSpanU_sub M hSind hclS hZa.1).mpr hs
        have := ((zeroGap_quad_props M hr hB hSB hdeadS hS4 hd1 hZa).2.2 l hlB').mpr hcl_a
        rw [hna] at this; exact Bool.noConfusion this
      have hex : ∃ y : Fin n, minSpanU M S l y = true ∧ Ta y = false :=
        Classical.byContradiction fun hno => hnot_sub_a (fun y hy => by
          cases h : Ta y; exfalso; exact hno ⟨y, hy, h⟩; rfl)
      obtain ⟨y, hyD, hyna⟩ := hex
      exact ⟨y, hZb.1 y (hsub_b y hyD), hyna, hsub_b y hyD, hsub_c y hyD⟩
    obtain ⟨y1, hy1S, hy1_n1, hy1_2, hy1_3⟩ := hfind_y l1 T1 T2 T3 hl1 hZ1 hZ2 hZ3
      (by rw [hLT1]; unfold union sing; simp [hne12, hne13])
      (by rw [hLT2]; unfold union sing; simp) (by rw [hLT3]; unfold union sing; simp)
    obtain ⟨y2, hy2S, hy2_n2, hy2_1, hy2_3⟩ := hfind_y l2 T2 T1 T3 hl2 hZ2 hZ1 hZ3
      (by rw [hLT2]; unfold union sing; simp [hne12.symm, hne23])
      (by rw [hLT1]; unfold union sing; simp) (by rw [hLT3]; unfold union sing; simp)
    obtain ⟨y3, hy3S, hy3_n3, hy3_1, hy3_2⟩ := hfind_y l3 T3 T1 T2 hl3 hZ3 hZ1 hZ2
      (by rw [hLT3]; unfold union sing; simp [hne13.symm, hne23.symm])
      (by rw [hLT1]; unfold union sing; simp) (by rw [hLT2]; unfold union sing; simp)
    -- Every element of S is one of a, b, c, d!
    have hS_eq : S = ins d (ins c (union (sing a) (sing b))) := by
      have hsub4 : sub (ins d (ins c (union (sing a) (sing b)))) S := fun z hz => by
        unfold ins at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h
        · rw [of_decide_eq_true h]; exact hSd
        · rcases (Bool.or_eq_true _ _).mp h with h | h
          · rw [of_decide_eq_true h]; exact hSc
          · rcases mem_pair_iff.mp h with rfl | rfl <;> assumption
      have hc3 : card (ins c (union (sing a) (sing b))) = 3 := by
        rw [card_ins_of_false (by unfold union sing; simp [hac.symm, hbc.symm]), card_pair_of_ne hab]
      have hc4 : card (ins d (ins c (union (sing a) (sing b)))) = 4 := by
        rw [card_ins_of_false (by unfold ins union sing; simp [had.symm, hbd.symm, hcd.symm]), hc3]
      exact (eq_of_sub_of_card_eq hsub4 (by omega)).symm
    have hmemS_cases : ∀ z : Fin n, S z = true → z = a ∨ z = b ∨ z = c ∨ z = d := fun z hz => by
      rw [hS_eq] at hz; unfold ins at hz
      rcases (Bool.or_eq_true _ _).mp hz with h | h
      · exact Or.inr (Or.inr (Or.inr (of_decide_eq_true h)))
      · rcases (Bool.or_eq_true _ _).mp h with h | h
        · exact Or.inr (Or.inr (Or.inl (of_decide_eq_true h)))
        · rcases mem_pair_iff.mp h with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
    -- Identify (y1, y2, y3): either (c, d, b) OR (d, b, c)!
    have hy1_cd : y1 = c ∨ y1 = d := by
      rcases hmemS_cases y1 hy1S with rfl | rfl | rfl | rfl
      · rw [hy1_n1] at ha1; exact Bool.noConfusion ha1
      · rw [hy1_n1] at hb1; exact Bool.noConfusion hb1
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hy2_bd : y2 = b ∨ y2 = d := by
      rcases hmemS_cases y2 hy2S with rfl | rfl | rfl | rfl
      · rw [hy2_n2] at ha2; exact Bool.noConfusion ha2
      · exact Or.inl rfl
      · rw [hy2_n2] at hc2; exact Bool.noConfusion hc2
      · exact Or.inr rfl
    have hy3_bc : y3 = b ∨ y3 = c := by
      rcases hmemS_cases y3 hy3S with rfl | rfl | rfl | rfl
      · rw [hy3_n3] at ha3; exact Bool.noConfusion ha3
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [hy3_n3] at hd3; exact Bool.noConfusion hd3
    have hy12 : y1 ≠ y2 := fun h => by rw [h, hy2_n2] at hy1_2; exact Bool.noConfusion hy1_2
    have hy13 : y1 ≠ y3 := fun h => by rw [h, hy3_n3] at hy1_3; exact Bool.noConfusion hy1_3
    have hy23 : y2 ≠ y3 := fun h => by rw [h, hy3_n3] at hy2_3; exact Bool.noConfusion hy2_3
    -- Now prove a SINGLE symmetric contradiction lemma for the cyclic triple configuration:
    -- Given distinct p0, p1, p2, p3 ∈ S with p1 < p2 and p1 < p3 in ltE M B, and three zero-gap triples:
    --   Q1 = {p0, p1, p3} with forbBSet F Q1 = {p0, p1}, L_{Q1} = {k2, k3} (so p3 survives!)
    --   Q2 = {p0, p1, p2} with forbBSet F Q2 = {p0, p2}, L_{Q2} = {k1, k3} (so p1 survives!)
    --   Q3 = {p0, p2, p3} with forbBSet F Q3 = {p0, p3}, L_{Q3} = {k1, k2} (so p2 survives!)
    -- derive False!
    have hcyclic_contra : ∀ (p0 p1 p2 p3 k1 k2 k3 : Fin n) (Q1 Q2 Q3 : Subset n),
        p0 ≠ p1 → p0 ≠ p2 → p0 ≠ p3 → p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
        k1 ≠ k2 → k1 ≠ k3 → k2 ≠ k3 →
        IsZeroGapFace M B S Q1 → IsZeroGapFace M B S Q2 → IsZeroGapFace M B S Q3 →
        Q1 = ins p3 (union (sing p0) (sing p1)) →
        Q2 = ins p2 (union (sing p0) (sing p1)) →
        Q3 = ins p3 (union (sing p0) (sing p2)) →
        forbBSet F Q1 = union (sing p0) (sing p1) →
        forbBSet F Q2 = union (sing p0) (sing p2) →
        forbBSet F Q3 = union (sing p0) (sing p3) →
        loopSetS M B Q1 = union (sing k2) (sing k3) →
        loopSetS M B Q2 = union (sing k1) (sing k3) →
        loopSetS M B Q3 = union (sing k1) (sing k2) →
        ltE M B p1 p2 = true → ltE M B p1 p3 = true → False := by
      intro p0 p1 p2 p3 k1 k2 k3 Q1 Q2 Q3 h01 h02 h03 h12 h13 h23 hk12 hk13 hk23
        hZQ1 hZQ2 hZQ3 hQ1eq hQ2eq hQ3eq hFBQ1 hFBQ2 hFBQ3 hLQ1 hLQ2 hLQ3 hlt12 hlt13
      have hQ1c : card Q1 = 3 := by rw [hQ1eq, card_ins_of_false (by unfold union sing; simp [h03.symm, h13.symm]), card_pair_of_ne h01]
      have hQ2c : card Q2 = 3 := by rw [hQ2eq, card_ins_of_false (by unfold union sing; simp [h02.symm, h12.symm]), card_pair_of_ne h01]
      have hQ3c : card Q3 = 3 := by rw [hQ3eq, card_ins_of_false (by unfold union sing; simp [h03.symm, h23.symm]), card_pair_of_ne h02]
      have hQ1d := (zeroGap_privUnion_sub_and_dead M hdeadS hZQ1).2.2
      have hQ2d := (zeroGap_privUnion_sub_and_dead M hdeadS hZQ2).2.2
      have hQ3d := (zeroGap_privUnion_sub_and_dead M hdeadS hZQ3).2.2
      have hVQ1 := hFvalid Q1 hZQ1.1 hZQ1.2.1 hZQ1.2.2.1 hQ1d
      have hVQ2 := hFvalid Q2 hZQ2.1 hZQ2.2.1 hZQ2.2.2.1 hQ2d
      have hVQ3 := hFvalid Q3 hZQ3.1 hZQ3.2.1 hZQ3.2.2.1 hQ3d
      have hp0_Q1 : Q1 p0 = true := by rw [hQ1eq]; unfold ins union sing; simp
      have hp1_Q1 : Q1 p1 = true := by rw [hQ1eq]; unfold ins union sing; simp
      have hp3_Q1 : Q1 p3 = true := by rw [hQ1eq]; unfold ins union sing; simp
      have hp0_Q2 : Q2 p0 = true := by rw [hQ2eq]; unfold ins union sing; simp
      have hp1_Q2 : Q2 p1 = true := by rw [hQ2eq]; unfold ins union sing; simp
      have hp2_Q2 : Q2 p2 = true := by rw [hQ2eq]; unfold ins union sing; simp
      have hp0_Q3 : Q3 p0 = true := by rw [hQ3eq]; unfold ins union sing; simp
      have hp2_Q3 : Q3 p2 = true := by rw [hQ3eq]; unfold ins union sing; simp
      have hp3_Q3 : Q3 p3 = true := by rw [hQ3eq]; unfold ins union sing; simp
      -- Survivors: p3 ∈ F Q1, p1 ∈ F Q2, p2 ∈ F Q3!
      have hsurv_p3 : unitMono p3 ∈ F Q1 := Classical.byContradiction fun hnm => by
        have hm := (mem_forbBSet_iff F Q1 p3).mpr ⟨hp3_Q1, hnm⟩
        rw [hFBQ1] at hm; rcases mem_pair_iff.mp hm with h | h; exact h03 h.symm; exact h13 h.symm
      have hsurv_p1 : unitMono p1 ∈ F Q2 := Classical.byContradiction fun hnm => by
        have hm := (mem_forbBSet_iff F Q2 p1).mpr ⟨hp1_Q2, hnm⟩
        rw [hFBQ2] at hm; rcases mem_pair_iff.mp hm with h | h; exact h01 h.symm; exact h12 h
      have hsurv_p2 : unitMono p2 ∈ F Q3 := Classical.byContradiction fun hnm => by
        have hm := (mem_forbBSet_iff F Q3 p2).mpr ⟨hp2_Q3, hnm⟩
        rw [hFBQ3] at hm; rcases mem_pair_iff.mp hm with h | h; exact h02 h.symm; exact h23 h
      -- Forbidden: p0, p1 ∉ F Q1!
      have hnm_p0_Q1 : unitMono p0 ∉ F Q1 := ((mem_forbBSet_iff F Q1 p0).mp (by rw [hFBQ1]; unfold union sing; simp)).2
      have hnm_p1_Q1 : unitMono p1 ∉ F Q1 := ((mem_forbBSet_iff F Q1 p1).mp (by rw [hFBQ1]; unfold union sing; simp)).2
      -- All 4 elements have 2 ≤ |P_x|!
      have hPp0 : 2 ≤ card (fundSupp M B p0) := card_fundSupp_ge_two_of_disj_loops M hr hB hSB hdeadS hS4 hd1
        hZQ1 hZQ2 hZQ3 hp0_Q1 hp0_Q2 hp0_Q3 (fun q h1 h2 h3 => by
          rw [hLQ1] at h1; rw [hLQ2] at h2; rw [hLQ3] at h3
          rcases mem_pair_iff.mp h1 with rfl | rfl
          · rcases mem_pair_iff.mp h2 with h | h; exact hk12 h.symm; exact hk23 h
          · rcases mem_pair_iff.mp h3 with h | h; exact hk13 h.symm; exact hk23 h.symm)
      have hPp1 : 2 ≤ card (fundSupp M B p1) := card_fundSupp_ge_two_of_surv M hr hB hSB hdeadS hS4 hd1 hZQ2 F hVQ2 hp1_Q2 hsurv_p1
      have hPp2 : 2 ≤ card (fundSupp M B p2) := card_fundSupp_ge_two_of_surv M hr hB hSB hdeadS hS4 hd1 hZQ3 F hVQ3 hp2_Q3 hsurv_p2
      have hPp3 : 2 ≤ card (fundSupp M B p3) := card_fundSupp_ge_two_of_surv M hr hB hSB hdeadS hS4 hd1 hZQ1 F hVQ1 hp3_Q1 hsurv_p3
      have hPge2_Q1 : ∀ x : Fin n, Q1 x = true → 2 ≤ card (fundSupp M B x) := fun x hx => by
        rw [hQ1eq] at hx; unfold ins at hx
        rcases (Bool.or_eq_true _ _).mp hx with h | h
        · rw [of_decide_eq_true h]; exact hPp3
        · rcases mem_pair_iff.mp h with rfl | rfl; exact hPp0; exact hPp1
      -- Determine stratumDeg of Q1 and Q2: each has |L| = 2, so h_1 = 3 - 2 = 1 ≥ 1 ⇒ d ∈ {1, 2}!
      have hd12 : ∀ (Q : Subset n), IsZeroGapFace M B S Q → card Q = 3 → card (loopSetS M B Q) = 2 →
          stratumDeg M B Q = 1 ∨ stratumDeg M B Q = 2 := fun Q hZQ hQc hLQ => by
        have hQd := (zeroGap_privUnion_sub_and_dead M hdeadS hZQ).2.2
        have hQB := sub_trans hZQ.1 hSB
        have ⟨hdk, _, _⟩ := stratumK_rank_and_coloopless M hB hQB hQd
        have hPQ5 : card (stratumP M B Q) ≤ 5 := by have := card_mono (stratumP_sub_B M B Q); rw [hB.2, hr] at this; exact this
        have hUQ_eq := (zeroGap_quad_props M hr hB hSB hdeadS hS4 hd1 hZQ).1
        have hle2' : stratumDeg M B Q ≤ 2 := by rw [hUQ_eq, hQc] at hdk; omega
        have hne0 : stratumDeg M B Q ≠ 0 := fun hd0 => by
          have hVQ := hFvalid Q hZQ.1 hZQ.2.1 hZQ.2.2.1 hQd
          have hfb := card_forbBSet_eq_card_loopSetS M hB hQB hQd F hVQ
          have hall_f : forbBSet F Q = Q := subset_ext fun z => by
            cases hQz : Q z
            · unfold forbBSet; simp [hQz]
            · refine (mem_forbBSet_iff F Q z).mpr ⟨hQz, fun hm => ?_⟩
              have hdeg := hVQ.1.2.2.1 (unitMono z) hm; rw [monoDeg_unitMono, hd0] at hdeg; omega
          rw [hall_f, hQc, hLQ] at hfb; omega
        omega
      have hLQ1_2 : card (loopSetS M B Q1) = 2 := by rw [hLQ1, card_pair_of_ne hk23]
      have hLQ2_2 : card (loopSetS M B Q2) = 2 := by rw [hLQ2, card_pair_of_ne hk13]
      have hQ1_d := hd12 Q1 hZQ1 hQ1c hLQ1_2
      have hQ2_d := hd12 Q2 hZQ2 hQ2c hLQ2_2
      have hUQ2_eq := (zeroGap_quad_props M hr hB hSB hdeadS hS4 hd1 hZQ2).1
      -- Helper: sortedElems of a 3-element set {u, v, w} with u < v < w is [u, v, w]!
      have hsort3 : ∀ (Q : Subset n) (u v w : Fin n),
          card Q = 3 → Q u = true → Q v = true → Q w = true →
          ltE M B u v = true → ltE M B v w = true → sortedElems M B Q = [u, v, w] := by
        intro Q u v w hQc hu hv hw huv hvw
        have huw := ltE_trans M B huv hvw
        obtain ⟨a0, a1, a2, hst, h01', h12', h02', _, _, _, _⟩ := sortedElems_triple M B Q hQc
        have hne_uv : u ≠ v := fun h => by subst h; rw [ltE_irrefl] at huv; exact Bool.noConfusion huv
        have hne_uw : u ≠ w := fun h => by subst h; rw [ltE_irrefl] at huw; exact Bool.noConfusion huw
        have hne_vw : v ≠ w := fun h => by subst h; rw [ltE_irrefl] at hvw; exact Bool.noConfusion hvw
        have hQ_sub : ∀ z : Fin n, z ∈ [a0, a1, a2] → z = u ∨ z = v ∨ z = w := fun z hz => by
          have hQz := (mem_sortedElems_iff M B Q z).mp (by rw [hst]; exact hz)
          have hsub3 : sub (ins w (union (sing u) (sing v))) Q := fun t ht => by
            unfold ins at ht; rcases (Bool.or_eq_true _ _).mp ht with h | h
            · rw [of_decide_eq_true h]; exact hw
            · rcases mem_pair_iff.mp h with rfl | rfl <;> assumption
          have hQ_eq := eq_of_sub_of_card_eq hsub3 (by rw [card_ins_of_false (by unfold union sing; simp [hne_uw.symm, hne_vw.symm]), card_pair_of_ne hne_uv, hQc])
          rw [← hQ_eq] at hQz; unfold ins at hQz
          rcases (Bool.or_eq_true _ _).mp hQz with h | h
          · exact Or.inr (Or.inr (of_decide_eq_true h))
          · rcases mem_pair_iff.mp h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        have ha0 := hQ_sub a0 List.mem_cons_self
        have ha1 := hQ_sub a1 (List.mem_cons_of_mem _ List.mem_cons_self)
        have ha2 := hQ_sub a2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        rcases ha0 with rfl | rfl | rfl <;> rcases ha1 with rfl | rfl | rfl <;> rcases ha2 with rfl | rfl | rfl
        all_goals first
          | exact hst
          | (rw [ltE_irrefl] at h01'; exact Bool.noConfusion h01')
          | (rw [ltE_irrefl] at h12'; exact Bool.noConfusion h12')
          | (rw [ltE_irrefl] at h02'; exact Bool.noConfusion h02')
          | (rw [ltE_asym M B huv] at h01'; exact Bool.noConfusion h01')
          | (rw [ltE_asym M B hvw] at h01'; exact Bool.noConfusion h01')
          | (rw [ltE_asym M B huw] at h01'; exact Bool.noConfusion h01')
          | (rw [ltE_asym M B huv] at h12'; exact Bool.noConfusion h12')
          | (rw [ltE_asym M B hvw] at h12'; exact Bool.noConfusion h12')
          | (rw [ltE_asym M B huw] at h12'; exact Bool.noConfusion h12')
          | (rw [ltE_asym M B huv] at h02'; exact Bool.noConfusion h02')
          | (rw [ltE_asym M B hvw] at h02'; exact Bool.noConfusion h02')
          | (rw [ltE_asym M B huw] at h02'; exact Bool.noConfusion h02')
      -- Split on p0 < p1 vs p1 < p0!
      rcases ltE_total M B h01 with hlt01 | hlt10
      · -- Case 1: p0 < p1 < p3, so sortedElems M B Q1 = [p0, p1, p3]!
        have hsortQ1 := hsort3 Q1 p0 p1 p3 hQ1c hp0_Q1 hp1_Q1 hp3_Q1 hlt01 hlt13
        rcases hQ1_d with hd1_Q1 | hd2_Q1
        · -- d_{Q1} = 1: triple_d1_t0_fail_forces_P_eq gives P_{p0} = P_{p1} = L_{Q1} (size 2)!
          have hFQ1 : F Q1 = tripleD1Fibre M B Q1 := by unfold F subQuadFibre; simp [hQ1c, hd1_Q1]
          rw [hFQ1] at hnm_p0_Q1 hnm_p1_Q1 hsurv_p3
          obtain ⟨y, hyQ1, hy_ne0, hnm_y, hPp0_eq, hPy_eq⟩ :=
            triple_d1_t0_fail_forces_P_eq M hr hB hSB hdeadS hS4 hd1 hZQ1 hQ1c hd1_Q1 hLQ1_2 hsortQ1 hPge2_Q1 hnm_p0_Q1
          have hy_p1 : y = p1 := by
            rw [hQ1eq] at hyQ1; unfold ins at hyQ1
            rcases (Bool.or_eq_true _ _).mp hyQ1 with h | h
            · rw [of_decide_eq_true h] at hnm_y; exact absurd hsurv_p3 hnm_y
            · rcases mem_pair_iff.mp h with rfl | rfl; exact absurd rfl hy_ne0; rfl
          subst hy_p1
          exact no_two_equal_P2_in_zeroGap_triple M hB (sub_trans hZQ2.1 hSB) hQ2d hUQ2_eq hQ2c
            hp0_Q2 hp1_Q2 h01 hPp0_eq hPy_eq hLQ1_2
        · -- d_{Q1} = 2: Deg-1 Survival Property 3 says EITHER p0 survives OR p1 survives — contradiction!
          have hFQ1 : F Q1 = tripleD2Fibre M B Q1 := by unfold F subQuadFibre; simp [hQ1c, hd2_Q1]
          rw [hFQ1] at hnm_p0_Q1 hnm_p1_Q1
          have hsurv := ((tripleD2Fibre_valid M hr hB (sub_trans hZQ1.1 hSB) hQ1c hQ1d hd2_Q1 hnoR8 F hFQ1
            (fun R _ hR2 => by unfold F subQuadFibre; simp [hR2])).2 p0 p1 p3 hsortQ1).2.2 hLQ1_2
          by_cases ha : card (compA M B p0) ≤ 2
          · exact hnm_p0_Q1 (hsurv.1 ha)
          · exact hnm_p1_Q1 (hsurv.2 (by omega))
      · -- Case 2: p1 < p0, p1 < p2, p1 < p3, so p1 is head of BOTH Q1 and Q2!
        have hsortQ1 : sortedElems M B Q1 = [p1, p0, p3] ∨ sortedElems M B Q1 = [p1, p3, p0] := by
          rcases ltE_total M B h03 with h | h
          · exact Or.inl (hsort3 Q1 p1 p0 p3 hQ1c hp1_Q1 hp0_Q1 hp3_Q1 hlt10 h)
          · exact Or.inr (hsort3 Q1 p1 p3 p0 hQ1c hp1_Q1 hp3_Q1 hp0_Q1 hlt13 h)
        rcases hQ1_d with hd1_Q1 | hd2_Q1
        · -- Subcase 2B: d_{Q1} = 1 ⇒ P_{p1} = P_{p0} = L_{Q1} (size 2) ⇒ contradiction in Q2!
          have hFQ1 : F Q1 = tripleD1Fibre M B Q1 := by unfold F subQuadFibre; simp [hQ1c, hd1_Q1]
          rw [hFQ1] at hnm_p0_Q1 hnm_p1_Q1 hsurv_p3
          have ⟨y, hyQ1, hy_ne1, hnm_y, hPp1_eq, hPy_eq⟩ :
              ∃ y : Fin n, Q1 y = true ∧ y ≠ p1 ∧ unitMono y ∉ tripleD1Fibre M B Q1 ∧
                fundSupp M B p1 = loopSetS M B Q1 ∧ fundSupp M B y = loopSetS M B Q1 := by
            rcases hsortQ1 with hs1 | hs1
            · exact triple_d1_t0_fail_forces_P_eq M hr hB hSB hdeadS hS4 hd1 hZQ1 hQ1c hd1_Q1 hLQ1_2 hs1 hPge2_Q1 hnm_p1_Q1
            · exact triple_d1_t0_fail_forces_P_eq M hr hB hSB hdeadS hS4 hd1 hZQ1 hQ1c hd1_Q1 hLQ1_2 hs1 hPge2_Q1 hnm_p1_Q1
          have hy_p0 : y = p0 := by
            rw [hQ1eq] at hyQ1; unfold ins at hyQ1
            rcases (Bool.or_eq_true _ _).mp hyQ1 with h | h
            · rw [of_decide_eq_true h] at hnm_y; exact absurd hsurv_p3 hnm_y
            · rcases mem_pair_iff.mp h with rfl | rfl; rfl; exact absurd rfl hy_ne1
          subst hy_p0
          exact no_two_equal_P2_in_zeroGap_triple M hB (sub_trans hZQ2.1 hSB) hQ2d hUQ2_eq hQ2c
            hp0_Q2 hp1_Q2 h01 hPy_eq hPp1_eq hLQ1_2
        · -- Subcase 2A: d_{Q1} = 2!
          have hFQ1 : F Q1 = tripleD2Fibre M B Q1 := by unfold F subQuadFibre; simp [hQ1c, hd2_Q1]
          rw [hFQ1] at hnm_p1_Q1
          have ha1_ge3 : 3 ≤ card (compA M B p1) := Classical.byContradiction fun hlt => by
            rcases hsortQ1 with hs1 | hs1
            · exact hnm_p1_Q1 ((((tripleD2Fibre_valid M hr hB (sub_trans hZQ1.1 hSB) hQ1c hQ1d hd2_Q1 hnoR8 F hFQ1
                (fun R _ hR2 => by unfold F subQuadFibre; simp [hR2])).2 p1 p0 p3 hs1).2.2 hLQ1_2).1 (by omega))
            · exact hnm_p1_Q1 ((((tripleD2Fibre_valid M hr hB (sub_trans hZQ1.1 hSB) hQ1c hQ1d hd2_Q1 hnoR8 F hFQ1
                (fun R _ hR2 => by unfold F subQuadFibre; simp [hR2])).2 p1 p3 p0 hs1).2.2 hLQ1_2).1 (by omega))
          have hdisj_p1p0 := compA_disj M hr hB (sub_trans hZQ1.1 hSB) hQ1c hQ1d hd2_Q1 hp1_Q1 hp0_Q1 h01.symm
          -- Now examine Q2 = {p0, p1, p2} (where p1 is head AND p1 SURVIVES!):
          rcases hQ2_d with hd1_Q2 | hd2_Q2
          · -- d_{Q2} = 1 ⇒ card (stratumP M B Q2) = 4 < 5 = card B ⇒ ∃ q ∈ B \ P(Q2) ⊆ compA p1 ∩ compA p0 = ∅!
            have ⟨hdk2, _, _⟩ := stratumK_rank_and_coloopless M hB (sub_trans hZQ2.1 hSB) hQ2d
            have hPQ2_4 : card (stratumP M B Q2) = 4 := by rw [hUQ2_eq, hQ2c, hd1_Q2] at hdk2; omega
            obtain ⟨q, hqB, hq_notP⟩ := exists_mem_sdiff_of_card_lt (A := stratumP M B Q2) (B := B) (by rw [hB.2, hr, hPQ2_4]; omega)
            have hnot_P : ∀ z : Fin n, Q2 z = true → fundSupp M B z q = false := fun z hz => by
              cases h : fundSupp M B z q; rfl; exfalso
              have hqP : stratumP M B Q2 q = true := by unfold stratumP; rw [List.any_eq_true]; exact ⟨z, List.mem_finRange z, by simp [hz, h]⟩
              rw [hq_notP] at hqP; exact Bool.noConfusion hqP
            have hq_inter : inter (compA M B p1) (compA M B p0) q = true := by
              unfold inter compA sdiff; simp [hqB, hnot_P p1 hp1_Q2, hnot_P p0 hp0_Q2]
            rw [hdisj_p1p0] at hq_inter; exact Bool.noConfusion hq_inter
          · -- d_{Q2} = 2 ⇒ since 3 ≤ card (compA p1) and |L_{Q2}| = 2, the 2nd element t1 of Q2 ALSO survives ⇒ layerCount 1 ≥ 2, contradicting h_1(K_{Q2}) = 1!
            have hFQ2 : F Q2 = tripleD2Fibre M B Q2 := by unfold F subQuadFibre; simp [hQ2c, hd2_Q2]
            have hsortQ2 : (sortedElems M B Q2 = [p1, p0, p2] ∧ p1 ≠ p0) ∨ (sortedElems M B Q2 = [p1, p2, p0] ∧ p1 ≠ p2) := by
              rcases ltE_total M B h02 with h | h
              · exact Or.inl ⟨hsort3 Q2 p1 p0 p2 hQ2c hp1_Q2 hp0_Q2 hp2_Q2 hlt10 h, h01.symm⟩
              · exact Or.inr ⟨hsort3 Q2 p1 p2 p0 hQ2c hp1_Q2 hp2_Q2 hp0_Q2 hlt12 h, h12⟩
            have hsurv_other : ∃ z : Fin n, z ≠ p1 ∧ unitMono z ∈ F Q2 := by
              rcases hsortQ2 with ⟨hs2, hne⟩ | ⟨hs2, hne⟩
              · exact ⟨p0, hne.symm, by
                  rw [hFQ2]
                  exact (((tripleD2Fibre_valid M hr hB (sub_trans hZQ2.1 hSB) hQ2c hQ2d hd2_Q2 hnoR8 F hFQ2
                    (fun R _ hR2 => by unfold F subQuadFibre; simp [hR2])).2 p1 p0 p2 hs2).2.2 hLQ2_2).2 ha1_ge3⟩
              · exact ⟨p2, hne.symm, by
                  rw [hFQ2]
                  exact (((tripleD2Fibre_valid M hr hB (sub_trans hZQ2.1 hSB) hQ2c hQ2d hd2_Q2 hnoR8 F hFQ2
                    (fun R _ hR2 => by unfold F subQuadFibre; simp [hR2])).2 p1 p2 p0 hs2).2.2 hLQ2_2).2 ha1_ge3⟩
            obtain ⟨z, hzp1, hsurv_z⟩ := hsurv_other
            have hge2 : 2 ≤ layerCount (F Q2) 1 := by
              unfold layerCount
              exact two_le_countP_of_two_mem hVQ2.1.1.1 hsurv_p1 hsurv_z
                (fun h => hzp1 (unitMono_inj h).symm)
                (by rw [monoDeg_unitMono]; rfl) (by rw [monoDeg_unitMono]; rfl)
            have hlay1 := hVQ2.2.2.1 1
            have hh1_Q2 := stratumK_hCoeff_one_eq M hB (sub_trans hZQ2.1 hSB) hQ2d (by omega)
            rw [hQ2c, hLQ2_2] at hh1_Q2; omega
    -- Helper: build T = ins w (union (sing u) (sing v)) from 3 elements and 1 omitted element of S
    have hT_eq_of_omit : ∀ (T : Subset n) (u v w o : Fin n),
        sub T S → S o = true → T u = true → T v = true → T w = true → T o = false →
        u ≠ v → u ≠ w → v ≠ w → T = ins w (union (sing u) (sing v)) := by
      intro T u v w o hTS hSo hu hv hw ho huv huw hvw
      have hsub3 : sub (ins w (union (sing u) (sing v))) T := fun z hz => by
        unfold ins at hz; rcases (Bool.or_eq_true _ _).mp hz with h | h
        · rw [of_decide_eq_true h]; exact hw
        · rcases mem_pair_iff.mp h with rfl | rfl <;> assumption
      have hc3 : card (ins w (union (sing u) (sing v))) = 3 := by
        rw [card_ins_of_false (by unfold union sing; simp [huw.symm, hvw.symm]), card_pair_of_ne huv]
      have hT_lt4 : card T < 4 := by
        rw [← hS4]; exact card_lt_of_sub_ne hTS (fun heq => by rw [heq, hSo] at ho; exact Bool.noConfusion ho)
      exact (eq_of_sub_of_card_eq hsub3 (by have := card_mono hsub3; omega)).symm
    -- Helper: choose minimum among three distinct elements {b, c, d} in ltE M B!
    have hmin3 : (ltE M B b c = true ∧ ltE M B b d = true) ∨
        (ltE M B c d = true ∧ ltE M B c b = true) ∨
        (ltE M B d b = true ∧ ltE M B d c = true) := by
      rcases ltE_total M B hbc with h1 | h1 <;> rcases ltE_total M B hbd with h2 | h2 <;> rcases ltE_total M B hcd with h3 | h3
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h2, ltE_trans M B h2 h1⟩)
      · exact Or.inr (Or.inr ⟨h2, h3⟩)
      · exact Or.inr (Or.inl ⟨h3, h1⟩)
      · exact Or.inr (Or.inl ⟨ltE_trans M B h1 h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h3, h1⟩)
      · exact Or.inr (Or.inr ⟨h2, h3⟩)
    -- Case split on the 2 derangements (y1, y2, y3) = (c, d, b) or (d, b, c)!
    rcases hy1_cd with hy1e | hy1e <;> rcases hy2_bd with hy2e | hy2e <;> rcases hy3_bc with hy3e | hy3e
    · exact hy23 (hy2e.trans hy3e.symm)
    · exact hy13 (hy1e.trans hy3e.symm)
    · -- (y1, y2, y3) = (c, d, b): T1 = {a,b,d}, T2 = {a,b,c}, T3 = {a,c,d}
      subst y1 y2 y3
      rcases hmin3 with ⟨hlt_bc, hlt_bd⟩ | ⟨hlt_cd, hlt_cb⟩ | ⟨hlt_db, hlt_dc⟩
      · exact hcyclic_contra a b c d l1 l2 l3 T1 T2 T3 hab hac had hbc hbd hcd hne12 hne13 hne23 hZ1 hZ2 hZ3
          (hT_eq_of_omit T1 a b d c hZ1.1 hSc ha1 hb1 hy2_1 hy1_n1 hab had hbd)
          (hT_eq_of_omit T2 a b c d hZ2.1 hSd ha2 hy3_2 hc2 hy2_n2 hab hac hbc)
          (hT_eq_of_omit T3 a c d b hZ3.1 hSb ha3 hy1_3 hd3 hy3_n3 hac had hcd)
          hFB1 hFB2 hFB3 hLT1 hLT2 hLT3 hlt_bc hlt_bd
      · exact hcyclic_contra a c d b l2 l3 l1 T2 T3 T1 hac had hab hcd hbc.symm hbd.symm hne23 hne12.symm hne13.symm hZ2 hZ3 hZ1
          (hT_eq_of_omit T2 a c b d hZ2.1 hSd ha2 hc2 hy3_2 hy2_n2 hac hab hbc.symm)
          (hT_eq_of_omit T3 a c d b hZ3.1 hSb ha3 hy1_3 hd3 hy3_n3 hac had hcd)
          (hT_eq_of_omit T1 a d b c hZ1.1 hSc ha1 hy2_1 hb1 hy1_n1 had hab hbd.symm)
          hFB2 hFB3 hFB1 (hLT2.trans (pair_comm l1 l3)) (hLT3.trans (pair_comm l1 l2)) hLT1 hlt_cd hlt_cb
      · exact hcyclic_contra a d b c l3 l1 l2 T3 T1 T2 had hab hac hbd.symm hcd.symm hbc hne13.symm hne23.symm hne12 hZ3 hZ1 hZ2
          (hT_eq_of_omit T3 a d c b hZ3.1 hSb ha3 hd3 hy1_3 hy3_n3 had hac hcd.symm)
          (hT_eq_of_omit T1 a d b c hZ1.1 hSc ha1 hy2_1 hb1 hy1_n1 had hab hbd.symm)
          (hT_eq_of_omit T2 a b c d hZ2.1 hSd ha2 hy3_2 hc2 hy2_n2 hab hac hbc)
          hFB3 hFB1 hFB2 hLT3 (hLT1.trans (pair_comm l2 l3)) (hLT2.trans (pair_comm l1 l3)) hlt_db hlt_dc
    · exact hy13 (hy1e.trans hy3e.symm)
    · exact hy23 (hy2e.trans hy3e.symm)
    · -- (y1, y2, y3) = (d, b, c): T1 = {a,b,c}, T2 = {a,c,d}, T3 = {a,b,d}
      subst y1 y2 y3
      rcases hmin3 with ⟨hlt_bc, hlt_bd⟩ | ⟨hlt_cd, hlt_cb⟩ | ⟨hlt_db, hlt_dc⟩
      · exact hcyclic_contra a b d c l1 l3 l2 T1 T3 T2 hab had hac hbd hbc hcd.symm hne13 hne12 hne23.symm hZ1 hZ3 hZ2
          (hT_eq_of_omit T1 a b c d hZ1.1 hSd ha1 hb1 hy3_1 hy1_n1 hab hac hbc)
          (hT_eq_of_omit T3 a b d c hZ3.1 hSc ha3 hy2_3 hd3 hy3_n3 hab had hbd)
          (hT_eq_of_omit T2 a d c b hZ2.1 hSb ha2 hy1_2 hc2 hy2_n2 had hac hcd.symm)
          hFB1 hFB3 hFB2 (hLT1.trans (pair_comm l2 l3)) hLT3 hLT2 hlt_bd hlt_bc
      · exact hcyclic_contra a c b d l2 l1 l3 T2 T1 T3 hac hab had hbc.symm hcd hbd hne12.symm hne23 hne13 hZ2 hZ1 hZ3
          (hT_eq_of_omit T2 a c d b hZ2.1 hSb ha2 hc2 hy1_2 hy2_n2 hac had hcd)
          (hT_eq_of_omit T1 a c b d hZ1.1 hSd ha1 hy3_1 hb1 hy1_n1 hac hab hbc.symm)
          (hT_eq_of_omit T3 a b d c hZ3.1 hSc ha3 hy2_3 hd3 hy3_n3 hab had hbd)
          hFB2 hFB1 hFB3 hLT2 hLT1 (hLT3.trans (pair_comm l1 l2)) hlt_cb hlt_cd
      · exact hcyclic_contra a d c b l3 l2 l1 T3 T2 T1 had hac hab hcd.symm hbd.symm hbc.symm hne23.symm hne13.symm hne12.symm hZ3 hZ2 hZ1
          (hT_eq_of_omit T3 a d b c hZ3.1 hSc ha3 hd3 hy2_3 hy3_n3 had hab hbd.symm)
          (hT_eq_of_omit T2 a d c b hZ2.1 hSb ha2 hy1_2 hc2 hy2_n2 had hac hcd.symm)
          (hT_eq_of_omit T1 a c b d hZ1.1 hSd ha1 hy3_1 hb1 hy1_n1 hac hab hbc.symm)
          hFB3 hFB2 hFB1 (hLT3.trans (pair_comm l1 l2)) (hLT2.trans (pair_comm l1 l3)) (hLT1.trans (pair_comm l2 l3)) hlt_dc hlt_db
    · exact hy12 (hy1e.trans hy2e.symm)
    · exact hy12 (hy1e.trans hy2e.symm)

/-! # Section 4: Complete Case 1 Fibre System & Unconditional Rank-5 Stanley Theorem -/

/-- Validity of `rank5Fibre M B` on every dead nonempty stratum `S ⊆ compl B`
    for any rank-5 matroid `(M, B)` avoiding a marked `R_8` restriction! -/
theorem rank5Fibre_isFibreSystem {n : Nat} (M : FinMatroid n) (hr : M.rank = 5)
    {B : Subset n} (hB : IsBasis M B) (hnoR8 : ¬ HasMarkedR8 M B) :
    IsFibreSystem M B (rank5Fibre M B) := by
  -- Prove by strong induction on `card S`, or directly by cases on `card S ∈ {2, 3, 4, 5}`!
  have hzero_lt5 : ∀ (k : Nat), k ≤ 4 → ∀ T : Subset n, card T = k → sub T (compl B) → T ≠ emptySet →
      isDeadB M B T = true → IsValidFibre M B (rank5Fibre M B) T := by
    intro k hk T hTk hTB hTne hTd
    have hTpos : 1 ≤ card T := Classical.byContradiction fun h => hTne (card_eq_zero_iff.mp (by omega))
    have hnot1 : card T ≠ 1 := fun h1 => by
      obtain ⟨u, hu, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := T) (by rw [card_empty, h1]; omega)
      have hTeq : T = sing u := (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hu) (by rw [card_sing, h1])).symm
      rw [hTeq, singleton_live M hB (compl_to_false (hTB u hu))] at hTd; exact Bool.noConfusion hTd
    have h234 : card T = 2 ∨ card T = 3 ∨ card T = 4 := by omega
    have hPT5 : card (stratumP M B T) ≤ 5 := by have := card_mono (stratumP_sub_B M B T); rw [hB.2, hr] at this; exact this
    have hUT_ge : card T ≤ card (privUnion M B T) :=
      card_mono (fun z hz => by unfold privUnion; rw [List.any_eq_true]; exact ⟨z, List.mem_finRange z, by unfold privBlock; simp [hz]⟩)
    have ⟨hdk, _, hKcol⟩ := stratumK_rank_and_coloopless M hB hTB hTd
    have hpair_eq : ∀ R : Subset n, card R = 2 → rank5Fibre M B R = pairFibre M B R := fun R hR2 => by
      unfold rank5Fibre; simp [hR2]
    have hzero_of_lt4 : ∀ R : Subset n, sub R (compl B) → R ≠ emptySet → card R < 4 →
        isDeadB M B R = true → zeroMono ∈ rank5Fibre M B R := by
      intro R hRB hRne hRlt4 hRd
      have hRpos : 1 ≤ card R := Classical.byContradiction fun h => hRne (card_eq_zero_iff.mp (by omega))
      have hR23 : card R = 2 ∨ card R = 3 := by
        by_cases h1 : card R = 1
        · exfalso
          obtain ⟨u, hu, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := R) (by rw [card_empty, h1]; omega)
          have hReq : R = sing u := (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hu) (by rw [card_sing, h1])).symm
          rw [hReq, singleton_live M hB (compl_to_false (hRB u hu))] at hRd; exact Bool.noConfusion hRd
        · omega
      have hVR : IsValidFibre M B (rank5Fibre M B) R := by
        rcases hR23 with hR2 | hR3
        · exact pairFibre_valid_all M hr hB hRB hR2 hRd (rank5Fibre M B) (hpair_eq R hR2)
        · have hPR5 : card (stratumP M B R) ≤ 5 := by have := card_mono (stratumP_sub_B M B R); rw [hB.2, hr] at this; exact this
          have hUR3 : 3 ≤ card (privUnion M B R) := by
            have := card_mono (A := R) (B := privUnion M B R) (fun z hz => by unfold privUnion; rw [List.any_eq_true]; exact ⟨z, List.mem_finRange z, by unfold privBlock; simp [hz]⟩)
            omega
          have ⟨hdkR, _, _⟩ := stratumK_rank_and_coloopless M hB hRB hRd
          have h012 : stratumDeg M B R = 0 ∨ stratumDeg M B R = 1 ∨ stratumDeg M B R = 2 := by omega
          rcases h012 with hd0 | hd1 | hd2
          · apply rankZero_fibre_valid M hB hRB hRd hd0 (rank5Fibre M B)
            · intro Q hQR hQne hQneR hQd
              have hQlt : card Q < 3 := by rw [← hR3]; exact card_lt_of_sub_ne hQR hQneR
              have hQpos : 1 ≤ card Q := Classical.byContradiction fun h => hQne (card_eq_zero_iff.mp (by omega))
              have hQ2 : card Q = 2 := by
                by_cases h1 : card Q = 1
                · exfalso
                  obtain ⟨u, hu, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := Q) (by rw [card_empty, h1]; omega)
                  have hQeq : Q = sing u := (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hu) (by rw [card_sing, h1])).symm
                  rw [hQeq, singleton_live M hB (compl_to_false (hRB u (hQR u hu)))] at hQd; exact Bool.noConfusion hQd
                · omega
              have hVQ := pairFibre_valid_all M hr hB (sub_trans hQR hRB) hQ2 hQd (rank5Fibre M B) (hpair_eq Q hQ2)
              cases hp : rank5Fibre M B Q with
              | nil => exact absurd hp hVQ.1.2.1
              | cons u _ => rw [← hp]; exact hVQ.1.1.2 u (by rw [hp]; exact List.mem_cons_self) zeroMono (fun _ => Nat.zero_le _)
            · unfold rank5Fibre; simp [hR3, hd0]
          · exact (tripleD1Fibre_valid M hr hB hRB hR3 hRd hd1 (rank5Fibre M B) (by unfold rank5Fibre; simp [hR3, hd1]) (fun Q _ hQ2 => hpair_eq Q hQ2)).1
          · exact (tripleD2Fibre_valid M hr hB hRB hR3 hRd hd2 hnoR8 (rank5Fibre M B) (by unfold rank5Fibre; simp [hR3, hd2]) (fun Q _ hQ2 => hpair_eq Q hQ2)).1
      cases hp : rank5Fibre M B R with
      | nil => exact absurd hp hVR.1.2.1
      | cons u _ => rw [← hp]; exact hVR.1.1.2 u (by rw [hp]; exact List.mem_cons_self) zeroMono (fun _ => Nat.zero_le _)
    rcases h234 with hT2 | hT3 | hT4
    · exact pairFibre_valid_all M hr hB hTB hT2 hTd (rank5Fibre M B) (hpair_eq T hT2)
    · have h012 : stratumDeg M B T = 0 ∨ stratumDeg M B T = 1 ∨ stratumDeg M B T = 2 := by omega
      rcases h012 with hd0 | hd1 | hd2
      · exact rankZero_fibre_valid M hB hTB hTd hd0 (rank5Fibre M B)
          (fun R hRT hRne hRneT hRd => hzero_of_lt4 R (sub_trans hRT hTB) hRne (by have := card_lt_of_sub_ne hRT hRneT; omega) hRd)
          (by unfold rank5Fibre; simp [hT3, hd0])
      · exact (tripleD1Fibre_valid M hr hB hTB hT3 hTd hd1 (rank5Fibre M B)
          (by unfold rank5Fibre; simp [hT3, hd1]) (fun R _ hR2 => hpair_eq R hR2)).1
      · exact (tripleD2Fibre_valid M hr hB hTB hT3 hTd hd2 hnoR8 (rank5Fibre M B)
          (by unfold rank5Fibre; simp [hT3, hd2]) (fun R _ hR2 => hpair_eq R hR2)).1
    · -- card T = 4: stratumDeg M B T ∈ {0, 1}!
      have h01 : stratumDeg M B T = 0 ∨ stratumDeg M B T = 1 := by omega
      rcases h01 with hd0 | hd1
      · exact rankZero_fibre_valid M hB hTB hTd hd0 (rank5Fibre M B)
          (fun R hRT hRne hRneT hRd => hzero_of_lt4 R (sub_trans hRT hTB) hRne (by have := card_lt_of_sub_ne hRT hRneT; omega) hRd)
          (by unfold rank5Fibre; simp [hT4, hd0])
      · -- d_T = 1: apply d1Fibre_valid!
        have hKrk1 : (stratumK M B T).rank = 1 := hd1
        have hnl_ge2 := coloopless_rank1_card_nonloops_ge2 (stratumK M B T) hKrk1 hKcol
        have hh1 := stratumK_hCoeff_one_eq M hB hTB hTd (by omega)
        have hh1_alt := Case1Pairs.hCoeff_one_eq (stratumK M B T) (by omega)
        have hL_le3 : card (loopSetS M B T) ≤ 3 := by rw [hKrk1] at hh1_alt; rw [hT4] at hh1; omega
        have hbound : card (forb1Set M B (subQuadFibre M B) T) ≤ card (loopSetS M B T) := by
          by_cases hL2 : card (loopSetS M B T) ≤ 2
          · apply card_forb1Set_le_of_lambda_le_two M hr hB hTB hTd (Or.inr hT4) hd1 hL2 (subQuadFibre M B)
            intro R hRT hRne hRneT hRd
            have hRlt4 : card R < 4 := by rw [← hT4]; exact card_lt_of_sub_ne hRT hRneT
            -- subQuadFibre agrees with rank5Fibre on all strata of size < 4!
            have hVR_raw : IsValidFibre M B (rank5Fibre M B) R := by
              have hRpos : 1 ≤ card R := Classical.byContradiction fun h => hRne (card_eq_zero_iff.mp (by omega))
              have hR23 : card R = 2 ∨ card R = 3 := by
                by_cases h1 : card R = 1
                · exfalso
                  obtain ⟨u, hu, _⟩ := exists_mem_sdiff_of_card_lt (A := emptySet) (B := R) (by rw [card_empty, h1]; omega)
                  have hReq : R = sing u := (eq_of_sub_of_card_eq (fun z hz => by unfold sing at hz; rw [of_decide_eq_true hz]; exact hu) (by rw [card_sing, h1])).symm
                  rw [hReq, singleton_live M hB (compl_to_false (hTB u (hRT u hu)))] at hRd; exact Bool.noConfusion hRd
                · omega
              rcases hR23 with hR2 | hR3
              · exact pairFibre_valid_all M hr hB (sub_trans hRT hTB) hR2 hRd (rank5Fibre M B) (hpair_eq R hR2)
              · have hPR5 : card (stratumP M B R) ≤ 5 := by have := card_mono (stratumP_sub_B M B R); rw [hB.2, hr] at this; exact this
                have hUR3 : 3 ≤ card (privUnion M B R) := by
                  have := card_mono (A := R) (B := privUnion M B R) (fun z hz => by unfold privUnion; rw [List.any_eq_true]; exact ⟨z, List.mem_finRange z, by unfold privBlock; simp [hz]⟩)
                  omega
                have ⟨hdkR, _, _⟩ := stratumK_rank_and_coloopless M hB (sub_trans hRT hTB) hRd
                have h012 : stratumDeg M B R = 0 ∨ stratumDeg M B R = 1 ∨ stratumDeg M B R = 2 := by omega
                rcases h012 with hd0' | hd1' | hd2'
                · exact rankZero_fibre_valid M hB (sub_trans hRT hTB) hRd hd0' (rank5Fibre M B)
                    (fun Q hQR hQne hQneR hQd => hzero_of_lt4 Q (sub_trans hQR (sub_trans hRT hTB)) hQne (by have := card_lt_of_sub_ne hQR hQneR; omega) hQd)
                    (by unfold rank5Fibre; simp [hR3, hd0'])
                · exact (tripleD1Fibre_valid M hr hB (sub_trans hRT hTB) hR3 hRd hd1' (rank5Fibre M B) (by unfold rank5Fibre; simp [hR3, hd1']) (fun Q _ hQ2 => hpair_eq Q hQ2)).1
                · exact (tripleD2Fibre_valid M hr hB (sub_trans hRT hTB) hR3 hRd hd2' hnoR8 (rank5Fibre M B) (by unfold rank5Fibre; simp [hR3, hd2']) (fun Q _ hQ2 => hpair_eq Q hQ2)).1
            refine ⟨by rw [← rank5Fibre_eq_subQuad_of_lt4 M B R hRlt4]; exact hVR_raw.1,
              by rw [← rank5Fibre_eq_subQuad_of_lt4 M B R hRlt4]; exact hVR_raw.2.1,
              by rw [← rank5Fibre_eq_subQuad_of_lt4 M B R hRlt4]; exact hVR_raw.2.2.1,
              fun m hm Q hQR hQne hQneR hfire => ?_⟩
            rw [← rank5Fibre_eq_subQuad_of_lt4 M B R hRlt4] at hm
            have hQlt4 : card Q < 4 := by have := card_lt_of_sub_ne hQR hQneR; omega
            rw [← rank5Fibre_eq_subQuad_of_lt4 M B Q hQlt4]
            exact hVR_raw.2.2.2 m hm Q hQR hQne hQneR hfire
          · have hL3 : card (loopSetS M B T) = 3 := by omega
            have hle3 := quad_lambda3_forb_le_three M hr hB hTB hT4 hTd hd1 hL3 hnoR8
            omega
        exact (d1Fibre_valid M hB hTB hTd hd1 (subQuadFibre M B) (rank5Fibre M B)
          (by unfold rank5Fibre; simp [hT4, hd1])
          (fun R hRT _ hRneT => rank5Fibre_eq_subQuad_of_lt4 M B R (by rw [← hT4]; exact card_lt_of_sub_ne hRT hRneT))
          (fun R hRT hRne hRneT hRd => by
            have hRlt4 : card R < 4 := by rw [← hT4]; exact card_lt_of_sub_ne hRT hRneT
            rw [← rank5Fibre_eq_subQuad_of_lt4 M B R hRlt4]
            exact hzero_of_lt4 R (sub_trans hRT hTB) hRne hRlt4 hRd)
          hbound).1
  -- Now cover ALL dead nonempty strata S ⊆ compl B (size ≤ 4 via hzero_lt5, size = 5 has d_S = 0, size ≥ 6 impossible)!
  intro S hSB hSne hSd
  have hPS5 : card (stratumP M B S) ≤ 5 := by have := card_mono (stratumP_sub_B M B S); rw [hB.2, hr] at this; exact this
  have hUS_ge : card S ≤ card (privUnion M B S) :=
    card_mono (fun z hz => by unfold privUnion; rw [List.any_eq_true]; exact ⟨z, List.mem_finRange z, by unfold privBlock; simp [hz]⟩)
  have ⟨hdk, hleU, _⟩ := stratumK_rank_and_coloopless M hB hSB hSd
  by_cases hle4 : card S ≤ 4
  · exact hzero_lt5 (card S) hle4 S rfl hSB hSne hSd
  · have hS5 : card S = 5 := by omega
    have hd0 : stratumDeg M B S = 0 := by omega
    apply rankZero_fibre_valid M hB hSB hSd hd0 (rank5Fibre M B)
    · intro T hTS hTne hTneS hTd
      have hTlt5 : card T < 5 := by rw [← hS5]; exact card_lt_of_sub_ne hTS hTneS
      have hVT := hzero_lt5 (card T) (by omega) T rfl (sub_trans hTS hSB) hTne hTd
      cases hp : rank5Fibre M B T with
      | nil => exact absurd hp hVT.1.2.1
      | cons u _ => rw [← hp]; exact hVT.1.1.2 u (by rw [hp]; exact List.mem_cons_self) zeroMono (fun _ => Nat.zero_le _)
    · unfold rank5Fibre; simp [hS5]

/-- **Case 1 Main Theorem (Theorem 3.1 Sufficiency + Theorem 2.2 Purity)**:
    If a rank-5 matroid `M` has a basis `B` avoiding a marked `R_8` restriction,
    then `M` carries an Oh fibre system and therefore `HasPureHVector M`. -/
theorem stanley_rank5_case1_of_avoiding_basis {n : Nat} (M : FinMatroid n) (hr : M.rank = 5)
    {B : Subset n} (hB : IsBasis M B) (hnoR8 : ¬ HasMarkedR8 M B) :
    HasPureHVector M :=
  hasPureHVector_of_fibreSystem M hB (rank5Fibre M B) (rank5Fibre_isFibreSystem M hr hB hnoR8)

/-- **MAIN THEOREM (Theorem 1.1 — Stanley's 1977 Pure `O`-Sequence Conjecture for All Finite Rank-Five Matroids)**:
    Unconditionally, for EVERY finite matroid `M` of rank 5 (with no representability or excluded-minor
    assumption, and with arbitrary loops and parallel multiplicities), `h(M)` is a pure `O`-sequence! -/
theorem stanley_rank5_unconditional : StanleyRank5Statement := by
  intro n M hr
  by_cases hall : ∀ B : Subset n, IsBasis M B → HasMarkedR8 M B
  · exact stanley_rank5_case2_of_all_bases_r8 M hr hall
  · have hex : ∃ B : Subset n, IsBasis M B ∧ ¬ HasMarkedR8 M B :=
      Classical.byContradiction fun hno =>
        hall (fun B hB => Classical.byContradiction fun hnr => hno ⟨B, hB, hnr⟩)
    obtain ⟨B, hB, hnoR8⟩ := hex
    exact stanley_rank5_case1_of_avoiding_basis M hr hB hnoR8

end StanleyRank5.Case1QuadruplesAndMain

