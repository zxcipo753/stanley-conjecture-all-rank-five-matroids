import StanleyRank5.Rank4Lemma

namespace StanleyRank5.SpecGate

/-- Top-level main theorem statement: Stanley's 1977 pure `O`-sequence conjecture
    holds unconditionally for every finite matroid of rank five. -/
def StanleyRank5Statement : Prop :=
  ∀ (n : Nat) (M : FinMatroid n), M.rank = 5 → HasPureHVector M

open StanleyRank5.MatroidBasic StanleyRank5.NestedColex
open StanleyRank5.Macaulay StanleyRank5.Colex
open StanleyRank5.CircuitAndSign StanleyRank5.Rank4Lemma

/-- Least size of a rank-lowering deletion in a list. The value n + 1
    records that none of those deletions lowers the rank. -/
def minCutSize {n : Nat} (M : FinMatroid n) : List (Subset n) → Nat
  | [] => n + 1
  | S :: ss => if M.rk (compl S) < M.rank then min (card S) (minCutSize M ss)
    else minCutSize M ss

/-- Cogirth on a finite ground set. At rank zero use n + 1 as infinity. -/
def FinMatroid.cogirth {n : Nat} (M : FinMatroid n) : Nat := minCutSize M (allSubsets n)

/-- Exact cogirth, expressed by a deletion threshold and a minimum cut attaining it.
    The lower bound alone is `CogirthGe`. -/
def FinMatroid.HasCogirth {n : Nat} (M : FinMatroid n) (c : Nat) : Prop :=
  CogirthGe M c ∧ ∃ S, card S = c ∧ M.rk (compl S) < M.rank

def Loopless {n : Nat} (M : FinMatroid n) : Prop := ∀ e, ¬ IsLoop M e

def GirthGe {n : Nat} (M : FinMatroid n) (k : Nat) : Prop :=
  ∀ C, IsCircuit M C → k ≤ card C

def UniformOnNonloops {n : Nat} (M : FinMatroid n) : Prop :=
  ∀ A, sub A (nonloops M) → card A ≤ M.rank → M.isIndep A = true

/-- The simplification is free and each of its points has c representatives.
    Loops are omitted from both the flat sizes and the ground-set count. -/
def RankOneSum {n : Nat} (M : FinMatroid n) (c : Nat) : Prop :=
  classCount M = M.rank ∧ (∀ F ∈ flatsOfRank M 1, card F = c) ∧
    nonloopCount M = M.rank * c

/-- Macaulay's numerical criterion, with signs checked before natural conversion. -/
def IsOSequence (d : Nat) (a : Nat → Int) : Prop :=
  (∀ j, j ≤ d → 0 ≤ a j) ∧ IsMacSeq d (fun j => (a j).toNat)

def HasOSequenceGVector {n : Nat} (M : FinMatroid n) : Prop :=
  IsOSequence M.rank M.gCoeff

def TopClipped {n : Nat} (M : FinMatroid n) (j : Nat) : Int :=
  if j = M.rank then max 0 (M.gCoeff j) else M.gCoeff j

/-- Fibres over points are nonempty. The fibre over `none` supplies extra loops. -/
def ParallelExtension {m n : Nat} (P : FinMatroid m) (M : FinMatroid n) : Prop :=
  ∃ π : Fin n → Option (Fin m), (∀ e, ∃ v, π v = some e) ∧
    ∀ A, M.rk A = P.rk (imgOpt π A)

def LiftConditions {n : Nat} (P : FinMatroid n) : Prop :=
  ∀ I, P.isIndep I = true →
    (1 ≤ P.rank - card I → IsColoopless (contractSub P I)) ∧
    HasOSequenceGVector (contractSub P I) ∧
    ∀ e, I e = false → P.isIndep (ins e I) = true → ∀ j, j < P.rank - card I →
      (contractSub P (ins e I)).gCoeff j ≤ (contractSub P I).gCoeff j

def ExtensionConclusion {n : Nat} (M : FinMatroid n) : Prop :=
  HasPureHVector M ∧ ∀ J, HasOSequenceGVector (contractSub M J)

def PositiveContractions {n : Nat} (M : FinMatroid n) : Prop :=
  ∀ J, ∀ j, j ≤ (contractSub M J).rank → 0 < (contractSub M J).gCoeff j

def HarrisBound {n : Nat} (M : FinMatroid n) (c j : Nat) : Prop :=
  ((c - 1 : Nat) : Int) * M.hCoeff (j - 1) ≤ (j : Int) * M.hCoeff j

def HarrisTight {n : Nat} (M : FinMatroid n) (c j : Nat) : Prop :=
  ((c - 1 : Nat) : Int) * M.hCoeff (j - 1) = (j : Int) * M.hCoeff j

def Theorem5_2_Statement : Prop :=
  ∀ (n : Nat) (M : FinMatroid n) (c : Nat), 1 ≤ M.rank → 2 ≤ c →
    (CogirthGe M c → ∀ j, 1 ≤ j → j ≤ M.rank → HarrisBound M c j) ∧
    (M.HasCogirth c →
      (HarrisTight M c M.rank ↔ RankOneSum M c) ∧
      ∀ j, 1 ≤ j → j < M.rank → (HarrisTight M c j ↔ j = 1 ∧ UniformOnNonloops M))

def Corollary5_3_Statement : Prop :=
  ∀ (n : Nat) (M : FinMatroid n), 1 ≤ M.rank →
    (∀ j, 1 ≤ j → j ≤ M.rank → CogirthGe M (j + 1) → 0 ≤ M.gCoeff j) ∧
    ∀ e, ¬ IsLoop M e → ∀ j, j < M.rank →
      (CogirthGe M j ∨ (IsSimple M ∧ 2 ≤ j ∧ CogirthGe M (max 2 (j - 1)))) →
      (contractElem M e).gCoeff j ≤ M.gCoeff j

def Lemma5_4_Statement : Prop :=
  ∀ (n : Nat) (M : FinMatroid n) (m c : Nat), Loopless M → 3 ≤ M.rank →
    n = M.rank + m → GirthGe M (M.rank - 1) → CogirthGe M c → 5 ≤ c →
    2 * M.rank ≤ (c - 4) * m + c →
    M.hCoeff (M.rank - 1) ≤ M.hCoeff M.rank ∧
    (2 * M.rank < (c - 4) * m + c ∨ m = c → M.hCoeff (M.rank - 1) < M.hCoeff M.rank)

def defect {n : Nat} (M : FinMatroid n) (v i : Nat) : Int :=
  (binom (v + i - 1) i : Int) - M.gCoeff i

def circuitCount {n : Nat} (M : FinMatroid n) (i : Nat) : Nat :=
  (allSubsets n).countP (fun C => isCircuitB M C && decide (card C = i))

/-- Smaller flats have zero summands. Signed subtraction also handles v = 0. -/
def ShadowConclusion {n : Nat} (M : FinMatroid n) (v j : Nat) : Prop :=
  (∀ i, 1 ≤ i → i < j → defect M v i = 0) ∧
  defect M v j = (sumNat ((flatsOfRank M (j - 1)).map (fun F => binom (card F) j)) : Int) ∧
  defect M v (j + 1) =
    sumInt ((flatsOfRank M (j - 1)).map (fun F =>
      ((v : Int) + (j : Int) - (card F : Int)) * (binom (card F) j : Int) +
      (binom (card F) (j + 1) : Int))) + (circuitCount M (j + 1) : Int) ∧
  (0 ≤ M.gCoeff j → M.gCoeff (j + 1) ≤ (mac j (M.gCoeff j).toNat : Int))

def Lemma6_2_Statement : Prop :=
  ∀ (n : Nat) (M : FinMatroid n) (j : Nat), Loopless M → M.rank + 1 ≤ n →
    2 ≤ j → j < M.rank → (∀ A, card A = j - 1 → M.isIndep A = true) →
    ShadowConclusion M (n - M.rank - 1) j

def Lemma6_3_Statement : Prop :=
  ∀ (n : Nat) (R : FinMatroid n), R.rank = 4 →
    (IsOSequence 4 (TopClipped R) ↔ 0 ≤ R.gCoeff 1 ∧ 0 ≤ R.gCoeff 2 ∧ 0 ≤ R.gCoeff 3) ∧
    (IsColoopless R ∨ 5 ≤ classCount R → 0 ≤ R.gCoeff 3 → IsOSequence 4 (TopClipped R))

def Lemma8_1_Statement : Prop :=
  ∀ (m : Nat) (P : FinMatroid m), IsSimple P → LiftConditions P →
    ∀ (n : Nat) (M : FinMatroid n), ParallelExtension P M → ExtensionConclusion M

def Theorem1_2_Statement : Prop :=
  ∀ (p : Nat) (P : FinMatroid p) (c : Nat), IsSimple P → 3 ≤ P.rank →
    GirthGe P (P.rank - 1) → P.HasCogirth c →
    ((5 ≤ c ∧ 2 * P.rank ≤ (c - 4) * (p - P.rank) + c) ∨ 2 * P.rank ≤ c * (c - 3)) →
    ∀ (n : Nat) (M : FinMatroid n), ParallelExtension P M →
      ExtensionConclusion M ∧ (2 * P.rank ≤ c * (c - 3) → PositiveContractions M)

def Corollary8_2_Statement : Prop :=
  ∀ (p : Nat) (P : FinMatroid p), P.rank = 6 → GirthGe P 5 → CogirthGe P 5 →
    ∀ (n : Nat) (M : FinMatroid n), ParallelExtension P M → ExtensionConclusion M

end StanleyRank5.SpecGate
