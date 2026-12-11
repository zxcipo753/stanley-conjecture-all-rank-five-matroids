namespace StanleyRank5.SpecGate

/-- Subsets of `Fin n` represented as Boolean characteristic functions. -/
abbrev Subset (n : Nat) := Fin n → Bool

def emptySet {n : Nat} : Subset n := fun _ => false

def fullSet {n : Nat} : Subset n := fun _ => true

def sing {n : Nat} (e : Fin n) : Subset n := fun x => decide (x = e)

def union {n : Nat} (A B : Subset n) : Subset n := fun x => A x || B x

def inter {n : Nat} (A B : Subset n) : Subset n := fun x => A x && B x

def compl {n : Nat} (A : Subset n) : Subset n := fun x => !A x

def sdiff {n : Nat} (A B : Subset n) : Subset n := fun x => A x && !B x

def ins {n : Nat} (e : Fin n) (A : Subset n) : Subset n :=
  fun x => decide (x = e) || A x

def erase {n : Nat} (A : Subset n) (e : Fin n) : Subset n :=
  fun x => A x && !decide (x = e)

def sub {n : Nat} (A B : Subset n) : Prop :=
  ∀ x : Fin n, A x = true → B x = true

def card {n : Nat} (A : Subset n) : Nat :=
  (List.finRange n).countP A

/-- Extend a subset of `Fin n` to `Fin (n + 1)` by assigning `b` to `0`. -/
def consSubset {n : Nat} (b : Bool) (A : Subset n) : Subset (n + 1) :=
  fun i =>
    match i with
    | ⟨0, _⟩ => b
    | ⟨k + 1, h⟩ => A ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- Duplicate-free complete list of all `2^n` subsets of `Fin n`. -/
def allSubsets : (n : Nat) → List (Subset n)
  | 0 => [fun i => i.elim0]
  | n + 1 =>
    let prev := allSubsets n
    prev.map (consSubset false) ++ prev.map (consSubset true)

/-- Binomial coefficient `C(n, k)` defined directly by Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- First-principles finite matroid on ground set `Fin n` via the three standard rank axioms. -/
structure FinMatroid (n : Nat) where
  rk : Subset n → Nat
  rk_le_card : ∀ A, rk A ≤ card A
  rk_mono : ∀ A B, sub A B → rk A ≤ rk B
  rk_submod : ∀ A B, rk (union A B) + rk (inter A B) ≤ rk A + rk B

/-- Rank of the matroid `M`. -/
def FinMatroid.rank {n : Nat} (M : FinMatroid n) : Nat :=
  M.rk fullSet

/-- Independence predicate: `A` is independent iff `rk(A) = |A|`. -/
def FinMatroid.isIndep {n : Nat} (M : FinMatroid n) (A : Subset n) : Bool :=
  decide (M.rk A = card A)

/-- `f_i(M)`: number of independent sets of cardinality `i`. -/
def FinMatroid.fCoeff {n : Nat} (M : FinMatroid n) (i : Nat) : Nat :=
  (allSubsets n).countP (fun A => M.isIndep A && decide (card A = i))

/-- Alternating sign `(-1)^k` as an integer. -/
def negOnePow (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

/-- `h_j(M)`: `j`-th coefficient of the `h`-polynomial
    `H_M(t) = \sum_{i=0}^r f_i(M) t^i (1 - t)^{r - i}`. -/
def FinMatroid.hCoeff {n : Nat} (M : FinMatroid n) (j : Nat) : Int :=
  let r := M.rank
  if j ≤ r then
    (List.range (j + 1)).foldl
      (fun acc i => acc + negOnePow (j - i) * (binom (r - i) (j - i) : Int) * (M.fCoeff i : Int))
      0
  else
    0

/-- `g_j(M)`: first-difference entry `g_0 = h_0`, `g_j = h_j - h_{j-1}` for `j ≥ 1`. -/
def FinMatroid.gCoeff {n : Nat} (M : FinMatroid n) (j : Nat) : Int :=
  match j with
  | 0 => M.hCoeff 0
  | k + 1 => M.hCoeff (k + 1) - M.hCoeff k

/-- Monomial in `m` variables represented by its exponent vector `Fin m → Nat`. -/
abbrev Monomial (m : Nat) := Fin m → Nat

/-- Total degree of a monomial. -/
def monoDeg {m : Nat} (u : Monomial m) : Nat :=
  (List.finRange m).foldl (fun acc i => acc + u i) 0

/-- Monomial divisibility `u ∣ v` (coordinatewise `≤`). -/
def monoDivides {m : Nat} (u v : Monomial m) : Prop :=
  ∀ i : Fin m, u i ≤ v i

/-- Finite order ideal (multicomplex): duplicate-free divisor-closed list of monomials. -/
def IsOrderIdeal {m : Nat} (L : List (Monomial m)) : Prop :=
  L.Nodup ∧ ∀ u, u ∈ L → ∀ v : Monomial m, monoDivides v u → v ∈ L

/-- Pure order ideal generated in degree `d`: nonempty order ideal in which every
    element has degree `≤ d` and divides some element of degree `d`. -/
def IsPureOrderIdeal {m : Nat} (d : Nat) (L : List (Monomial m)) : Prop :=
  IsOrderIdeal L ∧
  L ≠ [] ∧
  (∀ u, u ∈ L → monoDeg u ≤ d) ∧
  (∀ u, u ∈ L → ∃ v, v ∈ L ∧ monoDeg v = d ∧ monoDivides u v)

/-- Number of monomials of degree `j` in `L`. -/
def layerCount {m : Nat} (L : List (Monomial m)) (j : Nat) : Nat :=
  L.countP (fun u => decide (monoDeg u = j))

/-- `M` has a pure `O`-sequence `h`-vector: there exists a finite pure order ideal `L`
    of some degree `d` in `m` variables whose degree-`j` count equals `h_j(M)` for every `j`. -/
def HasPureHVector {n : Nat} (M : FinMatroid n) : Prop :=
  ∃ (d m : Nat) (L : List (Monomial m)),
    IsPureOrderIdeal d L ∧ ∀ j : Nat, (layerCount L j : Int) = M.hCoeff j

/-- Top-level main theorem statement: Stanley's 1977 pure `O`-sequence conjecture
    holds unconditionally for every finite matroid of rank five. -/
def StanleyRank5Statement : Prop :=
  ∀ (n : Nat) (M : FinMatroid n), M.rank = 5 → HasPureHVector M

end StanleyRank5.SpecGate
