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
import StanleyRank5.Case1QuadruplesAndMain

namespace StanleyRank5.Audit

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
open StanleyRank5.Case1QuadruplesAndMain

/-- Unconditional 100% end-to-end verified bundle for Stanley's 1977 pure `O`-sequence
    conjecture for all finite rank-five matroids (Case 1 avoiding-basis Oh fibre system
    and Case 2 `S_5` nested colex lift, with arbitrary loops and parallel multiplicities). -/
theorem verified_bundle :
    StanleyRank5Statement ∧
    (∀ d a b, 1 ≤ d → mac d a + mac d b ≤ mac d (a + b)) ∧
    (∀ m d c, IsMacSeq d c → c 1 ≤ m →
      IsOrderIdeal (colexIdeal m d c) ∧ ∀ j, layerCount (colexIdeal m d c) j = if j ≤ d then c j else 0) :=
  ⟨stanley_rank5_unconditional,
   fun _ a b hd => mac_super hd a b,
   fun _ _ _ hm hcm => ⟨colexIdeal_isOrderIdeal hm hcm, colexIdeal_layerCount hm hcm⟩⟩

end StanleyRank5.Audit

#print axioms StanleyRank5.Case1QuadruplesAndMain.stanley_rank5_unconditional
#print axioms StanleyRank5.Audit.verified_bundle
