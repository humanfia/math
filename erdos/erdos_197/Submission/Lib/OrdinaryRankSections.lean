import Submission.Lib.RankComponents
import Submission.Lib.RankInheritance.Domains

/-!
Real rank sections on an ordinary residue and the ordered fixed-anchor comparison.
-/

namespace Submission.Lib.OrdinaryRankSections

open MeasureTheory Set Submission.Lib.RankedDilation Submission.Lib.RankComponents
open scoped ENNReal
noncomputable section

local instance (Q : Law) (k : Bool) : IsFiniteMeasure (layerRanks Q k) :=
  ((Q : Measure Entry).restrict _).isFiniteMeasure_map _

/-- Each real kernel carries its colour mass multiplied by the conditional rank law. -/
def Represents (p : RankSection) (Q : Law) (H : Measure Phase) (s : Phase) : Prop :=
  ∀ k, ∀ᵐ x ∂ProbabilityTheory.expMeasure 1,
    p k x = ENNReal.ofReal (weight Q H k (x,s)) • (layerRanks Q k).condKernel (x,s)

/-- Every finite positive component is a maximal interval of supported constant rank. -/
def MaximalOnComponents (p : RankSection) (c : Bool) (O : Set ℝ) : Prop :=
  ∀ x ∈ O, ∀ a b : ℝ, 0 < a → a < b → connectedComponentIn O x = Ioo a b →
    p.IsConstantRankOn c (Ioo a b) ∧
      ∀ l r : ℝ, 0 < l → l ≤ a → b ≤ r →
        p.IsConstantRankOn c (Ioo l r) → l = a ∧ r = b

/-- The §3 anchor comparison on two independently sampled ordinary residues. -/
def OrderedWeights (Q : Law) (H : Measure Phase) (c : Bool) : Prop :=
  let G := common Q H c (Ioi 0)
  let r := Submission.Lib.RankInheritance.bandRankField Q c (Ioi 0)
  ∀ᵐ s ∂H, ∀ᵐ t ∂H, s ∈ G → t ∈ G → r s < r t →
    ∀ᵐ x ∂ProbabilityTheory.expMeasure 1, weight Q H c (x,s) + weight Q H c (2*x,t) ≤ 1

end
end Submission.Lib.OrdinaryRankSections
