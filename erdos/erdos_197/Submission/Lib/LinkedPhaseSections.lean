import Submission.Lib.RankedDilation

/-!
The linked real-section test on two full phases, allowing a fixed change of real scale.
-/

namespace Submission.Lib.LinkedPhaseSections

open MeasureTheory ProbabilityTheory Set
open Submission.Lib.RankedDilation

/-- A weight-sum bound at two phases forces an initial interval of inclusive rank
stability for one of the complementary colours. -/
def LinkedAtOrigin (m : Model) (v w : Phase) : Prop :=
  ∀ (c d : Bool) (t : ℝ), 0 < t →
    (∀ᵐ x ∂expMeasure 1,
      weight m.law m.haar c (x, v) + weight m.law m.haar d (t * x, w) ≤ 1) →
    ∃ b : ℚ, 0 < b ∧
      (v ∈ stable m.law m.haar (!c) (Ioo 0 (b : ℝ)) ∨
       w ∈ stable m.law m.haar (!d) (Ioo 0 (b : ℝ)))

end Submission.Lib.LinkedPhaseSections
