-- Adapted from: here:o019
import Submission.Lib.RankedDilation

/-! Phase and rank cluster points of actual colour entries whose size divided
by the sample scale tends to zero. -/

namespace Submission.Lib.SublinearAnchors

open Set Submission.Lib.RankedDilation

/-- Every tail of the sampled entries approaches this joint real, phase and
rank point. The sample indices can be taken strictly increasing. -/
def Attainable (e : Bool → ℕ → ℕ) (m : Model) (c : Bool) (α : Phase) (ρ : ℝ) : Prop :=
  ∀ J : ℕ, ((0,α),ρ) ∈ closure {z : (ℝ × Phase) × ℝ | ∃ j ≥ J, ∃ i : ℕ,
    let n := e c i
    z = (((n : ℝ) / m.scale j, n • m.frequency j), rankAt (e c) (m.scale j) i)}

end Submission.Lib.SublinearAnchors
