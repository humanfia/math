/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Support/Interface.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Support/Interface.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeRowGeometry

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support

noncomputable section

abbrev Line := Trajectory
abbrev Event := Incidence
abbrev Quad := Poly
abbrev mesh (N r : ℝ) : ℝ := (2:ℝ)^(-(⌊r*Real.log N/Real.log 2⌋:ℤ))
abbrev horizontal := planarPoint
abbrev velocity := planarVelocity
abbrev observe := observation
abbrev format := Format
abbrev BaseObservation := Observation
abbrev path := Path

namespace Analytic
abbrev graphPoint (l : Line) (t : ℝ) : Fin 4 → ℝ :=
  ![t,l.2 0+t*l.2 3,l.2 1+t*l.2 4,l.2 2+t*l.2 5]
end Analytic

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support
