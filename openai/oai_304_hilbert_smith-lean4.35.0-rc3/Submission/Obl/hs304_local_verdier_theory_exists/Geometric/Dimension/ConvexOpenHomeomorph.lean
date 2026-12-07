-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/ConvexOpenHomeomorph.lean.
-- Original source attributions are retained below.
import Mathlib.Analysis.Convex.GaugeRescale

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

noncomputable section

open Set Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mathlib's ambient gauge-rescaling theorem restricts to a homeomorphism
from any nonempty bounded convex open set to the unit open ball. -/
def boundedConvexOpenBallHomeomorph (s : Set E) (hs : IsOpen s)
    (hc : Convex ℝ s) (hb : Bornology.IsBounded s) (hne : s.Nonempty) :
    s ≃ₜ Metric.ball (0 : E) 1 := by
  apply Classical.choice
  obtain ⟨e, hi, _, _⟩ := exists_homeomorph_image_eq hc
    (by simpa only [hs.interior_eq] using hne)
    (NormedSpace.isVonNBounded_of_isBounded ℝ hb)
    (convex_ball (0 : E) 1)
    (by simpa only [isOpen_ball.interior_eq] using
      (show (Metric.ball (0 : E) 1).Nonempty from ⟨0, by simp⟩))
    (NormedSpace.isVonNBounded_ball ℝ E 1)
  have he : e '' s = Metric.ball (0 : E) 1 := by
    simpa only [hs.interior_eq, isOpen_ball.interior_eq] using hi
  exact ⟨(e.image s).trans (Homeomorph.setCongr he)⟩

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
