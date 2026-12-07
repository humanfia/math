import Submission.Obl.iharm_jensen_extremizing_sequence.SpatialMidpoint
import Submission.Obl.iharm_jensen_extremizing_sequence.TemporalRigidity

namespace Submission.Obl.iharm_jensen_extremizing_sequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma spatial_slope_constant_of_fits {C0 : ℝ} {v : E × ℝ → ℝ}
    (hf : Fits C0 v)
    (hs : ∀ t, ∃ p : E, ∀ x, v (x, t) = inner ℝ p x + v (0, t)) :
    ∃ P : E, ∀ x t, v (x, t) = inner ℝ P x + v (0, t) := by
  classical
  choose p hp using hs
  have hp' (x : E) (t : ℝ) := hp t x
  have hm := spatial_slope_midpoint hf hp'
  have hb (t : ℝ) := slice_slopes_bounded C0 v p hp' hf t 0
  have he := constant_of_bounded_midpoint p hm hb
  exact ⟨p 0, fun x t => by rw [hp' x t, he t]⟩

lemma affine_of_slices [FiniteDimensional ℝ E] {C0 : ℝ} {v : E × ℝ → ℝ}
    (hv : Fitted C0 v)
    (hs : ∀ t, ∃ p : E, ∀ x, v (x, t) = inner ℝ p x + v (0, t)) :
    ∃ (P : E) (Q c : ℝ), ∀ x t, v (x, t) = inner ℝ P x + Q * t + c := by
  obtain ⟨P, hP⟩ := spatial_slope_constant_of_fits hv.2.2 hs
  exact affine_of_constant_spatial_slope hv.1 hv.2.1 P hP

end Submission.Obl.iharm_jensen_extremizing_sequence
