import Submission.Lib.SmoothNormalDisks
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Secants

open Set Filter Metric Function
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open scoped Topology ContDiff

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

/-- The angular parametrization of the complex unit disk rim. -/
def diskCircle (s : ℝ) : ℂ := (Circle.exp s : ℂ)

theorem diskCircle_deriv (s : ℝ) : HasDerivAt diskCircle (diskCircle s * Complex.I) s :=
  Submission.Lib.SmoothNormalDisks.circleRotation_deriv s

theorem diskCircle_smooth : ContDiff ℝ ∞ diskCircle :=
  Submission.Lib.SmoothNormalDisks.circleRotation_smooth

theorem diskCircle_periodic : Periodic diskCircle period := fun s =>
  congrArg (Subtype.val : Circle → ℂ) (Circle.periodic_exp s)

theorem diskCircle_injective : InjOn diskCircle (Ico 0 period) := by
  intro s hs z hz eq
  exact Circle.exp_injOn_Ico (by simp [period]) hs hz (Subtype.ext eq)

theorem diskCircle_norm (s : ℝ) : ‖diskCircle s‖ = 1 := Circle.norm_coe _

theorem diskCircle_range : range diskCircle = sphere (0:ℂ) 1 := by
  ext x
  refine ⟨fun ⟨s,e⟩ => e ▸ mem_sphere_zero_iff_norm.mpr (diskCircle_norm _),fun hx => ?_⟩
  let z : Circle := ⟨x,hx⟩
  obtain ⟨s,hs⟩ := Circle.exp_surjective z
  exact ⟨s,congrArg (Subtype.val : Circle → ℂ) hs⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
