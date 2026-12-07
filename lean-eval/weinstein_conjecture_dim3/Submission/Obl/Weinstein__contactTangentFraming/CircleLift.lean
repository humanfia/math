import Submission.Lib.TangentCircle
import Submission.Obl.Weinstein__contactTangentFraming.SpinFrame

namespace Submission.Obl.Weinstein__contactTangentFraming

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.TangentCircle
open scoped Manifold ContDiff Quaternion

/-- A unit complex quaternion acts on the last two imaginary coordinates by its square. -/
private theorem spinRotation_ofComplex (z : ℂ) (hz : ‖z‖ = 1) (v : Fin 3 → ℝ) :
    spinRotation (z : ℍ) v = axialRotation (z ^ 2) v := by
  have hunit : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  let w : ℍ := ⟨0, v 0, v 1, v 2⟩
  ext k
  fin_cases k
  · change ((z : ℍ) * w * star (z : ℍ)).imI = v 0
    simp [w]
    linear_combination v 0 * hunit
  · change ((z : ℍ) * w * star (z : ℍ)).imJ = (z ^ 2).re * v 1 - (z ^ 2).im * v 2
    simp [w, pow_two, Complex.mul_re, Complex.mul_im]
    ring
  · change ((z : ℍ) * w * star (z : ℍ)).imK = (z ^ 2).im * v 1 + (z ^ 2).re * v 2
    simp [w, pow_two, Complex.mul_re, Complex.mul_im]
    ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- On the refined cover the half-angle transitions form a quaternionic lift of the local
tangent frames. A nowhere-zero section of its quaternion line produces the smooth frame. -/
theorem smooth_frame_of_circle_root (hdim : Module.finrank ℝ E < 4) (c : CircleCocycle I M)
    (hB : c.PresentsTangent) (hroot : c.HasSquareRootOver I (id : M → M)) :
    ∃ V : Fin 3 → SmoothVectorField I (M := M), ∀ x, LinearIndependent ℝ (V · x) := by
  obtain ⟨B, hInj, hSmooth, hChange⟩ := hB
  obtain ⟨d, r, href, hsquare⟩ := hroot
  have hsub i : d.baseSet i ⊆ c.baseSet (r i) := href i
  refine smooth_frame_of_spin_lift hdim d.isOpen_baseSet d.cover
    (fun i j x => (d.change i j x : ℍ)) ?_ ?_ ?_ (fun i => B (r i)) ?_ ?_ ?_
  · intro i j
    exact Quaternion.ofComplex.toLinearMap.toContinuousLinearMap.contMDiff.comp_contMDiffOn
      (d.smooth_change i j)
  · intro i x hx
    rw [d.change_self i x hx, Quaternion.coeComplex_one]
  · intro i j k x hx
    rw [← Quaternion.coeComplex_mul, d.change_comp i j k x hx]
  · intro i x hx
    exact hInj _ x (hsub i hx)
  · intro i k
    exact (hSmooth _ k).mono (hsub i)
  · intro i j x hx v
    rw [spinRotation_ofComplex _ (d.norm_change i j x hx), hsquare i j x hx]
    exact hChange _ _ x ⟨hsub i hx.1, hsub j hx.2⟩ v

end Submission.Obl.Weinstein__contactTangentFraming
