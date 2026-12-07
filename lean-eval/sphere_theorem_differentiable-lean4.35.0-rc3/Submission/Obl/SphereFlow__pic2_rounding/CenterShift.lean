import Submission.Obl.SphereFlow__pic2_rounding.TensorSchur

/-! Normalizing an almost-sectional scalar center by an additive constant. -/

open Bundle
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Shifting a scalar center to be one at a fixed point preserves its
entire derivative and at most doubles its sectional error. -/
theorem scalar_center_shift (κ : Scalars I M) (x₀ : M) {a : ℝ}
    (h₀ : |1 - κ x₀| ≤ a) :
    ∃ q : Scalars I M, q x₀ = 1 ∧
      (∀ (x : M) (z : ℝ), |z - κ x| ≤ a → |z - q x| ≤ 2 * a) ∧
      (∀ (x : M) (v : TangentSpace I x), mvfderiv I q x v = mvfderiv I κ x v) := by
  let q : Scalars I M :=
    ⟨fun x => κ x + (1 - κ x₀), κ.contMDiff.add contMDiff_const⟩
  refine ⟨q, ?_, ?_, ?_⟩
  · change κ x₀ + (1 - κ x₀) = 1
    ring
  · intro x z hz
    change |z - (κ x + (1 - κ x₀))| ≤ 2 * a
    have h := abs_sub_le z (κ x) (κ x + (1 - κ x₀))
    have he : |κ x - (κ x + (1 - κ x₀))| = |1 - κ x₀| := by
      rw [show κ x - (κ x + (1 - κ x₀)) = -(1 - κ x₀) by ring, abs_neg]
    rw [he] at h
    linarith
  · intro x v
    change mvfderiv I (fun y => κ y + (1 - κ x₀)) x v = _
    rw [mvfderiv_fun_add (κ.contMDiff.mdifferentiable (by simp) x)
      mdifferentiableAt_const, mvfderiv_const]
    simp

end Submission.Obl.SphereFlow__pic2_rounding
