import Mathlib

namespace Submission.Obl.SphereFlow__surface_rounding

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
local instance : AddCommGroup (V →ₗ[ℝ] ℝ) := LinearMap.addCommGroup
local instance : AddCommGroup (V →ₗ[ℝ] V →ₗ[ℝ] ℝ) := LinearMap.addCommGroup
local instance : AddCommGroup (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) := LinearMap.addCommGroup

/-- The sectional numerator on a two-dimensional span is its value on an
orthonormal spanning pair times the Gram determinant. This is only algebra;
the curvature value need not be constant from point to point. -/
theorem sectional_span_two
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hfirst : ∀ u v w z, R u v w z = -R v u w z)
    (hlast : ∀ u v w z, R u v w z = -R u v z w)
    (u v : V) (hu : q u u = 1) (hv : q v v = 1)
    (huv : q u v = 0) (hvu : q v u = 0)
    (a b c d : ℝ) :
    R (a • u + b • v) (c • u + d • v) (c • u + d • v) (a • u + b • v) =
      R u v v u *
        (q (a • u + b • v) (a • u + b • v) *
          q (c • u + d • v) (c • u + d • v) -
          q (a • u + b • v) (c • u + d • v) ^ 2) := by
  have hdiag₁ (w z t : V) : R w w z t = 0 := by
    have h := hfirst w w z t
    linarith
  have hdiag₂ (w z t : V) : R w z t t = 0 := by
    have h := hlast w z t t
    linarith
  have h₁ : R u v u v = -R u v v u := hlast u v u v
  have h₂ : R v u v u = -R u v v u := hfirst v u v u
  have h₃ : R v u u v = R u v v u := by
    rw [hfirst, h₁, neg_neg]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hdiag₁, hdiag₂, h₁, h₂, h₃, hu, hv, huv, hvu]
  ring

end
end Submission.Obl.SphereFlow__surface_rounding
