import Submission.Definitions.Def_Geometry_Equichordal_ComplexProjective

namespace Geometry.Equichordal

/-- Projective zero set of a function on homogeneous vectors. When the function
is homogeneous, membership is independent of the chosen nonzero representative. -/
def projectiveHomogeneousZeroLocus (n : ℕ) (F : (Fin (n + 1) → ℂ) → ℂ) : Set (CP n) :=
  {p | ∃ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
    projectivizeVector n v hv = p ∧ F v = 0}

/-- The projective height and the two isotropic discriminant divisors for centers
at the opposite affine points `(b,0)` and `(-b,0)`. -/
def cartesianProjectiveExceptionalLocus (b : ℂ) : Set CP2 :=
  projectiveHomogeneousZeroLocus 2 (fun v =>
    v 2 * ((v 0 - b * v 2) ^ 2 + v 1 ^ 2) * ((v 0 + b * v 2) ^ 2 + v 1 ^ 2))

end Geometry.Equichordal
