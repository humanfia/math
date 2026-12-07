import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Covering.Quotient

namespace Geometry.Equichordal

/-- Integer multiplication by powers of a nonzero real complex scalar. -/
@[instance_reducible]
noncomputable def complexScalingAction (μ : ℝ) (hμ : μ ≠ 0) : AddAction ℤ ℂˣ where
  vadd n z := (Units.mk0 (μ : ℂ) (Complex.ofReal_ne_zero.mpr hμ)) ^ n * z
  zero_vadd z := by
    change (Units.mk0 (μ : ℂ) (Complex.ofReal_ne_zero.mpr hμ)) ^ (0 : ℤ) * z = z
    simp
  add_vadd m n z := by
    change (Units.mk0 (μ : ℂ) (Complex.ofReal_ne_zero.mpr hμ)) ^ (m + n) * z =
      (Units.mk0 (μ : ℂ) (Complex.ofReal_ne_zero.mpr hμ)) ^ m *
        ((Units.mk0 (μ : ℂ) (Complex.ofReal_ne_zero.mpr hμ)) ^ n * z)
    rw [zpow_add, mul_assoc]

/-- The actual orbit quotient of the punctured complex plane by integer scaling. -/
abbrev ComplexScalingQuotient (μ : ℝ) (hμ : μ ≠ 0) :=
  letI : AddAction ℤ ℂˣ := complexScalingAction μ hμ
  AddAction.orbitRel.Quotient ℤ ℂˣ

/-- The canonical multiplicative scaling-orbit projection. -/
noncomputable def complexScalingProjection (μ : ℝ) (hμ : μ ≠ 0)
    (z : ℂˣ) : ComplexScalingQuotient μ hμ :=
  letI : AddAction ℤ ℂˣ := complexScalingAction μ hμ
  Quotient.mk (AddAction.orbitRel ℤ ℂˣ) z

end Geometry.Equichordal
