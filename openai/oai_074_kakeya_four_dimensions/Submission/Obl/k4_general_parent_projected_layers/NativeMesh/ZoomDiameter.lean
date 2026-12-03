import Submission.Obl.k4_general_parent_projected_layers.NativeMesh.ParentZoom

namespace Submission.Obl.k4_general_parent_projected_layers.NativeMesh

open MvPolynomial
open Submission.Obl.k4_stable_native_signal_oscillation
open Submission.Obl.k4_scalar_coefficient_clustering (coeff_norm_le_abs_add)

namespace Zoom

/-- Only the three original base coordinates enter the zoomed base diameter. -/
theorem nativeBase_distance_le (Z : Zoom) {p p' : NativePoint} {D : ℝ}
    (hq : 0 < Z.q) (hw : 0 < Z.w)
    (hD : ∀ i : Fin 3, |p i.castSucc - p' i.castSucc| ≤ D) :
    ‖nativeBase (Z.nativePoint p) - nativeBase (Z.nativePoint p')‖ ≤
      (2 / Z.q + (1 + |Z.c₃| + |Z.c₄|) / Z.w) * D := by
  have h₀ : |nativeBase (Z.nativePoint p) 0 - nativeBase (Z.nativePoint p') 0| ≤ D / Z.q := by
    change |(p 0 - Z.t₀) / Z.q - (p' 0 - Z.t₀) / Z.q| ≤ D / Z.q
    rw [show (p 0 - Z.t₀) / Z.q - (p' 0 - Z.t₀) / Z.q = (p 0 - p' 0) / Z.q by ring,
      abs_div, abs_of_pos hq]
    exact div_le_div_of_nonneg_right (hD 0) hq.le
  have h₁ : |nativeBase (Z.nativePoint p) 1 - nativeBase (Z.nativePoint p') 1| ≤ D / Z.q := by
    change |(p 1 - Z.z₀) / Z.q - (p' 1 - Z.z₀) / Z.q| ≤ D / Z.q
    rw [show (p 1 - Z.z₀) / Z.q - (p' 1 - Z.z₀) / Z.q = (p 1 - p' 1) / Z.q by ring,
      abs_div, abs_of_pos hq]
    exact div_le_div_of_nonneg_right (hD 1) hq.le
  have h₂ : |nativeBase (Z.nativePoint p) 2 - nativeBase (Z.nativePoint p') 2| ≤
      (1 + |Z.c₃| + |Z.c₄|) * D / Z.w := by
    change |(p 2 - Z.c₂ - Z.c₃ * p 0 - Z.c₄ * p 1) / Z.w -
      (p' 2 - Z.c₂ - Z.c₃ * p' 0 - Z.c₄ * p' 1) / Z.w| ≤ _
    have heq : (p 2 - Z.c₂ - Z.c₃ * p 0 - Z.c₄ * p 1) / Z.w -
        (p' 2 - Z.c₂ - Z.c₃ * p' 0 - Z.c₄ * p' 1) / Z.w =
      ((p 2 - p' 2) - Z.c₃ * (p 0 - p' 0) - Z.c₄ * (p 1 - p' 1)) / Z.w := by ring
    rw [heq, abs_div, abs_of_pos hw]
    apply div_le_div_of_nonneg_right _ hw.le
    calc
      _ ≤ |p 2 - p' 2| + |Z.c₃ * (p 0 - p' 0)| + |Z.c₄ * (p 1 - p' 1)| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ D + |Z.c₃| * D + |Z.c₄| * D := by
        rw [abs_mul, abs_mul]
        exact add_le_add (add_le_add (hD 2)
          (mul_le_mul_of_nonneg_left (hD 0) (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left (hD 1) (abs_nonneg _))
      _ = _ := by ring
  have hnorm := coeff_norm_le_abs_add (nativeBase (Z.nativePoint p) - nativeBase (Z.nativePoint p'))
  calc
    _ ≤ |nativeBase (Z.nativePoint p) 0 - nativeBase (Z.nativePoint p') 0| +
        |nativeBase (Z.nativePoint p) 1 - nativeBase (Z.nativePoint p') 1| +
        |nativeBase (Z.nativePoint p) 2 - nativeBase (Z.nativePoint p') 2| := hnorm
    _ ≤ D / Z.q + D / Z.q + (1 + |Z.c₃| + |Z.c₄|) * D / Z.w :=
      add_le_add (add_le_add h₀ h₁) h₂
    _ = _ := by ring

end Zoom

end Submission.Obl.k4_general_parent_projected_layers.NativeMesh
