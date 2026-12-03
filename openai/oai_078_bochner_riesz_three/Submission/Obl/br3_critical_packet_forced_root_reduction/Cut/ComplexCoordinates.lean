/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/ComplexCoordinates.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.Interface
import Submission.Lib.BR3Transport

/-!
Exact conversion of real planar aperture frames to the complex rectangle
convention in the frozen positive-transport hypothesis. Reflection reverses
the imaginary coordinate and disappears under its absolute value.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cut

noncomputable def planeComplex : E2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

@[simp] theorem planeComplex_re (v : E2) : (planeComplex v).re = v 0 := by
  simp [planeComplex]

@[simp] theorem planeComplex_im (v : E2) : (planeComplex v).im = v 1 := by
  simp [planeComplex]

@[simp] theorem planeComplex_norm (v : E2) : ‖planeComplex v‖ = ‖v‖ :=
  planeComplex.norm_map v

/-- Every real orthonormal frame has exactly the same two absolute
coordinates as multiplication by one unit complex number. -/
theorem exists_complex_frame (U : E2 →ₗᵢ[ℝ] E2) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ ∀ v : E2,
      |(planeComplex v * r).re| = |(U v) 0| ∧
      |(planeComplex v * r).im| = |(U v) 1| := by
  let e : ℂ ≃ₗᵢ[ℝ] ℂ :=
    (planeComplex.symm.trans (U.toLinearIsometryEquiv rfl)).trans planeComplex
  have he (v : E2) : e (planeComplex v) = planeComplex (U v) := by simp [e]
  obtain ⟨a, ha | ha⟩ := linear_isometry_complex e
  · refine ⟨a, Circle.norm_coe _, ?_⟩
    intro v
    have h : planeComplex v * (a : ℂ) = planeComplex (U v) := by
      rw [← he v, ha]
      simp [rotation_apply, mul_comm]
    rw [h]
    simp
  · refine ⟨star (a : ℂ), by simp, ?_⟩
    intro v
    have h : planeComplex v * star (a : ℂ) = star (planeComplex (U v)) := by
      rw [← he v, ha]
      simp [rotation_apply, mul_comm]
    rw [h]
    simp

/-- Real-frame apertures become the exact complex rectangles required by
positive transport, for every center and both widths simultaneously. -/
theorem exists_complex_rectangle_frame (U : E2 →ₗᵢ[ℝ] E2) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ ∀ (v z : E2) (B A : ℝ),
      InRect U z B A v ↔ Submission.Lib.BR3Transport.InRectangle
        (planeComplex v) (planeComplex z) r B A := by
  obtain ⟨r, hr, hframe⟩ := exists_complex_frame U
  refine ⟨r, hr, ?_⟩
  intro v z B A
  unfold InRect Submission.Lib.BR3Transport.InRectangle
  rw [← map_sub, (hframe (v - z)).1, (hframe (v - z)).2]


/-- The real planar isometry associated to multiplication by a unit complex number. -/
noncomputable def complexRealFrame (r : ℂ) (hr : ‖r‖ = 1) : E2 →ₗᵢ[ℝ] E2 :=
  ((planeComplex.trans (rotation ⟨r, by simpa [Submonoid.unitSphere] using hr⟩)).trans
    planeComplex.symm).toLinearIsometry

/-- The inverse frame conversion has exact complex coordinates. -/
theorem planeComplex_complexRealFrame (r : ℂ) (hr : ‖r‖ = 1) (v : E2) :
    planeComplex (complexRealFrame r hr v) = r * planeComplex v := by
  simp [complexRealFrame]
  rfl

/-- Every complex unit frame is an admissible real frame, with the same
rectangle membership. Together with `exists_complex_rectangle_frame`, this
transfers universal root-cap tests in both directions. -/
theorem complexRealFrame_rectangle (r : ℂ) (hr : ‖r‖ = 1)
    (v z : E2) (B A : ℝ) :
    InRect (complexRealFrame r hr) z B A v ↔
      Submission.Lib.BR3Transport.InRectangle (planeComplex v) (planeComplex z) r B A := by
  have h0 : (complexRealFrame r hr (v - z)) 0 = (planeComplex (v - z) * r).re := by
    rw [← planeComplex_re, planeComplex_complexRealFrame, mul_comm]
  have h1 : (complexRealFrame r hr (v - z)) 1 = (planeComplex (v - z) * r).im := by
    rw [← planeComplex_im, planeComplex_complexRealFrame, mul_comm]
  unfold InRect Submission.Lib.BR3Transport.InRectangle
  rw [← map_sub, h0, h1]

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
