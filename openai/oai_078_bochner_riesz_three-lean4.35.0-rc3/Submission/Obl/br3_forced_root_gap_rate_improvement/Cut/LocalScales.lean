-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/LocalScales.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/LocalScales.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Systems
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Rescaling
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ComplexCoordinates
import Submission.Obl.br3_fixed_shape_cap_standardization.Geometry

/-! Exact depth, scale, and rectangle identities for an affine cut with
velocity scale `ε^b₀` and time scale `ε^r`. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

theorem local_scale_product {ε : ℝ} (hε : 0 < ε) (r b₀ : ℝ) :
    ε ^ r * (ε ^ b₀) ^ 2 = ε ^ (r + 2 * b₀) := by
  rw [sq, ← Real.rpow_add hε, ← Real.rpow_add hε]
  congr 1
  ring

theorem local_frequency_log {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) (r b₀ : ℝ) :
    Real.log (lam * (ε ^ r * (ε ^ b₀) ^ 2)) =
      Real.log lam + (r + 2 * b₀) * Real.log ε := by
  rw [local_scale_product hε, Real.log_mul hlam.ne' (Real.rpow_pos_of_pos hε _).ne',
    Real.log_rpow hε]

/-- The exact remaining Planck depth after the affine cut. -/
theorem local_frequency_depth {ε lam : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hlam : 0 < lam) (r b₀ : ℝ) :
    Real.log (lam * (ε ^ r * (ε ^ b₀) ^ 2)) / Real.log (1 / ε) =
      Real.log lam / Real.log (1 / ε) - r - 2 * b₀ := by
  have hl : Real.log ε ≠ 0 := ne_of_lt (Real.log_neg hε hε1)
  rw [local_frequency_log hε hlam]
  simp only [one_div, Real.log_inv]
  field_simp
  <;> ring

theorem local_root_scale {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) (r b₀ : ℝ) :
    (lam * (ε ^ r * (ε ^ b₀) ^ 2)) ^ (-(1 : ℝ) / 2) =
      lam ^ (-(1 : ℝ) / 2) * ε ^ (-(r / 2 + b₀)) := by
  rw [local_scale_product hε, Real.mul_rpow hlam.le (Real.rpow_nonneg hε.le _),
    ← Real.rpow_mul hε.le]
  congr 2
  ring

/-- The local target velocity scale is the physical scale divided by the
localizer velocity scale. -/
theorem local_target_velocity_scale {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (r b₀ t : ℝ) :
    (lam * (ε ^ r * (ε ^ b₀) ^ 2)) ^ (-(1 : ℝ) / 2) * ε ^ (-((t - r) / 2)) =
      (lam ^ (-(1 : ℝ) / 2) * ε ^ (-(t / 2))) / ε ^ b₀ := by
  rw [local_root_scale hε hlam, div_eq_mul_inv _ (ε ^ b₀), ← Real.rpow_neg hε.le]
  rw [mul_assoc, ← Real.rpow_add hε, mul_assoc, ← Real.rpow_add hε]
  congr 2
  ring

/-- The local target position scale is the physical scale divided by the
localizer time scale times its velocity scale. -/
theorem local_target_position_scale {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (r b₀ t : ℝ) :
    (lam * (ε ^ r * (ε ^ b₀) ^ 2)) ^ (-(1 : ℝ) / 2) * ε ^ ((t - r) / 2) =
      (lam ^ (-(1 : ℝ) / 2) * ε ^ (t / 2)) / (ε ^ r * ε ^ b₀) := by
  rw [local_root_scale hε hlam, ← Real.rpow_add hε, div_eq_mul_inv _ (ε ^ (r + b₀)),
    ← Real.rpow_neg hε.le]
  rw [mul_assoc, ← Real.rpow_add hε, mul_assoc, ← Real.rpow_add hε]
  congr 2
  ring

/-- The physical velocity spacing of the earlier decomposition is exactly
the original packet system's natural scale at depth `r`. -/
theorem local_earlier_velocity_scale {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (r b₀ : ℝ) :
    ε ^ b₀ * (lam * (ε ^ r * (ε ^ b₀) ^ 2)) ^ (-(1 : ℝ) / 2) =
      lam ^ (-(1 : ℝ) / 2) * ε ^ (-(r / 2)) := by
  have h := local_target_velocity_scale hε hlam r b₀ r
  simp only [sub_self, zero_div, neg_zero, Real.rpow_zero, mul_one] at h
  simpa only [mul_comm] using (eq_div_iff (Real.rpow_pos_of_pos hε b₀).ne').mp h

theorem local_earlier_position_scale {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (r b₀ : ℝ) :
    (ε ^ r * ε ^ b₀) * (lam * (ε ^ r * (ε ^ b₀) ^ 2)) ^ (-(1 : ℝ) / 2) =
      lam ^ (-(1 : ℝ) / 2) * ε ^ (r / 2) := by
  have h := local_target_position_scale hε hlam r b₀ r
  simp only [sub_self, zero_div, Real.rpow_zero, mul_one] at h
  simpa only [mul_comm] using
    (eq_div_iff (mul_pos (Real.rpow_pos_of_pos hε r) (Real.rpow_pos_of_pos hε b₀)).ne').mp h

/-- Exact rectangle scaling, obtained from the accepted complex rectangle
rescaling theorem via the lossless real-frame conversion. -/
theorem inRect_localVelocity {s : ℝ} (hs : 0 < s) (U : E2 →ₗᵢ[ℝ] E2)
    (V z v : E2) (w₀ w₁ : ℝ) :
    InRect U (localVelocity s V z) (s * w₀) (s * w₁) (localVelocity s V v) ↔
      InRect U z w₀ w₁ v := by
  obtain ⟨r, hr, hrect⟩ := exists_complex_rectangle_frame U
  rw [hrect, hrect]
  have h := Submission.Obl.br3_fixed_shape_cap_standardization.rectangle_rescale_iff
    hs (planeComplex V) (planeComplex (localVelocity s V v))
      (planeComplex (localVelocity s V z)) r w₀ w₁
  simpa [Submission.Obl.br3_fixed_shape_cap_standardization.rescale,
    localVelocity, map_add, map_smul, smul_smul, hs.ne'] using h.symm

theorem inRect_localVelocity_depth {ε : ℝ} (hε : 0 < ε)
    (U : E2 →ₗᵢ[ℝ] E2) (V z v : E2) (b₀ b a : ℝ) :
    InRect U (localVelocity (ε ^ b₀) V z) (ε ^ b) (ε ^ a)
      (localVelocity (ε ^ b₀) V v) ↔ InRect U z (ε ^ (b - b₀)) (ε ^ (a - b₀)) v := by
  have hb : ε ^ b₀ * ε ^ (b - b₀) = ε ^ b := by
    rw [← Real.rpow_add hε]
    congr 1
    ring
  have ha : ε ^ b₀ * ε ^ (a - b₀) = ε ^ a := by
    rw [← Real.rpow_add hε]
    congr 1
    ring
  simpa only [hb, ha] using inRect_localVelocity (Real.rpow_pos_of_pos hε b₀) U V z v
    (ε ^ (b - b₀)) (ε ^ (a - b₀))

theorem inRect_localPosition_depth {ε : ℝ} (hε : 0 < ε)
    (U : E2 →ₗᵢ[ℝ] E2) (Cr c : ℝ) (V X z v : E2) (r b₀ b a t : ℝ) :
    InRect U (localPosition (ε ^ b₀) (ε ^ r) Cr V X c z) (ε ^ (b + t)) (ε ^ (a + t))
      (localPosition (ε ^ b₀) (ε ^ r) Cr V X c v) ↔
      InRect U z (ε ^ ((b - b₀) + (t - r))) (ε ^ ((a - b₀) + (t - r))) v := by
  have hb : (ε ^ r * ε ^ b₀) * ε ^ ((b - b₀) + (t - r)) = ε ^ (b + t) := by
    rw [← Real.rpow_add hε, ← Real.rpow_add hε]
    congr 1
    ring
  have ha : (ε ^ r * ε ^ b₀) * ε ^ ((a - b₀) + (t - r)) = ε ^ (a + t) := by
    rw [← Real.rpow_add hε, ← Real.rpow_add hε]
    congr 1
    ring
  simpa only [hb, ha, localVelocity, localPosition] using
    inRect_localVelocity (mul_pos (Real.rpow_pos_of_pos hε r) (Real.rpow_pos_of_pos hε b₀))
      U (X + (localTime (ε ^ r) Cr c - Cr) • V) z v
      (ε ^ ((b - b₀) + (t - r))) (ε ^ ((a - b₀) + (t - r)))

theorem local_aperture_admissible {H r t b₀ b a : ℝ}
    (hbase : b₀ ≤ b) (hba : b ≤ a) (ha : a ≤ (H - t) / 2) :
    0 ≤ b - b₀ ∧ b - b₀ ≤ a - b₀ ∧
      a - b₀ ≤ ((H - r - 2 * b₀) - (t - r)) / 2 := by
  constructor
  · linarith
  constructor <;> linarith

theorem apWeight_sub_isotropic (γ b₀ b a : ℝ) :
    apWeight γ (b - b₀) (a - b₀) = apWeight γ b a - 2 * b₀ := by
  simp only [apWeight]
  ring

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
