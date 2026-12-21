/-
Adapted from: here:o204
Original file: Submission/Obl/k4_uniform_sampled_isotropic_branches/Native/NativeMeshScaleChoice.lean.
Any earlier attribution is retained below.
-/
import Submission.Lib.K4NativePreparationNumerics.NativeScaleChoice

/-! The initial velocity resolution and renewal lookahead can be fixed
after the test degree. One positive native exponent still pays every
original source loss and deep-frame radius budget. -/

namespace Submission.Lib.K4NativePreparationNumerics

theorem exists_native_mesh_scale_exponent {κ₁ η gain sourceWidth reserve meshFactor lookahead : ℝ}
    (hκ₁ : 0 < κ₁) (hη : 0 < η) (hgain : 0 < gain)
    (hsource : 0 < sourceWidth) (hreserve : 0 < reserve)
    (hmesh : 0 ≤ meshFactor) (hlookahead : 0 ≤ lookahead) :
    ∃ ub : ℝ, 0 < ub ∧ ub ≤ η ∧ ub ≤ gain ∧
      (lookahead + 1) * ub ≤ κ₁ * sourceWidth ∧
      ((2 * meshFactor + 1) + 114688 * (meshFactor + 1) * sourceWidth) * ub ≤ reserve := by
  have hM : 0 < meshFactor + 1 := by linarith
  have hR : 0 < lookahead + 1 := by linarith
  obtain ⟨ub, hub, hubη, hubGain, _, hubReserve⟩ := exists_native_scale_exponent
    hκ₁ (lt_min hη (div_pos (mul_pos hκ₁ hsource) hR)) hgain hsource
    (div_pos hreserve hM)
  have hlook : ub * (lookahead + 1) ≤ κ₁ * sourceWidth :=
    (le_div_iff₀ hR).mp (hubη.trans (min_le_right _ _))
  have hscaled : (7 + 458752 * sourceWidth) * ub * (meshFactor + 1) ≤ reserve :=
    (le_div_iff₀ hM).mp hubReserve
  have hcoefficient : (2 * meshFactor + 1) + 114688 * (meshFactor + 1) * sourceWidth ≤
      (meshFactor + 1) * (7 + 458752 * sourceWidth) := by
    nlinarith [mul_nonneg hM.le hsource.le]
  refine ⟨ub, hub, hubη.trans (min_le_left _ _), hubGain, by nlinarith, ?_⟩
  exact (mul_le_mul_of_nonneg_right hcoefficient hub.le).trans (by nlinarith [hscaled])

theorem native_mesh_entropy_window {C windows sourceWidth meshFactor z : ℝ}
    (hmesh : 0 ≤ meshFactor) (hz : 0 < z)
    (hgap : ∀ u : ℝ, 0 < u → 2 * C * (4 * u + 4 * u) <
      windows * ((65536 * sourceWidth * u) * (1 / 128))) :
    2 * C * ((meshFactor + 1) * z + (meshFactor + 1) * z) <
      windows * ((16384 * (meshFactor + 1) * sourceWidth * z) * (1 / 128)) := by
  have hu : 0 < (meshFactor + 1) * z / 4 := by positivity
  convert hgap ((meshFactor + 1) * z / 4) hu using 1 <;> ring

theorem native_mesh_overlap_exponent {S sourceWidth meshFactor z : ℝ}
    (hS : 0 < S) (hz : 0 < z) (hmesh : 0 ≤ meshFactor)
    (hsource : sourceWidth ≤ S / (16777216 * (meshFactor + 1))) :
    4 * (16384 * (meshFactor + 1) * sourceWidth * z) < S * z / 64 := by
  have hden : 0 < 16777216 * (meshFactor + 1) := by positivity
  have h := (le_div_iff₀ hden).mp hsource
  have hzBound := mul_le_mul_of_nonneg_right h hz.le
  nlinarith [mul_pos hS hz]

theorem native_mesh_compatibility_budget {ub δ₀ L meshFactor : ℝ}
    (hub : 0 ≤ ub) (hL : 0 ≤ L) (hmesh : 3 ≤ meshFactor) (hδ : δ₀ ≤ ub / 800) :
    3 * (ub * L) ≤ meshFactor * (ub * L) ∧
      -(meshFactor + 1) * (ub * L) + 2 * δ₀ * L ≤ -meshFactor * (ub * L) := by
  have hubL := mul_nonneg hub hL
  have hδL := mul_le_mul_of_nonneg_right hδ hL
  exact ⟨mul_le_mul_of_nonneg_right hmesh hubL, by nlinarith⟩

theorem native_half_window_bounds {m C : ℕ} {sourceWidth : ℝ}
    (hm : 0 < m) (hC : 2 ≤ C) (hsource : 0 ≤ sourceWidth)
    (hClower : 2 * sourceWidth ≤ (C : ℝ) / m) :
    1 ≤ C / 2 ∧ C / 2 < C ∧ sourceWidth / 2 ≤ ((C / 2 : ℕ) : ℝ) / m ∧
      sourceWidth / 2 ≤ ((C - C / 2 : ℕ) : ℝ) / m := by
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hCthree : (C : ℝ) ≤ 3 * ((C / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show C ≤ 3 * (C / 2) by omega)
  have hCcompare : ((C / 2 : ℕ) : ℝ) ≤ ((C - C / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show C / 2 ≤ C - C / 2 by omega)
  have hlarge := (le_div_iff₀ hmpos).mp hClower
  have hhalf : sourceWidth / 2 ≤ ((C / 2 : ℕ) : ℝ) / m := by
    apply (le_div_iff₀ hmpos).mpr
    nlinarith [mul_nonneg hsource hmpos.le]
  exact ⟨by omega, by omega, hhalf,
    hhalf.trans (div_le_div_of_nonneg_right hCcompare hmpos.le)⟩

theorem native_mesh_sample_exponent_budget {sourceWidth ub reserve L meshFactor : ℝ}
    (hreserve : ((2 * meshFactor + 1) + 114688 * (meshFactor + 1) * sourceWidth) * ub ≤ reserve)
    (hL : 0 ≤ L) :
    2 * (meshFactor * (ub * L)) +
        7 * (16384 * (meshFactor + 1) * sourceWidth * (ub * L)) + ub * L ≤ reserve * L := by
  have h := mul_le_mul_of_nonneg_right hreserve hL
  nlinarith

theorem native_deep_mesh_exponent_budget {κ₁ sourceWidth ub δ₀ lookahead window L σ slack : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hub : 0 ≤ ub) (hL : 0 ≤ L)
    (hlook : (lookahead + 1) * ub ≤ κ₁ * sourceWidth)
    (hwindow : sourceWidth ≤ window) (hδ : δ₀ ≤ ub / 800)
    (hσ : σ ≤ ub * L / 32) (hslack : slack ≤ ub * L / 32) :
    lookahead * (ub * L) + 3 * σ + slack + 4 * δ₀ * L ≤ κ₁ * window * L := by
  have hlookL := mul_le_mul_of_nonneg_right hlook hL
  have hwindowL := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwindow hκ₁) hL
  have hδL := mul_le_mul_of_nonneg_right hδ hL
  have hubL := mul_nonneg hub hL
  nlinarith

end Submission.Lib.K4NativePreparationNumerics
