/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/SlopeFrameGeometry.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/SlopeFrameGeometry.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/SlopeFrameGeometry.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Lib.BR3Transport

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Submission.Lib.BR3Transport

/-- The unit complex frame corresponding to the bounded real slope chart. -/
noncomputable def slopeFrame (R : ℝ) : ℂ :=
  (‖Complex.mk 1 (-R)‖)⁻¹ • Complex.mk 1 (-R)

lemma slopeFrame_normalizer_ge_one (R : ℝ) : 1 ≤ ‖Complex.mk 1 (-R)‖ := by
  simpa only [abs_one] using Complex.abs_re_le_norm (Complex.mk 1 (-R))

lemma slopeFrame_norm (R : ℝ) : ‖slopeFrame R‖ = 1 := by
  have hs : 0 < ‖Complex.mk 1 (-R)‖ := zero_lt_one.trans_le (slopeFrame_normalizer_ge_one R)
  simp only [slopeFrame, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
  exact inv_mul_cancel₀ hs.ne'

def slopeFrameCenter (R X W : ℝ) : ℂ := Complex.mk X (W + R * X)

/-- A rectangle in the shear coordinates `(Re V, Im V - R Re V)` is
contained in a fixed enlargement of the corresponding unit-frame cap.
There is no change of particle coordinates or cap weight. -/
theorem slopeFrame_rectangle {R X W B A : ℝ} {v : ℂ}
    (hR : |R| ≤ 1) (hB : 0 ≤ B) (hA : 0 ≤ A) (hAB : A ≤ B)
    (hX : |v.re - X| ≤ B) (hW : |v.im - R * v.re - W| ≤ A) :
    InRectangle v (slopeFrameCenter R X W) (slopeFrame R) (4 * B) (4 * A) := by
  have hs : 0 < ‖Complex.mk 1 (-R)‖ := zero_lt_one.trans_le (slopeFrame_normalizer_ge_one R)
  have hsinv : (‖Complex.mk 1 (-R)‖)⁻¹ ≤ 1 := by
    simpa only [one_div, inv_one] using
      one_div_le_one_div_of_le zero_lt_one (slopeFrame_normalizer_ge_one R)
  have hrawim : |(v - slopeFrameCenter R X W).im| ≤ B + A := by
    change |v.im - (W + R * X)| ≤ B + A
    have heq : v.im - (W + R * X) = R * (v.re - X) + (v.im - R * v.re - W) := by ring
    rw [heq]
    calc
      _ ≤ |R * (v.re - X)| + |v.im - R * v.re - W| := abs_add_le _ _
      _ = |R| * |v.re - X| + |v.im - R * v.re - W| := by rw [abs_mul]
      _ ≤ 1 * B + A := add_le_add (mul_le_mul hR hX (abs_nonneg _) (by norm_num)) hW
      _ = _ := by ring
  have hrawre : |(v - slopeFrameCenter R X W).re| ≤ B := hX
  have hfre : |(slopeFrame R).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (slopeFrame_norm R)
  have hfim : |(slopeFrame R).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (slopeFrame_norm R)
  have hre := (rotated_rectangle_bounds hfre hfim hfim hrawre hrawim).1
  have him : ((v - slopeFrameCenter R X W) * slopeFrame R).im =
      (‖Complex.mk 1 (-R)‖)⁻¹ * (v.im - R * v.re - W) := by
    simp only [slopeFrame, slopeFrameCenter, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im]
    ring
  refine ⟨by linarith only [hre, hAB, hB], ?_⟩
  calc
    _ = (‖Complex.mk 1 (-R)‖)⁻¹ * |v.im - R * v.re - W| := by
      rw [him, abs_mul, abs_of_pos (inv_pos.mpr hs)]
    _ ≤ (‖Complex.mk 1 (-R)‖)⁻¹ * A := mul_le_mul_of_nonneg_left hW (inv_pos.mpr hs).le
    _ ≤ 1 * A := mul_le_mul_of_nonneg_right hsinv hA
    _ ≤ _ := by linarith only [hA]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
