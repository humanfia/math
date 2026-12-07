-- Adapted from the same LOT tree, o003 session x0032, commit 02d593858f04.
-- Source: Submission/Obl/dsol_m_cw_comparison/Radial.lean.
import Mathlib
import Submission.Lib.CellAttachment

noncomputable section

open Topology TopologicalSpace Set Metric
open scoped unitInterval
open Submission.Lib.CellAttachment

namespace Submission.Obl.dsol_m_singular_cell_attachment_excision.Geometry

variable (n : ℕ) (r : ℝ) (hr : 0 < r)

/-- Expand the central radius-r disk to the unit disk and collapse its outer collar
radially onto the boundary. -/
def radialDiskClamp : C(disk n, disk n) where
  toFun x := ⟨(max r ‖x.1‖)⁻¹ • x.1, by
    have hm : 0 < max r ‖x.1‖ := hr.trans_le (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hm]
    simpa only [div_eq_inv_mul] using (div_le_one hm).mpr (le_max_right r ‖x.1‖)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_const.max continuous_subtype_val.norm).inv₀
      (fun x => ne_of_gt (hr.trans_le (le_max_left r ‖x.1‖)))).smul continuous_subtype_val

lemma radialDiskClamp_norm (x : disk n) :
    ‖(radialDiskClamp n r hr x).1‖ = ‖x.1‖ / max r ‖x.1‖ := by
  change ‖(max r ‖x.1‖)⁻¹ • x.1‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (hr.trans_le (le_max_left _ _)), div_eq_inv_mul]

lemma radialDiskClamp_boundary (hr₁ : r ≤ 1) (x : boundary n) :
    radialDiskClamp n r hr (boundaryInclusion n x) = boundaryInclusion n x := by
  apply Subtype.ext
  have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  change (max r ‖x.1‖)⁻¹ • x.1 = x.1
  rw [hx, max_eq_right hr₁, inv_one, one_smul]

lemma radialDiskClamp_mem_sphere (x : disk n) (hx : r ≤ ‖x.1‖) :
    (radialDiskClamp n r hr x).1 ∈ sphere (0 : Fin n → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm, radialDiskClamp_norm, max_eq_right hx]
  exact div_self (ne_of_gt (hr.trans_le hx))

/-- The radial clamp is homotopic to the identity through the unit disk. -/
def radialDiskHomotopy :
    ContinuousMap.Homotopy (ContinuousMap.id (disk n)) (radialDiskClamp n r hr) where
  toFun p := ⟨(1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • (radialDiskClamp n r hr p.2).1,
    (convex_closedBall (0 : Fin n → ℝ) 1) p.2.2 (radialDiskClamp n r hr p.2).2
      (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel 1 (p.1 : ℝ))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp ((radialDiskClamp n r hr).continuous.comp continuous_snd)))
  map_zero_left x := by
    apply Subtype.ext
    simp
  map_one_left x := by
    apply Subtype.ext
    simp

lemma radialDiskHomotopy_boundary (hr₁ : r ≤ 1) (t : I) (x : boundary n) :
    radialDiskHomotopy n r hr (t, boundaryInclusion n x) = boundaryInclusion n x := by
  apply Subtype.ext
  change (1 - (t : ℝ)) • x.1 + (t : ℝ) • (radialDiskClamp n r hr
    (boundaryInclusion n x)).1 = x.1
  rw [radialDiskClamp_boundary n r hr hr₁]
  change (1 - (t : ℝ)) • x.1 + (t : ℝ) • x.1 = x.1
  rw [← add_smul, sub_add_cancel, one_smul]

lemma radialDiskHomotopy_norm (t : I) (x : disk n) :
    ‖(radialDiskHomotopy n r hr (t, x)).1‖ =
      (1 - (t : ℝ)) * ‖x.1‖ + (t : ℝ) * ‖(radialDiskClamp n r hr x).1‖ := by
  change ‖(1 - (t : ℝ)) • x.1 + (t : ℝ) • ((max r ‖x.1‖)⁻¹ • x.1)‖ = _
  rw [smul_smul, ← add_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (sub_nonneg.mpr t.2.2)
      (mul_nonneg t.2.1 (inv_nonneg.mpr (hr.le.trans (le_max_left _ _))))),
    radialDiskClamp_norm, div_eq_inv_mul]
  ring

lemma radialDiskHomotopy_norm_le (hr₁ : r ≤ 1) (t : I) (x : disk n) :
    ‖x.1‖ ≤ ‖(radialDiskHomotopy n r hr (t, x)).1‖ := by
  have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
  have hm : 0 < max r ‖x.1‖ := hr.trans_le (le_max_left _ _)
  have hm₁ : max r ‖x.1‖ ≤ 1 := max_le hr₁ hx
  have hcl : ‖x.1‖ ≤ ‖(radialDiskClamp n r hr x).1‖ := by
    rw [radialDiskClamp_norm]
    exact (le_div_iff₀ hm).mpr (mul_le_of_le_one_right (norm_nonneg _) hm₁)
  rw [radialDiskHomotopy_norm]
  nlinarith [t.2.1, mul_nonneg t.2.1 (sub_nonneg.mpr hcl)]

end Submission.Obl.dsol_m_singular_cell_attachment_excision.Geometry
