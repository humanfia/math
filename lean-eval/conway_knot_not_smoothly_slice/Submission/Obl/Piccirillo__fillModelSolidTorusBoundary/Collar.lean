import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Coordinates

/-! Radial levels in the square product and the parametrization of its frontier. -/

noncomputable section
namespace Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

open Set Metric Topology Function LeanEval.KnotTheory Submission.Lib.PolyhedralTorus

def radial (p : unitInterval × Rim) : Square × Disk :=
  (p.2.1, ⟨(p.1 : ℝ) • p.2.2.val, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.property.1,
      mem_sphere_zero_iff_norm.mp p.2.2.property, mul_one]
    exact p.1.property.2)⟩)

theorem continuous_radial : Continuous radial := by
  unfold radial
  fun_prop

theorem norm_radial (p : unitInterval × Rim) : ‖(radial p).2.val‖ = (p.1 : ℝ) := by
  change ‖(p.1 : ℝ) • p.2.2.val‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.property.1,
    mem_sphere_zero_iff_norm.mp p.2.2.property, mul_one]

theorem radial_surjective : Surjective radial := by
  rintro ⟨a, w⟩
  by_cases h : w.val = 0
  · exact ⟨(0, a, a), Prod.ext rfl (Subtype.ext (by change (0 : ℝ) • a.val = w.val; simp [h]))⟩
  · let t : unitInterval := ⟨‖w.val‖, norm_nonneg _, mem_closedBall_zero_iff.mp w.property⟩
    let b : Square := ⟨‖w.val‖⁻¹ • w.val, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)])⟩
    exact ⟨(t,a,b), Prod.ext rfl (Subtype.ext (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _))⟩

def rimPoint (a : Rim) : tube := coordinates.symm (radial (1,a))

theorem rimPoint_frontier (a : Rim) : (rimPoint a).val ∈ frontier tube := by
  rw [frontier_tube]
  change depth (rimPoint a).val = 1
  rw [← coordinates_depth, rimPoint, Homeomorph.apply_symm_apply, norm_radial]
  rfl

theorem exists_rimPoint (x : tube) (hx : x.val ∈ frontier tube) : ∃ a, rimPoint a = x := by
  obtain ⟨⟨t,a⟩,ht⟩ := radial_surjective (coordinates x)
  have h : (t : ℝ) = 1 := by
    rw [← norm_radial (t,a), ht, coordinates_depth]
    simpa only [frontier_tube, mem_ofPred_eq] using hx
  have ht1 : t = 1 := Subtype.ext h
  exact ⟨a, coordinates.symm_apply_eq.mpr (ht1 ▸ ht)⟩

end Submission.Obl.Piccirillo__fillModelSolidTorusBoundary
