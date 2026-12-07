import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Coordinates
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Brouwer

/-! Recognition of the frontier by a small inward deformation and the Brouwer
fixed point theorem on an interior ball. -/

noncomputable section
namespace Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

open Set Metric Topology Filter LeanEval.KnotTheory Submission.Lib.PolyhedralTorus

/-- A small perturbation of the parametrization of a full ball hits its center. -/
theorem hits_center (x : R3) {r : ℝ} (hr : 0 < r)
    (f : C(closedBall (0 : R3) 1, R3))
    (hf : ∀ p, dist (x + r • p.val) (f p) ≤ r) :
    ∃ p, f p = x := by
  let g : closedBall (0 : R3) 1 → closedBall (0 : R3) 1 := fun p =>
    ⟨r⁻¹ • (x + r • p.val - f p), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]
      exact hf p)⟩
  obtain ⟨p,hp⟩ := exists_fixed_point_closedBall 3 g (by unfold g; fun_prop)
  have h := congrArg (fun q : closedBall (0 : R3) 1 => r • q.val) hp
  change r • (r⁻¹ • _) = _ at h
  rw [smul_inv_smul₀ hr.ne'] at h
  exact ⟨p, (add_right_cancel ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))).symm⟩

private def shrinkFactor (t : ℝ) := (1 + |t|)⁻¹

private theorem shrinkFactor_pos (t : ℝ) : 0 < shrinkFactor t := by unfold shrinkFactor; positivity

private theorem shrinkFactor_le (t : ℝ) : shrinkFactor t ≤ 1 := by
  unfold shrinkFactor
  exact inv_le_one_of_one_le₀ (by linarith [abs_nonneg t])

private def shrinkDisk (t : ℝ) (w : Disk) : Disk :=
  ⟨shrinkFactor t • w.val, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (shrinkFactor_pos _)]
    exact (mul_le_of_le_one_right (shrinkFactor_pos t).le (mem_closedBall_zero_iff.mp w.property)).trans
      (shrinkFactor_le _))⟩

def shrink (t : ℝ) (x : tube) : tube :=
  coordinates.symm ((coordinates x).1, shrinkDisk t (coordinates x).2)

theorem continuous_shrink : Continuous (fun p : ℝ × tube => shrink p.1 p.2) := by
  have h := coordinates.continuous.comp (continuous_snd (X := ℝ))
  have ht : Continuous shrinkFactor := (continuous_const.add continuous_id.abs).inv₀
    (fun t : ℝ => (show 0 < 1 + |t| by positivity).ne')
  apply coordinates.symm.continuous.comp
  apply h.fst.prodMk
  apply Continuous.subtype_mk
  exact (ht.comp continuous_fst).smul (continuous_subtype_val.comp h.snd)

theorem shrink_zero (x : tube) : shrink 0 x = x := by
  apply coordinates.injective
  simp only [shrink, Homeomorph.apply_symm_apply]
  refine Prod.ext rfl (Subtype.ext ?_)
  change ((1 + |(0 : ℝ)|)⁻¹ : ℝ) • _ = _
  simp

theorem shrink_interior {t : ℝ} (ht : 0 < t) (x : tube) : (shrink t x).val ∈ interior tube := by
  apply interior_maximal
    (show {y | depth y < 1} ⊆ tube from fun _ hy => (show _ < (1 : ℝ) from hy).le)
    (isOpen_lt continuous_depth continuous_const)
  change depth (shrink t x).val < 1
  rw [← coordinates_depth, shrink, Homeomorph.apply_symm_apply]
  change ‖shrinkFactor t • (coordinates x).2.val‖ < 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (shrinkFactor_pos _)]
  apply lt_of_le_of_lt (mul_le_of_le_one_right (shrinkFactor_pos _).le
    (mem_closedBall_zero_iff.mp (coordinates x).2.property))
  unfold shrinkFactor
  exact inv_lt_one_of_one_lt₀ (by rw [abs_of_pos ht]; linarith)

/-- Every homeomorphism of the closed model preserves its ambient interior. -/
theorem maps_interior (u : tube ≃ₜ tube) (x : tube) (hx : x.val ∈ interior tube) :
    (u x).val ∈ interior tube := by
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let r := R/2
  have hr : 0 < r := half_pos hR
  let j : C(closedBall (0 : R3) 1,tube) := ⟨fun p => ⟨x.val + r • p.val, @hsub (x.val + r • p.val) (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp p.property)).trans_lt
      (half_lt_self hR))⟩, by fun_prop⟩
  let F : C(ℝ × closedBall (0 : R3) 1,R3) := ⟨fun p => (u.symm (shrink p.1 (u (j p.2)))).val, by
    have h : Continuous (fun p : ℝ × closedBall (0 : R3) 1 => (p.1, u (j p.2))) :=
      continuous_fst.prodMk (u.continuous.comp (j.continuous.comp continuous_snd))
    have h₂ := continuous_shrink.comp h
    have h₃ := u.symm.continuous.comp h₂
    exact continuous_subtype_val.comp h₃⟩
  have hn : ∀ᶠ t : ℝ in 𝓝 0, dist (F.curry 0) (F.curry t) < r :=
    (continuous_const.dist F.curry.continuous).continuousAt.eventually_lt_const (by simpa using hr)
  have hgt : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hclose⟩ := (hgt.and (hn.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨p, hp⟩ := hits_center x.val hr (F.curry t) (fun p => by
    have h := ((ContinuousMap.dist_lt_iff hr).mp hclose p).le
    change dist (u.symm (shrink 0 (u (j p)))).val _ ≤ r at h
    rw [shrink_zero, u.symm_apply_apply] at h
    exact h)
  have he : u.symm (shrink t (u (j p))) = x := Subtype.ext hp
  rw [← he, u.apply_symm_apply]
  exact shrink_interior ht _

theorem frontier_iff (u : tube ≃ₜ tube) (x : tube) :
    x.val ∈ frontier tube ↔ (u x).val ∈ frontier tube := by
  rw [closed_tube.frontier_eq]
  simp only [Set.mem_sdiff, x.property, (u x).property, true_and]
  exact not_congr ⟨maps_interior u x, fun h => by simpa using maps_interior u.symm (u x) h⟩

end Submission.Obl.Piccirillo__fillModelSolidTorusBoundary
