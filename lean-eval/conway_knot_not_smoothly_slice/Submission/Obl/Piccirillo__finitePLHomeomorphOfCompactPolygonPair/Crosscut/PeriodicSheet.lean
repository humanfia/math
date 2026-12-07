-- Adapted from this LOT tree, root (x0440), 5ccee48a, Submission/Obl/Root/PeriodicSheet.lean.
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Brouwer

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.PeriodicSheet

open Set Metric Topology
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary (exists_fixed_point_closedBall)

/-- Brouwer on the whole vector space when the map takes its values in a compact image. -/
theorem fixed_of_compact_image {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace K] [CompactSpace K]
    (f : C(E,E)) (g : C(K,E)) (hg : ∀ x, f x ∈ range g) : ∃ x, f x = x := by
  let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn (e.continuous.comp g.continuous).continuousOn
  let R := max 1 B
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let read : C(V,E) := ⟨fun y => e.symm (R • y),by fun_prop⟩
  let normed : C(E,V) := ⟨fun x => R⁻¹ • e (f x),by fun_prop⟩
  have bound (x : E) : normed x ∈ closedBall 0 1 := by
    obtain ⟨k,hk⟩ := hg x
    rw [mem_closedBall_zero_iff]
    change ‖R⁻¹ • e (f x)‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),← div_eq_inv_mul]
    apply (div_le_one hR).mpr
    rw [← hk]
    exact (hB k (mem_univ _)).trans (le_max_right ..)
  let F : closedBall (0 : V) 1 → closedBall (0 : V) 1 := fun z =>
    ⟨normed (read z.val),bound _⟩
  obtain ⟨z,hz⟩ := exists_fixed_point_closedBall _ F
    ((normed.continuous.comp (read.continuous.comp continuous_subtype_val)).subtype_mk _)
  refine ⟨read z.val,?_⟩
  have eq := congrArg (fun q : closedBall (0 : V) 1 => read q.val) hz
  simpa only [F,read,normed,ContinuousMap.coe_mk,smul_smul,mul_inv_cancel₀ hR.ne',one_smul,
    e.symm_apply_apply] using eq

abbrev Plane := ℝ × ℝ

def clamp : C(ℝ,unitInterval) :=
  ⟨projIcc 0 1 zero_le_one,continuous_projIcc⟩

theorem clamp_fixed (t : unitInterval) (v : ℝ)
    (ht : (clamp (t.val+v)).val = t.val) (zero : t = 0 → 0 ≤ v) (one : t = 1 → v ≤ 0) :
    v = 0 := by
  change max 0 (min 1 (t.val+v)) = t.val at ht
  rcases le_total (t.val+v) 0 with lower | lower
  · have ht0 : t.val = 0 := by
      rw [max_eq_left (le_trans (min_le_right ..) lower)] at ht
      exact ht.symm
    have := zero (Subtype.ext ht0)
    linarith
  · rcases le_total 1 (t.val+v) with upper | upper
    · rw [min_eq_left upper,max_eq_right zero_le_one] at ht
      have := one (Subtype.ext ht.symm)
      linarith
    · rw [min_eq_right upper,max_eq_right lower] at ht
      linarith

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.PeriodicSheet
