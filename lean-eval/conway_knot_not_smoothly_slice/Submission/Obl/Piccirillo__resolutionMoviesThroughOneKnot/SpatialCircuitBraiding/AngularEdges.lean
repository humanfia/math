-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/AngularEdges.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/AngularEdges.lean.
import Submission.Lib.RelativeGraphBraiding
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.PolygonClock
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.TorusPages

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open LeanEval.KnotTheory Set Function AffineMap
open Submission.Lib.RelativeGraphBraiding
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
open TubeCoords
open scoped unitInterval

noncomputable section

theorem radius_longitude (z : ℂ) : (‖z‖ : ℂ) * (longitude z : ℂ) = z := by
  by_cases h : z = 0
  · simp [h]
  · have r : 0 < ‖z‖ := norm_pos_iff.mpr h
    let θ : Circle := ⟨z / (‖z‖:ℂ),mem_sphere_zero_iff_norm.mpr (by simp [h])⟩
    let w : ℂ := ⟨‖z‖-2,0⟩
    have val : 2+w.re = ‖z‖ := by dsimp [w]; ring
    have eq : (‖z‖:ℂ)*(θ:ℂ) = z := by
      change (‖z‖:ℂ)*(z/(‖z‖:ℂ)) = z
      field_simp [Complex.ofReal_ne_zero.mpr r.ne']
    have az := (tube_coordinates θ w (val ▸ r)).1
    rw [planar_tubePoint,val,eq] at az
    rwa [az]

theorem turn_on_pages {x y : R3} {s t : ℝ} (hs : phaseCircle s = longitude (planar x))
    (ht : phaseCircle t = longitude (planar y)) :
    turn (horizontal x) (horizontal y) = ‖planar x‖ * ‖planar y‖ * Real.sin (2*Real.pi*(t-s)) := by
  have coords (v : R3) (r : ℝ) (hr : phaseCircle r = longitude (planar v)) :
      (horizontal v).1 = ‖planar v‖ * Real.cos (2*Real.pi*r) ∧
      (horizontal v).2 = ‖planar v‖ * Real.sin (2*Real.pi*r) := by
    have eq := radius_longitude (planar v)
    rw [← hr,coe_phaseCircle] at eq
    constructor
    · change (planar v).re = ‖planar v‖ * (phase r).re
      simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
        congrArg Complex.re eq.symm
    · change (planar v).im = ‖planar v‖ * (phase r).im
      simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] using
        congrArg Complex.im eq.symm
  rw [turn_apply,(coords x s hs).1,(coords x s hs).2,(coords y t ht).1,(coords y t ht).2,
    mul_sub,Real.sin_sub]
  ring

theorem forward_off_axis {a b : R3} (h : ForwardEdge a b) {x : R3} (hx : x ∈ segment ℝ a b) : planar x ≠ 0 := by
  intro hz
  have zero : projection x = 0 := Prod.ext (congrArg Complex.re hz) (congrArg Complex.im hz)
  obtain ⟨t,ht,rfl⟩ := segment_eq_image_lineMap ℝ a b ▸ hx
  rw [projection.apply_lineMap] at zero
  have eq := turn_lineMap (projection a) (projection b) (0:ℝ) t
  rw [lineMap_apply_zero,zero,map_zero,sub_zero] at eq
  change 0 < turn (projection a) (projection b) at h
  obtain rfl := (mul_eq_zero.mp eq.symm).resolve_right h.ne'
  simp only [lineMap_apply_zero] at zero
  rw [zero,turn_swap,map_zero,neg_zero] at h
  exact (lt_irrefl 0) h

/-- A strictly positive determinant along an interval forces every continuous
angular lift to increase. -/
theorem strict_clock_of_positive_sine (θ : C(I,ℝ))
    (h : ∀ s t : I, s < t → 0 < Real.sin (2*Real.pi*(θ t - θ s))) : StrictMono θ := by
  intro s t st
  by_contra! le
  have ne : θ t ≠ θ s := fun e => by simpa [e] using h s t st
  have lt := lt_of_le_of_ne le ne
  let z := max (θ t) (θ s - 1/4)
  have lz : z < θ s := max_lt lt (by linarith)
  obtain ⟨u,hu,eq⟩ := intermediate_value_Icc' st.le θ.continuous.continuousOn
    (show z ∈ Icc (θ t) (θ s) from ⟨le_max_left ..,lz.le⟩)
  have su := lt_of_le_of_ne hu.1 (fun e => lz.ne (e ▸ eq).symm)
  have sign := h s u su
  rw [eq] at sign
  apply sign.not_gt
  apply Real.sin_neg_of_neg_of_neg_pi_lt
  · exact mul_neg_of_pos_of_neg Real.two_pi_pos (sub_neg.mpr lz)
  · have := le_max_right (θ t) (θ s-1/4)
    change -(Real.pi) < 2*Real.pi*(z-θ s)
    nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (show θ s-1/4 ≤ z from this)),Real.pi_pos]

/-- A single positive polygon edge carries a continuous strictly increasing
lift of its actual polar angle. No edge-length or page-size bound is needed. -/
theorem straight_angular_clock {a b : R3} (h : ForwardEdge a b) :
    ∃ θ : C(I,ℝ), StrictMono θ ∧ ∀ t : I, phaseCircle (θ t) = longitude (planar (lineMap a b (t:ℝ))) := by
  let γ : C(I,R3) := ⟨fun t => lineMap a b (t:ℝ),
    (lineMap a b : ℝ →ᵃ[ℝ] R3).continuous_of_finiteDimensional.comp continuous_subtype_val⟩
  let g : C(I,Circle) := ⟨fun t => longitude (planar (γ t)),continuous_iff_continuousAt.mpr (fun t =>
    (continuousAt_longitude (forward_off_axis h (lineMap_mem_segment ℝ _ _ t.property))).comp
      (f := fun t => planar (γ t)) (continuous_planar.comp γ.continuous).continuousAt)⟩
  obtain ⟨c,hc⟩ := phaseCircle_surjective (g 0)
  obtain ⟨θ,eq,_⟩ := covering_phaseCircle.exists_path_lifts g (c:ℝ) hc.symm
  have lift (t : I) : phaseCircle (θ t) = longitude (planar (γ t)) := congrFun eq t
  refine ⟨θ,strict_clock_of_positive_sine θ (fun s t st => ?_),lift⟩
  have det : 0 < turn (projection (γ s)) (projection (γ t)) := by
    change 0 < turn (projection (lineMap a b (s:ℝ))) (projection (lineMap a b (t:ℝ)))
    rw [projection.apply_lineMap,projection.apply_lineMap,turn_lineMap]
    exact mul_pos (sub_pos.mpr st) h
  change 0 < turn (horizontal (γ s)) (horizontal (γ t)) at det
  rw [turn_on_pages (lift s) (lift t)] at det
  exact pos_of_mul_pos_right det (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
