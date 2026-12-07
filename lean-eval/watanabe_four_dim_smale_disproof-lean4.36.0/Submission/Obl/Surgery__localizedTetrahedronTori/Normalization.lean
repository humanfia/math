-- Adapted from LOT o069/x0162, 9ead201, Submission/Obl/Surgery__normalizeFramedTorusPeriod.lean.
import Mathlib
import Submission.Lib.FramedTorusCharts
import Submission.Lib.TetrahedronTorus
import Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Endpoint
import Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.ExteriorTrace
import Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.MarkForm

/-! Normalize the exterior position and the marked frame along a single
cylinder and compare its endpoint periods by the glued Stokes formula. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.Normalization

open Submission.Lib FramedTorusCharts TetrahedronTorus TetrahedronIntegral ClutchingCylinder
open Surgery__cutTorusClutchingPeriod.Panels Configuration__tetrahedronIntegralProduct.Comparison
open Configuration__existsClutchingPropagator (pull_eq_of_value)
open Set Function MeasureTheory
open scoped ContDiff

noncomputable section

def family (C : Chart) := original C + Exterior.form C + Mark.form C

theorem family_laws (C : Chart) : Laws C (family C) :=
  ((original_laws C).add (Exterior.laws C)).add (Mark.laws C)

theorem family_far (C : Chart) {z : Pairs} (hq : z.2.1 ∈ square) (hd : Good z)
    (hr : Exterior.farRadius C < max ‖z.2.2.1‖ ‖z.2.2.2‖) :
    pairForm (family C) z = ang (Exterior.full C) z := by
  rw [family,pair_add,Pi.add_apply,Exterior.ordinary C hq hd hr,Mark.far C hq hd ((Exterior.farRadius_gt C).trans hr),add_zero]

def cylinder (C : Chart) : Cylinder (family C) where
  frame := Mark.frame C
  smooth_frame := Mark.smooth_frameWith C (Mark.smooth_fullTime C)
  injective _ _ _ hq _ := (Mark.bijective_adjusted C _ hq _).1
  smooth := (family_laws C).smooth
  closed z ha hq hd := ((family_laws C).regular z ha hq hd).2
  symmetric := (family_laws C).symmetric
  collision z _ hq hu := by
    change pull CylinderExchange.collisionMap (family C) z = _
    simp only [family,pull_sum,Pi.add_apply,original_collision C hq hu,Exterior.collision C hu,Mark.collision_form C hu]
    abel
  position := Exterior.position C
  exterior := ⟨Exterior.farRadius C,by linarith [Exterior.farRadius_gt C],
    ExteriorPosition.exterior_of_ordinary (fun _ _ hq hd hr ↦ by rw [Exterior.position_chord]; exact family_far C hq hd hr)⟩

theorem final_chord (C : Chart) : Exterior.full C ∘ endMap 1 = exteriorChord C.clutch := by
  funext z
  change Exterior.old C (endMap 1 z) + (1:ℝ) • (Exterior.target C (endMap 1 z)-Exterior.old C (endMap 1 z)) = _
  rw [one_smul,add_sub_cancel]
  rfl

def normalized (C : Chart) : CutTorus where
  clutch := C.clutch
  periodic_clutch := C.periodic_clutch
  smooth_clutch := C.smooth_clutch
  frame := (Mark.frame C) ∘ Prod.mk 1
  smooth_frame := (Mark.smooth_frameWith C (Mark.smooth_fullTime C)).comp (contDiff_const.prodMk contDiff_id)
  periodic_frame s x t := Mark.frame_periodic C 1 s t x
  frame_bijective _ hq _ := Mark.bijective_adjusted C _ hq _
  marked := Mark.marked C
  frame_seam := Mark.frame_seam C 1
  collar := by
    obtain ⟨r,hr,h⟩ := Mark.collar C
    exact ⟨r,hr,h 1⟩
  form := endpoint (family C) 1
  periodic_form := (family_laws C).endPeriodic 1
  smooth := by
    obtain ⟨B,hB⟩ := (cylinder C).squareForm (Face.smooth_base 0 1) (Face.maps_base 0 (by simp))
    rw [endpoint,← hB]
    exact B.smooth
  closed _ := (family_laws C).endClosed (by simp)
  symmetric := by
    obtain ⟨B,hB⟩ := (cylinder C).squareForm (Face.smooth_base 0 1) (Face.maps_base 0 (by simp))
    rw [endpoint,← hB]
    exact B.symmetric
  collision _ := (cylinder C).endCollision (by simp)
  exterior := by
    refine ⟨Exterior.farRadius C,by linarith [Exterior.farRadius_gt C],?_⟩
    intro z hq hd hr
    rw [interior_sliced _ (Face.smooth_base 0 1) hd]
    change pull (endMap 1) _ z = _
    rw [pull_eq_of_value (endMap 1) (family_far C (z := endMap 1 z) hq hd hr),
      test_ang _ (f := endMap 1) ((differentiableAt_const _).prodMk differentiableAt_id) (Exterior.smooth_full C),final_chord]
  seam := (family_laws C).endSeam 1

theorem initial_period (C : Chart) : Face.integral (family C) 0 0 = C.period := by
  apply setIntegral_congr_fun TetrahedronLocalization.measurableSet_configurations
  intro z hz
  apply density_of_equal hz
  intro w _ hd
  rw [interior_sliced _ (Face.smooth_base 0 0) hd]
  change pull (endMap 0) (pairForm (family C)) w = _
  simp only [family,pair_add,pull_sum,Pi.add_apply,original_start C hd,Exterior.start C hd,Mark.start C hd,add_zero]

private theorem period_from_endpoint (T : CutTorus) (A : ThreeForm Polars)
    (he : T.form = endpoint A 1) : period T = Face.integral A 0 1 :=
  congrArg (fun form : ThreeForm PolarChart ↦ ∫ z in configurations, density form z) he

private theorem normalized_form (C : Chart) : (normalized C).form = endpoint (family C) 1 := rfl

private theorem normalized_clutch (C : Chart) : (normalized C).clutch = C.clutch := rfl

private theorem period_from_family {C : Chart} {A : ThreeForm Polars} (T : CutTorus)
    (hc : T.clutch = C.clutch) (he : T.form = endpoint A 1) (H : Cylinder A)
    (hg : Glues A (fun t ↦ C.clutch t)) (hi : Face.integral A 0 0 = C.period) :
    period T = C.period := by
  have hg' : Glues A (fun t ↦ T.clutch t) := by
    rw [hc]
    exact hg
  exact (period_from_endpoint T A he).trans ((H.integral_eq T hg').trans hi)

end
end Submission.Obl.Surgery__localizedTetrahedronTori.Normalization

theorem Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.normalizeFramedTorusPeriod : ∀ C : Submission.Lib.FramedTorusCharts.Chart, ∃ T : Submission.Lib.TetrahedronTorus.CutTorus, Submission.Lib.TetrahedronTorus.period T = Submission.Lib.FramedTorusCharts.Chart.period C := by
  intro C
  open Submission.Obl.Surgery__localizedTetrahedronTori.Normalization in
    exact ⟨normalized C, period_from_family (normalized C) (normalized_clutch C) (normalized_form C)
      (cylinder C) (family_laws C).glues (initial_period C)⟩
