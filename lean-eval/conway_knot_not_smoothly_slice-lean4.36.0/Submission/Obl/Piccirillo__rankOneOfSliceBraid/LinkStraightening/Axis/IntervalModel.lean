-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/IntervalModel.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.ArcParameter
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.FixedControl
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.Polyline

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion

/-- A parametrized piecewise affine arc given only on a closed interval
has an ambient finite-affine model with that exact axial parametrization. -/
theorem interval_trace_model {l r : ℝ} (lr : l < r) (f : ℝ → R3)
    (cf : ContinuousOn f (Icc l r)) (poly : TraceFormulasOn f (Icc l r)) (inj : InjOn f (Icc l r)) :
    ∃ P : R3 ≃ₜ R3, AffineCharts P ∧ ∀ s ∈ Icc l r, P (axialPoint s) = f s := by
  let L := AffineMap.lineMap (k := ℝ) l r
  let clock (s : ℝ) := max l (min r (L s))
  have c : Continuous clock := continuous_const.max (continuous_const.min L.continuous_of_finiteDimensional)
  have F : Formulas clock := (Formulas.const l).max ((Formulas.const r).min (Formulas.affine L))
  have bound (s : ℝ) : clock s ∈ Icc l r := ⟨le_max_left ..,max_le lr.le (min_le_left ..)⟩
  have ell (s : ℝ) : L s = l+(r-l)*s := by simp [L,AffineMap.lineMap_apply_ring]; ring
  have on {s : ℝ} (hs : s ∈ unitInterval) : clock s = L s := by
    have pos := sub_nonneg.mpr lr.le
    have bs : L s ∈ Icc l r := by
      rw [ell]
      constructor <;> nlinarith [mul_nonneg pos hs.1,mul_nonneg pos (sub_nonneg.mpr hs.2)]
    exact (congrArg (max l) (min_eq_right bs.2)).trans (max_eq_right bs.1)
  have finite : Formulas (f ∘ clock) := poly.comp F bound
  have ne : axialPoint l ≠ axialPoint r := fun eq => lr.ne (congrArg (fun x : R3 => x 1) eq)
  have cont : Continuous (f ∘ clock) := continuousOn_univ.mp (cf.comp c.continuousOn (fun x _ => bound x))
  have iF : InjOn (f ∘ clock) unitInterval := by
    intro x hx y hy eq
    have e := inj (bound x) (bound y) eq
    rw [on hx,on hy] at e
    exact AffineMap.lineMap_injective _ lr.ne e
  obtain ⟨P,cP,act⟩ := extend_free_polygonal_arc _ _ ne (f ∘ clock) cont finite iF
  refine ⟨P,cP,fun s hs => ?_⟩
  let u := (s-l)/(r-l)
  have hu : u ∈ unitInterval := ⟨div_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr lr.le),
    (div_le_one (sub_pos.mpr lr)).mpr (by linarith [hs.2])⟩
  have val : L u = s := by rw [ell]; dsimp [u]; field_simp [sub_ne_zero.mpr lr.ne']; ring
  have param := axialAffine.apply_lineMap l r u
  rw [axialAffine_apply,axialAffine_apply,axialAffine_apply] at param
  change axialPoint (L u) = _ at param
  rw [val] at param
  rw [param,act u hu]
  exact congrArg f ((on hu).trans val)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
