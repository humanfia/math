import Submission.Obl.Surgery__cutTorusClutchingPeriod.ExteriorNormalization
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.MovingComparison
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.OrdinaryTraces
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.Integrability
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.Integrability

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.ExteriorChord

open Submission.Lib TetrahedronIntegral ClutchingCylinder Set MeasureTheory
open scoped ContDiff

noncomputable section

variable {p : SmoothLoop} (U : ChartForm p)

def UnitSupport : Prop := ∀ q ∈ square, ∀ x : E, 1 < ‖x‖ → U.displacement.shift (q,x) = 0

def squareCoordinates (h : UnitSupport U) : Panels.SquareCoordinates where
  position z := z.2 + U.displacement.shift z
  smooth := contDiff_snd.add U.displacement.smooth
  outside q hq x hx := by rw [h _ hq _ hx,add_zero]

def exteriorPosition (h : UnitSupport U) : Panels.ExteriorPosition where
  position z := z.2.2 + U.displacement.shift z.2 +
    z.1 • ((frozen p).shift z.2 - U.displacement.shift z.2)
  smooth := ((contDiff_snd.comp contDiff_snd).add (U.displacement.smooth.comp contDiff_snd)).add
    (contDiff_fst.smul (((frozen p).smooth.comp contDiff_snd).sub (U.displacement.smooth.comp contDiff_snd)))
  outside a q hq x hx := by
    simp [h _ hq _ hx,(frozen p).supported q hq x hx]

theorem position_chord (h : UnitSupport U) :
    (exteriorPosition U h).chord = fun z : PairFamily ↦ blend U.displacement (frozen p) z.1 z.2 := by
  funext z
  unfold Panels.ExteriorPosition.chord exteriorPosition blend chord
  dsimp only
  module

theorem local_traces : Panels.LocalAngularTraces p U.family Panels.constantAngular := by
  apply Panels.LocalAngularTraces.ofOrdinary
  · exact fun _ ha _ hq hr hu ↦ U.smooth_family ha hq hr hu
  · exact fun z ha hq hd ↦ symmetric_cylinder _ _ (U.symmetric _ hq hd) ha hq hd
  · exact fun _ _ ↦ U.collision_family
  · exact U.side_family (contDiff_const.prodMk contDiff_id) contDiff_snd U.bottom
      (fun _ ht ↦ ⟨⟨left_mem_Icc.mpr zero_le_one,ht⟩,Or.inl rfl⟩)
  · exact U.side_family (contDiff_const.prodMk contDiff_id) p.smooth_motion U.top
      (fun _ ht ↦ ⟨⟨right_mem_Icc.mpr zero_le_one,ht⟩,Or.inr (Or.inl rfl)⟩)
  · exact U.side_family (contDiff_id.prodMk contDiff_const) contDiff_snd U.left
      (fun _ ht ↦ ⟨⟨ht,left_mem_Icc.mpr zero_le_one⟩,Or.inr (Or.inr (Or.inl rfl))⟩)
  · exact U.side_family (contDiff_id.prodMk contDiff_const) contDiff_snd U.right
      (fun _ ht ↦ ⟨⟨ht,right_mem_Icc.mpr zero_le_one⟩,Or.inr (Or.inr (Or.inr rfl))⟩)

theorem ChartForm.integral_normalized (h : UnitSupport U) :
    U.normalized.integral = ∫ z in configurations, density U.form z := by
  obtain ⟨R,hR,hE⟩ := U.exterior
  let V := exteriorPosition U h
  have he : V.Exterior U.family Panels.constantAngular (farRadius U.displacement (frozen p) R) := by
    apply Panels.ExteriorPosition.exterior_of_ordinary
    intro z _ hq hd hf
    rw [show V.chord = _ from position_chord U h]
    exact exterior_cylinder U.displacement (frozen p) hE hq hd hf
  let raw : Panels.SquarePairForm := ⟨squareCoordinates U h,U.form,U.smooth,U.symmetric,U.exterior⟩
  exact Panels.integral_ends_equal_of_positions (local_traces U) (fun _ ↦ U.closed_family)
    (hR.trans (farRadius_gt _ _ _)) he (cylinder_start U.form U.displacement (frozen p)) U.finish
    raw.integrableOn_configurations (Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.integrableOn_configurations U.normalized)

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod.ExteriorChord
