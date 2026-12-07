import Submission.Obl.Surgery__cutTorusClutchingPeriod.CoverFilling
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelCollision
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelEnds
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RadialPeriod
import Submission.Obl.Surgery__cutTorusClutchingPeriod.SpokeSquare

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod

open Submission.Lib TetrahedronTorus TetrahedronIntegral Set
open scoped ContDiff

noncomputable section

namespace DiskAssembly

open Panels

variable {T : CutTorus} (H : CutCap.Filling T)

theorem center_trace : SideTrace (CutPanels.form H) (fun t ↦ (0,t)) Prod.snd := by
  intro z ht hd
  let S := Spoke.sideInsert 0
  have he := (PanelEnds.center H).self_of_nhds.2 (S z) rfl ht hd
  exact (pull_eq_at S he).trans (Submission.Obl.Configuration__existsClutchingPropagator.pull_compose _
    ((Spoke.smooth_sideInsert 0).differentiable (by simp) _) (PanelExterior.smooth_chord.differentiable (by simp) _))

theorem rim_trace : SideTrace (CutPanels.form H) (fun t ↦ (1,t)) (fun z ↦ T.clutch z.1 z.2) := by
  intro z ht hd
  let S := Spoke.sideInsert 1
  let C (w : PairChart) := T.clutch w.1.2 w.2.2 - T.clutch w.1.2 w.2.1
  have hc : ContDiff ℝ ∞ C := (T.smooth_clutch.comp ((contDiff_snd.comp contDiff_fst).prodMk
    (contDiff_snd.comp contDiff_snd))).sub (T.smooth_clutch.comp
    ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)))
  have he := (PanelEnds.rim H).self_of_nhds.2 (S z) rfl ht hd
  exact (pull_eq_at S he).trans (Submission.Obl.Configuration__existsClutchingPropagator.pull_compose _
    ((Spoke.smooth_sideInsert 1).differentiable (by simp) _) (hc.differentiable (by simp) _))

def cylinder : RadialCylinder T where
  frame := PanelFrames.frame H
  smooth_frame := PanelFrames.smooth H
  periodic_frame := PanelFrames.periodic H
  invertible := fun _ hq _ ↦ PanelFrames.invertible H hq.2
  center_frame := fun t _ x ↦ (PanelEnds.center H).self_of_nhds.1 t x
  rim_frame := fun t _ x ↦ (PanelEnds.rim H).self_of_nhds.1 t x
  collar := PanelFrames.collar H
  coord := PanelExterior.position T
  smooth_coord := PanelExterior.smooth_position T
  periodic_coord := fun s x t ↦ by simp [PanelExterior.position,T.periodic_clutch t]
  center_coord := fun t _ x ↦ by norm_num [PanelExterior.position,CutPanels.middleClock]
  rim_coord := fun t _ x ↦ by
    change x + Real.smoothTransition (9*1-4) • (T.clutch t x-x) = T.clutch t x
    rw [Real.smoothTransition.one_of_one_le (by norm_num),one_smul]
    abel
  coord_fixed := ⟨1,fun _ hq _ hx ↦ PanelExterior.position_fixed T hq hx⟩
  form := CutPanels.form H
  periodic_form := fun s x r u t ↦ by
    simpa [CutCap.periodVector] using PanelRegularity.periodic H ((s,t),x,r,u)
  smooth := (RadialPeriod.squareForm H).smooth
  closed := fun _ ↦ PanelRegularity.closed H
  symmetric := PanelExterior.symmetric H
  collision := PanelCollision.collision H
  exterior := (RadialPeriod.squareForm H).exterior
  center := center_trace H
  rim := rim_trace H

theorem supported (q : Base) (_hq : q ∈ square) (x : E) (hx : 1 < ‖x‖) :
    (Spoke.chartForm (cylinder H)).displacement.shift (q,x) = 0 := by
  obtain ⟨r,hr,hf⟩ := Spoke.fiber_fixed T
  obtain ⟨b,hv⟩ := Spoke.exists_valid q
  change Spoke.gluedValue (cylinder H).coord (q,Spoke.fiber T x) - x = 0
  rw [hf _ (hr.trans hx),Spoke.coord_eq _ hv]
  exact sub_eq_zero.mpr (PanelExterior.position_fixed T (Spoke.panel_mem ..) hx)

theorem square_period : (∫ z in configurations, density (Spoke.chartForm (cylinder H)).form z) = period T :=
  (Spoke.chart_integral (cylinder H)).trans (RadialPeriod.period_eq H)

end DiskAssembly
end
end Submission.Obl.Surgery__cutTorusClutchingPeriod
