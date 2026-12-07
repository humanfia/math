-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SupportedTrace.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.MarkedPolygon
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceReduction

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology

/-- The source change needed for the normalized topological problem, with
only the scalar-parametrized diameter required to have finite affine pieces. -/
def PolygonalizesAxis : Prop :=
  ∀ (h : R3 ≃ₜ R3), PLAt h (axialPoint (-1)) → PLAt h (axialPoint 1) →
    ∃ w : R3 ≃ₜ R3, SupportedIn w (ball 0 1) ∧
      TraceFormulasOn (fun t : ℝ => h (w (axialPoint t))) (Icc (-1) 1)

/-- Ambient PL pole matching and the transverse regularization require no
further hypotheses once the source change polygonalizes the axis. -/
theorem marked_traces_of_polygonalization (straight : PolygonalizesAxis) : RealizesDiameterTraces := by
  intro h neg pos
  obtain ⟨w,support,poly⟩ := straight h neg pos
  let k := w.trans h
  let v := axialPoint 1
  have unit : ‖v‖ = 1 := by simp [v,axial_norm]
  have along (t : ℝ) : t • v = axialPoint t := by simp [v,axial_smul]
  have start : -v = axialPoint (-1) := by simpa only [neg_one_smul] using along (-1)
  have keep {x : R3} (norm : ‖x‖ = 1) (pl : PLAt h x) : PLAt k x :=
    pl.congr ((support.eq_near (show x ∉ ball 0 1 by simp [mem_ball,norm])).fun_comp h)
  have trace : TraceFormulasOn (fun t : ℝ => k (t • v)) (Icc (-1) 1) := by
    simpa only [along,k,Homeomorph.trans_apply] using poly
  obtain ⟨P,U,⟨F,forms⟩,agree,oU,left,right,ends⟩ := extend_marked_diameter v k unit
    (keep (norm_neg v ▸ unit) (start.symm ▸ neg)) (keep unit pos) trace
  refine ⟨w,P,support,⟨F,fun x _ => forms x⟩,?_,?_⟩
  · rintro _ ⟨hin,t,rfl⟩
    have small : |t| < 1 := by simpa only [mem_ball,dist_zero_right,axial_norm] using hin
    simpa only [along] using (agree t (abs_le.mp small.le)).symm
  · rintro _ ⟨closed,t,rfl⟩ out
    have top : |t| ≤ 1 := by simpa only [mem_closedBall,dist_zero_right,axial_norm] using closed
    have bot : 1 ≤ |t| := by simpa only [mem_ball,dist_zero_right,axial_norm,not_lt] using out
    have pole : axialPoint t ∈ U := by
      rcases (abs_eq zero_le_one).mp (le_antisymm top bot) with rfl | rfl
      · exact right
      · exact start ▸ left
    exact (ends.eventuallyEq_of_mem (oU.mem_nhds pole)).symm

theorem approximation_of_polygonalization (straight : PolygonalizesAxis)
    (a b : R3) (h : R3 ≃ₜ R3) (r s ε : ℝ) (hr : 0 < r) (hab : 4*r < dist a b)
    (hs : 0 < s) (hε : 0 < ε) (caps : FormulasOn h (ball a (2*r) ∪ ball b (2*r))) :
    ∃ p : R3 → R3, ContinuousOn p (cthickening s (segment ℝ a b)) ∧
      InjOn p (cthickening s (segment ℝ a b)) ∧
      EqOn p h (cthickening s (segment ℝ a b) ∩ (ball a r ∪ ball b r)) ∧
      (∀ x ∈ cthickening s (segment ℝ a b), dist (h.symm (p x)) x < ε) ∧
      ∃ w, 0 < w ∧ w ≤ s ∧ FormulasOn p (cthickening w (segment ℝ a b)) :=
  approximation_of_marked_traces (marked_traces_of_polygonalization straight) a b h r s ε hr hab hs hε caps

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
