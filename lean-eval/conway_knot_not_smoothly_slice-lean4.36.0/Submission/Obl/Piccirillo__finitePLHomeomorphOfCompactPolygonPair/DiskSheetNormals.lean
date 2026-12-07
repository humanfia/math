import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskNormalField
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ConormalProjection
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SheetTangents

open Set Function Filter Metric Topology LeanEval.KnotTheory
open scoped ContDiff Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

/-- A disk given only by local smooth sheet charts has a global continuous
normal that is transverse to every chart, including along its rim. -/
theorem normal_of_disk_charts {d : ↥(closedBall (0:ℂ) 1) → R3} (cd : Continuous d)
    (inj : Injective d) (charts : ∀ x ∈ range d, ∃ D : DiskSheetChart (range d), x ∈ D.chart.source) :
    ∃ n : ↥(range d) → R3, Continuous n ∧
      ∀ (x : range d) (D : DiskSheetChart (range d)), x.val ∈ D.chart.source → D.form x (n x) ≠ 0 := by
  classical
  let e := (cd.isClosedEmbedding inj).isEmbedding.toHomeomorph
  choose D mem using fun x : range d => charts x x.2
  let P (x : range d) := conormalProjection ((D x).form x)
  have eq (x : range d) (G : DiskSheetChart (range d)) (hx : x.val ∈ G.chart.source) :
      P x = conormalProjection (G.form x) :=
    congrArg (fun Q : Submodule ℝ R3 => Qᗮ.starProjection) ((D x).common_kernel G (mem x) hx x.2)
  have nz (G : DiskSheetChart (range d)) {x} (hx : x ∈ G.chart.source) : G.form x ≠ 0 := by
    obtain ⟨v,hv⟩ := G.form_surjective hx 1
    intro h
    simp [h] at hv
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun x => by
    have dc := (D x).form_continuous.continuousAt ((D x).chart.open_source.mem_nhds (mem x))
    have q : ContinuousAt (fun y : range d => conormalProjection ((D x).form y)) x :=
      ((conormalProjection_continuousAt (nz _ (mem x))).comp dc).comp continuous_subtype_val.continuousAt
    apply q.congr_of_eventuallyEq
    filter_upwards [continuous_subtype_val.continuousAt (x := x)
      ((D x).chart.open_source.mem_nhds (mem x))] with y hy using eq y (D x) hy
  obtain ⟨v,cv,hv⟩ := continuous_disk_normal (P ∘ e) (cp.comp e.continuous)
    (fun z w => conormalProjection_idem _ w) (conormalProjection_nonzero (nz _ (mem _)))
  refine ⟨v ∘ e.symm,cv.comp e.symm.continuous,fun x G hx => ?_⟩
  obtain ⟨nv,fix⟩ := hv (e.symm x)
  simp only [comp_apply,e.apply_symm_apply,eq x G hx] at fix
  exact nonzero_on_conormal nv fix

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
