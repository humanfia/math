import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.HalfSpaceCharts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.TerminalBoundary
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.OpenChart
import Submission.Lib.LiftedPolyhedra

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- Use an open ball inside each half-space chart to obtain a two-sided
parameterization of a full open cylinder centered at the given boundary point. -/
theorem side_charts_of_half_spaces {Y : Type*} [TopologicalSpace Y] {V : Set Y}
    (charts : Submission.Lib.LiftedPolyhedra.HasHalfSpaceCharts V) : HasSideCharts V := by
  intro x
  obtain ⟨e,L,c,nz,hx,law⟩ := charts x.val x.property
  obtain ⟨a,ha⟩ := split_linear_height (-L) (neg_ne_zero.mpr nz) (-c)
  let E := EuclideanSpace ℝ (Fin 2)
  let swap := (Homeomorph.prodComm ℝ E).trans
    (Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.prodCongr (Homeomorph.refl ℝ))
  let ch := e.transHomeomorph (a.trans swap)
  have height (z : Y) : (ch z).2 = L (e z) - c := by
    change (a (e z)).1 = _
    rw [ha]
    simp only [neg_apply]
    ring
  have center : (ch x.val).2 = 0 := by
    rw [height,(law _ hx).2.mp x.property,sub_self]
  obtain ⟨r,hr,ball⟩ := Metric.isOpen_iff.mp ch.open_target _ (ch.map_source hx)
  let b : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) := OpenPartialHomeomorph.univBall (ch x.val) r
  let d := b.trans ch.symm
  have universal : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have inTarget (q : ℂ × ℝ) : b q ∈ ch.target := by
    apply ball
    rw [← OpenPartialHomeomorph.univBall_target (ch x.val) hr]
    exact b.map_source (universal ▸ mem_univ q)
  have source : d.source = univ := by
    rw [show d.source = b.source ∩ b ⁻¹' ch.target from b.trans_source ch.symm]
    exact eq_univ_of_forall fun q => ⟨universal ▸ mem_univ q,inTarget q⟩
  have hd := d.isOpenEmbedding source
  have form (q : ℂ × ℝ) :
      (b q).2 = (r * (Real.sqrt (1 + ‖q‖ ^ 2))⁻¹) * q.2 := by
    dsimp only [b,OpenPartialHomeomorph.univBall]
    rw [dite_eq_left hr]
    change r * ((Real.sqrt (1 + ‖q‖ ^ 2))⁻¹ * q.2) + (ch x.val).2 = _
    rw [center]
    ring
  have pos (q : ℂ × ℝ) : 0 < r * (Real.sqrt (1 + ‖q‖ ^ 2))⁻¹ := by positivity
  have h (q : ℂ × ℝ) : L (e (d q)) - c = (r * (Real.sqrt (1 + ‖q‖ ^ 2))⁻¹) * q.2 := by
    rw [← height,show ch (d q) = b q from ch.right_inv (inTarget q),form]
  have inside (q : ℂ × ℝ) : d q ∈ e.source := ch.map_target (inTarget q)
  refine ⟨⟨d,hd.continuous⟩,hd,?_,?_,?_⟩
  · intro q
    change d q ∈ frontier V ↔ _
    rw [(law _ (inside q)).2,← sub_eq_zero,h,mul_eq_zero,or_iff_right (pos q).ne']
  · intro q
    change d q ∈ V ↔ _
    rw [(law _ (inside q)).1,← sub_nonneg,h,mul_nonneg_iff_of_pos_left (pos q)]
  · change ch.symm (b 0) = x.val
    rw [show b 0 = ch x.val from OpenPartialHomeomorph.univBall_apply_zero _ _]
    exact ch.left_inv hx

@[instance_reducible] private noncomputable def projectionChartedSpace {Y : Type*} [TopologicalSpace Y]
    {q : Y → R3} (hq : IsLocalHomeomorph q) : ChartedSpace R3 Y := by
  choose e src _ using hq
  exact ⟨range e,e,src,mem_range_self⟩

/-- A compact region with ambient half-space charts has a full open bicollar
in the covering ambient three-manifold. -/
theorem bicollar_of_half_spaces {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {q : Y → R3} (hq : IsLocalHomeomorph q) {V : Set Y} (compact : IsCompact V)
    (charts : Submission.Lib.LiftedPolyhedra.HasHalfSpaceCharts V) :
    ∃ c : C(frontier V × ℝ, Y), IsOpenEmbedding c ∧ ∀ x : frontier V, c (x,0) = x.val := by
  let := projectionChartedSpace hq
  exact bicollar_of_side_charts compact (side_charts_of_half_spaces charts)
    fun _ _ => Piccirillo__productTubeOfEdgeCircle.TubeModel.open_image

/-- At the top of a two-sheeted disk tower the compact region transfers
the section property to every connected component of its frontier. -/
theorem sections_of_half_space_boundary {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {q : Y → R3} (hq : IsLocalHomeomorph q) {V : Set Y} [PathConnectedSpace V]
    (compact : IsCompact V) (charts : Submission.Lib.LiftedPolyhedra.HasHalfSpaceCharts V)
    (sections : Submission.Lib.LiftedPolyhedra.DoubleCoverSections V) (x : frontier V) :
    Submission.Lib.LiftedPolyhedra.DoubleCoverSections (connectedComponent x) := by
  let := projectionChartedSpace hq
  exact boundary_component_sections compact (side_charts_of_half_spaces charts)
    (fun _ _ => Piccirillo__productTubeOfEdgeCircle.TubeModel.open_image) sections x

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
