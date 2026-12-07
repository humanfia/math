-- Adapted from this LOT tree, o154/6b16d33 at 6b16d33, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/ExposedRectangle.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PlanarPolygonChart
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TreeTiles
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RectangleFrame

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TileExchange

open Set Filter Metric LeanEval.KnotTheory BallPlaneFrame
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

theorem Tile.body_closed (D : Tile) : IsClosed D.body := by
  have jc := jordan_curve_theorem D.jordan
  exact ((Metric.isCompact_of_isClosed_isBounded (isClosed_union_inside jc)
    (D.jordan.isCompact.isBounded.union jc.isBounded_inside)).image D.continuous_sheet).isClosed

/-- Realize the boundary of any polygonal planar tile in PL spatial
coordinates as a finite-affine image of the reference rectangle. -/
theorem Tile.polygonal_rectangle (D : Tile) (poly : _root_.Schoenflies.IsPolygonal D.curve)
    (chart : AffineCharts D.chart) :
    ∃ P : R3 ≃ₜ R3, AffineCharts P ∧ P '' modelRectangle = D.rim := by
  obtain ⟨j,cj,ij⟩ := polygonal_jordan_chart isJordanCurve_modelCurve isPolygonal_modelCurve D.jordan poly
  let A := SquareClock.rectangleFrame
  let F := A.toContinuousAffineEquiv.toHomeomorph
  have cF : AffineCharts F := ⟨Formulas.affine A.toAffineMap,Formulas.affine A.symm.toAffineMap⟩
  let E := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have cE : AffineCharts SquareClock.planeChart :=
    ⟨Formulas.affine E.toLinearEquiv.toLinearMap.toAffineMap,
      Formulas.affine E.symm.toLinearEquiv.toLinearMap.toAffineMap⟩
  let P := (F.symm.trans ((SquareClock.planeChart.trans j).prodCongr (Homeomorph.refl ℝ))).trans D.chart.symm
  have act (x : SquareClock.V) :
      P (SquareClock.sheet A x) = sheet D.chart (j (SquareClock.planeChart x)) := by
    change D.chart.symm (j (SquareClock.planeChart (A.symm (A (x,0))).1),(A.symm (A (x,0))).2) = _
    rw [A.symm_apply_apply]
    rfl
  have unit (x : SquareClock.V) : x ∈ SquareClock.Rim ↔ SquareClock.planeChart x ∈ modelCurve := by
    rw [mem_sphere_zero_iff_norm,SquareClock.square_norm]
    rfl
  have sq : SquareClock.planeChart '' SquareClock.Rim = modelCurve := by
    ext x
    exact ⟨fun ⟨z,hz,eq⟩ => eq ▸ (unit z).mp hz,fun hx =>
      ⟨SquareClock.planeChart.symm x,(unit _).mpr (by simpa using hx),SquareClock.planeChart.apply_symm_apply x⟩⟩
  refine ⟨P,(cF.symm.trans (cE.trans cj).prodId).trans chart.symm,?_⟩
  rw [← SquareClock.rectangle_rim,Tile.rim,← ij,← sq]
  simp only [image_image]
  exact image_congr (fun x _ => act x)

/-- Preserve a whole PL germ at a prescribed point while transporting the
root rim through a tree. Only the other closed tile bodies must avoid it. -/
theorem Assembly.rectangle_at_root {V : Type*} (A : Assembly V) {s : Set V}
    (fin : s.Finite) (tree : (A.graph.induce s).IsTree) (root : V) (hr : root ∈ s)
    (poly : _root_.Schoenflies.IsPolygonal (A.tile root).curve) (chart : AffineCharts (A.tile root).chart)
    (x : R3) (clear : ∀ i ∈ s, i ≠ root → x ∉ (A.tile i).body) :
    ∃ q : R3 ≃ₜ R3, q '' modelRectangle = A.rim s ∧ PLAt q (q.symm x) := by
  obtain ⟨P,cP,img⟩ := (A.tile root).polygonal_rectangle poly chart
  let B := ⋃ i ∈ s \ {root}, (A.tile i).body
  have cl : IsClosed B := (fin.subset sdiff_subset).isClosed_biUnion (fun i _ => (A.tile i).body_closed)
  have xb : x ∈ Bᶜ := by
    rintro h
    obtain ⟨i,hi,hit⟩ := mem_iUnion₂.mp h
    exact clear i hi.1 hi.2 hit
  obtain ⟨r,rpos,free⟩ := Metric.mem_nhds_iff.mp (cl.isOpen_compl.mem_nhds xb)
  let Q := closedBall x (r/2)
  have small : Q ⊆ ball x r := closedBall_subset_ball (by linarith)
  have nQ : Q ∈ 𝓝 x := closedBall_mem_nhds x (by linarith)
  obtain ⟨w,fix,rim⟩ := A.rim_from_root fin tree root hr (Q := Q) isClosed_closedBall (fun i hi ne =>
    Set.disjoint_left.mpr fun z hz zi => free (small hz) (mem_iUnion₂.mpr ⟨i,⟨hi,ne⟩,zi⟩))
  have wx : w.symm x = x := w.symm_apply_eq.mpr (fix (mem_of_mem_nhds nQ)).symm
  refine ⟨P.trans w,?_,?_⟩
  · change (w ∘ P) '' _ = _
    rw [image_comp,img,rim]
  · change PLAt (w ∘ P) (P.symm (w.symm x))
    rw [wx]
    have pull : Tendsto P (𝓝 (P.symm x)) (𝓝 x) := by simpa using P.continuous.tendsto (P.symm x)
    obtain ⟨F,hF⟩ := cP.forward
    refine ⟨F,?_⟩
    filter_upwards [pull.eventually nQ] with z hz
    simpa only [Function.comp_apply,fix hz,id_eq] using hF z

/-- At an exposed point lying on only one closed face, the rectangular
parametrization of the full rim can be chosen PL in a neighborhood. -/
theorem Assembly.rectangle_at_exposed_point {V : Type*} (A : Assembly V) {s : Set V}
    (fin : s.Finite) (tree : (A.graph.induce s).IsTree) (x : R3) (rim : x ∈ A.rim s)
    (unique : ∀ i ∈ s, ∀ j ∈ s, x ∈ (A.tile i).body → x ∈ (A.tile j).body → i = j)
    (poly : ∀ i ∈ s, _root_.Schoenflies.IsPolygonal (A.tile i).curve)
    (chart : ∀ i ∈ s, AffineCharts (A.tile i).chart) :
    ∃ q : R3 ≃ₜ R3, q '' modelRectangle = A.rim s ∧ PLAt q (q.symm x) := by
  obtain ⟨i,hi,hit⟩ := mem_iUnion₂.mp rim
  exact A.rectangle_at_root fin tree i hi (poly i hi) (chart i hi) x
    (fun j hj ne h => ne (unique j hj i hi h ((A.tile i).rim_subset hit.1)))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TileExchange
