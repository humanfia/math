-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/DiskReplacement.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.PanelCut
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.VertexBands

open Set Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- Replace one disk of an embedded sphere by a second disk with the same
parametrized rim. A filling of the ball between the disks makes this reversible. -/
theorem replace_surface_disk (b : AffineBasis (Fin 4) ℝ R3) {S E C : Set R3}
    (m : Marked b S) (J : PolygonalCircle) (u : DiskPlane → R3)
    (B : DiskDivision (E ∪ C) J u) (hE : B.side false = E) (hC : B.side true = C)
    (inside : E ⊆ S) (contact : S ∩ C = u '' J.carrier) (hc : ContinuousOn u J.carrier)
    (hi : InjOn u J.carrier) (ball : BoundsPLBall (E ∪ C)) :
    Marked b ((S \ E) ∪ C) ∧ (BoundsPLBall ((S \ E) ∪ C) → BoundsPLBall S) := by
  let d := (B.chart true).trans (Homeomorph.setCongr hC)
  have df : ChartFormulas d := (B.forward true).trans
    (ChartFormulas.of_ambient Formulas.id (fun _ => rfl))
  have dg : ChartFormulas d.symm :=
    (ChartFormulas.of_ambient Formulas.id (fun _ => rfl) : ChartFormulas (Homeomorph.setCongr hC).symm).trans
      (B.backward true)
  have hp : ¬ S ⊆ u '' J.carrier := fun h => B.side_off_rim false (hE.subset.trans (inside.trans h))
  obtain ⟨D,marks,undo⟩ := marked_disk_surgery_on_rim b m J u d df dg (B.on_rim true) hc hi contact hp
  let F := E \ u '' J.carrier
  have hfree : IsConnected F ∧ closure F = E := by simpa only [F,hE] using B.free_side false
  have cov : F ⊆ D.side false ∪ D.side true := D.cover.symm ▸ (sdiff_subset.trans inside)
  have apart : F ∩ (D.side false ∩ D.side true) = ∅ := by
    rw [D.overlap]
    exact eq_empty_iff_forall_notMem.mpr fun _ h => h.1.2 h.2
  have sides := isPreconnected_iff_subset_of_disjoint_closed.mp hfree.1.isPreconnected _ _
    (D.compact_side false).isClosed (D.compact_side true).isClosed cov apart
  obtain ⟨i,hin⟩ : ∃ i, E ⊆ D.side i := by
    rcases sides with h|h
    · exact ⟨false,hfree.2 ▸ closure_minimal h (D.compact_side false).isClosed⟩
    · exact ⟨true,hfree.2 ▸ closure_minimal h (D.compact_side true).isClosed⟩
  have equal : E ∪ C = D.side i ∪ C := by
    obtain ⟨P,t,p,pf,fr⟩ := ball
    obtain ⟨cp,_,hat,_⟩ := intrinsic_ball_boundary t p (solid_formulas_iff.mp pf)
    let _ : ChartedSpace DiskPlane (E ∪ C : Set R3) := (fr ▸ hat).some
    let _ := (charted_tetrahedron_boundary b).some
    let _ : ChartedSpace DiskPlane (D.side i ∪ C : Set R3) := (marks i).choose.chartedSpace
    exact compact_surface_eq (fr ▸ cp.of_isClosed_subset isClosed_frontier cp.isClosed.frontier_subset)
      (hfree.1.nonempty.mono (sdiff_subset.trans subset_union_left))
      (marks i).connected.isPreconnected (union_subset_union_left C hin)
  have hside : D.side i = E := hin.antisymm' (fun x hx => by
    rcases equal.symm.subset (Or.inl hx) with he|he
    · exact he
    · exact hE.subset (B.rim_subset false (contact.subset ⟨D.side_subset i hx,he⟩)))
  have cov' : D.side i ∪ D.side (!i) = S := by cases i <;> simpa [union_comm] using D.cover
  have meet : D.side i ∩ D.side (!i) = u '' J.carrier := by cases i <;> simpa [inter_comm] using D.overlap
  have other : D.side (!i) ∪ C = (S \ E) ∪ C := by
    rw [← hside]
    ext x
    constructor
    · rintro (hx|hx)
      · by_cases h : x ∈ D.side i
        · exact Or.inr ((contact.symm.subset (meet.subset ⟨h,hx⟩)).2)
        · exact Or.inl ⟨D.side_subset _ hx,h⟩
      · exact Or.inr hx
    · rintro (⟨hx,hn⟩|hx)
      · exact Or.inl ((cov'.symm.subset hx).resolve_left hn)
      · exact Or.inr hx
  refine ⟨other ▸ marks (!i),fun fill => undo (fun j => ?_)⟩
  by_cases hj : j = i
  · exact hj ▸ equal ▸ ball
  · have hj' : j = !i := by cases j <;> cases i <;> simp_all
    exact hj' ▸ other.symm ▸ fill

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
