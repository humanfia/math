-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/BallUnion.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.DiskExcision

open Set Topology Geometry LeanEval.KnotTheory Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus
open Submission.Lib.PolyhedralRegions Submission.Lib.AffineArrangement
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

/-- An intrinsic finitely affine ball parametrization gives a finite mesh of
the entire boundary and a surface atlas. The chart need only be defined on
the closed ball. -/
theorem intrinsic_ball_boundary (b : AffineBasis (Fin 4) ℝ R3) {E : Set R3} (p : solid b ≃ₜ E)
    (hp : HasAffineFormulas p (solid b)) :
    IsCompact E ∧ closure (interior E) = E ∧ Nonempty (ChartedSpace DiskPlane (frontier E)) ∧
      ∃ K : SimplicialComplex ℝ R3, K.faces.Finite ∧ K.space = frontier E := by
  classical
  let P := solid b
  have hc : IsCompact P := (finite_range b).isCompact_convexHull ℝ
  have hr : closure (interior P) = P := ((convex_convexHull ℝ (range b)).closure_interior_eq_closure_of_nonempty_interior
    ⟨_,b.centroid_mem_interior_convexHull⟩).trans hc.isClosed.closure_eq
  obtain ⟨hE,hEr⟩ := compact_regular_image p hc hr
  let e := onFrontier hc.isClosed hE.isClosed p
  let _ := (charted_tetrahedron_boundary b).some
  obtain ⟨f,⟨F,hF⟩,he⟩ := extend_chart_formulas p hp
  have hf : ContinuousOn f P := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp p.continuous).congr (fun x => (he x).symm))
  have hfront (x : frontier P) : f x.val = (e x).val := he ⟨x.val,hc.isClosed.frontier_subset x.2⟩
  have him : f '' frontier P = frontier E := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (hfront ⟨x,hx⟩).symm ▸ (e ⟨x,hx⟩).2
    · intro y hy
      obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
      exact ⟨x.val,x.2,(hfront x).trans (congrArg Subtype.val hx)⟩
  obtain ⟨_,M,_,_,_,hfin,hM,hface⟩ := triangulate_tetrahedron_trace_on b.ind
    (hf.mono hc.isClosed.frontier_subset) F (fun x _ => hF x)
  obtain ⟨G,hG⟩ := cuts_complex_image M hfin f hface
  rw [hM,him] at hG
  let A := ofForms G
  have hadapt := hG A (fun _ h => mem_ofForms h)
  obtain ⟨_,hboundary,_⟩ := triangulate_closed_region hE hadapt
  exact ⟨hE,hEr,⟨e.chartedSpace⟩,complex A (frontier E),faces_finite _ _,hboundary⟩

/-- Two intrinsic PL balls meeting exactly in a PL disk on their frontiers
form another intrinsic PL ball. Boundary values away from the join survive
from the first parametrization. -/
theorem join_balls_along_disk {E B : Set R3} (s t : AffineBasis (Fin 4) ℝ R3)
    (p : solid s ≃ₜ E) (q : solid t ≃ₜ B)
    (hp : HasAffineFormulas p (solid s)) (hq : HasAffineFormulas q (solid t))
    (b : AffineBasis (Fin 3) ℝ DiskPlane) (d : convexHull ℝ (range b) ≃ₜ (E ∩ B : Set R3))
    (hd : ChartFormulas d) (hE : E ∩ B ⊆ frontier E) (hB : E ∩ B ⊆ frontier B) :
    ∃ g : solid s ≃ₜ (E ∪ B : Set R3), HasAffineFormulas g (solid s) ∧
      ∀ x, (p x).val ∈ frontier E \ B → (g x).val = (p x).val := by
  obtain ⟨hc,hr,hm,M,hM,hfr⟩ := intrinsic_ball_boundary s p hp
  obtain ⟨e,⟨G,hG⟩,_,he⟩ := excise_along_disk hc hr M hM hfr hm t q hq b d hd hE hB
  obtain ⟨F,hF⟩ := hp
  obtain ⟨A,hA⟩ := (show ChartFormulas p from ⟨F,fun x => hF x x.2⟩).trans
    (show ChartFormulas e from ⟨G,fun x => hG x x.2⟩)
  exact ⟨p.trans e,⟨A,fun x _ => hA x⟩,fun x => he (p x)⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
