-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/TerminalFilling.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CutHistory
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.GuardHeights
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.UndoDiskCut
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.GenericHeight

/-! Reduction of the PL ball theorem to terminal pieces at a single original vertex. -/

open Set Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- A finite original mesh, retaining enough information about each previous cut
to recognize its terminal pieces intrinsically and reconstruct the parent filling. -/
theorem fill_from_one_vertex {b : AffineBasis (Fin 4) ℝ R3} (B : Mesh) (hb : B.faces.Finite)
    (q : Frame) (hq : InjOn (height q) B.vertices) (hm : Marked b B.space)
    (r : R3 → ℝ) (hr : ∀ v ∈ B.vertices, 0 < r v)
    (terminal : ∀ S : Set R3, Marked b S → ∀ h : CutHistory q B.space S,
      Disjoint (Prod.fst '' h.caps) (height q '' B.vertices) →
      (B.vertices ∩ (height q) ⁻¹' (height q '' S)).Subsingleton →
      (∀ v ∈ B.vertices, height q v ∈ height q '' S → ∀ x ∈ S, |height q x - height q v| < r v) →
      BoundsPLBall S) :
    BoundsPLBall B.space := by
  classical
  let E := height q '' B.vertices
  let H (S : Set R3) := {h : CutHistory q B.space S // Disjoint (Prod.fst '' h.caps) E}
  have hV : B.vertices.Finite := B.vertices_eq ▸ hb.biUnion (fun s _ => s.finite_toSet)
  let avoid (S : Set R3) (h : H S) := Prod.fst '' h.val.caps
  have keep (S : Set R3) (hs : Marked b S) (h : H S) (c : ℝ) (hc : c ∉ guardHeights q B.vertices r)
      (ha : c ∉ avoid S h) (C : FlatCut q c S) :
      (∀ i, Nonempty (H (C.child i))) ∧ ((∀ i, BoundsPLBall (C.child i)) → BoundsPLBall S) := by
    constructor
    · intro i
      refine ⟨⟨h.val.cut C ha i,disjoint_left.mpr (fun t ht he => ?_)⟩⟩
      rcases h.val.cut_heights C ha i ht with rfl|ht
      · exact hc (heights_subset_guards q B.vertices r he)
      · exact disjoint_left.mp h.2 ht he
    · intro fill
      obtain ⟨e,ef⟩ := hs
      exact undo_disk_cut b e ef q c C.loop C.division C.clean fill
  have done' (S : Set R3) (hs : Marked b S) (h : H S) (hsmall : (guardHeights q B.vertices r ∩ height q '' S).Subsingleton) :
      BoundsPLBall S := by
    apply terminal S hs h.val h.2
    · intro x hx y hy
      apply hq hx.1 hy.1
      exact hsmall ⟨heights_subset_guards q _ r (mem_image_of_mem _ hx.1),hx.2⟩
        ⟨heights_subset_guards q _ r (mem_image_of_mem _ hy.1),hy.2⟩
    · exact narrow_at_vertex hs.connected.isPreconnected hr hsmall
  have closedS : IsClosed B.space := by
    obtain ⟨e,_⟩ := hm
    let _ : CompactSpace (frontier (solid b)) := isCompact_iff_compactSpace.mp
      (((finite_range b).isCompact_convexHull ℝ).of_isClosed_subset isClosed_frontier
        ((finite_range b).isCompact_convexHull ℝ).isClosed.frontier_subset)
    exact (isCompact_iff_compactSpace.mpr e.compactSpace).isClosed
  let init := CutHistory.initial q B.space closedS
  have hinit : Disjoint (Prod.fst '' init.caps) E := by simp [init,CutHistory.initial]
  exact one_event_induction b q (guards_finite hV q r) H BoundsPLBall avoid
    (fun S h => h.val.finite_caps.image _) done' keep B.space hm ⟨init,hinit⟩

/-- To fill arbitrary marked spheres it is enough to fill a descendant whose whole
height range contains at most one vertex of the original generic triangulation. -/
theorem marked_ball_of_terminal (terminal : ∀ (b : AffineBasis (Fin 4) ℝ R3) (B : Mesh),
    B.faces.Finite → SurfaceTriangles B → Marked b B.space → ∀ q : Frame, InjOn (height q) B.vertices →
    ∃ r : R3 → ℝ, (∀ v ∈ B.vertices, 0 < r v) ∧ ∀ S : Set R3, Marked b S → ∀ h : CutHistory q B.space S,
        Disjoint (Prod.fst '' h.caps) (height q '' B.vertices) →
        (B.vertices ∩ (height q) ⁻¹' (height q '' S)).Subsingleton →
        (∀ v ∈ B.vertices, height q v ∈ height q '' S → ∀ x ∈ S, |height q x - height q v| < r v) →
        BoundsPLBall S) :
    ∀ (b : AffineBasis (Fin 4) ℝ R3) (S : Set R3), Marked b S → BoundsPLBall S := by
  intro b S hm
  obtain ⟨e,ef⟩ := hm
  obtain ⟨B,hb,hs,hT,_⟩ := marked_sphere_mesh b e ef
  subst S
  have hV : B.vertices.Finite := B.vertices_eq ▸ hb.biUnion (fun s _ => s.finite_toSet)
  obtain ⟨u,hu⟩ := separating_height hV
  let q : Frame := (u.trans Pyramid.pack.symm).toAffineEquiv
  have hq : InjOn (height q) B.vertices := hu
  obtain ⟨r,hr,h⟩ := terminal b B hb hT ⟨e,ef⟩ q hq
  exact fill_from_one_vertex B hb q hq ⟨e,ef⟩ r hr h

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
