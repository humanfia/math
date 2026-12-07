import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CriticalCell
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CoreReplacement
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.MissedCore
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.RetainedCore

open Set Filter LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open scoped Topology

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- The remaining surface after exchanging the disk at a surviving critical vertex.
The middle of the exchanged surface is a product and its wings lie at regular
heights of the original mesh. -/
def FillsExchangedSurfaces : Prop :=
  ∀ (s : AffineBasis (Fin 4) ℝ R3) (P : Set R3) (B : Mesh)
    (q : Frame) (v : R3) (r : ℝ) (m : CriticalModel P B q v r),
    IsClosed P → B.faces.Finite → B.space = frontier P → SurfaceTriangles B → Marked s B.space →
    v ∈ B.vertices → 0 < r → ∀ (S : Set R3) (h : CutHistory q B.space S), Marked s S →
    Disjoint (Prod.fst '' h.caps) (height q '' B.vertices) →
    (∀ x ∈ S, height q x ∈ Ioo (height q v - r) (height q v + r)) →
    ∀ l u : ℝ, height q v - r < l → l < height q v → height q v < u → u < height q v + r →
    Disjoint (Icc l u) (Prod.fst '' h.caps) →
    let C := solid m.core ∩ (height q) ⁻¹' Icc l u
    let W := exteriorChild P S C
    S ∩ C = frontier P ∩ C → Marked s W →
    Slab.ProductOn m.chart q (Ioo l u) (height q v) W → BoundsPLBall W

theorem cell_of_exchanged_surfaces (fill : FillsExchangedSurfaces)
    (t : Fin 4 → R3) (e : R3 ≃ₜ R3) (ht : AffineIndependent ℝ t)
    (hF : ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x ∈ frontier (solid t), ∃ L ∈ F, e x = L x) :
    ∃ d : solid t ≃ₜ (e '' solid t), HasAffineFormulas d (solid t) := by
  let s : AffineBasis (Fin 4) ℝ R3 := ⟨t, ht,
    ht.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩
  obtain ⟨F,hF⟩ := hF
  have solve (B : Mesh) (hb : B.faces.Finite) (he : B.space = frontier (e '' solid s))
      (hT : SurfaceTriangles B) (hm : Marked s B.space) :
      ∃ q : Frame, InjOn (height q) B.vertices ∧ ∃ r : R3 → ℝ,
        (∀ v ∈ B.vertices, 0 < r v) ∧ CriticalVertexFilling s B q r := by
    let P := e '' solid s
    have hD : IsCompact (solid s) := (finite_range s).isCompact_convexHull ℝ
    have hreg : closure (interior (solid s)) = solid s :=
      ((convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
        ⟨_,s.centroid_mem_interior_convexHull⟩).trans hD.isClosed.closure_eq
    have reg : closure (interior P) = P := by
      change closure (interior (e '' solid s)) = _
      rw [← e.image_interior, ← e.image_closure, hreg]
    let _ : ChartedSpace SlicePlane (frontier (solid s)) := (charted_tetrahedron_boundary s).some
    let _ : ChartedSpace SlicePlane B.space := hm.choose.chartedSpace
    have hat : Nonempty (ChartedSpace SlicePlane (frontier P)) :=
      ⟨(Homeomorph.setCongr he).chartedSpace⟩
    obtain ⟨q,hq,r,hr,models⟩ := prepare_critical_models (P := P) (hD.image e.continuous)
      reg B hb he hat (fun _ => univ) (fun _ _ => Filter.univ_mem)
    refine ⟨q,hq,r,hr,?_⟩
    intro S hs h hav v hv hit _ narrow _
    obtain ⟨m,_⟩ := models v hv
    let c := height q v
    let a := c - r v
    let b := c + r v
    have hc : c ∈ Ioo a b := ⟨sub_lt_self c (hr v hv),lt_add_of_pos_right c (hr v hv)⟩
    have fresh : c ∉ Prod.fst '' h.caps :=
      fun hh => disjoint_left.mp hav hh (mem_image_of_mem _ hv)
    have span (x : R3) (hx : x ∈ S) : height q x ∈ Ioo a b := by
      obtain ⟨h₁,h₂⟩ := abs_lt.mp (narrow x hx)
      change c - r v < height q x ∧ height q x < c + r v
      dsimp only [c]
      constructor <;> linarith
    obtain ⟨l,u,hal,hl,hu,hub,gap⟩ := h.gap hc fresh
    have sub : Icc l u ⊆ criticalInterval q v (r v) := Icc_subset_Icc hal.le hub.le
    obtain ⟨cases',product⟩ := m.classify he hv h hl hu sub gap
    rcases cases' with ⟨_,agree⟩ | ⟨_,miss⟩
    · let C := solid m.core ∩ (height q) ⁻¹' Icc l u
      obtain ⟨marked,undo⟩ := replace_halfspace_block s hs (m.clipped l u hl hu).some agree
      exact undo (fill s P B q v _ m (hD.image e.continuous).isClosed hb he hT hm hv (hr v hv) S h hs hav span
        l u hal hl hu hub gap agree marked product)
    · exact fill_missed_core hb hT hs q h hav span fresh hit
        ((finite_range m.core).isCompact_convexHull ℝ).isClosed miss m.chart m.affine
        m.leaves m.anchor m.core_product m.wall_product
  obtain ⟨d,_,hd⟩ := ambient_cell_of_critical s e F hF solve
  exact ⟨d,hd⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
