-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/RegularDivision.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CappedSurface

/-! A regular innermost cut of any marked sphere and its two marked outputs. -/

open Set Geometry Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- An intrinsic forward-PL parametrization of a sphere in three-space. -/
def Marked (b : AffineBasis (Fin 4) ℝ R3) (S : Set R3) : Prop :=
  ∃ e : frontier (solid b) ≃ₜ S, ChartFormulas e

/-- A clean regular flat cut retains two closed disk faces of the original
sphere. Each face contains points away from the cutting plane. -/
structure FlatCut (q : Frame) (c : ℝ) (S : Set R3) where
  loop : PolygonalCircle
  division : DiskDivision S loop (level q c)
  clean : loop.closedRegion ∩ (level q c) ⁻¹' S = loop.carrier
  leaves : ∀ i, ∃ x ∈ division.side i, height q x ≠ c

namespace FlatCut

variable {q : Frame} {c : ℝ} {S : Set R3} (C : FlatCut q c S)

noncomputable def disk : Set R3 := level q c '' C.loop.closedRegion

noncomputable def child (i : Bool) : Set R3 := C.division.side i ∪ C.disk

theorem child_marked {b : AffineBasis (Fin 4) ℝ R3} (h : Marked b S) (i : Bool) :
    Marked b (C.child i) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := mark_flat_cap C.division C.clean i
  exact ⟨e.trans f,he.trans hf⟩

theorem sides (i : Bool) : C.division.side i ∪ C.division.side (!i) = S := by
  cases i
  · exact C.division.cover
  · exact (union_comm ..).trans C.division.cover

theorem common (i : Bool) (x : R3) (hx : x ∈ C.division.side i ∩ C.division.side (!i)) :
    height q x = c := by
  have hh : x ∈ C.division.side false ∩ C.division.side true := by
    cases i
    · exact hx
    · exact ⟨hx.2,hx.1⟩
  obtain ⟨z,_,rfl⟩ := C.division.overlap ▸ hh
  exact height_level q c z

theorem disk_height (x : R3) (hx : x ∈ C.disk) : height q x = c := by
  obtain ⟨z,_,rfl⟩ := hx
  exact height_level q c z

/-- At any other height the child contains a subfamily of the original slice. -/
theorem subcount (i : Bool) {t : ℝ} (ht : t ≠ c) {n : ℕ} (h : HasSectionCount q t S n) :
    ∃ m ≤ n, HasSectionCount q t (C.child i) m := by
  classical
  obtain ⟨ι,hι,F,hF,rfl⟩ := h
  rw [← C.sides i] at hF
  let D := C.division
  have hd : Disjoint ((level q t) ⁻¹' D.side i) ((level q t) ⁻¹' D.side (!i)) :=
    disjoint_left.mpr fun z h₁ h₂ => ht ((height_level q t z).symm.trans (C.common i _ ⟨h₁,h₂⟩))
  have hsmall := hF.on_side (D.compact_side i).isClosed (D.compact_side _).isClosed q t hd
  have heq : (level q t) ⁻¹' C.child i = (level q t) ⁻¹' D.side i :=
    Subset.antisymm (fun z hz => hz.elim id (fun h => False.elim <|
      ht ((height_level q t z).symm.trans (C.disk_height _ h)))) (fun _ h => Or.inl h)
  exact ⟨_,Finite.card_subtype_le _,_,inferInstance,_,heq.symm ▸ hsmall,rfl⟩

/-- Each child has fewer polygons on an open portion of the prescribed band. -/
theorem decreases (i : Bool) {n : ℕ} {N : Set ℝ} (hN : N ∈ 𝓝 c)
    (hband : ∀ᶠ t in 𝓝 c, HasSectionCount q t S n) :
    ∃ V : Set ℝ, IsOpen V ∧ V.Nonempty ∧ V ⊆ N ∧
      ∀ t ∈ V, ∃ m < n, HasSectionCount q t (C.child i) m := by
  let D := C.division
  obtain ⟨z,hz⟩ := C.loop.carrier_nonempty
  have hc : c ∈ height q '' D.side (!i) :=
    ⟨_,D.rim_subset _ (mem_image_of_mem _ hz),height_level q c z⟩
  rw [← C.sides i] at hband
  obtain ⟨V,δ,ho,hn,hδ,hs,hV⟩ := fewer_after_cut
    (D.compact_side i).isClosed (D.compact_side _).isClosed (D.connected_side _).isPreconnected
    (C.common i) hc (C.leaves _) hN hband
  exact ⟨V,ho,hn,hs,hV C.disk (fun x hx => by rw [C.disk_height x hx,sub_self,abs_zero]; exact hδ.le)⟩

end FlatCut

theorem regular_division {b : AffineBasis (Fin 4) ℝ R3} {B : Mesh} (hb : B.faces.Finite)
    (hT : SurfaceTriangles B) [ChartedSpace SlicePlane B.space]
    (e : frontier (solid b) ≃ₜ B.space) (ef : ChartFormulas e) (eg : ChartFormulas e.symm)
    {q : Frame} {c : ℝ} (hr : Regular B (height q) c) (hn : ((level q c) ⁻¹' B.space).Nonempty) :
    Nonempty (FlatCut q c B.space) := by
  classical
  obtain ⟨ι,hι,F,hd,hcov⟩ := regular_mesh_polygons B hb hT q c hr
  have hF : PolygonSection ((level q c) ⁻¹' B.space) F := ⟨hd,hcov⟩
  obtain ⟨z,hz⟩ := hn
  obtain ⟨j,_⟩ := mem_iUnion.mp (hcov ▸ hz)
  let _ : Nonempty ι := ⟨j⟩
  obtain ⟨i,hi,_⟩ := innermost_polygon F hd
  let J := F i
  have clean : J.closedRegion ∩ (level q c) ⁻¹' B.space = J.carrier := by
    apply Subset.antisymm
    · rintro y ⟨hy,hs⟩
      obtain ⟨k,hk⟩ := mem_iUnion.mp (hcov ▸ hs)
      by_cases he : k = i
      · subst k; exact hk
      · exact (disjoint_left.mp (hi k he) hy hk).elim
    · exact fun y hy => ⟨J.closedRegion_eq_union ▸ Or.inr hy,hF.subset i hy⟩
  obtain ⟨s,hs,_⟩ := SimplicialComplex.mem_space_iff.mp hz
  obtain ⟨v,hv⟩ := SimplicialComplex.nonempty_of_mem_faces hs
  have proper : ¬ B.space ⊆ level q c '' J.carrier := by
    intro h
    obtain ⟨w,_,he⟩ := h (SimplicialComplex.subset_space hs hv)
    exact hr v (vertex_of_face hs hv) (he ▸ height_level q c w)
  have linj : Function.Injective (level q c) := Function.HasLeftInverse.injective ⟨flatten q,flatten_level q c⟩
  obtain ⟨D⟩ := divide_marked_sphere b e ef eg J (level q c)
    (level q c).continuous_of_finiteDimensional.continuousOn linj.injOn (image_subset_iff.mpr (hF.subset i))
    proper {level q c} (fun x _ => ⟨_,by simp,rfl⟩)
  exact ⟨⟨J,D,clean,fun k => side_leaves_plane hF i (D.connected_side k) (D.side_subset k)
    (D.rim_subset k) (D.side_off_rim k)⟩⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
