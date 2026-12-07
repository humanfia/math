-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CoreHistory.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CoreExterior
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CutHistory
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TetrahedronCore

open Set Filter Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab (Space ProductOn)
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- A connected part of the original wall away from the cap planes either
survives entirely or disappears entirely. -/
theorem CutHistory.constant_on {q : Frame} {O S : Set R3} (h : CutHistory q O S)
    {A : Set R3} (ha : IsPreconnected A) (hin : A ⊆ O)
    (hf : ∀ x ∈ A, height q x ∉ Prod.fst '' h.caps) {x y : R3} (hx : x ∈ A) (hy : y ∈ A) :
    x ∈ S ↔ y ∈ S := by
  have hd (a : HorizontalDisk) (ha : a ∈ h.caps) : Disjoint A (a.face q) := by
    apply disjoint_left.mpr
    intro z hz hza
    exact hf z hz ⟨a,ha,(HorizontalDisk.height_on hza).symm⟩
  rcases h.on_connected ha hin hd with hall | hnone
  · exact iff_of_true (hall hx) (hall hy)
  · exact iff_of_false (disjoint_left.mp hnone hx) (disjoint_left.mp hnone hy)

/-- A cap-free connected interval preserves product coordinates for the
retained wall inside any marked subset of the original wall. -/
theorem CutHistory.product_on {q : Frame} {O S : Set R3} (h : CutHistory q O S)
    (G : Space ≃ₜ R3) (hz : ∀ p, height q (G p) = p.2) {I : Set ℝ} (hI : IsPreconnected I)
    {c : ℝ} (hc : c ∈ I) (hfix : ∀ v, G (v,c) = q.symm (v,c))
    (hfresh : Disjoint I (Prod.fst '' h.caps)) {X : Set R3}
    (hh : ProductOn G q I c (O ∩ X)) : ProductOn G q I c (S ∩ X) := by
  have fresh (v : ModelPlane) (t : ℝ) (ht : t ∈ I) :
      height q (G (v,t)) ∉ Prod.fst '' h.caps := (hz (v,t)).symm ▸ disjoint_left.mp hfresh ht
  have orig (v : ModelPlane) (t : ℝ) (ht : t ∈ I) (hs : G (v,t) ∈ S) : G (v,t) ∈ O :=
    h.wall_subset (h.at_fresh (fresh v t ht) hs rfl)
  intro v t ht
  by_cases hbase : q.symm (v,c) ∈ O ∩ X
  · let f (s : ℝ) := G (v,s)
    have hinc {u} (hu : u ∈ I) : f u ∈ O ∩ X := (hh v u hu).mpr hbase
    have he := h.constant_on (hI.image f (G.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
      (fun x ⟨s,hs,hx⟩ => hx ▸ (hinc hs).1) (fun x ⟨s,hs,hx⟩ => hx ▸ fresh v s hs)
      (mem_image_of_mem f ht) (mem_image_of_mem f hc)
    rw [← hfix]
    exact and_congr he (iff_of_true (hinc ht).2 (hinc hc).2)
  · have hno (u : ℝ) (hu : u ∈ I) : G (v,u) ∉ S ∩ X := fun hh' =>
      hbase ((hh v u hu).mp ⟨orig v u hu hh'.1,hh'.2⟩)
    rw [← hfix]
    exact iff_of_false (hno t ht) (hno c hc)

/-- Across a cap-free critical block containing the vertex, the descendant
inherits the complete original disk exactly when it contains the vertex. -/
theorem CutHistory.halfspace_block {q : Frame} {P S C : Set R3}
    (h : CutHistory q (frontier P) S) (m : Radial.HalfspaceBlock P C)
    (hf : ∀ x ∈ C, height q x ∉ Prod.fst '' h.caps)
    {p : R3} (hp : p ∈ frontier P ∩ C) :
    (p ∈ S → S ∩ C = frontier P ∩ C) ∧ (p ∉ S → Disjoint S C) := by
  have orig {x : R3} (hx : x ∈ S ∩ C) : x ∈ frontier P ∩ C :=
    ⟨h.wall_subset (h.at_fresh (hf _ hx.2) hx.1 rfl),hx.2⟩
  have test {x : R3} (hx : x ∈ frontier P ∩ C) : x ∈ S ↔ p ∈ S :=
    h.constant_on m.connected_surface.isPreconnected inter_subset_left (fun z hz => hf z hz.2) hx hp
  exact ⟨fun hmem => Subset.antisymm (fun _ => orig) (fun _ hx => ⟨(test hx).mpr hmem,hx.2⟩),
    fun hmiss => disjoint_left.mpr fun x hs hc => hmiss ((test (orig ⟨hs,hc⟩)).mp hs)⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
