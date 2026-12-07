import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RelativePair
import Submission.Lib.RelativeDiskApproximation
import Submission.Lib.TorusChartGluing

open Set Function Filter Topology Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs (HasEdgeTriangulation FixesBoundary Carries PLNear)
open Submission.Lib.RelativeDiskApproximation (Germ)

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MoveGraph

abbrev MarkedCore := ∀ (b : AffineBasis (Fin 4) ℝ R3) (A B : Set R3),
  A ⊆ interior (solid b) → B ⊆ interior (solid b) →
  Nonempty (Circle ≃ₜ A) → Nonempty (Circle ≃ₜ B) →
  HasEdgeTriangulation (solid b) A → HasEdgeTriangulation (solid b) B →
  ∀ h : solid b ≃ₜ solid b, FixesBoundary h → Carries h A B →
    ∃ k : solid b ≃ₜ solid b, FixesBoundary k ∧ Carries k A B ∧ PLNear k A

private theorem germs_of_PLNear {D A : Set R3} {k : D ≃ₜ D} (near : PLNear k A)
    (g : R3 ≃ₜ R3) (extend : ∀ x : D, g x = (k x).val) : ∀ x ∈ A, Germ g x := by
  classical
  obtain ⟨T,finite,inside,dom,per⟩ := near
  choose L matchL using fun i : finite.toFinset => per i.val (finite.mem_toFinset.mp i.property)
  intro x hx
  refine ⟨Finset.univ.image L,?_⟩
  filter_upwards [isOpen_interior.mem_nhds (inside hx)] with y hy
  obtain ⟨s,hs,yin⟩ := SimplicialComplex.mem_space_iff.mp (interior_subset hy)
  let i : finite.toFinset := ⟨s,finite.mem_toFinset.mpr hs⟩
  let p : D := ⟨y,interior_subset (dom (interior_subset hy))⟩
  exact ⟨L i,Finset.mem_image_of_mem L (Finset.mem_univ i),(extend p).trans (matchL i p yin)⟩

/-- Extend the marked core over a compact ambient region and retain its local
affine formulas along the polygon. The gluing also appears in o014/x0025,
MarkedPL.lean. -/
theorem marked_ambient (core : MarkedCore) (P Q : PLKnot) (h : R3 ≃ₜ R3)
    (K : Set R3) (hp : P.IsSimple) (hq : Q.IsSimple) (hc : IsCompact K)
    (off : EqOn h id Kᶜ) (map : h '' P.image = Q.image) :
    ∃ (g : R3 ≃ₜ R3) (D : Set R3), IsCompact D ∧ EqOn g id Dᶜ ∧
      (∀ x ∈ P.image, Germ g x) ∧ g '' P.image = Q.image := by
  obtain ⟨b,inc⟩ := exists_enclosing_tetrahedron
    (hc.union ((isCompact_polygon_image P).union (isCompact_polygon_image Q))).isBounded
  have pi : P.image ⊆ interior (solid b) := fun _ hx => inc (Or.inr (Or.inl hx))
  have qi : Q.image ⊆ interior (solid b) := fun _ hx => inc (Or.inr (Or.inr hx))
  have di : K ⊆ interior (solid b) := fun _ hx => inc (Or.inl hx)
  have compact : IsCompact (solid b) := (finite_range b).isCompact_convexHull ℝ
  obtain ⟨f,hf,carry⟩ := restrict_pair h off di map
  obtain ⟨k,hk,marks,near⟩ := core b P.image Q.image pi qi (circle_homeomorph_image P hp)
    (circle_homeomorph_image Q hq) (polygon_triangulation b P pi) (polygon_triangulation b Q qi)
    f hf carry
  obtain ⟨g,ext,fix⟩ := Submission.Lib.TorusChartGluing.extend_fixed_region compact.isClosed k hk
  refine ⟨g,_,compact,fix,germs_of_PLNear near g ext,?_⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    let p : solid b := ⟨x,interior_subset (pi hx)⟩
    rw [show g x = (k p).val from ext p]
    exact (marks p).mp hx
  · intro y hy
    let q : solid b := ⟨y,interior_subset (qi hy)⟩
    obtain e := k.apply_symm_apply q
    exact ⟨(k.symm q).val,(marks _).mpr (by rw [e]; exact hy),(ext _).trans (congrArg Subtype.val e)⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MoveGraph
