-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/BallContact.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.ConnectedExterior
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CutChambers

/-! The relative positions of two PL balls with a common boundary patch. -/

open Set Filter Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- Connected free parts suffice for the two PL balls to be nested or have
disjoint interiors, for a common boundary patch of any shape. -/
theorem ball_contact_cases {P Q : Set R3} (s r : AffineBasis (Fin 4) ℝ R3)
    (p : solid s ≃ₜ P) (hp : ChartFormulas p) (q : solid r ≃ₜ Q) (hq : ChartFormulas q)
    (pa : IsPreconnected (frontier P \ frontier Q)) (qa : IsPreconnected (frontier Q \ frontier P)) :
    (Disjoint (interior P) Q ∧ Disjoint (interior Q) P ∧ P ∩ Q = frontier P ∩ frontier Q) ∨
      P ⊆ Q ∨ Q ⊆ P := by
  obtain ⟨pc,pr,_,_⟩ := intrinsic_ball_boundary s p (solid_formulas_iff.mp hp)
  obtain ⟨qc,qr,_,_⟩ := intrinsic_ball_boundary r q (solid_formulas_iff.mp hq)
  apply disjoint_or_nested_of_union_frontier pc qc pr qr (connected_ball_interior s p).isPreconnected
    (connected_ball_interior r q).isPreconnected pa qa
  intro hf
  rcases side_of_preconnected (preconnected_ball_exterior s p hp) (pc.union qc).isClosed
      (fun x hx hm => hx (pc.isClosed.frontier_subset (hf hm).1)) with hin|hout
  · have he : P ∪ Q = univ := eq_univ_of_univ_subset fun x _ => by
      by_cases h : x ∈ P
      · exact Or.inl h
      · exact interior_subset (hin h)
    exact (noncompact_univ R3 (he ▸ pc.union qc)).elim
  · exact Or.inr fun x hx => by_contra fun hn => hout hn (Or.inr hx)

/-- On a sufficiently small neighborhood away from the rest of the two
boundaries, the whole exterior side of the first ball is on one side of the second. -/
private theorem local_contact {P Q : Set R3} (s : AffineBasis (Fin 4) ℝ R3)
    (p : solid s ≃ₜ P) (hp : ChartFormulas p) (qc : IsClosed Q) {x : R3} (hx : x ∈ frontier P)
    (hf : ∀ᶠ y in 𝓝 x, y ∈ frontier P ↔ y ∈ frontier Q) :
    ∃ V ∈ 𝓝 x, V ∩ Pᶜ ⊆ interior Q ∨ V ∩ Pᶜ ⊆ Qᶜ := by
  obtain ⟨pc,pr,hat,K,hK,hs⟩ := intrinsic_ball_boundary s p (solid_formulas_iff.mp hp)
  obtain ⟨T,hT⟩ := patch_of_planeGerm pr hx (frontier_planeGerm P K pr hat hK hs x hx)
  obtain ⟨V,hV,hsub,hconn⟩ := patch_exterior T hT hf
  exact ⟨V,hV,side_of_preconnected hconn qc fun y hy hfQ =>
    hy.2 (pc.isClosed.frontier_subset ((hsub hy.1).mpr hfQ))⟩

theorem contact_agreement {P Q : Set R3} (s : AffineBasis (Fin 4) ℝ R3)
    (p : solid s ≃ₜ P) (hp : ChartFormulas p) (qc : IsClosed Q) {x : R3}
    (hx : x ∈ frontier P) (hx' : x ∈ frontier Q) (hPQ : P ⊆ Q)
    (hf : ∀ᶠ y in 𝓝 x, y ∈ frontier P ↔ y ∈ frontier Q) : ∀ᶠ y in 𝓝 x, y ∈ P ↔ y ∈ Q := by
  obtain ⟨V,hV,h|h⟩ := local_contact s p hp qc hx hf
  · exfalso
    obtain ⟨y,hy,hn⟩ := mem_closure_iff_nhds.mp (frontier_eq_closure_inter_closure.subset hx').2 _ hV
    exact hn (interior_subset (h ⟨hy,fun h => hn (hPQ h)⟩))
  · filter_upwards [hV] with y hy
    exact ⟨fun h => hPQ h,fun hm => by_contra (fun hn => h ⟨hy,hn⟩ hm)⟩

theorem contact_union {P Q : Set R3} (s : AffineBasis (Fin 4) ℝ R3)
    (p : solid s ≃ₜ P) (hp : ChartFormulas p) (qr : closure (interior Q) = Q) {x : R3}
    (hx : x ∈ frontier P) (hx' : x ∈ frontier Q) (hdis : Disjoint (interior Q) P)
    (hf : ∀ᶠ y in 𝓝 x, y ∈ frontier P ↔ y ∈ frontier Q) : x ∈ interior (P ∪ Q) := by
  have qc : IsClosed Q := qr ▸ isClosed_closure
  obtain ⟨V,hV,h|h⟩ := local_contact s p hp qc hx hf
  · apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hV] with y hy
    exact or_iff_not_imp_left.mpr fun hn => interior_subset (h ⟨hy,hn⟩)
  · obtain ⟨y,hy,hin⟩ := mem_closure_iff_nhds.mp (qr.symm.subset (qc.frontier_subset hx')) _ hV
    exact (h ⟨hy,fun hh => disjoint_left.mp hdis hin hh⟩ (interior_subset hin)).elim

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
