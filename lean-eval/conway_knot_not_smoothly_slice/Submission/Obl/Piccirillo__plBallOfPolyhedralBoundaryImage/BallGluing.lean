-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/BallGluing.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.BallChart
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Pasting

open LeanEval.KnotTheory Set
open Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

/-- Glue two unmarked PL balls by imposing compatible boundary parametrizations.
The two target pieces may have arbitrary shape. All overlap conditions concern
their frontiers, so the interior parametrizations can be chosen independently. -/
theorem glue_ball_split {s t : Fin 4 → R3} (hs : AffineIndependent ℝ s) (ht : AffineIndependent ℝ t)
    {P Q : Set R3} (p : solid s ≃ₜ P) (q : solid t ≃ₜ Q)
    (hp : HasAffineFormulas p (solid s)) (hq : HasAffineFormulas q (solid t))
    (u : frontier (solid s) ≃ₜ frontier P) (v : frontier (solid t) ≃ₜ frontier Q)
    (F G : Finset (R3 →ᵃ[ℝ] R3))
    (hu : ∀ x : frontier (solid s), ∃ L ∈ F, (u x).val = L x.val)
    (hv : ∀ x : frontier (solid t), ∃ L ∈ G, (v x).val = L x.val)
    (hsrc : solid s ∩ solid t ⊆ frontier (solid s) ∩ frontier (solid t))
    (htar : P ∩ Q ⊆ frontier P ∩ frontier Q)
    (hjoin : ∀ (x : frontier (solid s)) (y : frontier (solid t)),
      x.val = y.val ↔ (u x).val = (v y).val) :
    ∃ g : (solid s ∪ solid t : Set R3) ≃ₜ (P ∪ Q : Set R3),
      HasAffineFormulas g (solid s ∪ solid t) ∧
      (∀ (x : solid s) (hx : x.val ∈ frontier (solid s)),
        (g ⟨x.val, Or.inl x.2⟩).val = (u ⟨x.val,hx⟩).val) ∧
      (∀ (y : solid t) (hy : y.val ∈ frontier (solid t)),
        (g ⟨y.val, Or.inr y.2⟩).val = (v ⟨y.val,hy⟩).val) := by
  classical
  obtain ⟨a,ha,A,hA⟩ := mark_ball hs p hp u F hu
  obtain ⟨b,hb,B,hB⟩ := mark_ball ht q hq v G hv
  have hcross (x : solid s) (y : solid t) : x.val = y.val ↔ (a x).val = (b y).val := by
    constructor
    · intro he
      obtain ⟨hx,hy⟩ := hsrc (show x.val ∈ solid s ∩ solid t from ⟨x.2,he.symm ▸ y.2⟩)
      have hy' : y.val ∈ frontier (solid t) := he ▸ hy
      exact (ha x hx).trans (((hjoin ⟨_,hx⟩ ⟨_,hy'⟩).mp he).trans (hb y hy').symm)
    · intro he
      obtain ⟨hx,hy⟩ := htar (show (a x).val ∈ P ∩ Q from ⟨(a x).2, he.symm ▸ (b y).2⟩)
      have hx' : x.val ∈ frontier (solid s) := ⟨subset_closure x.2, fun hi => hx.2 (map_interior a x hi)⟩
      have hy' : y.val ∈ frontier (solid t) := ⟨subset_closure y.2, fun hi => hy.2 (he.symm ▸ map_interior b y hi)⟩
      exact (hjoin ⟨_,hx'⟩ ⟨_,hy'⟩).mpr ((ha x hx').symm.trans (he.trans (hb y hy')))
  obtain ⟨g,hga,hgb⟩ := paste_compact_charts ((finite_range s).isCompact_convexHull ℝ)
    ((finite_range t).isCompact_convexHull ℝ) a b hcross
  refine ⟨g, ⟨A ∪ B, ?_⟩, fun x hx => (hga x).trans (ha x hx), fun y hy => (hgb y).trans (hb y hy)⟩
  intro x _
  rcases x.2 with h | h
  · let z : solid s := ⟨x.val,h⟩
    obtain ⟨L,hL,he⟩ := hA z h
    exact ⟨L, Finset.mem_union_left _ hL, (hga z).trans he⟩
  · let z : solid t := ⟨x.val,h⟩
    obtain ⟨L,hL,he⟩ := hB z h
    exact ⟨L, Finset.mem_union_right _ hL, (hgb z).trans he⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
