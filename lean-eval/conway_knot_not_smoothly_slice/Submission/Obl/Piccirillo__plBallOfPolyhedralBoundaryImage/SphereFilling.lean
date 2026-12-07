-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/SphereFilling.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.BallUnion

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

/-- The embedded surface is the full frontier of an intrinsically PL solid ball. -/
def BoundsPLBall (S : Set R3) : Prop :=
  ∃ (P : Set R3) (b : AffineBasis (Fin 4) ℝ R3) (u : solid b ≃ₜ P), ChartFormulas u ∧ frontier P = S

theorem solid_formulas_iff {P Q : Set R3} {p : P ≃ₜ Q} : ChartFormulas p ↔ HasAffineFormulas p P :=
  ⟨fun ⟨F,hF⟩ => ⟨F,fun x _ => hF x⟩,fun ⟨F,hF⟩ => ⟨F,fun x => hF x x.2⟩⟩

/-- An intrinsic solid chart identifies the interiors, so the interior of its
target is connected even before choosing an ambient extension. -/
theorem connected_ball_interior {P : Set R3} (b : AffineBasis (Fin 4) ℝ R3) (p : solid b ≃ₜ P) :
    IsConnected (interior P) := by
  let C := interior (solid b)
  have hc : IsConnected C := ⟨⟨_,b.centroid_mem_interior_convexHull⟩,(convex_convexHull ℝ _).interior.isPreconnected⟩
  let i : C → solid b := Set.inclusion interior_subset
  let f (x : C) := (p (i x)).val
  have hf : Continuous f := continuous_subtype_val.comp (p.continuous.comp (continuous_inclusion _))
  have him : range f = interior P := by
    apply Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      exact map_interior p (i x) x.2
    · intro y hy
      let v : P := ⟨_,interior_subset hy⟩
      let z := p.symm v
      exact ⟨⟨z.val,map_interior p.symm v hy⟩,congrArg Subtype.val (p.apply_symm_apply v)⟩
  let _ := isConnected_iff_connectedSpace.mp hc
  exact him ▸ isConnected_range hf

/-- A compact body with nonempty interior and the frontier of a convex body
must fill that body. -/
theorem eq_convex_body {P K : Set R3} (hc : IsCompact P) (hn : (interior P).Nonempty)
    (hK : Convex ℝ K) (hk : IsClosed K) (hf : frontier P = frontier K) : P = K := by
  have hsub := compact_subset_convex_of_frontier hc hK (hf ▸ hk.frontier_subset)
  obtain ⟨x,hx⟩ := hn
  have hxK := interior_mono hsub hx
  have hU : interior K ⊆ interior P ∪ Pᶜ := by
    intro z hz
    by_cases h : z ∈ P
    · exact Or.inl ((mem_interior_iff_notMem_frontier h).mpr (fun hm => (hf ▸ hm).2 hz))
    · exact Or.inr h
  have hi := hK.interior.isPreconnected.subset_left_of_subset_union isOpen_interior
    hc.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hU
    (show (interior K ∩ interior P).Nonempty from ⟨x,hxK,hx⟩)
  have hr := (hK.closure_interior_eq_closure_of_nonempty_interior ⟨x,hxK⟩).trans hk.closure_eq
  exact hsub.antisymm (hr ▸ closure_minimal (hi.trans interior_subset) hc.isClosed)

/-- Filling the marked boundary as an abstract PL ball with the specified
embedded frontier is enough for the marked cell-filling obligation. -/
theorem mark_bounded_frontier {t : Fin 4 → R3} (ht : AffineIndependent ℝ t) (h : R3 ≃ₜ R3)
    (F : Finset (R3 →ᵃ[ℝ] R3)) (hF : ∀ x ∈ frontier (solid t), ∃ L ∈ F, h x = L x)
    (hf : BoundsPLBall (h '' frontier (solid t))) :
    ∃ d : solid t ≃ₜ (h '' solid t),
      (∀ x : solid t, x.val ∈ frontier (solid t) → (d x).val = h x) ∧ HasAffineFormulas d (solid t) := by
  let b : AffineBasis (Fin 4) ℝ R3 := ⟨t,ht,ht.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩
  obtain ⟨P,s,p,hp,hfront⟩ := hf
  obtain ⟨pc,_,_,_⟩ := intrinsic_ball_boundary s p (solid_formulas_iff.mp hp)
  have hfr : frontier (h.symm '' P) = frontier (solid t) := by
    rw [← h.symm.image_frontier,hfront,image_image]
    simp
  have he := eq_convex_body (pc.image h.symm.continuous)
    ((h.symm.image_interior P) ▸ (connected_ball_interior s p).nonempty.image h.symm)
    (convex_convexHull ℝ (range t)) ((finite_range t).isCompact_convexHull ℝ).isClosed hfr
  change h.symm '' P = solid t at he
  have hP : P = h '' solid t := by rw [← he,image_image]; simp
  obtain ⟨g,hg⟩ := change_ball_model b s
  let j := Homeomorph.setCongr hP
  have hj : ChartFormulas j := .of_ambient Formulas.id (fun _ => rfl)
  let e := (g.trans p).trans j
  exact fill_of_unparameterized_ball t h ht ⟨F,hF⟩ e (solid_formulas_iff.mp ((hg.trans hp).trans hj))

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
