import Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair.AffineSelection
import Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair.ArrangementCover
import Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair.BoxCover
import Submission.Lib.PolyhedralTorus

/-! A simplicial certificate for a continuous finite affine selection near a compact set. -/

namespace Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair

open Set LeanEval.KnotTheory Geometry CellTriangulation
open Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus

/-- Triangulate a neighborhood of the compact mark on which the homeomorphism
selects from finitely many affine formulas. -/
theorem plNear_of_affineFormulas {D A U : Set R3} (h : D ≃ₜ D) (hA : IsCompact A)
    (hU : IsOpen U) (hAU : A ⊆ U) (hUD : U ⊆ interior D) (hf : HasAffineFormulas h U) :
    PLNear h A := by
  classical
  obtain ⟨F, hF⟩ := hf
  obtain ⟨H, V, hopen, hin, hbox⟩ := compact_box_forms hA hU hAU
  let P := H ∪ comparisonForms F
  let T : Arrangement := {
    forms := P ∪ P.image Neg.neg
    neg_mem := by
      intro φ hφ
      rcases Finset.mem_union.mp hφ with h | h
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
      · obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp h
        simpa using Finset.mem_union_left (P.image Neg.neg) hψ }
  have htest {φ} (hφ : φ ∈ P) : φ ∈ T.forms := Finset.mem_union_left _ hφ
  have hc (x) (hx : x ∈ V) : Bornology.IsBounded (Dc T x) ∧ Dc T x ⊆ U := by
    obtain ⟨K, hK, hKU, hstay⟩ := hbox x hx
    have hs : Dc T x ⊆ K := fun y hy => hstay y fun φ hφ =>
      hy φ (htest (Finset.mem_union_left _ hφ))
    exact ⟨hK.isBounded.subset hs, hs.trans hKU⟩
  -- Keep the chains supported in a bounded closed cell based at a point of V.
  let K : SimplicialComplex ℝ R3 := {
    faces := {s | s.Nonempty ∧ IsChn T s ∧ ∃ x ∈ V, (s : Set R3) ⊆ Dc T x}
    isRelLowerSet_faces := fun s hs => ⟨hs.1, fun t hts hne =>
      ⟨hne, hs.2.1.mono hts, by
        obtain ⟨x, hx, hsub⟩ := hs.2.2
        exact ⟨x, hx, (Finset.coe_subset.mpr hts).trans hsub⟩⟩⟩
    indep := fun hs => chain_affineIndependent hs.2.1
    inter_subset_convexHull := fun hs ht => by
      rw [chain_hull_inter hs.2.1 ht.2.1, Finset.coe_inter] }
  have hV : V ⊆ K.space := by
    intro x hx
    obtain ⟨s, hs, hsc, hxs⟩ := cover T x (hc x hx).1
    exact SimplicialComplex.mem_space_iff.mpr
      ⟨s, ⟨convexHull_nonempty_iff.mp ⟨x, hxs⟩, hs, x, hx, hsc⟩, hxs⟩
  refine ⟨K, (finite_finsets_subset finite_B).subset (fun _ hs => hs.2.1.1),
    hin.trans (interior_maximal hV hopen), ?_, ?_⟩
  · intro y hy
    obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.mp hy
    obtain ⟨x, hx, hsc⟩ := hs.2.2
    exact hUD ((hc x hx).2 (convexHull_min hsc (Dc_convex x) hys))
  · intro s hs
    obtain ⟨x, hx, hsc⟩ := hs.2.2
    let f := Function.extend (Subtype.val : D → R3) (fun p => (h p).val) id
    have hfval (p : D) : f p.val = (h p).val := Subtype.val_injective.extend_apply ..
    have hcont : ContinuousOn f D := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp h.continuous).congr fun p => (hfval p).symm
    have hsub := (hc x hx).2
    have hsubD := (hsub.trans hUD).trans interior_subset
    obtain ⟨L, _, hL⟩ := selection_on_cell F (Dc_convex x) f (hcont.mono hsubD)
      (fun y hy => by
        obtain ⟨M, hM, hEq⟩ := hF ⟨y, hsubD hy⟩ (hsub hy)
        exact ⟨M, hM, (hfval ⟨y, hsubD hy⟩).trans hEq⟩)
      (self_mem_Dc x) (fun y hy φ hφ => hy φ (htest (Finset.mem_union_right _ hφ)))
    exact ⟨L, fun p hp => (hfval p).symm.trans (hL (convexHull_min hsc (Dc_convex x) hp))⟩

end Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair
