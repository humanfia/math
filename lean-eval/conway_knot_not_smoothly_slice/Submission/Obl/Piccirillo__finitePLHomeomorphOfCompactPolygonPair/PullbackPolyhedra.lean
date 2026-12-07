import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolyhedralDefiningSets
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.FiniteChanges

open Set Function Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions Submission.Lib.AffineArrangement Submission.Lib.PolygonalMoves

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- Pull back a closed finite polyhedral set through a continuous map with
finitely many affine formulas. Each of its finitely many closed affine
half-space tests pulls back to a finite union of closed polyhedral cells. -/
theorem cut_preimage_of_formulas {f : R3 → R3} (cf : Continuous f)
    (ff : AffineFormulasOn f univ) {S : Set R3} (cuts : HasCutPlanes S) :
    HasCutPlanes (f ⁻¹' S) := by
  obtain ⟨F,fc⟩ := cuts
  let T := ofForms F
  have cells : IsUnionOfCells T S := fc T (fun _ => mem_ofForms)
  let D (L : T.forms) := {x | 0 ≤ L.val (f x)}
  obtain ⟨G,gc⟩ := HasCutPlanes.finite_family D (fun L =>
    cuts_of_nonnegative_selector (L.val.continuous_of_finiteDimensional.comp cf)
      ((AffineFormulasOn.single L.val univ).comp ff (mapsTo_univ ..)))
  refine ⟨G,fun A sub x hx y hy => cells (f x) hx ?_⟩
  intro L hL pos
  exact gc A sub ⟨L,hL⟩ x pos hy

/-- Retriangulate a finite simplicial pair after an ambient finite PL
map. The same arrangement retains every face of the second new complex
as a face of the first. -/
theorem triangulate_polyhedral_pullback (T R : SimplicialComplex ℝ R3) (ft : T.faces.Finite)
    (fr : R.faces.Finite) (incl : R.space ⊆ T.space) (g : R3 ≃ₜ R3) (pl : FinitePL g) :
    ∃ A B : SimplicialComplex ℝ R3, A.faces.Finite ∧ B.faces.Finite ∧ B ≤ A ∧
      A.space = g ⁻¹' T.space ∧ B.space = g ⁻¹' R.space := by
  classical
  obtain ⟨_,F,forms⟩ := (finitePL_iff_formulas g).mp pl
  have ff : AffineFormulasOn g univ := ⟨F,fun x _ => forms x⟩
  obtain ⟨U,uf⟩ := cut_preimage_of_formulas g.continuous ff (cuts_complex T ft)
  obtain ⟨V,vf⟩ := cut_preimage_of_formulas g.continuous ff (cuts_complex R fr)
  let A := ofForms (U ∪ V)
  have ct (D : SimplicialComplex ℝ R3) (hd : D.faces.Finite) : IsCompact D.space := by
    rw [SimplicialComplex.space]
    exact hd.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  refine ⟨complex A (g ⁻¹' T.space),complex A (g ⁻¹' R.space),faces_finite ..,faces_finite ..,
    fun s hs => ?_,space_eq_of_cells (g.isCompact_preimage.mpr (ct T ft)).isBounded
      (uf A (fun _ h => mem_ofForms (Finset.mem_union_left _ h))),
    space_eq_of_cells (g.isCompact_preimage.mpr (ct R fr)).isBounded
      (vf A (fun _ h => mem_ofForms (Finset.mem_union_right _ h)))⟩
  obtain ⟨nonempty,chain,x,hx,sub⟩ := hs
  exact ⟨nonempty,chain,x,incl hx,sub⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
