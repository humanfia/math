import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SelectorCells
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SimplicialPairs
import Submission.Lib.PolyhedralPairs

open Set Geometry LeanEval.KnotTheory
open scoped Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Submission.Lib.AffineArrangement

/-- A continuous selection from finitely many affine maps is simplexwise affine
on a triangulation of any given finite union of tetrahedra in the solid. -/
theorem triangulate_affine_selection {ι : Type*} [Fintype ι] (b : AffineBasis (Fin 4) ℝ R3)
    (p : ι → AffineBasis (Fin 4) ℝ R3) (hb : ∀ i, solid (p i) ⊆ solid b)
    (f : R3 → R3) (hf : ContinuousOn f (⋃ i, solid (p i))) (F : Finset (R3 →ᵃ[ℝ] R3))
    (hsel : ∀ x ∈ ⋃ i, solid (p i), ∃ A ∈ F, f x = A x) :
    ∃ K : SimplicialComplex ℝ R3, K.faces.Finite ∧ K.space = (⋃ i, solid (p i)) ∧
      ∀ s ∈ K.faces, ∃ A ∈ F, EqOn f A (convexHull ℝ (s : Set R3)) := by
  classical
  let I := ↥F × ↥F × Fin 3
  let test (j : I) := comparison j.1.val j.2.1.val j.2.2
  let coords (q : ι × Fin 4) := (p q.1).coord q.2
  obtain ⟨T, htest, hcoord⟩ := exists_arrangement_for_forms test coords
  have hcoords (i : ι) (j : Fin 4) : (p i).coord j ∈ T.forms := hcoord (i,j)
  let U := ⋃ i, solid (p i)
  have hDc {x : R3} (hx : x ∈ U) : Dc T x ⊆ U := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (cell_subset_solid (T := T) (p i) (hcoords i) hi).trans (subset_iUnion (fun i => solid (p i)) i)
  have hformula {x : R3} (hx : x ∈ U) : ∃ A ∈ F, EqOn f A (Dc T x) := by
    have hCU := (Cc_subset_Dc (T := T) x).trans (hDc hx)
    have hco (A : R3 →ᵃ[ℝ] R3) (hA : A ∈ F) (B : R3 →ᵃ[ℝ] R3) (hB : B ∈ F)
        (y : R3) (hy : y ∈ Cc T x) : A x = B x ↔ A y = B y := by
      apply equality_of_comparisons
      intro k
      let j : I := (⟨A,hA⟩, ⟨B,hB⟩, k)
      exact zero_on_cell (T := T) (htest j) hy
    obtain ⟨A, hA, hEq⟩ := fixed_formula_on_cell F (open_cell_convex T x).isPreconnected
      f (hf.mono hCU) (fun y hy => hsel y (hCU hy)) (self_mem_Cc x) hco
    exact ⟨A, hA, hEq.of_subset_closure (hf.mono (hDc hx))
      A.continuous_of_finiteDimensional.continuousOn (Cc_subset_Dc x) (cell_subset_closure_open T x)⟩
  refine ⟨complex T U, faces_finite T U, space_eq_of_cells (T := T) (V := U)
    (((finite_range (b : Fin 4 → R3)).isCompact_convexHull ℝ).isBounded.subset (iUnion_subset hb)) (fun _ hx => hDc hx), ?_⟩
  intro s hs
  obtain ⟨x,hx,hsub⟩ := hull_subset_cell_of_face hs
  obtain ⟨A,hA,heq⟩ := hformula hx
  exact ⟨A,hA,heq.mono hsub⟩

/-- On a whole tetrahedron, continuous finite affine selection gives a cover
by nondegenerate tetrahedra carrying the individual affine formulas. -/
theorem affineCoverOn_of_finite_formulas (b : AffineBasis (Fin 4) ℝ R3) (f : R3 → R3)
    (hf : ContinuousOn f (solid b)) (F : Finset (R3 →ᵃ[ℝ] R3))
    (hsel : ∀ x ∈ solid b, ∃ A ∈ F, f x = A x) :
    Submission.Lib.PolyhedralPairs.AffineCoverOn f (solid b) := by
  have hconst : (⋃ _ : Unit, solid b) = solid b :=
    (iUnion_subset (fun _ => Subset.rfl)).antisymm (subset_iUnion (fun _ : Unit => solid b) ())
  obtain ⟨T, hT, hU, hface⟩ := triangulate_affine_selection b (fun _ : Unit => b)
    (fun _ => Subset.rfl) f (hf.mono hconst.subset) F (fun x hx => hsel x (hconst.subset hx))
  apply SimplicialPairs.affineCoverOn_of_triangulation T hT (hU.trans hconst)
    (SimplicialPairs.solid_subset_closure_interior b) f
  intro s hs
  obtain ⟨A, _, hA⟩ := hface s hs
  exact ⟨A, hA⟩

/-- Cover a compact marked set by the interiors of finitely many tetrahedra
contained in a prescribed open neighborhood. -/
theorem cover_compact_inside_open {S U : Set R3} (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ P : Finset (AffineBasis (Fin 4) ℝ R3),
      S ⊆ ⋃ p ∈ P, interior (solid p) ∧ ∀ p ∈ P, solid p ⊆ U := by
  classical
  have hlocal (x : S) : ∃ p : AffineBasis (Fin 4) ℝ R3,
      x.val ∈ interior (solid p) ∧ solid p ⊆ U := by
    obtain ⟨q, hx, hq⟩ := exists_mem_interior_convexHull_affineBasis (hU.mem_nhds (hSU x.property))
    let e : Fin (Module.finrank ℝ R3 + 1) ≃ Fin 4 := finCongr (by rw [finrank_euclideanSpace_fin])
    exact ⟨q.reindex e, by simpa [solid] using hx, by simpa [solid] using hq⟩
  choose p hx hp using hlocal
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover (fun x => interior (solid (p x)))
    (fun _ => isOpen_interior) (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩, hx _⟩)
  refine ⟨T.image p, ?_, ?_⟩
  · intro x h
    obtain ⟨q, hq, hmem⟩ := mem_iUnion₂.mp (hT h)
    exact mem_iUnion₂_of_mem (Finset.mem_image_of_mem p hq) hmem
  · intro a ha
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp ha
    exact hp q

/-- Locally selecting from finitely many ambient affine formulas on an open
neighborhood of a compact set suffices for a finite geometric PL neighborhood. -/
theorem plNear_of_finite_formulas (b : AffineBasis (Fin 4) ℝ R3) (g : solid b ≃ₜ solid b)
    {S U : Set R3} (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U)
    (hUD : U ⊆ interior (solid b)) (F : Finset (R3 →ᵃ[ℝ] R3))
    (hsel : ∀ x : solid b, x.val ∈ U → ∃ A ∈ F, (g x).val = A x.val) :
    Submission.Lib.PolyhedralPairs.PLNear g S := by
  classical
  obtain ⟨P, hP, hPU⟩ := cover_compact_inside_open hS hU hSU
  let t (i : P) := i.val
  let V := ⋃ i : P, solid (t i)
  have hVU : V ⊆ U := iUnion_subset fun i => hPU i.val i.property
  let f (y : R3) := if hy : y ∈ solid b then (g ⟨y,hy⟩).val else y
  have heq (x : solid b) : f x.val = (g x).val := dite_eq_left x.property
  have hcont : ContinuousOn f (solid b) := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp g.continuous).congr fun x => (heq x).symm)
  obtain ⟨K, hK, hV, hA⟩ := triangulate_affine_selection b t
    (fun i => (hPU i.val i.property).trans (hUD.trans interior_subset)) f
    (hcont.mono (hVU.trans (hUD.trans interior_subset))) F (fun x hx => by
      let p : solid b := ⟨x, interior_subset (hUD (hVU hx))⟩
      obtain ⟨A, hA, hAp⟩ := hsel p (hVU hx)
      exact ⟨A, hA, (heq p).trans hAp⟩)
  refine ⟨K, hK, ?_, hV ▸ hVU.trans hUD, ?_⟩
  · intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hP hx)
    rw [hV]
    exact interior_mono (subset_iUnion (fun i : P => solid (t i)) ⟨p,hp⟩) hxp
  · intro s hs
    obtain ⟨A, _, hAs⟩ := hA s hs
    exact ⟨A, fun x hx => (heq x).symm.trans (hAs hx)⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
