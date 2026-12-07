-- Adapted from this LOT tree, o053/x0123 at 01c702b, Submission/Obl/Piccirillo__finitePLOfOrientedLinkPair/SelectionMesh.lean.
import Submission.Lib.AffineArrangement
import Submission.Lib.CubicalNeighborhood.Cuts
import Submission.Lib.PolyhedralTorus

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening

open LeanEval.KnotTheory Set Geometry
open Submission.Lib.AffineArrangement Submission.Lib.CubicalNeighborhood

/-- On a connected space, if the equality classes of the finitely many continuous
formulas are constant, a continuous selection stays in one class. -/
private theorem one_class {X ι : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Finite ι]
    (f : X → R3) (hf : Continuous f) (L : ι → X → R3) (hc : ∀ i, Continuous (L i))
    (sel : ∀ x, ∃ i, f x = L i x) (x₀ : X) (a : ι) (ha : f x₀ = L a x₀)
    (same : ∀ x i, L i x = L a x ↔ L i x₀ = L a x₀) : ∀ x, f x = L a x := by
  let Z := {x | f x = L a x}
  let I := {i | L i x₀ ≠ L a x₀}
  have he : Zᶜ = ⋃ i ∈ I, {x | f x = L i x} := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := sel y
      exact mem_iUnion₂.mpr ⟨i, fun eq => hy (hi.trans ((same y i).2 eq)), hi⟩
    · intro hy heq
      obtain ⟨i, hi, hfi⟩ := mem_iUnion₂.mp hy
      exact hi ((same y i).1 (hfi.symm.trans heq))
  have cl : IsClosed Zᶜ := by
    rw [he]
    exact (toFinite I).isClosed_biUnion fun i _ => isClosed_eq hf (hc i)
  have full := (show IsClopen Z from ⟨isClosed_eq hf (hc a), isClosed_compl_iff.mp cl⟩).eq_univ
    ⟨x₀, ha⟩
  exact fun y => full.ge (mem_univ y)

private theorem convex_Cc (arr : Arrangement) (x : R3) : Convex ℝ (Cc arr x) := by
  intro y hy z hz a b ha hb hab
  have eb : b = 1 - a := by linarith
  subst b
  rcases ha.eq_or_lt with h | h
  · simpa [← h] using hz
  · exact combo_mem_Cc hy (Cc_subset_Dc x hz) h (by linarith)

private theorem closed_cell_subset_closure (arr : Arrangement) (x : R3) :
    Dc arr x ⊆ closure (Cc arr x) := by
  intro y hy
  apply closure_mono (s := openSegment ℝ x y) _ (segment_subset_closure_openSegment (right_mem_segment ℝ x y))
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have eb : b = 1 - a := by linarith
  subst b
  exact combo_mem_Cc (self_mem_Cc _) hy ha (by linarith)

/-- Triangulate a compact neighborhood contained in W, retaining whichever affine
formula the continuous map selects on each closed cell. -/
theorem mesh_of_formulas {D S W : Set R3} (k : D ≃ₜ D) (hS : IsCompact S) (ho : IsOpen W)
    (hsw : S ⊆ W) (hwd : W ⊆ D) (hs : Submission.Lib.PolyhedralTorus.HasAffineFormulas k W) :
    ∃ T : SimplicialComplex ℝ R3, T.faces.Finite ∧ S ⊆ interior T.space ∧ T.space ⊆ W ∧
      ∀ t ∈ T.faces, ∃ A : R3 →ᵃ[ℝ] R3, ∀ x : D, x.val ∈ convexHull ℝ (t : Set R3) →
        (k x).val = A x.val := by
  classical
  obtain ⟨F, hF⟩ := hs
  obtain ⟨C, r, _, hSC, hCW, hC, _⟩ := exists_boxRegion hS ho hsw
  obtain ⟨walls, keep, _⟩ := boxRegion_cuts C r
  let proj (n : Fin 3) : R3 →ᵃ[ℝ] ℝ := (EuclideanSpace.proj n).toLinearMap.toAffineMap
  let diff (p : F × F × Fin 3) := (proj p.2.2).comp p.1.val - (proj p.2.2).comp p.2.1.val
  let arr := ofForms (walls ∪ Finset.univ.image diff)
  have box_cell (x) (hx : x ∈ boxRegion C r) : Dc arr x ⊆ boxRegion C r := fun y hy =>
    keep x hx y (fun l hl => hy l (mem_ofForms (Finset.mem_union_left _ hl)))
  let T := complex arr (boxRegion C r)
  have space : T.space = boxRegion C r := space_eq_of_cells hC.isBounded box_cell
  let f (x : R3) := if hx : x ∈ D then (k ⟨x, hx⟩).val else 0
  have fval (x : D) : f x = (k x).val := by simp [f, x.property]
  have fc : ContinuousOn f D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp k.continuous).congr (fun x => (fval x).symm)

  have order {x y} (hy : y ∈ Cc arr x) (i j : F) (n : Fin 3) :
      (j.val y) n ≤ (i.val y) n ↔ (j.val x) n ≤ (i.val x) n := by
    let p : F × F × Fin 3 := (i, j, n)
    have hh := hy (diff p) (mem_ofForms (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp))))
    change 0 ≤ (i.val y) n - (j.val y) n ↔ 0 ≤ (i.val x) n - (j.val x) n at hh
    simpa only [sub_nonneg] using hh
  have eqclass {x y} (hy : y ∈ Cc arr x) (i j : F) :
      i.val y = j.val y ↔ i.val x = j.val x := by
    constructor
    · intro eq
      ext n
      exact le_antisymm ((order hy j i n).mp (eq ▸ le_rfl)) ((order hy i j n).mp (eq ▸ le_rfl))
    · intro eq
      ext n
      exact le_antisymm ((order hy j i n).mpr (eq ▸ le_rfl)) ((order hy i j n).mpr (eq ▸ le_rfl))

  refine ⟨T, faces_finite .., space ▸ hSC, space ▸ hCW, ?_⟩
  intro t ht
  obtain ⟨x, hx, hull⟩ := hull_subset_cell_of_face ht
  have hDC := (box_cell x hx).trans hCW
  have hCC := (Cc_subset_Dc (T := arr) x).trans hDC
  have pick (y : Cc arr x) : ∃ i : F, f y = i.val y := by
    obtain ⟨A, hA, eq⟩ := hF ⟨y, hwd (hCC y.property)⟩ (hCC y.property)
    exact ⟨⟨A, hA⟩, (fval ⟨y, hwd (hCC y.property)⟩).trans eq⟩
  let x₀ : Cc arr x := ⟨x, self_mem_Cc x⟩
  obtain ⟨a, ha⟩ := pick x₀
  let := Subtype.preconnectedSpace (convex_Cc arr x).isPreconnected
  have eq : EqOn f a.val (Cc arr x) := by
    have hf := continuousOn_iff_continuous_domRestrict.mp (fc.mono (hCC.trans hwd))
    exact fun y hy => one_class _ hf (fun i : F => fun z : Cc arr x => i.val z)
      (fun i => i.val.continuous_of_finiteDimensional.comp continuous_subtype_val) pick x₀ a ha
      (fun z i => eqclass z.property i a) ⟨y, hy⟩
  have closed := eq.of_subset_closure (fc.mono (hDC.trans hwd)) a.val.continuous_of_finiteDimensional.continuousOn
    (Cc_subset_Dc (T := arr) x) (closed_cell_subset_closure arr x)
  exact ⟨a.val, fun z hz => (fval z).symm.trans (closed (hull hz))⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening
