import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.FaceWeights
import Submission.Lib.EdgeFanRounding

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Geometry LeanEval.KnotTheory
open Lib.AffineArrangement Lib.PolyhedralRegions Lib.CubicalNeighborhood
open Piccirillo__collarTriangulatedRegion (Formulas)
open scoped NNReal

/-- Compatible affine prescriptions on a finite collection of compact
polyhedra extend to one Lipschitz piecewise affine function. Its support can
be kept in a prescribed open neighborhood of the collection. -/
theorem extend_polyhedral_weights {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι] (S : ι → Set R3)
    (compact : ∀ i, IsCompact (S i)) (poly : ∀ i, HasCutPlanes (S i)) (P : ι → R3 →ᵃ[ℝ] V)
    (compat : ∀ i j, EqOn (P i) (P j) (S i ∩ S j)) {U : Set R3} (op : IsOpen U) (into : ∀ i, S i ⊆ U) :
    ∃ (w : R3 → V) (k : ℝ≥0) (Q : Set R3), Formulas w ∧ LipschitzWith k w ∧ IsCompact Q ∧ Q ⊆ U ∧
      EqOn w 0 Qᶜ ∧ ∀ i, EqOn w (P i) (S i) := by
  classical
  obtain ⟨c,r,_,hin,sub,cQ,_,_⟩ := exists_boxRegion (isCompact_iUnion compact) op (iUnion_subset into)
  let Q := boxRegion c r
  have interiorS (i : ι) : S i ⊆ interior Q := (subset_iUnion S i).trans hin
  obtain ⟨F,hF⟩ := HasCutPlanes.finite_family S poly
  obtain ⟨G,hG,hGf⟩ := boxRegion_cuts c r
  let T := ofForms (F ∪ G)
  have toG : G ⊆ T.forms := fun _ h => mem_ofForms (Finset.mem_union_right _ h)
  have tc (i : ι) : IsUnionOfCells T (S i) := hF T (fun _ h => mem_ofForms (Finset.mem_union_left _ h)) i
  have qc : IsUnionOfCells T Q := fun x hx y hy => hG x hx y (fun L h => hy L (toG h))
  have fc : IsUnionOfCells T (frontier Q) := fun x hx y hy => hGf x hx y (fun L h => hy L (toG h))
  let M := complex T Q
  let val (x : R3) := if h : ∃ i, x ∈ S i then P h.choose x else 0
  have eqS (i : ι) : EqOn val (P i) (S i) := by
    intro x hx
    have has : ∃ j, x ∈ S j := ⟨i,hx⟩
    simpa only [val,dite_eq_left has] using compat has.choose i ⟨has.choose_spec,hx⟩
  have eqF : EqOn val 0 (frontier Q) := by
    intro x hx
    have no : ¬ ∃ i, x ∈ S i := fun ⟨i,h⟩ => hx.2 (interiorS i h)
    simp [val,no]
  obtain ⟨A,av,coherent⟩ := face_interpolants M val
  let J := Option M.faces
  let D : J → Set R3 := fun j => j.elim (interior Q)ᶜ (fun s => convexHull ℝ (s.val : Set R3))
  let B : J → R3 →ᵃ[ℝ] V := fun j => j.elim 0 A
  let _ : Finite M.faces := (faces_finite T Q).to_subtype
  let _ : Fintype J := Fintype.ofFinite _
  have bound : (frontier Q) ⊆ Q := (cQ.isClosed.frontier_subset)
  have overlap_zero (s : M.faces) {x : R3} (hs : x ∈ D (some s)) (hout : x ∈ D none) : A s x = 0 := by
    have hxQ : x ∈ Q := (space_eq_of_cells cQ.isBounded qc).le (M.convexHull_subset_space s.2 hs)
    have hxF : x ∈ frontier Q := ⟨subset_closure hxQ,hout⟩
    obtain ⟨t,ht,htF⟩ := face_on_prescribed_set bound (cQ.isBounded.subset bound) fc hxF
    have hzero : EqOn (A t) (0 : R3 →ᵃ[ℝ] V) (t.val : Set R3) := fun y hy => (av t hy).trans (eqF (htF hy))
    exact (coherent s t ⟨hs,ht⟩).trans (agree_on_hull hzero ht)
  have overlap (i j : J) (x : R3) (hi : x ∈ D i) (hj : x ∈ D j) : B i x = B j x := by
    cases i with
    | none => cases j with
      | none => rfl
      | some t => exact (overlap_zero t hj hi).symm
    | some s => cases j with
      | none => exact overlap_zero s hi hj
      | some t => exact coherent s t ⟨hi,hj⟩
  have closed (i : J) : IsClosed (D i) := by
    cases i with
    | none => exact isOpen_interior.isClosed_compl
    | some s => exact (s.val.finite_toSet.isCompact_convexHull ℝ).isClosed
  have cover (x : R3) : ∃ i, x ∈ D i := by
    by_cases hx : x ∈ interior Q
    · have hm : x ∈ M.space := (space_eq_of_cells cQ.isBounded qc).symm ▸ interior_subset hx
      obtain ⟨s,hs,hx⟩ := SimplicialComplex.mem_space_iff.mp hm
      exact ⟨some ⟨s,hs⟩,hx⟩
    · exact ⟨none,hx⟩
  choose C lipB using fun i : J => (B i).lipschitzWith_of_finiteDimensional
  let k := Finset.univ.sup C
  have lips (i : J) : LipschitzWith k (B i) := (lipB i).weaken
    (Finset.le_sup (f := C) (Finset.mem_univ i))
  obtain ⟨w,lip,eq⟩ := Lib.EdgeFanRounding.glue_lipschitz_formulas D closed cover (fun i => B i) overlap lips
  refine ⟨w,k,Q,⟨Finset.univ.image B,fun x => ?_⟩,lip,cQ,sub,fun x hx => eq none (fun hi => hx (interior_subset hi)),?_⟩
  · obtain ⟨j,hj⟩ := cover x
    exact ⟨B j,Finset.mem_image_of_mem _ (Finset.mem_univ j),eq j hj⟩
  · intro i x hx
    obtain ⟨s,hs,hS⟩ := face_on_prescribed_set ((interiorS i).trans interior_subset) (compact i).isBounded (tc i) hx
    exact (eq (some s) hs).trans (agree_on_hull (fun y hy => (av s hy).trans (eqS i (hS hy))) hs)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
