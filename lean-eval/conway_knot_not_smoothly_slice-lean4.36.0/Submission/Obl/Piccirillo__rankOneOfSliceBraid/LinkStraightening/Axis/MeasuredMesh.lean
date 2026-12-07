-- Adapted from this LOT tree, o154/x0408 at f8aa8bb, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/MeasuredMesh.lean.
import Submission.Lib.RelativeDiskApproximation
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas

open Set Metric Filter Geometry Topology LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions
open Submission.Lib.RelativeDiskApproximation
open Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

private theorem scalar_affine_cuts {D : Set R3} (hd : IsCompact D) (cd : HasCutPlanes D)
    (q : R3 → ℝ) (cq : Continuous q) (fq : Formulas q) :
    ∃ G : Finset (R3 →ᵃ[ℝ] ℝ), ∀ A : Arrangement, G ⊆ A.forms → ∀ x ∈ D,
      ∃ L : R3 →ᵃ[ℝ] ℝ, EqOn q L (Dc A x) := by
  classical
  let v : R3 := !₂[1,0,0]
  let e := (LinearMap.toSpanSingleton ℝ R3 v).toAffineMap
  have first (t : ℝ) : (e t) 0 = t := by change t * 1 = t; exact mul_one t
  obtain ⟨F,form⟩ := (Formulas.affine e).comp fq
  obtain ⟨P,K,J,_,sub,fin,_,incl,space,aff,_⟩ := relative_mesh hd cd hd (e ∘ q)
    (e.continuous_of_finiteDimensional.comp cq)
    (fun x _ => ⟨F,Eventually.of_forall form⟩) zero_lt_one
  have cover : J.space = D := space.trans (inter_eq_left.mpr (sub.trans interior_subset))
  let : Finite J.faces := (fin.subset incl).to_subtype
  obtain ⟨G,cuts⟩ := HasCutPlanes.finite_family
    (fun s : J.faces => convexHull ℝ (s.val : Set R3)) (fun s => cuts_convexHull s.val)
  refine ⟨G,fun A ha x hx => ?_⟩
  obtain ⟨s,hs,mem⟩ := J.mem_space_iff.mp (cover.symm ▸ hx)
  have within := cuts A ha ⟨s,hs⟩ x mem
  obtain ⟨L,hL⟩ := aff s hs
  let π := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap.toAffineMap
  exact ⟨π.comp L,fun y hy => (first (q y)).symm.trans
    (congrArg (fun z : R3 => z 0) (hL (within hy)))⟩

/-- Triangulate a compact polyhedron together with every marked subpolyhedron.
All the given scalar measurements are affine on each closed face in this same
triangulation. In particular, all faces of an earlier mesh can be marked. -/
theorem triangulate_measured_with_carriers {D : Set R3} (hd : IsCompact D) (cd : HasCutPlanes D)
    {ι κ : Type*} [Finite ι] [Finite κ]
    (q : ι → R3 → ℝ) (cq : ∀ i, Continuous (q i)) (fq : ∀ i, Formulas (q i))
    (marks : κ → Set R3) (cm : ∀ j, HasCutPlanes (marks j)) :
    ∃ (K : SimplicialComplex ℝ R3) (J : κ → SimplicialComplex ℝ R3),
      K.faces.Finite ∧ K.space = D ∧ (∀ j, J j ≤ K ∧ (J j).space = D ∩ marks j) ∧
      (∀ s ∈ K.faces, ∀ i, ∃ L : R3 →ᵃ[ℝ] ℝ, EqOn (q i) L (convexHull ℝ (s : Set R3))) ∧
      ∀ s ∈ K.faces, ∃ x ∈ D, ∀ j, x ∈ marks j → convexHull ℝ (s : Set R3) ⊆ marks j := by
  classical
  let := Fintype.ofFinite ι
  choose G formula using fun i => scalar_affine_cuts hd cd (q i) (cq i) (fq i)
  obtain ⟨P,fit⟩ := HasCutPlanes.finite_family marks cm
  obtain ⟨Q,fd⟩ := cd
  let A := ofForms ((Finset.univ.biUnion G ∪ P) ∪ Q)
  have inc {H : Finset (R3 →ᵃ[ℝ] ℝ)} (hh : H ⊆ (Finset.univ.biUnion G ∪ P) ∪ Q) :
      H ⊆ A.forms := fun _ h => mem_ofForms (hh h)
  have da := fd A (inc Finset.subset_union_right)
  have ma := fit A (inc (Finset.subset_union_right.trans Finset.subset_union_left))
  refine ⟨complex A D,fun j => complex A (D ∩ marks j),faces_finite _ _,
    space_eq_of_cells hd.isBounded da,fun j => ⟨?_,?_⟩,?_,?_⟩
  · rintro s ⟨hn,hc,x,hx,sub⟩
    exact ⟨hn,hc,x,hx.1,sub⟩
  · exact space_eq_of_cells (hd.isBounded.subset inter_subset_left) (da.inter (ma j))
  · intro s hs i
    obtain ⟨x,hx,sub⟩ := hull_subset_cell_of_face hs
    have gi := Finset.subset_biUnion_of_mem G (Finset.mem_univ i)
    obtain ⟨L,eq⟩ := formula i A (inc (gi.trans (Finset.subset_union_left.trans Finset.subset_union_left))) x hx
    exact ⟨L,eq.mono sub⟩

  · intro s hs
    obtain ⟨x,hx,sub⟩ := hull_subset_cell_of_face hs
    exact ⟨x,hx,fun j hj => sub.trans (ma j x hj)⟩

/-- Simultaneous affine pieces and marked subcomplexes for the measurements. -/
theorem triangulate_measured_polyhedron {D : Set R3} (hd : IsCompact D) (cd : HasCutPlanes D)
    {ι κ : Type*} [Finite ι] [Finite κ]
    (q : ι → R3 → ℝ) (cq : ∀ i, Continuous (q i)) (fq : ∀ i, Formulas (q i))
    (marks : κ → Set R3) (cm : ∀ j, HasCutPlanes (marks j)) :
    ∃ (K : SimplicialComplex ℝ R3) (J : κ → SimplicialComplex ℝ R3),
      K.faces.Finite ∧ K.space = D ∧ (∀ j, J j ≤ K ∧ (J j).space = D ∩ marks j) ∧
      ∀ s ∈ K.faces, ∀ i, ∃ L : R3 →ᵃ[ℝ] ℝ, EqOn (q i) L (convexHull ℝ (s : Set R3)) := by
  obtain ⟨K,J,fin,space,mark,forms,_⟩ := triangulate_measured_with_carriers hd cd q cq fq marks cm
  exact ⟨K,J,fin,space,mark,forms⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
