-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/FaceSelection.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.MarkedFaces

/-! On a compact polyhedron of any dimension a continuous finite affine
selection is affine on the simplices of a finite triangulation. -/

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions Submission.Lib.AffineArrangement
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

/-- A continuous selection among finitely many maps on a connected space
has just one formula if every pair of formulas either agrees everywhere
or has disjoint graphs. -/
private theorem constant_selection {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [PreconnectedSpace X] [Finite I] (x : X) (f : X → Y) (hf : Continuous f)
    (u : I → X → Y) (hu : ∀ i, Continuous (u i)) (sel : ∀ y, ∃ i, f y = u i y)
    (tie : ∀ i j y, u i y = u j y → u i = u j) :
    ∃ i, f = u i := by
  classical
  obtain ⟨i,hi⟩ := sel x
  let Z (j : I) : Set X := {y | f y = u j y}
  have hc j : IsClosed (Z j) := isClosed_eq hf (hu j)
  have heq : (Z i)ᶜ = ⋃ j : {j : I // u j ≠ u i}, Z j.val := by
    ext y
    constructor
    · intro hy
      obtain ⟨j,hj⟩ := sel y
      exact mem_iUnion.mpr ⟨⟨j,fun h => hy (hj.trans (congrFun h y))⟩,hj⟩
    · intro hy hh
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      exact j.property (tie j i y (hj.symm.trans hh))
  have ho : IsOpen (Z i) := isClosed_compl_iff.mp (heq ▸ isClosed_iUnion_of_finite (fun j => hc j.val))
  have hall := (show IsClopen (Z i) from ⟨hc i,ho⟩).eq_univ ⟨x,hi⟩
  exact ⟨i,funext (fun y => show y ∈ Z i from hall.symm ▸ mem_univ y)⟩

/-- Specify just the comparisons needed on relative open cells. -/
private theorem comparison_forms (F : Finset (R3 →ᵃ[ℝ] R3)) :
    ∃ G : Finset (R3 →ᵃ[ℝ] ℝ), ∀ T : Arrangement, G ⊆ T.forms →
      ∀ (x : R3) (L M : F) (p q : Cc T x), L.val p.val = M.val p.val → L.val q.val = M.val q.val := by
  classical
  let diff (i : F × F × Fin 3) : R3 →ᵃ[ℝ] ℝ :=
    (EuclideanSpace.proj i.2.2).toLinearMap.toAffineMap.comp (i.1.val - i.2.1.val)
  refine ⟨Finset.univ.image diff,fun T h x L M p q he => ?_⟩
  apply PiLp.ext
  intro j
  let d := diff (L,M,j)
  have hd : d ∈ T.forms := h (Finset.mem_image_of_mem diff (Finset.mem_univ _))
  have zero : d p.val = 0 := by
    change L.val p.val j - M.val p.val j = 0
    rw [he,sub_self]
  have sign (a : R3 →ᵃ[ℝ] ℝ) (ha : a ∈ T.forms) : 0 ≤ a p.val ↔ 0 ≤ a q.val :=
    (p.property a ha).trans (q.property a ha).symm
  have h₁ := (sign d hd).mp zero.ge
  have h₂ := neg_apply_nonneg.mp ((sign (-d) (T.neg_mem hd)).mp (neg_apply_nonneg.mpr zero.le))
  exact sub_eq_zero.mp (le_antisymm h₂ h₁)

theorem affineOnPolytopes_of_selection {S : Set R3} (hs : IsCompact S) (cut : HasCutPlanes S)
    {f : R3 → R3} (hf : ContinuousOn f S) (F : Finset (R3 →ᵃ[ℝ] R3))
    (sel : ∀ x ∈ S, ∃ L ∈ F, f x = L x) : AffineOnPolytopes f S := by
  classical
  obtain ⟨P,hP⟩ := cut
  obtain ⟨G,hG⟩ := comparison_forms F
  let T := ofForms (P ∪ G)
  have hS := hP T (fun _ h => mem_ofForms (Finset.mem_union_left _ h))
  have hT := hG T (fun _ h => mem_ofForms (Finset.mem_union_right _ h))
  let V := (faces_finite T S).toFinset
  refine ⟨V, ?_, fun v hv => ?_⟩
  · have span := space_eq_of_cells hs.isBounded hS
    simpa only [V, Finite.mem_toFinset, Geometry.SimplicialComplex.space] using span.ge
  · obtain ⟨x,hx,hsub⟩ := hull_subset_cell_of_face ((faces_finite T S).mem_toFinset.mp hv)
    let C := Cc T x
    let : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp (convex_open_cell T x).isPreconnected
    have hCS : C ⊆ S := (Cc_subset_Dc x).trans (hS x hx)
    let ff (y : C) := f y.val
    let u (i : F) (y : C) := i.val y.val
    obtain ⟨i,hi⟩ := constant_selection (⟨x,self_mem_Cc x⟩ : C) ff
      (continuousOn_iff_continuous_domRestrict.mp (hf.mono hCS)) u
      (fun i => i.val.continuous_of_finiteDimensional.comp continuous_subtype_val)
      (fun y => by obtain ⟨l,hl,ha⟩ := sel y.val (hCS y.property); exact ⟨⟨l,hl⟩,ha⟩)
      (fun i j p he => funext (fun q => hT x i j p q he))
    have eqC : EqOn f i.val C := fun y hy => congrFun hi ⟨y,hy⟩
    exact ⟨i.val, (eqC.of_subset_closure (hf.mono (hS x hx))
      i.val.continuous_of_finiteDimensional.continuousOn (Cc_subset_Dc x)
      (closed_cell_subset_closure T x)).mono (inter_subset_right.trans hsub)⟩

theorem TriangleFamily.cutPlanes {F : Finset (Set R3)} (hF : TriangleFamily F) : HasCutPlanes (faceUnion F) := by
  classical
  change HasCutPlanes (⋃ D ∈ F, D)
  rw [← iUnion_subtype (· ∈ F) (fun D => (D.val : Set R3))]
  apply HasCutPlanes.iUnion
  intro D
  obtain ⟨a,b,c,he⟩ := hF D D.property
  rw [he]
  simpa only [disk,Finset.coe_insert,Finset.coe_singleton] using cuts_convexHull ({a,b,c} : Finset R3)

theorem polygon_cutPlanes (P : PLKnot) : HasCutPlanes P.image := by
  obtain ⟨F,hF,he⟩ := polygon_faces P
  exact he ▸ hF.cutPlanes

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
