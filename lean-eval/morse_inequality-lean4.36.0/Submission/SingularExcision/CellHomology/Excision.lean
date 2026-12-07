import Submission.SingularExcision.BinaryCover
import Submission.SingularExcision.CellHomology.OuterPair
import Submission.SingularExcision.CellHomology.PairComparisons

/-!
# Excision for the simplex boundary

This file specializes binary open-cover excision to the two standard open subsets of a simplex
boundary.  Explicit flattening homeomorphisms identify the nested subtypes in the generic theorem
with the collar subtypes used by the sphere calculation.
-/

namespace Submission.SingularExcision
namespace CellHomology

noncomputable section

open CategoryTheory AlgebraicTopology

def simplexTopSet (n : ℕ) : Set (topologicalSimplexBoundary (n + 1)) :=
  Subtype.val ⁻¹' topologicalSimplexBoundaryMinusTopVertex (n + 1)

def simplexBottomSet (n : ℕ) : Set (topologicalSimplexBoundary (n + 1)) :=
  Subtype.val ⁻¹' topologicalSimplexBoundaryMinusBottomFace (n + 1)

lemma simplexTopSet_isOpen (n : ℕ) : IsOpen (simplexTopSet n) := by
  simpa [simplexTopSet] using
    topologicalSimplexBoundaryMinusTopVertex_isOpen (n + 1)

lemma simplexBottomSet_isOpen (n : ℕ) : IsOpen (simplexBottomSet n) := by
  simpa [simplexBottomSet] using
    topologicalSimplexBoundaryMinusBottomFace_isOpen (n + 1)

lemma simplexBottomSet_union_topSet (n : ℕ) :
    simplexBottomSet n ∪ simplexTopSet n = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hx : x.1 ∈ topologicalSimplexBoundaryMinusTopVertex (n + 1) ∪
      topologicalSimplexBoundaryMinusBottomFace (n + 1) := by
    rw [boundaryMinusTopVertex_union_boundaryMinusBottomFace]
    exact x.property
  rcases hx with hx | hx
  · exact Or.inr hx
  · exact Or.inl hx

private def flattenSubtypeHomeomorph {X : Type} [TopologicalSpace X]
    (S T : Set X) (hTS : T ⊆ S) :
    ↥(Subtype.val ⁻¹' T : Set S) ≃ₜ T where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, hTS x.2⟩, x.2⟩
  left_inv _x := rfl
  right_inv _x := rfl
  continuous_toFun :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) (fun x ↦ x.2)
  continuous_invFun :=
    Continuous.subtype_mk
      (Continuous.subtype_mk continuous_subtype_val (fun x ↦ hTS x.2)) (fun x ↦ x.2)

private def simplexTopSetHomeomorph (n : ℕ) :
    simplexTopSet n ≃ₜ topologicalSimplexBoundaryMinusTopVertex (n + 1) :=
  flattenSubtypeHomeomorph _ _ Set.sdiff_subset

private def simplexBottomSetHomeomorph (n : ℕ) :
    simplexBottomSet n ≃ₜ topologicalSimplexBoundaryMinusBottomFace (n + 1) :=
  flattenSubtypeHomeomorph _ _ Set.inter_subset_left

private def simplexIntersectionHomeomorph (n : ℕ) :
    ↥(simplexBottomSet n ∩ simplexTopSet n) ≃ₜ collarInner n where
  toFun x := ⟨x.1.1, ⟨x.2.1, x.2.2⟩⟩
  invFun x :=
    ⟨⟨x.1, x.2.1.1⟩, ⟨x.2.1, x.2.2⟩⟩
  left_inv _x := rfl
  right_inv _x := rfl
  continuous_toFun :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

private def simplexBinarySourceArrowIso (n : ℕ) :
    binarySourcePair (simplexBottomSet n) (simplexTopSet n) ≅
      Arrow.mk (collarInnerInclusion n) :=
  Arrow.isoMk
    (TopCat.isoOfHomeo (simplexIntersectionHomeomorph n))
    (TopCat.isoOfHomeo (simplexTopSetHomeomorph n)) (by ext x; rfl)

private def simplexBinaryTargetArrowIso (n : ℕ) :
    binaryTargetPair (simplexBottomSet n) ≅
      Arrow.mk (boundaryMinusBottomFaceInclusion n) :=
  Arrow.isoMk
    (TopCat.isoOfHomeo (simplexBottomSetHomeomorph n))
    (Iso.refl _) (by ext x; rfl)

private noncomputable def simplexBinaryHomologyIso (n k : ℕ) :
    (singularHomologyOfPair ℝ k).obj
        (binarySourcePair (simplexBottomSet n) (simplexTopSet n)) ≅
      (singularHomologyOfPair ℝ k).obj
        (binaryTargetPair (simplexBottomSet n)) := by
  letI : QuasiIso ((singularChainComplexOfPair ℝ).map
      (binaryPairMap (simplexBottomSet n) (simplexTopSet n))) :=
    binaryPairMap_quasiIso (simplexBottomSet_isOpen n) (simplexTopSet_isOpen n)
      (simplexBottomSet_union_topSet n)
  exact isoOfQuasiIsoAt ((singularChainComplexOfPair ℝ).map
    (binaryPairMap (simplexBottomSet n) (simplexTopSet n))) k

/-- Binary excision, expressed in the direct collar and simplex-boundary subtype models. -/
noncomputable def simplexExcisionHomologyIso (n k : ℕ) :
    (singularHomologyOfPair ℝ k).obj (Arrow.mk (collarInnerInclusion n)) ≅
      (singularHomologyOfPair ℝ k).obj
        (Arrow.mk (boundaryMinusBottomFaceInclusion n)) :=
  (singularHomologyOfPair ℝ k).mapIso (simplexBinarySourceArrowIso n).symm ≪≫
    simplexBinaryHomologyIso n k ≪≫
    (singularHomologyOfPair ℝ k).mapIso (simplexBinaryTargetArrowIso n)

/-- The positive-degree comparison between a simplex boundary and the relative homology of the
preceding simplex, assembled from contractibility, binary excision, and the collar models. -/
noncomputable def realRelativeBoundaryIsoData : RelativeBoundaryIsoData ℝ :=
  fun n k hk ↦ boundaryHomologyIsoRelativeMinusBottomFace n k hk ≪≫
    (simplexExcisionHomologyIso n k).symm ≪≫
    collarPairHomologyIso n k ≪≫
    (bottomFacePairHomologyIso n k).symm

end

end CellHomology
end Submission.SingularExcision
