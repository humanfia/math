import Submission.SingularExcision.CellHomology.BottomFace
import Submission.SingularExcision.CellHomology.Collar
import Submission.SingularExcision.Relative

/-!
# Pair comparisons for a simplex boundary

This file proves a componentwise criterion for maps of pairs to induce quasi-isomorphisms, applies
it to the collar and bottom-face comparisons, and defines the concrete pair map used in the
two-set excision argument.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace Submission.SingularExcision
namespace CellHomology

/-- A map of embedded pairs whose two component maps are homotopy
equivalences induces a quasi-isomorphism on relative singular chains. -/
lemma singularChainComplexOfPair_map_quasiIso_of_isHomotopyEquiv
    (R : Type) [CommRing R] {i j : Arrow TopCat} (w : i ⟶ j)
    (hi : Function.Injective i.hom) (hj : Function.Injective j.hom)
    (hleft : ContinuousMap.IsHomotopyEquiv w.left.hom)
    (hright : ContinuousMap.IsHomotopyEquiv w.right.hom) :
    QuasiIso ((singularChainComplexOfPair R).map w) := by
  haveI : Mono ((singularChainComplex R).map i.hom) :=
    singularChainComplex_map_mono R i.hom hi
  haveI : Mono ((singularChainComplex R).map j.hom) :=
    singularChainComplex_map_mono R j.hom hj
  haveI : QuasiIso ((singularChainComplex R).map w.left) :=
    singularChainComplex_map_quasiIso_of_isHomotopyEquiv R w.left hleft
  haveI : QuasiIso ((singularChainComplex R).map w.right) :=
    singularChainComplex_map_quasiIso_of_isHomotopyEquiv R w.right hright
  have hw : (singularChainComplex R).map w.left ≫ (singularChainComplex R).map j.hom =
      (singularChainComplex R).map i.hom ≫ (singularChainComplex R).map w.right := by
    rw [← (singularChainComplex R).map_comp, ← (singularChainComplex R).map_comp, w.w]
  exact cokernelMap_quasiIso_of_quasiIso_of_mono ((singularChainComplex R).map i.hom)
    ((singularChainComplex R).map j.hom) ((singularChainComplex R).map w.left)
    ((singularChainComplex R).map w.right) hw

def collarInnerInclusion (n : ℕ) :
    TopCat.of (collarInner n) ⟶
      TopCat.of (topologicalSimplexBoundaryMinusTopVertex (n + 1)) :=
  TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)

def collarOuterInclusion (n : ℕ) :
    TopCat.of (collarOuter n) ⟶
      TopCat.of (topologicalSimplexBoundaryMinusTopVertex (n + 1)) :=
  TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)

def collarPairMap (n : ℕ) :
    Arrow.mk (collarInnerInclusion n) ⟶
      Arrow.mk (collarOuterInclusion n) :=
  Arrow.homMk (TopCat.ofHom (collarInclusion n))
    (𝟙 (TopCat.of (topologicalSimplexBoundaryMinusTopVertex (n + 1)))) rfl

lemma collarPairMap_quasiIso (n : ℕ) :
    QuasiIso
      ((singularChainComplexOfPair ℝ).map (collarPairMap n)) := by
  apply singularChainComplexOfPair_map_quasiIso_of_isHomotopyEquiv ℝ (collarPairMap n)
  · exact Set.inclusion_injective Set.inter_subset_right
  · exact Set.inclusion_injective Set.inter_subset_right
  · exact ⟨collarHomotopyEquiv n, rfl⟩
  · exact ⟨ContinuousMap.HomotopyEquiv.refl _, rfl⟩

def bottomFacePairMap (n : ℕ) :
    Arrow.mk (topologicalSimplexBoundaryInclTopologicalSimplex n) ⟶
      Arrow.mk (collarOuterInclusion n) :=
  Arrow.homMk
    (TopCat.ofHom (includeSimplexBoundaryAsBottomFace n))
    (TopCat.ofHom (includeSimplexAsBottomFace n)) rfl

lemma bottomFacePairMap_quasiIso (n : ℕ) :
    QuasiIso ((singularChainComplexOfPair ℝ).map (bottomFacePairMap n)) := by
  apply singularChainComplexOfPair_map_quasiIso_of_isHomotopyEquiv
    ℝ (bottomFacePairMap n)
  · exact Set.inclusion_injective Set.inter_subset_left
  · exact Set.inclusion_injective Set.inter_subset_right
  · change ContinuousMap.IsHomotopyEquiv (includeSimplexBoundaryAsBottomFace n)
    rw [← bottomFaceBoundaryInclusion_comp_simplexBoundaryHomeomorph n]
    exact ⟨(simplexBoundaryHomeomorphBottomFaceBoundary n).toHomotopyEquiv.trans
      (bottomFaceBoundaryHomotopyEquivBoundaryMinusInteriorBottomFaceMinusTop (n + 1)), rfl⟩
  · change ContinuousMap.IsHomotopyEquiv (includeSimplexAsBottomFace n)
    rw [← bottomFaceInclusion_comp_simplexHomeomorphBottomFace n]
    exact ⟨(simplexHomeomorphBottomFace n).toHomotopyEquiv.trans
      (bottomFaceHomotopyEquivBoundaryMinusTop (n + 1)), rfl⟩

def collarPairHomologyIso (n k : ℕ) :
    (singularHomologyOfPair ℝ k).obj (Arrow.mk (collarInnerInclusion n)) ≅
      (singularHomologyOfPair ℝ k).obj (Arrow.mk (collarOuterInclusion n)) := by
  letI := collarPairMap_quasiIso n
  exact isoOfQuasiIsoAt ((singularChainComplexOfPair ℝ).map (collarPairMap n)) k

def bottomFacePairHomologyIso (n k : ℕ) :
    (singularHomologyOfPair ℝ k).obj
        (Arrow.mk (topologicalSimplexBoundaryInclTopologicalSimplex n)) ≅
      (singularHomologyOfPair ℝ k).obj (Arrow.mk (collarOuterInclusion n)) := by
  letI := bottomFacePairMap_quasiIso n
  exact isoOfQuasiIsoAt ((singularChainComplexOfPair ℝ).map (bottomFacePairMap n)) k

def boundaryMinusBottomFaceInclusion (n : ℕ) :
    TopCat.of (topologicalSimplexBoundaryMinusBottomFace (n + 1)) ⟶
      TopCat.of (topologicalSimplexBoundary (n + 1)) :=
  TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)

def boundaryMinusTopVertexInclusion (n : ℕ) :
    TopCat.of (topologicalSimplexBoundaryMinusTopVertex (n + 1)) ⟶
      TopCat.of (topologicalSimplexBoundary (n + 1)) :=
  TopCat.ofHom (ContinuousMap.inclusion Set.sdiff_subset)

def collarInnerToBoundaryMinusBottomFace (n : ℕ) :
    TopCat.of (collarInner n) ⟶
      TopCat.of (topologicalSimplexBoundaryMinusBottomFace (n + 1)) :=
  TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)

def simplexExcisionMap (n : ℕ) :
    Arrow.mk (collarInnerInclusion n) ⟶
      Arrow.mk (boundaryMinusBottomFaceInclusion n) :=
  Arrow.homMk (collarInnerToBoundaryMinusBottomFace n)
    (boundaryMinusTopVertexInclusion n) (by
      ext p : 1
      rfl)

end CellHomology
end Submission.SingularExcision
