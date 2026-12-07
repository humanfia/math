-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ExcisionQuotient.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/OpenExcision.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.CanonicalTopology.Topology.Homology.TwoSetSmallChains
import Submission.DG.External.CanonicalTopology.Topology.Homology.ChainCokernelElements

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ExcisionQuotient.lean ======
section


/-! # The exact original relative-quotient identification for a pair of subspaces -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

/-- The original relative complex of B modulo B ∩ A maps to the SAME
two-set small complex modulo the original chains on A. -/
def integralExcisionSmallMap (A B : Set X) :
    integralRelativeChains (subspaceIntersection A B) ⟶ integralSmallRelativeChains (twoSetCover A B) false :=
  cokernel.map _ _
    (integralSingularChainMap (singularPairRestriction (singularSubspaceInclusion B)
      (subspaceIntersection_mapsTo A B)))
    (integralSingularChainToSmall (twoSetCover A B) true)
    (integralSingularTwoSetSmall_square A B)

/-- This map of ORIGINAL quotient complexes is an actual isomorphism.
The proof uses exact carrier intersection and decomposition of actual small
chains. No openness or excision conclusion is assumed. -/
instance integralExcisionSmallMap_isIso (A B : Set X) :
    IsIso (integralExcisionSmallMap A B) := by
  unfold integralExcisionSmallMap
  apply isIso_chainCokernelMap_of_representatives _ _
    (integralSingularChainMap (singularPairRestriction (singularSubspaceInclusion B)
      (subspaceIntersection_mapsTo A B))) _ (integralSingularTwoSetSmall_square A B)
  · intro n c b hb
    have he := congrArg Subtype.val hb
    change (integralSingularChainMap (singularSubspaceInclusion A)).f n b =
      (integralSingularChainMap (singularSubspaceInclusion B)).f n c at he
    have hcA : (integralSingularChainMap (singularSubspaceInclusion B)).f n c ∈
        integralSingularChainsIn n A := by
      rw [← he, integralSingularChainsIn_eq_range]
      exact ⟨b, rfl⟩
    have hc := (integralSingularChainsIn_subspace_iff n A B c).mpr hcA
    rw [integralSingularChainsIn_eq_range] at hc
    exact hc
  · intro n d
    obtain ⟨a, b, hab⟩ := integralSingularTwoSetSmallChains_decompose n A B d
    refine ⟨b, a, ?_⟩
    apply Subtype.ext
    change (integralSingularChainMap (singularSubspaceInclusion A)).f n a =
      d.val - (integralSingularChainMap (singularSubspaceInclusion B)).f n b
    rw [← hab]
    abel

set_option backward.isDefEq.respectTransparency false in
/-- Composing with the small-relative comparison recovers the SAME
original relative pair map (B,B ∩ A) → (X,A), exactly. -/
theorem integralExcisionSmallMap_comparison (A B : Set X) :
    integralExcisionSmallMap A B ≫ integralSmallRelativeComparison (twoSetCover A B) false =
      integralRelativeChainMap (singularSubspaceInclusion B) (subspaceIntersection_mapsTo A B) := by
  apply (cancel_epi (cokernel.π (integralSingularChainMap
    (singularSubspaceInclusion (subspaceIntersection A B))))).mp
  simp only [Category.assoc, integralExcisionSmallMap, integralSmallRelativeComparison,
    integralRelativeChainMap, cokernel.π_desc_assoc, cokernel.π_desc]
  rw [← Category.assoc, integralSingularChainToSmall_inclusion]
  rfl

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ExcisionQuotient.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/OpenExcision.lean ======
section


/-! # Excision for the original integral relative singular homology -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

/-- For two original open subspaces covering X, the SAME original pair
inclusion (B,B ∩ A) → (X,A) is a quasi-isomorphism of relative complexes.
This is proved by the exact quotient identification and actual subdivision. -/
theorem integralRelativeChainMap_openExcision (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ) :
    QuasiIso (integralRelativeChainMap (singularSubspaceInclusion B) (subspaceIntersection_mapsTo A B)) := by
  have hU : ∀ i, IsOpen (twoSetCover A B i) := by
    intro i
    cases i with
    | false => exact hA
    | true => exact hB
  have hc : ∀ x, ∃ i, x ∈ twoSetCover A B i := by
    intro x
    have hx : x ∈ A ∪ B := hcover.symm ▸ mem_univ x
    rcases hx with hx | hx
    · exact ⟨false, hx⟩
    · exact ⟨true, hx⟩
  let := integralSmallRelativeComparison_quasiIso (twoSetCover A B) false hU hc
  rw [← integralExcisionSmallMap_comparison]
  infer_instance

/-- The excision isomorphism is induced by the SAME actual relative pair
map, in every degree of the original integral singular homology. -/
def integralRelativeOpenExcisionIso (n : ℕ) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ) :
    integralRelativeHomology n (subspaceIntersection A B) ≅ integralRelativeHomology n A := by
  letI := integralRelativeChainMap_openExcision A B hA hB hcover
  exact asIso (HomologicalComplex.homologyMap
    (integralRelativeChainMap (singularSubspaceInclusion B) (subspaceIntersection_mapsTo A B)) n)

/-- Its homomorphism is the original relative homology map, exactly. -/
theorem integralRelativeOpenExcisionIso_hom (n : ℕ) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ) :
    (integralRelativeOpenExcisionIso n A B hA hB hcover).hom.hom =
      integralRelativeHomologyMap n (singularSubspaceInclusion B) (subspaceIntersection_mapsTo A B) := rfl

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/OpenExcision.lean ======
