-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/ProductCochainLocalComparison.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.ProductCochainPresheaf
import Submission.Lib.HS304TestTopology.ContractibleBasis

/-! The constant-fibre map is a sheaf quasi-isomorphism on a contractible open basis. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

namespace SingularProduct

open SingularCochainSheaf Submission.Lib.HS304TestTopology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (K : Type) [Field K] (F B : TopCat.{0})

def fibreProjectionHomotopyEquiv (U : Opens B) [ContractibleSpace U] :
    ContinuousMap.HomotopyEquiv ((Opens.map (compactProductProjection F B)).obj U) F :=
  (productSectionHomeomorph F B U).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl F).prodCongr
      (Classical.choice (ContractibleSpace.hequiv_unit U))).trans
        (Homeomorph.prodUnique F Unit).toHomotopyEquiv)

theorem fibreProjectionHomotopyEquiv_toFun (U : Opens B) [ContractibleSpace U] :
    TopCat.ofHom (fibreProjectionHomotopyEquiv F B U).toFun = fibreProjection F B U := rfl

theorem fibreProjection_cochain_quasiIso (U : Opens B) [ContractibleSpace U] :
    QuasiIso (nativeCochainPullback K (fibreProjection F B U)) := by
  rw [← fibreProjectionHomotopyEquiv_toFun F B U]
  exact nativeCochainPullback_quasiIso_of_homotopyEquiv K _

theorem comparisonMap_sections_quasiIso
    [TopologicalSpace.MetrizableSpace F] [TopologicalSpace.MetrizableSpace B]
    [DivisibleBy K ℤ] (U : Opens B) [ContractibleSpace U] :
    QuasiIso (((presheafSectionsFunctor K B U).mapHomologicalComplex (.up ℕ)).map
      (comparisonMap K F B)) := by
  rw [comparisonMap_sections]
  have := fibreProjection_cochain_quasiIso K F B U
  have := openNativeGlobalComparisonMap_quasiIso (TopCat.of (F × B))
    ((Opens.map (compactProductProjection F B)).obj U) K
  infer_instance

def sheafifiedComparisonMap :
    ((moduleSheafification K B).mapHomologicalComplex (.up ℕ)).obj
        (constantFibreCochainPresheafComplex K F B) ⟶
      ((moduleSheafification K B).mapHomologicalComplex (.up ℕ)).obj
        (productSheafCochainPresheafComplex K F B) :=
  ((moduleSheafification K B).mapHomologicalComplex (.up ℕ)).map (comparisonMap K F B)

/-- The specified product-projection map is a quasi-isomorphism after
actual sheafification on the base. No compactness assumption is used. -/
theorem sheafifiedComparisonMap_quasiIso
    [TopologicalSpace.MetrizableSpace F] [TopologicalSpace.MetrizableSpace B]
    [DivisibleBy K ℤ] (hB : HasContractibleOpenBasis B) :
    QuasiIso (sheafifiedComparisonMap K F B) := by
  apply sheafification_quasiIso_of_locally_quasiIso_nat
  intro x U hxU
  obtain ⟨V, hV, hxV, hVU, hVc⟩ := hB x U U.isOpen hxU
  let W : Opens B := ⟨V, hV⟩
  have : ContractibleSpace W := hVc
  exact ⟨W, hxV, hVU, comparisonMap_sections_quasiIso K F B W⟩

end

end SingularProduct

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
