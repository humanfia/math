-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/SingularCochainPlusResolution.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.NonnegativeComplexPlus
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainResolution
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainFlasque
import Submission.Lib.HS304TestTopology.DerivedCanonicalConstants
import Submission.Lib.HS304SheafCharacters.CompactSectionExtension
import Submission.Lib.HS304SheafCharacters.CompactExtensionSums
import Submission.Lib.HS304SheafCharacters.GodementFlasque
import Submission.Obl.hs304_compact_source_bounded.LocalExactness

/-! The normalized flasque resolution inside the actual bounded-below category. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits
open scoped Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

namespace SingularCochainSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (R : Type) [CommRing R] (X : TopCat.{0})

abbrev sheafPlusComplex : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{0} R) X) :=
  nonnegativeComplexPlus.obj (sheafComplex R X)

/-- The extension of the nonnegative single complex has the accepted
degree-zero-plus object as its specified endpoint. -/
def singlePlusComparison (A : TopCat.Sheaf (ModuleCat.{0} R) X) :
    nonnegativeComplexPlus.obj
        ((CochainComplex.single₀ (TopCat.Sheaf (ModuleCat.{0} R) X)).obj A) ≅
      Submission.Lib.HS304TestTopology.degreeZeroPlusObject R X A :=
  (CochainComplex.Plus.ι _).preimageIso
    (HomologicalComplex.extendSingleIso (ComplexShape.embeddingUpIntGE 0) A 0 0 (by simp))

/-- The same coefficient-one resolution, extended by zero in negative degrees. -/
def plusResolutionMap :
    Submission.Lib.HS304TestTopology.degreeZeroPlusObject R X
        (Submission.Lib.HS304TestTopology.constantModuleSheaf R (ModuleCat.of R R) X) ⟶
      sheafPlusComplex R X :=
  (singlePlusComparison R X _).inv ≫ nonnegativeComplexPlus.map (resolutionMap R X)

variable (K : Type) [Field K]

theorem plusResolutionMap_quasiIso
    (hX : Submission.Lib.HS304TestTopology.HasContractibleOpenBasis X) :
    QuasiIso (plusResolutionMap K X).hom := by
  have : QuasiIso (resolutionMap K X) := resolutionMap_quasiIso K X hX
  have : QuasiIso ((nonnegativeComplexPlus.map (resolutionMap K X)).hom) := by
    change QuasiIso (HomologicalComplex.extendMap (resolutionMap K X)
      (ComplexShape.embeddingUpIntGE 0))
    infer_instance
  change QuasiIso ((singlePlusComparison K X _).inv.hom ≫
    (nonnegativeComplexPlus.map (resolutionMap K X)).hom)
  infer_instance

/-- Each actual term of the extended resolution is flasque.
The negative terms are zero; the nonnegative terms are the flasque sheaves
proved above. -/
theorem sheafPlusComplex_isFlasque [TopologicalSpace.MetrizableSpace X] (n : ℤ) :
    TopCat.Sheaf.IsFlasque ((sheafPlusComplex K X).obj.X n) := by
  let e := ComplexShape.embeddingUpIntGE 0
  change TopCat.Sheaf.IsFlasque (((sheafComplex K X).extend e).X n)
  by_cases h : ∃ a, e.f a = n
  · obtain ⟨a, ha⟩ := h
    have : TopCat.Sheaf.IsFlasque ((sheafComplex K X).X a) :=
      cochainSheaf_isFlasque_of_metrizable K X a
    exact Submission.Obl.hs304_compact_source_bounded.moduleSheaf_isFlasque_of_retract
      (Retract.ofIso ((sheafComplex K X).extendXIso e ha))
  · have : Injective (((sheafComplex K X).extend e).X n) :=
      ((sheafComplex K X).isZero_extend_X e n (fun a ha => h ⟨a, ha⟩)).injective
    exact Submission.Obl.hs304_compact_source_bounded.injective_moduleSheaf_isFlasque _

/-- In particular each actual term has compact section extension. -/
theorem sheafPlusComplex_compactExtension [TopologicalSpace.MetrizableSpace X] (n : ℤ) :
    Submission.Lib.HS304SheafCharacters.HasCompactSectionExtension
      ((sheafPlusComplex K X).obj.X n) := by
  have := sheafPlusComplex_isFlasque X K n
  exact Submission.Lib.HS304SheafCharacters.hasCompactSectionExtension_of_isFlasque _

end

end SingularCochainSheaf

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
