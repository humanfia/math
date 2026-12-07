-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/SingularCochainResolution.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainAugmentation
import Mathlib.Algebra.Homology.SingleHomology

/-! The normalized singular-cochain resolution of the canonical constant sheaf. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

namespace SingularCochainSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (R : Type) [CommRing R]

theorem sheafAugmentation_differential (X : TopCat.{0}) :
    sheafAugmentation R X ≫ (sheafComplex R X).d 0 1 = 0 := by
  let E := moduleSheafification R X
  have hd : (presheafComplex R X).d 0 1 = differential R X 0 :=
    CochainComplex.of_d (presheaf R X) (differential R X) 0
  change E.map (augmentation R X) ≫ E.map ((presheafComplex R X).d 0 1) = 0
  rw [hd, ← E.map_comp, augmentation_differential, E.map_zero]

/-- The specified coefficient-one augmentation, as a map of actual complexes. -/
def resolutionMap (X : TopCat.{0}) :
    (CochainComplex.single₀ (TopCat.Sheaf (ModuleCat.{0} R) X)).obj
        (Submission.Lib.HS304TestTopology.constantModuleSheaf R (ModuleCat.of R R) X) ⟶
      sheafComplex R X :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨sheafAugmentation R X, sheafAugmentation_differential R X⟩

theorem resolutionMap_f_zero (X : TopCat.{0}) :
    (resolutionMap R X).f 0 = sheafAugmentation R X :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

theorem resolutionMap_quasiIsoAt_zero (X : TopCat.{0})
    (hX : Submission.Lib.HS304TestTopology.HasContractibleOpenBasis X) :
    QuasiIsoAt (resolutionMap R X) 0 := by
  rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
  · let E := moduleSheafification R X
    let e : ShortComplex.mk ((resolutionMap R X).f 0) ((sheafComplex R X).d 0 1)
          (by rw [resolutionMap_f_zero]; exact sheafAugmentation_differential R X) ≅
        (augmentedComplex R X).map E :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by
          change (𝟙 _) ≫ E.map (augmentation R X) = (resolutionMap R X).f 0 ≫ 𝟙 _
          simp only [Category.id_comp, Category.comp_id, resolutionMap_f_zero]
          rfl)
        (by
          change (𝟙 _) ≫ E.map (differential R X 0) =
            E.map ((presheafComplex R X).d 0 1) ≫ 𝟙 _
          simp only [Category.id_comp, Category.comp_id]
          exact (congrArg E.map
            (CochainComplex.of_d (presheaf R X) (differential R X) 0)).symm)
    exact (ShortComplex.exact_and_mono_f_iff_of_iso e).mpr
      ⟨sheaf_augmented_exact R X hX, sheaf_augmentation_mono R X⟩
  all_goals first | rfl | exact (sheafComplex R X).shape 0 0 (by decide)

variable (K : Type) [Field K]

/-- On a contractible open basis, the canonical constant sheaf is
quasi-isomorphic to the actual singular-cochain sheaf complex. -/
theorem resolutionMap_quasiIso (X : TopCat.{0})
    (hX : Submission.Lib.HS304TestTopology.HasContractibleOpenBasis X) :
    QuasiIso (resolutionMap K X) := by
  constructor
  intro n
  cases n with
  | zero => exact resolutionMap_quasiIsoAt_zero K X hX
  | succ n =>
    apply (quasiIsoAt_iff_exactAt _ _
      (CochainComplex.exactAt_succ_single_obj _ n)).mpr
    exact sheafComplex_exactAt_succ K X hX n

end

end SingularCochainSheaf

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
