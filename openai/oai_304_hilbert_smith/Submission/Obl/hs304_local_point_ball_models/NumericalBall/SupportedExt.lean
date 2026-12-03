-- Adapted from this LOT tree, obligation o202, session x0838, commit 30efcdd305b0, Submission/Obl/hs304_closed_ball_costalk_vanishing/SupportedExt.lean.
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.PointSections
import Mathlib.CategoryTheory.Abelian.Injective.Ext

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_point_ball_models.NumericalBall

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open CochainComplex.HomComplex

noncomputable section

/-- Exactness on supported sections of an injective resolution gives vanishing
of the actual sheaf Ext group from the point sheaf. -/
theorem point_ext_subsingleton_of_supported_exact (X : TopCat.{0}) [T2Space X]
    [HasExt (RealSheaf X)] (z : X) (Y : RealSheaf X) (I : InjectiveResolution Y) (k : ℕ)
    (H : ∀ s : (I.cochainComplex.X (k : ℤ)).obj.obj (op ⊤),
      (I.cochainComplex.d (k : ℤ) (k + 1)).hom.app (op ⊤) s = 0 →
      (I.cochainComplex.X (k : ℤ)).obj.map
        (homOfLE (le_top : puncturedOpen X z ≤ ⊤)).op s = 0 →
      ∃ u : (I.cochainComplex.X ((k : ℤ) - 1)).obj.obj (op ⊤),
        (I.cochainComplex.d ((k : ℤ) - 1) k).hom.app (op ⊤) u = s ∧
        (I.cochainComplex.X ((k : ℤ) - 1)).obj.map
          (homOfLE (le_top : puncturedOpen X z ≤ ⊤)).op u = 0) :
    Subsingleton (Abelian.Ext (pointSheaf X z) Y k) := by
  refine subsingleton_of_forall_eq 0 (fun α => ?_)
  apply I.extEquivCohomologyClass.injective
  rw [I.extEquivCohomologyClass_zero]
  obtain ⟨c, hc⟩ := (I.extEquivCohomologyClass α).mk_surjective
  rw [← hc]
  obtain ⟨f, hf, rfl⟩ := Cocycle.fromSingleMk_surjective c (k : ℤ) (zero_add _)
    ((k : ℤ) + 1) rfl
  rw [CohomologyClass.mk_eq_zero_iff,
    Cocycle.fromSingleMk_mem_coboundaries_iff f (zero_add _) ((k : ℤ) + 1) rfl hf
      ((k : ℤ) - 1) (by omega)]
  let s := (pointHomSupportedSectionEquiv X z (I.cochainComplex.X (k : ℤ))) f
  have hs : (I.cochainComplex.d (k : ℤ) (k + 1)).hom.app (op ⊤) s.val = 0 := by
    change (((pointSheafLCIso X z).inv ≫ f) ≫
      I.cochainComplex.d (k : ℤ) (k + 1)).hom.app (op ⊤) (pointLCOne X z) = 0
    rw [Category.assoc, hf, comp_zero]
    rfl
  obtain ⟨u, hdu, hu⟩ := H s.val hs s.property
  let us : SupportedSection X z (I.cochainComplex.X ((k : ℤ) - 1)) := ⟨u, hu⟩
  let e := pointHomSupportedSectionEquiv X z (I.cochainComplex.X ((k : ℤ) - 1))
  let g := e.symm us
  refine ⟨g, ?_⟩
  apply (pointHomSupportedSectionEquiv X z (I.cochainComplex.X (k : ℤ))).injective
  apply Subtype.ext
  rw [pointHomSupportedSectionEquiv_comp_val]
  have hg : (e g).val = u := congrArg Subtype.val (e.apply_symm_apply us)
  rw [hg]
  exact hdu

local instance supportedExtDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- Supported-section exactness implies the literal nonnegative-degree costalk
vanishing, with the source and target in the frozen theorem. -/
theorem point_costalk_of_supported_exact (X : TopCat.{0}) [T2Space X]
    (z : X) (I : InjectiveResolution (realConstant X)) (k : ℕ)
    (H : ∀ s : (I.cochainComplex.X (k : ℤ)).obj.obj (op ⊤),
      (I.cochainComplex.d (k : ℤ) (k + 1)).hom.app (op ⊤) s = 0 →
      (I.cochainComplex.X (k : ℤ)).obj.map
        (homOfLE (le_top : puncturedOpen X z ≤ ⊤)).op s = 0 →
      ∃ u : (I.cochainComplex.X ((k : ℤ) - 1)).obj.obj (op ⊤),
        (I.cochainComplex.d ((k : ℤ) - 1) k).hom.app (op ⊤) u = s ∧
        (I.cochainComplex.X ((k : ℤ) - 1)).obj.map
          (homOfLE (le_top : puncturedOpen X z ≤ ⊤)).op u = 0) :
    Subsingleton ((derivedPush
      (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstantComplex TestSpace.point.top) ⟶ (realConstantComplex X)⟦(k : ℤ)⟧) := by
  letI : HasExt (RealSheaf X) := hasExt_of_hasDerivedCategory (RealSheaf X)
  exact (point_costalk_subsingleton_iff_ext X z k).mpr
    (point_ext_subsingleton_of_supported_exact X z (realConstant X) I k H)

end
end Submission.Obl.hs304_local_point_ball_models.NumericalBall
