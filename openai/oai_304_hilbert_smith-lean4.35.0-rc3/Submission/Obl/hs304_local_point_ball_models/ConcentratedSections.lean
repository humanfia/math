import Submission.Obl.hs304_local_point_ball_models.FreeOpenSections
import Submission.Obl.hs304_semialgebraic_sphere_duality.SingleTriangles
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_point_ball_models

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

local instance concentratedSectionsChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance concentratedSectionsAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X
local instance concentratedSectionsSingleFaithful (X : TopCat.{0}) (q : ℤ) :
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).Faithful :=
  Functor.Faithful.of_comp_iso (DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) q)
local instance concentratedSectionsSingleFull (X : TopCat.{0}) (q : ℤ) :
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).Full :=
  Functor.Full.of_comp_faithful_iso (DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) q)
local instance concentratedSectionsSingleLinear (X : TopCat.{0}) (q : ℤ) :
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).Linear ℝ := by
  constructor
  intro A B f r
  apply DerivedCategory.Plus.ι.map_injective
  change (DerivedCategory.singleFunctor (RealSheaf X) q).map (r • f) =
    r • (DerivedCategory.singleFunctor (RealSheaf X) q).map f
  exact Functor.map_smul _ r f

/-- The actual bounded-below single embedding identifies the coefficient Hom modules. -/
def plusSingleHomLinearEquiv (X : TopCat.{0}) (q : ℤ) (A B : RealSheaf X) :
    (A ⟶ B) ≃ₗ[ℝ]
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj A ⟶
        (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj B) where
  toEquiv := Equiv.ofBijective (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).map
    ⟨Functor.map_injective _, Functor.map_surjective _⟩
  map_add' f g := (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).map_add
  map_smul' r f := by
    change (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).map (r • f) =
      r • (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).map f
    exact Functor.map_smul _ r f

theorem plusSingleHomLinearEquiv_symm_precomp (X : TopCat.{0}) (q : ℤ)
    (A B C : RealSheaf X) (f : A ⟶ B)
    (g : (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj B ⟶
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj C) :
    (plusSingleHomLinearEquiv X q A C).symm
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) q).map f ≫ g) =
        f ≫ (plusSingleHomLinearEquiv X q B C).symm g := by
  apply (plusSingleHomLinearEquiv X q A C).injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).map
    (f ≫ (plusSingleHomLinearEquiv X q B C).symm g)
  rw [Functor.map_comp]
  change _ = (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).map f ≫
    plusSingleHomLinearEquiv X q B C ((plusSingleHomLinearEquiv X q B C).symm g)
  rw [LinearEquiv.apply_symm_apply]

/-- A concentrated derived object, shifted to degree zero, is its sole cohomology sheaf. -/
def concentratedShiftSingleIso (X : TopCat.{0}) (A : Ambient X) (q : ℤ)
    (hc : ∀ r : ℤ, r ≠ q → IsZero (cohomologySheaf X A r)) :
    A⟦q⟧ ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
      (cohomologySheaf X A q) :=
  (shiftFunctor _ q).mapIso (Classical.choice
    (Submission.Obl.hs304_semialgebraic_sphere_duality.plus_iso_single_of_homology A q hc)) ≪≫
      ((DerivedCategory.Plus.singleFunctors (RealSheaf X)).shiftIso q 0 q (by omega)).app
        (cohomologySheaf X A q)

/-- Maps from a canonical open test into a concentrated derived object are its sections. -/
def concentratedFreeOpenSectionsLinearEquiv (X : TopCat.{0}) (A : Ambient X) (q : ℤ)
    (hc : ∀ r : ℤ, r ≠ q → IsZero (cohomologySheaf X A r)) (U : Opens X) :
    ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
      ((freeOpenSheafFunctor X).obj U) ⟶ A⟦q⟧) ≃ₗ[ℝ]
        (cohomologySheaf X A q).obj.obj (op U) :=
  (Linear.homCongr ℝ (Iso.refl _) (concentratedShiftSingleIso X A q hc)).trans
    ((plusSingleHomLinearEquiv X 0 ((freeOpenSheafFunctor X).obj U)
      (cohomologySheaf X A q)).symm.trans
        (freeOpenSheafSectionsLinearEquiv X U (cohomologySheaf X A q)))

/-- The derived section identification respects every open restriction. -/
theorem concentratedFreeOpenSectionsLinearEquiv_naturality (X : TopCat.{0})
    (A : Ambient X) (q : ℤ)
    (hc : ∀ r : ℤ, r ≠ q → IsZero (cohomologySheaf X A r))
    {U V : Opens X} (a : U ⟶ V)
    (h : (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
      ((freeOpenSheafFunctor X).obj V) ⟶ A⟦q⟧) :
    concentratedFreeOpenSectionsLinearEquiv X A q hc U
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map
        ((freeOpenSheafFunctor X).map a) ≫ h) =
      (cohomologySheaf X A q).obj.map a.op
        (concentratedFreeOpenSectionsLinearEquiv X A q hc V h) := by
  simp only [concentratedFreeOpenSectionsLinearEquiv, LinearEquiv.trans_apply,
    Linear.homCongr_apply, Iso.refl_inv, Category.id_comp]
  rw [Category.assoc, plusSingleHomLinearEquiv_symm_precomp,
    freeOpenSheafSectionsLinearEquiv_naturality]

end

end Submission.Obl.hs304_local_point_ball_models
