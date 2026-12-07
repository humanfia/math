import Submission.Obl.hs304_local_verdier_theory_exists.GeometricCoefficientInputs
import Submission.Obl.hs304_local_verdier_theory_exists.NormalizedCoefficientBiduality

/-! The compact-cutoff evaluation on actual flabby sheaves descends to the
native bounded derived category, using all bounded-cohomology flabby models.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors
open Submission.Lib.HS304CategoricalForms

noncomputable section

local instance geometricDerivedT2 (X : TestSpace) : T2Space X.top := testSpace_t2 X
local instance geometricDerivedLC (X : TestSpace) : LocallyCompactSpace X.top := testSpace_locallyCompact X
local instance geometricDerivedSC (X : TestSpace) : SecondCountableTopology X.top := testSpace_secondCountable X
local instance geometricDerivedChoice (X : TestSpace) : HasDerivedCategory (RealSheaf X.top) := derivedChoice X.top
local instance geometricDerivedFlabbyAdditive (X : TestSpace) :
    (actualFlabbyBiduality X).functor.Additive := actualFlabbyBiduality_additive X

section CoefficientComparison

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (P : ObjectProperty C)

/-- The two actual routes from coefficient complexes to the derived category
are identified by Mathlib's native quotient comparisons. -/
def coefficientModelQuotientDerivedComparison :
    HomotopyCategory.quotient P.FullSubcategory (.up ℤ) ⋙
      coefficientModelInclusion P ⋙ DerivedCategory.Qh ≅
    P.ι.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (P.ι.mapHomotopyCategoryFactors (.up ℤ)) DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (P.ι.mapHomologicalComplex (.up ℤ))
      (DerivedCategory.quotientCompQhIso C)

end CoefficientComparison

/-- Actual raw-dual cohomological boundedness gives stability of the whole
bounded flabby homotopy model source, without bounds on its terms. -/
theorem actualFlabbyHomotopy_bounded (X : TestSpace) :
    ∀ K : (boundedCoefficientModels (Geometric.flasqueSheaves ℝ X.top)).FullSubcategory,
      boundedCoefficientModels (Geometric.flasqueSheaves ℝ X.top)
        ((homotopyBiduality (actualFlabbyBiduality X)).obj K.obj) := by
  intro K
  let P := Geometric.flasqueSheaves ℝ X.top
  let D := actualFlabbyBiduality X
  let I := K.obj.as
  let G := coefficientModelInclusion P ⋙ DerivedCategory.Qh
  have hI : DerivedCategory.TStructure.t.bounded
      (DerivedCategory.Q.obj ((P.ι.mapHomologicalComplex (.up ℤ)).obj I)) :=
    DerivedCategory.TStructure.t.bounded.prop_of_iso
      ((coefficientModelQuotientDerivedComparison P).app I) K.property
  have hdual := actualFlabbyDual_model_bounded_auto X I hI
  exact DerivedCategory.TStructure.t.bounded.prop_of_iso
    (((coefficientModelQuotientDerivedComparison P).app ((cochainDual D).obj (op I))).symm ≪≫
      G.mapIso ((bidualHomotopyComparison D).app (op I))) hdual

/-- All native derived denominators are preserved by the SAME bounded flabby
homotopy operation, with its compact-cutoff evaluation. -/
theorem actualFlabbyHomotopy_denominators (X : TestSpace) :
    ∀ ⦃K L : (boundedCoefficientModels (Geometric.flasqueSheaves ℝ X.top)).FullSubcategory⦄
      (f : K ⟶ L),
      IsIso ((boundedCoefficientDerivedFunctor (Geometric.flasqueSheaves ℝ X.top)).map f) →
      IsIso ((boundedCoefficientDerivedFunctor (Geometric.flasqueSheaves ℝ X.top)).map
        ((boundedCoefficientHomotopyBiduality (Geometric.flasqueSheaves ℝ X.top)
          (actualFlabbyBiduality X) (actualFlabbyHomotopy_bounded X)).map f)) := by
  intro K L f hf
  let P := Geometric.flasqueSheaves ℝ X.top
  let D := actualFlabbyBiduality X
  let G := coefficientModelInclusion P ⋙ DerivedCategory.Qh
  let q := HomotopyCategory.quotient P.FullSubcategory (.up ℤ)
  obtain ⟨g, hg⟩ := q.map_surjective f.hom
  have hf' : IsIso (G.map (q.map g)) := by
    rw [hg]
    exact (ObjectProperty.isIso_hom_iff _).mpr hf
  have hg' : IsIso (DerivedCategory.Q.map ((P.ι.mapHomologicalComplex (.up ℤ)).map g)) :=
    (NatIso.isIso_map_iff (coefficientModelQuotientDerivedComparison P) g).mp hf'
  have hdg := actualFlabbyDual_model_denominators_auto X g hg'
  have hdq : IsIso (G.map (q.map ((cochainDual D).map g.op))) :=
    (NatIso.isIso_map_iff (coefficientModelQuotientDerivedComparison P)
      ((cochainDual D).map g.op)).mpr hdg
  have hdh := (NatIso.isIso_map_iff
    (Functor.isoWhiskerRight (bidualHomotopyComparison D) G) g.op).mp hdq
  apply (ObjectProperty.isIso_hom_iff _).mp
  change IsIso (G.map ((homotopyBiduality D).map f.hom))
  rw [← hg]
  exact hdh

/-- Coherent weak biduality on the actual native bounded derived category.
Its evaluation is the descended compact-cutoff evaluation, with no reflexivity
hypothesis and no substitution of the double-dual map. -/
def actualBoundedDerivedBiduality (X : TestSpace) :
    Biduality (DerivedCategory.TStructure.t (C := RealSheaf X.top)).bounded.FullSubcategory :=
  boundedCoefficientBiduality (Geometric.flasqueSheaves ℝ X.top) (actualFlabbyBiduality X)
    (actualFlabbyHomotopy_bounded X)
    (fun F hF => @actualFlabby_contains_injectives X F hF)
    (actualFlabbyHomotopy_denominators X)

/-- The prescribed odd normalization of the SAME actual derived weak biduality.
Its evaluation is obtained from the genuine signed mirror complex. -/
def actualNormalizedBoundedDerivedBiduality (j : ℕ) (X : TestSpace) :
    Biduality (DerivedCategory.TStructure.t (C := RealSheaf X.top)).bounded.FullSubcategory :=
  normalizedBoundedCoefficientBidualityOfUnshifted
    (Geometric.flasqueSheaves ℝ X.top) (actualFlabbyBiduality X) j
    (fun F hF => @actualFlabby_contains_injectives X F hF)
    (actualFlabbyHomotopy_bounded X) (actualFlabbyHomotopy_denominators X)

end
end Submission.Obl.hs304_local_verdier_theory_exists
