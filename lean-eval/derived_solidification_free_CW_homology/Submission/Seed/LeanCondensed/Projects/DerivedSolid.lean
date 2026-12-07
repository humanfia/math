/-
Copyright (c) 2026 Dagur Asgeirsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dagur Asgeirsson
-/
-- Seed copy (Apache-2.0) of <link removed> @ 339ecc99fdc4bdb68ef248c16da0148dce61a639, file `LeanCondensed/Projects/DerivedSolid.lean`.
-- Changed for the derived_solidification_free_CW_homology seed package: C1 module path / no module system; C4 kept only the sorry-free part (enoughProjectives_of_projective_separator_shrink, MonoidalPreadditive Solid, solidificationComplexes, solidificationToDerived, the degreewise tensor/ihom functors, derivedTensorUnit, solid_enoughProjectives); C2/C3 dropped DLightCondAb, DSolid, derivedInclusion (ChallengeDeps) and inclusionComplexes / derivedInclusionFactors / derivedInclusionComparison / derivedInclusion_isRightDerivedFunctor (Solution.lean) and the local HasDerivedCategory.standard instance (ChallengeDeps has global ones); the upstream text is not shipped with this seed; C2/C3 code rewrites (P ℤ -> P etc.; solidification -> lcSolidification). See NOTICE.md in this directory.

import Submission.Seed.LeanCondensed.Projects.SolidProjectiveGenerator
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Generator.Preadditive

/-!
# Derived light solid abelian groups: what this seed copy keeps

The upstream file is a scaffold for the derived theory of light solid abelian groups; the author's
unfinished parts of it (existence of the total left derived functor of solidification, the
degreewise adjunction on cochain complexes, the absoluteness instances, the derived adjunction,
K-flat tensor data and the two-variable derived tensor product) are NOT in this seed copy, and the
two-variable localization scaffold the upstream docstring pointed to is not shipped either. Do not
reconstruct them from memory (one general lemma of that scaffold is likely false as stated for
unbounded complexes). Everything below is proved:

* `CategoryTheory.enoughProjectives_of_projective_separator_shrink`: a projective separator gives
  enough projectives;
* the additive / colimit-preserving instances for `tensorLeft` and `tensorRight` on `Solid`, and
  `MonoidalPreadditive Solid`;
* `LightCondensed.Solid.solidificationComplexes` (solidification applied degreewise to cochain
  complexes) and `solidificationToDerived` (followed by the localization to `DSolid`);
* the degreewise functors `solidTensorComplex`, `tensorRightComplexes`, `tensorRightToDerived`,
  `ihomComplexes`, `ihomToDerived`, and `derivedTensorUnit : DSolid`;
* `LightCondensed.Solid.solid_enoughProjectives : EnoughProjectives Solid`.
-/

noncomputable section

universe w v u

open CategoryTheory Functor Limits LightCondensed MonoidalCategory MonoidalClosed

namespace CategoryTheory

set_option backward.isDefEq.respectTransparency false in
/-- A projective separator gives enough projectives.  The coproduct is indexed by `Shrink (G ⟶ X)`
so that this applies in locally small categories whose hom types are not themselves small enough for
available coproducts. -/
lemma enoughProjectives_of_projective_separator_shrink {C : Type u} [Category.{v} C]
    [LocallySmall.{w} C] (G : C) [Projective G] (hG : IsSeparator G)
    [∀ X : C, HasCoproduct (fun _ : Shrink (G ⟶ X) => G)] : EnoughProjectives C := by
  refine ⟨fun X => ⟨{
    p := ∐ fun _ : Shrink (G ⟶ X) => G,
    projective := by
      constructor
      intro E Y f e he
      letI : Epi e := he
      refine ⟨Limits.Sigma.desc fun i : Shrink (G ⟶ X) =>
        Projective.factorThru (Limits.Sigma.ι (fun _ : Shrink (G ⟶ X) => G) i ≫ f) e, ?_⟩
      apply colimit.hom_ext
      intro i
      simp
    f := Limits.Sigma.desc fun i : Shrink (G ⟶ X) => (equivShrink (G ⟶ X)).symm i,
    epi := by
      constructor
      intro Y u v huv
      refine hG.def u v ?_
      intro h
      have hh := congrArg (fun e => Limits.Sigma.ι (fun _ : Shrink (G ⟶ X) => G)
        (equivShrink (G ⟶ X) h) ≫ e) huv
      simpa [Category.assoc] using hh }⟩⟩

end CategoryTheory

namespace LightCondensed
namespace Solid

instance (X : Solid) : PreservesColimits (tensorRight X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

instance (X : Solid) : (tensorLeft X).Additive :=
  haveI := preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorLeft X)
  additive_of_preservesBinaryBiproducts _

instance (X : Solid) : (tensorRight X).Additive :=
  haveI := preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorRight X)
  additive_of_preservesBinaryBiproducts _

instance : MonoidalPreadditive Solid where
  whiskerLeft_zero {X Y Z} := Functor.map_zero (tensorLeft X) Y Z
  zero_whiskerRight {X Y Z} := Functor.map_zero (tensorRight X) Y Z
  whiskerLeft_add {X Y Z} f g := by
    change (tensorLeft X).map (f + g) = (tensorLeft X).map f + (tensorLeft X).map g
    simpa using (map_add (F := tensorLeft X) (f := f) (g := g))
  add_whiskerRight {X Y Z} f g := by
    change (tensorRight X).map (f + g) = (tensorRight X).map f + (tensorRight X).map g
    simpa using (map_add (F := tensorRight X) (f := f) (g := g))

/-- Solidification applied degreewise to cochain complexes. -/
noncomputable abbrev solidificationComplexes :
    CochainComplex LightCondAb ℤ ⥤ CochainComplex Solid ℤ :=
  lcSolidification.mapHomologicalComplex (ComplexShape.up ℤ)

/-- Degreewise solidification followed by localization to the derived category of solid objects. -/
noncomputable abbrev solidificationToDerived :
    CochainComplex LightCondAb ℤ ⥤ DSolid :=
  solidificationComplexes ⋙ DerivedCategory.Q

/-- The tensor product bifunctor on cochain complexes of solid abelian groups. -/
noncomputable abbrev solidTensorComplex :
    CochainComplex Solid ℤ ⥤ CochainComplex Solid ℤ ⥤ CochainComplex Solid ℤ :=
  curriedTensor (CochainComplex Solid ℤ)

/-- Tensoring on the right by a solid object, applied degreewise to cochain complexes. -/
noncomputable abbrev tensorRightComplexes (A : Solid) :
    CochainComplex Solid ℤ ⥤ CochainComplex Solid ℤ :=
  (tensorRight A).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Degreewise right tensoring by a solid object, followed by localization. -/
noncomputable abbrev tensorRightToDerived (A : Solid) :
    CochainComplex Solid ℤ ⥤ DSolid :=
  tensorRightComplexes A ⋙ DerivedCategory.Q

/-- Internal Hom out of a fixed solid object, applied degreewise to cochain complexes. -/
noncomputable abbrev ihomComplexes (A : Solid) :
    CochainComplex Solid ℤ ⥤ CochainComplex Solid ℤ :=
  (ihom A).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Degreewise internal Hom out of a fixed solid object, followed by localization. -/
noncomputable abbrev ihomToDerived (A : Solid) :
    CochainComplex Solid ℤ ⥤ DSolid :=
  ihomComplexes A ⋙ DerivedCategory.Q

/-- The unit object for the eventual derived tensor product on `DSolid`. -/
noncomputable abbrev derivedTensorUnit : DSolid :=
  (DerivedCategory.singleFunctor Solid 0).obj (𝟙_ Solid)

/-- Solid abelian groups have enough projective objects, using the explicit projective generator. -/
instance solid_enoughProjectives : EnoughProjectives Solid :=
  enoughProjectives_of_projective_separator_shrink solidProjectiveGenerator
    solidProjectiveGenerator_isSeparator

end Solid
end LightCondensed