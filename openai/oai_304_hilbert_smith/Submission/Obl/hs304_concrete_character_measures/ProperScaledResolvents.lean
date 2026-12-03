import Submission.Obl.hs304_concrete_character_measures.SheafScaledResolvents
import Submission.Obl.hs304_native_character_projectors_of_generator.ProperCharacterLocal
import Submission.Lib.HS304CompactSourceFunctors.DerivedLinear
import Submission.Lib.HS304FiniteLineExtension.ConstantLinear

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors
open Submission.Lib.HS304FiniteLineExtension
open Submission.Obl.hs304_native_character_projectors_of_generator.Character
open Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter
open scoped Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves
open scoped Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter

noncomputable section

local instance scaledDerived (Z : TopCat.{0}) : HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance scaledSheafLinear (Z : TopCat.{0}) : Linear ℝ (RealSheaf Z) := realSheafLinear Z
local instance scaledAmbientLinear (Z : TopCat.{0}) : Linear ℝ (Ambient Z) := ambientLinear Z
local instance scaledPushLinear {Z Z' : TopCat.{0}} (f : Z ⟶ Z') :
    (derivedPushforward (R := ℝ) f).Linear ℝ := derivedPush_linear f
local instance scaledPullLinear {Z Z' : TopCat.{0}} (f : Z ⟶ Z') :
    (derivedPullback (R := ℝ) f).Linear ℝ :=
  leftAdjoint_linear (derivedPullbackPushforwardAdjunction (R := ℝ) f)
local instance scaledSingleLinear (Z : TopCat.{0}) (q : ℤ) :
    (DerivedCategory.Plus.singleFunctor (RealSheaf Z) q).Linear ℝ :=
  plusSingleFunctor_linear Z q

/-- Restriction of the actual complex coefficient arrow preserves a real scalar. -/
theorem restrictScalars_map_real_smul (Z : TopCat.{0})
    {F G : TopCat.Sheaf (ModuleCat.{0} ℂ) Z} (a : F ⟶ G) (c : ℝ) :
    (moduleSheafRestrictScalars (algebraMap ℝ ℂ) Z).map ((c : ℂ) • a) =
      c • (moduleSheafRestrictScalars (algebraMap ℝ ℂ) Z).map a := by
  rfl

variable {p : ℕ} [Fact p.Prime] {X : Type} [TopologicalSpace X]
    [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X] [CompactSpace X] [T2Space X]
    {Z Z' : TopCat.{0}} [T2Space Z]
    (t : orbitBase (p := p) (X := X) ⟶ Z) (u : Z' ⟶ Z)

/-- The literal scalar restriction, single, proper image and pullback
chain preserves real multiples of complex coefficient arrows. -/
theorem properCharacter_map_real_smul
    {F G : TopCat.Sheaf (ModuleCat.{0} ℂ) (orbitBase (p := p) (X := X))}
    (a : F ⟶ G) (c : ℝ) :
    (properCharacterFunctor t u).map ((c : ℂ) • a) =
      c • (properCharacterFunctor t u).map a := by
  dsimp only [properCharacterFunctor, realDegreeZero, Functor.comp_map]
  rw [restrictScalars_map_real_smul, Functor.map_smul, Functor.map_smul, Functor.map_smul]

/-- A full-space inverse on the actual proper orbit object whenever
all literal character coefficients are nonzero. -/
def properSeparatedScaledInverseResolventIso (c : ℝ) (a : PowerRoot ℂ p)
    (hsep : ∀ b : PowerRoot ℂ p, (c : ℂ) * b.val⁻¹ - a.val⁻¹ ≠ 0) :
    properOrbitObject t u ≅ properOrbitObject t u :=
  properCoefficientModelIso t u ≪≫
    (properCharacterFunctor t u).mapIso
      (sheafScaledInverseResolventIso orbitCoefficientSheaf orbitGenerator p
        (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic (c : ℂ) a hsep) ≪≫
    (properCoefficientModelIso t u).symm

/-- The transported inverse is for the literal real scaled resolvent. -/
theorem properSeparatedScaledInverseResolventIso_hom (c : ℝ) (a : PowerRoot ℂ p)
    (hsep : ∀ b : PowerRoot ℂ p, (c : ℂ) * b.val⁻¹ - a.val⁻¹ ≠ 0) :
    (properSeparatedScaledInverseResolventIso t u c a hsep).hom =
      c • (properGeneratorIso t u).inv - (properScalarIso t u a).inv := by
  simp only [properSeparatedScaledInverseResolventIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, sheafScaledInverseResolventIso_hom, Functor.map_sub,
    properCharacter_map_real_smul, Preadditive.comp_sub, Preadditive.sub_comp,
    Linear.comp_smul, Linear.smul_comp, properGeneratorIso, properScalarIso,
    Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, sheafScalarIso, Category.assoc]

/-- The off-circle inverse resolvent on the actual proper orbit object. -/
def properScaledInverseResolventIso (c : ℝ) (hc : c * c ≠ 1) (a : PowerRoot ℂ p) :
    properOrbitObject t u ≅ properOrbitObject t u :=
  properSeparatedScaledInverseResolventIso t u c a
    (scaled_inverse_character_ne_zero p (Fact.out : p.Prime).pos c hc a)

theorem properScaledInverseResolventIso_hom (c : ℝ) (hc : c * c ≠ 1)
    (a : PowerRoot ℂ p) :
    (properScaledInverseResolventIso t u c hc a).hom =
      c • (properGeneratorIso t u).inv - (properScalarIso t u a).inv :=
  properSeparatedScaledInverseResolventIso_hom t u c a _

/-- The full-space actual proper resolvent is invertible off the real unit signs. -/
theorem proper_scaled_inverse_resolvent_isIso (c : ℝ) (hc : c * c ≠ 1)
    (a : PowerRoot ℂ p) : IsIso (c • (properGeneratorIso t u).inv - (properScalarIso t u a).inv) := by
  rw [← properScaledInverseResolventIso_hom t u c hc a]
  infer_instance

variable (P : ObjectProperty (Ambient Z')) [P.IsStableUnderRetracts]
    (hP : P (properOrbitObject t u))

/-- Spectral separation suffices for the full local resolvent. -/
theorem proper_local_scaled_inverse_resolvent_isIso_of_separated (c : ℝ)
    (a : PowerRoot ℂ p)
    (hsep : ∀ b : PowerRoot ℂ p, (c : ℂ) * b.val⁻¹ - a.val⁻¹ ≠ 0) :
    IsIso (c • (properLocalGenerator t u P hP).inv - (properLocalScalar t u P hP a).inv) := by
  let e : properLocalObject t u P hP ≅ properLocalObject t u P hP :=
    ObjectProperty.isoMk P (properSeparatedScaledInverseResolventIso t u c a hsep)
  have h : e.hom = c • (properLocalGenerator t u P hP).inv -
      (properLocalScalar t u P hP a).inv := by
    apply P.ι.map_injective
    exact properSeparatedScaledInverseResolventIso_hom t u c a hsep
  rw [← h]
  infer_instance

/-- For odd primary order the positive unit sign is the only obstruction. -/
theorem proper_local_scaled_inverse_resolvent_isIso_of_odd (hodd : Odd p)
    (c : ℝ) (hc : c ≠ 1) (a : PowerRoot ℂ p) :
    IsIso (c • (properLocalGenerator t u P hP).inv - (properLocalScalar t u P hP a).inv) :=
  proper_local_scaled_inverse_resolvent_isIso_of_separated t u P hP c a
    (scaled_inverse_character_ne_zero_of_odd p (Fact.out : p.Prime).pos hodd c hc a)

/-- The same actual inverse lives in the full native local category. -/
def properLocalScaledInverseResolventIso (c : ℝ) (hc : c * c ≠ 1)
    (a : PowerRoot ℂ p) : properLocalObject t u P hP ≅ properLocalObject t u P hP :=
  ObjectProperty.isoMk P (properScaledInverseResolventIso t u c hc a)

/-- Invertibility survives the full local lift with the literal local
scaled generator and scalar maps. -/
theorem proper_local_scaled_inverse_resolvent_isIso (c : ℝ) (hc : c * c ≠ 1)
    (a : PowerRoot ℂ p) :
    IsIso (c • (properLocalGenerator t u P hP).inv - (properLocalScalar t u P hP a).inv) := by
  have h : (properLocalScaledInverseResolventIso t u P hP c hc a).hom =
      c • (properLocalGenerator t u P hP).inv - (properLocalScalar t u P hP a).inv := by
    apply P.ι.map_injective
    exact properScaledInverseResolventIso_hom t u c hc a
  rw [← h]
  infer_instance

end
end Submission.Obl.hs304_concrete_character_measures
