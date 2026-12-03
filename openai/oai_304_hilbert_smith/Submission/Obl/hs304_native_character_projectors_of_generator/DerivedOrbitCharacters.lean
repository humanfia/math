-- Adapted from this LOT tree, obligation o215, session x0775, commit 9ea454d.
-- Original source: Submission/Obl/hs304_canonical_orbit_spectral_forms/DerivedOrbitCharacters.lean.
-- Earlier source attributions are retained below.
-- Adapted from this LOT tree, o004/x0111, commit 23dc94aa2ee1,
-- Submission/Obl/hs304_local_exclusion/DerivedOrbitCharacters.lean.
import Submission.Lib.HS304DerivedSheaves.DerivedSheaves
import Submission.Lib.HS304CoefficientSheaf.OrbitDirectImage
import Submission.Lib.HS304DerivedSheaves.ExactDerived
import Submission.Lib.HS304SheafCharacters.RealCharacterSheaf
import Submission.Lib.HS304SheafCharacters.SheafCharacterProjectors

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# Character projectors on the actual derived orbit image

The ordinary character sheaves and their projectors are from x0100, branch
89cc1ab. The accepted exactness of ordinary compact profinite direct image identifies the actual bounded-below
derived image of the canonical real coefficient plane with their degree-zero
model. This constructs projectors in the derived category itself. No duality
pairing or self-adjointness is asserted in this module.
-/

namespace Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter

open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

open scoped Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter
open scoped Submission.Lib.HS304DerivedSheaves

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304DerivedSheaves

noncomputable section

/-- An additive functor followed by an actual object isomorphism transports
endomorphisms, with all object types normalized in this generic construction. -/
def transportEnd {C B : Type*} [Category* C] [Category* B] [Preadditive C] [Preadditive B]
    (F : C ⥤ B) [F.Additive] {A : C} {Y : B} (e : Y ≅ F.obj A) :
    (A ⟶ A) →+ (Y ⟶ Y) where
  toFun a := e.hom ≫ F.map a ≫ e.inv
  map_zero' := by simp
  map_add' a b := by simp only [F.map_add, Preadditive.add_comp, Preadditive.comp_add]

@[simp] theorem transportEnd_id {C B : Type*} [Category* C] [Category* B]
    [Preadditive C] [Preadditive B] (F : C ⥤ B) [F.Additive] {A : C} {Y : B}
    (e : Y ≅ F.obj A) : transportEnd F e (𝟙 A) = 𝟙 Y := by
  simp [transportEnd]

theorem transportEnd_comp {C B : Type*} [Category* C] [Category* B]
    [Preadditive C] [Preadditive B] (F : C ⥤ B) [F.Additive] {A : C} {Y : B}
    (e : Y ≅ F.obj A) (a b : A ⟶ A) :
    transportEnd F e (a ≫ b) = transportEnd F e a ≫ transportEnd F e b := by
  simp [transportEnd, Category.assoc]

variable {p : ℕ} [Fact p.Prime] {X : Type} [TopologicalSpace X]
  [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X]

abbrev projection : TopCat.of X ⟶ orbitBase (p := p) (X := X) :=
  TopCat.ofHom (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) X)

/-- Mathlib's canonical constant real coefficient plane. -/
abbrev coefficientSheaf : CoeffSheaf ℝ (TopCat.of X) :=
  (constantSheaf (Opens.grothendieckTopology (TopCat.of X)) (ModuleCat.{0} ℝ)).obj
    realComplexPlaneModule

/-- The ordinary complex character projector, before changing coefficients. -/
def complexProjector (S : Set (PowerRoot ℂ p)) :
    orbitCoefficientSheaf (p := p) (X := X) ⟶ orbitCoefficientSheaf :=
  sheafCharacterProjector orbitCoefficientSheaf orbitGenerator p (Fact.out : p.Prime).pos
    orbitCoefficientStalk_locally_periodic S

theorem complexProjector_empty : complexProjector (p := p) (X := X) ∅ = 0 := by
  apply sheaf_hom_ext_on_characters orbitCoefficientSheaf orbitGenerator p
    (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic
  intro a
  simp [complexProjector]

theorem complexProjector_univ : complexProjector (p := p) (X := X) Set.univ = 𝟙 _ := by
  apply sheaf_hom_ext_on_characters orbitCoefficientSheaf orbitGenerator p
    (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic
  intro a
  simp [complexProjector]

theorem complexProjector_union (S T : Set (PowerRoot ℂ p)) (h : Disjoint S T) :
    complexProjector (p := p) (X := X) (S ∪ T) = complexProjector S + complexProjector T := by
  apply sheaf_hom_ext_on_characters orbitCoefficientSheaf orbitGenerator p
    (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic
  intro a
  by_cases hs : a ∈ S
  · have ht : a ∉ T := fun ht => Set.disjoint_left.mp h hs ht
    simp [complexProjector, hs, ht, Preadditive.comp_add]
  · by_cases ht : a ∈ T <;> simp [complexProjector, hs, ht, Preadditive.comp_add]

-- Retain the common geometric context in the public projector identities.
set_option linter.unusedSectionVars false

variable [CompactSpace X] [T2Space X]

/-- Compact profinite orbit projection is genuinely exact on module sheaves,
by the accepted compact zero-dimensional fiber theorem. -/
noncomputable scoped instance orbitPushforward_exact :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (projection (p := p) (X := X))).PreservesHomology :=
  Submission.Lib.HS304CoefficientSheaf.addOrbit_pushforward_exact ℝ (PadicInt p) X

variable [HasDerivedCategory.{1} (CoeffSheaf ℝ (TopCat.of X))]
  [HasDerivedCategory.{1} (CoeffSheaf ℝ (orbitBase (p := p) (X := X)))]

/-- The canonical real coefficient plane, placed in degree zero. -/
def coefficientObject : DerivedSheaves (R := ℝ) (TopCat.of X) :=
  (DerivedCategory.Plus.singleFunctor _ 0).obj (coefficientSheaf (X := X))

/-- The actual chosen bounded-below derived direct image. -/
def orbitObject : DerivedSheaves (R := ℝ) (orbitBase (p := p) (X := X)) :=
  (derivedPushforward (R := ℝ) projection).obj (coefficientObject (X := X))

/-- Restrict scalars and place the real sheaf in degree zero. -/
abbrev realDegreeZero :
    TopCat.Sheaf (ModuleCat.{0} ℂ) (orbitBase (p := p) (X := X)) ⥤
      DerivedSheaves (R := ℝ) (orbitBase (p := p) (X := X)) :=
  moduleSheafRestrictScalars (algebraMap ℝ ℂ) orbitBase ⋙ DerivedCategory.Plus.singleFunctor _ 0

scoped instance realDegreeZero_additive : (realDegreeZero (p := p) (X := X)).Additive := by
  have : (moduleSheafRestrictScalars (algebraMap ℝ ℂ)
      (orbitBase (p := p) (X := X))).Additive :=
    Functor.additive_of_preserves_binary_products _
  dsimp [realDegreeZero]
  infer_instance

/-- Ordinary exactness identifies the derived image with its genuine real
coefficient sheaf in degree zero. -/
def coefficientModelIso : orbitObject (p := p) (X := X) ≅
    (realDegreeZero (p := p) (X := X)).obj orbitCoefficientSheaf :=
  exactDerivedSingleIso (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) projection) 0
      (coefficientSheaf (X := X)) ≪≫
    (DerivedCategory.Plus.singleFunctor _ 0).mapIso canonicalRealOrbitCoefficientSheafIso

/-- A degree-zero model by the actual ordinary character coproduct.
This does not require an arbitrary coproduct in the bounded-below derived category. -/
def characterModelIso : orbitObject (p := p) (X := X) ≅
    (DerivedCategory.Plus.singleFunctor _ 0).obj
      (∐ fun a : PowerRoot ℂ p => realOrbitEigenSheaf (X := X) a) :=
  coefficientModelIso ≪≫
    (DerivedCategory.Plus.singleFunctor _ 0).mapIso realOrbitCharacterCoproductIso.symm

/-- Transport a complex sheaf endomorphism, after restricting its coefficients
to the real numbers, to the actual derived image. -/
def endMap :
    (orbitCoefficientSheaf (p := p) (X := X) ⟶ orbitCoefficientSheaf) →+
      (orbitObject (p := p) (X := X) ⟶ orbitObject) :=
  transportEnd realDegreeZero coefficientModelIso

@[simp] theorem endMap_id : endMap (p := p) (X := X) (𝟙 _) = 𝟙 _ :=
  transportEnd_id realDegreeZero coefficientModelIso

theorem endMap_comp (a b : orbitCoefficientSheaf (p := p) (X := X) ⟶ orbitCoefficientSheaf) :
    endMap (a ≫ b) = endMap a ≫ endMap b := transportEnd_comp realDegreeZero coefficientModelIso a b

/-- The derived character projector is an actual endomorphism of Rq* of
Mathlib's canonical constant coefficient plane. -/
def projector (S : Set (PowerRoot ℂ p)) :
    orbitObject (p := p) (X := X) ⟶ orbitObject := endMap (complexProjector S)

@[simp] theorem projector_empty : projector (p := p) (X := X) ∅ = 0 := by
  rw [projector, complexProjector_empty, map_zero]

@[simp] theorem projector_univ : projector (p := p) (X := X) Set.univ = 𝟙 _ := by
  rw [projector, complexProjector_univ, endMap_id]

theorem projector_union (S T : Set (PowerRoot ℂ p)) (h : Disjoint S T) :
    projector (p := p) (X := X) (S ∪ T) = projector S + projector T := by
  change endMap (complexProjector (S ∪ T)) = endMap (complexProjector S) + endMap (complexProjector T)
  rw [complexProjector_union S T h, map_add]

theorem projector_comp (S T : Set (PowerRoot ℂ p)) :
    projector (p := p) (X := X) S ≫ projector T = projector (S ∩ T) := by
  rw [projector, projector, ← endMap_comp]
  congr 1
  exact sheafCharacterProjector_comp _ _ _ _ _ S T

theorem projector_idempotent (S : Set (PowerRoot ℂ p)) :
    projector (p := p) (X := X) S ≫ projector S = projector S := by
  rw [projector_comp, Set.inter_self]

theorem projector_orthogonal (S T : Set (PowerRoot ℂ p)) (h : Disjoint S T) :
    projector (p := p) (X := X) S ≫ projector T = 0 := by
  rw [projector, projector, ← endMap_comp]
  have hz : complexProjector (p := p) (X := X) S ≫ complexProjector T = 0 :=
    sheafCharacterProjector_disjoint _ _ _ _ _ S T h
  rw [hz, map_zero]

/-- Intertwiners of the ordinary generator commute with the actual derived projectors. -/
theorem projector_natural (a : orbitCoefficientSheaf (p := p) (X := X) ⟶ orbitCoefficientSheaf)
    (ha : orbitGenerator ≫ a = a ≫ orbitGenerator) (S : Set (PowerRoot ℂ p)) :
    projector (p := p) (X := X) S ≫ endMap a = endMap a ≫ projector S := by
  rw [projector, ← endMap_comp, ← endMap_comp]
  apply congrArg endMap
  exact sheafCharacterProjector_natural orbitCoefficientSheaf orbitGenerator p
    (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic orbitGenerator
    orbitCoefficientStalk_locally_periodic a ha S

/-- The finite partition identity holds as an equality of morphisms in the
actual derived sheaf category. -/
theorem sum_projector {ι : Type*} [Fintype ι] (S : ι → Set (PowerRoot ℂ p))
    (hS : ∀ a, ∃! i, a ∈ S i) :
    (∑ i, projector (p := p) (X := X) (S i)) = 𝟙 _ := by
  rw [show (∑ i, projector (p := p) (X := X) (S i)) =
      endMap (∑ i, complexProjector (p := p) (X := X) (S i)) by
    simp only [projector, map_sum]]
  have hs : (∑ i, complexProjector (p := p) (X := X) (S i)) = 𝟙 _ :=
    sum_sheafCharacterProjector _ _ _ _ _ S hS
  rw [hs, endMap_id]

end
end Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter
