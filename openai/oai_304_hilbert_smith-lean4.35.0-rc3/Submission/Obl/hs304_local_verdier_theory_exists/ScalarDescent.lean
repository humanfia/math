-- Adapted from this LOT tree, o168, session x0621, commit
-- cef5ba4df072df00552ac81808d60af5e09d0ce8,
-- Submission/Lib/HS304ExactDualityRestriction/ScalarDescent.lean.
-- Adapted from: here:o168
import Submission.Obl.hs304_local_verdier_theory_exists.NormalizedCoefficientBiduality
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.Linear
import Mathlib.CategoryTheory.Linear.LinearFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section

section Descent
variable (R : Type*) [Ring R] {C B : Type*} [Category* C] [Category* B]
    [Preadditive C] [Preadditive B] [Linear R C] [Linear R B]
    (D : Biduality C) (L : C ⥤ B) [L.Linear R] [L.EssSurj]
    (E : Bᵒᵖ ⥤ B) (e : D.functor ⋙ L ≅ L.op ⋙ E)
    (hD : ∀ ⦃X Y : C⦄ (r : R) (f : X ⟶ Y), D.map (r • f) = r • D.map f)

include L e hD in
/-- Scalars descend through a specified dual comparison. This uses scalar maps
on the original categories, so no auxiliary linear structure on opposites is needed. -/
theorem comparisonDual_map_smul {X Y : B} (r : R) (f : X ⟶ Y) :
    E.map (r • f).op = r • E.map f.op := by
  have hImage (A : C) : E.map (r • 𝟙 (L.obj A)).op = r • 𝟙 (E.obj (op (L.obj A))) := by
    apply (cancel_epi (e.app (op A)).hom).mp
    have h := e.hom.naturality (r • 𝟙 A).op
    change L.map (D.map (r • 𝟙 A)) ≫ (e.app (op A)).hom =
      (e.app (op A)).hom ≫ E.map (L.map (r • 𝟙 A)).op at h
    rw [L.map_smul, L.map_id] at h
    rw [← h]
    change L.map (D.map (r • 𝟙 A)) ≫ _ = _
    rw [hD, L.map_smul]
    simp [Biduality.map, Linear.smul_comp, Linear.comp_smul]
  have hObject (A : B) : E.map (r • 𝟙 A).op = r • 𝟙 (E.obj (op A)) := by
    let q := L.objObjPreimageIso A
    have hq : r • 𝟙 A = q.inv ≫ (r • 𝟙 (L.obj (L.objPreimage A))) ≫ q.hom := by simp
    rw [hq, op_comp, op_comp, E.map_comp, E.map_comp, hImage]
    simp [Linear.smul_comp, Linear.comp_smul, ← E.map_comp, ← op_comp]
  have hf : r • f = f ≫ (r • 𝟙 Y) := by simp
  rw [hf, op_comp, E.map_comp, hObject]
  simp

end Descent

section Cochains
variable (R : Type*) [Ring R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]
    (D : Biduality C) [D.functor.Additive]
    (hD : ∀ ⦃X Y : C⦄ (r : R) (f : X ⟶ Y), D.map (r • f) = r • D.map f)

include hD in
theorem cochainBiduality_map_smul {K L : CochainComplex C ℤ} (r : R) (f : K ⟶ L) :
    (cochainBiduality D).map (r • f) = r • (cochainBiduality D).map f := by
  ext i
  exact hD r (f.f (-i))

include hD in
theorem homotopyBiduality_map_smul {K L : HomotopyCategory C (.up ℤ)} (r : R) (f : K ⟶ L) :
    (homotopyBiduality D).map (r • f) = r • (homotopyBiduality D).map f := by
  exact comparisonDual_map_smul R (cochainBiduality D) (HomotopyCategory.quotient C (.up ℤ))
    (bidualHomotopyFunctor D) (bidualHomotopyComparison D) (fun {_ _} r f => cochainBiduality_map_smul R D hD r f) r f


include hD in
theorem mirrorBiduality_map_smul (m : ℤ) {K L : CochainComplex C ℤ} (r : R) (f : K ⟶ L) :
    (mirrorBiduality D m).map (r • f) = r • (mirrorBiduality D m).map f := by
  ext i
  exact hD r (f.f (m - i))

include hD in
theorem mirrorHomotopyBiduality_map_smul (m : ℤ) (hm : Odd m)
    {K L : HomotopyCategory C (.up ℤ)} (r : R) (f : K ⟶ L) :
    (mirrorHomotopyBiduality D m hm).map (r • f) = r • (mirrorHomotopyBiduality D m hm).map f := by
  exact comparisonDual_map_smul R (mirrorBiduality D m) (HomotopyCategory.quotient C (.up ℤ))
    (mirrorHomotopyFunctor D m) (mirrorHomotopyComparison D m hm)
    (fun {_ _} r f => mirrorBiduality_map_smul R D hD m r f) r f

include hD in
theorem oddNormalizedHomotopyBiduality_map_smul (j : ℕ)
    {K L : HomotopyCategory C (.up ℤ)} (r : R) (f : K ⟶ L) :
    (oddNormalizedHomotopyBiduality D j).map (r • f) =
      r • (oddNormalizedHomotopyBiduality D j).map f :=
  mirrorHomotopyBiduality_map_smul R D hD (2 * j + 3 : ℤ) _ r f

end Cochains

section Restriction
variable (R : Type*) [Ring R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]
    (D : Biduality C) (P : ObjectProperty C) (hP : ∀ X : P.FullSubcategory, P (D.obj X.obj))
    (hD : ∀ ⦃X Y : C⦄ (r : R) (f : X ⟶ Y), D.map (r • f) = r • D.map f)

include hD in
theorem restrictedBiduality_map_smul {X Y : P.FullSubcategory} (r : R) (f : X ⟶ Y) :
    (restrictedBiduality D P hP).map (r • f) = r • (restrictedBiduality D P hP).map f := by
  apply ObjectProperty.hom_ext
  exact hD r f.hom

end Restriction

section Localization
variable (R : Type*) [Ring R] {C B : Type*} [Category* C] [Category* B]
    [Preadditive C] [Preadditive B] [Linear R C] [Linear R B]
    (D : Biduality C) (L : C ⥤ B) [L.Linear R]
    (W : MorphismProperty C) [L.IsLocalization W]
    (hDen : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → W (D.map f))
    (hD : ∀ ⦃X Y : C⦄ (r : R) (f : X ⟶ Y), D.map (r • f) = r • D.map f)

include hD in
/-- The localized weak operation preserves the same scalars as its actual coefficient dual. -/
theorem localizedBiduality_map_smul {X Y : B} (r : R) (f : X ⟶ Y) :
    (localizedBiduality D L W hDen).map (r • f) = r • (localizedBiduality D L W hDen).map f := by
  have := Localization.essSurj L W
  exact comparisonDual_map_smul R D L (localizationDualFunctor D L W hDen)
    (localizationDualComparison D L W hDen) hD r f

end Localization

section Bounded
variable (R : Type*) [Ring R] {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] [Linear R C] (P : ObjectProperty C)

/-- The actual quotient of bounded coefficient models preserves the coefficient scalars. -/
theorem boundedCoefficientDerivedFunctor_linear : (boundedCoefficientDerivedFunctor P).Linear R := by
  constructor
  intro X Y f r
  apply ObjectProperty.hom_ext
  exact ((boundedCoefficientModelInclusion P) ⋙ DerivedCategory.Qh).map_smul r f

variable (D : Biduality P.FullSubcategory) [D.functor.Additive]
    (hScalar : ∀ ⦃X Y : P.FullSubcategory⦄ (r : R) (f : X ⟶ Y), D.map (r • f) = r • D.map f)
    (j : ℕ)
    (hBound : ∀ X : (boundedCoefficientModels P).FullSubcategory,
      boundedCoefficientModels P ((oddNormalizedHomotopyBiduality D j).obj X.obj))

include hScalar in
theorem normalizedCoefficientModelsBiduality_map_smul
    {X Y : (boundedCoefficientModels P).FullSubcategory} (r : R) (f : X ⟶ Y) :
    (normalizedCoefficientModelsBiduality P D j hBound).map (r • f) =
      r • (normalizedCoefficientModelsBiduality P D j hBound).map f :=
  restrictedBiduality_map_smul R (oddNormalizedHomotopyBiduality D j) (boundedCoefficientModels P)
    hBound (fun {_ _} r f => oddNormalizedHomotopyBiduality_map_smul R D hScalar j r f) r f

variable [EnoughInjectives C] (hP : ∀ X : C, Injective X → P X)
    (hDen : ∀ ⦃X Y : (boundedCoefficientModels P).FullSubcategory⦄ (f : X ⟶ Y),
      IsIso ((boundedCoefficientDerivedFunctor P).map f) →
      IsIso ((boundedCoefficientDerivedFunctor P).map
        ((normalizedCoefficientModelsBiduality P D j hBound).map f)))

include hScalar in
/-- Every normalized bounded operation preserves the actual coefficient scalar maps. -/
theorem normalizedBoundedCoefficientBiduality_map_smul
    {X Y : (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory}
    (r : R) (f : X ⟶ Y) :
    (normalizedBoundedCoefficientBiduality P D j hBound hP hDen).map (r • f) =
      r • (normalizedBoundedCoefficientBiduality P D j hBound hP hDen).map f := by
  have := boundedCoefficientDerivedFunctor_isLocalization P hP
  have := boundedCoefficientDerivedFunctor_linear R P
  exact localizedBiduality_map_smul R (normalizedCoefficientModelsBiduality P D j hBound)
    (boundedCoefficientDerivedFunctor P)
    ((MorphismProperty.isomorphisms
      (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory).inverseImage
        (boundedCoefficientDerivedFunctor P)) hDen
    (fun {_ _} r f => normalizedCoefficientModelsBiduality_map_smul R P D hScalar j hBound r f) r f

variable
    (hRaw : ∀ X : (boundedCoefficientModels P).FullSubcategory,
      boundedCoefficientModels P ((homotopyBiduality D).obj X.obj))
    (hRawDen : ∀ ⦃X Y : (boundedCoefficientModels P).FullSubcategory⦄ (f : X ⟶ Y),
      IsIso ((boundedCoefficientDerivedFunctor P).map f) →
      IsIso ((boundedCoefficientDerivedFunctor P).map
        ((boundedCoefficientHomotopyBiduality P D hRaw).map f)))

include hScalar in
/-- The unshifted geometric inputs produce scalar-preserving operations for every odd degree. -/
theorem normalizedBoundedCoefficientBidualityOfUnshifted_map_smul
    {X Y : (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory}
    (r : R) (f : X ⟶ Y) :
    (normalizedBoundedCoefficientBidualityOfUnshifted P D j hP hRaw hRawDen).map (r • f) =
      r • (normalizedBoundedCoefficientBidualityOfUnshifted P D j hP hRaw hRawDen).map f :=
  normalizedBoundedCoefficientBiduality_map_smul R P D hScalar j
    (normalizedCoefficient_bounds P D j hRaw) hP
    (normalizedCoefficient_denominators P D j hRaw hRawDen) r f

end Bounded
end
end Submission.Obl.hs304_local_verdier_theory_exists
