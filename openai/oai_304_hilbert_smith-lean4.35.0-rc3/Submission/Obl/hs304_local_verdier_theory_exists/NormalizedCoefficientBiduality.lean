-- Adapted from this LOT tree, o168, session x0621, commit
-- cef5ba4df072df00552ac81808d60af5e09d0ce8,
-- Submission/Lib/HS304ExactDualityRestriction/NormalizedCoefficientBiduality.lean.
-- Adapted from: here:o168
import Submission.Obl.hs304_local_verdier_theory_exists.MirrorBiduality
import Submission.Obl.hs304_local_verdier_theory_exists.BoundedCoefficientBiduality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (P : ObjectProperty C) (D : Biduality P.FullSubcategory) [D.functor.Additive] (j : ℕ)

/-- The normalized dual requires only the already established unshifted dual bounds. -/
theorem normalizedCoefficient_bounds
    (hRaw : ∀ X : (boundedCoefficientModels P).FullSubcategory,
      boundedCoefficientModels P ((homotopyBiduality D).obj X.obj)) :
    ∀ X : (boundedCoefficientModels P).FullSubcategory,
      boundedCoefficientModels P ((oddNormalizedHomotopyBiduality D j).obj X.obj) := by
  have := boundedCoefficientModels_shiftStable P
  intro X
  change boundedCoefficientModels P
    (((homotopyBiduality D).obj X.obj)⟦-(2 * j + 3 : ℤ)⟧)
  exact (boundedCoefficientModels P).le_shift _ _ (hRaw X)

/-- Shifting the output dual does not add a quasi-isomorphism preservation hypothesis. -/
theorem normalizedCoefficient_denominators
    (hRaw : ∀ X : (boundedCoefficientModels P).FullSubcategory,
      boundedCoefficientModels P ((homotopyBiduality D).obj X.obj))
    (hD : ∀ ⦃X Y : (boundedCoefficientModels P).FullSubcategory⦄ (f : X ⟶ Y),
      IsIso ((boundedCoefficientDerivedFunctor P).map f) →
      IsIso ((boundedCoefficientDerivedFunctor P).map
        ((boundedCoefficientHomotopyBiduality P D hRaw).map f))) :
    ∀ ⦃X Y : (boundedCoefficientModels P).FullSubcategory⦄ (f : X ⟶ Y),
      IsIso ((boundedCoefficientDerivedFunctor P).map f) →
      IsIso ((boundedCoefficientDerivedFunctor P).map
        ((restrictedBiduality (oddNormalizedHomotopyBiduality D j) (boundedCoefficientModels P)
          (normalizedCoefficient_bounds P D j hRaw)).map f)) := by
  intro X Y f hf
  apply (ObjectProperty.isIso_hom_iff _).mp
  let G := coefficientModelInclusion P ⋙ DerivedCategory.Qh
  let n : ℤ := -(2 * j + 3 : ℤ)
  have : IsIso (G.map ((homotopyBiduality D).map f.hom)) :=
    (ObjectProperty.isIso_hom_iff _).mpr (hD f hf)
  change IsIso (G.map (((homotopyBiduality D).map f.hom)⟦n⟧'))
  have hn := (G.commShiftIso n).hom.naturality ((homotopyBiduality D).map f.hom)
  dsimp only [Functor.comp_map] at hn
  apply (isIso_comp_right_iff _ ((G.commShiftIso n).hom.app _)).mp
  rw [hn]
  infer_instance

variable (hBound : ∀ X : (boundedCoefficientModels P).FullSubcategory,
  boundedCoefficientModels P ((oddNormalizedHomotopyBiduality D j).obj X.obj))

/-- The normalized, bounded homotopy models retain their actual mirror evaluation. -/
def normalizedCoefficientModelsBiduality : Biduality (boundedCoefficientModels P).FullSubcategory :=
  restrictedBiduality (oddNormalizedHomotopyBiduality D j) (boundedCoefficientModels P) hBound

/-- Descend the actual odd-dimensional normalization to bounded derived objects.
All geometric boundedness and quasi-isomorphism preservation are explicit inputs. -/
def normalizedBoundedCoefficientBiduality [EnoughInjectives C]
    (hP : ∀ X : C, Injective X → P X)
    (hD : ∀ ⦃X Y : (boundedCoefficientModels P).FullSubcategory⦄ (f : X ⟶ Y),
      IsIso ((boundedCoefficientDerivedFunctor P).map f) →
      IsIso ((boundedCoefficientDerivedFunctor P).map
        ((normalizedCoefficientModelsBiduality P D j hBound).map f))) :
    Biduality (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory := by
  have := boundedCoefficientDerivedFunctor_isLocalization P hP
  exact localizedBiduality (normalizedCoefficientModelsBiduality P D j hBound)
    (boundedCoefficientDerivedFunctor P)
    ((MorphismProperty.isomorphisms
      (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory).inverseImage
        (boundedCoefficientDerivedFunctor P)) hD
/-- The same unshifted geometric bounds and quasi-isomorphism theorem construct
all odd normalizations, with no further geometric hypothesis. -/
def normalizedBoundedCoefficientBidualityOfUnshifted [EnoughInjectives C]
    (hP : ∀ X : C, Injective X → P X)
    (hRaw : ∀ X : (boundedCoefficientModels P).FullSubcategory,
      boundedCoefficientModels P ((homotopyBiduality D).obj X.obj))
    (hD : ∀ ⦃X Y : (boundedCoefficientModels P).FullSubcategory⦄ (f : X ⟶ Y),
      IsIso ((boundedCoefficientDerivedFunctor P).map f) →
      IsIso ((boundedCoefficientDerivedFunctor P).map
        ((boundedCoefficientHomotopyBiduality P D hRaw).map f))) :
    Biduality (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory :=
  normalizedBoundedCoefficientBiduality P D j (normalizedCoefficient_bounds P D j hRaw) hP
    (normalizedCoefficient_denominators P D j hRaw hD)

end
end Submission.Obl.hs304_local_verdier_theory_exists
