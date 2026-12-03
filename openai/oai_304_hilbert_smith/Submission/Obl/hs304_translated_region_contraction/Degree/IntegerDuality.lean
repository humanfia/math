-- Adapted from this LOT tree, o242 (hs304_translated_pole_localization_data), branch x1196
-- at e6f20f1f, file IntegerDuality.lean; only the namespace and module paths are changed.
-- Credits of that file, if any, follow.
import Submission.Obl.hs304_translated_region_contraction.Degree.BackwardDuality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_translated_region_contraction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304TranslatedDuality

noncomputable section

universe v₁ v₂ u₁ u₂

variable (C : Type u₁) [Category.{v₁} C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- A native duality together with its checked exactness proof. -/
structure ExactDualityData where
  duality : Duality C
  exact : duality.IsExact

variable {C}

namespace ExactDualityData

def forward (D : ExactDualityData C) : ExactDualityData C :=
  ⟨neighborDuality D.duality D.exact, neighborDuality_exact D.duality D.exact⟩

def backward (D : ExactDualityData C) : ExactDualityData C :=
  ⟨backwardDuality D.duality D.exact, backwardDuality_exact D.duality D.exact⟩

def forwardIterate (D : ExactDualityData C) : ℕ → ExactDualityData C
  | 0 => D
  | n + 1 => (D.forwardIterate n).forward

def backwardIterate (D : ExactDualityData C) : ℕ → ExactDualityData C
  | 0 => D
  | n + 1 => (D.backwardIterate n).backward

/-- Degree zero is literally the original duality. Positive degrees shift
its output backward, and negative degrees use the native cone neighbor. -/
def degree (D : ExactDualityData C) : ℤ → ExactDualityData C
  | .ofNat n => D.backwardIterate n
  | .negSucc n => D.forwardIterate (n + 1)

theorem degree_zero (D : ExactDualityData C) : D.degree 0 = D := rfl

/-- The actual underlying functor of each forward iterate. -/
def forwardIterateIso (D : ExactDualityData C) : ∀ n : ℕ,
    (D.forwardIterate n).duality.functor ≅ D.duality.functor ⋙ shiftFunctor C (n : ℤ)
  | 0 => (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ (shiftFunctorZero C ℤ).symm
  | n + 1 =>
      Functor.isoWhiskerRight (D.forwardIterateIso n) (shiftFunctor C (1 : ℤ)) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (shiftFunctorAdd' C (n : ℤ) (1 : ℤ)
        ((n + 1 : ℕ) : ℤ) (by omega)).symm

/-- Backward iterates have the literal negative output shift. -/
def backwardIterateIso (D : ExactDualityData C) : ∀ n : ℕ,
    (D.backwardIterate n).duality.functor ≅ D.duality.functor ⋙ shiftFunctor C (-(n : ℤ))
  | 0 => (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ (shiftFunctorZero C ℤ).symm
  | n + 1 =>
      Functor.isoWhiskerRight (D.backwardIterateIso n) (shiftFunctor C (-1 : ℤ)) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (shiftFunctorAdd' C (-(n : ℤ)) (-1 : ℤ)
        (-((n + 1 : ℕ) : ℤ)) (by omega)).symm

/-- The family has the prescribed output shift in every integer degree,
as a natural isomorphism on the actual carrier category. -/
def degreeIso (D : ExactDualityData C) : ∀ r : ℤ,
    (D.degree r).duality.functor ≅ D.duality.functor ⋙ shiftFunctor C (-r)
  | .ofNat n => D.backwardIterateIso n
  | .negSucc n => D.forwardIterateIso (n + 1)

variable {B : Type u₂} [Category.{v₂} B] [HasShift B ℤ] [Preadditive B]
    [∀ n : ℤ, (shiftFunctor B n).Additive] [HasZeroObject B] [Pretriangulated B]
    (D : ExactDualityData C) (E : ExactDualityData B)
    (F : ExactDualityFunctor D.duality E.duality)

def forwardIterateFunctor : ∀ n : ℕ,
    ExactDualityFunctor (D.forwardIterate n).duality (E.forwardIterate n).duality
  | 0 => F
  | n + 1 => neighborFunctor (D.forwardIterate n).exact (E.forwardIterate n).exact
      (forwardIterateFunctor n)

def backwardIterateFunctor : ∀ n : ℕ,
    ExactDualityFunctor (D.backwardIterate n).duality (E.backwardIterate n).duality
  | 0 => F
  | n + 1 => backwardFunctor (D.backwardIterate n).exact (E.backwardIterate n).exact
      (backwardIterateFunctor n)

/-- Every original exact duality functor acts in every translated degree. -/
def degreeFunctor : ∀ r : ℤ, ExactDualityFunctor (D.degree r).duality (E.degree r).duality
  | .ofNat n => backwardIterateFunctor D E F n
  | .negSucc n => forwardIterateFunctor D E F (n + 1)

theorem forwardIterateFunctor_underlying : ∀ n : ℕ,
    (forwardIterateFunctor D E F n).functor = F.functor
  | 0 => rfl
  | n + 1 => forwardIterateFunctor_underlying n

theorem backwardIterateFunctor_underlying : ∀ n : ℕ,
    (backwardIterateFunctor D E F n).functor = F.functor
  | 0 => rfl
  | n + 1 => backwardIterateFunctor_underlying n

theorem degreeFunctor_underlying (r : ℤ) :
    (degreeFunctor D E F r).functor = F.functor := by
  cases r with
  | ofNat n => exact backwardIterateFunctor_underlying D E F n
  | negSucc n => exact forwardIterateFunctor_underlying D E F (n + 1)

end ExactDualityData

end

end Submission.Obl.hs304_translated_region_contraction
