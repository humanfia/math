-- Adapted from: here:o249
-- Definitions for the split of o249, written by session x1226.
import Submission.Lib.HS304PoleRowInputs

set_option autoImplicit false

/-!
# The symmetric-cone relation for a Witt localization boundary

Definitions only. A quotient form is presented by a symmetric morphism in
the middle category. A neighboring form in the subcategory supplies its
self-dual cone, with the actual pairing square. The relation records the
two integral Witt classes. No descent, existence, exactness, or naturality
is asserted here.
-/

namespace Submission.Lib.HS304LocalizationBoundary

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {J : Type u₁} [Category.{v₁} J] [Preadditive J] [HasShift J ℤ]
  [HasZeroObject J] [∀ n : ℤ, (shiftFunctor J n).Additive]
  [Pretriangulated J] [HasBinaryBiproducts J]
  {K : Type u₂} [Category.{v₂} K] [Preadditive K] [HasShift K ℤ]
  [HasZeroObject K] [∀ n : ℤ, (shiftFunctor K n).Additive]
  [Pretriangulated K] [HasBinaryBiproducts K]
  {Q : Type u₃} [Category.{v₃} Q] [Preadditive Q] [HasShift Q ℤ]
  [HasZeroObject Q] [∀ n : ℤ, (shiftFunctor Q n).Additive]
  [Pretriangulated Q] [HasBinaryBiproducts Q]
  {DJ : Duality J} {DK : Duality K} {DQ : Duality Q}

/-- A neighboring form in the subcategory, whose actual image is a
self-dual cone of the specified symmetric morphism in the middle category. -/
def ConeRepresentative (hJ : DJ.IsExact) (hK : DK.IsExact)
    (ι : ExactDualityFunctor DJ DK) (V : K) (s : V ⟶ DK.obj V)
    (C : (neighborDuality DJ hJ).Form) : Prop :=
  ∃ (u : DK.obj V ⟶ ι.functor.obj C.obj)
    (v : ι.functor.obj C.obj ⟶ V⟦(1 : ℤ)⟧),
    s = (DK.eta V).hom ≫ DK.map s ∧
    Triangle.mk s u v ∈ distTriang K ∧
    ((neighborFunctor hJ hK ι).toDualityFunctor.mapForm C).pairing.hom ≫
        (neighborDuality DK hK).map u = v ≫ ((DK.eta V).hom)⟦(1 : ℤ)⟧'

/-- The precise denominator-congruence assertion: pulling a symmetric
morphism back along a map inverted by the localization preserves the
integral neighboring cone class in the subcategory. -/
def ConePullbackInvariant (hJ : DJ.IsExact) (hK : DK.IsExact)
    (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ) : Prop :=
  ∀ (V W : K) (r : W ⟶ V) (s : V ⟶ DK.obj V)
    (C C' : (neighborDuality DJ hJ).Form),
    IsIso (π.functor.map r) → IsIso (π.functor.map s) →
    ConeRepresentative hJ hK ι V s C →
    ConeRepresentative hJ hK ι W (r ≫ s ≫ DK.map r) C' →
    wittClass (neighborDuality DJ hJ) C = wittClass (neighborDuality DJ hJ) C'

/-- Two integral classes are related if they have representatives consisting
of a localized symmetric morphism and its neighboring self-dual cone in the
subcategory. Both the localized pairing and the cone pairing are fixed by
explicit squares. -/
def BoundaryRelation (hJ : DJ.IsExact) (hK : DK.IsExact)
    (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)
    (x : WittGroup DQ) (y : WittGroup (neighborDuality DJ hJ)) : Prop :=
  ∃ (B : DQ.Form) (C : (neighborDuality DJ hJ).Form) (V : K)
    (s : V ⟶ DK.obj V) (e : π.functor.obj V ≅ B.obj),
    wittClass DQ B = x ∧ wittClass (neighborDuality DJ hJ) C = y ∧
    ConeRepresentative hJ hK ι V s C ∧
    e.hom ≫ B.pairing.hom ≫ DQ.map e.hom =
      π.functor.map s ≫ (π.toDualityFunctor.compare V).hom

/-- The symmetric-cone relation is precisely the graph of this additive
boundary. In particular, it is total and independent of all representatives
and cone choices. -/
def IsBoundary (hJ : DJ.IsExact) (hK : DK.IsExact)
    (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)
    (δ : WittGroup DQ →+ WittGroup (neighborDuality DJ hJ)) : Prop :=
  ∀ x y, BoundaryRelation hJ hK ι π x y ↔ δ x = y

end Submission.Lib.HS304LocalizationBoundary
