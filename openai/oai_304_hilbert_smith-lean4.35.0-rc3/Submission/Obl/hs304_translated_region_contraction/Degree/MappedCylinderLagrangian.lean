-- Adapted from this LOT tree, o242 (hs304_translated_pole_localization_data), branch x1196
-- at e6f20f1f, file MappedCylinderLagrangian.lean; only the namespace and module paths are changed.
-- Credits of that file, if any, follow.
-- Adapted from this LOT tree, o194 session x0978, commit 1a770f83.
-- Source: Submission/Obl/hs304_geometric_pole_rows/Cylinder/Restricted.lean.
-- Uses the accepted o196 cylinder carrier and the stronger tracked-lagrangian theorem.
import Submission.Obl.hs304_translated_region_contraction.Degree.CylinderLagrangian
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Functor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_translated_region_contraction.CylinderTrack

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304SemialgebraicWitt
open Submission.Obl.hs304_compact_cylinder_neutral.AbstractCylinder

noncomputable section

section Isometry

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Duality C} {A B : D.Form}

/-- Transport through the accepted categorical isometry API keeps the
same lagrangian object. -/
def mapLagrangianIsometry (L : A.Lagrangian) (e : A.Isometry B) : B.Lagrangian := by
  letI : (categoricalDuality D).functor.CommShift ℤ := D.commShift
  let f : (categoricalForm A).Isometry (categoricalForm B) := ⟨e.iso, e.preserves⟩
  exact nativeLagrangian _ ((categoricalLagrangian A L).mapIsometry (categoricalForm A) f)

theorem mapLagrangianIsometry_obj (L : A.Lagrangian) (e : A.Isometry B) :
    (mapLagrangianIsometry L e).obj = L.obj := rfl

end Isometry

section Cylinder

variable {K Y X S : Type*} [Category* K] [Category* Y] [Category* X] [Category* S]
  [Preadditive K] [Preadditive Y] [Preadditive X] [Preadditive S]
  [HasShift K ℤ] [HasShift Y ℤ] [HasShift X ℤ] [HasShift S ℤ]
  [HasZeroObject K] [HasZeroObject Y] [HasZeroObject X] [HasZeroObject S]
  [∀ n : ℤ, (shiftFunctor K n).Additive] [∀ n : ℤ, (shiftFunctor Y n).Additive]
  [∀ n : ℤ, (shiftFunctor X n).Additive] [∀ n : ℤ, (shiftFunctor S n).Additive]
  [Pretriangulated K] [Pretriangulated Y] [Pretriangulated X] [Pretriangulated S]
  [HasBinaryBiproducts Y] [Linear ℝ Y]
  {DK : Duality K} {DY : Duality Y} {DX : Duality X} {DS : Duality S}

/-- Pushing the cylinder form retains the specific pushed pullback object
as a lagrangian, with no change to the exact dualities. -/
theorem mapped_cylinder_lagrangian (hDY : DY.IsExact)
    (F₀ F₁ : ExactDualityFunctor DK DY) (Fp : ExactDualityFunctor DY DK)
    (cd : CylinderData F₀.functor F₁.functor Fp.functor)
    (ψ₀ : (F₀.toDualityFunctor.comp Fp.toDualityFunctor).IdentityComparison)
    (ψ₁ : (F₁.toDualityFunctor.comp Fp.toDualityFunctor).IdentityComparison)
    (H : ExactDualityFunctor DY DX) (A : DK.Form) :
    ∃ L : (H.toDualityFunctor.mapForm
      (cylinderForm F₀.toDualityFunctor F₁.toDualityFunctor A)).Lagrangian,
      L.obj = H.functor.obj (cd.P.obj A.obj) := by
  obtain ⟨L, hL⟩ := cylinderForm_lagrangian hDY F₀ F₁ Fp cd ψ₀ ψ₁ A
  refine ⟨nativeMapLagrangian H _ L, ?_⟩
  change H.functor.obj L.obj = H.functor.obj (cd.P.obj A.obj)
  rw [hL]

/-- The endpoint neutral relation descends through a full faithful exact
inclusion whenever its actual pushed cylinder lagrangian belongs to the
smaller category. Thus the ambient neutrality assertion is sufficient
only after this object membership has been verified. -/
theorem neutral_of_cylinder_lift (hDY : DY.IsExact)
    (F₀ F₁ : ExactDualityFunctor DK DY) (Fp : ExactDualityFunctor DY DK)
    (cd : CylinderData F₀.functor F₁.functor Fp.functor)
    (ψ₀ : (F₀.toDualityFunctor.comp Fp.toDualityFunctor).IdentityComparison)
    (ψ₁ : (F₁.toDualityFunctor.comp Fp.toDualityFunctor).IdentityComparison)
    (H : ExactDualityFunctor DY DX) (A : DK.Form)
    (J : ExactDualityFunctor DS DX) [J.functor.Full] [J.functor.Faithful]
    (B : DS.Form)
    (e : (J.toDualityFunctor.mapForm B).Isometry
      (H.toDualityFunctor.mapForm
        (cylinderForm F₀.toDualityFunctor F₁.toDualityFunctor A)))
    (l : S) (el : J.functor.obj l ≅ H.functor.obj (cd.P.obj A.obj)) : B.IsNeutral := by
  obtain ⟨L, hL⟩ := mapped_cylinder_lagrangian hDY F₀ F₁ Fp cd ψ₀ ψ₁ H A
  let e' := Submission.Obl.hs304_shift_dense_double_relation_reflection.Form.Isometry.symm e
  let M : (J.toDualityFunctor.mapForm B).Lagrangian := mapLagrangianIsometry L e'
  have hM : M.obj = H.functor.obj (cd.P.obj A.obj) :=
    (mapLagrangianIsometry_obj L e').trans hL
  exact ⟨Submission.Obl.hs304_shift_dense_double_relation_reflection.reflectLagrangian
    J M l (el ≪≫ eqToIso hM.symm)⟩

/-- The actual opposite, orthogonal-sum and neutral relations give the
endpoint equality in the smaller integral Witt group. -/
theorem wittClass_eq_of_cylinder_lift [HasBinaryBiproducts S] (hDY : DY.IsExact)
    (F₀ F₁ : ExactDualityFunctor DK DY) (Fp : ExactDualityFunctor DY DK)
    (cd : CylinderData F₀.functor F₁.functor Fp.functor)
    (ψ₀ : (F₀.toDualityFunctor.comp Fp.toDualityFunctor).IdentityComparison)
    (ψ₁ : (F₁.toDualityFunctor.comp Fp.toDualityFunctor).IdentityComparison)
    (H : ExactDualityFunctor DY DX) (A : DK.Form)
    (J : ExactDualityFunctor DS DX) [J.functor.Full] [J.functor.Faithful]
    (A₀ A₁ B E : DS.Form) (hopp : A₁.IsOpposite B) (hsum : A₀.IsOrthogonalSum B E)
    (e : (J.toDualityFunctor.mapForm E).Isometry
      (H.toDualityFunctor.mapForm
        (cylinderForm F₀.toDualityFunctor F₁.toDualityFunctor A)))
    (l : S) (el : J.functor.obj l ≅ H.functor.obj (cd.P.obj A.obj)) :
    wittClass DS A₀ = wittClass DS A₁ := by
  have hN := nativeWittClass_neutral DS
    (neutral_of_cylinder_lift hDY F₀ F₁ Fp cd ψ₀ ψ₁ H A J E e l el)
  have hE : wittClass DS A₀ + wittClass DS B = 0 :=
    (nativeWittClass_orthogonal DS hsum).symm.trans hN
  exact add_right_cancel (hE.trans (nativeWittClass_opposite DS hopp).symm)

end Cylinder

end

end Submission.Obl.hs304_translated_region_contraction.CylinderTrack
