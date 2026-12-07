-- Adapted from this LOT tree, o168, session x0894, commit
-- 53c63a566d0223a1d46dc30d44fe7edb6d4e2282,
-- Submission/Obl/hs304_normalized_reflexive_verdier/Contravariant/Homotopy.lean.
-- Original source credits are retained below.
-- Continued from session x0625, o168, commit 9e1aa16 (native contravariant derived functors).
-- Adapted from: here:o168
import Submission.Obl.hs304_local_verdier_theory_exists.Contravariant.Shift
import Submission.Obl.hs304_local_verdier_theory_exists.Contravariant.Cone
import Mathlib.CategoryTheory.Triangulated.Opposite.OpOp
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated

/-!
# The contravariant functor on homotopy categories

The functor `complexFunctor F` descends to homotopy categories. We record it in
covariant form `HomotopyCategory C (up ℤ) ⥤ (HomotopyCategory D (up ℤ))ᵒᵖ`, as a lift
through the quotient functor, with its induced commutation with shifts.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Contravariant

open CategoryTheory Category Limits Opposite CochainComplex HomComplex
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite

noncomputable section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : Cᵒᵖ ⥤ D) [F.Additive]

/-- A homotopy between morphisms gives a homotopy between their images. -/
def mapHomotopy {K L : CochainComplex C ℤ} {f g : K ⟶ L} (h : Homotopy f g) :
    Homotopy (map F f) (map F g) :=
  (Cochain.equivHomotopy _ _).symm ⟨transpose (Cochain.ofHomotopy h), by
    rw [δ_transpose, Int.negOnePow_zero, one_smul, δ_ofHomotopy, transpose_sub,
      transpose_ofHom, transpose_ofHom, sub_add_cancel]⟩

/-- The covariant form of the contravariant functor on complexes. -/
def complexFunctorCov : CochainComplex C ℤ ⥤ (CochainComplex D ℤ)ᵒᵖ :=
  opOp (CochainComplex C ℤ) ⋙ (complexFunctor F).op

/-- Followed by the quotient to the homotopy category. -/
def complexToHomotopyOp : CochainComplex C ℤ ⥤ (HomotopyCategory D (.up ℤ))ᵒᵖ :=
  complexFunctorCov F ⋙ (HomotopyCategory.quotient D (.up ℤ)).op

lemma complexToHomotopyOp_map_eq {K L : CochainComplex C ℤ} (f g : K ⟶ L)
    (h : homotopic C (.up ℤ) f g) :
    (complexToHomotopyOp F).map f = (complexToHomotopyOp F).map g := by
  obtain ⟨h⟩ := h
  apply Quiver.Hom.unop_inj
  exact HomotopyCategory.eq_of_homotopy _ _ (mapHomotopy F h)

/-- The covariant contravariant functor on homotopy categories. -/
def homotopyFunctorCov : HomotopyCategory C (.up ℤ) ⥤ (HomotopyCategory D (.up ℤ))ᵒᵖ :=
  CategoryTheory.Quotient.lift _ (complexToHomotopyOp F) (fun _ _ f g h =>
    complexToHomotopyOp_map_eq F f g h)

scoped instance complexFunctorCov_commShift : (complexFunctorCov F).CommShift ℤ := by
  dsimp only [complexFunctorCov]
  infer_instance

scoped instance complexToHomotopyOp_commShift : (complexToHomotopyOp F).CommShift ℤ := by
  dsimp only [complexToHomotopyOp]
  infer_instance

noncomputable scoped instance homotopyFunctorCov_commShift : (homotopyFunctorCov F).CommShift ℤ :=
  CategoryTheory.Quotient.liftCommShift _ _ _ _

end

end Submission.Obl.hs304_local_verdier_theory_exists.Contravariant
