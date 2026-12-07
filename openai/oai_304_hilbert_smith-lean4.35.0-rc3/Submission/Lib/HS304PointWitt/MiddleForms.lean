-- Adapted from: here:o165
-- Actual coefficient-form bridge by x0723 in this LOT tree.
import Submission.Lib.HS304PointWitt.ScalarLineDuality
import Submission.Lib.HS304CompactSourceFunctors.PositiveLine

/-!
# Actual finite symmetric coefficient forms and reflection of isometries
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304PointWitt

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304MiddleDuality

universe v u
noncomputable section

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [CategoryTheory.Linear ℝ C] {D : Duality C}
  {H : C ⥤ ModuleCat.{0} ℝ} [H.Linear ℝ] [H.Additive]
  {Q : ObjectProperty C} (M : MiddleDualityData D H Q)

/-- The coefficient pairing of the actual native form. -/
def middlePairing (A : D.Form) (hA : Q A.obj) : LinearMap.BilinForm ℝ (H.obj A.obj) :=
  (M.compare A.obj hA).toLinearMap.comp (H.map A.pairing.hom).hom

/-- Bidual coherence and actual native symmetry give ordinary symmetry. -/
theorem middlePairing_symmetric (A : D.Form) (hA : Q A.obj) (x y : H.obj A.obj) :
    middlePairing M A hA x y = middlePairing M A hA y x := by
  change M.compare A.obj hA ((H.map A.pairing.hom) x) y =
    M.compare A.obj hA ((H.map A.pairing.hom) y) x
  calc
    _ = M.compare (D.obj A.obj) (M.dual_stable A.obj hA)
        ((H.map (D.eta A.obj).hom) y) ((H.map A.pairing.hom) x) :=
      (M.coherent A.obj hA y ((H.map A.pairing.hom) x)).symm
    _ = M.compare A.obj hA
        ((H.map (D.map A.pairing.hom)) ((H.map (D.eta A.obj).hom) y)) x :=
      (M.natural A.obj (D.obj A.obj) hA (M.dual_stable A.obj hA) A.pairing.hom
        ((H.map (D.eta A.obj).hom) y) x).symm
    _ = _ := by
      rw [← ModuleCat.comp_apply, ← H.map_comp, ← A.symmetric]

/-- The coefficient pairing is an actual nonsingular finite linear pairing. -/
def middlePairingIso (A : D.Form) (hA : Q A.obj) :
    H.obj A.obj ≃ₗ[ℝ] Module.Dual ℝ (H.obj A.obj) :=
  (H.mapIso A.pairing).toLinearEquiv.trans (M.compare A.obj hA)

/-- The finite real coefficient form retains the actual symmetric pairing. -/
def middleFiniteForm (A : D.Form) (hA : Q A.obj) :
    Submission.Lib.HS304CompactSourceFunctors.finiteCoefficientDuality.Form := by
  letI := M.finite A.obj hA
  refine
    { obj := FGModuleCat.of ℝ (H.obj A.obj)
      pairing := (middlePairingIso M A hA).toFGModuleCatIso
      symmetric := ?_ }
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  exact middlePairing_symmetric M A hA x y

/-- A coefficient isometry reflects to the actual native pairing whenever
coefficient maps are faithful on the relevant pure objects. -/
def nativeIsometry_of_middle (A B : D.Form) (hA : Q A.obj) (hB : Q B.obj)
    (hfaithful : Function.Injective (H.map : (A.obj ⟶ D.obj A.obj) →
      (H.obj A.obj ⟶ H.obj (D.obj A.obj))))
    (e : A.obj ≅ B.obj)
    (he : ∀ x y : H.obj A.obj,
      middlePairing M B hB ((H.map e.hom) x) ((H.map e.hom) y) = middlePairing M A hA x y) :
    A.Isometry B := by
  refine { iso := e, preserves := ?_ }
  apply hfaithful
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (M.compare A.obj hA).injective
  apply LinearMap.ext
  intro y
  simp only [H.map_comp, ModuleCat.comp_apply]
  rw [M.natural A.obj B.obj hA hB e.hom]
  exact he x y

namespace ScalarLineModel

variable {L : C} (N : ScalarLineModel H Q L)

/-- Full coefficient coordinates lift an actual coefficient-module
isomorphism to an isomorphism of the original pure objects. -/
def liftIso (A B : C) (hA : Q A) (hB : Q B) (e : H.obj A ≅ H.obj B) : A ≅ B := by
  let f := (N.homEquiv A B hA hB).symm e.hom
  let g := (N.homEquiv B A hB hA).symm e.inv
  have hf : H.map f = e.hom := (N.homEquiv A B hA hB).apply_symm_apply e.hom
  have hg : H.map g = e.inv := (N.homEquiv B A hB hA).apply_symm_apply e.inv
  exact
    { hom := f
      inv := g
      hom_inv_id := (N.hom_bijective A A hA hA).1 (by
        rw [H.map_comp, hf, hg, e.hom_inv_id, H.map_id])
      inv_hom_id := (N.hom_bijective B B hB hB).1 (by
        rw [H.map_comp, hg, hf, e.inv_hom_id, H.map_id]) }

end ScalarLineModel

end
end Submission.Lib.HS304PointWitt
