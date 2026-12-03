-- Adapted from: here:o174
-- From session x0631, MiddleRetracts.lean on the o174 branch.
import Submission.Lib.HS304MiddleDuality.Basic

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304MiddleDuality

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  (D : Duality C) (H : C ⥤ ModuleCat.{0} ℝ) (Q : ObjectProperty C)

/-- A summand accounting for both ordinary and dual middle cohomology.
For a split constant complex this is just its degree-zero summand. -/
structure MiddleRetract (A : C) where
  core : C
  core_mem : Q core
  inclusion : core ⟶ A
  projection : A ⟶ core
  retract : inclusion ≫ projection = 𝟙 core
  projection_iso : IsIso (H.map projection)
  dual_inclusion_iso : IsIso (H.map (D.map inclusion))

namespace MiddleRetract

variable {D H Q} {A : C} (R : MiddleRetract D H Q A)

def identity (A : C) (hA : Q A) : MiddleRetract D H Q A where
  core := A
  core_mem := hA
  inclusion := 𝟙 A
  projection := 𝟙 A
  retract := Category.id_comp _
  projection_iso := by rw [H.map_id]; infer_instance
  dual_inclusion_iso := by rw [D.map_id, H.map_id]; infer_instance

local instance : IsIso (H.map R.projection) := R.projection_iso
local instance : IsIso (H.map (D.map R.inclusion)) := R.dual_inclusion_iso

theorem middle_inverse : H.map R.projection ≫ H.map R.inclusion = 𝟙 (H.obj A) := by
  apply (cancel_mono (H.map R.projection)).mp
  simp only [Category.assoc, ← H.map_comp, R.retract, Category.comp_id,
    Category.id_comp]

theorem middle_inverse_apply (x : H.obj A) :
    (H.map R.inclusion) ((H.map R.projection) x) = x :=
  congrArg (fun f => f x) R.middle_inverse

theorem dual_middle_inverse :
    H.map (D.map R.inclusion) ≫ H.map (D.map R.projection) = 𝟙 (H.obj (D.obj A)) := by
  have hh : H.map (D.map R.projection) ≫ H.map (D.map R.inclusion) =
      𝟙 (H.obj (D.obj R.core)) := by
    rw [← H.map_comp, ← D.map_comp, R.retract, D.map_id, H.map_id]
  apply (cancel_mono (H.map (D.map R.inclusion))).mp
  simp only [Category.assoc, hh, Category.comp_id, Category.id_comp]

theorem dual_middle_inverse_apply (w : H.obj (D.obj A)) :
    (H.map (D.map R.projection)) ((H.map (D.map R.inclusion)) w) = w :=
  congrArg (fun f => f w) R.dual_middle_inverse

variable (M : MiddleDualityData D H Q)

def compare : H.obj (D.obj A) ≃ₗ[ℝ] Module.Dual ℝ (H.obj A) :=
  (asIso (H.map (D.map R.inclusion))).toLinearEquiv |>.trans
    ((M.compare R.core R.core_mem).trans
      (asIso (H.map R.projection)).toLinearEquiv.dualMap)

theorem compare_apply (w : H.obj (D.obj A)) (x : H.obj A) :
    R.compare M w x = M.compare R.core R.core_mem
      ((H.map (D.map R.inclusion)) w) ((H.map R.projection) x) := rfl

include R M in
theorem finite : Module.Finite ℝ (H.obj A) := by
  let := M.finite R.core R.core_mem
  exact Module.Finite.of_injective (H.map R.projection).hom
    (asIso (H.map R.projection)).toLinearEquiv.injective

theorem compare_on_core (hA : Q A) (w : H.obj (D.obj A)) (x : H.obj A) :
    R.compare M w x = M.compare A hA w x := by
  rw [R.compare_apply M, M.natural R.core A R.core_mem hA R.inclusion,
    R.middle_inverse_apply]

theorem compare_natural {B : C} (S : MiddleRetract D H Q B)
    (f : A ⟶ B) (w : H.obj (D.obj B)) (x : H.obj A) :
    R.compare M ((H.map (D.map f)) w) x = S.compare M w ((H.map f) x) := by
  have hn := M.natural R.core S.core R.core_mem S.core_mem
    (R.inclusion ≫ f ≫ S.projection)
    ((H.map (D.map S.inclusion)) w) ((H.map R.projection) x)
  simpa only [D.map_comp, H.map_comp, ModuleCat.comp_apply,
    S.dual_middle_inverse_apply, R.middle_inverse_apply, compare_apply] using hn

/-- Biduality makes the middle-summand condition stable under duality;
no extra geometric closure argument is needed. -/
def dual : MiddleRetract D H Q (D.obj A) where
  core := D.obj R.core
  core_mem := M.dual_stable R.core R.core_mem
  inclusion := D.map R.projection
  projection := D.map R.inclusion
  retract := by rw [← D.map_comp, R.retract, D.map_id]
  projection_iso := R.dual_inclusion_iso
  dual_inclusion_iso := by
    have hn := D.bidual.hom.naturality R.projection
    change R.projection ≫ (D.eta R.core).hom =
      (D.eta A).hom ≫ D.map (D.map R.projection) at hn
    have he : D.map (D.map R.projection) =
        (D.eta A).inv ≫ R.projection ≫ (D.eta R.core).hom := by
      apply (cancel_epi (D.eta A).hom).mp
      simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using hn.symm
    rw [he, H.map_comp, H.map_comp]
    infer_instance

end MiddleRetract

/-- Objects whose ordinary and dual middle cohomology is represented by
a retract into the given core collection. -/
def middleRetractObjects : ObjectProperty C := fun A => Nonempty (MiddleRetract D H Q A)

namespace MiddleDualityData

variable {D H Q} (M : MiddleDualityData D H Q)
  (P : ObjectProperty C) (hQP : Q ≤ P)
  (hDP : ∀ A : C, P A → P (D.obj A))
  (hret : ∀ A : C, P A → Nonempty (MiddleRetract D H Q A))

/-- Perfect middle duality extends from the constant objects to any
duality-stable collection admitting middle summands in those objects.
All comparisons are natural even when the ambient derived morphisms
have nonzero higher-extension components. -/
def extendByMiddleRetracts : MiddleDualityData D H P where
  finite A hA := (Classical.choice (hret A hA)).finite M
  dual_stable := hDP
  compare A hA := (Classical.choice (hret A hA)).compare M
  natural A B hA hB f w x :=
    (Classical.choice (hret A hA)).compare_natural M
      (Classical.choice (hret B hB)) f w x
  coherent A hA x w := by
    let R := Classical.choice (hret A hA)
    let S := Classical.choice (hret (D.obj A) (hDP A hA))
    let V := Classical.choice (hret (D.obj R.core) (hQP _ (M.dual_stable _ R.core_mem)))
    let y := (H.map R.projection) x
    have hη : (H.map (D.eta A).hom) x =
        (H.map (D.map (D.map R.inclusion))) ((H.map (D.eta R.core).hom) y) := by
      have hn := congrArg (fun f => (H.map f) y) (D.bidual.hom.naturality R.inclusion)
      change (H.map (R.inclusion ≫ (D.eta A).hom)) y =
        (H.map ((D.eta R.core).hom ≫ D.map (D.map R.inclusion))) y at hn
      have hx : (H.map R.inclusion) y = x := R.middle_inverse_apply x
      simpa only [H.map_comp, ModuleCat.comp_apply, hx] using hn
    change S.compare M ((H.map (D.eta A).hom) x) w = R.compare M w x
    rw [hη, S.compare_natural M V (D.map R.inclusion),
      V.compare_on_core M (M.dual_stable R.core R.core_mem),
      M.coherent R.core R.core_mem]
    rfl

end MiddleDualityData

namespace MiddleDualityData

variable {D H Q} (M : MiddleDualityData D H Q)

def extendToMiddleRetracts : MiddleDualityData D H (middleRetractObjects D H Q) :=
  M.extendByMiddleRetracts (middleRetractObjects D H Q)
    (fun A hA => ⟨MiddleRetract.identity A hA⟩)
    (fun _ hA => ⟨(Classical.choice hA).dual M⟩)
    (fun _ hA => hA)

end MiddleDualityData

end

end Submission.Lib.HS304MiddleDuality
