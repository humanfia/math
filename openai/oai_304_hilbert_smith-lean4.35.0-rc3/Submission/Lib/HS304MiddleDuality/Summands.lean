-- Adapted from: here:o174
-- From session x0631, 6accb17, MiddleSummands.lean on the o174 branch.
import Submission.Lib.HS304MiddleDuality.Retracts

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304MiddleDuality

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  {D : Duality C} {H : C ⥤ ModuleCat.{0} ℝ} {Q : ObjectProperty C}

namespace MiddleRetract

def ofIso {A B : C} (R : MiddleRetract D H Q A) (e : A ≅ B) :
    MiddleRetract D H Q B where
  core := R.core
  core_mem := R.core_mem
  inclusion := R.inclusion ≫ e.hom
  projection := e.inv ≫ R.projection
  retract := by simpa only [Category.assoc, Iso.hom_inv_id_assoc] using R.retract
  projection_iso := by
    let := R.projection_iso
    rw [H.map_comp]
    infer_instance
  dual_inclusion_iso := by
    let := R.dual_inclusion_iso
    rw [D.map_comp, H.map_comp]
    infer_instance

section Biproduct

variable [HasBinaryBiproducts C] [H.Additive]

local instance middleSummandsDualAdditive : D.functor.Additive := D.additive

omit [HasBinaryBiproducts C] in
private theorem duality_map_add {A B : C} (f g : A ⟶ B) :
    D.map (f + g) = D.map f + D.map g := by
  simp only [Duality.map, op_add, Functor.map_add]

/-- A complement invisible to ordinary and dual middle cohomology can be
discarded when constructing perfect middle duality. -/
def ofZeroComplement (A B : C) (hA : Q A)
    (hB : IsZero (H.obj B)) (hDB : IsZero (H.obj (D.obj B))) :
    MiddleRetract D H Q (A ⊞ B) where
  core := A
  core_mem := hA
  inclusion := biprod.inl
  projection := biprod.fst
  retract := biprod.inl_fst
  projection_iso := by
    have hz : H.map (biprod.snd : A ⊞ B ⟶ B) = 0 := hB.eq_of_tgt _ _
    have ht := congrArg H.map (biprod.total (X := A) (Y := B))
    simp only [H.map_add, H.map_comp, H.map_id, hz, zero_comp, add_zero] at ht
    refine ⟨⟨H.map (biprod.inl : A ⟶ A ⊞ B), ht, ?_⟩⟩
    rw [← H.map_comp, biprod.inl_fst, H.map_id]
  dual_inclusion_iso := by
    have hz : H.map (D.map (biprod.inr : B ⟶ A ⊞ B)) = 0 := hDB.eq_of_tgt _ _
    have ht := congrArg (fun f => H.map (D.map f)) (biprod.total (X := A) (Y := B))
    simp only [duality_map_add, D.map_comp, H.map_add, H.map_comp, D.map_id,
      H.map_id, hz, zero_comp, add_zero] at ht
    refine ⟨⟨H.map (D.map (biprod.fst : A ⊞ B ⟶ A)), ht, ?_⟩⟩
    rw [← H.map_comp, ← D.map_comp, biprod.inl_fst, D.map_id, H.map_id]

def ofSplitZeroComplement {X A B : C} (e : X ≅ A ⊞ B) (hA : Q A)
    (hB : IsZero (H.obj B)) (hDB : IsZero (H.obj (D.obj B))) :
    MiddleRetract D H Q X :=
  (ofZeroComplement A B hA hB hDB).ofIso e.symm

end Biproduct

end MiddleRetract

end

end Submission.Lib.HS304MiddleDuality
