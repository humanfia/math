import Submission.Obl.hs304_shift_dense_double_relation_reflection.Basic

set_option autoImplicit false

namespace Submission.Obl.hs304_shift_dense_double_relation_reflection

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

universe v₁ u₁ v₂ u₂

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [HasShift A ℤ]
  [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  [HasBinaryBiproducts A]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C] {DA : Duality A} {DC : Duality C}

/-- A reverse map which doubles source form classes reflects all native relations
 after multiplication by two. -/
theorem double_relation_reflection_of_reverse
    (G : DualityFunctor DA DC) (d : WittGroup DC →+ WittGroup DA)
    (hd : ∀ a : DA.Form, d (wittClass DC (G.mapForm a)) = 2 • wittClass DA a)
    (z : FreeAbelianGroup DA.Form)
    (hz : FreeAbelianGroup.map G.mapForm z ∈ wittRelations DC) :
    2 • z ∈ wittRelations DA := by
  let qA := QuotientAddGroup.mk' (wittRelations DA)
  let qC := QuotientAddGroup.mk' (wittRelations DC)
  have h : (d.comp qC).comp (FreeAbelianGroup.map G.mapForm) = 2 • qA := by
    apply FreeAbelianGroup.lift_ext
    intro a
    simpa only [AddMonoidHom.comp_apply, FreeAbelianGroup.map_of_apply,
      AddMonoidHom.smul_apply, qA, qC, wittClass] using hd a
  have hc : qC (FreeAbelianGroup.map G.mapForm z) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hz
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change qA (2 • z) = 0
  rw [map_nsmul]
  have he := DFunLike.congr_fun h z
  simpa only [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply,
    hc, map_zero] using he.symm

end Submission.Obl.hs304_shift_dense_double_relation_reflection
