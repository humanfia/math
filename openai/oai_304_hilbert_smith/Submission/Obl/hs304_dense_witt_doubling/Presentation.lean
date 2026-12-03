import Submission.Lib.HS304SphereWittInputs

set_option autoImplicit false

namespace Submission.Obl.hs304_dense_witt_doubling

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

universe v₁ u₁ v₂ u₂

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [HasShift A ℤ]
  [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  [HasBinaryBiproducts A]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C]
  {DA : Duality A} {DC : Duality C}

/-- The class rule identifies the map on every finite formal sum of forms. -/
theorem map_presentation (G : DualityFunctor DA DC)
    (q : WittGroup DA →+ WittGroup DC)
    (hq : ∀ a : DA.Form, q (wittClass DA a) = wittClass DC (G.mapForm a)) :
    q.comp (QuotientAddGroup.mk' (wittRelations DA)) =
      (QuotientAddGroup.mk' (wittRelations DC)).comp (FreeAbelianGroup.map G.mapForm) := by
  apply FreeAbelianGroup.lift_ext
  intro a
  simpa only [wittClass, AddMonoidHom.comp_apply, FreeAbelianGroup.map_of_apply] using hq a

/-- Doubled lifts of generators and doubled reflection of relations give the
kernel and cokernel bounds in the literal simultaneous Witt presentation. -/
theorem bound_of_double_lifts_and_relation_reflection
    (G : DualityFunctor DA DC) (q : WittGroup DA →+ WittGroup DC)
    (hq : ∀ a : DA.Form, q (wittClass DA a) = wittClass DC (G.mapForm a))
    (hlift : ∀ b : DC.Form, ∃ a : DA.Form,
      wittClass DC (G.mapForm a) = 2 • wittClass DC b)
    (hreflect : ∀ z : FreeAbelianGroup DA.Form,
      FreeAbelianGroup.map G.mapForm z ∈ wittRelations DC →
        2 • z ∈ wittRelations DA) :
    Submission.Lib.HS304FiniteAlgebra.HasExponentBound q 2 := by
  have hmap := map_presentation G q hq
  constructor
  · intro x hx
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (wittRelations DA) x
    have hz : FreeAbelianGroup.map G.mapForm z ∈ wittRelations DC := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      exact (DFunLike.congr_fun hmap z).symm.trans hx
    have hzero : QuotientAddGroup.mk' (wittRelations DA) (2 • z) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (hreflect z hz)
    simpa only [map_nsmul] using hzero
  · intro y
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (wittRelations DC) y
    induction z using FreeAbelianGroup.induction_on with
    | zero => exact ⟨0, by simp⟩
    | of b =>
      obtain ⟨a, ha⟩ := hlift b
      exact ⟨wittClass DA a, (hq a).trans ha⟩
    | neg b hb =>
      obtain ⟨a, ha⟩ := hb
      exact ⟨-a, by simp only [map_neg, smul_neg, ha]⟩
    | add z w hz hw =>
      obtain ⟨a, ha⟩ := hz
      obtain ⟨b, hb⟩ := hw
      exact ⟨a + b, by simp only [map_add, smul_add, ha, hb]⟩

end Submission.Obl.hs304_dense_witt_doubling
