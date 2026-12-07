import Mathlib
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.FieldScalarExtension
open scoped TensorProduct nonZeroDivisors
noncomputable section
variable {T F W : Type*} [CommRing T] [Field F] [Algebra ℚ F] [Ring W] [Algebra ℚ W]
/-- A rational representation of an order factors through its field of fractions
when every field element has an integer multiple in the order. -/
theorem extend [CharZero F] (χ : T →+* F) (spans : ∀ a : F, ∃ (s : T) (n : ℕ), 0 < n ∧ a*(n:F) = χ s)
    (u : T →+* W) (hk : ∀ t, χ t = 0 → u t = 0) :
    ∃ v : F →ₐ[ℚ] W, ∀ t, v (χ t) = u t := by
  let E := ℚ ⊗[ℤ] T
  let C : E →ₐ[ℚ] F := AlgHom.liftEquiv ℤ ℚ T F χ.toIntAlgHom
  let U : E →ₐ[ℚ] W := AlgHom.liftEquiv ℤ ℚ T W u.toIntAlgHom
  let : Algebra T E := Algebra.TensorProduct.rightAlgebra
  let j := algebraMap T E
  have top (t : T) : C (j t) = χ t := one_smul ℚ _
  have bot (t : T) : U (j t) = u t := one_smul ℚ _
  have onto : Function.Surjective C := by
    intro a
    obtain ⟨s,n,hn,he⟩ := spans a
    refine ⟨(n : ℚ)⁻¹ • j s, ?_⟩
    rw [map_smul, top, ← he, Algebra.smul_def, map_inv₀, map_natCast]
    field_simp [(Nat.cast_ne_zero.mpr hn.ne' : (n : F) ≠ 0)]
  let D := Algebra.algebraMapSubmonoid T ℤ⁰
  have : IsLocalization D E := IsLocalization.tensorRight ℚ ℤ⁰
  have ker : RingHom.ker C.toRingHom ≤ RingHom.ker U.toRingHom := by
    intro x hx
    change C x = 0 at hx
    obtain ⟨⟨s,z⟩, hz⟩ := IsLocalization.surj D x
    have hs : χ s = 0 := by
      rw [← top, ← hz, map_mul, hx, zero_mul]
    have eq : U x * U (j z.val) = 0 := by rw [← map_mul, hz, bot, hk s hs]
    exact ((IsLocalization.map_units E z).map U).mul_left_inj.mp (eq.trans (zero_mul _).symm)
  let v := C.toRingHom.liftOfSurjective onto ⟨U.toRingHom,ker⟩
  refine ⟨v.toRatAlgHom, fun t ↦ ?_⟩
  rw [RingHom.toRatAlgHom_apply, ← top, ← bot]
  exact RingHom.liftOfSurjective_comp_apply C.toRingHom onto _ _
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
/-- The algebra representation defines the field action with the original rational scalars. -/
theorem representation_tower (v : F →ₐ[ℚ] Module.End ℚ V) :
    letI : Module F V := Module.compHom V v.toRingHom
    IsScalarTower ℚ F V := by
  let : Module F V := Module.compHom V v.toRingHom
  apply IsScalarTower.of_algebraMap_smul
  intro r x
  change v (algebraMap ℚ F r) x = r • x
  rw [v.commutes]
  rfl
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.FieldScalarExtension
