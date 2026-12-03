-- Same-obligation helper from session x0180, commit a679720.
import Mathlib

/-!
# Rationalizing a homomorphism with torsion kernel

This reduction uses localization of modules directly. No finite-generation
hypothesis is needed, and no replacement map is chosen.
-/

namespace Submission.Obl.hs304_rational_homology_whitehead_injective

open scoped TensorProduct

universe u v

variable {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]

/-- An integral class vanishes after tensoring with `ℚ` exactly when it has
finite additive order. -/
theorem one_tmul_eq_zero_iff_finite_order (a : A) :
    (1 : ℚ) ⊗ₜ[ℤ] a = 0 ↔ IsOfFinAddOrder a := by
  rw [← TensorProduct.mk_apply]
  rw [IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ A 1), isOfFinAddOrder_iff_zsmul_eq_zero]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s.val, nonZeroDivisors.coe_ne_zero s, hs⟩
  · rintro ⟨s, hs, hsa⟩
    exact ⟨⟨s, mem_nonZeroDivisors_iff_ne_zero.mpr hs⟩, hsa⟩

/-- Tensoring an integral homomorphism with `ℚ` is injective if and only if
its integral kernel is torsion. -/
theorem rational_tensor_map_injective_iff_kernel_torsion (f : A →ₗ[ℤ] B) :
    Function.Injective (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) f) ↔
      ∀ a : A, f a = 0 → IsOfFinAddOrder a := by
  constructor
  · intro hf a ha
    apply (one_tmul_eq_zero_iff_finite_order a).mp
    apply hf
    simp [ha]
  · intro hf
    refine IsLocalizedModule.injective_of_map_zero (nonZeroDivisors ℤ)
      (TensorProduct.mk ℤ ℚ A 1) ?_
    intro a ha
    have ha' : (1 : ℚ) ⊗ₜ[ℤ] f a = 0 := by simpa using ha
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
      (TensorProduct.mk ℤ ℚ B 1)).mp ha'
    have hfa : f (s.val • a) = 0 := by
      simpa only [map_smul, Submonoid.smul_def] using hs
    obtain ⟨t, ht, hta⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp (hf _ hfa)
    apply (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
      (TensorProduct.mk ℤ ℚ A 1)).mpr
    exact ⟨⟨t * s.val, mem_nonZeroDivisors_iff_ne_zero.mpr
      (mul_ne_zero ht (nonZeroDivisors.coe_ne_zero s))⟩,
      by simpa only [Submonoid.smul_def, mul_smul] using hta⟩

end Submission.Obl.hs304_rational_homology_whitehead_injective
