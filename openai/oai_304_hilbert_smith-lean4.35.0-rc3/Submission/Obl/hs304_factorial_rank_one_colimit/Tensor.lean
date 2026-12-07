import Mathlib
import ChallengeDeps

namespace Submission.Obl.hs304_factorial_rank_one_colimit

open TensorProduct

/-- `ℚ ⊗[ℤ] (ℤ → ℚ)` is bijective. -/
theorem tensor_intCast_bijective :
    Function.Bijective (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) (Algebra.linearMap ℤ ℚ)) := by
  constructor
  · exact Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ) (Algebra.linearMap ℤ ℚ)
      Int.cast_injective
  · intro z
    induction z using TensorProduct.inductionOn with
    | tmul q r =>
      refine ⟨(q / r.den) ⊗ₜ r.num, ?_⟩
      have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
      have hnum : ((r.num : ℤ) : ℚ) = ((r.den : ℤ) : ℤ) • r := by
        rw [zsmul_eq_mul]
        push_cast
        rw [mul_comm]
        exact (Rat.mul_den_eq_num r).symm
      rw [TensorProduct.map_tmul, LinearMap.id_apply, Algebra.linearMap_apply,
        eq_intCast (algebraMap ℤ ℚ), hnum, ← TensorProduct.smul_tmul]
      congr 1
      rw [zsmul_eq_mul]
      push_cast
      field_simp
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add _ _ _⟩

/-- If `E ∘ j0 = (ℤ → ℚ) ∘ e` for linear equivalences `e : M ≃ ℤ` and `E : N ≃ ℚ`, then
`ℚ ⊗[ℤ] j0` is bijective. -/
theorem tensor_map_bijective {M N : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup N]
    [Module ℤ N] (j0 : M →ₗ[ℤ] N) (e : M ≃ₗ[ℤ] ℤ) (E : N ≃ₗ[ℤ] ℚ)
    (h : ∀ x, E (j0 x) = (e x : ℚ)) :
    Function.Bijective (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) j0) := by
  have key : TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) j0 =
      (TensorProduct.congr (LinearEquiv.refl ℤ ℚ) E.symm).toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) (Algebra.linearMap ℤ ℚ) ∘ₗ
        (TensorProduct.congr (LinearEquiv.refl ℤ ℚ) e).toLinearMap := by
    apply TensorProduct.ext'
    intro q x
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.congr_tmul, TensorProduct.map_tmul, LinearEquiv.refl_apply,
      LinearMap.id_apply, Algebra.linearMap_apply, eq_intCast]
    rw [← h x, LinearEquiv.symm_apply_apply]
  rw [key]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe]
  exact (LinearEquiv.bijective _).comp
    (tensor_intCast_bijective.comp (LinearEquiv.bijective _))

end Submission.Obl.hs304_factorial_rank_one_colimit
