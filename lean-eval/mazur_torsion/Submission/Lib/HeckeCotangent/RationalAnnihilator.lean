import Mathlib
namespace Submission.Lib.HeckeCotangent
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Rationalizing a faithful integral representation inside finite-dimensional
rational matrices preserves faithfulness and yields a finite algebra. -/
theorem finite_rationalization_of_representation {R B : Type*}
    [CommRing R] [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B]
    (f : R →+* B) (hf : Function.Injective f) :
    Function.Injective (algebraMap R (ℚ ⊗[ℤ] R)) ∧ FiniteDimensional ℚ (ℚ ⊗[ℤ] R) := by
  let A := ℚ ⊗[ℤ] R
  let S := Algebra.algebraMapSubmonoid R ℤ⁰
  let F : A →ₐ[ℚ] B := Algebra.TensorProduct.lift (Algebra.ofId ℚ B) f.toIntAlgHom (fun q x => Algebra.commutes q (f x))
  have hcomp (x : R) : F (algebraMap R A x) = f x := by
    change F (1 ⊗ₜ[ℤ] x) = _
    exact (Algebra.TensorProduct.lift_tmul (Algebra.ofId ℚ B) f.toIntAlgHom
      (fun q a => Algebra.commutes q (f a)) 1 x).trans (by rw [map_one, one_mul]; rfl)
  have hinj : Function.Injective (algebraMap R A) := fun a b he => hf ((hcomp a).symm.trans ((congrArg F he).trans (hcomp b)))
  have hF : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨⟨x, s⟩, he⟩ := IsLocalization.surj S a
    have hfx := congrArg F he
    rw [map_mul, ha, zero_mul, hcomp] at hfx
    rw [(map_eq_zero_iff f hf).mp hfx.symm, map_zero] at he
    exact (IsLocalization.map_units A s).mul_left_eq_zero.mp he
  exact ⟨hinj, FiniteDimensional.of_injective F.toLinearMap hF⟩
end Submission.Lib.HeckeCotangent
