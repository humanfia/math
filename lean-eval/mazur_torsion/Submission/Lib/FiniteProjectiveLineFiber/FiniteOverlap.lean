import Mathlib
import Submission.Lib.TwoChartSections
namespace Submission.Lib.FiniteProjectiveLineFiber
open LaurentPolynomial
open scoped Polynomial
variable {R A B D : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing D]
variable [Algebra R A] [Algebra R B] [Algebra R D]
/-- If the two parameters restrict to mutual inverses on the overlap, the
overlap quotient is finite over the base as soon as the first chart is
finite over its polynomial parameter ring. -/
theorem finite_quotient_of_reciprocal_parameters
    (f : A →ₐ[R] D) (g : B →ₐ[R] D) (a : A) (b : B) (hab : f a * g b = 1)
    (hfin : (Polynomial.aeval (R := R) a).toRingHom.Finite)
    (hA : ∀ d : D, ∃ n : ℕ, ∃ y : A, d * (f a)^n = f y)
    (hB : ∀ d : D, ∃ n : ℕ, ∃ y : B, d * (g b)^n = g y) :
    Module.Finite R (D ⧸ (f.toLinearMap.range ⊔ g.toLinearMap.range)) := by
  classical
  let w : Dˣ := Units.mkOfMulEqOne (f a) (g b) hab
  let e := LaurentPolynomial.eval₂ (algebraMap R D) w
  let := e.toAlgebra
  have : IsScalarTower R R[T;T⁻¹] D := IsScalarTower.of_algebraMap_eq fun r ↦
    ((congrArg e (C_eq_algebraMap r).symm).trans (eval₂_C _ _ r)).symm
  have et (n : ℕ) : e (T n) = (f a)^n := eval₂_T_n _ _ n
  have eu (n : ℕ) : e (T (-(n : ℤ))) = (g b)^n := eval₂_T_neg_n _ _ n
  have hinv (n : ℕ) : (f a)^n * (g b)^n = 1 := by rw [← mul_pow, hab, one_pow]
  let := (Polynomial.aeval (R := R) a).toRingHom.toAlgebra
  have : Module.Finite R[X] A := hfin
  obtain ⟨gens, hgens⟩ := Module.finite_def.mp ‹Module.Finite R[X] A›
  let H := Submodule.span R[T;T⁻¹] (gens.image f : Set D)
  have hi (x : A) : f x ∈ H := by
    have hx : x ∈ Submodule.span R[X] (gens : Set A) := hgens.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Finset.mem_image_of_mem f hx)
    | zero => simp
    | add x y _ _ hx hy => simpa using H.add_mem hx hy
    | smul c x hx hx' =>
      have he : e (Polynomial.toLaurent c) = f (Polynomial.aeval a c) :=
        (eval₂_toLaurent _ _ c).trans (Polynomial.aeval_algHom_apply f a c)
      change f (Polynomial.aeval a c * x) ∈ H
      rw [map_mul, ← he]
      exact H.smul_mem (Polynomial.toLaurent c) hx'
  have : Module.Finite R[T;T⁻¹] D := by
    apply Module.finite_def.mpr
    refine ⟨gens.image f, top_unique fun x _ ↦ ?_⟩
    obtain ⟨n, y, hy⟩ := hA x
    have h := H.smul_mem (T (-(n : ℤ)) : R[T;T⁻¹]) (hi y)
    change e (T (-(n : ℤ))) * f y ∈ H at h
    have heq : e (T (-(n : ℤ))) * f y = x := calc
      _ = x * ((f a)^n * (g b)^n) := by rw [eu, ← hy]; ring
      _ = x := by rw [hinv, mul_one]
    exact heq ▸ h
  apply Submission.Lib.TwoChartSections.finite_overlap_quotient
  · intro x
    obtain ⟨n,y, hy⟩ := hA x
    refine ⟨n, fun i hi ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = (n : ℤ) + m := ⟨(i-n).toNat, by omega⟩
    refine ⟨y * a^m, ?_⟩
    change f (y * a^m) = e (T ((n : ℤ) + m)) * x
    rw [T_add, map_mul e, et, et, map_mul, map_pow, ← hy]
    ring
  · intro x
    obtain ⟨n,y, hy⟩ := hB x
    refine ⟨-(n : ℤ), fun i hi ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -(n : ℤ) + -(m : ℤ) := ⟨(-i-n).toNat, by omega⟩
    refine ⟨y * b^m, ?_⟩
    change g (y * b^m) = e (T (-(n : ℤ) + -(m : ℤ))) * x
    rw [T_add, map_mul e, eu, eu, map_mul, map_pow, ← hy]
    ring
end Submission.Lib.FiniteProjectiveLineFiber
