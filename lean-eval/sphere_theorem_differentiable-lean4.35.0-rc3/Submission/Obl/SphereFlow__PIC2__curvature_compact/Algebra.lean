import Mathlib

open scoped BigOperators Classical

namespace Submission.Obl.SphereFlow__PIC2__curvature_compact

variable {ι : Type*} [Fintype ι]

abbrev Tensor (ι : Type*) := ι → ι → ι → ι → ℝ

def Algebraic (R : Tensor ι) : Prop :=
  (∀ i j k l, R i j k l = -R j i k l) ∧
  (∀ i j k l, R i j k l = R k l i j) ∧
  ∀ i j k l, R i j k l + R j k i l + R k i j l = 0

noncomputable def contract (R : Tensor ι) (a b c d : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * a i * b j * c k * d l

noncomputable def action (R : Tensor ι) (A : ι → ι → ℝ) : Tensor ι :=
  fun i j k l ↦ contract R (A i) (A j) (A k) (A l)

def StrictPIC2 (R : Tensor ι) : Prop :=
  ∀ e : Fin 4 → ι → ℝ,
    (∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0) →
    ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 →
    0 < contract R (e 0) (e 2) (e 0) (e 2) +
      a ^ 2 * contract R (e 0) (e 3) (e 0) (e 3) +
      b ^ 2 * contract R (e 1) (e 2) (e 1) (e 2) +
      a ^ 2 * b ^ 2 * contract R (e 1) (e 3) (e 1) (e 3) -
      2 * a * b * contract R (e 0) (e 1) (e 2) (e 3)

section Linear
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

noncomputable def combination (X : ι → V) (a : ι → ℝ) : V := ∑ i, a i • X i

lemma bilinear_combination (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (X : ι → V) (a b : ι → ℝ) :
    q (combination X a) (combination X b) = ∑ i, ∑ j, a i * b j * q (X i) (X j) := by
  simp only [combination, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma bilinear_combination_orthonormal (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (X : ι → V) (hX : ∀ i j, q (X i) (X j) = if i = j then 1 else 0)
    (a b : ι → ℝ) :
    q (combination X a) (combination X b) = ∑ i, a i * b i := by
  classical
  rw [bilinear_combination]
  simp [hX]

lemma quadrilinear_combination (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (X : ι → V) (a b c d : ι → ℝ) :
    R (combination X a) (combination X b) (combination X d) (combination X c) =
      contract (fun i j k l ↦ R (X i) (X j) (X l) (X k)) a b c d := by
  simp only [combination, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, contract]
  conv_lhs =>
    arg 2; ext c; arg 2; ext d; rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext c; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a; arg 2; ext c; rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

end Linear

end Submission.Obl.SphereFlow__PIC2__curvature_compact
