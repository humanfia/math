import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ParallelBilinearAlgebra
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CovariantTrace

/-! Parallel multiplication by tensor inner products and metric traces. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ μ : Type u} [Fintype ι] [Fintype κ] [Fintype μ]

def pairTimesCoeff (G : κ → κ → R) (w : μ → R) (c : μ) (a b : κ) : R := w c * G a b

theorem pairTimesCoeff_apply (G : κ → κ → R) (w : μ → R) (u v : κ → R) :
    arrayBilinear (pairTimesCoeff G w) u v = bundlePair G u v • w := by
  funext c
  simp only [arrayBilinear, pairTimesCoeff, bundlePair, Pi.smul_apply, smul_eq_mul,
    sum_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pairTimesCoeff_parallel
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (D : ι → μ → μ → R)
    (G : κ → κ → R)
    (hG : ∀ i a b, d i (G a b) = ∑ c, (A i c a * G c b + G a c * A i c b))
    (w : μ → R) (hw : ∀ i, bundleD d D i w = 0) :
    IsParallelBilinear d A A D (pairTimesCoeff G w) := by
  intro i u v
  simp only [pairTimesCoeff_apply, bundleD_smul, hw, smul_zero, add_zero,
    bundlePair_derivative d A G hG, add_smul]

noncomputable def pairTimesOperation
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (D : ι → μ → μ → R)
    (G : κ → κ → R)
    (hG : ∀ i a b, d i (G a b) = ∑ c, (A i c a * G c b + G a c * A i c b))
    (w : μ → R) (hw : ∀ i, bundleD d D i w = 0)
    (good : (R →ₐ[ℝ] ℝ) → Prop)
    (hG0 : ∀ φ, good φ → ∀ a b, |φ (G a b)| ≤ 1)
    (hw0 : ∀ φ, good φ → ∀ c, |φ (w c)| ≤ 1) :
    BoundedParallelBilinear d A A D good where
  coeff := pairTimesCoeff G w
  parallel := pairTimesCoeff_parallel d A D G hG w hw
  bound := 1
  bound_nonneg := by norm_num
  coeff_bound φ hφ c a b := by
    simp only [pairTimesCoeff, map_mul, abs_mul]
    exact (mul_le_mul (hw0 φ hφ c) (hG0 φ hφ a b) (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)

open Classical in
noncomputable def traceTimesCoeff (P : ι → ι → R) (c : κ) (a : ι × ι) (b : κ) : R :=
  if c = b then P a.1 a.2 else 0

theorem traceTimesCoeff_apply (P : ι → ι → R) (u : (ι × ι) → R) (v : κ → R) :
    arrayBilinear (traceTimesCoeff P) u v = (∑ i, ∑ j, P i j * u (i,j)) • v := by
  classical
  funext c
  simp only [arrayBilinear, traceTimesCoeff, Fintype.sum_prod_type, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, Pi.smul_apply, smul_eq_mul, sum_mul]

theorem traceTimesCoeff_parallel
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k)) :
    IsParallelBilinear d (covTwoConnection Γ) A A (traceTimesCoeff P) := by
  intro m u v
  simp only [traceTimesCoeff_apply, bundleD_smul,
    tensorTrace_derivative d Γ P hP, covDerivativeTwo_eq]
  rfl

noncomputable def traceTimesOperation
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (good : (R →ₐ[ℝ] ℝ) → Prop) (hP0 : ∀ φ, good φ → ∀ i j, |φ (P i j)| ≤ 1) :
    BoundedParallelBilinear d (covTwoConnection Γ) A A good where
  coeff := traceTimesCoeff P
  parallel := traceTimesCoeff_parallel d A Γ P hP
  bound := 1
  bound_nonneg := by norm_num
  coeff_bound φ hφ c a b := by
    classical
    simp only [traceTimesCoeff]
    split_ifs
    · exact hP0 φ hφ a.1 a.2
    · simp

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
