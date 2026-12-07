import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CovariantCurvature

/-!
# Covariant differentiation of the tracefree reaction

Metric contractions commute with the covariant derivative. This identifies
the differentiated reaction polynomial used in the energy estimates with
the derivative of the actual covariant two-tensor expression.
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι : Type*} [Fintype ι]

private theorem sum_swap_outer_inner {α β γ V : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid V]
    (f : α → β → γ → V) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc
    _ = ∑ b, ∑ a, ∑ c, f a b c := sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

theorem covDerivativeTwo_add (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (A B : ι → ι → R) (m i j : ι) :
    covDerivativeTwo d Γ (A+B) m i j =
      covDerivativeTwo d Γ A m i j + covDerivativeTwo d Γ B m i j := by
  simp only [covDerivativeTwo, Pi.add_apply, map_add, mul_add, sum_add_distrib]
  ring

theorem covDerivativeTwo_sub (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (A B : ι → ι → R) (m i j : ι) :
    covDerivativeTwo d Γ (A-B) m i j =
      covDerivativeTwo d Γ A m i j - covDerivativeTwo d Γ B m i j := by
  simp only [covDerivativeTwo, Pi.sub_apply, map_sub, mul_sub, sum_sub_distrib]
  ring

theorem covDerivativeTwo_smul (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (A : ι → ι → R) (r : ℝ) (m i j : ι) :
    covDerivativeTwo d Γ (r • A) m i j = r • covDerivativeTwo d Γ A m i j := by
  simp only [covDerivativeTwo, Pi.smul_apply, Derivation.map_smul, mul_smul_comm,
    ← smul_sum, smul_sub]

theorem covDerivativeTwo_mul (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (A : ι → ι → R) (f : R) (m i j : ι) :
    covDerivativeTwo d Γ (fun i j => f * A i j) m i j =
      d m f * A i j + f * covDerivativeTwo d Γ A m i j := by
  simp only [covDerivativeTwo, Derivation.leibniz, smul_eq_mul, mul_sub, mul_sum]
  have h1 : ∑ k, Γ k m i * (f * A k j) = ∑ k, f * (Γ k m i * A k j) :=
    sum_congr rfl fun _ _ => by ring
  have h2 : ∑ k, Γ k m j * (f * A i k) = ∑ k, f * (Γ k m j * A i k) :=
    sum_congr rfl fun _ _ => by ring
  rw [h1, h2]
  ring

theorem covDerivativeTwo_metric (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (g : ι → ι → R)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (m i j : ι) : covDerivativeTwo d Γ g m i j = 0 := by
  simp only [covDerivativeTwo, hmet, sum_add_distrib]
  have he : ∑ k, g i k * Γ k m j = ∑ k, Γ k m j * g i k :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  ring

/-- A contraction of two two-tensors through the inverse metric. -/
def tensorSquareProduct (P A B : ι → ι → R) (i j : ι) : R :=
  ∑ k, ∑ l, P k l * A i k * B l j

theorem covDerivativeTwo_product (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (A B : ι → ι → R) (m i j : ι) :
    covDerivativeTwo d Γ (tensorSquareProduct P A B) m i j =
      ∑ k, ∑ l, P k l *
        (covDerivativeTwo d Γ A m i k * B l j + A i k * covDerivativeTwo d Γ B m l j) := by
  have h1 : ∑ k, ∑ l, ∑ a, P a l * Γ k m a * A i k * B l j =
      ∑ k, ∑ l, ∑ a, P k l * Γ a m k * A i a * B l j :=
    sum_swap_outer_inner _
  have h2 : ∑ k, ∑ l, ∑ a, P k a * Γ l m a * A i k * B l j =
      ∑ k, ∑ l, ∑ a, P k l * Γ a m l * A i k * B a j :=
    sum_congr rfl fun _ _ => sum_comm
  have h3 : ∑ a, ∑ k, ∑ l, Γ a m i * (P k l * A a k * B l j) =
      ∑ k, ∑ l, ∑ a, P k l * (Γ a m i * A a k) * B l j := by
    rw [sum_swap_outer_inner, sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h4 : ∑ a, ∑ k, ∑ l, Γ a m j * (P k l * A i k * B l a) =
      ∑ k, ∑ l, ∑ a, P k l * A i k * (Γ a m j * B l a) := by
    rw [sum_swap_outer_inner, sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [covDerivativeTwo, tensorSquareProduct, map_sum, Derivation.leibniz,
    smul_eq_mul, hP, mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul,
    mul_sum, sum_mul, sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
  rw [h3, h4]
  simp only [mul_assoc, mul_left_comm, mul_comm] at h1 h2 ⊢
  linear_combination -h1 - h2

/-- Squared norm of a covariant two-tensor. -/
def tensorSquareNorm (P A : ι → ι → R) : R :=
  bundlePair (prolongedMetric P P) (Function.uncurry A) (Function.uncurry A)

theorem tensorSquareNorm_derivative (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (P : ι → ι → R) (hPs : ∀ i j, P i j = P j i)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (A : ι → ι → R) (m : ι) :
    d m (tensorSquareNorm P A) = 2 * bundlePair (prolongedMetric P P)
      (Function.uncurry A) (Function.uncurry (covDerivativeTwo d Γ A m)) := by
  have hD : bundleD d (covTwoConnection Γ) m (Function.uncurry A) =
      Function.uncurry (covDerivativeTwo d Γ A m) := by
    funext ⟨i,j⟩
    exact covTwo_derivative d Γ m A i j
  rw [tensorSquareNorm, bundlePair_derivative d (covTwoConnection Γ)
    (prolongedMetric P P) (covTwoMetric_compatible d Γ P hP), hD,
    bundlePair_symm (prolongedMetric P P) (prolongedMetric_symm P hPs P hPs)
      (Function.uncurry (covDerivativeTwo d Γ A m))]
  ring

/-- The tracefree reaction as a covariant two-tensor in arbitrary coordinates. -/
noncomputable def tracefreeReactionTensor (g P : ι → ι → R) (S : R) (A : ι → ι → R) : ι → ι → R :=
  (-6:ℝ) • tensorSquareProduct P A A - (1/3:ℝ) • (fun i j => S * A i j) +
    (4/3:ℝ) • (fun i j => tensorSquareNorm P A * g i j)

theorem tracefreeReactionTensor_derivative (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (g P : ι → ι → R) (hPs : ∀ i j, P i j = P j i)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (S : R) (A : ι → ι → R) (m i j : ι) :
    covDerivativeTwo d Γ (tracefreeReactionTensor g P S A) m i j =
      (-6:ℝ) • (∑ k, ∑ l, P k l *
        (covDerivativeTwo d Γ A m i k * A l j + A i k * covDerivativeTwo d Γ A m l j)) -
      (1/3:ℝ) • (d m S * A i j + S * covDerivativeTwo d Γ A m i j) +
      (4/3:ℝ) • ((2 * bundlePair (prolongedMetric P P) (Function.uncurry A)
        (Function.uncurry (covDerivativeTwo d Γ A m))) * g i j) := by
  simp only [tracefreeReactionTensor, covDerivativeTwo_add, covDerivativeTwo_sub,
    covDerivativeTwo_smul, covDerivativeTwo_mul, covDerivativeTwo_metric d Γ g hmet,
    mul_zero, add_zero, covDerivativeTwo_product d Γ P hP,
    tensorSquareNorm_derivative d Γ P hPs hP]

open Classical in
theorem covTwo_pair_eval [DecidableEq ι] (φ : R →ₐ[ℝ] ℝ) (P : ι → ι → R)
    (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0) (A B : ι → ι → R) :
    φ (bundlePair (prolongedMetric P P) (Function.uncurry A) (Function.uncurry B)) =
      ∑ i, ∑ j, φ (A i j) * φ (B i j) := by
  simp [bundlePair, prolongedMetric, Fintype.sum_prod_type, Function.uncurry,
    hP, ite_mul, mul_ite]

open Classical in
theorem tensorSquareNorm_eval [DecidableEq ι] (φ : R →ₐ[ℝ] ℝ) (P : ι → ι → R)
    (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0) (A : ι → ι → R) :
    φ (tensorSquareNorm P A) = ∑ i, ∑ j, φ (A i j)^2 := by
  simpa only [tensorSquareNorm, sq] using covTwo_pair_eval φ P hP A A

open Classical in
/-- Evaluation of the covariant reaction agrees with its orthonormal polynomial. -/
theorem tracefreeReactionTensor_eval (φ : R →ₐ[ℝ] ℝ)
    (g P : Fin 3 → Fin 3 → R) (S : R) (A : Fin 3 → Fin 3 → R)
    (hg : ∀ i j, φ (g i j) = if i = j then 1 else 0)
    (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0) (i j : Fin 3) :
    φ (tracefreeReactionTensor g P S A i j) =
      tracefreeReactionPolynomial (φ S) (fun i j => φ (A i j)) i j := by
  simp only [tracefreeReactionTensor, tracefreeReactionPolynomial, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, map_add, map_sub, map_smul, smul_eq_mul, map_mul, hg,
    tensorSquareNorm_eval φ P hP]
  simp only [tensorSquareProduct, map_sum, map_mul, hP, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true]
  ring

open Classical in
/-- The reaction differential in the component estimate is the actual
covariant derivative of the reaction, evaluated in an orthonormal basis. -/
theorem tracefreeReactionTensor_derivative_at
    (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (g P : Fin 3 → Fin 3 → R) (hPs : ∀ i j, P i j = P j i)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (S : R) (A : Fin 3 → Fin 3 → R) (φ : R →ₐ[ℝ] ℝ)
    (hg0 : ∀ i j, φ (g i j) = if i = j then 1 else 0)
    (hP0 : ∀ i j, φ (P i j) = if i = j then 1 else 0) (m i j : Fin 3) :
    φ (covDerivativeTwo d Γ (tracefreeReactionTensor g P S A) m i j) =
      tracefreeReactionDifferential (φ S) (fun i j => φ (A i j)) (φ (d m S))
        (fun i j => φ (covDerivativeTwo d Γ A m i j)) i j := by
  rw [tracefreeReactionTensor_derivative d Γ g P hPs hP hmet]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, map_mul, map_ofNat, map_sum,
    hP0, hg0, covTwo_pair_eval φ P hP0, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true]
  unfold tracefreeReactionDifferential
  ring

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
