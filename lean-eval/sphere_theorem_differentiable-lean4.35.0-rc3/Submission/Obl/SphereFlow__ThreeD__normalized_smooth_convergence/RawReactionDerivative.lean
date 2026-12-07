import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RawTracefreeFlow

/-! Component bounds for the covariant derivative of the Ricci reaction. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]

theorem abs_curvatureAction_derivative_le
    (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (Rc : Fin 3 → Fin 3 → R) (φ : R →ₐ[ℝ] ℝ) {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hRc : ∀ i j, |φ (Rc i j)| ≤ C)
    (hDRc : ∀ m i j, |φ (covDerivativeTwo d Γ Rc m i j)| ≤ 7*B)
    (hK : ∀ i j a b, |φ (bundleCurvature d (covTwoConnection Γ) i j a b)| ≤ 12*C)
    (hDK : ∀ m i j a b, |φ (bundleEnd2D d (covTwoConnection Γ) Γ m
      (bundleCurvature d (covTwoConnection Γ)) i j a b)| ≤ 84*B)
    (m i j k l : Fin 3) :
    |φ (covDerivativeFour d Γ (curvatureAction d Γ Rc) m i j k l)| ≤ 1512*C*B := by
  rw [curvatureAction_derivative]
  simp only [map_add, map_sum, map_mul]
  have h1 : |∑ p : Fin 3 × Fin 3,
      φ (bundleEnd2D d (covTwoConnection Γ) Γ m
        (bundleCurvature d (covTwoConnection Γ)) i j (k,l) p) * φ (Rc p.1 p.2)| ≤
      756*C*B := by
    have hh := abs_sum_le_card_bound _ ((84*B)*C) (fun p => by
      rw [abs_mul]
      exact mul_le_mul (hDK m i j (k,l) p) (hRc p.1 p.2) (abs_nonneg _) (by positivity))
    convert hh using 1 <;> norm_num <;> ring
  have h2 : |∑ p : Fin 3 × Fin 3,
      φ (bundleCurvature d (covTwoConnection Γ) i j (k,l) p) *
        φ (covDerivativeTwo d Γ Rc m p.1 p.2)| ≤ 756*C*B := by
    have hh := abs_sum_le_card_bound _ ((12*C)*(7*B)) (fun p => by
      rw [abs_mul]
      exact mul_le_mul (hK i j (k,l) p) (hDRc m p.1 p.2) (abs_nonneg _) (by positivity))
    convert hh using 1 <;> norm_num <;> ring
  exact (abs_add_le _ _).trans (by linarith)

theorem abs_ricciReaction_derivative_le
    (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (P Rc : Fin 3 → Fin 3 → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (φ : R →ₐ[ℝ] ℝ) (hP0 : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    {C B : ℝ}
    (hD : ∀ m i j k l,
      |φ (covDerivativeFour d Γ (curvatureAction d Γ Rc) m i j k l)| ≤ 1512*C*B)
    (m j k : Fin 3) :
    |φ (covDerivativeTwo d Γ (ricciReaction d Γ P Rc) m j k)| ≤ 9072*C*B := by
  rw [ricciReaction_derivative d Γ P hP]
  simp only [map_neg, map_sum, map_mul, map_add, hP0, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, abs_neg]
  have hh := abs_sum_le_card_bound
    (fun i => φ (covDerivativeFour d Γ (curvatureAction d Γ Rc) m i j k i) +
      φ (covDerivativeFour d Γ (curvatureAction d Γ Rc) m i k j i))
    (3024*C*B) (fun i => (abs_add_le _ _).trans (by
      have h1 := hD m i j k i
      have h2 := hD m i k j i
      linarith))
  convert hh using 1 <;> norm_num <;> ring

theorem tracefreeRawReaction_derivative
    (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (g P Rc : Fin 3 → Fin 3 → R) (S : R)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (m i j : Fin 3) :
    covDerivativeTwo d Γ (tracefreeRawReaction d Γ g P Rc S) m i j =
      covDerivativeTwo d Γ (ricciReaction d Γ P Rc) m i j -
        (2/3:ℝ) • (d m (tensorSquareNorm P Rc) * g i j) +
        (2/3:ℝ) • (d m S * Rc i j + S * covDerivativeTwo d Γ Rc m i j) := by
  simp only [tracefreeRawReaction, covDerivativeTwo_add, covDerivativeTwo_sub,
    covDerivativeTwo_smul, covDerivativeTwo_mul, covDerivativeTwo_metric d Γ g hmet,
    mul_zero, add_zero]

theorem abs_tracefreeRawReaction_derivative_le
    (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (g P Rc : Fin 3 → Fin 3 → R) (S : R)
    (hPs : ∀ i j, P i j = P j i)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (φ : R →ₐ[ℝ] ℝ) (hg0 : ∀ i j, φ (g i j) = if i = j then 1 else 0)
    (hP0 : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hRc : ∀ i j, |φ (Rc i j)| ≤ C) (hS : |φ S| ≤ C)
    (hDS : ∀ m, |φ (d m S)| ≤ 18*B)
    (hDRc : ∀ m i j, |φ (covDerivativeTwo d Γ Rc m i j)| ≤ 7*B)
    (hK : ∀ i j a b, |φ (bundleCurvature d (covTwoConnection Γ) i j a b)| ≤ 12*C)
    (hDK : ∀ m i j a b, |φ (bundleEnd2D d (covTwoConnection Γ) Γ m
      (bundleCurvature d (covTwoConnection Γ)) i j a b)| ≤ 84*B)
    (m i j : Fin 3) :
    |φ (covDerivativeTwo d Γ (tracefreeRawReaction d Γ g P Rc S) m i j)| ≤ 10000*C*B := by
  have hr := abs_ricciReaction_derivative_le d Γ P Rc hP φ hP0
    (abs_curvatureAction_derivative_le d Γ Rc φ hC hB hRc hDRc hK hDK) m i j
  have hn : |φ (d m (tensorSquareNorm P Rc))| ≤ 126*C*B := by
    rw [tensorSquareNorm_derivative d Γ P hPs hP]
    simp only [map_mul, map_ofNat, covTwo_pair_eval φ P hP0, abs_mul]
    norm_num
    have hh := abs_sum_le_card_bound
      (fun p : Fin 3 × Fin 3 => φ (Rc p.1 p.2) * φ (covDerivativeTwo d Γ Rc m p.1 p.2))
      (C*(7*B)) (fun p => by
        rw [abs_mul]
        exact mul_le_mul (hRc p.1 p.2) (hDRc m p.1 p.2) (abs_nonneg _) hC)
    simp only [Fintype.sum_prod_type] at hh
    norm_num at hh
    linarith
  have hgabs : |φ (g i j)| ≤ 1 := by rw [hg0]; split_ifs <;> norm_num
  have hnterm : |(2/3:ℝ) * (φ (d m (tensorSquareNorm P Rc)) * φ (g i j))| ≤ 84*C*B := by
    rw [abs_mul, abs_mul]
    norm_num
    have hh := mul_le_mul hn hgabs (abs_nonneg _) (by positivity)
    nlinarith
  have hp1 : |φ (d m S) * φ (Rc i j)| ≤ 18*C*B := by
    rw [abs_mul]
    have hh := mul_le_mul (hDS m) (hRc i j) (abs_nonneg _) (by positivity)
    nlinarith
  have hp2 : |φ S * φ (covDerivativeTwo d Γ Rc m i j)| ≤ 7*C*B := by
    rw [abs_mul]
    have hh := mul_le_mul hS (hDRc m i j) (abs_nonneg _) hC
    nlinarith
  have hpterm : |(2/3:ℝ) * (φ (d m S) * φ (Rc i j) +
      φ S * φ (covDerivativeTwo d Γ Rc m i j))| ≤ 17*C*B := by
    rw [abs_mul]
    norm_num
    have hh := abs_add_le (φ (d m S) * φ (Rc i j))
      (φ S * φ (covDerivativeTwo d Γ Rc m i j))
    nlinarith [mul_nonneg hC hB]
  rw [tracefreeRawReaction_derivative d Γ g P Rc S hmet]
  simp only [map_add, map_sub, map_smul, map_mul, smul_eq_mul]
  calc
    _ ≤ |φ (covDerivativeTwo d Γ (ricciReaction d Γ P Rc) m i j)| +
        |(2/3:ℝ) * (φ (d m (tensorSquareNorm P Rc)) * φ (g i j))| +
        |(2/3:ℝ) * (φ (d m S) * φ (Rc i j) +
          φ S * φ (covDerivativeTwo d Γ Rc m i j))| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by nlinarith [mul_nonneg hC hB]

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
