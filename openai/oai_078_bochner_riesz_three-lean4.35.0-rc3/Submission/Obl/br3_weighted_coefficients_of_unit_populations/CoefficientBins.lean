-- Adapted from LOT o060, session x0227, commit 8ab1402, CoefficientBins.lean.
import Mathlib

namespace Submission.Obl.br3_weighted_coefficients_of_unit_populations.Coefficients

open Finset

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def energy {n : ℕ} (F : Finset (Fin n)) (co : Fin n → ℂ) : ℝ :=
  ∑ i ∈ F, ‖co i‖ ^ 2

noncomputable def moment {n m : ℕ} (T : Fin n → Fin m → ℂ) (F : Finset (Fin n)) (co : Fin n → ℂ) : ℝ :=
  ∑ j, ‖∑ i ∈ F, co i * T i j‖ ^ 3

def EnergyCap {n : ℕ} (lam B : ℝ) (V : Fin n → E2) (co : Fin n → ℂ) : Prop :=
  ∀ (cap : Finset (Fin n)) (b a : ℝ), 0 ≤ b → b ≤ a → a ≤ 1 / 2 →
    ∀ (U : E2 →ₗᵢ[ℝ] E2) (z : E2),
    (∀ i ∈ cap, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧ |(U (V i - z)) 1| ≤ lam ^ (-a)) →
    energy cap co ≤ B * lam ^ (-(a + b))

def CountCap {n : ℕ} (lam K : ℝ) (V : Fin n → E2) (F : Finset (Fin n)) : Prop :=
  ∀ (cap : Finset (Fin n)), cap ⊆ F → ∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 / 2 →
    ∀ (U : E2 →ₗᵢ[ℝ] E2) (z : E2),
    (∀ i ∈ cap, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧ |(U (V i - z)) 1| ≤ lam ^ (-a)) →
    (cap.card : ℝ) ≤ K * lam ^ (-(a + b))

def UnitBound {n m : ℕ} (lam Cu δ : ℝ) (V : Fin n → E2) (T : Fin n → Fin m → ℂ) : Prop :=
  ∀ (F : Finset (Fin n)) (u : Fin n → ℂ), (∀ i ∈ F, ‖u i‖ ≤ 1) →
    ∀ K : ℝ, 0 < K → CountCap lam K V F →
    moment T F u ≤ Cu * lam ^ δ * F.card * Real.sqrt K

/-- The cubic triangle inequality with its exact finite-population factor. -/
theorem cube_sum_bound {ι : Type*} (S : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ S, z i‖ ^ 3 ≤ (S.card : ℝ) ^ 2 * ∑ i ∈ S, ‖z i‖ ^ 3 := by
  have ht := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg S
    (f := fun i => ‖z i‖) (p := 3) (by norm_num) (fun i _ => norm_nonneg _)
  norm_num only [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_ofNat] at ht
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S z) 3).trans ht

/-- A singleton always has the count certificate with constant `lambda`. -/
theorem singleton_count_cap {n : ℕ} {lam : ℝ} (hlam : 1 ≤ lam) (V : Fin n → E2) (i : Fin n) :
    CountCap lam lam V {i} := by
  intro cap hcap b a hb hba ha U z hgeom
  have hc : (cap.card : ℝ) ≤ 1 := by
    have h := card_le_card hcap
    simpa only [card_singleton, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr h
  have hlam0 : 0 < lam := by linarith
  have hpow : 1 ≤ lam * lam ^ (-(a + b)) := by
    calc
      1 ≤ lam ^ (1 - (a + b)) := Real.one_le_rpow hlam (by linarith)
      _ = _ := by
        rw [show 1 - (a + b) = 1 + -(a + b) by ring, Real.rpow_add hlam0, Real.rpow_one]
  exact hc.trans hpow

theorem column_moment_le {n m : ℕ} {lam Cu δ : ℝ} (hlam : 1 ≤ lam)
    (V : Fin n → E2) (T : Fin n → Fin m → ℂ) (hunit : UnitBound lam Cu δ V T) (i : Fin n) :
    (∑ j, ‖T i j‖ ^ 3) ≤ Cu * lam ^ δ * Real.sqrt lam := by
  have h := hunit {i} (fun _ => 1) (by intro i hi; simp) lam
    (by linarith) (singleton_count_cap hlam V i)
  simpa only [moment, sum_singleton, one_mul, card_singleton, Nat.cast_one, mul_one] using h

/-- The unit estimate controls a family of small coefficients by its energy
and the maximum coefficient size. -/
theorem small_coefficients_bound {n m : ℕ} {lam Cu δ : ℝ} (hlam : 1 ≤ lam)
    (hCu : 0 ≤ Cu) (V : Fin n → E2) (T : Fin n → Fin m → ℂ)
    (hunit : UnitBound lam Cu δ V T) (F : Finset (Fin n)) (co : Fin n → ℂ)
    {a : ℝ} (ha : 0 ≤ a) (hco : ∀ i ∈ F, ‖co i‖ ≤ a) :
    moment T F co ≤
      (F.card : ℝ) ^ 2 * (Cu * lam ^ δ * Real.sqrt lam) * a * energy F co := by
  have hcol := column_moment_le hlam V T hunit
  have hL : 0 ≤ Cu * lam ^ δ * Real.sqrt lam := by positivity
  calc
    _ ≤ ∑ j, (F.card : ℝ) ^ 2 * ∑ i ∈ F, ‖co i * T i j‖ ^ 3 :=
      sum_le_sum fun j _ => cube_sum_bound F (fun i => co i * T i j)
    _ = (F.card : ℝ) ^ 2 * ∑ i ∈ F, ‖co i‖ ^ 3 * ∑ j, ‖T i j‖ ^ 3 := by
      simp_rw [norm_mul, mul_pow]
      rw [← mul_sum, sum_comm]
      simp_rw [mul_sum]
    _ ≤ (F.card : ℝ) ^ 2 * ∑ i ∈ F, ‖co i‖ ^ 3 * (Cu * lam ^ δ * Real.sqrt lam) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcol i) (by positivity)
    _ ≤ (F.card : ℝ) ^ 2 * ∑ i ∈ F, (a * ‖co i‖ ^ 2) * (Cu * lam ^ δ * Real.sqrt lam) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_right _ hL
      nlinarith [mul_le_mul_of_nonneg_right (hco i hi) (sq_nonneg ‖co i‖)]
    _ = _ := by
      simp only [energy, mul_sum, sum_mul]
      apply sum_congr rfl
      intro i _
      ring

/-- On one dyadic coefficient bin the count constant is furnished by the
energy certificate, with the exact cost needed for interpolation. -/
theorem bin_moment_bound {n m : ℕ} {lam Cu B δ a : ℝ}
    (hlam : 1 ≤ lam) (hCu : 0 ≤ Cu) (hB : 0 < B) (ha : 0 < a)
    (V : Fin n → E2) (T : Fin n → Fin m → ℂ) (hunit : UnitBound lam Cu δ V T)
    (co : Fin n → ℂ) (hcap : EnergyCap lam B V co) (F : Finset (Fin n))
    (hlo : ∀ i ∈ F, a / 2 < ‖co i‖) (hhi : ∀ i ∈ F, ‖co i‖ ≤ a) :
    moment T F co ≤ (8 * Cu * Real.sqrt B * lam ^ δ) * energy F co := by
  let u : Fin n → ℂ := fun i => co i / (a : ℂ)
  have hu : ∀ i ∈ F, ‖u i‖ ≤ 1 := by
    intro i hi
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, div_le_one ha]
    exact hhi i hi
  have hcount : CountCap lam (4 * B / a ^ 2) V F := by
    intro cap hsub b a' hb hba ha' U z hgeom
    have he : (cap.card : ℝ) * (a / 2) ^ 2 ≤ energy cap co := by
      calc
        _ = ∑ _i ∈ cap, (a / 2) ^ 2 := by simp
        _ ≤ _ := sum_le_sum fun i hi => pow_le_pow_left₀ (by positivity) (hlo i (hsub hi)).le 2
    have hc := hcap cap b a' hb hba ha' U z hgeom
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha)]
    nlinarith
  have h := hunit F u hu (4 * B / a ^ 2) (by positivity) hcount
  have hsqrt : Real.sqrt (4 * B / a ^ 2) = 2 * Real.sqrt B / a := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq ha.le]
    norm_num
  have hscale : moment T F co = a ^ 3 * moment T F u := by
    unfold moment
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    have heq : ∑ i ∈ F, co i * T i j = (a : ℂ) * ∑ i ∈ F, u i * T i j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      dsimp [u]
      have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      field_simp
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_pow]
  have he : (F.card : ℝ) * (a / 2) ^ 2 ≤ energy F co := by
    calc
      _ = ∑ _i ∈ F, (a / 2) ^ 2 := by simp
      _ ≤ _ := sum_le_sum fun i hi => pow_le_pow_left₀ (by positivity) (hlo i hi).le 2
  rw [hscale]
  calc
    _ ≤ a ^ 3 * (Cu * lam ^ δ * F.card * Real.sqrt (4 * B / a ^ 2)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (2 * Cu * Real.sqrt B * lam ^ δ) * ((F.card : ℝ) * a ^ 2) := by
      rw [hsqrt]
      field_simp
    _ ≤ (2 * Cu * Real.sqrt B * lam ^ δ) * (4 * energy F co) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    _ = _ := by ring

end Submission.Obl.br3_weighted_coefficients_of_unit_populations.Coefficients
