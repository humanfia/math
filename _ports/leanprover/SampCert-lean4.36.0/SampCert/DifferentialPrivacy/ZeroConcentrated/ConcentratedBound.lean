/-
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Baptiste Tristan
-/
import SampCert.Util.Gaussian.DiscreteGaussian
import SampCert.Util.Gaussian.GaussBound
import SampCert.Util.Gaussian.GaussConvergence
import SampCert.Util.Gaussian.GaussPeriodicity
import SampCert.Util.Shift
import SampCert.DifferentialPrivacy.RenyiDivergence
import SampCert.Samplers.GaussianGen.Basic

/-!
# Concentrated Bound

This file derives a cDP bound on the discrete Gaussian, and for the discrete Gaussian
sampler.
-/

open Real Nat

lemma sg_sum_pos' {σ : ℝ} (h : σ ≠ 0) (μ : ℝ) (α : ℝ)  :
  0 < ((gauss_term_ℝ σ μ) x / ∑' (x : ℤ), (gauss_term_ℝ σ μ) x)^α := by
  apply rpow_pos_of_pos
  rw [div_pos_iff]
  left
  constructor
  · apply exp_pos
  · apply sum_gauss_term_pos h

lemma SG_Renyi_simplify {σ : ℝ} (h : σ ≠ 0) (μ ν : ℤ) (α : ℝ) :
  (fun (x : ℤ) => (gauss_term_ℝ σ μ) x / ∑' (x : ℤ), (gauss_term_ℝ σ μ) x) x ^ α *
      (fun (x : ℤ) => (gauss_term_ℝ σ ν) x / ∑' (x : ℤ), (gauss_term_ℝ σ ν) x) x ^ (1 - α)
    = (gauss_term_ℝ σ μ) x ^ α * (gauss_term_ℝ σ ν) x ^ (1 - α) / ∑' (x : ℤ), (gauss_term_ℝ σ ν) x := by
  have B : ∀ μ : ℤ, ∀ x : ℝ, 0 ≤ (gauss_term_ℝ σ μ) x := by
    intro μ x
    unfold gauss_term_ℝ
    apply exp_nonneg
  have C : ∀ μ : ℤ, 0 ≤ (∑' (x : ℤ), (gauss_term_ℝ σ μ) x)⁻¹ := by
    intro μ
    rw [inv_nonneg]
    apply le_of_lt
    apply sum_gauss_term_pos h
  have D : 0 < (∑' (x : ℤ), (gauss_term_ℝ σ 0) x)⁻¹ := by
    rw [inv_pos]
    conv =>
      right
      rw [← Int.cast_zero]
    apply sum_gauss_term_pos h
  simp
  conv =>
    left
    ring_nf
    rw [mul_rpow (B μ x) (C μ)]
    rw [mul_rpow (B ν x) (C ν)]
  rw [shifted_gauss_sum_0 h]
  rw [shifted_gauss_sum_0 h]
  conv =>
    left
    rw [mul_assoc]
    right
    rw [← mul_assoc]
    left
    rw [mul_comm]
  have X : ∀ x y : ℝ, x - y = x + (-y) := fun x y => rfl
  conv =>
    left
    rw [mul_assoc]
    right
    right
    rw [X]
    rw [rpow_add D]
    rw [mul_comm]
    rw [mul_assoc]
    simp
    right
    rw [← rpow_add D]
    simp
  simp
  conv =>
    left
    rw [← mul_assoc]
  rfl

/--
Real-valued Renyi Divergence.
-/
noncomputable def RenyiDivergence' (p q : T → ℝ) (α : ℝ) : ℝ :=
  (1 / (α - 1)) * Real.log (∑' x : T, (p x)^α  * (q x)^(1 - α))

/--
Upper bound on the Renyi Divergence between gaussians for any paramater `α > 1`.
-/
theorem Renyi_divergence_bound {σ : ℝ} (h : σ ≠ 0) (μ : ℤ) (α : ℝ) (h' : 1 < α) :
  RenyiDivergence' (fun (x : ℤ) => (gauss_term_ℝ σ μ) x / ∑' x : ℤ, (gauss_term_ℝ σ μ) x)
                  (fun (x : ℤ) => (gauss_term_ℝ σ (0 : ℤ)) x / ∑' x : ℤ, (gauss_term_ℝ σ (0 : ℤ)) x)
                  α ≤ α * (μ^2 / (2 * σ^2)) := (by
  have hZ : 0 < ∑' x : ℤ, gauss_term_ℝ σ 0 x := by
    apply sum_gauss_term_pos h
  let c := α * (α - 1) * (μ : ℝ)^2 / (2 * σ^2)
  have factor (x : ℤ) :
      (gauss_term_ℝ σ μ x / ∑' y : ℤ, gauss_term_ℝ σ μ y)^α *
      (gauss_term_ℝ σ (0 : ℤ) x / ∑' y : ℤ, gauss_term_ℝ σ (0 : ℤ) y)^(1 - α) =
      gauss_term_ℝ σ (α * μ) x * Real.exp c / ∑' y : ℤ, gauss_term_ℝ σ 0 y := by
    rw [SG_Renyi_simplify h, Int.cast_zero]
    apply congrArg (fun z : ℝ => z / ∑' y : ℤ, gauss_term_ℝ σ 0 y)
    unfold gauss_term_ℝ
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
    apply congrArg Real.exp
    dsimp [c]
    rw [← mul_div_right_comm, ← mul_div_right_comm, ← add_div, ← add_div]
    congr 1
    ring
  have hS : 0 < ∑' x : ℤ, gauss_term_ℝ σ (α * μ) x := by
    exact (summable_gauss_term' h (α * μ)).tsum_pos
      (fun i => Real.exp_nonneg _) (0 : ℤ) (Real.exp_pos _)
  unfold RenyiDivergence'
  simp only [factor, tsum_div_const, tsum_mul_right]
  have ha : 0 < α - 1 := sub_pos.mpr h'
  have hlog : Real.log ((∑' x : ℤ, gauss_term_ℝ σ (α * μ) x) * Real.exp c /
      (∑' x : ℤ, gauss_term_ℝ σ 0 x)) ≤ c := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (div_pos (mul_pos hS (Real.exp_pos c)) hZ)]
    rw [div_le_iff₀ hZ, mul_comm (Real.exp c)]
    exact mul_le_mul_of_nonneg_right (sum_gauss_term_bound h (α * μ)) (Real.exp_nonneg c)
  refine le_trans (mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr ha).le) ?_
  apply le_of_eq
  dsimp [c]
  field_simp
  <;> ring
  )

lemma  sg_mul_simplify (ss : ℝ) (x μ ν : ℤ) :
  rexp (-(x - μ) ^ 2 / (2 * ss)) ^ α * rexp (-(x - ν) ^ 2 / (2 * ss)) ^ (1 - α)
  = rexp (-((x - μ) ^ 2 * α + (x - ν) ^ 2 * (1 - α)) / (2 * ss)) := by
  rw [← Real.exp_mul]
  rw [← Real.exp_mul]
  rw [← exp_add]
  rw [← mul_div_right_comm]
  rw [← mul_div_right_comm]
  rw [← add_div]
  rw [← neg_mul_eq_neg_mul]
  rw [← neg_mul_eq_neg_mul]
  rw [← neg_add]

lemma SG_Renyi_shift {σ : ℝ} (h : σ ≠ 0) (α : ℝ) (μ ν τ : ℤ) :
  RenyiDivergence' (fun (x : ℤ) => (gauss_term_ℝ σ μ) x / ∑' x : ℤ, (gauss_term_ℝ σ μ) x) (fun (x : ℤ) => (gauss_term_ℝ σ ν) x / ∑' x : ℤ, (gauss_term_ℝ σ ν) x) α
    = RenyiDivergence' (fun (x : ℤ) => (gauss_term_ℝ σ ((μ + τ) : ℤ)) x / ∑' x : ℤ, (gauss_term_ℝ σ ((μ + τ) : ℤ)) x) (fun (x : ℤ) => (gauss_term_ℝ σ ((ν + τ) : ℤ)) x / ∑' x : ℤ, (gauss_term_ℝ σ ((ν + τ) : ℤ)) x) α := (by
  let p (m x : ℤ) := gauss_term_ℝ σ m x / ∑' y : ℤ, gauss_term_ℝ σ m y
  have shift (m x : ℤ) : p (m + τ) (x + τ) = p m x := by
    dsimp only [p]
    rw [shifted_gauss_sum_0 h, shifted_gauss_sum_0 h]
    simp only [gauss_term_ℝ, Int.cast_add, add_sub_add_right_eq_sub]
  change RenyiDivergence' (p μ) (p ν) α = RenyiDivergence' (p (μ + τ)) (p (ν + τ)) α
  unfold RenyiDivergence'
  apply congrArg (fun z : ℝ => 1 / (α - 1) * Real.log z)
  let f (x : ℤ) := p (μ + τ) x ^ α * p (ν + τ) x ^ (1 - α)
  refine Eq.trans ?_ ((Equiv.addRight τ).tsum_eq f)
  apply tsum_congr
  intro x
  change p μ x ^ α * p ν x ^ (1 - α) = p (μ + τ) (x + τ) ^ α * p (ν + τ) (x + τ) ^ (1 - α)
  rw [shift, shift]
  )
theorem Renyi_divergence_bound_pre {σ α : ℝ} (h : σ ≠ 0) (h' : 1 < α) (μ ν : ℤ)   :
  RenyiDivergence' (fun (x : ℤ) => discrete_gaussian σ μ x)
                  (fun (x : ℤ) => discrete_gaussian σ ν x)
                  α ≤ α * (((μ - ν) : ℤ)^2 / (2 * σ^2)) := by
  unfold discrete_gaussian
  rw [SG_Renyi_shift h α μ ν (-ν)]
  rw [add_neg_cancel]
  apply  Renyi_divergence_bound h (μ + -ν) α h'

/--
Summand of Renyi divergence between discrete Gaussians is nonnegative.
-/
theorem Renyi_sum_SG_nonneg {σ α : ℝ} (h : σ ≠ 0) (μ ν n : ℤ) :
  0 ≤ discrete_gaussian σ μ n ^ α * discrete_gaussian σ ν n ^ (1 - α) := by
  have A := discrete_gaussian_nonneg h μ n
  have B := discrete_gaussian_nonneg h ν n
  rw [mul_nonneg_iff]
  left
  constructor
  · apply Real.rpow_nonneg A
  · apply Real.rpow_nonneg B

/--
Sum in Renyi divergence between discrete Gaussians is well-defined.
-/
theorem Renyi_Gauss_summable {σ : ℝ} (h : σ ≠ 0) (μ ν : ℤ) (α : ℝ) :
  Summable fun (x : ℤ) => discrete_gaussian σ μ x ^ α * discrete_gaussian σ ν x ^ (1 - α) := by
  simp [discrete_gaussian]
  have B : ∀ μ : ℤ, ∀ x : ℝ, 0 ≤ (gauss_term_ℝ σ μ) x := by
    intro μ x
    unfold gauss_term_ℝ
    apply exp_nonneg
  have C : ∀ μ : ℤ, 0 ≤ (∑' (x : ℤ), (gauss_term_ℝ σ μ) x)⁻¹ := by
    intro μ
    rw [inv_nonneg]
    apply le_of_lt
    apply sum_gauss_term_pos h
  conv =>
    arg 1
    ext x
    rw [division_def]
    rw [division_def]
    rw [mul_rpow (B μ x) (C μ)]
    rw [mul_rpow (B ν x) (C ν)]
  conv =>
    arg 1
    ext x
    rw [mul_assoc]
    right
    rw [← mul_assoc]
    left
    rw [mul_comm]
  conv =>
    arg 1
    ext x
    ring_nf
  apply Summable.mul_right
  apply Summable.mul_right
  unfold gauss_term_ℝ
  conv =>
    arg 1
    ext x
    rw [← Real.exp_mul]
    rw [← Real.exp_mul]
    rw [← exp_add]
    rw [← mul_div_right_comm]
    rw [← mul_div_right_comm]
    rw [← add_div]
    rw [mul_sub_left_distrib]
    rw [mul_one]
    right
    left
    ring_nf

  have X : ∀ x : ℤ,
    (x : ℝ) * ↑μ * α * 2 - ↑x * α * ↑ν * 2 + ↑x * ↑ν * 2 - ↑x ^ 2 - ↑μ ^ 2 * α + α * ↑ν ^ 2 - ↑ν ^ 2
           = - ((↑x ^ 2 - 2 * x * (↑μ * α - α * ↑ν + ↑ν)) + (↑μ ^ 2 * α - α * ↑ν ^ 2 + ↑ν ^ 2)) := by
        intro x
        ring_nf
  conv =>
    arg 1
    ext x
    rw [X]
  clear X

  have X : (↑μ ^ 2 * α - α * ↑ν ^ 2 + ↑ν ^ 2)
    = (↑μ * α - α * ↑ν + ↑ν)^2 + (- ↑μ * α * ↑ν * 2 + ↑μ * α ^ 2 * ↑ν * 2 -
        ↑μ ^ 2 * α ^ 2 + α * ↑ν ^ 2 - α ^ 2 * ↑ν ^ 2 + α * ↑μ ^ 2) := by
    ring_nf
  conv =>
    arg 1
    ext x
    rw [X]
    rw [← add_assoc]
  clear X

  have X : ∀ x : ℤ, (x - (↑μ * α - α * ↑ν + ↑ν))^2 = ↑x ^ 2 - 2 * ↑x * (↑μ * α - α * ↑ν + ↑ν) + (↑μ * α - α * ↑ν + ↑ν) ^ 2 := by
    intro x
    ring_nf
  conv =>
    arg 1
    ext x
    rw [← X]
    rw [neg_add]
    rw [add_div]
    rw [exp_add]
  clear X
  apply Summable.mul_right
  apply summable_gauss_term' h


/--
Upper bound on Renyi divergence between discrete Gaussians.
-/
theorem Renyi_Gauss_divergence_bound' {σ α : ℝ} (h : σ ≠ 0) (h' : 1 < α) (μ ν : ℤ)   :
  RenyiDivergence (discrete_gaussian_pmf h μ)
                  (discrete_gaussian_pmf h ν)
                  α ≤ (ENNReal.ofReal α) * (ENNReal.ofReal ((((μ - ν) : ℤ)^2 : ℝ) / (2 * σ^2))) := by
  have A : RenyiDivergence (discrete_gaussian_pmf h μ) (discrete_gaussian_pmf h ν) α =
           ENNReal.ofReal (RenyiDivergence' (fun (x : ℤ) => discrete_gaussian σ μ x) (fun (x : ℤ) => discrete_gaussian σ ν x) α) := by
    unfold RenyiDivergence
    unfold RenyiDivergence_def
    unfold RenyiDivergence'
    simp
    unfold discrete_gaussian_pmf

    have Hdg_pos (x : ℤ) (w : ℝ) : OfNat.ofNat 0 < discrete_gaussian σ w x.cast := by
      exact discrete_gaussian_pos h w x
    have Hdg_pow_pos (x : ℤ) w : OfNat.ofNat 0 ≤ discrete_gaussian σ w x.cast ^ α := by
      apply rpow_nonneg
      exact discrete_gaussian_nonneg h w x

    conv =>
      lhs
      arg 1
      arg 2
      arg 1
      arg 1
      intro x
      simp [DFunLike.coe]
      rw [ENNReal.ofReal_rpow_of_pos (Hdg_pos x μ.cast)]
      rw [ENNReal.ofReal_rpow_of_pos (Hdg_pos x ν.cast)]
      rw [<- ENNReal.ofReal_mul (Hdg_pow_pos x μ.cast)]
    rw [<- ENNReal.ofEReal_ofReal_toENNReal]
    simp
    congr
    cases (Classical.em (0 = ∑' (x : ℤ), discrete_gaussian σ μ.cast x.cast ^ α * discrete_gaussian σ ν.cast x.cast ^ (1 - α)))
    · rename_i Hzero
      rw [<- Hzero]
      simp
      rw [<- ENNReal.ofReal_tsum_of_nonneg]
      · rw [<- Hzero]
        exfalso
        symm at Hzero
        have Hzero' : (ENNReal.ofReal (∑' (x : ℤ), discrete_gaussian σ ↑μ ↑x ^ α * discrete_gaussian σ ↑ν ↑x ^ (1 - α)) = 0) := by
          simp [Hzero]
        rw [ENNReal.ofReal_tsum_of_nonneg ?G1 ?G2] at Hzero'
        case G1 => exact fun n => Renyi_sum_SG_nonneg h μ ν n
        case G2 => exact Renyi_Gauss_summable h μ ν α
        apply ENNReal.tsum_eq_zero.mp at Hzero'
        have Hzero'' := Hzero' (0 : ℤ)
        simp at Hzero''
        have C : (0 < discrete_gaussian σ (↑μ) 0 ^ α * discrete_gaussian σ (↑ν) 0 ^ (1 - α)) := by
          apply mul_pos
          · apply Real.rpow_pos_of_pos
            have A := discrete_gaussian_pos h μ (0 : ℤ)
            simp at A
            apply A
          · apply Real.rpow_pos_of_pos
            have A := discrete_gaussian_pos h ν (0 : ℤ)
            simp at A
            apply A
        linarith
      · exact fun n => Renyi_sum_SG_nonneg h μ ν n
      · exact Renyi_Gauss_summable h μ ν α
    · rename_i Hnz
      rw [<- ENNReal.elog_ENNReal_ofReal_of_pos]
      · rw [ENNReal.ofReal_tsum_of_nonneg ?Hnn]
        · exact Renyi_Gauss_summable h μ ν α
        · intro n
          exact Renyi_sum_SG_nonneg h μ ν n
      apply lt_of_le_of_ne
      · apply tsum_nonneg
        intro i
        exact Renyi_sum_SG_nonneg h μ ν i
      · apply Hnz
  rw [A]
  rw [<- ENNReal.ofReal_mul]
  apply ENNReal.ofReal_le_ofReal
  apply Renyi_divergence_bound_pre h h' μ ν
  linarith

namespace SLang

/--
Upper bound on Renyi divergence between outputs of the ``SLang`` discrete Gaussian sampler.
-/
theorem discrete_GaussianGenSample_ZeroConcentrated {α : ℝ} (h : 1 < α) (num : PNat) (den : PNat) (μ ν : ℤ) :
  RenyiDivergence ((DiscreteGaussianGenPMF num den μ)) (DiscreteGaussianGenPMF num den ν) α ≤
  (ENNReal.ofReal α) * (ENNReal.ofReal (((μ - ν) : ℤ)^2 : ℝ) / (((2 : ENNReal) * ((num : ENNReal) / (den : ENNReal))^2 : ENNReal))) := by
  have A : (num : ℝ) / (den : ℝ) ≠ 0 := by
    simp only [ne_eq, div_eq_zero_iff]
    cases num
    cases den
    simp
    constructor <;> (intro h; exact absurd (Nat.cast_eq_zero.mp h) (by omega))
  have Hpmf (w : ℤ) : (discrete_gaussian_pmf A w = DiscreteGaussianGenPMF num den w) := by
    simp [discrete_gaussian_pmf]
    simp [DiscreteGaussianGenPMF]
    congr
    apply funext
    intro z
    rw [DiscreteGaussianGenSample_apply]
    congr
  conv =>
    left
    congr
    . rw [<- Hpmf]
    . rw [<- Hpmf]
    . skip
  clear Hpmf
  apply le_trans
  · apply (Renyi_Gauss_divergence_bound')
    apply h
  · apply Eq.le
    congr
    simp [NNReal.ofPNat]
    cases num
    cases den
    simp
    rename_i a Ha b Hb
    rw [division_def]
    rw [ENNReal.ofReal_mul ?G1]
    case G1 => exact sq_nonneg (μ.cast - ν.cast)
    rw [division_def]
    congr
    rw [ENNReal.ofReal_inv_of_pos ?G1]
    case G1 =>
      apply mul_pos
      · simp
      apply pow_pos
      apply mul_pos
      · exact NNReal.coe_pos.mpr (Nat.cast_pos.mpr Ha)
      · apply inv_pos.mpr; exact NNReal.coe_pos.mpr (Nat.cast_pos.mpr Hb)
    congr
    rw [ENNReal.ofReal_mul ?G1]
    case G1 => simp
    simp
    congr
    rw [division_def, mul_pow]
    rw [ENNReal.ofReal_mul (by positivity)]
    rw [ENNReal.ofReal_pow ?G2]
    case G2 => exact NNReal.coe_nonneg _
    rw [ENNReal.ofReal_pow ?G3]
    case G3 => exact inv_nonneg.mpr (NNReal.coe_nonneg _)
    simp [← mul_pow]
    show (ENNReal.ofReal ((a : NNReal) : ℝ) * ENNReal.ofReal (((b : NNReal) : ℝ))⁻¹) ^ 2
        = (((a : NNReal) : ENNReal) * ((b : NNReal) : ENNReal)⁻¹) ^ 2
    rw [ENNReal.ofReal_coe_nnreal]
    rw [ENNReal.ofReal_inv_of_pos (by exact NNReal.coe_pos.mpr (Nat.cast_pos.mpr Hb))]
    rw [ENNReal.ofReal_coe_nnreal]

end SLang
