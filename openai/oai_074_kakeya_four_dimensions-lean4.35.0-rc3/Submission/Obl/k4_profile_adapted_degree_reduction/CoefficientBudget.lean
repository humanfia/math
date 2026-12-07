import Submission.Obl.k4_profile_adapted_degree_reduction.SmallTail

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory MvPolynomial
open Submission.Lib.K4ChartLifting

noncomputable section

/-- A chart-system presentation of the actual atlas frames. -/
def AtlasData.chartSystem {W C : ℕ} (d : AtlasData W C) (T : ℕ → ℕ)
    (γ : Fin C → Fin W) (j : Fin C → ℕ) (R : Fin C → Po)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) : ChartSystem W (T d.i) where
  count := d.C₂
  world := fun b => γ (d.Χ b)
  block := fun b => ⟨j (d.Χ b), hj b⟩
  center := d.c₂
  speed := d.u₂
  frame := d.Q₂
  test := fun b => R (d.Χ b)
  assignment := d.A₂
  event := d.F₂

/-- An explicit format exponent depending only on the old coefficient budget,
the time-height budget and the fixed degree. -/
def quadraticFormat (Mf Mt q : ℕ) : ℕ :=
  Mf + 2 * Mf * q + 4 * max Mf Mt + 75 * 12 ^ q * (q + 1) ^ 3

variable {W C : ℕ} (d : AtlasData W C) (T : ℕ → ℕ)
    (γ : Fin C → Fin W) (j : Fin C → ℕ) (R : Fin C → Po)
    {N : ℝ} {Mf Mt : ℕ}

/-- The inverse normalization of an actual block has a uniform polynomial size. -/
theorem AtlasData.frameOf_unsubstBound_le
    (hN : 1 ≤ N) (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i)
    (hcu : ∀ b, ‖d.c₂ b‖ + ‖d.u₂ b‖ ≤ N ^ Mf)
    (hQQ : ∀ b, (∑ a : Fin 2, ∑ a' : Fin 2,
      (|d.Q₂ b a a'| + |(d.Q₂ b)⁻¹ a a'|)) ≤ N ^ Mf) (b : Fin d.C₂) :
    (d.frameOf T j b).unsubstBound ≤ 12 * N ^ (2 * Mf) := by
  let f := d.frameOf T j b
  have htime : |f.t₀| ≤ 1 := by
    change |(j (d.Χ b) : ℝ) / (2 : ℝ) ^ T d.i| ≤ 1
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    exact_mod_cast (hj b).le
  have hq : |f.q| ≤ 1 := by
    change |((2 : ℝ) ^ T d.i)⁻¹| ≤ 1
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hQ : (∑ a : Fin 2, ∑ a' : Fin 2, |f.D a a'|) ≤ N ^ Mf := by
    apply le_trans ?_ (hQQ b)
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ =>
      le_add_of_nonneg_right (abs_nonneg _)
  have hp : 1 ≤ N ^ Mf := one_le_pow₀ hN
  have hfirst : 1 + |f.t₀| + |f.q| ≤ 3 := by linarith
  have hsecond : 1 + ‖f.c‖ + ‖f.u‖ ≤ 1 + N ^ Mf := by
    change 1 + ‖d.c₂ b‖ + ‖d.u₂ b‖ ≤ _
    linarith [hcu b]
  have hthird : 1 + (∑ a : Fin 2, ∑ a' : Fin 2, |f.D a a'|) ≤ 1 + N ^ Mf := by
    linarith
  change f.unsubstBound ≤ _
  calc
    f.unsubstBound ≤ 3 * (1 + N ^ Mf) * (1 + N ^ Mf) := by
      exact mul_le_mul (mul_le_mul hfirst hsecond (by positivity) (by norm_num))
        hthird (by positivity) (by positivity)
    _ ≤ 3 * (2 * N ^ Mf) * (2 * N ^ Mf) := by gcongr <;> linarith
    _ = 12 * N ^ (2 * Mf) := by rw [Nat.two_mul, pow_add]; ring

include γ R in
/-- The forward normalization is controlled before choosing any later loss. -/
theorem AtlasData.frameOf_substBound_le
    (hN : 2 ≤ N) (hT : (2 : ℝ) ^ T d.i ≤ N ^ Mt)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i)
    (hcu : ∀ b, ‖d.c₂ b‖ + ‖d.u₂ b‖ ≤ N ^ Mf)
    (hQQ : ∀ b, (∑ a : Fin 2, ∑ a' : Fin 2,
      (|d.Q₂ b a a'| + |(d.Q₂ b)⁻¹ a a'|)) ≤ N ^ Mf) (b : Fin d.C₂) :
    (d.frameOf T j b).substBound ≤ 5 * N ^ (2 * max Mf Mt) := by
  have hN1 : 1 ≤ N := by linarith
  have hM : N ^ Mf ≤ N ^ max Mf Mt := pow_le_pow_right₀ hN1 (le_max_left _ _)
  have hMt : N ^ Mt ≤ N ^ max Mf Mt := pow_le_pow_right₀ hN1 (le_max_right _ _)
  have hQi : (∑ a : Fin 2, ∑ a' : Fin 2, |(d.Q₂ b)⁻¹ a a'|) ≤ N ^ max Mf Mt := by
    apply le_trans ?_ ((hQQ b).trans hM)
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ =>
      le_add_of_nonneg_left (abs_nonneg _)
  have hh := Submission.Lib.K4ChartLifting.frameOf_substBound_le
    (d.chartSystem T γ j R hj) b hN (hT.trans hMt) ((hcu b).trans hM) hQi
  simpa only [chartSystem, ChartSystem.frameOf, frameOf, one_div] using hh

include γ R in
/-- A single fixed exponent bounds every quadratic truncation coefficient,
including the full coefficient-mass expression used by the fit consumer. -/
theorem AtlasData.quadratic_coefficient_budget
    (q : ℕ) (hN : 2 ≤ N) (hT : (2 : ℝ) ^ T d.i ≤ N ^ Mt)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i)
    (hcu : ∀ b, ‖d.c₂ b‖ + ‖d.u₂ b‖ ≤ N ^ Mf)
    (hQQ : ∀ b, (∑ a : Fin 2, ∑ a' : Fin 2,
      (|d.Q₂ b a a'| + |(d.Q₂ b)⁻¹ a a'|)) ≤ N ^ Mf)
    (hdeg : ∀ b, (d.P₂ b).totalDegree ≤ q)
    (hcoef : ∀ b a, |(d.P₂ b).coeff a| ≤ N ^ Mf) (b : Fin d.C₂) :
    3 * coeffL1 (d.P₂ b) * (d.frameOf T j b).unsubstBound ^ (d.P₂ b).totalDegree *
      (d.frameOf T j b).substBound ^ 2 ≤ N ^ quadraticFormat Mf Mt q := by
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 ≤ N := by linarith
  let K : ℕ := 75 * 12 ^ q * (q + 1) ^ 3
  let M : ℕ := Mf + 2 * Mf * q + 4 * max Mf Mt
  have hmass := coeffL1_le_of_coeff_le (d.P₂ b) (hdeg b) (N ^ Mf) (hcoef b)
  have hU := d.frameOf_unsubstBound_le T j hN1 hj hcu hQQ b
  have hS := d.frameOf_substBound_le T γ j R hN hT hj hcu hQQ b
  have hU0 : 0 ≤ (d.frameOf T j b).unsubstBound :=
    zero_le_one.trans (d.frameOf T j b).one_le_unsubstBound
  have hS0 : 0 ≤ (d.frameOf T j b).substBound :=
    zero_le_one.trans (d.frameOf T j b).one_le_substBound
  have hUpow : (d.frameOf T j b).unsubstBound ^ (d.P₂ b).totalDegree ≤
      (12 * N ^ (2 * Mf)) ^ q :=
    (pow_le_pow_right₀ (d.frameOf T j b).one_le_unsubstBound (hdeg b)).trans
      (pow_le_pow_left₀ hU0 hU q)
  have hC : (K : ℝ) ≤ N ^ K := by
    have hK : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
    exact hK.trans (pow_le_pow_left₀ (by norm_num) hN K)
  have hpow : N ^ M = N ^ Mf * (N ^ (2 * Mf)) ^ q * (N ^ (2 * max Mf Mt)) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    dsimp only [M]
    omega
  calc
    _ ≤ 3 * (((q + 1) ^ 3 : ℕ) * N ^ Mf) * (12 * N ^ (2 * Mf)) ^ q *
        (5 * N ^ (2 * max Mf Mt)) ^ 2 := by gcongr
    _ = (K : ℝ) * N ^ M := by
      rw [hpow]
      dsimp only [K]
      push_cast
      rw [mul_pow, mul_pow]
      ring
    _ ≤ N ^ K * N ^ M := mul_le_mul_of_nonneg_right hC (pow_nonneg hN0 _)
    _ = N ^ quadraticFormat Mf Mt q := by rw [← pow_add]; congr 1; dsimp [K, M, quadraticFormat]; omega

end
end Submission.Obl.k4_profile_adapted_degree_reduction
