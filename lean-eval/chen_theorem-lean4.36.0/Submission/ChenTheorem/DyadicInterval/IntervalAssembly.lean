import Submission.ChenTheorem.DyadicInterval.TripleIntegral

set_option autoImplicit false

open Filter Real Finset Set MeasureTheory Asymptotics
open scoped Classical

namespace Chen.DyadicInterval

/-!
# Assembly of the dyadic Chen lower bound

This file keeps the numerical margin exact, combines the three sieve estimates
with the squareful and even error bounds, and produces the eventual lower bound
for the interval Chen weight.
-/

/-- The normalized coefficient remaining after the parent, middle-prime, and
ordered-triple sieve terms are combined. -/
noncomputable def K : ℝ :=
  L₁ - L₂ / 2 - J / (4 * levelExponent)

/-- The rational argument of the logarithm in the closed form for `K`. -/
private noncomputable def marginRatio : ℝ :=
  18733753 / 12500000

private noncomputable def childIntegralAntiderivative (t : ℝ) : ℝ :=
  (1250 / 4999) *
    (Real.log t - Real.log ((4999 / 1250 : ℝ) - t))

private theorem childIntegralAntiderivative_hasDerivAt
    {t : ℝ} (htlo : 1 ≤ t) (hthi : t ≤ 8 / 3) :
    HasDerivAt childIntegralAntiderivative
      (1 / (t * ((4999 / 1250 : ℝ) - t))) t := by
  have ht0 : t ≠ 0 := by linarith
  have hgap : (4999 / 1250 : ℝ) - t ≠ 0 := by linarith
  have hgapDeriv : HasDerivAt (fun u : ℝ => (4999 / 1250 : ℝ) - u) (-1) t :=
    (hasDerivAt_id t).const_sub (4999 / 1250 : ℝ)
  have h := ((Real.hasDerivAt_log ht0).sub
    (hgapDeriv.log hgap)).const_mul (1250 / 4999 : ℝ)
  apply h.congr_deriv
  have hgap' : (4999 : ℝ) - 1250 * t ≠ 0 := by
    intro hz
    apply hgap
    linarith
  field_simp [ht0, hgap, hgap']
  ring

private theorem childIntegral_exact :
    (∫ t : ℝ in (1 : ℝ)..(8 / 3),
        1 / (t * ((4999 / 1250 : ℝ) - t))) =
      (1250 / 4999) *
        (Real.log (8 / 3) - Real.log (4997 / 3750) +
          Real.log (3749 / 1250)) := by
  have hFTC :
      (∫ t : ℝ in (1 : ℝ)..(8 / 3),
          1 / (t * ((4999 / 1250 : ℝ) - t))) =
        childIntegralAntiderivative (8 / 3) -
          childIntegralAntiderivative 1 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 8 / 3)] at ht
      exact childIntegralAntiderivative_hasDerivAt ht.1 ht.2
    · apply ContinuousOn.intervalIntegrable
      apply continuousOn_of_forall_continuousAt
      intro t ht
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 8 / 3)] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hgap : (4999 / 1250 : ℝ) - t ≠ 0 := by linarith [ht.2]
      exact continuousAt_const.div
        (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))
        (mul_ne_zero ht0 hgap)
  rw [hFTC]
  unfold childIntegralAntiderivative
  norm_num only [Real.log_one, sub_zero]
  norm_num
  ring

private theorem log_marginRatio :
    Real.log marginRatio =
      Real.log (3749 / 1250) - Real.log (8 / 3) +
        Real.log (4997 / 3750) := by
  have hA : (3749 / 1250 : ℝ) ≠ 0 := by norm_num
  have hB : (8 / 3 : ℝ) ≠ 0 := by norm_num
  have hC : (4997 / 3750 : ℝ) ≠ 0 := by norm_num
  rw [show marginRatio =
      ((3749 / 1250 : ℝ) * (4997 / 3750)) / (8 / 3) by
        unfold marginRatio
        norm_num]
  rw [Real.log_div (mul_ne_zero hA hC) hB,
    Real.log_mul hA hC]
  ring

theorem K_eq_log_margin :
    K = (2500 / 4999) * (Real.log marginRatio - J) := by
  unfold K L₁ L₂ levelExponent intervalEpsilon
  rw [show (4 - 8 * (1 / 10000 : ℝ)) = 4999 / 1250 by norm_num]
  rw [show (3 - 8 * (1 / 10000 : ℝ)) = 3749 / 1250 by norm_num]
  rw [childIntegral_exact, log_marginRatio]
  ring

private theorem log_marginRatio_gt_two_fifths :
    (2 / 5 : ℝ) < Real.log marginRatio := by
  let w : ℝ := 6233753 / 31233753
  have hw0 : 0 ≤ w := by
    dsimp only [w]
    norm_num
  have hw1 : w < 1 := by
    dsimp only [w]
    norm_num
  have hseries := Real.sum_range_le_log_div hw0 hw1 2
  have hratio : (1 + w) / (1 - w) = marginRatio := by
    dsimp only [w, marginRatio]
    norm_num
  rw [hratio] at hseries
  have hpartial :
      (1 / 5 : ℝ) <
        ∑ i ∈ range 2, w ^ (2 * i + 1) / (2 * i + 1) := by
    dsimp only [w]
    norm_num [Finset.sum_range_succ]
  linarith

/-- Lemma 32: the exact normalized main coefficient has a fixed positive
margin exceeding `1/80`. -/
theorem K_gt_one_eightieth : (1 / 80 : ℝ) < K := by
  rw [K_eq_log_margin]
  have hdiff : (1 / 40 : ℝ) < Real.log marginRatio - J := by
    linarith [log_marginRatio_gt_two_fifths, J_lt_three_eighths]
  calc
    (1 / 80 : ℝ) < (2500 / 4999) * (1 / 40) := by norm_num
    _ < (2500 / 4999) * (Real.log marginRatio - J) :=
      mul_lt_mul_of_pos_left hdiff (by norm_num)

/-- Equations (16)--(17): after one common threshold, the weighted interval
has at least `1/160` of the normalized main mass. -/
theorem eventually_W_lower_mainScale :
    ∀ᶠ x : ℕ in atTop, mainScale x / 160 ≤ W x := by
  let δ : ℝ := 1 / 1280
  let η : ℝ := twinConst / 80
  have hδ : 0 < δ := by
    dsimp only [δ]
    norm_num
  have hη : 0 < η := div_pos twinConst_pos (by norm_num)
  have hsquare := squarefulError_isLittleO.bound hη
  have heven := evenError_isLittleO.bound hη
  filter_upwards [eventually_A₁_lower δ hδ,
      eventually_A₂Sum_upper δ hδ,
      eventually_A₃_upper δ hδ,
      hsquare, heven, eventually_gt_atTop 1]
    with x hA₁ hA₂ hA₃ hsquare heven hx
  have hlog : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast hx)
  have hbase : 0 < (x : ℝ) / Real.log (x : ℝ) := by positivity
  have hscale : 0 < mainScale x := by
    unfold mainScale
    exact div_pos
      (mul_pos (mul_pos (by norm_num) twinConst_pos) (by positivity)) hlog
  rw [Real.norm_eq_abs, abs_of_nonneg (squarefulError_nonneg x),
    Real.norm_eq_abs, abs_of_pos hbase] at hsquare
  rw [Real.norm_eq_abs, abs_of_nonneg (evenError_nonneg x),
    Real.norm_eq_abs, abs_of_pos hbase] at heven
  have hcore :
      (K - 1 / 640) * mainScale x ≤
        A₁ x - (1 / 2 : ℝ) * A₂Sum x - (1 / 2 : ℝ) * A₃ x := by
    calc
      (K - 1 / 640) * mainScale x =
          (L₁ - δ) * mainScale x -
              (1 / 2 : ℝ) * ((L₂ + δ) * mainScale x) -
            (1 / 2 : ℝ) *
              ((J / (2 * levelExponent) + δ) * mainScale x) := by
        unfold K δ
        ring
      _ ≤ A₁ x - (1 / 2 : ℝ) * A₂Sum x -
          (1 / 2 : ℝ) * A₃ x :=
        sub_le_sub
          (sub_le_sub hA₁
            (mul_le_mul_of_nonneg_left hA₂ (by norm_num)))
          (mul_le_mul_of_nonneg_left hA₃ (by norm_num))
  have herrors :
      (1 / 2 : ℝ) * squarefulError x + evenError x ≤
        (3 / 640 : ℝ) * mainScale x := by
    dsimp only [η] at hsquare heven
    calc
      (1 / 2 : ℝ) * squarefulError x + evenError x ≤
          (1 / 2 : ℝ) *
              ((twinConst / 80) * ((x : ℝ) / Real.log (x : ℝ))) +
            (twinConst / 80) * ((x : ℝ) / Real.log (x : ℝ)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hsquare (by norm_num)) heven
      _ = (3 / 640 : ℝ) * mainScale x := by
        unfold mainScale
        ring
  have hchen := chenWeight_summed x (by omega)
  calc
    mainScale x / 160 = (1 / 160 : ℝ) * mainScale x := by ring
    _ ≤ (K - 1 / 160) * mainScale x := by
      apply mul_le_mul_of_nonneg_right _ hscale.le
      linarith [K_gt_one_eightieth]
    _ = (K - 1 / 640) * mainScale x -
        (3 / 640 : ℝ) * mainScale x := by ring
    _ ≤
        (A₁ x - (1 / 2 : ℝ) * A₂Sum x -
            (1 / 2 : ℝ) * A₃ x) -
          ((1 / 2 : ℝ) * squarefulError x + evenError x) :=
      sub_le_sub hcore herrors
    _ = A₁ x - (1 / 2 : ℝ) * A₂Sum x -
        (1 / 2 : ℝ) * A₃ x -
          (1 / 2 : ℝ) * squarefulError x - evenError x := by ring
    _ ≤ W x := hchen

/-- The interval Chen weight has the explicit positive lower bound used by
the terminal frozen-sum bridge. -/
theorem eventually_W_lower :
    ∀ᶠ x : ℕ in atTop,
      (twinConst / 40) * (x : ℝ) / Real.log (x : ℝ) ≤ W x := by
  filter_upwards [eventually_W_lower_mainScale] with x hx
  rw [show (twinConst / 40) * (x : ℝ) / Real.log (x : ℝ) =
      mainScale x / 160 by
    unfold mainScale
    ring]
  exact hx

/-- The dyadic Chen weight is termwise bounded by the benchmark's frozen
`cardFactors` sum. -/
theorem W_le_cardFactorsIntervalSum (x : ℕ) :
    W x ≤
      ∑ n ∈ Icc ((x + 1) / 2) (x - 2),
        if ArithmeticFunction.cardFactors (n + 2) ≤ 2 then
          ArithmeticFunction.vonMangoldt n
        else 0 := by
  unfold W lowerEndpoint upperEndpoint
  apply sum_le_sum
  intro n _
  by_cases hrough : IsRough x (n + 2)
  · by_cases hfactors : ArithmeticFunction.cardFactors (n + 2) ≤ 2
    · simp [hrough, hfactors]
    · simp [hfactors]
  · by_cases hfactors : ArithmeticFunction.cardFactors (n + 2) ≤ 2
    · simp [hrough, hfactors, ArithmeticFunction.vonMangoldt_nonneg]
    · simp [hfactors]

/-- The exact frozen weighted sum inherits the explicit dyadic lower bound. -/
theorem eventually_cardFactorsIntervalSum_lower :
    ∀ᶠ x : ℕ in atTop,
      (twinConst / 40) * (x : ℝ) / Real.log (x : ℝ) ≤
        ∑ n ∈ Icc ((x + 1) / 2) (x - 2),
          if ArithmeticFunction.cardFactors (n + 2) ≤ 2 then
            ArithmeticFunction.vonMangoldt n
          else 0 := by
  filter_upwards [eventually_W_lower] with x hx
  exact hx.trans (W_le_cardFactorsIntervalSum x)

end Chen.DyadicInterval
