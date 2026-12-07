import Submission.Concentration

open LeanEval.Analysis.WignerSemicircleProblem
open scoped ENNReal NNReal Topology BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Filter

namespace Submission.WeakConvergence

theorem integral_cos_pow_even (order : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.cos x ^ (2 * order)) =
      Real.pi * ∏ index ∈ Finset.range order,
        (2 * (index : ℝ) + 1) / (2 * index + 2) := by
  induction order with
  | zero => simp
  | succ order inductionHypothesis =>
      have reduction := integral_cos_pow (a := (0 : ℝ)) (b := Real.pi) (2 * order)
      simp at reduction
      rw [show 2 * (order + 1) = 2 * order + 2 by omega,
        reduction, inductionHypothesis, Finset.prod_range_succ]
      ring

theorem oddEvenRatioProduct_eq_centralBinom (order : ℕ) :
    (∏ index ∈ Finset.range order,
      (2 * (index : ℝ) + 1) / (2 * index + 2)) =
      (Nat.centralBinom order : ℝ) / 4 ^ order := by
  induction order with
  | zero => simp
  | succ order inductionHypothesis =>
      rw [Finset.prod_range_succ, inductionHypothesis]
      have recurrence := Nat.succ_mul_centralBinom_succ order
      have recurrenceReal :
          ((order + 1 : ℕ) : ℝ) * Nat.centralBinom (order + 1) =
            2 * (2 * (order : ℝ) + 1) * Nat.centralBinom order := by
        exact_mod_cast recurrence
      simp only [Nat.cast_add, Nat.cast_one] at recurrenceReal
      rw [pow_succ]
      field_simp
      nlinarith [recurrenceReal]

theorem integral_sin_sq_mul_cos_even (order : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi,
      Real.sin x ^ 2 * Real.cos x ^ (2 * order)) =
      Real.pi * (Nat.centralBinom order : ℝ) /
        (2 * (order + 1) * 4 ^ order) := by
  have current := integral_cos_pow_even order
  have next := integral_cos_pow_even (order + 1)
  have reduction := integral_cos_pow (a := (0 : ℝ)) (b := Real.pi) (2 * order)
  have denominatorPos : (0 : ℝ) < 2 * (order : ℝ) + 2 := by positivity
  have currentIntegrable : IntervalIntegrable
      (fun x : ℝ => Real.cos x ^ (2 * order)) volume 0 Real.pi :=
    (Real.continuous_cos.pow _).intervalIntegrable 0 Real.pi
  have nextIntegrable : IntervalIntegrable
      (fun x : ℝ => Real.cos x ^ (2 * order + 2)) volume 0 Real.pi :=
    (Real.continuous_cos.pow _).intervalIntegrable 0 Real.pi
  rw [show 2 * (order + 1) = 2 * order + 2 by omega] at next
  simp at reduction
  rw [oddEvenRatioProduct_eq_centralBinom] at current
  calc
    (∫ x in (0 : ℝ)..Real.pi,
        Real.sin x ^ 2 * Real.cos x ^ (2 * order)) =
        (∫ x in (0 : ℝ)..Real.pi, Real.cos x ^ (2 * order)) -
          ∫ x in (0 : ℝ)..Real.pi, Real.cos x ^ (2 * order + 2) := by
      rw [← intervalIntegral.integral_sub currentIntegrable nextIntegrable]
      apply intervalIntegral.integral_congr
      intro x _
      change Real.sin x ^ 2 * Real.cos x ^ (2 * order) =
        Real.cos x ^ (2 * order) - Real.cos x ^ (2 * order + 2)
      rw [Real.sin_sq]
      rw [pow_add]
      ring
    _ = (1 - (2 * (order : ℝ) + 1) / (2 * order + 2)) *
        ∫ x in (0 : ℝ)..Real.pi, Real.cos x ^ (2 * order) := by
      rw [reduction]
      ring
    _ = Real.pi * (Nat.centralBinom order : ℝ) /
        (2 * (order + 1) * 4 ^ order) := by
      rw [current]
      field_simp
      ring

theorem integral_semicircleLaw_eq_density (f : ℝ → ℝ) :
    (∫ x, f x ∂semicircleLaw) =
      ∫ x in Set.Icc (-2 : ℝ) 2, Helpers.semicircleDensityReal x * f x := by
  rw [semicircleLaw]
  change (∫ x, f x ∂(volume.restrict (Set.Icc (-2 : ℝ) 2)).withDensity
      (fun x => ENNReal.ofReal (Helpers.semicircleDensityReal x))) = _
  have densityMeasurable : Measurable (fun x : ℝ =>
      ENNReal.ofReal (Helpers.semicircleDensityReal x)) :=
    Helpers.continuous_semicircleDensityReal.measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul densityMeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (Helpers.semicircleDensityReal_nonneg x)]
  rfl

theorem semicircleDensityReal_two_mul_cos {x : ℝ}
    (xMem : x ∈ Set.Icc (0 : ℝ) Real.pi) :
    Helpers.semicircleDensityReal (2 * Real.cos x) =
      Real.sin x / Real.pi := by
  have sinNonneg := Real.sin_nonneg_of_mem_Icc xMem
  have sqrtEq : Real.sqrt (4 - (2 * Real.cos x) ^ 2) = 2 * Real.sin x := by
    rw [show 4 - (2 * Real.cos x) ^ 2 = 4 * Real.sin x ^ 2 by
      rw [Real.sin_sq]
      ring]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg sinNonneg]
  unfold Helpers.semicircleDensityReal
  rw [sqrtEq]
  field_simp [Real.pi_ne_zero]

theorem integral_pow_semicircleLaw_eq_trig (length : ℕ) :
    (∫ x, x ^ length ∂semicircleLaw) =
      (2 : ℝ) ^ (length + 1) / Real.pi *
        ∫ x in (0 : ℝ)..Real.pi,
          Real.sin x ^ 2 * Real.cos x ^ length := by
  rw [integral_semicircleLaw_eq_density]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  let integrand : ℝ → ℝ := fun x =>
    Helpers.semicircleDensityReal x * x ^ length
  have substitution := intervalIntegral.integral_comp_mul_deriv
    (a := Real.pi) (b := (0 : ℝ)) (f := fun x => 2 * Real.cos x)
    (f' := fun x => -2 * Real.sin x) (g := integrand)
    (fun x _ => by simpa using (Real.hasDerivAt_cos x).const_mul 2)
    (by fun_prop) (Helpers.continuous_semicircleDensityReal.mul
      (continuous_id.pow length))
  simp only [Real.cos_pi, Real.cos_zero, mul_neg, mul_one] at substitution
  change (∫ x in (-2 : ℝ)..2, integrand x) = _
  rw [← substitution, intervalIntegral.integral_symm]
  calc
    -(∫ x in (0 : ℝ)..Real.pi,
        integrand (2 * Real.cos x) * (-2 * Real.sin x)) =
        ∫ x in (0 : ℝ)..Real.pi,
          (2 : ℝ) ^ (length + 1) / Real.pi *
            (Real.sin x ^ 2 * Real.cos x ^ length) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro x xMem
      rw [Set.uIcc_of_le Real.pi_pos.le] at xMem
      change -(integrand (2 * Real.cos x) * (-2 * Real.sin x)) =
        (2 : ℝ) ^ (length + 1) / Real.pi *
          (Real.sin x ^ 2 * Real.cos x ^ length)
      dsimp [integrand]
      rw [semicircleDensityReal_two_mul_cos xMem]
      rw [mul_pow]
      ring
    _ = (2 : ℝ) ^ (length + 1) / Real.pi *
        ∫ x in (0 : ℝ)..Real.pi,
          Real.sin x ^ 2 * Real.cos x ^ length := by
      rw [intervalIntegral.integral_const_mul]

theorem integral_sin_sq_mul_cos_odd (order : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi,
      Real.sin x ^ 2 * Real.cos x ^ (2 * order + 1)) = 0 := by
  let integrand : ℝ → ℝ := fun x =>
    Real.sin x ^ 2 * Real.cos x ^ (2 * order + 1)
  have reflected := intervalIntegral.integral_comp_sub_left
    (a := (0 : ℝ)) (b := Real.pi) integrand Real.pi
  simp only [sub_self, sub_zero] at reflected
  have reflectionNeg :
      (∫ x in (0 : ℝ)..Real.pi, integrand (Real.pi - x)) =
        -(∫ x in (0 : ℝ)..Real.pi, integrand x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [integrand]
    rw [Real.sin_pi_sub, Real.cos_pi_sub]
    rw [show (-Real.cos x) ^ (2 * order + 1) =
        -(Real.cos x ^ (2 * order + 1)) by
      rw [Odd.neg_pow (odd_two_mul_add_one order)]]
    ring
  rw [reflectionNeg] at reflected
  dsimp [integrand] at reflected ⊢
  linarith

theorem integral_semicircleLaw_evenMoment (order : ℕ) :
    (∫ x, x ^ (2 * order) ∂semicircleLaw) = (catalan order : ℝ) := by
  rw [integral_pow_semicircleLaw_eq_trig,
    integral_sin_sq_mul_cos_even]
  have catalanRelation := succ_mul_catalan_eq_centralBinom order
  have catalanRelationReal :
      ((order + 1 : ℕ) : ℝ) * catalan order =
        Nat.centralBinom order := by
    exact_mod_cast catalanRelation
  simp only [Nat.cast_add, Nat.cast_one] at catalanRelationReal
  have powerIdentity : (2 : ℝ) ^ (2 * order + 1) = 2 * 4 ^ order := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  rw [powerIdentity]
  field_simp [Real.pi_ne_zero]
  nlinarith [catalanRelationReal]

theorem integral_semicircleLaw_oddMoment (order : ℕ) :
    (∫ x, x ^ (2 * order + 1) ∂semicircleLaw) = 0 := by
  rw [integral_pow_semicircleLaw_eq_trig,
    integral_sin_sq_mul_cos_odd]
  ring

theorem integral_pow_semicircleLaw (length : ℕ) :
    (∫ x, x ^ length ∂semicircleLaw) = Moments.limitingMoment length := by
  rcases Nat.even_or_odd' length with ⟨order, rfl | rfl⟩
  · rw [integral_semicircleLaw_evenMoment]
    simp [Moments.limitingMoment,
      show Even (2 * order) from even_iff_exists_two_mul.mpr ⟨order, rfl⟩]
  · rw [integral_semicircleLaw_oddMoment]
    have notEven : ¬Even (2 * order + 1) := by
      intro even
      obtain ⟨half, halfEq⟩ := even_iff_exists_two_mul.mp even
      omega
    simp [Moments.limitingMoment, notEven]

theorem integrable_pow_rescaled_empiricalSpectralMeasureHerm {n length : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (nPos : 0 < n) :
    Integrable (fun x : ℝ => x ^ length)
      ((empiricalSpectralMeasureHerm hW).map (fun x : ℝ => x / Real.sqrt n)) := by
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  simp only [empiricalSpectralMeasureHerm]
  rw [integrable_smul_measure]
  · rw [integrable_finsetSum_measure]
    intro index _
    exact integrable_dirac (by simp)
  · simp
  · rw [ENNReal.inv_ne_top]
    exact_mod_cast nPos.ne'

theorem integrable_pow_adaptiveESDProbability_of_pos
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) {n length : ℕ} (nPos : 0 < n) (ω : Ω) :
    Integrable (fun x : ℝ => x ^ length)
      (Moments.adaptiveESDProbability μ X n ω : Measure ℝ) := by
  rw [Moments.coe_adaptiveESDProbability_of_pos μ X nPos]
  exact integrable_pow_rescaled_empiricalSpectralMeasureHerm
    (Helpers.adaptiveNormalizedWignerMatrix_isHermitian μ X n ω) nPos

noncomputable def momentTailCutoff (radius : ℝ) (order : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ => min 1 ((|x| / radius) ^ (2 * order)))
    (continuous_const.min ((continuous_abs.div_const radius).pow (2 * order))) 1 (fun x => by
      have powerNonneg : 0 ≤ (|x| / radius) ^ (2 * order) := by
        rw [pow_mul]
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one powerNonneg)]
      exact min_le_left _ _)

theorem momentTailCutoff_nonneg (radius : ℝ) (order : ℕ) (x : ℝ) :
    0 ≤ momentTailCutoff radius order x := by
  have h : 0 ≤ (|x| / radius) ^ (2 * order) := by
    rw [pow_mul]
    positivity
  exact le_min zero_le_one h

theorem momentTailCutoff_le_power {radius : ℝ} (order : ℕ) (x : ℝ) :
    momentTailCutoff radius order x ≤
      x ^ (2 * order) / radius ^ (2 * order) := by
  calc
    momentTailCutoff radius order x ≤
        (|x| / radius) ^ (2 * order) := min_le_right _ _
    _ = |x| ^ (2 * order) / radius ^ (2 * order) := by rw [div_pow]
    _ = x ^ (2 * order) / radius ^ (2 * order) := by
      congr 1
      rw [pow_mul, pow_mul, sq_abs]

theorem momentTailCutoff_eq_one_of_radius_le_abs {radius : ℝ} (radiusPos : 0 < radius)
    {order : ℕ} {x : ℝ} (radiusLe : radius ≤ |x|) :
    momentTailCutoff radius order x = 1 := by
  rw [show momentTailCutoff radius order x =
      min 1 ((|x| / radius) ^ (2 * order)) from rfl,
    min_eq_left]
  have ratioOne : 1 ≤ |x| / radius := (le_div_iff₀ radiusPos).2 (by
    simpa using radiusLe)
  exact one_le_pow₀ ratioOne

theorem integral_momentTailCutoff_le
    (ν : ProbabilityMeasure ℝ) (radius : ℝ) (order : ℕ)
    (powerIntegrable : Integrable (fun x : ℝ => x ^ (2 * order)) (ν : Measure ℝ)) :
    (∫ x, momentTailCutoff radius order x ∂(ν : Measure ℝ)) ≤
      (∫ x, x ^ (2 * order) ∂(ν : Measure ℝ)) /
        radius ^ (2 * order) := by
  have cutoffIntegrable : Integrable (momentTailCutoff radius order)
      (ν : Measure ℝ) := (momentTailCutoff radius order).integrable _
  have scaledIntegrable : Integrable
      (fun x : ℝ => x ^ (2 * order) / radius ^ (2 * order))
        (ν : Measure ℝ) :=
    powerIntegrable.div_const _
  calc
    (∫ x, momentTailCutoff radius order x ∂(ν : Measure ℝ)) ≤
        ∫ x, x ^ (2 * order) / radius ^ (2 * order) ∂(ν : Measure ℝ) := by
      apply integral_mono cutoffIntegrable scaledIntegrable
      intro x
      exact momentTailCutoff_le_power order x
    _ = (∫ x, x ^ (2 * order) ∂(ν : Measure ℝ)) /
        radius ^ (2 * order) := by
      rw [integral_div]

theorem ae_mem_Icc_semicircleLaw :
    ∀ᵐ x ∂semicircleLaw, x ∈ Set.Icc (-2 : ℝ) 2 := by
  rw [ae_iff]
  change semicircleLaw (Set.Icc (-2 : ℝ) 2)ᶜ = 0
  exact Helpers.semicircleLaw_apply_compl_Icc

theorem integrable_pow_semicircleLaw (length : ℕ) :
    Integrable (fun x : ℝ => x ^ length) semicircleLaw := by
  letI : IsProbabilityMeasure semicircleLaw :=
    IsProbabilityMeasure.mk Helpers.semicircleLaw_apply_univ
  apply Integrable.mono' (integrable_const (2 ^ length : ℝ)) (by fun_prop)
  filter_upwards [ae_mem_Icc_semicircleLaw] with x xMem
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg x)
    (abs_le.mpr ⟨by linarith [xMem.1], xMem.2⟩) length

theorem integrable_pow_adaptiveESDProbability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) (n length : ℕ) (ω : Ω) :
    Integrable (fun x : ℝ => x ^ length)
      (Moments.adaptiveESDProbability μ X n ω : Measure ℝ) := by
  by_cases nPos : 0 < n
  · exact integrable_pow_adaptiveESDProbability_of_pos μ X nPos ω
  · have nZero : n = 0 := Nat.eq_zero_of_not_pos nPos
    subst n
    have probabilityZero : Moments.adaptiveESDProbability μ X 0 ω =
        Moments.semicircleProbability := by
      simp [Moments.adaptiveESDProbability]
    rw [probabilityZero, Moments.coe_semicircleProbability]
    exact integrable_pow_semicircleLaw length

theorem measureReal_compl_Icc_le_momentTailCutoff
    (ν : ProbabilityMeasure ℝ) {radius : ℝ} (radiusPos : 0 < radius)
    (order : ℕ) :
    (ν : Measure ℝ).real (Set.Icc (-radius) radius)ᶜ ≤
      ∫ x, momentTailCutoff radius order x ∂(ν : Measure ℝ) := by
  let outside := (Set.Icc (-radius) radius)ᶜ
  have indicatorIntegrable : Integrable (outside.indicator (fun _ : ℝ => (1 : ℝ)))
      (ν : Measure ℝ) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Icc.compl
  have cutoffIntegrable : Integrable (momentTailCutoff radius order)
      (ν : Measure ℝ) := (momentTailCutoff radius order).integrable _
  rw [← integral_indicator_one measurableSet_Icc.compl]
  apply integral_mono indicatorIntegrable cutoffIntegrable
  intro x
  by_cases xOutside : x ∈ outside
  · have radiusLe : radius ≤ |x| := by
      dsimp [outside] at xOutside
      simp only [Set.mem_compl_iff, Set.mem_Icc] at xOutside
      by_cases lower : -radius ≤ x
      · have radiusLt : radius < x := lt_of_not_ge (not_and_or.mp xOutside |>.resolve_left
          (not_not.mpr lower))
        exact radiusLt.le.trans (le_abs_self x)
      · have xLt : x < -radius := lt_of_not_ge lower
        rw [abs_of_neg (lt_of_lt_of_le xLt (neg_nonpos.mpr radiusPos.le))]
        linarith
    rw [Set.indicator_of_mem xOutside,
      momentTailCutoff_eq_one_of_radius_le_abs radiusPos radiusLe]
  · rw [Set.indicator_of_notMem xOutside]
    exact momentTailCutoff_nonneg radius order x

theorem isTightMeasureSet_range_of_secondMoment_bound
    (ν : ℕ → ProbabilityMeasure ℝ) {constant : ℝ} (constantNonneg : 0 ≤ constant)
    (secondIntegrable : ∀ n,
      Integrable (fun x : ℝ => x ^ 2) (ν n : Measure ℝ))
    (secondBound : ∀ n, (∫ x, x ^ 2 ∂(ν n : Measure ℝ)) ≤ constant) :
    IsTightMeasureSet {((ρ : ProbabilityMeasure ℝ) : Measure ℝ) | ρ ∈ Set.range ν} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro epsilon epsilonPos
  by_cases epsilonTop : epsilon = ⊤
  · refine ⟨∅, isCompact_empty, ?_⟩
    intro measure measureMem
    simp [epsilonTop]
  · have epsilonRealPos : 0 < epsilon.toReal := ENNReal.toReal_pos epsilonPos.ne' epsilonTop
    let radius := Real.sqrt (constant / epsilon.toReal) + 1
    have ratioNonneg : 0 ≤ constant / epsilon.toReal :=
      div_nonneg constantNonneg epsilonRealPos.le
    have radiusPos : 0 < radius := by
      dsimp [radius]
      positivity
    have radiusBound : constant / radius ^ 2 ≤ epsilon.toReal := by
      have sqrtSquare := Real.sq_sqrt ratioNonneg
      have constantEq : constant = epsilon.toReal *
          Real.sqrt (constant / epsilon.toReal) ^ 2 := by
        rw [sqrtSquare]
        field_simp
      have squareGrowth : Real.sqrt (constant / epsilon.toReal) ^ 2 ≤
          (Real.sqrt (constant / epsilon.toReal) + 1) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (constant / epsilon.toReal)]
      dsimp [radius]
      rw [div_le_iff₀ (sq_pos_of_pos (by positivity :
        0 < Real.sqrt (constant / epsilon.toReal) + 1))]
      calc
        constant = epsilon.toReal *
            Real.sqrt (constant / epsilon.toReal) ^ 2 := constantEq
        _ ≤ epsilon.toReal *
            (Real.sqrt (constant / epsilon.toReal) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left squareGrowth epsilonRealPos.le
    refine ⟨Set.Icc (-radius) radius, isCompact_Icc, ?_⟩
    intro measure measureMem
    obtain ⟨probability, ⟨n, rfl⟩, rfl⟩ := measureMem
    have tailReal :
        (ν n : Measure ℝ).real (Set.Icc (-radius) radius)ᶜ ≤ epsilon.toReal := by
      calc
        (ν n : Measure ℝ).real (Set.Icc (-radius) radius)ᶜ ≤
            ∫ x, momentTailCutoff radius 1 x ∂(ν n : Measure ℝ) :=
          measureReal_compl_Icc_le_momentTailCutoff (ν n) radiusPos 1
        _ ≤ (∫ x, x ^ 2 ∂(ν n : Measure ℝ)) / radius ^ 2 := by
          simpa using integral_momentTailCutoff_le (ν n) radius 1
            (secondIntegrable n)
        _ ≤ constant / radius ^ 2 := by
          exact div_le_div_of_nonneg_right (secondBound n) (sq_nonneg radius)
        _ ≤ epsilon.toReal := radiusBound
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ν n : Measure ℝ) _),
      ENNReal.ofReal_le_iff_le_toReal epsilonTop]
    exact tailReal

theorem exists_uniform_adaptiveSecondMoment_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) (ω : Ω)
    (momentLimits : ∀ length : ℕ,
      Tendsto (fun n => Moments.adaptiveRandomMoment μ X length n ω)
        atTop (𝓝 (Moments.limitingMoment length))) :
    ∃ constant : ℝ, 0 ≤ constant ∧ ∀ n,
      Moments.adaptiveRandomMoment μ X 2 n ω ≤ constant := by
  have limitingTwo : Moments.limitingMoment 2 = 1 := by
    norm_num [Moments.limitingMoment, catalan]
  have eventuallyTwo : ∀ᶠ n : ℕ in atTop,
      Moments.adaptiveRandomMoment μ X 2 n ω ≤ 2 := by
    apply (momentLimits 2).eventually_le_const
    rw [limitingTwo]
    norm_num
  obtain ⟨threshold, thresholdBound⟩ := eventually_atTop.1 eventuallyTwo
  let constant := 2 + ∑ n ∈ Finset.range threshold,
    |Moments.adaptiveRandomMoment μ X 2 n ω|
  refine ⟨constant, by
    dsimp [constant]
    positivity, fun n => ?_⟩
  by_cases nLt : n < threshold
  · have termLe : |Moments.adaptiveRandomMoment μ X 2 n ω| ≤
        ∑ index ∈ Finset.range threshold,
          |Moments.adaptiveRandomMoment μ X 2 index ω| := by
      exact Finset.single_le_sum
        (s := Finset.range threshold)
        (f := fun index => |Moments.adaptiveRandomMoment μ X 2 index ω|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr nLt)
    calc
      Moments.adaptiveRandomMoment μ X 2 n ω ≤
          |Moments.adaptiveRandomMoment μ X 2 n ω| := le_abs_self _
      _ ≤ ∑ index ∈ Finset.range threshold,
          |Moments.adaptiveRandomMoment μ X 2 index ω| := termLe
      _ ≤ constant := by
        dsimp [constant]
        linarith
  · have currentLe := thresholdBound n (Nat.le_of_not_gt nLt)
    calc
      Moments.adaptiveRandomMoment μ X 2 n ω ≤ 2 := currentLe
      _ ≤ constant := by
        dsimp [constant]
        have sumNonneg : 0 ≤ ∑ index ∈ Finset.range threshold,
            |Moments.adaptiveRandomMoment μ X 2 index ω| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith

theorem isTightMeasureSet_adaptiveESDProbability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) (ω : Ω)
    (momentLimits : ∀ length : ℕ,
      Tendsto (fun n => Moments.adaptiveRandomMoment μ X length n ω)
        atTop (𝓝 (Moments.limitingMoment length))) :
    IsTightMeasureSet
      {((ρ : ProbabilityMeasure ℝ) : Measure ℝ) |
        ρ ∈ Set.range (fun n => Moments.adaptiveESDProbability μ X n ω)} := by
  obtain ⟨constant, constantNonneg, secondBound⟩ :=
    exists_uniform_adaptiveSecondMoment_bound μ X ω momentLimits
  apply isTightMeasureSet_range_of_secondMoment_bound
    (fun n => Moments.adaptiveESDProbability μ X n ω) constantNonneg
  · intro n
    exact integrable_pow_adaptiveESDProbability μ X n 2 ω
  · intro n
    exact secondBound n

theorem catalan_le_four_pow (order : ℕ) : catalan order ≤ 4 ^ order := by
  rw [catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow order)

theorem measureReal_compl_Icc_three_eq_zero_of_moment_limits
    (ν : ℕ → ProbabilityMeasure ℝ) (limit : ProbabilityMeasure ℝ)
    (weakLimit : Tendsto ν atTop (𝓝 limit))
    (powerIntegrable : ∀ n length,
      Integrable (fun x : ℝ => x ^ length) (ν n : Measure ℝ))
    (momentLimits : ∀ length : ℕ,
      Tendsto (fun n => ∫ x, x ^ length ∂(ν n : Measure ℝ))
        atTop (𝓝 (Moments.limitingMoment length))) :
    (limit : Measure ℝ).real (Set.Icc (-3 : ℝ) 3)ᶜ = 0 := by
  have tailLe (order : ℕ) :
      (limit : Measure ℝ).real (Set.Icc (-3 : ℝ) 3)ᶜ ≤
        (4 / 9 : ℝ) ^ order := by
    have cutoffLimit :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weakLimit)
        (momentTailCutoff 3 order)
    have momentLimit := (momentLimits (2 * order)).div_const
      (3 ^ (2 * order) : ℝ)
    have cutoffLeMoment : ∀ n,
        (∫ x, momentTailCutoff 3 order x ∂(ν n : Measure ℝ)) ≤
          (∫ x, x ^ (2 * order) ∂(ν n : Measure ℝ)) /
            3 ^ (2 * order) := fun n =>
      integral_momentTailCutoff_le (ν n) 3 order
        (powerIntegrable n (2 * order))
    have limitCutoffLe :
        (∫ x, momentTailCutoff 3 order x ∂(limit : Measure ℝ)) ≤
          Moments.limitingMoment (2 * order) / 3 ^ (2 * order) :=
      le_of_tendsto_of_tendsto cutoffLimit momentLimit
        (Filter.Eventually.of_forall cutoffLeMoment)
    calc
      (limit : Measure ℝ).real (Set.Icc (-3 : ℝ) 3)ᶜ ≤
          ∫ x, momentTailCutoff 3 order x ∂(limit : Measure ℝ) :=
        measureReal_compl_Icc_le_momentTailCutoff limit (by norm_num) order
      _ ≤ Moments.limitingMoment (2 * order) / 3 ^ (2 * order) :=
        limitCutoffLe
      _ = (catalan order : ℝ) / 3 ^ (2 * order) := by
        simp [Moments.limitingMoment,
          show Even (2 * order) from even_iff_exists_two_mul.mpr ⟨order, rfl⟩]
      _ ≤ (4 ^ order : ℕ) / 3 ^ (2 * order) := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast catalan_le_four_pow order)
          (by positivity)
      _ = (4 / 9 : ℝ) ^ order := by
        rw [div_pow, pow_mul]
        norm_num
  have geometricLimit : Tendsto (fun order : ℕ => (4 / 9 : ℝ) ^ order)
      atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have tailNonpos :
      (limit : Measure ℝ).real (Set.Icc (-3 : ℝ) 3)ᶜ ≤ 0 :=
    ge_of_tendsto geometricLimit (Filter.Eventually.of_forall tailLe)
  exact le_antisymm tailNonpos measureReal_nonneg

noncomputable def clippedPower (radius : ℝ) (length : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ => (max (-radius) (min radius x)) ^ length)
    ((continuous_const.max (continuous_const.min continuous_id)).pow length)
    (|radius| ^ length) (fun x => by
      rw [Real.norm_eq_abs, abs_pow]
      apply pow_le_pow_left₀ (abs_nonneg _) _ length
      exact abs_le.mpr ⟨by
        exact (neg_le_neg (le_abs_self radius)).trans (le_max_left _ _), by
        exact max_le (neg_le_abs radius)
          ((min_le_left _ _).trans (le_abs_self radius))⟩)

theorem clippedPower_eq_power_of_mem_Icc {radius : ℝ} {length : ℕ} {x : ℝ}
    (xMem : x ∈ Set.Icc (-radius) radius) :
    clippedPower radius length x = x ^ length := by
  change (max (-radius) (min radius x)) ^ length = x ^ length
  rw [min_eq_right xMem.2, max_eq_right xMem.1]

theorem abs_clippedPower_le {radius : ℝ} (radiusNonneg : 0 ≤ radius)
    (length : ℕ) (x : ℝ) :
    |clippedPower radius length x| ≤ radius ^ length := by
  change |(max (-radius) (min radius x)) ^ length| ≤ radius ^ length
  rw [abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _) _ length
  exact abs_le.mpr ⟨by
    exact le_max_left _ _, by
    exact max_le (by linarith) (min_le_left _ _)⟩

theorem ae_mem_Icc_of_measureReal_compl_eq_zero
    (ν : ProbabilityMeasure ℝ) {radius : ℝ}
    (support : (ν : Measure ℝ).real (Set.Icc (-radius) radius)ᶜ = 0) :
    ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Set.Icc (-radius) radius := by
  rw [ae_iff]
  change (ν : Measure ℝ) (Set.Icc (-radius) radius)ᶜ = 0
  have toRealZero : ((ν : Measure ℝ) (Set.Icc (-radius) radius)ᶜ).toReal = 0 := by
    simpa only [measureReal_def] using support
  rcases ENNReal.toReal_eq_zero_iff _ |>.mp toRealZero with measureZero | measureTop
  · exact measureZero
  · exact (measure_ne_top (ν : Measure ℝ) _ measureTop).elim

theorem integrable_power_of_measureReal_compl_Icc_eq_zero
    (ν : ProbabilityMeasure ℝ) {radius : ℝ} (_radiusNonneg : 0 ≤ radius)
    (support : (ν : Measure ℝ).real (Set.Icc (-radius) radius)ᶜ = 0)
    (length : ℕ) :
    Integrable (fun x : ℝ => x ^ length) (ν : Measure ℝ) := by
  apply Integrable.mono' (integrable_const (radius ^ length : ℝ)) (by fun_prop)
  filter_upwards [ae_mem_Icc_of_measureReal_compl_eq_zero ν support] with x xMem
  rw [Real.norm_eq_abs, abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg x) _ length
  exact abs_le.mpr xMem

theorem abs_power_sub_clippedPower_le {length highOrder : ℕ}
    (lengthLe : length ≤ highOrder) (highEven : Even highOrder) (x : ℝ) :
    |x ^ length - clippedPower 4 length x| ≤
      2 * x ^ highOrder / 4 ^ (highOrder - length) := by
  have highPowerNonneg : 0 ≤ x ^ highOrder := Even.pow_nonneg highEven x
  by_cases xInside : x ∈ Set.Icc (-4 : ℝ) 4
  · rw [clippedPower_eq_power_of_mem_Icc xInside, sub_self, abs_zero]
    positivity
  · have fourLeAbs : 4 ≤ |x| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at xInside
      rcases xInside with xLt | fourLt
      · rw [abs_of_neg (by linarith)]
        linarith
      · exact fourLt.le.trans (le_abs_self x)
    have clipLe : |clippedPower 4 length x| ≤ |x| ^ length :=
      (abs_clippedPower_le (by norm_num) length x).trans
        (pow_le_pow_left₀ (by norm_num) fourLeAbs length)
    have baseTail : |x| ^ length ≤
        |x| ^ highOrder / 4 ^ (highOrder - length) := by
      obtain ⟨excess, rfl⟩ := Nat.exists_eq_add_of_le lengthLe
      simp only [Nat.add_sub_cancel_left, pow_add]
      rw [mul_div_assoc, ← div_pow]
      have ratioOne : (1 : ℝ) ≤ |x| / 4 :=
        (one_le_div (by norm_num)).mpr fourLeAbs
      have ratioPowerOne : (1 : ℝ) ≤ (|x| / 4) ^ excess := by
        simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) ratioOne excess
      calc
        |x| ^ length = |x| ^ length * 1 := by ring
        _ ≤ |x| ^ length * (|x| / 4) ^ excess :=
          mul_le_mul_of_nonneg_left ratioPowerOne (by positivity)
    calc
      |x ^ length - clippedPower 4 length x| ≤
          |x ^ length| + |clippedPower 4 length x| := abs_sub _ _
      _ ≤ |x| ^ length + |x| ^ length := by
        rw [abs_pow]
        gcongr
      _ ≤ 2 * (|x| ^ highOrder / 4 ^ (highOrder - length)) := by
        linarith
      _ = 2 * x ^ highOrder / 4 ^ (highOrder - length) := by
        rw [← abs_pow, abs_of_nonneg highPowerNonneg]
        ring

theorem abs_integral_power_sub_clippedPower_le
    (ν : ProbabilityMeasure ℝ) {length highOrder : ℕ}
    (lengthLe : length ≤ highOrder) (highEven : Even highOrder)
    (lengthIntegrable : Integrable (fun x : ℝ => x ^ length) (ν : Measure ℝ))
    (highIntegrable : Integrable (fun x : ℝ => x ^ highOrder) (ν : Measure ℝ)) :
    |(∫ x, x ^ length ∂(ν : Measure ℝ)) -
        ∫ x, clippedPower 4 length x ∂(ν : Measure ℝ)| ≤
      2 * (∫ x, x ^ highOrder ∂(ν : Measure ℝ)) /
        4 ^ (highOrder - length) := by
  have clippedIntegrable := (clippedPower 4 length).integrable (ν : Measure ℝ)
  have differenceIntegrable := lengthIntegrable.sub clippedIntegrable
  have boundIntegrable : Integrable
      (fun x : ℝ => 2 * x ^ highOrder / 4 ^ (highOrder - length))
      (ν : Measure ℝ) := (highIntegrable.const_mul 2).div_const _
  rw [← integral_sub lengthIntegrable clippedIntegrable]
  calc
    |∫ x, x ^ length - clippedPower 4 length x ∂(ν : Measure ℝ)| ≤
        ∫ x, |x ^ length - clippedPower 4 length x| ∂(ν : Measure ℝ) :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x, 2 * x ^ highOrder / 4 ^ (highOrder - length)
          ∂(ν : Measure ℝ) :=
      integral_mono differenceIntegrable.abs boundIntegrable
        (abs_power_sub_clippedPower_le lengthLe highEven)
    _ = 2 * (∫ x, x ^ highOrder ∂(ν : Measure ℝ)) /
          4 ^ (highOrder - length) := by
      rw [integral_div, integral_const_mul]

theorem integral_power_eq_integral_clippedPower_of_support
    (ν : ProbabilityMeasure ℝ) {length : ℕ}
    (support : (ν : Measure ℝ).real (Set.Icc (-3 : ℝ) 3)ᶜ = 0) :
    (∫ x, x ^ length ∂(ν : Measure ℝ)) =
      ∫ x, clippedPower 4 length x ∂(ν : Measure ℝ) := by
  apply integral_congr_ae
  filter_upwards [ae_mem_Icc_of_measureReal_compl_eq_zero ν support] with x xMem
  symm
  apply clippedPower_eq_power_of_mem_Icc
  exact ⟨by linarith [xMem.1], by linarith [xMem.2]⟩

theorem tendsto_integral_power_of_moment_limits
    (ν : ℕ → ProbabilityMeasure ℝ) (limit : ProbabilityMeasure ℝ)
    (weakLimit : Tendsto ν atTop (𝓝 limit))
    (powerIntegrable : ∀ n length,
      Integrable (fun x : ℝ => x ^ length) (ν n : Measure ℝ))
    (momentLimits : ∀ length : ℕ,
      Tendsto (fun n => ∫ x, x ^ length ∂(ν n : Measure ℝ))
        atTop (𝓝 (Moments.limitingMoment length)))
    (support : (limit : Measure ℝ).real (Set.Icc (-3 : ℝ) 3)ᶜ = 0)
    (length : ℕ) :
    Tendsto (fun n => ∫ x, x ^ length ∂(ν n : Measure ℝ))
      atTop (𝓝 (∫ x, x ^ length ∂(limit : Measure ℝ))) := by
  have clippedLimit : Tendsto
      (fun n => ∫ x, clippedPower 4 length x ∂(ν n : Measure ℝ))
      atTop (𝓝 (∫ x, clippedPower 4 length x ∂(limit : Measure ℝ))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weakLimit
      (clippedPower 4 length)
  have tailLimit : Tendsto
      (fun n => (∫ x, x ^ length ∂(ν n : Measure ℝ)) -
        ∫ x, clippedPower 4 length x ∂(ν n : Measure ℝ))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro epsilon epsilonPos
    obtain ⟨order, orderBound⟩ := exists_pow_lt_of_lt_one
      (x := epsilon / 4) (y := (1 / 4 : ℝ)) (by positivity) (by norm_num)
    let highOrder := 2 * (order + length)
    have highEven : Even highOrder :=
      even_iff_exists_two_mul.mpr ⟨order + length, rfl⟩
    have lengthLe : length ≤ highOrder := by
      dsimp [highOrder]
      omega
    have limitingHighOrder : Moments.limitingMoment highOrder =
        (catalan (order + length) : ℝ) := by
      simp [Moments.limitingMoment, highEven, highOrder]
    have eventualMomentUpper : ∀ᶠ n in atTop,
        (∫ x, x ^ highOrder ∂(ν n : Measure ℝ)) <
          Moments.limitingMoment highOrder + 1 :=
      (momentLimits highOrder).eventually
        (eventually_lt_nhds (lt_add_one (Moments.limitingMoment highOrder)))
    obtain ⟨threshold, thresholdBound⟩ :=
      eventually_atTop.mp eventualMomentUpper
    refine ⟨threshold, fun n nGe => ?_⟩
    have momentUpper := thresholdBound n nGe
    have catalanBound : (catalan (order + length) : ℝ) ≤
        (4 : ℝ) ^ (order + length) := by
      exact_mod_cast catalan_le_four_pow (order + length)
    have oneBound : (1 : ℝ) ≤ 4 ^ (order + length) :=
      one_le_pow₀ (by norm_num)
    rw [limitingHighOrder] at momentUpper
    have momentCrude : (∫ x, x ^ highOrder ∂(ν n : Measure ℝ)) <
        2 * (4 : ℝ) ^ (order + length) := by
      linarith
    have ratioIdentity :
        2 * (2 * (4 : ℝ) ^ (order + length)) /
            4 ^ (highOrder - length) =
          4 * (1 / 4 : ℝ) ^ order := by
      dsimp [highOrder]
      rw [show 2 * (order + length) - length = 2 * order + length by omega,
        pow_add, pow_add, pow_mul, div_pow]
      norm_num
      field_simp
      rw [← pow_mul, Nat.mul_comm order 2, pow_mul]
      norm_num
      ring
    rw [Real.dist_eq, sub_zero]
    calc
      |(∫ x, x ^ length ∂(ν n : Measure ℝ)) -
          ∫ x, clippedPower 4 length x ∂(ν n : Measure ℝ)| ≤
          2 * (∫ x, x ^ highOrder ∂(ν n : Measure ℝ)) /
            4 ^ (highOrder - length) :=
        abs_integral_power_sub_clippedPower_le (ν n) lengthLe highEven
          (powerIntegrable n length) (powerIntegrable n highOrder)
      _ < 2 * (2 * (4 : ℝ) ^ (order + length)) /
            4 ^ (highOrder - length) := by
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left momentCrude (by norm_num))
          (by positivity)
      _ = 4 * (1 / 4 : ℝ) ^ order := ratioIdentity
      _ < epsilon := by linarith
  have combinedLimit := tailLimit.add clippedLimit
  rw [integral_power_eq_integral_clippedPower_of_support limit support (length := length)]
  simpa only [sub_add_cancel, zero_add] using combinedLimit

theorem integrable_polynomial_eval_of_support
    (ν : ProbabilityMeasure ℝ)
    (support : (ν : Measure ℝ).real (Set.Icc (-3 : ℝ) 3)ᶜ = 0)
    (polynomial : Polynomial ℝ) :
    Integrable (fun x : ℝ => polynomial.eval x) (ν : Measure ℝ) := by
  rw [show (fun x : ℝ => polynomial.eval x) =
      fun x => ∑ index ∈ Finset.range (polynomial.natDegree + 1),
        polynomial.coeff index * x ^ index by
    funext x
    exact polynomial.eval_eq_sum_range x]
  apply integrable_finsetSum
  intro index _
  exact (integrable_power_of_measureReal_compl_Icc_eq_zero ν (by norm_num)
    support index).const_mul _

theorem integral_polynomial_eq_of_moments
    (μ ν : ProbabilityMeasure ℝ)
    (μSupport : (μ : Measure ℝ).real (Set.Icc (-3 : ℝ) 3)ᶜ = 0)
    (νSupport : (ν : Measure ℝ).real (Set.Icc (-3 : ℝ) 3)ᶜ = 0)
    (moments : ∀ length : ℕ,
      (∫ x, x ^ length ∂(μ : Measure ℝ)) =
        ∫ x, x ^ length ∂(ν : Measure ℝ))
    (polynomial : Polynomial ℝ) :
    (∫ x, polynomial.eval x ∂(μ : Measure ℝ)) =
      ∫ x, polynomial.eval x ∂(ν : Measure ℝ) := by
  have μPowerIntegrable (index : ℕ) :=
    integrable_power_of_measureReal_compl_Icc_eq_zero μ (by norm_num)
      μSupport index
  have νPowerIntegrable (index : ℕ) :=
    integrable_power_of_measureReal_compl_Icc_eq_zero ν (by norm_num)
      νSupport index
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ (fun index _ => (μPowerIntegrable index).const_mul _),
    integral_finsetSum _ (fun index _ => (νPowerIntegrable index).const_mul _)]
  apply Finset.sum_congr rfl
  intro index indexMem
  rw [integral_const_mul, integral_const_mul, moments index]

theorem abs_integral_polynomial_sub_boundedContinuous_le
    (ν : ProbabilityMeasure ℝ)
    (support : (ν : Measure ℝ).real (Set.Icc (-3 : ℝ) 3)ᶜ = 0)
    (f : ℝ →ᵇ ℝ) (polynomial : Polynomial ℝ) {epsilon : ℝ}
    (near : ‖polynomial.toContinuousMapOn (Set.Icc (-3 : ℝ) 3) -
      (⟨fun x : Set.Icc (-3 : ℝ) 3 => f x.1,
        f.continuous.comp continuous_subtype_val⟩ : C(Set.Icc (-3 : ℝ) 3, ℝ))‖ < epsilon) :
    |(∫ x, polynomial.eval x ∂(ν : Measure ℝ)) -
        ∫ x, f x ∂(ν : Measure ℝ)| ≤ epsilon := by
  have polynomialIntegrable :=
    integrable_polynomial_eval_of_support ν support polynomial
  have fIntegrable := f.integrable (ν : Measure ℝ)
  have differenceIntegrable := polynomialIntegrable.sub fIntegrable
  have pointNear {x : ℝ} (xMem : x ∈ Set.Icc (-3 : ℝ) 3) :
      |polynomial.eval x - f x| ≤ epsilon := by
    let point : Set.Icc (-3 : ℝ) 3 := ⟨x, xMem⟩
    have evalLe := ContinuousMap.norm_coe_le_norm
      (polynomial.toContinuousMapOn (Set.Icc (-3 : ℝ) 3) -
        (⟨fun y : Set.Icc (-3 : ℝ) 3 => f y.1,
          f.continuous.comp continuous_subtype_val⟩ : C(Set.Icc (-3 : ℝ) 3, ℝ))) point
    have bound := evalLe.trans (le_of_lt near)
    simpa [point, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply, Real.norm_eq_abs] using bound
  rw [← integral_sub polynomialIntegrable fIntegrable]
  calc
    |∫ x, polynomial.eval x - f x ∂(ν : Measure ℝ)| ≤
        ∫ x, |polynomial.eval x - f x| ∂(ν : Measure ℝ) :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _x, epsilon ∂(ν : Measure ℝ) := by
      apply integral_mono_ae differenceIntegrable.abs (integrable_const epsilon)
      filter_upwards [ae_mem_Icc_of_measureReal_compl_eq_zero ν support] with x xMem
      exact pointNear xMem
    _ = epsilon := by simp

theorem probabilityMeasure_eq_of_compactSupport_and_moments
    (μ ν : ProbabilityMeasure ℝ)
    (μSupport : (μ : Measure ℝ).real (Set.Icc (-3 : ℝ) 3)ᶜ = 0)
    (νSupport : (ν : Measure ℝ).real (Set.Icc (-3 : ℝ) 3)ᶜ = 0)
    (moments : ∀ length : ℕ,
      (∫ x, x ^ length ∂(μ : Measure ℝ)) =
        ∫ x, x ^ length ∂(ν : Measure ℝ)) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply eq_of_abs_sub_le_all
  intro epsilon epsilonPos
  let restricted : C(Set.Icc (-3 : ℝ) 3, ℝ) :=
    ⟨fun x => f x.1, f.continuous.comp continuous_subtype_val⟩
  obtain ⟨polynomial, near⟩ := exists_polynomial_near_continuousMap
    (-3 : ℝ) 3 restricted (epsilon / 3) (by positivity)
  have μError := abs_integral_polynomial_sub_boundedContinuous_le
    μ μSupport f polynomial near
  have νError := abs_integral_polynomial_sub_boundedContinuous_le
    ν νSupport f polynomial near
  have polynomialIntegralEq := integral_polynomial_eq_of_moments
    μ ν μSupport νSupport moments polynomial
  calc
    |(∫ x, f x ∂(μ : Measure ℝ)) - ∫ x, f x ∂(ν : Measure ℝ)| ≤
        |(∫ x, f x ∂(μ : Measure ℝ)) -
          ∫ x, polynomial.eval x ∂(μ : Measure ℝ)| +
        |(∫ x, polynomial.eval x ∂(μ : Measure ℝ)) -
          ∫ x, f x ∂(ν : Measure ℝ)| := abs_sub_le _ _ _
    _ = |(∫ x, polynomial.eval x ∂(μ : Measure ℝ)) -
          ∫ x, f x ∂(μ : Measure ℝ)| +
        |(∫ x, polynomial.eval x ∂(ν : Measure ℝ)) -
          ∫ x, f x ∂(ν : Measure ℝ)| := by
      rw [abs_sub_comm (∫ x, f x ∂(μ : Measure ℝ)), polynomialIntegralEq]
    _ ≤ epsilon / 3 + epsilon / 3 := add_le_add μError νError
    _ ≤ epsilon := by linarith

theorem mapClusterPt_adaptiveESDProbability_eq_semicircle
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) (ω : Ω)
    (momentLimits : ∀ length : ℕ,
      Tendsto (fun n => Moments.adaptiveRandomMoment μ X length n ω)
        atTop (𝓝 (Moments.limitingMoment length)))
    (limit : ProbabilityMeasure ℝ)
    (cluster : MapClusterPt limit atTop
      (fun n => Moments.adaptiveESDProbability μ X n ω)) :
    limit = Moments.semicircleProbability := by
  obtain ⟨subsequence, subsequenceMono, subsequenceLimit⟩ := cluster.tendsto_subseq
  have weakSubsequenceLimit : Tendsto
      (fun n => Moments.adaptiveESDProbability μ X (subsequence n) ω)
      atTop (𝓝 limit) := by
    simpa [Function.comp_def] using subsequenceLimit
  have subsequenceMomentLimits (length : ℕ) : Tendsto
      (fun n => ∫ x, x ^ length
        ∂(Moments.adaptiveESDProbability μ X (subsequence n) ω : Measure ℝ))
      atTop (𝓝 (Moments.limitingMoment length)) := by
    simpa [Function.comp_def, Moments.adaptiveRandomMoment] using
      (momentLimits length).comp subsequenceMono.tendsto_atTop
  have subsequencePowerIntegrable (n length : ℕ) :
      Integrable (fun x : ℝ => x ^ length)
        (Moments.adaptiveESDProbability μ X (subsequence n) ω : Measure ℝ) :=
    integrable_pow_adaptiveESDProbability μ X (subsequence n) length ω
  have limitSupport := measureReal_compl_Icc_three_eq_zero_of_moment_limits
    (fun n => Moments.adaptiveESDProbability μ X (subsequence n) ω)
    limit weakSubsequenceLimit subsequencePowerIntegrable subsequenceMomentLimits
  have limitMoments (length : ℕ) :
      (∫ x, x ^ length ∂(limit : Measure ℝ)) = Moments.limitingMoment length :=
    tendsto_nhds_unique
      (tendsto_integral_power_of_moment_limits
        (fun n => Moments.adaptiveESDProbability μ X (subsequence n) ω)
        limit weakSubsequenceLimit subsequencePowerIntegrable
        subsequenceMomentLimits limitSupport length)
      (subsequenceMomentLimits length)
  have semicircleSupport :
      (Moments.semicircleProbability : Measure ℝ).real
        (Set.Icc (-3 : ℝ) 3)ᶜ = 0 := by
    rw [Moments.coe_semicircleProbability]
    have subset : (Set.Icc (-3 : ℝ) 3)ᶜ ⊆ (Set.Icc (-2 : ℝ) 2)ᶜ :=
      Set.compl_subset_compl.mpr (Set.Icc_subset_Icc (by norm_num) (by norm_num))
    have measureZero : semicircleLaw (Set.Icc (-3 : ℝ) 3)ᶜ = 0 :=
      measure_mono_null subset Helpers.semicircleLaw_apply_compl_Icc
    simp [measureReal_def, measureZero]
  apply probabilityMeasure_eq_of_compactSupport_and_moments
    limit Moments.semicircleProbability limitSupport semicircleSupport
  intro length
  rw [limitMoments, Moments.coe_semicircleProbability,
    integral_pow_semicircleLaw]

theorem tendsto_adaptiveESDProbability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) (ω : Ω)
    (momentLimits : ∀ length : ℕ,
      Tendsto (fun n => Moments.adaptiveRandomMoment μ X length n ω)
        atTop (𝓝 (Moments.limitingMoment length))) :
    Tendsto (fun n => Moments.adaptiveESDProbability μ X n ω)
      atTop (𝓝 Moments.semicircleProbability) := by
  let rangeSet : Set (ProbabilityMeasure ℝ) :=
    Set.range (fun n => Moments.adaptiveESDProbability μ X n ω)
  have compactClosure : IsCompact (closure rangeSet) :=
    isCompact_closure_of_isTightMeasureSet (by
      simpa [rangeSet] using
        isTightMeasureSet_adaptiveESDProbability μ X ω momentLimits)
  apply compactClosure.tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [] with n
    exact subset_closure (Set.mem_range_self n)
  · intro limit limitMem cluster
    exact mapClusterPt_adaptiveESDProbability_eq_semicircle
      μ X ω momentLimits limit cluster

def upperIndexEnumeration (index : ℕ) : Helpers.UpperIndex :=
  ⟨((Nat.unpair index).1, (Nat.unpair index).1 + (Nat.unpair index).2),
    Nat.le_add_right _ _⟩

theorem upperIndexEnumeration_injective : Function.Injective upperIndexEnumeration := by
  intro first second equal
  have leftEqual : (Nat.unpair first).1 = (Nat.unpair second).1 :=
    congrArg (fun index => index.val.1) equal
  have sumEqual : (Nat.unpair first).1 + (Nat.unpair first).2 =
      (Nat.unpair second).1 + (Nat.unpair second).2 :=
    congrArg (fun index => index.val.2) equal
  have rightEqual : (Nat.unpair first).2 = (Nat.unpair second).2 := by omega
  rw [← Nat.pair_unpair first, ← Nat.pair_unpair second, leftEqual, rightEqual]

theorem upperIndexEnumeration_pair (first second : ℕ) :
    upperIndexEnumeration (Nat.pair first second) =
      ⟨(first, first + second), Nat.le_add_right _ _⟩ := by
  apply Subtype.ext
  simp [upperIndexEnumeration]

theorem ae_strongLaw_enumeratedTailSquares
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X) :
    ∀ᵐ ω ∂μ, ∀ cutoff : ℕ,
      Tendsto
        (fun count : ℕ =>
          (∑ index ∈ Finset.range count,
            Helpers.tailSquare cutoff
              (Helpers.upperEntry X (upperIndexEnumeration index) ω)) / count)
        atTop
        (𝓝 (∫ ω, Helpers.tailSquare cutoff
          (Helpers.upperEntry X (upperIndexEnumeration 0) ω) ∂μ)) := by
  rw [ae_all_iff]
  intro cutoff
  let sequence : ℕ → Ω → ℝ := fun index ω =>
    Helpers.tailSquare cutoff (Helpers.upperEntry X (upperIndexEnumeration index) ω)
  have sequenceIntegrable : Integrable (sequence 0) μ :=
    Helpers.integrable_tailSquare_of_integrable_sq
      (h.measurable (upperIndexEnumeration 0))
      (h.squareIntegrable (upperIndexEnumeration 0)) cutoff
  have enumeratedIndependent : iIndepFun
      (fun index => Helpers.upperEntry X (upperIndexEnumeration index)) μ :=
    h.independent.precomp upperIndexEnumeration_injective
  have sequenceIndependent : iIndepFun sequence μ := by
    simpa [sequence, Function.comp_def] using enumeratedIndependent.comp
      (fun _ => Helpers.tailSquare cutoff)
      (fun _ => Helpers.measurable_tailSquare cutoff)
  have sequenceIdentDistrib (index : ℕ) :
      IdentDistrib (sequence index) (sequence 0) μ μ := by
    simpa [sequence, Function.comp_def] using
      (h.identDistrib (upperIndexEnumeration index) (upperIndexEnumeration 0)).comp
        (Helpers.measurable_tailSquare cutoff)
  simpa [sequence] using strong_law_ae_real sequence sequenceIntegrable
    (fun first second notEqual => sequenceIndependent.indepFun notEqual)
    sequenceIdentDistrib

def sizeUpperIndexCode {n : ℕ} (index : Helpers.SizeUpperIndex n) : ℕ :=
  Nat.pair index.val.1 ((index.val.2 : ℕ) - index.val.1)

theorem upperIndexEnumeration_sizeUpperIndexCode {n : ℕ}
    (index : Helpers.SizeUpperIndex n) :
    upperIndexEnumeration (sizeUpperIndexCode index) = index.toUpperIndex := by
  rw [sizeUpperIndexCode, upperIndexEnumeration_pair]
  apply Subtype.ext
  simp only [Helpers.SizeUpperIndex.toUpperIndex]
  apply Prod.ext
  · rfl
  · simp only
    exact Nat.add_sub_of_le (by exact_mod_cast index.property)

theorem sizeUpperIndexCode_injective {n : ℕ} :
    Function.Injective (sizeUpperIndexCode : Helpers.SizeUpperIndex n → ℕ) := by
  intro first second equal
  apply Helpers.SizeUpperIndex.toUpperIndex_injective
  rw [← upperIndexEnumeration_sizeUpperIndexCode first,
    ← upperIndexEnumeration_sizeUpperIndexCode second, equal]

theorem sizeUpperIndexCode_lt_sq {n : ℕ} (index : Helpers.SizeUpperIndex n) :
    sizeUpperIndexCode index < n ^ 2 := by
  have firstLt : (index.val.1 : ℕ) < n := index.val.1.isLt
  have secondLt : (index.val.2 : ℕ) < n := index.val.2.isLt
  have differenceLt : (index.val.2 : ℕ) - index.val.1 < n :=
    (Nat.sub_le _ _).trans_lt secondLt
  have maximumSuccLe :
      max (index.val.1 : ℕ) ((index.val.2 : ℕ) - index.val.1) + 1 ≤ n := by
    omega
  exact (Nat.pair_lt_max_add_one_sq _ _).trans_le
    (Nat.pow_le_pow_left maximumSuccLe 2)

theorem sum_sizeUpper_tailSquare_le_enumerated
    {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (cutoff : ℝ)
    (n : ℕ) (ω : Ω) :
    (∑ index : Helpers.SizeUpperIndex n,
      Helpers.tailSquare cutoff (Helpers.upperEntry X index.toUpperIndex ω)) ≤
      ∑ code ∈ Finset.range (n ^ 2),
        Helpers.tailSquare cutoff
          (Helpers.upperEntry X (upperIndexEnumeration code) ω) := by
  let image := Finset.image sizeUpperIndexCode
    (Finset.univ : Finset (Helpers.SizeUpperIndex n))
  have imageSubset : image ⊆ Finset.range (n ^ 2) := by
    intro code codeMem
    simp only [image, Finset.mem_image, Finset.mem_univ, true_and] at codeMem
    obtain ⟨index, rfl⟩ := codeMem
    exact Finset.mem_range.mpr (sizeUpperIndexCode_lt_sq index)
  calc
    (∑ index : Helpers.SizeUpperIndex n,
        Helpers.tailSquare cutoff (Helpers.upperEntry X index.toUpperIndex ω)) =
        ∑ code ∈ image, Helpers.tailSquare cutoff
          (Helpers.upperEntry X (upperIndexEnumeration code) ω) := by
      rw [show (∑ index : Helpers.SizeUpperIndex n,
          Helpers.tailSquare cutoff (Helpers.upperEntry X index.toUpperIndex ω)) =
          ∑ index ∈ (Finset.univ : Finset (Helpers.SizeUpperIndex n)),
            Helpers.tailSquare cutoff
              (Helpers.upperEntry X (upperIndexEnumeration (sizeUpperIndexCode index)) ω) by
        simp [upperIndexEnumeration_sizeUpperIndexCode]]
      symm
      exact Finset.sum_image sizeUpperIndexCode_injective.injOn
    _ ≤ ∑ code ∈ Finset.range (n ^ 2),
        Helpers.tailSquare cutoff
          (Helpers.upperEntry X (upperIndexEnumeration code) ω) :=
      Finset.sum_le_sum_of_subset_of_nonneg imageSubset
        (fun code _ _ => Helpers.tailSquare_nonneg _ _)

noncomputable def adaptiveTailSquareAverage
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ index : Helpers.SizeUpperIndex n,
    Helpers.tailSquare (Helpers.adaptiveCutoff μ X n)
      (Helpers.upperEntry X index.toUpperIndex ω)) / (n : ℝ) ^ 2

theorem ae_tendsto_adaptiveTailSquareAverage_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => adaptiveTailSquareAverage μ X n ω)
      atTop (𝓝 0) := by
  filter_upwards [ae_strongLaw_enumeratedTailSquares h] with ω strongLaws
  rw [Metric.tendsto_atTop]
  intro epsilon epsilonPos
  have tailIntegralLimit := h.tendsto_integral_tailSquare_nat
    (upperIndexEnumeration 0)
  obtain ⟨cutoff, cutoffSmall⟩ := eventually_atTop.mp
    (tailIntegralLimit.eventually
      (eventually_lt_nhds (show 0 < epsilon / 4 by positivity)))
  have squareTendsto : Tendsto (fun n : ℕ => n ^ 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro threshold
    refine ⟨max threshold 1, fun n nGe => ?_⟩
    exact ((le_max_left threshold 1).trans nGe).trans
      (Nat.le_pow (by omega : 0 < 2))
  have enumeratedLimit := (strongLaws cutoff).comp squareTendsto
  have enumeratedEventually : ∀ᶠ n in atTop,
      (∑ code ∈ Finset.range (n ^ 2),
        Helpers.tailSquare cutoff
          (Helpers.upperEntry X (upperIndexEnumeration code) ω)) / (n : ℝ) ^ 2 <
        (∫ ω, Helpers.tailSquare cutoff
          (Helpers.upperEntry X (upperIndexEnumeration 0) ω) ∂μ) + epsilon / 4 := by
    have := enumeratedLimit.eventually
      (eventually_lt_nhds (lt_add_of_pos_right _ (by positivity : 0 < epsilon / 4)))
    simpa only [Function.comp_apply, Nat.cast_pow] using this
  apply eventually_atTop.mp
  filter_upwards [h.tendsto_adaptiveCutoff_atTop.eventually_ge_atTop (cutoff : ℝ),
    enumeratedEventually, eventually_gt_atTop 0]
      with n cutoffLe enumeratedUpper nPos
  have integralSmall := cutoffSmall cutoff le_rfl
  have triangleLe :
      (∑ index : Helpers.SizeUpperIndex n,
        Helpers.tailSquare (Helpers.adaptiveCutoff μ X n)
          (Helpers.upperEntry X index.toUpperIndex ω)) ≤
        ∑ code ∈ Finset.range (n ^ 2),
          Helpers.tailSquare cutoff
            (Helpers.upperEntry X (upperIndexEnumeration code) ω) := by
    calc
      (∑ index : Helpers.SizeUpperIndex n,
          Helpers.tailSquare (Helpers.adaptiveCutoff μ X n)
            (Helpers.upperEntry X index.toUpperIndex ω)) ≤
          ∑ code ∈ Finset.range (n ^ 2),
            Helpers.tailSquare (Helpers.adaptiveCutoff μ X n)
              (Helpers.upperEntry X (upperIndexEnumeration code) ω) :=
        sum_sizeUpper_tailSquare_le_enumerated X _ n ω
      _ ≤ ∑ code ∈ Finset.range (n ^ 2),
          Helpers.tailSquare cutoff
            (Helpers.upperEntry X (upperIndexEnumeration code) ω) := by
        apply Finset.sum_le_sum
        intro code codeMem
        exact Helpers.tailSquare_antitone cutoffLe
  have averageLe : adaptiveTailSquareAverage μ X n ω ≤
      (∑ code ∈ Finset.range (n ^ 2),
        Helpers.tailSquare cutoff
          (Helpers.upperEntry X (upperIndexEnumeration code) ω)) / (n : ℝ) ^ 2 := by
    exact div_le_div_of_nonneg_right triangleLe (by positivity)
  have averageNonneg : 0 ≤ adaptiveTailSquareAverage μ X n ω := by
    apply div_nonneg
    · exact Finset.sum_nonneg fun _ _ => Helpers.tailSquare_nonneg _ _
    · positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg averageNonneg]
  calc
    adaptiveTailSquareAverage μ X n ω ≤ _ := averageLe
    _ < (∫ ω, Helpers.tailSquare cutoff
        (Helpers.upperEntry X (upperIndexEnumeration 0) ω) ∂μ) + epsilon / 4 :=
      enumeratedUpper
    _ < epsilon / 4 + epsilon / 4 := by gcongr
    _ < epsilon := by linarith

theorem sum_symmetricSizeUpperIndex_le_two_mul_sum {n : ℕ}
    (value : Helpers.SizeUpperIndex n → ℝ)
    (valueNonneg : ∀ index, 0 ≤ value index) :
    (∑ i : Fin n, ∑ j : Fin n,
      value (Helpers.symmetricSizeUpperIndex i j)) ≤
      2 * ∑ index : Helpers.SizeUpperIndex n, value index := by
  have upperHalf :
      (∑ pair : Fin n × Fin n,
        if pair.1 ≤ pair.2 then
          value (Helpers.symmetricSizeUpperIndex pair.1 pair.2) else 0) =
        ∑ index : Helpers.SizeUpperIndex n, value index := by
    rw [← Finset.sum_filter, Finset.sum_subtype
      (p := fun pair : Fin n × Fin n => pair.1 ≤ pair.2)
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun pair => pair.1 ≤ pair.2)
      (by simp) (fun pair => value
        (Helpers.symmetricSizeUpperIndex pair.1 pair.2))]
    apply Fintype.sum_congr
    intro index
    congr 1
    apply Subtype.ext
    simp [Helpers.symmetricSizeUpperIndex, min_eq_left index.property,
      max_eq_right index.property]
  have lowerHalf :
      (∑ pair : Fin n × Fin n,
        if pair.2 ≤ pair.1 then
          value (Helpers.symmetricSizeUpperIndex pair.1 pair.2) else 0) =
        ∑ index : Helpers.SizeUpperIndex n, value index := by
    calc
      (∑ pair : Fin n × Fin n,
          if pair.2 ≤ pair.1 then
            value (Helpers.symmetricSizeUpperIndex pair.1 pair.2) else 0) =
          ∑ pair : Fin n × Fin n,
            if pair.1 ≤ pair.2 then
              value (Helpers.symmetricSizeUpperIndex pair.1 pair.2) else 0 := by
        rw [← Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n))]
        intro pair
        simp [Helpers.symmetricSizeUpperIndex, min_comm, max_comm]
      _ = ∑ index : Helpers.SizeUpperIndex n, value index := upperHalf
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        value (Helpers.symmetricSizeUpperIndex i j)) ≤
        ∑ i : Fin n, ∑ j : Fin n,
          ((if i ≤ j then value (Helpers.symmetricSizeUpperIndex i j) else 0) +
            if j ≤ i then value (Helpers.symmetricSizeUpperIndex i j) else 0) := by
      apply Finset.sum_le_sum
      intro i iMem
      apply Finset.sum_le_sum
      intro j jMem
      rcases le_total i j with order | order
      · rw [if_pos order]
        exact le_add_of_nonneg_right (by
          split <;> simp [valueNonneg])
      · rw [if_pos order]
        exact le_add_of_nonneg_left (by
          split <;> simp [valueNonneg])
    _ = (∑ pair : Fin n × Fin n,
          if pair.1 ≤ pair.2 then
            value (Helpers.symmetricSizeUpperIndex pair.1 pair.2) else 0) +
        ∑ pair : Fin n × Fin n,
          if pair.2 ≤ pair.1 then
            value (Helpers.symmetricSizeUpperIndex pair.1 pair.2) else 0 := by
      simp_rw [Finset.sum_add_distrib]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    _ = 2 * ∑ index : Helpers.SizeUpperIndex n, value index := by
      rw [upperHalf, lowerHalf]
      ring

noncomputable def matrixSquaredDistance {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ‖A i j - B i j‖ ^ 2

theorem norm_sq_sub_truncateAt_eq_tailSquare (cutoff x : ℝ) :
    ‖(x : ℂ) - (Helpers.truncateAt cutoff x : ℂ)‖ ^ 2 =
      Helpers.tailSquare cutoff x := by
  unfold Helpers.truncateAt Helpers.tailSquare
  split <;> simp_all [sq_abs]

theorem matrixSquaredDistance_wigner_truncated_le
    {Ω : Type*} (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    matrixSquaredDistance (wignerMatrix X n ω)
      (Helpers.truncatedWignerMatrix cutoff X n ω) ≤
      2 * ∑ index : Helpers.SizeUpperIndex n,
        Helpers.tailSquare cutoff (Helpers.upperEntry X index.toUpperIndex ω) := by
  have bound := sum_symmetricSizeUpperIndex_le_two_mul_sum
    (fun index : Helpers.SizeUpperIndex n =>
      Helpers.tailSquare cutoff (Helpers.upperEntry X index.toUpperIndex ω))
    (fun index => Helpers.tailSquare_nonneg _ _)
  simpa only [matrixSquaredDistance, wignerMatrix,
    Helpers.truncatedWignerMatrix, Helpers.truncatedEntry,
    Helpers.upperEntry, Function.comp_apply,
    Helpers.symmetricUpperIndex,
    Helpers.symmetricSizeUpperIndex_toUpperIndex,
    norm_sq_sub_truncateAt_eq_tailSquare] using bound

theorem matrixSquaredDistance_truncated_centered_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    (cutoff : ℝ) (n : ℕ) (ω : Ω) :
    matrixSquaredDistance (Helpers.truncatedWignerMatrix cutoff X n ω)
      (Helpers.centeredTruncatedWignerMatrix μ cutoff X n ω) =
      (n : ℝ) ^ 2 * Helpers.commonTruncatedMean μ cutoff X ^ 2 := by
  simp only [matrixSquaredDistance, Helpers.truncatedWignerMatrix,
    Helpers.centeredTruncatedWignerMatrix, Helpers.centeredTruncatedEntry,
    h.truncatedMean_eq_common]
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

theorem matrixSquaredDistance_real_smul (scalar : ℝ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixSquaredDistance (((scalar : ℂ) • A)) A =
      (scalar - 1) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  simp only [matrixSquaredDistance, Matrix.smul_apply, smul_eq_mul]
  simp_rw [show ∀ i j, (scalar : ℂ) * A i j - A i j =
      ((scalar - 1 : ℝ) : ℂ) * A i j by intro i j; push_cast; ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i iMem
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j jMem
  rw [sq_abs]

theorem re_trace_sq_eq_sum_norm_sq {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    ((A ^ 2).trace).re = ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  have complexIdentity : (A ^ 2).trace =
      ∑ i : Fin n, ∑ j : Fin n, ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i iMem
    apply Finset.sum_congr rfl
    intro j jMem
    rw [← hA.apply j i, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm]
    simp [pow_two]
  have castIdentity :
      (((∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) : ℝ) : ℂ) =
        ∑ i : Fin n, ∑ j : Fin n, ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [← castIdentity] at complexIdentity
  exact congrArg Complex.re complexIdentity

theorem adaptiveRandomMoment_two_eq_entryAverage
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) {n : ℕ} (nPos : 0 < n) (ω : Ω) :
    Moments.adaptiveRandomMoment μ X 2 n ω =
      (∑ i : Fin n, ∑ j : Fin n,
        ‖Helpers.adaptiveNormalizedWignerMatrix μ X n ω i j‖ ^ 2) /
        (n : ℝ) ^ 2 := by
  rw [Moments.adaptiveRandomMoment_eq_trace μ X 2 nPos,
    re_trace_sq_eq_sum_norm_sq
      (Helpers.adaptiveNormalizedWignerMatrix_isHermitian μ X n ω)]
  have nRealPos : (0 : ℝ) < n := by exact_mod_cast nPos
  have sqrtSq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt nRealPos.le
  field_simp [Real.sqrt_ne_zero'.mpr nRealPos, nRealPos.ne']
  rw [sqrtSq]

theorem matrixSquaredDistance_chain_le {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    matrixSquaredDistance A D ≤ 3 *
      (matrixSquaredDistance A B + matrixSquaredDistance B C +
        matrixSquaredDistance C D) := by
  unfold matrixSquaredDistance
  calc
    (∑ i : Fin n, ∑ j : Fin n, ‖A i j - D i j‖ ^ 2) ≤
        ∑ i : Fin n, ∑ j : Fin n, 3 *
          (‖A i j - B i j‖ ^ 2 + ‖B i j - C i j‖ ^ 2 +
            ‖C i j - D i j‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro i iMem
      apply Finset.sum_le_sum
      intro j jMem
      have normLe : ‖A i j - D i j‖ ≤
          ‖A i j - B i j‖ + ‖B i j - C i j‖ + ‖C i j - D i j‖ := by
        calc
          ‖A i j - D i j‖ =
              ‖(A i j - B i j) + (B i j - C i j) + (C i j - D i j)‖ := by
            congr 1
            abel
          _ ≤ ‖A i j - B i j‖ + ‖B i j - C i j‖ +
              ‖C i j - D i j‖ := by
            exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have firstNonneg := norm_nonneg (A i j - B i j)
      have secondNonneg := norm_nonneg (B i j - C i j)
      have thirdNonneg := norm_nonneg (C i j - D i j)
      have targetNonneg := norm_nonneg (A i j - D i j)
      nlinarith [sq_nonneg (‖A i j - B i j‖ - ‖B i j - C i j‖),
        sq_nonneg (‖A i j - B i j‖ - ‖C i j - D i j‖),
        sq_nonneg (‖B i j - C i j‖ - ‖C i j - D i j‖)]
    _ = 3 * ((∑ i : Fin n, ∑ j : Fin n, ‖A i j - B i j‖ ^ 2) +
        (∑ i : Fin n, ∑ j : Fin n, ‖B i j - C i j‖ ^ 2) +
        ∑ i : Fin n, ∑ j : Fin n, ‖C i j - D i j‖ ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem tendsto_original_adaptive_matrixSquaredDistance_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X) (ω : Ω)
    (tailLimit : Tendsto (fun n => adaptiveTailSquareAverage μ X n ω)
      atTop (𝓝 0))
    (momentLimits : ∀ length : ℕ,
      Tendsto (fun n => Moments.adaptiveRandomMoment μ X length n ω)
        atTop (𝓝 (Moments.limitingMoment length))) :
    Tendsto
      (fun n => matrixSquaredDistance (wignerMatrix X n ω)
        (Helpers.adaptiveNormalizedWignerMatrix μ X n ω) / (n : ℝ) ^ 2)
      atTop (𝓝 0) := by
  let truncated := fun n => Helpers.adaptiveTruncatedWignerMatrix μ X n ω
  let centered := fun n => Helpers.adaptiveCenteredWignerMatrix μ X n ω
  let normalized := fun n => Helpers.adaptiveNormalizedWignerMatrix μ X n ω
  have tailDistanceLimit : Tendsto
      (fun n => matrixSquaredDistance (wignerMatrix X n ω) (truncated n) /
        (n : ℝ) ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [] with n
      exact div_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    · filter_upwards [] with n
      calc
        matrixSquaredDistance (wignerMatrix X n ω) (truncated n) / (n : ℝ) ^ 2 ≤
            (2 * ∑ index : Helpers.SizeUpperIndex n,
              Helpers.tailSquare (Helpers.adaptiveCutoff μ X n)
                (Helpers.upperEntry X index.toUpperIndex ω)) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right
            (matrixSquaredDistance_wigner_truncated_le
              (Helpers.adaptiveCutoff μ X n) X n ω) (sq_nonneg _)
        _ = 2 * adaptiveTailSquareAverage μ X n ω := by
          simp only [adaptiveTailSquareAverage]
          ring
    · simpa using tailLimit.const_mul 2
  have centeredDistanceLimit : Tendsto
      (fun n => matrixSquaredDistance (truncated n) (centered n) / (n : ℝ) ^ 2)
      atTop (𝓝 0) := by
    have meanSquareLimit : Tendsto
        (fun n => Helpers.commonTruncatedMean μ (Helpers.adaptiveCutoff μ X n) X ^ 2)
        atTop (𝓝 0) := by
      simpa using h.tendsto_commonTruncatedMean_adaptiveCutoff.pow 2
    refine (tendsto_congr' ?_).2 meanSquareLimit
    filter_upwards [eventually_gt_atTop 0] with n nPos
    simp only [truncated, centered, Helpers.adaptiveTruncatedWignerMatrix,
      Helpers.adaptiveCenteredWignerMatrix]
    rw [matrixSquaredDistance_truncated_centered_eq h]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast nPos.ne']
  have scaleDistanceLimit : Tendsto
      (fun n => matrixSquaredDistance (centered n) (normalized n) / (n : ℝ) ^ 2)
      atTop (𝓝 0) := by
    have standardDeviationError : Tendsto
        (fun n => (Helpers.adaptiveStdDev μ X n - 1) ^ 2) atTop (𝓝 0) := by
      have oneLimit : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
        tendsto_const_nhds
      simpa using (h.tendsto_adaptiveStdDev_one.sub oneLimit).pow 2
    have secondMomentLimit : Tendsto
        (fun n => Moments.adaptiveRandomMoment μ X 2 n ω) atTop (𝓝 1) := by
      simpa [Moments.limitingMoment] using momentLimits 2
    have productLimit := standardDeviationError.mul secondMomentLimit
    have productLimit' : Tendsto
        (fun n => (Helpers.adaptiveStdDev μ X n - 1) ^ 2 *
          Moments.adaptiveRandomMoment μ X 2 n ω) atTop (𝓝 0) := by
      simpa using productLimit
    refine (tendsto_congr' ?_).2 productLimit'
    filter_upwards [h.eventually_adaptiveCenteredWignerMatrix_eq,
      eventually_gt_atTop 0] with n matrixEq nPos
    dsimp [centered, normalized]
    rw [matrixEq ω, matrixSquaredDistance_real_smul,
      adaptiveRandomMoment_two_eq_entryAverage μ X nPos ω]
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast nPos.ne']
  have errorSumLimit :=
    (tailDistanceLimit.add centeredDistanceLimit).add scaleDistanceLimit
  apply squeeze_zero'
  · filter_upwards [] with n
    exact div_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n nPos
    have chainBound := matrixSquaredDistance_chain_le
      (wignerMatrix X n ω) (truncated n) (centered n) (normalized n)
    calc
      matrixSquaredDistance (wignerMatrix X n ω) (normalized n) / (n : ℝ) ^ 2 ≤
          (3 * (matrixSquaredDistance (wignerMatrix X n ω) (truncated n) +
            matrixSquaredDistance (truncated n) (centered n) +
            matrixSquaredDistance (centered n) (normalized n))) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right chainBound (sq_nonneg _)
      _ = 3 * (matrixSquaredDistance (wignerMatrix X n ω) (truncated n) / (n : ℝ) ^ 2 +
          matrixSquaredDistance (truncated n) (centered n) / (n : ℝ) ^ 2 +
          matrixSquaredDistance (centered n) (normalized n) / (n : ℝ) ^ 2) := by
        field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast nPos.ne']
  · simpa using errorSumLimit.const_mul 3

theorem ae_tendsto_original_adaptive_matrixSquaredDistance_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X) :
    ∀ᵐ ω ∂μ,
      Tendsto
        (fun n => matrixSquaredDistance (wignerMatrix X n ω)
          (Helpers.adaptiveNormalizedWignerMatrix μ X n ω) / (n : ℝ) ^ 2)
        atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_adaptiveTailSquareAverage_zero h,
    _root_.Submission.Concentration.ae_tendsto_all_adaptiveRandomMoments h]
      with ω tailLimit momentLimits
  exact tendsto_original_adaptive_matrixSquaredDistance_zero
    h ω tailLimit momentLimits

theorem sum_norm_sq_toEuclideanLin_orthonormalBasis_eq {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℂ) (hD : D.IsHermitian)
    (basis : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
    (∑ index : Fin n, ‖D.toEuclideanLin (basis index)‖ ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, ‖D i j‖ ^ 2 := by
  let operator := D.toEuclideanLin
  have operatorSymmetric : operator.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hD
  have basisTrace :
      ((LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n)))
        (operator.comp operator)).re =
        ∑ index : Fin n, ‖operator (basis index)‖ ^ 2 := by
    have complexTrace :
        (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n)))
            (operator.comp operator) =
          ∑ index : Fin n, ((‖operator (basis index)‖ ^ 2 : ℝ) : ℂ) := by
      rw [LinearMap.trace_eq_sum_inner (operator.comp operator) basis]
      apply Finset.sum_congr rfl
      intro index indexMem
      rw [LinearMap.comp_apply,
        ← operatorSymmetric (basis index) (operator (basis index)),
        inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have castIdentity :
        (((∑ index : Fin n, ‖operator (basis index)‖ ^ 2) : ℝ) : ℂ) =
          ∑ index : Fin n, ((‖operator (basis index)‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [← castIdentity] at complexTrace
    exact congrArg Complex.re complexTrace
  have standardTrace :
      ((LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n)))
        (operator.comp operator)).re =
        ∑ index : Fin n,
          ‖operator ((EuclideanSpace.basisFun (Fin n) ℂ) index)‖ ^ 2 := by
    let standardBasis := EuclideanSpace.basisFun (Fin n) ℂ
    have complexTrace :
        (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n)))
            (operator.comp operator) =
          ∑ index : Fin n,
            ((‖operator (standardBasis index)‖ ^ 2 : ℝ) : ℂ) := by
      rw [LinearMap.trace_eq_sum_inner (operator.comp operator) standardBasis]
      apply Finset.sum_congr rfl
      intro index indexMem
      rw [LinearMap.comp_apply,
        ← operatorSymmetric (standardBasis index) (operator (standardBasis index)),
        inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have castIdentity :
        (((∑ index : Fin n, ‖operator (standardBasis index)‖ ^ 2) : ℝ) : ℂ) =
          ∑ index : Fin n,
            ((‖operator (standardBasis index)‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [← castIdentity] at complexTrace
    exact congrArg Complex.re complexTrace
  rw [← basisTrace, standardTrace]
  simp only [operator, Matrix.toLpLin_apply, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.ofLp_single,
    Matrix.mulVec, dotProduct_single_one]
  rw [Finset.sum_comm]

theorem toEuclideanLin_eigenvectorBasis {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (index : Fin n) :
    A.toEuclideanLin (hA.eigenvectorBasis index) =
      ((hA.eigenvalues index : ℝ) : ℂ) • hA.eigenvectorBasis index := by
  rw [Matrix.toLpLin_apply]
  change WithLp.toLp 2
      (A.mulVec (hA.eigenvectorBasis index).ofLp) = _
  rw [hA.mulVec_eigenvectorBasis, WithLp.toLp_smul]
  rfl

noncomputable def eigenvectorOverlapWeight {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i j : Fin n) : ℝ :=
  ‖inner ℂ (hA.eigenvectorBasis i) (hB.eigenvectorBasis j)‖ ^ 2

theorem sum_eigenvectorOverlapWeight_right {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin n) :
    ∑ j : Fin n, eigenvectorOverlapWeight hA hB i j = 1 := by
  simp only [eigenvectorOverlapWeight]
  rw [hB.eigenvectorBasis.sum_sq_norm_inner_left]
  simp

theorem sum_eigenvectorOverlapWeight_left {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (j : Fin n) :
    ∑ i : Fin n, eigenvectorOverlapWeight hA hB i j = 1 := by
  simp only [eigenvectorOverlapWeight]
  rw [hA.eigenvectorBasis.sum_sq_norm_inner_right]
  simp

theorem sum_overlapWeight_mul_eigenvalue_sub_sq_eq {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∑ i : Fin n, ∑ j : Fin n,
      eigenvectorOverlapWeight hA hB i j *
        (hA.eigenvalues i - hB.eigenvalues j) ^ 2) =
      matrixSquaredDistance A B := by
  let difference := A - B
  let operator := difference.toEuclideanLin
  have differenceHermitian : difference.IsHermitian := hA.sub hB
  have operatorSymmetric : operator.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr differenceHermitian
  have operatorEq : operator = A.toEuclideanLin - B.toEuclideanLin := by
    ext vector coordinate
    simp [operator, difference, Matrix.toLpLin_apply]
  have innerIdentity (i j : Fin n) :
      inner ℂ (hA.eigenvectorBasis i) (operator (hB.eigenvectorBasis j)) =
        (((hA.eigenvalues i - hB.eigenvalues j : ℝ) : ℂ) *
          inner ℂ (hA.eigenvectorBasis i) (hB.eigenvectorBasis j)) := by
    rw [operatorEq, LinearMap.sub_apply, inner_sub_right,
      ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
        (hA.eigenvectorBasis i) (hB.eigenvectorBasis j),
      toEuclideanLin_eigenvectorBasis hA,
      toEuclideanLin_eigenvectorBasis hB,
      inner_smul_left, inner_smul_right]
    simp only [Complex.conj_ofReal]
    push_cast
    ring
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        eigenvectorOverlapWeight hA hB i j *
          (hA.eigenvalues i - hB.eigenvalues j) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          ‖inner ℂ (hA.eigenvectorBasis i)
            (operator (hB.eigenvectorBasis j))‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i iMem
      apply Finset.sum_congr rfl
      intro j jMem
      rw [innerIdentity, norm_mul, Complex.norm_real,
        eigenvectorOverlapWeight, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    _ = ∑ i : Fin n, ‖operator (hA.eigenvectorBasis i)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i iMem
      calc
        (∑ j : Fin n, ‖inner ℂ (hA.eigenvectorBasis i)
            (operator (hB.eigenvectorBasis j))‖ ^ 2) =
            ∑ j : Fin n, ‖inner ℂ (operator (hA.eigenvectorBasis i))
              (hB.eigenvectorBasis j)‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro j jMem
          rw [operatorSymmetric]
        _ = ‖operator (hA.eigenvectorBasis i)‖ ^ 2 :=
          hB.eigenvectorBasis.sum_sq_norm_inner_left _
    _ = matrixSquaredDistance A B := by
      rw [sum_norm_sq_toEuclideanLin_orthonormalBasis_eq
        difference differenceHermitian hA.eigenvectorBasis]
      simp only [matrixSquaredDistance, difference, Matrix.sub_apply]

theorem weighted_sum_abs_le_sqrt_mul_sqrt {ι : Type*} [Fintype ι]
    (weight difference : ι → ℝ) (weightNonneg : ∀ index, 0 ≤ weight index) :
    (∑ index, weight index * |difference index|) ≤
      Real.sqrt (∑ index, weight index) *
        Real.sqrt (∑ index, weight index * difference index ^ 2) := by
  have cauchySchwarz := Real.sum_mul_le_sqrt_mul_sqrt
    (Finset.univ : Finset ι)
    (fun index => Real.sqrt (weight index))
    (fun index => Real.sqrt (weight index) * |difference index|)
  calc
    (∑ index, weight index * |difference index|) =
        ∑ index, Real.sqrt (weight index) *
          (Real.sqrt (weight index) * |difference index|) := by
      apply Finset.sum_congr rfl
      intro index indexMem
      rw [← mul_assoc, Real.mul_self_sqrt (weightNonneg index)]
    _ ≤ Real.sqrt (∑ index, Real.sqrt (weight index) ^ 2) *
        Real.sqrt (∑ index,
          (Real.sqrt (weight index) * |difference index|) ^ 2) :=
      cauchySchwarz
    _ = Real.sqrt (∑ index, weight index) *
        Real.sqrt (∑ index, weight index * difference index ^ 2) := by
      congr 1
      · apply congrArg Real.sqrt
        apply Finset.sum_congr rfl
        intro index indexMem
        rw [Real.sq_sqrt (weightNonneg index)]
      · apply congrArg Real.sqrt
        apply Finset.sum_congr rfl
        intro index indexMem
        rw [mul_pow, Real.sq_sqrt (weightNonneg index), sq_abs]

theorem abs_average_eigenvalue_test_sub_le {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (nPos : 0 < n)
    (f : ℝ → ℝ) {lipschitzConstant : ℝ≥0}
    (fLipschitz : LipschitzWith lipschitzConstant f) :
    |(n : ℝ)⁻¹ * ∑ i : Fin n, f (hA.eigenvalues i / Real.sqrt n) -
        (n : ℝ)⁻¹ * ∑ j : Fin n, f (hB.eigenvalues j / Real.sqrt n)| ≤
      (lipschitzConstant : ℝ) * Real.sqrt (matrixSquaredDistance A B) / n := by
  let weight := fun pair : Fin n × Fin n =>
    eigenvectorOverlapWeight hA hB pair.1 pair.2
  let eigenvalueDifference := fun pair : Fin n × Fin n =>
    hA.eigenvalues pair.1 - hB.eigenvalues pair.2
  have weightNonneg (pair : Fin n × Fin n) : 0 ≤ weight pair := by
    exact sq_nonneg _
  have totalWeight : (∑ pair : Fin n × Fin n, weight pair) = n := by
    rw [Fintype.sum_prod_type]
    simp only [weight, sum_eigenvectorOverlapWeight_right hA hB]
    simp
  have totalEnergy :
      (∑ pair : Fin n × Fin n,
        weight pair * eigenvalueDifference pair ^ 2) = matrixSquaredDistance A B := by
    rw [Fintype.sum_prod_type]
    exact sum_overlapWeight_mul_eigenvalue_sub_sq_eq hA hB
  have weightedDifferenceBound :
      (∑ i : Fin n, ∑ j : Fin n,
        eigenvectorOverlapWeight hA hB i j *
          |hA.eigenvalues i - hB.eigenvalues j|) ≤
        Real.sqrt n * Real.sqrt (matrixSquaredDistance A B) := by
    have cauchy := weighted_sum_abs_le_sqrt_mul_sqrt
      weight eigenvalueDifference weightNonneg
    rw [totalWeight, totalEnergy] at cauchy
    simpa only [Fintype.sum_prod_type, weight, eigenvalueDifference] using cauchy
  let firstTest := fun i : Fin n => f (hA.eigenvalues i / Real.sqrt n)
  let secondTest := fun j : Fin n => f (hB.eigenvalues j / Real.sqrt n)
  have firstExpansion :
      (∑ i : Fin n, firstTest i) =
        ∑ i : Fin n, ∑ j : Fin n,
          eigenvectorOverlapWeight hA hB i j * firstTest i := by
    apply Finset.sum_congr rfl
    intro i iMem
    rw [← Finset.sum_mul, sum_eigenvectorOverlapWeight_right hA hB i,
      one_mul]
  have secondExpansion :
      (∑ j : Fin n, secondTest j) =
        ∑ i : Fin n, ∑ j : Fin n,
          eigenvectorOverlapWeight hA hB i j * secondTest j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j jMem
    rw [← Finset.sum_mul, sum_eigenvectorOverlapWeight_left hA hB j,
      one_mul]
  have testDifferenceExpansion :
      (∑ i : Fin n, firstTest i) - ∑ j : Fin n, secondTest j =
        ∑ i : Fin n, ∑ j : Fin n,
          eigenvectorOverlapWeight hA hB i j *
            (firstTest i - secondTest j) := by
    rw [firstExpansion, secondExpansion, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i iMem
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j jMem
    ring
  have pointwiseTestBound (i j : Fin n) :
      |firstTest i - secondTest j| ≤
        (lipschitzConstant : ℝ) / Real.sqrt n *
          |hA.eigenvalues i - hB.eigenvalues j| := by
    have bound := fLipschitz.dist_le_mul
      (hA.eigenvalues i / Real.sqrt n) (hB.eigenvalues j / Real.sqrt n)
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _)] at bound
    dsimp [firstTest, secondTest]
    convert bound using 1
    all_goals ring
  have unnormalizedBound :
      |(∑ i : Fin n, firstTest i) - ∑ j : Fin n, secondTest j| ≤
        (lipschitzConstant : ℝ) * Real.sqrt (matrixSquaredDistance A B) := by
    rw [testDifferenceExpansion]
    calc
      |∑ i : Fin n, ∑ j : Fin n,
          eigenvectorOverlapWeight hA hB i j * (firstTest i - secondTest j)| ≤
          ∑ i : Fin n, |∑ j : Fin n,
            eigenvectorOverlapWeight hA hB i j * (firstTest i - secondTest j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n,
          |eigenvectorOverlapWeight hA hB i j * (firstTest i - secondTest j)| := by
        apply Finset.sum_le_sum
        intro i iMem
        exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, ∑ j : Fin n,
          eigenvectorOverlapWeight hA hB i j * |firstTest i - secondTest j| := by
        apply Finset.sum_congr rfl
        intro i iMem
        apply Finset.sum_congr rfl
        intro j jMem
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ (lipschitzConstant : ℝ) / Real.sqrt n *
          (∑ i : Fin n, ∑ j : Fin n,
            eigenvectorOverlapWeight hA hB i j *
              |hA.eigenvalues i - hB.eigenvalues j|) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i iMem
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j jMem
        calc
          eigenvectorOverlapWeight hA hB i j * |firstTest i - secondTest j| ≤
              eigenvectorOverlapWeight hA hB i j *
                ((lipschitzConstant : ℝ) / Real.sqrt n *
                  |hA.eigenvalues i - hB.eigenvalues j|) :=
            mul_le_mul_of_nonneg_left (pointwiseTestBound i j) (sq_nonneg _)
          _ = (lipschitzConstant : ℝ) / Real.sqrt n *
              (eigenvectorOverlapWeight hA hB i j *
                |hA.eigenvalues i - hB.eigenvalues j|) := by ring
      _ ≤ (lipschitzConstant : ℝ) / Real.sqrt n *
          (Real.sqrt n * Real.sqrt (matrixSquaredDistance A B)) := by
        exact mul_le_mul_of_nonneg_left weightedDifferenceBound (by positivity)
      _ = (lipschitzConstant : ℝ) * Real.sqrt (matrixSquaredDistance A B) := by
        field_simp [Real.sqrt_ne_zero'.mpr (by exact_mod_cast nPos : (0 : ℝ) < n)]
  have nRealPos : (0 : ℝ) < n := by exact_mod_cast nPos
  dsimp [firstTest, secondTest] at unnormalizedBound ⊢
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr nRealPos.le)]
  exact (mul_le_mul_of_nonneg_left unnormalizedBound (inv_nonneg.mpr nRealPos.le)).trans_eq
    (by field_simp [nRealPos.ne'])

end Submission.WeakConvergence
