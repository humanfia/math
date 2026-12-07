import Submission.ChenTheorem.DyadicInterval.EndpointBombieriVinogradov
import Submission.ChenTheorem.Lemma9.LinearSieve.CalibratedRosserBounds
import Submission.ChenTheorem.Lemma9.LinearSieve.ShiftedSieveNormalization
import Submission.ChenTheorem.Lemma9.LinearSieve.PrimeAbelAbsolute
import Submission.ChenTheorem.Lemma9.LinearSieve.LogPowerSubstitution

set_option autoImplicit false

open Filter Real Finset Set MeasureTheory
open scoped Classical Topology

namespace Chen.DyadicInterval

/-!
# Asymptotic Rosser bounds at the `1/8` cutoff

This specializes the finite interval sieves to the level exponent
`4999/10000` and evaluates all exported Rosser main terms.
-/

noncomputable def smallExponent : ℝ := 1 / 8
noncomputable def levelExponent : ℝ := 4999 / 10000
noncomputable def intervalEpsilon : ℝ := 1 / 10000

noncomputable def parentSieveParameter : ℝ := levelExponent / smallExponent

noncomputable def L₁ : ℝ :=
  4 * Real.log (3 - 8 * intervalEpsilon) / (4 - 8 * intervalEpsilon)

noncomputable def L₂ : ℝ :=
  4 * ∫ t : ℝ in (1 : ℝ)..(8 / 3),
    1 / (t * (4 - 8 * intervalEpsilon - t))

noncomputable def mainScale (x : ℕ) : ℝ :=
  4 * twinConst * (x : ℝ) / Real.log (x : ℝ)

theorem smallExponent_eq : smallExponent = (1 : ℝ) / 8 := rfl
theorem levelExponent_eq : levelExponent = (4999 : ℝ) / 10000 := rfl

theorem parentSieveParameter_eq :
    parentSieveParameter = 4 - 8 * intervalEpsilon := by
  unfold parentSieveParameter levelExponent smallExponent intervalEpsilon
  norm_num

theorem parentSieveParameter_mem : parentSieveParameter ∈ Ioo (3 : ℝ) 4 := by
  rw [parentSieveParameter_eq]
  unfold intervalEpsilon
  norm_num

/-- Generic parameter limit for two independently rounded power cutoffs. -/
theorem sieveParameter_power_cutoffs_tendsto (a β : ℝ) (ha : 0 < a)
    (hβ : 0 < β) :
    Tendsto (fun x : ℕ =>
      LinearSieve.sieveParameter (LinearSieve.powerSieveCutoff a x)
        ((LinearSieve.powerSieveCutoff β x : ℝ) + 1)) atTop (𝓝 (a / β)) := by
  have hinv :=
    (LinearSieve.log_powerSieveCutoff_succ_div_log_tendsto β hβ).inv₀ hβ.ne'
  have hratio : Tendsto (fun x : ℕ =>
      Real.log (x : ℝ) /
        Real.log ((LinearSieve.powerSieveCutoff β x : ℝ) + 1))
      atTop (𝓝 (1 / β)) := by
    simpa only [one_div, inv_div, inv_div_left, one_mul, div_one] using hinv
  have h := (LinearSieve.log_powerSieveCutoff_div_log_tendsto a ha).mul hratio
  have h' : Tendsto (fun x : ℕ =>
      Real.log (LinearSieve.powerSieveCutoff a x : ℝ) / Real.log x *
        (Real.log x / Real.log ((LinearSieve.powerSieveCutoff β x : ℝ) + 1)))
      atTop (𝓝 (a / β)) := by
    simpa only [div_eq_mul_inv, one_mul] using h
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hlog : Real.log (x : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hx)).ne'
  unfold LinearSieve.sieveParameter
  field_simp

theorem parentSieveParameter_tendsto :
    Tendsto (fun x : ℕ =>
      LinearSieve.sieveParameter (sieveLevel x) (smallSieveCutoff x))
      atTop (𝓝 parentSieveParameter) := by
  simpa only [sieveLevel, smallSieveCutoff, smallPrimeBound,
    Nat.cast_add, Nat.cast_one,
    levelExponent_eq, smallExponent_eq, parentSieveParameter] using
    sieveParameter_power_cutoffs_tendsto levelExponent smallExponent
      (by unfold levelExponent; norm_num) (by unfold smallExponent; norm_num)

theorem smallPrimes_sieveProduct_eq (x : ℕ) :
    LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
        (smallSieveCutoff x) =
      LinearSieve.primeSieveProduct 2 (smallPrimeBound x) := by
  rw [LinearSieve.sieveProduct_eq_prod _ _ _
    (fun _ hq => mem_smallPrimes_lt_cutoff hq)]
  unfold LinearSieve.primeSieveProduct smallPrimes
  rw [Finset.filter_eq_self.mpr]
  intro p hp hpdiv
  have hpgt := (Finset.mem_filter.mp hp).2
  have hple : p ≤ 2 := Nat.le_of_dvd (by norm_num) hpdiv
  omega

theorem chenConst_two : chenConst 2 = twinConst := by
  have hfilter : ({2} : Finset ℕ).filter (2 < ·) = ∅ := by decide
  simp [chenConst, Nat.primeFactors, hfilter]

/-- Equation (25) at the exact `1/8` cutoff. -/
theorem interval_sieveProduct_normalization :
    Tendsto (fun x : ℕ =>
      LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
          (smallSieveCutoff x) * Real.log x / twinConst)
      atTop (𝓝 (16 * Real.exp (-Real.eulerMascheroniConstant))) := by
  have h := LinearSieve.primeSieveProduct_fixed_power_normalized_tendsto
    2 (by norm_num) smallExponent (by unfold smallExponent; norm_num)
  rw [show 2 * Real.exp (-Real.eulerMascheroniConstant) / smallExponent =
      16 * Real.exp (-Real.eulerMascheroniConstant) by
    unfold smallExponent
    ring] at h
  simpa only [smallPrimes_sieveProduct_eq, smallPrimeBound, smallExponent,
    chenConst_two, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

/-- The normalized ideal lower Rosser profile before the vanishing finite
Rosser defect is subtracted. -/
noncomputable def parentIdealProfile (x : ℕ) : ℝ :=
  (LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
      (smallSieveCutoff x) * Real.log x / twinConst) / 8 *
    (2 * Real.exp Real.eulerMascheroniConstant *
      Real.log (LinearSieve.sieveParameter (sieveLevel x)
        (smallSieveCutoff x) - 1) /
      LinearSieve.sieveParameter (sieveLevel x) (smallSieveCutoff x))

theorem parentIdealProfile_tendsto : Tendsto parentIdealProfile atTop (𝓝 L₁) := by
  have hs := parentSieveParameter_tendsto
  have hlog := (hs.sub_const 1).log
    (by have h := parentSieveParameter_mem.1; linarith)
  have hden := hs.inv₀ (by have h := parentSieveParameter_mem.1; linarith)
  have hnum := (tendsto_const_nhds
    (x := 2 * Real.exp Real.eulerMascheroniConstant)).mul hlog
  have hshape : Tendsto (fun x : ℕ =>
      2 * Real.exp Real.eulerMascheroniConstant *
          Real.log (LinearSieve.sieveParameter (sieveLevel x)
            (smallSieveCutoff x) - 1) /
        LinearSieve.sieveParameter (sieveLevel x) (smallSieveCutoff x))
      atTop (𝓝 (2 * Real.exp Real.eulerMascheroniConstant *
        Real.log (parentSieveParameter - 1) / parentSieveParameter)) := by
    simpa only [div_eq_mul_inv, mul_assoc] using hnum.mul hden
  have h := (interval_sieveProduct_normalization.div_const 8).mul hshape
  have hlimit :
      16 * Real.exp (-Real.eulerMascheroniConstant) / 8 *
          (2 * Real.exp Real.eulerMascheroniConstant *
            Real.log (parentSieveParameter - 1) / parentSieveParameter) = L₁ := by
    unfold L₁
    rw [parentSieveParameter_eq]
    have hexp : Real.exp (-Real.eulerMascheroniConstant) *
        Real.exp Real.eulerMascheroniConstant = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      _ = 4 * (Real.exp (-Real.eulerMascheroniConstant) *
          Real.exp Real.eulerMascheroniConstant) *
          Real.log (4 - 8 * intervalEpsilon - 1) /
            (4 - 8 * intervalEpsilon) := by ring
      _ = 4 * Real.log (4 - 8 * intervalEpsilon - 1) /
            (4 - 8 * intervalEpsilon) := by rw [hexp]; ring
      _ = _ := by
        rw [show 4 - 8 * intervalEpsilon - 1 =
          3 - 8 * intervalEpsilon by ring]
  rw [← hlimit]
  apply h.congr'
  filter_upwards with x
  unfold parentIdealProfile
  ring

/-- The finite lower Rosser polynomial differs from the ideal normalized
profile by an arbitrarily small amount. -/
theorem eventually_parentRosser_normalized_lower (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop,
      parentIdealProfile x - δ ≤
        LinearSieve.rosserEval (smallPrimes x) LinearSieve.primeDensity
            (smallSieveCutoff x) false (sieveLevel x) *
          Real.log x / (8 * twinConst) := by
  let V₀ : ℝ := 16 * Real.exp (-Real.eulerMascheroniConstant)
  let M : ℝ := V₀ + 1
  have hM : 0 < M := by
    dsimp only [M, V₀]
    positivity
  let η : ℝ := 8 * δ / M
  have hη : 0 < η := by dsimp only [η]; positivity
  have hcal := LinearSieve.eventually_rosser_lower_polynomial_calibrated
    3 4 η (by norm_num) (by norm_num) (by norm_num) hη
  have hlevelTop : Tendsto (fun x : ℕ => (sieveLevel x : ℝ)) atTop atTop := by
    unfold sieveLevel
    exact tendsto_natCast_atTop_atTop.comp
      (LinearSieve.powerSieveCutoff_tendsto levelExponent
        (by unfold levelExponent; norm_num))
  have hcal' := hlevelTop.eventually hcal
  have hcutoff :=
    (LinearSieve.powerSieveCutoff_tendsto smallExponent
      (by unfold smallExponent; norm_num)).eventually (eventually_ge_atTop 2)
  have hparam := parentSieveParameter_tendsto.eventually
    (Ioo_mem_nhds parentSieveParameter_mem.1 parentSieveParameter_mem.2)
  have hV := interval_sieveProduct_normalization.eventually
    (Iio_mem_nhds (show V₀ < M by dsimp only [M]; linarith))
  filter_upwards [hcal', hcutoff, hparam, hV, eventually_gt_atTop 1]
    with x hcal hcut hparam hV hx
  have hlog : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast hx)
  have htwin : 0 < twinConst := twinConst_pos
  have hparam' :
      LinearSieve.sieveParameter (sieveLevel x)
          ((smallPrimeBound x : ℝ) + 1) ∈ Ioo (3 : ℝ) 4 := by
    constructor
    · simpa only [smallSieveCutoff, Nat.cast_add, Nat.cast_one] using hparam.1
    · simpa only [smallSieveCutoff, Nat.cast_add, Nat.cast_one] using hparam.2
  have hpoly₀ := hcal (smallPrimeBound x) hcut hparam'.1.le hparam'.2.le
    (smallPrimes x) (fun _ hp => mem_smallPrimes_prime hp)
      (fun _ hp => mem_smallPrimes_odd hp)
  have hpoly :
      LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
          (smallSieveCutoff x) *
        (2 * Real.exp Real.eulerMascheroniConstant *
            Real.log (LinearSieve.sieveParameter (sieveLevel x)
              (smallSieveCutoff x) - 1) /
            LinearSieve.sieveParameter (sieveLevel x) (smallSieveCutoff x) - η) ≤
      LinearSieve.rosserEval (smallPrimes x) LinearSieve.primeDensity
        (smallSieveCutoff x) false (sieveLevel x) := by
    simpa only [smallSieveCutoff, Nat.cast_add, Nat.cast_one] using hpoly₀
  have hfactor : 0 ≤ Real.log (x : ℝ) / (8 * twinConst) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hpoly hfactor
  have hVnonneg : 0 ≤
      LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
          (smallSieveCutoff x) * Real.log x / twinConst := by
    exact div_nonneg
      (mul_nonneg
        (LinearSieve.primeDensity_sieveProduct_pos (smallPrimes x)
          (fun _ hp => mem_smallPrimes_prime hp)
          (fun _ hp => mem_smallPrimes_odd hp) _).le hlog.le)
      htwin.le
  have herr :
      (LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
          (smallSieveCutoff x) * Real.log x / twinConst) / 8 * η ≤ δ := by
    have hVM :
        LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
            (smallSieveCutoff x) * Real.log x / twinConst ≤ M := hV.le
    dsimp only [η]
    calc
      _ ≤ M / 8 * (8 * δ / M) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hVM (by norm_num))
          (by positivity)
      _ = δ := by field_simp
  unfold parentIdealProfile
  calc
    _ ≤
        (LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
            (smallSieveCutoff x) * Real.log x / twinConst) / 8 *
          (2 * Real.exp Real.eulerMascheroniConstant *
              Real.log (LinearSieve.sieveParameter (sieveLevel x)
                (smallSieveCutoff x) - 1) /
              LinearSieve.sieveParameter (sieveLevel x) (smallSieveCutoff x) - η) := by
      linarith
    _ = (LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
          (smallSieveCutoff x) *
          (2 * Real.exp Real.eulerMascheroniConstant *
              Real.log (LinearSieve.sieveParameter (sieveLevel x)
                (smallSieveCutoff x) - 1) /
              LinearSieve.sieveParameter (sieveLevel x) (smallSieveCutoff x) - η)) *
          (Real.log x / (8 * twinConst)) := by ring
    _ ≤ _ := by simpa only [mul_div_assoc] using hmul

theorem primeIntervalSiftedSum_le_A₁ (x : ℕ) :
    LinearSieve.primeShiftIntervalSiftedSum 2 (lowerEndpoint x)
        (upperEndpoint x) (smallPrimes x) ≤ A₁ x := by
  unfold LinearSieve.primeShiftIntervalSiftedSum A₁ siftedWeight IsRough
    smallPrimeProduct
  apply sum_le_sum
  intro n hn
  by_cases hp : n.Prime
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp only [hp, false_and, ite_false]
    split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl

/-- Formula (6), in the eventual epsilon form used by the assembly. -/
theorem eventually_A₁_lower (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop, (L₁ - δ) * mainScale x ≤ A₁ x := by
  have hprofile := parentIdealProfile_tendsto.eventually
    (Ioi_mem_nhds (show L₁ - δ / 4 < L₁ by linarith))
  have hrosser := eventually_parentRosser_normalized_lower (δ / 4) (by positivity)
  have herr := (intervalRemainderSum_isLittleO 1 (by norm_num)).bound
    (show 0 < δ * 2 * twinConst by
      exact mul_pos (mul_pos hδ (by norm_num)) twinConst_pos)
  have hlevel :=
    (LinearSieve.powerSieveCutoff_tendsto levelExponent
      (by unfold levelExponent; norm_num)).eventually (eventually_ge_atTop 2)
  filter_upwards [hprofile, hrosser, herr, hlevel, eventually_ge_atTop 5]
    with x hprofile hrosser herr hlevel hx
  have hlog : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hscale : 0 < mainScale x := by
    unfold mainScale
    exact div_pos (mul_pos (mul_pos (by norm_num) twinConst_pos) (by positivity)) hlog
  have hnorm :
      ‖(x : ℝ) / Real.log (x : ℝ) ^ (1 : ℝ)‖ =
        (x : ℝ) / Real.log (x : ℝ) := by
    rw [Real.rpow_one, Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) hlog)]
  rw [hnorm] at herr
  rw [Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun d _ => intervalRemainderMajorant_nonneg x d)] at herr
  have hfinite := (primeInterval_rosser_bounds hx (sieveLevel x)
    (by exact_mod_cast hlevel) (sieveLevel x) le_rfl).1
  have hprime := primeIntervalSiftedSum_le_A₁ x
  have hnormalized : L₁ - δ / 2 ≤
      LinearSieve.rosserEval (smallPrimes x) LinearSieve.primeDensity
          (smallSieveCutoff x) false (sieveLevel x) *
        Real.log x / (8 * twinConst) := by
    linarith
  have hmain : (L₁ - δ / 2) * mainScale x ≤
      ((x : ℝ) / 2) *
        LinearSieve.rosserEval (smallPrimes x) LinearSieve.primeDensity
          (smallSieveCutoff x) false (sieveLevel x) := by
    unfold mainScale
    have htwin : 0 < twinConst := twinConst_pos
    have hfac : 0 < 4 * twinConst * (x : ℝ) / Real.log x := by positivity
    have hm := mul_le_mul_of_nonneg_right hnormalized hfac.le
    field_simp [hlog.ne', htwin.ne'] at hm ⊢
    nlinarith [hm]
  have herr' :
      (∑ d ∈ Icc 1 (sieveLevel x), intervalRemainderMajorant x d) ≤
        (δ / 2) * mainScale x := by
    calc
      _ ≤ δ * 2 * twinConst * ((x : ℝ) / Real.log x) := herr
      _ = (δ / 2) * mainScale x := by unfold mainScale; ring
  calc
    (L₁ - δ) * mainScale x ≤
        (L₁ - δ / 2) * mainScale x -
          (∑ d ∈ Icc 1 (sieveLevel x), intervalRemainderMajorant x d) := by
      nlinarith
    _ ≤ ((x : ℝ) / 2) *
          LinearSieve.rosserEval (smallPrimes x) LinearSieve.primeDensity
            (smallSieveCutoff x) false (sieveLevel x) -
        (∑ d ∈ Icc 1 (sieveLevel x), intervalRemainderMajorant x d) :=
      sub_le_sub_right hmain _
    _ ≤ _ := hfinite
    _ ≤ _ := hprime

/-! ## The middle-prime profile -/

/-- The continuous reciprocal of the child sieve parameter. -/
noncomputable def childPrimeWeight (X t : ℝ) : ℝ :=
  smallExponent / (levelExponent - normalizedLog X t)

/-- The limiting value of the rounded child sieve parameter. -/
noncomputable def childTargetParameter (X t : ℝ) : ℝ :=
  (levelExponent - normalizedLog X t) / smallExponent

/-- The prime-reciprocal sum before replacing `p` by `φ(p)`. -/
noncomputable def childPrimeReciprocalSum (X : ℝ) : ℝ :=
  ∑ p ∈ Ioc ⌊X ^ smallExponent⌋₊ ⌊X ^ ((1 : ℝ) / 3)⌋₊ with p.Prime,
    childPrimeWeight X p * (p : ℝ)⁻¹

/-- The limiting integral for one normalized child Rosser factor. -/
noncomputable def childPrimeIntegral : ℝ :=
  ∫ u : ℝ in smallExponent..(1 / 3),
    smallExponent / (u * (levelExponent - u))

/-- The middle primes used here lie in the older, wider `1/10` range. -/
theorem middlePrimes_subset_midPrimes {x : ℕ} (hx : 1 ≤ x) :
    middlePrimes x ⊆ midPrimes x := by
  intro q hq
  have hq' := (mem_filter.mp hq).2
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hpowers :
      (x : ℝ) ^ ((1 : ℝ) / 10) ≤ (x : ℝ) ^ ((1 : ℝ) / 8) :=
    Real.rpow_le_rpow_of_exponent_le hxR (by norm_num)
  unfold midPrimes
  exact mem_filter.mpr ⟨(mem_filter.mp hq).1,
    ⟨hq'.1, hpowers.trans_lt hq'.2.1, hq'.2.2⟩⟩

/-- The logarithm of the rounded child level has a uniform additive error. -/
theorem eventually_log_intervalChildLevel_error_le :
    ∀ᶠ x : ℕ in atTop, ∀ q ∈ middlePrimes x,
      |Real.log (sieveLevel x / q : ℕ) / Real.log x -
        (levelExponent - normalizedLog x q)| ≤
          Real.log 4 / Real.log x := by
  have h := LinearSieve.eventually_log_childLevel_error_le levelExponent
    (by unfold levelExponent; norm_num)
  filter_upwards [h, eventually_ge_atTop 1] with x hx hlarge
  intro q hq
  simpa only [sieveLevel, ← levelExponent_eq] using
    hx q (middlePrimes_subset_midPrimes hlarge hq)

/-- Every child level tends to infinity, uniformly in the middle prime. -/
theorem eventually_intervalChildLevel_ge (M : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ q ∈ middlePrimes x,
      M ≤ (sieveLevel x / q : ℕ) := by
  have h := LinearSieve.eventually_childLevel_ge levelExponent M
    (by unfold levelExponent; norm_num)
  filter_upwards [h, eventually_ge_atTop 1] with x hx hlarge
  intro q hq
  simpa only [sieveLevel, ← levelExponent_eq] using
    hx q (middlePrimes_subset_midPrimes hlarge hq)

theorem normalizedLog_eighth_interval (X t : ℝ) (hX : 1 < X)
    (ht : t ∈ Icc (X ^ smallExponent) (X ^ ((1 : ℝ) / 3))) :
    smallExponent ≤ normalizedLog X t ∧
      normalizedLog X t ≤ 1 / 3 := by
  have hX0 : 0 < X := by linarith
  have ht0 : 0 < t := (Real.rpow_pos_of_pos hX0 _).trans_le ht.1
  have hlo := Real.log_le_log (Real.rpow_pos_of_pos hX0 _) ht.1
  have hhi := Real.log_le_log ht0 ht.2
  rw [Real.log_rpow hX0] at hlo hhi
  unfold normalizedLog
  exact ⟨(le_div_iff₀ (Real.log_pos hX)).mpr hlo,
    (div_le_iff₀ (Real.log_pos hX)).mpr hhi⟩

theorem childPrimeWeight_bounds (X t : ℝ) (hX : 1 < X)
    (ht : t ∈ Icc (X ^ smallExponent) (X ^ ((1 : ℝ) / 3))) :
    0 ≤ childPrimeWeight X t ∧ childPrimeWeight X t ≤ 1 := by
  have hu := normalizedLog_eighth_interval X t hX ht
  have hden : 0 < levelExponent - normalizedLog X t := by
    unfold levelExponent
    linarith [hu.2]
  constructor
  · exact div_nonneg (by unfold smallExponent; norm_num) hden.le
  · rw [childPrimeWeight, div_le_one hden]
    unfold smallExponent levelExponent
    linarith [hu.2]

theorem hasDerivAt_childPrimeWeight (X t : ℝ) (hX : 1 < X) (ht : 0 < t)
    (hden : levelExponent - normalizedLog X t ≠ 0) :
    HasDerivAt (childPrimeWeight X)
      (smallExponent /
        (t * Real.log X *
          (levelExponent - normalizedLog X t) ^ 2)) t := by
  change HasDerivAt
    (fun y : ℝ => smallExponent / (levelExponent - normalizedLog X y))
    (smallExponent /
      (t * Real.log X * (levelExponent - normalizedLog X t) ^ 2)) t
  have hg := (LinearSieve.hasDerivAt_normalizedLog_pos X t ht).const_sub levelExponent
  have hi : HasDerivAt
      (fun y : ℝ => smallExponent / (levelExponent - normalizedLog X y))
      ((0 * (levelExponent - normalizedLog X t) -
          smallExponent * (-(1 / (t * Real.log X)))) /
        (levelExponent - normalizedLog X t) ^ 2) t :=
    (hasDerivAt_const t smallExponent).div hg hden
  have hcoeff :
      smallExponent /
          (t * Real.log X * (levelExponent - normalizedLog X t) ^ 2) =
        (0 * (levelExponent - normalizedLog X t) -
            smallExponent * (-(1 / (t * Real.log X)))) /
          (levelExponent - normalizedLog X t) ^ 2 := by
    field_simp [ht.ne', (Real.log_pos hX).ne', hden]
    ring
  rw [hcoeff]
  exact hi

theorem deriv_childPrimeWeight_nonneg (X t : ℝ) (hX : 1 < X)
    (ht : t ∈ Icc (X ^ smallExponent) (X ^ ((1 : ℝ) / 3))) :
    0 ≤ deriv (childPrimeWeight X) t := by
  have ht0 : 0 < t :=
    (Real.rpow_pos_of_pos (by linarith : 0 < X) _).trans_le ht.1
  have hden : 0 < levelExponent - normalizedLog X t := by
    have hu := (normalizedLog_eighth_interval X t hX ht).2
    unfold levelExponent
    linarith
  rw [(hasDerivAt_childPrimeWeight X t hX ht0 hden.ne').deriv]
  exact div_nonneg (by rw [smallExponent_eq]; norm_num)
    (mul_nonneg (mul_nonneg ht0.le (Real.log_pos hX).le) (sq_nonneg _))

theorem continuousOn_deriv_childPrimeWeight (X : ℝ) (hX : 1 < X) :
    ContinuousOn (deriv (childPrimeWeight X))
      (Icc (X ^ smallExponent) (X ^ ((1 : ℝ) / 3))) := by
  have ht0 (t : ℝ)
      (ht : t ∈ Icc (X ^ smallExponent) (X ^ ((1 : ℝ) / 3))) : 0 < t :=
    (Real.rpow_pos_of_pos (by linarith : 0 < X) _).trans_le ht.1
  have hden (t : ℝ)
      (ht : t ∈ Icc (X ^ smallExponent) (X ^ ((1 : ℝ) / 3))) :
      levelExponent - normalizedLog X t ≠ 0 := by
    have hu := (normalizedLog_eighth_interval X t hX ht).2
    unfold levelExponent
    linarith
  have hnorm : ContinuousOn (normalizedLog X)
      (Icc (X ^ smallExponent) (X ^ ((1 : ℝ) / 3))) :=
    continuousOn_of_forall_continuousAt fun t ht =>
      (LinearSieve.hasDerivAt_normalizedLog_pos X t (ht0 t ht)).continuousAt
  have hcnum : ContinuousOn (fun _ : ℝ => smallExponent)
      (Icc (X ^ smallExponent) (X ^ ((1 : ℝ) / 3))) := continuousOn_const
  have hcden : ContinuousOn (fun t : ℝ =>
      t * Real.log X * (levelExponent - normalizedLog X t) ^ 2)
      (Icc (X ^ smallExponent) (X ^ ((1 : ℝ) / 3))) :=
    (continuousOn_id.mul continuousOn_const).mul
      ((continuousOn_const.sub hnorm).pow 2)
  have hc : ContinuousOn (fun t : ℝ =>
      smallExponent /
        (t * Real.log X *
          (levelExponent - normalizedLog X t) ^ 2))
      (Icc (X ^ smallExponent) (X ^ ((1 : ℝ) / 3))) := by
    exact hcnum.div hcden fun t ht =>
      mul_ne_zero (mul_ne_zero (ht0 t ht).ne' (Real.log_pos hX).ne')
        (pow_ne_zero 2 (hden t ht))
  apply hc.congr
  intro t ht
  exact (hasDerivAt_childPrimeWeight X t hX (ht0 t ht) (hden t ht)).deriv

theorem middlePrimes_eq_floor_interval {x : ℕ} (hx : 1 ≤ x) :
    middlePrimes x =
      (Finset.Ioc ⌊(x : ℝ) ^ smallExponent⌋₊
        ⌊(x : ℝ) ^ ((1 : ℝ) / 3)⌋₊).filter Nat.Prime := by
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hlo0 : 0 ≤ (x : ℝ) ^ smallExponent := by positivity
  have hhi0 : 0 ≤ (x : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hhiX : (x : ℝ) ^ ((1 : ℝ) / 3) ≤ (x : ℝ) :=
    Real.rpow_le_self_of_one_le hxR (by norm_num)
  ext p
  simp only [middlePrimes, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨_hpx, hp, hlo, hhi⟩
    exact ⟨⟨(Nat.floor_lt hlo0).2 (by simpa only [smallExponent_eq] using hlo),
      (Nat.le_floor_iff hhi0).2 hhi⟩, hp⟩
  · rintro ⟨⟨hlo, hhi⟩, hp⟩
    have hloR : (x : ℝ) ^ smallExponent < (p : ℝ) :=
      (Nat.floor_lt hlo0).1 hlo
    have hhiR : (p : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3) :=
      (Nat.le_floor_iff hhi0).1 hhi
    have hpx : p ≤ x := by exact_mod_cast hhiR.trans hhiX
    exact ⟨Nat.lt_succ_iff.mpr hpx, hp,
      by simpa only [smallExponent_eq] using hloR, hhiR⟩

theorem childPrimeReciprocalSum_eq_middlePrimes (x : ℕ) (hx : 1 ≤ x) :
    childPrimeReciprocalSum x =
      ∑ q ∈ middlePrimes x, childPrimeWeight x q / q := by
  rw [middlePrimes_eq_floor_interval hx]
  simp only [childPrimeReciprocalSum, div_eq_mul_inv, one_mul]

theorem childTargetParameter_mem {x q : ℕ} (hx : 2 ≤ x)
    (hq : q ∈ middlePrimes x) :
    childTargetParameter x q ∈ Icc (5 / 4 : ℝ) 3 := by
  have hq' := (mem_filter.mp hq).2
  have hu := normalizedLog_eighth_interval (x : ℝ) q
    (by exact_mod_cast (show 1 < x by omega))
    ⟨le_of_lt hq'.2.1, hq'.2.2⟩
  rw [smallExponent_eq] at hu
  unfold childTargetParameter smallExponent levelExponent
  constructor <;> norm_num at * <;> linarith

/-- Generalized child-parameter approximation at the exact `1/8` cutoff. -/
theorem eventually_intervalChildSieveParameter_error_lt (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, ∀ q ∈ middlePrimes x,
      |LinearSieve.sieveParameter (sieveLevel x / q : ℕ)
          (smallSieveCutoff x) - childTargetParameter x q| < η := by
  let R : ℕ → ℝ := fun x =>
    Real.log x / Real.log ((LinearSieve.powerSieveCutoff smallExponent x : ℝ) + 1)
  have hRlim : Tendsto R atTop (𝓝 (1 / smallExponent)) := by
    have h :=
      (LinearSieve.log_powerSieveCutoff_succ_div_log_tendsto smallExponent
        (by unfold smallExponent; norm_num)).inv₀
        (by unfold smallExponent; norm_num)
    simpa only [R, one_div, inv_div, inv_div_left, one_mul, div_one] using h
  have he : Tendsto (fun x : ℕ => Real.log 4 / Real.log (x : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun x : ℕ =>
      9 * (Real.log 4 / Real.log x) + |R x - 1 / smallExponent|)
      atTop (𝓝 0) := by
    have hr := (hRlim.sub_const (1 / smallExponent)).abs
    simpa only [mul_zero, sub_self, abs_zero, zero_add] using (he.const_mul 9).add hr
  have hcutoff :=
    (LinearSieve.powerSieveCutoff_tendsto smallExponent
      (by unfold smallExponent; norm_num)).eventually (eventually_ge_atTop 2)
  filter_upwards [eventually_log_intervalChildLevel_error_le,
      hlim.eventually (gt_mem_nhds hη),
      hRlim.eventually (Ioo_mem_nhds
        (show (0 : ℝ) < 1 / smallExponent by unfold smallExponent; norm_num)
        (show 1 / smallExponent < (9 : ℝ) by unfold smallExponent; norm_num)),
      hcutoff, eventually_ge_atTop 2]
    with x hlog herr hR hcut hx
  intro q hq
  have hq' := (mem_filter.mp hq).2
  have hxR : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hu := normalizedLog_eighth_interval (x : ℝ) q hxR
    ⟨le_of_lt hq'.2.1, hq'.2.2⟩
  rw [smallExponent_eq] at hu
  have hc : |levelExponent - normalizedLog (x : ℝ) q| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · unfold levelExponent
      linarith [hu.1]
    · unfold levelExponent
      linarith [hu.1]
  have hL : Real.log (x : ℝ) ≠ 0 := (Real.log_pos hxR).ne'
  have hzlog :
      Real.log ((LinearSieve.powerSieveCutoff smallExponent x : ℝ) + 1) ≠ 0 := by
    exact (Real.log_pos (by exact_mod_cast (show 1 <
      LinearSieve.powerSieveCutoff smallExponent x + 1 by omega))).ne'
  have hdecomp :
      LinearSieve.sieveParameter (sieveLevel x / q : ℕ) (smallSieveCutoff x) -
          childTargetParameter x q =
        R x * (Real.log (sieveLevel x / q : ℕ) / Real.log x -
          (levelExponent - normalizedLog x q)) +
        (R x - 1 / smallExponent) *
          (levelExponent - normalizedLog x q) := by
    have hlevel : sieveLevel x =
        LinearSieve.powerSieveCutoff levelExponent x := by
      simp only [sieveLevel, ← levelExponent_eq]
    have hsmall : smallSieveCutoff x =
        LinearSieve.powerSieveCutoff smallExponent x + 1 := by
      simp only [smallSieveCutoff, smallPrimeBound, ← smallExponent_eq]
    rw [hlevel, hsmall]
    unfold LinearSieve.sieveParameter childTargetParameter R
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hL, hzlog]
    ring
  rw [hdecomp]
  calc
    _ ≤ |R x * (Real.log (sieveLevel x / q : ℕ) / Real.log x -
          (levelExponent - normalizedLog x q))| +
        |(R x - 1 / smallExponent) *
          (levelExponent - normalizedLog x q)| := abs_add_le _ _
    _ ≤ 9 * (Real.log 4 / Real.log x) + |R x - 1 / smallExponent| := by
      rw [abs_mul, abs_of_pos hR.1, abs_mul]
      apply add_le_add
      · exact mul_le_mul hR.2.le (hlog q hq) (abs_nonneg _) (by norm_num)
      · simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hc (abs_nonneg (R x - 1 / smallExponent))
    _ < η := herr

theorem eventually_intervalChildSieveParameter_compact :
    ∀ᶠ x : ℕ in atTop, ∀ q ∈ middlePrimes x,
      LinearSieve.sieveParameter (sieveLevel x / q : ℕ)
        (smallSieveCutoff x) ∈ Icc (5 / 4 : ℝ) 3 := by
  filter_upwards [eventually_intervalChildSieveParameter_error_lt
      (1 / 20000) (by norm_num), eventually_ge_atTop 2]
    with x herr hx
  intro q hq
  have ht := childTargetParameter_mem hx hq
  have he := abs_lt.mp (herr q hq)
  have hq' := (mem_filter.mp hq).2
  have hu := normalizedLog_eighth_interval (x : ℝ) q
    (by exact_mod_cast (show 1 < x by omega))
    ⟨le_of_lt hq'.2.1, hq'.2.2⟩
  rw [smallExponent_eq] at hu
  constructor
  · have htlo : (13 / 10 : ℝ) ≤ childTargetParameter x q := by
      unfold childTargetParameter smallExponent levelExponent
      norm_num
      linarith [hu.2]
    linarith [he.1]
  · have hthi : childTargetParameter x q ≤ (29993 / 10000 : ℝ) := by
      unfold childTargetParameter smallExponent levelExponent
      norm_num
      linarith [hu.1]
    linarith [he.2]

/-- Abel summation for the `1/8` child weight. -/
theorem eventually_childPrimeReciprocalSum_error_lt (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop,
      |childPrimeReciprocalSum X - childPrimeIntegral| < η := by
  filter_upwards [eventually_uniform_error_above_rpow
      (c := smallExponent) (by unfold smallExponent; norm_num)
      (show 0 < η / 4 by positivity), eventually_gt_atTop (1 : ℝ)]
    with X hE hX
  have hX0 : 0 < X := by linarith
  have hleft : 1 < X ^ smallExponent :=
    Real.one_lt_rpow hX (by unfold smallExponent; norm_num)
  have hab : X ^ smallExponent ≤ X ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le hX.le (by unfold smallExponent; norm_num)
  have hf : ∀ t ∈ Icc (X ^ smallExponent) (X ^ ((1 : ℝ) / 3)),
      DifferentiableAt ℝ (childPrimeWeight X) t := by
    intro t ht
    have ht0 : 0 < t := (Real.rpow_pos_of_pos hX0 _).trans_le ht.1
    have hu := (normalizedLog_eighth_interval X t hX ht).2
    have hden : levelExponent - normalizedLog X t ≠ 0 := by
      unfold levelExponent
      linarith
    exact (hasDerivAt_childPrimeWeight X t hX ht0 hden).differentiableAt
  have hfa := childPrimeWeight_bounds X (X ^ smallExponent) hX ⟨le_rfl, hab⟩
  have hfb := childPrimeWeight_bounds X (X ^ ((1 : ℝ) / 3)) hX ⟨hab, le_rfl⟩
  have herr := LinearSieve.abs_primeReciprocal_abel_error_le hleft hab
    (show 0 ≤ η / 4 by positivity) (childPrimeWeight X) hf
    (continuousOn_deriv_childPrimeWeight X hX).integrableOn_Icc
    (fun t ht => hE t ht.1) hfa.1 hfb.1
    (fun t ht => deriv_childPrimeWeight_nonneg X t hX (Ioc_subset_Icc_self ht))
  have hintegral :
      (∫ t in Ioc (X ^ smallExponent) (X ^ ((1 : ℝ) / 3)),
          childPrimeWeight X t / (t * Real.log t)) = childPrimeIntegral := by
    unfold childPrimeWeight
    rw [LinearSieve.integral_normalizedLog_weight X smallExponent (1 / 3)
      hX (by unfold smallExponent; norm_num)
      (by unfold smallExponent; norm_num)
      (fun u => smallExponent / (levelExponent - u))]
    unfold childPrimeIntegral
    apply intervalIntegral.integral_congr
    intro u _
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hintegral] at herr
  have hb := mul_le_mul_of_nonneg_left hfb.2
    (show 0 ≤ 2 * (η / 4) by positivity)
  unfold childPrimeReciprocalSum
  linarith

theorem childPrimeReciprocalSum_tendsto :
    Tendsto childPrimeReciprocalSum atTop (𝓝 childPrimeIntegral) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [eventually_childPrimeReciprocalSum_error_lt η hη] with X hX
  simpa only [Real.dist_eq] using hX

theorem childPrimeIntegral_nonneg : 0 ≤ childPrimeIntegral := by
  unfold childPrimeIntegral
  apply intervalIntegral.integral_nonneg (by unfold smallExponent; norm_num)
  intro u hu
  have hu0 : 0 ≤ u :=
    (show 0 ≤ smallExponent by unfold smallExponent; norm_num).trans hu.1
  have hden : 0 ≤ levelExponent - u := by
    unfold levelExponent
    linarith [hu.2]
  exact div_nonneg (by unfold smallExponent; norm_num) (mul_nonneg hu0 hden)

/-- The same sum with the exact prime density `1 / φ(q)`. -/
noncomputable def childTotientPrimeSum (x : ℕ) : ℝ :=
  ∑ q ∈ middlePrimes x, childPrimeWeight x q / Nat.totient q

theorem childTotientPrimeSum_error_bounds (x : ℕ) (hx : 2 ≤ x) :
    0 ≤ childTotientPrimeSum x - childPrimeReciprocalSum x ∧
      childTotientPrimeSum x - childPrimeReciprocalSum x ≤
        childPrimeReciprocalSum x /
          ((x : ℝ) ^ smallExponent - 1) := by
  have hxR : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hy : 1 < (x : ℝ) ^ smallExponent :=
    Real.one_lt_rpow hxR (by unfold smallExponent; norm_num)
  have hpoint (q : ℕ) (hq : q ∈ middlePrimes x) :
      0 ≤ childPrimeWeight x q / Nat.totient q - childPrimeWeight x q / q ∧
      childPrimeWeight x q / Nat.totient q - childPrimeWeight x q / q ≤
        (childPrimeWeight x q / q) / ((x : ℝ) ^ smallExponent - 1) := by
    have hq' := (mem_filter.mp hq).2
    exact LinearSieve.weighted_totient_reciprocal_error q hq'.1 _ _ hy
      (le_of_lt (by simpa only [smallExponent_eq] using hq'.2.1))
      (childPrimeWeight_bounds (x : ℝ) q hxR
        ⟨by simpa only [smallExponent_eq] using le_of_lt hq'.2.1, hq'.2.2⟩).1
  rw [childPrimeReciprocalSum_eq_middlePrimes x (by omega)]
  unfold childTotientPrimeSum
  rw [← sum_sub_distrib]
  constructor
  · exact sum_nonneg fun q hq => (hpoint q hq).1
  · rw [sum_div]
    exact sum_le_sum fun q hq => (hpoint q hq).2

theorem childTotientPrimeSum_tendsto :
    Tendsto childTotientPrimeSum atTop (𝓝 childPrimeIntegral) := by
  have hsum := childPrimeReciprocalSum_tendsto.comp
    tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun x : ℕ => (x : ℝ) ^ smallExponent - 1)
      atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1)
      ((tendsto_rpow_atTop (by unfold smallExponent; norm_num)).comp
        tendsto_natCast_atTop_atTop)
  have hlim := hsum.div_atTop hpow
  have herr : Tendsto (fun x : ℕ =>
      childTotientPrimeSum x - childPrimeReciprocalSum x) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop 2] with x hx
      exact (childTotientPrimeSum_error_bounds x hx).1
    · filter_upwards [eventually_ge_atTop 2] with x hx
      exact (childTotientPrimeSum_error_bounds x hx).2
  have h := herr.add hsum
  simpa only [sub_add_cancel, zero_add, Function.comp_def] using h

theorem four_mul_childPrimeIntegral_eq_L₂ :
    4 * childPrimeIntegral = L₂ := by
  let f : ℝ → ℝ := fun t => smallExponent * t
  let f' : ℝ → ℝ := fun _ => smallExponent
  let g : ℝ → ℝ := fun u =>
    smallExponent / (u * (levelExponent - u))
  have hf : ContinuousOn f (uIcc (1 : ℝ) (8 / 3)) :=
    (continuous_const.mul continuous_id).continuousOn
  have hff' : ∀ t ∈ Ioo (min (1 : ℝ) (8 / 3)) (max (1 : ℝ) (8 / 3)),
      HasDerivAt f (f' t) t := by
    intro t _
    exact hasDerivAt_const_mul smallExponent
  have hf' : ∀ t ∈ Ioo (min (1 : ℝ) (8 / 3)) (max (1 : ℝ) (8 / 3)),
      0 ≤ f' t := by
    intro t _
    unfold f' smallExponent
    norm_num
  have hsubst := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (1 : ℝ)) (b := 8 / 3) (f := f) (f' := f') (g := g)
    hf hff' hf'
  have hfleft : f 1 = smallExponent := by unfold f; ring
  have hfright : f (8 / 3) = (1 / 3 : ℝ) := by
    unfold f smallExponent
    norm_num
  rw [hfleft, hfright] at hsubst
  have hscaled :
      (∫ t : ℝ in (1 : ℝ)..(8 / 3),
          1 / (t * (parentSieveParameter - t))) = childPrimeIntegral := by
    change (∫ t : ℝ in (1 : ℝ)..(8 / 3),
      1 / (t * (parentSieveParameter - t))) =
        ∫ u : ℝ in smallExponent..(1 / 3), g u
    rw [← hsubst]
    unfold f f' g
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 8 / 3)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hden : parentSieveParameter - t ≠ 0 := by
      have hp := parentSieveParameter_mem.1
      linarith [ht.2]
    dsimp only [Function.comp_apply]
    rw [parentSieveParameter_eq] at hden ⊢
    unfold intervalEpsilon at hden
    unfold smallExponent levelExponent intervalEpsilon
    norm_num at hden ⊢
    have halpha : (4999 / 10000 : ℝ) - 1 / 8 * t ≠ 0 := by
      intro hz
      apply hden
      linarith
    field_simp [ht0, hden, halpha]
    have hden' : (4999 : ℝ) - 1250 * t ≠ 0 := by
      intro hz
      apply hden
      linarith
    rw [show (4999 : ℝ) * 8 - t * 10000 =
      8 * (4999 - 1250 * t) by ring]
    field_simp [hden']
    ring
  unfold L₂
  rw [← parentSieveParameter_eq, hscaled]

/-- Uniform calibrated upper Rosser bound for every middle-prime child. -/
theorem eventually_rosser_upper_intervalChild (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, ∀ q ∈ middlePrimes x,
      LinearSieve.rosserEval (smallPrimes x) LinearSieve.primeDensity
          (smallSieveCutoff x) true (sieveLevel x / q : ℕ) ≤
        LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
          (smallSieveCutoff x) *
            (2 * Real.exp Real.eulerMascheroniConstant *
              childPrimeWeight x q + η) := by
  have hc : ContinuousOn (fun s : ℝ =>
      2 * Real.exp Real.eulerMascheroniConstant / s) (Icc (5 / 4 : ℝ) 3) := by
    exact continuousOn_const.div₀ continuousOn_id fun s hs => by linarith [hs.1]
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (η / 2) (half_pos hη)
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (LinearSieve.eventually_rosser_upper_polynomial_calibrated
      (5 / 4) 3 (η / 2) (by norm_num) (by norm_num) (by norm_num) (half_pos hη))
  filter_upwards [eventually_intervalChildLevel_ge M,
      eventually_intervalChildSieveParameter_compact,
      eventually_intervalChildSieveParameter_error_lt δ hδ,
      (LinearSieve.powerSieveCutoff_tendsto smallExponent
        (by unfold smallExponent; norm_num)).eventually (eventually_ge_atTop 2),
      eventually_ge_atTop 2]
    with x hlevel hcomp herr hcut hx
  intro q hq
  have hactual := hcomp q hq
  have hactual' :
      LinearSieve.sieveParameter (sieveLevel x / q : ℕ)
          ((smallPrimeBound x : ℝ) + 1) ∈ Icc (5 / 4 : ℝ) 3 := by
    simpa only [smallSieveCutoff, Nat.cast_add, Nat.cast_one] using hactual
  have htarget := childTargetParameter_mem hx hq
  have hpoly := hM (sieveLevel x / q : ℕ) (hlevel q hq)
    (smallPrimeBound x) (by simpa only [smallPrimeBound, ← smallExponent_eq] using hcut)
    hactual'.1 hactual'.2 (smallPrimes x)
    (fun _ hp => mem_smallPrimes_prime hp)
    (fun _ hp => mem_smallPrimes_odd hp)
  have hmetric := hclose _ hactual _ htarget (by
    simpa only [Real.dist_eq] using herr q hq)
  have hshape :
      2 * Real.exp Real.eulerMascheroniConstant /
          childTargetParameter x q =
        2 * Real.exp Real.eulerMascheroniConstant * childPrimeWeight x q := by
    have htpos : 0 < childTargetParameter x q := lt_of_lt_of_le (by norm_num) htarget.1
    have hq' := (mem_filter.mp hq).2
    have hu := normalizedLog_eighth_interval (x : ℝ) q
      (by exact_mod_cast (show 1 < x by omega))
      ⟨le_of_lt hq'.2.1, hq'.2.2⟩
    have hden : levelExponent - normalizedLog (x : ℝ) q ≠ 0 := by
      unfold levelExponent
      linarith [hu.2]
    unfold childTargetParameter childPrimeWeight
    field_simp [hden, (show smallExponent ≠ 0 by
      unfold smallExponent; norm_num)]
  have hinner :
      2 * Real.exp Real.eulerMascheroniConstant /
          LinearSieve.sieveParameter (sieveLevel x / q : ℕ)
            (smallSieveCutoff x) + η / 2 ≤
        2 * Real.exp Real.eulerMascheroniConstant * childPrimeWeight x q + η := by
    rw [← hshape]
    rw [Real.dist_eq] at hmetric
    linarith [abs_lt.mp hmetric |>.2]
  have hV : 0 ≤ LinearSieve.sieveProduct (smallPrimes x)
      LinearSieve.primeDensity (smallSieveCutoff x) :=
    (LinearSieve.primeDensity_sieveProduct_pos (smallPrimes x)
      (fun _ hp => mem_smallPrimes_prime hp)
      (fun _ hp => mem_smallPrimes_odd hp) _).le
  have hpoly' :
      LinearSieve.rosserEval (smallPrimes x) LinearSieve.primeDensity
          (smallSieveCutoff x) true (sieveLevel x / q : ℕ) ≤
        LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
          (smallSieveCutoff x) *
            (2 * Real.exp Real.eulerMascheroniConstant /
              LinearSieve.sieveParameter (sieveLevel x / q : ℕ)
                (smallSieveCutoff x) + η / 2) := by
    simpa only [smallSieveCutoff, Nat.cast_add, Nat.cast_one] using hpoly
  exact hpoly'.trans (mul_le_mul_of_nonneg_left hinner hV)

theorem childPrimeWeight_lower (X t : ℝ) (hX : 1 < X)
    (ht : t ∈ Icc (X ^ smallExponent) (X ^ ((1 : ℝ) / 3))) :
    (1 / 3 : ℝ) ≤ childPrimeWeight X t := by
  have hu := normalizedLog_eighth_interval X t hX ht
  have hden : 0 < levelExponent - normalizedLog X t := by
    unfold levelExponent
    linarith [hu.2]
  rw [childPrimeWeight, le_div_iff₀ hden]
  rw [smallExponent_eq] at hu ⊢
  unfold levelExponent
  norm_num at hu ⊢
  linarith [hu.1]

noncomputable def middleTotientMass (x : ℕ) : ℝ :=
  ∑ q ∈ middlePrimes x, (Nat.totient q : ℝ)⁻¹

theorem middleTotientMass_le_child (x : ℕ) (hx : 2 ≤ x) :
    middleTotientMass x ≤ 3 * childTotientPrimeSum x := by
  unfold middleTotientMass childTotientPrimeSum
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro q hq
  have hq' := (mem_filter.mp hq).2
  have hw := childPrimeWeight_lower (x : ℝ) q
    (by exact_mod_cast (show 1 < x by omega))
    ⟨by simpa only [smallExponent_eq] using le_of_lt hq'.2.1, hq'.2.2⟩
  have hφ : 0 ≤ (Nat.totient q : ℝ)⁻¹ := by positivity
  have hm := mul_le_mul_of_nonneg_right hw hφ
  change (Nat.totient q : ℝ)⁻¹ ≤
    3 * (childPrimeWeight x q / Nat.totient q)
  rw [div_eq_mul_inv]
  nlinarith

/-- The normalized ideal child main term tends to the exact `L₂`. -/
noncomputable def childIdealProfile (x : ℕ) : ℝ :=
  (LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
      (smallSieveCutoff x) * Real.log x / twinConst) / 8 *
    (2 * Real.exp Real.eulerMascheroniConstant * childTotientPrimeSum x)

theorem childIdealProfile_tendsto :
    Tendsto childIdealProfile atTop (𝓝 L₂) := by
  have hleft := interval_sieveProduct_normalization.div_const 8
  have hright := (childTotientPrimeSum_tendsto.const_mul
    (2 * Real.exp Real.eulerMascheroniConstant))
  have h := hleft.mul hright
  have hexp : Real.exp (-Real.eulerMascheroniConstant) *
      Real.exp Real.eulerMascheroniConstant = 1 := by
    rw [← Real.exp_add]
    simp
  have hlimit :
      (16 * Real.exp (-Real.eulerMascheroniConstant)) / 8 *
          (2 * Real.exp Real.eulerMascheroniConstant * childPrimeIntegral) = L₂ := by
    calc
      (16 * Real.exp (-Real.eulerMascheroniConstant)) / 8 *
          (2 * Real.exp Real.eulerMascheroniConstant * childPrimeIntegral) =
          4 * (Real.exp (-Real.eulerMascheroniConstant) *
            Real.exp Real.eulerMascheroniConstant) * childPrimeIntegral := by ring
      _ = 4 * childPrimeIntegral := by rw [hexp]; ring
      _ = L₂ := four_mul_childPrimeIntegral_eq_L₂
  rw [← hlimit]
  change Tendsto (fun x : ℕ =>
    (LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
        (smallSieveCutoff x) * Real.log x / twinConst) / 8 *
      (2 * Real.exp Real.eulerMascheroniConstant * childTotientPrimeSum x))
    atTop _
  exact h

/-- The actual summed upper Rosser polynomials, normalized by `M₀`. -/
noncomputable def childRosserNormalizedProfile (x : ℕ) : ℝ :=
  (Real.log x / (8 * twinConst)) *
    ∑ q ∈ middlePrimes x,
      LinearSieve.rosserEval (smallPrimes x) LinearSieve.primeDensity
        (smallSieveCutoff x) true (sieveLevel x / q : ℕ) /
          Nat.totient q

theorem eventually_childRosserNormalizedProfile_upper (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop,
      childRosserNormalizedProfile x ≤ L₂ + δ := by
  let B : ℝ :=
    (16 * Real.exp (-Real.eulerMascheroniConstant)) / 8 + 1
  let C : ℝ := 3 * (childPrimeIntegral + 1)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC : 0 < C := by
    dsimp only [C]
    nlinarith [childPrimeIntegral_nonneg]
  let η : ℝ := δ / (2 * B * C)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hfactor := interval_sieveProduct_normalization.div_const 8 |>.eventually
    (Iio_mem_nhds (show
      (16 * Real.exp (-Real.eulerMascheroniConstant)) / 8 < B by
        dsimp only [B]; linarith))
  have hchild := childTotientPrimeSum_tendsto.eventually
    (Iio_mem_nhds (show childPrimeIntegral < childPrimeIntegral + 1 by linarith))
  have hideal := childIdealProfile_tendsto.eventually
    (Iio_mem_nhds (show L₂ < L₂ + δ / 2 by linarith))
  filter_upwards [eventually_rosser_upper_intervalChild η hη,
      hfactor, hchild, hideal, eventually_ge_atTop 2]
    with x hrosser hfactor hchild hideal hx
  have hlog : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hV : 0 ≤ LinearSieve.sieveProduct (smallPrimes x)
      LinearSieve.primeDensity (smallSieveCutoff x) :=
    (LinearSieve.primeDensity_sieveProduct_pos (smallPrimes x)
      (fun _ hp => mem_smallPrimes_prime hp)
      (fun _ hp => mem_smallPrimes_odd hp) _).le
  have hfactor0 : 0 ≤
      (LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
          (smallSieveCutoff x) * Real.log x / twinConst) / 8 := by
    exact div_nonneg
      (div_nonneg (mul_nonneg hV hlog.le) twinConst_pos.le) (by norm_num)
  have hmass0 : 0 ≤ middleTotientMass x := by
    unfold middleTotientMass
    exact sum_nonneg fun _ _ => inv_nonneg.mpr (by positivity)
  have hmass : middleTotientMass x ≤ C := by
    calc
      middleTotientMass x ≤ 3 * childTotientPrimeSum x :=
        middleTotientMass_le_child x hx
      _ ≤ 3 * (childPrimeIntegral + 1) :=
        mul_le_mul_of_nonneg_left hchild.le (by norm_num)
      _ = C := rfl
  have hsum :
      (∑ q ∈ middlePrimes x,
        LinearSieve.rosserEval (smallPrimes x) LinearSieve.primeDensity
            (smallSieveCutoff x) true (sieveLevel x / q : ℕ) /
          Nat.totient q) ≤
        LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
            (smallSieveCutoff x) *
          (2 * Real.exp Real.eulerMascheroniConstant * childTotientPrimeSum x +
            η * middleTotientMass x) := by
    calc
      _ ≤ ∑ q ∈ middlePrimes x,
          (LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
              (smallSieveCutoff x) *
            (2 * Real.exp Real.eulerMascheroniConstant *
              childPrimeWeight x q + η)) / Nat.totient q := by
        apply sum_le_sum
        intro q hq
        exact div_le_div_of_nonneg_right (hrosser q hq) (by positivity)
      _ = _ := by
        unfold childTotientPrimeSum middleTotientMass
        simp_rw [div_eq_mul_inv, mul_add, add_mul]
        rw [sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum, Finset.mul_sum]
        apply congrArg₂ (· + ·) <;> ring_nf
  have hnormsum :
      (Real.log x / (8 * twinConst)) *
          (∑ q ∈ middlePrimes x,
            LinearSieve.rosserEval (smallPrimes x) LinearSieve.primeDensity
                (smallSieveCutoff x) true (sieveLevel x / q : ℕ) /
              Nat.totient q) ≤
        (Real.log x / (8 * twinConst)) *
          (LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
              (smallSieveCutoff x) *
            (2 * Real.exp Real.eulerMascheroniConstant * childTotientPrimeSum x +
              η * middleTotientMass x)) :=
    mul_le_mul_of_nonneg_left hsum
      (div_nonneg hlog.le (mul_nonneg (by norm_num) twinConst_pos.le))
  have hextra :
      ((LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
          (smallSieveCutoff x) * Real.log x / twinConst) / 8) *
          (η * middleTotientMass x) ≤ δ / 2 := by
    calc
      _ ≤ B * (η * middleTotientMass x) :=
        mul_le_mul_of_nonneg_right (le_of_lt hfactor) (mul_nonneg hη.le hmass0)
      _ ≤ B * (η * C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass hη.le) hB.le
      _ = δ / 2 := by
        dsimp only [η]
        field_simp [hB.ne', hC.ne']
  unfold childRosserNormalizedProfile
  calc
    _ ≤ childIdealProfile x +
        ((LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
          (smallSieveCutoff x) * Real.log x / twinConst) / 8) *
            (η * middleTotientMass x) := by
      unfold childIdealProfile
      calc
        _ ≤ (Real.log x / (8 * twinConst)) *
            (LinearSieve.sieveProduct (smallPrimes x) LinearSieve.primeDensity
                (smallSieveCutoff x) *
              (2 * Real.exp Real.eulerMascheroniConstant * childTotientPrimeSum x +
                η * middleTotientMass x)) := hnormsum
        _ = _ := by ring
    _ ≤ (L₂ + δ / 2) + δ / 2 := add_le_add hideal.le hextra
    _ = L₂ + δ := by ring

/-! ## Finite middle-prime sums -/

theorem A₂_le_primeIntervalSiftedSumAt_add_nonprime {x q : ℕ} (hx : 5 ≤ x) :
    A₂ x q ≤
      LinearSieve.primeShiftIntervalSiftedSumAt 2 (lowerEndpoint x)
          (upperEndpoint x) q (smallPrimes x) + nonprimeMangoldtPrefix x := by
  let g : ℕ → ℝ := fun n =>
    if n.Prime then 0 else ArithmeticFunction.vonMangoldt n
  have hpoint (n : ℕ) :
      (if q ∣ n + 2 then siftedWeight x n else 0) ≤
        (if n.Prime ∧ q ∣ n + 2 ∧
            (smallPrimeProduct x).Coprime (n + 2) then Real.log n else 0) +
          g n := by
    unfold siftedWeight IsRough g
    by_cases hp : n.Prime
    · by_cases hqdiv : q ∣ n + 2
      · by_cases hrough : (smallPrimeProduct x).Coprime (n + 2)
        · simp [hp, hqdiv, ArithmeticFunction.vonMangoldt_apply_prime hp]
        · simp [hp, hqdiv, hrough]
      · simp [hp, hqdiv]
    · simp only [hp, false_and, ite_false, zero_add]
      by_cases hq : q ∣ n + 2
      · simp only [hq, ite_true]
        split_ifs
        · exact le_rfl
        · exact ArithmeticFunction.vonMangoldt_nonneg
      · simp [hq, ArithmeticFunction.vonMangoldt_nonneg]
  have hsub : Finset.Icc (lowerEndpoint x) (upperEndpoint x) ⊆ Finset.Icc 1 x := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr
      ⟨(lowerEndpoint_pos (by omega)).trans_le hn'.1,
        hn'.2.trans (upperEndpoint_le_self x)⟩
  have hg : ∀ n ∈ Finset.Icc 1 x, 0 ≤ g n := by
    intro n _
    unfold g
    split_ifs
    · exact le_rfl
    · exact ArithmeticFunction.vonMangoldt_nonneg
  unfold A₂ LinearSieve.primeShiftIntervalSiftedSumAt
  calc
    _ ≤ ∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
        ((if n.Prime ∧ q ∣ n + 2 ∧
            (smallPrimeProduct x).Coprime (n + 2) then Real.log n else 0) +
          g n) := sum_le_sum fun n _ => hpoint n
    _ = (∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
          if n.Prime ∧ q ∣ n + 2 ∧
            (smallPrimeProduct x).Coprime (n + 2) then Real.log n else 0) +
        ∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x), g n := by
      rw [sum_add_distrib]
    _ ≤ (∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
          if n.Prime ∧ q ∣ n + 2 ∧
            (smallPrimeProduct x).Coprime (n + 2) then Real.log n else 0) +
        ∑ n ∈ Icc 1 x, g n :=
      add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hsub
        (fun n hn _ => hg n hn))
    _ = _ := by
      unfold nonprimeMangoldtPrefix g
      rfl

theorem A₂Sum_le_primeIntervalSum_add_nonprime {x : ℕ} (hx : 5 ≤ x) :
    A₂Sum x ≤
      (∑ q ∈ middlePrimes x,
        LinearSieve.primeShiftIntervalSiftedSumAt 2 (lowerEndpoint x)
          (upperEndpoint x) q (smallPrimes x)) +
        ((middlePrimes x).card : ℝ) * nonprimeMangoldtPrefix x := by
  unfold A₂Sum
  calc
    _ ≤ ∑ q ∈ middlePrimes x,
        (LinearSieve.primeShiftIntervalSiftedSumAt 2 (lowerEndpoint x)
          (upperEndpoint x) q (smallPrimes x) + nonprimeMangoldtPrefix x) :=
      sum_le_sum fun _ _ => A₂_le_primeIntervalSiftedSumAt_add_nonprime hx
    _ = _ := by rw [sum_add_distrib]; simp

theorem small_middle_prime_separation {x p q : ℕ}
    (hp : p ∈ smallPrimes x) (hq : q ∈ middlePrimes x) : p < q := by
  have hple := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
  have hfloor : (smallPrimeBound x : ℝ) ≤ (x : ℝ) ^ smallExponent := by
    unfold smallPrimeBound LinearSieve.powerSieveCutoff
    simpa only [smallExponent_eq] using
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg x) ((1 : ℝ) / 8))
  have hpleR : (p : ℝ) ≤ smallPrimeBound x := by exact_mod_cast hple
  have hpR : (p : ℝ) ≤ (x : ℝ) ^ smallExponent := hpleR.trans hfloor
  have hqR : (x : ℝ) ^ smallExponent < q := by
    simpa only [smallExponent_eq] using (mem_filter.mp hq).2.2.1
  exact_mod_cast hpR.trans_lt hqR

theorem middlePrime_coprime_smallPrimeProduct {x q : ℕ}
    (hq : q ∈ middlePrimes x) : q.Coprime (smallPrimeProduct x) := by
  unfold smallPrimeProduct
  rw [Nat.coprime_prod_right_iff]
  intro p hp
  exact (Nat.coprime_primes (mem_middlePrimes_prime hq)
    (mem_smallPrimes_prime hp)).mpr (ne_of_gt (small_middle_prime_separation hp hq))

theorem eventually_middlePrime_coprime_two :
    ∀ᶠ x : ℕ in atTop, ∀ q ∈ middlePrimes x, Nat.Coprime 2 q := by
  have hpow := ((tendsto_rpow_atTop
      (show 0 < smallExponent by unfold smallExponent; norm_num)).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hpow] with x hpow
  intro q hq
  have hq' := (mem_filter.mp hq).2
  have hpow' : (2 : ℝ) ≤ (x : ℝ) ^ smallExponent := by
    simpa only [Function.comp_apply] using hpow
  have hqR : (x : ℝ) ^ smallExponent < q := by
    simpa only [smallExponent_eq] using hq'.2.1
  have hq2 : 2 < q := by exact_mod_cast hpow'.trans_lt hqR
  exact (Nat.coprime_primes Nat.prime_two hq'.1).mpr (by omega)

noncomputable def childRosserMain (x : ℕ) : ℝ :=
  ((x : ℝ) / 2) *
    ∑ q ∈ middlePrimes x,
      LinearSieve.rosserEval (smallPrimes x) LinearSieve.primeDensity
          (smallSieveCutoff x) true (sieveLevel x / q : ℕ) /
        Nat.totient q

theorem eventually_primeIntervalSum_le_childRosserMain_add_remainder :
    ∀ᶠ x : ℕ in atTop,
      (∑ q ∈ middlePrimes x,
        LinearSieve.primeShiftIntervalSiftedSumAt 2 (lowerEndpoint x)
          (upperEndpoint x) q (smallPrimes x)) ≤
        childRosserMain x +
          ∑ d ∈ Icc 1 (sieveLevel x), intervalRemainderMajorant x d := by
  filter_upwards [eventually_intervalChildLevel_ge 2,
      eventually_middlePrime_coprime_two, eventually_ge_atTop 5]
    with x hlevel htwo hx
  have hfinite (q : ℕ) (hq : q ∈ middlePrimes x) :
      LinearSieve.primeShiftIntervalSiftedSumAt 2 (lowerEndpoint x)
          (upperEndpoint x) q (smallPrimes x) ≤
        ((x : ℝ) / (2 * Nat.totient q)) *
          LinearSieve.rosserEval (smallPrimes x) LinearSieve.primeDensity
            (smallSieveCutoff x) true (sieveLevel x / q : ℕ) +
        ∑ d ∈ (smallPrimeProduct x).divisors with d ≤ sieveLevel x / q,
          intervalRemainderMajorant x (d * q) := by
    exact (primeIntervalSubsequence_rosser_bounds hx
      (mem_middlePrimes_prime hq).pos (htwo q hq)
      (middlePrime_coprime_smallPrimeProduct hq)
      (sieveLevel x / q : ℕ) (by exact_mod_cast (hlevel q hq))
      (sieveLevel x / q) le_rfl).2
  have hsum := sum_le_sum hfinite
  rw [sum_add_distrib] at hsum
  have herr :
      (∑ q ∈ middlePrimes x,
        ∑ d ∈ (smallPrimeProduct x).divisors with d ≤ sieveLevel x / q,
          intervalRemainderMajorant x (d * q)) ≤
        ∑ d ∈ Icc 1 (sieveLevel x), intervalRemainderMajorant x d := by
    calc
      _ = ∑ q ∈ middlePrimes x,
          ∑ d ∈ (smallPrimeProduct x).divisors with d * q ≤ sieveLevel x,
            intervalRemainderMajorant x (d * q) := by
        apply sum_congr rfl
        intro q hq
        congr 1
        ext d
        simp only [mem_filter, Nat.le_div_iff_mul_le (mem_middlePrimes_prime hq).pos]
      _ ≤ _ := LinearSieve.sum_middlePrime_errors_le (smallPrimes x)
        (middlePrimes x) (fun _ hp => mem_smallPrimes_prime hp)
        (fun _ hq => mem_middlePrimes_prime hq)
        (fun p hp q hq => small_middle_prime_separation hp hq)
        (sieveLevel x) (intervalRemainderMajorant x)
        (intervalRemainderMajorant_nonneg x)
  unfold childRosserMain
  calc
    _ ≤ (∑ q ∈ middlePrimes x,
        ((x : ℝ) / (2 * Nat.totient q)) *
          LinearSieve.rosserEval (smallPrimes x) LinearSieve.primeDensity
            (smallSieveCutoff x) true (sieveLevel x / q : ℕ)) +
        ∑ q ∈ middlePrimes x,
          ∑ d ∈ (smallPrimeProduct x).divisors with d ≤ sieveLevel x / q,
            intervalRemainderMajorant x (d * q) := hsum
    _ ≤ ((x : ℝ) / 2) *
        (∑ q ∈ middlePrimes x,
          LinearSieve.rosserEval (smallPrimes x) LinearSieve.primeDensity
            (smallSieveCutoff x) true (sieveLevel x / q : ℕ) /
              Nat.totient q) +
        ∑ d ∈ Icc 1 (sieveLevel x), intervalRemainderMajorant x d := by
      apply add_le_add _ herr
      rw [Finset.mul_sum]
      apply le_of_eq
      apply sum_congr rfl
      intro q _
      ring

theorem eventually_childRosserMain_upper (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop, childRosserMain x ≤ (L₂ + δ) * mainScale x := by
  filter_upwards [eventually_childRosserNormalizedProfile_upper δ hδ,
      eventually_ge_atTop 2]
    with x hprofile hx
  have hlog : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hscale : 0 ≤ mainScale x := by
    unfold mainScale
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) twinConst_pos.le) (by positivity))
      hlog.le
  have hm := mul_le_mul_of_nonneg_right hprofile hscale
  have heq : childRosserMain x = childRosserNormalizedProfile x * mainScale x := by
    unfold childRosserMain childRosserNormalizedProfile mainScale
    field_simp [hlog.ne', twinConst_pos.ne']
    ring
  rw [heq]
  exact hm

theorem middlePrimes_card_cast_le_rpow {x : ℕ} (hx : 1 ≤ x) :
    ((middlePrimes x).card : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [middlePrimes_eq_floor_interval hx]
  have hfilter :
      ((Finset.Ioc ⌊(x : ℝ) ^ smallExponent⌋₊
        ⌊(x : ℝ) ^ ((1 : ℝ) / 3)⌋₊).filter Nat.Prime).card ≤
        (Finset.Ioc ⌊(x : ℝ) ^ smallExponent⌋₊
          ⌊(x : ℝ) ^ ((1 : ℝ) / 3)⌋₊).card := card_filter_le _ _
  have hcard :
      ((Finset.Ioc ⌊(x : ℝ) ^ smallExponent⌋₊
        ⌊(x : ℝ) ^ ((1 : ℝ) / 3)⌋₊).filter Nat.Prime).card ≤
          ⌊(x : ℝ) ^ ((1 : ℝ) / 3)⌋₊ := by
    exact hfilter.trans (by simp)
  have hcast :
      (((Finset.Ioc ⌊(x : ℝ) ^ smallExponent⌋₊
        ⌊(x : ℝ) ^ ((1 : ℝ) / 3)⌋₊).filter Nat.Prime).card : ℝ) ≤
          ⌊(x : ℝ) ^ ((1 : ℝ) / 3)⌋₊ := by exact_mod_cast hcard
  exact hcast.trans (by
    exact_mod_cast Nat.floor_le
      (Real.rpow_nonneg (Nat.cast_nonneg x) ((1 : ℝ) / 3)))

theorem middlePrimes_card_isBigO_rpow :
    (fun x : ℕ => ((middlePrimes x).card : ℝ)) =O[atTop]
      (fun x : ℕ => (x : ℝ) ^ ((1 : ℝ) / 3)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [one_mul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ((middlePrimes x).card : ℝ)),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact middlePrimes_card_cast_le_rpow hx

theorem nonprimeMangoldtPrefix_isBigO_sqrt :
    nonprimeMangoldtPrefix =O[atTop]
      (fun x : ℕ => Real.sqrt (x : ℝ)) := by
  have h := Chebyshev.isBigO_psi_sub_theta_sqrt.comp_tendsto
    (tendsto_natCast_atTop_atTop :
      Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop)
  refine h.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with x
  simpa [Function.comp_def, Pi.sub_apply] using
    (nonprimeMangoldtPrefix_eq x).symm

theorem rpow_five_six_isLittleO_div_log :
    (fun x : ℕ => (x : ℝ) ^ ((5 : ℝ) / 6)) =o[atTop]
      (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ)) := by
  have hne : ∀ᶠ x : ℝ in atTop,
      x / Real.log x = 0 → x ^ ((5 : ℝ) / 6) = 0 := by
    filter_upwards [eventually_gt_atTop 1] with x hx hzero
    exact absurd hzero (div_ne_zero (by linarith) (Real.log_pos hx).ne')
  have hreal : (fun x : ℝ => x ^ ((5 : ℝ) / 6)) =o[atTop]
      (fun x : ℝ => x / Real.log x) := by
    rw [Asymptotics.isLittleO_iff_tendsto' hne]
    have hquot :
        (fun x : ℝ => x ^ ((5 : ℝ) / 6) / (x / Real.log x)) =ᶠ[atTop]
          (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 6)) := by
      filter_upwards [eventually_gt_atTop 1] with x hx
      have hx0 : 0 < x := by linarith
      have hpow : x ^ ((5 : ℝ) / 6) * x ^ ((1 : ℝ) / 6) = x := by
        rw [← Real.rpow_add hx0]
        norm_num
      calc
        x ^ ((5 : ℝ) / 6) / (x / Real.log x) =
            x ^ ((5 : ℝ) / 6) * Real.log x / x :=
          div_div_eq_mul_div _ _ _
        _ = x ^ ((5 : ℝ) / 6) * Real.log x /
            (x ^ ((5 : ℝ) / 6) * x ^ ((1 : ℝ) / 6)) := by rw [hpow]
        _ = Real.log x / x ^ ((1 : ℝ) / 6) := by
          field_simp [Real.rpow_pos_of_pos hx0 ((5 : ℝ) / 6) |>.ne',
            Real.rpow_pos_of_pos hx0 ((1 : ℝ) / 6) |>.ne']
    exact Tendsto.congr' hquot.symm
      (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 6)
        (by norm_num)).tendsto_div_nhds_zero
  exact hreal.natCast_atTop

theorem middlePrime_nonprimeError_isLittleO :
    (fun x : ℕ => ((middlePrimes x).card : ℝ) * nonprimeMangoldtPrefix x)
      =o[atTop] (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ)) := by
  have hprod :
      (fun x : ℕ => ((middlePrimes x).card : ℝ) * nonprimeMangoldtPrefix x)
        =O[atTop]
          (fun x : ℕ => (x : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (x : ℝ)) := by
    simpa only [Pi.mul_apply] using
      middlePrimes_card_isBigO_rpow.mul nonprimeMangoldtPrefix_isBigO_sqrt
  have heq :
      (fun x : ℕ => (x : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (x : ℝ)) =ᶠ[atTop]
        (fun x : ℕ => (x : ℝ) ^ ((5 : ℝ) / 6)) := by
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : (0 : ℝ) < x := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
    norm_num
  exact (hprod.congr' Filter.EventuallyEq.rfl heq).trans_isLittleO
    rpow_five_six_isLittleO_div_log

/-- Formula (7), with all prime-power and endpoint remainders absorbed. -/
theorem eventually_A₂Sum_upper (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop, A₂Sum x ≤ (L₂ + δ) * mainScale x := by
  have hrem := (intervalRemainderSum_isLittleO 1 (by norm_num)).bound
    (show 0 < δ * twinConst by exact mul_pos hδ twinConst_pos)
  have hnon := middlePrime_nonprimeError_isLittleO.bound
    (show 0 < δ * twinConst by exact mul_pos hδ twinConst_pos)
  filter_upwards [eventually_childRosserMain_upper (δ / 2) (by positivity),
      eventually_primeIntervalSum_le_childRosserMain_add_remainder,
      hrem, hnon, eventually_ge_atTop 5]
    with x hmain hfinite hrem hnon hx
  have hlog : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hnorm : ‖(x : ℝ) / Real.log (x : ℝ) ^ (1 : ℝ)‖ =
      (x : ℝ) / Real.log (x : ℝ) := by
    rw [Real.rpow_one, Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) hlog)]
  rw [hnorm] at hrem
  rw [Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun d _ => intervalRemainderMajorant_nonneg x d)] at hrem
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity) (nonprimeMangoldtPrefix_nonneg x))] at hnon
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) hlog)] at hnon
  have herr :
      (∑ d ∈ Icc 1 (sieveLevel x), intervalRemainderMajorant x d) +
          ((middlePrimes x).card : ℝ) * nonprimeMangoldtPrefix x ≤
        (δ / 2) * mainScale x := by
    calc
      _ ≤ δ * twinConst * ((x : ℝ) / Real.log x) +
          δ * twinConst * ((x : ℝ) / Real.log x) := add_le_add hrem hnon
      _ = (δ / 2) * mainScale x := by unfold mainScale; ring
  have hA₂ := A₂Sum_le_primeIntervalSum_add_nonprime hx
  calc
    A₂Sum x ≤
        (∑ q ∈ middlePrimes x,
          LinearSieve.primeShiftIntervalSiftedSumAt 2 (lowerEndpoint x)
            (upperEndpoint x) q (smallPrimes x)) +
          ((middlePrimes x).card : ℝ) * nonprimeMangoldtPrefix x := hA₂
    _ ≤ childRosserMain x +
        (∑ d ∈ Icc 1 (sieveLevel x), intervalRemainderMajorant x d) +
          ((middlePrimes x).card : ℝ) * nonprimeMangoldtPrefix x :=
      add_le_add hfinite le_rfl
    _ = childRosserMain x +
        ((∑ d ∈ Icc 1 (sieveLevel x), intervalRemainderMajorant x d) +
          ((middlePrimes x).card : ℝ) * nonprimeMangoldtPrefix x) := by ring
    _ ≤ (L₂ + δ / 2) * mainScale x + (δ / 2) * mainScale x :=
      add_le_add hmain herr
    _ = (L₂ + δ) * mainScale x := by ring

end Chen.DyadicInterval
