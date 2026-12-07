import Submission.ChenTheorem.DyadicInterval.SwitchedDistributionAssembly
import Submission.ChenTheorem.Lemma9.LinearSieve.CalibratedRosserBounds
import Submission.ChenTheorem.Lemma9.LinearSieve.ShiftedSieveNormalization

set_option maxRecDepth 4000

set_option autoImplicit false

open Filter Real Finset
open scoped Classical Topology

namespace Chen.DyadicInterval

/-!
# The upper sieve for the switched interval triples

We sieve the translated variable `n = m - 2`.  The sequence weight at `n`
is the multiplicity of unordered representations of `n + 2`; its exact
remainder is the sum of the two errors controlled by the switched-
distribution theorem.
-/

/-- Exponent `alpha / (1 + kappa)` for `alpha = 4999/10000` and
`kappa = 1/10`. -/
noncomputable def tripleSieveExponent : ℝ := (4999 : ℝ) / 11000

/-- The upper-sieve prime cutoff. -/
noncomputable def tripleSieveBound (x : ℕ) : ℕ :=
  LinearSieve.powerSieveCutoff tripleSieveExponent x

/-- The exclusive cutoff passed to the Rosser polynomial. -/
noncomputable def tripleSieveCutoff (x : ℕ) : ℕ :=
  tripleSieveBound x + 1

/-- All odd primes at most the upper-sieve cutoff. -/
noncomputable def tripleSievePrimes (x : ℕ) : Finset ℕ :=
  LinearSieve.oddPrimesLE (tripleSieveBound x)

/-- Their squarefree product. -/
noncomputable def tripleSievePrimeProduct (x : ℕ) : ℕ :=
  ∏ p ∈ tripleSievePrimes x, p

theorem tripleSieveExponent_pos : 0 < tripleSieveExponent := by
  norm_num [tripleSieveExponent]

theorem tripleSieveBound_tendsto : Tendsto tripleSieveBound atTop atTop := by
  exact LinearSieve.powerSieveCutoff_tendsto tripleSieveExponent
    tripleSieveExponent_pos

theorem mem_tripleSievePrimes_prime {x p : ℕ}
    (hp : p ∈ tripleSievePrimes x) : p.Prime :=
  LinearSieve.oddPrimesLE_prime hp

theorem mem_tripleSievePrimes_odd {x p : ℕ}
    (hp : p ∈ tripleSievePrimes x) : 2 < p :=
  (Finset.mem_filter.mp hp).2

theorem mem_tripleSievePrimes_lt {x p : ℕ}
    (hp : p ∈ tripleSievePrimes x) : p < tripleSieveCutoff x := by
  have hpLe := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1
  unfold tripleSieveCutoff
  omega

/-- The unordered representation weight on the translated interval. -/
noncomputable def unorderedIntervalWeight (x n : ℕ) : ℝ :=
  unorderedTripleMultiplicity x (n + 2)

theorem unorderedIntervalWeight_nonneg (x n : ℕ) :
    0 ≤ unorderedIntervalWeight x n := by
  unfold unorderedIntervalWeight
  exact_mod_cast Nat.zero_le (unorderedTripleMultiplicity x (n + 2))

/-- A finite upper-sieve problem for the translated unordered sequence. -/
noncomputable def unorderedIntervalSieve (x : ℕ) : BoundingSieve where
  support := Icc (lowerEndpoint x) (upperEndpoint x)
  prodPrimes := tripleSievePrimeProduct x
  prodPrimes_squarefree := LinearSieve.squarefree_prod_primes
    (tripleSievePrimes x) (fun _ hp => mem_tripleSievePrimes_prime hp)
  weights := unorderedIntervalWeight x
  weights_nonneg := unorderedIntervalWeight_nonneg x
  totalMass := unorderedFactorMass x
  nu := LinearSieve.primeDensity
  nu_mult := LinearSieve.primeDensity_multiplicative
  nu_pos_of_prime := by
    intro p hp _
    simp only [LinearSieve.primeDensity_apply, inv_pos]
    exact_mod_cast Nat.totient_pos.mpr hp.pos
  nu_lt_one_of_prime := by
    intro p hp hd
    obtain ⟨q, hq, hpq⟩ :=
      (hp.prime.dvd_finsetProd_iff id).mp hd
    have heq : p = q :=
      (Nat.prime_dvd_prime_iff_eq hp
        (mem_tripleSievePrimes_prime hq)).mp hpq
    subst q
    simp only [LinearSieve.primeDensity_apply, Nat.totient_prime hp]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast (show 1 < p - 1 by
      have := mem_tripleSievePrimes_odd hq
      omega)

/-- Translation by two identifies the unordered factor mass with the
weights on the original `n` interval. -/
theorem unorderedFactorMass_eq_interval {x : ℕ} (hx : 2 ≤ x) :
    unorderedFactorMass x =
      ∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
        unorderedIntervalWeight x n := by
  rw [unorderedFactorMass_eq]
  unfold unorderedIntervalWeight tripleSupport lowerTripleEndpoint
  symm
  refine Finset.sum_bij (fun n _ => n + 2) ?_ ?_ ?_ ?_
  · intro n hn
    have hnData := Finset.mem_Icc.mp hn
    apply Finset.mem_Icc.mpr
    constructor
    · omega
    · calc
        n + 2 ≤ upperEndpoint x + 2 :=
          Nat.add_le_add_right hnData.2 2
        _ = x := upperEndpoint_add_two hx
  · intro a ha b hb hab
    omega
  · intro m hm
    have hmData := Finset.mem_Icc.mp hm
    refine ⟨m - 2, ?_, ?_⟩
    · apply Finset.mem_Icc.mpr
      constructor
      · omega
      · unfold upperEndpoint
        omega
    · omega
  · intro n hn
    rfl

theorem unorderedIntervalSieve_multSum {x d : ℕ}
    (hx : 2 ≤ x) :
    (unorderedIntervalSieve x).multSum d =
      unorderedFactorResidueMass x d := by
  rw [unorderedFactorResidueMass_eq]
  change (∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
      if d ∣ n then unorderedIntervalWeight x n else 0) = _
  unfold unorderedIntervalWeight tripleSupport lowerTripleEndpoint
  refine Finset.sum_bij (fun n _ => n + 2) ?_ ?_ ?_ ?_
  · intro n hn
    have hnData := Finset.mem_Icc.mp hn
    apply Finset.mem_Icc.mpr
    constructor
    · omega
    · calc
        n + 2 ≤ upperEndpoint x + 2 :=
          Nat.add_le_add_right hnData.2 2
        _ = x := upperEndpoint_add_two hx
  · intro a ha b hb hab
    omega
  · intro m hm
    have hmData := Finset.mem_Icc.mp hm
    refine ⟨m - 2, ?_, ?_⟩
    · apply Finset.mem_Icc.mpr
      constructor
      · omega
      · unfold upperEndpoint
        omega
    · omega
  · intro n hn
    have hmod : d ∣ n ↔ n + 2 ≡ 2 [MOD d] := by
      constructor
      · intro hdn
        exact ((Nat.modEq_iff_dvd' (by omega : 2 ≤ n + 2)).2
          (by simpa only [Nat.add_sub_cancel] using hdn)).symm
      · intro hmod
        have hd := (Nat.modEq_iff_dvd' (by omega : 2 ≤ n + 2)).1 hmod.symm
        simpa only [Nat.add_sub_cancel] using hd
    simp only [hmod]

/-- Exact remainder decomposition into the two switched-distribution
errors. -/
theorem unorderedIntervalSieve_rem {x d : ℕ}
    (hx : 2 ≤ x) :
    (unorderedIntervalSieve x).rem d =
      unorderedFactorRemainder x d +
        (unorderedFactorCoprimeMass x d - unorderedFactorMass x) /
          (Nat.totient d : ℝ) := by
  rw [BoundingSieve.rem, unorderedIntervalSieve_multSum hx]
  unfold unorderedFactorRemainder
  simp only [unorderedIntervalSieve, LinearSieve.primeDensity_apply,
    div_eq_mul_inv]
  ring

/-- The exact unweighted sifted mass. -/
noncomputable def unorderedSiftedMass (x : ℕ) : ℝ :=
  ∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
    if (tripleSievePrimeProduct x).Coprime n then
      unorderedIntervalWeight x n
    else 0

theorem unorderedIntervalSieve_siftedSum (x : ℕ) :
    (unorderedIntervalSieve x).siftedSum = unorderedSiftedMass x := by
  rfl

theorem tripleSievePrimeProduct_odd (x : ℕ) :
    Odd (tripleSievePrimeProduct x) := by
  rw [← Nat.not_even_iff_odd]
  intro heven
  have htwoDvd : 2 ∣ tripleSievePrimeProduct x :=
    even_iff_two_dvd.mp heven
  unfold tripleSievePrimeProduct at htwoDvd
  obtain ⟨p, hp, htwoP⟩ :=
    (Nat.prime_two.prime.dvd_finsetProd_iff id).mp htwoDvd
  have hpPrime := mem_tripleSievePrimes_prime hp
  have hpEq : 2 = p :=
    (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpPrime).mp htwoP
  have hpOdd := mem_tripleSievePrimes_odd hp
  omega

theorem unorderedFactorCoprimeMass_le (x d : ℕ) :
    unorderedFactorCoprimeMass x d ≤ unorderedFactorMass x := by
  rw [unorderedFactorMass_eq, unorderedFactorCoprimeMass_eq]
  apply Finset.sum_le_sum
  intro m hm
  split_ifs
  · exact le_rfl
  · positivity

/-- Pointwise majorant for the exact upper-sieve remainder. -/
noncomputable def unorderedSieveRemainderMajorant (x d : ℕ) : ℝ :=
  |unorderedFactorRemainder x d| +
    (unorderedFactorMass x - unorderedFactorCoprimeMass x d) /
      (Nat.totient d : ℝ)

theorem unorderedSieveRemainderMajorant_nonneg (x d : ℕ) :
    0 ≤ unorderedSieveRemainderMajorant x d := by
  unfold unorderedSieveRemainderMajorant
  exact add_nonneg (abs_nonneg _)
    (div_nonneg (sub_nonneg.mpr (unorderedFactorCoprimeMass_le x d))
      (Nat.cast_nonneg _))

theorem abs_unorderedIntervalSieve_rem_le {x d : ℕ}
    (hx : 2 ≤ x) (hd : 0 < d) :
    |(unorderedIntervalSieve x).rem d| ≤
      unorderedSieveRemainderMajorant x d := by
  rw [unorderedIntervalSieve_rem hx]
  have hdiff : unorderedFactorCoprimeMass x d - unorderedFactorMass x ≤ 0 :=
    sub_nonpos.mpr (unorderedFactorCoprimeMass_le x d)
  have htot : (0 : ℝ) < Nat.totient d := by
    exact_mod_cast Nat.totient_pos.mpr hd
  calc
    |unorderedFactorRemainder x d +
        (unorderedFactorCoprimeMass x d - unorderedFactorMass x) /
          (Nat.totient d : ℝ)| ≤
        |unorderedFactorRemainder x d| +
          |(unorderedFactorCoprimeMass x d - unorderedFactorMass x) /
            (Nat.totient d : ℝ)| := abs_add_le _ _
    _ = unorderedSieveRemainderMajorant x d := by
      unfold unorderedSieveRemainderMajorant
      rw [abs_div, abs_of_nonpos hdiff, abs_of_pos htot]
      ring

/-- Total switched error available to the upper sieve. -/
noncomputable def unorderedSieveRemainderSum (x : ℕ) : ℝ :=
  ∑ d ∈ tripleDistributionModuli x,
    unorderedSieveRemainderMajorant x d

theorem unorderedSieveRemainderSum_eq (x : ℕ) :
    unorderedSieveRemainderSum x =
      (∑ d ∈ tripleDistributionModuli x,
        |unorderedFactorRemainder x d|) +
      unorderedFactorCoprimalityDefect x := by
  unfold unorderedSieveRemainderSum unorderedSieveRemainderMajorant
    unorderedFactorCoprimalityDefect
  rw [Finset.sum_add_distrib]

theorem unorderedSieveRemainderSum_nonneg (x : ℕ) :
    0 ≤ unorderedSieveRemainderSum x := by
  unfold unorderedSieveRemainderSum
  exact Finset.sum_nonneg fun d _ =>
    unorderedSieveRemainderMajorant_nonneg x d

/-- Both assertions of the switched-distribution theorem give arbitrary
logarithmic saving for the combined upper-sieve error. -/
theorem eventually_unorderedSieveRemainderSum_le (A : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      unorderedSieveRemainderSum x ≤
        2 * ((x : ℝ) / Real.log (x : ℝ) ^ A) := by
  filter_upwards [eventually_sum_abs_unorderedFactorRemainder_le A,
    eventually_unorderedFactorCoprimalityDefect_le A] with x hfirst hsecond
  rw [unorderedSieveRemainderSum_eq]
  linarith

private theorem rosser_divisor_mem_distribution
    {x d : ℕ} (hxLevel : 2 ≤ sieveLevel x)
    (hd : d ∈ (tripleSievePrimeProduct x).divisors)
    (hcoeff : LinearSieve.rosserCoefficient (tripleSievePrimes x)
      (tripleSieveCutoff x) true (sieveLevel x) d ≠ 0) :
    d ∈ tripleDistributionModuli x := by
  have hdPos : 0 < d := Nat.pos_of_mem_divisors hd
  have hdDvd : d ∣ tripleSievePrimeProduct x := (Nat.mem_divisors.mp hd).1
  have hdOdd : Odd d := (tripleSievePrimeProduct_odd x).of_dvd_nat hdDvd
  have hdSq : Squarefree d :=
    (unorderedIntervalSieve x).squarefree_of_mem_divisors_prodPrimes hd
  have hdLt : d < sieveLevel x := by
    by_contra hnot
    have hlevelReal : (sieveLevel x : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast Nat.le_of_not_gt hnot
    exact hcoeff (LinearSieve.rosserCoefficient_eq_zero_of_level
      (tripleSievePrimes x) (fun _ hp => mem_tripleSievePrimes_prime hp)
      (tripleSieveCutoff x) true (sieveLevel x)
      (by exact_mod_cast hxLevel) d hlevelReal)
  unfold tripleDistributionModuli
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hdPos, hdLt⟩, hdOdd, hdSq⟩

/-- The strict support of the Rosser coefficient embeds its complete error
sum into the two switched-distribution sums. -/
theorem unorderedIntervalSieve_upperErrSum_le {x : ℕ}
    (hx : 2 ≤ x) (hxLevel : 2 ≤ sieveLevel x) :
    (unorderedIntervalSieve x).errSum
        (LinearSieve.rosserCoefficient (tripleSievePrimes x)
          (tripleSieveCutoff x) true (sieveLevel x)) ≤
      unorderedSieveRemainderSum x := by
  let μ := LinearSieve.rosserCoefficient (tripleSievePrimes x)
    (tripleSieveCutoff x) true (sieveLevel x)
  let S := (tripleSievePrimeProduct x).divisors.filter fun d =>
    d ∈ tripleDistributionModuli x
  have hrestrict :
      (unorderedIntervalSieve x).errSum μ =
        ∑ d ∈ S, |μ d| * |(unorderedIntervalSieve x).rem d| := by
    unfold BoundingSieve.errSum
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnot
    have hdNot : d ∉ tripleDistributionModuli x := by
      intro hdMem
      exact hnot (Finset.mem_filter.mpr ⟨hd, hdMem⟩)
    have hμ : μ d = 0 := by
      by_contra hμ
      exact hdNot (rosser_divisor_mem_distribution hxLevel hd hμ)
    rw [hμ, abs_zero, zero_mul]
  rw [hrestrict]
  calc
    (∑ d ∈ S, |μ d| * |(unorderedIntervalSieve x).rem d|) ≤
        ∑ d ∈ S, unorderedSieveRemainderMajorant x d := by
      apply Finset.sum_le_sum
      intro d hd
      have hdDiv := (Finset.mem_filter.mp hd).1
      have hdPos := Nat.pos_of_mem_divisors hdDiv
      calc
        |μ d| * |(unorderedIntervalSieve x).rem d| ≤
            1 * |(unorderedIntervalSieve x).rem d| :=
          mul_le_mul_of_nonneg_right
            (LinearSieve.abs_rosserCoefficient_le_one
              (tripleSievePrimes x) (tripleSieveCutoff x) true
              (sieveLevel x) d)
            (abs_nonneg _)
        _ ≤ unorderedSieveRemainderMajorant x d := by
          simpa using abs_unorderedIntervalSieve_rem_le hx hdPos
    _ ≤ ∑ d ∈ tripleDistributionModuli x,
        unorderedSieveRemainderMajorant x d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact (Finset.mem_filter.mp hd).2
      · intro d hd hnot
        exact unorderedSieveRemainderMajorant_nonneg x d
    _ = unorderedSieveRemainderSum x := rfl

/-- Finite upper Rosser bound for the unordered interval sequence. -/
theorem unorderedSiftedMass_rosser_upper {x : ℕ}
    (hx : 2 ≤ x) (hxLevel : 2 ≤ sieveLevel x) :
    unorderedSiftedMass x ≤
      unorderedFactorMass x *
        LinearSieve.rosserEval (tripleSievePrimes x)
          LinearSieve.primeDensity (tripleSieveCutoff x) true
          (sieveLevel x) +
      unorderedSieveRemainderSum x := by
  have hfinite := (LinearSieve.rosser_sieve_bounds
    (unorderedIntervalSieve x) (tripleSievePrimes x)
    (fun _ hp => mem_tripleSievePrimes_prime hp) rfl
    (tripleSieveCutoff x) (fun _ hp => mem_tripleSievePrimes_lt hp)
    (sieveLevel x)).2
  rw [unorderedIntervalSieve_siftedSum] at hfinite
  exact hfinite.trans (add_le_add le_rfl
    (unorderedIntervalSieve_upperErrSum_le hx hxLevel))

theorem tripleSieveParameter_tendsto :
    Tendsto (fun x : ℕ =>
      LinearSieve.sieveParameter (sieveLevel x)
        (tripleSieveCutoff x)) atTop (𝓝 ((11 : ℝ) / 10)) := by
  have h := sieveParameter_power_cutoffs_tendsto
    levelExponent tripleSieveExponent
    (by unfold levelExponent; norm_num) tripleSieveExponent_pos
  have hratio : levelExponent / tripleSieveExponent = (11 : ℝ) / 10 := by
    unfold levelExponent tripleSieveExponent
    norm_num
  rw [hratio] at h
  simpa only [sieveLevel, tripleSieveCutoff, tripleSieveBound,
    Nat.cast_add, Nat.cast_one, levelExponent_eq] using h

theorem tripleSieve_sieveProduct_eq (x : ℕ) :
    LinearSieve.sieveProduct (tripleSievePrimes x)
        LinearSieve.primeDensity (tripleSieveCutoff x) =
      LinearSieve.primeSieveProduct 2 (tripleSieveBound x) := by
  rw [LinearSieve.sieveProduct_eq_prod _ _ _
    (fun _ hp => mem_tripleSievePrimes_lt hp)]
  unfold LinearSieve.primeSieveProduct tripleSievePrimes
  rw [Finset.filter_eq_self.mpr]
  intro p hp hpDvd
  have hpGt : 2 < p := (Finset.mem_filter.mp hp).2
  have hpLe : p ≤ 2 := Nat.le_of_dvd (by norm_num) hpDvd
  omega

/-- The density product at the upper-sieve cutoff has the fixed-shift
normalization needed for the coefficient `4/alpha`. -/
theorem tripleSieve_sieveProduct_normalization :
    Tendsto (fun x : ℕ =>
      LinearSieve.sieveProduct (tripleSievePrimes x)
          LinearSieve.primeDensity (tripleSieveCutoff x) *
        Real.log (x : ℝ) / twinConst) atTop
      (𝓝 (2 * Real.exp (-Real.eulerMascheroniConstant) /
        tripleSieveExponent)) := by
  have h := LinearSieve.primeSieveProduct_fixed_power_normalized_tendsto
    2 (by norm_num) tripleSieveExponent tripleSieveExponent_pos
  rw [chenConst_two] at h
  apply h.congr'
  filter_upwards with x
  rw [tripleSieve_sieveProduct_eq]
  unfold tripleSieveBound
  ring

private theorem tripleRosser_limit_identity :
    (2 * Real.exp (-Real.eulerMascheroniConstant) /
        tripleSieveExponent) *
      (2 * Real.exp Real.eulerMascheroniConstant / ((11 : ℝ) / 10)) =
        4 / levelExponent := by
  have hexp : Real.exp (-Real.eulerMascheroniConstant) *
      Real.exp Real.eulerMascheroniConstant = 1 := by
    rw [← Real.exp_add]
    simp
  unfold tripleSieveExponent levelExponent
  field_simp
  nlinarith

/-- The evaluated upper Rosser polynomial, with no recursive polynomial
left in the exported estimate. -/
theorem eventually_tripleRosser_normalized_upper
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop,
      LinearSieve.rosserEval (tripleSievePrimes x)
          LinearSieve.primeDensity (tripleSieveCutoff x) true
          (sieveLevel x) * Real.log (x : ℝ) / twinConst ≤
        4 / levelExponent + δ := by
  let V₀ : ℝ := 2 * Real.exp (-Real.eulerMascheroniConstant) /
    tripleSieveExponent
  have hV₀ : 0 < V₀ := by
    dsimp only [V₀]
    unfold tripleSieveExponent
    positivity
  let η : ℝ := δ / (2 * V₀)
  have hη : 0 < η := by
    dsimp only [η]
    positivity
  have hcal := LinearSieve.eventually_rosser_upper_polynomial_calibrated
    (21 / 20) (6 / 5) η (by norm_num) (by norm_num) (by norm_num) hη
  have hlevelTop : Tendsto (fun x : ℕ => (sieveLevel x : ℝ)) atTop atTop := by
    unfold sieveLevel
    exact tendsto_natCast_atTop_atTop.comp
      (LinearSieve.powerSieveCutoff_tendsto levelExponent
        (by unfold levelExponent; norm_num))
  have hcal' := hlevelTop.eventually hcal
  have hcut := tripleSieveBound_tendsto.eventually (eventually_ge_atTop 2)
  have hparam := tripleSieveParameter_tendsto.eventually
    (Ioo_mem_nhds (show (21 / 20 : ℝ) < 11 / 10 by norm_num)
      (show (11 / 10 : ℝ) < 6 / 5 by norm_num))
  have hV := tripleSieve_sieveProduct_normalization
  have hF : Tendsto (fun x : ℕ =>
      2 * Real.exp Real.eulerMascheroniConstant /
          LinearSieve.sieveParameter (sieveLevel x)
            (tripleSieveCutoff x) + η) atTop
      (𝓝 (2 * Real.exp Real.eulerMascheroniConstant / ((11 : ℝ) / 10) + η)) := by
    exact ((tendsto_const_nhds.div tripleSieveParameter_tendsto
      (by norm_num : (11 : ℝ) / 10 ≠ 0)).add_const η)
  have hEnvelope := hV.mul hF
  have hEnvelopeLimit :
      V₀ * (2 * Real.exp Real.eulerMascheroniConstant / ((11 : ℝ) / 10) + η) =
        4 / levelExponent + δ / 2 := by
    have hmain : V₀ *
        (2 * Real.exp Real.eulerMascheroniConstant / ((11 : ℝ) / 10)) =
          4 / levelExponent := by
      exact tripleRosser_limit_identity
    dsimp only [η]
    rw [mul_add, hmain]
    field_simp [hV₀.ne']
  rw [hEnvelopeLimit] at hEnvelope
  have hEnvelopeBound := hEnvelope.eventually
    (Iio_mem_nhds (show 4 / levelExponent + δ / 2 <
      4 / levelExponent + δ by linarith))
  filter_upwards [hcal', hcut, hparam, hEnvelopeBound,
      eventually_gt_atTop 1] with x hcal hcut hparam hEnvelope hx
  have hparamClosed :
      LinearSieve.sieveParameter (sieveLevel x)
          ((tripleSieveBound x : ℝ) + 1) ∈ Set.Icc (21 / 20 : ℝ) (6 / 5) := by
    constructor
    · convert hparam.1.le using 1
      simp only [tripleSieveCutoff, Nat.cast_add, Nat.cast_one]
    · convert hparam.2.le using 1
      simp only [tripleSieveCutoff, Nat.cast_add, Nat.cast_one]
  have hpoly := hcal (tripleSieveBound x) hcut hparamClosed.1
    hparamClosed.2 (tripleSievePrimes x)
    (fun _ hp => mem_tripleSievePrimes_prime hp)
    (fun _ hp => mem_tripleSievePrimes_odd hp)
  have hlog : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast hx)
  have hfactor : 0 ≤ Real.log (x : ℝ) / twinConst :=
    div_nonneg hlog.le twinConst_pos.le
  have hmul := mul_le_mul_of_nonneg_right hpoly hfactor
  calc
    LinearSieve.rosserEval (tripleSievePrimes x)
          LinearSieve.primeDensity (tripleSieveCutoff x) true
          (sieveLevel x) * Real.log (x : ℝ) / twinConst ≤
        (LinearSieve.sieveProduct (tripleSievePrimes x)
            LinearSieve.primeDensity (tripleSieveCutoff x) *
          (2 * Real.exp Real.eulerMascheroniConstant /
              LinearSieve.sieveParameter (sieveLevel x)
                (tripleSieveCutoff x) + η)) *
          (Real.log (x : ℝ) / twinConst) := by
      simpa only [tripleSieveCutoff, Nat.cast_add, Nat.cast_one,
        div_eq_mul_inv, mul_assoc] using hmul
    _ = (LinearSieve.sieveProduct (tripleSievePrimes x)
          LinearSieve.primeDensity (tripleSieveCutoff x) *
            Real.log (x : ℝ) / twinConst) *
          (2 * Real.exp Real.eulerMascheroniConstant /
              LinearSieve.sieveParameter (sieveLevel x)
                (tripleSieveCutoff x) + η) := by ring
    _ ≤ 4 / levelExponent + δ := hEnvelope.le

theorem unorderedFactorMass_nonneg (x : ℕ) :
    0 ≤ unorderedFactorMass x := by
  unfold unorderedFactorMass
  positivity

/-- Formula (11), in an epsilon form that keeps the switched error
separate and is ready for multiplication by `log x`. -/
theorem eventually_unorderedSiftedMass_upper
    (δ : ℝ) (hδ : 0 < δ) (A : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      unorderedSiftedMass x ≤
        unorderedFactorMass x *
          ((4 / levelExponent + δ) * twinConst /
            Real.log (x : ℝ)) +
        2 * ((x : ℝ) / Real.log (x : ℝ) ^ A) := by
  have hlevel :=
    (LinearSieve.powerSieveCutoff_tendsto levelExponent
      (by unfold levelExponent; norm_num)).eventually (eventually_ge_atTop 2)
  filter_upwards [eventually_tripleRosser_normalized_upper δ hδ,
      eventually_unorderedSieveRemainderSum_le A, hlevel,
      eventually_gt_atTop 1] with x hrosser herr hlevel hx
  have hlog : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast hx)
  have hR :
      LinearSieve.rosserEval (tripleSievePrimes x)
          LinearSieve.primeDensity (tripleSieveCutoff x) true
          (sieveLevel x) ≤
        (4 / levelExponent + δ) * twinConst /
          Real.log (x : ℝ) := by
    calc
      LinearSieve.rosserEval (tripleSievePrimes x)
            LinearSieve.primeDensity (tripleSieveCutoff x) true
            (sieveLevel x) =
          (LinearSieve.rosserEval (tripleSievePrimes x)
              LinearSieve.primeDensity (tripleSieveCutoff x) true
              (sieveLevel x) * Real.log (x : ℝ) / twinConst) *
            (twinConst / Real.log (x : ℝ)) := by
        field_simp [hlog.ne', twinConst_pos.ne']
      _ ≤ (4 / levelExponent + δ) *
            (twinConst / Real.log (x : ℝ)) :=
        mul_le_mul_of_nonneg_right hrosser
          (div_nonneg twinConst_pos.le hlog.le)
      _ = (4 / levelExponent + δ) * twinConst /
            Real.log (x : ℝ) := by ring
  have hfinite := unorderedSiftedMass_rosser_upper
    (x := x) (by omega) hlevel
  exact hfinite.trans (add_le_add
    (mul_le_mul_of_nonneg_left hR (unorderedFactorMass_nonneg x)) herr)

theorem tripleSieveBound_div_self_tendsto_zero :
    Tendsto (fun x : ℕ => (tripleSieveBound x : ℝ) / (x : ℝ))
      atTop (𝓝 0) := by
  have hfloor := LinearSieve.powerSieveCutoff_div_rpow_tendsto
    tripleSieveExponent tripleSieveExponent_pos
  have hgap : 0 < 1 - tripleSieveExponent := by
    unfold tripleSieveExponent
    norm_num
  have hsmallReal := tendsto_rpow_neg_atTop hgap
  have hsmall : Tendsto (fun x : ℕ =>
      (x : ℝ) ^ (-(1 - tripleSieveExponent))) atTop (𝓝 0) :=
    hsmallReal.comp tendsto_natCast_atTop_atTop
  have hmul := hfloor.mul hsmall
  simp only [mul_zero] at hmul
  apply hmul.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hxPos : (0 : ℝ) < x := by exact_mod_cast hx
  unfold tripleSieveBound
  rw [show -(1 - tripleSieveExponent) = tripleSieveExponent - 1 by ring]
  have hpow : (x : ℝ) ^ (tripleSieveExponent - 1) =
      (x : ℝ) ^ tripleSieveExponent / (x : ℝ) := by
    rw [Real.rpow_sub hxPos, Real.rpow_one]
  rw [hpow]
  field_simp [hxPos.ne',
    (Real.rpow_pos_of_pos hxPos tripleSieveExponent).ne']

/-- Eventually the sifting primes are all below every index in the dyadic
interval. -/
theorem eventually_tripleSieveBound_lt_lowerEndpoint :
    ∀ᶠ x : ℕ in atTop, tripleSieveBound x < lowerEndpoint x := by
  have hratio := tripleSieveBound_div_self_tendsto_zero.eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num))
  filter_upwards [hratio, eventually_ge_atTop 2] with x hratio hx
  have hxPos : (0 : ℝ) < x := by positivity
  have hthreeReal : 3 * (tripleSieveBound x : ℝ) < (x : ℝ) := by
    have := (div_lt_iff₀ hxPos).mp hratio
    nlinarith
  have hthree : 3 * tripleSieveBound x < x := by
    exact_mod_cast hthreeReal
  unfold lowerEndpoint
  omega

theorem tripleSievePrimeProduct_coprime_prime
    {x n : ℕ} (hn : n.Prime) (hbound : tripleSieveBound x < n) :
    (tripleSievePrimeProduct x).Coprime n := by
  apply Nat.Coprime.symm
  rw [hn.coprime_iff_not_dvd]
  intro hnDvd
  unfold tripleSievePrimeProduct at hnDvd
  obtain ⟨p, hp, hnp⟩ :=
    (hn.prime.dvd_finsetProd_iff id).mp hnDvd
  have hpPrime := mem_tripleSievePrimes_prime hp
  have hEq : n = p :=
    (Nat.prime_dvd_prime_iff_eq hn hpPrime).mp hnp
  have hpLe := (Nat.mem_primesLE.mp
    (Finset.mem_filter.mp hp).1).1
  omega

/-- The fixed constant in the explicit `n^(1/24)` divisor bound. -/
noncomputable def divisorSubpowerConstant : ℝ :=
  (1 + 24 / Real.log 2) ^ (16777216 : ℝ)

theorem divisorSubpowerConstant_pos : 0 < divisorSubpowerConstant := by
  unfold divisorSubpowerConstant
  positivity

/-- A pointwise subpower bound for the unordered triple multiplicity. -/
theorem unorderedTripleMultiplicity_cast_le_rpow
    {x m : ℕ} (hmPos : 0 < m) (hmx : m ≤ x) :
    (unorderedTripleMultiplicity x m : ℝ) ≤
      2 * divisorSubpowerConstant ^ 2 *
        (x : ℝ) ^ ((1 : ℝ) / 12) := by
  have hunordered :
      (unorderedTripleMultiplicity x m : ℝ) ≤
        2 * (tripleMultiplicity x m : ℝ) := by
    exact_mod_cast unorderedTripleMultiplicity_le_two_mul x m
  have htriple :
      (tripleMultiplicity x m : ℝ) ≤
        (m.divisorsAntidiagonal.card : ℝ) ^ 2 := by
    exact_mod_cast tripleMultiplicity_le_divisor_square x m
  have hcard :
      (m.divisorsAntidiagonal.card : ℝ) ≤
        divisorSubpowerConstant * (m : ℝ) ^ ((1 : ℝ) / 24) := by
    rw [Chen.lemma6_card_divisorsAntidiagonal]
    exact Chen.card_divisors_cast_le_rpow hmPos.ne'
  have hpowM :
      ((m : ℝ) ^ ((1 : ℝ) / 24)) ^ 2 =
        (m : ℝ) ^ ((1 : ℝ) / 12) := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have hpowMono :
      (m : ℝ) ^ ((1 : ℝ) / 12) ≤
        (x : ℝ) ^ ((1 : ℝ) / 12) :=
    Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hmx) (by norm_num)
  calc
    (unorderedTripleMultiplicity x m : ℝ) ≤
        2 * (tripleMultiplicity x m : ℝ) := hunordered
    _ ≤ 2 * (m.divisorsAntidiagonal.card : ℝ) ^ 2 := by
      gcongr
    _ ≤ 2 *
        (divisorSubpowerConstant *
          (m : ℝ) ^ ((1 : ℝ) / 24)) ^ 2 := by
      gcongr
    _ = 2 * divisorSubpowerConstant ^ 2 *
        (m : ℝ) ^ ((1 : ℝ) / 12) := by
      rw [mul_pow, hpowM]
      ring
    _ ≤ 2 * divisorSubpowerConstant ^ 2 *
        (x : ℝ) ^ ((1 : ℝ) / 12) := by
      exact mul_le_mul_of_nonneg_left hpowMono (by positivity)

/-- Prime part of the unordered von-Mangoldt mass. -/
noncomputable def unorderedPrimeMangoldtMass (x : ℕ) : ℝ :=
  ∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
    if n.Prime then
      ArithmeticFunction.vonMangoldt n * unorderedIntervalWeight x n
    else 0

/-- Proper-prime-power part of the unordered von-Mangoldt mass. -/
noncomputable def unorderedPrimePowerError (x : ℕ) : ℝ :=
  ∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
    if n.Prime then 0 else
      ArithmeticFunction.vonMangoldt n * unorderedIntervalWeight x n

theorem unorderedPrimePowerError_nonneg (x : ℕ) :
    0 ≤ unorderedPrimePowerError x := by
  unfold unorderedPrimePowerError
  exact Finset.sum_nonneg fun n _ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (unorderedIntervalWeight_nonneg x n)

theorem unorderedA₃_eq_prime_add_primePower (x : ℕ) :
    unorderedA₃ x =
      unorderedPrimeMangoldtMass x + unorderedPrimePowerError x := by
  unfold unorderedA₃ unorderedPrimeMangoldtMass unorderedPrimePowerError
    unorderedIntervalWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hp : n.Prime
  · rw [ite_eq_left hp, ite_eq_left hp, add_zero]
  · rw [ite_eq_right hp, ite_eq_right hp, zero_add]

/-- All prime terms are retained by the upper sieve and carry at most
`log x`. -/
theorem unorderedPrimeMangoldtMass_le_log_mul_sifted
    {x : ℕ} (hx : 2 ≤ x)
    (hcut : tripleSieveBound x < lowerEndpoint x) :
    unorderedPrimeMangoldtMass x ≤
      Real.log (x : ℝ) * unorderedSiftedMass x := by
  unfold unorderedPrimeMangoldtMass unorderedSiftedMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hnData := Finset.mem_Icc.mp hn
  have hnLe : n ≤ x := by
    unfold upperEndpoint at hnData
    omega
  by_cases hp : n.Prime
  · have hcop := tripleSievePrimeProduct_coprime_prime hp
      (hcut.trans_le hnData.1)
    rw [ite_eq_left hp, ite_eq_left hcop,
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    exact mul_le_mul_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast hp.pos)
        (by exact_mod_cast hnLe))
      (unorderedIntervalWeight_nonneg x n)
  · rw [ite_eq_right hp]
    exact mul_nonneg
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega)))
      (by
        by_cases hcop : (tripleSievePrimeProduct x).Coprime n
        · rw [ite_eq_left hcop]
          exact unorderedIntervalWeight_nonneg x n
        · rw [ite_eq_right hcop])

theorem unorderedPrimePowerError_le {x : ℕ} (hx : 2 ≤ x) :
    unorderedPrimePowerError x ≤
      (2 * divisorSubpowerConstant ^ 2 *
        (x : ℝ) ^ ((1 : ℝ) / 12)) * nonprimeMangoldtPrefix x := by
  let Cx : ℝ := 2 * divisorSubpowerConstant ^ 2 *
    (x : ℝ) ^ ((1 : ℝ) / 12)
  have hCx : 0 ≤ Cx := by
    dsimp only [Cx]
    positivity
  have hpoint : ∀ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
      (if n.Prime then 0 else
        ArithmeticFunction.vonMangoldt n * unorderedIntervalWeight x n) ≤
      Cx * (if n.Prime then 0 else
        ArithmeticFunction.vonMangoldt n) := by
    intro n hn
    have hnData := Finset.mem_Icc.mp hn
    have hmPos : 0 < n + 2 := by omega
    have hmx : n + 2 ≤ x := by
      calc
        n + 2 ≤ upperEndpoint x + 2 :=
          Nat.add_le_add_right hnData.2 2
        _ = x := upperEndpoint_add_two hx
    by_cases hp : n.Prime
    · simp [hp]
    · simp only [hp, ite_false]
      calc
        ArithmeticFunction.vonMangoldt n * unorderedIntervalWeight x n ≤
            ArithmeticFunction.vonMangoldt n * Cx :=
          mul_le_mul_of_nonneg_left
            (unorderedTripleMultiplicity_cast_le_rpow hmPos hmx)
            ArithmeticFunction.vonMangoldt_nonneg
        _ = Cx * ArithmeticFunction.vonMangoldt n := by ring
  have hinterval :
      (∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
        if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) ≤
        nonprimeMangoldtPrefix x := by
    unfold nonprimeMangoldtPrefix
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      have hnData := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr
        ⟨(lowerEndpoint_pos (by omega)).trans_le hnData.1,
          hnData.2.trans (by unfold upperEndpoint; omega)⟩
    · intro n hn hnot
      split_ifs
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt_nonneg
  unfold unorderedPrimePowerError
  calc
    (∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
      if n.Prime then 0 else
        ArithmeticFunction.vonMangoldt n * unorderedIntervalWeight x n) ≤
        ∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
          Cx * (if n.Prime then 0 else
            ArithmeticFunction.vonMangoldt n) := by
      exact Finset.sum_le_sum hpoint
    _ = Cx * ∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
        (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) := by
      rw [Finset.mul_sum]
    _ ≤ Cx * nonprimeMangoldtPrefix x :=
      mul_le_mul_of_nonneg_left hinterval hCx
    _ = (2 * divisorSubpowerConstant ^ 2 *
          (x : ℝ) ^ ((1 : ℝ) / 12)) * nonprimeMangoldtPrefix x := rfl

theorem unorderedPrimePowerError_le_squarefulMajorant
    {x : ℕ} (hx : 2 ≤ x) :
    unorderedPrimePowerError x ≤
      (2 * divisorSubpowerConstant ^ 2) *
        (2 * (x : ℝ) ^ (0.9 : ℝ) * Real.log (x : ℝ)) := by
  have hprefix : nonprimeMangoldtPrefix x ≤
      2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by
    rw [nonprimeMangoldtPrefix_eq]
    exact Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ x by omega))
  have hxOne : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hxPos : (0 : ℝ) < x := by positivity
  have hpow :
      (x : ℝ) ^ ((1 : ℝ) / 12) * Real.sqrt (x : ℝ) =
        (x : ℝ) ^ ((7 : ℝ) / 12) := by
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_add hxPos]
    norm_num
  have hpowLe :
      (x : ℝ) ^ ((7 : ℝ) / 12) ≤ (x : ℝ) ^ (0.9 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hxOne (by norm_num)
  calc
    unorderedPrimePowerError x ≤
        (2 * divisorSubpowerConstant ^ 2 *
          (x : ℝ) ^ ((1 : ℝ) / 12)) * nonprimeMangoldtPrefix x :=
      unorderedPrimePowerError_le hx
    _ ≤ (2 * divisorSubpowerConstant ^ 2 *
          (x : ℝ) ^ ((1 : ℝ) / 12)) *
        (2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ)) :=
      mul_le_mul_of_nonneg_left hprefix (by positivity)
    _ = (4 * divisorSubpowerConstant ^ 2) *
        ((x : ℝ) ^ ((7 : ℝ) / 12) * Real.log (x : ℝ)) := by
      rw [← hpow]
      ring
    _ ≤ (4 * divisorSubpowerConstant ^ 2) *
        ((x : ℝ) ^ (0.9 : ℝ) * Real.log (x : ℝ)) := by
      gcongr
    _ = (2 * divisorSubpowerConstant ^ 2) *
        (2 * (x : ℝ) ^ (0.9 : ℝ) * Real.log (x : ℝ)) := by ring

/-- Proper prime powers are negligible even after the triple
multiplicity is inserted. -/
theorem unorderedPrimePowerError_isLittleO :
    unorderedPrimePowerError =o[atTop]
      (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ)) := by
  have hmajor := squarefulMajorant_isLittleO.const_mul_left
    (2 * divisorSubpowerConstant ^ 2)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hb := hmajor.bound hc
  filter_upwards [hb, eventually_ge_atTop 2] with x hb hx
  have herr0 := unorderedPrimePowerError_nonneg x
  have hmajor0 :
      0 ≤ (2 * divisorSubpowerConstant ^ 2) *
        (2 * (x : ℝ) ^ (0.9 : ℝ) * Real.log (x : ℝ)) := by
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg herr0]
  rw [Real.norm_eq_abs, abs_of_nonneg hmajor0] at hb
  exact (unorderedPrimePowerError_le_squarefulMajorant hx).trans hb

/-- Formula (12) for the symmetrized triple sequence.  The coefficient
error and the additive error can both be made arbitrarily small. -/
theorem eventually_unorderedA₃_upper (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop,
      unorderedA₃ x ≤
        ((4 / levelExponent + δ) * twinConst) *
            unorderedFactorMass x +
          δ * ((x : ℝ) / Real.log (x : ℝ)) := by
  have hpp := unorderedPrimePowerError_isLittleO.bound (half_pos hδ)
  have hlogLarge : ∀ᶠ x : ℕ in atTop,
      4 / δ ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 / δ))
  filter_upwards [eventually_unorderedSiftedMass_upper δ hδ 3,
      eventually_tripleSieveBound_lt_lowerEndpoint, hpp, hlogLarge,
      eventually_gt_atTop 1] with x hsift hcut hpp hlogLarge hx
  have hlog : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast hx)
  have hscale : 0 ≤ (x : ℝ) / Real.log (x : ℝ) := by positivity
  have hpp' : unorderedPrimePowerError x ≤
      (δ / 2) * ((x : ℝ) / Real.log (x : ℝ)) := by
    rw [Real.norm_eq_abs,
      abs_of_nonneg (unorderedPrimePowerError_nonneg x)] at hpp
    rw [Real.norm_eq_abs, abs_of_nonneg hscale] at hpp
    exact hpp
  have hremCoeff : 2 / Real.log (x : ℝ) ≤ δ / 2 := by
    apply (div_le_iff₀ hlog).2
    have hδLog : 4 ≤ δ * Real.log (x : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hlogLarge hδ.le
      field_simp [hδ.ne'] at hm
      exact hm
    nlinarith
  have hrem :
      2 * ((x : ℝ) / Real.log (x : ℝ) ^ 2) ≤
        (δ / 2) * ((x : ℝ) / Real.log (x : ℝ)) := by
    calc
      2 * ((x : ℝ) / Real.log (x : ℝ) ^ 2) =
          (2 / Real.log (x : ℝ)) *
            ((x : ℝ) / Real.log (x : ℝ)) := by
        field_simp [hlog.ne']
      _ ≤ (δ / 2) * ((x : ℝ) / Real.log (x : ℝ)) :=
        mul_le_mul_of_nonneg_right hremCoeff hscale
  have hprime := unorderedPrimeMangoldtMass_le_log_mul_sifted
    (x := x) (by omega) hcut
  have hsiftMul := mul_le_mul_of_nonneg_left hsift hlog.le
  have hprime' : unorderedPrimeMangoldtMass x ≤
      ((4 / levelExponent + δ) * twinConst) *
          unorderedFactorMass x +
        (δ / 2) * ((x : ℝ) / Real.log (x : ℝ)) := by
    apply hprime.trans
    apply hsiftMul.trans
    calc
      Real.log (x : ℝ) *
          (unorderedFactorMass x *
              ((4 / levelExponent + δ) * twinConst /
                Real.log (x : ℝ)) +
            2 * ((x : ℝ) / Real.log (x : ℝ) ^ 3)) =
          ((4 / levelExponent + δ) * twinConst) *
              unorderedFactorMass x +
            2 * ((x : ℝ) / Real.log (x : ℝ) ^ 2) := by
        field_simp [hlog.ne']
      _ ≤ ((4 / levelExponent + δ) * twinConst) *
              unorderedFactorMass x +
            (δ / 2) * ((x : ℝ) / Real.log (x : ℝ)) :=
        add_le_add le_rfl hrem
  rw [unorderedA₃_eq_prime_add_primePower]
  calc
    unorderedPrimeMangoldtMass x + unorderedPrimePowerError x ≤
        (((4 / levelExponent + δ) * twinConst) *
            unorderedFactorMass x +
          (δ / 2) * ((x : ℝ) / Real.log (x : ℝ))) +
        (δ / 2) * ((x : ℝ) / Real.log (x : ℝ)) :=
      add_le_add hprime' hpp'
    _ = ((4 / levelExponent + δ) * twinConst) *
            unorderedFactorMass x +
          δ * ((x : ℝ) / Real.log (x : ℝ)) := by ring

end Chen.DyadicInterval
