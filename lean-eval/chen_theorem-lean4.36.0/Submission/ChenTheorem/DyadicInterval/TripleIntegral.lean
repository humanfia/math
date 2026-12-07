import Submission.ChenTheorem.DyadicInterval.IntervalTripleSieve

set_option maxRecDepth 4000

set_option autoImplicit false

open Filter Real Finset Set MeasureTheory Asymptotics
open scoped Classical

namespace Chen.DyadicInterval

/-!
# The interval triple integral

This file evaluates the two logarithmic prime sums governing the mass of the
ordered interval triples.  The first section fixes the exact two-dimensional
integral and proves the strict rational margin used in the final assembly.
-/

/-- The normalized density for the three prime variables. -/
noncomputable def tripleIntegralKernel (α β : ℝ) : ℝ :=
  1 / (α * β * (1 - α - β))

/-- The exact two-dimensional integral in the interval switching argument. -/
noncomputable def J : ℝ :=
  ∫ α : ℝ in (1 / 8)..(1 / 3),
    ∫ β : ℝ in (1 / 3)..((1 - α) / 2),
      tripleIntegralKernel α β

/-- The one-dimensional form produced by evaluating the inner integral. -/
noncomputable def JSingle : ℝ :=
  ∫ α : ℝ in (1 / 8)..(1 / 3),
    Real.log (2 - 3 * α) / (α * (1 - α))

theorem J_eq_single : J = JSingle := by
  unfold J JSingle
  apply intervalIntegral.integral_congr
  intro α hα
  rw [Set.uIcc_of_le (by norm_num : (1 / 8 : ℝ) ≤ 1 / 3)] at hα
  have hinner := Chen.normalized_inner_integral
    (α := α) ((by norm_num : (1 / 10 : ℝ) ≤ 1 / 8).trans hα.1) hα.2
  have hα0 : α ≠ 0 := by linarith [hα.1]
  have hab : (1 / 3 : ℝ) ≤ (1 - α) / 2 := by linarith [hα.2]
  calc
    (∫ β : ℝ in (1 / 3)..((1 - α) / 2),
        tripleIntegralKernel α β) =
        (1 / α) *
          ∫ β : ℝ in (1 / 3)..((1 - α) / 2),
            Chen.normalizedInnerKernel α β := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro β hβ
      rw [Set.uIcc_of_le hab] at hβ
      have hβ0 : β ≠ 0 := by linarith [hβ.1]
      have hgap : 1 - α - β ≠ 0 := by linarith [hβ.2]
      unfold tripleIntegralKernel Chen.normalizedInnerKernel
      field_simp [hα0, hβ0, hgap]
    _ = (1 / α) * (Real.log (2 - 3 * α) / (1 - α)) := by
      rw [hinner]
    _ = Real.log (2 - 3 * α) / (α * (1 - α)) := by
      have h1α : 1 - α ≠ 0 := by linarith [hα.2]
      field_simp [hα0, h1α]

theorem J_nonneg : 0 ≤ J := by
  rw [J_eq_single]
  unfold JSingle
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro α hα
  have hα0 : 0 ≤ α := by linarith [hα.1]
  have h1α : 0 ≤ 1 - α := by linarith [hα.2]
  have hlog : 0 ≤ Real.log (2 - 3 * α) :=
    Real.log_nonneg (by linarith [hα.2])
  exact div_nonneg hlog (mul_nonneg hα0 h1α)

private noncomputable def jRationalMajorant (α : ℝ) : ℝ :=
  (227 / 324) / α - (4 / 81) / (1 - α) +
    (104 / 81) / (1 - α) ^ 2 -
      (112 / 81) / (1 - α) ^ 3 +
        (32 / 81) / (1 - α) ^ 4 -
          (9 / 4) / (2 - 3 * α)

private noncomputable def jMajorantAntiderivative (α : ℝ) : ℝ :=
  (227 / 324) * Real.log α +
    (4 / 81) * Real.log (1 - α) +
      (104 / 81) / (1 - α) -
        (56 / 81) / (1 - α) ^ 2 +
          (32 / 243) / (1 - α) ^ 3 +
            (3 / 4) * Real.log (2 - 3 * α)

private theorem j_log_le_majorant
    {α : ℝ} (hαlo : 1 / 8 ≤ α) (hαhi : α ≤ 1 / 3) :
    Real.log (2 - 3 * α) / (α * (1 - α)) ≤
      jRationalMajorant α := by
  let z := (1 - 3 * α) / (3 * (1 - α))
  have hα0 : 0 < α := by linarith
  have h1α : 0 < 1 - α := by linarith
  have h23α : 0 < 2 - 3 * α := by linarith
  have hz0 : 0 ≤ z := by
    dsimp only [z]
    exact div_nonneg (by linarith) (by positivity)
  have hz1 : z < 1 := by
    dsimp only [z]
    rw [div_lt_one (by positivity : 0 < 3 * (1 - α))]
    linarith
  have hlog := Real.log_div_le_sum_range_add hz0 hz1 2
  have hratio : (1 + z) / (1 - z) = 2 - 3 * α := by
    dsimp only [z]
    field_simp [h1α.ne', h23α.ne']
    ring
  rw [hratio] at hlog
  norm_num [Finset.sum_range_succ] at hlog
  have hden : 0 < α * (1 - α) := mul_pos hα0 h1α
  apply (div_le_iff₀ hden).2
  calc
    Real.log (2 - 3 * α) ≤
        2 * (z + z ^ 3 / 3 + z ^ 5 / (1 - z ^ 2)) := by
      linarith
    _ = jRationalMajorant α * (α * (1 - α)) := by
      unfold jRationalMajorant
      have hzsq :
          1 - z ^ 2 =
            4 * (2 - 3 * α) / (9 * (1 - α) ^ 2) := by
        dsimp only [z]
        field_simp [h1α.ne']
        ring
      rw [hzsq]
      dsimp only [z]
      field_simp [hα0.ne', h1α.ne', h23α.ne']
      ring

private theorem jMajorantAntiderivative_hasDerivAt
    {α : ℝ} (hαlo : 1 / 8 ≤ α) (hαhi : α ≤ 1 / 3) :
    HasDerivAt jMajorantAntiderivative (jRationalMajorant α) α := by
  have hα0 : α ≠ 0 := by linarith
  have h1α : 1 - α ≠ 0 := by linarith
  have h23α : 2 - 3 * α ≠ 0 := by linarith
  unfold jMajorantAntiderivative jRationalMajorant
  have hone : HasDerivAt (fun t : ℝ => 1 - t) (-1) α :=
    (hasDerivAt_id α).const_sub 1
  have htwo : HasDerivAt (fun t : ℝ => 2 - 3 * t) (-3) α := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id α).const_mul (3 : ℝ)).const_sub (2 : ℝ)
  have hA := (Real.hasDerivAt_log hα0).const_mul (227 / 324)
  have hB := (hone.log h1α).const_mul (4 / 81)
  have hC := (hasDerivAt_const α (104 / 81)).div hone h1α
  have hD :=
    (hasDerivAt_const α (56 / 81)).div (hone.pow 2)
      (pow_ne_zero 2 h1α)
  have hE :=
    (hasDerivAt_const α (32 / 243)).div (hone.pow 3)
      (pow_ne_zero 3 h1α)
  have hF := (htwo.log h23α).const_mul (3 / 4)
  have hraw := ((((hA.add hB).add hC).sub hD).add hE).add hF
  change HasDerivAt
    (fun t : ℝ =>
      (227 / 324) * Real.log t +
        (4 / 81) * Real.log (1 - t) +
          (104 / 81) / (1 - t) -
            (56 / 81) / (1 - t) ^ 2 +
              (32 / 243) / (1 - t) ^ 3 +
                (3 / 4) * Real.log (2 - 3 * t))
    _ α at hraw
  apply hraw.congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, zero_mul]
  field_simp [hα0, h1α, h23α]
  ring

private theorem jRationalMajorant_integral :
    (∫ α : ℝ in (1 / 8)..(1 / 3), jRationalMajorant α) =
        (227 / 324) * Real.log (8 / 3) -
          (4 / 81) * Real.log (21 / 16) -
            (3 / 4) * Real.log (13 / 8) +
              4490 / 83349 := by
  have hFTC :
      (∫ α : ℝ in (1 / 8)..(1 / 3), jRationalMajorant α) =
        jMajorantAntiderivative (1 / 3) -
          jMajorantAntiderivative (1 / 8) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro α hα
      rw [Set.uIcc_of_le (by norm_num : (1 / 8 : ℝ) ≤ 1 / 3)] at hα
      exact jMajorantAntiderivative_hasDerivAt hα.1 hα.2
    · apply ContinuousOn.intervalIntegrable
      apply continuousOn_of_forall_continuousAt
      intro α hα
      rw [Set.uIcc_of_le (by norm_num : (1 / 8 : ℝ) ≤ 1 / 3)] at hα
      have hα0 : α ≠ 0 := by linarith [hα.1]
      have h1α : 1 - α ≠ 0 := by linarith [hα.2]
      have h23α : 2 - 3 * α ≠ 0 := by linarith [hα.2]
      have h1α2 : (1 - α) ^ 2 ≠ 0 := pow_ne_zero 2 h1α
      have h1α3 : (1 - α) ^ 3 ≠ 0 := pow_ne_zero 3 h1α
      have h1α4 : (1 - α) ^ 4 ≠ 0 := pow_ne_zero 4 h1α
      unfold jRationalMajorant
      fun_prop
  rw [hFTC]
  unfold jMajorantAntiderivative
  norm_num only [one_div, sub_self, Real.log_one, mul_zero]
  have hlog83 :
      Real.log (8 / 3 : ℝ) =
        Real.log (1 / 3 : ℝ) - Real.log (1 / 8 : ℝ) := by
    rw [← Real.log_div (by norm_num : (1 / 3 : ℝ) ≠ 0)
      (by norm_num : (1 / 8 : ℝ) ≠ 0)]
    norm_num
  have hlog2116 :
      Real.log (21 / 16 : ℝ) =
        Real.log (7 / 8 : ℝ) - Real.log (2 / 3 : ℝ) := by
    rw [← Real.log_div (by norm_num : (7 / 8 : ℝ) ≠ 0)
      (by norm_num : (2 / 3 : ℝ) ≠ 0)]
    norm_num
  rw [hlog83, hlog2116]
  norm_num
  ring

private theorem j_logarithmic_bound :
    (227 / 324 : ℝ) * Real.log (8 / 3) -
          (4 / 81) * Real.log (21 / 16) -
            (3 / 4) * Real.log (13 / 8) +
              4490 / 83349 < 3 / 8 := by
  have h83 := Real.log_div_le_sum_range_add
    (x := (5 / 11 : ℝ)) (by norm_num) (by norm_num) 8
  have h2116 := Real.sum_range_le_log_div
    (x := (5 / 37 : ℝ)) (by norm_num) (by norm_num) 4
  have h138 := Real.sum_range_le_log_div
    (x := (5 / 21 : ℝ)) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h83 h2116 h138 ⊢
  linarith

/-- The exact triple integral lies strictly below `3/8`. -/
theorem J_lt_three_eighths : J < 3 / 8 := by
  rw [J_eq_single]
  calc
    JSingle ≤ ∫ α : ℝ in (1 / 8)..(1 / 3),
        jRationalMajorant α := by
      unfold JSingle
      apply intervalIntegral.integral_mono_on
        (by norm_num : (1 / 8 : ℝ) ≤ 1 / 3)
      · apply ContinuousOn.intervalIntegrable
        apply continuousOn_of_forall_continuousAt
        intro α hα
        rw [Set.uIcc_of_le (by norm_num :
          (1 / 8 : ℝ) ≤ 1 / 3)] at hα
        have hα0 : α ≠ 0 := by linarith [hα.1]
        have h1α : 1 - α ≠ 0 := by linarith [hα.2]
        have h23α : 2 - 3 * α ≠ 0 := by linarith [hα.2]
        have hden : α * (1 - α) ≠ 0 := mul_ne_zero hα0 h1α
        fun_prop
      · apply ContinuousOn.intervalIntegrable
        apply continuousOn_of_forall_continuousAt
        intro α hα
        rw [Set.uIcc_of_le (by norm_num :
          (1 / 8 : ℝ) ≤ 1 / 3)] at hα
        have hα0 : α ≠ 0 := by linarith [hα.1]
        have h1α : 1 - α ≠ 0 := by linarith [hα.2]
        have h23α : 2 - 3 * α ≠ 0 := by linarith [hα.2]
        have h1α2 : (1 - α) ^ 2 ≠ 0 := pow_ne_zero 2 h1α
        have h1α3 : (1 - α) ^ 3 ≠ 0 := pow_ne_zero 3 h1α
        have h1α4 : (1 - α) ^ 4 ≠ 0 := pow_ne_zero 4 h1α
        unfold jRationalMajorant
        fun_prop
      · intro α hα
        exact j_log_le_majorant hα.1 hα.2
    _ = (227 / 324 : ℝ) * Real.log (8 / 3) -
          (4 / 81) * Real.log (21 / 16) -
            (3 / 4) * Real.log (13 / 8) +
              4490 / 83349 := jRationalMajorant_integral
    _ < 3 / 8 := j_logarithmic_bound

/-! ## The restricted prime-pair kernel -/

/-- The two leading prime variables in an ordered interval triple. -/
noncomputable def intervalTriplePairs (x : ℕ) : Finset (ℕ × ℕ) :=
  ((range (x + 1)) ×ˢ range (x + 1)).filter fun q =>
    q.1.Prime ∧ q.2.Prime ∧
      (x : ℝ) ^ ((1 : ℝ) / 8) < q.1 ∧
      (q.1 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3) ∧
      (x : ℝ) ^ ((1 : ℝ) / 3) < q.2 ∧
      (q.2 : ℝ) ≤ ((x : ℝ) / q.1) ^ ((1 : ℝ) / 2)

/-- The reciprocal kernel left after the last-prime PNT estimate. -/
noncomputable def intervalTriplePairKernel (x : ℕ) : ℝ :=
  ∑ q ∈ intervalTriplePairs x,
    ((q.1 : ℝ) * q.2 *
      Real.log ((x : ℝ) / ((q.1 : ℝ) * q.2)))⁻¹

theorem intervalTriplePairs_subset_chenPairs {x : ℕ} (hx : 1 ≤ x) :
    intervalTriplePairs x ⊆ Chen.chenPairs x := by
  intro q hq
  have hqData := Finset.mem_filter.mp hq
  rcases hqData.2 with
    ⟨hp, hqPrime, hpLower, hpUpper, hqLower, hqUpper⟩
  apply Finset.mem_filter.mpr
  refine ⟨hqData.1, hp, hqPrime, ?_, hpUpper, hqLower, ?_⟩
  · have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
    exact (Real.rpow_le_rpow_of_exponent_le hxR
      (by norm_num : (1 / 10 : ℝ) ≤ 1 / 8)).trans_lt hpLower
  · simpa only [one_div] using hqUpper

theorem sum_intervalTriplePairs_eq_nested
    (x : ℕ) (F : ℕ × ℕ → ℝ) :
    ∑ q ∈ intervalTriplePairs x, F q =
      ∑ p ∈ middlePrimes x,
        ∑ q ∈ Chen.chenSecondPrimes x p, F (p, q) := by
  unfold intervalTriplePairs middlePrimes Chen.chenSecondPrimes
  simp only [Finset.sum_filter, Finset.sum_product, one_div]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hpPrime : p.Prime
  · by_cases hpLower : (x : ℝ) ^ (8 : ℝ)⁻¹ < p
    · by_cases hpUpper : (p : ℝ) ≤ (x : ℝ) ^ (3 : ℝ)⁻¹
      · simp [hpPrime, hpLower, hpUpper]
      · simp [hpPrime, hpLower, hpUpper]
    · simp [hpPrime, hpLower]
  · simp [hpPrime]

theorem intervalTriplePairKernel_eq_nested {x : ℕ} (_hx : 1 ≤ x) :
    intervalTriplePairKernel x =
      ∑ p ∈ middlePrimes x, (p : ℝ)⁻¹ *
        ∑ q ∈ Chen.chenSecondPrimes x p,
          Chen.innerAbelWeight x p q * (q : ℝ)⁻¹ := by
  unfold intervalTriplePairKernel
  rw [sum_intervalTriplePairs_eq_nested]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  unfold Chen.innerAbelWeight
  simp only [mul_inv]
  ring

/-- The normalized outer main integral on the exact `1/8` interval. -/
theorem outer_main_integral_eq_J
    {X : ℝ} (hX : 1 < X) :
    (∫ s in Set.Ioc (X ^ (1 / 8 : ℝ)) (X ^ (1 / 3 : ℝ)),
      Chen.outerAbelWeight X s / (s * Real.log s)) =
      J / Real.log X := by
  let a : ℝ := X ^ (1 / 8 : ℝ)
  let b : ℝ := X ^ (1 / 3 : ℝ)
  let L : ℝ := Real.log X
  let φ : ℝ → ℝ := Chen.normalizedLog X
  let φ' : ℝ → ℝ := fun s => 1 / (s * L)
  let g : ℝ → ℝ := fun α =>
    Real.log (2 - 3 * α) / (α * (1 - α))
  have hX0 : 0 < X := zero_lt_one.trans hX
  have hL : 0 < L := Real.log_pos hX
  have hlogX0 : Real.log X ≠ 0 := (Real.log_pos hX).ne'
  have ha1 : 1 < a := Real.one_lt_rpow hX (by norm_num)
  have hab : a ≤ b := Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num)
  have hφderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt φ (φ' s) s := by
    rw [Set.uIcc_of_le hab]
    intro s hs
    have hs0 : 0 < s := zero_lt_one.trans (ha1.trans_le hs.1)
    dsimp only [φ, φ', Chen.normalizedLog, L]
    convert! (Real.hasDerivAt_log hs0.ne').div_const (Real.log X) using 1
    field_simp [hs0.ne', hL.ne']
  have hφcont : ContinuousOn φ (Set.uIcc a b) :=
    HasDerivAt.continuousOn hφderiv
  have hφopen : ∀ s ∈ Set.Ioo (min a b) (max a b),
      HasDerivAt φ (φ' s) s := fun s hs =>
    hφderiv s (Set.Ioo_subset_Icc_self hs)
  have hφnonneg : ∀ s ∈ Set.Ioo (min a b) (max a b), 0 ≤ φ' s := by
    intro s hs
    have hs0 : 0 < s := by
      rw [min_eq_left hab] at hs
      exact zero_lt_one.trans (ha1.trans hs.1)
    dsimp only [φ', L]
    positivity
  have hsubst := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := a) (b := b) (f := φ) (f' := φ') (g := g)
    hφcont hφopen hφnonneg
  have hφa : φ a = 1 / 8 := by
    dsimp only [φ, a, Chen.normalizedLog]
    rw [Real.log_rpow hX0]
    field_simp [hlogX0]
  have hφb : φ b = 1 / 3 := by
    dsimp only [φ, b, Chen.normalizedLog]
    rw [Real.log_rpow hX0]
    field_simp [hlogX0]
  rw [hφa, hφb] at hsubst
  rw [← intervalIntegral.integral_of_le hab, J_eq_single]
  unfold JSingle
  change (∫ s in a..b, Chen.outerAbelWeight X s / (s * Real.log s)) =
    (∫ α in (1 / 8)..(1 / 3), g α) / L
  rw [← hsubst, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le hab] at hs
  have hs0 : 0 < s := zero_lt_one.trans (ha1.trans_le hs.1)
  have hlogs : Real.log s ≠ 0 :=
    (Real.log_pos (ha1.trans_le hs.1)).ne'
  have hαlo : 1 / 8 ≤ Chen.normalizedLog X s := by
    have hlogslo : (1 / 8 : ℝ) * Real.log X ≤ Real.log s := by
      rw [← Real.log_rpow hX0]
      exact Real.log_le_log (Real.rpow_pos_of_pos hX0 _) hs.1
    unfold Chen.normalizedLog
    exact (le_div_iff₀ hL).2 hlogslo
  have hαhi : Chen.normalizedLog X s ≤ 1 / 3 := by
    have hlogshi : Real.log s ≤ (1 / 3 : ℝ) * Real.log X := by
      rw [← Real.log_rpow hX0]
      exact Real.log_le_log hs0 hs.2
    unfold Chen.normalizedLog
    exact (div_le_iff₀ hL).2 hlogshi
  have hα0 : Chen.normalizedLog X s ≠ 0 := by linarith
  have h1α : 1 - Chen.normalizedLog X s ≠ 0 := by linarith
  simp only [Function.comp_apply]
  dsimp only [Chen.outerAbelWeight, Chen.normalizedLog, φ, φ', g, L]
  field_simp [hs0.ne', hL.ne', hlogs, hα0, h1α]

theorem outerAbelWeight_eighth_le
    {X : ℝ} (hX : 1 < X) :
    Chen.outerAbelWeight X (X ^ (1 / 8 : ℝ)) ≤
      2 / Real.log X := by
  have hX0 : 0 < X := zero_lt_one.trans hX
  have hL : 0 < Real.log X := Real.log_pos hX
  have hnorm : Chen.normalizedLog X (X ^ (1 / 8 : ℝ)) = 1 / 8 := by
    unfold Chen.normalizedLog
    rw [Real.log_rpow hX0]
    field_simp [hL.ne']
  rw [Chen.outerAbelWeight, hnorm]
  have hlog : Real.log (13 / 8 : ℝ) ≤ 5 / 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 13 / 8)
    norm_num at this ⊢
    exact this
  norm_num only
  have hrewrite :
      (2 : ℝ) / Real.log X =
        (7 / 4) / ((7 / 8) * Real.log X) := by
    field_simp [hL.ne']
    ring
  rw [hrewrite]
  apply (div_le_div_iff_of_pos_right
    (mul_pos (by norm_num : (0 : ℝ) < 7 / 8) hL)).2
  exact hlog.trans (by norm_num)

/-- Abel summation on the restricted outer-prime interval. -/
theorem outer_primeReciprocal_abel_eighth_le
    {X ε : ℝ} (hX : 1 < X) (hε : 0 ≤ ε)
    (hE : ∀ s ∈ Set.Icc (X ^ (1 / 8 : ℝ)) (X ^ (1 / 3 : ℝ)),
      |Chen.primeReciprocalError s| ≤ ε) :
    ∑ p ∈ Finset.Ioc ⌊X ^ (1 / 8 : ℝ)⌋₊
        ⌊X ^ (1 / 3 : ℝ)⌋₊ with Nat.Prime p,
        Chen.outerAbelWeight X p * (p : ℝ)⁻¹ ≤
      J / Real.log X +
        2 * ε * Chen.outerAbelWeight X (X ^ (1 / 8 : ℝ)) := by
  let a : ℝ := X ^ (1 / 8 : ℝ)
  let b : ℝ := X ^ (1 / 3 : ℝ)
  let f : ℝ → ℝ := Chen.outerAbelWeight X
  let d : ℝ → ℝ := fun s =>
    Chen.normalizedOuterWeightDeriv (Chen.normalizedLog X s) /
      (s * (Real.log X) ^ 2)
  have hX0 : 0 < X := zero_lt_one.trans hX
  have hL : 0 < Real.log X := Real.log_pos hX
  have ha1 : 1 < a := Real.one_lt_rpow hX (by norm_num)
  have hab : a ≤ b := Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num)
  have hαbounds : ∀ s ∈ Set.Icc a b,
      1 / 10 ≤ Chen.normalizedLog X s ∧
        Chen.normalizedLog X s ≤ 1 / 3 := by
    intro s hs
    have hs0 : 0 < s := zero_lt_one.trans (ha1.trans_le hs.1)
    constructor
    · have hlogs : (1 / 8 : ℝ) * Real.log X ≤ Real.log s := by
        rw [← Real.log_rpow hX0]
        exact Real.log_le_log (Real.rpow_pos_of_pos hX0 _) hs.1
      unfold Chen.normalizedLog
      have heighth : (1 / 10 : ℝ) ≤ 1 / 8 := by norm_num
      have := (le_div_iff₀ hL).2 hlogs
      linarith
    · have hlogs : Real.log s ≤ (1 / 3 : ℝ) * Real.log X := by
        rw [← Real.log_rpow hX0]
        exact Real.log_le_log hs0 hs.2
      unfold Chen.normalizedLog
      exact (div_le_iff₀ hL).2 hlogs
  have hd : ∀ s ∈ Set.Icc a b, HasDerivAt f (d s) s := by
    intro s hs
    have hs0 : 0 < s := zero_lt_one.trans (ha1.trans_le hs.1)
    exact Chen.hasDerivAt_outerAbelWeight hX hs0
      (hαbounds s hs).1 (hαbounds s hs).2
  have hd_cont : ContinuousOn d (Set.Icc a b) := by
    intro s hs
    have hs0 : 0 < s := zero_lt_one.trans (ha1.trans_le hs.1)
    have hα := hαbounds s hs
    have harg : 0 < 2 - 3 * Chen.normalizedLog X s := by linarith
    have h1α : 1 - Chen.normalizedLog X s ≠ 0 := by linarith
    have hden : s * (Real.log X) ^ 2 ≠ 0 :=
      mul_ne_zero hs0.ne' (pow_ne_zero _ hL.ne')
    have hαcont : ContinuousWithinAt (Chen.normalizedLog X)
        (Set.Icc a b) s := by
      unfold Chen.normalizedLog
      exact (Real.continuousAt_log hs0.ne').continuousWithinAt.div_const
        (Real.log X)
    have hargcont : ContinuousWithinAt
        (fun u => 2 - 3 * Chen.normalizedLog X u) (Set.Icc a b) s :=
      (hαcont.const_mul 3).const_sub 2
    have honecont : ContinuousWithinAt
        (fun u => 1 - Chen.normalizedLog X u) (Set.Icc a b) s :=
      hαcont.const_sub 1
    have hnumcont : ContinuousWithinAt (fun u =>
        Real.log (2 - 3 * Chen.normalizedLog X u) -
          3 * (1 - Chen.normalizedLog X u) /
            (2 - 3 * Chen.normalizedLog X u)) (Set.Icc a b) s :=
      (hargcont.log harg.ne').sub
        ((continuousWithinAt_const.mul honecont).div hargcont harg.ne')
    dsimp only [d, Chen.normalizedOuterWeightDeriv]
    exact (hnumcont.div (honecont.pow 2) (pow_ne_zero _ h1α)).div
      (continuousWithinAt_id.mul (continuousWithinAt_const.pow 2)) hden
  have hf_int : IntegrableOn (deriv f) (Set.Icc a b) := by
    apply hd_cont.integrableOn_Icc.congr_fun _ measurableSet_Icc
    intro s hs
    exact (hd s hs).deriv.symm
  have hf'_int : IntegrableOn (deriv f) (Set.Ioc a b) :=
    hf_int.mono_set Set.Ioc_subset_Icc_self
  have hprod := Chen.integrableOn_deriv_mul_primeReciprocalError ha1 f hf_int
  have hnonpos : ∀ s ∈ Set.Ioc a b, deriv f s ≤ 0 := by
    intro s hs
    have hs0 : 0 < s := zero_lt_one.trans (ha1.trans hs.1)
    unfold f
    exact Chen.outerAbelWeight_deriv_nonpos hX hs0
      (hαbounds s ⟨hs.1.le, hs.2⟩).1
      (hαbounds s ⟨hs.1.le, hs.2⟩).2
  have hfa : 0 ≤ f a := by
    unfold f
    exact Chen.outerAbelWeight_nonneg hX (zero_lt_one.trans ha1)
      (hαbounds a ⟨le_rfl, hab⟩).1
      (hαbounds a ⟨le_rfl, hab⟩).2
  have hfb : 0 ≤ f b := by
    unfold f
    exact Chen.outerAbelWeight_nonneg hX
      (zero_lt_one.trans (ha1.trans_le hab))
      (hαbounds b ⟨hab, le_rfl⟩).1
      (hαbounds b ⟨hab, le_rfl⟩).2
  have hderiv_actual : ∀ s ∈ Set.uIcc a b,
      HasDerivAt f (deriv f s) s := by
    rw [Set.uIcc_of_le hab]
    intro s hs
    have hds := hd s hs
    rw [hds.deriv]
    exact hds
  have hinter : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hf_int
  have hFTCinterval := intervalIntegral.integral_eq_sub_of_hasDerivAt
    hderiv_actual hinter
  have hFTC : (∫ s in Set.Ioc a b, deriv f s) = f b - f a := by
    rw [← intervalIntegral.integral_of_le hab]
    exact hFTCinterval
  have herr := Chen.abel_error_le_of_nonpos_deriv hab hε
    (by simpa only [a, b] using hE) hfa hfb hnonpos hf'_int hprod hFTC
  have hexact := Chen.primeReciprocal_abel_decomposition_auto ha1 hab f
    (fun s hs => (hd s hs).differentiableAt) hf_int
  rw [outer_main_integral_eq_J hX] at hexact
  dsimp only [a, b, f] at herr hexact
  rw [hexact]
  linarith

/-- Deterministic two-step Abel estimate for the restricted pair kernel. -/
theorem intervalTriplePairKernel_le_of_uniform
    {x : ℕ} (hx : 1 < x) {ε C : ℝ} (hε : 0 ≤ ε)
    (hE : ∀ t, (x : ℝ) ^ (1 / 8 : ℝ) ≤ t →
      |Chen.primeReciprocalError t| ≤ ε)
    (hmass : (∑ p ∈ Finset.Ioc ⌊(x : ℝ) ^ (1 / 8 : ℝ)⌋₊
        ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊ with Nat.Prime p,
          (p : ℝ)⁻¹) ≤ C) :
    intervalTriplePairKernel x ≤
      (J + 4 * ε + 6 * ε * C) / Real.log x := by
  simp only [one_div] at hE hmass
  let X : ℝ := x
  have hX : 1 < X := by
    dsimp only [X]
    exact_mod_cast hx
  have hL : 0 < Real.log X := Real.log_pos hX
  have hx1 : 1 ≤ x := hx.le
  have hpow : X ^ (8 : ℝ)⁻¹ ≤ X ^ (3 : ℝ)⁻¹ :=
    Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num)
  have hinner : ∀ p ∈ middlePrimes x,
      (∑ q ∈ Chen.chenSecondPrimes x p,
        Chen.innerAbelWeight X p q * (q : ℝ)⁻¹) ≤
      Chen.outerAbelWeight X p + 2 * ε * (3 / Real.log X) := by
    intro p hp
    have hpData := (Finset.mem_filter.mp hp).2
    rcases hpData with ⟨hpPrime, hpLower, hpUpper⟩
    simp only [one_div] at hpLower hpUpper
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
    have hslo : X ^ (10 : ℝ)⁻¹ ≤ (p : ℝ) := by
      have hsmall : X ^ (10 : ℝ)⁻¹ ≤ X ^ (8 : ℝ)⁻¹ :=
        Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num)
      exact hsmall.trans hpLower.le
    have hsloStrict : (x : ℝ) ^ (10 : ℝ)⁻¹ < (p : ℝ) := by
      have hsmall : X ^ (10 : ℝ)⁻¹ ≤ X ^ (8 : ℝ)⁻¹ :=
        Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num)
      simpa only [X] using hsmall.trans_lt hpLower
    have hpFirst : p ∈ Chen.chenFirstPrimes x := by
      unfold Chen.chenFirstPrimes
      apply Finset.mem_filter.mpr
      exact ⟨(Finset.mem_filter.mp hp).1, hpPrime,
        hsloStrict, hpUpper⟩
    rw [Chen.chenSecondPrimes_eq_Ioc hx1 hpFirst]
    have hEin : ∀ t ∈ Set.Icc (X ^ (3 : ℝ)⁻¹)
        ((X / p) ^ (2 : ℝ)⁻¹),
        |Chen.primeReciprocalError t| ≤ ε := by
      intro t ht
      exact hE t (hpow.trans ht.1)
    have hi := Chen.inner_primeReciprocal_abel_le hX hp0 hslo hpUpper
      hε hEin
    calc
      ∑ q ∈ Finset.Ioc ⌊X ^ (3 : ℝ)⁻¹⌋₊
          ⌊(X / p) ^ (2 : ℝ)⁻¹⌋₊ with Nat.Prime q,
          Chen.innerAbelWeight X p q * (q : ℝ)⁻¹ ≤
        Chen.outerAbelWeight X p +
          2 * ε * Chen.innerAbelWeight X p
            ((X / p) ^ (2 : ℝ)⁻¹) := hi
      _ ≤ Chen.outerAbelWeight X p + 2 * ε * (3 / Real.log X) := by
        gcongr
        exact Chen.innerAbelWeight_upper_le hX hp0 hpUpper
  rw [intervalTriplePairKernel_eq_nested hx1]
  calc
    ∑ p ∈ middlePrimes x, (p : ℝ)⁻¹ *
        ∑ q ∈ Chen.chenSecondPrimes x p,
          Chen.innerAbelWeight x p q * (q : ℝ)⁻¹ ≤
      ∑ p ∈ middlePrimes x, (p : ℝ)⁻¹ *
        (Chen.outerAbelWeight X p + 2 * ε * (3 / Real.log X)) := by
      apply Finset.sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (hinner p hp)
        (inv_nonneg.mpr (Nat.cast_nonneg p))
    _ = (∑ p ∈ middlePrimes x,
          Chen.outerAbelWeight X p * (p : ℝ)⁻¹) +
        (6 * ε / Real.log X) *
          ∑ p ∈ middlePrimes x, (p : ℝ)⁻¹ := by
      calc
        ∑ p ∈ middlePrimes x, (p : ℝ)⁻¹ *
            (Chen.outerAbelWeight X p + 2 * ε * (3 / Real.log X)) =
          ∑ p ∈ middlePrimes x,
            (Chen.outerAbelWeight X p * (p : ℝ)⁻¹ +
              (6 * ε / Real.log X) * (p : ℝ)⁻¹) := by
            apply Finset.sum_congr rfl
            intro p hp
            ring
        _ = (∑ p ∈ middlePrimes x,
              Chen.outerAbelWeight X p * (p : ℝ)⁻¹) +
            ∑ p ∈ middlePrimes x,
              (6 * ε / Real.log X) * (p : ℝ)⁻¹ :=
          Finset.sum_add_distrib
        _ = _ := by rw [Finset.mul_sum]
    _ ≤ (J / Real.log X +
          2 * ε * Chen.outerAbelWeight X (X ^ (1 / 8 : ℝ))) +
        (6 * ε / Real.log X) * C := by
      have houter := outer_primeReciprocal_abel_eighth_le hX hε
        (fun s hs => hE s (by simpa only [one_div] using hs.1))
      have houterMiddle :
          (∑ p ∈ middlePrimes x,
            Chen.outerAbelWeight X p * (p : ℝ)⁻¹) ≤
            J / Real.log X +
              2 * ε * Chen.outerAbelWeight X (X ^ (1 / 8 : ℝ)) := by
        rw [middlePrimes_eq_floor_interval hx1, smallExponent_eq]
        simpa only [one_div] using houter
      have hmassMiddle :
          (∑ p ∈ middlePrimes x, (p : ℝ)⁻¹) ≤ C := by
        rw [middlePrimes_eq_floor_interval hx1, smallExponent_eq]
        simpa only [one_div] using hmass
      exact add_le_add houterMiddle
        (mul_le_mul_of_nonneg_left hmassMiddle
          (div_nonneg (mul_nonneg (by positivity) hε) hL.le))
    _ ≤ (J / Real.log X + 2 * ε * (2 / Real.log X)) +
        (6 * ε / Real.log X) * C := by
      gcongr
      exact outerAbelWeight_eighth_le hX
    _ = (J + 4 * ε + 6 * ε * C) / Real.log x := by
      dsimp only [X]
      ring

/-- A fixed bound for the outer prime-reciprocal mass. -/
noncomputable def intervalOuterMassBound : ℝ :=
  |Real.log (1 / 3 : ℝ) - Real.log (1 / 8 : ℝ)| + 1

theorem intervalOuterMassBound_pos : 0 < intervalOuterMassBound := by
  unfold intervalOuterMassBound
  positivity

theorem intervalOuterMass_tendsto :
    Tendsto (fun X : ℝ =>
      ∑ p ∈ Finset.Ioc ⌊X ^ (1 / 8 : ℝ)⌋₊
        ⌊X ^ (1 / 3 : ℝ)⌋₊ with Nat.Prime p, (p : ℝ)⁻¹)
      atTop
      (nhds (Real.log (1 / 3 : ℝ) - Real.log (1 / 8 : ℝ))) := by
  have heq : ∀ᶠ X : ℝ in atTop,
      (∑ p ∈ Finset.Ioc ⌊X ^ (1 / 8 : ℝ)⌋₊
        ⌊X ^ (1 / 3 : ℝ)⌋₊ with Nat.Prime p, (p : ℝ)⁻¹) =
      Chen.primeReciprocalSum (X ^ (1 / 3 : ℝ)) -
        Chen.primeReciprocalSum (X ^ (1 / 8 : ℝ)) := by
    filter_upwards [eventually_gt_atTop 1] with X hX
    exact Chen.primeReciprocal_interval_sum_eq
      (Real.one_lt_rpow hX (by norm_num))
      (Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num))
  exact (tendsto_congr' heq).2
    (Chen.primeReciprocal_mertens_power_interval
      (by norm_num) (by norm_num))

theorem eventually_intervalOuterMass_le :
    ∀ᶠ X : ℝ in atTop,
      (∑ p ∈ Finset.Ioc ⌊X ^ (1 / 8 : ℝ)⌋₊
        ⌊X ^ (1 / 3 : ℝ)⌋₊ with Nat.Prime p, (p : ℝ)⁻¹) ≤
      intervalOuterMassBound := by
  have hball := intervalOuterMass_tendsto.eventually
    (Metric.ball_mem_nhds
      (Real.log (1 / 3 : ℝ) - Real.log (1 / 8 : ℝ)) zero_lt_one)
  filter_upwards [hball] with X hX
  rw [Real.dist_eq] at hX
  unfold intervalOuterMassBound
  have hlim := le_abs_self
    (Real.log (1 / 3 : ℝ) - Real.log (1 / 8 : ℝ))
  have hdiff := le_abs_self
    ((∑ p ∈ Finset.Ioc ⌊X ^ (1 / 8 : ℝ)⌋₊
      ⌊X ^ (1 / 3 : ℝ)⌋₊ with Nat.Prime p, (p : ℝ)⁻¹) -
        (Real.log (1 / 3 : ℝ) - Real.log (1 / 8 : ℝ)))
  linarith

/-- The restricted pair kernel has limiting coefficient `J`. -/
theorem eventually_intervalTriplePairKernel_le
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop,
      intervalTriplePairKernel x ≤
        (J + δ) / Real.log (x : ℝ) := by
  let D : ℝ := 4 + 6 * intervalOuterMassBound + 1
  let ε : ℝ := δ / D
  have hD : 0 < D := by
    dsimp only [D]
    nlinarith [intervalOuterMassBound_pos]
  have hε : 0 < ε := div_pos hδ hD
  have herrorReal := Chen.eventually_uniform_error_above_rpow
    (c := (1 / 8 : ℝ)) (by norm_num) hε
  have hcast : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have herror := hcast.eventually herrorReal
  have hmass := hcast.eventually eventually_intervalOuterMass_le
  have herr : 4 * ε + 6 * ε * intervalOuterMassBound ≤ δ := by
    have hratio :
        (4 + 6 * intervalOuterMassBound) / D ≤ 1 := by
      apply (div_le_one hD).2
      dsimp only [D]
      linarith
    calc
      4 * ε + 6 * ε * intervalOuterMassBound =
          δ * ((4 + 6 * intervalOuterMassBound) / D) := by
        dsimp only [ε]
        ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hratio hδ.le
      _ = δ := by ring
  filter_upwards [herror, hmass, eventually_gt_atTop 1] with x hE hM hx
  have hbase := intervalTriplePairKernel_le_of_uniform hx hε.le hE hM
  have hlog : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast hx)
  exact hbase.trans ((div_le_div_iff_of_pos_right hlog).2 (by linarith))

/-! ## Uniform PNT on a dyadic interval -/

theorem chebyshevTheta_isEquivalent :
    Chebyshev.theta ~[atTop] (fun y : ℝ => y) := by
  have hsqrt : Real.sqrt =o[atTop] (fun y : ℝ => y) := by
    have hne : ∀ᶠ y : ℝ in atTop,
        y = 0 → Real.sqrt y = 0 := by
      filter_upwards [eventually_gt_atTop 0] with y hy hzero
      exact absurd hzero hy.ne'
    rw [Asymptotics.isLittleO_iff_tendsto' hne]
    have hquot :
        (fun y : ℝ => Real.sqrt y / y) =ᶠ[atTop]
          (fun y : ℝ => (Real.sqrt y)⁻¹) := by
      filter_upwards [eventually_gt_atTop 0] with y hy
      have hsqrt0 : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
      calc
        Real.sqrt y / y =
            Real.sqrt y / (Real.sqrt y * Real.sqrt y) := by
          congr 1
          exact (Real.mul_self_sqrt hy.le).symm
        _ = (Real.sqrt y)⁻¹ := by field_simp [hsqrt0]
    exact Tendsto.congr' hquot.symm
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
  have hdiff :
      (Chebyshev.psi - Chebyshev.theta) =o[atTop]
        (fun y : ℝ => y) :=
    Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO hsqrt
  have h := Chen.chebyshevPsi_isEquivalent.sub_isLittleO hdiff
  have heq :
      Chebyshev.psi - (Chebyshev.psi - Chebyshev.theta) =
        Chebyshev.theta := by
    funext y
    simp only [Pi.sub_apply]
    ring
  rwa [heq] at h

theorem eventually_abs_theta_sub_self_le
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ y : ℝ in atTop,
      |Chebyshev.theta y - y| ≤ η * y := by
  have hdiff :
      (Chebyshev.theta - fun y : ℝ => y) =o[atTop]
        (fun y : ℝ => y) := chebyshevTheta_isEquivalent
  filter_upwards [hdiff.bound hη, eventually_gt_atTop 0] with y hy hy0
  simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_of_pos hy0] using hy

/-- Primes in `(Y/2,Y]`, with both endpoints rounded down. -/
noncomputable def primeDyadicInterval (Y : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊Y / 2⌋₊ ⌊Y⌋₊).filter Nat.Prime

theorem sum_log_primeDyadicInterval {Y : ℝ} (hY : 0 ≤ Y) :
    (∑ p ∈ primeDyadicInterval Y, Real.log p) =
      Chebyshev.theta Y - Chebyshev.theta (Y / 2) := by
  have hhalf : 0 ≤ Y / 2 := by positivity
  have hfloor : ⌊Y / 2⌋₊ ≤ ⌊Y⌋₊ := by
    apply Nat.floor_mono
    linarith
  have hsubset :
      (Finset.Icc 0 ⌊Y / 2⌋₊).filter Nat.Prime ⊆
        (Finset.Icc 0 ⌊Y⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hfloor⟩, hp.2⟩
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
  rw [← Finset.sum_sdiff_eq_sub hsubset]
  apply Finset.sum_congr
  · ext p
    simp only [primeDyadicInterval, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hpLower, hpUpper⟩, hpPrime⟩
      exact ⟨⟨⟨Nat.zero_le p, hpUpper⟩, hpPrime⟩, by
        rintro ⟨⟨_hp0, hpHalf⟩, _hpPrime⟩
        omega⟩
    · rintro ⟨⟨⟨_hp0, hpUpper⟩, hpPrime⟩, hpNotHalf⟩
      refine ⟨⟨?_, hpUpper⟩, hpPrime⟩
      by_contra hpLower
      exact hpNotHalf ⟨⟨Nat.zero_le p, by omega⟩, hpPrime⟩
  · intro p hp
    rfl

/-- Uniform prime-number-theorem upper bound for a multiplicative interval
of ratio two. -/
theorem eventually_primeDyadicInterval_card_le
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ Y : ℝ in atTop,
      ((primeDyadicInterval Y).card : ℝ) ≤
        (1 / 2 + η) * Y / Real.log Y := by
  have htheta := eventually_abs_theta_sub_self_le (η / 8) (by positivity)
  have hhalfTend : Tendsto (fun Y : ℝ => Y / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hthetaHalf := hhalfTend.eventually htheta
  have hratio :
      Tendsto (fun Y : ℝ => Real.log 2 / Real.log Y) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hratioSmall : ∀ᶠ Y : ℝ in atTop,
      Real.log 2 / Real.log Y < η / 4 :=
    (tendsto_order.mp hratio).2 (η / 4) (by positivity)
  filter_upwards [htheta, hthetaHalf, hratioSmall,
      eventually_gt_atTop 4] with Y hθ hθhalf hratioY hY
  have hY0 : 0 < Y := by linarith
  have hhalf0 : 0 < Y / 2 := by positivity
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlogHalf : 0 < Real.log (Y / 2) :=
    Real.log_pos (by linarith)
  have hθUpper :
      Chebyshev.theta Y ≤ (1 + η / 8) * Y := by
    have hu := (abs_le.mp hθ).2
    linarith
  have hθHalfLower :
      (1 - η / 8) * (Y / 2) ≤ Chebyshev.theta (Y / 2) := by
    have hl := (abs_le.mp hθhalf).1
    linarith
  have hθdiff :
      Chebyshev.theta Y - Chebyshev.theta (Y / 2) ≤
        (1 / 2 + 3 * η / 16) * Y := by
    linarith
  have hcardLog :
      ((primeDyadicInterval Y).card : ℝ) * Real.log (Y / 2) ≤
        Chebyshev.theta Y - Chebyshev.theta (Y / 2) := by
    calc
      ((primeDyadicInterval Y).card : ℝ) * Real.log (Y / 2) =
          ∑ _p ∈ primeDyadicInterval Y, Real.log (Y / 2) := by simp
      _ ≤ ∑ p ∈ primeDyadicInterval Y, Real.log p := by
        apply Finset.sum_le_sum
        intro p hp
        have hpInterval := (Finset.mem_filter.mp hp).1
        have hpLower : Y / 2 < (p : ℝ) :=
          (Nat.floor_lt hhalf0.le).1 (Finset.mem_Ioc.mp hpInterval).1
        exact Real.log_le_log hhalf0 hpLower.le
      _ = Chebyshev.theta Y - Chebyshev.theta (Y / 2) :=
        sum_log_primeDyadicInterval hY0.le
  have hlogRatio :
      Real.log 2 ≤ (η / 4) * Real.log Y := by
    exact (div_le_iff₀ hlogY).1 hratioY.le
  have hlogScale :
      (1 - η / 4) * Real.log Y ≤ Real.log (Y / 2) := by
    rw [Real.log_div hY0.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    linarith
  have hscaled :
      (((primeDyadicInterval Y).card : ℝ) * Real.log Y) *
          (1 - η / 4) ≤
        (1 / 2 + 3 * η / 16) * Y := by
    calc
      (((primeDyadicInterval Y).card : ℝ) * Real.log Y) *
          (1 - η / 4) =
        ((primeDyadicInterval Y).card : ℝ) *
          ((1 - η / 4) * Real.log Y) := by ring
      _ ≤ ((primeDyadicInterval Y).card : ℝ) * Real.log (Y / 2) :=
        mul_le_mul_of_nonneg_left hlogScale (by positivity)
      _ ≤ Chebyshev.theta Y - Chebyshev.theta (Y / 2) := hcardLog
      _ ≤ (1 / 2 + 3 * η / 16) * Y := hθdiff
  have hcoef0 : 0 < 1 - η / 4 := by linarith
  have hcoef :
      (1 / 2 + 3 * η / 16) / (1 - η / 4) ≤ 1 / 2 + η := by
    apply (div_le_iff₀ hcoef0).2
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη1)]
  apply (le_div_iff₀ hlogY).2
  calc
    ((primeDyadicInterval Y).card : ℝ) * Real.log Y ≤
        ((1 / 2 + 3 * η / 16) * Y) / (1 - η / 4) :=
      (le_div_iff₀ hcoef0).2 hscaled
    _ = ((1 / 2 + 3 * η / 16) / (1 - η / 4)) * Y := by ring
    _ ≤ (1 / 2 + η) * Y :=
      mul_le_mul_of_nonneg_right hcoef hY0.le

/-! ## Counting the ordered interval triples -/

/-- Ordered representations with their represented integer retained. -/
noncomputable def orderedTripleWitnesses (x : ℕ) :
    Finset (Σ _m : ℕ, ((ℕ × ℕ) × ℕ)) :=
  (tripleSupport x).sigma fun m => orderedTriples x m

/-- The containing last-prime interval above one admissible pair. -/
noncomputable def intervalPairLastPrimes (x : ℕ) (q : ℕ × ℕ) :
    Finset ℕ :=
  primeDyadicInterval ((x : ℝ) / ((q.1 : ℝ) * q.2))

/-- Pair fibres containing every ordered interval-triple witness. -/
noncomputable def intervalTripleContainers (x : ℕ) :
    Finset (Σ _q : ℕ × ℕ, ℕ) :=
  (intervalTriplePairs x).sigma fun q => intervalPairLastPrimes x q

def orderedTriplePairMap
    (w : Σ _m : ℕ, ((ℕ × ℕ) × ℕ)) : Σ _q : ℕ × ℕ, ℕ :=
  ⟨(w.2.1.1, w.2.1.2), w.2.2⟩

theorem orderedTriplePairMap_mem
    {x : ℕ} {w : Σ _m : ℕ, ((ℕ × ℕ) × ℕ)}
    (hw : w ∈ orderedTripleWitnesses x) :
    orderedTriplePairMap w ∈ intervalTripleContainers x := by
  have hwData := Finset.mem_sigma.mp hw
  have hmSupport := Finset.mem_Icc.mp hwData.1
  have htriple := Finset.mem_filter.mp hwData.2
  have hranges := Finset.mem_product.mp htriple.1
  have habRanges := Finset.mem_product.mp hranges.1
  rcases htriple.2 with
    ⟨haPrime, hbPrime, hcPrime, haLower, haUpper, hbLower,
      hbc, hm⟩
  have haPos : (0 : ℝ) < w.2.1.1 := by exact_mod_cast haPrime.pos
  have hbPos : (0 : ℝ) < w.2.1.2 := by exact_mod_cast hbPrime.pos
  have hcPos : (0 : ℝ) < w.2.2 := by exact_mod_cast hcPrime.pos
  have habPos : 0 < (w.2.1.1 : ℝ) * w.2.1.2 :=
    mul_pos haPos hbPos
  have haLeX : w.2.1.1 ≤ x :=
    (Nat.le_of_lt_succ (Finset.mem_range.mp habRanges.1)).trans hmSupport.2
  have hbLeX : w.2.1.2 ≤ x :=
    (Nat.le_of_lt_succ (Finset.mem_range.mp habRanges.2)).trans hmSupport.2
  have hprodLe : w.2.1.1 * w.2.1.2 * w.2.2 ≤ x := by
    rw [← hm]
    exact hmSupport.2
  have habSqLe : w.2.1.1 * w.2.1.2 * w.2.1.2 ≤ x := by
    exact (Nat.mul_le_mul_left (w.2.1.1 * w.2.1.2) hbc).trans hprodLe
  have habSqLeReal :
      (w.2.1.1 : ℝ) * w.2.1.2 ^ 2 ≤ (x : ℝ) := by
    exact_mod_cast (by simpa [pow_two, mul_assoc] using habSqLe)
  have hbSqLe :
      (w.2.1.2 : ℝ) ^ 2 ≤ (x : ℝ) / w.2.1.1 := by
    exact (le_div_iff₀ haPos).2 (by simpa [mul_comm] using habSqLeReal)
  have hbSqrt :
      (w.2.1.2 : ℝ) ≤
        ((x : ℝ) / w.2.1.1) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply (sq_le_sq₀ hbPos.le (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by positivity)]
    exact hbSqLe
  have hpair : (w.2.1.1, w.2.1.2) ∈ intervalTriplePairs x := by
    unfold intervalTriplePairs
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le haLeX),
          Finset.mem_range.mpr (Nat.lt_succ_of_le hbLeX)⟩,
      haPrime, hbPrime, haLower, haUpper, hbLower, hbSqrt⟩
  let Y : ℝ := (x : ℝ) / ((w.2.1.1 : ℝ) * w.2.1.2)
  have hY0 : 0 ≤ Y := by
    dsimp only [Y]
    positivity
  have hcUpper : (w.2.2 : ℝ) ≤ Y := by
    dsimp only [Y]
    apply (le_div_iff₀ habPos).2
    have hprodLeReal :
        (w.2.1.1 : ℝ) * w.2.1.2 * w.2.2 ≤ (x : ℝ) := by
      exact_mod_cast hprodLe
    nlinarith
  have hxLeTwiceLower : x ≤ 2 * lowerEndpoint x := by
    unfold lowerEndpoint
    omega
  have hxLtTwiceM : x < 2 * w.1 := by
    have hmLower : lowerEndpoint x + 2 ≤ w.1 := by
      simpa only [lowerTripleEndpoint] using hmSupport.1
    omega
  have hcLower : Y / 2 < (w.2.2 : ℝ) := by
    dsimp only [Y]
    rw [div_div]
    apply (div_lt_iff₀ (mul_pos habPos (by norm_num : (0 : ℝ) < 2))).2
    have hxLtTwiceMReal : (x : ℝ) < 2 * w.1 := by
      exact_mod_cast hxLtTwiceM
    rw [hm] at hxLtTwiceMReal
    push_cast at hxLtTwiceMReal
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hxLtTwiceMReal
  have hlast : w.2.2 ∈ intervalPairLastPrimes x (w.2.1.1, w.2.1.2) := by
    unfold intervalPairLastPrimes primeDyadicInterval
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hcPrime⟩
    · exact (Nat.floor_lt (by positivity : 0 ≤ Y / 2)).2 hcLower
    · exact (Nat.le_floor_iff hY0).2 hcUpper
  unfold intervalTripleContainers orderedTriplePairMap
  exact Finset.mem_sigma.mpr ⟨hpair, hlast⟩

theorem orderedTriplePairMap_injective (x : ℕ) :
    Set.InjOn orderedTriplePairMap (orderedTripleWitnesses x) := by
  intro w hw v hv hwv
  have hwData := Finset.mem_sigma.mp hw
  have hvData := Finset.mem_sigma.mp hv
  have hwProduct := (Finset.mem_filter.mp hwData.2).2.2.2.2.2.2.2.2
  have hvProduct := (Finset.mem_filter.mp hvData.2).2.2.2.2.2.2.2.2
  have hpairs : (w.2.1.1, w.2.1.2) = (v.2.1.1, v.2.1.2) :=
    congrArg Sigma.fst hwv
  have hlast : w.2.2 = v.2.2 := congrArg Sigma.snd hwv
  have htriple : w.2 = v.2 := by
    apply Prod.ext
    · exact hpairs
    · exact hlast
  have hm : w.1 = v.1 := by
    calc
      w.1 = w.2.1.1 * w.2.1.2 * w.2.2 := hwProduct
      _ = v.2.1.1 * v.2.1.2 * v.2.2 := by rw [htriple]
      _ = v.1 := hvProduct.symm
  exact Sigma.ext hm (by
    simp only [heq_eq_eq]
    exact htriple)

theorem tripleMass_eq_orderedTripleWitnesses_card (x : ℕ) :
    tripleMass x = ((orderedTripleWitnesses x).card : ℝ) := by
  rw [tripleMass_eq_sum_multiplicity]
  unfold orderedTripleWitnesses tripleMultiplicity
  rw [Finset.card_sigma, Nat.cast_sum]

theorem tripleMass_le_pair_interval_sum (x : ℕ) :
    tripleMass x ≤
      ∑ q ∈ intervalTriplePairs x,
        ((intervalPairLastPrimes x q).card : ℝ) := by
  let f := fun w : {w // w ∈ orderedTripleWitnesses x} =>
    (⟨orderedTriplePairMap w,
      orderedTriplePairMap_mem w.property⟩ :
        {v // v ∈ intervalTripleContainers x})
  have hf : Function.Injective f := by
    intro w v hwv
    apply Subtype.ext
    apply orderedTriplePairMap_injective x w.property v.property
    exact congrArg Subtype.val hwv
  have hcard : (orderedTripleWitnesses x).card ≤
      (intervalTripleContainers x).card := by
    simpa using Fintype.card_le_of_injective f hf
  rw [tripleMass_eq_orderedTripleWitnesses_card]
  have hcardReal :
      ((orderedTripleWitnesses x).card : ℝ) ≤
        (intervalTripleContainers x).card := by
    exact_mod_cast hcard
  calc
    ((orderedTripleWitnesses x).card : ℝ) ≤
        ((intervalTripleContainers x).card : ℝ) := hcardReal
    _ = ∑ q ∈ intervalTriplePairs x,
        ((intervalPairLastPrimes x q).card : ℝ) := by
      unfold intervalTripleContainers
      rw [Finset.card_sigma, Nat.cast_sum]

theorem eventually_intervalPairLastPrimes_card_le
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ x : ℕ in atTop, ∀ q ∈ intervalTriplePairs x,
      ((intervalPairLastPrimes x q).card : ℝ) ≤
        (1 / 2 + η) *
          ((x : ℝ) / ((q.1 : ℝ) * q.2)) /
            Real.log ((x : ℝ) / ((q.1 : ℝ) * q.2)) := by
  rcases Filter.eventually_atTop.1
      (eventually_primeDyadicInterval_card_le η hη hη1) with ⟨A, hA⟩
  have hroot : ∀ᶠ x : ℕ in atTop,
      A ≤ (x : ℝ) ^ (1 / 3 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop A)
  filter_upwards [hroot, eventually_ge_atTop 1] with x hxroot hx
  intro q hq
  have hqChen := intervalTriplePairs_subset_chenPairs hx hq
  have hquot := Chen.rpow_third_lt_pairQuotient hqChen
  unfold intervalPairLastPrimes
  exact hA _ (hxroot.trans hquot.le)

theorem eventually_tripleMass_le_pairKernel
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ x : ℕ in atTop,
      tripleMass x ≤
        (1 / 2 + η) * (x : ℝ) * intervalTriplePairKernel x := by
  filter_upwards [eventually_intervalPairLastPrimes_card_le η hη hη1,
      eventually_ge_atTop 1] with x hprime hx
  calc
    tripleMass x ≤
        ∑ q ∈ intervalTriplePairs x,
          ((intervalPairLastPrimes x q).card : ℝ) :=
      tripleMass_le_pair_interval_sum x
    _ ≤ ∑ q ∈ intervalTriplePairs x,
        (1 / 2 + η) *
          ((x : ℝ) / ((q.1 : ℝ) * q.2)) /
            Real.log ((x : ℝ) / ((q.1 : ℝ) * q.2)) := by
      exact Finset.sum_le_sum fun q hq => hprime q hq
    _ = (1 / 2 + η) * (x : ℝ) * intervalTriplePairKernel x := by
      unfold intervalTriplePairKernel
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      have hqChen := intervalTriplePairs_subset_chenPairs hx hq
      have hquot := Chen.one_lt_pairQuotient hqChen
      have hpPrime := (Finset.mem_filter.mp hq).2.1
      have hqPrime := (Finset.mem_filter.mp hq).2.2.1
      have hprod0 : (q.1 : ℝ) * q.2 ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hpPrime.ne_zero)
          (by exact_mod_cast hqPrime.ne_zero)
      have hlog0 :
          Real.log ((x : ℝ) / ((q.1 : ℝ) * q.2)) ≠ 0 :=
        (Real.log_pos hquot).ne'
      field_simp [hprod0, hlog0]

theorem unorderedFactorMass_le_two_mul_tripleMass (x : ℕ) :
    unorderedFactorMass x ≤ 2 * tripleMass x := by
  rw [unorderedFactorMass_eq, tripleMass_eq_sum_multiplicity]
  calc
    ∑ m ∈ tripleSupport x, (unorderedTripleMultiplicity x m : ℝ) ≤
        ∑ m ∈ tripleSupport x, 2 * (tripleMultiplicity x m : ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      have hnat : unorderedTripleMultiplicity x m ≤
          2 * tripleMultiplicity x m := by
        have hsym := unordered_add_diagonal_eq_two_mul_ordered x m
        omega
      exact_mod_cast hnat
    _ = 2 * ∑ m ∈ tripleSupport x,
        (tripleMultiplicity x m : ℝ) := by
      rw [Finset.mul_sum]

theorem eventually_unorderedFactorMass_le_pairKernel
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ x : ℕ in atTop,
      unorderedFactorMass x ≤
        (1 + 2 * η) * (x : ℝ) * intervalTriplePairKernel x := by
  filter_upwards [eventually_tripleMass_le_pairKernel η hη hη1]
    with x hx
  calc
    unorderedFactorMass x ≤ 2 * tripleMass x :=
      unorderedFactorMass_le_two_mul_tripleMass x
    _ ≤ 2 * ((1 / 2 + η) * (x : ℝ) *
        intervalTriplePairKernel x) := mul_le_mul_of_nonneg_left hx (by norm_num)
    _ = (1 + 2 * η) * (x : ℝ) * intervalTriplePairKernel x := by ring

/-- Parametric triple-count asymptotic.  Both positive parameters can be
chosen independently in the terminal error budget. -/
theorem eventually_unorderedFactorMass_upper
    (η ε : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      unorderedFactorMass x ≤
        (1 + 2 * η) * (J + ε) *
          ((x : ℝ) / Real.log (x : ℝ)) := by
  filter_upwards [eventually_unorderedFactorMass_le_pairKernel η hη hη1,
      eventually_intervalTriplePairKernel_le ε hε,
      eventually_ge_atTop 1] with x hmass hkernel hx
  have hfactor : 0 ≤ (1 + 2 * η) * (x : ℝ) := by positivity
  calc
    unorderedFactorMass x ≤
        (1 + 2 * η) * (x : ℝ) * intervalTriplePairKernel x := hmass
    _ ≤ (1 + 2 * η) * (x : ℝ) *
        ((J + ε) / Real.log (x : ℝ)) :=
      mul_le_mul_of_nonneg_left hkernel hfactor
    _ = (1 + 2 * η) * (J + ε) *
        ((x : ℝ) / Real.log (x : ℝ)) := by ring

/-- Epsilon form of the interval triple-count asymptotic. -/
theorem eventually_unorderedFactorMass_le_J
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      unorderedFactorMass x ≤
        (J + ε) * ((x : ℝ) / Real.log (x : ℝ)) := by
  let ρ : ℝ := min (ε / 8) (1 / 4)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hρε : ρ ≤ ε / 8 := min_le_left _ _
  have hρquarter : ρ ≤ 1 / 4 := min_le_right _ _
  have hJle : J ≤ 3 / 8 := J_lt_three_eighths.le
  have hJ0 : 0 ≤ J := J_nonneg
  have htwoρJ : 2 * ρ * J ≤ 3 * ρ / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hJle hρ.le]
  have htwoρsq : 2 * ρ ^ 2 ≤ ρ / 2 := by
    nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρquarter)]
  have hcoeff : (1 + 2 * ρ) * (J + ρ) ≤ J + ε := by
    have hρeps : 9 * ρ / 4 ≤ ε := by nlinarith
    nlinarith
  filter_upwards [eventually_unorderedFactorMass_upper ρ ρ hρ hρ1 hρ,
      eventually_gt_atTop 1] with x hx hx1
  have hscale : 0 ≤ (x : ℝ) / Real.log (x : ℝ) := by
    positivity
  exact hx.trans (mul_le_mul_of_nonneg_right hcoeff hscale)

/-- The ordered switching term has the exact normalized coefficient
`J/(2*levelExponent)`. -/
theorem eventually_A₃_upper
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop,
      A₃ x ≤
        (J / (2 * levelExponent) + δ) * mainScale x := by
  let D : ℝ := 11 * twinConst + 2
  let ρ : ℝ := min 1 (4 * δ * twinConst / D)
  have hD : 0 < D := by
    dsimp only [D]
    nlinarith [twinConst_pos]
  have hratio : 0 < 4 * δ * twinConst / D :=
    div_pos (mul_pos (mul_pos (by norm_num) hδ) twinConst_pos) hD
  have hρ : 0 < ρ := lt_min zero_lt_one hratio
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρratio : ρ ≤ 4 * δ * twinConst / D := min_le_right _ _
  have hDρ : D * ρ ≤ 4 * δ * twinConst := by
    have h := (le_div_iff₀ hD).1 hρratio
    nlinarith
  have hα : 0 < levelExponent := by
    unfold levelExponent
    norm_num
  have hfour : 4 / levelExponent ≤ 9 := by
    unfold levelExponent
    norm_num
  have hJ0 : 0 ≤ J := J_nonneg
  have hJ1 : J ≤ 1 := J_lt_three_eighths.le.trans (by norm_num)
  have hprod :
      (4 / levelExponent + ρ) * (J + ρ) ≤
        (4 / levelExponent) * J + 11 * ρ := by
    have hfirst : (4 / levelExponent) * ρ ≤ 9 * ρ :=
      mul_le_mul_of_nonneg_right hfour hρ.le
    have hsecond : ρ * J ≤ ρ :=
      (mul_le_mul_of_nonneg_left hJ1 hρ.le).trans_eq (mul_one ρ)
    have hthird : ρ ^ 2 ≤ ρ := by
      nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρ1)]
    nlinarith
  have hcoeff :
      (((4 / levelExponent + ρ) * twinConst) * (J + ρ) +
          2 * ρ) / 2 ≤
        2 * J / levelExponent * twinConst + 4 * δ * twinConst := by
    have hprodTwin := mul_le_mul_of_nonneg_right hprod twinConst_pos.le
    have hmain :
        (((4 / levelExponent + ρ) * twinConst) * (J + ρ) + 2 * ρ) ≤
          (4 / levelExponent * J) * twinConst + D * ρ := by
      calc
        ((4 / levelExponent + ρ) * twinConst) * (J + ρ) + 2 * ρ =
            ((4 / levelExponent + ρ) * (J + ρ)) * twinConst + 2 * ρ := by
          ring
        _ ≤ (4 / levelExponent * J + 11 * ρ) * twinConst + 2 * ρ :=
          add_le_add hprodTwin le_rfl
        _ = (4 / levelExponent * J) * twinConst + D * ρ := by
          dsimp only [D]
          ring
    have hmain' :
        (((4 / levelExponent + ρ) * twinConst) * (J + ρ) + 2 * ρ) ≤
          (4 / levelExponent * J) * twinConst + 4 * δ * twinConst :=
      hmain.trans (add_le_add le_rfl hDρ)
    calc
      (((4 / levelExponent + ρ) * twinConst) * (J + ρ) + 2 * ρ) / 2 ≤
          ((4 / levelExponent * J) * twinConst + 4 * δ * twinConst) / 2 :=
        div_le_div_of_nonneg_right hmain' (by norm_num)
      _ ≤ 2 * J / levelExponent * twinConst + 4 * δ * twinConst := by
        field_simp [hα.ne']
        nlinarith [mul_pos hδ twinConst_pos]
  have hdiag := diagonalA₃_isLittleO.bound hρ
  filter_upwards [eventually_unorderedFactorMass_le_J ρ hρ,
      eventually_unorderedA₃_upper ρ hρ, hdiag,
      eventually_gt_atTop 1] with x hmass hunordered hdiag hx
  have hlog : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast hx)
  have hscale : 0 ≤ (x : ℝ) / Real.log (x : ℝ) := by positivity
  have hdiag' : diagonalA₃ x ≤
      ρ * ((x : ℝ) / Real.log (x : ℝ)) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (diagonalA₃_nonneg x)] at hdiag
    rw [Real.norm_eq_abs, abs_of_nonneg hscale] at hdiag
    exact hdiag
  have hsieveCoeff :
      0 ≤ (4 / levelExponent + ρ) * twinConst :=
    mul_nonneg
      (add_nonneg (div_nonneg (by norm_num) hα.le) hρ.le)
      twinConst_pos.le
  have hunordered' : unorderedA₃ x ≤
      (((4 / levelExponent + ρ) * twinConst) * (J + ρ) + ρ) *
        ((x : ℝ) / Real.log (x : ℝ)) := by
    calc
      unorderedA₃ x ≤
          ((4 / levelExponent + ρ) * twinConst) *
              unorderedFactorMass x +
            ρ * ((x : ℝ) / Real.log (x : ℝ)) := hunordered
      _ ≤ ((4 / levelExponent + ρ) * twinConst) *
              ((J + ρ) * ((x : ℝ) / Real.log (x : ℝ))) +
            ρ * ((x : ℝ) / Real.log (x : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hmass hsieveCoeff) le_rfl
      _ = (((4 / levelExponent + ρ) * twinConst) * (J + ρ) + ρ) *
          ((x : ℝ) / Real.log (x : ℝ)) := by ring
  calc
    A₃ x ≤ unorderedA₃ x / 2 + diagonalA₃ x / 2 :=
      A₃_le_unorderedA₃_div_two_add_diagonalA₃_div_two x
    _ ≤ ((((4 / levelExponent + ρ) * twinConst) * (J + ρ) + ρ) *
          ((x : ℝ) / Real.log (x : ℝ))) / 2 +
        (ρ * ((x : ℝ) / Real.log (x : ℝ))) / 2 :=
      add_le_add (div_le_div_of_nonneg_right hunordered' (by norm_num))
        (div_le_div_of_nonneg_right hdiag' (by norm_num))
    _ = ((((4 / levelExponent + ρ) * twinConst) * (J + ρ) +
          2 * ρ) / 2) *
        ((x : ℝ) / Real.log (x : ℝ)) := by ring
    _ ≤ (2 * J / levelExponent * twinConst + 4 * δ * twinConst) *
        ((x : ℝ) / Real.log (x : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoeff hscale
    _ = (J / (2 * levelExponent) + δ) * mainScale x := by
      unfold mainScale
      field_simp [hα.ne']
      ring

end Chen.DyadicInterval
