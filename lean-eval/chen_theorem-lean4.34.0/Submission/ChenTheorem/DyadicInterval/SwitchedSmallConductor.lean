import Submission.ChenTheorem.DyadicInterval.SwitchedConductorAssembly
import Submission.ChenTheorem.Lemma6.ZeroFreeRegion
import Mathlib.NumberTheory.AbelSummation

set_option autoImplicit false

open Filter Real Finset
open scoped Classical

namespace Chen.DyadicInterval

open Chen.BombieriVinogradov

/-!
# Small-conductor switched twists

The existing Siegel--Walfisz theorem controls a von-Mangoldt weighted
primitive-character prefix.  We first remove the proper-prime-power part,
then use finite summation by parts to control unweighted prime intervals.
-/

/-- Logarithmically weighted prime-character prefix. -/
noncomputable def primeThetaTwist {q : ℕ}
    (N : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Icc 1 N,
    if n.Prime then (Real.log n : ℂ) * χ n else 0

/-- Unweighted prime-character prefix. -/
noncomputable def primeCountTwist {q : ℕ}
    (N : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Icc 1 N, if n.Prime then χ n else 0

/-- Removing proper prime powers from a twisted von-Mangoldt prefix costs
at most the corresponding untwisted mass. -/
theorem norm_twistedPsi_sub_primeThetaTwist_le
    {q : ℕ} (N : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖twistedPsi N χ - primeThetaTwist N χ‖ ≤
      nonprimeMangoldtPrefix N := by
  rw [twistedPsi, primeThetaTwist, ← Finset.sum_sub_distrib]
  calc
    ‖∑ n ∈ Icc 1 N,
        ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n -
          if n.Prime then (Real.log n : ℂ) * χ n else 0)‖ ≤
        ∑ n ∈ Icc 1 N,
          ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ n -
            if n.Prime then (Real.log n : ℂ) * χ n else 0‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N,
          if n.Prime then 0 else ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n hn
      by_cases hp : n.Prime
      · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
      · simp only [hp, ite_false, sub_zero, norm_mul,
          Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
          (DirichletCharacter.norm_le_one χ n)
    _ = nonprimeMangoldtPrefix N := by rfl

theorem norm_twistedPsi_sub_primeThetaTwist_le_sqrt
    {q : ℕ} {N : ℕ} (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ q) :
    ‖twistedPsi N χ - primeThetaTwist N χ‖ ≤
      2 * Real.sqrt N * Real.log N := by
  calc
    ‖twistedPsi N χ - primeThetaTwist N χ‖ ≤
        nonprimeMangoldtPrefix N :=
      norm_twistedPsi_sub_primeThetaTwist_le N χ
    _ = Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) :=
      nonprimeMangoldtPrefix_eq N
    _ ≤ 2 * Real.sqrt N * Real.log N :=
      Chebyshev.psi_sub_theta_le (by exact_mod_cast hN)

/-- Siegel--Walfisz remains valid after restricting the von-Mangoldt sum to
prime arguments. -/
theorem norm_primeThetaTwist_smallConductor_bound
    (K R : ℕ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        2 ≤ q → (q : ℝ) ≤ Real.log (x : ℝ) ^ R →
          χ.IsPrimitive →
          ‖primeThetaTwist x χ‖ ≤
            C * (x : ℝ) / Real.log (x : ℝ) ^ K := by
  obtain ⟨C, hC, hpsi⟩ :=
    norm_twistedPsi_smallConductor_bound
      Chen.primitive_zero_free_region K R hR
  have habsorb := Chen.eventually_const_mul_log_pow_le_rpow
    2 (K + 1) (show (0 : ℝ) < 1 / 2 by norm_num)
  have hlog : ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  refine ⟨C + 1, add_pos hC zero_lt_one, ?_⟩
  filter_upwards [hpsi, habsorb, hlog, eventually_ge_atTop 2] with
      x hpsi habsorb hlog hx
  intro q _ χ hq hqR hχ
  have hxpos : (0 : ℝ) < x := by positivity
  have hlogpos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlog
  have hsqrtpos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hxpos
  have hprimePower :
      2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) ≤
        (x : ℝ) / Real.log (x : ℝ) ^ K := by
    apply (le_div_iff₀ (pow_pos hlogpos K)).2
    calc
      (2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ)) *
          Real.log (x : ℝ) ^ K =
        Real.sqrt (x : ℝ) *
          (2 * Real.log (x : ℝ) ^ (K + 1)) := by
        rw [pow_succ]
        ring
      _ ≤ Real.sqrt (x : ℝ) *
          (x : ℝ) ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left habsorb (Real.sqrt_nonneg _)
      _ = (x : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hxpos.le]
  have htheta :
      ‖primeThetaTwist x χ‖ ≤
        ‖twistedPsi x χ‖ +
          ‖twistedPsi x χ - primeThetaTwist x χ‖ := by
    calc
      ‖primeThetaTwist x χ‖ =
          ‖twistedPsi x χ -
            (twistedPsi x χ - primeThetaTwist x χ)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  calc
    ‖primeThetaTwist x χ‖ ≤
        ‖twistedPsi x χ‖ +
          ‖twistedPsi x χ - primeThetaTwist x χ‖ := htheta
    _ ≤ C * (x : ℝ) / Real.log (x : ℝ) ^ K +
          2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) :=
      add_le_add (hpsi q χ hq hqR hχ)
        (norm_twistedPsi_sub_primeThetaTwist_le_sqrt (by omega) χ)
    _ ≤ C * (x : ℝ) / Real.log (x : ℝ) ^ K +
          (x : ℝ) / Real.log (x : ℝ) ^ K :=
      add_le_add le_rfl hprimePower
    _ = (C + 1) * (x : ℝ) /
          Real.log (x : ℝ) ^ K := by ring

private theorem sum_Ioc_sub_succ_eq
    (f : ℕ → ℝ) {m N : ℕ} (hmN : m < N) :
    (∑ i ∈ Ioc m (N - 1), (f i - f (i + 1))) =
      f (m + 1) - f N := by
  have hsubset : range (m + 1) ⊆ range N := by
    exact Finset.range_mono (Nat.succ_le_iff.mpr hmN)
  have hset : Ioc m (N - 1) = range N \ range (m + 1) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]
    omega
  have htel (n : ℕ) :
      (∑ i ∈ range n, (f i - f (i + 1))) = f 0 - f n := by
    calc
      (∑ i ∈ range n, (f i - f (i + 1))) =
          -(∑ i ∈ range n, (f (i + 1) - f i)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = -(f n - f 0) := by rw [Finset.sum_range_sub]
      _ = f 0 - f n := by ring
  rw [hset, Finset.sum_sdiff_eq_sub hsubset, htel, htel]
  ring

/-- Finite Abel summation: a uniform logarithmically weighted prime-prefix
bound controls every prime interval beginning beyond `3`. -/
theorem norm_primeCountTwist_Ioc_le_of_theta_prefix
    {q m N : ℕ} (χ : DirichletCharacter ℂ q)
    (hm : 3 ≤ m) (hmN : m < N) {B : ℝ} (hB : 0 ≤ B)
    (hprefix : ∀ j : ℕ, m ≤ j → j ≤ N →
      ‖primeThetaTwist j χ‖ ≤ B) :
    ‖∑ n ∈ Ioc m N, if n.Prime then χ n else 0‖ ≤ 3 * B := by
  let f : ℕ → ℂ := fun n => (Real.log (n : ℝ) : ℂ)⁻¹
  let g : ℕ → ℂ := fun n =>
    if n.Prime then (Real.log (n : ℝ) : ℂ) * χ n else 0
  let fR : ℕ → ℝ := fun n => (Real.log (n : ℝ))⁻¹
  have hlogm : 1 ≤ Real.log (m : ℝ) := by
    have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
    exact (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < m by omega))).2
      (Real.exp_one_lt_d9.le.trans (by linarith))
  have hlogmpos : 0 < Real.log (m : ℝ) := zero_lt_one.trans_le hlogm
  have hlog_mono {a b : ℕ} (ha : m ≤ a) (hab : a ≤ b) :
      Real.log (a : ℝ) ≤ Real.log (b : ℝ) := by
    exact Real.log_le_log
      (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast hab)
  have hfR_nonneg {j : ℕ} (hj : m ≤ j) : 0 ≤ fR j := by
    dsimp only [fR]
    exact inv_nonneg.mpr
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ j by omega)))
  have hfR_le_one {j : ℕ} (hj : m ≤ j) : fR j ≤ 1 := by
    dsimp only [fR]
    have hlogj : 1 ≤ Real.log (j : ℝ) :=
      hlogm.trans (hlog_mono (a := m) (b := j) le_rfl hj)
    exact (inv_le_one₀ (zero_lt_one.trans_le hlogj)).2 hlogj
  have hfR_antitone {a b : ℕ} (ha : m ≤ a) (hab : a ≤ b) :
      fR b ≤ fR a := by
    have hloga : 0 < Real.log (a : ℝ) :=
      hlogmpos.trans_le (hlog_mono (a := m) (b := a) le_rfl ha)
    have hlogb : 0 < Real.log (b : ℝ) := hloga.trans_le (hlog_mono ha hab)
    exact (inv_le_inv₀ hlogb hloga).2 (hlog_mono ha hab)
  have hG (j : ℕ) :
      (∑ n ∈ range (j + 1), g n) = primeThetaTwist j χ := by
    rw [show range (j + 1) = insert 0 (Icc 1 j) by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega]
    rw [Finset.sum_insert (by simp)]
    simp only [g, Nat.not_prime_zero, ite_false, zero_add, primeThetaTwist]
  have hleft :
      (∑ n ∈ Ioc m N, f n * g n) =
        ∑ n ∈ Ioc m N, if n.Prime then χ n else 0 := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnpos : 1 < n :=
      (show 1 < m by omega).trans_le (Finset.mem_Ioc.mp hn).1.le
    by_cases hp : n.Prime
    · have hlogne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr
          (Real.log_pos (by exact_mod_cast hnpos)).ne'
      dsimp only [f, g]
      rw [ite_eq_left hp, ite_eq_left hp, ← mul_assoc, inv_mul_cancel₀ hlogne,
        one_mul]
    · simp [g, hp]
  have habel := Finset.sum_Ioc_by_parts f g hmN
  simp only [smul_eq_mul] at habel
  rw [hG N, hG m] at habel
  simp_rw [hG] at habel
  have hnormf {j : ℕ} (hj : m ≤ j) : ‖f j‖ = fR j := by
    dsimp only [f, fR]
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by
        exact_mod_cast (show 1 ≤ j by omega)))]
  have hf_eq (j : ℕ) : f j = (fR j : ℂ) := by
    simp only [f, fR, Complex.ofReal_inv]
  have hdelta (i : ℕ) (hi : i ∈ Ioc m (N - 1)) :
      ‖f (i + 1) - f i‖ = fR i - fR (i + 1) := by
    have him : m ≤ i := (Finset.mem_Ioc.mp hi).1.le
    have hmono := hfR_antitone him (Nat.le_succ i)
    rw [hf_eq, hf_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hmono)]
    ring
  have hvariation :
      (∑ i ∈ Ioc m (N - 1), (fR i - fR (i + 1))) ≤ 1 := by
    rw [sum_Ioc_sub_succ_eq fR hmN]
    have hmOne := hfR_le_one (show m ≤ m + 1 by omega)
    have hNnonneg := hfR_nonneg hmN.le
    linarith
  rw [← hleft, habel]
  calc
    ‖f N * primeThetaTwist N χ - f (m + 1) * primeThetaTwist m χ -
        ∑ i ∈ Ioc m (N - 1),
          (f (i + 1) - f i) * primeThetaTwist i χ‖ ≤
        ‖f N * primeThetaTwist N χ‖ +
          ‖f (m + 1) * primeThetaTwist m χ‖ +
          ‖∑ i ∈ Ioc m (N - 1),
            (f (i + 1) - f i) * primeThetaTwist i χ‖ := by
      calc
        _ ≤ ‖f N * primeThetaTwist N χ -
              f (m + 1) * primeThetaTwist m χ‖ +
              ‖∑ i ∈ Ioc m (N - 1),
                (f (i + 1) - f i) * primeThetaTwist i χ‖ :=
          norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_sub_le _ _
    _ ≤ 1 * B + 1 * B +
          ∑ i ∈ Ioc m (N - 1), (fR i - fR (i + 1)) * B := by
      gcongr
      · rw [norm_mul, hnormf hmN.le]
        exact mul_le_mul (hfR_le_one hmN.le)
          (hprefix N hmN.le le_rfl) (norm_nonneg _)
          (by norm_num)
      · rw [norm_mul, hnormf (show m ≤ m + 1 by omega)]
        exact mul_le_mul (hfR_le_one (show m ≤ m + 1 by omega))
          (hprefix m le_rfl hmN.le) (norm_nonneg _) (by norm_num)
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => by
          have hiData := Finset.mem_Ioc.mp hi
          rw [norm_mul, hdelta i hi]
          exact mul_le_mul_of_nonneg_left
            (hprefix i hiData.1.le (hiData.2.trans (Nat.sub_le N 1)))
            (sub_nonneg.mpr
              (hfR_antitone hiData.1.le (Nat.le_succ i))))
    _ = B + B +
          (∑ i ∈ Ioc m (N - 1), (fR i - fR (i + 1))) * B := by
      rw [← Finset.sum_mul]
      ring
    _ ≤ B + B + 1 * B := by gcongr
    _ = 3 * B := by ring

/-- Uniform unweighted prime-interval cancellation at polylogarithmic
conductor.  The interval may move with `x`, provided its left endpoint is at
least `x^(1/4)`. -/
theorem norm_primeCountTwist_Ioc_smallConductor_bound
    (K R : ℕ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        2 ≤ q → q ≤ bvPolylogCutoff R x → χ.IsPrimitive →
          ∀ m N : ℕ,
            (x : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) →
            m < N → N ≤ x →
              ‖∑ n ∈ Ioc m N, if n.Prime then χ n else 0‖ ≤
                C * (N : ℝ) / Real.log (x : ℝ) ^ K := by
  obtain ⟨C, hC, htheta⟩ :=
    norm_primeThetaTwist_smallConductor_bound K (2 * R) (by omega)
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp htheta
  have hrpow : ∀ᶠ x : ℕ in atTop,
      (J : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 4) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop J
  have hlogLarge : ∀ᶠ x : ℕ in atTop, 48 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 48)
  refine ⟨3 * C * 4 ^ K, mul_pos (mul_pos (by norm_num) hC)
    (pow_pos (by norm_num) K), ?_⟩
  filter_upwards [hrpow, hlogLarge, eventually_ge_atTop 2] with
      x hrpow hlogLarge hx
  intro q _ χ hq hqCut hχ m N hmLower hmN hNx
  have hxone : 1 ≤ x := by omega
  have hxpos : (0 : ℝ) < x := by positivity
  have hlogx : 1 ≤ Real.log (x : ℝ) := by linarith
  have hlogxpos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlogx
  have hmJReal : (J : ℝ) ≤ m := hrpow.trans hmLower
  have hmJ : J ≤ m := by exact_mod_cast hmJReal
  have hmThree : 3 ≤ m := by
    have hmLowerOne : (1 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by exact_mod_cast hxone) (by norm_num)
    have hmOne : 1 ≤ m := by exact_mod_cast hmLowerOne.trans hmLower
    have hlogmQuarter :
        (1 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log (m : ℝ) := by
      have hmono := Real.log_le_log (Real.rpow_pos_of_pos hxpos _)
        hmLower
      rw [Real.log_rpow hxpos] at hmono
      exact hmono
    have : 1 < Real.log (m : ℝ) := by linarith
    by_contra hm3
    have hmSmall : m ≤ 2 := by omega
    have hlogTwo : Real.log (m : ℝ) ≤ Real.log 2 :=
      Real.log_le_log (by exact_mod_cast hmOne) (by exact_mod_cast hmSmall)
    linarith [Real.log_two_lt_d9]
  let B : ℝ := C * 4 ^ K * (N : ℝ) / Real.log (x : ℝ) ^ K
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hprefix : ∀ j : ℕ, m ≤ j → j ≤ N →
      ‖primeThetaTwist j χ‖ ≤ B := by
    intro j hmj hjN
    have hjJ : J ≤ j := hmJ.trans hmj
    have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hjLower : (x : ℝ) ^ ((1 : ℝ) / 4) ≤ (j : ℝ) :=
      hmLower.trans (by exact_mod_cast hmj)
    have hlogQuarter :
        (1 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log (j : ℝ) := by
      have hmono := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hjLower
      rw [Real.log_rpow hxpos] at hmono
      exact hmono
    have hlogj : 12 ≤ Real.log (j : ℝ) := by linarith
    have hlogjpos : 0 < Real.log (j : ℝ) := by linarith
    have hlogCompare :
        Real.log (x : ℝ) ≤ 4 * Real.log (j : ℝ) := by linarith
    have hcut := bvPolylogCutoff_cast_le R hxone hlogx
    have hqReal : (q : ℝ) ≤ bvPolylogCutoff R x := by exact_mod_cast hqCut
    have hconductor :
        (q : ℝ) ≤ Real.log (j : ℝ) ^ (2 * R) := by
      calc
        (q : ℝ) ≤ (bvPolylogCutoff R x : ℝ) := hqReal
        _ ≤ 3 ^ R * Real.log (x : ℝ) ^ R := hcut
        _ ≤ 3 ^ R * (4 * Real.log (j : ℝ)) ^ R := by
          gcongr
        _ = 12 ^ R * Real.log (j : ℝ) ^ R := by
          rw [mul_pow]
          calc
            3 ^ R * (4 ^ R * Real.log (j : ℝ) ^ R) =
                (3 ^ R * 4 ^ R) * Real.log (j : ℝ) ^ R := by ring
            _ = (3 * 4 : ℝ) ^ R * Real.log (j : ℝ) ^ R := by
              rw [mul_pow]
            _ = 12 ^ R * Real.log (j : ℝ) ^ R := by norm_num
        _ ≤ Real.log (j : ℝ) ^ R * Real.log (j : ℝ) ^ R := by
          gcongr
        _ = Real.log (j : ℝ) ^ (2 * R) := by
          rw [← pow_add]
          congr 1
          omega
    have hthetaJ := hJ j hjJ q χ hq hconductor hχ
    have hpowCompare :
        Real.log (x : ℝ) ^ K ≤
          4 ^ K * Real.log (j : ℝ) ^ K := by
      calc
        Real.log (x : ℝ) ^ K ≤
            (4 * Real.log (j : ℝ)) ^ K :=
          pow_le_pow_left₀ (by positivity) hlogCompare K
        _ = 4 ^ K * Real.log (j : ℝ) ^ K := by rw [mul_pow]
    have hratio :
        (j : ℝ) / Real.log (j : ℝ) ^ K ≤
          (4 ^ K * (N : ℝ)) / Real.log (x : ℝ) ^ K := by
      rw [div_le_div_iff₀ (pow_pos hlogjpos K) (pow_pos hlogxpos K)]
      calc
        (j : ℝ) * Real.log (x : ℝ) ^ K ≤
            (N : ℝ) * Real.log (x : ℝ) ^ K := by
          gcongr
        _ ≤ (N : ℝ) * (4 ^ K * Real.log (j : ℝ) ^ K) := by
          gcongr
        _ = (4 ^ K * (N : ℝ)) * Real.log (j : ℝ) ^ K := by ring
    calc
      ‖primeThetaTwist j χ‖ ≤
          C * (j : ℝ) / Real.log (j : ℝ) ^ K := hthetaJ
      _ ≤ C * ((4 ^ K * (N : ℝ)) /
          Real.log (x : ℝ) ^ K) := by
        simpa only [mul_div_assoc] using
          (mul_le_mul_of_nonneg_left hratio hC.le)
      _ = B := by dsimp only [B]; ring
  have habel := norm_primeCountTwist_Ioc_le_of_theta_prefix
    χ hmThree hmN hB hprefix
  calc
    ‖∑ n ∈ Ioc m N, if n.Prime then χ n else 0‖ ≤ 3 * B := habel
    _ = (3 * C * 4 ^ K) * (N : ℝ) /
        Real.log (x : ℝ) ^ K := by
      dsimp only [B]
      ring

/-! ## Grouping the final prime into one moving interval -/

/-- The integral cutoff for the final prime variable. -/
noncomputable def unorderedLastPrimeFloor (x : ℕ) : ℕ :=
  ⌊(x : ℝ) ^ ((1 : ℝ) / 3)⌋₊

/-- Strict lower endpoint for the final prime after fixing the product `u`
of the first two primes. -/
noncomputable def unorderedLastPrimeIntervalLower (x u : ℕ) : ℕ :=
  max (unorderedLastPrimeFloor x) ((lowerTripleEndpoint x - 1) / u)

/-- Upper endpoint for the final prime after fixing the product `u`. -/
def unorderedLastPrimeIntervalUpper (x u : ℕ) : ℕ := x / u

/-- The last-prime and shifted-product conditions form exactly one natural
number interval once the first pair product is fixed. -/
theorem mem_unorderedLastPrime_and_tripleSupport_iff
    {x u n : ℕ} (hu : 0 < u) :
    n ∈ unorderedLastPrimes x ∧ u * n ∈ tripleSupport x ↔
      n.Prime ∧
        n ∈ Ioc (unorderedLastPrimeIntervalLower x u)
          (unorderedLastPrimeIntervalUpper x u) := by
  have hcutoffNonneg :
      0 ≤ (x : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_nonneg (Nat.cast_nonneg x) _
  have hlowerPos : 0 < lowerTripleEndpoint x := by
    unfold lowerTripleEndpoint lowerEndpoint
    omega
  unfold unorderedLastPrimes tripleSupport
    unorderedLastPrimeIntervalLower unorderedLastPrimeIntervalUpper
    unorderedLastPrimeFloor
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc,
    Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hnRange, hnPrime, hnCutoff⟩, hnLower, hnUpper⟩
    have hfloor :
        ⌊(x : ℝ) ^ ((1 : ℝ) / 3)⌋₊ < n :=
      (Nat.floor_lt hcutoffNonneg).2 hnCutoff
    have hquotient : (lowerTripleEndpoint x - 1) / u < n := by
      apply (Nat.div_lt_iff_lt_mul hu).2
      have : lowerTripleEndpoint x - 1 < u * n := by omega
      simpa [mul_comm] using this
    have hdiv : n ≤ x / u := by
      apply (Nat.le_div_iff_mul_le hu).2
      simpa [mul_comm] using hnUpper
    exact ⟨hnPrime, ⟨by omega, hdiv⟩⟩
  · rintro ⟨hnPrime, hnLower, hnUpper⟩
    have hfloor :
        ⌊(x : ℝ) ^ ((1 : ℝ) / 3)⌋₊ < n := by
      exact lt_of_le_of_lt (le_max_left _ _) hnLower
    have hnCutoff : (x : ℝ) ^ ((1 : ℝ) / 3) < n :=
      (Nat.floor_lt hcutoffNonneg).1 hfloor
    have hquotient : (lowerTripleEndpoint x - 1) / u < n :=
      lt_of_le_of_lt (le_max_right _ _) hnLower
    have hnProductLower : lowerTripleEndpoint x ≤ u * n := by
      have hstrict := (Nat.div_lt_iff_lt_mul hu).1 hquotient
      have : lowerTripleEndpoint x - 1 < u * n := by
        simpa [mul_comm] using hstrict
      omega
    have hnProductUpper : u * n ≤ x := by
      simpa [mul_comm] using (Nat.le_div_iff_mul_le hu).1 hnUpper
    have hnLeX : n ≤ x := by
      exact hnUpper.trans (Nat.div_le_self x u)
    exact ⟨⟨by omega, hnPrime, hnCutoff⟩,
      hnProductLower, hnProductUpper⟩

/-- The integral final-prime cutoff is eventually beyond `x^(1/4)`, leaving
room to use a uniform small-conductor prime-interval estimate. -/
theorem eventually_rpow_quarter_le_unorderedLastPrimeFloor :
    ∀ᶠ x : ℕ in atTop,
      (x : ℝ) ^ ((1 : ℝ) / 4) ≤
        (unorderedLastPrimeFloor x : ℝ) := by
  have hgap := Chen.eventually_const_mul_rpow_le_rpow
    2 (show (1 : ℝ) / 4 < 1 / 3 by norm_num)
  filter_upwards [hgap, eventually_ge_atTop 1] with x hgap hx
  have hxOne : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hquarterOne :
      (1 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow hxOne (by norm_num)
  have hfloorUpper :
      (x : ℝ) ^ ((1 : ℝ) / 3) <
        (unorderedLastPrimeFloor x : ℝ) + 1 := by
    unfold unorderedLastPrimeFloor
    exact_mod_cast Nat.lt_floor_add_one
      ((x : ℝ) ^ ((1 : ℝ) / 3))
  linarith

theorem eventually_rpow_quarter_le_unorderedLastPrimeIntervalLower :
    ∀ᶠ x : ℕ in atTop, ∀ u : ℕ,
      (x : ℝ) ^ ((1 : ℝ) / 4) ≤
        (unorderedLastPrimeIntervalLower x u : ℝ) := by
  filter_upwards [eventually_rpow_quarter_le_unorderedLastPrimeFloor] with
      x hx
  intro u
  exact hx.trans (by
    exact_mod_cast (le_max_left (unorderedLastPrimeFloor x)
      ((lowerTripleEndpoint x - 1) / u)))

theorem unorderedLastPrimes_filter_tripleSupport_eq
    {x u : ℕ} (hu : 0 < u) :
    (unorderedLastPrimes x).filter
        (fun n => u * n ∈ tripleSupport x) =
      (Ioc (unorderedLastPrimeIntervalLower x u)
        (unorderedLastPrimeIntervalUpper x u)).filter Nat.Prime := by
  ext n
  simp only [Finset.mem_filter]
  rw [mem_unorderedLastPrime_and_tripleSupport_iff hu]
  tauto

/-- The switched twist in which the complementary coprimality condition is
placed only on the grouped first pair.  Its difference from the fully
restricted twist is an elementary prime-divisor contribution. -/
noncomputable def unorderedPairRestrictedFactorTwist {h : ℕ}
    (x k : ℕ) (ψ : DirichletCharacter ℂ h) : ℂ :=
  ∑ u ∈ Icc 1 (x * x),
    ∑ n ∈ unorderedLastPrimes x,
      if u * n ∈ tripleSupport x then
        unorderedRestrictedPairCoefficient x k u * ψ (u * n)
      else 0

/-- Exact prime-interval form of the pair-restricted switched twist. -/
theorem unorderedPairRestrictedFactorTwist_eq_primeIntervals
    {h : ℕ} (x k : ℕ) (ψ : DirichletCharacter ℂ h) :
    unorderedPairRestrictedFactorTwist x k ψ =
      ∑ u ∈ Icc 1 (x * x),
        unorderedRestrictedPairCoefficient x k u * ψ u *
          (∑ n ∈ Ioc (unorderedLastPrimeIntervalLower x u)
              (unorderedLastPrimeIntervalUpper x u),
            if n.Prime then ψ n else 0) := by
  unfold unorderedPairRestrictedFactorTwist
  apply Finset.sum_congr rfl
  intro u hu
  have huPos : 0 < u := (Finset.mem_Icc.mp hu).1
  rw [← Finset.sum_filter]
  rw [unorderedLastPrimes_filter_tripleSupport_eq huPos]
  rw [Finset.sum_filter]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hnPrime : n.Prime
  · simp only [hnPrime, ite_true, map_mul]
    ring
  · simp [hnPrime]

/-- Pair-restricted switched twists have arbitrary logarithmic saving at
polylogarithmic primitive conductor. -/
theorem norm_unorderedPairRestrictedFactorTwist_smallConductor_bound
    (A R : ℕ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (h : ℕ) [NeZero h] (ψ : DirichletCharacter ℂ h),
        2 ≤ h → h ≤ bvPolylogCutoff R x → ψ.IsPrimitive →
          ∀ k : ℕ,
            ‖unorderedPairRestrictedFactorTwist x k ψ‖ ≤
              C * (x : ℝ) / Real.log (x : ℝ) ^ A := by
  obtain ⟨C, hC, hinterval⟩ :=
    norm_primeCountTwist_Ioc_smallConductor_bound (A + 1) R hR
  have hlower :=
    eventually_rpow_quarter_le_unorderedLastPrimeIntervalLower
  have hlog : ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  refine ⟨4 * C, mul_pos (by norm_num) hC, ?_⟩
  filter_upwards [hinterval, hlower, hlog, eventually_ge_atTop 2] with
      x hinterval hlower hlog hx
  intro h _ ψ hh hcut hψ k
  have hxOne : 1 ≤ x := by omega
  have hxPos : (0 : ℝ) < x := by positivity
  have hlogPos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlog
  have hharm : (harmonic (x * x) : ℝ) ≤ 4 * Real.log (x : ℝ) := by
    have hxxOne : 1 ≤ x * x := Nat.mul_pos (by omega) (by omega)
    have hlogxx : 1 ≤ Real.log ((x * x : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul hxPos.ne' hxPos.ne']
      linarith
    have hbound :=
      Chen.BombieriVinogradov.harmonic_cast_le_two_mul_log
        (x * x) (x * x) hxxOne le_rfl hlogxx
    rw [Nat.cast_mul, Real.log_mul hxPos.ne' hxPos.ne'] at hbound
    linarith
  rw [unorderedPairRestrictedFactorTwist_eq_primeIntervals]
  calc
    ‖∑ u ∈ Icc 1 (x * x),
        unorderedRestrictedPairCoefficient x k u * ψ u *
          (∑ n ∈ Ioc (unorderedLastPrimeIntervalLower x u)
              (unorderedLastPrimeIntervalUpper x u),
            if n.Prime then ψ n else 0)‖ ≤
        ∑ u ∈ Icc 1 (x * x),
          ‖unorderedRestrictedPairCoefficient x k u * ψ u *
            (∑ n ∈ Ioc (unorderedLastPrimeIntervalLower x u)
                (unorderedLastPrimeIntervalUpper x u),
              if n.Prime then ψ n else 0)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ u ∈ Icc 1 (x * x),
          (C * (x : ℝ) / Real.log (x : ℝ) ^ (A + 1)) *
            (u : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro u hu
      have huPos : 0 < u := (Finset.mem_Icc.mp hu).1
      let m := unorderedLastPrimeIntervalLower x u
      let N := unorderedLastPrimeIntervalUpper x u
      have hNle : N ≤ x := by
        dsimp only [N, unorderedLastPrimeIntervalUpper]
        exact Nat.div_le_self x u
      have hinner :
          ‖∑ n ∈ Ioc m N, if n.Prime then ψ n else 0‖ ≤
            C * (N : ℝ) / Real.log (x : ℝ) ^ (A + 1) := by
        by_cases hmN : m < N
        · exact hinterval h ψ hh hcut hψ m N (hlower u) hmN hNle
        · have hempty : Ioc m N = ∅ := by
            exact Finset.Ioc_eq_empty hmN
          rw [hempty]
          simp
          positivity
      have hcoeff : ‖unorderedRestrictedPairCoefficient x k u‖ ≤ 1 := by
        rw [norm_unorderedRestrictedPairCoefficient]
        split_ifs
        · exact_mod_cast unorderedPairMultiplicity_le_one x u
        · norm_num
      have hchar : ‖ψ u‖ ≤ 1 := DirichletCharacter.norm_le_one ψ u
      have hNcast : (N : ℝ) ≤ (x : ℝ) / (u : ℝ) := by
        dsimp only [N, unorderedLastPrimeIntervalUpper]
        exact Nat.cast_div_le
      calc
        ‖unorderedRestrictedPairCoefficient x k u * ψ u *
            (∑ n ∈ Ioc m N, if n.Prime then ψ n else 0)‖ =
            ‖unorderedRestrictedPairCoefficient x k u‖ * ‖ψ u‖ *
              ‖∑ n ∈ Ioc m N, if n.Prime then ψ n else 0‖ := by
          rw [norm_mul, norm_mul]
        _ ≤ 1 * 1 *
            (C * (N : ℝ) / Real.log (x : ℝ) ^ (A + 1)) := by
          gcongr
        _ ≤ C * ((x : ℝ) / (u : ℝ)) /
            Real.log (x : ℝ) ^ (A + 1) := by
          simpa only [one_mul] using
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hNcast hC.le)
              (pow_nonneg hlogPos.le (A + 1)))
        _ = (C * (x : ℝ) / Real.log (x : ℝ) ^ (A + 1)) *
            (u : ℝ)⁻¹ := by
          rw [div_eq_mul_inv]
          ring
    _ = (C * (x : ℝ) / Real.log (x : ℝ) ^ (A + 1)) *
          (harmonic (x * x) : ℝ) := by
      rw [← Finset.mul_sum, Chen.lemma6_sum_Icc_inv_eq_harmonic]
    _ ≤ (C * (x : ℝ) / Real.log (x : ℝ) ^ (A + 1)) *
          (4 * Real.log (x : ℝ)) := by
      gcongr
    _ = (4 * C) * (x : ℝ) / Real.log (x : ℝ) ^ A := by
      rw [show A + 1 = A + 1 by rfl, pow_succ]
      field_simp [hlogPos.ne']

/-! ## The complementary-factor deletion on the final prime -/

/-- Pairs `(u,n)` deleted because the final prime meets the complementary
factor. -/
noncomputable def unorderedLastCoprimalityPairs (x k : ℕ) :
    Finset (ℕ × ℕ) :=
  ((Icc 1 (x * x)) ×ˢ unorderedLastPrimes x).filter fun p =>
    p.1 * p.2 ∈ tripleSupport x ∧ ¬p.2.Coprime k

/-- Every deleted pair is determined by a prime divisor of `k` and a first
pair product below `x^(2/3)`. -/
theorem card_unorderedLastCoprimalityPairs_le
    {x k : ℕ} (hx : 1 ≤ x) (hk : 1 ≤ k) :
    (unorderedLastCoprimalityPairs x k).card ≤
      (⌊(x : ℝ) ^ ((2 : ℝ) / 3)⌋₊ + 1) * k.primeFactors.card := by
  let T : Finset (ℕ × ℕ) :=
    range (⌊(x : ℝ) ^ ((2 : ℝ) / 3)⌋₊ + 1) ×ˢ k.primeFactors
  have hxPos : (0 : ℝ) < x := by positivity
  have hsubset : unorderedLastCoprimalityPairs x k ⊆ T := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpBase, hpSupport, hpNotCoprime⟩
    rcases Finset.mem_product.mp hpBase with ⟨huRange, hnLast⟩
    have huPos : 0 < p.1 := (Finset.mem_Icc.mp huRange).1
    have hnData := Finset.mem_filter.mp hnLast
    have hnPrime : p.2.Prime := hnData.2.1
    have hnLower :
        (x : ℝ) ^ ((1 : ℝ) / 3) < (p.2 : ℝ) := hnData.2.2
    have hproductUpper : p.1 * p.2 ≤ x :=
      (Finset.mem_Icc.mp hpSupport).2
    have hpairPower : (p.1 : ℝ) < (x : ℝ) ^ ((2 : ℝ) / 3) := by
      have huPosReal : (0 : ℝ) < p.1 := by exact_mod_cast huPos
      have hmul :
          (p.1 : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 3) <
            (x : ℝ) := by
        calc
          (p.1 : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 3) <
              (p.1 : ℝ) * (p.2 : ℝ) :=
            mul_lt_mul_of_pos_left hnLower huPosReal
          _ = ((p.1 * p.2 : ℕ) : ℝ) := by norm_num
          _ ≤ (x : ℝ) := by exact_mod_cast hproductUpper
      have hthirdPos : 0 < (x : ℝ) ^ ((1 : ℝ) / 3) := by positivity
      calc
        (p.1 : ℝ) <
            (x : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 3) :=
          (lt_div_iff₀ hthirdPos).2 hmul
        _ = (x : ℝ) ^ ((2 : ℝ) / 3) := by
          calc
            (x : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 3) =
                (x : ℝ) ^ (1 : ℝ) /
                  (x : ℝ) ^ ((1 : ℝ) / 3) := by rw [Real.rpow_one]
            _ = (x : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 3) :=
              (Real.rpow_sub hxPos _ _).symm
            _ = (x : ℝ) ^ ((2 : ℝ) / 3) := by norm_num
    have huFloor : p.1 ≤ ⌊(x : ℝ) ^ ((2 : ℝ) / 3)⌋₊ := by
      apply Nat.le_floor
      exact le_of_lt hpairPower
    have hnDvd : p.2 ∣ k := by
      by_contra hnDvd
      exact hpNotCoprime (hnPrime.coprime_iff_not_dvd.mpr hnDvd)
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_range.mpr (by omega)
    · exact Nat.mem_primeFactors.mpr ⟨hnPrime, hnDvd, by omega⟩
  calc
    (unorderedLastCoprimalityPairs x k).card ≤ T.card :=
      Finset.card_le_card hsubset
    _ = (⌊(x : ℝ) ^ ((2 : ℝ) / 3)⌋₊ + 1) *
          k.primeFactors.card := by simp [T]

private theorem norm_pairRestricted_sub_restricted_term_le
    {h x k u n : ℕ} (ψ : DirichletCharacter ℂ h)
    (hn : n ∈ unorderedLastPrimes x) :
    ‖(if u * n ∈ tripleSupport x then
          unorderedRestrictedPairCoefficient x k u * ψ (u * n)
        else 0) -
        (if u * n ∈ tripleSupport x then
          unorderedRestrictedPairCoefficient x k u *
            unorderedRestrictedLastCoefficient x k n * ψ (u * n)
        else 0)‖ ≤
      if u * n ∈ tripleSupport x ∧ ¬n.Coprime k then 1 else 0 := by
  by_cases hsupport : u * n ∈ tripleSupport x
  · by_cases hcop : n.Coprime k
    · simp only [hsupport, ite_true, unorderedRestrictedLastCoefficient]
      rw [ite_eq_left hcop]
      unfold unorderedLastPrimeCoefficient
      rw [ite_eq_left hn, map_mul]
      simp [hcop]
    · have hcoeff : ‖unorderedRestrictedPairCoefficient x k u‖ ≤ 1 := by
        rw [norm_unorderedRestrictedPairCoefficient]
        split_ifs
        · exact_mod_cast unorderedPairMultiplicity_le_one x u
        · norm_num
      have hchar : ‖ψ (u * n)‖ ≤ 1 :=
        DirichletCharacter.norm_le_one ψ (u * n)
      simp only [hsupport, ite_true, unorderedRestrictedLastCoefficient]
      rw [ite_eq_right hcop]
      rw [mul_zero, zero_mul, sub_zero]
      rw [ite_eq_left ⟨True.intro, hcop⟩, norm_mul]
      calc
        ‖unorderedRestrictedPairCoefficient x k u‖ * ‖ψ (u * n)‖ ≤
            1 * 1 := mul_le_mul hcoeff hchar (norm_nonneg _) zero_le_one
        _ = 1 := by norm_num
  · simp [hsupport]

/-- The pair-restricted and fully restricted twists differ by at most the
number of deleted `(u,n)` pairs. -/
theorem norm_unorderedPairRestrictedFactorTwist_sub_restricted_le_card
    {h : ℕ} (x k : ℕ) (ψ : DirichletCharacter ℂ h) :
    ‖unorderedPairRestrictedFactorTwist x k ψ -
        unorderedRestrictedFactorTwist x k ψ‖ ≤
      (unorderedLastCoprimalityPairs x k).card := by
  rw [unorderedRestrictedFactorTwist_eq_grouped]
  unfold unorderedPairRestrictedFactorTwist
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ u ∈ Icc 1 (x * x),
        ((∑ n ∈ unorderedLastPrimes x,
            if u * n ∈ tripleSupport x then
              unorderedRestrictedPairCoefficient x k u * ψ (u * n)
            else 0) -
          ∑ n ∈ unorderedLastPrimes x,
            if u * n ∈ tripleSupport x then
              unorderedRestrictedPairCoefficient x k u *
                unorderedRestrictedLastCoefficient x k n * ψ (u * n)
            else 0)‖ ≤
        ∑ u ∈ Icc 1 (x * x),
          ‖(∑ n ∈ unorderedLastPrimes x,
              if u * n ∈ tripleSupport x then
                unorderedRestrictedPairCoefficient x k u * ψ (u * n)
              else 0) -
            ∑ n ∈ unorderedLastPrimes x,
              if u * n ∈ tripleSupport x then
                unorderedRestrictedPairCoefficient x k u *
                  unorderedRestrictedLastCoefficient x k n * ψ (u * n)
              else 0‖ := norm_sum_le _ _
    _ = ∑ u ∈ Icc 1 (x * x),
          ‖∑ n ∈ unorderedLastPrimes x,
            ((if u * n ∈ tripleSupport x then
                unorderedRestrictedPairCoefficient x k u * ψ (u * n)
              else 0) -
              (if u * n ∈ tripleSupport x then
                unorderedRestrictedPairCoefficient x k u *
                  unorderedRestrictedLastCoefficient x k n * ψ (u * n)
              else 0))‖ := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_sub_distrib]
    _ ≤ ∑ u ∈ Icc 1 (x * x),
          ∑ n ∈ unorderedLastPrimes x,
            ‖(if u * n ∈ tripleSupport x then
                unorderedRestrictedPairCoefficient x k u * ψ (u * n)
              else 0) -
              (if u * n ∈ tripleSupport x then
                unorderedRestrictedPairCoefficient x k u *
                  unorderedRestrictedLastCoefficient x k n * ψ (u * n)
              else 0)‖ := by
      apply Finset.sum_le_sum
      intro u hu
      exact norm_sum_le _ _
    _ ≤ ∑ u ∈ Icc 1 (x * x),
          ∑ n ∈ unorderedLastPrimes x,
            if u * n ∈ tripleSupport x ∧ ¬n.Coprime k then 1 else 0 := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro n hn
      exact norm_pairRestricted_sub_restricted_term_le ψ hn
    _ = (unorderedLastCoprimalityPairs x k).card := by
      simp only [unorderedLastCoprimalityPairs, Finset.card_eq_sum_ones,
        Nat.cast_sum, Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hbad : u * n ∈ tripleSupport x ∧ ¬n.Coprime k <;>
        simp [hbad]

/-- The finite deletion error is power-saving, hence smaller than every
prescribed logarithmic scale. -/
theorem eventually_card_unorderedLastCoprimalityPairs_le
    (A : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ k : ℕ,
      1 ≤ k → k ≤ sieveLevel x →
        ((unorderedLastCoprimalityPairs x k).card : ℝ) ≤
          (x : ℝ) / Real.log (x : ℝ) ^ A := by
  have habsorb := Chen.eventually_const_mul_log_pow_le_rpow
    4 (A + 1) (show (0 : ℝ) < 1 / 3 by norm_num)
  have hlog : ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [habsorb, hlog, eventually_ge_atTop 2] with
      x habsorb hlog hx
  intro k hk hkLevel
  have hxOne : 1 ≤ x := by omega
  have hxPos : (0 : ℝ) < x := by positivity
  have hlogPos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlog
  have hkx : k ≤ x := hkLevel.trans (sieveLevel_le_nat x hxOne)
  have hlogkx : Real.log (k : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < k by omega))
      (by exact_mod_cast hkx)
  have hpfLog := Chen.primeFactors_card_mul_log_two_le_log hk
  have hpfNonneg : (0 : ℝ) ≤ k.primeFactors.card := by positivity
  have hhalfLog :
      (1 / 2 : ℝ) * k.primeFactors.card ≤
        (k.primeFactors.card : ℝ) * Real.log 2 := by
    rw [mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (by linarith [Real.log_two_gt_d9]) hpfNonneg
  have hpf : (k.primeFactors.card : ℝ) ≤
      2 * Real.log (x : ℝ) := by
    linarith [hhalfLog.trans (hpfLog.trans hlogkx)]
  have hfloor :
      ((⌊(x : ℝ) ^ ((2 : ℝ) / 3)⌋₊ + 1 : ℕ) : ℝ) ≤
        2 * (x : ℝ) ^ ((2 : ℝ) / 3) := by
    have hfloorLe :
        (⌊(x : ℝ) ^ ((2 : ℝ) / 3)⌋₊ : ℝ) ≤
          (x : ℝ) ^ ((2 : ℝ) / 3) :=
      Nat.floor_le (Real.rpow_nonneg hxPos.le _)
    have honePower :
        (1 : ℝ) ≤ (x : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow (by exact_mod_cast hxOne) (by norm_num)
    norm_num only [Nat.cast_add, Nat.cast_one]
    linarith
  have hcardNat := card_unorderedLastCoprimalityPairs_le hxOne hk
  have hcard :
      ((unorderedLastCoprimalityPairs x k).card : ℝ) ≤
        (((⌊(x : ℝ) ^ ((2 : ℝ) / 3)⌋₊ + 1 : ℕ) : ℝ) *
          k.primeFactors.card) := by
    exact_mod_cast hcardNat
  have hpowerBound :
      ((unorderedLastCoprimalityPairs x k).card : ℝ) ≤
        4 * (x : ℝ) ^ ((2 : ℝ) / 3) * Real.log (x : ℝ) := by
    calc
      ((unorderedLastCoprimalityPairs x k).card : ℝ) ≤
          (((⌊(x : ℝ) ^ ((2 : ℝ) / 3)⌋₊ + 1 : ℕ) : ℝ) *
            k.primeFactors.card) := hcard
      _ ≤ (2 * (x : ℝ) ^ ((2 : ℝ) / 3)) *
            (2 * Real.log (x : ℝ)) :=
        mul_le_mul hfloor hpf hpfNonneg
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hxPos.le _))
      _ = 4 * (x : ℝ) ^ ((2 : ℝ) / 3) *
            Real.log (x : ℝ) := by ring
  calc
    ((unorderedLastCoprimalityPairs x k).card : ℝ) ≤
        4 * (x : ℝ) ^ ((2 : ℝ) / 3) *
          Real.log (x : ℝ) := hpowerBound
    _ ≤ (x : ℝ) / Real.log (x : ℝ) ^ A := by
      apply (le_div_iff₀ (pow_pos hlogPos A)).2
      calc
        (4 * (x : ℝ) ^ ((2 : ℝ) / 3) *
            Real.log (x : ℝ)) * Real.log (x : ℝ) ^ A =
            (x : ℝ) ^ ((2 : ℝ) / 3) *
              (4 * Real.log (x : ℝ) ^ (A + 1)) := by
          rw [pow_succ]
          ring
        _ ≤ (x : ℝ) ^ ((2 : ℝ) / 3) *
              (x : ℝ) ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left habsorb
            (Real.rpow_nonneg hxPos.le _)
        _ = (x : ℝ) := by
          rw [← Real.rpow_add hxPos]
          norm_num

/-- Fully restricted switched twists have arbitrary logarithmic saving at
polylogarithmic primitive conductor. -/
theorem norm_unorderedRestrictedFactorTwist_smallConductor_bound
    (A R : ℕ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (h : ℕ) [NeZero h] (ψ : DirichletCharacter ℂ h),
        2 ≤ h → h ≤ bvPolylogCutoff R x → ψ.IsPrimitive →
          ∀ k : ℕ, 1 ≤ k → k ≤ sieveLevel x →
            ‖unorderedRestrictedFactorTwist x k ψ‖ ≤
              C * (x : ℝ) / Real.log (x : ℝ) ^ A := by
  obtain ⟨C, hC, hpair⟩ :=
    norm_unorderedPairRestrictedFactorTwist_smallConductor_bound A R hR
  have hdeleted := eventually_card_unorderedLastCoprimalityPairs_le A
  refine ⟨C + 1, add_pos hC zero_lt_one, ?_⟩
  filter_upwards [hpair, hdeleted] with x hpair hdeleted
  intro h _ ψ hh hcut hψ k hk hkLevel
  have htriangle :
      ‖unorderedRestrictedFactorTwist x k ψ‖ ≤
        ‖unorderedPairRestrictedFactorTwist x k ψ‖ +
          ‖unorderedPairRestrictedFactorTwist x k ψ -
            unorderedRestrictedFactorTwist x k ψ‖ := by
    calc
      ‖unorderedRestrictedFactorTwist x k ψ‖ =
          ‖unorderedPairRestrictedFactorTwist x k ψ -
            (unorderedPairRestrictedFactorTwist x k ψ -
              unorderedRestrictedFactorTwist x k ψ)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  calc
    ‖unorderedRestrictedFactorTwist x k ψ‖ ≤
        ‖unorderedPairRestrictedFactorTwist x k ψ‖ +
          ‖unorderedPairRestrictedFactorTwist x k ψ -
            unorderedRestrictedFactorTwist x k ψ‖ := htriangle
    _ ≤ C * (x : ℝ) / Real.log (x : ℝ) ^ A +
          ((unorderedLastCoprimalityPairs x k).card : ℝ) :=
      add_le_add (hpair h ψ hh hcut hψ k)
        (norm_unorderedPairRestrictedFactorTwist_sub_restricted_le_card
          x k ψ)
    _ ≤ C * (x : ℝ) / Real.log (x : ℝ) ^ A +
          (x : ℝ) / Real.log (x : ℝ) ^ A :=
      add_le_add le_rfl (hdeleted k hk hkLevel)
    _ = (C + 1) * (x : ℝ) / Real.log (x : ℝ) ^ A := by ring

theorem unorderedRestrictedConductorNormSum_one (x k : ℕ) :
    unorderedRestrictedConductorNormSum x k 1 = 0 := by
  unfold unorderedRestrictedConductorNormSum
  apply Finset.sum_eq_zero
  intro ψ hψ
  rw [ite_eq_left (Subsingleton.elim ψ.1 1)]

/-- Summing the small-conductor pointwise estimate costs only the number of
conductors, because character cardinality cancels the reciprocal totient. -/
theorem unorderedRestrictedConductorMean_low_bound
    (A R : ℕ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ k : ℕ, 1 ≤ k → k ≤ sieveLevel x →
        unorderedRestrictedConductorMean x k 0 (bvPolylogCutoff R x) ≤
          C * (bvPolylogCutoff R x : ℝ) * (x : ℝ) /
            Real.log (x : ℝ) ^ A := by
  obtain ⟨C, hC, hchar⟩ :=
    norm_unorderedRestrictedFactorTwist_smallConductor_bound A R hR
  have hlog : ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hchar, hlog, eventually_ge_atTop 2] with
      x hchar hlog hx
  intro k hk hkLevel
  let P := bvPolylogCutoff R x
  let B : ℝ := C * (x : ℝ) / Real.log (x : ℝ) ^ A
  have hB : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hterm : ∀ h ∈ Ioc 0 P,
      (Nat.totient h : ℝ)⁻¹ *
          unorderedRestrictedConductorNormSum x k h ≤ B := by
    intro h hhmem
    have hhPos : 0 < h := (Finset.mem_Ioc.mp hhmem).1
    by_cases hhOne : h = 1
    · subst h
      rw [unorderedRestrictedConductorNormSum_one]
      simpa using hB
    · have hhTwo : 2 ≤ h := by omega
      let _ : NeZero h := ⟨hhPos.ne'⟩
      have hhCut : h ≤ bvPolylogCutoff R x := by
        simpa only [P] using (Finset.mem_Ioc.mp hhmem).2
      have hindicator :=
        unorderedRestrictedConductorNormSum_le_indicator x k h
      have hsum :
          (∑ χ : DirichletCharacter ℂ h,
              if χ.IsPrimitive then
                ‖unorderedRestrictedFactorTwist x k χ‖ else 0) ≤
            ∑ _χ : DirichletCharacter ℂ h, B := by
        apply Finset.sum_le_sum
        intro χ hχmem
        by_cases hχ : χ.IsPrimitive
        · rw [ite_eq_left hχ]
          exact hchar h χ hhTwo hhCut hχ k hk hkLevel
        · rw [ite_eq_right hχ]
          exact hB
      have hcard : Fintype.card (DirichletCharacter ℂ h) = h.totient := by
        rw [← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ h
      have htot : (0 : ℝ) < h.totient := by
        exact_mod_cast Nat.totient_pos.mpr hhPos
      calc
        (Nat.totient h : ℝ)⁻¹ *
            unorderedRestrictedConductorNormSum x k h ≤
            (Nat.totient h : ℝ)⁻¹ *
              ∑ χ : DirichletCharacter ℂ h,
                if χ.IsPrimitive then
                  ‖unorderedRestrictedFactorTwist x k χ‖ else 0 :=
          mul_le_mul_of_nonneg_left hindicator (inv_nonneg.mpr htot.le)
        _ ≤ (Nat.totient h : ℝ)⁻¹ *
              ∑ _χ : DirichletCharacter ℂ h, B :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr htot.le)
        _ = B := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
          field_simp
  calc
    unorderedRestrictedConductorMean x k 0 (bvPolylogCutoff R x) =
        ∑ h ∈ Ioc 0 P, (Nat.totient h : ℝ)⁻¹ *
          unorderedRestrictedConductorNormSum x k h := by
      rfl
    _ ≤ ∑ _h ∈ Ioc 0 P, B := Finset.sum_le_sum hterm
    _ = (P : ℝ) * B := by simp
    _ = C * (bvPolylogCutoff R x : ℝ) * (x : ℝ) /
          Real.log (x : ℝ) ^ A := by
      dsimp only [P, B]
      ring

end Chen.DyadicInterval
