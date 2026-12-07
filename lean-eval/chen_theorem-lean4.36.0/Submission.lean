import Submission.ChenTheorem.DyadicInterval.IntervalAssembly
import Mathlib.NumberTheory.AlmostPrime
import ChallengeDeps

open Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace Submission

theorem nonprime_vonMangoldt_negligible :
    ∀ η : ℝ, 0 < η → ∃ x₀ : ℕ, 3 ≤ x₀ ∧ ∀ x : ℕ, x₀ ≤ x →
      Finset.sum (Finset.Icc ((x + 1) / 2) (x - 2))
          (fun n ↦ if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) ≤
        η * (x : ℝ) / Real.log (x : ℝ) := by
  intro η hη
  let w : ℕ → ℝ := fun n ↦ if n.Prime then 0 else ArithmeticFunction.vonMangoldt n
  have hw_nonneg (n : ℕ) : 0 ≤ w n := by
    simp only [w]
    split_ifs
    · exact le_rfl
    · exact ArithmeticFunction.vonMangoldt_nonneg
  have hprefix_eq (x : ℕ) :
      ∑ n ∈ Finset.Icc 1 x, w n =
        Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
    simp only [Nat.floor_natCast]
    rw [show Finset.Icc 1 x = Finset.Ioc 0 x by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · simp [w, hp]
    · simp [w, hp]
  have hprefix_bigO :
      (fun x : ℕ ↦ ∑ n ∈ Finset.Icc 1 x, w n) =O[Filter.atTop]
        (fun x : ℕ ↦ Real.sqrt (x : ℝ)) := by
    have h := Chebyshev.isBigO_psi_sub_theta_sqrt.comp_tendsto
      (tendsto_natCast_atTop_atTop :
        Filter.Tendsto (fun x : ℕ ↦ (x : ℝ)) Filter.atTop Filter.atTop)
    refine h.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with x
    simpa [Function.comp_def, Pi.sub_apply] using (hprefix_eq x).symm
  have hsqrt_real :
      Real.sqrt =o[Filter.atTop] (fun x : ℝ ↦ x / Real.log x) := by
    have hne : ∀ᶠ x : ℝ in Filter.atTop,
        x / Real.log x = 0 → Real.sqrt x = 0 := by
      filter_upwards [Filter.eventually_gt_atTop 2] with x hx hzero
      exact absurd hzero
        (div_ne_zero (by linarith) (Real.log_pos (by linarith)).ne')
    rw [Asymptotics.isLittleO_iff_tendsto' hne]
    have hquot :
        (fun x : ℝ ↦ Real.sqrt x / (x / Real.log x)) =ᶠ[Filter.atTop]
          (fun x : ℝ ↦ Real.log x / Real.sqrt x) := by
      filter_upwards [Filter.eventually_gt_atTop 0] with x hx
      have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      calc
        Real.sqrt x / (x / Real.log x) = Real.sqrt x * Real.log x / x :=
          div_div_eq_mul_div _ _ _
        _ = Real.sqrt x * Real.log x / (Real.sqrt x * Real.sqrt x) := by
          rw [Real.mul_self_sqrt hx.le]
        _ = Real.log x / Real.sqrt x := mul_div_mul_left _ _ hsqrt_ne
    have hzero : Filter.Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x)
        Filter.atTop (nhds 0) := by
      simpa [Real.sqrt_eq_rpow] using
        (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
    exact Filter.Tendsto.congr' hquot.symm hzero
  have hsqrt_nat :
      (fun x : ℕ ↦ Real.sqrt (x : ℝ)) =o[Filter.atTop]
        (fun x : ℕ ↦ (x : ℝ) / Real.log (x : ℝ)) := by
    simpa using hsqrt_real.natCast_atTop
  have hprefix_littleO :
      (fun x : ℕ ↦ ∑ n ∈ Finset.Icc 1 x, w n) =o[Filter.atTop]
        (fun x : ℕ ↦ (x : ℝ) / Real.log (x : ℝ)) :=
    hprefix_bigO.trans_isLittleO hsqrt_nat
  have hsmall : ∀ᶠ x : ℕ in Filter.atTop,
      ‖∑ n ∈ Finset.Icc 1 x, w n‖ ≤
        η * ‖(x : ℝ) / Real.log (x : ℝ)‖ :=
    (hprefix_littleO.forall_isBigOWith hη).bound
  rw [Filter.eventually_atTop] at hsmall
  obtain ⟨N, hN⟩ := hsmall
  refine ⟨max 3 N, le_max_left 3 N, fun x hx ↦ ?_⟩
  have hx3 : 3 ≤ x := (le_max_left 3 N).trans hx
  have hNx : N ≤ x := (le_max_right 3 N).trans hx
  have hlog_pos : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 3) hx3))
  have hscale_pos : 0 < (x : ℝ) / Real.log (x : ℝ) :=
    div_pos (by positivity) hlog_pos
  have hprefix_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 x, w n :=
    Finset.sum_nonneg fun n _ ↦ hw_nonneg n
  have hprefix_bound := hN x hNx
  rw [Real.norm_eq_abs, abs_of_nonneg hprefix_nonneg, Real.norm_eq_abs,
    abs_of_pos hscale_pos] at hprefix_bound
  have hsubset :
      Finset.Icc ((x + 1) / 2) (x - 2) ⊆ Finset.Icc 1 x := by
    intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  have hinterval_le :
      ∑ n ∈ Finset.Icc ((x + 1) / 2) (x - 2), w n ≤
        ∑ n ∈ Finset.Icc 1 x, w n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun n _ _ ↦ hw_nonneg n)
  change (∑ n ∈ Finset.Icc ((x + 1) / 2) (x - 2), w n) ≤
    η * (x : ℝ) / Real.log (x : ℝ)
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 x, w n := hinterval_le
    _ ≤ η * ((x : ℝ) / Real.log (x : ℝ)) := hprefix_bound
    _ = η * (x : ℝ) / Real.log (x : ℝ) := by ring

theorem chen_weighted_interval_lower_bound :
    ∃ (c : ℝ) (x₀ : ℕ), 0 < c ∧ 3 ≤ x₀ ∧ ∀ x : ℕ, x₀ ≤ x →
      c * (x : ℝ) / Real.log (x : ℝ) ≤
        Finset.sum (Finset.Icc ((x + 1) / 2) (x - 2))
          (fun n ↦ if ArithmeticFunction.cardFactors (n + 2) ≤ 2 then
            ArithmeticFunction.vonMangoldt n else 0) := by
  have hEventually :=
    Chen.DyadicInterval.eventually_cardFactorsIntervalSum_lower
  rw [Filter.eventually_atTop] at hEventually
  obtain ⟨N, hN⟩ := hEventually
  refine ⟨Chen.twinConst / 80, max 3 N,
    div_pos Chen.twinConst_pos (by norm_num), le_max_left 3 N, ?_⟩
  intro x hx
  have hxN : N ≤ x := (le_max_right 3 N).trans hx
  have hx3 : 3 ≤ x := (le_max_left 3 N).trans hx
  have hlog : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hbase : 0 ≤ (x : ℝ) / Real.log (x : ℝ) :=
    (div_pos (by positivity) hlog).le
  calc
    (Chen.twinConst / 80) * (x : ℝ) / Real.log (x : ℝ) =
        (Chen.twinConst / 80) *
          ((x : ℝ) / Real.log (x : ℝ)) := by ring
    _ ≤ (Chen.twinConst / 40) *
          ((x : ℝ) / Real.log (x : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ hbase
      nlinarith [Chen.twinConst_pos]
    _ = (Chen.twinConst / 40) * (x : ℝ) /
          Real.log (x : ℝ) := by ring
    _ ≤ _ := hN x hxN

theorem weighted_interval_mass_extracts_chen_witness :
    ∀ {x : ℕ} {L E : ℝ}, 2 ≤ x → 0 < L →
      L ≤ Finset.sum (Finset.Icc ((x + 1) / 2) (x - 2))
        (fun n ↦ if ArithmeticFunction.cardFactors (n + 2) ≤ 2 then
          ArithmeticFunction.vonMangoldt n else 0) →
      Finset.sum (Finset.Icc ((x + 1) / 2) (x - 2))
        (fun n ↦ if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) ≤ E →
      E < L →
      ∃ p : ℕ, x / 2 ≤ p ∧ p ≤ x - 2 ∧ p.Prime ∧
        Nat.IsAtMostAlmostPrime 2 (p + 2) := by
  intro x L E _ _ hfiltered hnonprime hEL
  have hsum :
      Finset.sum (Finset.Icc ((x + 1) / 2) (x - 2))
          (fun n ↦ if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) <
        Finset.sum (Finset.Icc ((x + 1) / 2) (x - 2))
          (fun n ↦ if ArithmeticFunction.cardFactors (n + 2) ≤ 2 then
            ArithmeticFunction.vonMangoldt n else 0) :=
    hnonprime.trans_lt (hEL.trans_le hfiltered)
  obtain ⟨p, hp_mem, hp_gap⟩ := Finset.exists_lt_of_sum_lt hsum
  have hp_prime : p.Prime := by
    by_contra hp_not_prime
    by_cases hcutoff : ArithmeticFunction.cardFactors (p + 2) ≤ 2
    · simp [hp_not_prime, hcutoff] at hp_gap
    · have hnegative : ArithmeticFunction.vonMangoldt p < 0 := by
        simpa [hp_not_prime, hcutoff] using hp_gap
      exact (not_lt_of_ge ArithmeticFunction.vonMangoldt_nonneg hnegative)
  have hcutoff : ArithmeticFunction.cardFactors (p + 2) ≤ 2 := by
    by_contra hnot
    simp [hp_prime, hnot] at hp_gap
  have hp_bounds := Finset.mem_Icc.mp hp_mem
  refine ⟨p, ?_, hp_bounds.2, hp_prime, ?_⟩
  · omega
  · exact ⟨by omega, hcutoff⟩

theorem exists_chen_almostPrime_in_dyadic_interval :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∃ p : ℕ, x / 2 ≤ p ∧ p ≤ x - 2 ∧ p.Prime ∧
        Nat.IsAtMostAlmostPrime 2 (p + 2) := by
  obtain ⟨c, xLower, hc, hxLower3, hLower⟩ :=
    chen_weighted_interval_lower_bound
  obtain ⟨xError, hxError3, hError⟩ :=
    nonprime_vonMangoldt_negligible (c / 2) (half_pos hc)
  refine ⟨max xLower xError, ?_⟩
  intro x hx
  have hxLower : xLower ≤ x := (le_max_left _ _).trans hx
  have hxError : xError ≤ x := (le_max_right _ _).trans hx
  have hx3 : 3 ≤ x := hxLower3.trans hxLower
  have hx2 : 2 ≤ x := by omega
  have hxReal : 0 < (x : ℝ) := by positivity
  have hlog : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hscale : 0 < (x : ℝ) / Real.log (x : ℝ) :=
    div_pos hxReal hlog
  have hLowerPos : 0 < c * (x : ℝ) / Real.log (x : ℝ) :=
    div_pos (mul_pos hc hxReal) hlog
  have hErrorLower :
      (c / 2) * (x : ℝ) / Real.log (x : ℝ) <
        c * (x : ℝ) / Real.log (x : ℝ) := by
    calc
      (c / 2) * (x : ℝ) / Real.log (x : ℝ) =
          (c / 2) * ((x : ℝ) / Real.log (x : ℝ)) := by ring
      _ < c * ((x : ℝ) / Real.log (x : ℝ)) :=
        mul_lt_mul_of_pos_right (half_lt_self hc) hscale
      _ = c * (x : ℝ) / Real.log (x : ℝ) := by ring
  exact weighted_interval_mass_extracts_chen_witness
    (x := x)
    (L := c * (x : ℝ) / Real.log (x : ℝ))
    (E := (c / 2) * (x : ℝ) / Real.log (x : ℝ))
    hx2 hLowerPos (hLower x hxLower) (hError x hxError) hErrorLower

theorem hasAtMostTwoPrimeFactors_of_isAtMostAlmostPrime_two {n : ℕ} (hn : 2 ≤ n)
    (hnAlmost : Nat.IsAtMostAlmostPrime 2 n) :
    LeanEval.NumberTheory.ChenTheorem.HasAtMostTwoPrimeFactors n := by
  have hn0 : n ≠ 0 := hnAlmost.1
  have hcard_le : ArithmeticFunction.cardFactors n ≤ 2 := hnAlmost.2
  have hcard_pos : 0 < ArithmeticFunction.cardFactors n :=
    ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega)
  have hcard_cases : ArithmeticFunction.cardFactors n = 1 ∨
      ArithmeticFunction.cardFactors n = 2 := by
    omega
  rcases hcard_cases with hcard_one | hcard_two
  · left
    exact ⟨n, ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hcard_one, rfl⟩
  · right
    rw [ArithmeticFunction.cardFactors_apply] at hcard_two
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hcard_two
    refine ⟨a, b, Nat.prime_of_mem_primeFactorsList (n := n) ?_,
      Nat.prime_of_mem_primeFactorsList (n := n) ?_, ?_⟩
    · rw [hab]
      simp
    · rw [hab]
      simp
    · simpa [hab] using (Nat.prod_primeFactorsList hn0).symm

theorem chen_theorem :
    {p : ℕ | p.Prime ∧
      LeanEval.NumberTheory.ChenTheorem.HasAtMostTwoPrimeFactors (p + 2)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨x₀, hx₀⟩ := exists_chen_almostPrime_in_dyadic_interval
  let x := 2 * (x₀ + N + 1)
  have hx₀_le : x₀ ≤ x := by
    dsimp [x]
    omega
  obtain ⟨p, hp_lower, _, hp_prime, hp_almostPrime⟩ := hx₀ x hx₀_le
  refine ⟨p, ⟨hp_prime, ?_⟩, ?_⟩
  · exact hasAtMostTwoPrimeFactors_of_isAtMostAlmostPrime_two (by omega) hp_almostPrime
  · dsimp [x] at hp_lower
    omega

end Submission
