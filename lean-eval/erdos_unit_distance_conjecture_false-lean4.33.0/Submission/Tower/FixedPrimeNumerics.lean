import Submission.Tower.ClassNumberNumerics
import Submission.Tower.ExplicitPrimeFamily
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Submission.Tower.FixedPrimeNumerics

open NumberField

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- Logarithmic form of the definition of root discriminant. -/
theorem rootDiscr_log_eq (K : Type) [Field K] [NumberField K] :
    Real.log (NumberField.rootDiscr K) =
      Real.log ((NumberField.discr K).natAbs : ℝ) /
        Module.finrank ℚ K := by
  rw [NumberField.rootDiscr_def, Nat.cast_natAbs]
  have hdiscr : 0 < (↑|NumberField.discr K| : ℝ) := by
    exact_mod_cast (abs_pos.mpr (NumberField.discr_ne_zero (K := K)))
  rw [Real.log_rpow hdiscr]
  rw [div_eq_mul_inv, mul_comm]

theorem one_le_rootDiscr (K : Type) [Field K] [NumberField K] :
    (1 : ℝ) ≤ NumberField.rootDiscr K := by
  rw [NumberField.rootDiscr_def]
  have hdiscrNat : 1 ≤ (NumberField.discr K).natAbs :=
    Nat.succ_le_of_lt (Int.natAbs_pos.mpr
      (NumberField.discr_ne_zero (K := K)))
  have hdiscr : (1 : ℝ) ≤ (NumberField.discr K).natAbs := by
    exact_mod_cast hdiscrNat
  exact Real.one_le_rpow (by simpa using hdiscr) (by positivity)

/-- The explicit 1605-prime certificate gives the exact logarithmic
root-discriminant bound used by both numerical margins. -/
theorem fixed_rootDiscr_log_bound
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3)
    (hdisc : (NumberField.discr F).natAbs =
      (∏ i, ExplicitPrimeFamily.r i) ^ 2) :
    Real.log (NumberField.rootDiscr F) ≤ 16050 * Real.log 2 := by
  have hprodNonzero : ∀ i : Fin ExplicitPrimeFamily.ell,
      (ExplicitPrimeFamily.r i : ℝ) ≠ 0 := by
    intro i
    exact_mod_cast (ExplicitPrimeFamily.r_prime i).ne_zero
  have hlogEach : ∀ i : Fin ExplicitPrimeFamily.ell,
      Real.log (ExplicitPrimeFamily.r i : ℝ) ≤ 15 * Real.log 2 := by
    intro i
    have hpos : (0 : ℝ) < ExplicitPrimeFamily.r i := by
      exact_mod_cast (ExplicitPrimeFamily.r_prime i).pos
    have hle : (ExplicitPrimeFamily.r i : ℝ) ≤ 32768 := by
      exact_mod_cast (Nat.le_of_lt
        (ExplicitPrimeFamily.r_lt_two_pow_fifteen i))
    calc
      Real.log (ExplicitPrimeFamily.r i : ℝ) ≤ Real.log 32768 :=
        Real.log_le_log hpos hle
      _ = Real.log ((2 : ℝ) ^ (15 : ℕ)) := by norm_num
      _ = 15 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hsum :
      ∑ i : Fin ExplicitPrimeFamily.ell,
          Real.log (ExplicitPrimeFamily.r i : ℝ) ≤
        (ExplicitPrimeFamily.ell : ℝ) * (15 * Real.log 2) := by
    calc
      ∑ i : Fin ExplicitPrimeFamily.ell,
          Real.log (ExplicitPrimeFamily.r i : ℝ) ≤
          ∑ _i : Fin ExplicitPrimeFamily.ell, 15 * Real.log 2 :=
        Finset.sum_le_sum fun i _ ↦ hlogEach i
      _ = (ExplicitPrimeFamily.ell : ℝ) * (15 * Real.log 2) := by simp
  calc
    Real.log (NumberField.rootDiscr F) =
        Real.log (((∏ i, ExplicitPrimeFamily.r i : ℕ) : ℝ) ^
          (2 : ℕ)) / 3 := by
      rw [rootDiscr_log_eq, hdisc, hcubic, Nat.cast_pow]
      norm_num only
    _ = (2 / 3 : ℝ) *
        Real.log (∏ i : Fin ExplicitPrimeFamily.ell,
          (ExplicitPrimeFamily.r i : ℝ)) := by
      push_cast
      rw [Real.log_pow]
      ring
    _ = (2 / 3 : ℝ) *
        ∑ i : Fin ExplicitPrimeFamily.ell,
          Real.log (ExplicitPrimeFamily.r i : ℝ) := by
      rw [Real.log_prod fun i _ ↦ hprodNonzero i]
    _ ≤ (2 / 3 : ℝ) *
        ((ExplicitPrimeFamily.ell : ℝ) * (15 * Real.log 2)) := by
      gcongr
    _ = 16050 * Real.log 2 := by
      norm_num [ExplicitPrimeFamily.ell]
      ring

/-- Cubic Minkowski bound with an arbitrary direct logarithmic bound. -/
theorem log_classNumber_le_of_cubic_rootDiscr_bound
    (B : ℝ) (hB : 0 ≤ B)
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3)
    (hroot : Real.log (NumberField.rootDiscr F) ≤ B) :
    Real.log (NumberField.classNumber F) ≤
      12 * (Real.log 2 + B) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogbase : Real.log (max 2 (NumberField.rootDiscr F)) ≤
      Real.log 2 + B := by
    by_cases hrd : NumberField.rootDiscr F ≤ 2
    · rw [max_eq_left hrd]
      linarith
    · rw [max_eq_right (le_of_not_ge hrd)]
      linarith
  have hmink : (NumberField.classNumber F : ℝ) ≤
      max 2 (NumberField.rootDiscr F) ^ (12 : ℝ) := by
    convert
      Submission.ClassNumberBound.minkowski_class_number_bound_explicit F
      using 1
    norm_num [hcubic]
  have hclasspos : 0 < (NumberField.classNumber F : ℝ) := by
    exact_mod_cast NumberField.classNumber_pos (K := F)
  have hbasepos : 0 < max 2 (NumberField.rootDiscr F) :=
    lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
  calc
    Real.log (NumberField.classNumber F) ≤
        Real.log (max 2 (NumberField.rootDiscr F) ^ (12 : ℝ)) :=
      Real.log_le_log hclasspos hmink
    _ = 12 * Real.log (max 2 (NumberField.rootDiscr F)) := by
      rw [Real.log_rpow hbasepos]
    _ ≤ 12 * (Real.log 2 + B) := by gcongr

/-- A sharper logarithmic class-number estimate obtained from the
discriminant-only Minkowski bound. -/
theorem log_classNumber_le_sharp_of_rootDiscr_bound
    (B : ℝ)
    (K : Type) [Field K] [NumberField K]
    (hroot : Real.log (NumberField.rootDiscr K) ≤ B) :
    Real.log (NumberField.classNumber K) ≤
      (Module.finrank ℚ K : ℝ) * (3 * Real.log 2 + B) := by
  let n : ℕ := Module.finrank ℚ K
  let D : ℝ := ((NumberField.discr K).natAbs : ℝ)
  have hn : 0 < n := by
    simpa [n] using (Module.finrank_pos (R := ℚ) (M := K))
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hDpos : 0 < D := by
    have hDnat : 0 < (NumberField.discr K).natAbs :=
      Int.natAbs_pos.mpr (NumberField.discr_ne_zero (K := K))
    simpa [D] using (show (0 : ℝ) < (NumberField.discr K).natAbs by
      exact_mod_cast hDnat)
  have hclasspos : 0 < (NumberField.classNumber K : ℝ) := by
    exact_mod_cast NumberField.classNumber_pos (K := K)
  have hclass : (NumberField.classNumber K : ℝ) ≤ (8 : ℝ) ^ n * D := by
    simpa [n, D, Nat.cast_natAbs] using
      Submission.ClassNumberBound.minkowski_class_number_bound_discriminant K
  have hlogD : Real.log D =
      (n : ℝ) * Real.log (NumberField.rootDiscr K) := by
    have hrootEq := rootDiscr_log_eq K
    change Real.log (NumberField.rootDiscr K) = Real.log D / (n : ℝ) at hrootEq
    rw [eq_div_iff hnReal] at hrootEq
    linarith
  have hlogEight : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  calc
    Real.log (NumberField.classNumber K) ≤ Real.log ((8 : ℝ) ^ n * D) :=
      Real.log_le_log hclasspos hclass
    _ = (n : ℝ) * Real.log 8 + Real.log D := by
      rw [Real.log_mul (by positivity : (8 : ℝ) ^ n ≠ 0) hDpos.ne',
        Real.log_pow]
    _ = (n : ℝ) *
        (3 * Real.log 2 + Real.log (NumberField.rootDiscr K)) := by
      rw [hlogD, hlogEight]
      ring
    _ ≤ (Module.finrank ℚ K : ℝ) * (3 * Real.log 2 + B) := by
      change (n : ℝ) * (3 * Real.log 2 + Real.log (NumberField.rootDiscr K)) ≤
        (n : ℝ) * (3 * Real.log 2 + B)
      gcongr

/-- A degree-six field whose root discriminant is at most three times that
of the fixed cubic certificate has class-number base-three ceiling at most
`67430`. -/
theorem fixed_degree_six_clog_classNumber_le
    (K : Type) [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 6)
    (hroot : Real.log (NumberField.rootDiscr K) ≤
      Real.log 3 + 16050 * Real.log 2) :
    Nat.clog 3 (NumberField.classNumber K) ≤ 67430 := by
  have hclass := log_classNumber_le_sharp_of_rootDiscr_bound
    (Real.log 3 + 16050 * Real.log 2) K hroot
  have hclass' : Real.log (NumberField.classNumber K) ≤
      96318 * Real.log 2 + 6 * Real.log 3 := by
    rw [hdegree] at hclass
    norm_num at hclass ⊢
    linarith only [hclass]
  have hclog := ClassNumberNumerics.cast_clog_three_le_one_add_log
    (NumberField.classNumber K)
  have hlog2 : Real.log 2 < (7 / 10 : ℝ) :=
    Real.log_two_lt_d9.trans (by norm_num)
  have hlog3 : (1 : ℝ) < Real.log 3 :=
    (show (1 : ℝ) < 1.0986122885 by norm_num).trans
      Real.log_three_gt_d9
  have hlog3pos : 0 < Real.log 3 := by linarith only [hlog3]
  have hratio : Real.log (NumberField.classNumber K) / Real.log 3 <
      67429 := by
    rw [div_lt_iff₀ hlog3pos]
    have hlog2nonneg : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    nlinarith only [hclass', hlog2, hlog2nonneg, hlog3]
  have hbReal : (Nat.clog 3 (NumberField.classNumber K) : ℝ) < 67430 := by
    linarith only [hclog, hratio]
  exact_mod_cast hbReal.le

def t : ℕ := (ExplicitPrimeFamily.ell - 1) ^ 2 / 20

theorem t_eq : t = 128640 := by
  norm_num [t, ExplicitPrimeFamily.ell]

/-- Exact GS inequality at the retained generator-rank lower bound when the
killed detectors lie in the index-three core. -/
theorem fixed_core_gs_numeric :
    4 * ((ExplicitPrimeFamily.ell - 1) + 2 + 3 * t) ≤
      (ExplicitPrimeFamily.ell - 1) ^ 2 := by
  rw [t_eq]
  norm_num [ExplicitPrimeFamily.ell]

/-- The coarser absolute relation bound supplied by the ramification-cokernel
argument still leaves a large Golod--Shafarevich margin. -/
theorem fixed_absolute_relation_gs_numeric :
    4 * (67448 + 3 * t) ≤ (ExplicitPrimeFamily.ell - 1) ^ 2 := by
  rw [t_eq]
  norm_num [ExplicitPrimeFamily.ell]

/-- The cyclotomic obstruction bound `67454` also leaves a large
Golod--Shafarevich margin for the fixed prime family. -/
theorem fixed_obstruction_relation_gs_numeric :
    4 * (67454 + 3 * t) ≤ (ExplicitPrimeFamily.ell - 1) ^ 2 := by
  rw [t_eq]
  norm_num [ExplicitPrimeFamily.ell]

/-- A deliberately context-free numerical comparison, kept separate so the
arithmetic normalizer never traverses the explicit discriminant product. -/
theorem fixed_log_ratio_lt :
    12 * (16051 * Real.log 2) / Real.log 3 < 134997 := by
  have hlog2 : Real.log 2 < (7 / 10 : ℝ) :=
    Real.log_two_lt_d9.trans (by norm_num)
  have hlog3 : (1 : ℝ) < Real.log 3 :=
    (show (1 : ℝ) < 1.0986122885 by norm_num).trans
      Real.log_three_gt_d9
  have hlog3pos : 0 < Real.log 3 := by linarith only [hlog3]
  rw [div_lt_iff₀ hlog3pos]
  nlinarith only [hlog2, hlog3]

/-- Exact GS inequality for the fixed family and the enlarged killed-prime
count `t = floor ((ell-1)^2 / 20)`. -/
theorem fixed_gs_numeric
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3)
    (hdisc : (NumberField.discr F).natAbs =
      (∏ i, ExplicitPrimeFamily.r i) ^ 2) :
    4 * (Nat.clog 3 (NumberField.classNumber F) + 2 + 3 * t) ≤
      (ExplicitPrimeFamily.ell - 1) ^ 2 := by
  have hroot := fixed_rootDiscr_log_bound F hcubic hdisc
  have hBnonneg : 0 ≤ 16050 * Real.log 2 := by positivity
  have hclass := log_classNumber_le_of_cubic_rootDiscr_bound
    (16050 * Real.log 2) hBnonneg F hcubic hroot
  have hclog := ClassNumberNumerics.cast_clog_three_le_one_add_log
    (NumberField.classNumber F)
  have hlog3pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hclass' : Real.log (NumberField.classNumber F) ≤
      12 * (16051 * Real.log 2) := by
    calc
      Real.log (NumberField.classNumber F) ≤
          12 * (Real.log 2 + 16050 * Real.log 2) := hclass
      _ = 12 * (16051 * Real.log 2) := by ring
  have hdiv : Real.log (NumberField.classNumber F) / Real.log 3 <
      134997 :=
    (div_le_div_of_nonneg_right hclass' hlog3pos.le).trans_lt
      fixed_log_ratio_lt
  have hbReal :
      (Nat.clog 3 (NumberField.classNumber F) : ℝ) + 2 < 135000 := by
    linarith only [hclog, hdiv]
  have hbNat : Nat.clog 3 (NumberField.classNumber F) + 2 ≤ 135000 := by
    exact_mod_cast hbReal.le
  rw [t_eq]
  norm_num [ExplicitPrimeFamily.ell]
  omega

/-- Exact positive entropy margin for the fixed family. -/
theorem fixed_gamma_positive
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3)
    (hdisc : (NumberField.discr F).natAbs =
      (∏ i, ExplicitPrimeFamily.r i) ^ 2) :
    0 < (t : ℝ) * Real.log 2 -
      Real.log ((max 2 (2 * NumberField.rootDiscr F)) ^ (8 : ℝ)) := by
  have hroot := fixed_rootDiscr_log_bound F hcubic hdisc
  have hrdOne := one_le_rootDiscr F
  have hrdPos : 0 < NumberField.rootDiscr F := lt_of_lt_of_le zero_lt_one hrdOne
  have hmax : max (2 : ℝ) (2 * NumberField.rootDiscr F) =
      2 * NumberField.rootDiscr F := by
    rw [max_eq_right]
    nlinarith
  have hlogMul : Real.log (2 * NumberField.rootDiscr F) =
      Real.log 2 + Real.log (NumberField.rootDiscr F) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hrdPos.ne']
  have hlogBase : Real.log (2 * NumberField.rootDiscr F) ≤
      16051 * Real.log 2 := by
    rw [hlogMul]
    linarith
  have hlogPow :
      Real.log ((2 * NumberField.rootDiscr F) ^ (8 : ℝ)) ≤
        128408 * Real.log 2 := by
    rw [Real.log_rpow (mul_pos (by norm_num) hrdPos)]
    nlinarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hmax]
  rw [show (t : ℝ) = 128640 by exact_mod_cast t_eq]
  nlinarith

end Submission.Tower.FixedPrimeNumerics
