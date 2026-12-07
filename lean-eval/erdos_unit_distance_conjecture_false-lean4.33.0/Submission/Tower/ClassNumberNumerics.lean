import Submission.ClassNumberBound
import Mathlib.Data.Nat.Log

namespace Submission.Tower.ClassNumberNumerics

/-- The upper natural logarithm in base three is bounded by the usual real
logarithm, with the one-unit ceiling error made explicit. -/
theorem cast_clog_three_le_one_add_log (n : ℕ) :
    (Nat.clog 3 n : ℝ) ≤ 1 + Real.log n / Real.log 3 := by
  by_cases hn : n ≤ 1
  · have hn_cases : n = 0 ∨ n = 1 := by omega
    rcases hn_cases with rfl | rfl <;> norm_num
  · have hn' : 1 < n := Nat.lt_of_not_ge hn
    have hbpos : 0 < Nat.clog 3 n := Nat.clog_pos (by decide) hn'
    have hpowNat : 3 ^ (Nat.clog 3 n).pred < n :=
      Nat.pow_pred_clog_lt_self (by decide) hn'
    have hpowReal : (3 : ℝ) ^ (Nat.clog 3 n).pred < (n : ℝ) := by
      exact_mod_cast hpowNat
    have hlog :
        ((Nat.clog 3 n).pred : ℝ) * Real.log 3 < Real.log n := by
      have := Real.log_lt_log (by positivity : 0 < (3 : ℝ) ^
        (Nat.clog 3 n).pred) hpowReal
      simpa only [Real.log_pow] using this
    have hpred : (Nat.clog 3 n).pred + 1 = Nat.clog 3 n :=
      Nat.succ_pred_eq_of_pos hbpos
    have hcast : (Nat.clog 3 n : ℝ) =
        ((Nat.clog 3 n).pred : ℝ) + 1 := by
      exact_mod_cast hpred.symm
    rw [hcast]
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hdiv : ((Nat.clog 3 n).pred : ℝ) <
        Real.log n / Real.log 3 := (lt_div_iff₀ hlog3).2 hlog
    linarith

/-- For a cubic field, the checked explicit Minkowski estimate converts a
root-discriminant logarithm bound into a class-number logarithm bound. -/
theorem log_classNumber_le_of_cubic_rootDiscr_log_bound
    (C : ℝ) (hC : 0 ≤ C) (ell : ℕ)
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3)
    (hroot : Real.log (NumberField.rootDiscr F) ≤
      C * (ell : ℝ) * Real.log (max 2 ell)) :
    Real.log (NumberField.classNumber F) ≤
      12 * (Real.log 2 + C * (ell : ℝ) * Real.log (max 2 ell)) := by
  have hlogmax_nonneg : 0 ≤ Real.log (max (2 : ℝ) (ell : ℝ)) := by
    apply Real.log_nonneg
    exact le_trans (by norm_num) (le_max_left 2 (ell : ℝ))
  have hterm_nonneg :
      0 ≤ C * (ell : ℝ) * Real.log (max (2 : ℝ) (ell : ℝ)) := by
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogbase : Real.log (max 2 (NumberField.rootDiscr F)) ≤
      Real.log 2 + C * (ell : ℝ) * Real.log (max 2 ell) := by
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
    _ ≤ 12 * (Real.log 2 +
        C * (ell : ℝ) * Real.log (max 2 ell)) := by gcongr

/-- If the base-field relation contribution uses at most one twentieth of
the quadratic generator margin, then killing
`3 * floor((ell-1)^2/100)` Frobenius elements still leaves the exact finite
Golod--Shafarevich contradiction. -/
theorem gs_numeric_of_cast_clog_bound (ell classNumber : ℕ)
    (hclog : (Nat.clog 3 classNumber : ℝ) + 2 ≤
      (((ell - 1) ^ 2 : ℕ) : ℝ) / 20) :
    4 * (Nat.clog 3 classNumber + 2 +
      3 * ((ell - 1) ^ 2 / 100)) ≤ (ell - 1) ^ 2 := by
  let m : ℕ := (ell - 1) ^ 2
  have hfloorNat : 100 * (m / 100) ≤ m := Nat.mul_div_le m 100
  have hfloor : ((m / 100 : ℕ) : ℝ) ≤ (m : ℝ) / 100 := by
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).2 (by
      have : (m / 100) * 100 ≤ m := by simpa [mul_comm] using hfloorNat
      exact_mod_cast this)
  have hclog' : (Nat.clog 3 classNumber : ℝ) + 2 ≤
      (m : ℝ) / 20 := by simpa [m] using hclog
  have hreal :
      (4 * (Nat.clog 3 classNumber + 2 + 3 * (m / 100)) : ℕ) ≤
        (m : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast hreal

/-- Fully arithmetic form of the preceding bridge.  The displayed real
inequality is the only asymptotic estimate that remains after applying the
checked Minkowski and upper-logarithm bounds. -/
theorem gs_numeric_of_cubic_rootDiscr_log_bound
    (C : ℝ) (hC : 0 ≤ C) (ell : ℕ)
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3)
    (hroot : Real.log (NumberField.rootDiscr F) ≤
      C * (ell : ℝ) * Real.log (max 2 ell))
    (hasymptotic :
      3 + 12 * (Real.log 2 +
        C * (ell : ℝ) * Real.log (max 2 ell)) / Real.log 3 ≤
          (((ell - 1) ^ 2 : ℕ) : ℝ) / 20) :
    4 * (Nat.clog 3 (NumberField.classNumber F) + 2 +
      3 * ((ell - 1) ^ 2 / 100)) ≤ (ell - 1) ^ 2 := by
  apply gs_numeric_of_cast_clog_bound
  have hclog := cast_clog_three_le_one_add_log
    (NumberField.classNumber F)
  have hclass := log_classNumber_le_of_cubic_rootDiscr_log_bound
    C hC ell F hcubic hroot
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hdiv : Real.log (NumberField.classNumber F) / Real.log 3 ≤
      (12 * (Real.log 2 +
        C * (ell : ℝ) * Real.log (max 2 ell))) / Real.log 3 :=
    div_le_div_of_nonneg_right hclass hlog3.le
  linarith

/-- The real inequality required by
`gs_numeric_of_cubic_rootDiscr_log_bound` holds uniformly for all sufficiently
large `ell`.  This is the precise `ell * log ell = o(ell^2)` step. -/
theorem eventually_cubic_classNumber_gs_asymptotic
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ ell0 : ℕ, ∀ ell ≥ ell0,
      3 + 12 * (Real.log 2 +
        C * (ell : ℝ) * Real.log (max 2 ell)) / Real.log 3 ≤
          (((ell - 1) ^ 2 : ℕ) : ℝ) / 20 := by
  let D : ℝ := 12 / Real.log 3
  let A : ℝ := 3 + D * Real.log 2
  let eps : ℝ := 1 / (160 * (1 + D * C))
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : 0 < A := by
    dsimp [A]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hden : 0 < 160 * (1 + D * C) := by positivity
  have heps : 0 < eps := by dsimp [eps]; positivity
  have hsmall_nat :
      (fun n : ℕ ↦ Real.log (n : ℝ)) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ)) := by
    simpa using
      (Asymptotics.IsLittleO.natCast_atTop (R := ℝ)
        Real.isLittleO_log_id_atTop)
  have hsmall_eps : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) ≤ eps * (n : ℝ) := by
    filter_upwards [Asymptotics.IsLittleO.def hsmall_nat heps] with n hn
    have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
    have habs : |Real.log (n : ℝ)| ≤ eps * (n : ℝ) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hn_nonneg] using hn
    exact (le_abs_self _).trans habs
  obtain ⟨Nlog, hNlog⟩ := Filter.eventually_atTop.mp hsmall_eps
  obtain ⟨Nconst, hNconst⟩ := exists_nat_ge (160 * A)
  refine ⟨max 4 (max Nlog Nconst), ?_⟩
  intro ell hell
  have hell4 : 4 ≤ ell := (le_max_left 4 _).trans hell
  have hellLog : Nlog ≤ ell :=
    (le_max_left Nlog Nconst).trans ((le_max_right 4 _).trans hell)
  have hellConst : Nconst ≤ ell :=
    (le_max_right Nlog Nconst).trans ((le_max_right 4 _).trans hell)
  have hellReal : (4 : ℝ) ≤ ell := by exact_mod_cast hell4
  have hellNonneg : 0 ≤ (ell : ℝ) := by positivity
  have hmax : max (2 : ℝ) (ell : ℝ) = ell :=
    max_eq_right (by linarith)
  have hlogell : Real.log (ell : ℝ) ≤ eps * (ell : ℝ) :=
    hNlog ell hellLog
  have hcoef : D * C * eps ≤ 1 / 160 := by
    dsimp [eps]
    rw [show D * C * (1 / (160 * (1 + D * C))) =
      D * C / (160 * (1 + D * C)) by ring]
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg hD.le hC]
  have hvariable :
      D * C * (ell : ℝ) * Real.log ell ≤ (ell : ℝ) ^ 2 / 160 := by
    calc
      D * C * (ell : ℝ) * Real.log ell ≤
          D * C * (ell : ℝ) * (eps * (ell : ℝ)) := by
        gcongr
      _ = (D * C * eps) * (ell : ℝ) ^ 2 := by ring
      _ ≤ (1 / 160) * (ell : ℝ) ^ 2 := by gcongr
      _ = (ell : ℝ) ^ 2 / 160 := by ring
  have hconstCast : 160 * A ≤ (ell : ℝ) := by
    exact hNconst.trans (by exact_mod_cast hellConst)
  have hellOne : (1 : ℝ) ≤ ell := by linarith
  have hellSq : (ell : ℝ) ≤ (ell : ℝ) ^ 2 := by nlinarith
  have hconstant : A ≤ (ell : ℝ) ^ 2 / 160 := by nlinarith
  have hlhs :
      3 + 12 * (Real.log 2 +
        C * (ell : ℝ) * Real.log (max 2 ell)) / Real.log 3 ≤
          (ell : ℝ) ^ 2 / 80 := by
    rw [hmax]
    have hid :
        3 + 12 * (Real.log 2 +
          C * (ell : ℝ) * Real.log ell) / Real.log 3 =
          A + D * C * (ell : ℝ) * Real.log ell := by
      dsimp [A, D]
      field_simp [hlog3.ne']
      ring
    rw [hid]
    nlinarith
  have hhalf : (ell : ℝ) / 2 ≤ (ell : ℝ) - 1 := by linarith
  have hsq : (ell : ℝ) ^ 2 / 4 ≤ ((ell : ℝ) - 1) ^ 2 := by
    nlinarith [sq_nonneg ((ell : ℝ) - 1), sq_nonneg ((ell : ℝ) / 2)]
  have hcastSub : (((ell - 1) ^ 2 : ℕ) : ℝ) =
      ((ell : ℝ) - 1) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ ell)]
    norm_num
  rw [hcastSub]
  nlinarith

/-- Uniform final form: any cubic field in a family satisfying
`log(rootDiscr F) ≤ C * ell * log(max 2 ell)` obeys the exact natural-number
Golod--Shafarevich threshold once `ell` is sufficiently large. -/
theorem eventually_cubic_classNumber_gs_numeric
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ ell0 : ℕ, ∀ ell ≥ ell0,
      ∀ (F : Type) [Field F] [NumberField F],
        Module.finrank ℚ F = 3 →
        Real.log (NumberField.rootDiscr F) ≤
          C * (ell : ℝ) * Real.log (max 2 ell) →
        4 * (Nat.clog 3 (NumberField.classNumber F) + 2 +
          3 * ((ell - 1) ^ 2 / 100)) ≤ (ell - 1) ^ 2 := by
  obtain ⟨ell0, hell0⟩ := eventually_cubic_classNumber_gs_asymptotic C hC
  refine ⟨ell0, ?_⟩
  intro ell hell F _ _ hcubic hroot
  exact gs_numeric_of_cubic_rootDiscr_log_bound C hC ell F hcubic hroot
    (hell0 ell hell)

end Submission.Tower.ClassNumberNumerics
