/-
Adapted from: here:o084
General prepared-cut precision estimates developed by session x0308.
-/
import Submission.Lib.BR3PreparedPrecision.LogMenu

namespace Submission.Lib.BR3PreparedPrecision

/-- Selecting a common numerical level and retaining coarse fibers costs
arbitrarily little incoming credit, even if the selected probability tends
to zero. The menu tolerance precedes all analytic constants; precision
precedes the actual menu and selected event. -/
theorem uniform_log_menu_retention_budget (err : ℝ) (herr : 0 < err) (d : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ Ctag z : ℝ, 0 < Ctag → 0 < z →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < min ε₀ 1 →
        ∀ q : ℕ, 0 < q → Real.log (q : ℝ) ≤ ω * Real.log (1 / ε) →
        ∀ pA : ℝ, 1 / (Ctag * (q : ℝ) ^ d) ≤ pA →
          0 < pA ∧ Real.log (1 / (pA * z)) / Real.log (1 / ε) ≤ err ∧
            ∀ k η : ℝ, ε ^ (k - η) / (pA * z) ≤ ε ^ (k - η - err) := by
  let ω := err / (2 * ((d : ℝ) + 1))
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hdω : (d : ℝ) * ω ≤ err / 2 := by
    calc
      _ ≤ ((d : ℝ) + 1) * ω := by linarith only [hω]
      _ = _ := by dsimp [ω]; field_simp
  refine ⟨ω, hω, ?_⟩
  intro Ctag z hCtag hz
  let Cfixed := Real.log (Ctag / z)
  obtain ⟨ε₀, hε₀, hsmall⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := Cfixed) (by positivity : 0 < err / 2)
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε he heps q hq hlogq pA hpA
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hden : 0 < Ctag * (q : ℝ) ^ d := mul_pos hCtag (pow_pos hqR d)
  have hpA0 : 0 < pA := (div_pos zero_lt_one hden).trans_le hpA
  have hpAz : 0 < pA * z := mul_pos hpA0 hz
  have hinv : 1 / (pA * z) ≤ (Ctag / z) * (q : ℝ) ^ d := by
    apply (div_le_iff₀ hpAz).mpr
    have hlow : 1 ≤ pA * (Ctag * (q : ℝ) ^ d) := (div_le_iff₀ hden).mp hpA
    exact hlow.trans_eq (by field_simp [hz.ne'])
  have hlog : Real.log (1 / (pA * z)) ≤ Cfixed + (d : ℝ) * Real.log (q : ℝ) := by
    have hh := Real.log_le_log (div_pos zero_lt_one hpAz) hinv
    rwa [Real.log_mul (div_ne_zero hCtag.ne' hz.ne') (pow_ne_zero d hqR.ne'), Real.log_pow] at hh
  have hell : 0 < Real.log (1 / ε) :=
    Real.log_pos ((one_lt_div he).mpr (heps.trans_le (min_le_right _ _)))
  have hc : Cfixed < err / 2 * Real.log (1 / ε) := (div_lt_iff₀ hell).mp (hsmall ε he heps)
  have hdq := mul_le_mul_of_nonneg_left hlogq (Nat.cast_nonneg d)
  have hw := mul_le_mul_of_nonneg_right hdω hell.le
  have hnum : Real.log (1 / (pA * z)) ≤ err * Real.log (1 / ε) := by
    nlinarith only [hlog, hc, hdq, hw]
  refine ⟨hpA0, (div_le_iff₀ hell).mpr hnum, ?_⟩
  have hpower : 1 / (pA * z) ≤ ε ^ (-err) := by
    apply (Real.log_le_log_iff (div_pos zero_lt_one hpAz) (Real.rpow_pos_of_pos he _)).mp
    rw [Real.log_rpow he]
    simpa only [one_div, Real.log_inv, mul_neg, neg_mul] using hnum
  intro k η
  calc
    _ = ε ^ (k - η) * (1 / (pA * z)) := by ring
    _ ≤ ε ^ (k - η) * ε ^ (-err) :=
      mul_le_mul_of_nonneg_left hpower (Real.rpow_pos_of_pos he _).le
    _ = _ := by rw [← Real.rpow_add he]; congr 1

end Submission.Lib.BR3PreparedPrecision
