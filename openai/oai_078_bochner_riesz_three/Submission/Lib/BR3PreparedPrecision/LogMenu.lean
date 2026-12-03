/-
Adapted from: here:o084
General prepared-cut precision estimates developed by session x0308.
-/
import Submission.Lib.BR3PreparedPrecision.TailFloor
import Submission.Lib.BR3Transport

namespace Submission.Lib.BR3PreparedPrecision

/-- A logarithmic alphabet bound controls the literal alphabet size,
including a menu padded from a universal count instead of actual roots. -/
theorem numerical_count_le_power_of_log_bound {ε ω : ℝ} (he : 0 < ε)
    {q : ℕ} (hq : 0 < q) (hlog : Real.log (q : ℝ) ≤ ω * Real.log (1 / ε)) :
    (q : ℝ) ≤ ε ^ (-ω) := by
  apply (Real.log_le_log_iff (Nat.cast_pos.mpr hq) (Real.rpow_pos_of_pos he _)).mp
  rw [Real.log_rpow he]
  rw [one_div, Real.log_inv] at hlog
  linarith only [hlog]

/-- The natural prepared remainder for the whole numerical alphabet.
Only the derived incoming multiplicity and literal winner loss enter. -/
theorem prepared_repayment_log_remainder {q : ℕ} (hq : 0 < q)
    {Kgeo Cnat Cw LJ : ℝ} (hKgeo : 0 < Kgeo) (hCw : 0 < Cw)
    (hCwq : Cw ≤ 16 * (q : ℝ) ^ 2) (hLJ : 0 < LJ) (hLJq : LJ ≤ Kgeo * (q : ℝ)) :
    3 * Real.log (4 * Cw) + Real.log LJ + Cnat ≤
      7 * Real.log (q : ℝ) + 3 * Real.log 64 + Real.log Kgeo + Cnat := by
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hwin : Real.log (4 * Cw) ≤ Real.log 64 + 2 * Real.log (q : ℝ) := by
    have hl := Real.log_le_log (by positivity : 0 < 4 * Cw)
      (show 4 * Cw ≤ 64 * (q : ℝ) ^ 2 by linarith only [hCwq])
    rw [Real.log_mul (by norm_num : (64 : ℝ) ≠ 0) (pow_ne_zero 2 hqR.ne'), Real.log_pow] at hl
    exact hl
  have hlist : Real.log LJ ≤ Real.log Kgeo + Real.log (q : ℝ) := by
    have hl := Real.log_le_log hLJ hLJq
    rwa [Real.log_mul hKgeo.ne' hqR.ne'] at hl
  linarith only [hwin, hlist]

/-- One tiny logarithmic menu cost, chosen before analytic data, supplies
BOTH the whole-energy prepared tail floor and the exact natural repayment
remainder. This applies to any literal padded alphabet; no identification
with the maximum actual source count is required. Tail order precedes all
later tail/coherence and incoming-list constants. -/
theorem uniform_log_menu_prepared_guards (err : ℝ) (herr : 0 < err) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ K A τ : ℝ, 0 ≤ K → 0 < τ →
      ∃ k : ℕ, ∀ Ctail Kgeo Cnat : ℝ, 0 ≤ Ctail → 0 < Kgeo →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < min ε₀ 1 →
          ∀ q : ℕ, 0 < q → Real.log (q : ℝ) ≤ ω * Real.log (1 / ε) →
          (∀ (N E : ℝ) (y z : ℂ) (T : ℝ), 0 ≤ N → 0 ≤ E → N ^ 2 ≤ K * E →
            ε ^ A * E ≤ ‖y‖ ^ 2 → ‖y‖ ^ 2 ≤ 16 * (q : ℝ) ^ 2 * ‖z‖ ^ 2 →
            ε ^ (-τ) ≤ T → 2 ≤ T ∧ 2 * Ctail * T ^ (-((k : ℝ) + 1)) * N ≤ ‖z‖) ∧
          (∀ Cw LJ : ℝ, 0 < Cw → Cw ≤ 16 * (q : ℝ) ^ 2 →
            0 < LJ → LJ ≤ Kgeo * (q : ℝ) →
            (3 * Real.log (4 * Cw) + Real.log LJ + Cnat) / Real.log (1 / ε) ≤ err) := by
  let ω := err / 14
  refine ⟨ω, by dsimp [ω]; positivity, ?_⟩
  intro K A τ hK hτ
  obtain ⟨k, hk⟩ := uniform_scalar_winner_tail_floor K A τ 1 ω hK hτ (by norm_num)
  refine ⟨k, ?_⟩
  intro Ctail Kgeo Cnat hCtail hKgeo
  obtain ⟨εtail, hεtail, htail⟩ := hk Ctail hCtail
  let Cfixed := 3 * Real.log 64 + Real.log Kgeo + Cnat
  obtain ⟨εlog, hεlog, hsmall⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := Cfixed) (by positivity : 0 < err / 2)
  refine ⟨min εtail εlog, lt_min hεtail hεlog, ?_⟩
  intro ε he heps q hq hlog
  have het : ε < min εtail 1 := heps.trans_le (min_le_min (min_le_left _ _) le_rfl)
  have hel : ε < min εlog 1 := heps.trans_le (min_le_min (min_le_right _ _) le_rfl)
  have hell : 0 < Real.log (1 / ε) :=
    Real.log_pos ((one_lt_div he).mpr (heps.trans_le (min_le_right _ _)))
  have hqbound := numerical_count_le_power_of_log_bound he hq hlog
  refine ⟨?_, ?_⟩
  · intro N E y z T hN hE henergy hfloor hmass hT
    apply htail ε he het q N E y z T _ hN hE henergy hfloor hmass hT
    simpa only [one_mul] using hqbound
  · intro Cw LJ hCw hCwq hLJ hLJq
    have hrem := prepared_repayment_log_remainder (Cnat := Cnat) hq hKgeo hCw hCwq hLJ hLJq
    have hc : Cfixed < err / 2 * Real.log (1 / ε) :=
      (div_lt_iff₀ hell).mp (hsmall ε he hel)
    apply (div_le_iff₀ hell).mpr
    dsimp only [Cfixed] at hc
    dsimp only [ω] at hlog
    linarith only [hrem, hc, hlog]

/-- A logarithmic numerical-menu bound absorbs any fixed geometric
multiplicity into the SAME prescribed buffer constant. The menu tolerance
precedes both constants, and the precision precedes the actual menu. -/
theorem uniform_log_menu_multiplicity_budget (η : ℝ) (hη : 0 < η) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ C K : ℝ, 0 < C → 0 ≤ K →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < min ε₀ 1 →
        ∀ q : ℕ, 0 < q → Real.log (q : ℝ) ≤ ω * Real.log (1 / ε) →
          (q : ℝ) * K ≤ C * ε ^ (-η) := by
  let ω := η / 2
  have hω : 0 < ω := by dsimp [ω]; positivity
  refine ⟨ω, hω, ?_⟩
  intro C K hC hK
  obtain ⟨ε₀, hε₀, hsmall⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := Real.log ((K + 1) / C)) (by positivity : 0 < η / 2)
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε he heps q hq hlog
  have hell : 0 < Real.log (1 / ε) :=
    Real.log_pos ((one_lt_div he).mpr (heps.trans_le (min_le_right _ _)))
  have hK1 : 0 < K + 1 := by positivity
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hc := (div_lt_iff₀ hell).mp (hsmall ε he heps)
  rw [Real.log_div hK1.ne' hC.ne'] at hc
  have hbig : (q : ℝ) * (K + 1) ≤ C * ε ^ (-η) := by
    apply (Real.log_le_log_iff (mul_pos hqR hK1)
      (mul_pos hC (Real.rpow_pos_of_pos he _))).mp
    rw [Real.log_mul hqR.ne' hK1.ne',
      Real.log_mul hC.ne' (Real.rpow_pos_of_pos he _).ne', Real.log_rpow he]
    simp only [one_div, Real.log_inv] at hlog hc
    dsimp only [ω] at hlog
    linarith only [hlog, hc]
  exact (mul_le_mul_of_nonneg_left (by linarith : K ≤ K + 1) hqR.le).trans hbig

end Submission.Lib.BR3PreparedPrecision
