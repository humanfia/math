-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Chart/GoodVar.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Mathlib
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Pointwise

/-!
# The pointwise good-set bound with a variable threshold

Own code of session x0827. It extends `information_ge_good` of the accepted
o207 (x0608) from one threshold `L` to a threshold `L ω` that may vary with the
sample, for instance through the conditioning label. Samples whose logarithmic
ratio is at least `L ω` contribute `L ω` each, and all other samples cost at most
`1` in total. The proof is o207's, with `L` replaced by `L ω`.
-/

open MeasureTheory ProbabilityTheory Real
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.Chart

open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
  (fm fm_pos information_table_eq_sum sum_inverse_ratio_le)

open scoped Classical

variable {Ω S T U : Type*} [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]
  [Fintype S] [Fintype T] [Fintype U]
  [MeasurableSingletonClass S] [MeasurableSingletonClass T] [MeasurableSingletonClass U]

/-- The good-set bound with a threshold depending on the sample. -/
theorem information_ge_good_var (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (A : Ω → S) (B : Ω → T) (C : Ω → U) (L : Ω → ℝ) :
    (∑ ω, if Real.exp (L ω) * (fm p (fun v => (A v, C v)) ω *
        fm p (fun v => (B v, C v)) ω) ≤ fm p (fun v => (A v, B v, C v)) ω * fm p C ω
      then L ω * p ω else 0) - 1 ≤ information (tableMeasure p) A B C := by
  rw [information_table_eq_sum p hp hsum]
  set mAC := fm p (fun v => (A v, C v))
  set mBC := fm p (fun v => (B v, C v))
  set mABC := fm p (fun v => (A v, B v, C v))
  set mC := fm p C
  have hterm : ∀ ω, (if Real.exp (L ω) * (mAC ω * mBC ω) ≤ mABC ω * mC ω
      then L ω * p ω else 0) - p ω * (mAC ω * mBC ω / (mABC ω * mC ω)) ≤
      p ω * (Real.log (mABC ω) + Real.log (mC ω) - Real.log (mAC ω) - Real.log (mBC ω)) := by
    intro ω
    rcases (hp ω).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hAC := fm_pos hp (fun v => (A v, C v)) hpos
      have hBC := fm_pos hp (fun v => (B v, C v)) hpos
      have hABC := fm_pos hp (fun v => (A v, B v, C v)) hpos
      have hC := fm_pos hp C hpos
      set R := mABC ω * mC ω / (mAC ω * mBC ω) with hR
      have hRpos : 0 < R := by positivity
      have hlog : Real.log (mABC ω) + Real.log (mC ω) - Real.log (mAC ω) -
          Real.log (mBC ω) = Real.log R := by
        rw [hR, Real.log_div (by positivity) (by positivity),
          Real.log_mul hABC.ne' hC.ne', Real.log_mul hAC.ne' hBC.ne']
        ring
      have hinv : mAC ω * mBC ω / (mABC ω * mC ω) = R⁻¹ := by
        rw [hR, inv_div]
      rw [hlog, hinv]
      have hlow : 1 - R⁻¹ ≤ Real.log R := by
        have := Real.add_one_le_exp (-Real.log R)
        rw [Real.exp_neg, Real.exp_log hRpos] at this
        linarith
      split_ifs with hg
      · have hRL : Real.exp (L ω) ≤ R := by
          rw [hR, le_div_iff₀ (by positivity)]
          exact hg
        have hlogL : L ω ≤ Real.log R := by
          rw [← Real.log_exp (L ω)]
          exact Real.log_le_log (Real.exp_pos _) hRL
        have hinvpos : 0 ≤ p ω * R⁻¹ := by positivity
        nlinarith
      · nlinarith [inv_pos.mpr hRpos]
  have hsumterm := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hterm ω
  rw [Finset.sum_sub_distrib] at hsumterm
  have hinv := sum_inverse_ratio_le p hp hsum A B C
  have hinv' : ∑ ω, p ω * (mAC ω * mBC ω / (mABC ω * mC ω)) ≤ 1 := hinv
  linarith

end Submission.Obl.br3_ren_wang.SupercriticalChart.Chart
