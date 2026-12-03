import Submission.Obl.br3_ren_wang.Supercritical.GlobalRates
import Submission.Obl.br3_ren_wang.EndpointLinearRate
import Submission.Lib.BR3ChartChainCuts

namespace Submission.Obl.br3_ren_wang.Supercritical

open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
open Submission.Lib.BR3ChartChainCuts (central rate)

-- Adapted from this LOT tree, o209/x0826, c1581753.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/BestWindowRates.lean.
/-- The classical exponent at all nonnegative point and pencil
dimensions, including the two actual zero-dimensional boundaries. -/
theorem frozen_classical_rate {s d : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) :
    MI.RFrozen s d (min s d) := by
  by_cases hs0 : s = 0
  · rw [hs0, min_eq_left hd]
    exact frozen_zero_rate 0 d
  by_cases hd0 : d = 0
  · rw [hd0, min_eq_right hs]
    exact frozen_zero_rate s 0
  have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have hdp : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
  by_cases hds : d ≤ s
  · rw [min_eq_right hds]
    intro α hα
    obtain ⟨η, D, c, hη, hD, hc, hbound⟩ :=
      Submission.br3_rw_classical s d α hsp hs1 hdp hds hα
    refine ⟨η, D, c, hη, hD, hc, ?_⟩
    intro ρ hρ hρD P m T hcfg
    apply hbound ρ hρ hρD P hcfg.1 hcfg.2.1 hcfg.2.2.1 hcfg.2.2.2.1 m T
    intro x hx
    obtain ⟨hcard, hbox, hsep, hnc, hinc⟩ := hcfg.2.2.2.2.2 x hx
    refine ⟨?_, ?_, hbox, hsep, hnc, hinc⟩
    · exact_mod_cast hcard.ge
    · rw [hcard]
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      linarith
  · rw [min_eq_left (le_of_not_ge hds)]
    exact frozenR_iff_incidenceBound.mpr (classical_incidence_bound hs hs1 (lt_of_not_ge hds))

/-- The maximum of two supplied exponents is available by choosing
the stronger one before any source data are quantified. -/
theorem frozen_max_rate {s d a b : ℝ} (ha : MI.RFrozen s d a) (hb : MI.RFrozen s d b) :
    MI.RFrozen s d (max a b) := by
  by_cases hab : a ≤ b
  · simpa only [max_eq_right hab] using hb
  · simpa only [max_eq_left (le_of_not_ge hab)] using ha

/-- All four positive-pencil branches of the accepted full chart rate
are actual frozen incidence estimates. The pencil endpoint one is
classical; no limiting positive-pencil assertion at zero is used. -/
theorem global_full_chart_rate {s d γ : ℝ} (hγ : 0 < γ)
    (hR : GlobalRate γ) (hend : EndpointFamily)
    (hs : 0 < s) (hs1 : s ≤ 1) (hd : 0 ≤ d) :
    MI.RFrozen s d (rate s γ d) := by
  by_cases hds : d ≤ s
  · rw [Submission.Lib.BR3ChartChainCuts.rate_eq_dimension hs.le hs1 hd hds]
    simpa only [min_eq_right hds] using frozen_classical_rate hs.le hs1 hd
  have hsd : s < d := lt_of_not_ge hds
  by_cases hsone : s = 1
  · subst s
    rw [Submission.Lib.BR3ChartChainCuts.rate_eq_one (by norm_num) le_rfl
      (by linarith only [hsd] : 2 - 1 ≤ d)]
    simpa only [min_eq_left hsd.le] using frozen_classical_rate (by norm_num : (0 : ℝ) ≤ 1) le_rfl hd
  have hslt : s < 1 := lt_of_le_of_ne hs1 hsone
  by_cases htop : 2 - s ≤ d
  · rw [Submission.Lib.BR3ChartChainCuts.rate_eq_one hs.le hs1 htop]
    exact frozenR_iff_incidenceBound.mpr
      ((frozenR_iff_incidenceBound.mp (hend s hs hslt)).mono_dimensions le_rfl htop)
  have hdtop : d ≤ 2 - s := (lt_of_not_ge htop).le
  have hclass : MI.RFrozen s d s := by
    simpa only [min_eq_left hsd.le] using frozen_classical_rate hs.le hs1 hd
  have hwolff : MI.RFrozen s d (d / 2) :=
    frozenR_iff_incidenceBound.mpr (wolff_incidence_bound hs (hs.trans hsd))
  have hendpoint : MI.RFrozen s d (s + d - 1) :=
    frozenR_iff_incidenceBound.mpr
      (EndpointLinearRate.endpoint_linear_incidence_bound hs hslt hsd hdtop)
  have hcentral : MI.RFrozen s d (central s γ d) := by
    simpa only [central, if_neg hs.ne'] using
      frozen_max_rate hclass (frozen_max_rate hwolff
        (frozen_max_rate (hR s d hs hslt hsd hdtop) hendpoint))
  have hcD := Submission.Lib.BR3ChartChainCuts.central_le_dimension hs.le hs1 hγ.le hsd.le
  have hc1 := Submission.Lib.BR3ChartChainCuts.central_le_one hs.le hs1 hγ.le hdtop
  rwa [rate, min_eq_right hc1, min_eq_right hcD]

theorem full_chart_rate_nonneg {s d γ : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) :
    0 ≤ rate s γ d := by
  apply le_min hd (le_min zero_le_one ?_)
  unfold central
  split_ifs
  · exact le_max_left _ _
  · exact hs.trans (le_max_left _ _)

theorem full_chart_rate_le_one (s d γ : ℝ) : rate s γ d ≤ 1 :=
  (min_le_right _ _).trans (min_le_left _ _)

end Submission.Obl.br3_ren_wang.Supercritical
