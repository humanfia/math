/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshTimeGrowth.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshPrediction
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedPath

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology Set MeasureTheory
open Submission.Lib.BR3RateModel
open scoped FiniteApertureMesh

namespace DyadicShapeTimeLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  (R : DyadicShapeTimeLimits S)

/-- The isotropic improvement forces positive time growth between every
positive earlier time and every retained dyadic later time. -/
theorem time_growth_dyadic (hγ : 0 < γ) (hγ1 : γ < 1) (hm : 0 < m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    {δ : ℝ} (Hbetter : FiniteBound γ (β - δ) 0)
    (q : DyadicTimeIndex) {r : ℝ} (hr : 0 < r) (hrt : r < dyadicIndexTime q) :
    δ * (dyadicIndexTime q - r) / 2 ≤ R.time (dyadicIndexTime q) - R.time r := by
  let M := fun l => S.mesh (R.shape.index l)
  let i := fun l => dyadicObservationIndex q (R.shape.index l)
  let ρ := fun l => F.seq.ρ (S.index (R.shape.index l))
  let T := fun l => stageDuration (ρ l)
    (roundedClockStages (ρ l) (dyadicMenuTime (R.shape.index l)) (i l))
  let N := fun l => dyadicTimeLevel (ρ l) r
  have hρ (l : ℕ) : 0 < ρ l := F.seq.precision_pos (S.index (R.shape.index l))
  have hρ1 (l : ℕ) : ρ l < 1 := F.seq.precision_lt_one (S.index (R.shape.index l))
  have hρlim : Tendsto ρ atTop (𝓝 0) :=
    (F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop).comp R.shape.index_strict.tendsto_atTop
  have hT : Tendsto T atTop (𝓝 (dyadicIndexTime q)) :=
    (S.duration_at_dyadic_tendsto q).comp R.shape.index_strict.tendsto_atTop
  have hR : Tendsto (fun l => dyadicTimeDepth (ρ l) (N l)) atTop (𝓝 r) :=
    dyadicTimeDepth_level_tendsto hρ hρ1 hρlim hr.le
  have hU := hT.sub hR
  have hprefix : ∀ᶠ l in atTop, PrefixBelow (N l)
      (roundedClockStages (ρ l) (dyadicMenuTime (R.shape.index l)) (i l)) := by
    filter_upwards [hU.eventually (lt_mem_nhds (sub_pos.mpr hrt))] with l hl
    change 0 < T l - dyadicTimeDepth (ρ l) (N l) at hl
    apply prefixBelow_of_depth_le (hρ l) (hρ1 l)
    change dyadicTimeDepth (ρ l) (N l) ≤ T l
    linarith only [hl]
  have hfull : Tendsto (fun l => apertureTimeEntropy ((M l).constantTable (i l)) / Real.log (1 / ρ l))
      atTop (𝓝 (R.time (dyadicIndexTime q))) := by
    apply (R.observationTimeEntropy_tendsto q).congr'
    exact Eventually.of_forall fun l => ((M l).constantTable_timeEntropy (i l)).symm
  have hcoarse : Tendsto (fun l => apertureCoarseTimeEntropy ((M l).constantTable (i l)) (N l) /
      Real.log (1 / ρ l)) atTop (𝓝 (R.time r)) := by
    have hh := R.time_tendsto.tendsto_comp R.time_lipschitz.continuous.continuousAt hR
    apply hh.congr'
    filter_upwards [hprefix] with l hl
    exact ((M l).timeProfile_dyadicTimeDepth (hρ l) (hρ1 l) (N l)).trans
      ((M l).constantTable_coarseTimeEntropy (i l) (N l) hl).symm
  have hinc : Tendsto (fun l => (apertureTimeEntropy ((M l).constantTable (i l)) -
      apertureCoarseTimeEntropy ((M l).constantTable (i l)) (N l)) / Real.log (1 / ρ l))
      atTop (𝓝 (R.time (dyadicIndexTime q) - R.time r)) := by
    simpa only [sub_div] using hfull.sub hcoarse
  have hlevel : Tendsto (fun l => (M l).level) atTop (𝓝 F.τ) :=
    S.level_tendsto.comp R.shape.index_strict.tendsto_atTop
  have hscore : Tendsto (fun l => ((M l).constantTable (i l)).score) atTop
      (𝓝 (F.τ + β * dyadicIndexTime q)) := by
    simp_rw [FiniteApertureMesh.constantTable_score]
    exact (S.score_at_dyadic_tendsto q).comp R.shape.index_strict.tendsto_atTop
  have hdef : Tendsto (fun l => ((M l).constantTable (i l)).level + β * T l -
      ((M l).constantTable (i l)).score) atTop (𝓝 0) := by
    simpa only [FiniteApertureMesh.constantTable_level, sub_self] using (hlevel.add (hT.const_mul β)).sub hscore
  exact time_increment_ge_of_prediction (K := 1 + m) hγ hγ1 hr (sub_pos.mpr hrt) Hbase Hbetter
    ρ T (fun l => 1 + F.seq.a (S.index (R.shape.index l)))
    (fun l => ((M l).observation (i l)).b) (fun l => ((M l).observation (i l)).a) N
    (fun l => (M l).constantTable (i l)) hρ hρlim hR hU
    (fun l => ⟨((M l).observation (i l)).bounds.1, ((M l).observation (i l)).bounds.2.1,
      ((M l).observation (i l)).bounds.2.2, by linarith only [F.seq.aspect_le (S.index (R.shape.index l))]⟩)
    (fun l => ((M l).observation (i l)).obs.norm) hdef
    (R.angular_prediction hγ hγ1 hm Hbase Hbelow q) hinc

/-- Continuity extends the same quantitative lower growth to every pair
of interior real times. -/
theorem time_growth (hγ : 0 < γ) (hγ1 : γ < 1) (hm : 0 < m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    {δ : ℝ} (Hbetter : FiniteBound γ (β - δ) 0)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t) (ht : t ≤ 1) :
    δ * (t - r) / 2 ≤ R.time t - R.time r := by
  obtain ⟨q, _, hq⟩ := dyadic_lower_approximation (hr.trans hrt) ht
  apply le_of_tendsto_of_tendsto
    (((hq.sub_const r).const_mul δ).div_const 2)
    ((R.time_lipschitz.continuous.continuousAt.tendsto.comp hq).sub_const (R.time r))
  filter_upwards [hq.eventually (lt_mem_nhds hrt)] with n hn
  exact R.time_growth_dyadic hγ hγ1 hm Hbase Hbelow Hbetter (q n) hr hn

/-- The actual limiting time profile has strictly positive derivative
a.e.; this is supplied by the least-aspect hypotheses, not postulated. -/
theorem time_derivative_positive (hγ : 0 < γ) (hγ1 : γ < 1) (hm : 0 < m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E) :
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), 0 < deriv R.time u ∧ deriv R.time u ≤ 1 := by
  obtain ⟨δ, hδ, Hδ⟩ := Hbelow 0 le_rfl hm
  apply positive_time_derivative R.time_lipschitz (by positivity : 0 < δ / 2)
  intro r hr t ht hrt
  have hh := R.time_growth hγ hγ1 hm Hbase Hbelow Hδ hr.1 hrt ht.2.le
  nlinarith only [hh]

end DyadicShapeTimeLimits

end Submission.Obl.br3_selected_profile_affine_block_laws
