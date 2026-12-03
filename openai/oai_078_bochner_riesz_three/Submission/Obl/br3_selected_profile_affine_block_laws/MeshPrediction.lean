/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshPrediction.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ObservationPrediction
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshMinimality

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology Set
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh

/-- Every downward-rounded fixed binary depth has the requested limit. -/
theorem dyadicTimeDepth_level_tendsto {ρ : ℕ → ℝ} {r : ℝ}
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1) (hlim : Tendsto ρ atTop (𝓝 0)) (hr : 0 ≤ r) :
    Tendsto (fun l => dyadicTimeDepth (ρ l) (dyadicTimeLevel (ρ l) r)) atTop (𝓝 r) := by
  have he : Tendsto (fun l => Real.log 2 / Real.log (1 / ρ l)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hlim)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun l => r - Real.log 2 / Real.log (1 / ρ l)) atTop (𝓝 r) by
      simpa only [sub_zero] using (tendsto_const_nhds.sub he)) tendsto_const_nhds
  · intro l
    linarith only [(dyadicTimeDepth_level_bounds (hρ l) (hρ1 l) hr).2.2]
  · intro l
    exact (dyadicTimeDepth_level_bounds (hρ l) (hρ1 l) hr).2.1

theorem prefixBelow_of_depth_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    {N : ℕ} {stage : Option ℕ} (h : dyadicTimeDepth ρ N ≤ stageDuration ρ stage) :
    PrefixBelow N stage := by
  cases stage with
  | none => trivial
  | some M =>
    change N ≤ M
    by_contra! hMN
    have hh : dyadicTimeDepth ρ M < dyadicTimeDepth ρ N := by
      unfold dyadicTimeDepth
      exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hMN) (Real.log_pos (by norm_num)))
        (Real.log_pos ((one_lt_div hρ).mpr hρ1))
    exact not_lt_of_ge h hh

namespace FiniteApertureMesh

variable {I : Type} [Fintype I] {n m : ℕ} {γ ρ L : ℝ}
  {V A : Fin n → ℂ} {c : Fin m → ℝ}
  {originalLaw : (Fin n × Fin m) → ℝ} {stages : I → Option ℕ}
  (M : FiniteApertureMesh γ ρ L V A c originalLaw stages)

noncomputable def constantTable (i : I) :
    ApertureTable γ ρ (stageDuration ρ (stages i)) L (M.observation i).b (M.observation i).a :=
  (M.observation i).obs.toConstantTable M.nonneg M.prob
    (M.observation i).b_eq (M.observation i).a_eq M.cap

theorem constantTable_level (i : I) : (M.constantTable i).level = M.level := rfl

theorem constantTable_score (i : I) : (M.constantTable i).score = (M.observation i).score γ :=
  (M.observation i).obs.toConstantTable_score M.nonneg M.prob
    (M.observation i).b_eq (M.observation i).a_eq M.cap

theorem constantTable_timeEntropy (i : I) :
    apertureTimeEntropy (M.constantTable i) / Real.log (1 / ρ) = M.observationTimeEntropy i := by
  rw [constantTable, ApertureObservation.toConstantTable_timeEntropy]
  rfl

theorem constantTable_coarseTimeEntropy (i : I) (N : ℕ) (hN : PrefixBelow N (stages i)) :
    apertureCoarseTimeEntropy (M.constantTable i) N / Real.log (1 / ρ) = M.prefixTimeEntropy N := by
  classical
  rw [constantTable, ApertureObservation.toConstantTable_coarseTimeEntropy]
  unfold prefixTimeEntropy
  apply congrArg (fun x : ℝ => x / Real.log (1 / ρ))
  apply obs_condEnt_congr_support
  intro ω hω
  rw [M.clock i ω (lt_of_le_of_ne (M.nonneg ω) (Ne.symm hω)), dyadicTimeCell_stage hN]

end FiniteApertureMesh

namespace DyadicShapeTimeLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  (R : DyadicShapeTimeLimits S)

/-- Every actual retained aperture predicts its complete normal prefix,
on the very same scalar/time subsequence. -/
theorem angular_prediction (hγ : 0 < γ) (hγ1 : γ < 1) (hm : 0 < m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    (q : DyadicTimeIndex) :
    Tendsto (fun l => apertureAngleGivenTime
      ((S.mesh (R.shape.index l)).constantTable (dyadicObservationIndex q (R.shape.index l)))
      (((S.mesh (R.shape.index l)).observation (dyadicObservationIndex q (R.shape.index l))).a -
        ((S.mesh (R.shape.index l)).observation (dyadicObservationIndex q (R.shape.index l))).b) /
      Real.log (1 / F.seq.ρ (S.index (R.shape.index l)))) atTop (𝓝 0) := by
  let M := fun l => S.mesh (R.shape.index l)
  let i := fun l => dyadicObservationIndex q (R.shape.index l)
  let ρ := fun l => F.seq.ρ (S.index (R.shape.index l))
  let T := fun l => stageDuration (ρ l)
    (roundedClockStages (ρ l) (dyadicMenuTime (R.shape.index l)) (i l))
  have hρlim : Tendsto ρ atTop (𝓝 0) :=
    (F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop).comp R.shape.index_strict.tendsto_atTop
  have hT : Tendsto T atTop (𝓝 (dyadicIndexTime q)) :=
    (S.duration_at_dyadic_tendsto q).comp R.shape.index_strict.tendsto_atTop
  have hlevel : Tendsto (fun l => (M l).level) atTop (𝓝 F.τ) :=
    S.level_tendsto.comp R.shape.index_strict.tendsto_atTop
  have hscore : Tendsto (fun l => ((M l).constantTable (i l)).score) atTop
      (𝓝 (F.τ + β * dyadicIndexTime q)) := by
    simp_rw [FiniteApertureMesh.constantTable_score]
    exact (S.score_at_dyadic_tendsto q).comp R.shape.index_strict.tendsto_atTop
  have hdef : Tendsto (fun l => ((M l).constantTable (i l)).level + β * T l -
      ((M l).constantTable (i l)).score) atTop (𝓝 0) := by
    simpa only [FiniteApertureMesh.constantTable_level, sub_self] using
      ((hlevel.add (hT.const_mul β)).sub hscore)
  have he : 0 < R.shape.a q - R.shape.b q :=
    lt_of_lt_of_le (mul_pos hm (dyadicIndexTime_mem q).1) (R.aspect_lower_dyadic Hbelow q)
  exact aperture_aspect_prediction_of_limits (K := 1 + m) hγ hγ1 (dyadicIndexTime_mem q).1 he Hbase
    ρ T (fun l => 1 + F.seq.a (S.index (R.shape.index l)))
    (fun l => ((M l).observation (i l)).b) (fun l => ((M l).observation (i l)).a)
    (fun l => (M l).constantTable (i l))
    (fun l => F.seq.precision_pos (S.index (R.shape.index l)))
    (fun l => F.seq.precision_lt_one (S.index (R.shape.index l))) hρlim hT
    ((R.shape.a_tendsto q).sub (R.shape.b_tendsto q))
    (fun l => ⟨((M l).observation (i l)).bounds.1, ((M l).observation (i l)).bounds.2.1,
      ((M l).observation (i l)).bounds.2.2, by linarith only [F.seq.aspect_le (S.index (R.shape.index l))]⟩)
    (fun l => ((M l).observation (i l)).obs.norm) hdef

end DyadicShapeTimeLimits

end Submission.Obl.br3_selected_profile_affine_block_laws
