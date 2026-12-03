/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshRealTimeNormalPrediction.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshRealTimeNormalPrediction.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshFixedTimeNormalPrediction

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology Set
open Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh

namespace ScalarShapePath

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  {R : DyadicShapeTimeLimits S} (P : ScalarShapePath R.shape)

/-- Original normal prediction at EVERY real interior time, on the same
laws already used for the matched path. Dense clocks are extended using
the exact common scalar prefix tree; no law is reselected. -/
theorem original_normal_given_real_time_tendsto_zero
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    (hchart : ∀ n i j, 0 < (F.seq.data n).p i j →
      |((F.seq.data n).r j).im| ≤ |((F.seq.data n).r j).re|)
    {K : NNReal} (b : ℝ → ℝ) (hb : LipschitzWith K b)
    (heq : EqOn P.b b (Ioc 0 1))
    (hmatch : ∀ u ∈ Ioc (0 : ℝ) 1, P.a u - P.b u = m * u)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (D : ℕ → ℝ)
    (hD : Tendsto D atTop (𝓝 (m * u))) :
    Tendsto (fun l => Obs.condEnt (S.mesh (R.shape.index l)).p
      (fun ω => scalarDepthBin (F.seq.ρ (S.index (R.shape.index l))) (D l)
        ((S.mesh (R.shape.index l)).originalSlope ω))
      (fun ω => (((S.mesh (R.shape.index l)).source ω).1,
        scalarDepthBin (F.seq.ρ (S.index (R.shape.index l))) u
          ((F.seq.data (S.index (R.shape.index l))).c ((S.mesh (R.shape.index l)).source ω).2))) /
        Real.log (1 / F.seq.ρ (S.index (R.shape.index l)))) atTop (𝓝 0) := by
  classical
  let M := fun l => S.mesh (R.shape.index l)
  let ρ := fun l => F.seq.ρ (S.index (R.shape.index l))
  let T := fun l (ω : (M l).Ω) => ((M l).source ω).1
  let time := fun l (ω : (M l).Ω) => (F.seq.data (S.index (R.shape.index l))).c ((M l).source ω).2
  let base := fun l v (ω : (M l).Ω) => (T l ω, scalarDepthBin (ρ l) v (time l ω))
  let normal := fun l d (ω : (M l).Ω) => scalarDepthBin (ρ l) d ((M l).originalSlope ω)
  let ell := fun l => Real.log (1 / ρ l)
  have hρ (l : ℕ) : 0 < ρ l := F.seq.precision_pos _
  have hρ1 (l : ℕ) : ρ l < 1 := F.seq.precision_lt_one _
  have hell (l : ℕ) : 0 < ell l := Real.log_pos ((one_lt_div (hρ l)).mpr (hρ1 l))
  have hρlim : Tendsto ρ atTop (𝓝 0) :=
    (F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop).comp R.shape.index_strict.tendsto_atTop
  apply scalar_prefix_full_depth_of_subdepths (fun l => (M l).p) (fun l => (M l).nonneg)
    (fun l => (M l).prob) (fun l => (M l).originalSlope) (fun l => base l u)
    ρ D hρ hρ1 hρlim (mul_pos hm hu.1) hD
  intro d hd hdu
  obtain ⟨q, hqu, hq⟩ := dyadic_lower_approximation hu.1 hu.2.le
  have hmq : Tendsto (fun n => m * dyadicIndexTime (q n)) atTop (𝓝 (m * u)) := hq.const_mul m
  obtain ⟨k, hk⟩ := (hmq.eventually (lt_mem_nhds hdu)).exists
  let v := dyadicIndexTime (q k)
  have hvu : v ≤ u := (hqu k).le
  have hv1 : v < 1 := hvu.trans_lt hu.2
  have hpred := P.original_normal_given_fixed_time_tendsto_zero hγ hγ1 hβ hm Hbase Hbelow
    hchart b hb heq hmatch (q k) hv1 (fun _ => m * v) tendsto_const_nhds
  have herror : Tendsto (fun l => 2 * Real.log 2 / ell l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim)
  apply squeeze_zero' (Eventually.of_forall fun l => div_nonneg
    (Obs.condEnt_nonneg (M l).nonneg _ _) (hell l).le) ?_
    (show Tendsto (fun l => Obs.condEnt (M l).p (normal l (m * v)) (base l v) / ell l +
      2 * Real.log 2 / ell l) atTop (𝓝 0) by simpa only [add_zero] using hpred.add herror)
  apply Eventually.of_forall
  intro l
  have hc := scalar_prefix_recovery_cost (M l).p (M l).nonneg (M l).prob
    (M l).originalSlope (a := m * v) (b := d) (hρ l) (hρ1 l).le
  rw [max_eq_left (by linarith only [hk] : d - m * v ≤ 0), zero_mul, zero_add] at hc
  have ht := scalar_prefix_pair_recovery_cost (M l).p (M l).nonneg (M l).prob
    (T l) (time l) (a := u) (b := v) (hρ l) (hρ1 l).le
  rw [max_eq_left (sub_nonpos.mpr hvu), zero_mul, zero_add] at ht
  have h1 := Obs.condEnt_sub_condEnt_le (M l).nonneg (M l).prob
    (base l u) (base l v) (normal l d)
  have h2 := Obs.condEnt_sub_condEnt_le (M l).nonneg (M l).prob
    (base l v) (normal l (m * v)) (normal l d)
  have hh := div_le_div_of_nonneg_right (show Obs.condEnt (M l).p (normal l d) (base l u) ≤
      Obs.condEnt (M l).p (normal l (m * v)) (base l v) + 2 * Real.log 2 by
      linarith only [h1, h2, hc, ht]) (hell l).le
  simpa only [add_div] using hh

end ScalarShapePath

end Submission.Obl.br3_selected_profile_affine_block_laws
