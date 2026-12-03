/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshRealNormalGrowth.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshRealNormalGrowth.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshReverseNormalPrediction
import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarPrefixAsymptotics
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshTimeEntropy
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshNormalGrowth
import Submission.Obl.br3_selected_profile_affine_block_laws.AnglePrefixCapacity

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology Set
open Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open Submission.Obl.br3_fixed_shape_cap_standardization (gridIndex)
open scoped FiniteApertureMesh

namespace ScalarShapePath

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  {R : DyadicShapeTimeLimits S} (P : ScalarShapePath R.shape)

/-- The positive normal-child bound holds for the ORIGINAL scalar normal,
at every depth at least as fine as a retained dyadic normal prefix.
The earlier time is the fixed real-depth original scalar prefix. -/
theorem original_normal_growth_beyond_dyadic_of_upper_limit
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    {δ : ℝ} (Hbetter : FiniteBound γ (β - δ) 0)
    (hchart : ∀ n i j, 0 < (F.seq.data n).p i j →
      |((F.seq.data n).r j).im| ≤ |((F.seq.data n).r j).re|)
    {K : NNReal} (b : ℝ → ℝ) (hb : LipschitzWith K b)
    (heq : EqOn P.b b (Ioc 0 1))
    (hmatch : ∀ u ∈ Ioc (0 : ℝ) 1, P.a u - P.b u = m * u)
    (q : DyadicTimeIndex) (hq : dyadicIndexTime q < 1)
    {r v w : ℝ} (hr : 0 < r) (hrt : r < dyadicIndexTime q)
    (hqw : dyadicIndexTime q ≤ w)
    (bound : ℕ → ℝ) (hlim : Tendsto bound atTop (𝓝 v))
    (hbound : ∀ᶠ l in atTop,
      Obs.condEnt (S.mesh (R.shape.index l)).p
      (fun ω => scalarDepthBin (F.seq.ρ (S.index (R.shape.index l))) (m * w)
        ((S.mesh (R.shape.index l)).originalSlope ω))
      (fun ω => (((S.mesh (R.shape.index l)).source ω).1,
        scalarDepthBin (F.seq.ρ (S.index (R.shape.index l))) r
          ((F.seq.data (S.index (R.shape.index l))).c ((S.mesh (R.shape.index l)).source ω).2))) /
      Real.log (1 / F.seq.ρ (S.index (R.shape.index l))) ≤ bound l) :
    δ * (dyadicIndexTime q - r) / 2 ≤ v := by
  classical
  let M := fun l => S.mesh (R.shape.index l)
  let i := fun l => dyadicObservationIndex q (R.shape.index l)
  let ρ := fun l => F.seq.ρ (S.index (R.shape.index l))
  let t := fun l => stageDuration (ρ l)
    (roundedClockStages (ρ l) (dyadicMenuTime (R.shape.index l)) (i l))
  let fine := fun l => ((M l).observation (i l)).a - ((M l).observation (i l)).b
  let N := fun l => dyadicTimeLevel (ρ l) r
  let base := fun l (ω : (M l).Ω) =>
    ((M l).source ω).1 |> fun p => (p, dyadicTimeCell (N l)
      ((F.seq.data (S.index (R.shape.index l))).c ((M l).source ω).2))
  let fixed := fun l (ω : (M l).Ω) =>
    (((M l).source ω).1, scalarDepthBin (ρ l) r
      ((F.seq.data (S.index (R.shape.index l))).c ((M l).source ω).2))
  let normal := fun l (ω : (M l).Ω) =>
    scalarDepthBin (ρ l) (m * w) ((M l).originalSlope ω)
  let oldNormal := fun l (ω : (M l).Ω) =>
    scalarDepthBin (ρ l) (m * t l) ((M l).originalSlope ω)
  let angle := fun l (d : ℝ) (ω : (M l).Ω) => gridIndex (16 * (ρ l) ^ d)
    (((M l).observation (i l)).obs.r (((M l).observation (i l)).obs.label ω))
  let ell := fun l => Real.log (1 / ρ l)
  have hρ (l : ℕ) : 0 < ρ l := F.seq.precision_pos _
  have hρ1 (l : ℕ) : ρ l < 1 := F.seq.precision_lt_one _
  have hell (l : ℕ) : 0 < ell l := Real.log_pos ((one_lt_div (hρ l)).mpr (hρ1 l))
  have hρlim : Tendsto ρ atTop (𝓝 0) :=
    (F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop).comp R.shape.index_strict.tendsto_atTop
  have hfine : Tendsto fine atTop (𝓝 (m * dyadicIndexTime q)) := by
    have he := hmatch _ (dyadicIndexTime_mem q)
    rw [P.a_dyadic, P.b_dyadic] at he
    simpa only [he, CriticalDyadicMeshes.aSample, CriticalDyadicMeshes.bSample] using
      (R.shape.a_tendsto q).sub (R.shape.b_tendsto q)
  have herror : Tendsto (fun l => 2 * Real.log 7 / ell l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim)
  have ht : Tendsto t atTop (𝓝 (dyadicIndexTime q)) :=
    (S.duration_at_dyadic_tendsto q).comp R.shape.index_strict.tendsto_atTop
  have hnormalCost : Tendsto (fun l => Obs.condEnt (M l).p (oldNormal l) (normal l) / ell l)
      atTop (𝓝 0) :=
    scalar_prefix_recovery_tendsto_zero_of_le_limit (fun l => (M l).p)
      (fun l => (M l).nonneg) (fun l => (M l).prob) (fun l => (M l).originalSlope)
      ρ (fun _ => m * w) (fun l => m * t l) hρ hρ1 hρlim tendsto_const_nhds
      (ht.const_mul m) (mul_le_mul_of_nonneg_left hqw hm.le)
  have hbaseCost : Tendsto (fun l => Obs.condEnt (M l).p (fixed l) (base l) / ell l)
      atTop (𝓝 0) := by
    have hh := scalar_prefix_pair_recovery_tendsto_zero
      (fun l => (M l).p) (fun l => (M l).nonneg) (fun l => (M l).prob)
      (fun l ω => ((M l).source ω).1)
      (fun l ω => (F.seq.data (S.index (R.shape.index l))).c ((M l).source ω).2)
      ρ (fun l => dyadicTimeDepth (ρ l) (N l)) (fun _ => r) hρ hρ1 hρlim
      (dyadicTimeDepth_level_tendsto hρ hρ1 hρlim hr.le) tendsto_const_nhds
    apply hh.congr
    intro l
    simp only [scalarDepthBin_dyadicTimeDepth (hρ l) (hρ1 l)]
    rfl
  have hstrict (d : ℝ) (hd : 0 ≤ d) (hdu : d < m * dyadicIndexTime q) :
      δ * (dyadicIndexTime q - r) / 2 ≤ v + 2 * (m * dyadicIndexTime q - d) := by
    have hrecOld := P.recorded_normal_prefix_tendsto_zero hγ hγ1 hβ hm Hbase hchart
      b hb heq hmatch q hq hd hdu
    have hrec : Tendsto (fun l => Obs.condEnt (M l).p (angle l d) (normal l) / ell l)
        atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun l => div_nonneg
        (Obs.condEnt_nonneg (M l).nonneg _ _) (hell l).le) ?_
        (show Tendsto (fun l => Obs.condEnt (M l).p (angle l d) (oldNormal l) / ell l +
          Obs.condEnt (M l).p (oldNormal l) (normal l) / ell l) atTop (𝓝 0) by
            simpa only [add_zero] using hrecOld.add hnormalCost)
      apply Eventually.of_forall
      intro l
      have hh := div_le_div_of_nonneg_right
        (Obs.condEnt_sub_condEnt_le (M l).nonneg (M l).prob
          (normal l) (oldNormal l) (angle l d)) (hell l).le
      rw [sub_div] at hh
      linarith only [hh]
    have hup : Tendsto (fun l => bound l +
        Obs.condEnt (M l).p (fixed l) (base l) / ell l +
        Obs.condEnt (M l).p (angle l d) (normal l) / ell l +
        2 * (fine l - d) + 2 * Real.log 7 / ell l)
        atTop (𝓝 (v + 2 * (m * dyadicIndexTime q - d))) := by
      simpa only [add_zero, zero_add] using
        (((hlim.add hbaseCost).add hrec).add ((hfine.sub_const d).const_mul 2)).add herror
    have hupper : ∀ᶠ l in atTop, (M l).normalUncertainty (i l) (N l) (fine l) ≤
        Obs.condEnt (M l).p (normal l) (fixed l) / ell l +
        Obs.condEnt (M l).p (fixed l) (base l) / ell l +
        Obs.condEnt (M l).p (angle l d) (normal l) / ell l +
        2 * (fine l - d) + 2 * Real.log 7 / ell l := by
      filter_upwards [hfine.eventually (lt_mem_nhds hdu)] with l hl
      have hc := angular_prefix_condEnt_increment (M l).p (M l).nonneg (M l).prob
        (((M l).observation (i l)).obs.label) (((M l).observation (i l)).obs.r)
        (base l) (hρ l) (hρ1 l).le hl.le
      have hbCost := Obs.condEnt_sub_condEnt_le (M l).nonneg (M l).prob
        (base l) (fixed l) (normal l)
      have hr := Obs.condEnt_sub_condEnt_le (M l).nonneg (M l).prob
        (base l) (normal l) (angle l d)
      have hh := div_le_div_of_nonneg_right (show Obs.condEnt (M l).p (angle l (fine l)) (base l) ≤
          Obs.condEnt (M l).p (normal l) (fixed l) + Obs.condEnt (M l).p (fixed l) (base l) +
          Obs.condEnt (M l).p (angle l d) (normal l) +
          2 * ((fine l - d) * ell l + Real.log 7) by linarith only [hc, hr, hbCost]) (hell l).le
      change Obs.condEnt (M l).p (angle l (fine l)) (base l) / ell l ≤ _
      convert hh using 1 <;> field_simp [(hell l).ne'] <;> ring
    have hupper' : ∀ᶠ l in atTop, (M l).normalUncertainty (i l) (N l) (fine l) ≤
        bound l + Obs.condEnt (M l).p (fixed l) (base l) / ell l +
          Obs.condEnt (M l).p (angle l d) (normal l) / ell l +
          2 * (fine l - d) + 2 * Real.log 7 / ell l := by
      filter_upwards [hupper, hbound] with l hl hbnd
      linarith only [hl, hbnd]
    apply le_of_forall_pos_le_add
    intro ε hε
    have hlow := R.normal_growth_dyadic_eventually hγ hγ1 Hbase Hbetter q hr hrt ε hε
    have hh : δ * (dyadicIndexTime q - r) / 2 - ε ≤
        v + 2 * (m * dyadicIndexTime q - d) :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hup (hlow.and hupper' |>.mono fun _ h => h.1.trans h.2)
    linarith only [hh]
  apply le_of_forall_pos_le_add
  intro ε hε
  let ν := min (m * dyadicIndexTime q / 2) (ε / 4)
  have hmu : 0 < m * dyadicIndexTime q := mul_pos hm (dyadicIndexTime_mem q).1
  have hν : 0 < ν := lt_min (half_pos hmu) (div_pos hε (by norm_num))
  have hνmu : ν ≤ m * dyadicIndexTime q / 2 := min_le_left _ _
  have hνε : ν ≤ ε / 4 := min_le_right _ _
  have hh := hstrict (m * dyadicIndexTime q - ν) (by linarith only [hνmu, hmu])
    (by linarith only [hν])
  linarith only [hh, hνε, hε]

/-- The positive normal-child lower bound at arbitrary real interior
times, on the same original meshes and over the original scalar time.
No new law or entropy subsequence is selected. -/
theorem original_normal_growth_real_of_upper_limit
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    {δ : ℝ} (Hbetter : FiniteBound γ (β - δ) 0)
    (hchart : ∀ n i j, 0 < (F.seq.data n).p i j →
      |((F.seq.data n).r j).im| ≤ |((F.seq.data n).r j).re|)
    {K : NNReal} (b : ℝ → ℝ) (hb : LipschitzWith K b)
    (heq : EqOn P.b b (Ioc 0 1))
    (hmatch : ∀ u ∈ Ioc (0 : ℝ) 1, P.a u - P.b u = m * u)
    {r t v : ℝ} (hr : 0 < r) (hrt : r < t) (ht : t < 1)
    (bound : ℕ → ℝ) (hlim : Tendsto bound atTop (𝓝 v))
    (hbound : ∀ᶠ l in atTop,
      Obs.condEnt (S.mesh (R.shape.index l)).p
      (fun ω => scalarDepthBin (F.seq.ρ (S.index (R.shape.index l))) (m * t)
        ((S.mesh (R.shape.index l)).originalSlope ω))
      (fun ω => (((S.mesh (R.shape.index l)).source ω).1,
        scalarDepthBin (F.seq.ρ (S.index (R.shape.index l))) r
          ((F.seq.data (S.index (R.shape.index l))).c ((S.mesh (R.shape.index l)).source ω).2))) /
      Real.log (1 / F.seq.ρ (S.index (R.shape.index l))) ≤ bound l) :
    δ * (t - r) / 2 ≤ v := by
  obtain ⟨q, hqt, hq⟩ := dyadic_lower_approximation (hr.trans hrt) ht.le
  have hlow : ∀ᶠ n in atTop, δ * (dyadicIndexTime (q n) - r) / 2 ≤ v := by
    filter_upwards [hq.eventually (lt_mem_nhds hrt)] with n hn
    exact P.original_normal_growth_beyond_dyadic_of_upper_limit hγ hγ1 hβ hm Hbase Hbetter
      hchart b hb heq hmatch (q n) ((hqt n).trans ht) hr hn (hqt n).le bound hlim hbound
  have hleft : Tendsto (fun n => δ * (dyadicIndexTime (q n) - r) / 2)
      atTop (𝓝 (δ * (t - r) / 2)) := ((hq.sub_const r).const_mul δ).div_const 2
  exact le_of_tendsto_of_tendsto hleft tendsto_const_nhds hlow

end ScalarShapePath

end Submission.Obl.br3_selected_profile_affine_block_laws
