/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshOriginalParticleTimePrediction.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshOriginalParticleTimePrediction.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.GridNormalPrediction
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshOriginalNormalPrediction
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshPrediction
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

/-- The ORIGINAL full scalar normal is predictable from the original
particle and the actual retained time. This uses the actual angular
prediction and coherence limits, rather than the raw aperture label. -/
theorem original_normal_given_particle_time_tendsto_zero
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    (hchart : ∀ n i j, 0 < (F.seq.data n).p i j →
      |((F.seq.data n).r j).im| ≤ |((F.seq.data n).r j).re|)
    {K : NNReal} (b : ℝ → ℝ) (hb : LipschitzWith K b)
    (heq : EqOn P.b b (Ioc 0 1))
    (hmatch : ∀ u ∈ Ioc (0 : ℝ) 1, P.a u - P.b u = m * u)
    (q : DyadicTimeIndex) (hq : dyadicIndexTime q < 1) (D : ℕ → ℝ)
    (hD : Tendsto D atTop (𝓝 (m * dyadicIndexTime q))) :
    Tendsto (fun l => Obs.condEnt (S.mesh (R.shape.index l)).p
      (fun ω => scalarDepthBin (F.seq.ρ (S.index (R.shape.index l))) (D l)
        ((S.mesh (R.shape.index l)).originalSlope ω))
      (fun ω => (((S.mesh (R.shape.index l)).source ω).1,
        ((S.mesh (R.shape.index l)).observation (dyadicObservationIndex q (R.shape.index l))).obs.c
          (((S.mesh (R.shape.index l)).observation (dyadicObservationIndex q (R.shape.index l))).obs.label ω))) /
        Real.log (1 / F.seq.ρ (S.index (R.shape.index l)))) atTop (𝓝 0) := by
  classical
  let M := fun l => S.mesh (R.shape.index l)
  let i := fun l => dyadicObservationIndex q (R.shape.index l)
  let ρ := fun l => F.seq.ρ (S.index (R.shape.index l))
  let fine := fun l => ((M l).observation (i l)).a - ((M l).observation (i l)).b
  let base := fun l (ω : (M l).Ω) =>
    (((M l).source ω).1, ((M l).observation (i l)).obs.c (((M l).observation (i l)).obs.label ω))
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
  have hfullAngle : Tendsto (fun l => Obs.condEnt (M l).p (angle l (fine l)) (base l) / ell l)
      atTop (𝓝 0) := by
    have hh := R.angular_prediction hγ hγ1 hm Hbase Hbelow q
    apply hh.congr'
    apply Eventually.of_forall
    intro l
    change apertureAngleGivenTime ((M l).constantTable (i l)) (fine l) / ell l = _
    unfold FiniteApertureMesh.constantTable
    rw [ApertureObservation.toConstantTable_angleGivenTime]
  apply scalar_prefix_full_depth_of_subdepths (fun l => (M l).p) (fun l => (M l).nonneg)
    (fun l => (M l).prob) (fun l => (M l).originalSlope) base ρ D hρ hρ1 hρlim
    (mul_pos hm (dyadicIndexTime_mem q).1) hD
  intro d hd hdu
  let e := (d + m * dyadicIndexTime q) / 2
  have hde : d < e := by dsimp only [e]; linarith only [hdu]
  have heu : e < m * dyadicIndexTime q := by dsimp only [e]; linarith only [hdu]
  have hsourceChart (l : ℕ) (ω : (M l).Ω) (hω : 0 < (M l).p ω) :
      |((M l).originalFrame ((M l).source ω).2).im| ≤
        |((M l).originalFrame ((M l).source ω).2).re| := by
    rw [S.originalFrame_eq]
    exact hchart _ _ _ ((M l).source_positive ω hω)
  have hrec := real_normal_prefix_recovery_of_frame_grid
    (fun l => ((M l).observation (i l)).obs.k) (fun l => (M l).p)
    (fun l => (M l).nonneg) (fun l => (M l).prob)
    (fun l => ((M l).observation (i l)).obs.label) (fun l => ((M l).observation (i l)).obs.r)
    (fun l ω => (M l).originalFrame ((M l).source ω).2)
    (fun l ω => (M l).originalFrame_unit _) (fun l j => (((M l).observation (i l)).obs.shape j).2.2.2.2)
    hsourceChart ρ hρ hρ1 hρlim hd hde
    (P.terminal_frame_angle_tendsto_zero hγ hγ1 hβ hm Hbase b hb heq hmatch q hq (hd.trans hde.le) heu)
  have herror : Tendsto (fun l => 2 * Real.log 7 / ell l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim)
  apply squeeze_zero' (Eventually.of_forall fun l => div_nonneg
    (Obs.condEnt_nonneg (M l).nonneg _ _) (hell l).le) ?_
    (show Tendsto (fun l => Obs.condEnt (M l).p
      (fun ω => scalarDepthBin (ρ l) d ((M l).originalSlope ω)) (angle l e) / ell l +
        Obs.condEnt (M l).p (angle l (fine l)) (base l) / ell l +
        2 * Real.log 7 / ell l) atTop (𝓝 0) by
      simpa only [add_zero, zero_add, FiniteApertureMesh.originalSlope, angle, ell] using
        (hrec.add hfullAngle).add herror)
  filter_upwards [hfine.eventually (lt_mem_nhds heu)] with l hl
  have hc := angular_prefix_refinement_cost_all (M l).p (M l).nonneg (M l).prob
    (((M l).observation (i l)).obs.label) (((M l).observation (i l)).obs.r)
    (coarse := fine l) (fine := e) (hρ l) (hρ1 l).le
  rw [max_eq_left (by linarith only [hl] : e - fine l ≤ 0), zero_mul, zero_add] at hc
  have h1 := Obs.condEnt_sub_condEnt_le (M l).nonneg (M l).prob (base l) (angle l e)
    (fun ω => scalarDepthBin (ρ l) d ((M l).originalSlope ω))
  have h2 := Obs.condEnt_sub_condEnt_le (M l).nonneg (M l).prob (base l)
    (angle l (fine l)) (angle l e)
  have hh := div_le_div_of_nonneg_right (show Obs.condEnt (M l).p
      (fun ω => scalarDepthBin (ρ l) d ((M l).originalSlope ω)) (base l) ≤
      Obs.condEnt (M l).p (fun ω => scalarDepthBin (ρ l) d ((M l).originalSlope ω)) (angle l e) +
        Obs.condEnt (M l).p (angle l (fine l)) (base l) + 2 * Real.log 7 by
      linarith only [h1, h2, hc]) (hell l).le
  simpa only [add_div] using hh

end ScalarShapePath

end Submission.Obl.br3_selected_profile_affine_block_laws
