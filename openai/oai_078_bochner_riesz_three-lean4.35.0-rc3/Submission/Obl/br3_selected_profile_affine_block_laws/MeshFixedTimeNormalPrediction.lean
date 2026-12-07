/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshFixedTimeNormalPrediction.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshFixedTimeNormalPrediction.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshOriginalParticleTimePrediction
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshCanonicalRecoveryBound
import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarPrefixRecovery

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology Set PhysicalProfile
open Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh

namespace ScalarShapePath

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  {R : DyadicShapeTimeLimits S} (P : ScalarShapePath R.shape)

/-- At every retained dyadic time, original normal prediction holds
over the fixed real-depth original time prefix. The actual binary mesh
clock is removed at zero normalized entropy cost. -/
theorem original_normal_given_fixed_time_tendsto_zero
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
        scalarDepthBin (F.seq.ρ (S.index (R.shape.index l))) (dyadicIndexTime q)
          ((F.seq.data (S.index (R.shape.index l))).c ((S.mesh (R.shape.index l)).source ω).2))) /
        Real.log (1 / F.seq.ρ (S.index (R.shape.index l)))) atTop (𝓝 0) := by
  classical
  let M := fun l => S.mesh (R.shape.index l)
  let i := fun l => dyadicObservationIndex q (R.shape.index l)
  let ρ := fun l => F.seq.ρ (S.index (R.shape.index l))
  let t := fun l => stageDuration (ρ l)
    (roundedClockStages (ρ l) (dyadicMenuTime (R.shape.index l)) (i l))
  let T := fun l (ω : (M l).Ω) => ((M l).source ω).1
  let time := fun l (ω : (M l).Ω) => (F.seq.data (S.index (R.shape.index l))).c ((M l).source ω).2
  let old := fun l (ω : (M l).Ω) =>
    (T l ω, ((M l).observation (i l)).obs.c (((M l).observation (i l)).obs.label ω))
  let fixed := fun l (ω : (M l).Ω) => (T l ω, scalarDepthBin (ρ l) (dyadicIndexTime q) (time l ω))
  let normal := fun l (ω : (M l).Ω) => scalarDepthBin (ρ l) (D l) ((M l).originalSlope ω)
  let ell := fun l => Real.log (1 / ρ l)
  have hρ (l : ℕ) : 0 < ρ l := F.seq.precision_pos _
  have hρ1 (l : ℕ) : ρ l < 1 := F.seq.precision_lt_one _
  have hell (l : ℕ) : 0 < ell l := Real.log_pos ((one_lt_div (hρ l)).mpr (hρ1 l))
  have hρlim : Tendsto ρ atTop (𝓝 0) :=
    (F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop).comp R.shape.index_strict.tendsto_atTop
  have ht : Tendsto t atTop (𝓝 (dyadicIndexTime q)) :=
    (S.duration_at_dyadic_tendsto q).comp R.shape.index_strict.tendsto_atTop
  have hbinary : ∀ᶠ l in atTop, ∃ N : ℕ,
      roundedClockStages (ρ l) (dyadicMenuTime (R.shape.index l)) (i l) = some N := by
    filter_upwards [R.shape.index_strict.tendsto_atTop.eventually (eventually_ge_atTop q.1)] with l hl
    have hne : i l ≠ Fin.last (dyadicMenuSize (R.shape.index l)) := by
      intro he
      have hh := dyadicObservationTime_exact q (R.shape.index l) hl
      change dyadicMenuTime (R.shape.index l) (i l) = _ at hh
      rw [he, dyadicMenuTime_last] at hh
      exact (ne_of_lt hq) hh.symm
    exact ⟨dyadicTimeLevel (ρ l) (dyadicMenuTime (R.shape.index l) (i l)),
      by simp only [roundedClockStages, hne, ite_false]⟩
  have hclock : Tendsto (fun l => Obs.condEnt (M l).p (old l) (fixed l) / ell l) atTop (𝓝 0) := by
    have hh := scalar_prefix_pair_recovery_tendsto_zero
      (fun l => (M l).p) (fun l => (M l).nonneg) (fun l => (M l).prob) T time
      ρ (fun _ => dyadicIndexTime q) t hρ hρ1 hρlim tendsto_const_nhds ht
    apply hh.congr'
    filter_upwards [hbinary] with l hl
    obtain ⟨N, hN⟩ := hl
    apply congrArg (fun x : ℝ => x / ell l)
    apply obs_condEnt_congr_positive_partitions (M l).nonneg
    · intro ω ω' hω hω'
      dsimp only [old, T]
      rw [(M l).clock_eq_scalarRepresentative_some (hρ l) (hρ1 l) (i l) hN ω' hω',
        (M l).clock_eq_scalarRepresentative_some (hρ l) (hρ1 l) (i l) hN ω hω]
      simp only [Prod.mk.injEq]
      change (T l ω' = T l ω ∧ scalarDepthBin (ρ l) (t l) (time l ω') =
        scalarDepthBin (ρ l) (t l) (time l ω)) ↔
        (T l ω' = T l ω ∧ (scalarDepthBin (ρ l) (t l) (time l ω') : ℝ) /
          (2 : ℝ) ^ parameterDepthLevel (ρ l) (t l) =
          (scalarDepthBin (ρ l) (t l) (time l ω) : ℝ) /
          (2 : ℝ) ^ parameterDepthLevel (ρ l) (t l))
      simp only [
        div_left_inj' (by positivity : (2 : ℝ) ^ parameterDepthLevel (ρ l) (t l) ≠ 0), Int.cast_inj]
    · intro _ _ _ _
      rfl
  have hnormal := P.original_normal_given_particle_time_tendsto_zero hγ hγ1 hβ hm
    Hbase Hbelow hchart b hb heq hmatch q hq D hD
  apply squeeze_zero' (Eventually.of_forall fun l => div_nonneg
    (Obs.condEnt_nonneg (M l).nonneg _ _) (hell l).le) ?_
    (show Tendsto (fun l => Obs.condEnt (M l).p (normal l) (old l) / ell l +
      Obs.condEnt (M l).p (old l) (fixed l) / ell l) atTop (𝓝 0) by
      simpa only [add_zero] using hnormal.add hclock)
  apply Eventually.of_forall
  intro l
  have hh := Obs.condEnt_sub_condEnt_le (M l).nonneg (M l).prob (fixed l) (old l) (normal l)
  have hh' := div_le_div_of_nonneg_right hh (hell l).le
  rw [sub_div] at hh'
  linarith only [hh']

end ScalarShapePath

end Submission.Obl.br3_selected_profile_affine_block_laws
