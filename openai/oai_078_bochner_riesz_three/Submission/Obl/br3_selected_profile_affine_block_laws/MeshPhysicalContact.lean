/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshPhysicalContact.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshPhysicalContact.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshCanonicalRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshPhysicalPrefixGain
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset MeasureTheory Filter Set
open scoped Topology FiniteApertureMesh
open Submission.Lib.BR3RateModel Submission.Lib.BR3Transport
open Submission.Lib.BR3PacketFinite.Information (conditional mutualInformation)

namespace MeshPhysicalProfileLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  {R : DyadicShapeTimeLimits S} (P : MeshPhysicalProfileLimits R)

/-- Actual canonical recovery transfers the original saturated aperture
information to the SAME limiting physical profile at each dyadic clock. -/
theorem contact_upper_dyadic (Q : ScalarShapePath R.shape)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    (hchart : ∀ n i j, 0 < (F.seq.data n).p i j →
      |((F.seq.data n).r j).im| ≤ |((F.seq.data n).r j).re|)
    {K : NNReal} (b : ℝ → ℝ) (hb : LipschitzWith K b)
    (heq : EqOn Q.b b (Ioc 0 1))
    (hmatch : ∀ u ∈ Ioc (0 : ℝ) 1, Q.a u - Q.b u = m * u)
    (q : DyadicTimeIndex) (hq : dyadicIndexTime q < 1) :
    P.profile (PhysicalProfile.matchedAperturePoint m (b (dyadicIndexTime q)) (dyadicIndexTime q)) + F.τ ≤
      2 * b (dyadicIndexTime q) + (1 - γ) * m * dyadicIndexTime q +
        2 * R.time (dyadicIndexTime q) - β * dyadicIndexTime q := by
  let idx := fun l => R.shape.index (P.index l)
  let M := fun l => S.mesh (idx l)
  let ρ := fun l => F.seq.ρ (S.index (idx l))
  let i := fun l => dyadicObservationIndex q (idx l)
  let v := fun l => stageDuration (ρ l)
    (roundedClockStages (ρ l) (dyadicMenuTime (idx l)) (i l))
  let bn := fun l => ((M l).observation (i l)).b
  have hbq : R.shape.b q = b (dyadicIndexTime q) := by
    rw [← Q.b_dyadic]
    exact heq (dyadicIndexTime_mem q)
  have haq : R.shape.a q = b (dyadicIndexTime q) + m * dyadicIndexTime q := by
    have hh := hmatch _ (dyadicIndexTime_mem q)
    rw [Q.a_dyadic, Q.b_dyadic, hbq] at hh
    linarith only [hh]
  have hbn : Tendsto bn atTop (𝓝 (b (dyadicIndexTime q))) := by
    simpa only [hbq, Function.comp_def, CriticalDyadicMeshes.bSample] using
      (R.shape.b_tendsto q).comp P.index_strict.tendsto_atTop
  have hv : Tendsto v atTop (𝓝 (dyadicIndexTime q)) :=
    ((S.duration_at_dyadic_tendsto q).comp R.shape.index_strict.tendsto_atTop).comp P.index_strict.tendsto_atTop
  have hpoint : Tendsto (fun l => PhysicalProfile.matchedAperturePoint m (bn l) (v l))
      atTop (𝓝[PhysicalProfile.matchedProfileDomain m]
        (PhysicalProfile.matchedAperturePoint m (b (dyadicIndexTime q)) (dyadicIndexTime q))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(PhysicalProfile.matchedAperturePoint_continuous m).continuousAt.tendsto.comp
      (hbn.prodMk_nhds hv), ?_⟩
    exact Eventually.of_forall fun l =>
      PhysicalProfile.matchedAperturePoint_mem_domain ((M l).time_range (i l)).1.le
  have hprofile := P.profile_tendsto.tendsto_comp
    P.profile_lipschitz.continuous.continuousWithinAt
    (PhysicalProfile.matchedAperturePoint_mem_domain (dyadicIndexTime_mem q).1.le) hpoint
  have hinfo := (R.spatialInformation_tendsto q).comp P.index_strict.tendsto_atTop
  have hrec := (Q.canonical_observation_recovery_tendsto_zero hγ hγ1 hβ hm
    Hbase hchart b hb heq hmatch q hq).comp P.index_strict.tendsto_atTop
  have hbound := le_of_tendsto_of_tendsto hprofile (hinfo.add hrec) (Eventually.of_forall fun l => by
    have hh := mutual_information_comparison (M l).sampleMeasure (fun ω => ((M l).source ω).1)
      ((M l).canonicalObservation m (i l)) ((M l).observation (i l)).obs.label
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    have he : 0 < Real.log (1 / ρ l) :=
      Real.log_pos ((one_lt_div (F.seq.precision_pos _)).mpr (F.seq.precision_lt_one _))
    have hd := div_le_div_of_nonneg_right hh he.le
    have hold : mutualInformation (M l).sampleMeasure (fun ω => ((M l).source ω).1)
        ((M l).observation (i l)).obs.label / Real.log (1 / ρ l) = (M l).spatialInformation (i l) := by
      rw [FiniteApertureMesh.sampleMeasure,
        mutualInformation_tableMeasure_eq_obs _ (M l).nonneg (M l).prob]
      rfl
    rw [sub_div, hold] at hd
    change (M l).physicalDepthProfile m (PhysicalProfile.matchedAperturePoint m (bn l) (v l)) ≤
      (M l).spatialInformation (i l) +
        conditional (M l).sampleMeasure ((M l).canonicalObservation m (i l))
          ((M l).observation (i l)).obs.label / Real.log (1 / ρ l)
    rw [FiniteApertureMesh.physicalDepthProfile, PhysicalProfile.matchedPhysicalProfile_at_aperture]
    change mutualInformation (M l).sampleMeasure (fun ω => ((M l).source ω).1)
      ((M l).canonicalObservation m (i l)) / Real.log (1 / ρ l) ≤ _
    linarith only [hd])
  rw [hbq, haq] at hbound
  dsimp only [apertureWeight] at hbound
  linarith only [hbound]

/-- Contact holds throughout the open time interval for the actual
physical potential. No contact identity or recovery hypothesis is an
input: saturation and original-frame coherence supply both. -/
theorem contact (Q : ScalarShapePath R.shape)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    (hchart : ∀ n i j, 0 < (F.seq.data n).p i j →
      |((F.seq.data n).r j).im| ≤ |((F.seq.data n).r j).re|)
    {K : NNReal} (b : ℝ → ℝ) (hb : LipschitzWith K b)
    (heq : EqOn Q.b b (Ioc 0 1))
    (hmatch : ∀ u ∈ Ioc (0 : ℝ) 1, Q.a u - Q.b u = m * u)
    (hrange : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ b u ∧ b u + (1 + m) * u ≤ 1 + m) :
    ∀ u ∈ Ioo (0 : ℝ) 1,
      P.profile (PhysicalProfile.matchedAperturePoint m (b u) u) + F.τ =
        2 * b u + (1 - γ) * m * u + 2 * R.time u - β * u := by
  let f := fun u => P.profile (PhysicalProfile.matchedAperturePoint m (b u) u) + F.τ
  let g := fun u => 2 * b u + (1 - γ) * m * u + 2 * R.time u - β * u
  have hf : Continuous f :=
    (P.profile_lipschitz.continuous.comp ((PhysicalProfile.matchedAperturePoint_continuous m).comp
      (hb.continuous.prodMk continuous_id))).add continuous_const
  have hbc := hb.continuous
  have hSc := R.time_lipschitz.continuous
  have hg : Continuous g := by dsimp only [g]; fun_prop
  intro u hu
  apply le_antisymm
  · obtain ⟨q, hq, hlim⟩ := dyadic_lower_approximation hu.1 hu.2.le
    apply le_of_tendsto_of_tendsto ((hf.tendsto u).comp hlim) ((hg.tendsto u).comp hlim)
    exact Eventually.of_forall fun n => P.contact_upper_dyadic Q hγ hγ1 hβ hm Hbase hchart
      b hb heq hmatch (q n) ((hq n).trans hu.2)
  · exact P.obstacle hγ hγ1 Hbase (hrange u hu).1 hu
      (by nlinarith only [(hrange u hu).2])

end MeshPhysicalProfileLimits

end Submission.Obl.br3_selected_profile_affine_block_laws
