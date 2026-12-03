/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshCanonicalRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshCanonicalRecovery.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MeshCanonicalRecoveryBound

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset MeasureTheory Filter Set
open scoped Topology FiniteApertureMesh
open Submission.Lib.BR3RateModel
open Submission.Lib.BR3PacketFinite.Information (conditional conditional_nonneg)

namespace ScalarShapePath

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  {R : DyadicShapeTimeLimits S} (P : ScalarShapePath R.shape)

/-- The complete canonical physical observation is recovered from the
original aperture label at zero normalized cost on the same laws. The
strict angular subdepth is sent to the matched depth only after taking
the precision limit. -/
theorem canonical_observation_recovery_tendsto_zero (hγ : 0 < γ) (hγ1 : γ < 1)
    (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    (hchart : ∀ n i j, 0 < (F.seq.data n).p i j →
      |((F.seq.data n).r j).im| ≤ |((F.seq.data n).r j).re|)
    {K : NNReal} (b : ℝ → ℝ) (hb : LipschitzWith K b)
    (heq : EqOn P.b b (Ioc 0 1))
    (hmatch : ∀ u ∈ Ioc (0 : ℝ) 1, P.a u - P.b u = m * u)
    (q : DyadicTimeIndex) (hq : dyadicIndexTime q < 1) :
    let M := fun l => S.mesh (R.shape.index l)
    let ρ := fun l => F.seq.ρ (S.index (R.shape.index l))
    let i := fun l => dyadicObservationIndex q (R.shape.index l)
    Tendsto (fun l => conditional (M l).sampleMeasure ((M l).canonicalObservation m (i l))
      ((M l).observation (i l)).obs.label / Real.log (1 / ρ l)) atTop (𝓝 0) := by
  classical
  dsimp only
  let M := fun l => S.mesh (R.shape.index l)
  let ρ := fun l => F.seq.ρ (S.index (R.shape.index l))
  let i := fun l => dyadicObservationIndex q (R.shape.index l)
  let v := fun l => stageDuration (ρ l)
    (roundedClockStages (ρ l) (dyadicMenuTime (R.shape.index l)) (i l))
  let H := fun l => conditional (M l).sampleMeasure ((M l).canonicalObservation m (i l))
    ((M l).observation (i l)).obs.label / Real.log (1 / ρ l)
  let C := 6 * ((1 + m) + (1 + m)) + 6 * Real.log 2 + 4 * Real.log 17 + 2 * Real.log 3
  change Tendsto H atTop (𝓝 0)
  have hρ (l : ℕ) : 0 < ρ l := F.seq.precision_pos _
  have hρ1 (l : ℕ) : ρ l < 1 := F.seq.precision_lt_one _
  have hρlim : Tendsto ρ atTop (𝓝 0) :=
    (F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop).comp R.shape.index_strict.tendsto_atTop
  have hlog := Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hρlim
  have hell (l : ℕ) : 0 < Real.log (1 / ρ l) := Real.log_pos ((one_lt_div (hρ l)).mpr (hρ1 l))
  have hv : Tendsto v atTop (𝓝 (dyadicIndexTime q)) :=
    (S.duration_at_dyadic_tendsto q).comp R.shape.index_strict.tendsto_atTop
  have hshape : Tendsto (fun l => ((M l).observation (i l)).a - ((M l).observation (i l)).b)
      atTop (𝓝 (m * dyadicIndexTime q)) := by
    have hh := (R.shape.a_tendsto q).sub (R.shape.b_tendsto q)
    rw [← P.a_dyadic, ← P.b_dyadic, hmatch _ (dyadicIndexTime_mem q)] at hh
    exact hh
  have hbinary : ∀ᶠ l in atTop, ∃ N : ℕ,
      roundedClockStages (ρ l) (dyadicMenuTime (R.shape.index l)) (i l) = some N := by
    filter_upwards [R.shape.index_strict.tendsto_atTop.eventually (eventually_ge_atTop q.1)] with l hl
    have hne : i l ≠ Fin.last (dyadicMenuSize (R.shape.index l)) := by
      intro he
      have ht := dyadicObservationTime_exact q (R.shape.index l) hl
      change dyadicMenuTime (R.shape.index l) (i l) = _ at ht
      rw [he, dyadicMenuTime_last] at ht
      exact (ne_of_lt hq) ht.symm
    exact ⟨dyadicTimeLevel (ρ l) (dyadicMenuTime (R.shape.index l) (i l)),
      by simp only [roundedClockStages, hne, ite_false]⟩
  have hprefix : Tendsto (fun l => conditional (M l).sampleMeasure ((M l).canonicalLabel m (i l))
      ((M l).observation (i l)).obs.label / Real.log (1 / ρ l)) atTop (𝓝 0) := by
    have hh := P.original_label_prefix_tendsto_zero hγ hγ1 hβ hm Hbase hchart b hb heq hmatch q hq
    simpa only [FiniteApertureMesh.sampleMeasure, FiniteApertureMesh.canonicalLabel,
      conditional_tableMeasure_eq_obs _ (M _).nonneg (M _).prob] using hh
  have hnonneg (l : ℕ) : 0 ≤ H l :=
    div_nonneg (conditional_nonneg (M l).sampleMeasure Measurable.of_discrete Measurable.of_discrete) (hell l).le
  apply tendsto_order.mpr
  constructor
  · intro ε hε
    exact Eventually.of_forall fun l => hε.trans_le (hnonneg l)
  · intro ε hε
    let μ := m * dyadicIndexTime q
    have hμ : 0 < μ := mul_pos hm (dyadicIndexTime_mem q).1
    let ν := min (ε / 16) (μ / 2)
    have hν : 0 < ν := lt_min (by positivity) (half_pos hμ)
    let d := μ - ν
    have hd : 0 ≤ d := by
      have hh := min_le_right (ε / 16) (μ / 2)
      dsimp only [d, ν]
      linarith only [hh, hμ]
    have hdμ : d < μ := by dsimp only [d]; linarith only [hν]
    let D := fun l => max 0 (m * v l - d)
    have hDlim : Tendsto D atTop (𝓝 ν) := by
      have hh := (tendsto_const_nhds (x := (0 : ℝ))).max ((hv.const_mul m).sub_const d)
      have he : m * dyadicIndexTime q - d = ν := by dsimp only [d, μ]; ring
      simpa only [D, he, max_eq_right hν.le] using hh
    have hbad : Tendsto (fun l => (M l).originalAngleBadMass (i l) d) atTop (𝓝 0) :=
      P.terminal_frame_angle_tendsto_zero hγ hγ1 hβ hm Hbase b hb heq hmatch q hq hd hdμ
    have herror := hlog.const_div_atTop (Real.log 2 + 4 * Real.log 1029)
    have hupperlim := ((hprefix.add (hDlim.const_mul 4)).add herror).add (hbad.mul_const C)
    have hupper : ∀ᶠ l in atTop, H l ≤
        conditional (M l).sampleMeasure ((M l).canonicalLabel m (i l))
          ((M l).observation (i l)).obs.label / Real.log (1 / ρ l) + 4 * D l +
          (Real.log 2 + 4 * Real.log 1029) / Real.log (1 / ρ l) +
          (M l).originalAngleBadMass (i l) d * C := by
      filter_upwards [hbinary, hlog.eventually_ge_atTop 1,
        hshape.eventually (lt_mem_nhds hdμ),
        ((hv.const_mul m).eventually (lt_mem_nhds hdμ))] with l hl hell1 hda hdep
      obtain ⟨N, hN⟩ := hl
      apply (M l).canonical_recovery_normalized_bound (hρ l) (hρ1 l) hell1 hm.le
        (by linarith only [F.seq.aspect_le (S.index (R.shape.index l))]) (i l) hN hd
        (by linarith only [hda]) hdep.le
      · intro j
        have hh := ((F.seq.data (S.index (R.shape.index l))).time j).1
        rw [abs_of_nonneg hh.1]
        exact hh.2
      · intro ω hω
        dsimp only [M]
        rw [S.originalFrame_eq]
        exact hchart _ _ _ ((M l).source_positive ω hω)
    have hsmall : 4 * ν < ε := by
      have hh := min_le_left (ε / 16) (μ / 2)
      dsimp only [ν]
      linarith only [hh, hε]
    have hlt := hupperlim.eventually (gt_mem_nhds (show 0 + 4 * ν + 0 + 0 * C < ε by
      simpa only [zero_add, add_zero, zero_mul] using hsmall))
    filter_upwards [hupper, hlt] with l hl hl'
    exact hl.trans_lt hl'

end ScalarShapePath

end Submission.Obl.br3_selected_profile_affine_block_laws
