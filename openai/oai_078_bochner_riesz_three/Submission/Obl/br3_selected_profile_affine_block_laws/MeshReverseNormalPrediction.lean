/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshReverseNormalPrediction.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshReverseNormalPrediction.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.TerminalFrameCoherence
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshCanonicalAngles
import Submission.Obl.br3_selected_profile_affine_block_laws.AngularAgreementPrediction

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology Set PhysicalProfile
open Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open Submission.Obl.br3_fixed_shape_cap_standardization (gridIndex)
open scoped FiniteApertureMesh

namespace ScalarShapePath

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  {R : DyadicShapeTimeLimits S} (P : ScalarShapePath R.shape)

/-- The full original normal prefix predicts every strict-depth grid of
the recorded earlier frame. Both observations use the same mesh law. -/
theorem recorded_normal_prefix_tendsto_zero (hγ : 0 < γ) (hγ1 : γ < 1)
    (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    (hchart : ∀ n i j, 0 < (F.seq.data n).p i j →
      |((F.seq.data n).r j).im| ≤ |((F.seq.data n).r j).re|)
    {K : NNReal} (b : ℝ → ℝ) (hb : LipschitzWith K b)
    (heq : EqOn P.b b (Ioc 0 1))
    (hmatch : ∀ u ∈ Ioc (0 : ℝ) 1, P.a u - P.b u = m * u)
    (q : DyadicTimeIndex) (hq : dyadicIndexTime q < 1) {d : ℝ}
    (hd : 0 ≤ d) (hdu : d < m * dyadicIndexTime q) :
    Tendsto (fun l => Obs.condEnt (S.mesh (R.shape.index l)).p
      (fun ω => gridIndex (16 * (F.seq.ρ (S.index (R.shape.index l))) ^ d)
        (((S.mesh (R.shape.index l)).observation
          (dyadicObservationIndex q (R.shape.index l))).obs.r
          (((S.mesh (R.shape.index l)).observation
            (dyadicObservationIndex q (R.shape.index l))).obs.label ω)))
      (fun ω => scalarDepthBin (F.seq.ρ (S.index (R.shape.index l)))
        (m * stageDuration (F.seq.ρ (S.index (R.shape.index l)))
          (roundedClockStages (F.seq.ρ (S.index (R.shape.index l)))
            (dyadicMenuTime (R.shape.index l))
            (dyadicObservationIndex q (R.shape.index l))))
        ((S.mesh (R.shape.index l)).originalSlope ω)) /
      Real.log (1 / F.seq.ρ (S.index (R.shape.index l)))) atTop (𝓝 0) := by
  classical
  let M := fun l => S.mesh (R.shape.index l)
  let i := fun l => dyadicObservationIndex q (R.shape.index l)
  let ρ := fun l => F.seq.ρ (S.index (R.shape.index l))
  let t := fun l => stageDuration (ρ l)
    (roundedClockStages (ρ l) (dyadicMenuTime (R.shape.index l)) (i l))
  let left := fun l (ω : (M l).Ω) => scalarDepthBin (ρ l) (m * t l) ((M l).originalSlope ω)
  let right := fun l => ((M l).observation (i l)).obs.label
  let v := fun l => ((M l).observation (i l)).obs.r
  let predictor := fun l (z : ℤ) => slopeFrame ((z : ℝ) / (2 : ℝ) ^ parameterDepthLevel (ρ l) (m * t l))
  let e := (d + m * dyadicIndexTime q) / 2
  have hde : d < e := by dsimp only [e]; linarith only [hdu]
  have heu : e < m * dyadicIndexTime q := by dsimp only [e]; linarith only [hdu]
  have he : 0 ≤ e := hd.trans hde.le
  have hρ (l : ℕ) : 0 < ρ l := F.seq.precision_pos _
  have hρ1 (l : ℕ) : ρ l < 1 := F.seq.precision_lt_one _
  have hρlim : Tendsto ρ atTop (𝓝 0) :=
    (F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop).comp R.shape.index_strict.tendsto_atTop
  have ht : Tendsto t atTop (𝓝 (dyadicIndexTime q)) :=
    (S.duration_at_dyadic_tendsto q).comp R.shape.index_strict.tendsto_atTop
  have hdepth : ∀ᶠ l in atTop, e ≤ m * t l :=
    ((ht.const_mul m).eventually (lt_mem_nhds heu)).mono fun _ h => h.le
  have hpow : Tendsto (fun l => (ρ l) ^ (e - d)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (sub_pos.mpr hde).ne'] using
      ((Real.continuous_rpow_const (sub_nonneg.mpr hde.le)).tendsto 0).comp hρlim
  have hsmall : ∀ᶠ l in atTop, 48 * (ρ l) ^ (e - d) < 1 := by
    have hh := (hpow.const_mul 48).eventually (gt_mem_nhds (by norm_num : (48 : ℝ) * 0 < 1))
    simpa only [mul_zero] using hh
  have hcoh := P.terminal_frame_angle_tendsto_zero hγ hγ1 hβ hm Hbase b hb heq hmatch q hq he heu
  have hbad : Tendsto (fun l => ∑ ω,
      if (ρ l) ^ d ≤ |(v l (right l ω) / predictor l (left l ω)).im|
      then (M l).p ω else 0) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun l => sum_nonneg fun ω _ => by
      split_ifs
      · exact (M l).nonneg ω
      · exact le_rfl) ?_ hcoh
    filter_upwards [hdepth, hsmall] with l hl hs
    apply sum_le_sum
    intro ω _
    change (if (ρ l) ^ d ≤ |(v l (right l ω) / predictor l (left l ω)).im|
      then (M l).p ω else 0) ≤
      (if (ρ l) ^ e ≤ |((M l).originalFrame ((M l).source ω).2 *
        star (v l (right l ω))).im| then (M l).p ω else 0)
    by_cases hω : 0 < (M l).p ω
    · by_cases hang : (ρ l) ^ e ≤ |((M l).originalFrame ((M l).source ω).2 *
          star (v l (right l ω))).im|
      · simp only [hang, ite_true]
        split_ifs
        · exact le_rfl
        · exact (M l).nonneg ω
      · have hc : |((M l).originalFrame ((M l).source ω).2).im| ≤
            |((M l).originalFrame ((M l).source ω).2).re| := by
          rw [S.originalFrame_eq]
          exact hchart _ _ _ ((M l).source_positive ω hω)
        have ha := (M l).canonical_prefix_angle_le (hρ l) (hρ1 l).le (i l) he hl ω hc
          (le_of_lt (lt_of_not_ge hang))
        have hscale : 48 * (ρ l) ^ e < (ρ l) ^ d := by
          have hmul := mul_lt_mul_of_pos_left hs (Real.rpow_pos_of_pos (hρ l) d)
          have hprod : (ρ l) ^ d * (ρ l) ^ (e - d) = (ρ l) ^ e := by
            rw [← Real.rpow_add (hρ l)]; congr 1; ring
          nlinarith only [hmul, hprod]
        have hnot : ¬ (ρ l) ^ d ≤ |(v l (right l ω) / predictor l (left l ω)).im| := by
          rw [div_eq_mul_inv, Complex.inv_eq_conj (slopeFrame_norm _)]
          change ¬ (ρ l) ^ d ≤ |(v l (right l ω) *
            star (slopeFrame (scalarDepthRepresentative (ρ l) (m * t l) ((M l).originalSlope ω)))).im|
          exact not_le_of_gt (ha.trans_lt hscale)
        simp only [hnot, hang, ite_false]
        exact le_rfl
    · have hz : (M l).p ω = 0 := le_antisymm (le_of_not_gt hω) ((M l).nonneg ω)
      simp only [hz, ite_self, le_refl]
  exact angular_prefix_recovery_of_agreement
    (fun l => ((M l).observation (i l)).obs.k) (fun l => (M l).p)
    (fun l => (M l).nonneg) (fun l => (M l).prob) left right predictor v
    (fun l z => slopeFrame_norm _) (fun l j => (((M l).observation (i l)).obs.shape j).2.2.2.2)
    ρ (fun _ => d) hρ hρ1 hρlim (fun _ => hd) (K := d) (fun _ => le_rfl) hbad

end ScalarShapePath

end Submission.Obl.br3_selected_profile_affine_block_laws
