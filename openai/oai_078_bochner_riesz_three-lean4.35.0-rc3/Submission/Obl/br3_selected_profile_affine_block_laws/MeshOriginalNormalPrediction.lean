/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshOriginalNormalPrediction.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshOriginalNormalPrediction.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.TerminalFrameCoherence
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshOriginalFrame
import Submission.Obl.br3_selected_profile_affine_block_laws.RealNormalPrediction
import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarPrefixCapacity

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology Set
open Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh

namespace ScalarShapePath

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  {R : DyadicShapeTimeLimits S} (P : ScalarShapePath R.shape)

/-- The ORIGINAL real normal, at its FULL matched depth, is predictable
from each original dyadic aperture label on the SAME selected laws.
Depths may vary and converge to m*u; strict angular depths are upgraded
by exact prefix capacity rather than by changing the physical profile. -/
theorem original_normal_prefix_tendsto_zero (hγ : 0 < γ) (hγ1 : γ < 1)
    (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    (hchart : ∀ n i j, 0 < (F.seq.data n).p i j →
      |((F.seq.data n).r j).im| ≤ |((F.seq.data n).r j).re|)
    {K : NNReal} (b : ℝ → ℝ) (hb : LipschitzWith K b)
    (heq : EqOn P.b b (Ioc 0 1))
    (hmatch : ∀ u ∈ Ioc (0 : ℝ) 1, P.a u - P.b u = m * u)
    (q : DyadicTimeIndex) (hq : dyadicIndexTime q < 1) (d : ℕ → ℝ)
    (hd : Tendsto d atTop (𝓝 (m * dyadicIndexTime q))) :
    Tendsto (fun l => Obs.condEnt (S.mesh (R.shape.index l)).p
      (fun ω => scalarDepthBin (F.seq.ρ (S.index (R.shape.index l))) (d l)
        ((S.mesh (R.shape.index l)).originalSlope ω))
      ((S.mesh (R.shape.index l)).observation (dyadicObservationIndex q (R.shape.index l))).obs.label /
        Real.log (1 / F.seq.ρ (S.index (R.shape.index l)))) atTop (𝓝 0) := by
  let M := fun l => S.mesh (R.shape.index l)
  let ρ := fun l => F.seq.ρ (S.index (R.shape.index l))
  let base := fun l => ((M l).observation (dyadicObservationIndex q (R.shape.index l))).obs.label
  let source := fun l (ω : (M l).Ω) => (M l).originalFrame ((M l).source ω).2
  let predictor := fun l => ((M l).observation (dyadicObservationIndex q (R.shape.index l))).obs.r
  have hρlim : Tendsto ρ atTop (𝓝 0) :=
    (F.seq.precision_tendsto.comp S.index_strict.tendsto_atTop).comp R.shape.index_strict.tendsto_atTop
  have hsourceChart (l : ℕ) (ω : (M l).Ω) (hω : 0 < (M l).p ω) :
      |(source l ω).im| ≤ |(source l ω).re| := by
    dsimp only [source, M]
    rw [S.originalFrame_eq]
    exact hchart _ _ _ ((M l).source_positive ω hω)
  apply scalar_prefix_full_depth_of_subdepths (fun l => (M l).p) (fun l => (M l).nonneg)
    (fun l => (M l).prob) (fun l => (M l).originalSlope) base ρ d
    (fun l => F.seq.precision_pos _) (fun l => F.seq.precision_lt_one _) hρlim
    (mul_pos hm (dyadicIndexTime_mem q).1) hd
  intro a ha hadepth
  exact real_normal_prefix_recovery_of_agreement (fun l => (M l).p) (fun l => (M l).nonneg)
    (fun l => (M l).prob) base source predictor
    (fun l ω => (M l).originalFrame_unit _) (fun l j =>
      (((M l).observation (dyadicObservationIndex q (R.shape.index l))).obs.shape j).2.2.2.2)
    hsourceChart ρ (fun _ => a) (fun l => F.seq.precision_pos _) (fun l => F.seq.precision_lt_one _)
    hρlim (fun _ => ha) (K := a) (fun _ => le_rfl)
    (P.terminal_frame_angle_tendsto_zero hγ hγ1 hβ hm Hbase b hb heq hmatch q hq ha hadepth)

end ScalarShapePath

end Submission.Obl.br3_selected_profile_affine_block_laws
