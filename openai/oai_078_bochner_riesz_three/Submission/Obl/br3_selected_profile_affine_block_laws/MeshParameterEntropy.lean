/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/MeshParameterEntropy.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MeshParameterEntropy.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ObsCanonical
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshOriginalProcess
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshRealNormalGrowth
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshRealTimeNormalPrediction
import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalScalarParentEntropy

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology Set PhysicalProfile
open Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh

namespace ScalarShapePath

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
  {R : DyadicShapeTimeLimits S} (P : ScalarShapePath R.shape)

variable (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ A : ℝ, 0 ≤ A → FiniteBound γ β A)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    (hchart : ∀ n i j, 0 < (F.seq.data n).p i j →
      |((F.seq.data n).r j).im| ≤ |((F.seq.data n).r j).re|)
    {K : NNReal} (b : ℝ → ℝ) (hb : LipschitzWith K b)
    (heq : EqOn P.b b (Ioc 0 1))
    (hmatch : ∀ u ∈ Ioc (0 : ℝ) 1, P.a u - P.b u = m * u)

include P hγ hγ1 hβ hm Hbase Hbelow hchart b hb heq hmatch

theorem real_normal_prediction {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun l => Obs.condEnt (R.meshAt l).p (R.scalarBinAt true (m * u) l)
      (fun ω => (R.particleAt l ω, R.scalarBinAt false u l ω)) /
        Real.log (1 / R.precisionAt l)) atTop (𝓝 0) :=
  P.original_normal_given_real_time_tendsto_zero hγ hγ1 hβ hm Hbase Hbelow hchart
    b hb heq hmatch hu (fun _ => m * u) tendsto_const_nhds

/-- Any same-law scalar time exponent over the full physical parent
dominates the corresponding increment of the original time profile. -/
theorem time_parameter_lower_of_limit {u t v : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hut : u ≤ t) (L : Fin 4 → ℝ)
    (hlim : Tendsto (fun l => Obs.condEnt (R.meshAt l).p
      (R.scalarBinAt false t l) (R.physicalAt u L l) / Real.log (1 / R.precisionAt l))
        atTop (𝓝 v)) : R.time t - R.time u ≤ v := by
  have hpred := P.real_normal_prediction hγ hγ1 hβ hm Hbase Hbelow hchart b hb heq hmatch hu
  have hup : Tendsto (fun l => Obs.condEnt (R.meshAt l).p
      (R.scalarBinAt false t l) (R.physicalAt u L l) / Real.log (1 / R.precisionAt l) +
      Obs.condEnt (R.meshAt l).p (R.scalarBinAt true (m * u) l)
        (fun ω => (R.particleAt l ω, R.scalarBinAt false u l ω)) /
          Real.log (1 / R.precisionAt l)) atTop (𝓝 v) := by
    simpa only [add_zero] using hlim.add hpred
  apply le_of_tendsto_of_tendsto (R.time_prefix_increment_tendsto hut) hup
  apply Eventually.of_forall
  intro l
  have hh := div_le_div_of_nonneg_right
    (scalar_condEnt_physical_parent_lower (R.meshAt l).p (R.meshAt l).nonneg (R.meshAt l).prob
      (R.precisionAt l) m u L (R.timeAt l) (R.normalAt l) (R.particleAt l)
      (R.VAt l) (R.AAt l) (R.scalarBinAt false t l))
    (Real.log_pos ((one_lt_div (R.precisionAt_pos l)).mpr (R.precisionAt_lt_one l))).le
  simp only [add_div] at hh
  convert hh using 1 <;> congr 1

/-- A strict cap improvement at aspect zero yields a positive normal
parameter exponent over every full physical parent. The parameter is
the original normal, and the parent is the original coarse observation. -/
theorem normal_parameter_lower_of_limit {δ : ℝ} (Hbetter : FiniteBound γ (β - δ) 0)
    {u t v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hut : u < t) (ht : t < 1)
    (L : Fin 4 → ℝ)
    (hlim : Tendsto (fun l => Obs.condEnt (R.meshAt l).p
      (R.scalarBinAt true (m * t) l) (R.physicalAt u L l) / Real.log (1 / R.precisionAt l))
        atTop (𝓝 v)) : δ * (t - u) / 2 ≤ v := by
  have hpred := P.real_normal_prediction hγ hγ1 hβ hm Hbase Hbelow hchart b hb heq hmatch hu
  let bound := fun l => Obs.condEnt (R.meshAt l).p
    (R.scalarBinAt true (m * t) l) (R.physicalAt u L l) / Real.log (1 / R.precisionAt l) +
    Obs.condEnt (R.meshAt l).p (R.scalarBinAt true (m * u) l)
      (fun ω => (R.particleAt l ω, R.scalarBinAt false u l ω)) /
        Real.log (1 / R.precisionAt l)
  have hbound : Tendsto bound atTop (𝓝 v) := by
    simpa only [add_zero] using hlim.add hpred
  apply P.original_normal_growth_real_of_upper_limit hγ hγ1 hβ hm Hbase Hbetter hchart
    b hb heq hmatch hu.1 hut ht bound hbound
  apply Eventually.of_forall
  intro l
  have hh := div_le_div_of_nonneg_right
    (scalar_condEnt_physical_parent_lower (R.meshAt l).p (R.meshAt l).nonneg (R.meshAt l).prob
      (R.precisionAt l) m u L (R.timeAt l) (R.normalAt l) (R.particleAt l)
      (R.VAt l) (R.AAt l) (R.scalarBinAt true (m * t) l))
    (Real.log_pos ((one_lt_div (R.precisionAt_pos l)).mpr (R.precisionAt_lt_one l))).le
  simp only [add_div] at hh
  convert hh using 1 <;> congr 1

end ScalarShapePath

end Submission.Obl.br3_selected_profile_affine_block_laws
