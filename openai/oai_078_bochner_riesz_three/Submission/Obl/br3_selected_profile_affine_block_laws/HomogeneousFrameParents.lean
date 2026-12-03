/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousFrameParents.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit e0a9c6f12163d1c35162abf2c26c803b00451cc8.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/HomogeneousFrameParents.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousParentRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalEntropyIncrements
import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalObservationAlphabet
import Submission.Obl.br3_selected_profile_affine_block_laws.EntropyBridge

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology MeasureTheory
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

variable {Ω : ℕ → Type*} [∀ l, Fintype (Ω l)] [∀ l, Nonempty (Ω l)]
  [∀ l, MeasurableSpace (Ω l)] [∀ l, MeasurableSingletonClass (Ω l)]
  {n : ℕ → ℕ} {Y : ℕ → Type*} [∀ l, Fintype (Y l)]

/-- Original coarse data together with an advanced label are equivalent,
at zero normalized entropy cost, to the advanced physical parent.
Homogeneous child exponents survive this change on the current law. -/
theorem homogeneous_original_frame_parent (ε : ℕ → ℝ)
    (hε : ∀ l, 0 < ε l) (hε1 : ∀ l, ε l < 1) (hlim : Tendsto ε atTop (𝓝 0))
    (p : ∀ l, Ω l → ℝ) (hp : ∀ l ω, 0 ≤ p l ω) (hp1 : ∀ l, ∑ ω, p l ω = 1)
    (particle : ∀ l, Ω l → Fin (n l)) (V A : ∀ l, Fin (n l) → ℂ)
    (time normal : ∀ l, Ω l → ℝ) {m v w : ℝ} (hm : 0 ≤ m) (hv : 0 ≤ v) (hvw : v ≤ w)
    (L : Fin 4 → ℝ)
    (hcone : L 1 - L 0 ≤ v ∧ L 2 - L 0 ≤ m * v ∧
      L 3 - L 2 ≤ v ∧ L 3 - L 1 ≤ m * v)
    (child : ∀ l, Ω l → Y l) {a : ℝ}
    (H : Homogeneous ε p
      (fun l => physicalGridObservation (ε l) m w L (time l) (normal l) (particle l) (V l) (A l)) child a) :
    Homogeneous ε p
      (fun l ω => (finiteGridTag (dataDepthGrid (ε l) L
        (matchedPrefixData (ε l) m v (time l) (normal l) (V l ∘ particle l) (A l ∘ particle l))) ω,
        finiteGridTag (matchedLabelGrid (ε l) m w (time l) (normal l)) ω)) child a := by
  let parent := fun l ω => (finiteGridTag (dataDepthGrid (ε l) L
      (matchedPrefixData (ε l) m v (time l) (normal l) (V l ∘ particle l) (A l ∘ particle l))) ω,
    finiteGridTag (matchedLabelGrid (ε l) m w (time l) (normal l)) ω)
  let advanced := fun l => physicalGridObservation (ε l) m w L
    (time l) (normal l) (particle l) (V l) (A l)
  apply homogeneous_change_parent_of_recovery ε p parent advanced child hp hp1 hε hε1 H
  have hell (l : ℕ) : 0 < Real.log (1 / ε l) := Real.log_pos ((one_lt_div (hε l)).mpr (hε1 l))
  have hbound (l : ℕ) : Obs.condEnt (p l) (parent l) (advanced l) +
      Obs.condEnt (p l) (advanced l) (parent l) ≤ 2 * Real.log ((19 ^ 4 : ℕ) : ℝ) := by
    letI := tableMeasure_probability (p l) (hp l) (hp1 l)
    let data0 := finiteGridTag (dataDepthGrid (ε l) L
      (matchedPrefixData (ε l) m v (time l) (normal l) (V l ∘ particle l) (A l ∘ particle l)))
    let data1 := finiteGridTag (dataDepthGrid (ε l) L
      (matchedPrefixData (ε l) m w (time l) (normal l) (V l ∘ particle l) (A l ∘ particle l)))
    let label := finiteGridTag (matchedLabelGrid (ε l) m w (time l) (normal l))
    have hh := matchedPrefixData_recovery_entropy (tableMeasure (p l)) (hε l) (hε1 l).le
      hm hv hvw (time l) (normal l) (V l ∘ particle l) (A l ∘ particle l) L hcone
    have hf := conditional_retain_common_eq (tableMeasure (p l)) label data1 data0
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    have hb := conditional_retain_common_eq (tableMeasure (p l)) label data0 data1
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    have h1 : conditional (tableMeasure (p l)) (advanced l) (parent l) ≤ Real.log ((19 ^ 4 : ℕ) : ℝ) := by
      exact hf.trans_le hh.1
    have h2 : conditional (tableMeasure (p l)) (parent l) (advanced l) ≤ Real.log ((19 ^ 4 : ℕ) : ℝ) := by
      exact hb.trans_le hh.2
    simp only [conditional_tableMeasure_eq_obs (p l) (hp l) (hp1 l)] at h1 h2
    linarith only [h1, h2]
  have hout : Tendsto (fun l => (Obs.condEnt (p l) (parent l) (advanced l) +
      Obs.condEnt (p l) (advanced l) (parent l)) / Real.log (1 / ε l)) atTop (𝓝 0) := by
    exact squeeze_zero
      (fun l => div_nonneg (add_nonneg (Obs.condEnt_nonneg (hp l) _ _)
        (Obs.condEnt_nonneg (hp l) _ _)) (hell l).le)
      (fun l => div_le_div_of_nonneg_right (hbound l) (hell l).le)
      (tendsto_const_nhds.div_atTop (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hε hlim))
  simpa only [obs_condEnt_canonical] using hout

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
