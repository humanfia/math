/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousSubsetCoordinate.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Generalized by x0483 from native HomogeneousPartialCoordinate.lean
(attributed below) to arbitrary joint coordinate subsets, retaining the
same law, parent, exponent and sampled-surprise convergence.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 44781dd801917d7d1233f2296a05ba0caaf5b12e.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/HomogeneousPartialCoordinate.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SubsetCoordinateGrid
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousRecovery

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology MeasureTheory
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

variable {Ω P : ℕ → Type*} [∀ l, Fintype (Ω l)] [∀ l, Nonempty (Ω l)]
  [∀ l, MeasurableSpace (Ω l)] [∀ l, MeasurableSingletonClass (Ω l)]
  [∀ l, Fintype (P l)] [∀ l, MeasurableSpace (P l)] [∀ l, MeasurableSingletonClass (P l)]

/-- The bounded zero-depth coordinates in a mixed tuple cost only a
fixed logarithm. Dropping them preserves the original JOINT selected-prefix
entropy exponent and sampled-surprise concentration. -/
theorem homogeneous_subset_coordinate (ε : ℕ → ℝ)
    (hε : ∀ l, 0 < ε l) (hε1 : ∀ l, ε l < 1) (hlim : Tendsto ε atTop (𝓝 0))
    (p : ∀ l, Ω l → ℝ) (hp : ∀ l ω, 0 ≤ p l ω) (hp1 : ∀ l, ∑ ω, p l ω = 1)
    (parent : ∀ l, Ω l → P l) (δ : ℕ → ℝ) {d : ℕ} (Q : ∀ l, Ω l → Fin d → ℝ) (J : Finset (Fin d))
    (hQ : ∀ᶠ l in atTop, ∀ ω k, |Q l ω k| ≤ 1) {a : ℝ}
    (H : Homogeneous ε p parent (fun l => finiteGridTag (subsetMixedGrid (δ l) (Q l) J)) a) :
    Homogeneous ε p parent
      (fun l => finiteGridTag (subsetSelectedGrid (δ l) (Q l) J)) a := by
  let mixed := fun l => finiteGridTag (subsetMixedGrid (δ l) (Q l) J)
  let single := fun l => finiteGridTag (subsetSelectedGrid (δ l) (Q l) J)
  apply homogeneous_of_recovery_limit ε p parent single parent mixed hp hp1 hε hε1 H
  have hell (l : ℕ) : 0 < Real.log (1 / ε l) := Real.log_pos ((one_lt_div (hε l)).mpr (hε1 l))
  have hbound (l : ℕ) (hl : ∀ ω k, |Q l ω k| ≤ 1) :
      Obs.condEnt (p l) (fun ω => (parent l ω, single l ω)) (fun ω => (parent l ω, mixed l ω)) +
      Obs.condEnt (p l) (fun ω => (parent l ω, mixed l ω)) (fun ω => (parent l ω, single l ω)) +
      (Obs.condEnt (p l) (parent l) (parent l) + Obs.condEnt (p l) (parent l) (parent l)) ≤
        (d : ℝ) * Real.log 3 := by
    letI := tableMeasure_probability (p l) (hp l) (hp1 l)
    have hh := subsetCoordinateGrid_recovery_entropy (tableMeasure (p l)) (parent l) (δ l) (Q l) J hl
    have hz := obs_condEnt_of_factor (p l) (parent l) (parent l) (fun _ _ h => h)
    have hf := hh.1
    have hb := hh.2
    simp only [conditional_tableMeasure_eq_obs (p l) (hp l) (hp1 l), obs_condEnt_canonical] at hf hb
    simp only [obs_condEnt_canonical] at hz ⊢
    change obsConditional (p l) (fun ω => (parent l ω, mixed l ω))
        (fun ω => (parent l ω, single l ω)) ≤ (d : ℝ) * Real.log 3 at hf
    change obsConditional (p l) (fun ω => (parent l ω, single l ω))
        (fun ω => (parent l ω, mixed l ω)) = 0 at hb
    linarith only [hf, hb, hz]
  have hout : Tendsto (fun l =>
      (Obs.condEnt (p l) (fun ω => (parent l ω, single l ω)) (fun ω => (parent l ω, mixed l ω)) +
        Obs.condEnt (p l) (fun ω => (parent l ω, mixed l ω)) (fun ω => (parent l ω, single l ω)) +
        (Obs.condEnt (p l) (parent l) (parent l) + Obs.condEnt (p l) (parent l) (parent l))) /
          Real.log (1 / ε l)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun l => div_nonneg
      (add_nonneg (add_nonneg (Obs.condEnt_nonneg (hp l) _ _) (Obs.condEnt_nonneg (hp l) _ _))
        (add_nonneg (Obs.condEnt_nonneg (hp l) _ _) (Obs.condEnt_nonneg (hp l) _ _))) (hell l).le) ?_
      (show Tendsto (fun l => (d : ℝ) * Real.log 3 / Real.log (1 / ε l)) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hε hlim))
    filter_upwards [hQ] with l hl
    exact div_le_div_of_nonneg_right (hbound l hl) (hell l).le
  simpa only [obs_condEnt_canonical] using hout

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
