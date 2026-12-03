/-
Adapted from this LOT tree, obligation o134, branch x0483, commit d842484f.
Source: Submission/Obl/br3_selected_critical_information_profile/ObservationInformationPartitions.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 63969d82f3d36565a66183fc0aecc938afa19460.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ObservationInformationPartitions.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.EntropyBridge
import Submission.Obl.br3_selected_profile_affine_block_laws.ObsCanonical
import Submission.Obl.br3_selected_profile_affine_block_laws.CanonicalCoordinateInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

variable {Ω X X' Y Y' Z Z' : Type*} [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype X'] [MeasurableSpace X'] [MeasurableSingletonClass X']
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype Y'] [MeasurableSpace Y'] [MeasurableSingletonClass Y']
  [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [Fintype Z'] [MeasurableSpace Z'] [MeasurableSingletonClass Z']

theorem conditional_tableMeasure_congr_partitions
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (x : Ω → X) (x' : Ω → X') (y : Ω → Y) (y' : Ω → Y')
    (hx : ∀ ω ω', x ω' = x ω ↔ x' ω' = x' ω)
    (hy : ∀ ω ω', y ω' = y ω ↔ y' ω' = y' ω) :
    conditional (tableMeasure p) x y = conditional (tableMeasure p) x' y' := by
  rw [conditional_tableMeasure_eq_obs p hp hp1, conditional_tableMeasure_eq_obs p hp hp1]
  exact Obs.condEnt_congr p x x' y y' hx hy

theorem information_tableMeasure_congr_partitions
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (x : Ω → X) (x' : Ω → X') (y : Ω → Y) (y' : Ω → Y')
    (z : Ω → Z) (z' : Ω → Z')
    (hx : ∀ ω ω', x ω' = x ω ↔ x' ω' = x' ω)
    (hy : ∀ ω ω', y ω' = y ω ↔ y' ω' = y' ω)
    (hz : ∀ ω ω', z ω' = z ω ↔ z' ω' = z' ω) :
    information (tableMeasure p) x y z = information (tableMeasure p) x' y' z' := by
  rw [information_tableMeasure_eq_obs p hp hp1, information_tableMeasure_eq_obs p hp hp1]
  exact Obs.condMutInf_congr p x x' y y' z z' hx hy hz

/-- The actual coordinate multiinformation is unchanged when the
conditioning observation is reindexed on its finite image. -/
theorem canonicalCoordinateMultiInformation_parent_partition
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (parent : Ω → X) (parent' : Ω → X') (ρ : ℝ) (Q : Ω → Fin 4 → ℝ)
    (hparent : ∀ ω ω', parent ω' = parent ω ↔ parent' ω' = parent' ω) :
    canonicalCoordinateMultiInformation (tableMeasure p) parent ρ Q =
      canonicalCoordinateMultiInformation (tableMeasure p) parent' ρ Q := by
  unfold canonicalCoordinateMultiInformation
  congr 1
  · exact Finset.sum_congr rfl fun j _ =>
      conditional_tableMeasure_congr_partitions p hp hp1 _ _ parent parent'
        (fun _ _ => Iff.rfl) hparent
  · exact conditional_tableMeasure_congr_partitions p hp hp1 _ _ parent parent'
      (fun _ _ => Iff.rfl) hparent

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
