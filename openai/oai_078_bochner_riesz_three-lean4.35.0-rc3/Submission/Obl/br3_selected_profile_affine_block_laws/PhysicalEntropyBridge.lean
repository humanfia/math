/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/PhysicalEntropyBridge.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/PhysicalEntropyBridge.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, commit 37ddd2fec19599754657153d7dff734bcc25bd10.
Source: Submission/Obl/br3_transport_of_cap_bounds/PhysicalEntropyBridge.lean.
Relocated into o080; all previous provenance comments retained.
-/

/-
Adapted from this LOT tree, obligation o134, session x0483, revision 4daa5fc6.
Source: Submission/Obl/br3_selected_critical_information_profile/EntropyBridge.lean. Original attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0448, commit 46fd597623c5.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/EntropyBridge.lean. Relocated by x0483.
-/

import Submission.Lib.BR3PacketFinite.Information
import Submission.Obl.br3_isotropic_uniform_rate_gap.Tables

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- The two finite fiber definitions differ only in their chosen
equality decider. Their actual masses agree. -/
theorem transport_fiberMass_eq_information {Ω X : Type*} [Fintype Ω] [DecidableEq X]
    (p : Ω → ℝ) (obs : Ω → X) (x : X) :
    Submission.Lib.BR3Transport.fiberMass p obs x =
      Submission.Lib.BR3PacketFinite.Information.fiberMass p obs x := by
  unfold Submission.Lib.BR3Transport.fiberMass Submission.Lib.BR3PacketFinite.Information.fiberMass
  apply sum_congr rfl
  intro ω _
  by_cases hω : obs ω = x <;> simp only [hω, ite_true, ite_false]

variable {Ω P Q R : Type*} [Fintype Ω] [MeasurableSpace Ω]
  [MeasurableSingletonClass Ω]
  [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]
  [Fintype Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]
  [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
  [DecidableEq P] [DecidableEq Q] [DecidableEq R]

/-- The two accepted finite-entropy APIs agree on the same probability table. -/
theorem entropy_tableMeasure_eq_obs (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (X : Ω → P) :
    entropy (tableMeasure p) X = Obs.ent p X := by
  classical
  rw [entropy_table_expectation p hp hp1]
  simp only [Obs.ent, mul_neg, sum_neg_distrib,
    Submission.Lib.BR3PacketFinite.Information.fiberMass,
    Submission.Lib.BR3Transport.fiberMass]
  apply congrArg Neg.neg
  apply sum_congr rfl
  intro ω _
  apply congrArg (fun a : ℝ => p ω * Real.log a)
  apply sum_congr rfl
  intro ω' _
  split_ifs <;> rfl

theorem conditional_tableMeasure_eq_obs (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (X : Ω → P) (Y : Ω → Q) :
    conditional (tableMeasure p) X Y = Obs.condEnt p X Y := by
  classical
  simp only [conditional, Obs.condEnt, entropy_tableMeasure_eq_obs p hp hp1]

theorem mutualInformation_tableMeasure_eq_obs (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (X : Ω → P) (Y : Ω → Q) :
    mutualInformation (tableMeasure p) X Y = Obs.mutInf p X Y := by
  classical
  simp only [mutualInformation, Obs.mutInf, entropy_tableMeasure_eq_obs p hp hp1]

theorem information_tableMeasure_eq_obs (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (X : Ω → P) (Y : Ω → Q) (Z : Ω → R) :
    information (tableMeasure p) X Y Z = Obs.condMutInf p X Y Z := by
  classical
  simp only [information, Obs.condMutInf, entropy_tableMeasure_eq_obs p hp hp1]
  ring

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
