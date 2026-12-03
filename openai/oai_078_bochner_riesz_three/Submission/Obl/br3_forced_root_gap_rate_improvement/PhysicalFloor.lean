-- Adapted from this LOT tree, obligation o150, session x0544, commit efa73002897fdee513320b451e3705ffa95f814b
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/PhysicalFloor.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.HighOutput
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ObservationFibers
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Basic

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

noncomputable def physicalFloorTag (S : PacketSystem) (B : ClassBounds) (O : Fin S.m) : Bool := by
  classical
  exact decide (S.ε ^ (4 * B.Hhi + 2) * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O)

namespace ScoreTest

/-- Remove unused below-floor physical rows after conditioning the law.
This leaves the score and root certificate unchanged. Every remaining
physical site, including sites of zero current probability, has the floor. -/
noncomputable def restrictPhysicalFloor (T : ScoreTest) (B : ClassBounds) : ScoreTest where
  system := Cut.PacketSystem.fiberSystem T.system (physicalFloorTag T.system B) true
  rootBound := T.rootBound
  labels := T.labels
  law := fun O a => T.law (Cut.fiberObservation (physicalFloorTag T.system B) true O) a
  aperture := T.aperture

def HasPhysicalFloor (T : ScoreTest) (B : ClassBounds) : Prop :=
  ∀ O, T.system.ε ^ (4 * B.Hhi + 2) * (∑ i, ‖T.system.co i‖ ^ 2) ≤ T.system.mass O

private theorem law_zero_outside_physicalFloor {T : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT : T.Valid B γ) (hfloor : T.HasOutputFloor B) :
    ∀ O, O ∉ Set.range (Cut.fiberObservation (physicalFloorTag T.system B) true) →
      ∀ a, T.law O a = 0 := by
  classical
  intro O hO a
  by_contra hn
  have hpos : 0 < T.law O a := lt_of_le_of_ne (hT.2.2.1 O a) (Ne.symm hn)
  apply hO
  apply (Cut.mem_range_fiberObservation_iff _ _ _).mpr
  simpa only [physicalFloorTag, decide_eq_true_eq] using hfloor O a hpos

theorem valid_restrictPhysicalFloor {T : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT : T.Valid B γ) (hfloor : T.HasOutputFloor B) :
    (T.restrictPhysicalFloor B).Valid B γ := by
  refine ⟨Cut.PacketSystem.fiberSystem_inClass hT.1 _ _, hT.2.1, ?_⟩
  exact Cut.PacketSystem.restrictObservations_endpointLaw
    (Cut.fiberObservation (physicalFloorTag T.system B) true)
    (Cut.fiberObservation_injective _ _) T.law T.aperture hT.2.2
    (law_zero_outside_physicalFloor hT hfloor)

theorem score_restrictPhysicalFloor {T : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT : T.Valid B γ) (hfloor : T.HasOutputFloor B) :
    (T.restrictPhysicalFloor B).score γ = T.score γ :=
  Cut.PacketSystem.restrictObservations_score T.system
    (Cut.fiberObservation (physicalFloorTag T.system B) true)
    (Cut.fiberObservation_injective _ _) T.law T.aperture γ
    (law_zero_outside_physicalFloor hT hfloor)

theorem deficit_restrictPhysicalFloor {T : ScoreTest} {B : ClassBounds} {γ β : ℝ}
    (hT : T.Valid B γ) (hfloor : T.HasOutputFloor B) :
    (T.restrictPhysicalFloor B).deficit γ β = T.deficit γ β := by
  change T.rootBound + β * T.system.t - (T.restrictPhysicalFloor B).score γ / T.system.ℓ =
    T.rootBound + β * T.system.t - T.score γ / T.system.ℓ
  rw [score_restrictPhysicalFloor hT hfloor]

theorem hasPhysicalFloor_restrictPhysicalFloor (T : ScoreTest) (B : ClassBounds) :
    (T.restrictPhysicalFloor B).HasPhysicalFloor B := by
  intro O
  change T.system.ε ^ (4 * B.Hhi + 2) * (∑ i, ‖T.system.co i‖ ^ 2) ≤
    T.system.mass (Cut.fiberObservation (physicalFloorTag T.system B) true O)
  simpa only [physicalFloorTag, decide_eq_true_eq] using
    Cut.fiberObservation_tag (physicalFloorTag T.system B) true O

theorem sameInput_restrictPhysicalFloor (T : ScoreTest) (B : ClassBounds) :
    PacketSystem.SameInput T.system (T.restrictPhysicalFloor B).system :=
  ⟨T.system.t, (T.restrictPhysicalFloor B).system.m,
    (T.restrictPhysicalFloor B).system.c, (T.restrictPhysicalFloor B).system.W,
    (T.restrictPhysicalFloor B).system.Y, (T.restrictPhysicalFloor B).system.ψ,
    (T.restrictPhysicalFloor B).system.scol, rfl⟩

end ScoreTest

end Submission.Obl.br3_forced_root_gap_rate_improvement
