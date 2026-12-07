-- Adapted from this LOT tree, obligation o150, session x0544, commit efa73002897fdee513320b451e3705ffa95f814b
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/PhysicalFloor.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.RestrictSample
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ObservationFibers
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Basic
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Selection

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical

-- Arbitrary-floor variant of the owned PhysicalFloor.lean.
noncomputable def physicalFloorTagAt (S : PacketSystem) (power : ℝ) (O : Fin S.m) : Bool := by
  classical
  exact decide (S.ε ^ (power) * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O)

namespace ScoreTest

/-- Remove unused below-floor physical rows after conditioning the law.
This leaves the score and root certificate unchanged. Every remaining
physical site, including sites of zero current probability, has the floor. -/
noncomputable def restrictPhysicalFloorAt (T : ScoreTest) (power : ℝ) : ScoreTest where
  system := Cut.PacketSystem.fiberSystem T.system (physicalFloorTagAt T.system power) true
  rootBound := T.rootBound
  labels := T.labels
  law := fun O a => T.law (Cut.fiberObservation (physicalFloorTagAt T.system power) true O) a
  aperture := T.aperture

def HasPhysicalFloorAt (T : ScoreTest) (power : ℝ) : Prop :=
  ∀ O, T.system.ε ^ (power) * (∑ i, ‖T.system.co i‖ ^ 2) ≤ T.system.mass O

def HasOutputFloorAt (T : ScoreTest) (power : ℝ) : Prop :=
  ∀ O j, 0 < T.law O j →
    T.system.ε ^ power * (∑ i, ‖T.system.co i‖ ^ 2) ≤ T.system.mass O

private theorem law_zero_outside_physicalFloorAt {T : ScoreTest} {B : ClassBounds} {γ power : ℝ}
    (hT : T.Valid B γ) (hfloor : T.HasOutputFloorAt power) :
    ∀ O, O ∉ Set.range (Cut.fiberObservation (physicalFloorTagAt T.system power) true) →
      ∀ a, T.law O a = 0 := by
  classical
  intro O hO a
  by_contra hn
  have hpos : 0 < T.law O a := lt_of_le_of_ne (hT.2.2.1 O a) (Ne.symm hn)
  apply hO
  apply (Cut.mem_range_fiberObservation_iff _ _ _).mpr
  simpa only [physicalFloorTagAt, decide_eq_true_eq] using hfloor O a hpos

theorem valid_restrictPhysicalFloorAt {T : ScoreTest} {B : ClassBounds} {γ power : ℝ}
    (hT : T.Valid B γ) (hfloor : T.HasOutputFloorAt power) :
    (T.restrictPhysicalFloorAt power).Valid B γ := by
  refine ⟨Cut.PacketSystem.fiberSystem_inClass hT.1 _ _, hT.2.1, ?_⟩
  exact Cut.PacketSystem.restrictObservations_endpointLaw
    (Cut.fiberObservation (physicalFloorTagAt T.system power) true)
    (Cut.fiberObservation_injective _ _) T.law T.aperture hT.2.2
    (law_zero_outside_physicalFloorAt hT hfloor)

theorem score_restrictPhysicalFloorAt {T : ScoreTest} {B : ClassBounds} {γ power : ℝ}
    (hT : T.Valid B γ) (hfloor : T.HasOutputFloorAt power) :
    (T.restrictPhysicalFloorAt power).score γ = T.score γ :=
  Cut.PacketSystem.restrictObservations_score T.system
    (Cut.fiberObservation (physicalFloorTagAt T.system power) true)
    (Cut.fiberObservation_injective _ _) T.law T.aperture γ
    (law_zero_outside_physicalFloorAt hT hfloor)

theorem deficit_restrictPhysicalFloorAt {T : ScoreTest} {B : ClassBounds} {γ β power : ℝ}
    (hT : T.Valid B γ) (hfloor : T.HasOutputFloorAt power) :
    (T.restrictPhysicalFloorAt power).deficit γ β = T.deficit γ β := by
  change T.rootBound + β * T.system.t - (T.restrictPhysicalFloorAt power).score γ / T.system.ℓ =
    T.rootBound + β * T.system.t - T.score γ / T.system.ℓ
  rw [score_restrictPhysicalFloorAt hT hfloor]

theorem hasPhysicalFloor_restrictPhysicalFloorAt (T : ScoreTest) (power : ℝ) :
    (T.restrictPhysicalFloorAt power).HasPhysicalFloorAt power := by
  intro O
  change T.system.ε ^ (power) * (∑ i, ‖T.system.co i‖ ^ 2) ≤
    T.system.mass (Cut.fiberObservation (physicalFloorTagAt T.system power) true O)
  simpa only [physicalFloorTagAt, decide_eq_true_eq] using
    Cut.fiberObservation_tag (physicalFloorTagAt T.system power) true O

theorem sameInput_restrictPhysicalFloorAt (T : ScoreTest) (power : ℝ) :
    PacketSystem.SameInput T.system (T.restrictPhysicalFloorAt power).system :=
  ⟨T.system.t, (T.restrictPhysicalFloorAt power).system.m,
    (T.restrictPhysicalFloorAt power).system.c, (T.restrictPhysicalFloorAt power).system.W,
    (T.restrictPhysicalFloorAt power).system.Y, (T.restrictPhysicalFloorAt power).system.ψ,
    (T.restrictPhysicalFloorAt power).system.scol, rfl⟩

/-- The row restriction preserves every event on the retained
physical observations and all original aperture labels. -/
theorem eventProb_restrictPhysicalFloorAt {T : ScoreTest} {B : ClassBounds} {γ power : ℝ}
    (hT : T.Valid B γ) (hfloor : T.HasOutputFloorAt power)
    (event : Fin T.system.m → Fin T.labels → Prop) [hdecision : ∀ O a, Decidable (event O a)] :
    @ScoreTest.eventProb (T.restrictPhysicalFloorAt power) (fun O a =>
      event (Cut.fiberObservation (physicalFloorTagAt T.system power) true O) a)
        (fun O a => hdecision (Cut.fiberObservation (physicalFloorTagAt T.system power) true O) a) =
      @ScoreTest.eventProb T event hdecision := by
  classical
  unfold eventProb
  change (∑ O, ∑ a, if event (Cut.fiberObservation (physicalFloorTagAt T.system power) true O) a
    then T.law (Cut.fiberObservation (physicalFloorTagAt T.system power) true O) a else 0) = _
  refine Cut.sum_comp_of_supported_injection
    (Cut.fiberObservation (physicalFloorTagAt T.system power) true)
    (Cut.fiberObservation_injective _ _)
    (fun O => ∑ a, if event O a then T.law O a else 0) ?_
  intro O hO
  apply Finset.sum_eq_zero
  intro a _
  rw [law_zero_outside_physicalFloorAt hT hfloor O hO a]
  simp

end ScoreTest

namespace ExtendedLaw

variable {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]

theorem exists_restrictPhysicalFloorAt (x : ExtendedLaw S D Ω) (power : ℝ)
    (hfloor : ∀ ω, 0 < x.probability ω →
      S.ε ^ power * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass (x.site ω)) :
    ∃ y : ExtendedLaw (Cut.PacketSystem.fiberSystem S (physicalFloorTagAt S power) true) D Ω,
      y.probability = x.probability ∧ y.label = x.label ∧
      (∀ ω, 0 < x.probability ω →
        Cut.fiberObservation (physicalFloorTagAt S power) true (y.site ω) = x.site ω) ∧
      y.physicalTable = fun O a => x.physicalTable
        (Cut.fiberObservation (physicalFloorTagAt S power) true O) a := by
  classical
  apply x.exists_restrictObservations _ (Cut.fiberObservation_injective _ _)
  intro ω hω
  apply (Cut.mem_range_fiberObservation_iff _ _ _).mpr
  simpa only [physicalFloorTagAt, decide_eq_true_eq] using hfloor ω hω

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
