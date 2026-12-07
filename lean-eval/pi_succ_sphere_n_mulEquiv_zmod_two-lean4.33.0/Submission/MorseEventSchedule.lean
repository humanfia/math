import Mathlib
import Submission.MorsePosition
import Submission.RegularSlabEndpointDelta

/-!
# Extracting the finite chronological Morse-event schedule

`MorsePosition` already contains every exact local Morse chart.  This file
provides the time-indexed API needed by the global delta argument: all critical
times occur in the compact middle slab, an event time selects one unique center
and its existing standard chart, and avoiding the finite event set is exactly
the regular-slab condition.
-/

noncomputable section

open Set

namespace Submission

variable {n : ℕ}

/-! ## The middle critical locus is the whole critical locus -/

/-- Collar regularity forces every time-critical point into the compact middle
slab. -/
theorem FramedLevelCobordism.timeCritical_subset_coreCriticalPoints
    (C : FramedLevelCobordism n) :
    timeCritical C.G ⊆ coreCriticalPoints C := by
  intro v hv
  have hlower : (1 / 4 : ℝ) < tcoord v := by
    by_contra h
    exact hv.2 ((C.sliceRegular_of_le_quarter (le_of_not_gt h)) v hv.1 rfl)
  have hupper : tcoord v < (3 / 4 : ℝ) := by
    by_contra h
    exact hv.2
      ((C.sliceRegular_of_three_quarter_le (le_of_not_gt h)) v hv.1 rfl)
  exact ⟨hv, hlower.le, hupper.le⟩

theorem FramedLevelCobordism.timeCritical_eq_coreCriticalPoints
    (C : FramedLevelCobordism n) :
    timeCritical C.G = coreCriticalPoints C := by
  apply Set.Subset.antisymm C.timeCritical_subset_coreCriticalPoints
  exact fun _ hv => hv.1

theorem FramedLevelCobordism.criticalTimes_eq_coreCriticalTimes
    (C : FramedLevelCobordism n) :
    criticalTimes C.G = coreCriticalTimes C := by
  rw [criticalTimes, coreCriticalTimes, C.timeCritical_eq_coreCriticalPoints]

namespace MorsePosition

variable {C : FramedLevelCobordism n}

/-! ## Regular times and cells -/

/-- The finite event set lists all critical times, not only the critical times
inside a separately specified middle interval. -/
theorem sliceRegular_iff_not_mem_eventTimes (P : MorsePosition C) (t : ℝ) :
    sliceRegular C.G t ↔ t ∉ P.eventTimes := by
  rw [sliceRegular_iff_notMem_criticalTimes,
    C.criticalTimes_eq_coreCriticalTimes, ← P.coe_eventTimes]
  rfl

/-- An arbitrary closed interval is regular exactly when it avoids the finite
event set.  The collar theorem removes the former `1/4` and `3/4` side
conditions. -/
theorem regularSlab_iff_avoid_eventTimes (P : MorsePosition C) (a b : ℝ) :
    regularSlab C.G a b ↔
      ∀ t ∈ P.eventTimes, t ∉ Icc a b := by
  constructor
  · intro hreg t htEvent htIcc
    exact hreg t htIcc (by
      rw [C.criticalTimes_eq_coreCriticalTimes, ← P.coe_eventTimes]
      exact htEvent)
  · intro havoid t htIcc htCritical
    have htEvent : t ∈ P.eventTimes := by
      rw [P.mem_eventTimes_iff]
      rw [← C.criticalTimes_eq_coreCriticalTimes]
      exact htCritical
    exact havoid t htEvent htIcc

/-- Set-theoretic form of `regularSlab_iff_avoid_eventTimes`. -/
theorem regularSlab_iff_disjoint_eventTimes (P : MorsePosition C) (a b : ℝ) :
    regularSlab C.G a b ↔
      Disjoint (Icc a b) (P.eventTimes : Set ℝ) := by
  rw [P.regularSlab_iff_avoid_eventTimes]
  constructor
  · intro h
    rw [Set.disjoint_left]
    exact fun t htIcc htEvent => h t htEvent htIcc
  · intro h t htEvent htIcc
    exact Set.disjoint_left.1 h htIcc htEvent

/-! ## A local model indexed by event time -/

/-- The center selected by an event time.  Injectivity of critical values makes
this choice canonical propositionally. -/
def eventCenter (P : MorsePosition C) (t : ℝ) (ht : t ∈ P.eventTimes) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  (Finset.mem_image.mp ht).choose

theorem eventCenter_mem (P : MorsePosition C) (t : ℝ)
    (ht : t ∈ P.eventTimes) : P.eventCenter t ht ∈ P.centers :=
  (Finset.mem_image.mp ht).choose_spec.1

theorem eventCenter_time (P : MorsePosition C) (t : ℝ)
    (ht : t ∈ P.eventTimes) : tcoord (P.eventCenter t ht) = t :=
  (Finset.mem_image.mp ht).choose_spec.2

theorem eventCenter_mem_coreCriticalPoints (P : MorsePosition C) (t : ℝ)
    (ht : t ∈ P.eventTimes) :
    P.eventCenter t ht ∈ coreCriticalPoints C := by
  rw [← P.centers_exact]
  exact P.eventCenter_mem t ht

/-- There is only one critical center over a listed event time. -/
theorem eq_eventCenter_of_mem_of_time (P : MorsePosition C) (t : ℝ)
    (ht : t ∈ P.eventTimes) {v : EuclideanSpace ℝ (Fin (n + 2))}
    (hv : v ∈ P.centers) (hvt : tcoord v = t) :
    v = P.eventCenter t ht := by
  apply P.distinct_times
  · rw [← P.centers_exact]
    exact hv
  · exact P.eventCenter_mem_coreCriticalPoints t ht
  · rw [hvt, P.eventCenter_time t ht]

/-- The exact standard Morse chart already stored in `MorsePosition`, exposed
chronologically rather than by an ambient center. -/
def eventModel (P : MorsePosition C) (t : ℝ) (ht : t ∈ P.eventTimes) :
    StandardMorseEventAt C (P.eventCenter t ht) :=
  P.model (P.eventCenter t ht) (P.eventCenter_mem t ht)

theorem eventModel_center_time (P : MorsePosition C) (t : ℝ)
    (ht : t ∈ P.eventTimes) :
    tcoord ((P.eventModel t ht).param 0) = t := by
  rw [(P.eventModel t ht).param_zero, P.eventCenter_time t ht]

/-! ## Empty schedule base case -/

theorem eventTimes_eq_empty_iff_coreCriticalPoints_eq_empty
    (P : MorsePosition C) :
    P.eventTimes = ∅ ↔ coreCriticalPoints C = ∅ := by
  constructor
  · intro hEvents
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have ht : tcoord v ∈ P.eventTimes := by
      rw [P.mem_eventTimes_iff]
      exact ⟨v, hv, rfl⟩
    simpa [hEvents] using ht
  · intro hCore
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    rw [P.mem_eventTimes_iff] at ht
    obtain ⟨v, hv, -⟩ := ht
    simpa [hCore] using hv

/-- The canonical chronological enumeration is strictly increasing. -/
theorem orderedEventTimes_sortedLT (P : MorsePosition C) :
    P.orderedEventTimes.SortedLT := by
  exact Finset.sortedLT_sort P.eventTimes

end MorsePosition

namespace SignedFramedLevelCobordism

variable {X₀ X₁ : FramedLevelSet n} {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}

/-- Global Morse induction, base case stated directly as “the extracted event
schedule is empty”. -/
theorem positiveDelta_eq_of_eventTimes_eq_empty
    (C : SignedFramedLevelCobordism S₀ S₁)
    (P : MorsePosition C.cobordism) (hEvents : P.eventTimes = ∅) :
    S₀.positiveDelta = S₁.positiveDelta :=
  C.positiveDelta_eq_of_coreCriticalPoints_eq_empty
    (P.eventTimes_eq_empty_iff_coreCriticalPoints_eq_empty.mp hEvents)

end SignedFramedLevelCobordism

end Submission
