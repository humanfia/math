import Submission.MorseAtlasAssembly
import Submission.MorseEventSchedule
import Submission.MorseGlobalValueSeparation

/-!
# A Morse schedule which remembers the installed finite critical index

`MorseAtlas.toMorsePosition` is intentionally choice based: it first turns the
critical locus into a finite set and then chooses one local model at every
center.  For the installed generic atlas this forgets which finite critical
index supplied the model.  The chronological event constructors need precisely
that identification in order to reuse the already proved minimum, saddle, and
maximum geometry.

This file builds the same `MorsePosition` directly from the finite generic
critical set.  Its model field is the installed event itself (transported only
along the equality between its installed center and the selected center).  It
then exposes, at every chronological event time, the original critical index
and the exact model equation.
-/

noncomputable section

open Set

namespace Submission

variable {n : ℕ}

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E'" => EuclideanSpace ℝ (Fin (n + 2))

namespace MorseAtlasAssemblyContract

variable {ι : Type*} [Fintype ι] {A : FiniteIFTChartFamily ι}
  {G : GenericFiniteIFTAtlas A}

private theorem eventIndex_transport {C : FramedLevelCobordism n}
    {v w : E'} (h : v = w) (M : StandardMorseEventAt C v) :
    (h ▸ M).index = M.index := by
  subst w
  rfl

/-- The original finite generic critical index which installed a given center. -/
def criticalIndexAtCenter (D : MorseAtlasAssemblyContract (n := n) G)
    {v : E'} (hv : v ∈ G.criticalPoints.image D.center) :
    {p : Σ _ : ι, E₂ // p ∈ G.criticalPoints} :=
  ⟨(Finset.mem_image.mp hv).choose,
    (Finset.mem_image.mp hv).choose_spec.1⟩

theorem center_criticalIndexAtCenter
    (D : MorseAtlasAssemblyContract (n := n) G)
    {v : E'} (hv : v ∈ G.criticalPoints.image D.center) :
    D.center (D.criticalIndexAtCenter hv) = v :=
  (Finset.mem_image.mp hv).choose_spec.2

/-- The installed event at a center, without passing through a `Nonempty.some`. -/
def installedEventAtCenter
    (D : MorseAtlasAssemblyContract (n := n) G)
    {v : E'} (hv : v ∈ G.criticalPoints.image D.center) :
    StandardMorseEventAt D.output v := by
  let p := D.criticalIndexAtCenter hv
  exact D.center_criticalIndexAtCenter hv ▸ D.event p p.property

/-- A finite Morse position whose centers and event models retain their finite
generic critical indices definitionally. -/
def toIndexedMorsePosition
    (D : MorseAtlasAssemblyContract (n := n) G) :
    MorsePosition D.output where
  centers := G.criticalPoints.image D.center
  centers_exact := by
    simpa only [Finset.coe_image] using D.centers_exact
  model := fun _ hv => D.installedEventAtCenter hv
  distinct_times := D.toMorsePosition_distinct_times

@[simp] theorem toIndexedMorsePosition_centers
    (D : MorseAtlasAssemblyContract (n := n) G) :
    D.toIndexedMorsePosition.centers = G.criticalPoints.image D.center := rfl

theorem toIndexedMorsePosition_centers_exact
    (D : MorseAtlasAssemblyContract (n := n) G) :
    (D.toIndexedMorsePosition.centers : Set E') =
      coreCriticalPoints D.output :=
  D.toIndexedMorsePosition.centers_exact

/-- The finite generic critical index underlying a chronological event. -/
def eventCriticalIndex
    (D : MorseAtlasAssemblyContract (n := n) G)
    (t : ℝ) (ht : t ∈ D.toIndexedMorsePosition.eventTimes) :
    {p : Σ _ : ι, E₂ // p ∈ G.criticalPoints} :=
  D.criticalIndexAtCenter
    (D.toIndexedMorsePosition.eventCenter_mem t ht)

/-- The installed center of the recovered finite index is exactly the center
selected by the chronological schedule. -/
theorem center_eventCriticalIndex
    (D : MorseAtlasAssemblyContract (n := n) G)
    (t : ℝ) (ht : t ∈ D.toIndexedMorsePosition.eventTimes) :
    D.center (D.eventCriticalIndex t ht) =
      D.toIndexedMorsePosition.eventCenter t ht :=
  D.center_criticalIndexAtCenter _

/-- The recovered critical index has precisely the chronological event time. -/
theorem eventCriticalIndex_time
    (D : MorseAtlasAssemblyContract (n := n) G)
    (t : ℝ) (ht : t ∈ D.toIndexedMorsePosition.eventTimes) :
    G.localSeparatedTime (D.eventCriticalIndex t ht)
        (D.eventCriticalIndex t ht).1.2 = t := by
  rw [← D.center_time (D.eventCriticalIndex t ht)
    (D.eventCriticalIndex t ht).property,
    D.center_eventCriticalIndex t ht,
    D.toIndexedMorsePosition.eventCenter_time t ht]

/-- Exact chronological model equation: the scheduled chart is the installed
chart at the recovered finite critical index, with only its center equality
transported. -/
theorem eventModel_eq_installedEvent
    (D : MorseAtlasAssemblyContract (n := n) G)
    (t : ℝ) (ht : t ∈ D.toIndexedMorsePosition.eventTimes) :
    D.toIndexedMorsePosition.eventModel t ht =
      D.center_eventCriticalIndex t ht ▸
        D.event (D.eventCriticalIndex t ht)
          (D.eventCriticalIndex t ht).property := by
  rfl

/-- In particular, chronological scheduling preserves the installed Morse
index rather than choosing a potentially unrelated local model. -/
theorem eventModel_index_eq_installed
    (D : MorseAtlasAssemblyContract (n := n) G)
    (t : ℝ) (ht : t ∈ D.toIndexedMorsePosition.eventTimes) :
    (D.toIndexedMorsePosition.eventModel t ht).index =
      (D.event (D.eventCriticalIndex t ht)
        (D.eventCriticalIndex t ht).property).index := by
  rw [D.eventModel_eq_installedEvent t ht]
  exact eventIndex_transport _ _

/-- The finite index above is propositionally canonical: any installed
critical index with the same separated event time is equal to it. -/
theorem subtype_eq_eventCriticalIndex_of_time
    (D : MorseAtlasAssemblyContract (n := n) G)
    (t : ℝ) (ht : t ∈ D.toIndexedMorsePosition.eventTimes)
    (p : Σ _ : ι, E₂) (hp : p ∈ G.criticalPoints)
    (hpt : G.localSeparatedTime p p.2 = t) :
    (⟨p, hp⟩ : {q : Σ _ : ι, E₂ // q ∈ G.criticalPoints}) =
      D.eventCriticalIndex t ht := by
  apply Subtype.ext
  apply G.localCriticalValues_injective hp
    (D.eventCriticalIndex t ht).property
  change G.localSeparatedTime p p.2 =
    G.localSeparatedTime (D.eventCriticalIndex t ht)
      (D.eventCriticalIndex t ht).1.2
  exact hpt.trans (D.eventCriticalIndex_time t ht).symm

end MorseAtlasAssemblyContract

/-! ## The production shared-cutoff and value-separation route -/

namespace FiniteIFTSurfaceCover.SharedCutoffMorseData
namespace StableCriticalValueShiftData

variable {C : FramedLevelCobordism n} {I : Type*} [Fintype I]
variable {B : FiniteIFTSurfaceCover C I}
variable {K U : Set (EuclideanSpace ℝ (Fin (n + 2)))}
  {χ : SmoothCutoff K U}
variable {R : B.SharedCutoffMorseData χ}

private theorem transportedEventIndex {D : FramedLevelCobordism n}
    {v w : E'} (h : v = w) (M : StandardMorseEventAt D v) :
    (h ▸ M).index = M.index := by
  subst w
  rfl

/-- The duplicate-free global critical event which installed a value-separated
center. -/
def globalEventAtCenter (S : StableCriticalValueShiftData R)
    {v : E'}
    (hv : v ∈ Finset.univ.image
      S.toCriticalValueShiftData.shiftedCenter) :
    GlobalCriticalEvent R :=
  (Finset.mem_image.mp hv).choose

theorem shiftedCenter_globalEventAtCenter
    (S : StableCriticalValueShiftData R)
    {v : E'}
    (hv : v ∈ Finset.univ.image
      S.toCriticalValueShiftData.shiftedCenter) :
    S.toCriticalValueShiftData.shiftedCenter
        (S.globalEventAtCenter hv) = v :=
  (Finset.mem_image.mp hv).choose_spec.2

/-- The transported production event at a selected shifted center, without
passing through the choice-based `MorseAtlas.localModel`. -/
def installedEventAtShiftedCenter
    (S : StableCriticalValueShiftData R)
    {v : E'}
    (hv : v ∈ Finset.univ.image
      S.toCriticalValueShiftData.shiftedCenter) :
    StandardMorseEventAt S.toCriticalValueShiftData.output v := by
  let e := S.globalEventAtCenter hv
  exact S.shiftedCenter_globalEventAtCenter hv ▸
    S.toCriticalValueShiftData.transportedStandardMorseEvent e

/-- The production Morse position, enumerated by the actual duplicate-free
global critical events and storing their transported models exactly. -/
def toIndexedMorsePosition (S : StableCriticalValueShiftData R) :
    MorsePosition S.toCriticalValueShiftData.output where
  centers := Finset.univ.image S.toCriticalValueShiftData.shiftedCenter
  centers_exact := by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      S.range_shiftedCenter_eq_coreCriticalPoints
  model := fun _ hv => S.installedEventAtShiftedCenter hv
  distinct_times := S.toMorseAtlas.distinct_times

@[simp] theorem toIndexedMorsePosition_centers
    (S : StableCriticalValueShiftData R) :
    S.toIndexedMorsePosition.centers =
      Finset.univ.image S.toCriticalValueShiftData.shiftedCenter := rfl

theorem toIndexedMorsePosition_centers_exact
    (S : StableCriticalValueShiftData R) :
    (S.toIndexedMorsePosition.centers : Set E') =
      coreCriticalPoints S.toCriticalValueShiftData.output :=
  S.toIndexedMorsePosition.centers_exact

/-- The actual duplicate-free global event underlying a chronological time. -/
def chronologicalGlobalEvent
    (S : StableCriticalValueShiftData R)
    (t : ℝ) (ht : t ∈ S.toIndexedMorsePosition.eventTimes) :
    GlobalCriticalEvent R :=
  S.globalEventAtCenter (S.toIndexedMorsePosition.eventCenter_mem t ht)

theorem shiftedCenter_chronologicalGlobalEvent
    (S : StableCriticalValueShiftData R)
    (t : ℝ) (ht : t ∈ S.toIndexedMorsePosition.eventTimes) :
    S.toCriticalValueShiftData.shiftedCenter
        (S.chronologicalGlobalEvent t ht) =
      S.toIndexedMorsePosition.eventCenter t ht :=
  S.shiftedCenter_globalEventAtCenter _

theorem chronologicalGlobalEvent_time
    (S : StableCriticalValueShiftData R)
    (t : ℝ) (ht : t ∈ S.toIndexedMorsePosition.eventTimes) :
    tcoord (S.toCriticalValueShiftData.shiftedCenter
      (S.chronologicalGlobalEvent t ht)) = t := by
  rw [S.shiftedCenter_chronologicalGlobalEvent t ht,
    S.toIndexedMorsePosition.eventCenter_time t ht]

/-- Exact production model equation at a chronological time. -/
theorem eventModel_eq_transportedStandardMorseEvent
    (S : StableCriticalValueShiftData R)
    (t : ℝ) (ht : t ∈ S.toIndexedMorsePosition.eventTimes) :
    S.toIndexedMorsePosition.eventModel t ht =
      S.shiftedCenter_chronologicalGlobalEvent t ht ▸
        S.toCriticalValueShiftData.transportedStandardMorseEvent
          (S.chronologicalGlobalEvent t ht) := by
  rfl

/-- Hence the chronological model has exactly the Morse index of the original
owner model transported through the value-separation diffeomorphism. -/
theorem eventModel_index_eq_ownerModel
    (S : StableCriticalValueShiftData R)
    (t : ℝ) (ht : t ∈ S.toIndexedMorsePosition.eventTimes) :
    (S.toIndexedMorsePosition.eventModel t ht).index =
      (S.toCriticalValueShiftData.ownerModel
        (S.chronologicalGlobalEvent t ht)).index := by
  rw [S.eventModel_eq_transportedStandardMorseEvent t ht]
  exact transportedEventIndex _ _

/-- The chronological global event is canonical, since shifted event times
are injective. -/
theorem eq_chronologicalGlobalEvent_of_time
    (S : StableCriticalValueShiftData R)
    (t : ℝ) (ht : t ∈ S.toIndexedMorsePosition.eventTimes)
    (e : GlobalCriticalEvent R)
    (het : tcoord (S.toCriticalValueShiftData.shiftedCenter e) = t) :
    e = S.chronologicalGlobalEvent t ht := by
  apply S.toCriticalValueShiftData.shiftedCenter_time_injective
  change tcoord (S.toCriticalValueShiftData.shiftedCenter e) =
    tcoord (S.toCriticalValueShiftData.shiftedCenter
      (S.chronologicalGlobalEvent t ht))
  exact het.trans (S.chronologicalGlobalEvent_time t ht).symm

end StableCriticalValueShiftData
end FiniteIFTSurfaceCover.SharedCutoffMorseData

end Submission
