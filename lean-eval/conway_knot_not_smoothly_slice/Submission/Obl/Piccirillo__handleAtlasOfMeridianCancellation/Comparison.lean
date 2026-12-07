import Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation.Charts
import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Polar
import Submission.Lib.KirbyMarking

namespace Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation

open Set Function LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.MarkedHandles
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open scoped ContDiff

abbrev Handle := Lib.KnotTrace.Plane × Lib.KnotTrace.Plane
abbrev Tube := Handle → R3

theorem attach_mem_image (t : Tube) {p : Handle} (hp : p ∈ overlap) :
    (attach t p).1 ∈ tubeImage t := by
  exact ⟨(direction p.1,p.2), ⟨direction_mem (zero_lt_one.trans hp.2), hp.1.2.le.trans (by norm_num)⟩, rfl⟩

theorem attach_mem_carved {t : Tube} (h : Disjoint (tubeImage t) redCircle) :
    MapsTo (attach t) overlap carved := by
  intro p hp
  have h₁ : 1 < radius p.1 := hp.2
  have h₂ : radius p.1 < 2 := hp.1.1
  refine ⟨(by change 1 - radius p.1 < 0; linarith), ?_⟩
  rintro (hr | hd)
  · exact Set.disjoint_left.mp h (attach_mem_image _ hp) hr.1
  · have eq : 1 - radius p.1 = -2 := hd.2
    linarith

/-- The two tube neighborhoods have room to attach the handles in the carved domain. -/
structure MarkedTubes (J : Bool → Knot) (t : Bool → Tube) : Prop where
  framing : ∀ i, IsZeroFraming (J i) (t i)
  disjoint : Disjoint (tubeImage (t false)) (tubeImage (t true))
  red : ∀ i, Disjoint (tubeImage (t i)) redCircle

/-- A zero-trace with the survivor's tube specified. -/
structure TwoCharts (s : Tube) (T : Set TraceSpace) where
  base : FourSpace → TraceSpace
  handle : Handle → TraceSpace
  base_chart : Chart zeroHandle T base
  handle_chart : Chart twoHandle T handle
  cover : T = base '' zeroHandle ∪ handle '' twoHandle
  meet : ∀ a ∈ zeroHandle, ∀ p ∈ twoHandle, base a = handle p ↔ p ∈ overlap ∧ a = attach s p

/-- A marked atlas with both tubes specified. -/
structure ThreeCharts (t : Bool → Tube) (T : Set TraceSpace) where
  base : FourSpace → TraceSpace
  handle : Bool → Handle → TraceSpace
  base_chart : Chart carved T base
  handle_chart : ∀ i, Chart twoHandle T (handle i)
  cover : T = base '' carved ∪ (handle false '' twoHandle ∪ handle true '' twoHandle)
  separate : Disjoint (handle false '' twoHandle) (handle true '' twoHandle)
  meet : ∀ i a, a ∈ carved → ∀ p ∈ twoHandle, base a = handle i p ↔ p ∈ overlap ∧ a = attach (t i) p

private theorem open_zero : IsOpen zeroHandle := isOpen_lt continuous_snd continuous_const

private theorem open_two : IsOpen twoHandle :=
  (isOpen_lt (radius_cont.comp continuous_fst) continuous_const).inter
    (isOpen_lt (radius_cont.comp continuous_snd) continuous_const)

theorem open_carved : IsOpen carved := by
  have cf : Continuous floorPoint := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    dsimp [BraidClosure.mkR3, floorPoint]
    split
    · exact continuous_fst
    · split
      · exact continuous_snd
      · exact continuous_const
  exact open_zero.sdiff (((circle_compact.image cf).isClosed.prod isClosed_Ici).union
    (((Lib.SliceHandle.disk2_compact.image cf).isClosed).prod isClosed_singleton))

theorem trace_iff {J : Knot} {T : Set TraceSpace} :
    IsZeroTrace J T ↔ ∃ s, IsZeroFraming J s ∧ Nonempty (TwoCharts s T) := by
  constructor
  · rintro ⟨s,b,h,fr,bc,hc,cov,bo,ho,m⟩
    exact ⟨s,fr,⟨⟨b,h,
      .of_trace open_zero bc (mapsTo_iff_image_subset.mpr (cov ▸ subset_union_left)) bo,
      .of_trace open_two hc (mapsTo_iff_image_subset.mpr (cov ▸ subset_union_right)) ho,
      cov,m⟩⟩⟩
  · rintro ⟨s,fr,⟨c⟩⟩
    exact ⟨s,c.base,c.handle,fr,c.base_chart.trace,c.handle_chart.trace,c.cover,
      c.base_chart.image_open,c.handle_chart.image_open,c.meet⟩

theorem atlas_iff {J : Bool → Knot} {T : Set TraceSpace} :
    HandleAtlas J T ↔ ∃ t, MarkedTubes J t ∧ Nonempty (ThreeCharts t T) := by
  constructor
  · rintro ⟨t,b,h,fr,dis,red,bc,hc,cov,bo,ho,sep,me⟩
    have sub (i : Bool) : h i '' twoHandle ⊆ T := by
      rw [cov]
      cases i
      · exact subset_union_left.trans subset_union_right
      · exact subset_union_right.trans subset_union_right
    exact ⟨t,⟨fr,dis,red⟩,⟨⟨b,h,
      .of_trace open_carved bc (mapsTo_iff_image_subset.mpr (cov ▸ subset_union_left)) bo,
      fun i => .of_trace open_two (hc i) (mapsTo_iff_image_subset.mpr (sub i)) (ho i),
      cov,sep,fun i => (me i).2⟩⟩⟩
  · rintro ⟨t,ht,⟨c⟩⟩
    exact ⟨t,c.base,c.handle,ht.framing,ht.disjoint,ht.red,c.base_chart.trace,
      fun i => (c.handle_chart i).trace,c.cover,c.base_chart.image_open,
      fun i => (c.handle_chart i).image_open,c.separate,
      fun i => ⟨attach_mem_carved (ht.red i), c.meet i⟩⟩

/-- Coordinates for a cancelling pair inside the ordinary open zero-handle.
The surviving attaching collar is carried to a specified ordinary collar. -/
structure CancellationCharts (t : Bool → Tube) (s : Tube) where
  base : OpenPartialHomeomorph FourSpace FourSpace
  killed : OpenPartialHomeomorph Handle FourSpace
  base_source : base.source = carved
  killed_source : killed.source = twoHandle
  cover : zeroHandle = base.target ∪ killed.target
  base_smooth : SmoothChart base
  killed_smooth : SmoothChart killed
  meet : ∀ a ∈ carved, ∀ p ∈ twoHandle, base a = killed p ↔ p ∈ overlap ∧ a = attach (t false) p
  collar : ∀ p ∈ overlap, base (attach (t true) p) = attach s p

namespace CancellationCharts

variable {J : Bool → Knot} {t : Bool → Tube} {s : Tube}
variable (M : CancellationCharts t s) (ht : MarkedTubes J t)

theorem base_chart : Chart carved zeroHandle M.base :=
  M.base_source ▸ M.base_smooth.chart (M.cover ▸ subset_union_left)

theorem killed_chart : Chart twoHandle zeroHandle M.killed :=
  M.killed_source ▸ M.killed_smooth.chart (M.cover ▸ subset_union_right)

include M ht

theorem avoids_survivor {x p : Handle} (hx : x ∈ twoHandle) (hp : p ∈ overlap) :
    M.killed x ≠ attach s p := by
  intro eq
  have hc := attach_mem_carved (ht.red true) hp
  have he := (M.meet _ hc x hx).mp ((M.collar p hp).trans eq.symm)
  exact Set.disjoint_left.mp ht.disjoint (attach_mem_image _ he.1)
    ((congrArg Prod.fst he.2) ▸ attach_mem_image (t true) hp)

/-- Cancel the killed chart in any marked atlas by gluing its union with the carved chart. -/
theorem cancel {T : Set TraceSpace} (c : ThreeCharts t T) : Nonempty (TwoCharts s T) := by
  obtain ⟨b,bc,hb,hk⟩ := glue_charts M.base M.killed M.base_smooth M.killed_smooth M.cover
    (M.base_source.symm ▸ c.base_chart) (M.killed_source.symm ▸ c.handle_chart false) (by
      rw [M.base_source, M.killed_source]
      intro a ha p hp
      exact (c.meet false a ha p hp).trans (M.meet a ha p hp).symm)
  rw [M.base_source] at hb
  rw [M.killed_source] at hk
  have cov : zeroHandle = M.base '' carved ∪ M.killed '' twoHandle := by
    rw [← M.base_source, ← M.killed_source, M.base.image_source_eq_target,
      M.killed.image_source_eq_target, M.cover]
  refine ⟨⟨b,c.handle true,bc,c.handle_chart true,?_,?_⟩⟩
  · rw [cov, image_union, ← image_comp, ← image_comp, hb.image_eq, hk.image_eq, union_assoc]
    exact c.cover
  · intro x hx p hp
    constructor
    · intro eq
      rcases (show x ∈ M.base '' carved ∪ M.killed '' twoHandle from cov ▸ hx) with
        ⟨a,ha,rfl⟩ | ⟨q,hq,rfl⟩
      · obtain ⟨hpo,rfl⟩ := (c.meet true a ha p hp).mp ((hb ha).symm.trans eq)
        exact ⟨hpo, M.collar p hpo⟩
      · exact (Set.disjoint_left.mp c.separate (mem_image_of_mem _ hq)
          ⟨p,hp,eq.symm.trans (hk hq)⟩).elim
    · rintro ⟨hpo,rfl⟩
      rw [← M.collar p hpo]
      have ha := attach_mem_carved (ht.red true) hpo
      exact (hb ha).trans ((c.meet true _ ha p hp).mpr ⟨hpo,rfl⟩)

/-- Expand any two-chart trace on its exact image by subdividing its base chart. -/
theorem expand {T : Set TraceSpace} (c : TwoCharts s T) : Nonempty (ThreeCharts t T) := by
  let b := c.base ∘ M.base
  let k := c.base ∘ M.killed
  let h (i : Bool) := if i then c.handle else k
  have mb := M.base_chart.maps
  have mk := M.killed_chart.maps
  have hc (i : Bool) : Chart twoHandle T (h i) := by
    cases i
    · exact c.base_chart.comp M.killed_chart
    · exact c.handle_chart
  refine ⟨⟨b,h,c.base_chart.comp M.base_chart,hc,?_,?_,?_⟩⟩
  · change T = (c.base ∘ M.base) '' carved ∪ ((c.base ∘ M.killed) '' twoHandle ∪ _)
    rw [← union_assoc, image_comp, image_comp, ← image_union, ← M.base_source,
      ← M.killed_source, M.base.image_source_eq_target, M.killed.image_source_eq_target, ← M.cover]
    rw [M.killed_source]
    exact c.cover
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨p,hp,eq⟩
    obtain ⟨hpo,he⟩ := (c.meet _ (mk hx) p hp).mp eq.symm
    exact M.avoids_survivor ht hx hpo he
  · intro i a ha p hp
    cases i
    · change c.base (M.base a) = c.base (M.killed p) ↔ _
      rw [c.base_chart.injOn.eq_iff (mb ha) (mk hp)]
      exact M.meet a ha p hp
    · change c.base (M.base a) = c.handle p ↔ _
      rw [c.meet _ (mb ha) p hp]
      refine and_congr_right fun hpo => ?_
      rw [← M.collar p hpo]
      exact M.base_chart.injOn.eq_iff ha (attach_mem_carved (ht.red true) hpo)

end CancellationCharts

/-- It suffices to construct relative cancellation coordinates for marked tubes in the
forward direction and for each ordinary survivor tube in the reverse direction. -/
theorem atlas_iff_trace_of_charts {J : Bool → Knot}
    (forward : ∀ t, MarkedTubes J t → ∃ s, IsZeroFraming (J true) s ∧ Nonempty (CancellationCharts t s))
    (reverse : ∀ s, IsZeroFraming (J true) s → ∃ t, MarkedTubes J t ∧ Nonempty (CancellationCharts t s))
    (T : Set TraceSpace) : HandleAtlas J T ↔ IsZeroTrace (J true) T := by
  rw [trace_iff, atlas_iff]
  constructor
  · rintro ⟨t,ht,⟨c⟩⟩
    obtain ⟨s,hs,⟨M⟩⟩ := forward t ht
    exact ⟨s,hs,M.cancel ht c⟩
  · rintro ⟨s,hs,⟨c⟩⟩
    obtain ⟨t,ht,⟨M⟩⟩ := reverse s hs
    exact ⟨t,ht,M.expand ht c⟩

end Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation
