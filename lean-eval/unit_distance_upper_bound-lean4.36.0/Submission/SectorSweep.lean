import Submission.SectorGeometry

namespace Submission.SectorSweep

open scoped Classical
open Submission.CircleArcs Submission.SectorGeometry

set_option maxHeartbeats 800000

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Sweep projection identifies a fixed-sector selected arc, in its positive
orientation, with the closed interval between its endpoint projections. -/
noncomputable def sweepOrderIso
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P)
    (k : SectorIndex)
    (hleft : k.Contains (angleFrom a.1 a.2.1))
    (hright : k.Contains (angleFrom a.1 a.2.2)) :
    unitInterval ≃o
      Set.Icc (k.sweepCoord a.2.1) (k.sweepCoord a.2.2) := by
  let p := Submission.ArcPaths.arcPath P a ha
  let f : unitInterval →
      Set.Icc (k.sweepCoord a.2.1) (k.sweepCoord a.2.2) :=
    fun t =>
      ⟨k.sweepCoord (p t), by
        have hmono :=
          (sweepCoord_arcPath_strictMono
            P a ha k hleft hright).monotone
        constructor
        · simpa [p] using hmono (show (0 : unitInterval) ≤ t by simp)
        · simpa [p] using hmono
            (show t ≤ (1 : unitInterval) by exact t.2.2)⟩
  have hstrict : StrictMono f := by
    intro s t hst
    exact
      (sweepCoord_arcPath_strictMono
        P a ha k hleft hright) hst
  have hinjective : Function.Injective f :=
    hstrict.injective
  have hsurjective : Function.Surjective f := by
    intro u
    obtain ⟨t, ht, _htUnique⟩ :=
      k.existsUnique_sweepCoord_arcPath_eq
        P a ha hleft hright u.2
    refine ⟨t, ?_⟩
    exact Subtype.ext ht
  exact
    { toEquiv := Equiv.ofBijective f ⟨hinjective, hsurjective⟩
      map_rel_iff' := hstrict.le_iff_le }

@[simp]
lemma coe_sweepOrderIso_apply
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P)
    (k : SectorIndex)
    (hleft : k.Contains (angleFrom a.1 a.2.1))
    (hright : k.Contains (angleFrom a.1 a.2.2))
    (t : unitInterval) :
    ((sweepOrderIso P a ha k hleft hright t :
        Set.Icc (k.sweepCoord a.2.1) (k.sweepCoord a.2.2)) : ℝ) =
      k.sweepCoord (Submission.ArcPaths.arcPath P a ha t) :=
  rfl

/-- The arc viewed as a continuous graph over its sweep interval. -/
noncomputable def sweepGraph
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P)
    (k : SectorIndex)
    (hleft : k.Contains (angleFrom a.1 a.2.1))
    (hright : k.Contains (angleFrom a.1 a.2.2))
    (u : Set.Icc (k.sweepCoord a.2.1) (k.sweepCoord a.2.2)) :
    Plane :=
  Submission.ArcPaths.arcPath P a ha
    ((sweepOrderIso P a ha k hleft hright).symm u)

lemma continuous_sweepGraph
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P)
    (k : SectorIndex)
    (hleft : k.Contains (angleFrom a.1 a.2.1))
    (hright : k.Contains (angleFrom a.1 a.2.2)) :
    Continuous (sweepGraph P a ha k hleft hright) := by
  exact
    (Submission.ArcPaths.arcPath P a ha).continuous.comp
      (sweepOrderIso P a ha k hleft hright).symm.continuous

@[simp]
lemma sweepCoord_sweepGraph
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P)
    (k : SectorIndex)
    (hleft : k.Contains (angleFrom a.1 a.2.1))
    (hright : k.Contains (angleFrom a.1 a.2.2))
    (u : Set.Icc (k.sweepCoord a.2.1) (k.sweepCoord a.2.2)) :
    k.sweepCoord (sweepGraph P a ha k hleft hright u) = u := by
  change
    ((sweepOrderIso P a ha k hleft hright
      ((sweepOrderIso P a ha k hleft hright).symm u) :
        Set.Icc (k.sweepCoord a.2.1)
          (k.sweepCoord a.2.2)) : ℝ) = u
  exact congrArg Subtype.val
    ((sweepOrderIso P a ha k hleft hright).apply_symm_apply u)

/-- The sweep graph has the explicit positive square-root formula in sector
coordinates. -/
lemma crossCoord_sweepGraph
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P)
    (k : SectorIndex)
    (hleft : k.Contains (angleFrom a.1 a.2.1))
    (hright : k.Contains (angleFrom a.1 a.2.2))
    (u : Set.Icc (k.sweepCoord a.2.1) (k.sweepCoord a.2.2)) :
    k.crossCoord (sweepGraph P a ha k hleft hright u) =
      k.crossCoord a.1 +
        Real.sqrt (1 - (u - k.sweepCoord a.1) ^ 2) := by
  have hxCarrier :
      sweepGraph P a ha k hleft hright u ∈ arcCarrier a := by
    rw [← Submission.ArcPaths.range_arcPath P a ha]
    exact
      ⟨(sweepOrderIso P a ha k hleft hright).symm u, rfl⟩
  have hgraph :=
    k.crossCoord_sub_center_eq_sqrt hxCarrier.1
      (k.contains_angleFrom_of_mem_arcCarrier
        hleft hright hxCarrier)
  rw [sweepCoord_sweepGraph P a ha k hleft hright u] at hgraph
  linarith

lemma crossCoord_sweepGraph_eq_circleGraph
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P)
    (k : SectorIndex)
    (hleft : k.Contains (angleFrom a.1 a.2.1))
    (hright : k.Contains (angleFrom a.1 a.2.2))
    (u : Set.Icc (k.sweepCoord a.2.1) (k.sweepCoord a.2.2)) :
    k.crossCoord (sweepGraph P a ha k hleft hright u) =
      k.circleGraph a.1 u := by
  simpa [SectorIndex.circleGraph] using
    crossCoord_sweepGraph P a ha k hleft hright u

/-- Inside its sweep interval, the selected arc carrier is exactly the
zero set of its explicit sector graph equation. -/
lemma mem_arcCarrier_iff_crossCoord_eq_circleGraph
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P)
    (k : SectorIndex)
    (hleft : k.Contains (angleFrom a.1 a.2.1))
    (hright : k.Contains (angleFrom a.1 a.2.2))
    {x : Plane}
    (hxSweep :
      k.sweepCoord x ∈
        Set.Icc (k.sweepCoord a.2.1) (k.sweepCoord a.2.2)) :
    x ∈ arcCarrier a ↔
      k.crossCoord x = k.circleGraph a.1 (k.sweepCoord x) := by
  constructor
  · intro hx
    have hθ :=
      k.contains_angleFrom_of_mem_arcCarrier hleft hright hx
    have hgraph :=
      k.crossCoord_sub_center_eq_sqrt hx.1 hθ
    rw [SectorIndex.circleGraph]
    linarith
  · intro hxGraph
    let u :
        Set.Icc (k.sweepCoord a.2.1) (k.sweepCoord a.2.2) :=
      ⟨k.sweepCoord x, hxSweep⟩
    let y := sweepGraph P a ha k hleft hright u
    have hyCarrier : y ∈ arcCarrier a := by
      rw [← Submission.ArcPaths.range_arcPath P a ha]
      exact
        ⟨(sweepOrderIso P a ha k hleft hright).symm u, rfl⟩
    have hxy : x = y := by
      apply k.sweepCoord_crossCoord_injective
      apply Prod.ext
      · change k.sweepCoord x = k.sweepCoord y
        dsimp [y]
        exact
          (sweepCoord_sweepGraph
            P a ha k hleft hright u).symm
      · change k.crossCoord x = k.crossCoord y
        rw [hxGraph]
        dsimp [y]
        exact
          (crossCoord_sweepGraph_eq_circleGraph
            P a ha k hleft hright u).symm
    exact hxy ▸ hyCarrier

/-- Every point of a selected fixed-sector arc has sweep coordinate between
the sweep coordinates of its two positively oriented endpoints. -/
lemma sweepCoord_mem_Icc_of_mem_arcCarrier
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P)
    (k : SectorIndex)
    (hleft : k.Contains (angleFrom a.1 a.2.1))
    (hright : k.Contains (angleFrom a.1 a.2.2))
    {x : Plane} (hx : x ∈ arcCarrier a) :
    k.sweepCoord x ∈
      Set.Icc
        (k.sweepCoord a.2.1)
        (k.sweepCoord a.2.2) := by
  have hxSector :=
    k.contains_angleFrom_of_mem_arcCarrier hleft hright hx
  constructor
  · rcases hx.2.1.eq_or_lt with hEq | hLt
    · have hxLeft : x = a.2.1 :=
        angleFrom_injectiveOn_unitCircle a.1 hx.1
          (Finset.mem_filter.1
            (arcWitness_left_mem_neighbors P ha)).2.2
          hEq.symm
      simp [hxLeft]
    · exact
        (k.sweepCoord_lt_of_angleFrom_lt
          (Finset.mem_filter.1
            (arcWitness_left_mem_neighbors P ha)).2.2
          hx.1 hleft hxSector hLt).le
  · rcases hx.2.2.lt_or_eq with hLt | hEq
    · exact
        (k.sweepCoord_lt_of_angleFrom_lt
          hx.1
          (Finset.mem_filter.1
            (arcWitness_right_mem_neighbors P ha)).2.2
          hxSector hright hLt).le
    · have hxRight : x = a.2.2 :=
        angleFrom_injectiveOn_unitCircle a.1 hx.1
          (Finset.mem_filter.1
            (arcWitness_right_mem_neighbors P ha)).2.2
          hEq
      simp [hxRight]

/-- A sweep-graph value at a strict interior sweep coordinate belongs to
the relative interior of the represented circular arc. -/
lemma sweepGraph_mem_arcInterior
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P)
    (k : SectorIndex)
    (hleft : k.Contains (angleFrom a.1 a.2.1))
    (hright : k.Contains (angleFrom a.1 a.2.2))
    (u : Set.Ioo (k.sweepCoord a.2.1) (k.sweepCoord a.2.2)) :
    sweepGraph P a ha k hleft hright
        ⟨u, u.2.1.le, u.2.2.le⟩ ∈
      arcInterior a := by
  let u' : Set.Icc
      (k.sweepCoord a.2.1) (k.sweepCoord a.2.2) :=
    ⟨u, u.2.1.le, u.2.2.le⟩
  have hxCarrier :
      sweepGraph P a ha k hleft hright u' ∈ arcCarrier a := by
    rw [← Submission.ArcPaths.range_arcPath P a ha]
    exact
      ⟨(sweepOrderIso P a ha k hleft hright).symm u', rfl⟩
  have hleftDist : dist a.2.1 a.1 = 1 :=
    (Finset.mem_filter.1
      (arcWitness_left_mem_neighbors P ha)).2.2
  have hrightDist : dist a.2.2 a.1 = 1 :=
    (Finset.mem_filter.1
      (arcWitness_right_mem_neighbors P ha)).2.2
  have hnotLeft :
      sweepGraph P a ha k hleft hright u' ≠ a.2.1 := by
    intro h
    have hcoord :=
      sweepCoord_sweepGraph P a ha k hleft hright u'
    rw [h] at hcoord
    exact (ne_of_lt u.2.1) hcoord
  have hnotRight :
      sweepGraph P a ha k hleft hright u' ≠ a.2.2 := by
    intro h
    have hcoord :=
      sweepCoord_sweepGraph P a ha k hleft hright u'
    rw [h] at hcoord
    exact (ne_of_gt u.2.2) hcoord
  refine ⟨hxCarrier.1, ?_⟩
  constructor
  · exact lt_of_le_of_ne hxCarrier.2.1 fun heq =>
      hnotLeft
        (angleFrom_injectiveOn_unitCircle a.1
          hxCarrier.1 hleftDist heq.symm)
  · exact lt_of_le_of_ne hxCarrier.2.2 fun heq =>
      hnotRight
        (angleFrom_injectiveOn_unitCircle a.1
          hxCarrier.1 hrightDist heq)

/-- The common sweep interval of two positively oriented sector arcs. -/
noncomputable abbrev SweepOverlap
    (a b : Σ _c : Plane, Plane × Plane) (k : SectorIndex) :=
  Set.Icc
    (max (k.sweepCoord a.2.1) (k.sweepCoord b.2.1))
    (min (k.sweepCoord a.2.2) (k.sweepCoord b.2.2))

/-- The strict common sweep interval, on which graph points lie in the
relative interiors of both arcs. -/
noncomputable abbrev OpenSweepOverlap
    (a b : Σ _c : Plane, Plane × Plane) (k : SectorIndex) :=
  Set.Ioo
    (max (k.sweepCoord a.2.1) (k.sweepCoord b.2.1))
    (min (k.sweepCoord a.2.2) (k.sweepCoord b.2.2))

noncomputable def firstGraphOnOverlap
    (P : Finset Plane) (a b : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P)
    (k : SectorIndex)
    (haLeft : k.Contains (angleFrom a.1 a.2.1))
    (haRight : k.Contains (angleFrom a.1 a.2.2))
    (u : SweepOverlap a b k) : Plane :=
  sweepGraph P a ha k haLeft haRight
    ⟨u, (le_max_left _ _).trans u.2.1,
      u.2.2.trans (min_le_left _ _)⟩

noncomputable def secondGraphOnOverlap
    (P : Finset Plane) (a b : Σ _c : Plane, Plane × Plane)
    (hb : b ∈ arcWitnesses P)
    (k : SectorIndex)
    (hbLeft : k.Contains (angleFrom b.1 b.2.1))
    (hbRight : k.Contains (angleFrom b.1 b.2.2))
    (u : SweepOverlap a b k) : Plane :=
  sweepGraph P b hb k hbLeft hbRight
    ⟨u, (le_max_right _ _).trans u.2.1,
      u.2.2.trans (min_le_right _ _)⟩

/-- The first arc graph restricted to the strict common sweep interval. -/
noncomputable def firstGraphOnOpenOverlap
    (P : Finset Plane) (a b : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P)
    (k : SectorIndex)
    (haLeft : k.Contains (angleFrom a.1 a.2.1))
    (haRight : k.Contains (angleFrom a.1 a.2.2))
    (u : OpenSweepOverlap a b k) : Plane :=
  sweepGraph P a ha k haLeft haRight
    ⟨u, (le_max_left _ _).trans u.2.1.le,
      u.2.2.le.trans (min_le_left _ _)⟩

/-- The second arc graph restricted to the strict common sweep interval. -/
noncomputable def secondGraphOnOpenOverlap
    (P : Finset Plane) (a b : Σ _c : Plane, Plane × Plane)
    (hb : b ∈ arcWitnesses P)
    (k : SectorIndex)
    (hbLeft : k.Contains (angleFrom b.1 b.2.1))
    (hbRight : k.Contains (angleFrom b.1 b.2.2))
    (u : OpenSweepOverlap a b k) : Plane :=
  sweepGraph P b hb k hbLeft hbRight
    ⟨u, (le_max_right _ _).trans u.2.1.le,
      u.2.2.le.trans (min_le_right _ _)⟩

lemma continuous_firstGraphOnOverlap
    (P : Finset Plane) (a b : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P)
    (k : SectorIndex)
    (haLeft : k.Contains (angleFrom a.1 a.2.1))
    (haRight : k.Contains (angleFrom a.1 a.2.2)) :
    Continuous (firstGraphOnOverlap P a b ha k haLeft haRight) := by
  apply (continuous_sweepGraph P a ha k haLeft haRight).comp
  exact continuous_subtype_val.subtype_mk _

lemma continuous_secondGraphOnOverlap
    (P : Finset Plane) (a b : Σ _c : Plane, Plane × Plane)
    (hb : b ∈ arcWitnesses P)
    (k : SectorIndex)
    (hbLeft : k.Contains (angleFrom b.1 b.2.1))
    (hbRight : k.Contains (angleFrom b.1 b.2.2)) :
    Continuous (secondGraphOnOverlap P a b hb k hbLeft hbRight) := by
  apply (continuous_sweepGraph P b hb k hbLeft hbRight).comp
  exact continuous_subtype_val.subtype_mk _

lemma continuous_firstGraphOnOpenOverlap
    (P : Finset Plane) (a b : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P)
    (k : SectorIndex)
    (haLeft : k.Contains (angleFrom a.1 a.2.1))
    (haRight : k.Contains (angleFrom a.1 a.2.2)) :
    Continuous
      (firstGraphOnOpenOverlap P a b ha k haLeft haRight) := by
  apply (continuous_sweepGraph P a ha k haLeft haRight).comp
  exact continuous_subtype_val.subtype_mk _

lemma continuous_secondGraphOnOpenOverlap
    (P : Finset Plane) (a b : Σ _c : Plane, Plane × Plane)
    (hb : b ∈ arcWitnesses P)
    (k : SectorIndex)
    (hbLeft : k.Contains (angleFrom b.1 b.2.1))
    (hbRight : k.Contains (angleFrom b.1 b.2.2)) :
    Continuous
      (secondGraphOnOpenOverlap P a b hb k hbLeft hbRight) := by
  apply (continuous_sweepGraph P b hb k hbLeft hbRight).comp
  exact continuous_subtype_val.subtype_mk _

@[simp]
lemma sweepCoord_firstGraphOnOverlap
    (P : Finset Plane) (a b : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P)
    (k : SectorIndex)
    (haLeft : k.Contains (angleFrom a.1 a.2.1))
    (haRight : k.Contains (angleFrom a.1 a.2.2))
    (u : SweepOverlap a b k) :
    k.sweepCoord
        (firstGraphOnOverlap P a b ha k haLeft haRight u) =
      u := by
  exact sweepCoord_sweepGraph P a ha k haLeft haRight _

@[simp]
lemma sweepCoord_secondGraphOnOverlap
    (P : Finset Plane) (a b : Σ _c : Plane, Plane × Plane)
    (hb : b ∈ arcWitnesses P)
    (k : SectorIndex)
    (hbLeft : k.Contains (angleFrom b.1 b.2.1))
    (hbRight : k.Contains (angleFrom b.1 b.2.2))
    (u : SweepOverlap a b k) :
    k.sweepCoord
        (secondGraphOnOverlap P a b hb k hbLeft hbRight u) =
      u := by
  exact sweepCoord_sweepGraph P b hb k hbLeft hbRight _

@[simp]
lemma sweepCoord_firstGraphOnOpenOverlap
    (P : Finset Plane) (a b : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P)
    (k : SectorIndex)
    (haLeft : k.Contains (angleFrom a.1 a.2.1))
    (haRight : k.Contains (angleFrom a.1 a.2.2))
    (u : OpenSweepOverlap a b k) :
    k.sweepCoord
        (firstGraphOnOpenOverlap P a b ha k haLeft haRight u) =
      u := by
  exact sweepCoord_sweepGraph P a ha k haLeft haRight _

@[simp]
lemma sweepCoord_secondGraphOnOpenOverlap
    (P : Finset Plane) (a b : Σ _c : Plane, Plane × Plane)
    (hb : b ∈ arcWitnesses P)
    (k : SectorIndex)
    (hbLeft : k.Contains (angleFrom b.1 b.2.1))
    (hbRight : k.Contains (angleFrom b.1 b.2.2))
    (u : OpenSweepOverlap a b k) :
    k.sweepCoord
        (secondGraphOnOpenOverlap P a b hb k hbLeft hbRight u) =
      u := by
  exact sweepCoord_sweepGraph P b hb k hbLeft hbRight _

/-- Distinct arcs with disjoint relative interiors have one strict
transverse order throughout every nonempty strict sweep overlap. -/
lemma crossCoord_order_on_openOverlap
    (P : Finset Plane) (a b : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P) (hb : b ∈ arcWitnesses P)
    (k : SectorIndex)
    (haLeft : k.Contains (angleFrom a.1 a.2.1))
    (haRight : k.Contains (angleFrom a.1 a.2.2))
    (hbLeft : k.Contains (angleFrom b.1 b.2.1))
    (hbRight : k.Contains (angleFrom b.1 b.2.2))
    (hoverlap :
      max (k.sweepCoord a.2.1) (k.sweepCoord b.2.1) <
        min (k.sweepCoord a.2.2) (k.sweepCoord b.2.2))
    (hdisjoint : Disjoint (arcInterior a) (arcInterior b)) :
    (∀ u : OpenSweepOverlap a b k,
        k.crossCoord
            (firstGraphOnOpenOverlap
              P a b ha k haLeft haRight u) <
          k.crossCoord
            (secondGraphOnOpenOverlap
              P a b hb k hbLeft hbRight u)) ∨
      (∀ u : OpenSweepOverlap a b k,
        k.crossCoord
            (secondGraphOnOpenOverlap
              P a b hb k hbLeft hbRight u) <
          k.crossCoord
            (firstGraphOnOpenOverlap
              P a b ha k haLeft haRight u)) := by
  letI : Nonempty (OpenSweepOverlap a b k) :=
    ⟨⟨(max (k.sweepCoord a.2.1) (k.sweepCoord b.2.1) +
          min (k.sweepCoord a.2.2) (k.sweepCoord b.2.2)) / 2,
        by constructor <;> linarith⟩⟩
  letI : PreconnectedSpace (OpenSweepOverlap a b k) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  apply k.synchronized_crossCoord_order
  · exact
      continuous_firstGraphOnOpenOverlap
        P a b ha k haLeft haRight
  · exact
      continuous_secondGraphOnOpenOverlap
        P a b hb k hbLeft hbRight
  · intro u
    rw [sweepCoord_firstGraphOnOpenOverlap,
      sweepCoord_secondGraphOnOpenOverlap]
  · intro u hEq
    have hfirst :
        firstGraphOnOpenOverlap
            P a b ha k haLeft haRight u ∈ arcInterior a := by
      unfold firstGraphOnOpenOverlap
      let u' : Set.Ioo
          (k.sweepCoord a.2.1) (k.sweepCoord a.2.2) :=
        ⟨u, (le_max_left _ _).trans_lt u.2.1,
          u.2.2.trans_le (min_le_left _ _)⟩
      convert
        sweepGraph_mem_arcInterior P a ha k haLeft haRight u'
        using 1
    have hsecond :
        secondGraphOnOpenOverlap
            P a b hb k hbLeft hbRight u ∈ arcInterior b := by
      unfold secondGraphOnOpenOverlap
      let u' : Set.Ioo
          (k.sweepCoord b.2.1) (k.sweepCoord b.2.2) :=
        ⟨u, (le_max_right _ _).trans_lt u.2.1,
          u.2.2.trans_le (min_le_right _ _)⟩
      convert
        sweepGraph_mem_arcInterior P b hb k hbLeft hbRight u'
        using 1
    exact Set.disjoint_left.1 hdisjoint hfirst (hEq.symm ▸ hsecond)

/-- Disjoint fixed-sector arcs have one uniform transverse order throughout
their common sweep interval. -/
lemma crossCoord_order_on_overlap
    (P : Finset Plane) (a b : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ arcWitnesses P) (hb : b ∈ arcWitnesses P)
    (k : SectorIndex)
    (haLeft : k.Contains (angleFrom a.1 a.2.1))
    (haRight : k.Contains (angleFrom a.1 a.2.2))
    (hbLeft : k.Contains (angleFrom b.1 b.2.1))
    (hbRight : k.Contains (angleFrom b.1 b.2.2))
    (hoverlap :
      max (k.sweepCoord a.2.1) (k.sweepCoord b.2.1) ≤
        min (k.sweepCoord a.2.2) (k.sweepCoord b.2.2))
    (hdisjoint : Disjoint (arcCarrier a) (arcCarrier b)) :
    (∀ u : SweepOverlap a b k,
        k.crossCoord
            (firstGraphOnOverlap P a b ha k haLeft haRight u) <
          k.crossCoord
            (secondGraphOnOverlap P a b hb k hbLeft hbRight u)) ∨
      (∀ u : SweepOverlap a b k,
        k.crossCoord
            (secondGraphOnOverlap P a b hb k hbLeft hbRight u) <
          k.crossCoord
            (firstGraphOnOverlap P a b ha k haLeft haRight u)) := by
  letI : Nonempty (SweepOverlap a b k) :=
    ⟨⟨max (k.sweepCoord a.2.1) (k.sweepCoord b.2.1),
      le_rfl, hoverlap⟩⟩
  letI : PreconnectedSpace (SweepOverlap a b k) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  apply k.synchronized_crossCoord_order
  · exact
      continuous_firstGraphOnOverlap
        P a b ha k haLeft haRight
  · exact
      continuous_secondGraphOnOverlap
        P a b hb k hbLeft hbRight
  · intro u
    rw [sweepCoord_firstGraphOnOverlap,
      sweepCoord_secondGraphOnOverlap]
  · intro u hEq
    apply Set.disjoint_left.1 hdisjoint
    · rw [← Submission.ArcPaths.range_arcPath P a ha]
      exact
        ⟨(sweepOrderIso P a ha k haLeft haRight).symm
          ⟨u, (le_max_left _ _).trans u.2.1,
            u.2.2.trans (min_le_left _ _)⟩, rfl⟩
    · rw [← Submission.ArcPaths.range_arcPath P b hb]
      refine
        ⟨(sweepOrderIso P b hb k hbLeft hbRight).symm
          ⟨u, (le_max_right _ _).trans u.2.1,
            u.2.2.trans (min_le_right _ _)⟩, ?_⟩
      exact hEq.symm

end Submission.SectorSweep
