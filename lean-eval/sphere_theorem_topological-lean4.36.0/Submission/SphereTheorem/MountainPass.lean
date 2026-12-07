import Submission.SphereTheorem.Minimax

open Filter Set
open scoped Topology

namespace Submission.SphereTheorem

namespace AbstractMountainPass

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]

structure EndpointSweep
    (compactSet : Set X) (energy : X → ℝ) (initial : X) where
  toFun : unitInterval → X
  continuous_toFun : Continuous toFun
  mem_compactSet : ∀ parameter, toFun parameter ∈ compactSet
  source_eq : toFun 0 = initial
  target_energy_eq_zero : energy (toFun 1) = 0

structure OneParameterFamily
    (compactSet : Set X) (replacement : X → X) (energy : X → ℝ) where
  Sweep : Type*
  eval : Sweep → unitInterval → X
  continuous_eval : ∀ sweep, Continuous (eval sweep)
  eval_mem : ∀ sweep parameter, eval sweep parameter ∈ compactSet
  maximum : Sweep → unitInterval
  isMaximum : ∀ sweep parameter,
    energy (eval sweep parameter) ≤ energy (eval sweep (maximum sweep))
  replace : Sweep → Sweep
  replace_eval : ∀ sweep parameter,
    eval (replace sweep) parameter = replacement (eval sweep parameter)

namespace OneParameterFamily

noncomputable def width
    {compactSet : Set X} {replacement : X → X} {energy : X → ℝ}
    (family : OneParameterFamily compactSet replacement energy)
    (sweep : family.Sweep) : ℝ :=
  energy (family.eval sweep (family.maximum sweep))

omit [FirstCountableTopology X] in
theorem width_lt_of_forall_energy_lt
    {compactSet : Set X} {replacement : X → X} {energy : X → ℝ}
    (family : OneParameterFamily compactSet replacement energy)
    (sweep : family.Sweep) (level : ℝ)
    (henergy : ∀ parameter, energy (family.eval sweep parameter) < level) :
    family.width sweep < level :=
  henergy (family.maximum sweep)

noncomputable def LocallySweepRemovableAt
    {compactSet : Set X} {replacement : X → X} {energy : X → ℝ}
    (family : OneParameterFamily compactSet replacement energy)
    (level : ℝ) (point : X) : Prop :=
  ∃ neighborhood ∈ 𝓝 point, ∃ epsilon > 0,
    ∀ sweep,
      family.eval sweep (family.maximum (family.replace sweep)) ∈ neighborhood →
      family.width sweep < level + epsilon →
      ∃ detour, family.width detour < level

noncomputable def strictLowerSet
    (compactSet : Set X) (energy : X → ℝ) (level : ℝ) : Set X :=
  compactSet ∩ {point | energy point < level}

noncomputable def StrictLowerLinkConnectedAt
    (compactSet : Set X) (energy : X → ℝ)
    (level : ℝ) (point : X) : Prop :=
  ∀ neighborhood ∈ 𝓝 point,
    ∃ inner ∈ 𝓝 point,
      inner ⊆ neighborhood ∧
      (inner ∩ strictLowerSet compactSet energy level).Nonempty ∧
      ∀ ⦃first⦄, first ∈ inner →
        first ∈ strictLowerSet compactSet energy level →
        ∀ ⦃second⦄, second ∈ inner →
          second ∈ strictLowerSet compactSet energy level →
          JoinedIn
            (neighborhood ∩ strictLowerSet compactSet energy level)
            first second

noncomputable def StrictLowerLinkConnectorAt
    (compactSet : Set X) (energy : X → ℝ)
    (level : ℝ) (point : X) : Prop :=
  ∀ neighborhood ∈ 𝓝 point,
    ∃ inner ∈ 𝓝 point,
      inner ⊆ neighborhood ∧
      (inner ∩ strictLowerSet compactSet energy level).Nonempty ∧
      ∃ connector : Set X,
        IsPathConnected connector ∧
        connector ⊆
          neighborhood ∩ strictLowerSet compactSet energy level ∧
        ∀ ⦃nearby⦄, nearby ∈ inner →
          nearby ∈ strictLowerSet compactSet energy level →
          ∃ anchor ∈ connector,
            JoinedIn
              (neighborhood ∩ strictLowerSet compactSet energy level)
              nearby anchor

omit [FirstCountableTopology X] in
theorem StrictLowerLinkConnectorAt.connected
    {compactSet : Set X} {energy : X → ℝ}
    {level : ℝ} {point : X}
    (hconnector :
      StrictLowerLinkConnectorAt compactSet energy level point) :
    StrictLowerLinkConnectedAt compactSet energy level point := by
  intro neighborhood hneighborhood
  obtain ⟨inner, hinner, hinnerSubset, hinnerLower,
      connector, hpathConnected, hconnectorSubset, haccess⟩ :=
    hconnector neighborhood hneighborhood
  refine ⟨inner, hinner, hinnerSubset, hinnerLower, ?_⟩
  intro first hfirst hfirstLower second hsecond hsecondLower
  obtain ⟨firstAnchor, hfirstAnchor, hfirstPath⟩ :=
    haccess hfirst hfirstLower
  obtain ⟨secondAnchor, hsecondAnchor, hsecondPath⟩ :=
    haccess hsecond hsecondLower
  have hconnectorPath :
      JoinedIn
        (neighborhood ∩ strictLowerSet compactSet energy level)
        firstAnchor secondAnchor :=
    (hpathConnected.joinedIn
      firstAnchor hfirstAnchor secondAnchor hsecondAnchor).mono
      hconnectorSubset
  exact hfirstPath.trans (hconnectorPath.trans hsecondPath.symm)

noncomputable def StrictLowerDiskAccessAt
    (compactSet : Set X) (energy : X → ℝ)
    (level : ℝ) (point : X) (disk : ℝ × ℝ → X) : Prop :=
  ∀ neighborhood ∈ 𝓝 point,
    ∃ radius > 0,
      disk '' Metric.sphere (0 : ℝ × ℝ) radius ⊆
        neighborhood ∩ strictLowerSet compactSet energy level ∧
      ∃ inner ∈ 𝓝 point,
        inner ⊆ neighborhood ∧
        (inner ∩ strictLowerSet compactSet energy level).Nonempty ∧
        ∀ ⦃nearby⦄, nearby ∈ inner →
          nearby ∈ strictLowerSet compactSet energy level →
          ∃ coefficients ∈ Metric.sphere (0 : ℝ × ℝ) radius,
            JoinedIn
              (neighborhood ∩ strictLowerSet compactSet energy level)
              nearby (disk coefficients)

omit [FirstCountableTopology X] in
theorem StrictLowerDiskAccessAt.connector
    {compactSet : Set X} {energy : X → ℝ}
    {level : ℝ} {point : X} {disk : ℝ × ℝ → X}
    (hdisk : Continuous disk)
    (haccess :
      StrictLowerDiskAccessAt compactSet energy level point disk) :
    StrictLowerLinkConnectorAt compactSet energy level point := by
  intro neighborhood hneighborhood
  obtain ⟨radius, hradius, hboundary,
      inner, hinner, hinnerSubset, hinnerLower, haccess⟩ :=
    haccess neighborhood hneighborhood
  let connector :=
    disk '' Metric.sphere (0 : ℝ × ℝ) radius
  have hpathConnected : IsPathConnected connector := by
    apply IsPathConnected.image
      (isPathConnected_sphere
        (E := ℝ × ℝ) (by
          rw [← Module.finrank_eq_rank ℝ (ℝ × ℝ)]
          norm_num [Module.finrank_prod, Module.finrank_self])
        0 hradius.le)
    exact hdisk
  refine ⟨inner, hinner, hinnerSubset, hinnerLower,
    connector, hpathConnected, hboundary, ?_⟩
  intro nearby hnearby hnearbyLower
  obtain ⟨coefficients, hcoefficients, hpath⟩ :=
    haccess hnearby hnearbyLower
  exact ⟨disk coefficients, ⟨coefficients, hcoefficients, rfl⟩, hpath⟩

omit [FirstCountableTopology X] in
theorem StrictLowerDiskAccessAt.connected
    {compactSet : Set X} {energy : X → ℝ}
    {level : ℝ} {point : X} {disk : ℝ × ℝ → X}
    (hdisk : Continuous disk)
    (haccess :
      StrictLowerDiskAccessAt compactSet energy level point disk) :
    StrictLowerLinkConnectedAt compactSet energy level point :=
  (haccess.connector hdisk).connected

omit [FirstCountableTopology X] in
theorem subtype_link_implies_ambient
    {compactSet : Set X} {energy : X → ℝ}
    {level : ℝ} {point : X} (hpoint : point ∈ compactSet)
    (hlink : StrictLowerLinkConnectedAt
      (Set.univ : Set compactSet) (fun x : compactSet => energy x.1)
      level ⟨point, hpoint⟩) :
    StrictLowerLinkConnectedAt compactSet energy level point := by
  intro neighborhood hneighborhood
  let pointSub : compactSet := ⟨point, hpoint⟩
  let neighborhoodSub : Set compactSet :=
    Subtype.val ⁻¹' neighborhood
  have hneighborhoodSub : neighborhoodSub ∈ 𝓝 pointSub :=
    continuous_subtype_val.continuousAt hneighborhood
  obtain ⟨linkRegion, hlinkRegion, hlinkSubset,
      _hlower, hjoined⟩ := hlink neighborhoodSub hneighborhoodSub
  obtain ⟨openCore, hopenSubset, hopenCore, hpointOpen⟩ :=
    mem_nhds_iff.mp hlinkRegion
  have hopenCoreNhds : openCore ∈ 𝓝 pointSub :=
    hopenCore.mem_nhds hpointOpen
  obtain ⟨innerRegion, _hinnerRegion, hinnerSubset,
      hinnerLower, _⟩ := hlink openCore hopenCoreNhds
  obtain ⟨lowerPoint, hlowerInner, hlowerEnergy⟩ := hinnerLower
  have hlowerOpen : lowerPoint ∈ openCore :=
    hinnerSubset hlowerInner
  obtain ⟨ambientOpen, hambientOpen, hopenEq⟩ :=
    isOpen_induced_iff.mp hopenCore
  let inner := ambientOpen ∩ neighborhood
  have hinnerNhds : inner ∈ 𝓝 point := by
    apply inter_mem
    · apply hambientOpen.mem_nhds
      have : pointSub ∈ Subtype.val ⁻¹' ambientOpen := by
        rw [hopenEq]
        exact hpointOpen
      exact this
    · exact hneighborhood
  refine ⟨inner, hinnerNhds, inter_subset_right, ?_, ?_⟩
  · refine ⟨lowerPoint.1, ?_⟩
    refine ⟨⟨?_, ?_⟩, lowerPoint.2, hlowerEnergy.2⟩
    · have : lowerPoint ∈ Subtype.val ⁻¹' ambientOpen := by
        rw [hopenEq]
        exact hlowerOpen
      exact this
    · exact hlinkSubset (hopenSubset hlowerOpen)
  · intro first hfirst hfirstLower second hsecond hsecondLower
    let firstSub : compactSet := ⟨first, hfirstLower.1⟩
    let secondSub : compactSet := ⟨second, hsecondLower.1⟩
    have hfirstLink : firstSub ∈ linkRegion := by
      apply hopenSubset
      rw [← hopenEq]
      exact hfirst.1
    have hsecondLink : secondSub ∈ linkRegion := by
      apply hopenSubset
      rw [← hopenEq]
      exact hsecond.1
    have hfirstSubLower : firstSub ∈
        strictLowerSet (Set.univ : Set compactSet)
          (fun x : compactSet => energy x.1) level :=
      ⟨Set.mem_univ _, hfirstLower.2⟩
    have hsecondSubLower : secondSub ∈
        strictLowerSet (Set.univ : Set compactSet)
          (fun x : compactSet => energy x.1) level :=
      ⟨Set.mem_univ _, hsecondLower.2⟩
    have hpath := hjoined hfirstLink hfirstSubLower
      hsecondLink hsecondSubLower
    have hmapped := hpath.map continuous_subtype_val.continuousOn
    exact hmapped.mono (by
      rintro value ⟨subvalue, hsubvalue, rfl⟩
      exact ⟨hsubvalue.1, subvalue.2, hsubvalue.2.2⟩)

structure StrictLowerLinkNeighborhood
    (compactSet : Set X) (energy : X → ℝ)
    (level : ℝ) (point : X) where
  outer : Set X
  linkRegion : Set X
  core : Set X
  outer_open : IsOpen outer
  core_open : IsOpen core
  point_mem_core : point ∈ core
  core_subset_linkRegion : core ⊆ linkRegion
  linkRegion_subset_outer : linkRegion ⊆ outer
  lower_nonempty :
    (linkRegion ∩ strictLowerSet compactSet energy level).Nonempty
  joined :
    ∀ ⦃first⦄, first ∈ linkRegion →
      first ∈ strictLowerSet compactSet energy level →
      ∀ ⦃second⦄, second ∈ linkRegion →
        second ∈ strictLowerSet compactSet energy level →
        JoinedIn
          (outer ∩ strictLowerSet compactSet energy level)
          first second

omit [FirstCountableTopology X] in
theorem StrictLowerLinkConnectedAt.exists_neighborhood
    {compactSet : Set X} {energy : X → ℝ}
    {level : ℝ} {point : X}
    (hlink : StrictLowerLinkConnectedAt compactSet energy level point)
    (outer : Set X) (houterOpen : IsOpen outer)
    (hpointOuter : point ∈ outer) :
    Nonempty
      (StrictLowerLinkNeighborhood compactSet energy level point) := by
  obtain ⟨linkRegion, hlinkRegion, hlinkOuter, hlower, hjoined⟩ :=
    hlink outer (houterOpen.mem_nhds hpointOuter)
  refine ⟨{
    outer := outer
    linkRegion := linkRegion
    core := interior linkRegion
    outer_open := houterOpen
    core_open := isOpen_interior
    point_mem_core := mem_interior_iff_mem_nhds.mpr hlinkRegion
    core_subset_linkRegion := interior_subset
    linkRegion_subset_outer := hlinkOuter
    lower_nonempty := hlower
    joined := hjoined }⟩

omit [FirstCountableTopology X] in
theorem exists_finite_strictLowerLinkNeighborhood_cover
    {compactSet criticalSet : Set X} {energy : X → ℝ}
    {level : ℝ}
    (hcriticalCompact : IsCompact criticalSet)
    (hlinks : ∀ point ∈ criticalSet,
      StrictLowerLinkConnectedAt compactSet energy level point)
    (outer : criticalSet → Set X)
    (houterOpen : ∀ point, IsOpen (outer point))
    (hpointOuter : ∀ point, point.1 ∈ outer point) :
    ∃ neighborhoods :
        ∀ point : criticalSet,
          StrictLowerLinkNeighborhood
            compactSet energy level point.1,
      ∃ centers : Finset criticalSet,
        criticalSet ⊆
          ⋃ point ∈ centers, (neighborhoods point).core := by
  classical
  let neighborhoods :
      ∀ point : criticalSet,
        StrictLowerLinkNeighborhood compactSet energy level point.1 :=
    fun point =>
      Classical.choice
        ((hlinks point.1 point.2).exists_neighborhood
          (outer point) (houterOpen point) (hpointOuter point))
  obtain ⟨centers, hcover⟩ :=
    hcriticalCompact.elim_finite_subcover
      (fun point : criticalSet => (neighborhoods point).core)
      (fun point => (neighborhoods point).core_open)
      (by
        intro point hpoint
        apply Set.mem_iUnion.2
        exact ⟨⟨point, hpoint⟩,
          (neighborhoods ⟨point, hpoint⟩).point_mem_core⟩)
  exact ⟨neighborhoods, centers, hcover⟩

structure StrictLowerStarCover
    {Y : Type*} [MetricSpace Y]
    (compactSet criticalSet : Set Y) (energy : Y → ℝ)
    (level : ℝ) where
  neighborhoods :
    ∀ point : criticalSet,
      StrictLowerLinkNeighborhood compactSet energy level point.1
  radius : ℝ
  radius_pos : 0 < radius
  owner : criticalSet → criticalSet
  owner_ball :
    ∀ point : criticalSet,
      Metric.ball point.1 radius ⊆ (neighborhoods (owner point)).core
  anchor : criticalSet → Y
  anchor_lower :
    ∀ point, anchor point ∈ strictLowerSet compactSet energy level
  anchor_ball :
    ∀ point, anchor point ∈ Metric.ball point.1 (radius / 4)

namespace StrictLowerStarCover

variable {Y : Type*} [MetricSpace Y]
  {compactSet criticalSet : Set Y} {energy : Y → ℝ}
  {level : ℝ}

noncomputable def neighborhood
    (cover :
      StrictLowerStarCover compactSet criticalSet energy level) : Set Y :=
  ⋃ point : criticalSet, Metric.ball point.1 (cover.radius / 4)

theorem neighborhood_open
    (cover :
      StrictLowerStarCover compactSet criticalSet energy level) :
    IsOpen cover.neighborhood :=
  isOpen_iUnion fun _point => Metric.isOpen_ball

theorem criticalSet_subset_neighborhood
    (cover :
      StrictLowerStarCover compactSet criticalSet energy level) :
    criticalSet ⊆ cover.neighborhood := by
  intro point hpoint
  apply Set.mem_iUnion.2
  exact ⟨⟨point, hpoint⟩,
    Metric.mem_ball_self (by positivity [cover.radius_pos])⟩

theorem smallBall_subset_owner_linkRegion
    (cover :
      StrictLowerStarCover compactSet criticalSet energy level)
    (point : criticalSet) :
    Metric.ball point.1 (cover.radius / 4) ⊆
      (cover.neighborhoods (cover.owner point)).linkRegion := by
  intro nearby hnearby
  apply (cover.neighborhoods (cover.owner point)).core_subset_linkRegion
  exact cover.owner_ball point
    (Metric.mem_ball.mpr
      ((Metric.mem_ball.mp hnearby).trans
        (by linarith [cover.radius_pos])))

theorem anchor_mem_owner_linkRegion
    (cover :
      StrictLowerStarCover compactSet criticalSet energy level)
    (point : criticalSet) :
    cover.anchor point ∈
      (cover.neighborhoods (cover.owner point)).linkRegion :=
  cover.smallBall_subset_owner_linkRegion point (cover.anchor_ball point)

theorem anchor_mem_neighbor_owner_linkRegion
    (cover :
      StrictLowerStarCover compactSet criticalSet energy level)
    {first second : criticalSet} {shared : Y}
    (hfirst : shared ∈ Metric.ball first.1 (cover.radius / 4))
    (hsecond : shared ∈ Metric.ball second.1 (cover.radius / 4)) :
    cover.anchor first ∈
      (cover.neighborhoods (cover.owner second)).linkRegion := by
  apply (cover.neighborhoods (cover.owner second)).core_subset_linkRegion
  apply cover.owner_ball second
  rw [Metric.mem_ball]
  have hanchor :=
    Metric.mem_ball.mp (cover.anchor_ball first)
  have hfirstShared := Metric.mem_ball.mp hfirst
  have hfirstShared' :
      dist first.1 shared < cover.radius / 4 := by
    rw [dist_comm]
    exact hfirstShared
  have hsharedSecond := Metric.mem_ball.mp hsecond
  calc
    dist (cover.anchor first) second.1 ≤
        dist (cover.anchor first) first.1 +
          dist first.1 second.1 := dist_triangle _ _ _
    _ ≤ dist (cover.anchor first) first.1 +
        (dist first.1 shared + dist shared second.1) := by
      gcongr
      exact dist_triangle _ _ _
    _ < cover.radius / 4 +
        (cover.radius / 4 + cover.radius / 4) := by
      gcongr
    _ < cover.radius := by linarith [cover.radius_pos]

structure PathSubdivision
    {source target : Y}
    (cover :
      StrictLowerStarCover compactSet criticalSet energy level)
    (path : Path source target) where
  times : ℕ → unitInterval
  times_zero : times 0 = 0
  times_monotone : Monotone times
  eventually_one : ∃ cutoff, ∀ index ≥ cutoff, times index = 1
  cell : ℕ → Option criticalSet
  cell_subset :
    ∀ index,
      Set.Icc (times index) (times (index + 1)) ⊆
        match cell index with
        | none => {parameter | energy (path parameter) < level}
        | some point =>
            path ⁻¹' Metric.ball point.1 (cover.radius / 4)

theorem nonempty_pathSubdivision
    {source target : Y}
    (cover :
      StrictLowerStarCover compactSet criticalSet energy level)
    (path : Path source target)
    (hpath : ∀ parameter, path parameter ∈ compactSet)
    (hcontinuousEnergy : ContinuousOn energy compactSet)
    (himage : ∀ parameter,
      path parameter ∈
        strictLowerSet compactSet energy level ∪
          (compactSet ∩ cover.neighborhood)) :
    Nonempty (PathSubdivision cover path) := by
  let coverSet : Option criticalSet → Set unitInterval
    | none => {parameter | energy (path parameter) < level}
    | some point =>
        path ⁻¹' Metric.ball point.1 (cover.radius / 4)
  have hpathEnergy :
      Continuous (fun parameter => energy (path parameter)) :=
    hcontinuousEnergy.comp_continuous path.continuous hpath
  have hopen : ∀ index, IsOpen (coverSet index) := by
    intro index
    cases index with
    | none =>
        exact isOpen_lt hpathEnergy continuous_const
    | some point =>
        exact Metric.isOpen_ball.preimage path.continuous
  have hcover : Set.univ ⊆ ⋃ index, coverSet index := by
    intro parameter _
    rcases himage parameter with hlower | hnear
    · apply Set.mem_iUnion.2
      exact ⟨none, hlower.2⟩
    · obtain ⟨point, hpoint⟩ :=
        Set.mem_iUnion.1 hnear.2
      apply Set.mem_iUnion.2
      exact ⟨some point, hpoint⟩
  obtain ⟨times, hzero, hmonotone, heventually, hcells⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hopen hcover
  choose cell hcell using hcells
  exact ⟨{
    times := times
    times_zero := hzero
    times_monotone := hmonotone
    eventually_one := heventually
    cell := cell
    cell_subset := fun index => hcell index }⟩

theorem PathSubdivision.lower_cell_joined
    {source target : Y}
    {cover :
      StrictLowerStarCover compactSet criticalSet energy level}
    {path : Path source target}
    (subdivision : PathSubdivision cover path)
    (hpath : ∀ parameter, path parameter ∈ compactSet)
    (index : ℕ) (hcell : subdivision.cell index = none) :
    JoinedIn (strictLowerSet compactSet energy level)
      (path (subdivision.times index))
      (path (subdivision.times (index + 1))) := by
  let segment :=
    path.subpath (subdivision.times index)
      (subdivision.times (index + 1))
  refine ⟨segment, ?_⟩
  intro parameter
  have hrange :
      segment parameter ∈ Set.range segment :=
    Set.mem_range_self parameter
  have htimeOrder :
      subdivision.times index ≤ subdivision.times (index + 1) :=
    subdivision.times_monotone (Nat.le_add_right index 1)
  change
    path.subpath (subdivision.times index)
        (subdivision.times (index + 1)) parameter ∈
      Set.range
        (path.subpath (subdivision.times index)
          (subdivision.times (index + 1))) at hrange
  rw [Path.range_subpath_of_le _ _ _ htimeOrder] at hrange
  obtain ⟨time, htime, hsegment⟩ := hrange
  rw [← hsegment]
  refine ⟨hpath time, ?_⟩
  have hcellSubset := subdivision.cell_subset index htime
  simpa only [hcell, Set.mem_setOf_eq] using hcellSubset

theorem PathSubdivision.critical_cell_joined
    {source target : Y}
    {cover :
      StrictLowerStarCover compactSet criticalSet energy level}
    {path : Path source target}
    (subdivision : PathSubdivision cover path)
    (index : ℕ) (point : criticalSet)
    (_hcell : subdivision.cell index = some point)
    {first last : Y}
    (hfirstLower : first ∈ strictLowerSet compactSet energy level)
    (hlastLower : last ∈ strictLowerSet compactSet energy level)
    (hfirstRegion :
      first ∈ (cover.neighborhoods (cover.owner point)).linkRegion)
    (hlastRegion :
      last ∈ (cover.neighborhoods (cover.owner point)).linkRegion) :
    JoinedIn (strictLowerSet compactSet energy level) first last := by
  exact
    ((cover.neighborhoods (cover.owner point)).joined
      hfirstRegion hfirstLower hlastRegion hlastLower).mono
        Set.inter_subset_right

theorem PathSubdivision.cell_none_left_lower
    {source target : Y}
    {cover :
      StrictLowerStarCover compactSet criticalSet energy level}
    {path : Path source target}
    (subdivision : PathSubdivision cover path)
    (hpath : ∀ parameter, path parameter ∈ compactSet)
    (index : ℕ) (hcell : subdivision.cell index = none) :
    path (subdivision.times index) ∈
      strictLowerSet compactSet energy level := by
  refine ⟨hpath _, ?_⟩
  have htime :
      subdivision.times index ∈
        Set.Icc (subdivision.times index)
          (subdivision.times (index + 1)) :=
    ⟨le_rfl,
      subdivision.times_monotone (Nat.le_add_right index 1)⟩
  simpa only [hcell, Set.mem_setOf_eq] using
    subdivision.cell_subset index htime

theorem PathSubdivision.cell_none_right_lower
    {source target : Y}
    {cover :
      StrictLowerStarCover compactSet criticalSet energy level}
    {path : Path source target}
    (subdivision : PathSubdivision cover path)
    (hpath : ∀ parameter, path parameter ∈ compactSet)
    (index : ℕ) (hcell : subdivision.cell index = none) :
    path (subdivision.times (index + 1)) ∈
      strictLowerSet compactSet energy level := by
  refine ⟨hpath _, ?_⟩
  have htime :
      subdivision.times (index + 1) ∈
        Set.Icc (subdivision.times index)
          (subdivision.times (index + 1)) :=
    ⟨subdivision.times_monotone (Nat.le_add_right index 1), le_rfl⟩
  simpa only [hcell, Set.mem_setOf_eq] using
    subdivision.cell_subset index htime

theorem PathSubdivision.cell_some_left_ball
    {source target : Y}
    {cover :
      StrictLowerStarCover compactSet criticalSet energy level}
    {path : Path source target}
    (subdivision : PathSubdivision cover path)
    (index : ℕ) (point : criticalSet)
    (hcell : subdivision.cell index = some point) :
    path (subdivision.times index) ∈
      Metric.ball point.1 (cover.radius / 4) := by
  have htime :
      subdivision.times index ∈
        Set.Icc (subdivision.times index)
          (subdivision.times (index + 1)) :=
    ⟨le_rfl,
      subdivision.times_monotone (Nat.le_add_right index 1)⟩
  simpa only [hcell, Set.mem_preimage] using
    subdivision.cell_subset index htime

theorem PathSubdivision.cell_some_right_ball
    {source target : Y}
    {cover :
      StrictLowerStarCover compactSet criticalSet energy level}
    {path : Path source target}
    (subdivision : PathSubdivision cover path)
    (index : ℕ) (point : criticalSet)
    (hcell : subdivision.cell index = some point) :
    path (subdivision.times (index + 1)) ∈
      Metric.ball point.1 (cover.radius / 4) := by
  have htime :
      subdivision.times (index + 1) ∈
        Set.Icc (subdivision.times index)
          (subdivision.times (index + 1)) :=
    ⟨subdivision.times_monotone (Nat.le_add_right index 1), le_rfl⟩
  simpa only [hcell, Set.mem_preimage] using
    subdivision.cell_subset index htime

noncomputable def PathSubdivision.splicePoint
    {source target : Y}
    {cover :
      StrictLowerStarCover compactSet criticalSet energy level}
    {path : Path source target}
    (subdivision : PathSubdivision cover path)
    (cutoff index : ℕ) : Y :=
  match index with
  | 0 => path (subdivision.times 0)
  | previous + 1 =>
      if previous + 1 = cutoff then
        path (subdivision.times (previous + 1))
      else
        match subdivision.cell previous,
            subdivision.cell (previous + 1) with
        | some point, some _ =>
            cover.anchor point
        | _, _ =>
            path (subdivision.times (previous + 1))

@[simp]
theorem PathSubdivision.splicePoint_zero
    {source target : Y}
    {cover :
      StrictLowerStarCover compactSet criticalSet energy level}
    {path : Path source target}
    (subdivision : PathSubdivision cover path) (cutoff : ℕ) :
    subdivision.splicePoint cutoff 0 =
      path (subdivision.times 0) :=
  rfl

@[simp]
theorem PathSubdivision.splicePoint_cutoff
    {source target : Y}
    {cover :
      StrictLowerStarCover compactSet criticalSet energy level}
    {path : Path source target}
    (subdivision : PathSubdivision cover path) (cutoff : ℕ) :
    subdivision.splicePoint cutoff cutoff =
      path (subdivision.times cutoff) := by
  cases cutoff <;> simp [PathSubdivision.splicePoint]

theorem PathSubdivision.splicePoint_left_of_none
    {source target : Y}
    {cover :
      StrictLowerStarCover compactSet criticalSet energy level}
    {path : Path source target}
    (subdivision : PathSubdivision cover path)
    {cutoff index : ℕ} (hindex : index < cutoff)
    (hcell : subdivision.cell index = none) :
    subdivision.splicePoint cutoff index =
      path (subdivision.times index) := by
  cases index with
  | zero =>
      rfl
  | succ previous =>
      have hne : previous + 1 ≠ cutoff := by omega
      simp [PathSubdivision.splicePoint, hne, hcell]

theorem PathSubdivision.splicePoint_right_of_none
    {source target : Y}
    {cover :
      StrictLowerStarCover compactSet criticalSet energy level}
    {path : Path source target}
    (subdivision : PathSubdivision cover path)
    {cutoff index : ℕ} (hindex : index < cutoff)
    (hcell : subdivision.cell index = none) :
    subdivision.splicePoint cutoff (index + 1) =
      path (subdivision.times (index + 1)) := by
  by_cases hend : index + 1 = cutoff
  · subst cutoff
    simp
  · simp [PathSubdivision.splicePoint, hend, hcell]

theorem PathSubdivision.splicePoint_lower
    {source target : Y}
    {cover :
      StrictLowerStarCover compactSet criticalSet energy level}
    {path : Path source target}
    (subdivision : PathSubdivision cover path)
    (hpath : ∀ parameter, path parameter ∈ compactSet)
    {cutoff index : ℕ}
    (htimes : subdivision.times cutoff = 1)
    (hsource : source ∈ strictLowerSet compactSet energy level)
    (htarget : target ∈ strictLowerSet compactSet energy level) :
    subdivision.splicePoint cutoff index ∈
      strictLowerSet compactSet energy level := by
  cases index with
  | zero =>
      simpa [PathSubdivision.splicePoint, subdivision.times_zero]
        using hsource
  | succ previous =>
      by_cases hend : previous + 1 = cutoff
      · subst cutoff
        simpa [PathSubdivision.splicePoint, htimes] using htarget
      · cases hprevious : subdivision.cell previous with
        | none =>
            have hlower :=
              subdivision.cell_none_right_lower hpath previous hprevious
            simpa [PathSubdivision.splicePoint, hend, hprevious] using hlower
        | some previousPoint =>
            cases hcurrent : subdivision.cell (previous + 1) with
            | none =>
                have hlower :=
                  subdivision.cell_none_left_lower hpath
                    (previous + 1) hcurrent
                simpa [PathSubdivision.splicePoint, hend, hprevious, hcurrent]
                  using hlower
            | some currentPoint =>
                simpa [PathSubdivision.splicePoint, hend, hprevious, hcurrent]
                  using cover.anchor_lower previousPoint

theorem PathSubdivision.splicePoint_left_region
    {source target : Y}
    {cover :
      StrictLowerStarCover compactSet criticalSet energy level}
    {path : Path source target}
    (subdivision : PathSubdivision cover path)
    {cutoff index : ℕ} (hindex : index < cutoff)
    (point : criticalSet)
    (hcell : subdivision.cell index = some point) :
    subdivision.splicePoint cutoff index ∈
      (cover.neighborhoods (cover.owner point)).linkRegion := by
  cases index with
  | zero =>
      apply cover.smallBall_subset_owner_linkRegion point
      simpa using subdivision.cell_some_left_ball 0 point hcell
  | succ previous =>
      have hne : previous + 1 ≠ cutoff := by omega
      cases hprevious : subdivision.cell previous with
      | none =>
          apply cover.smallBall_subset_owner_linkRegion point
          simpa [PathSubdivision.splicePoint, hne, hprevious, hcell] using
            subdivision.cell_some_left_ball (previous + 1) point hcell
      | some previousPoint =>
          have hregion :=
            cover.anchor_mem_neighbor_owner_linkRegion
              (subdivision.cell_some_right_ball
                previous previousPoint hprevious)
              (subdivision.cell_some_left_ball
                (previous + 1) point hcell)
          simpa [PathSubdivision.splicePoint, hne, hprevious, hcell] using
            hregion

theorem PathSubdivision.splicePoint_right_region
    {source target : Y}
    {cover :
      StrictLowerStarCover compactSet criticalSet energy level}
    {path : Path source target}
    (subdivision : PathSubdivision cover path)
    {cutoff index : ℕ} (hindex : index < cutoff)
    (point : criticalSet)
    (hcell : subdivision.cell index = some point) :
    subdivision.splicePoint cutoff (index + 1) ∈
      (cover.neighborhoods (cover.owner point)).linkRegion := by
  by_cases hend : index + 1 = cutoff
  · subst cutoff
    apply cover.smallBall_subset_owner_linkRegion point
    simpa using subdivision.cell_some_right_ball index point hcell
  · cases hnext : subdivision.cell (index + 1) with
    | none =>
        apply cover.smallBall_subset_owner_linkRegion point
        simpa [PathSubdivision.splicePoint, hend, hcell, hnext] using
          subdivision.cell_some_right_ball index point hcell
    | some nextPoint =>
        simpa [PathSubdivision.splicePoint, hend, hcell, hnext] using
          cover.anchor_mem_owner_linkRegion point

theorem PathSubdivision.splicePoint_cell_joined
    {source target : Y}
    {cover :
      StrictLowerStarCover compactSet criticalSet energy level}
    {path : Path source target}
    (subdivision : PathSubdivision cover path)
    (hpath : ∀ parameter, path parameter ∈ compactSet)
    {cutoff index : ℕ}
    (hindex : index < cutoff)
    (htimes : subdivision.times cutoff = 1)
    (hsource : source ∈ strictLowerSet compactSet energy level)
    (htarget : target ∈ strictLowerSet compactSet energy level) :
    JoinedIn (strictLowerSet compactSet energy level)
      (subdivision.splicePoint cutoff index)
      (subdivision.splicePoint cutoff (index + 1)) := by
  cases hcell : subdivision.cell index with
  | none =>
      rw [subdivision.splicePoint_left_of_none hindex hcell,
        subdivision.splicePoint_right_of_none hindex hcell]
      exact subdivision.lower_cell_joined hpath index hcell
  | some point =>
      exact subdivision.critical_cell_joined index point hcell
        (subdivision.splicePoint_lower
          hpath htimes hsource htarget)
        (subdivision.splicePoint_lower
          hpath htimes hsource htarget)
        (subdivision.splicePoint_left_region hindex point hcell)
        (subdivision.splicePoint_right_region hindex point hcell)

theorem PathSubdivision.splicePoint_joined_to
    {source target : Y}
    {cover :
      StrictLowerStarCover compactSet criticalSet energy level}
    {path : Path source target}
    (subdivision : PathSubdivision cover path)
    (hpath : ∀ parameter, path parameter ∈ compactSet)
    {cutoff count : ℕ}
    (hcount : count ≤ cutoff)
    (htimes : subdivision.times cutoff = 1)
    (hsource : source ∈ strictLowerSet compactSet energy level)
    (htarget : target ∈ strictLowerSet compactSet energy level) :
    JoinedIn (strictLowerSet compactSet energy level)
      (subdivision.splicePoint cutoff 0)
      (subdivision.splicePoint cutoff count) := by
  induction count with
  | zero =>
      exact JoinedIn.refl
        (subdivision.splicePoint_lower hpath htimes hsource htarget)
  | succ count ih =>
      have hprevious : count ≤ cutoff := by omega
      have hstrict : count < cutoff := by omega
      exact (ih hprevious).trans
        (subdivision.splicePoint_cell_joined
          hpath hstrict htimes hsource htarget)

theorem PathSubdivision.joined
    {source target : Y}
    {cover :
      StrictLowerStarCover compactSet criticalSet energy level}
    {path : Path source target}
    (subdivision : PathSubdivision cover path)
    (hpath : ∀ parameter, path parameter ∈ compactSet)
    {cutoff : ℕ}
    (htimes : subdivision.times cutoff = 1)
    (hsource : source ∈ strictLowerSet compactSet energy level)
    (htarget : target ∈ strictLowerSet compactSet energy level) :
    JoinedIn (strictLowerSet compactSet energy level)
      source target := by
  have hjoined :=
    subdivision.splicePoint_joined_to
      hpath (cutoff := cutoff) (count := cutoff) le_rfl
      htimes hsource htarget
  simpa [subdivision.times_zero, htimes] using hjoined

end StrictLowerStarCover

omit [FirstCountableTopology X] in
theorem nonempty_strictLowerStarCover
    {Y : Type*} [MetricSpace Y]
    {compactSet criticalSet : Set Y} {energy : Y → ℝ}
    {level : ℝ}
    (hcriticalCompact : IsCompact criticalSet)
    (hlinks : ∀ point ∈ criticalSet,
      StrictLowerLinkConnectedAt compactSet energy level point) :
    Nonempty
      (StrictLowerStarCover compactSet criticalSet energy level) := by
  classical
  let neighborhoods :
      ∀ point : criticalSet,
        StrictLowerLinkNeighborhood compactSet energy level point.1 :=
    fun point =>
      Classical.choice
        ((hlinks point.1 point.2).exists_neighborhood
          Set.univ isOpen_univ (Set.mem_univ point.1))
  have hcover :
      criticalSet ⊆
        ⋃ point : criticalSet, (neighborhoods point).core := by
    intro point hpoint
    apply Set.mem_iUnion.2
    exact ⟨⟨point, hpoint⟩,
      (neighborhoods ⟨point, hpoint⟩).point_mem_core⟩
  obtain ⟨radius, hradius, hball⟩ :=
    lebesgue_number_lemma_of_metric
      hcriticalCompact
      (fun point : criticalSet => (neighborhoods point).core_open)
      hcover
  let owner : criticalSet → criticalSet :=
    fun point => Classical.choose (hball point.1 point.2)
  have hownerBall : ∀ point : criticalSet,
      Metric.ball point.1 radius ⊆
        (neighborhoods (owner point)).core :=
    fun point => Classical.choose_spec (hball point.1 point.2)
  have hanchorExists : ∀ point : criticalSet,
      ∃ anchor,
        anchor ∈ strictLowerSet compactSet energy level ∧
        anchor ∈ Metric.ball point.1 (radius / 4) := by
    intro point
    have hquarter : 0 < radius / 4 := by positivity
    obtain ⟨inner, _hinner, hinnerBall, hlower, _hjoined⟩ :=
      hlinks point.1 point.2
        (Metric.ball point.1 (radius / 4))
        (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self hquarter))
    obtain ⟨anchor, hanchorInner, hanchorLower⟩ := hlower
    exact ⟨anchor, hanchorLower, hinnerBall hanchorInner⟩
  let anchor : criticalSet → Y :=
    fun point => Classical.choose (hanchorExists point)
  exact ⟨{
    neighborhoods := neighborhoods
    radius := radius
    radius_pos := hradius
    owner := owner
    owner_ball := hownerBall
    anchor := anchor
    anchor_lower := fun point =>
      (Classical.choose_spec (hanchorExists point)).1
    anchor_ball := fun point =>
      (Classical.choose_spec (hanchorExists point)).2 }⟩

omit [FirstCountableTopology X] in
theorem exists_strictLower_bypass_neighborhood
    {Y : Type*} [MetricSpace Y]
    {compactSet criticalSet : Set Y} {energy : Y → ℝ}
    {level : ℝ}
    (hcriticalCompact : IsCompact criticalSet)
    (hcontinuousEnergy : ContinuousOn energy compactSet)
    (hlinks : ∀ point ∈ criticalSet,
      StrictLowerLinkConnectedAt compactSet energy level point) :
    ∃ neighborhood : Set Y,
      IsOpen neighborhood ∧
      criticalSet ⊆ neighborhood ∧
      ∀ ⦃source target⦄,
        source ∈ strictLowerSet compactSet energy level →
        target ∈ strictLowerSet compactSet energy level →
        JoinedIn
          (strictLowerSet compactSet energy level ∪
            (compactSet ∩ neighborhood))
          source target →
        JoinedIn
          (strictLowerSet compactSet energy level)
          source target := by
  classical
  let cover :=
    Classical.choice
      (nonempty_strictLowerStarCover hcriticalCompact hlinks)
  refine ⟨cover.neighborhood, cover.neighborhood_open,
    cover.criticalSet_subset_neighborhood, ?_⟩
  intro source target hsource htarget hjoined
  let path : Path source target := hjoined.somePath
  have hpathImage : ∀ parameter,
      path parameter ∈
        strictLowerSet compactSet energy level ∪
          (compactSet ∩ cover.neighborhood) :=
    fun parameter => hjoined.somePath_mem parameter
  have hpath : ∀ parameter, path parameter ∈ compactSet := by
    intro parameter
    rcases hpathImage parameter with hlower | hnear
    · exact hlower.1
    · exact hnear.1
  let subdivision :=
    Classical.choice
      (cover.nonempty_pathSubdivision
        path hpath hcontinuousEnergy hpathImage)
  obtain ⟨cutoff, hcutoff⟩ := subdivision.eventually_one
  exact subdivision.joined hpath (hcutoff cutoff le_rfl) hsource htarget

noncomputable def CriticalLevelLowerLinkSplicing
    {compactSet : Set X} {replacement : X → X} {energy : X → ℝ}
    (family : OneParameterFamily compactSet replacement energy)
    (critical : X → Prop) (level : ℝ) : Prop :=
  (∀ point, point ∈ compactSet → critical point →
      energy point = level →
      StrictLowerLinkConnectedAt compactSet energy level point) →
    ∃ detour, family.width detour < level

omit [FirstCountableTopology X] in
theorem exists_disconnected_strictLowerLink_at_sInf
    {compactSet : Set X} {replacement : X → X} {energy : X → ℝ}
    (family : OneParameterFamily compactSet replacement energy)
    [Nonempty family.Sweep]
    (critical : X → Prop)
    (lower : ℝ) (hlower : ∀ sweep, lower ≤ family.width sweep)
    (hsplice :
      CriticalLevelLowerLinkSplicing family critical
        (sInf (Set.range family.width))) :
    ∃ point ∈ compactSet,
      critical point ∧
      energy point = sInf (Set.range family.width) ∧
      ¬StrictLowerLinkConnectedAt compactSet energy
        (sInf (Set.range family.width)) point := by
  let widths : Set ℝ := Set.range family.width
  have hwidthsBounded : BddBelow widths := by
    rw [bddBelow_def]
    exact ⟨lower, fun value hvalue => by
      obtain ⟨sweep, rfl⟩ := hvalue
      exact hlower sweep⟩
  have hnotBelow : ∀ sweep, sInf widths ≤ family.width sweep := by
    intro sweep
    exact csInf_le hwidthsBounded ⟨sweep, rfl⟩
  by_contra hnone
  have hall :
      ∀ point, point ∈ compactSet → critical point →
        energy point = sInf widths →
        StrictLowerLinkConnectedAt compactSet energy
          (sInf widths) point := by
    intro point hpoint hcritical henergy
    by_contra hlink
    exact hnone ⟨point, hpoint, hcritical, henergy, hlink⟩
  obtain ⟨detour, hdetour⟩ := hsplice hall
  exact (not_lt_of_ge (hnotBelow detour)) hdetour

theorem exists_replacement_localization
    {compactSet : Set X} {replacement : X → X} {energy : X → ℝ}
    {critical : X → Prop} {level : ℝ} {neighborhood : Set X}
    (hcompact : IsCompact compactSet)
    (hcontinuousReplacement : ContinuousOn replacement compactSet)
    (hcontinuousEnergy : ContinuousOn energy compactSet)
    (hmaps : MapsTo replacement compactSet compactSet)
    (hnonincreasing : ∀ point ∈ compactSet,
      energy (replacement point) ≤ energy point)
    (hcritical : ∀ point ∈ compactSet,
      critical point ↔ energy (replacement point) = energy point)
    (hfix : ∀ point ∈ compactSet, critical point →
      replacement point = point)
    (hneighborhood : IsOpen neighborhood)
    (hcriticalNeighborhood : ∀ point ∈ compactSet,
      critical point → energy point = level → point ∈ neighborhood) :
    ∃ epsilon > 0, ∀ point ∈ compactSet,
      energy point < level + epsilon →
      level ≤ energy (replacement point) →
      replacement point ∈ neighborhood := by
  by_contra hfailure
  have hcounter : ∀ index : ℕ,
      ∃ point ∈ compactSet,
        energy point < level + (1 : ℝ) / (index + 1) ∧
        level ≤ energy (replacement point) ∧
        replacement point ∉ neighborhood := by
    intro index
    have hepsilon : 0 < (1 : ℝ) / (index + 1) := by positivity
    by_contra hnone
    apply hfailure
    refine ⟨(1 : ℝ) / (index + 1), hepsilon, ?_⟩
    intro point hpoint hupper hlower
    by_contra houtside
    exact hnone ⟨point, hpoint, hupper, hlower, houtside⟩
  choose point hpointMem hpointUpper hreplacementLower
      hreplacementOutside using hcounter
  have hpointLower : ∀ index, level ≤ energy (point index) := by
    intro index
    exact (hreplacementLower index).trans
      (hnonincreasing _ (hpointMem index))
  have htendstoUpper :
      Tendsto (fun index : ℕ =>
        level + (1 : ℝ) / (index + 1)) atTop (𝓝 level) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have henergyPoint :
      Tendsto (fun index => energy (point index)) atTop (𝓝 level) :=
    tendsto_const_nhds.squeeze' htendstoUpper
      (Eventually.of_forall hpointLower)
      (Eventually.of_forall fun index => (hpointUpper index).le)
  have henergyReplacement :
      Tendsto (fun index => energy (replacement (point index)))
        atTop (𝓝 level) :=
    tendsto_const_nhds.squeeze' henergyPoint
      (Eventually.of_forall hreplacementLower)
      (Eventually.of_forall fun index =>
        hnonincreasing _ (hpointMem index))
  obtain ⟨limit, hlimitMem, subsequence, hsubsequence, hpointLimit⟩ :=
    hcompact.tendsto_subseq hpointMem
  have hpointWithin :
      Tendsto (fun index => point (subsequence index))
        atTop (𝓝[compactSet] limit) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by
        change Tendsto (point ∘ subsequence) atTop (𝓝 limit)
        exact hpointLimit,
      Eventually.of_forall fun index => hpointMem (subsequence index)⟩
  have henergyLimit :
      Tendsto (fun index => energy (point (subsequence index)))
        atTop (𝓝 (energy limit)) :=
    (hcontinuousEnergy limit hlimitMem).tendsto.comp hpointWithin
  have hlimitEnergy : energy limit = level :=
    tendsto_nhds_unique henergyLimit
      (henergyPoint.comp hsubsequence.tendsto_atTop)
  have hreplacementWithin :
      Tendsto (fun index => replacement (point (subsequence index)))
        atTop (𝓝[compactSet] (replacement limit)) :=
    (hcontinuousReplacement limit hlimitMem).tendsto_nhdsWithin hmaps |>.comp
      hpointWithin
  have henergyReplacementLimit :
      Tendsto
        (fun index => energy (replacement (point (subsequence index))))
        atTop (𝓝 (energy (replacement limit))) :=
    (hcontinuousEnergy (replacement limit) (hmaps hlimitMem)).tendsto.comp
      hreplacementWithin
  have hreplacementEnergy : energy (replacement limit) = level :=
    tendsto_nhds_unique henergyReplacementLimit
      (henergyReplacement.comp hsubsequence.tendsto_atTop)
  have hlimitCritical : critical limit :=
    (hcritical limit hlimitMem).2 (by
      rw [hreplacementEnergy, hlimitEnergy])
  have hlimitFixed : replacement limit = limit :=
    hfix limit hlimitMem hlimitCritical
  have hlimitNeighborhood : replacement limit ∈ neighborhood := by
    rw [hlimitFixed]
    exact hcriticalNeighborhood limit hlimitMem hlimitCritical hlimitEnergy
  have heventuallyNeighborhood :
      ∀ᶠ index in atTop,
        replacement (point (subsequence index)) ∈ neighborhood := by
    have hreplacementLimit :
        Tendsto (fun index => replacement (point (subsequence index)))
          atTop (𝓝 (replacement limit)) := by
      exact tendsto_nhdsWithin_iff.mp hreplacementWithin |>.1
    exact hreplacementLimit (hneighborhood.mem_nhds hlimitNeighborhood)
  obtain ⟨index, hinside⟩ := heventuallyNeighborhood.exists
  exact (hreplacementOutside (subsequence index)) hinside

omit [FirstCountableTopology X] in
theorem isCompact_criticalLevelSet
    [T2Space X]
    {compactSet : Set X} {replacement : X → X} {energy : X → ℝ}
    {critical : X → Prop} {level : ℝ}
    (hcompact : IsCompact compactSet)
    (hcontinuousReplacement : ContinuousOn replacement compactSet)
    (hcontinuousEnergy : ContinuousOn energy compactSet)
    (hmaps : MapsTo replacement compactSet compactSet)
    (hcritical : ∀ point ∈ compactSet,
      critical point ↔ energy (replacement point) = energy point) :
    IsCompact
      {point | point ∈ compactSet ∧
        critical point ∧ energy point = level} := by
  letI : CompactSpace compactSet :=
    isCompact_iff_compactSpace.mp hcompact
  let equalSet : Set compactSet :=
    {point |
      energy (replacement point.1) = energy point.1 ∧
        energy point.1 = level}
  have hreplacementEnergy :
      Continuous (fun point : compactSet =>
        energy (replacement point.1)) :=
    hcontinuousEnergy.comp_continuous
      hcontinuousReplacement.restrict
      (fun point => hmaps point.2)
  have henergy :
      Continuous (fun point : compactSet => energy point.1) :=
    hcontinuousEnergy.restrict
  have hequalClosed : IsClosed equalSet := by
    exact (isClosed_eq hreplacementEnergy henergy).inter
      (isClosed_eq henergy continuous_const)
  have hequalCompact : IsCompact equalSet :=
    hequalClosed.isCompact
  have himageCompact :
      IsCompact ((fun point : compactSet => point.1) '' equalSet) :=
    hequalCompact.image continuous_subtype_val
  convert himageCompact using 1
  ext point
  constructor
  · rintro ⟨hpoint, hpointCritical, hpointEnergy⟩
    refine ⟨⟨point, hpoint⟩, ?_, rfl⟩
    exact ⟨(hcritical point hpoint).1 hpointCritical, hpointEnergy⟩
  · rintro ⟨pointSubtype, hpointSubtype, rfl⟩
    exact ⟨pointSubtype.2,
      (hcritical pointSubtype.1 pointSubtype.2).2 hpointSubtype.1,
      hpointSubtype.2⟩

theorem exists_nonremovable_critical_at_level
    {compactSet : Set X} {replacement : X → X} {energy : X → ℝ}
    (family : OneParameterFamily compactSet replacement energy)
    (hcompact : IsCompact compactSet)
    (hcontinuousReplacement : ContinuousOn replacement compactSet)
    (hcontinuousEnergy : ContinuousOn energy compactSet)
    (hmaps : MapsTo replacement compactSet compactSet)
    (hnonincreasing : ∀ point ∈ compactSet,
      energy (replacement point) ≤ energy point)
    (critical : X → Prop)
    (hstrict : ∀ point ∈ compactSet, ¬critical point →
      energy (replacement point) < energy point)
    (level : ℝ)
    (hlower : ∀ sweep, level ≤ family.width sweep)
    (hnear : ∀ index : ℕ, ∃ sweep,
      family.width sweep <
        level + (1 : ℝ) / (index + 1)) :
    ∃ point ∈ compactSet,
      critical point ∧ energy point = level ∧
        ¬LocallySweepRemovableAt family level point := by
  choose sweep hsweep using hnear
  let point : ℕ → X := fun index =>
    family.eval (sweep index) (family.maximum (family.replace (sweep index)))
  have hpointMem : ∀ index, point index ∈ compactSet :=
    fun index => family.eval_mem _ _
  have hreplacementEnergy : ∀ index,
      energy (replacement (point index)) =
        family.width (family.replace (sweep index)) := by
    intro index
    unfold point width
    rw [family.replace_eval]
  have hlevelReplacement : ∀ index,
      level ≤ energy (replacement (point index)) := by
    intro index
    rw [hreplacementEnergy]
    exact hlower _
  have hlevelPoint : ∀ index, level ≤ energy (point index) := by
    intro index
    exact (hlevelReplacement index).trans
      (hnonincreasing _ (hpointMem index))
  have hpointUpper : ∀ index,
      energy (point index) <
        level + (1 : ℝ) / (index + 1) := by
    intro index
    exact (family.isMaximum (sweep index)
      (family.maximum (family.replace (sweep index)))).trans_lt
        (hsweep index)
  have htendstoUpper :
      Tendsto (fun index : ℕ =>
        level + (1 : ℝ) / (index + 1)) atTop (𝓝 level) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have henergyPoint :
      Tendsto (fun index => energy (point index)) atTop (𝓝 level) := by
    exact tendsto_const_nhds.squeeze' htendstoUpper
      (Eventually.of_forall hlevelPoint)
      (Eventually.of_forall fun index => (hpointUpper index).le)
  have henergyReplacement :
      Tendsto (fun index => energy (replacement (point index)))
        atTop (𝓝 level) := by
    exact tendsto_const_nhds.squeeze' henergyPoint
      (Eventually.of_forall hlevelReplacement)
      (Eventually.of_forall fun index =>
        hnonincreasing _ (hpointMem index))
  obtain ⟨limit, hlimitMem, subsequence, hsubsequence, hpointLimit⟩ :=
    hcompact.tendsto_subseq hpointMem
  have henergyLimit :
      Tendsto (fun index => energy (point (subsequence index)))
        atTop (𝓝 (energy limit)) := by
    have hwithin :
        Tendsto (fun index => point (subsequence index))
          atTop (𝓝[compactSet] limit) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨by
          change Tendsto (point ∘ subsequence) atTop (𝓝 limit)
          exact hpointLimit,
        Eventually.of_forall fun index =>
        hpointMem (subsequence index)⟩
    exact (hcontinuousEnergy limit hlimitMem).tendsto.comp hwithin
  have henergyLimitLevel :
      Tendsto (fun index => energy (point (subsequence index)))
        atTop (𝓝 level) :=
    henergyPoint.comp hsubsequence.tendsto_atTop
  have hlimitEnergy : energy limit = level :=
    tendsto_nhds_unique henergyLimit henergyLimitLevel
  have hreplacementLimit :
      Tendsto (fun index => energy (replacement (point (subsequence index))))
        atTop (𝓝 (energy (replacement limit))) := by
    have hwithin :
        Tendsto (fun index => point (subsequence index))
          atTop (𝓝[compactSet] limit) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨by
          change Tendsto (point ∘ subsequence) atTop (𝓝 limit)
          exact hpointLimit,
        Eventually.of_forall fun index =>
        hpointMem (subsequence index)⟩
    have hreplacementWithin :
        Tendsto (fun index => replacement (point (subsequence index)))
          atTop (𝓝[compactSet] (replacement limit)) :=
      (hcontinuousReplacement limit hlimitMem).tendsto_nhdsWithin hmaps |>.comp
        hwithin
    exact (hcontinuousEnergy (replacement limit) (hmaps hlimitMem)).tendsto.comp
      hreplacementWithin
  have hreplacementLimitLevel :
      Tendsto (fun index => energy (replacement (point (subsequence index))))
        atTop (𝓝 level) :=
    henergyReplacement.comp hsubsequence.tendsto_atTop
  have hlimitReplacement :
      energy (replacement limit) = level :=
    tendsto_nhds_unique hreplacementLimit hreplacementLimitLevel
  have hcritical : critical limit := by
    by_contra hnotCritical
    have hdecrease := hstrict limit hlimitMem hnotCritical
    rw [hlimitEnergy, hlimitReplacement] at hdecrease
    exact lt_irrefl level hdecrease
  have hnotRemovable : ¬LocallySweepRemovableAt family level limit := by
    rintro ⟨neighborhood, hneighborhood, epsilon, hepsilon, hremove⟩
    have hpointsEventually :
        ∀ᶠ index in atTop,
          point (subsequence index) ∈ neighborhood :=
      hpointLimit hneighborhood
    have hepsilonEventually :
        ∀ᶠ index in atTop,
          (1 : ℝ) / (subsequence index + 1) < epsilon := by
      have htendsto :
          Tendsto (fun index =>
            (1 : ℝ) / (subsequence index + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          hsubsequence.tendsto_atTop
      exact (tendsto_order.1 htendsto).2 _ hepsilon
    obtain ⟨index, hpointNeighborhood, hepsilonIndex⟩ :=
      (hpointsEventually.and hepsilonEventually).exists
    obtain ⟨detour, hdetour⟩ :=
      hremove (sweep (subsequence index)) hpointNeighborhood
        ((hsweep (subsequence index)).trans_le (by
          linarith))
    exact (not_lt_of_ge (hlower detour)) hdetour
  exact ⟨limit, hlimitMem, hcritical, hlimitEnergy, hnotRemovable⟩

theorem exists_critical_at_level
    {compactSet : Set X} {replacement : X → X} {energy : X → ℝ}
    (family : OneParameterFamily compactSet replacement energy)
    (hcompact : IsCompact compactSet)
    (hcontinuousReplacement : ContinuousOn replacement compactSet)
    (hcontinuousEnergy : ContinuousOn energy compactSet)
    (hmaps : MapsTo replacement compactSet compactSet)
    (hnonincreasing : ∀ point ∈ compactSet,
      energy (replacement point) ≤ energy point)
    (critical : X → Prop)
    (hstrict : ∀ point ∈ compactSet, ¬critical point →
      energy (replacement point) < energy point)
    (level : ℝ)
    (hlower : ∀ sweep, level ≤ family.width sweep)
    (hnear : ∀ index : ℕ, ∃ sweep,
      family.width sweep <
        level + (1 : ℝ) / (index + 1)) :
    ∃ point ∈ compactSet, critical point ∧ energy point = level := by
  obtain ⟨point, hpoint, hcritical, henergy, _⟩ :=
    family.exists_nonremovable_critical_at_level
      hcompact hcontinuousReplacement hcontinuousEnergy hmaps
        hnonincreasing critical hstrict level hlower hnear
  exact ⟨point, hpoint, hcritical, henergy⟩

theorem exists_nonremovable_critical_at_sInf
    {compactSet : Set X} {replacement : X → X} {energy : X → ℝ}
    (family : OneParameterFamily compactSet replacement energy)
    [Nonempty family.Sweep]
    (hcompact : IsCompact compactSet)
    (hcontinuousReplacement : ContinuousOn replacement compactSet)
    (hcontinuousEnergy : ContinuousOn energy compactSet)
    (hmaps : MapsTo replacement compactSet compactSet)
    (hnonincreasing : ∀ point ∈ compactSet,
      energy (replacement point) ≤ energy point)
    (critical : X → Prop)
    (hstrict : ∀ point ∈ compactSet, ¬critical point →
      energy (replacement point) < energy point)
    (lower : ℝ) (hlower : ∀ sweep, lower ≤ family.width sweep) :
    ∃ point ∈ compactSet,
      critical point ∧
        energy point = sInf (Set.range family.width) ∧
          ¬LocallySweepRemovableAt family
            (sInf (Set.range family.width)) point := by
  let widths : Set ℝ := Set.range family.width
  have hwidthsNonempty : widths.Nonempty := by
    let sweep : family.Sweep :=
      Classical.choice (inferInstance : Nonempty family.Sweep)
    exact ⟨family.width sweep, ⟨sweep, rfl⟩⟩
  have hwidthsBounded : BddBelow widths := by
    rw [bddBelow_def]
    exact ⟨lower, fun value hvalue => by
      obtain ⟨sweep, rfl⟩ := hvalue
      exact hlower sweep⟩
  have hinfLower : ∀ sweep,
      sInf widths ≤ family.width sweep := by
    intro sweep
    exact csInf_le hwidthsBounded ⟨sweep, rfl⟩
  have hnear : ∀ index : ℕ, ∃ sweep,
      family.width sweep <
        sInf widths + (1 : ℝ) / (index + 1) := by
    intro index
    have hepsilon : 0 < (1 : ℝ) / (index + 1) := by
      positivity
    have hinfLt :
        sInf widths <
          sInf widths + (1 : ℝ) / (index + 1) := by
      linarith
    obtain ⟨value, hvalue, hvalueLt⟩ :=
      exists_lt_of_csInf_lt hwidthsNonempty hinfLt
    obtain ⟨sweep, rfl⟩ := hvalue
    exact ⟨sweep, hvalueLt⟩
  simpa only [widths] using
    family.exists_nonremovable_critical_at_level
      hcompact hcontinuousReplacement hcontinuousEnergy hmaps
        hnonincreasing critical hstrict (sInf widths) hinfLower hnear

theorem exists_critical_at_sInf
    {compactSet : Set X} {replacement : X → X} {energy : X → ℝ}
    (family : OneParameterFamily compactSet replacement energy)
    [Nonempty family.Sweep]
    (hcompact : IsCompact compactSet)
    (hcontinuousReplacement : ContinuousOn replacement compactSet)
    (hcontinuousEnergy : ContinuousOn energy compactSet)
    (hmaps : MapsTo replacement compactSet compactSet)
    (hnonincreasing : ∀ point ∈ compactSet,
      energy (replacement point) ≤ energy point)
    (critical : X → Prop)
    (hstrict : ∀ point ∈ compactSet, ¬critical point →
      energy (replacement point) < energy point)
    (lower : ℝ) (hlower : ∀ sweep, lower ≤ family.width sweep) :
    ∃ point ∈ compactSet, critical point ∧
      energy point = sInf (Set.range family.width) := by
  obtain ⟨point, hpoint, hcritical, henergy, _⟩ :=
    family.exists_nonremovable_critical_at_sInf
      hcompact hcontinuousReplacement hcontinuousEnergy hmaps
        hnonincreasing critical hstrict lower hlower
  exact ⟨point, hpoint, hcritical, henergy⟩

end OneParameterFamily

namespace EndpointSweep

noncomputable def toPath
    {compactSet : Set X} {energy : X → ℝ} {initial : X}
    (sweep : EndpointSweep compactSet energy initial) :
    Path initial (sweep.toFun 1) :=
  Path.mk
    ⟨sweep.toFun, sweep.continuous_toFun⟩
    sweep.source_eq rfl

noncomputable def ofJoinedInStrictLower
    {compactSet : Set X} {energy : X → ℝ}
    {initial target : X} {level : ℝ}
    (hjoined :
      JoinedIn
        (OneParameterFamily.strictLowerSet compactSet energy level)
        initial target)
    (htarget : energy target = 0) :
    EndpointSweep compactSet energy initial where
  toFun := hjoined.somePath
  continuous_toFun := hjoined.somePath.continuous
  mem_compactSet := fun parameter =>
    (hjoined.somePath_mem parameter).1
  source_eq := by simp
  target_energy_eq_zero := by simpa using htarget

omit [FirstCountableTopology X] in
theorem ofJoinedInStrictLower_energy_lt
    {compactSet : Set X} {energy : X → ℝ}
    {initial target : X} {level : ℝ}
    (hjoined :
      JoinedIn
        (OneParameterFamily.strictLowerSet compactSet energy level)
        initial target)
    (htarget : energy target = 0)
    (parameter : unitInterval) :
    energy
        ((ofJoinedInStrictLower hjoined htarget).toFun parameter) <
      level :=
  (hjoined.somePath_mem parameter).2

noncomputable def oneParameterFamily
    {compactSet : Set X} {replacement : X → X} {energy : X → ℝ}
    {initial : X}
    (hcontinuousReplacement : ContinuousOn replacement compactSet)
    (hcontinuousEnergy : ContinuousOn energy compactSet)
    (hmaps : MapsTo replacement compactSet compactSet)
    (hfix : replacement initial = initial)
    (hnonnegative : ∀ point ∈ compactSet, 0 ≤ energy point)
    (hnonincreasing : ∀ point ∈ compactSet,
      energy (replacement point) ≤ energy point) :
    OneParameterFamily compactSet replacement energy := by
  let replace :
      EndpointSweep compactSet energy initial →
        EndpointSweep compactSet energy initial := fun sweep => {
    toFun := fun parameter => replacement (sweep.toFun parameter)
    continuous_toFun :=
      hcontinuousReplacement.comp_continuous sweep.continuous_toFun
        sweep.mem_compactSet
    mem_compactSet := fun parameter => hmaps (sweep.mem_compactSet parameter)
    source_eq := by rw [sweep.source_eq, hfix]
    target_energy_eq_zero := by
      have hle :=
        hnonincreasing (sweep.toFun 1) (sweep.mem_compactSet 1)
      have hzero := sweep.target_energy_eq_zero
      have hnonnegativeTarget :=
        hnonnegative (replacement (sweep.toFun 1))
          (hmaps (sweep.mem_compactSet 1))
      linarith }
  have hmaximum :
      ∀ sweep : EndpointSweep compactSet energy initial,
        ∃ maximum : unitInterval,
          ∀ parameter,
            energy (sweep.toFun parameter) ≤
              energy (sweep.toFun maximum) := by
    intro sweep
    have hcontinuous :
        Continuous (fun parameter => energy (sweep.toFun parameter)) :=
      hcontinuousEnergy.comp_continuous sweep.continuous_toFun
        sweep.mem_compactSet
    obtain ⟨maximum, _, hmax⟩ :=
      isCompact_univ.exists_isMaxOn
        (Set.univ_nonempty : (Set.univ : Set unitInterval).Nonempty)
        hcontinuous.continuousOn
    exact ⟨maximum, fun parameter => hmax (Set.mem_univ parameter)⟩
  exact {
    Sweep := EndpointSweep compactSet energy initial
    eval := fun sweep => sweep.toFun
    continuous_eval := fun sweep => sweep.continuous_toFun
    eval_mem := fun sweep => sweep.mem_compactSet
    maximum := fun sweep => Classical.choose (hmaximum sweep)
    isMaximum := fun sweep =>
      Classical.choose_spec (hmaximum sweep)
    replace := replace
    replace_eval := fun _ _ => rfl }

theorem oneParameterFamily_criticalLevelLowerLinkSplicing
    {Y : Type*} [MetricSpace Y]
    {compactSet : Set Y} {replacement : Y → Y} {energy : Y → ℝ}
    {initial : Y}
    (hcompact : IsCompact compactSet)
    (hcontinuousReplacement : ContinuousOn replacement compactSet)
    (hcontinuousEnergy : ContinuousOn energy compactSet)
    (hmaps : MapsTo replacement compactSet compactSet)
    (hfixInitial : replacement initial = initial)
    (hnonnegative : ∀ point ∈ compactSet, 0 ≤ energy point)
    (hnonincreasing : ∀ point ∈ compactSet,
      energy (replacement point) ≤ energy point)
    (critical : Y → Prop)
    (hcritical : ∀ point ∈ compactSet,
      critical point ↔ energy (replacement point) = energy point)
    (hfixCritical : ∀ point ∈ compactSet, critical point →
      replacement point = point)
    [Nonempty (EndpointSweep compactSet energy initial)]
    (hlevelPositive :
      0 <
        sInf
          (Set.range
            (oneParameterFamily
              hcontinuousReplacement hcontinuousEnergy hmaps
                hfixInitial hnonnegative hnonincreasing).width))
    (hinitialLower :
      initial ∈
        OneParameterFamily.strictLowerSet compactSet energy
          (sInf
            (Set.range
              (oneParameterFamily
                hcontinuousReplacement hcontinuousEnergy hmaps
                  hfixInitial hnonnegative hnonincreasing).width))) :
    OneParameterFamily.CriticalLevelLowerLinkSplicing
      (oneParameterFamily
        hcontinuousReplacement hcontinuousEnergy hmaps
          hfixInitial hnonnegative hnonincreasing)
      critical
      (sInf
        (Set.range
          (oneParameterFamily
            hcontinuousReplacement hcontinuousEnergy hmaps
              hfixInitial hnonnegative hnonincreasing).width)) := by
  let family :=
    oneParameterFamily
      hcontinuousReplacement hcontinuousEnergy hmaps
        hfixInitial hnonnegative hnonincreasing
  let level := sInf (Set.range family.width)
  letI : Nonempty family.Sweep := by
    change Nonempty (EndpointSweep compactSet energy initial)
    infer_instance
  change OneParameterFamily.CriticalLevelLowerLinkSplicing
    family critical level
  intro hlinks
  let criticalSet : Set Y :=
    {point | point ∈ compactSet ∧
      critical point ∧ energy point = level}
  have hcriticalCompact : IsCompact criticalSet := by
    exact OneParameterFamily.isCompact_criticalLevelSet
      hcompact hcontinuousReplacement hcontinuousEnergy
        hmaps hcritical
  have hcriticalLinks :
      ∀ point ∈ criticalSet,
        OneParameterFamily.StrictLowerLinkConnectedAt
          compactSet energy level point := by
    intro point hpoint
    exact hlinks point hpoint.1 hpoint.2.1 hpoint.2.2
  obtain ⟨neighborhood, hneighborhoodOpen,
      hcriticalNeighborhood, hbypass⟩ :=
    OneParameterFamily.exists_strictLower_bypass_neighborhood
      (compactSet := compactSet) (criticalSet := criticalSet)
      (energy := energy) (level := level)
      hcriticalCompact hcontinuousEnergy hcriticalLinks
  obtain ⟨epsilon, hepsilon, hlocalize⟩ :=
    OneParameterFamily.exists_replacement_localization
      hcompact hcontinuousReplacement hcontinuousEnergy hmaps
        hnonincreasing hcritical hfixCritical
        hneighborhoodOpen (by
          intro point hpoint hpointCritical hpointEnergy
          exact hcriticalNeighborhood
            ⟨hpoint, hpointCritical, hpointEnergy⟩)
  have hwidthsNonempty : (Set.range family.width).Nonempty :=
    Set.range_nonempty _
  have hlevelLt : level < level + epsilon := by
    linarith
  obtain ⟨value, ⟨sweep, rfl⟩, hsweep⟩ :=
    exists_lt_of_csInf_lt hwidthsNonempty hlevelLt
  change EndpointSweep compactSet energy initial at sweep
  let replacedSweep :
      EndpointSweep compactSet energy initial :=
    family.replace sweep
  let target := replacedSweep.toFun 1
  have htargetLower :
      target ∈
        OneParameterFamily.strictLowerSet compactSet energy level := by
    refine ⟨replacedSweep.mem_compactSet 1, ?_⟩
    have htargetEnergy : energy target = 0 := by
      simpa [target] using replacedSweep.target_energy_eq_zero
    change energy target < level
    rw [htargetEnergy]
    exact hlevelPositive
  have hpathImage : ∀ parameter,
      replacedSweep.toFun parameter ∈
        OneParameterFamily.strictLowerSet compactSet energy level ∪
          (compactSet ∩ neighborhood) := by
    intro parameter
    have hsweepEnergy :
        energy (sweep.toFun parameter) < level + epsilon :=
      (family.isMaximum sweep parameter).trans_lt hsweep
    have hreplacedCompact :=
      replacedSweep.mem_compactSet parameter
    have hreplacedEq :
        replacedSweep.toFun parameter =
          replacement (sweep.toFun parameter) := by
      rfl
    by_cases hlower :
        energy (replacedSweep.toFun parameter) < level
    · exact Or.inl ⟨hreplacedCompact, hlower⟩
    · apply Or.inr
      refine ⟨hreplacedCompact, ?_⟩
      have hreplacedLower :
          level ≤ energy (replacement (sweep.toFun parameter)) := by
        rw [← hreplacedEq]
        exact le_of_not_gt hlower
      have hlocalized :=
        hlocalize (sweep.toFun parameter)
          (sweep.mem_compactSet parameter)
          hsweepEnergy hreplacedLower
      rw [← hreplacedEq] at hlocalized
      exact hlocalized
  have hjoinedNear :
      JoinedIn
        (OneParameterFamily.strictLowerSet compactSet energy level ∪
          (compactSet ∩ neighborhood))
        initial target := by
    refine ⟨replacedSweep.toPath, ?_⟩
    intro parameter
    exact hpathImage parameter
  have hjoinedLower :
      JoinedIn
        (OneParameterFamily.strictLowerSet compactSet energy level)
        initial target :=
    hbypass hinitialLower htargetLower hjoinedNear
  let detour : family.Sweep :=
    EndpointSweep.ofJoinedInStrictLower
      hjoinedLower replacedSweep.target_energy_eq_zero
  refine ⟨detour, family.width_lt_of_forall_energy_lt detour level ?_⟩
  intro parameter
  exact EndpointSweep.ofJoinedInStrictLower_energy_lt
    hjoinedLower replacedSweep.target_energy_eq_zero parameter

end EndpointSweep

end AbstractMountainPass

end Submission.SphereTheorem
