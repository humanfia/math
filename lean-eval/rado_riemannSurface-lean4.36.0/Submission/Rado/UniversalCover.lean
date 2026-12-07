import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic
import Submission.Rado.UniversalCoverBase

namespace Submission.Rado

open Bundle CategoryTheory Complex Filter Metric Set TopologicalSpace Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

namespace TwoDisksData.UniversalCoverSpace

variable {data : TwoDisksData X}

abbrev CoverFiber (y : data.Y) :=
  Path.Homotopic.Quotient data.universalCoverBase y

instance coverFiberTopologicalSpace (y : data.Y) : TopologicalSpace (CoverFiber y) := ⊥

instance coverFiberDiscreteTopology (y : data.Y) : DiscreteTopology (CoverFiber y) := ⟨rfl⟩

def defaultCoverFiber (y : data.Y) : CoverFiber y := by
  letI : ConnectedSpace data.Y := data.connectedSpace_Y
  letI : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace ℂ X
  letI : LocallyPathConnectedSpace data.Y :=
    data.isOpen_Y.locallyPathConnectedSpace
  letI : PathConnectedSpace data.Y := PathConnectedSpace.of_locallyPathConnectedSpace
  exact Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath data.universalCoverBase y)

instance coverFiberNonempty (y : data.Y) : Nonempty (CoverFiber y) :=
  ⟨defaultCoverFiber y⟩

def sheetRoot (y : data.Y) (pathClass : CoverFiber y) : data.UniversalCoverSpace :=
  ⟨y, pathClass⟩

def fiberCoordinate (y : data.Y) (q : data.UniversalCoverSpace) : CoverFiber y :=
  by
    classical
    exact if hq : q.proj ∈ (diskAtBase y).chart.source then
      q.2.trans ((diskAtBase y).localClass hq (diskAtBase y).mem_source)
    else defaultCoverFiber y

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem fiberCoordinate_of_mem (y : data.Y) (q : data.UniversalCoverSpace)
    (hq : q.proj ∈ (diskAtBase y).chart.source) :
    fiberCoordinate y q =
      q.2.trans ((diskAtBase y).localClass hq (diskAtBase y).mem_source) := by
  rw [fiberCoordinate, dif_pos hq]

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem fiberCoordinate_eq_of_mem_pathChartSource (y : data.Y) (pathClass : CoverFiber y)
    {q : data.UniversalCoverSpace} (hq : q ∈ (sheetRoot y pathClass).pathChartSource) :
    fiberCoordinate y q = pathClass := by
  rcases hq with ⟨hqSource, hqClass⟩
  rw [fiberCoordinate_of_mem y q hqSource, hqClass]
  change (pathClass.trans ((diskAtBase y).localClass (diskAtBase y).mem_source hqSource)).trans
      ((diskAtBase y).localClass hqSource (diskAtBase y).mem_source) = pathClass
  rw [Path.Homotopic.Quotient.trans_assoc,
    (diskAtBase y).localClass_trans (diskAtBase y).mem_source hqSource
      (diskAtBase y).mem_source,
    (diskAtBase y).localClass_self (diskAtBase y).mem_source,
    Path.Homotopic.Quotient.trans_refl]

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem mem_pathChartSource_sheetRoot_fiberCoordinate (y : data.Y)
    {q : data.UniversalCoverSpace} (hq : q.proj ∈ (diskAtBase y).chart.source) :
    q ∈ (sheetRoot y (fiberCoordinate y q)).pathChartSource := by
  change q.1 ∈ (diskAtBase y).chart.source at hq
  refine ⟨hq, ?_⟩
  rw [fiberCoordinate_of_mem y q hq]
  change q.2 =
    (q.2.trans ((diskAtBase y).localClass hq (diskAtBase y).mem_source)).trans
      ((diskAtBase y).localClass (diskAtBase y).mem_source hq)
  have htrans := (diskAtBase y).localClass_trans hq (diskAtBase y).mem_source hq
  have hself := (diskAtBase y).localClass_self hq
  rw [Path.Homotopic.Quotient.trans_assoc]
  exact ((congrArg (q.2.trans ·) (htrans.trans hself)).trans
    (Path.Homotopic.Quotient.trans_refl q.2)).symm

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem fiberCoordinate_isLocallyConstant (y : data.Y) :
    IsLocallyConstant (fun q : proj ⁻¹' (diskAtBase y).chart.source =>
      fiberCoordinate y q.1) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro q
  let root := sheetRoot y (fiberCoordinate y q.1)
  refine ⟨Subtype.val ⁻¹' root.pathChartSource, ?_, ?_, ?_⟩
  · exact root.coverChart.open_source.preimage continuous_subtype_val
  · exact mem_pathChartSource_sheetRoot_fiberCoordinate y q.2
  · intro r hr
    exact fiberCoordinate_eq_of_mem_pathChartSource y (fiberCoordinate y q.1) hr

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem projChart_target (q : data.UniversalCoverSpace) :
    q.projChart.target = q.diskAt.chart.source := by
  rw [projChart, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target]
  apply inter_eq_left.mpr
  intro z hz
  change q.diskAt.chart z ∈ q.coverChart.target
  rw [coverChart_target]
  exact q.diskAt.chart.map_source hz

def trivializationToFun (y : data.Y) (q : data.UniversalCoverSpace) :
    data.Y × CoverFiber y :=
  (q.proj, fiberCoordinate y q)

def trivializationInvFun (y : data.Y) (p : data.Y × CoverFiber y) :
    data.UniversalCoverSpace := by
  classical
  exact if hp : p.1 ∈ (diskAtBase y).chart.source then
    (sheetRoot y p.2).projChart.symm p.1
  else sheetRoot y p.2

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem trivializationInvFun_of_mem (y : data.Y) (p : data.Y × CoverFiber y)
    (hp : p.1 ∈ (diskAtBase y).chart.source) :
    trivializationInvFun y p = (sheetRoot y p.2).projChart.symm p.1 := by
  rw [trivializationInvFun, dif_pos hp]

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem trivialization_left_inv (y : data.Y) {q : data.UniversalCoverSpace}
    (hq : q ∈ proj ⁻¹' (diskAtBase y).chart.source) :
    trivializationInvFun y (trivializationToFun y q) = q := by
  have hq' : q.proj ∈ (diskAtBase y).chart.source := hq
  have hsheet := mem_pathChartSource_sheetRoot_fiberCoordinate y hq
  let root := sheetRoot y (fiberCoordinate y q)
  have hsource : q ∈ root.projChart.source := by
    rw [root.projChart_source]
    exact hsheet
  rw [trivializationToFun,
    trivializationInvFun_of_mem y (q.proj, fiberCoordinate y q) hq']
  change root.projChart.symm q.proj = q
  rw [root.projChart_eq_proj hsource]
  exact root.projChart.left_inv hsource

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem trivialization_right_inv (y : data.Y) {p : data.Y × CoverFiber y}
    (hp : p ∈ (diskAtBase y).chart.source ×ˢ (Set.univ : Set (CoverFiber y))) :
    trivializationToFun y (trivializationInvFun y p) = p := by
  let root := sheetRoot y p.2
  have htarget : p.1 ∈ root.projChart.target := by
    rw [root.projChart_target]
    exact hp.1
  have hsource := root.projChart.map_target htarget
  have hright := root.projChart.right_inv htarget
  have hproj : (root.projChart.symm p.1).proj = p.1 := by
    exact (root.projChart_eq_proj hsource).trans hright
  have hcoordinate : fiberCoordinate y (root.projChart.symm p.1) = p.2 := by
    apply fiberCoordinate_eq_of_mem_pathChartSource y p.2
    rw [← root.projChart_source]
    exact hsource
  rw [trivializationInvFun_of_mem y p hp.1, trivializationToFun]
  exact Prod.ext hproj hcoordinate

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem continuousOn_trivializationToFun (y : data.Y) :
    ContinuousOn (trivializationToFun y)
      (proj ⁻¹' (diskAtBase y).chart.source) := by
  rw [continuousOn_iff_continuous_restrict]
  exact (isLocalHomeomorph_proj.continuous.comp continuous_subtype_val).prodMk
    (fiberCoordinate_isLocallyConstant y).continuous

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem continuousOn_trivializationInvFun (y : data.Y) :
    ContinuousOn (trivializationInvFun y)
      ((diskAtBase y).chart.source ×ˢ (Set.univ : Set (CoverFiber y))) := by
  rw [continuousOn_iff_continuous_restrict, continuous_iff_continuousAt]
  intro p
  let root := sheetRoot y p.1.2
  have htarget : p.1.1 ∈ root.projChart.target := by
    rw [root.projChart_target]
    exact p.2.1
  have hbase : ContinuousAt
      (fun s : (diskAtBase y).chart.source ×ˢ (Set.univ : Set (CoverFiber y)) => s.1.1) p :=
    (continuous_fst.comp continuous_subtype_val).continuousAt
  have hcontinuous : ContinuousAt (fun s :
      (diskAtBase y).chart.source ×ˢ (Set.univ : Set (CoverFiber y)) =>
      root.projChart.symm s.1.1) p :=
    ContinuousAt.comp' (f := fun s :
      (diskAtBase y).chart.source ×ˢ (Set.univ : Set (CoverFiber y)) => s.1.1)
      (root.projChart.continuousAt_symm htarget) hbase
  apply hcontinuous.congr_of_eventuallyEq
  have hsndContinuous : Continuous (fun s :
      (diskAtBase y).chart.source ×ˢ (Set.univ : Set (CoverFiber y)) => s.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have hsndLocallyConstant : IsLocallyConstant (fun s :
      (diskAtBase y).chart.source ×ˢ (Set.univ : Set (CoverFiber y)) => s.1.2) :=
    (IsLocallyConstant.iff_continuous _).mpr hsndContinuous
  filter_upwards [hsndLocallyConstant.eventually_eq p] with s hs
  change trivializationInvFun y s.1 = root.projChart.symm s.1.1
  rw [trivializationInvFun_of_mem y s.1 s.2.1, hs]

def coverTrivialization (y : data.Y) :
    Trivialization (CoverFiber y) (proj (data := data)) where
  toFun := trivializationToFun y
  invFun := trivializationInvFun y
  source := proj ⁻¹' (diskAtBase y).chart.source
  target := (diskAtBase y).chart.source ×ˢ Set.univ
  map_source' := by
    intro q hq
    exact ⟨hq, Set.mem_univ _⟩
  map_target' := by
    intro p hp
    let root := sheetRoot y p.2
    have htarget : p.1 ∈ root.projChart.target := by
      rw [root.projChart_target]
      exact hp.1
    have hsource := root.projChart.map_target htarget
    rw [trivializationInvFun_of_mem y p hp.1]
    change (root.projChart.symm p.1).proj ∈ (diskAtBase y).chart.source
    rw [root.projChart_eq_proj hsource, root.projChart.right_inv htarget]
    exact hp.1
  left_inv' := fun _ hq => trivialization_left_inv y hq
  right_inv' := fun _ hp => trivialization_right_inv y hp
  open_source := (diskAtBase y).chart.open_source.preimage
    isLocalHomeomorph_proj.continuous
  open_target := (diskAtBase y).chart.open_source.prod isOpen_univ
  continuousOn_toFun := continuousOn_trivializationToFun y
  continuousOn_invFun := continuousOn_trivializationInvFun y
  baseSet := (diskAtBase y).chart.source
  open_baseSet := (diskAtBase y).chart.open_source
  source_eq := rfl
  target_eq := rfl
  proj_toFun := by
    intro q _
    rfl

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem isCoveringMap_proj : IsCoveringMap (proj (data := data)) := by
  apply IsCoveringMap.mk (f := proj (data := data)) (F := fun y => CoverFiber y)
    (fun y => coverTrivialization y)
  intro y
  exact (diskAtBase y).mem_source

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem continuous_proj : Continuous (proj (data := data)) :=
  isCoveringMap_proj.continuous

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem isOpenMap_proj : IsOpenMap (proj (data := data)) :=
  isCoveringMap_proj.isOpenMap

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem surjective_proj : Function.Surjective (proj (data := data)) := by
  intro y
  exact ⟨sheetRoot y (defaultCoverFiber y), rfl⟩

instance universalCoverSpaceLocallyPathConnectedSpace :
    LocallyPathConnectedSpace data.UniversalCoverSpace :=
  ChartedSpace.locallyPathConnectedSpace ℂ data.UniversalCoverSpace

instance universalCoverSpaceT2Space : T2Space data.UniversalCoverSpace := by
  constructor
  intro q r hqr
  by_cases hproj : q.proj = r.proj
  · exact isCoveringMap_proj.isSeparatedMap q r hproj hqr
  · obtain ⟨U, V, hU, hV, hqU, hrV, hUV⟩ := t2_separation hproj
    exact ⟨proj ⁻¹' U, proj ⁻¹' V, hU.preimage continuous_proj,
      hV.preimage continuous_proj, hqU, hrV, Disjoint.preimage proj hUV⟩

end TwoDisksData.UniversalCoverSpace

end
end Submission.Rado
