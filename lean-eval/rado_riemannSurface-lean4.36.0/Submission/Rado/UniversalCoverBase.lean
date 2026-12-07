import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Submission.Rado.Differential

namespace Submission.Rado

open CategoryTheory Complex Filter Metric Set TopologicalSpace Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

namespace TwoDisksData

variable (data : TwoDisksData X)

def YOpen : Opens X := ⟨data.Y, data.isOpen_Y⟩

def rawYChart (y : data.Y) : OpenPartialHomeomorph data.Y ℂ :=
  (chartAt ℂ y.1).subtypeRestr (s := data.YOpen) ⟨y⟩

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
@[simp]
theorem rawYChart_apply (y z : data.Y) : data.rawYChart y z = chartAt ℂ y.1 z.1 :=
  rfl

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem mem_rawYChart_source (y : data.Y) : y ∈ (data.rawYChart y).source := by
  simp only [rawYChart, OpenPartialHomeomorph.subtypeRestr_source]
  exact mem_chart_source ℂ y.1

structure UniversalCoverDisk (y : data.Y) where
  chart : OpenPartialHomeomorph data.Y ℂ
  radius : ℝ
  radius_pos : 0 < radius
  mem_source : y ∈ chart.source
  target_eq_ball : chart.target = ball (chart y) radius
  contractible_source : ContractibleSpace chart.source
  source_subset_raw : chart.source ⊆ (data.rawYChart y).source
  chart_eq_raw_on_source : EqOn chart (data.rawYChart y) chart.source

namespace UniversalCoverDisk

variable {data : TwoDisksData X} {y : data.Y}

instance (disk : data.UniversalCoverDisk y) : ContractibleSpace disk.chart.source :=
  disk.contractible_source

instance (disk : data.UniversalCoverDisk y) : SimplyConnectedSpace disk.chart.source :=
  SimplyConnectedSpace.ofContractible _

instance (disk : data.UniversalCoverDisk y) : PathConnectedSpace disk.chart.source :=
  inferInstance

def sourcePath (disk : data.UniversalCoverDisk y) {a b : data.Y}
    (ha : a ∈ disk.chart.source) (hb : b ∈ disk.chart.source) :
    Path (⟨a, ha⟩ : disk.chart.source) ⟨b, hb⟩ :=
  PathConnectedSpace.somePath _ _

def localPath (disk : data.UniversalCoverDisk y) {a b : data.Y}
    (ha : a ∈ disk.chart.source) (hb : b ∈ disk.chart.source) : Path a b :=
  (disk.sourcePath ha hb).map continuous_subtype_val

def localClass (disk : data.UniversalCoverDisk y) {a b : data.Y}
    (ha : a ∈ disk.chart.source) (hb : b ∈ disk.chart.source) :
    Path.Homotopic.Quotient a b :=
  Path.Homotopic.Quotient.mk (disk.localPath ha hb)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem localClass_eq (disk : data.UniversalCoverDisk y) {a b : data.Y}
    (ha : a ∈ disk.chart.source) (hb : b ∈ disk.chart.source)
    (path : Path a b)
    (hpath : ∀ t, path t ∈ disk.chart.source) :
    disk.localClass ha hb = Path.Homotopic.Quotient.mk path := by
  apply Path.Homotopic.Quotient.eq.mpr
  let pathInSource : Path (⟨a, ha⟩ : disk.chart.source) ⟨b, hb⟩ := {
    toFun := fun t => ⟨path t, hpath t⟩
    continuous_toFun := continuous_induced_rng.mpr path.continuous
    source' := Subtype.ext path.source
    target' := Subtype.ext path.target
  }
  have hhomotopic := SimplyConnectedSpace.paths_homotopic
    (disk.sourcePath ha hb) pathInSource
  let inclusion : C(disk.chart.source, data.Y) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hmapped := hhomotopic.map inclusion
  dsimp only [inclusion] at hmapped
  change Path.Homotopic
    ((disk.sourcePath ha hb).map continuous_subtype_val)
    (pathInSource.map continuous_subtype_val) at hmapped
  have hpathMap : pathInSource.map continuous_subtype_val = path := by
    ext t
    rfl
  rw [hpathMap] at hmapped
  exact hmapped

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
@[simp]
theorem localClass_self (disk : data.UniversalCoverDisk y) {a : data.Y}
    (ha : a ∈ disk.chart.source) :
    disk.localClass ha ha = Path.Homotopic.Quotient.refl a := by
  rw [← Path.Homotopic.Quotient.mk_refl]
  exact disk.localClass_eq ha ha (Path.refl a) fun _ => ha

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem localClass_trans (disk : data.UniversalCoverDisk y) {a b c : data.Y}
    (ha : a ∈ disk.chart.source) (hb : b ∈ disk.chart.source)
    (hc : c ∈ disk.chart.source) :
    (disk.localClass ha hb).trans (disk.localClass hb hc) = disk.localClass ha hc := by
  unfold localClass
  rw [← Path.Homotopic.Quotient.mk_trans]
  apply Path.Homotopic.Quotient.eq.mpr
  have hhomotopic := SimplyConnectedSpace.paths_homotopic
    ((disk.sourcePath ha hb).trans (disk.sourcePath hb hc)) (disk.sourcePath ha hc)
  let inclusion : C(disk.chart.source, data.Y) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  simpa only [localPath, Path.map_trans] using
    hhomotopic.map inclusion

end UniversalCoverDisk

structure UniversalCoverDiskWithin (y : data.Y) (U : Set data.Y) where
  disk : data.UniversalCoverDisk y
  source_subset : disk.chart.source ⊆ U

def chooseUniversalCoverDiskWithin (y : data.Y) {U : Set data.Y}
    (hU : IsOpen U) (hyU : y ∈ U) : data.UniversalCoverDiskWithin y U := by
  let raw := data.rawYChart y
  have hySource : y ∈ raw.source := data.mem_rawYChart_source y
  have hyTarget : raw y ∈ raw.target := raw.map_source hySource
  let coordinateDomain := raw.target ∩ raw.symm ⁻¹' U
  have hopen : IsOpen coordinateDomain := raw.isOpen_inter_preimage_symm hU
  have hyCoordinateDomain : raw y ∈ coordinateDomain := by
    refine ⟨hyTarget, ?_⟩
    change raw.symm (raw y) ∈ U
    rwa [raw.left_inv hySource]
  let hexists := Metric.isOpen_iff.mp hopen (raw y) hyCoordinateDomain
  let radius := Classical.choose hexists
  have hradius : 0 < radius := (Classical.choose_spec hexists).1
  have hball : ball (raw y) radius ⊆ coordinateDomain :=
    (Classical.choose_spec hexists).2
  let restricted := raw.symm.restrOpen (ball (raw y) radius) isOpen_ball
  let chart := restricted.symm
  have htarget : chart.target = ball (chart y) radius := by
    change raw.target ∩ ball (raw y) radius = ball (raw y) radius
    exact inter_eq_right.mpr (hball.trans inter_subset_left)
  have hyChartSource : y ∈ chart.source := by
    dsimp only [chart]
    change y ∈ restricted.target
    dsimp only [restricted]
    simp only [OpenPartialHomeomorph.restrOpen_toPartialEquiv,
      PartialEquiv.restr_target, OpenPartialHomeomorph.symm_target,
      mem_inter_iff, mem_preimage]
    exact ⟨hySource, mem_ball_self hradius⟩
  have hsource : chart.source ⊆ U := by
    intro p hp
    dsimp only [chart] at hp
    change p ∈ restricted.target at hp
    dsimp only [restricted] at hp
    simp only [OpenPartialHomeomorph.restrOpen_toPartialEquiv,
      PartialEquiv.restr_target, OpenPartialHomeomorph.symm_target,
      mem_inter_iff, mem_preimage] at hp
    have hpBall : raw p ∈ ball (raw y) radius := by
      simpa using hp.2
    have hpU : raw.symm (raw p) ∈ U := (hball hpBall).2
    rwa [raw.left_inv hp.1] at hpU
  have hcontractibleTarget : ContractibleSpace chart.target := by
    rw [htarget]
    exact (convex_ball (chart y) radius).contractibleSpace
      ⟨chart y, mem_ball_self hradius⟩
  letI : ContractibleSpace chart.target := hcontractibleTarget
  exact ⟨{
      chart := chart
      radius := radius
      radius_pos := hradius
      mem_source := hyChartSource
      target_eq_ball := htarget
      contractible_source := chart.toHomeomorphSourceTarget.contractibleSpace
      source_subset_raw := by
        intro p hp
        dsimp only [chart] at hp
        change p ∈ restricted.target at hp
        dsimp only [restricted] at hp
        simp only [OpenPartialHomeomorph.restrOpen_toPartialEquiv,
          PartialEquiv.restr_target, OpenPartialHomeomorph.symm_target,
          mem_inter_iff, mem_preimage] at hp
        exact hp.1
      chart_eq_raw_on_source := by
        intro p _
        rfl
    }, hsource⟩

def chooseUniversalCoverDisk (y : data.Y) : data.UniversalCoverDisk y :=
  (data.chooseUniversalCoverDiskWithin y isOpen_univ (mem_univ y)).disk

def universalCoverBase : data.Y := by
  letI : ConnectedSpace data.Y := data.connectedSpace_Y
  exact Classical.choice inferInstance

def UniversalCoverSpace :=
  Σ y : data.Y, Path.Homotopic.Quotient data.universalCoverBase y

namespace UniversalCoverSpace

variable {data : TwoDisksData X}

abbrev proj (q : data.UniversalCoverSpace) : data.Y := q.1

abbrev root : data.UniversalCoverSpace :=
  ⟨data.universalCoverBase, Path.Homotopic.Quotient.refl data.universalCoverBase⟩

opaque diskAtBase (y : data.Y) : data.UniversalCoverDisk y :=
  data.chooseUniversalCoverDisk y

def diskAt (q : data.UniversalCoverSpace) : data.UniversalCoverDisk q.1 :=
  diskAtBase q.1

def liftInDisk (q : data.UniversalCoverSpace) {z : data.Y}
    (hz : z ∈ q.diskAt.chart.source) : data.UniversalCoverSpace :=
  ⟨z, q.2.trans (q.diskAt.localClass q.diskAt.mem_source hz)⟩

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem liftInDisk_eq_of_eq (q : data.UniversalCoverSpace) {z w : data.Y}
    (hz : z ∈ q.diskAt.chart.source) (hw : w ∈ q.diskAt.chart.source)
    (hzw : z = w) : q.liftInDisk hz = q.liftInDisk hw := by
  subst w
  rfl

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
@[simp]
theorem proj_liftInDisk (q : data.UniversalCoverSpace) {z : data.Y}
    (hz : z ∈ q.diskAt.chart.source) : (q.liftInDisk hz).proj = z :=
  rfl

def pathChartSource (q : data.UniversalCoverSpace) : Set data.UniversalCoverSpace :=
  {r | ∃ hz : r.proj ∈ q.diskAt.chart.source,
    r.2 = q.2.trans (q.diskAt.localClass q.diskAt.mem_source hz)}

def pathChartInv (q : data.UniversalCoverSpace) (z : ℂ) : data.UniversalCoverSpace :=
  by
    classical
    exact if hz : z ∈ q.diskAt.chart.target then
      q.liftInDisk (q.diskAt.chart.map_target hz)
    else q

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem pathChartInv_chart (q : data.UniversalCoverSpace) {z : data.Y}
    (hz : z ∈ q.diskAt.chart.source) :
    q.pathChartInv (q.diskAt.chart z) = q.liftInDisk hz := by
  classical
  have htarget := q.diskAt.chart.map_source hz
  rw [pathChartInv, dif_pos htarget]
  exact q.liftInDisk_eq_of_eq _ _ (q.diskAt.chart.left_inv hz)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem sheet_eq_on_subdisk (q r : data.UniversalCoverSpace) {y : data.Y}
    (hyq : y ∈ q.diskAt.chart.source) (hyr : y ∈ r.diskAt.chart.source)
    (heq : q.2.trans (q.diskAt.localClass q.diskAt.mem_source hyq) =
      r.2.trans (r.diskAt.localClass r.diskAt.mem_source hyr))
    (disk : data.UniversalCoverDisk y)
    (hdiskq : disk.chart.source ⊆ q.diskAt.chart.source)
    (hdiskr : disk.chart.source ⊆ r.diskAt.chart.source)
    {z : data.Y} (hz : z ∈ disk.chart.source) :
    q.2.trans (q.diskAt.localClass q.diskAt.mem_source (hdiskq hz)) =
      r.2.trans (r.diskAt.localClass r.diskAt.mem_source (hdiskr hz)) := by
  have hlocalq : q.diskAt.localClass hyq (hdiskq hz) =
      disk.localClass disk.mem_source hz := by
    exact q.diskAt.localClass_eq hyq (hdiskq hz) (disk.localPath disk.mem_source hz)
      (fun t => hdiskq (disk.sourcePath disk.mem_source hz t).2)
  have hlocalr : r.diskAt.localClass hyr (hdiskr hz) =
      disk.localClass disk.mem_source hz := by
    exact r.diskAt.localClass_eq hyr (hdiskr hz) (disk.localPath disk.mem_source hz)
      (fun t => hdiskr (disk.sourcePath disk.mem_source hz t).2)
  have hqtrans := q.diskAt.localClass_trans q.diskAt.mem_source hyq (hdiskq hz)
  have hrtrans := r.diskAt.localClass_trans r.diskAt.mem_source hyr (hdiskr hz)
  calc
    q.2.trans (q.diskAt.localClass q.diskAt.mem_source (hdiskq hz)) =
        q.2.trans ((q.diskAt.localClass q.diskAt.mem_source hyq).trans
          (q.diskAt.localClass hyq (hdiskq hz))) := by rw [hqtrans]
    _ = (q.2.trans (q.diskAt.localClass q.diskAt.mem_source hyq)).trans
          (q.diskAt.localClass hyq (hdiskq hz)) := by
      rw [Path.Homotopic.Quotient.trans_assoc]
    _ = (r.2.trans (r.diskAt.localClass r.diskAt.mem_source hyr)).trans
          (r.diskAt.localClass hyr (hdiskr hz)) := by rw [heq, hlocalq, hlocalr]
    _ = r.2.trans ((r.diskAt.localClass r.diskAt.mem_source hyr).trans
          (r.diskAt.localClass hyr (hdiskr hz))) := by
      rw [Path.Homotopic.Quotient.trans_assoc]
    _ = r.2.trans (r.diskAt.localClass r.diskAt.mem_source (hdiskr hz)) := by
      rw [hrtrans]

def pathChart (q : data.UniversalCoverSpace) : PartialEquiv data.UniversalCoverSpace ℂ where
  toFun := fun r => q.diskAt.chart r.proj
  invFun := q.pathChartInv
  source := q.pathChartSource
  target := q.diskAt.chart.target
  map_source' := by
    rintro r ⟨hz, _⟩
    exact q.diskAt.chart.map_source hz
  map_target' := by
    classical
    intro z hz
    change ∃ hsource : (q.pathChartInv z).proj ∈ q.diskAt.chart.source,
      (q.pathChartInv z).2 =
        q.2.trans (q.diskAt.localClass q.diskAt.mem_source hsource)
    rw [pathChartInv, dif_pos hz]
    exact ⟨q.diskAt.chart.map_target hz, rfl⟩
  left_inv' := by
    classical
    rintro ⟨z, pathClass⟩ ⟨hz, hpathClass⟩
    have htarget := q.diskAt.chart.map_source hz
    simp only [pathChartInv, dif_pos htarget]
    change q.liftInDisk (q.diskAt.chart.map_target htarget) = ⟨z, pathClass⟩
    have hproj := q.diskAt.chart.left_inv hz
    have hlift : q.liftInDisk (q.diskAt.chart.map_target htarget) =
        q.liftInDisk hz :=
      q.liftInDisk_eq_of_eq
        (z := q.diskAt.chart.symm (q.diskAt.chart z)) (w := z)
        (q.diskAt.chart.map_target htarget) hz hproj
    refine Eq.trans hlift ?_
    change (⟨z, q.2.trans
      (q.diskAt.localClass q.diskAt.mem_source hz)⟩ : data.UniversalCoverSpace) =
        ⟨z, pathClass⟩
    exact congrArg (fun pathClass =>
      (⟨z, pathClass⟩ : data.UniversalCoverSpace)) hpathClass.symm
  right_inv' := by
    classical
    intro z hz
    rw [pathChartInv, dif_pos hz]
    change q.diskAt.chart (q.diskAt.chart.symm z) = z
    exact q.diskAt.chart.right_inv hz

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem mem_pathChartSource_self (q : data.UniversalCoverSpace) :
    q ∈ q.pathChartSource := by
  refine ⟨q.diskAt.mem_source, ?_⟩
  change q.2 = q.2.trans
    (q.diskAt.localClass q.diskAt.mem_source q.diskAt.mem_source)
  rw [q.diskAt.localClass_self q.diskAt.mem_source,
    Path.Homotopic.Quotient.trans_refl]

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem isOpen_pathChart_transitionSource (q r : data.UniversalCoverSpace) :
    IsOpen (q.pathChart.symm.trans r.pathChart).source := by
  rw [PartialEquiv.trans_source]
  change IsOpen (q.diskAt.chart.target ∩ q.pathChartInv ⁻¹' r.pathChartSource)
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hyq : q.diskAt.chart.symm z ∈ q.diskAt.chart.source :=
    q.diskAt.chart.map_target hz.1
  have hrSource : q.pathChartInv z ∈ r.pathChartSource := hz.2
  rw [pathChartInv, dif_pos hz.1] at hrSource
  rcases hrSource with ⟨hyr, heq⟩
  let overlap := q.diskAt.chart.source ∩ r.diskAt.chart.source
  let within := data.chooseUniversalCoverDiskWithin (q.diskAt.chart.symm z)
    (q.diskAt.chart.open_source.inter r.diskAt.chart.open_source) ⟨hyq, hyr⟩
  let disk := within.disk
  have hdiskq : disk.chart.source ⊆ q.diskAt.chart.source :=
    within.source_subset.trans inter_subset_left
  have hdiskr : disk.chart.source ⊆ r.diskAt.chart.source :=
    within.source_subset.trans inter_subset_right
  have hopen : IsOpen (q.diskAt.chart '' disk.chart.source) :=
    q.diskAt.chart.isOpen_image_of_subset_source disk.chart.open_source hdiskq
  have hzImage : z ∈ q.diskAt.chart '' disk.chart.source := by
    refine ⟨q.diskAt.chart.symm z, disk.mem_source, ?_⟩
    exact q.diskAt.chart.right_inv hz.1
  apply mem_of_superset (hopen.mem_nhds hzImage)
  rintro _ ⟨p, hp, rfl⟩
  have hpq := hdiskq hp
  have hpr := hdiskr hp
  have htarget := q.diskAt.chart.map_source hpq
  refine ⟨htarget, ?_⟩
  change q.pathChartInv (q.diskAt.chart p) ∈ r.pathChartSource
  rw [q.pathChartInv_chart hpq]
  refine ⟨hpr, ?_⟩
  exact q.sheet_eq_on_subdisk r hyq hyr heq disk hdiskq hdiskr hp

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem pathTransition_eq_baseTransition (q r : data.UniversalCoverSpace) {z : ℂ}
    (hz : z ∈ (q.pathChart.symm.trans r.pathChart).source) :
    (q.pathChart.symm.trans r.pathChart) z =
      (q.diskAt.chart.symm.trans r.diskAt.chart) z := by
  rw [PartialEquiv.trans_source] at hz
  have hzq : z ∈ q.diskAt.chart.target := hz.1
  change r.diskAt.chart (q.pathChartInv z).proj =
    r.diskAt.chart (q.diskAt.chart.symm z)
  rw [pathChartInv, dif_pos hzq]
  rfl

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem continuousOn_pathChart_transition (q r : data.UniversalCoverSpace) :
    ContinuousOn (q.pathChart.symm.trans r.pathChart)
      (q.pathChart.symm.trans r.pathChart).source := by
  classical
  have hsubset : (q.pathChart.symm.trans r.pathChart).source ⊆
      (q.diskAt.chart.symm.trans r.diskAt.chart).source := by
    intro z hz
    rw [PartialEquiv.trans_source] at hz
    rw [OpenPartialHomeomorph.trans_source]
    change z ∈ q.diskAt.chart.target ∩
      q.diskAt.chart.symm ⁻¹' r.diskAt.chart.source
    refine ⟨hz.1, ?_⟩
    have hrSource : q.pathChartInv z ∈ r.pathChartSource := hz.2
    have hzq : z ∈ q.diskAt.chart.target := hz.1
    have hinv : q.pathChartInv z =
        q.liftInDisk (q.diskAt.chart.map_target hzq) := by
      change (if h : z ∈ q.diskAt.chart.target then
        q.liftInDisk (q.diskAt.chart.map_target h) else q) = _
      rw [dif_pos hzq]
    rw [hinv] at hrSource
    exact hrSource.1
  exact ((q.diskAt.chart.symm.trans r.diskAt.chart).continuousOn.mono hsubset).congr
    (fun _ hz => q.pathTransition_eq_baseTransition r hz)

def chartedSpaceCore : ChartedSpaceCore ℂ data.UniversalCoverSpace where
  atlas := range pathChart
  chartAt := pathChart
  mem_chart_source := mem_pathChartSource_self
  chart_mem_atlas := fun q => ⟨q, rfl⟩
  open_source := by
    rintro _ _ ⟨q, rfl⟩ ⟨r, rfl⟩
    exact q.isOpen_pathChart_transitionSource r
  continuousOn_toFun := by
    rintro _ _ ⟨q, rfl⟩ ⟨r, rfl⟩
    exact q.continuousOn_pathChart_transition r

end UniversalCoverSpace

noncomputable instance universalCoverSpaceTopologicalSpace :
    TopologicalSpace data.UniversalCoverSpace :=
  UniversalCoverSpace.chartedSpaceCore.toTopologicalSpace

noncomputable instance universalCoverSpaceChartedSpace :
    ChartedSpace ℂ data.UniversalCoverSpace :=
  UniversalCoverSpace.chartedSpaceCore.toChartedSpace

namespace UniversalCoverSpace

variable {data : TwoDisksData X}

def coverChart (q : data.UniversalCoverSpace) :
    OpenPartialHomeomorph data.UniversalCoverSpace ℂ :=
  chartedSpaceCore.openPartialHomeomorph q.pathChart ⟨q, rfl⟩

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
@[simp]
theorem coverChart_source (q : data.UniversalCoverSpace) :
    q.coverChart.source = q.pathChartSource :=
  rfl

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
@[simp]
theorem coverChart_target (q : data.UniversalCoverSpace) :
    q.coverChart.target = q.diskAt.chart.target :=
  rfl

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
@[simp]
theorem coverChart_apply (q r : data.UniversalCoverSpace) :
    q.coverChart r = q.diskAt.chart r.proj :=
  rfl

def projChart (q : data.UniversalCoverSpace) :
    OpenPartialHomeomorph data.UniversalCoverSpace data.Y :=
  q.coverChart.trans q.diskAt.chart.symm

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem projChart_source (q : data.UniversalCoverSpace) :
    q.projChart.source = q.pathChartSource := by
  rw [projChart, OpenPartialHomeomorph.trans_source, coverChart_source,
    OpenPartialHomeomorph.symm_source]
  apply inter_eq_left.mpr
  intro r hr
  change q.coverChart r ∈ q.diskAt.chart.target
  rw [coverChart_apply]
  exact q.diskAt.chart.map_source hr.1

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem mem_projChart_source (q : data.UniversalCoverSpace) :
    q ∈ q.projChart.source := by
  rw [q.projChart_source]
  exact q.mem_pathChartSource_self

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem projChart_eq_proj (q : data.UniversalCoverSpace) :
    EqOn proj q.projChart q.projChart.source := by
  intro r hr
  have hrSource : r ∈ q.pathChartSource := q.projChart_source ▸ hr
  change r.proj = q.diskAt.chart.symm (q.diskAt.chart r.proj)
  exact (q.diskAt.chart.left_inv hrSource.1).symm

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem isLocalHomeomorph_proj : IsLocalHomeomorph (proj (data := data)) := by
  apply IsLocalHomeomorph.mk
  intro q
  exact ⟨q.projChart, q.mem_projChart_source, q.projChart_eq_proj⟩

end UniversalCoverSpace

end TwoDisksData

end
end Submission.Rado
