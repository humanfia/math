import Submission.Rado.UniversalCoverConnected

namespace Submission.Rado

open Bundle CategoryTheory Complex Filter Metric Set TopologicalSpace Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

namespace TwoDisksData

variable {data : TwoDisksData X}

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem UniversalCoverDisk.mem_ambient_chart_source {y : data.Y}
    (disk : data.UniversalCoverDisk y) {p : data.Y} (hp : p ∈ disk.chart.source) :
    p.1 ∈ (chartAt ℂ y.1).source := by
  have h := disk.source_subset_raw hp
  simp only [rawYChart, OpenPartialHomeomorph.subtypeRestr_source] at h
  exact h

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem UniversalCoverDisk.chart_eq_ambient {y : data.Y}
    (disk : data.UniversalCoverDisk y) {p : data.Y} (hp : p ∈ disk.chart.source) :
    disk.chart p = chartAt ℂ y.1 p.1 := by
  exact (disk.chart_eq_raw_on_source hp).trans (data.rawYChart_apply y p)

namespace UniversalCoverSpace

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem diskTransition_eq_ambientTransition (q r : data.UniversalCoverSpace) {z : ℂ}
    (hz : z ∈ (q.diskAt.chart.symm.trans r.diskAt.chart).source) :
    (q.diskAt.chart.symm.trans r.diskAt.chart) z =
      ((chartAt ℂ q.1.1).symm.trans (chartAt ℂ r.1.1)) z := by
  rw [OpenPartialHomeomorph.trans_source] at hz
  let p := q.diskAt.chart.symm z
  have hpq : p ∈ q.diskAt.chart.source := q.diskAt.chart.map_target hz.1
  have hpr : p ∈ r.diskAt.chart.source := hz.2
  have hpqAmbient := q.diskAt.mem_ambient_chart_source hpq
  have hzq : q.diskAt.chart p = z := q.diskAt.chart.right_inv hz.1
  have hzAmbient : chartAt ℂ q.1.1 p.1 = z := by
    rw [← q.diskAt.chart_eq_ambient hpq]
    exact hzq
  have hinv : (chartAt ℂ q.1.1).symm z = p.1 := by
    rw [← hzAmbient]
    exact (chartAt ℂ q.1.1).left_inv hpqAmbient
  change r.diskAt.chart p = chartAt ℂ r.1.1 ((chartAt ℂ q.1.1).symm z)
  rw [r.diskAt.chart_eq_ambient hpr, hinv]

theorem analyticAt_diskTransition (q r : data.UniversalCoverSpace) {z : ℂ}
    (hz : z ∈ (q.diskAt.chart.symm.trans r.diskAt.chart).source) :
    AnalyticAt ℂ (q.diskAt.chart.symm.trans r.diskAt.chart) z := by
  rw [OpenPartialHomeomorph.trans_source] at hz
  let p := q.diskAt.chart.symm z
  have hpq : p ∈ q.diskAt.chart.source := q.diskAt.chart.map_target hz.1
  have hpr : p ∈ r.diskAt.chart.source := hz.2
  have hpqAmbient := q.diskAt.mem_ambient_chart_source hpq
  have hprAmbient := r.diskAt.mem_ambient_chart_source hpr
  have hzq : q.diskAt.chart p = z := q.diskAt.chart.right_inv hz.1
  have hzAmbient : chartAt ℂ q.1.1 p.1 = z := by
    rw [← q.diskAt.chart_eq_ambient hpq]
    exact hzq
  have hanalytic := analyticAt_chartTransition_of_mem r.1.1 q.1.1
    hpqAmbient hprAmbient
  rw [hzAmbient] at hanalytic
  apply hanalytic.congr
  filter_upwards [(q.diskAt.chart.symm.trans r.diskAt.chart).open_source.mem_nhds
    ⟨hz.1, hz.2⟩] with w hw
  exact (q.diskTransition_eq_ambientTransition r hw).symm

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem pathTransition_source_subset_diskTransition_source
    (q r : data.UniversalCoverSpace) :
    (q.pathChart.symm.trans r.pathChart).source ⊆
      (q.diskAt.chart.symm.trans r.diskAt.chart).source := by
  classical
  intro z hz
  rw [PartialEquiv.trans_source] at hz
  rw [OpenPartialHomeomorph.trans_source]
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

theorem analyticAt_pathTransition (q r : data.UniversalCoverSpace) {z : ℂ}
    (hz : z ∈ (q.pathChart.symm.trans r.pathChart).source) :
    AnalyticAt ℂ (q.pathChart.symm.trans r.pathChart) z := by
  apply (q.analyticAt_diskTransition r
    (q.pathTransition_source_subset_diskTransition_source r hz)).congr
  filter_upwards [q.isOpen_pathChart_transitionSource r |>.mem_nhds hz] with w hw
  exact (q.pathTransition_eq_baseTransition r hw).symm

theorem contDiffOn_pathTransition (q r : data.UniversalCoverSpace) :
    ContDiffOn ℂ 1 (q.pathChart.symm.trans r.pathChart)
      (q.pathChart.symm.trans r.pathChart).source :=
  (show AnalyticOnNhd ℂ (q.pathChart.symm.trans r.pathChart)
      (q.pathChart.symm.trans r.pathChart).source from
    fun _ hz => q.analyticAt_pathTransition r hz).contDiffOn_of_completeSpace

noncomputable instance universalCoverSpaceIsManifold :
    IsManifold (modelWithCornersSelf ℂ ℂ) 1 data.UniversalCoverSpace := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ ⋃ (pe : PartialEquiv data.UniversalCoverSpace ℂ)
    (hpe : pe ∈ chartedSpaceCore.atlas), {chartedSpaceCore.openPartialHomeomorph pe hpe} at he
  change e' ∈ ⋃ (pe : PartialEquiv data.UniversalCoverSpace ℂ)
    (hpe : pe ∈ chartedSpaceCore.atlas), {chartedSpaceCore.openPartialHomeomorph pe hpe} at he'
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at he he'
  rcases he with ⟨_, hq, rfl⟩
  rcases he' with ⟨_, hr, rfl⟩
  change _ ∈ Set.range pathChart at hq hr
  rcases hq with ⟨q, rfl⟩
  rcases hr with ⟨r, rfl⟩
  convert q.contDiffOn_pathTransition r using 1
  · rfl
  · simp only [modelWithCornersSelf_coe_symm, Set.preimage_id,
      modelWithCornersSelf_coe, Set.range_id, Set.inter_univ]
    rfl

end UniversalCoverSpace

end TwoDisksData

end
end Submission.Rado
