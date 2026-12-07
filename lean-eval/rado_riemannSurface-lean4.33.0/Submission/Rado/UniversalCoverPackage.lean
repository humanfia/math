import Submission.Rado.UniversalCoverManifold

namespace Submission.Rado

open Bundle CategoryTheory Complex Filter Metric Set TopologicalSpace Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

namespace TwoDisksData

variable {data : TwoDisksData X}

noncomputable instance yChartedSpace : ChartedSpace ℂ data.Y := by
  change ChartedSpace ℂ data.YOpen
  exact TopologicalSpace.Opens.instChartedSpace (H := ℂ) (M := X) data.YOpen

instance yHasGroupoid :
    HasGroupoid data.Y (contDiffGroupoid 1 (modelWithCornersSelf ℂ ℂ)) := by
  change HasGroupoid data.YOpen (contDiffGroupoid 1 (modelWithCornersSelf ℂ ℂ))
  exact TopologicalSpace.Opens.instHasGroupoid
    (contDiffGroupoid 1 (modelWithCornersSelf ℂ ℂ)) data.YOpen

instance yIsManifold : IsManifold (modelWithCornersSelf ℂ ℂ) 1 data.Y :=
  IsManifold.mk' _ _ _

namespace UniversalCoverDisk

theorem mdifferentiable {y : data.Y} (disk : data.UniversalCoverDisk y) :
    disk.chart.MDifferentiable
      (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) := by
  have hraw : (data.rawYChart y).MDifferentiable
      (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) :=
    mdifferentiable_chart y
  constructor
  · exact hraw.1.congr_mono (fun p hp => disk.chart_eq_raw_on_source hp)
      disk.source_subset_raw
  · apply hraw.2.congr_mono
    · intro z hz
      have hp := disk.chart.map_target hz
      have hpraw := disk.source_subset_raw hp
      calc
        disk.chart.symm z =
            (data.rawYChart y).symm ((data.rawYChart y) (disk.chart.symm z)) :=
          ((data.rawYChart y).left_inv hpraw).symm
        _ = (data.rawYChart y).symm z := by
          rw [← disk.chart_eq_raw_on_source hp, disk.chart.right_inv hz]
    · intro z hz
      have hp := disk.chart.map_target hz
      have hpraw := disk.source_subset_raw hp
      rw [← disk.chart.right_inv hz, disk.chart_eq_raw_on_source hp]
      exact (data.rawYChart y).map_source hpraw

end UniversalCoverDisk

namespace UniversalCoverSpace

theorem projChart_mdifferentiable (q : data.UniversalCoverSpace) :
    q.projChart.MDifferentiable
      (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) := by
  have hdisk : q.diskAt.chart.MDifferentiable
      (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) :=
    q.diskAt.mdifferentiable
  have hchart : q.coverChart.MDifferentiable
      (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) :=
    mdifferentiable_chart q
  exact hchart.trans hdisk.symm

theorem mdifferentiable_proj :
    MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ)
      (proj (data := data)) := by
  intro q
  have hlocal := q.projChart_mdifferentiable.mdifferentiableAt q.mem_projChart_source
  apply hlocal.congr_of_eventuallyEq
  exact Filter.eventuallyEq_of_mem
    (q.projChart.open_source.mem_nhds q.mem_projChart_source) q.projChart_eq_proj

theorem mfderiv_proj_bijective (q : data.UniversalCoverSpace) :
    Function.Bijective
      (mfderiv (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ)
        (proj (data := data)) q) := by
  have hevent : (proj (data := data)) =ᶠ[𝓝 q] q.projChart :=
    Filter.eventuallyEq_of_mem
      (q.projChart.open_source.mem_nhds q.mem_projChart_source) q.projChart_eq_proj
  rw [hevent.mfderiv_eq]
  exact q.projChart_mdifferentiable.mfderiv_bijective q.mem_projChart_source

end UniversalCoverSpace

structure UniversalRiemannCover (data : TwoDisksData X) where
  proj : data.UniversalCoverSpace → data.Y
  root : data.UniversalCoverSpace
  isCoveringMap : IsCoveringMap proj
  isLocalHomeomorph : IsLocalHomeomorph proj
  continuous_proj : Continuous proj
  isOpenMap_proj : IsOpenMap proj
  surjective_proj : Function.Surjective proj
  mdifferentiable_proj :
    MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) proj
  mfderiv_proj_bijective : ∀ q, Function.Bijective
    (mfderiv (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) proj q)

namespace UniversalRiemannCover

abbrev Space (_cover : data.UniversalRiemannCover) := data.UniversalCoverSpace

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem connectedSpace (cover : data.UniversalRiemannCover) : ConnectedSpace cover.Space :=
  inferInstance

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem simplyConnectedSpace (cover : data.UniversalRiemannCover) :
    SimplyConnectedSpace cover.Space :=
  inferInstance

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem t2Space (cover : data.UniversalRiemannCover) : T2Space cover.Space :=
  inferInstance

@[reducible] noncomputable def chartedSpace (cover : data.UniversalRiemannCover) :
    ChartedSpace ℂ cover.Space :=
  inferInstance

theorem isManifold (cover : data.UniversalRiemannCover) :
    IsManifold (modelWithCornersSelf ℂ ℂ) 1 cover.Space :=
  inferInstance

end UniversalRiemannCover

def universalRiemannCover (data : TwoDisksData X) : data.UniversalRiemannCover where
  proj := UniversalCoverSpace.proj
  root := UniversalCoverSpace.root (data := data)
  isCoveringMap := UniversalCoverSpace.isCoveringMap_proj
  isLocalHomeomorph := UniversalCoverSpace.isLocalHomeomorph_proj
  continuous_proj := UniversalCoverSpace.continuous_proj
  isOpenMap_proj := UniversalCoverSpace.isOpenMap_proj
  surjective_proj := UniversalCoverSpace.surjective_proj
  mdifferentiable_proj := UniversalCoverSpace.mdifferentiable_proj
  mfderiv_proj_bijective := UniversalCoverSpace.mfderiv_proj_bijective

theorem exists_universalRiemannCover (data : TwoDisksData X) :
    Nonempty data.UniversalRiemannCover :=
  ⟨data.universalRiemannCover⟩

end TwoDisksData

end
end Submission.Rado
