import Submission.Obl.Configuration__poweredAngularComparison.SectorProduct
import Submission.Lib.OrderedGapStokes

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Set Filter Topology NormedSpace
open Submission.Lib TetrahedronIntegral CubicalGraphStokes AngularPairBoundary
open scoped ContDiff

noncomputable section

variable {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}

theorem EdgeExtensions.extends {O : OrderedGapStokes.Order} (H : SmoothExterior p A K)
    (F : EdgeExtensions (chartOrder O) A) :
    OrderedGapStokes.Extends O (OrderedGapStokes.graph A) (assemble F.edge) := by
  refine ⟨fun _ _ ↦ (smooth_assemble F.smooth).contDiffAt,fun z hz ↦ ?_⟩
  rw [libGraph_eq,← chartOrder_chart]
  exact F.agrees H hz.1 hz.2

theorem exists_chart_extension (H : SmoothExterior p A K) (O : OrderedGapStokes.Order) :
    ∃ B, OrderedGapStokes.Extends O (OrderedGapStokes.graph A) B := by
  obtain ⟨F⟩ := edgeExtensions_nonempty (chartOrder O) H
  exact ⟨_,F.extends H⟩

theorem EdgeExtensions.value {O : OrderedGapStokes.Order} (H : SmoothExterior p A K)
    (F : EdgeExtensions (chartOrder O) A) {B : OrderedGapStokes.Field}
    (hB : OrderedGapStokes.Extends O (OrderedGapStokes.graph A) B) {z : Z} (hz : z ∈ closedBox 3) :
    B z = assemble F.edge z := by
  let T := SectorCutoffIntegration.pullForm (OrderedGapStokes.chart 3 O) (OrderedGapStokes.graph A)
  have he : EqOn B T (box 3) := fun y hy ↦ hB.2 ⟨box_closed hy,pos_scales hy⟩
  apply extension_value hz (hB.1 _ hz).continuousAt (smooth_assemble F.smooth).continuous.continuousAt he
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (F.extends H).2 ⟨box_closed hy,pos_scales hy⟩

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
