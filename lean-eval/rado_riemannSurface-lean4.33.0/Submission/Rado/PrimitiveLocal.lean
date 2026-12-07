import Mathlib.Analysis.Complex.HasPrimitives
import Submission.Rado.UniversalCoverPackage

namespace Submission.Rado

open Bundle CategoryTheory Complex Filter Metric Set TopologicalSpace Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

namespace TwoBoundaryDirichletSolution

variable {data : TwoDisksData X} (solution : TwoBoundaryDirichletSolution data)

def coverCoefficient (q : data.UniversalCoverSpace) : ℂ → ℂ :=
  solution.holomorphicDifferential.coefficient q.1.1

theorem analyticAt_coverCoefficient (q : data.UniversalCoverSpace) {z : ℂ}
    (hz : z ∈ q.diskAt.chart.target) : AnalyticAt ℂ (solution.coverCoefficient q) z := by
  let p := q.diskAt.chart.symm z
  have hp : p ∈ q.diskAt.chart.source := q.diskAt.chart.map_target hz
  have hpAmbient := q.diskAt.mem_ambient_chart_source hp
  have hanalytic := solution.holomorphicDifferential_isHolomorphic q.1.1 p.1 p.2 hpAmbient
  have hzAmbient : chartAt ℂ q.1.1 p.1 = z := by
    rw [← q.diskAt.chart_eq_ambient hp]
    exact q.diskAt.chart.right_inv hz
  simpa only [coverCoefficient, hzAmbient] using hanalytic

theorem differentiableOn_coverCoefficient (q : data.UniversalCoverSpace) :
    DifferentiableOn ℂ (solution.coverCoefficient q) q.diskAt.chart.target :=
  fun _ hz => (solution.analyticAt_coverCoefficient q hz).differentiableAt.differentiableWithinAt

theorem coverCoefficient_isExactOn (q : data.UniversalCoverSpace) :
    Complex.IsExactOn (solution.coverCoefficient q) q.diskAt.chart.target := by
  have hdiff := solution.differentiableOn_coverCoefficient q
  rw [q.diskAt.target_eq_ball] at hdiff ⊢
  exact hdiff.isExactOn_ball

def localPrimitive (q : data.UniversalCoverSpace) : ℂ → ℂ :=
  Classical.choose (solution.coverCoefficient_isExactOn q)

theorem localPrimitive_hasDerivAt (q : data.UniversalCoverSpace) {z : ℂ}
    (hz : z ∈ q.diskAt.chart.target) :
    HasDerivAt (solution.localPrimitive q) (solution.coverCoefficient q z) z :=
  Classical.choose_spec (solution.coverCoefficient_isExactOn q) z hz

theorem localPrimitive_differentiableOn (q : data.UniversalCoverSpace) :
    DifferentiableOn ℂ (solution.localPrimitive q) q.diskAt.chart.target :=
  fun _ hz => (solution.localPrimitive_hasDerivAt q hz).differentiableAt.differentiableWithinAt

end TwoBoundaryDirichletSolution

end
end Submission.Rado
