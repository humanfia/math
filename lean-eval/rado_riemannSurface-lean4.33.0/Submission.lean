import Mathlib
import Submission.Helpers
import Submission.Rado.PoincareVolterra

namespace Submission

theorem rado_riemannSurface {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] :
    SecondCountableTopology X := by
  let data : Rado.TwoDisksData X :=
    Classical.choice (Rado.TwoDisksData.exists_twoDisksData (X := X))
  let solution : Rado.TwoBoundaryDirichletSolution data :=
    Classical.choice data.exists_twoBoundary_dirichlet_solution
  letI : SecondCountableTopology data.Y := solution.secondCountableTopology_Y
  letI : SecondCountableTopology data.V := data.secondCountableTopology_V
  exact Helpers.secondCountableTopology_of_two_open_sets data.isOpen_Y data.isOpen_V
    data.Y_union_V

end Submission
