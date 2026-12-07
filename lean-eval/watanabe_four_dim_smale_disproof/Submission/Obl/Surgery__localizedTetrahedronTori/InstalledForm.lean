-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/InstalledForm.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.InstalledSquare

/-! Values of the installed form on the six full ordered chamber products. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open Set Filter Topology Function LinkedSpines PairMapPolar MeasureTheory Metric
open Submission.Lib TetrahedronIntegral DiskAngular
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open scoped ContDiff
noncomputable section

variable {S : PhysicalSurgerySystem.System}
namespace Selection
variable (F : Selection S) (W : Weights S)

theorem installed_on_room (a b : Bool) (e : Fin 6) (q : Clocks) {x y : E}
    (hx : x ∈ S.disk.room (owner (true,e))) (hy : y ∈ S.disk.room (owner (false,e))) :
    let z : Source := (q,(change S a b).perm x,(change S a b).perm y)
    interior (F.installed W a b) z = pull (S.disk.model e ∘ F.physicalPair a b) RoundLink.linkProductForm z := by
  have hxy : x ≠ y := fun h ↦ disjoint_left.mp (S.disk.rooms_disjoint _ _ (SpatialCutoffs.different (true,e))) hx (h.symm ▸ hy)
  exact (F.installed_interior W a b ((change S a b).perm.injective.ne hxy)).trans (F.pairForm_on_room W a b e q hx hy)

end Selection
end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
