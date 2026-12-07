import Submission.Lib.AbelSumDetection.SmoothLifting
import Submission.Lib.GeometricDivisors
import Submission.Lib.HeckeCuspDisk.JetProduct
namespace Submission.Lib.AbelSumDetection
open AlgebraicGeometry CategoryTheory Limits MonObj
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
open Submission.Lib.GeometricDivisors
open Submission.Lib.HeckeCuspDisk (testScheme)
noncomputable section
namespace FiberPoint
variable {k T : Type} [CommRing k] [CommRing T]
variable (r : BaseRing →+* k) (s : k →+* T) (t : BaseRing →+* T)
abbrev fiberMap := Spec.map (CommRingCat.ofHom r)
abbrev fiber := Over.pullback (fiberMap r)
private def comparison :
    testScheme s ⟶ (fiber r).obj (testScheme t) :=
  Over.homMk (pullback.lift (𝟙 (Spec (.of T))) (Spec.map (CommRingCat.ofHom s))
    (spec_base_ext _ _)) (pullback.lift_snd ..)
def up {X : Over base} (x : testScheme t ⟶ X) :
    testScheme s ⟶ (fiber r).obj X := comparison r s t ≫ (fiber r).map x
theorem up_fst {X : Over base} (x : testScheme t ⟶ X) :
    (up r s t x).left ≫ pullback.fst X.hom (fiberMap r) = x.left := by
  dsimp [up, comparison, fiber]
  simp
end FiberPoint
end
end Submission.Lib.AbelSumDetection
