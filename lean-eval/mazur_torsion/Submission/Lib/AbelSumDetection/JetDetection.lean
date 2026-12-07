import Submission.Lib.AbelSumDetection.RelativeDifferential
import Submission.Lib.AbelSumDetection.SmoothLifting
import Submission.Lib.HeckeCuspDisk.JetProduct
namespace Submission.Lib.AbelSumDetection
open AlgebraicGeometry CategoryTheory MonObj IsLocalRing
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
open Submission.Lib.CuspTangent Submission.Lib.CuspVelocity Submission.Lib.CuspCotangentMap
noncomputable section
abbrev ordinary (K : Type) [CommRing K] := (TrivSqZeroExt.fstHom K K K).toRingHom
variable {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X)
variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
variable (r : BaseRing →+* k) (hr : Function.Surjective r)
variable (f : chartAlgebra p →+* A)
variable (hf : f.comp (algebraMap BaseRing _) = (algebraMap k A).comp r)
variable [IsLocalRing A] [IsLocalHom ((algebraMap k A).comp r)]
include hr
end
end Submission.Lib.AbelSumDetection
