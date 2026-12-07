import Submission.Lib.AbelSumDetection.CotangentClasses
import Submission.Lib.AbelSumDetection.FiberPoints
import Submission.Lib.AbelSum
namespace Submission.Lib.AbelSumDetection
open AlgebraicGeometry CategoryTheory Limits MonObj IsLocalRing
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
open Submission.Lib.CuspTangent Submission.Lib.CuspVelocity Submission.Lib.CuspCotangentMap
open Submission.Lib.GeometricDivisors Submission.Lib.AbelSum
open Submission.Lib.HeckeCuspDisk (testScheme dualTest)
noncomputable section
namespace SpecialChart
set_option backward.isDefEq.respectTransparency false
abbrev k := ResidueField BaseRing
abbrev r := residue BaseRing
abbrev i := FiberPoint.fiberMap r
abbrev U (p : ℕ) := (FiberPoint.fiber r).obj (chart p)
abbrev c (p : ℕ) := (pullSection i (infinity p)).left (closedPoint k)
abbrev B (p : ℕ) := (U p).left.presheaf.stalk (c p)
scoped instance (p : ℕ) : Algebra k (B p) :=
  (Spec.preimage ((U p).left.fromSpecStalk (c p) ≫ (U p).hom)).hom.toAlgebra
scoped instance (p : ℕ) : IsLocalHom ((algebraMap k (B p)).comp r) := by
  have : IsLocalHom (algebraMap k (B p)) := inferInstance
  infer_instance
abbrev germ (p : ℕ) : chartAlgebra p →+* B p :=
  (Spec.preimage ((U p).left.fromSpecStalk (c p) ≫ pullback.fst (chart p).hom i)).hom
abbrev form {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X) (u : originStalk J) :=
  pulledDifferential a r (germ p) (baseHom_ext ..) u
variable {p : ℕ} {J : AbelianScheme base} (a : chart p ⟶ J.group.X)
variable {K : Type} [Field K] (ρ : k →+* K)
local instance : IsLocalRing (DualNumber K) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ by
    simpa only [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one]
      using (IsLocalRing.isUnit_or_isUnit_one_sub_self x.fst)
local instance : IsLocalHom (ordinary K) := ⟨fun _ hv ↦ TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr hv⟩
local instance : GrpObj ((FiberPoint.fiber r).obj J.group.X) := (baseChange i J).group.grp
end SpecialChart
end
end Submission.Lib.AbelSumDetection
