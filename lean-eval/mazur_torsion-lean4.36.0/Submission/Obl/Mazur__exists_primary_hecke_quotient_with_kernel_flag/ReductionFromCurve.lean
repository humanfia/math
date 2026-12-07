import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedHeckeOperator
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GoodDiskEquation
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GoodHeckeModel
open CategoryTheory AlgebraicGeometry Limits MonObj
open Submission.Lib.GeometricDivisors Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.HeckeCuspDisk Submission.Lib.PointedAlbanese
open MarkedHeckeOperator PointTransport
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p r : ℕ} (M : Model p) [Fact r.Prime]
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    [Algebra R ℚ] [IsFractionRing R ℚ] [PerfectField (IsLocalRing.ResidueField R)]
    [IsLocalization.AtPrime R (Ideal.span {(r : ℤ)})]
theorem of_curve (hp : p.Prime) (hr : r ≠ p) (red : R →+* ZMod r)
    {X : Over (Spec (.of R))} [SmoothOfRelativeDimension 1 X.hom]
    [IsProper X.hom] [GeometricallyIntegral X.hom]
    (c : Over.mk (𝟙 _) ⟶ X) (j : chartQ p ⟶ (Over.pullback generic).obj X)
    [IsOpenImmersion j.left] (hc : infinityQ p ≫ j = pullSection generic c)
    (u : GoodDiskEquation.parameter R ⟶ X) (hu : Matches j u)
    [IsDominant (GoodDiskEquation.point red u).left] : Nonempty (Reduction M r) := by
  obtain ⟨J,a,e,ha,n,hn⟩ := marked_abel M j c hc
  obtain ⟨T,q,hT,hq,htrace⟩ := extend_prime M (r := r) J e
  have realizes : q = e.inv ≫ (Over.pullback generic).mapGrp.map T ≫ e.hom := by simp [hT]
  let F := Over.pullback (sp red)
  have : IsIntegral (F.obj X).left := pullback_of_geometrically
    (show GeometricallyIntegral X.hom from inferInstance).geometrically_isIntegral (ZMod r) (sp red)
  have := hn (sp red)
  refine ⟨{ R := R, inc := algebraMap R ℚ, red := red, J := J, e := e, T := T,
            realizes := hq.trans (congrArg onPoints realizes), equation := ?_ }⟩
  apply GoodDiskEquation.equation (IsFractionRing.injective R ℚ) red u J a T n
  let := J.commutative
  exact complex_trace M j u hp hr a e ha T q hT htrace hu
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GoodHeckeModel
