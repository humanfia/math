import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticFibers
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticMark
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.CuspComparison
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimeTrait
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ReductionFromCurve
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GoodHeckeModel
open CategoryTheory AlgebraicGeometry Limits
open Submission.Lib.PrimeEisensteinQuotient
open ArithmeticCurve MarkedHeckeOperator PointTransport
open scoped PrimeTrait
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime] (M : Model p)
theorem cofinite : CofiniteReduction M := by
  classical
  obtain ⟨d,hd,hgeom⟩ := good_model p
  refine ⟨insert p d.natAbs.primeFactors, fun r hr hg ↦ ?_⟩
  let := Fact.mk hr
  let R := PrimeTrait.O r
  have : @IsLocalization ℤ _ (PrimeTrait.I r).primeCompl R _ (Ring.toIntAlgebra _) := by
    rw [show Ring.toIntAlgebra R = (inferInstance : Algebra ℤ (PrimeTrait.O r)) from Subsingleton.elim _ _]
    exact Localization.isLocalization
  have : CharZero R := (algebraMap R ℚ).charZero
  let red := PrimeTrait.red r
  have hu : IsUnit (d : R) := PrimeTrait.unit_away r hd fun h ↦ hg (Finset.mem_insert_of_mem h)
  obtain ⟨_,_,_⟩ := hgeom R hu
  have hk := (hgeom (ZMod r) (by simpa only [map_intCast] using hu.map red)).2.2
  have hI : IsIntegral (fiber p (ZMod r)).left := GeometricallyIntegral.isIntegral_of_subsingleton (fiber p (ZMod r)).hom
  have := CuspComparison.dominant p R (ZMod r) red
  have := generic_open p (generic (R := R))
  apply of_curve M Fact.out (fun e ↦ hg (Finset.mem_insert.mpr (Or.inl e))) red
    (sectionOver p R) (genericInclusionOver p generic) (generic_cusp p generic)
    (MarkedDiskDensity.disk p R) (CuspComparison.generic_match p R)
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GoodHeckeModel
