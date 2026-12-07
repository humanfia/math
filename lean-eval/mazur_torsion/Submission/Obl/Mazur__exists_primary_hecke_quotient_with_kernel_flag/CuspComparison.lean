import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticMark
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedHeckeOperator
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GoodDiskEquation
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedDiskDensity
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.CuspComparison
open AlgebraicGeometry CategoryTheory Limits PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartGenericFiber
open Submission.Lib.PrimeEisensteinQuotient Submission.Lib.HeckeCuspDisk
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open PointTransport ArithmeticCurve MarkedHeckeOperator
open scoped PowerSeries CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R S : Type} [CommRing R] [CommRing S]
private theorem branch_one (f : R →+* S) : branch f 1 one_ne_zero 1 = PowerSeries.map f := by
  ext x n
  simpa only [one_mul, one_pow, coeff_map] using coeff_branch_mul f 1 one_ne_zero 1 x n
private theorem arc_int (f : R →+* S) :
    (DiskSpecialization.arc f 1 one_ne_zero 1).left ≫ sp (PowerSeries.map (Int.castRingHom R)) =
      sp (PowerSeries.map (Int.castRingHom S)) := by
  change sp (branch f 1 one_ne_zero 1) ≫ _ = _
  rw [branch_one,sp_comp,← PowerSeries.map_comp]
  exact congrArg (fun t : ℤ →+* S ↦ sp (PowerSeries.map t)) (Subsingleton.elim _ _)
variable (p : ℕ) [Fact p.Prime]
private theorem generic_disk :
    (arcQ p 1 1).left ≫ (rationalInclusion p).left ≫ pullback.fst _ (scalarMap ℤ ℚ) =
      sp (PowerSeries.map (Int.castRingHom ℂ)) ≫ ArithmeticCurve.disk p := by
  rw [rationalInclusion_fst,← Category.assoc,genericArc_fst]
  change sp ((branch complexEmbedding 1 one_ne_zero 1).comp (chartAlgebra p).val.toRingHom) ≫
    sp (GenericOrderComparison.toChart p) ≫ _ = _ ≫ sp (IntegralModularDisk.disk p) ≫ _
  rw [branch_one,← Category.assoc,sp_comp,← Category.assoc,sp_comp]
  congr 2
/-- The generic part of the full integral cusp disk is the specified chart point. -/
theorem generic_match (R : Type) [CommRing R] [Algebra R ℚ] :
    Matches (genericInclusionOver p (generic (R := R))) (MarkedDiskDensity.disk p R) := by
  apply pullback.hom_ext
  · change (((arcQ p 1 1).left ≫ (rationalInclusion p).left ≫ (iterated p generic).inv.left) ≫
      pullback.fst (fiber p R).hom generic) ≫ _ =
      ((DiskSpecialization.arc complexMap 1 one_ne_zero 1).left ≫ (MarkedDiskDensity.disk p R).left) ≫ _
    simp only [Category.assoc, iterated_inv_fst, generic_disk, MarkedDiskDensity.disk_fst]
    rw [← Category.assoc,arc_int]
  · change ((arcQ p 1 1 ≫ genericInclusionOver p generic).left ≫ pullback.fst (fiber p R).hom generic) ≫
      (fiber p R).hom = (DiskSpecialization.arc complexMap 1 one_ne_zero 1 ≫ MarkedDiskDensity.disk p R).left ≫ (fiber p R).hom
    rw [Over.w,Category.assoc,pullback.condition,← Category.assoc]
    change ((arcQ p 1 1 ≫ genericInclusionOver p generic).left ≫
      ((Over.pullback generic).obj (fiber p R)).hom) ≫ generic = _
    rw [Over.w]
    exact sp_comp ..
/-- Density on the integral fiber also holds for the iterated base change
of the disk over a trait. -/
theorem dominant (R k : Type) [CommRing R] [Field k] (red : R →+* k)
    [IsIntegral (fiber p k).left] :
    IsDominant (GoodDiskEquation.point red (MarkedDiskDensity.disk p R)).left := by
  let g := sp red
  let d := MarkedDiskDensity.disk p k
  let u := MarkedDiskDensity.disk p R
  let v := GoodDiskEquation.point red u
  have eqn : v = d ≫ (iterated p g).inv := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · change (v.left ≫ pullback.fst _ g) ≫ _ = (d.left ≫ (iterated p g).inv.left) ≫ _ ≫ _
        rw [Category.assoc d.left,iterated_inv_fst]
        change ((GoodDiskEquation.up red _).left ≫ _) ≫ _ = _
        rw [GoodDiskEquation.up_fst,Over.comp_left,Category.assoc,MarkedDiskDensity.disk_fst,
          ← Category.assoc,arc_int,MarkedDiskDensity.disk_fst]
      · change (v.left ≫ pullback.fst _ g) ≫ (fiber p R).hom =
          ((d ≫ (iterated p g).inv).left ≫ pullback.fst _ g) ≫ (fiber p R).hom
        rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc,← Category.assoc]
        exact congrArg (· ≫ g) (v.w.trans (d ≫ (iterated p g).inv).w.symm)
    · exact v.w.trans (d ≫ (iterated p g).inv).w.symm
  have := MarkedDiskDensity.dominant p k
  change IsDominant v.left
  rw [eqn]
  exact inferInstanceAs (IsDominant (d.left ≫ (iterated p g).inv.left))
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.CuspComparison
