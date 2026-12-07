import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.Model
import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.ChartGluing
import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.OrderBaseChange
import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.FiniteJAway
namespace Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level
open AlgebraicGeometry CategoryTheory Limits Polynomial
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open Submission.Lib.PointedAlbanese Submission.Lib.PrimaryHeckeDescent Submission.Lib.PrimeEisensteinQuotient
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open MarkedModularOrders ArithmeticCurve PrimeTrait
open scoped TensorProduct PrimeTrait Submission.Lib.PrimeLevelModularUnit
noncomputable section
private theorem localization_int (r : ℕ) [Fact r.Prime] :
    @IsLocalization ℤ _ (I r).primeCompl (O r) _ (Ring.toIntAlgebra _) := by
  convert (inferInstance : IsLocalization (I r).primeCompl (O r)) using 1
  exact Subsingleton.elim _ _
attribute [local instance 2000] Algebra.toModule Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
/-- After gluing the finite-j chart at the local prime, it suffices to
check smoothness of the integer reciprocal order at its cusps. -/
theorem good_of_cusps (p : ℕ) [Fact p.Prime] (M : Model p) (D : FieldFactor M)
    (r : ℕ) [Fact r.Prime] (hrp : r ≠ p)
    (hc : ∀ (P : Ideal (order (sourceParameter p))) [P.IsPrime],
      polynomialMap (sourceParameter p) X ∈ P → Algebra.IsSmoothAt ℤ P) :
    ∃ J : AbelianScheme (Spec (.of (Integers r))),
      Nonempty ((Submission.Lib.GeometricDivisors.baseChange
        (Spec.map (CommRingCat.ofHom (Integers r).subtype)) J).group ≅ D.A.group) := by
  let R := O r
  have := localization_int r
  let t := (sourceParameter p)⁻¹
  let c := (Rat.castHom (functionField p)).comp (algebraMap R ℚ)
  let := (OrderBaseChange.localStructure c t).toAlgebra
  have : Algebra.Smooth R (OrderBaseChange.localOrder c t) := FiniteJAway.smooth p r hrp
  let e := OrderBaseChange.equiv c t (I r).primeCompl
  have hj : Algebra.Smooth R (R ⊗[ℤ] order t) := Algebra.Smooth.of_equiv e.symm
  have := ChartGluing.smooth_of_finite_chart_and_cusps p R hj hc
  have := integers_localization r
  let i := Spec.map (CommRingCat.ofHom (IsLocalization.algEquiv (I r).primeCompl R (Integers r)).toRingHom)
  have hu : Smooth ((Over.pullback i).obj (fiber p R)).hom :=
    inferInstanceAs (Smooth (pullback.snd (fiber p R).hom i))
  have : Smooth (fiber p (Integers r)).hom := by
    rw [← (iterated p i).inv.w]
    infer_instance
  exact good_of_smooth p M D r
end
end Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level
