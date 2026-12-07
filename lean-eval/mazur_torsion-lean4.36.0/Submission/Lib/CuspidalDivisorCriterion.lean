-- Adapted from: here:o050
import Submission.Lib.CuspidalDivisorCriterion.ModelFunctions
import Submission.Lib.CuspidalDivisorCriterion.DivisorConstant
import Submission.Lib.CuspidalRootObstruction
import Submission.Lib.CuspidalTorsion
namespace Submission.Lib.CuspidalDivisorCriterion
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.GeometricDivisors Submission.Lib.CuspidalTorsion
open Submission.Lib.CuspidalRootObstruction Submission.Lib.ModularCuspChart
open Submission.Lib.PrimeChartGenericFiber
noncomputable section
private abbrev Qbar := AlgebraicClosure ℚ
private abbrev qField := FractionRing (PowerSeries Qbar)
private local instance : CharZero (PowerSeries Qbar) := PowerSeries.constantCoeff.charZero
private local instance : CharZero qField := IsFractionRing.charZero (PowerSeries Qbar)
private abbrev qConst : Qbar →+* qField :=
  (algebraMap (PowerSeries Qbar) qField).comp PowerSeries.C
/-- Every image of an algebraic number in the Laurent series field is a constant. -/
private theorem expansion_algebraic (s : Qbar →+* qField) (a : Qbar) :
    ∃ b : Qbar, qConst b = s a := by
  let g := qConst.toRatAlgHom
  let L := g.fieldRange
  have : IsAlgClosed L := IsAlgClosed.of_ringEquiv _ _ g.equivFieldRange.toRingEquiv
  have h : IsIntegral ℚ (s a) := (Algebra.IsIntegral.isIntegral (R := ℚ) a).map_of_comp_eq
    (RingHom.id ℚ) s (Subsingleton.elim _ _)
  exact h.mem_intermediateField_of_minpoly_splits (F := L) (IsAlgClosed.splits _)
variable {X : Over (Spec (.of ℚ))} [GeometricallyIntegral X.hom]
abbrev geometricCurve (X : Over (Spec (.of ℚ))) :=
  pullback X.hom (geometricPoint ℚ)
abbrev geometricStructure (X : Over (Spec (.of ℚ))) :=
  pullback.snd X.hom (geometricPoint ℚ)
private local instance curveIntegral : IsIntegral (geometricCurve X) :=
  pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := X.hom)) _ _
/-- The point of the geometric fiber used in the definition of a principal divisor. -/
def divisorPoint (x : Points X) : geometricCurve X :=
  (pullback.lift x.left (𝟙 _) (x.w.trans (Category.id_comp _).symm))
    (IsLocalRing.closedPoint Qbar)
omit [GeometricallyIntegral X.hom] in
private theorem closed_point_surjective [LocallyOfFiniteType X.hom] (x : geometricCurve X) (hx : IsClosed ({x} : Set _)) :
    ∃ a : Points X, divisorPoint a = x := by
  let p := geometricStructure X
  have : LocallyOfFiniteType p := inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
  let y := pointOfClosedPoint p x hx
  have hy : y ≫ p = 𝟙 _ := pointOfClosedPoint_comp p x hx
  let a : Points X := Over.homMk (y ≫ pullback.fst X.hom (geometricPoint ℚ)) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ geometricPoint ℚ) hy).trans (Category.id_comp _))
  have hl : pullback.lift a.left (𝟙 _) (a.w.trans (Category.id_comp _).symm) = y := by
    apply pullback.hom_ext
    · exact pullback.lift_fst ..
    · rw [pullback.lift_snd]
      exact hy.symm
  exact ⟨a, (congrArg (fun v : Spec (.of Qbar) ⟶ geometricCurve X => v (IsLocalRing.closedPoint Qbar)) hl).trans
    (pointOfClosedPoint_apply p x hx _)⟩
variable [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
/-- Matching orders at the geometric points give a power identity up to a
nonzero constant on a complete smooth curve. -/
theorem power_of_orders (D : DivisorZero X) {n : ℕ} (hD : IsPrincipal D)
    (u : (geometricCurve X).functionField) (hu : u ≠ 0)
    (huD : ∀ x : Points X, (geometricCurve X).ord u (divisorPoint x) = n * D.val x) :
    ∃ (f : (geometricCurve X).functionField) (c : Qbar), c ≠ 0 ∧
      f^n = curveConstant (geometricStructure X) c * u := by
  obtain ⟨f, hf, hfD⟩ := hD
  let p := geometricStructure X
  have : SmoothOfRelativeDimension 1 p := inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd _ _))
  have : IsProper p := inferInstanceAs (IsProper (pullback.snd _ _))
  have hc (x : geometricCurve X) (hx : IsClosed ({x} : Set _)) : 0 ≤ (geometricCurve X).ord (f^n/u) x := by
    obtain ⟨a,rfl⟩ := closed_point_surjective x hx
    rw [Scheme.ord_div _ (pow_ne_zero n hf) hu, Scheme.ord_pow, huD]
    change 0 ≤ (n : ℤ) * (geometricCurve X).ord f (divisorPoint a) - _
    rw [← (show D.val a = (geometricCurve X).ord f (divisorPoint a) from hfD a), sub_self]
  obtain ⟨c, he⟩ := constant_of_ord_nonneg p (f^n/u) hc
  refine ⟨f, c, ?_, (div_eq_iff hu).mp he.symm⟩
  rintro rfl
  rw [map_zero] at he
  exact div_ne_zero (pow_ne_zero n hf) hu he.symm
omit [SmoothOfRelativeDimension 1 X.hom] in
/-- A discriminant with the standard cusp orders cuts out the full specified
cuspidal multiple as a principal divisor. -/
theorem cusp_multiple_principal_of_orders {p : ℕ} [Fact p.Prime]
    (i : (Over.pullback genericInclusion).obj (chart p) ⟶ X)
    (u : (geometricCurve X).functionField) (hu : u ≠ 0)
    (hdiv : ∀ x : Points X, (geometricCurve X).ord u (divisorPoint x) =
      (p - 1 : ℕ) * (cuspDifference p i).val x) :
    IsPrincipal ((p-1) • cuspDifference p i) := by
  refine ⟨u, hu, fun x => ?_⟩
  change ((p-1) • cuspDifference p i).val x = (geometricCurve X).ord u (divisorPoint x)
  simpa only [AddSubgroup.coe_nsmul, Finsupp.smul_apply, nsmul_eq_mul] using (hdiv x).symm
/-- The order of any principal multiple of the geometric cusp difference
satisfies the bound from the first coefficient of the modular unit. -/
theorem dvd_of_principal_cusp_multiple {p : ℕ} [Fact p.Prime]
    (i : (Over.pullback genericInclusion).obj (chart p) ⟶ X) [IsOpenImmersion i.left]
    (u : (geometricCurve X).functionField) (hu : u ≠ 0)
    (hq : modelExpansion Qbar i u = mapIntFraction Qbar (discrRatio p))
    (hdiv : ∀ x : Points X, (geometricCurve X).ord u (divisorPoint x) =
      (p - 1 : ℕ) * (cuspDifference p i).val x)
    (d : ℕ) (hd : IsPrincipal (d • cuspDifference p i)) : p-1 ∣ 24*d := by
  have hord (x : Points X) : (geometricCurve X).ord (u^d) (divisorPoint x) =
      (p-1 : ℕ) * (d • cuspDifference p i).val x := by
    rw [Scheme.ord_pow, hdiv]
    simp only [AddSubgroup.coe_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
    ring
  obtain ⟨f, c, hc, hpow⟩ := power_of_orders _ hd (u^d) (pow_ne_zero d hu) hord
  let s := (modelExpansion Qbar i).comp (curveConstant (geometricStructure X))
  obtain ⟨a, ha⟩ := expansion_algebraic s c
  have ha0 : a ≠ 0 := fun h => hc (s.injective (by simpa [h] using ha.symm))
  apply levelPred_dvd_on_model Qbar i d f a ha0
  rw [← map_pow, hpow, map_mul, map_pow, hq]
  exact congrArg (· * mapIntFraction Qbar (discrRatio p)^d) ha.symm
/-- The divisor formula for the modular unit implies nonprincipality of the
cusp difference, without a separate genus computation. -/
theorem cusp_nonprincipal_of_discriminant_unit {p : ℕ} [Fact p.Prime] (hp : 13 < p)
    (i : (Over.pullback genericInclusion).obj (chart p) ⟶ X) [IsOpenImmersion i.left]
    (u : (geometricCurve X).functionField) (hu : u ≠ 0)
    (hq : modelExpansion Qbar i u = mapIntFraction Qbar (discrRatio p))
    (hdiv : ∀ x : Points X, (geometricCurve X).ord u (divisorPoint x) =
      (p - 1 : ℕ) * (cuspDifference p i).val x) :
    ¬ IsPrincipal (cuspDifference p i) := by
  intro h
  apply levelPred_not_dvd_24 hp
  simpa using dvd_of_principal_cusp_multiple i u hu hq hdiv 1 (by simpa using h)
end
end Submission.Lib.CuspidalDivisorCriterion
