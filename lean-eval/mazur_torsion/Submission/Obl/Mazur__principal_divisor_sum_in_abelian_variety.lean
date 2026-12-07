import Mathlib
import ChallengeDeps
import Submission.Lib.GeometricDivisors
import Submission.Lib.PointedAlbanese
import Submission.Lib.CurvePicard.CurvePoints
import Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety.Parameter
import Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety.Sheets
set_option linter.unusedVariables false
open AlgebraicGeometry CategoryTheory Limits MonObj
open Submission.Lib.GeometricDivisors
open Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
set_option backward.isDefEq.respectTransparency false in
theorem Submission.Mazur.principal_divisor_sum_in_abelian_variety : ∀ (X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℚ))) [AlgebraicGeometry.SmoothOfRelativeDimension 1 X.hom] [AlgebraicGeometry.IsProper X.hom] [AlgebraicGeometry.GeometricallyIntegral X.hom] (B : Submission.Lib.PointedAlbanese.AbelianScheme (AlgebraicGeometry.Spec (CommRingCat.of ℚ))) (f : Quiver.Hom X B.group.X) (Dv : Submission.Lib.GeometricDivisors.DivisorZero X), Submission.Lib.GeometricDivisors.IsPrincipal Dv → Dv ∈ Submission.Lib.GeometricDivisors.relations B f := by
  classical
  intro X _ _ _ B f D hpr
  let k := AlgebraicClosure ℚ
  let d := geometricPoint ℚ
  let Y := pullback X.hom d
  let s := pullback.snd X.hom d
  have : IsIntegral Y := pullback_of_geometrically
    (GeometricallyIntegral.geometrically_isIntegral (f := X.hom)) _ _
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  have := B.commutative
  have := B.proper
  let e := Submission.Lib.CurvePicard.fiberPointEquiv X d
  obtain ⟨u, hu, ho⟩ := hpr
  have hD (x : Points X) : D.val x = Y.ord u ((e x).val (IsLocalRing.closedPoint k)) := ho x
  change D.val.prod (fun x n => (x ≫ f) ^ n) = 1
  obtain h | ⟨φ, hinj, hc, hparam⟩ := parameter_or_zero s u hu
  · have hz : D.val = 0 := Finsupp.ext fun x => (hD x).trans (h _)
    simp [hz]
  obtain ⟨P⟩ := exists_affinePencil s φ hinj hc
  let j : Over.mk (s ≫ d) ⟶ X := Over.homMk (pullback.fst X.hom d) pullback.condition
  obtain ⟨I, instI, a, b, he⟩ := exists_equal_sheet_products P d B.group.X (j ≫ f)
  let point (p : CurveSection s) : Points X := e.symm p
  have hv (p : CurveSection s) : sectionOver d p ≫ j ≫ f = point p ≫ f := by
    rw [← Category.assoc]
    rfl
  have hn (g : I → CurveSection s) (x : Points X) :
      Nat.card {i // g i = e x} = Nat.card {i // point (g i) = x} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun i => e.symm_apply_eq.symm)
  apply product_of_counts D.val (fun x => x ≫ f) (fun i => point (a.sectionAt i))
    (fun i => point (b.sectionAt i))
  · intro x
    rw [hD, hparam, order_difference a b hinj hc (e x), hn, hn]
  · simpa only [hv] using he
