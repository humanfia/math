import Submission.Obl.Mazur__hecke_translate_unramified_stalk.ClosedOverlap
import Submission.Obl.Mazur__prime_level_chart_compactification
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartNormalization
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Lib.PrimeChartCompactification.ChartModel
open Submission.Lib.FiniteProjectiveLineFiber
open Submission.Lib.PrimeChartFiniteJ
open Submission.Obl.Mazur__prime_level_chart_compactification
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five (sectionMap)
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
/-- A proper integral pointed curve over a field has only constant global
functions. The same applies to the residue fiber with its inherited section. -/
theorem isIso_field_appTop {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (w : X ⟶ Spec (.of k)) [UniversallyClosed w]
    (c : Spec (.of k) ⟶ X) (hw : c ≫ w = 𝟙 _) : IsIso w.appTop := by
  let := (isField_of_universallyClosed k w).toField
  have h (x : Γ(Spec (.of k),⊤)) : c.appTop (w.appTop x) = x :=
    congrArg (fun f : Spec (.of k) ⟶ _ => f.appTop x) hw
  apply (ConcreteCategory.isIso_iff_bijective w.appTop).mpr
  exact ⟨(show Function.LeftInverse c.appTop w.appTop from h).injective,
    fun x => ⟨c.appTop x,c.appTop.hom.injective (h _)⟩⟩
/-- The quotient of functions on the intersection of the two standard affine
charts of a finite cover of the projective line is finite over the base. -/
theorem finite_cover_overlap {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} (m : X ⟶ Proj (grading R)) [IsFinite m] :
    noetherianOverlap (m ≫ structureMap R) (m ⁻¹ᵁ coordOpen R 1) (m ⁻¹ᵁ coordOpen R 0) := by
  let U := m ⁻¹ᵁ coordOpen R 1
  let V := m ⁻¹ᵁ coordOpen R 0
  let w := m ≫ structureMap R
  let (L : X.Opens) := openScalars w L
  let a := m.app (coordOpen R 1) (coordSection R 1 0)
  let b := m.app (coordOpen R 0) (coordSection R 0 1)
  have hU : IsAffineOpen U := (coordAffine R 1).preimage _
  have hV : IsAffineOpen V := (coordAffine R 0).preimage _
  have ha : U ⊓ V = X.basicOpen a := by
    rw [← Scheme.preimage_basicOpen,← basicOpen_ratioSection (coordMem R 1) (coordMem R 0)]
    exact (m.preimage_inf ..).symm
  have hb : U ⊓ V = X.basicOpen b := by
    rw [← Scheme.preimage_basicOpen,← basicOpen_ratioSection (coordMem R 0) (coordMem R 1),inf_comm]
    exact (m.preimage_inf ..).symm
  let f := restrictOver w (inf_le_left : U ⊓ V ≤ U)
  let g := restrictOver w (inf_le_right : U ⊓ V ≤ V)
  have hab : f a * g b = 1 := by
    have H := congrArg (m.app (coordOpen R 1 ⊓ coordOpen R 0))
      (reciprocal_ratioSections (coordMem R 1) (coordMem R 0))
    rw [map_mul,map_one] at H
    apply Eq.trans _ H
    exact congrArg₂ (· * ·)
      ((congrArg (fun h : Γ(Proj (grading R),coordOpen R 1) ⟶ _ => h (coordSection R 1 0))
        (m.naturality (homOfLE (inf_le_left : coordOpen R 1 ⊓ coordOpen R 0 ≤ _)).op)).symm)
      ((congrArg (fun h : Γ(Proj (grading R),coordOpen R 0) ⟶ _ => h (coordSection R 0 1))
        (m.naturality (homOfLE (inf_le_right : coordOpen R 1 ⊓ coordOpen R 0 ≤ _)).op)).symm)
  let := openScalars (structureMap R) (coordOpen R 0)
  have hfin : (Polynomial.aeval (R := R) b).toRingHom.Finite := by
    have hcomp : (Polynomial.aeval (R := R) b).toRingHom = (m.app (coordOpen R 0)).hom.comp
        (Polynomial.aeval (R := R) (coordSection R 0 1)).toRingHom :=
      RingHom.ext (Polynomial.aeval_algHom_apply (sectionPull (structureMap R) m (coordOpen R 0)) _)
    rw [hcomp]
    apply (IsFinite.finite_app m _ (coordAffine R 0)).comp
    apply RingHom.Finite.of_surjective
    intro x
    refine ⟨finiteLineSections R x, (finiteLineSections R).injective ?_⟩
    change finiteLineSections R (Polynomial.aeval _ _) = _
    rw [← Polynomial.aeval_algHom_apply (finiteLineSections R) (coordSection R 0 1),
      finiteLineSections_j,Polynomial.aeval_X_left_apply]
  let := (X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom.toAlgebra
  let := (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom.toAlgebra
  have := hU.isLocalization_of_eq_basicOpen a (homOfLE inf_le_left) ha
  have := hV.isLocalization_of_eq_basicOpen b (homOfLE inf_le_right) hb
  have hM := finite_quotient_of_reciprocal_parameters g f b a ((mul_comm ..).trans hab) hfin
    (IsLocalization.Away.surj b) (IsLocalization.Away.surj a)
  rw [sup_comm] at hM
  exact inferInstanceAs (IsNoetherian R (Γ(X,U ⊓ V) ⧸ (f.toLinearMap.range ⊔ g.toLinearMap.range)))
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
