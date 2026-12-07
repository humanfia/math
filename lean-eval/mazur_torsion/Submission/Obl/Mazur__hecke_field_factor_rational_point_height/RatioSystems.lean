import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.HeckeCube
import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.PolarSections
import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.SectionEvaluation
import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.FieldFunctor
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.CurvePicard Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.PrimaryHeckeDescent
open Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open Mazur__pointed_curve_smooth_abel_sum
open LinearSystems SectionExpansion SectionEvaluation
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} [IsIntegral X] {I : Type} {f : I → X.functionField}
structure Ratios (f : I → X.functionField) where
  frame : Frames X
  denominator : Global frame
  numerator : I → Global frame
  nonzero : genericValue denominator ≠ 0
  ratio : ∀ i, genericValue (numerator i) = genericValue denominator * f i
namespace Ratios
abbrev cls (r : Ratios f) : Picard.Group X := QuotientGroup.mk r.frame
theorem generic_mul {e e' : Frames X} (s : Global e) (t : Global e') :
    genericValue (System.mulSection s t) = genericValue s * genericValue t :=
  map_mul (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (x := genericPoint X) trivial)).hom _ _
def tensor (r : Ratios f) {e : Frames X} (s : Global e) (hs : genericValue s ≠ 0) : Ratios f where
  frame := r.frame * e
  denominator := System.mulSection r.denominator s
  numerator i := System.mulSection (r.numerator i) s
  nonzero := by rw [generic_mul]; exact mul_ne_zero r.nonzero hs
  ratio i := by simp only [generic_mul,r.ratio]; ring
theorem positive_power (r : Ratios f) (n : ℕ) (hn : 0 < n) :
    ∃ t : Ratios f, t.cls = r.cls ^ n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero => exact ⟨r,(pow_one _).symm⟩
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih (by omega)
    refine ⟨t.tensor r.denominator r.nonzero,?_⟩
    change t.cls * r.cls = _
    rw [ht,pow_succ r.cls (m+1)]
variable {A : AbelianScheme baseQ} [IsIntegral A.group.X.left]
private theorem inv_nonzero {e : Frames A.group.X.left} (s : Global e) (hs : genericValue s ≠ 0) :
    genericValue (globalPull (𝟙 A.group.X : A.group.X ⟶ A.group.X)⁻¹.left s) ≠ 0 := by
  let v := (𝟙 A.group.X : A.group.X ⟶ A.group.X)⁻¹
  have eq : v = ι[A.group.X] := by simp [v,GrpObj.inv_eq_inv]
  have : IsIso v.left := by rw [eq]; exact inferInstanceAs (IsIso (((Over.forget baseQ).mapIso (asIso ι[A.group.X])).hom))
  rw [← eval_generic,eval_pull]
  apply eval_generic_ne hs
  change v.left (A.group.X.left.fromSpecStalk _ _) = _
  rw [Scheme.fromSpecStalk_closedPoint,map_generic]
theorem symmetric {f : I → A.group.X.left.functionField} (r : Ratios f) :
    ∃ t : Ratios f, SquareIdentity.Symmetric A t.cls := by
  let v := (𝟙 A.group.X : A.group.X ⟶ A.group.X)⁻¹
  exact ⟨r.tensor (globalPull v.left r.denominator) (inv_nonzero r.denominator r.nonzero),
    SquareIdentity.symmetrize_symmetric A r.cls⟩
/-- Pick finitely many functions determining a map of function fields and
represent them by sections of a line satisfying the square identity. -/
theorem exists_separating {p : ℕ} (hp : p.Prime) (M : Model p) (D : FieldFactor M)
    [IsIntegral D.A.group.X.left] :
    ∃ (J : Finset D.A.group.X.left.functionField) (r : Ratios (fun i : J ↦ i.val)),
      System.SquareLaw D.A r.cls ∧ ∀ φ ψ : D.A.group.X.left.functionField ⟶ D.A.group.X.left.functionField,
        (∀ i : J, φ i.val = ψ i.val) → φ = ψ := by
  let G := D.A.group.X
  have := D.A.smooth
  let := functionAlgebra G
  have := function_essFiniteType G
  let ρ := algebraMap ℚ G.left.functionField
  have hρ : ρ.EssFiniteType := RingHom.essFiniteType_algebraMap.mpr ‹Algebra.EssFiniteType ℚ G.left.functionField›
  let J := hρ.finset
  obtain ⟨e,s,t,hs,ht⟩ := PolarSections.exists_ratios (fun i : J ↦ i.val) G.hom
  let r : Ratios (fun i : J ↦ i.val) := ⟨e,s,t,hs,ht⟩
  obtain ⟨r',hr'⟩ := r.symmetric
  obtain ⟨n,hn,hsquare⟩ := HeckeCube.square hp M D r'.cls hr'
  obtain ⟨r'',heq⟩ := r'.positive_power n hn
  refine ⟨J,r'',heq ▸ hsquare,fun φ ψ h ↦ CommRingCat.hom_ext ?_⟩
  exact hρ.ext (Subsingleton.elim _ _) fun a ha ↦ h ⟨a,ha⟩
end Ratios
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height
