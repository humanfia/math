import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartSections
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.NonspecialLocus
import Mathlib.RingTheory.Flat.TorsionFree
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Polynomial LaurentPolynomial
open Submission.Lib.FiniteProjectiveLineFiber
open scoped Polynomial LaurentPolynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}} (p : X ⟶ Spec (.of R))
abbrev parameterAlgebra {U : X.Opens} (a : Γ(X,U)) : Algebra R[X] Γ(X,U) :=
  letI := openScalars p U
  (Polynomial.aeval (R := R) a).toRingHom.toAlgebra
/-- One affine coordinate chart upstairs in a finite locally free pencil. -/
structure PencilChart where
  U : X.Opens
  affine : IsAffineOpen U
  a : Γ(X,U)
  finite : letI := parameterAlgebra p a; Module.Finite R[X] Γ(X,U)
  projective : letI := parameterAlgebra p a; Module.Projective R[X] Γ(X,U)
/-- A curve covered by the inverse images of the two polynomial charts. -/
structure PencilCover where
  l : PencilChart p
  r : PencilChart p
  cover : l.U ⊔ r.U = ⊤
  left_basic : l.U ⊓ r.U = X.basicOpen l.a
  right_basic : l.U ⊓ r.U = X.basicOpen r.a
  reciprocal : X.presheaf.map (homOfLE (inf_le_left : l.U ⊓ r.U ≤ l.U)).op l.a *
    X.presheaf.map (homOfLE (inf_le_right : l.U ⊓ r.U ≤ r.U)).op r.a = 1
variable (e : Frames X) (c : PencilChart p)
abbrev polynomialScalars : Module R[X] (sections e c.U) :=
  letI := parameterAlgebra p c.a
  Module.compHom _ (algebraMap R[X] Γ(X,c.U))
theorem polynomial_tower :
    letI := sectionScalars p e c.U
    letI := polynomialScalars p e c
    IsScalarTower R R[X] (sections e c.U) := by
  let := openScalars p c.U
  let := sectionScalars p e c.U
  let := polynomialScalars p e c
  apply IsScalarTower.of_algebraMap_smul
  intro x m
  change Polynomial.aeval c.a (Polynomial.C x) • m = (algebraMap R Γ(X,c.U) x) • m
  rw [Polynomial.aeval_C]
theorem polynomial_finite_projective :
    letI := polynomialScalars p e c
    Module.Finite R[X] (sections e c.U) ∧ Module.Projective R[X] (sections e c.U) := by
  let := parameterAlgebra p c.a
  let := polynomialScalars p e c
  have : IsScalarTower R[X] Γ(X,c.U) (sections e c.U) := IsScalarTower.of_compHom ..
  have := c.finite
  have := c.projective
  have := invertible_sections_affine e c.affine
  exact ⟨Module.Finite.trans Γ(X,c.U) _, Module.Projective.trans _ Γ(X,c.U) _⟩
variable {p} (C : PencilCover p)
def overlapUnit : Γ(X,C.l.U ⊓ C.r.U)ˣ := Units.mkOfMulEqOne _ _ C.reciprocal
abbrev laurentMap : R[T;T⁻¹] →+* Γ(X,C.l.U ⊓ C.r.U) :=
  letI := openScalars p (C.l.U ⊓ C.r.U)
  LaurentPolynomial.eval₂ (algebraMap R _) (overlapUnit C)
theorem laurent_left (q : R[X]) :
    letI := openScalars p C.l.U
    laurentMap C q.toLaurent = X.presheaf.map (homOfLE (inf_le_left : C.l.U ⊓ C.r.U ≤ C.l.U)).op
      (Polynomial.aeval C.l.a q) := by
  let := openScalars p C.l.U
  let := openScalars p (C.l.U ⊓ C.r.U)
  exact (eval₂_toLaurent _ _ q).trans (Polynomial.aeval_algHom_apply (restrictOver p inf_le_left) C.l.a q)
theorem laurent_right (q : R[X]) :
    letI := openScalars p C.r.U
    laurentMap C (LaurentPolynomial.invert q.toLaurent) =
      X.presheaf.map (homOfLE (inf_le_right : C.l.U ⊓ C.r.U ≤ C.r.U)).op (Polynomial.aeval C.r.a q) := by
  let := openScalars p C.r.U
  let := openScalars p (C.l.U ⊓ C.r.U)
  let f := restrictOver p (inf_le_right : C.l.U ⊓ C.r.U ≤ C.r.U)
  let g := (laurentMap C).comp (LaurentPolynomial.invert.toRingHom.comp Polynomial.toLaurent)
  let t := f.toRingHom.comp (Polynomial.aeval (R := R) C.r.a).toRingHom
  have eq : g = t := by
    apply Polynomial.ringHom_ext
    · intro r
      change laurentMap C (LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C r))) =
        f (Polynomial.aeval C.r.a (Polynomial.C r))
      rw [toLaurent_C, invert_C, aeval_C, f.commutes]
      exact eval₂_C _ _ _
    · change laurentMap C (LaurentPolynomial.invert (Polynomial.toLaurent Polynomial.X)) =
        f (Polynomial.aeval C.r.a Polynomial.X)
      rw [toLaurent_X, invert_T, aeval_X]
      exact (eval₂_T_neg_n _ _ 1).trans (pow_one _)
  exact DFunLike.congr_fun eq q
variable {U : X.Opens} (aL : R[T;T⁻¹] →+* Γ(X,U)) (i : U ≤ c.U)
  (σ : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹])
theorem isChart_of_localization (hU : U = X.basicOpen c.a)
    (hp : letI := openScalars p c.U
          ∀ q : R[X], aL (σ q.toLaurent) = X.presheaf.map i.hom.op (Polynomial.aeval c.a q)) :
    letI := sectionScalars p e c.U
    letI := sectionScalars p e U
    letI := polynomialScalars p e c
    letI := Module.compHom (sections e U) aL
    LaurentChart.IsChart σ (restrictSections p e i) := by
  let := openScalars p c.U
  let := sectionScalars p e c.U
  let := sectionScalars p e U
  let := polynomialScalars p e c
  let := Module.compHom (sections e U) aL
  let := Module.compHom (sections e U) (X.presheaf.map i.hom.op).hom
  have hloc := localized_restriction e c.affine c.a i hU
  have := (polynomial_finite_projective p e c).2
  constructor
  · intro x y eq
    obtain ⟨n,hn⟩ := IsLocalizedModule.Away.exists_of_eq (f := restrictLinear e i) c.a eq
    apply Module.Flat.isSMulRegular_of_isRegular (M := sections e c.U) (Polynomial.isRegular_X_pow (R := R) n)
    change Polynomial.aeval c.a (Polynomial.X ^ n) • x = Polynomial.aeval c.a (Polynomial.X ^ n) • y
    simpa only [map_pow, aeval_X] using hn
  · intro q x
    change restriction e i (Polynomial.aeval c.a q • x) = aL (σ q.toLaurent) • restriction e i x
    rw [hp, (restriction e i).map_smulₛₗ]
  · intro w
    obtain ⟨n,x,hx⟩ := IsLocalizedModule.Away.surj (restrictLinear e i) c.a w
    refine ⟨n,x,?_⟩
    change aL (σ (T n)) • w = restrictLinear e i x
    rw [← toLaurent_X_pow, hp, map_pow, aeval_X]
    exact hx
/-- The differential of the actual sheaf on a curve with a finite pencil
has a finite projective model over its arbitrary coefficient ring. -/
theorem finite_model_of_pencil :
    letI := sectionScalars p e C.l.U
    letI := sectionScalars p e C.r.U
    letI := sectionScalars p e (C.l.U ⊓ C.r.U)
    ChartComplex.FiniteModel (sectionDiff p e C.l.U C.r.U) := by
  let := openScalars p (C.l.U ⊓ C.r.U)
  let := sectionScalars p e C.l.U
  let := sectionScalars p e C.r.U
  let := sectionScalars p e (C.l.U ⊓ C.r.U)
  let := polynomialScalars p e C.l
  let := polynomialScalars p e C.r
  let := Module.compHom (sections e (C.l.U ⊓ C.r.U)) (laurentMap C)
  have := polynomial_tower p e C.l
  have := polynomial_tower p e C.r
  obtain ⟨hfl,hpl⟩ := polynomial_finite_projective p e C.l
  obtain ⟨hfr,hpr⟩ := polynomial_finite_projective p e C.r
  have : IsScalarTower R R[T;T⁻¹] (sections e (C.l.U ⊓ C.r.U)) := by
    apply IsScalarTower.of_algebraMap_smul
    intro t m
    change laurentMap C (algebraMap R R[T;T⁻¹] t) • m = (algebraMap R Γ(X,C.l.U ⊓ C.r.U) t) • m
    rw [← LaurentPolynomial.C_eq_algebraMap]
    exact congrArg (· • m) (eval₂_C _ _ t)
  have hl := isChart_of_localization e C.l (laurentMap C) inf_le_left AlgEquiv.refl C.left_basic
    (laurent_left C)
  have hr := isChart_of_localization e C.r (laurentMap C) inf_le_right LaurentPolynomial.invert
    C.right_basic (laurent_right C)
  exact ChartComplex.finite_model hl hr.neg
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
