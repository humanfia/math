import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertFamily
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertCycle
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DegreeClass
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
variable {R A T U : Type u} [CommRing R] [CommRing A] [CommRing T] [CommRing U]
variable [Algebra R A] [Algebra R T] [Algebra R U]
theorem testMap_surjective : Function.Surjective (testMap (R := R) (T := T) (U := U)) := by
  intro x
  obtain ⟨f,hf⟩ := Spec.map_surjective x.left
  have h : CommRingCat.ofHom (algebraMap R T) ≫ f = CommRingCat.ofHom (algebraMap R U) := by
    apply Spec.map_injective
    rw [Spec.map_comp,hf]
    exact x.w
  let g : T →ₐ[R] U := ⟨f.hom,fun r => congr($(h) r)⟩
  exact ⟨g,Over.OverMorphism.ext hf⟩
variable {C : Over (Spec (.of R))} [GeometricallyIntegral C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
variable [IsNoetherianRing R] [Algebra.FiniteType R A] {a : A} {n : ℕ}
variable (W : AffineOpen C A) (hu : (Polynomial.aeval (R := R) a).toRingHom.FormallyUnramified)
    (hf : (Polynomial.aeval (R := R) a).toRingHom.Flat)
theorem AffineOpen.at_field {k : Type u} [Field k] [IsAlgClosed k] [Algebra R k]
    (p : Point R (powers a n) k) :
    ∃ D : (affineTest R k ⟶ C) →₀ ℤ, DegreeClass.total D = n ∧
      W.lineClass hu hf p = fiberClass C (affineTest R k).hom (.ofAdd D) := by
  let t := (affineTest R k).hom
  let s := pullback.snd C.hom t
  have : IsIntegral (pullback C.hom t) := fiberIntegral C t
  have : IsLocallyNoetherian (pullback C.hom t) := fiberLocallyNoetherian C t
  have : AlgebraicGeometry.IsNoetherian (pullback C.hom t) := fiberNoetherian C t
  let j := W.intoCurve k
  have : IsOpenImmersion j := W.open_intoCurve
  have := p.isClosedImmersion j s W.intoCurve_snd
  let D := p.cycle s j W.intoCurve_snd
  let e := Finsupp.domCongr (M := ℤ) (pointsEquiv C t)
  obtain ⟨D',hD'⟩ := e.surjective D
  refine ⟨D', (DegreeClass.total_domCongr _ D').symm.trans
    ((congrArg DegreeClass.total hD').trans (p.degree_cycle s j W.intoCurve_snd)),?_⟩
  change W.lineClass hu hf p = CurveDivisors.lineClass (dvr_curve_point s) (.ofAdd (e D'))
  rw [hD']
  exact p.lineClass_cycle s j W.intoCurve_snd hu (W.isCartier hu hf p)
theorem AffineOpen.hasDegree (p : Point R (powers a n) T) :
    DegreeClass.HasDegree (affineTest R T) n (W.lineClass hu hf p) := by
  intro k _ _ t x
  obtain ⟨φ,rfl⟩ := Spec.map_surjective t
  let : Algebra R k := φ.hom.toAlgebra
  obtain ⟨h,rfl⟩ := testMap_surjective (R := R) (T := T) (U := k) x
  obtain ⟨D,hD,eD⟩ := W.at_field hu hf (p.map _ h)
  exact ⟨D,hD,(W.pull_lineClass hu hf p h).trans eD⟩
variable (c : Over.mk (𝟙 (Spec (.of R))) ⟶ C) (d : Picard.Group (C ⊗ C).left)
    (hd : IsPointClass C d)
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
