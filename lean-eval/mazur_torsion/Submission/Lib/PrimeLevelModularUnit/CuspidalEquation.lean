-- Adapted from: here:root
import Submission.Lib.PrimeLevelModularUnit.CuspidalUnit
namespace Submission.Lib.PrimeLevelModularUnit
open UpperHalfPlane ModularForm Polynomial Filter
open Lib.ModularPolynomialChart Lib.PrimeModularPolynomial
open scoped Manifold Topology Derivative Polynomial.Bivariate
noncomputable section
/-- The derivative with respect to the coefficient variable of an iterated polynomial. -/
def firstPartial (P : ℤ[X][X]) : ℤ[X][X] := Bivariate.swap (derivative (Bivariate.swap P))
private lemma firstPartial_C (f : ℤ[X]) : firstPartial (C f) = C f.derivative := by
  simp [firstPartial,Bivariate.swap_C,derivative_map,Bivariate.swap_map_C]
private lemma firstPartial_add (P Q : ℤ[X][X]) : firstPartial (P+Q) = firstPartial P+firstPartial Q := by
  simp [firstPartial]
private lemma firstPartial_mul_X (P : ℤ[X][X]) : firstPartial (P*X) = firstPartial P*X := by
  simp [firstPartial,Bivariate.swap_Y,Bivariate.swap_X,derivative_mul]
private abbrev ev {K : Type*} [CommRing K] (u v : K) : ℤ[X][X] →+* K :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom K) u) v
private lemma eval_C {K : Type*} [CommRing K] (u v : K) (a : ℤ[X]) : ev u v (C a) = aeval u a := by
  simp [ev,aeval_def]
private lemma eval_X {K : Type*} [CommRing K] (u v : K) : ev u v X = v := by simp [ev]
/-- Bivariate chain rule, keeping the two integral partial derivative
polynomials available for subsequent evaluation in any function field. -/
theorem bivar_chain (P : ℤ[X][X]) {u v : ℂ → ℂ} {w u' v' : ℂ}
    (hu : HasDerivAt u u' w) (hv : HasDerivAt v v' w) :
    HasDerivAt (fun z => bivarEval P (u z) (v z))
      (bivarEval (firstPartial P) (u w) (v w)*u' + bivarEval P.derivative (u w) (v w)*v') w := by
  change HasDerivAt (fun z => ev (u z) (v z) P)
    (ev (u w) (v w) (firstPartial P)*u' + ev (u w) (v w) P.derivative*v') w
  induction P using Polynomial.induction_on with
  | C a =>
    simp only [firstPartial_C,eval_C,derivative_C,map_zero,zero_mul,add_zero]
    exact (a.hasDerivAt_aeval (u w)).comp w hu
  | add p r hp hr =>
    simpa only [firstPartial_add,derivative_add,map_add,add_mul,add_add_add_comm] using hp.fun_add hr
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    set Q := C a * X^n
    simp only [firstPartial_mul_X,derivative_mul,derivative_X,mul_one,map_add,map_mul,eval_X]
    convert ih.fun_mul hv using 1
    ring
set_option maxHeartbeats 700000 in
/-- The two differentiated branches of Φ yield the discriminant ratio already
on the integral plane modular curve, after clearing denominators. -/
theorem discriminant_plane_equation (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    let u := j τ
    let v := j (AInf p • τ)
    let b := bivarEval (phi p).derivative u v
    let a := bivarEval (firstPartial (phi p)) u v
    b^6*(p:ℂ)^6*v^4*(v-1728)^3*discriminant (AInf p • τ) =
      a^6*u^4*(u-1728)^3*discriminant τ := by
  let g : ℍ → ℂ := fun z => j (AInf p • z)
  have hg : MDiff g := mdifferentiable_f (m := p) none
  let ξ := (τ:ℂ)
  let u := j τ
  let v := g τ
  let b := bivarEval (phi p).derivative u v
  let a := bivarEval (firstPartial (phi p)) u v
  have hd := bivar_chain (phi p) (mdifferentiableAt_iff.mp (mdifferentiable_j τ)).hasDerivAt
    (mdifferentiableAt_iff.mp (hg τ)).hasDerivAt
  have he (w : ℂ) : bivarEval (phi p) (j (ofComplex w)) (g (ofComplex w)) = 0 := by
    simpa only [bivarEval,specializeZ,Polynomial.coe_mapRingHom,Polynomial.eval_map,f_none,g,
      aeval_def,algebraMap_int_eq] using eval_phi p (ofComplex w) none
  have hf : deriv (fun w : ℂ => bivarEval (phi p) (j (ofComplex w)) (g (ofComplex w))) ξ = 0 := by
    exact ((hasDerivAt_const ξ (0:ℂ)).congr_of_eventuallyEq (Filter.Eventually.of_forall he)).deriv
  have h := hd.deriv.symm.trans hf
  simp only [Function.comp_apply,ofComplex_apply] at h
  change a*deriv (j ∘ ofComplex) ξ + b*deriv (g ∘ ofComplex) ξ = 0 at h
  have hn : b * D g τ = -(a * D j τ) := by
    unfold Derivative.normalizedDerivOfComplex
    linear_combination (2*Real.pi*Complex.I : ℂ)⁻¹*h
  have he' := congrArg (fun z : ℂ => z^6) hn
  change (b * D (fun w => j (AInf p • w)) τ)^6 = (-(a*D j τ))^6 at he'
  rw [deriv_scale _ _ mdifferentiable_j] at he'
  simp only [mul_pow,Even.neg_pow (show Even 6 by decide),deriv_j_sixth] at he'
  dsimp only
  change b^6 * (p:ℂ)^6 * v^4 * (v-1728)^3 * discriminant (AInf p • τ) =
    a^6*u^4*(u-1728)^3*discriminant τ
  dsimp only [u,v,g]
  linear_combination he'
end
end Submission.Lib.PrimeLevelModularUnit
