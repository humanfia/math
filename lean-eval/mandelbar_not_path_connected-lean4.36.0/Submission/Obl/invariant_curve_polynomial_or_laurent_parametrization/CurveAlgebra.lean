import Submission.Port.RealIrreducible
import Mathlib

namespace Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization

open Polynomial

/-- Change from two named variables to nested univariate polynomials.
Variable zero is the outer variable and variable one is the inner variable. -/
noncomputable def bivariateEquiv :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  (MvPolynomial.finSuccEquiv ℂ 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)))

private theorem bivariateEquiv_X_zero :
    bivariateEquiv (MvPolynomial.X 0) = X := by
  simp [bivariateEquiv, MvPolynomial.finSuccEquiv_X_zero]

private theorem bivariateEquiv_X_one :
    bivariateEquiv (MvPolynomial.X 1) = C X := by
  change bivariateEquiv (MvPolynomial.X (0 : Fin 1).succ) = C X
  dsimp only [bivariateEquiv, AlgEquiv.trans_apply]
  rw [MvPolynomial.finSuccEquiv_X_succ]
  simp [MvPolynomial.uniqueAlgEquiv_apply]

private theorem bivariateEquiv_C (c : ℂ) :
    bivariateEquiv (MvPolynomial.C c) = C (C c) := by
  exact bivariateEquiv.commutes c

/-- Evaluation commutes with the change of polynomial model. -/
theorem evalEval_bivariateEquiv (p : MvPolynomial (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    (bivariateEquiv p).evalEval (z 1) (z 0) = MvPolynomial.aeval z p := by
  have heq : (evalEvalRingHom (z 1) (z 0)).comp bivariateEquiv.toRingHom =
      (MvPolynomial.aeval z).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change (bivariateEquiv (MvPolynomial.C c)).evalEval (z 1) (z 0) = _
      rw [bivariateEquiv_C]
      simp
    · intro i
      fin_cases i
      · simp [bivariateEquiv_X_zero]
      · simp [bivariateEquiv_X_one]
  exact DFunLike.congr_fun heq p

/-- A bivariate polynomial vanishing on an irreducible complex plane curve
is divisible by its equation. -/
theorem dvd_of_evalEval_zero_imp (R H : Polynomial (Polynomial ℂ))
    (hR : Irreducible R)
    (hzero : ∀ u v : ℂ, R.evalEval u v = 0 → H.evalEval u v = 0) : R ∣ H := by
  let r := bivariateEquiv.symm R
  let h := bivariateEquiv.symm H
  have hr : Irreducible r := Irreducible.map bivariateEquiv.symm hR
  let I : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {r}
  have hI : I.IsPrime := (Ideal.span_singleton_prime hr.ne_zero).mpr hr.prime
  let := hI
  have hmem : h ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ I) := by
    intro z hz
    have hzR : MvPolynomial.aeval z r = 0 :=
      hz r (Ideal.subset_span (Set.mem_singleton r))
    have hconv (p : Polynomial (Polynomial ℂ)) :
        MvPolynomial.aeval z (bivariateEquiv.symm p) = p.evalEval (z 1) (z 0) := by
      rw [← evalEval_bivariateEquiv, AlgEquiv.apply_symm_apply]
    rw [hconv R] at hzR
    exact (hconv H).trans (hzero (z 1) (z 0) hzR)
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus I] at hmem
  have hdiv : r ∣ h := Ideal.mem_span_singleton.mp hmem
  simpa only [r, h, AlgEquiv.apply_symm_apply] using _root_.map_dvd bivariateEquiv hdiv

/-- Substitution by a split polynomial map, as an endomorphism of the bivariate ring. -/
noncomputable def splitSubstitution (F G : Polynomial ℂ) :
    Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
  (compRingHom (G.map C)).comp (mapRingHom (compRingHom F))

/-- Pointwise evaluation of the substitution. -/
theorem evalEval_splitSubstitution (F G : Polynomial ℂ)
    (R : Polynomial (Polynomial ℂ)) (u v : ℂ) :
    (splitSubstitution F G R).evalEval u v = R.evalEval (F.eval u) (G.eval v) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, evalEval_add] using congrArg₂ (· + ·) hp hq
  | monomial n p =>
    simp [splitSubstitution, ← C_mul_X_pow_eq_monomial, evalEval_C, evalEval_map_C, eval_comp]

/-- Pointwise invariance gives the equation needed to descend the split map to the curve ring. -/
theorem invariant_equation_dvd_substitution (F G : Polynomial ℂ)
    (R : Polynomial (Polynomial ℂ)) (hR : Irreducible R)
    (hinv : ∀ u v : ℂ, R.evalEval u v = 0 →
      R.evalEval (F.eval u) (G.eval v) = 0) :
    R ∣ splitSubstitution F G R := by
  apply dvd_of_evalEval_zero_imp R _ hR
  intro u v huv
  rw [evalEval_splitSubstitution]
  exact hinv u v huv

/-- The induced endomorphism of the affine coordinate ring of an invariant curve. -/
noncomputable def curveEndomorphism (F G : Polynomial ℂ)
    (R : Polynomial (Polynomial ℂ)) (hdiv : R ∣ splitSubstitution F G R) :
    AdjoinRoot R →+* AdjoinRoot R :=
  Ideal.quotientMap (Ideal.span {R}) (splitSubstitution F G) <| by
    apply Ideal.span_le.mpr
    intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact Ideal.mem_span_singleton.mpr hdiv

theorem curveEndomorphism_mk (F G : Polynomial ℂ) (R H : Polynomial (Polynomial ℂ))
    (hdiv : R ∣ splitSubstitution F G R) :
    curveEndomorphism F G R hdiv (AdjoinRoot.mk R H) =
      AdjoinRoot.mk R (splitSubstitution F G H) := rfl

/-- The first coordinate remains transcendental in a curve of positive second-coordinate degree. -/
theorem curve_C_injective (R : Polynomial (Polynomial ℂ)) (hR : 0 < R.natDegree) :
    Function.Injective ((AdjoinRoot.mk R).comp C) := by
  intro p q hpq
  apply sub_eq_zero.mp
  by_contra hne
  have hzero : AdjoinRoot.mk R (C (p - q)) = 0 := by
    simpa only [map_sub, sub_eq_zero, RingHom.comp_apply] using hpq
  have hdiv := AdjoinRoot.mk_eq_zero.mp hzero
  have hle := natDegree_le_of_dvd hdiv (C_ne_zero.mpr hne)
  rw [natDegree_C] at hle
  omega

theorem splitSubstitution_C (F G p : Polynomial ℂ) :
    splitSubstitution F G (C p) = C (p.comp F) := by
  simp [splitSubstitution]

theorem splitSubstitution_X (F G : Polynomial ℂ) :
    splitSubstitution F G X = G.map C := by
  simp [splitSubstitution]

/-- The induced endomorphism is injective on the first-coordinate polynomial subring. -/
theorem curveEndomorphism_C_injective (F G : Polynomial ℂ)
    (R : Polynomial (Polynomial ℂ)) (hdiv : R ∣ splitSubstitution F G R)
    (hR : 0 < R.natDegree) (hF : 0 < F.natDegree) :
    Function.Injective (fun p : Polynomial ℂ =>
      curveEndomorphism F G R hdiv (AdjoinRoot.mk R (C p))) := by
  intro p q hpq
  simp only [curveEndomorphism_mk, splitSubstitution_C] at hpq
  have hcomp : p.comp F = q.comp F := curve_C_injective R hR hpq
  apply Polynomial.funext
  intro z
  obtain ⟨u, hu⟩ := IsAlgClosed.eval_surjective hF.ne' z
  have heval := congrArg (fun p : Polynomial ℂ => p.eval u) hcomp
  simpa only [eval_comp, hu] using heval

/-- Every element of the curve ring is algebraic over the first-coordinate polynomial ring. -/
theorem curve_isAlgebraic (R : Polynomial (Polynomial ℂ)) (hR : R ≠ 0)
    (x : AdjoinRoot R) : IsAlgebraic (Polynomial ℂ) x := by
  have h := Algebra.isAlgebraic_adjoin_singleton_iff.mpr (AdjoinRoot.isAlgebraic_root hR)
  rw [AdjoinRoot.adjoinRoot_eq_top] at h
  exact h x (by trivial)

/-- The induced map on an irreducible invariant curve is injective. -/
theorem curveEndomorphism_injective (F G : Polynomial ℂ)
    (R : Polynomial (Polynomial ℂ)) (hdiv : R ∣ splitSubstitution F G R)
    (hirr : Irreducible R) (hR : 0 < R.natDegree) (hF : 0 < F.natDegree) :
    Function.Injective (curveEndomorphism F G R hdiv) := by
  let : IsDomain (AdjoinRoot R) := AdjoinRoot.isDomain_of_prime hirr.prime
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hx0
  obtain ⟨p, hp, hxp⟩ := (curve_isAlgebraic R hirr.ne_zero x).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hx0)
  have hmap := _root_.map_dvd (curveEndomorphism F G R hdiv) hxp
  rw [hx, zero_dvd_iff] at hmap
  have hzero : curveEndomorphism F G R hdiv (AdjoinRoot.mk R (C p)) =
      curveEndomorphism F G R hdiv (AdjoinRoot.mk R (C 0)) := by
    simpa only [C_0, map_zero, AdjoinRoot.algebraMap_eq, AdjoinRoot.of,
      RingHom.comp_apply] using hmap
  exact hp (curveEndomorphism_C_injective F G R hdiv hR hF hzero)

/-- The invariant split map lifts to the curve's function field. -/
noncomputable def curveFunctionFieldEndomorphism (F G : Polynomial ℂ)
    (R : Polynomial (Polynomial ℂ)) (hdiv : R ∣ splitSubstitution F G R)
    (hirr : Irreducible R) (hR : 0 < R.natDegree) (hF : 0 < F.natDegree) :
    FractionRing (AdjoinRoot R) →+* FractionRing (AdjoinRoot R) := by
  let : IsDomain (AdjoinRoot R) := AdjoinRoot.isDomain_of_prime hirr.prime
  exact IsFractionRing.map (curveEndomorphism_injective F G R hdiv hirr hR hF)

end Submission.Obl.invariant_curve_polynomial_or_laurent_parametrization
