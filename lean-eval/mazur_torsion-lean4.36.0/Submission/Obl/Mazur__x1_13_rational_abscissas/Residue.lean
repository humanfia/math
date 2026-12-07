import Submission.Lib.LevelThirteenDescent
namespace Submission.Obl.Mazur__x1_13_rational_abscissas
open Polynomial Submission.Lib.LevelThirteenDescent
noncomputable section
/-- Return a squareclass identity in the sextic field to a polynomial
congruence modulo the curve polynomial. -/
theorem square_congruence (u : ℚ[X]) (c : ℚ) (w : RootField)
    (h : aeval theta u = algebraMap ℚ RootField c * w^2) :
    ∃ a : ℚ[X], curvePolynomial ∣ a^2 - C c * u := by
  let R := AdjoinRoot curvePolynomial
  let r : R := AdjoinRoot.root curvePolynomial
  let s : ℚ[X] := C (-1/2 : ℚ) * (X^5 + 2*X^4 + 2*X^2 + 7*X + 3)
  let z : R := AdjoinRoot.mk curvePolynomial s
  have hs : curvePolynomial ∣ s^2 - X := by
    refine ⟨C (1/4 : ℚ) * (X^4 + 2*X^3 - X^2 + 2*X + 9), ?_⟩
    apply Polynomial.funext
    intro x
    simp [s, curvePolynomial, eval_ofNat]
    ring
  have hz : z^2 = r := by
    have := AdjoinRoot.mk_eq_zero.mpr hs
    simpa [z, r, map_sub, sub_eq_zero] using this
  have hs' : curvePolynomial ∣ (X^3 + 3*X^2 + 4*X + 1) + s*(2*X^2+4*X+2) := by
    refine ⟨-2-X, ?_⟩
    apply Polynomial.funext
    intro x
    simp [s, curvePolynomial, eval_ofNat]
    ring
  have hz' : (r^3+3*r^2+4*r+1) + z*(2*r^2+4*r+2) = 0 := by
    simpa [r,z,map_ofNat] using AdjoinRoot.mk_eq_zero.mpr hs'
  have hH : fieldPolynomial.eval₂ (algebraMap ℚ R) z = 0 := by
    rw [fieldPolynomial]
    simp only [eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_ofNat,eval₂_one]
    calc
      _ = ((z^2)^3+3*(z^2)^2+4*z^2+1) + z*(2*(z^2)^2+4*z^2+2) := by ring
      _ = 0 := by rw [hz]; exact hz'
  let φ : RootField →ₐ[ℚ] R :=
    AdjoinRoot.liftAlgHom fieldPolynomial (Algebra.ofId ℚ R) z hH
  have hθ : φ theta = r := by
    rw [theta, map_pow]
    exact (congrArg (fun a : R => a^2) (AdjoinRoot.liftAlgHom_root fieldPolynomial (Algebra.ofId ℚ R) z hH)).trans hz
  have he : AdjoinRoot.mk curvePolynomial u = algebraMap ℚ R c * (φ w)^2 := by
    rw [← AdjoinRoot.aeval_eq]
    simpa only [← aeval_algHom_apply, hθ, map_mul, map_pow, AlgHom.commutes] using
      congrArg φ h
  obtain ⟨a,ha⟩ := AdjoinRoot.mk_surjective (algebraMap ℚ R c * φ w)
  refine ⟨a, AdjoinRoot.mk_eq_zero.mp ?_⟩
  rw [map_sub, map_pow, ha, map_mul, AdjoinRoot.mk_C, he]
  change (algebraMap ℚ R c * φ w)^2 - algebraMap ℚ R c * (algebraMap ℚ R c * (φ w)^2) = 0
  ring
end
end Submission.Obl.Mazur__x1_13_rational_abscissas
