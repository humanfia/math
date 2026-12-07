import Mathlib
import ChallengeDeps
import Submission.Lib.ModularCuspChart
import Submission.Lib.PrimeModularResultant
import Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial.Irreducibility
import Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial.ModularRoot
import Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial.IsogenyRoot
set_option linter.unusedVariables false
open WeierstrassCurve.Affine Polynomial
open Submission.Lib.ModularCuspChart Submission.Lib.ModularPolynomialChart
open Submission.Lib.PrimeModularPolynomial
open Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
namespace Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
/-- A rational modular-equation root over a nonintegral rational base lifts to the chart. -/
theorem chartPoint_of_nonintegral_phi_root {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : a.den ≠ 1) (hb : ((phi p).map (eval₂RingHom (Int.castRingHom ℚ) a)).IsRoot b) :
    ∃ s : chartAlgebra p →ₐ[BaseRing] ℚ, s (parameter p) = a⁻¹ := by
  have hs : ((phi p).map (eval₂RingHom (Int.castRingHom ℚ) a)).Separable :=
    Lib.PrimeModularResultant.separable_at_nonintegral p ha
  apply chartPoint_of_simple_phi_root a b (fun h => ha (by simp [h]))
    (phi_irreducible_of_separable a hs)
  · simpa only [IsRoot.def, eval_map, bivarEval] using hb
  · have hd := hs.eval₂_derivative_ne_zero (RingHom.id ℚ) (x := b) (by
      simpa only [eval₂_id] using hb.eq_zero)
    simpa only [eval₂_id, derivative_map, eval_map, bivarEval] using hd
end Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
theorem Submission.Mazur.x0_point_of_rational_kernel_polynomial : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] [DecidableEq (AlgebraicClosure ℚ)] (T : WeierstrassCurve.Affine.Point (E.baseChange (AlgebraicClosure ℚ))) (g : Polynomial ℚ), Nat.Prime (addOrderOf T) → E.j.den ≠ 1 → g.Monic → g.Separable → g.natDegree = addOrderOf T / 2 → (∀ (x y : AlgebraicClosure ℚ) (h : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Nonsingular x y), Polynomial.aeval x g = 0 ↔ WeierstrassCurve.Affine.Point.some x y h ∈ AddSubgroup.zmultiples T) → ∃ s : Submission.Lib.ModularCuspChart.chartAlgebra (addOrderOf T) →ₐ[Submission.Lib.ModularCuspChart.BaseRing] ℚ, s (Submission.Lib.ModularCuspChart.parameter (addOrderOf T)) = E.j⁻¹ := by
  intro E _ _ T g hprime hden _ _ _ hker
  let : Fact (Nat.Prime (addOrderOf T)) := ⟨hprime⟩
  have hstable (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
      Point.map σ.toAlgHom T ∈ AddSubgroup.zmultiples T := by
    cases T with
    | zero => exact (AddSubgroup.zmultiples _).zero_mem
    | some x y h =>
      have hx := (hker x y h).mpr (AddSubgroup.mem_zmultiples _)
      rw [Point.map_some]
      apply (hker _ _ _).mp
      rw [aeval_algHom_apply, hx, map_zero]
  obtain ⟨b, hb⟩ := prime_modular_root_from_kernel E T hstable
  exact chartPoint_of_nonintegral_phi_root hden hb
