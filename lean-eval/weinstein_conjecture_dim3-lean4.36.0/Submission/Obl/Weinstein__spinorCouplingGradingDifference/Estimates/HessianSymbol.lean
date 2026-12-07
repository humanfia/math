-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/HessianSymbol.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.Formulas
import Submission.Lib.FramedMonopole

/-! # Ellipticity of the extended framed monopole Hessian -/

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open scoped Manifold ContDiff

noncomputable section

/-- The real principal symbol of the extended Hessian. The scalar component pairs
the divergence with the gradient in the connection component. -/
def hessianSymbol (ξ : Fin 3 → ℝ) (w : Variation) : Variation :=
  (fun j => ξ (j + 1) * w.1 (j + 2) - ξ (j + 2) * w.1 (j + 1) - ξ j * w.2.2,
   ∑ j, ξ j • cliff j w.2.1, ∑ j, ξ j * w.1 j)

/-- The square of the symbol is scalar on the connection, spinor, and gauge components. -/
theorem hessianSymbol_sq (ξ : Fin 3 → ℝ) (w : Variation) :
    hessianSymbol ξ (hessianSymbol ξ w) = -(∑ j, ξ j ^ 2) • w := by
  rcases w with ⟨b, s, z⟩
  apply Prod.ext
  · funext j
    fin_cases j <;> norm_num [hessianSymbol, Fin.sum_univ_succ, smul_eq_mul] <;> ring
  · apply Prod.ext
    · rcases s with ⟨s₁, s₂⟩
      apply Prod.ext <;> apply Complex.ext <;>
        norm_num [hessianSymbol, Fin.sum_univ_succ, cliff_formula, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, pow_two, smul_eq_mul] <;> ring
    · norm_num [hessianSymbol, Fin.sum_univ_succ, smul_eq_mul]
      ring

/-- Ellipticity at every nonzero real covector. -/
theorem hessianSymbol_injective {ξ : Fin 3 → ℝ} (hξ : ξ ≠ 0) : Function.Injective (hessianSymbol ξ) := by
  have hsum : ∑ j, ξ j ^ 2 ≠ 0 := by
    intro heq
    apply hξ
    funext j
    have h := Finset.single_le_sum (fun i _ => sq_nonneg (ξ i)) (Finset.mem_univ j)
    rw [heq] at h
    exact eq_zero_of_pow_eq_zero (h.antisymm (sq_nonneg _))
  intro v w h
  have h' := congrArg (hessianSymbol ξ) h
  simp_rw [hessianSymbol_sq] at h'
  exact (smul_right_injective _ (neg_ne_zero.mpr hsum)) h'

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c)

omit [MeasurableSpace M] in
private theorem frame_deriv_scalar_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Frame I M) {χ : M → ℝ} {x : M} (hχ : MDifferentiableAt I 𝓘(ℝ) χ x) (j : Fin 3) (v : V) :
    f.deriv j (fun y => χ y • v) x = f.deriv j χ x • v := by
  let T := ContinuousLinearMap.toSpanSingleton ℝ v
  have hT := (T.hasFDerivAt (x := χ x)).hasMFDerivAt.comp x hχ.hasMFDerivAt
  exact DFunLike.congr_fun hT.mfderiv (f.vec j x)

private theorem cliff_zero (j : Fin 3) : cliff j 0 = 0 := by
  fin_cases j <;> simp [cliff_formula]

private theorem cliff_real_smul (j : Fin 3) (t : ℝ) (s : Spinor) :
    cliff j (t • s) = t • cliff j s := by
  fin_cases j <;> ext <;> simp [cliff_formula] <;> ring

/-- Applying the actual Hessian to a scalar test function times a constant variation
at a zero of the test function recovers its principal symbol. -/
theorem hessian_test_function (r : ℝ) (u : Configuration I M) (t : ℝ) (w : Variation)
    {χ : M → ℝ} {x : M} (hχ : MDifferentiableAt I 𝓘(ℝ) χ x) (hx : χ x = 0) :
    hessian g r u t (fun y => χ y • w) x =
      hessianSymbol (fun j => g.frame.deriv j χ x) w := by
  have ds (j : Fin 3) (s : Spinor) := frame_deriv_scalar_const g.frame hχ j s
  have db (j : Fin 3) (b : ℝ) : g.frame.deriv j (fun y => χ y * b) x =
      g.frame.deriv j χ x * b := frame_deriv_scalar_const g.frame hχ j b
  simp [hessian_formula, curl_formula, divergence_formula, dirac_formula, hessianSymbol, hx, cliff_zero,
    ds, db, cliff_real_smul, realPair_formula, smul_eq_mul]

end

end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates
