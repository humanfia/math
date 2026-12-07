import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.MvPolynomial.Basic

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Filter
open scoped Topology ContDiff

noncomputable section

/-- Evaluation of a polynomial in finitely many scalar coordinates is smooth. -/
theorem contDiff_mvPolynomial_eval {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type*} [Fintype ι] (p : MvPolynomial ι 𝕜) (r : ℕ∞ω) :
    ContDiff 𝕜 r (fun a : ι → 𝕜 => MvPolynomial.eval a p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (contDiff_const : ContDiff 𝕜 r (fun _ : ι → 𝕜 => c))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply 𝕜 𝕜 i)

/-- Polynomial evaluation is jointly smooth in parameters and the last variable. -/
theorem contDiff_polynomial_family {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type*} [Fintype ι] (P : Polynomial (MvPolynomial ι 𝕜)) (r : ℕ∞ω) :
    ContDiff 𝕜 r
      (fun z : (ι → 𝕜) × 𝕜 => Polynomial.eval₂ (MvPolynomial.eval z.1) z.2 P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa using hP.add hQ
  | monomial k p =>
    simpa using ((contDiff_mvPolynomial_eval p r).comp contDiff_fst).mul
      (contDiff_snd.pow k)

/-- A simple real or complex polynomial root has a smooth local branch, unique
among roots sufficiently near the given root. -/
theorem exists_local_polynomial_root {𝕜 : Type*} [RCLike 𝕜]
    {ι : Type*} [Fintype ι] (P : Polynomial (MvPolynomial ι 𝕜))
    (a : ι → 𝕜) (b : 𝕜)
    (hb : Polynomial.eval₂ (MvPolynomial.eval a) b P = 0)
    (hs : Polynomial.eval₂ (MvPolynomial.eval a) b P.derivative ≠ 0) :
    ∃ g : (ι → 𝕜) → 𝕜,
      ContDiffAt 𝕜 1 g a ∧ g a = b ∧
      (∀ᶠ x in 𝓝 a, Polynomial.eval₂ (MvPolynomial.eval x) (g x) P = 0) ∧
      ∀ᶠ z : (ι → 𝕜) × 𝕜 in 𝓝 (a, b),
        Polynomial.eval₂ (MvPolynomial.eval z.1) z.2 P = 0 ↔ g z.1 = z.2 := by
  let F : (ι → 𝕜) × 𝕜 → 𝕜 :=
    fun z => Polynomial.eval₂ (MvPolynomial.eval z.1) z.2 P
  have hF : ContDiff 𝕜 1 F := contDiff_polynomial_family P 1
  have hpart : fderiv 𝕜 F (a, b) ∘L ContinuousLinearMap.inr 𝕜 (ι → 𝕜) 𝕜 =
      ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜)
        (Polynomial.eval₂ (MvPolynomial.eval a) b P.derivative) := by
    have hj : HasFDerivAt (fun t : 𝕜 => (a, t))
        (ContinuousLinearMap.inr 𝕜 (ι → 𝕜) 𝕜) b := by
      convert (hasFDerivAt_const a b).prodMk (hasFDerivAt_id b) using 1 <;> ext <;> simp
    have h₁ := (hF.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp b hj
    have h₂ := (P.map (MvPolynomial.eval a)).hasFDerivAt b
    apply HasFDerivAt.unique (f := fun t => Polynomial.eval₂ (MvPolynomial.eval a) t P)
    · simpa only [Function.comp_def, F] using h₁
    · simpa only [Polynomial.derivative_map, Polynomial.eval_map] using h₂
  have hinv : (fderiv 𝕜 F (a, b) ∘L ContinuousLinearMap.inr 𝕜 (ι → 𝕜) 𝕜).IsInvertible := by
    rw [hpart]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜)
        (Polynomial.eval₂ (MvPolynomial.eval a) b P.derivative)⁻¹)
    · ext
      simp [hs]
    · ext
      simp [hs]
  let g := hF.contDiffAt.implicitFunction (by norm_num) hinv
  refine ⟨g, hF.contDiffAt.contDiffAt_implicitFunction (by norm_num) hinv,
    hF.contDiffAt.implicitFunction_apply_self (by norm_num) hinv, ?_, ?_⟩
  · simpa only [F, hb] using
      hF.contDiffAt.eventually_apply_implicitFunction (by norm_num) hinv
  · simpa only [F, hb] using
      hF.contDiffAt.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
