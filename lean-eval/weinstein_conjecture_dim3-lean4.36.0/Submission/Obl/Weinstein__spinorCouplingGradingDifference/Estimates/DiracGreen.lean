-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/DiracGreen.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.Formulas
import Submission.Lib.FramedWeitzenbock.SpinReaction

/-! # The framed Dirac current and its divergence -/

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.SpinorFrame (cliffL cliffL_apply)
open Submission.Lib.FramedWeitzenbock (spinPair spinPair_value)
open scoped Manifold ContDiff

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- Components of the bilinear spinor current in the reference frame. -/
def diracCurrent (s u : M → Spinor) (x : M) (j : Fin 3) := realPair (cliff j (s x)) (u x)

omit [IsManifold I ∞ M] in
/-- The current of two smooth spinors is smooth in each framed component. -/
theorem contMDiff_diracCurrent {s u : M → Spinor} (hs : ContMDiff I 𝓘(ℝ, Spinor) ∞ s)
    (hu : ContMDiff I 𝓘(ℝ, Spinor) ∞ u) (j : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => diracCurrent s u x j) := by
  have hp : ContDiff ℝ ∞ (fun z : Spinor × Spinor => realPair (cliff j z.1) z.2) := by
    have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
    have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
    fin_cases j <;> norm_num [cliff_formula, realPair_formula, Complex.add_re, Complex.mul_re, Complex.mul_im] <;> fun_prop
  change ContMDiff I 𝓘(ℝ) ∞ ((fun z : Spinor × Spinor => realPair (cliff j z.1) z.2) ∘ fun x => (s x, u x))
  exact hp.contMDiff.comp (hs.prodMk_space hu)

theorem frame_deriv_diracCurrent (f : Frame I M) {s u : M → Spinor} {x : M}
    (hs : MDifferentiableAt I 𝓘(ℝ, Spinor) s x) (hu : MDifferentiableAt I 𝓘(ℝ, Spinor) u x)
    (j k : Fin 3) : f.deriv k (fun y => diracCurrent s u y j) x =
      realPair (cliff j (f.deriv k s x)) (u x) + realPair (cliff j (s x)) (f.deriv k u x) := by
  let c := (cliffL j).restrictScalars ℝ
  have hS := c.hasFDerivAt.hasMFDerivAt.comp x hs.hasMFDerivAt
  have hp : HasMFDerivAt I 𝓘(ℝ, Spinor × Spinor) (fun y => (c (s y), u y)) x
      ((c.comp (mfderiv I 𝓘(ℝ, Spinor) s x)).prod (mfderiv I 𝓘(ℝ, Spinor) u x)) :=
    ⟨hS.1.prodMk hu.continuousAt, hS.2.prodMk hu.hasMFDerivAt.2⟩
  have hB := ((spinPair.isBoundedBilinearMap.hasFDerivAt (c (s x), u x)).hasMFDerivAt.comp x hp).mfderiv
  have heq : (fun y => diracCurrent s u y j) = (fun z : Spinor × Spinor => spinPair z.1 z.2) ∘
      (fun y => (c (s y), u y)) := by
    funext y
    simp [c, spinPair_value, diracCurrent]
  unfold Frame.deriv
  rw [heq, hB]
  change spinPair.isBoundedBilinearMap.deriv (c (s x), u x)
    (c (f.deriv k s x), f.deriv k u x) = _
  rw [IsBoundedBilinearMap.deriv_apply]
  simp [c, spinPair_value, Frame.deriv, add_comm]
  change realPair (cliffL j (f.deriv k s x)) (u x) + spinPair (cliff j (s x)) (f.deriv k u x) = _
  rw [cliffL_apply, spinPair_value]
  rfl

private theorem frame_christoffel_skew (f : Frame I M) (x : M) (i j k : Fin 3) :
    f.christoffel i j k x = -f.christoffel i k j x := by
  have hb (i j k : Fin 3) : f.bracket i j k x = -f.bracket j i k x := by
    unfold Frame.bracket
    rw [VectorField.mlieBracket_swap (V := ⇑(f.vec i)) (W := ⇑(f.vec j)), Pi.neg_apply, map_neg]
  delta Frame.christoffel
  linarith [hb i j k, hb j k i, hb k i j]

private theorem dirac_row_current (i : Fin 3) (b : ℝ) (Γ : Fin 3 → Fin 3 → ℝ)
    (hΓ : ∀ j k, Γ j k = -Γ k j) (s u ds du : Spinor) :
    realPair (cliff i (ds + (Complex.I * (b : ℂ)) • s +
      ∑ k, ∑ l, (Γ k l / 4) • cliff k (cliff l s))) u -
      realPair s (cliff i (du + (Complex.I * (b : ℂ)) • u +
      ∑ k, ∑ l, (Γ k l / 4) • cliff k (cliff l u))) =
    realPair (cliff i ds) u + realPair (cliff i s) du -
      ∑ k, Γ i k * realPair (cliff k s) u := by
  have hd (k : Fin 3) : Γ k k = 0 := by linarith [hΓ k k]
  fin_cases i <;> norm_num [Fin.sum_univ_succ, cliff_formula, realPair_formula, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, smul_eq_mul, hd, hΓ 1 0, hΓ 2 0, hΓ 2 1] <;> ring

/-- Green's pointwise identity. The gauge and spin connection terms combine with
the connection coefficients in the Riemannian divergence of the current. -/
theorem frame_dirac_green (f : Frame I M) (B : M → Fin 3 → ℝ) {s u : M → Spinor} {x : M}
    (hs : MDifferentiableAt I 𝓘(ℝ, Spinor) s x) (hu : MDifferentiableAt I 𝓘(ℝ, Spinor) u x) :
    realPair (f.dirac B s x) (u x) - realPair (s x) (f.dirac B u x) =
      f.divergence (diracCurrent s u) x := by
  have hL (v : Fin 3 → Spinor) (w : Spinor) : realPair (∑ j, v j) w = ∑ j, realPair (v j) w := by
    simp [← spinPair_value, map_sum]
  have hR (w : Spinor) (v : Fin 3 → Spinor) : realPair w (∑ j, v j) = ∑ j, realPair w (v j) := by
    simp [← spinPair_value, map_sum]
  delta Frame.dirac Frame.divergence
  rw [hL, hR, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [frame_deriv_diracCurrent f hs hu]
  exact dirac_row_current i (B x i) (fun k l => f.christoffel i k l x)
    (frame_christoffel_skew f x i) (s x) (u x) (f.deriv i s x) (f.deriv i u x)

end

end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates
