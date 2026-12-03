import Mathlib
import LeanPool.NavierStokesAndEuler.Euler.CompactParameterIntegral

/-!
Adapted from session x0099, root branch x0099, commit 5fb5ede,
Submission/Lib/BR3GramDecay/ParamIntegral.lean. Developed in this LOT tree.

# Derivative bounds for integrals over a compact parameter interval

If `F : X × ℝ → E` is smooth, every derivative in `y` of `y ↦ ∫ t in 0..1, F (y, t)` is
bounded by the supremum over `t ∈ [0, 1]` of the corresponding derivative of `F (·, t)`.
Smoothness and the first derivative of the parametric integral come from the pinned lean-pool
module `LeanPool.NavierStokesAndEuler.Euler.CompactParameterIntegral`.
-/

open MeasureTheory Set
open scoped ContDiff

namespace Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.ParamIntegral

universe u

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]

omit [ProperSpace X] in
/-- The parameter derivative of the lean-pool module is the derivative of the slice. -/
theorem parameterDerivative_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : X × ℝ → E) (hF : ContDiff ℝ ∞ F) (y : X) (t : ℝ) :
    EulerCompactParameterIntegral.parameterDerivative F (y, t) =
      fderiv ℝ (fun y' => F (y', t)) y := by
  have hin : HasFDerivAt (fun v : X => (v, t)) (ContinuousLinearMap.inl ℝ X ℝ) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const (𝕜 := ℝ) t y)
  have hFd : HasFDerivAt F (fderiv ℝ F (y, t)) (y, t) :=
    ((hF.differentiable (by simp)) (y, t)).hasFDerivAt
  have h : HasFDerivAt (fun y' => F (y', t))
      ((fderiv ℝ F (y, t)).comp (ContinuousLinearMap.inl ℝ X ℝ)) y := hFd.comp y hin
  rw [h.fderiv]
  rfl

/-- Every derivative of a parametric integral over `[0, 1]` is bounded by the corresponding
uniform bound on the slices. -/
theorem norm_iteratedFDeriv_intervalIntegral_le (j : ℕ) :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (F : X × ℝ → E), ContDiff ℝ ∞ F → ∀ (B : ℝ),
      (∀ (y : X) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        ‖iteratedFDeriv ℝ j (fun y' => F (y', t)) y‖ ≤ B) →
      ∀ y : X, ‖iteratedFDeriv ℝ j (fun y => ∫ t in (0 : ℝ)..1, F (y, t)) y‖ ≤ B := by
  induction j with
  | zero =>
    intro E _ _ _ F _ B hB y
    rw [norm_iteratedFDeriv_zero]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t => F (y, t)) (C := B) (fun t ht => by
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
        have := hB y t ht'
        rwa [norm_iteratedFDeriv_zero] at this)
    simpa using h
  | succ j ih =>
    intro E _ _ _ F hF B hB y
    have hderiv : fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, F (y, t)) =
        fun y => ∫ t in (0 : ℝ)..1, EulerCompactParameterIntegral.parameterDerivative F (y, t) :=
      funext fun y =>
        (EulerCompactParameterIntegral.integral_hasFDerivAt 0 1 zero_le_one F hF y).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hderiv]
    apply ih (EulerCompactParameterIntegral.parameterDerivative F)
      (EulerCompactParameterIntegral.parameterDerivative_contDiff F hF) B
    intro y' t ht
    have hslice : (fun y'' => EulerCompactParameterIntegral.parameterDerivative F (y'', t)) =
        fderiv ℝ (fun y'' => F (y'', t)) :=
      funext fun y'' => parameterDerivative_eq F hF y'' t
    rw [hslice, norm_iteratedFDeriv_fderiv]
    exact hB y' t ht

end Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.ParamIntegral
