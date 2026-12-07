/- Adapted from this LOT tree, o068, session x0258, commit 7c29a9b,
   Submission/Obl/br3_reference_modulation_exterior_square_tail/ParameterIntegral.lean. -/
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.ParamIntegral

/-!
# Pointwise bounds for compact parameter integrals

The majorant is needed only at the point where the derivative is estimated.
This allows the parameter integrand to grow outside the fixed window.
-/

namespace Submission.Obl.br3_reference_modulation_exterior_square_tail

open MeasureTheory Set
open scoped ContDiff

universe u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- Local version of the accepted compact-parameter derivative estimate. -/
theorem norm_iteratedFDeriv_intervalIntegral_le_at (n : ℕ) :
    ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (F : E × ℝ → G), ContDiff ℝ ∞ F → ∀ (x : E) (B : ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ n (fun y => F (y, t)) x‖ ≤ B) →
      ‖iteratedFDeriv ℝ n (fun y => ∫ t in (0 : ℝ)..1, F (y, t)) x‖ ≤ B := by
  induction n with
  | zero =>
    intro G _ _ _ F _ x B hB
    rw [norm_iteratedFDeriv_zero]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t => F (x, t)) (C := B) (fun t ht => by
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          rw [uIoc_of_le zero_le_one] at ht
          exact ⟨ht.1.le, ht.2⟩
        simpa only [norm_iteratedFDeriv_zero] using hB t ht')
    simpa using h
  | succ n ih =>
    intro G _ _ _ F hF x B hB
    have hd : fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, F (y, t)) =
        fun y => ∫ t in (0 : ℝ)..1,
          EulerCompactParameterIntegral.parameterDerivative F (y, t) :=
      funext fun y =>
        (EulerCompactParameterIntegral.integral_hasFDerivAt 0 1 zero_le_one F hF y).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hd]
    apply ih (EulerCompactParameterIntegral.parameterDerivative F)
      (EulerCompactParameterIntegral.parameterDerivative_contDiff F hF) x B
    intro t ht
    have heq : (fun y => EulerCompactParameterIntegral.parameterDerivative F (y, t)) =
        fderiv ℝ (fun y => F (y, t)) := funext fun y =>
      Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.ParamIntegral.parameterDerivative_eq
        F hF y t
    rw [heq, norm_iteratedFDeriv_fderiv]
    exact hB t ht

end Submission.Obl.br3_reference_modulation_exterior_square_tail
