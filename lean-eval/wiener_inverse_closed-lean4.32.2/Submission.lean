import ChallengeDeps
import Submission.Helpers

open LeanEval.Analysis.WienerOneOverF
open Set
open scoped ComplexConjugate Real

variable {T : ℝ} [Fact (0 < T)]

namespace Submission

theorem wiener_inverse_closed (f : C(AddCircle T, ℂ))
    (hf : InWienerAlgebra f) (hzero : ∀ x, f x ≠ 0) :
    ∃ g : C(AddCircle T, ℂ),
      (∀ x, g x = (f x)⁻¹) ∧ InWienerAlgebra g := by
  let a : Submission.Helpers.Wiener.Seq :=
    ⟨fourierCoeff f, by
      apply memℓp_gen
      simpa [InWienerAlgebra] using hf.norm⟩
  have hsynth :
      Submission.Helpers.Wiener.synth (T := T) a = f := by
    apply (Submission.Helpers.Wiener.hasSum_synth (T := T) a).unique
    simpa [a, InWienerAlgebra] using
      hasSum_fourier_series_of_summable hf
  have ha : IsUnit a := by
    by_contra hunit
    obtain ⟨φ, hφ⟩ :=
      WeakDual.CharacterSpace.exists_apply_eq_zero hunit
    obtain ⟨x, hx⟩ :=
      Submission.Helpers.Wiener.character_eq_eval (T := T) φ
    exact hzero x (by
      rw [← hsynth, ← hx a, hφ])
  let b : Submission.Helpers.Wiener.Seq := ↑ha.unit⁻¹
  let g : C(AddCircle T, ℂ) :=
    Submission.Helpers.Wiener.synth (T := T) b
  have hba : b * a = 1 := by
    simp [b]
  have hgf : g * f = 1 := by
    calc
      g * f =
          Submission.Helpers.Wiener.synth (T := T) b *
            Submission.Helpers.Wiener.synth (T := T) a := by
              rw [hsynth]
      _ = Submission.Helpers.Wiener.synth (T := T) (b * a) :=
        (Submission.Helpers.Wiener.synth_mul (T := T) b a).symm
      _ = Submission.Helpers.Wiener.synth (T := T) 1 := by rw [hba]
      _ = 1 := Submission.Helpers.Wiener.synth_one
  refine ⟨g, ?_, ?_⟩
  · intro x
    apply eq_inv_of_mul_eq_one_left
    simpa using congrArg (fun h : C(AddCircle T, ℂ) ↦ h x) hgf
  · change Summable (fourierCoeff g)
    have hcoeff : fourierCoeff g = fun n : ℤ ↦ b n := by
      funext n
      change
        fourierCoeff
            (Submission.Helpers.Wiener.synth (T := T) b) n =
          b n
      exact Submission.Helpers.Wiener.fourierCoeff_synth (T := T) b n
    rw [hcoeff]
    exact Submission.Helpers.Wiener.summable b

end Submission
