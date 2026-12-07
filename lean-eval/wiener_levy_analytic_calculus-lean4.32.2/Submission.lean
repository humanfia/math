import ChallengeDeps
import Submission.Helpers

open LeanEval.Analysis.WienerLevy
open Set
open scoped ComplexConjugate Real

variable {T : ℝ} [Fact (0 < T)]

namespace Submission

theorem wiener_levy_analytic_calculus (f : C(AddCircle T, ℂ))
    (φ : ℂ → ℂ) (U : Set ℂ) (hf : InWienerAlgebra f)
    (hU : IsOpen U) (hrange : range f ⊆ U)
    (hφ : AnalyticOnNhd ℂ φ U) :
    ∃ g : C(AddCircle T, ℂ),
      (∀ x, g x = φ (f x)) ∧ InWienerAlgebra g := by
  let a : Wiener.WienerSeq :=
    Wiener.ofSummable (fourierCoeff f) hf
  have ha : Wiener.synth (T := T) a = f :=
    Wiener.synth_fourierCoeff f hf
  have hspec : spectrum ℂ a ⊆ U := by
    rw [Wiener.spectrum_eq_range_synth (T := T)]
    rintro z ⟨x, rfl⟩
    rw [ha]
    exact hrange ⟨x, rfl⟩
  obtain ⟨b, hb⟩ :=
    Wiener.exists_wienerSeq_analytic_calculus
      (T := T) a φ U hU hspec hφ
  refine ⟨Wiener.synth b, ?_, ?_⟩
  · intro x
    rw [hb x, ha]
  · exact Wiener.inWienerAlgebra_synth
      (Memℓp.summable_of_one b.2)

end Submission
