import ChallengeDeps

open LeanEval.Analysis.WienerLevy
open MeasureTheory
open scoped ComplexConjugate Real

namespace Submission.Wiener

noncomputable section

variable {T : ℝ} [Fact (0 < T)]

/-- Taking one Fourier coefficient is a bounded linear functional on the
continuous functions on the additive circle. -/
def fourierCoeffCLM (n : ℤ) : C(AddCircle T, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ fourierCoeff f n
      map_add' := fun f g ↦ by
        have hf : Integrable f AddCircle.haarAddCircle := by
          simpa using f.continuous.continuousOn.integrableOn_compact isCompact_univ
        have hg : Integrable g AddCircle.haarAddCircle := by
          simpa using g.continuous.continuousOn.integrableOn_compact isCompact_univ
        simpa using congrFun (fourierCoeff.add hf hg) n
      map_smul' := fun c f ↦ fourierCoeff.const_smul f c n }
    1 fun f ↦ by
      rw [one_mul]
      change ‖∫ t : AddCircle T, fourier (-n) t • f t
        ∂AddCircle.haarAddCircle‖ ≤ ‖f‖
      refine (norm_integral_le_of_norm_le_const
        (μ := AddCircle.haarAddCircle) (C := ‖f‖) ?_).trans_eq ?_
      · filter_upwards with x
        have hfourier : ‖fourier (-n) x‖ = 1 := by
          rw [fourier_apply, Circle.norm_coe]
        rw [norm_smul, hfourier, one_mul]
        exact f.norm_coe_le_norm x
      · simp

@[simp]
theorem fourierCoeffCLM_apply (n : ℤ) (f : C(AddCircle T, ℂ)) :
    fourierCoeffCLM n f = fourierCoeff f n :=
  rfl

/-- Synthesize a continuous circle function from a coefficient sequence.
For a nonsummable sequence this uses the conventional value of `tsum`; all
subsequent uses supply summability. -/
def synth (a : ℤ → ℂ) : C(AddCircle T, ℂ) :=
  ∑' n, a n • fourier n

theorem summable_smul_fourier {a : ℤ → ℂ} (ha : Summable a) :
    Summable (fun n ↦ a n • (@fourier T n)) := by
  apply Summable.of_norm
  simpa only [norm_smul, fourier_norm, mul_one] using ha.norm

theorem hasSum_synth {a : ℤ → ℂ} (ha : Summable a) :
    HasSum (fun n ↦ a n • (@fourier T n)) (synth a) := by
  simpa only [synth] using (summable_smul_fourier ha).hasSum

theorem fourierCoeff_synth {a : ℤ → ℂ} (ha : Summable a) :
    fourierCoeff (synth (T := T) a) = a := by
  funext k
  have hmap := (fourierCoeffCLM (T := T) k).hasSum (hasSum_synth ha)
  have hsingle : HasSum (fun n : ℤ ↦ if n = k then a k else 0) (a k) :=
    hasSum_ite_eq k (a k)
  apply hmap.unique
  convert hsingle using 1
  ext n
  by_cases h : n = k <;> simp [fourierCoeff_fourier, h]

theorem inWienerAlgebra_synth {a : ℤ → ℂ} (ha : Summable a) :
    InWienerAlgebra (synth (T := T) a) := by
  rw [InWienerAlgebra, fourierCoeff_synth ha]
  exact ha

end

end Submission.Wiener
