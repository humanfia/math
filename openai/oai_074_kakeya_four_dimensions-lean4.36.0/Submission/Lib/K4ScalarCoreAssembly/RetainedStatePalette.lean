/-
Adapted from: here:o062
Original proof: o062/x0511, 1f5ac1eb79fdbd117dcf46564163f936c0046202, Submission/Obl/k4_scalar_mesh_projection/RetainedStatePalette.lean.
Conditional palette primitives are imported from accepted K4ScalarActualSwitching.
-/

import Submission.Lib.K4ScalarActualSwitching.PaletteConditioning

namespace Submission.Lib.K4ScalarCoreAssembly.Switching

open Set MeasureTheory ProbabilityTheory
open Submission.Lib.K4ScalarSwitching

/-- Fractions retained inside the original states inherit the old palette
with the reciprocal fraction loss, even when entire states are removed. -/
theorem original_palette_cap_of_state_fractions {Ω Q V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace V]
    (μ ν : Measure Ω) (state : Ω → Q) (control : Ω → V) (π : Measure V)
    (L δ : ENNReal) (hδ0 : δ ≠ 0) (hδtop : δ ≠ ⊤)
    (hdom : ν ≤ μ)
    (hfloor : ∀ q, ν (state ⁻¹' {q}) = 0 ∨
      δ * μ (state ⁻¹' {q}) ≤ ν (state ⁻¹' {q}))
    (hcap : ∀ q (A : Set V), MeasurableSet A →
      μ {ω | state ω = q ∧ control ω ∈ A} ≤ L * μ (state ⁻¹' {q}) * π A) :
    ∀ q (A : Set V), MeasurableSet A →
      ν {ω | state ω = q ∧ control ω ∈ A} ≤
        (L / δ) * ν (state ⁻¹' {q}) * π A := by
  intro q A hA
  rcases hfloor q with hz | hf
  · calc
      _ ≤ ν (state ⁻¹' {q}) := measure_mono (μ := ν) (s := {ω | state ω = q ∧ control ω ∈ A}) (t := state ⁻¹' {q}) (fun _ hω => hω.1)
      _ = 0 := hz
      _ ≤ _ := zero_le
  · have href : μ (state ⁻¹' {q}) ≤ δ⁻¹ * ν (state ⁻¹' {q}) := by
      calc
        _ = δ⁻¹ * (δ * μ (state ⁻¹' {q})) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hδ0 hδtop, one_mul]
        _ ≤ _ := mul_le_mul' le_rfl hf
    calc
      _ ≤ μ {ω | state ω = q ∧ control ω ∈ A} := hdom _
      _ ≤ L * μ (state ⁻¹' {q}) * π A := hcap q A hA
      _ ≤ L * (δ⁻¹ * ν (state ⁻¹' {q})) * π A := by gcongr
      _ = _ := by rw [div_eq_mul_inv]; ring

/-- The current conditional law is bounded by the unchanged old palette;
the fractions are compared with the original state masses. -/
theorem condDistrib_palette_le_of_state_fractions {Ω Q V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSingletonClass Q] [Countable Q]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    (μ ν : Measure Ω) [IsFiniteMeasure ν]
    (state : Ω → Q) (hstate : Measurable state)
    (control : Ω → V) (hcontrol : Measurable control) (π : Measure V)
    (L δ : ENNReal) (hδ0 : δ ≠ 0) (hδtop : δ ≠ ⊤) (hdom : ν ≤ μ)
    (hfloor : ∀ q, ν (state ⁻¹' {q}) = 0 ∨
      δ * μ (state ⁻¹' {q}) ≤ ν (state ⁻¹' {q}))
    (hcap : ∀ q (A : Set V), MeasurableSet A →
      μ {ω | state ω = q ∧ control ω ∈ A} ≤ L * μ (state ⁻¹' {q}) * π A) :
    ∀ᵐ q ∂ν.map state, condDistrib control state ν q ≤ (L / δ) • π := by
  apply Submission.Lib.K4ScalarActualSwitching.condDistrib_palette_le
    ν state hstate control hcontrol π (L / δ)
  exact original_palette_cap_of_state_fractions μ ν state control π L δ hδ0 hδtop
    hdom hfloor hcap

/-- The literal full-incidence redraw used in switching has the same old
palette ceiling after the statewise fractional cleanup. -/
theorem conditionalResampling_palette_le_of_state_fractions {Ω Q V : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Q] [MeasurableSingletonClass Q] [Countable Q]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    (μ ν : Measure Ω) [IsFiniteMeasure ν]
    (state : Ω → Q) (hstate : Measurable state)
    (control : Ω → V) (hcontrol : Measurable control) (π : Measure V)
    (L δ : ENNReal) (hδ0 : δ ≠ 0) (hδtop : δ ≠ ⊤) (hdom : ν ≤ μ)
    (hfloor : ∀ q, ν (state ⁻¹' {q}) = 0 ∨
      δ * μ (state ⁻¹' {q}) ≤ ν (state ⁻¹' {q}))
    (hcap : ∀ q (A : Set V), MeasurableSet A →
      μ {ω | state ω = q ∧ control ω ∈ A} ≤ L * μ (state ⁻¹' {q}) * π A) :
    ∀ᵐ ω ∂ν, (conditionalResampling ν state hstate ω).map control ≤ (L / δ) • π := by
  apply Submission.Lib.K4ScalarActualSwitching.conditionalResampling_palette_le
    ν state hstate control hcontrol π (L / δ)
  exact original_palette_cap_of_state_fractions μ ν state control π L δ hδ0 hδtop
    hdom hfloor hcap

end Submission.Lib.K4ScalarCoreAssembly.Switching
