import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.parabolic_basin_jordan_boundary
import Submission.Obl.jordan_biholomorph_uniform_continuity
import Submission.Obl.parabolic_basin_jordan_extension.Reduction
set_option linter.unusedVariables false

/-!
# `Submission.parabolic_basin_jordan_extension`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.parabolic_basin_jordan_extension`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/parabolic_basin_jordan_extension/`
belong to this obligation.
-/

theorem Submission.parabolic_basin_jordan_extension : ∀ c z : ℂ, Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n 0) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 z = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n z ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c) Filter.atTop (nhds z) → ∀ U : Set ℂ, U = connectedComponentIn (interior {w : ℂ | Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w) Filter.atTop (nhds z)}) c → (c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) U U) → ∀ e : OpenPartialHomeomorph ℂ ℂ, (U ⊆ e.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => e w) e.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => e.symm w) e.target ∧ (fun w : ℂ => e w) '' U = (starRingEnd ℂ) '' U) → (∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ Set.range γ = frontier U) ∧ ∃ b : ℂ → ℂ, ContinuousOn b (closure U) ∧ Set.BijOn b (closure U) (closure ((starRingEnd ℂ) '' U)) ∧ Set.EqOn b (fun w : ℂ => e w) U := by
  intro c z hcrit hperiod hexact hmult hsimple hconv U hU hgeom e he
  have hJordan := Submission.parabolic_basin_jordan_boundary
    c z hcrit hperiod hexact hmult hsimple hconv U hU hgeom
  refine ⟨hJordan, ?_⟩
  exact Obl.parabolic_basin_jordan_extension.conjugate_closure_extension_of_jordan_uniformContinuity
    Submission.jordan_biholomorph_uniform_continuity
    hgeom.2.1 hgeom.2.2.1 hgeom.2.2.2.1 hJordan e
    he.1 he.2.1 he.2.2.1 he.2.2.2
