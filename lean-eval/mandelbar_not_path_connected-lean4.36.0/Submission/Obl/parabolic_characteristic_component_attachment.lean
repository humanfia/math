import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.parabolic_basin_jordan_boundary
import Submission.Obl.parabolic_characteristic_component_attachment.TwoIterateNormality
import Submission.Obl.parabolic_characteristic_component_attachment.Jordan
import Submission.Obl.parabolic_characteristic_component_attachment.BoundaryCollapse
import Submission.Obl.parabolic_characteristic_component_attachment.UniformShrinking
import Submission.Obl.parabolic_characteristic_component_attachment.InverseShrinking
import Submission.Obl.parabolic_characteristic_component_attachment.InverseBranches
import Submission.Obl.parabolic_characteristic_component_attachment.BasinInverseShrinking
import Submission.Obl.parabolic_characteristic_component_attachment.LocalChart
import Submission.Obl.parabolic_characteristic_component_attachment.PostcriticalExpansion
import Submission.Obl.parabolic_characteristic_component_attachment.PullbackComponents
import Submission.Obl.parabolic_characteristic_component_attachment.AttachmentSequences
import Submission.Obl.parabolic_characteristic_component_attachment.SmallPetals
set_option linter.unusedVariables false

/-!
# Connected attachment at the characteristic parabolic point

The accepted Jordan-boundary theorem supplies a circle parametrization of the
canonical basin frontier. Compactness upgrades this to a homeomorphism, and
the Jordan-domain attachment lemma supplies the required open connected
overlaps inside every prescribed ball.
-/

theorem Submission.parabolic_characteristic_component_attachment : ∀ c z : ℂ, Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n 0) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 z = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n z ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c) Filter.atTop (nhds z) → ∀ U : Set ℂ, U = connectedComponentIn (interior {w : ℂ | Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w) Filter.atTop (nhds z)}) c → (c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) U U) → (∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧ ∃ V : Set ℂ, IsOpen V ∧ IsConnected V ∧ V ⊆ U ∩ Metric.ball z r ∧ U ∩ Metric.ball z δ ⊆ V) := by
  intro c z hinj hfix hper hd1 hd2 ht U hU hprops
  obtain ⟨γ, hγ, hγinj, hγrange⟩ :=
    Submission.parabolic_basin_jordan_boundary c z hinj hfix hper hd1 hd2 ht U hU hprops
  obtain ⟨_, hUo, hUc, hUb, hzU, _⟩ := hprops
  have hJ : Nonempty (Homeomorph (frontier U) Circle) := by
    rw [← hγrange]
    exact ⟨(hγ.isClosedEmbedding hγinj).isEmbedding.toHomeomorph.symm⟩
  exact Submission.Obl.parabolic_characteristic_component_attachment.jordan_frontier_attachment
    hUo hUc hUb hJ z hzU
