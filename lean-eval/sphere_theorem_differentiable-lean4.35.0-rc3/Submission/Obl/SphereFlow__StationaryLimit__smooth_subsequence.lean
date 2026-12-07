import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence.ManifoldLimits
import Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence.VectorDerivatives
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.StationaryLimit.smooth_subsequence`

A finite chart cover reduces compactness to the simultaneous Euclidean extraction
of all derivative orders. Uniform derivative limits give smooth local functions,
which agree on overlaps by uniqueness of limits. The chain rule then gives the
first and second directional derivative limits in the frozen conclusion.
-/

theorem Submission.SphereFlow.StationaryLimit.smooth_subsequence : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] (f : ℕ → M → ℝ), (∀ j : ℕ, ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (f j)) → (∀ x₀ : M, ∃ U ∈ nhds x₀, ∀ m : ℕ, ∃ B : ℝ, ∀ j : ℕ, ∀ y ∈ U, ‖iteratedFDeriv ℝ m (fun z : E => f j ((extChartAt I x₀).symm z)) (extChartAt I x₀ y)‖ ≤ B) → ∃ (σ : ℕ → ℕ) (u : M → ℝ), StrictMono σ ∧ ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) u ∧ ∀ x : M, Filter.Tendsto (fun j : ℕ => f (σ j) x) Filter.atTop (nhds (u x)) ∧ (∀ v : TangentSpace I x, Filter.Tendsto (fun j : ℕ => mvfderiv I (f (σ j)) x v) Filter.atTop (nhds (mvfderiv I u x v))) ∧ ∀ X : (y : M) → TangentSpace I y, ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : M => Bundle.TotalSpace.mk' E y (X y)) → ∀ v : TangentSpace I x, Filter.Tendsto (fun j : ℕ => mvfderiv I (fun y : M => mvfderiv I (f (σ j)) y (X y)) x v) Filter.atTop (nhds (mvfderiv I (fun y : M => mvfderiv I u y (X y)) x v)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ f hf hb
  obtain ⟨σ, u, hσ, hu, hconv⟩ :=
    Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence.manifold_jet_subsequence f hf hb
  refine ⟨σ, u, hσ, hu, fun x => ?_⟩
  obtain ⟨hv, a, ha, hjet⟩ := hconv x
  exact ⟨hv,
    Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence.tendsto_mvfderiv_of_jets
      ha (fun j => f (σ j)) u (fun j => hf (σ j)) hu hjet⟩
