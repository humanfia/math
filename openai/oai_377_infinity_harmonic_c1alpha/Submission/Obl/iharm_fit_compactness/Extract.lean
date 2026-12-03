import Submission.Lib.IHarmAscoli

namespace Submission.Obl.iharm_fit_compactness

/-- Ascoli extraction on a locally compact, sigma-compact domain. -/
theorem exists_locally_uniform_subsequence {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SigmaCompactSpace X]
    (v : ℕ → X → ℝ) (hcont : ∀ n, Continuous (v n)) (heq : Equicontinuous v)
    (hbound : ∀ x, ∃ M : ℝ, ∀ n, |v n x| ≤ M) :
    ∃ f : X → ℝ, Continuous f ∧ ∃ s : ℕ → ℕ, StrictMono s ∧
      TendstoLocallyUniformly (fun n => v (s n)) f Filter.atTop :=
  Submission.Lib.IHarmAscoli.exists_locally_uniform_subsequence v hcont heq hbound

end Submission.Obl.iharm_fit_compactness
