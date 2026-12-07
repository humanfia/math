import Mathlib

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence

variable {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
  [NormedAddCommGroup Y] [ProperSpace Y]

lemma compact_closure_of_lipschitz (f : ℕ → BoundedContinuousFunction X Y) (K : NNReal) (B : ℝ)
    (hK : ∀ n, LipschitzWith K (f n)) (hB : ∀ n x, ‖f n x‖ ≤ B) :
    IsCompact (closure (range f)) := by
  apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 B)
    (isCompact_closedBall _ _)
  · rintro g x ⟨n, rfl⟩
    simpa using hB n x
  · apply (LipschitzWith.uniformEquicontinuous _ K ?_).equicontinuous
    rintro ⟨g, n, rfl⟩
    exact hK n

lemma countable_subsequence {A : Type*} [Countable A]
    {Z : A → Type*} [∀ a, TopologicalSpace (Z a)] [∀ a, FirstCountableTopology (Z a)]
    (f : ℕ → ∀ a, Z a) (K : ∀ a, Set (Z a)) (hK : ∀ a, IsCompact (K a))
    (hf : ∀ n a, f n a ∈ K a) :
    ∃ (σ : ℕ → ℕ) (g : ∀ a, Z a), StrictMono σ ∧
      ∀ a, Tendsto (fun n => f (σ n) a) atTop (𝓝 (g a)) := by
  obtain ⟨g, _, σ, hσ, hg⟩ :=
    (isCompact_univ_pi hK).tendsto_subseq (fun n => by simpa using hf n)
  exact ⟨σ, g, hσ, fun a => (tendsto_pi_nhds.mp hg) a⟩

end Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence
