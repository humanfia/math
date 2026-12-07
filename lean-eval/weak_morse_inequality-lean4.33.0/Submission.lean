import Submission.MorseRank

open LeanEval.Geometry.WeakMorseInequality
open scoped Manifold ContDiff Topology
open CategoryTheory

namespace Submission

theorem weak_morse_inequality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] (f : M → ℝ) (_hf : IsMorseFunction I f) (k : ℕ) :
    bettiNumber M k ≤ morseCount I f k := by
  obtain ⟨boundaryRank, _, rank_relation⟩ := exists_boundaryRank_morse _hf
  have rank_relation_k := rank_relation k
  omega

end Submission
