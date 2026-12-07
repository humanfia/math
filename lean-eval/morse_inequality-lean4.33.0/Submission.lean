import ChallengeDeps
import Submission.Helpers
import Submission.MorseFiltration
import Submission.MorseFlow
import Submission.MorseAttachment
import Submission.MorseModel
import Submission.MorseFiniteModel
import Submission.RelativeSingular
import Submission.SingularExcision
import Submission.MorseRank

open LeanEval.Geometry.MorseInequalities
open scoped Manifold ContDiff Topology
open CategoryTheory

namespace Submission

theorem morse_inequality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] (f : M → ℝ) (_hf : IsMorseFunction I f) (k : ℕ) :
    alternatingPartialSum (bettiNumber M) k ≤
      alternatingPartialSum (morseCount I f) k := by
  obtain ⟨boundaryRank, boundaryRank_zero, rank_relation⟩ :=
    exists_boundaryRank_morse _hf
  exact Helpers.alternatingPartialSum_le_of_boundaryRank
    (bettiNumber M) (morseCount I f) boundaryRank
    boundaryRank_zero rank_relation k

end Submission
