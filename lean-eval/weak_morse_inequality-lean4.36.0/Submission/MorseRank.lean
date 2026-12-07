import Submission.MorseCellular

open LeanEval.Geometry.WeakMorseInequality
open scoped Manifold ContDiff Topology

namespace Submission

noncomputable section

open MorseCellular MorseFiniteModel

noncomputable def morseChainRankData
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f) :
    ChainRankData (fun k =>
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of M)) := by
  let realization := morseModelRealization hf
  let terminal := terminalChainRankData hf realization.filtration
  exact {
    chain := terminal.chain
    differential := terminal.differential
    differential_zero := terminal.differential_zero
    differential_sq := terminal.differential_sq
    boundaryToCycles := terminal.boundaryToCycles
    boundaryToCycles_spec := terminal.boundaryToCycles_spec
    chainDimension := morseCount I f
    chain_finrank := terminal_chain_finrank hf realization.filtration
    homologyEquiv := terminalCellularHomologyEquiv hf realization.filtration
  }

theorem exists_boundaryRank_morse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} (hf : IsMorseFunction I f) :
    ∃ boundaryRank : ℕ → ℕ, boundaryRank 0 = 0 ∧
      ∀ j, bettiNumber M j + boundaryRank j + boundaryRank (j + 1) =
        morseCount I f j := by
  obtain ⟨boundaryRank, boundaryRank_zero, rank_relation⟩ :=
    (morseChainRankData hf).exists_boundaryRank
  refine ⟨boundaryRank, boundaryRank_zero, ?_⟩
  intro j
  have h := rank_relation j
  change Module.finrank ℝ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) j).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of M)) +
      boundaryRank j + boundaryRank (j + 1) = morseCount I f j at h
  exact h

end

end Submission
