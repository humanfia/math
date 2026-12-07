import Mathlib
import ChallengeDeps
import Submission.Lib.ModTwoCech
import Submission.Obl.Weinstein__modTwoHomologyFromEmbeddedSurface.LocalRank
set_option linter.unusedVariables false

/-!
# `Submission.Weinstein.modTwoHomologyFromEmbeddedSurface`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Weinstein__modTwoHomologyFromEmbeddedSurface`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Weinstein__modTwoHomologyFromEmbeddedSurface/`
belong to this obligation.
-/

open Submission.Obl.Weinstein__modTwoHomologyFromEmbeddedSurface

theorem Submission.Weinstein.modTwoHomologyFromEmbeddedSurface : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] (z : Submission.Lib.ModTwoCech.H2 M), ∃ (s : Set M) (_ : ChartedSpace (Fin 2 → ℝ) s) (_ : IsManifold (modelWithCornersSelf ℝ (Fin 2 → ℝ)) ((⊤ : ENat) : WithTop ENat) s) (_ : CompactSpace s), ContMDiff (modelWithCornersSelf ℝ (Fin 2 → ℝ)) I ((⊤ : ENat) : WithTop ENat) (Subtype.val : s → M) ∧ (∀ y : s, Function.Injective (mfderiv (modelWithCornersSelf ℝ (Fin 2 → ℝ)) I (Subtype.val : s → M) y)) ∧ ∃ y : Submission.Lib.ModTwoCech.H2 s, Submission.Lib.ModTwoCech.inclusion s y = z := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ hdim _ z
  obtain ⟨c, rfl⟩ := Submission.Lib.ModTwoSingularChains.cycleClass_surjective M z
  obtain ⟨V, a, ha, hz⟩ := support_cocycle_of_chain_bases I c
    (manifold_local_filling_generator I hdim.out c) (compact_four_cycles_bound I hdim.out)
  exact surface_of_support_cocycle I hdim.out _ V.patch V.isOpen_patch V.cover a ha hz
