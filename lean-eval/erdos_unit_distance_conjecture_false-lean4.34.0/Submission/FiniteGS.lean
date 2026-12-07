/-
Adapted from the accepted proof of the *different* benchmark
`golod_shafarevich_inequality` in lean-eval-solutions, commit
9bc2f37dccb7417d333327218ba9abf73d838a38.  Its trusted
`Solution.lean` was not inspected.  The proof has been relocated under
`Submission.FiniteGS` and is compiled against this workspace's pinned Mathlib.
-/

import Submission.FiniteGS.Defs
import Submission.FiniteGS.GolodShafarevich

open Submission.FiniteGS.Defs
open CategoryTheory
open Submission.FiniteGS.GroupAlgebra Submission.FiniteGS.GeneratorRank Submission.FiniteGS.Presentation
  Submission.FiniteGS.RelationCocycle Submission.FiniteGS.GolodShafarevich

namespace Submission.FiniteGS

set_option linter.style.haveILetI false

theorem finite_golod_shafarevich_inequality (p : ℕ) [Fact p.Prime] (Q : Type)
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [DiscreteTopology Q] [Finite Q] :
    IsPGroup p Q → Nontrivial Q →
      (generatorRank Q : ℝ) ^ 2 < 4 * (relationRank p Q : ℝ) := by
  intro hQ hnontrivial
  letI : Nontrivial Q := hnontrivial
  have hnil : IsNilpotent (augmentationIdeal (ZMod p) Q) :=
    augmentationIdeal_isNilpotent p Q hQ
  have hgenerator : generatorRank Q =
      Module.finrank (ZMod p) (AugmentationCotangent (ZMod p) Q) :=
    generatorRank_eq_finrank_augmentationCotangent (ZMod p) Q hnil
  obtain ⟨g, hlin, hspan⟩ :=
    exists_groupElements_cotangent_basis (ZMod p) Q
  have hd : 0 < Module.finrank (ZMod p)
      (AugmentationCotangent (ZMod p) Q) := by
    rw [← hgenerator]
    exact Helpers.generatorRank_pos Q
  have hminimal := minimalPresentation_inequality (ZMod p) Q
    g hlin hspan hnil hd
  have hrelation := relationSpace_finrank_le_groupH2 (ZMod p) Q
    g hlin hspan hnil
  have hcomparison : Module.finrank (ZMod p)
      (groupCohomology.H2 (trivialRep (ZMod p) Q)) = relationRank p Q := by
    rw [relationRank]
    exact LinearEquiv.finrank_eq
      (CohomologyComparison.groupH2ContinuousLinearEquiv p Q)
  have hrelation' : Module.finrank (ZMod p) (RelationSpace (ZMod p) Q g) ≤
      relationRank p Q := hrelation.trans_eq hcomparison
  have hrelationReal :
      (Module.finrank (ZMod p) (RelationSpace (ZMod p) Q g) : ℝ) ≤
        (relationRank p Q : ℝ) := by
    exact_mod_cast hrelation'
  calc
    (generatorRank Q : ℝ) ^ 2 =
        (Module.finrank (ZMod p) (AugmentationCotangent (ZMod p) Q) : ℝ) ^ 2 := by
      rw [hgenerator]
    _ < 4 *
        (Module.finrank (ZMod p) (RelationSpace (ZMod p) Q g) : ℝ) := hminimal
    _ ≤ 4 * (relationRank p Q : ℝ) := by nlinarith

end Submission.FiniteGS
