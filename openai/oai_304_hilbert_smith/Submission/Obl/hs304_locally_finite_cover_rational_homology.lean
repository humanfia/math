import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_locally_finite_cover_rational_homology.Homology
set_option linter.unusedVariables false

/-!
# `Submission.hs304_locally_finite_cover_rational_homology`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_locally_finite_cover_rational_homology`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_locally_finite_cover_rational_homology/`
belong to this obligation.
-/

theorem Submission.hs304_locally_finite_cover_rational_homology : ∀ (C W : TopCat.{0}), PathConnectedSpace C → T2Space C → Nonempty (Topology.CWComplex (Set.univ : Set C)) → SimplyConnectedSpace W → ∀ p : ContinuousMap W C, IsCoveringMap p → Function.Surjective p → (∀ s : Finset (deck (p : W → C)), Finite (Subgroup.closure (↑s : Set (deck (p : W → C))))) → (∀ g : (deck (p : W → C)), ((g : W ≃ₜ W) : ContinuousMap W W).Homotopic (ContinuousMap.id W)) → ∀ q : ℕ, Function.Bijective ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (q)).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom p)).hom) := by
  intro C W hC hT hCW hW p cov hs hfinite hhom q
  exact @Submission.Obl.hs304_locally_finite_cover_rational_homology.covering_homology
    C W hC hT (Classical.choice hCW) hW p cov hs hfinite hhom q
