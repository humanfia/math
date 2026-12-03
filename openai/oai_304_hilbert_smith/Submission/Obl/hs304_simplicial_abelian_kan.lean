import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_simplicial_abelian_kan.Filler
set_option linter.unusedVariables false

open CategoryTheory
open scoped Simplicial
open Submission.Obl.hs304_simplicial_abelian_kan

/-!
# `Submission.hs304_simplicial_abelian_kan`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_simplicial_abelian_kan`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_simplicial_abelian_kan/`
belong to this obligation.
-/

theorem Submission.hs304_simplicial_abelian_kan : ∀ A : CategoryTheory.SimplicialObject AddCommGrpCat.{0}, SSet.KanComplex (CategoryTheory.Functor.comp A (CategoryTheory.forget AddCommGrpCat.{0})) := by
  classical
  intro A
  apply SSet.KanComplex.iff.mpr
  intro n i g hg
  let f : Fin (n + 2) → A _⦋n⦌ :=
    fun j => if hj : j ≠ i then SSet.yonedaEquiv (g j hj) else 0
  have hfill : ∃ y : A _⦋n + 1⦌,
      ∀ j : Fin (n + 2), j ≠ i → A.δ j y = f j := by
    cases n with
    | zero => exact exists_filler_zero i f
    | succ n =>
      apply exists_filler
      intro j k hj hk hjk
      have h := congrArg SSet.yonedaEquiv (hg j k hj hk hjk)
      simp only [SSet.stdSimplex.yonedaEquiv_δ_comp] at h
      change A.δ (k.pred _) (SSet.yonedaEquiv (g j hj)) =
        A.δ (j.castPred _) (SSet.yonedaEquiv (g k hk)) at h
      simpa only [f, dite_eq_left hj, dite_eq_left hk] using h
  obtain ⟨y, hy⟩ := hfill
  refine ⟨SSet.yonedaEquiv.symm y, fun j hj => ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  change A.δ j y = SSet.yonedaEquiv (g j hj)
  simpa only [f, dite_eq_left hj] using hy j hj
