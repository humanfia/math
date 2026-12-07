import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_semialgebraic_regular_thick_closure.ThickClosure

/-!
# `Submission.hs304_semialgebraic_regular_thick_closure`

Generic bounded finite constant cohomology passes from the semialgebraic generators to
every finite family of objects of their thick envelope, with one common chart ball.
The proof (`ThickClosure.lean`) works with frames of sections whose germs form bases
of the stalks: maps between such sheaves are constant on preconnected balls, the
cohomology sequence of a distinguished triangle and one local lift per degree give
extensions, idempotents give retracts, and the triangulated envelope follows from
`ObjectProperty.triangEnvelope_le_iff`.
-/

theorem Submission.hs304_semialgebraic_regular_thick_closure : ∀ (d : ℕ), match Submission.Lib.HS304SheafWitt.TestSpace.sphere d with | X => (∀ A : Submission.Lib.HS304SheafWitt.Ambient X.top, Submission.Lib.HS304SphereWittInputs.semialgebraicGenerators d A → ∀ V : Set X.top, IsOpen V → V.Nonempty → ∃ (center : EuclideanSpace ℝ (Fin d)) (radius : ℝ) (_hr : 0 < radius), match Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen d ⟨Metric.ball center radius, Metric.isOpen_ball⟩ with | U => ∃ (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i), Set.range i ⊆ V ∧ ((∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r → CategoryTheory.Limits.IsZero ((Submission.Lib.HS304SheafWitt.openSheafRestriction i hi).obj (Submission.Lib.HS304SheafWitt.cohomologySheaf X.top A r))) ∧ ∀ r : ℤ, ∃ V : FGModuleCat.{0} ℝ, Nonempty (((Submission.Lib.HS304SheafWitt.openSheafRestriction i hi).obj (Submission.Lib.HS304SheafWitt.cohomologySheaf X.top A r)) ≅ (CategoryTheory.constantSheaf (Opens.grothendieckTopology U.top) (ModuleCat.{0} ℝ)).obj ((CategoryTheory.forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj V)))) → ∀ O : Finset (Submission.Lib.HS304SheafWitt.TestCategory X.top), (∀ A ∈ O, Submission.Lib.HS304SphereWittInputs.semialgebraicObjects d A.obj) → ∃ (center : EuclideanSpace ℝ (Fin d)) (radius : ℝ) (_hr : 0 < radius), match Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen d ⟨Metric.ball center radius, Metric.isOpen_ball⟩ with | U => ∃ (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i), ∀ A ∈ O, (∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r → CategoryTheory.Limits.IsZero ((Submission.Lib.HS304SheafWitt.openSheafRestriction i hi).obj (Submission.Lib.HS304SheafWitt.cohomologySheaf X.top A.obj r))) ∧ ∀ r : ℤ, ∃ V : FGModuleCat.{0} ℝ, Nonempty (((Submission.Lib.HS304SheafWitt.openSheafRestriction i hi).obj (Submission.Lib.HS304SheafWitt.cohomologySheaf X.top A.obj r)) ≅ (CategoryTheory.constantSheaf (Opens.grothendieckTopology U.top) (ModuleCat.{0} ℝ)).obj ((CategoryTheory.forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj V)) := by
  intro d X hgen O hO
  exact Submission.Obl.hs304_semialgebraic_regular_thick_closure.thick_closure d hgen O hO
