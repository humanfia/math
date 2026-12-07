import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_native_cover_cofinality
import Submission.Obl.hs304_translated_pole_localization_data
import Submission.Obl.hs304_geometric_pole_rows.ZeroSphere

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1500000

theorem Submission.hs304_geometric_pole_rows : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j), Submission.Lib.HS304SphereWittInputs.SemialgebraicDuality T → Submission.Lib.HS304SphereWittInputs.GermLocalization T → Submission.Lib.HS304SphereWittInputs.OpenWittLocalization T → Subsingleton (Submission.Lib.HS304SphereWittInputs.testWittGroup T Submission.Lib.HS304SheafWitt.TestSpace.point) → (∀ (A C : Type 1) [CategoryTheory.Category.{1} A] [CategoryTheory.Category.{1} C] [CategoryTheory.Preadditive A] [CategoryTheory.Preadditive C] [CategoryTheory.HasShift A ℤ] [CategoryTheory.HasShift C ℤ] [CategoryTheory.Limits.HasZeroObject A] [CategoryTheory.Limits.HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor A n).Additive] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated A] [CategoryTheory.Pretriangulated C] [CategoryTheory.Limits.HasBinaryBiproducts A] [CategoryTheory.Limits.HasBinaryBiproducts C] (DA : Submission.Lib.HS304SheafWitt.Duality A) (DC : Submission.Lib.HS304SheafWitt.Duality C) (G : Submission.Lib.HS304SheafWitt.ExactDualityFunctor DA DC), G.functor.Full → G.functor.Faithful → (∀ Y : C, ∃ X : A, Nonempty (CategoryTheory.Retract Y (G.functor.obj X))) → ∀ q : Submission.Lib.HS304SheafWitt.WittGroup DA →+ Submission.Lib.HS304SheafWitt.WittGroup DC, (∀ a : DA.Form, q (Submission.Lib.HS304SheafWitt.wittClass DA a) = Submission.Lib.HS304SheafWitt.wittClass DC (G.toDualityFunctor.mapForm a)) → Submission.Lib.HS304FiniteAlgebra.HasExponentBound q 2) → ∃ K : Submission.Lib.HS304CharacterLattice.SphereSystem.{1}, ∃ (a : (K.entry (2 * j + 3) 0).source ≃+ Submission.Lib.HS304SphereWittInputs.SemialgebraicWittGroup T) (b : (K.entry (2 * j + 3) 0).target ≃+ Submission.Lib.HS304SheafWitt.sphereGroup T), ∀ x : (K.entry (2 * j + 3) 0).source, Submission.Lib.HS304SphereWittInputs.semialgebraicComparison T (a x) = b ((K.entry (2 * j + 3) 0).map x) := by
  intro j T hs hg hl hp hdense
  obtain ⟨entry, point, punctured, relative, hbase, hpoint, ⟨first⟩, ⟨last⟩,
      hmiddle, a, b, hend⟩ := Submission.hs304_translated_pole_localization_data j T hs hg hl hp
        Submission.Obl.hs304_geometric_pole_rows.zeroSphere_objects_eq Submission.hs304_native_cover_cofinality
  obtain ⟨middle⟩ := hmiddle hdense
  let K : Submission.Lib.HS304CharacterLattice.SphereSystem.{1} :=
    { entry := entry
      base := hbase
      step := fun n =>
        { point := point n
          pointBound := hpoint n
          punctured := punctured n
          relative := relative n
          first := first n
          middle := middle n
          last := last n } }
  exact ⟨K, a, b, hend⟩
