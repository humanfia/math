import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Lib.HS304PoleRowInputs
import Submission.Obl.hs304_witt_localization_rows
import Submission.Obl.hs304_translated_region_contraction
import Submission.Obl.hs304_native_open_cover_cofinality
import Submission.Obl.hs304_reduced_stage_chain
import Submission.Obl.hs304_translated_pole_localization_data.DiagonalAssembly

/-!
# `Submission.hs304_translated_pole_localization_data`

The reduced-chain child, given the natural localization rows, centered region
contraction and open-cover cofinality, supplies a finite comparison chain with
an isomorphic base, conditional dense squares and the exact endpoint
equivalences. Its dense-doubling proposition is definitionally the frozen
doubling hypothesis. The chain is placed on the diagonal r = n - (2j+3) with
zero point groups (`diagonalFamiliesWithEndpoint`), which gives all four
comparison families of the frozen conclusion. The frozen zero-sphere and
whole-sphere cofinality premises are not needed on this route.
-/

theorem Submission.hs304_translated_pole_localization_data : ∀(j:ℕ) (T:Submission.Lib.HS304SheafWitt.Geometry j), Submission.Lib.HS304SphereWittInputs.SemialgebraicDuality T → Submission.Lib.HS304SphereWittInputs.GermLocalization T → Submission.Lib.HS304SphereWittInputs.OpenWittLocalization T → Subsingleton (Submission.Lib.HS304SphereWittInputs.testWittGroup T Submission.Lib.HS304SheafWitt.TestSpace.point) → (Submission.Lib.HS304SphereWittInputs.semialgebraicObjects 0 = Submission.Lib.HS304SheafWitt.testObjects (Submission.Lib.HS304SheafWitt.TestSpace.sphere 0).top) → (∀(d:ℕ) (s:Bool), match (Submission.Lib.HS304SheafWitt.TestSpace.sphere d).top with | X => match (if s then Submission.Lib.HS304SphereWittInputs.semialgebraicObjects d else Submission.Lib.HS304SheafWitt.testObjects X) with | P => ∀ [_hP:CategoryTheory.ObjectProperty.IsTriangulated P], match CategoryTheory.ObjectProperty.FullSubcategory P with | C => match (fun (U:TopologicalSpace.Opens X) (A:C) => ∃ K:Set X, IsCompact K ∧ K ⊆ U ∧ ∀ x, x ∉ K → ∀ r, CategoryTheory.Limits.IsZero (Submission.Lib.HS304SheafWitt.sheafStalk X (Submission.Lib.HS304SheafWitt.cohomologySheaf X A.obj r) x)) with | S => ∀(U V:TopologicalSpace.Opens X), U ⊔ V = ⊤ → ∀ [_hV:CategoryTheory.ObjectProperty.IsTriangulated (S V)] (A B:Type 1) [CategoryTheory.Category.{1} A] [CategoryTheory.Category.{1} B] (L:CategoryTheory.Functor (CategoryTheory.ObjectProperty.FullSubcategory (S V)) A) (R:CategoryTheory.Functor C B) (F:CategoryTheory.Functor A B), L.IsLocalization (CategoryTheory.ObjectProperty.trW (CategoryTheory.ObjectProperty.inverseImage (S U) (CategoryTheory.ObjectProperty.ι (S V)))) → R.IsLocalization (CategoryTheory.ObjectProperty.trW (S U)) → Nonempty (CategoryTheory.Iso (L.comp F) ((CategoryTheory.ObjectProperty.ι (S V)).comp R)) → F.Full ∧ F.Faithful ∧ ∀ Y:B, ∃ X:A, Nonempty (CategoryTheory.Retract Y (F.obj X))) → ∃ (entry point punctured relative:ℕ → ℤ → Submission.Lib.HS304CharacterLattice.Comparison.{1}), (∀ r, Submission.Lib.HS304FiniteAlgebra.HasExponentBound (entry 0 r).map 1) ∧ (∀ n r, Submission.Lib.HS304FiniteAlgebra.HasExponentBound (point n r).map 1) ∧ Nonempty (∀ n r, Submission.Lib.HS304CharacterLattice.FiveTerm (entry n r) (point n r) (punctured n r) (entry n (r-1)) (point n (r-1))) ∧ Nonempty (∀ n r, Submission.Lib.HS304CharacterLattice.FiveTerm (relative n (r+1)) (point n r) (entry (n+1) r) (relative n r) (point n (r-1))) ∧ ((∀(A C:Type 1) [CategoryTheory.Category.{1} A] [CategoryTheory.Category.{1} C] [CategoryTheory.Preadditive A] [CategoryTheory.Preadditive C] [CategoryTheory.HasShift A ℤ] [CategoryTheory.HasShift C ℤ] [CategoryTheory.Limits.HasZeroObject A] [CategoryTheory.Limits.HasZeroObject C] [∀ n:ℤ, (CategoryTheory.shiftFunctor A n).Additive] [∀ n:ℤ, (CategoryTheory.shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated A] [CategoryTheory.Pretriangulated C] [CategoryTheory.Limits.HasBinaryBiproducts A] [CategoryTheory.Limits.HasBinaryBiproducts C] (DA:Submission.Lib.HS304SheafWitt.Duality A) (DC:Submission.Lib.HS304SheafWitt.Duality C) (G:Submission.Lib.HS304SheafWitt.ExactDualityFunctor DA DC), G.functor.Full → G.functor.Faithful → (∀ Y:C, ∃ X:A, Nonempty (CategoryTheory.Retract Y (G.functor.obj X))) → ∀ q:Submission.Lib.HS304SheafWitt.WittGroup DA →+ Submission.Lib.HS304SheafWitt.WittGroup DC, (∀ a:DA.Form, q (Submission.Lib.HS304SheafWitt.wittClass DA a) = Submission.Lib.HS304SheafWitt.wittClass DC (G.toDualityFunctor.mapForm a)) → Submission.Lib.HS304FiniteAlgebra.HasExponentBound q 2) → Nonempty (∀ n r, Submission.Lib.HS304CharacterLattice.DenseSquare (punctured n r) (relative n r))) ∧ ∃ (a:(entry (2*j+3) 0).source ≃+ Submission.Lib.HS304SphereWittInputs.SemialgebraicWittGroup T) (b:(entry (2*j+3) 0).target ≃+ Submission.Lib.HS304SheafWitt.sphereGroup T), ∀ x, Submission.Lib.HS304SphereWittInputs.semialgebraicComparison T (a x) = b ((entry (2*j+3) 0).map x) := by
  intro j T hSD hGL hOWL hpt _hS0 _hcof
  obtain ⟨E, hbase, hstep, a, b, hab⟩ :=
    Submission.hs304_reduced_stage_chain j T hSD hGL hOWL hpt
      Submission.hs304_native_open_cover_cofinality
      Submission.hs304_witt_localization_rows
      (Submission.hs304_translated_region_contraction j T hSD hGL hOWL)
  exact Submission.Obl.hs304_translated_pole_localization_data.diagonalFamiliesWithEndpoint
    (Submission.Lib.HS304SphereWittInputs.semialgebraicComparison T) E (2 * j + 3)
    hbase hstep a b hab
