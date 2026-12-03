import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SimplicialLocalProducts
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RelativeFamilyInduction
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RelativeGraphProducts

theorem Submission.hs304_semialgebraic_generic_simplicial_product : ∀ (d N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (_hK : Set.Finite K.faces) (f : C(↥K.space, (Submission.Lib.HS304SheafWitt.TestSpace.sphere d).top)), Submission.Lib.HS304SphereWittInputs.PolynomialSet (Fin N ⊕ Fin (d + 1)) (Submission.Lib.HS304SphereWittInputs.sphereGraph K f) → ∀ V : TopologicalSpace.Opens (Submission.Lib.HS304SheafWitt.TestSpace.sphere d).top, (V : Set (Submission.Lib.HS304SheafWitt.TestSpace.sphere d).top).Nonempty → ∃ W : TopologicalSpace.Opens (Submission.Lib.HS304SheafWitt.TestSpace.sphere d).top, W ≤ V ∧ (W : Set (Submission.Lib.HS304SheafWitt.TestSpace.sphere d).top).Nonempty ∧ ∃ (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m)) (e : {x : ↥K.space // f x ∈ W} ≃ₜ (↥W × ↥(Submission.Lib.HS304SimplicialLocalProducts.realization L))), ∀ x : {x : ↥K.space // f x ∈ W}, ((e x).1 : (Submission.Lib.HS304SheafWitt.TestSpace.sphere d).top) = f x.val := by
  intro d N K hK f hf V hV
  exact Submission.Obl.hs304_semialgebraic_generic_simplicial_product.simplicial_product_of_generic_compatible_families
    (Submission.Obl.hs304_semialgebraic_generic_simplicial_product.genericCompatibleFamilyTriangulation_all N)
    K hK f hf V hV
