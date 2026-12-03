import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_simplicial_tensor_homology_congruence.ChainHomotopy
import Submission.Obl.hs304_simplicial_tensor_homology_congruence.HomotopyBridge
import Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso.TensorHomotopy
set_option linter.unusedVariables false

/-!
# `Submission.hs304_simplicial_tensor_homology_congruence`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_simplicial_tensor_homology_congruence`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_simplicial_tensor_homology_congruence/`
belong to this obligation.
-/

theorem Submission.hs304_simplicial_tensor_homology_congruence : ∀ (X Y Z : CategoryTheory.SimplicialObject (ModuleCat.{0} ℚ)) (f g : CategoryTheory.NatTrans X Y), (∀ q : ℕ, HomologicalComplex.homologyMap ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℚ)).map f) q = HomologicalComplex.homologyMap ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℚ)).map g) q) → ∀ q : ℕ, HomologicalComplex.homologyMap ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℚ)).map (CategoryTheory.MonoidalCategoryStruct.whiskerRight f Z)) q = HomologicalComplex.homologyMap ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℚ)).map (CategoryTheory.MonoidalCategoryStruct.whiskerRight g Z)) q := by
  intro X Y Z f g h q
  let hc := Submission.Obl.hs304_simplicial_tensor_homology_congruence.homotopyOfHomologyMapEq
    ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℚ)).map f)
    ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℚ)).map g) h
  let hs := Submission.Obl.hs304_simplicial_tensor_homology_congruence.simplicialHomotopyOfChainHomotopy hc
  let ht := Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso.tensorHomotopy hs
    (CategoryTheory.SimplicialObject.Homotopy.refl (CategoryTheory.CategoryStruct.id Z))
  simpa only [CategoryTheory.MonoidalCategory.tensorHom_id] using ht.toChainHomotopy.homologyMap_eq q
