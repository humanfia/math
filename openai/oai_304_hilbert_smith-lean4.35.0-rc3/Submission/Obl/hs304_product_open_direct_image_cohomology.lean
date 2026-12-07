import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304SimplicialLocalProducts
import Submission.Lib.HS304Transgression.CochainComparison
import Submission.Obl.hs304_product_open_direct_image_cohomology.Negative
import Submission.Obl.hs304_product_open_direct_image_cohomology.Restriction
import Submission.Obl.hs304_product_open_direct_image_cohomology.SingularModel
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.ProductOpenDirectImage
set_option linter.unusedVariables false

/-!
# `Submission.hs304_product_open_direct_image_cohomology`

Open base change and the specified product homeomorphism reduce the direct
image to a product projection. The singular-cochain resolution then identifies
its actual cohomology sheaves with constant fibre cohomology, including zero
coefficients in negative degrees.

The proof was integrated from session x0804, commit 090e0c1. The adapted
singular-resolution modules retain their provenance to session x0078 on o028.
-/

theorem Submission.hs304_product_open_direct_image_cohomology : ∀ (d N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (_hK : Set.Finite K.faces) (f : C(↥K.space, (Submission.Lib.HS304SheafWitt.TestSpace.sphere d).top)) (W : TopologicalSpace.Opens (Submission.Lib.HS304SheafWitt.TestSpace.sphere d).top) (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m)) (e : {x : ↥K.space // f x ∈ W} ≃ₜ (↥W × ↥(Submission.Lib.HS304SimplicialLocalProducts.realization L))), (∀ x : {x : ↥K.space // f x ∈ W}, ((e x).1 : (Submission.Lib.HS304SheafWitt.TestSpace.sphere d).top) = f x.val) → ∀ r : ℤ, Nonempty (((W.isOpenEmbedding.sheafPullback (ModuleCat.{0} ℝ)).obj (Submission.Lib.HS304SheafWitt.cohomologySheaf (Submission.Lib.HS304SheafWitt.TestSpace.sphere d).top ((Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom f)).obj (Submission.Lib.HS304SheafWitt.realConstantComplex (TopCat.of ↥K.space))) r)) ≅ (CategoryTheory.constantSheaf (Opens.grothendieckTopology ↥W) (ModuleCat.{0} ℝ)).obj (if 0 ≤ r then (Submission.Lib.HS304Transgression.CupProduct.cochainComplex ℝ (TopCat.toSSet.obj (TopCat.of ↥(Submission.Lib.HS304SimplicialLocalProducts.realization L)))).homology r.toNat else ModuleCat.of ℝ (Fin 0 → ℝ))) := by
  exact Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.product_open_direct_image_cohomology
