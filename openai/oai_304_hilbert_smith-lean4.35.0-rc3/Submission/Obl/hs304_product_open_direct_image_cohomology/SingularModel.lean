import Submission.Obl.hs304_product_open_direct_image_cohomology.DegreeZero
import Submission.Obl.hs304_product_open_direct_image_cohomology.ProductPresheaf
import Submission.Obl.hs304_product_open_direct_image_cohomology.OpenBasis

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_product_open_direct_image_cohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304Transgression

noncomputable section

/-- Actual inverse images of base opens identify naturally with products. -/
def productPreimageFunctorIso (V F : TopCat.{0}) :
    Opens.map (productProjection V F) ⋙ Opens.toTopCat (TopCat.of (V × F)) ≅
      productOpensToTop V F :=
  NatIso.ofComponents (fun U => TopCat.isoOfHomeo
    { toFun := fun x => (⟨x.1.1, x.2⟩, x.1.2)
      invFun := fun x => ⟨(x.1.1, x.2), x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop })
    (by intros; rfl)

/-- The actual singular cohomology presheaf on inverse images of base opens. -/
def singularImagePresheaf {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    Y.Presheaf (ModuleCat.{0} ℝ) :=
  (Opens.map f ⋙ Opens.toTopCat X).op ⋙ FieldCohomology.singularCohomologyFunctor ℝ n

/-- The singular model of a product projection is the actual constant sheaf. -/
def productSingularImageSheafIso (V F : TopCat.{0})
    (hV : Submission.Lib.HS304TestTopology.HasContractibleOpenBasis V) (n : ℕ) :
    (presheafToSheaf (Opens.grothendieckTopology V) (ModuleCat.{0} ℝ)).obj
      (singularImagePresheaf (productProjection V F) n) ≅
      (constantSheaf (Opens.grothendieckTopology V) (ModuleCat.{0} ℝ)).obj
        ((CupProduct.cochainComplex ℝ (TopCat.toSSet.obj F)).homology n) :=
  (presheafToSheaf (Opens.grothendieckTopology V) (ModuleCat.{0} ℝ)).mapIso
    (Functor.isoWhiskerRight (NatIso.op (productPreimageFunctorIso V F).symm)
      (FieldCohomology.singularCohomologyFunctor ℝ n)) ≪≫
    productSingularCohomologySheafIso ℝ V F hV n

local instance singularModelDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

/-- Precise missing comparison: actual derived sheaf cohomology is the
sheafification of singular cohomology on inverse images. This is a premise,
not an assertion that the comparison has been proved. -/
def SingularImageComparison {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) : Prop :=
  Nonempty (cohomologySheaf Y ((derivedPush f).obj (realConstantComplex X)) (n : ℤ) ≅
    (presheafToSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)).obj
      (singularImagePresheaf f n))

/-- Once the actual singular/sheaf comparison is supplied, all positive
product cohomology sheaves have the coefficient of the frozen statement. -/
def productProjectionIso_of_singularComparison (d : ℕ)
    (W : Opens (TestSpace.sphere d).top) (m : ℕ)
    (L : PreAbstractSimplicialComplex (Fin m)) (n : ℕ)
    (h : SingularImageComparison
      (productProjection (TopCat.of W) (TopCat.of (Submission.Lib.HS304SimplicialLocalProducts.realization L))) n) :
    cohomologySheaf (TopCat.of W)
      ((derivedPush (productProjection (TopCat.of W)
        (TopCat.of (Submission.Lib.HS304SimplicialLocalProducts.realization L)))).obj
          (realConstantComplex (TopCat.of
            (W × Submission.Lib.HS304SimplicialLocalProducts.realization L)))) (n : ℤ) ≅
      (constantSheaf (Opens.grothendieckTopology W) (ModuleCat.{0} ℝ)).obj
        ((CupProduct.cochainComplex ℝ
          (TopCat.toSSet.obj (TopCat.of
            (Submission.Lib.HS304SimplicialLocalProducts.realization L)))).homology n) :=
  h.some ≪≫ productSingularImageSheafIso (TopCat.of W) _ (sphereOpenContractibleBasis d W) n

end

end Submission.Obl.hs304_product_open_direct_image_cohomology
