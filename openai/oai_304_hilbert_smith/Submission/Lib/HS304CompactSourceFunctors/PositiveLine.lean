-- Adapted from: here:o164
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304CategoricalForms.DualityFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304CompactSourceFunctors

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance positiveLineDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance positiveLineTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The canonical linear dual and evaluation give an ordinary categorical duality. -/
def finiteCoefficientDuality :
    Submission.Lib.HS304CategoricalForms.Duality (FGModuleCat.{0} ℝ) where
  functor := finiteVectorDual
  bidual := finiteVectorBidual
  coherence := by
    intro V
    apply FGModuleCat.hom_ext
    ext φ x
    rfl

/-- The inverse of the specified positive pairing is evaluation at one. -/
def realLinePairingIso : realLine ≅ finiteVectorDual.obj (op realLine) where
  hom := realLinePairing
  inv := FGModuleCat.ofHom
    { toFun := fun φ => φ 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  hom_inv_id := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change x * 1 = x
    exact mul_one x
  inv_hom_id := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro x
    change φ 1 * x = φ x
    calc
      φ 1 * x = x * φ 1 := mul_comm _ _
      _ = φ (x • (1 : ℝ)) := (φ.map_smul x 1).symm
      _ = φ x := by rw [smul_eq_mul, mul_one]

def coefficientPositiveLine : finiteCoefficientDuality.Form where
  obj := realLine
  pairing := realLinePairingIso
  symmetric := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change x * y = y * x
    exact mul_comm x y

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- Forget only the shift structure to apply the accepted form transport theorem. -/
def localCoefficientDuality (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) :
    Submission.Lib.HS304CategoricalForms.Duality
      (LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U))) where
  functor := (M.duality _).functor
  bidual := (M.duality _).bidual
  coherence := (M.duality _).coherence

def localCoefficientFunctor (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) :
    Submission.Lib.HS304CategoricalForms.DualityFunctor
      finiteCoefficientDuality (localCoefficientDuality M U) where
  functor := M.finiteConstants U
  comparison := M.finiteDualComparison U
  coherent := M.finiteBidualCoherence U

/-- Any actual finite coefficient form gives a form for the local sheaf duality. -/
def localFormOfFiniteForm
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (A : finiteCoefficientDuality.Form) :
    (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).Form where
  obj := ((localCoefficientFunctor M U).mapForm A).obj
  pairing := ((localCoefficientFunctor M U).mapForm A).pairing
  symmetric := ((localCoefficientFunctor M U).mapForm A).symmetric

def localIsometryOfFiniteIsometry
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    {A B : finiteCoefficientDuality.Form} (e : A.Isometry B) :
    (localFormOfFiniteForm M U A).Isometry (localFormOfFiniteForm M U B) where
  iso := ((localCoefficientFunctor M U).mapIsometry e).iso
  preserves := ((localCoefficientFunctor M U).mapIsometry e).preserves

/-- Canonical evaluation already determines the positive nonsingular local line. -/
def positiveLocalLine (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) :
    LocalLineForm M U where
  pairing := (localFormOfFiniteForm M U coefficientPositiveLine).pairing
  symmetric := (localFormOfFiniteForm M U coefficientPositiveLine).symmetric
  positive := rfl

/-- The specified positive coefficient pairing fixes the whole local line form. -/
theorem localLineForm_ext
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (A B : LocalLineForm M U) : A = B := by
  cases A with
  | mk p hp hs =>
    cases B with
    | mk q hq ht =>
      have h : p = q := Iso.ext (hs.trans ht.symm)
      cases h
      rfl

theorem positiveLocalLine_unique
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (A : LocalLineForm M U) : A = positiveLocalLine M U :=
  localLineForm_ext M U A (positiveLocalLine M U)

end

end Submission.Lib.HS304CompactSourceFunctors
