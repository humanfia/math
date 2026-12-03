import Submission.Obl.hs304_regular_ball_global_form_normalization.DerivedGradedCoordinates
import Submission.Obl.hs304_regular_ball_global_form_normalization.BiproductPartitions

/-! Actual negative, middle and positive pieces of finite graded local objects. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304RegularLocalWitt

noncomputable section

local instance gradedPartsDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance gradedPartsLocalTri {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance gradedPartsTestTri (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
  (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
  (I : ℤ → Type) [∀ r, Fintype (I r)] (S : Finset ℤ)

/-- The selected actual shifted finite-constant coordinates. -/
def localGradedPart (p : ℤ → Prop) [DecidablePred p] :
    LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U)) :=
  ⨁ (fun r : {r : S // p (r : ℤ)} =>
    ((M.finiteConstants U).obj (gradedCoefficient I r.val))⟦-(r.val : ℤ)⟧)

/-- The actual three-part decomposition of the finite graded local object. -/
def localGradedThreePartIso :
    (localGradedPart M U I S (fun r => r < 0) ⊞
      localGradedPart M U I S (fun r => 0 < r)) ⊞
      localGradedPart M U I S (fun r => r = 0) ≅ localGradedObject M U I S :=
  biproductThreePartitionIso
    (fun r : S => ((M.finiteConstants U).obj (gradedCoefficient I r))⟦-(r : ℤ)⟧)
    (fun r : S => (r : ℤ) < 0)
    (fun r : S => 0 < (r : ℤ)) (fun r : S => (r : ℤ) = 0)
    (by intro r hr hs; omega) (by intro r hr hs; omega)
    (by intro r hr hs; omega) (by intro r; omega)

@[reassoc] theorem localGradedThreePartIso_negative :
    (biprod.inl ≫ biprod.inl : localGradedPart M U I S (fun r => r < 0) ⟶ _) ≫
      (localGradedThreePartIso M U I S).hom =
    biproduct.fromSubtype
      (fun r : S => ((M.finiteConstants U).obj (gradedCoefficient I r))⟦-(r : ℤ)⟧)
      (fun r : S => (r : ℤ) < 0) := by
  simp [localGradedThreePartIso, biproductThreePartitionIso, Category.assoc]

@[reassoc] theorem localGradedThreePartIso_positive :
    (biprod.inr ≫ biprod.inl : localGradedPart M U I S (fun r => 0 < r) ⟶ _) ≫
      (localGradedThreePartIso M U I S).hom =
    biproduct.fromSubtype
      (fun r : S => ((M.finiteConstants U).obj (gradedCoefficient I r))⟦-(r : ℤ)⟧)
      (fun r : S => 0 < (r : ℤ)) := by
  simp [localGradedThreePartIso, biproductThreePartitionIso, Category.assoc]

@[reassoc] theorem localGradedThreePartIso_middle :
    (biprod.inr : localGradedPart M U I S (fun r => r = 0) ⟶ _) ≫
      (localGradedThreePartIso M U I S).hom =
    biproduct.fromSubtype
      (fun r : S => ((M.finiteConstants U).obj (gradedCoefficient I r))⟦-(r : ℤ)⟧)
      (fun r : S => (r : ℤ) = 0) := by
  simp [localGradedThreePartIso, biproductThreePartitionIso, Category.assoc]

/-- Once the support contains zero, the grouped middle object is the
specified unshifted finite constant coefficient object. -/
def localGradedZeroIso (h0 : (0 : ℤ) ∈ S) :
    localGradedPart M U I S (fun r => r = 0) ≅
      (M.finiteConstants U).obj (gradedCoefficient I 0) := by
  let J := {r : S // (r : ℤ) = 0}
  let z : J := ⟨⟨0, h0⟩, rfl⟩
  letI : Unique J :=
    { default := z
      uniq := by intro r; apply Subtype.ext; apply Subtype.ext; exact r.property }
  exact biproductUniqueIso
      (fun r : J => ((M.finiteConstants U).obj (gradedCoefficient I r.val))⟦-(r.val : ℤ)⟧) ≪≫
    (shiftFunctorZero _ ℤ).app ((M.finiteConstants U).obj (gradedCoefficient I 0))

/-- An arbitrary formal local presentation gives an actual three-part
splitting whose middle summand is a finite constant object. -/
def localGradedThreePartPresentation (h0 : (0 : ℤ) ∈ S)
    (hIS : ∀ r, r ∉ S → IsEmpty (I r))
    (A : LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U)))
    (e : DerivedCategory.Plus.Q.obj
      (constantGradedPlus (TestSpace.euclideanOpen (2 * j + 3) U).top I S hIS) ≅ A.obj) :
    (localGradedPart M U I S (fun r => r < 0) ⊞
      localGradedPart M U I S (fun r => 0 < r)) ⊞
      (M.finiteConstants U).obj (gradedCoefficient I 0) ≅ A :=
  biprod.mapIso (Iso.refl _) (localGradedZeroIso M U I S h0).symm ≪≫
    localGradedThreePartIso M U I S ≪≫ localGradedIso M U I S hIS A e

section Sphere

variable (T : Geometry j)

/-- The actual global object realizing any selected finite graded part. -/
def sphereGradedPartObject (p : ℤ → Prop) [DecidablePred p] :
    TestCategory (TestSpace.sphere (2 * j + 3)).top :=
  coefficientGradedGlobalObject T.orientation.obj
    (fun r : {r : S // p (r : ℤ)} => gradedCoefficient I r.val)
    (fun r : {r : S // p (r : ℤ)} => -(r.val : ℤ))

/-- Every selected finite graded part is the actual image of its global
orientation-shift realization, including empty selections. -/
def sphereGradedPartIso (p : ℤ → Prop) [DecidablePred p]
    (k : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top)) (hk : Topology.IsOpenEmbedding k) :
    (restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk).functor.obj
      (sphereGradedPartObject I S T p) ≅ localGradedPart T.localTheory U I S p :=
  sphereGradedRealizationIso T U k hk
    (fun r : {r : S // p (r : ℤ)} => gradedCoefficient I r.val)
    (fun r : {r : S // p (r : ℤ)} => -(r.val : ℤ))

/-- The finite formal presentation supplies the exact object-level splitting
required for a sphere three-part presentation: the negative term is already
the restriction of an actual global object. -/
def sphereFormalThreePartIso (h0 : (0 : ℤ) ∈ S)
    (hIS : ∀ r, r ∉ S → IsEmpty (I r))
    (k : C((TestSpace.euclideanOpen (2 * j + 3) U).top,
      (TestSpace.sphere (2 * j + 3)).top)) (hk : Topology.IsOpenEmbedding k)
    (A : LocalCategory (T.localData (TestSpace.euclideanOpen (2 * j + 3) U)))
    (e : DerivedCategory.Plus.Q.obj
      (constantGradedPlus (TestSpace.euclideanOpen (2 * j + 3) U).top I S hIS) ≅ A.obj) :
    ((restriction T (TestSpace.euclideanOpen (2 * j + 3) U) k hk).functor.obj
        (sphereGradedPartObject I S T (fun r => r < 0)) ⊞
      localGradedPart T.localTheory U I S (fun r => 0 < r)) ⊞
      (T.localTheory.finiteConstants U).obj (gradedCoefficient I 0) ≅ A :=
  biprod.mapIso (biprod.mapIso (sphereGradedPartIso U I S T (fun r => r < 0) k hk)
      (Iso.refl _)) (Iso.refl _) ≪≫
    localGradedThreePartPresentation T.localTheory U I S h0 hIS A e

end Sphere

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
