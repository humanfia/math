import Submission.Lib.HS304RegularLocalWitt
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Hyperbolic

/-!
# Actual global models and their integral Witt coordinates

An expression uses the actual orientation form, actual hyperbolic forms,
opposites and orthogonal sums. Its evaluation is a form in the original
category, and its Witt class is calculated in the original integral quotient.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe u v

/-- Finite expressions built from a fixed form and hyperbolic forms. -/
inductive Model (C : Type u) where
  | line : Model C
  | hyperbolic (X : C) : Model C
  | negative (A : Model C) : Model C
  | sum (A B : Model C) : Model C

namespace Model

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasBinaryBiproducts C] (D : Duality C) (O : D.Form)

/-- Evaluation retains all pairing isomorphisms. -/
def form : Model C → D.Form
  | .line => O
  | .hyperbolic X => Form.hyperbolic D X
  | .negative A => Form.neg (form A)
  | .sum A B => Form.orthSum (form A) (form B)

/-- The coefficient of the distinguished line in the integral Witt group. -/
def coordinate : Model C → ℤ
  | .line => 1
  | .hyperbolic _ => 0
  | .negative A => -coordinate A
  | .sum A B => coordinate A + coordinate B

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- Hyperbolic terms vanish by their actual split lagrangian triangles. -/
theorem wittClass_form (A : Model C) :
    wittClass D (A.form D O) = A.coordinate • wittClass D O := by
  induction A with
  | line => simp only [form, coordinate, one_zsmul]
  | hyperbolic X =>
    simpa only [form, coordinate, zero_zsmul] using
      wittClass_eq_zero_of_lagrangian (Form.hypLagrangianFst (D := D) X)
  | negative A hA =>
    simp only [form, coordinate, wittClass_neg, hA, neg_zsmul]
  | sum A B hA hB =>
    simp only [form, coordinate, wittClass_orthSum, hA, hB, add_zsmul]

end Model

local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

/-- Every global model has its integral coordinate in the actual sphere group. -/
theorem sphereModel_class {j : ℕ} (T : Geometry j)
    (A : Model (TestCategory (TestSpace.sphere (2 * j + 3)).top)) :
    wittClass (T.duality (TestSpace.sphere (2 * j + 3)))
        (A.form _ T.orientation) = A.coordinate • sphereUnit T :=
  A.wittClass_form _ T.orientation

/-- A local isometry to any actual global model gives both witnesses required
by the normalization conclusion at that chart. -/
theorem witnesses_of_model_isometry {j : ℕ} (T : Geometry j)
    (U : TestSpace) (k : C(U.top, (TestSpace.sphere (2 * j + 3)).top))
    (hk : Topology.IsOpenEmbedding k)
    (A : (T.duality (TestSpace.sphere (2 * j + 3))).Form)
    (B : Model (TestCategory (TestSpace.sphere (2 * j + 3)).top))
    (e : Nonempty (((Submission.Lib.HS304RegularLocalWitt.restriction T U k hk).mapForm A).Isometry ((Submission.Lib.HS304RegularLocalWitt.restriction T U k hk).mapForm
        (B.form _ T.orientation)))) :
    ∃ (B' : (T.duality (TestSpace.sphere (2 * j + 3))).Form) (s : ℤ),
      wittClass _ B' = s • sphereUnit T ∧
      Nonempty (((Submission.Lib.HS304RegularLocalWitt.restriction T U k hk).mapForm A).Isometry ((Submission.Lib.HS304RegularLocalWitt.restriction T U k hk).mapForm B')) :=
  ⟨B.form _ T.orientation, B.coordinate, sphereModel_class T B, e⟩

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
