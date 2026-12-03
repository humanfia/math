-- Adapted from: here:o173
-- Native and semialgebraic category/presentation proofs developed by x0633.
import Submission.Lib.HS304SphereWittInputs
import Submission.Lib.HS304CategoricalForms.RestrictedDuality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304SemialgebraicWitt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open scoped Submission.Lib.HS304CategoricalForms.Duality
open scoped ZeroObject

noncomputable section

local instance restrictedDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance restrictedTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- Forget only the additional additive and shift fields of the native duality. -/
def categoricalDuality {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    (D : Duality C) : Submission.Lib.HS304CategoricalForms.Duality C where
  functor := D.functor
  bidual := D.bidual
  coherence := D.coherence

/-- The ambient semialgebraic generators are among the continuous generators. -/
theorem semialgebraicGenerators_le (d : ℕ) :
    semialgebraicGenerators d ≤ generators (TestSpace.sphere d).top := by
  intro A hA
  rcases hA with hA | ⟨N, K, hK, f, _, hA⟩
  · exact Or.inl hA
  · exact Or.inr ⟨N, K, hK, f, hA⟩

/-- In particular, the fixed semialgebraic category is a subcategory of the
fixed continuous compact-source category. -/
theorem semialgebraicObjects_le (d : ℕ) :
    semialgebraicObjects d ≤ testObjects (TestSpace.sphere d).top :=
  ObjectProperty.monotone_triangEnvelope (semialgebraicGenerators_le d)

local instance semialgebraicGenerators_nonempty (d : ℕ) :
    (semialgebraicGenerators d).Nonempty := ⟨⟨0, Or.inl rfl⟩⟩

local instance semialgebraicObjects_triangulated (d : ℕ) :
    (semialgebraicObjects d).IsTriangulated := by
  dsimp [semialgebraicObjects]
  infer_instance

local instance semialgebraicObjects_retracts (d : ℕ) :
    (semialgebraicObjects d).IsStableUnderRetracts := by
  dsimp [semialgebraicObjects]
  infer_instance

/-- The same object property, pulled back through the actual continuous
category inclusion. -/
def semialgebraicTestObjects {j : ℕ} (T : Geometry j) :
    ObjectProperty (TestCategory (TestSpace.sphere (2 * j + 3)).top) :=
  (semialgebraicObjects (2 * j + 3)).inverseImage
    (testInclusion (TestSpace.sphere (2 * j + 3)).top)

local instance semialgebraicTestObjects_triangulated {j : ℕ} (T : Geometry j) :
    (semialgebraicTestObjects T).IsTriangulated := by
  dsimp [semialgebraicTestObjects]
  infer_instance

local instance semialgebraicTestObjects_retracts {j : ℕ} (T : Geometry j) :
    (semialgebraicTestObjects T).IsStableUnderRetracts where
  of_retract r h := (semialgebraicObjects (2 * j + 3)).prop_of_retract
    (r.map (testInclusion (TestSpace.sphere (2 * j + 3)).top)) h

/-- The literal full subcategory, with its inherited triangles and shifts. -/
abbrev SemialgebraicCategory {j : ℕ} (T : Geometry j) :=
  (semialgebraicTestObjects T).FullSubcategory

/-- The specified native duality restricted to the semialgebraic category.
Its biduality and shift comparison are induced through the full inclusion. -/
def semialgebraicDuality {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T) :
    Duality (SemialgebraicCategory T) := by
  let D := T.duality (TestSpace.sphere (2 * j + 3))
  let E := (categoricalDuality D).restrict (semialgebraicTestObjects T) h.1
  letI : D.functor.Additive := D.additive
  letI : D.functor.CommShift ℤ := D.commShift
  exact
    { functor := E.functor
      bidual := E.bidual
      coherence := E.coherence
      additive := by
        dsimp [E, Submission.Lib.HS304CategoricalForms.Duality.restrict,
          Submission.Lib.HS304CategoricalForms.Duality.restrictedFunctor, categoricalDuality]
        infer_instance
      commShift := by
        dsimp [E, Submission.Lib.HS304CategoricalForms.Duality.restrict,
          Submission.Lib.HS304CategoricalForms.Duality.restrictedFunctor, categoricalDuality]
        infer_instance }

/-- The actual full inclusion, with the identity duality comparison. -/
def semialgebraicInclusion {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T) :
    DualityFunctor (semialgebraicDuality T h)
      (T.duality (TestSpace.sphere (2 * j + 3))) where
  functor := (semialgebraicTestObjects T).ι
  comparison := Iso.refl _
  coherent := by
    intro X
    change ((T.duality (TestSpace.sphere (2 * j + 3))).eta X.obj).hom ≫ 𝟙 _ =
      ((T.duality (TestSpace.sphere (2 * j + 3))).eta X.obj).hom ≫
        (T.duality (TestSpace.sphere (2 * j + 3))).map
          (𝟙 ((T.duality (TestSpace.sphere (2 * j + 3))).obj X.obj))
    simp only [Duality.map_id, Category.comp_id]

/-- A restricted native form is an actual ambient form on a semialgebraic object. -/
def ambientSemialgebraicForm {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T)
    (A : (semialgebraicDuality T h).Form) : SemialgebraicForm T :=
  ⟨(semialgebraicInclusion T h).mapForm A, A.obj.property⟩

/-- Every ambient form on a semialgebraic object has a literal restricted form. -/
def restrictedSemialgebraicForm {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T)
    (A : SemialgebraicForm T) : (semialgebraicDuality T h).Form where
  obj := ⟨A.val.obj, A.property⟩
  pairing := ObjectProperty.isoMk _ A.val.pairing
  symmetric := by
    apply (semialgebraicTestObjects T).ι.map_injective
    exact A.val.symmetric

/-- The two descriptions of the actual forms agree, before taking any quotient. -/
def semialgebraicFormEquiv {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T) :
    (semialgebraicDuality T h).Form ≃ SemialgebraicForm T where
  toFun := ambientSemialgebraicForm T h
  invFun := restrictedSemialgebraicForm T h
  left_inv A := by
    rcases A with ⟨⟨X, hX⟩, b, hb⟩
    dsimp only [restrictedSemialgebraicForm, ambientSemialgebraicForm,
      semialgebraicInclusion, DualityFunctor.mapForm]
    congr 1
    apply Iso.ext
    apply (semialgebraicTestObjects T).ι.map_injective
    change b.hom.hom ≫ 𝟙 _ = b.hom.hom
    exact Category.comp_id _
  right_inv A := by
    apply Subtype.ext
    rcases A with ⟨⟨X, b, hb⟩, hX⟩
    dsimp only [restrictedSemialgebraicForm, ambientSemialgebraicForm,
      semialgebraicInclusion, DualityFunctor.mapForm]
    congr 1
    apply Iso.ext
    change b.hom ≫ 𝟙 _ = b.hom
    exact Category.comp_id _

end
end Submission.Lib.HS304SemialgebraicWitt
