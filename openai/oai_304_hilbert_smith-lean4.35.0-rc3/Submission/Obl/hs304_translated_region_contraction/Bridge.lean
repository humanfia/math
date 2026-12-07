import Submission.Lib.HS304PoleRowInputs
import Submission.Obl.hs304_translated_region_contraction.Degree.GeometryTranslation

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# The frozen neighboring degrees are the integer degrees `-m`

`HS304PoleRowInputs` translates a geometry by `neighborIterate`; the adapted o242
development (`Degree/`) uses `ExactDualityData.degree` on integers. Both are the
same recursion on the whole family of dualities and pushes, so the two families
agree in every degree `m`, the frozen one in degree `m` being the integer one in
degree `-m`. Statements about a family transfer along this equality.
-/

namespace Submission.Obl.hs304_translated_region_contraction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304PoleRowInputs
open Submission.Lib.HS304TranslatedDuality

noncomputable section

local instance bridgeDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance bridgeTest (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- Exact dualities on every test space, with exact pushes along every map. -/
abbrev PushFamily :=
  Σ D : (X : TestSpace) → {E : Duality (TestCategory X.top) // E.IsExact},
    ∀ (X Y : TestSpace) (_f : C(X.top, Y.top)), ExactDualityFunctor (D X).1 (D Y).1

/-- One neighboring translation of a whole family. -/
def PushFamily.step (P : PushFamily) : PushFamily :=
  ⟨fun X => ⟨neighborDuality (P.1 X).1 (P.1 X).2, neighborDuality_exact _ _⟩,
    fun X Y f => neighborFunctor (P.1 X).2 (P.1 Y).2 (P.2 X Y f)⟩

variable {j : ℕ} (T : Geometry j)

/-- The frozen neighboring degree `m` of `HS304PoleRowInputs`. -/
def frozenFamily (m : ℕ) : PushFamily :=
  ⟨fun X => neighborIterate (T.duality X) (T.exact X) m, fun _ _ f => degreePush T m f⟩

/-- The forward iterates of the adapted integer-degree development. -/
def forwardFamily (m : ℕ) : PushFamily :=
  ⟨fun X => ⟨((geometryDegreeData T X).forwardIterate m).duality,
      ((geometryDegreeData T X).forwardIterate m).exact⟩,
    fun X Y f => ExactDualityData.forwardIterateFunctor (geometryDegreeData T X)
      (geometryDegreeData T Y) (geometryExactPush T X Y f) m⟩

/-- The adapted integer degree `-m`. -/
def integerFamily (m : ℕ) : PushFamily :=
  ⟨fun X => ⟨((geometryDegreeData T X).degree (-(m : ℤ))).duality,
      ((geometryDegreeData T X).degree (-(m : ℤ))).exact⟩,
    fun X Y f => geometryDegreePush T X Y f (-(m : ℤ))⟩

theorem frozenFamily_succ (m : ℕ) : frozenFamily T (m + 1) = (frozenFamily T m).step := rfl

theorem forwardFamily_succ (m : ℕ) : forwardFamily T (m + 1) = (forwardFamily T m).step := rfl

theorem frozenFamily_eq_forward : ∀ m : ℕ, frozenFamily T m = forwardFamily T m
  | 0 => rfl
  | m + 1 => by rw [frozenFamily_succ, forwardFamily_succ, frozenFamily_eq_forward m]

theorem integerFamily_eq_forward : ∀ m : ℕ, integerFamily T m = forwardFamily T m
  | 0 => rfl
  | _ + 1 => rfl

/-- The frozen degree `m` is the integer degree `-m`, pushes included. -/
theorem frozenFamily_eq_integer (m : ℕ) : frozenFamily T m = integerFamily T m := by
  rw [frozenFamily_eq_forward, integerFamily_eq_forward]

end

end Submission.Obl.hs304_translated_region_contraction
