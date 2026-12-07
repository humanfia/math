-- Adapted from: here:o165
-- Point-category development by x0613 and x0723 in this LOT tree.
import Mathlib
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304PointWitt.PointWitt

/-!
# Contractible test spaces and nullhomotopic sphere maps

By homotopy invariance and functoriality of the Witt pushforwards of a geometric
theory, a map that factors up to homotopy through the point pushes every class
through the Witt group of the point, which vanishes (`PointWitt`). Hence:

* the Witt group of a contractible test space vanishes;
* the sphere pushforward along a nullhomotopic map is zero;
* the seed degree formula holds for nullhomotopic maps and every coefficient.
-/

set_option autoImplicit false

namespace Submission.Lib.HS304PointWitt

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance ctDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance ctTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- The unique point of `TestSpace.point`. -/
def pointElem : TestSpace.point.top := ⟨0, rfl⟩

/-- The pushforward along a map homotopic to one factoring through the point is zero. -/
theorem wittPush_eq_zero_of_homotopic_const {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (y : Y.top) (hf : f.Homotopic (ContinuousMap.const X.top y))
    (x : WittGroup (T.duality X)) : T.wittPush X Y f x = 0 := by
  let p : C(X.top, TestSpace.point.top) := ContinuousMap.const X.top pointElem
  let i : C(TestSpace.point.top, Y.top) := ContinuousMap.const TestSpace.point.top y
  have hfac : i.comp p = ContinuousMap.const X.top y := by
    ext z
    rfl
  rw [T.pushHomotopy X Y f _ hf, ← hfac, T.pushComposition X TestSpace.point Y p i,
    AddMonoidHom.comp_apply, geometry_point_wittGroup_eq_zero T (T.wittPush _ _ p x),
    map_zero]

/-- The Witt group of a contractible test space vanishes. -/
theorem wittGroup_eq_zero_of_contractible {j : ℕ} (T : Geometry j) (X : TestSpace)
    (x₀ : X.top) (h : (ContinuousMap.id X.top).Homotopic (ContinuousMap.const X.top x₀))
    (x : WittGroup (T.duality X)) : x = 0 := by
  have := wittPush_eq_zero_of_homotopic_const T X X (ContinuousMap.id X.top) x₀ h x
  rwa [T.pushIdentity X, AddMonoidHom.id_apply] at this

/-- Sphere pushforward along a nullhomotopic map is zero. -/
theorem spherePush_eq_zero_of_nullhomotopic {j : ℕ} (T : Geometry j)
    (f : C(Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3),
      Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)))
    (hf : f.Nullhomotopic) (x : sphereGroup T) : spherePush T f x = 0 := by
  obtain ⟨y, hy⟩ := hf
  exact wittPush_eq_zero_of_homotopic_const T (TestSpace.sphere (2 * j + 3))
    (TestSpace.sphere (2 * j + 3)) f y hy x

/-- The degree formula holds for nullhomotopic maps, for every coefficient. -/
theorem degree_formula_of_nullhomotopic {j : ℕ} (T : Geometry j) (ρ : sphereGroup T →+ ℚ)
    (f : C(Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3),
      Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)))
    (hf : f.Nullhomotopic) (x : sphereGroup T) :
    ρ (spherePush T f x) =
      (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) f : ℚ) * ρ x := by
  rw [spherePush_eq_zero_of_nullhomotopic T f hf x, map_zero]
  have hdeg : Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) f = 0 :=
    Submission.Seed.HSPort.hs_newman.homologicalDegree_nullhomotopic _ _ (by omega) hf
  rw [hdeg]
  simp

end

end Submission.Lib.HS304PointWitt
