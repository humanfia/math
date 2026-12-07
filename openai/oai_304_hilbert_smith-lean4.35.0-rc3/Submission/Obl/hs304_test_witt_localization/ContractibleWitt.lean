import Submission.Lib.HS304SphereWittInputs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_test_witt_localization

open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance contractibleDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance contractibleTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- Fixed-degree homotopy invariance and the exact point premise imply
vanishing on every contractible test space. -/
theorem contractible_witt_eq_zero {j : ℕ} (T : Geometry j)
    (hpoint : Subsingleton (testWittGroup T TestSpace.point))
    (U : TestSpace) [ContractibleSpace U.top] (x : testWittGroup T U) : x = 0 := by
  have : Subsingleton (WittGroup (T.duality TestSpace.point)) := hpoint
  obtain ⟨b, hb⟩ := id_nullhomotopic U.top
  let p : C(U.top, TestSpace.point.top) :=
    ContinuousMap.const _ ⟨0, Set.mem_singleton 0⟩
  let s : C(TestSpace.point.top, U.top) := ContinuousMap.const _ b
  have hsp : s.comp p = ContinuousMap.const U.top b := by ext; rfl
  have hh : T.wittPush U U (ContinuousMap.id U.top) = T.wittPush U U (s.comp p) :=
    T.pushHomotopy U U _ _ (hsp.symm ▸ hb)
  calc
    x = T.wittPush U U (ContinuousMap.id U.top) x := by rw [T.pushIdentity]; rfl
    _ = T.wittPush U U (s.comp p) x := DFunLike.congr_fun hh x
    _ = T.wittPush TestSpace.point U s (T.wittPush U TestSpace.point p x) :=
      DFunLike.congr_fun (T.pushComposition U TestSpace.point U p s) x
    _ = 0 := by rw [Subsingleton.elim (T.wittPush U TestSpace.point p x) 0, map_zero]

theorem contractible_witt_subsingleton {j : ℕ} (T : Geometry j)
    (hpoint : Subsingleton (testWittGroup T TestSpace.point))
    (U : TestSpace) [ContractibleSpace U.top] : Subsingleton (testWittGroup T U) :=
  ⟨fun x y => (contractible_witt_eq_zero T hpoint U x).trans
    (contractible_witt_eq_zero T hpoint U y).symm⟩

/-- For a contractible removed open, the exactness part of localization
already gives injectivity of its integral Witt map. -/
theorem localization_injective_of_exact {j : ℕ} (T : Geometry j)
    (hpoint : Subsingleton (testWittGroup T TestSpace.point))
    (X U : TestSpace) (i : C(U.top, X.top)) [ContractibleSpace U.top]
    {A : Type*} [AddCommGroup A] (q : WittGroup (T.duality X) →+ A)
    (hex : Function.Exact (T.wittPush U X i) q) : Function.Injective q := by
  apply (injective_iff_map_eq_zero q).mpr
  intro x hx
  obtain ⟨y, hy⟩ := (hex x).mp hx
  calc
    x = T.wittPush U X i y := hy.symm
    _ = T.wittPush U X i 0 := congrArg (T.wittPush U X i)
      (contractible_witt_eq_zero T hpoint U y)
    _ = 0 := map_zero _

end
end Submission.Obl.hs304_test_witt_localization
