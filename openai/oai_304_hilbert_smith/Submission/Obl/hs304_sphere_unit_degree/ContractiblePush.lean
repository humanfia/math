import Submission.Lib.HS304SphereWittInputs
import Submission.Lib.HS304PointWitt.Contractible
import Mathlib.Topology.Homotopy.Contractible

set_option autoImplicit false

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

/-- Every constant push factors through the specified point test. -/
theorem wittPush_const_eq_zero {j : ℕ} (T : Geometry j)
    (_hpoint : Subsingleton (testWittGroup T TestSpace.point))
    (X Y : TestSpace) (y : Y.top) :
    T.wittPush X Y (ContinuousMap.const X.top y) = 0 := by
  apply AddMonoidHom.ext
  intro a
  exact Submission.Lib.HS304PointWitt.wittPush_eq_zero_of_homotopic_const T X Y
    (ContinuousMap.const X.top y) y (ContinuousMap.Homotopic.refl _) a

/-- Homotopy and the point factorization kill every push from a contractible
test, independently of open embeddings or properness. -/
theorem wittPush_contractible_eq_zero {j : ℕ} (T : Geometry j)
    (_hpoint : Subsingleton (testWittGroup T TestSpace.point))
    (U X : TestSpace) [ContractibleSpace U.top] (i : C(U.top, X.top)) :
    T.wittPush U X i = 0 := by
  obtain ⟨u, hu⟩ := id_nullhomotopic U.top
  have hi : i.Homotopic (ContinuousMap.const U.top (i u)) := by
    simpa using ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl i) hu
  apply AddMonoidHom.ext
  intro a
  exact Submission.Lib.HS304PointWitt.wittPush_eq_zero_of_homotopic_const T U X i (i u) hi a

/-- Exactness alone makes a class map injective once its incoming
contractible-source push vanishes. -/
theorem wittMap_injective_of_contractible_exact {j : ℕ} (T : Geometry j)
    (hpoint : Subsingleton (testWittGroup T TestSpace.point))
    (U X : TestSpace) [ContractibleSpace U.top] (i : C(U.top, X.top))
    {G : Type*} [AddCommGroup G] (q : testWittGroup T X →+ G)
    (hex : Function.Exact (T.wittPush U X i) q) : Function.Injective q := by
  apply (AddMonoidHom.ker_eq_bot_iff q).mp
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  obtain ⟨a, ha⟩ := (hex x).mp hx
  exact ha.symm.trans
    (DFunLike.congr_fun (wittPush_contractible_eq_zero T hpoint U X i) a)

end

end Submission.Obl.hs304_sphere_unit_degree
