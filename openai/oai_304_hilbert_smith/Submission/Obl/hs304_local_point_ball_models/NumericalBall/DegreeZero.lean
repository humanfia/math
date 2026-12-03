-- Adapted from this LOT tree, obligation o202, session x0838, commit 30efcdd305b0, Submission/Obl/hs304_closed_ball_costalk_vanishing/DegreeZero.lean.
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.BasicDegrees
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.PushforwardSupport

set_option autoImplicit false

namespace Submission.Obl.hs304_local_point_ball_models.NumericalBall

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_ball_dual_constant_envelope

noncomputable section

/-- A sheaf supported at a non-isolated point has no morphisms to a constant sheaf. -/
theorem lc_hom_eq_zero_of_point_support (X : TopCat.{0}) (z : X)
    (hz : ¬ IsOpen ({z} : Set X)) (F : RealSheaf X)
    (hF : ∀ y : X, y ≠ z → IsZero (sheafStalk X F y))
    (f : F ⟶ LC X) : f = 0 := by
  apply ObjectProperty.hom_ext
  ext U s
  apply LocallyConstant.ext
  intro x
  let q : LocallyConstant U.unop ℝ := (f.hom.app U) s
  have hq : ∀ y : U.unop, y.val ≠ z → q y = 0 := by
    intro y hy
    obtain ⟨V, hyV, hVU, h0⟩ :=
      exists_res_eq_zero_of_isZero_stalk F s y.val y.property (hF y.val hy)
    have hnat : (f.hom.app (op V)) (F.obj.map (homOfLE hVU).op s) =
        (LC X).obj.map (homOfLE hVU).op ((f.hom.app U) s) := by
      exact congrArg (fun g => g s) (f.hom.naturality (homOfLE hVU).op)
    rw [h0, map_zero] at hnat
    have heval := congrArg (fun g : (LC X).obj.obj (op V) => toLC g ⟨y.val, hyV⟩) hnat
    exact heval.symm
  change q x = 0
  by_contra hx
  have hxz : x.val = z := by
    by_contra hne
    exact hx (hq x hne)
  let S : Set U.unop := {y | q y ≠ 0}
  have hS : IsOpen S := q.isLocallyConstant {a : ℝ | a ≠ 0}
  have himage : IsOpen (Subtype.val '' S : Set X) :=
    U.unop.isOpen.isOpenMap_subtype_val S hS
  apply hz
  have heq : (Subtype.val '' S : Set X) = {z} := by
    apply Set.Subset.antisymm
    · rintro y ⟨w, hw, rfl⟩
      apply Set.mem_singleton_iff.mpr
      by_contra hne
      exact hw (hq w hne)
    · intro y hy
      have hyz : y = z := hy
      exact ⟨x, hx, hxz.trans hyz.symm⟩
  rwa [← heq]

local instance degreeZeroDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- Degree-zero point-supported maps to the real constant sheaf vanish at a non-isolated point. -/
theorem point_push_hom_eq_zero (X : TopCat.{0}) [T2Space X] (z : X)
    (hz : ¬ IsOpen ({z} : Set X))
    (f : (TopCat.Sheaf.pushforward (ModuleCat ℝ)
      (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstant TestSpace.point.top) ⟶ realConstant X) : f = 0 := by
  let q : TestSpace.point.top ⟶ X :=
    TopCat.ofHom (ContinuousMap.const TestSpace.point.top z)
  have hr : Set.range q = {z} := by
    letI : Nonempty TestSpace.point.top := ⟨⟨0, rfl⟩⟩
    change Set.range (fun _ : TestSpace.point.top => z) = {z}
    exact Set.range_const
  apply (cancel_mono (realConstantLCIso X).hom).mp
  rw [zero_comp]
  apply lc_hom_eq_zero_of_point_support X z hz
  intro y hy
  apply Submission.Obl.hs304_open_core_image_duality.AmbientSupport.pushforward_stalk_isZero_of_not_mem_range q
  · rw [hr]
    exact isClosed_singleton
  · rwa [hr, Set.mem_singleton_iff]

/-- Morphisms in the derived category in degree zero reduce to actual sheaf morphisms. -/
theorem point_costalk_degree_zero (X : TopCat.{0}) [T2Space X] (z : X)
    (hz : ¬ IsOpen ({z} : Set X)) :
    Subsingleton ((derivedPush
      (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstantComplex TestSpace.point.top) ⟶ (realConstantComplex X)⟦(0 : ℤ)⟧) := by
  let G := (TopCat.Sheaf.pushforward (ModuleCat ℝ)
    (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
      (realConstant TestSpace.point.top)
  have H : Subsingleton (G ⟶ realConstant X) :=
    subsingleton_of_forall_eq 0 (point_push_hom_eq_zero X z hz)
  let e₁ := pointPushSingleIso X z
  let e₂ := (shiftFunctorZero (Ambient X) ℤ).app (realConstantComplex X)
  constructor
  intro f g
  apply (Iso.homCongr e₁ e₂).injective
  apply DerivedCategory.Plus.ι.map_injective
  have full : (DerivedCategory.singleFunctor (RealSheaf X) 0).Full := inferInstance
  obtain ⟨f', hf'⟩ := (DerivedCategory.singleFunctor (RealSheaf X) 0).map_surjective
    (DerivedCategory.Plus.ι.map ((Iso.homCongr e₁ e₂) f))
  obtain ⟨g', hg'⟩ := (DerivedCategory.singleFunctor (RealSheaf X) 0).map_surjective
    (DerivedCategory.Plus.ι.map ((Iso.homCongr e₁ e₂) g))
  rw [← hf', ← hg', H.elim f' g']

/-- A positive-dimensional closed ball has no isolated points, including on its boundary. -/
theorem closed_ball_not_isOpen_singleton (n : ℕ) (hn : n ≠ 0)
    (z : (TestSpace.closedBall n).top) :
    ¬ IsOpen ({z} : Set (TestSpace.closedBall n).top) := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let B : Set E := Metric.closedBall 0 1
    letI : ContractibleSpace B := Metric.contractibleSpace_closedBall (by norm_num)
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr
      (by norm_num)
    have hv0 : v ≠ 0 := by
      intro h
      simpa [h] using hv
    letI : Nontrivial B := ⟨⟨⟨v, Metric.sphere_subset_closedBall hv⟩,
      ⟨0, Metric.mem_closedBall_self (by norm_num)⟩,
      fun h => hv0 (congrArg Subtype.val h)⟩⟩
    letI : ConnectedSpace B := inferInstance
    letI : PerfectSpace B := inferInstance
    change ¬ IsOpen ({z} : Set B)
    exact @not_isOpen_singleton B _ z
      (perfectSpace_iff_forall_not_isolated.mp (inferInstance : PerfectSpace B) z)

/-- The degree-zero part of the costalk calculation in every positive dimension. -/
theorem closed_ball_costalk_degree_zero (n : ℕ) (hn : n ≠ 0)
    (z : (TestSpace.closedBall n).top) :
    Subsingleton ((derivedPush
      (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstantComplex TestSpace.point.top) ⟶
      (realConstantComplex (TestSpace.closedBall n).top)⟦(0 : ℤ)⟧) := by
  letI : T2Space (TestSpace.closedBall n).top := by
    change T2Space ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    infer_instance
  exact point_costalk_degree_zero _ z (closed_ball_not_isOpen_singleton n hn z)

end
end Submission.Obl.hs304_local_point_ball_models.NumericalBall
