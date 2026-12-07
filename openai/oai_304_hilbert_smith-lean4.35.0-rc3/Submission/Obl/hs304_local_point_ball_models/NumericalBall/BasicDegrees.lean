-- Adapted from this LOT tree, obligation o202, session x0838, commit 30efcdd305b0, Submission/Obl/hs304_closed_ball_costalk_vanishing/BasicDegrees.lean.
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_ball_dual_constant_envelope.BallDual
import Submission.Lib.HS304SheafCharacters.GodementInjectives

set_option autoImplicit false

namespace Submission.Obl.hs304_local_point_ball_models.NumericalBall

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance basicDegreesDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance basicDegreesPointT2 : T2Space TestSpace.point.top := by
  change T2Space ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance

local instance basicDegreesPointCompact : CompactSpace TestSpace.point.top := by
  change CompactSpace ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance

local instance basicDegreesPointSubsingleton : Subsingleton TestSpace.point.top := by
  change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance

local instance basicDegreesBallT2 (n : ℕ) : T2Space (TestSpace.closedBall n).top := by
  change T2Space ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  infer_instance

local instance basicDegreesPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).Additive where
  map_add := by intros; rfl

/-- The actual direct image of the point constant is concentrated in degree zero. -/
def pointPushSingleIso (X : TopCat.{0}) [T2Space X] (z : X) :
    (derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstantComplex TestSpace.point.top) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
        ((TopCat.Sheaf.pushforward (ModuleCat ℝ)
          (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
            (realConstant TestSpace.point.top)) := by
  let f : TestSpace.point.top ⟶ X :=
    TopCat.ofHom (ContinuousMap.const TestSpace.point.top z)
  have hf : IsClosedMap f := f.hom.continuous.isClosedMap
  have hinj : Function.Injective f := Function.injective_of_subsingleton f
  letI := Submission.Obl.hs304_ball_dual_constant_envelope.closed_injective_pushforward_exact
    f hf hinj
  exact Submission.Lib.HS304DerivedSheaves.exactDerivedSingleIso
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) f) 0 (realConstant TestSpace.point.top)

/-- Negative shifted morphisms between degree-zero sheaves vanish. -/
theorem negative_single_hom (X : TopCat.{0}) (F G : RealSheaf X)
    (t : ℤ) (ht : t < 0) :
    Subsingleton ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj F ⟶
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj G)⟦t⟧) := by
  have : DerivedCategory.Plus.TStructure.t.IsGE
      (((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj G)⟦t⟧) (-t) :=
    DerivedCategory.Plus.TStructure.t.isGE_shift _ 0 t (-t) (by omega)
  exact subsingleton_of_forall_eq 0 (fun f =>
    DerivedCategory.Plus.TStructure.t.zero f 0 (-t) (by omega))

/-- The negative-degree part of the closed-ball costalk calculation. -/
theorem closed_ball_costalk_negative (n : ℕ) (z : (TestSpace.closedBall n).top)
    (t : ℤ) (ht : t < 0) :
    Subsingleton ((derivedPush
      (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstantComplex TestSpace.point.top) ⟶
      (realConstantComplex (TestSpace.closedBall n).top)⟦t⟧) := by
  let e := pointPushSingleIso (TestSpace.closedBall n).top z
  have H := negative_single_hom (TestSpace.closedBall n).top
    ((TopCat.Sheaf.pushforward (ModuleCat ℝ)
      (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstant TestSpace.point.top))
    (realConstant (TestSpace.closedBall n).top) t ht
  constructor
  intro f g
  apply (cancel_epi e.inv).mp
  exact H.elim _ _

/-- Every sheaf of real vector spaces on a nonempty subsingleton space is injective. -/
theorem injective_on_subsingleton (X : TopCat.{0}) [Subsingleton X]
    (x : X) (F : RealSheaf X) : Injective F := by
  classical
  let adj := stalkSkyscraperSheafAdjunction (C := ModuleCat ℝ) x
  let u := adj.unit.app F
  have hu : IsIso u := by
    have h : ∀ y : X, IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) y).map u.hom) := by
      intro y
      have hy : y = x := Subsingleton.elim _ _
      subst y
      have hc : IsIso (adj.counit.app
          ((TopCat.Sheaf.forget (ModuleCat ℝ) X ⋙
            TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).obj F)) := by
        change IsIso (skyscraperPresheafStalkOfSpecializes x _ specializes_rfl).hom
        infer_instance
      have hcomp : IsIso
          ((TopCat.Sheaf.forget (ModuleCat ℝ) X ⋙
            TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).map u ≫
              adj.counit.app _) := by
        rw [show (TopCat.Sheaf.forget (ModuleCat ℝ) X ⋙
            TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).map u ≫
              adj.counit.app _ = 𝟙 _ from adj.left_triangle_components F]
        infer_instance
      letI := hc
      let S := TopCat.Sheaf.forget (ModuleCat ℝ) X ⋙
        TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x
      let v := adj.counit.app (S.obj F)
      haveI : IsIso v := hc
      have heq : S.map u = inv v := by
        apply (cancel_mono v).mp
        rw [IsIso.inv_hom_id]
        exact adj.left_triangle_components F
      change IsIso (S.map u)
      rw [heq]
      infer_instance
    exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso u
  exact Injective.of_iso (asIso u).symm
    (Submission.Lib.HS304SheafCharacters.skyscraperSheaf_injective x _)

/-- A degree-zero injective target has no positive shifted morphisms from a sheaf. -/
theorem positive_single_hom_of_injective (X : TopCat.{0}) (F G : RealSheaf X)
    [Injective G] (t : ℤ) (ht : 0 < t) :
    Subsingleton ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj F ⟶
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj G)⟦t⟧) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (le_of_lt ht)
  subst t
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  letI : HasExt (RealSheaf X) := hasExt_of_hasDerivedCategory (RealSheaf X)
  letI := Abelian.Ext.subsingleton_of_injective F G k
  have H : Subsingleton ((DerivedCategory.singleFunctor (RealSheaf X) 0).obj F ⟶
      ((DerivedCategory.singleFunctor (RealSheaf X) 0).obj G)⟦((k + 1 : ℕ) : ℤ)⟧) :=
    (Abelian.Ext.homEquiv (X := F) (Y := G) (n := k + 1)).symm.injective.subsingleton
  let e := (DerivedCategory.Plus.ι.commShiftIso ((k + 1 : ℕ) : ℤ)).app
    ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj G)
  constructor
  intro f g
  apply DerivedCategory.Plus.ι.map_injective
  apply (Iso.homCongr
    ((DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) 0).app F)
    (e ≪≫ (shiftFunctor _ ((k + 1 : ℕ) : ℤ)).mapIso
      ((DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) 0).app G))).injective
  exact H.elim _ _

local instance basicDegreesZeroBallSubsingleton : Subsingleton (TestSpace.closedBall 0).top := by
  change Subsingleton ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1)
  infer_instance

/-- The zero-dimensional ball has vanishing costalks in every degree except zero. -/
theorem zero_ball_costalk (z : (TestSpace.closedBall 0).top) (t : ℤ) (ht : t ≠ 0) :
    Subsingleton ((derivedPush
      (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstantComplex TestSpace.point.top) ⟶
      (realConstantComplex (TestSpace.closedBall 0).top)⟦t⟧) := by
  rcases lt_or_gt_of_ne ht with h | h
  · exact closed_ball_costalk_negative 0 z t h
  · letI := injective_on_subsingleton (TestSpace.closedBall 0).top z
      (realConstant (TestSpace.closedBall 0).top)
    have H := positive_single_hom_of_injective (TestSpace.closedBall 0).top
      ((TopCat.Sheaf.pushforward (ModuleCat ℝ)
        (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
          (realConstant TestSpace.point.top))
      (realConstant (TestSpace.closedBall 0).top) t h
    let e := pointPushSingleIso (TestSpace.closedBall 0).top z
    constructor
    intro f g
    apply (cancel_epi e.inv).mp
    exact H.elim _ _

end
end Submission.Obl.hs304_local_point_ball_models.NumericalBall
