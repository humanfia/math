-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/ConstantAcyclic/ZeroCocycles.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/ConstantAcyclic/ZeroCocycles.lean.
-- Adapted from this LOT tree, o201/session x0734, commit 2ffd69c,
-- Submission/Lib/HS304ConstantSheafAcyclic/ZeroCocycles.lean.
-- Accepted o167 helpers are imported rather than copied.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic.ResolutionAcyclic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic

open Submission.Obl.hs304_compact_source_bounded

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

variable {X : TopCat.{0}}

/-- The actual module of zero-cocycles over an open set. -/
def zeroCocycleModule (I : CochainComplex (RealSheaf X) ℤ) (U : Opens X) :
    Submodule ℝ ((I.X 0).obj.obj (op U)) where
  carrier := {s | IsCocycle I s}
  zero_mem' := by intro q; exact map_zero _
  add_mem' := by intro s t hs ht q; rw [map_add, hs q, ht q, add_zero]
  smul_mem' := by intro r s hs q; rw [map_smul, hs q, smul_zero]

variable (R : InjectiveResolution (realConstant X))

theorem constantResolutionAugmentation_mono : Mono (constantResolutionAugmentation R) := by
  have := resolutionAugmentation_mono R
  dsimp [constantResolutionAugmentation]
  infer_instance

theorem constantResolutionAugmentation_app_injective (U : Opens X) :
    Function.Injective ((constantResolutionAugmentation R).hom.app (op U)) := by
  have := constantResolutionAugmentation_mono R
  have : Mono (constantResolutionAugmentation R).hom :=
    inferInstanceAs (Mono ((TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X).map
      (constantResolutionAugmentation R)))
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

/-- Scalar constants, considered as zero-cocycles in the literal resolution. -/
def constantZeroCocycleMap (U : Opens X) :
    ℝ →ₗ[ℝ] zeroCocycleModule R.cochainComplex U where
  toFun c := ⟨constantSection (constantResolutionAugmentation R) U c,
    constantSection_cocycle (constantResolutionAugmentation R)
      (constantResolutionAugmentation_comp_d R) U c⟩
  map_add' c d := by
    apply Subtype.ext
    change (constantResolutionAugmentation R).hom.app (op U)
      ((LocallyConstant.constₗ ℝ) (c + d)) = _
    rw [map_add, map_add]
    rfl
  map_smul' c d := by
    apply Subtype.ext
    change (constantResolutionAugmentation R).hom.app (op U)
      ((LocallyConstant.constₗ ℝ) (c • d)) = _
    rw [map_smul, map_smul]
    rfl

theorem constantZeroCocycleMap_bijective (U : Opens X) [PreconnectedSpace U] (u : U) :
    Function.Bijective (constantZeroCocycleMap R U) := by
  constructor
  · intro c d h
    have hc := constantResolutionAugmentation_app_injective R U
      (congrArg Subtype.val h)
    exact congrArg (fun f : LocallyConstant U ℝ => f u) hc
  · intro s
    obtain ⟨f, hf⟩ := constantResolution_zeroCocycle_lift R U s.val s.property
    refine ⟨f u, Subtype.ext ?_⟩
    change (constantResolutionAugmentation R).hom.app (op U)
      (LocallyConstant.const U (f u)) = s.val
    rw [← hf]
    congr 1
    apply LocallyConstant.ext
    intro v
    exact f.apply_eq_of_preconnectedSpace u v

/-- On a pointed preconnected open, zero-cocycles in an actual constant
resolution are canonically a real line after choosing the point. -/
def zeroCocycleScalarEquiv (U : Opens X) [PreconnectedSpace U] (u : U) :
    zeroCocycleModule R.cochainComplex U ≃ₗ[ℝ] ℝ :=
  (LinearEquiv.ofBijective (constantZeroCocycleMap R U)
    (constantZeroCocycleMap_bijective R U u)).symm

theorem zeroCocycle_restrict_injective (U V : Opens X) (h : V ≤ U)
    [PreconnectedSpace U] (v : V)
    (s : (R.cochainComplex.X 0).obj.obj (op U))
    (hs : IsCocycle R.cochainComplex s)
    (hz : (R.cochainComplex.X 0).obj.map (homOfLE h).op s = 0) : s = 0 := by
  obtain ⟨c, hc⟩ := (constantZeroCocycleMap_bijective R U ⟨v.val, h v.property⟩).2 ⟨s, hs⟩
  have heq : constantSection (constantResolutionAugmentation R) U c = s :=
    congrArg Subtype.val hc
  rw [← heq, constantSection_res] at hz
  have hcz : LocallyConstant.const V c = 0 :=
    constantResolutionAugmentation_app_injective R V (hz.trans (map_zero _).symm)
  have hc0 : c = 0 := congrArg (fun f : LocallyConstant V ℝ => f v) hcz
  rw [← heq, hc0]
  change (constantResolutionAugmentation R).hom.app (op U) 0 = 0
  exact map_zero ((constantResolutionAugmentation R).hom.app (op U)).hom

theorem zeroCocycle_restrict_surjective (U V : Opens X) (h : V ≤ U)
    [PreconnectedSpace V] (v : V)
    (s : (R.cochainComplex.X 0).obj.obj (op V))
    (hs : IsCocycle R.cochainComplex s) :
    ∃ t : (R.cochainComplex.X 0).obj.obj (op U), IsCocycle R.cochainComplex t ∧
      (R.cochainComplex.X 0).obj.map (homOfLE h).op t = s := by
  obtain ⟨c, hc⟩ := (constantZeroCocycleMap_bijective R V v).2 ⟨s, hs⟩
  exact ⟨(constantZeroCocycleMap R U c).val, (constantZeroCocycleMap R U c).property,
    (constantSection_res (constantResolutionAugmentation R) h c).trans
      (congrArg Subtype.val hc)⟩

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic
