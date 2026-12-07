-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/LineAtlas.lean. Original source credits are retained below.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.LineSheaf
import Mathlib.Geometry.RingedSpace.Stalks

/-!
# Scalar endomorphisms on a connected chart basis

A rank-one sheaf is locally constant if its restrictions to a basis of
preconnected charts have only scalar endomorphisms. On a simply connected
base this gives the actual constant sheaf.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304SheafCharacters

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct

noncomputable section

local instance lineAtlasLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) := realSheafLinear X

open Submission.Obl.hs304_regular_ball_middle_duality

theorem constant_top_germ_bijective (X : TopCat.{0}) [PreconnectedSpace X] (x : X) :
    Function.Bijective ((realConstant X).presheaf.germ ⊤ x (Set.mem_univ x)) := by
  have hu := constUnit_top_bijective x (ModuleCat.of ℝ ℝ)
  constructor
  · intro s t h
    obtain ⟨a, rfl⟩ := hu.2 s
    obtain ⟨b, rfl⟩ := hu.2 t
    have hab : constantGermLinearEquiv X x a = constantGermLinearEquiv X x b := h
    exact congrArg ((constUnit X (ModuleCat.of ℝ ℝ)).app (op ⊤))
      ((constantGermLinearEquiv X x).injective hab)
  · intro v
    obtain ⟨a, ha⟩ := (constantGermLinearEquiv X x).surjective v
    exact ⟨(constUnit X (ModuleCat.of ℝ ℝ)).app (op ⊤) a, ha⟩

theorem top_germ_bijective_of_constantIso {X : TopCat.{0}} [PreconnectedSpace X]
    {F : RealSheaf X} (e : F ≅ realConstant X) (x : X) :
    Function.Bijective (F.presheaf.germ ⊤ x (Set.mem_univ x)) := by
  haveI : IsIso ((realConstant X).presheaf.germ ⊤ x (Set.mem_univ x)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (constant_top_germ_bijective X x)
  haveI : IsIso (e.hom.hom.app (op ⊤)) := by
    change IsIso (((sheafToPresheaf _ _).mapIso e).hom.app (op ⊤))
    infer_instance
  haveI : IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map e.hom.hom) := by
    change IsIso (((sheafToPresheaf _ _ ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).mapIso e).hom)
    infer_instance
  haveI : IsIso (F.presheaf.germ ⊤ x (Set.mem_univ x) ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map e.hom.hom) := by
    rw [TopCat.Presheaf.stalkFunctor_map_germ]
    infer_instance
  haveI : IsIso (F.presheaf.germ ⊤ x (Set.mem_univ x)) :=
    IsIso.of_isIso_comp_right _
      ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map e.hom.hom)
  exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

theorem germ_bijective_of_open_constantIso {X Y : TopCat.{0}} [PreconnectedSpace Y]
    (i : Y ⟶ X) (hi : IsOpenEmbedding i) (F : RealSheaf X)
    (e : (hi.sheafPullback (ModuleCat.{0} ℝ)).obj F ≅ realConstant Y)
    (x : X) (hx : x ∈ hi.functor.obj ⊤) :
    Function.Bijective (F.presheaf.germ (hi.functor.obj ⊤) x hx) := by
  obtain ⟨y, _, rfl⟩ := hx
  have hy : i y ∈ hi.functor.obj ⊤ := ⟨y, Set.mem_univ y, rfl⟩
  let G := (hi.sheafPullback (ModuleCat.{0} ℝ)).obj F
  let E := (AlgebraicGeometry.PresheafedSpace.mk X F.presheaf).restrictStalkIso hi y
  haveI : IsIso (G.presheaf.germ ⊤ y (Set.mem_univ y)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (top_germ_bijective_of_constantIso e y)
  have h : F.presheaf.germ (hi.functor.obj ⊤) (i y) hy =
      G.presheaf.germ ⊤ y (Set.mem_univ y) ≫ E.hom :=
    (AlgebraicGeometry.PresheafedSpace.restrictStalkIso_hom_eq_germ
      (AlgebraicGeometry.PresheafedSpace.mk X F.presheaf) hi ⊤ y (Set.mem_univ y)).symm
  haveI : IsIso (F.presheaf.germ (hi.functor.obj ⊤) (i y) hy) := by
    rw [h]
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

/-- Scalar rigidity on arbitrarily small preconnected open charts supplies
the local unique extension condition, without assuming local constancy. -/
theorem local_germ_bijective_of_scalar_chart_basis {X : TopCat.{0}} (F : RealSheaf X)
    (hl : ∀ x, Nonempty ((scalarStalk X x).obj F ≃ₗ[ℝ] ℝ))
    (hbasis : ∀ (x : X) (N : Opens X), x ∈ N →
      ∃ (Y : TopCat.{0}) (i : Y ⟶ X) (hi : IsOpenEmbedding i),
        PreconnectedSpace Y ∧ x ∈ hi.functor.obj ⊤ ∧ hi.functor.obj ⊤ ≤ N ∧
        ∀ e : (hi.sheafPullback (ModuleCat.{0} ℝ)).obj F ⟶
          (hi.sheafPullback (ModuleCat.{0} ℝ)).obj F,
          ∃ r : ℝ, e = r • 𝟙 ((hi.sheafPullback (ModuleCat.{0} ℝ)).obj F)) :
    ∀ x, ∃ (U : Opens X), x ∈ U ∧
      ∀ y (hy : y ∈ U), Function.Bijective (F.presheaf.germ U y hy) := by
  classical
  intro x
  let E := Classical.choice (hl x)
  let v := E.symm 1
  have hv : v ≠ 0 := by
    intro h
    have h' := congrArg E h
    change E (E.symm (1 : ℝ)) = E 0 at h'
    rw [E.apply_symm_apply, E.map_zero] at h'
    exact one_ne_zero h'
  obtain ⟨N, hxN, s, hs⟩ := F.presheaf.exists_germ_eq v
  obtain ⟨Y, i, hi, hY, hxU, hUN, hEnd⟩ := hbasis x N hxN
  letI : PreconnectedSpace Y := hY
  let U := hi.functor.obj ⊤
  let G := (hi.sheafPullback (ModuleCat.{0} ℝ)).obj F
  let t : G.obj.obj (op ⊤) := F.obj.map (homOfLE hUN).op s
  have ht : t ≠ 0 := by
    intro ht
    have ht' : F.obj.map (homOfLE hUN).op s = 0 := ht
    have h0 := congrArg (F.presheaf.germ U x hxU) ht'
    rw [F.presheaf.germ_res_apply, map_zero] at h0
    exact hv (hs ▸ h0)
  have hG : ∀ y, Nonempty ((scalarStalk Y y).obj G ≃ₗ[ℝ] ℝ) := by
    intro y
    let e := (AlgebraicGeometry.PresheafedSpace.mk X F.presheaf).restrictStalkIso hi y
    exact ⟨e.toLinearEquiv.trans (Classical.choice (hl (i y)))⟩
  obtain ⟨e⟩ := constantIso_of_nonzero_section t ht hG hEnd
  exact ⟨U, hxU, germ_bijective_of_open_constantIso i hi F e⟩

/-- A real line sheaf rigid on a connected chart basis and on the whole
simply connected space is canonically of constant isomorphism type. -/
theorem constantIso_of_scalar_chart_basis {X : TopCat.{0}} (F : RealSheaf X)
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hl : ∀ x, Nonempty ((scalarStalk X x).obj F ≃ₗ[ℝ] ℝ))
    (hEnd : ∀ e : F ⟶ F, ∃ r : ℝ, e = r • 𝟙 F)
    (hbasis : ∀ (x : X) (N : Opens X), x ∈ N →
      ∃ (Y : TopCat.{0}) (i : Y ⟶ X) (hi : IsOpenEmbedding i),
        PreconnectedSpace Y ∧ x ∈ hi.functor.obj ⊤ ∧ hi.functor.obj ⊤ ≤ N ∧
        ∀ e : (hi.sheafPullback (ModuleCat.{0} ℝ)).obj F ⟶
          (hi.sheafPullback (ModuleCat.{0} ℝ)).obj F,
          ∃ r : ℝ, e = r • 𝟙 ((hi.sheafPullback (ModuleCat.{0} ℝ)).obj F))
    (x : X) : Nonempty (F ≅ realConstant X) :=
  constantIso_of_local_germ_bijective (local_germ_bijective_of_scalar_chart_basis F hl hbasis)
    hl hEnd x

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct
