-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/LineSheaf.lean. Original source credits are retained below.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.ScalarSheaf
import Submission.Obl.hs304_regular_ball_middle_duality.ConstantFull
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.EtaleSection

/-!
# Rank-one sheaves with scalar endomorphisms

Every nonzero map from the actual real constant sheaf to a sheaf with
one-dimensional stalks and scalar endomorphisms is an isomorphism.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304SheafCharacters

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct

noncomputable section

local instance lineSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) := realSheafLinear X

open Submission.Obl.hs304_regular_ball_middle_duality

def constantGermLinearMap (X : TopCat.{0}) (x : X) :
    ℝ →ₗ[ℝ] (scalarStalk X x).obj (realConstant X) :=
  ((realConstant X).presheaf.germ ⊤ x (Set.mem_univ x)).hom.comp
    ((constUnit X (ModuleCat.of ℝ ℝ)).app (op ⊤)).hom

def constantGermLinearEquiv (X : TopCat.{0}) (x : X) :
    ℝ ≃ₗ[ℝ] (scalarStalk X x).obj (realConstant X) := by
  apply LinearEquiv.ofBijective (constantGermLinearMap X x)
  constructor
  · intro a b hab
    apply sub_eq_zero.mp
    apply constUnit_germ_eq_zero (ModuleCat.of ℝ ℝ) (O := ⊤) x trivial (a - b)
    change constantGermLinearMap X x (a - b) = 0
    rw [map_sub, hab, sub_self]
  · intro v
    obtain ⟨U, hxU, s, rfl⟩ := (realConstant X).presheaf.exists_germ_eq v
    obtain ⟨V, hxV, iVU, r, hr⟩ :=
      constSheafify_locally (ModuleCat.of ℝ ℝ) s x hxU
    refine ⟨r, ?_⟩
    change (constSheafify X (ModuleCat.of ℝ ℝ)).germ ⊤ x (Set.mem_univ x)
        ((constUnit X (ModuleCat.of ℝ ℝ)).app (op ⊤) r) =
      (constSheafify X (ModuleCat.of ℝ ℝ)).germ U x hxU s
    rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE (le_top : V ≤ ⊤)) x hxV,
      constUnit_res, ← hr, TopCat.Presheaf.germ_res_apply]

def constantMapSection {X : TopCat.{0}} {F : RealSheaf X} (c : realConstant X ⟶ F) :
    F.obj.obj (op ⊤) :=
  c.hom.app (op ⊤) ((constUnit X (ModuleCat.of ℝ ℝ)).app (op ⊤) (1 : ℝ))

theorem constantMap_stalk_eq_zero_iff {X : TopCat.{0}} {F : RealSheaf X}
    (c : realConstant X ⟶ F) (x : X) :
    (scalarStalk X x).map c = 0 ↔
      F.presheaf.germ ⊤ x (Set.mem_univ x) (constantMapSection c) = 0 := by
  have hgen : (scalarStalk X x).map c (constantGermLinearEquiv X x 1) =
      F.presheaf.germ ⊤ x (Set.mem_univ x) (constantMapSection c) := by
    change (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map c.hom
      ((realConstant X).presheaf.germ ⊤ x (Set.mem_univ x)
        ((constUnit X (ModuleCat.of ℝ ℝ)).app (op ⊤) (1 : ℝ))) = _
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    rfl
  constructor
  · intro h
    rw [← hgen, h]
    rfl
  · intro h
    have h1 : (scalarStalk X x).map c (constantGermLinearEquiv X x 1) = 0 := hgen.trans h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change (scalarStalk X x).map c v = 0
    obtain ⟨r, rfl⟩ := (constantGermLinearEquiv X x).surjective v
    have hr : constantGermLinearEquiv X x r = r • constantGermLinearEquiv X x 1 := by
      simpa using (constantGermLinearEquiv X x).map_smul r (1 : ℝ)
    rw [hr, map_smul, h1, smul_zero]

theorem constantMap_nonzero_stalks_isClosed {X : TopCat.{0}} {F : RealSheaf X}
    (c : realConstant X ⟶ F) : IsClosed {x | (scalarStalk X x).map c ≠ 0} := by
  have hset : {x | (scalarStalk X x).map c ≠ 0} = sectionGermSupport F (constantMapSection c) := by
    ext x
    exact not_congr (constantMap_stalk_eq_zero_iff c x)
  rw [hset]
  exact sectionGermSupport_isClosed F _

theorem moduleMap_zero_or_isIso_of_lines {S T : ModuleCat.{0} ℝ}
    (f : S ⟶ T) (eS : S ≃ₗ[ℝ] ℝ) (eT : T ≃ₗ[ℝ] ℝ) : f = 0 ∨ IsIso f := by
  let m : ℝ →ₗ[ℝ] ℝ := eT.toLinearMap.comp (f.hom.comp eS.symm.toLinearMap)
  have hm (r : ℝ) : m r = r * m 1 := by simpa using m.map_smul r (1 : ℝ)
  by_cases h : m 1 = 0
  · left
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change f v = 0
    apply eT.injective
    obtain ⟨r, rfl⟩ := eS.symm.surjective v
    change m r = eT 0
    rw [map_zero, hm, h, mul_zero]
  · right
    haveI : IsIso (ModuleCat.ofHom m) := by
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      constructor
      · intro a b hab
        change m a = m b at hab
        rw [hm a, hm b] at hab
        exact mul_right_cancel₀ h hab
      · intro r
        refine ⟨r / m 1, ?_⟩
        change m (r / m 1) = r
        rw [hm (r / m 1), div_mul_cancel₀ _ h]
    have hf : f = eS.toModuleIso.hom ≫ ModuleCat.ofHom m ≫ eT.toModuleIso.inv := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      change f v = eT.symm (m (eS v))
      simp [m]
    rw [hf]
    infer_instance

/-- Scalar endomorphisms and one-dimensional stalks force every nonzero
constant-sheaf map to be an isomorphism. -/
theorem constantMap_isIso_of_scalar_line_stalks {X : TopCat.{0}} {F : RealSheaf X}
    (c : realConstant X ⟶ F) (hc : c ≠ 0)
    (hl : ∀ x, Nonempty ((scalarStalk X x).obj F ≃ₗ[ℝ] ℝ))
    (hEnd : ∀ e : F ⟶ F, ∃ r : ℝ, e = r • 𝟙 F) : IsIso c := by
  classical
  apply isIso_of_scalar_target_zero_or_iso c hc (constantMap_nonzero_stalks_isClosed c)
  · intro x
    exact moduleMap_zero_or_isIso_of_lines _ (constantGermLinearEquiv X x).symm
      (Classical.choice (hl x))
  · intro x hz
    let e := Classical.choice (hl x)
    have hzR : IsZero (ModuleCat.of ℝ ℝ) := hz.of_iso e.toModuleIso.symm
    haveI : Subsingleton ℝ := ModuleCat.subsingleton_of_isZero hzR
    exact one_ne_zero (Subsingleton.elim (1 : ℝ) 0)
  · exact hEnd

/-- A nonzero actual global section defines a nonzero map from the
canonical constant sheaf, by its constant-sheaf adjunction. -/
theorem nonzero_constant_map_of_section {X : TopCat.{0}} {F : RealSheaf X}
    (s : F.obj.obj (op ⊤)) (hs : s ≠ 0) : ∃ c : realConstant X ⟶ F, c ≠ 0 := by
  let G := (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj (op ⊤)
  letI : G.Additive := { map_add := by intros; rfl }
  let adj := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)
    (isTerminalTop (α := Opens X))
  let f : ModuleCat.of ℝ ℝ ⟶ G.obj F := ModuleCat.ofHom
    { toFun r := r • s
      map_add' r t := add_smul r t s
      map_smul' r t := mul_smul r t s }
  let c : realConstant X ⟶ F := (adj.homEquiv _ F).symm f
  refine ⟨c, ?_⟩
  intro hc
  have he : (adj.homEquiv _ F) c = f := (adj.homEquiv _ F).apply_symm_apply f
  rw [hc, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero] at he
  have hs0 := congrArg (fun a : ModuleCat.of ℝ ℝ ⟶ G.obj F => a 1) he.symm
  apply hs
  change (1 : ℝ) • s = 0 at hs0
  simpa only [one_smul] using hs0

theorem constantIso_of_nonzero_section {X : TopCat.{0}} {F : RealSheaf X}
    (s : F.obj.obj (op ⊤)) (hs : s ≠ 0)
    (hl : ∀ x, Nonempty ((scalarStalk X x).obj F ≃ₗ[ℝ] ℝ))
    (hEnd : ∀ e : F ⟶ F, ∃ r : ℝ, e = r • 𝟙 F) : Nonempty (F ≅ realConstant X) := by
  obtain ⟨c, hc⟩ := nonzero_constant_map_of_section s hs
  letI : IsIso c := constantMap_isIso_of_scalar_line_stalks c hc hl hEnd
  exact ⟨(asIso c).symm⟩

/-- A rank-one sheaf with scalar endomorphisms is globally constant as
soon as local unique extension of germs is available on a simply
connected base. -/
theorem constantIso_of_local_germ_bijective {X : TopCat.{0}} {F : RealSheaf X}
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hlocal : ∀ x, ∃ (U : Opens X), x ∈ U ∧
      ∀ y (hy : y ∈ U), Function.Bijective (F.presheaf.germ U y hy))
    (hl : ∀ x, Nonempty ((scalarStalk X x).obj F ≃ₗ[ℝ] ℝ))
    (hEnd : ∀ e : F ⟶ F, ∃ r : ℝ, e = r • 𝟙 F) (x : X) :
    Nonempty (F ≅ realConstant X) := by
  classical
  let e := Classical.choice (hl x)
  let v := e.symm 1
  have hv : v ≠ 0 := by
    intro hv
    have h := congrArg e hv
    change e (e.symm (1 : ℝ)) = e 0 at h
    rw [e.apply_symm_apply, e.map_zero] at h
    exact one_ne_zero h
  obtain ⟨s, hs⟩ := global_section_of_local_germ_bijective F hlocal x v
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hs
    exact hv hs.symm
  exact constantIso_of_nonzero_section s hs0 hl hEnd

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct
