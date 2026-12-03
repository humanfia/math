import Submission.Obl.hs304_semialgebraic_sphere_duality.ClosedCover

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CoefficientSheaf
open Submission.Obl.hs304_semialgebraic_sphere_duality

noncomputable section

/-- The ordinary pullback-of-sections map in the locally constant model. -/
def lcPullbackMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    LC Y ⟶ (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).obj (LC X) where
  hom := {
    app U := ModuleCat.ofHom (LocallyConstant.comapₗ ℝ
      (show C(f ⁻¹' (U.unop : Set Y), U.unop) from
        ⟨fun x => ⟨f x.val, x.property⟩, by fun_prop⟩))
    naturality := by intro U V i; ext s; rfl }

/-- Restriction between the direct images of two sources over a common base. -/
def lcPushRestriction {X C D : TopCat.{0}} (i : D ⟶ C) (p : C ⟶ X) :
    locallyConstantPushforward ℝ ℝ p ⟶ locallyConstantPushforward ℝ ℝ (i ≫ p) :=
  (TopCat.Sheaf.pushforward (ModuleCat ℝ) p).map (lcPullbackMap i)

theorem lcPullbackMap_isIso_of_homeomorph {X Y : TopCat.{0}} (e : X ≃ₜ Y) :
    IsIso (lcPullbackMap (TopCat.isoOfHomeo e).hom) := by
  let a := locallyConstantPushIsoOfHomeomorph e (TopCat.isoOfHomeo e).hom (𝟙 Y)
    (fun _ => rfl)
  change IsIso a.inv
  infer_instance

theorem lcPushRestriction_homeomorph {X C D A B : TopCat.{0}}
    (e : C ≃ₜ A) (d : D ≃ₜ B) (i : D ⟶ C) (j : B ⟶ A)
    (p : C ⟶ X) (q : A ⟶ X) (he : ∀ c, q (e c) = p c)
    (hd : ∀ z, (j ≫ q) (d z) = (i ≫ p) z)
    (h : ∀ z, e (i z) = j (d z)) :
    lcPushRestriction i p ≫ (locallyConstantPushIsoOfHomeomorph d (i ≫ p) (j ≫ q) hd).hom =
      (locallyConstantPushIsoOfHomeomorph e p q he).hom ≫ lcPushRestriction j q := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  change LocallyConstant (p ⁻¹' (U.unop : Set X)) ℝ at s
  apply LocallyConstant.ext
  intro x
  change s ⟨i (d.symm x.val), _⟩ = s ⟨e.symm (j x.val), _⟩
  congr 1
  apply Subtype.ext
  apply e.injective
  rw [h, e.apply_symm_apply, d.apply_symm_apply]

/-- Any functor preserves the isomorphism property of these maps under a
homeomorphic change of both sources. -/
theorem lcPushRestriction_isIso_of_homeomorph {X C D A B : TopCat.{0}}
    (e : C ≃ₜ A) (d : D ≃ₜ B) (i : D ⟶ C) (j : B ⟶ A)
    (p : C ⟶ X) (q : A ⟶ X) (he : ∀ c, q (e c) = p c)
    (hd : ∀ z, (j ≫ q) (d z) = (i ≫ p) z)
    (h : ∀ z, e (i z) = j (d z))
    {E : Type*} [Category* E] (F : RealSheaf X ⥤ E)
    (hi : IsIso (F.map (lcPushRestriction i p))) :
    IsIso (F.map (lcPushRestriction j q)) := by
  let ea := locallyConstantPushIsoOfHomeomorph e p q he
  let eb := locallyConstantPushIsoOfHomeomorph d (i ≫ p) (j ≫ q) hd
  have hh : F.map (lcPushRestriction i p) ≫ F.map eb.hom =
      F.map ea.hom ≫ F.map (lcPushRestriction j q) := by
    simpa only [← Functor.map_comp] using congrArg F.map
      (lcPushRestriction_homeomorph e d i j p q he hd h)
  haveI : IsIso (F.map (lcPushRestriction i p) ≫ F.map eb.hom) := by
    letI := hi
    infer_instance
  haveI : IsIso (F.map ea.hom ≫ F.map (lcPushRestriction j q)) := by
    rw [← hh]
    infer_instance
  exact IsIso.of_isIso_comp_left (F.map ea.hom) _

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
