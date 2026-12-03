/-
Adapted from session x0733 of this LOT tree, obligation o204, commit 1692c15,
Submission/Obl/hs304_local_ball_dual_interior_constant/TwoPointCokernel.lean.
All accepted PointWitt, o172, o203 and library APIs remain imports. The
shared CylinderHemisphere import preserves the original LeanPool attribution.
-/
import Submission.Obl.hs304_ball_basis_compact_cohomology.SphereDiagonalCokernel
import Submission.Obl.hs304_semialgebraic_sphere_duality.ClosedCover
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.PointPush
import Submission.Lib.HS304PointWitt.PointSheaf

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304PointWitt.PointSheaf
open Submission.Obl.hs304_semialgebraic_sphere_duality

noncomputable section

/-- Values at the two points give all locally constant sections on a discrete
two-point space. -/
def twoPointLocallyConstantEquiv (X : Type*) [TopologicalSpace X] [DiscreteTopology X]
    (x₀ x₁ : X) (hne : x₀ ≠ x₁) (hcover : ∀ x : X, x = x₀ ∨ x = x₁) :
    LocallyConstant X ℝ ≃ₗ[ℝ] ℝ × ℝ := by
  classical
  exact {
    toFun := fun s => (s x₀, s x₁)
    invFun := fun r => ⟨fun x => if x = x₀ then r.1 else r.2,
      IsLocallyConstant.of_discrete _⟩
    left_inv := by
      intro s
      ext x
      rcases hcover x with rfl | rfl <;> simp [hne.symm]
    right_inv := by intro r; simp [hne.symm]
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

/-- The full and faithful top-section API on a one-point space lifts actual
module isomorphisms to sheaf isomorphisms. -/
def pointSheafIsoOfTop {Y : TopCat.{0}} [Subsingleton Y] (F G : RealSheaf Y)
    (e : F.obj.obj (op ⊤) ≅ G.obj.obj (op ⊤)) : F ≅ G where
  hom := homOfTop F G e.hom
  inv := homOfTop G F e.inv
  hom_inv_id := by
    apply hom_ext_top
    change (homOfTop F G e.hom).hom.app (op ⊤) ≫
      (homOfTop G F e.inv).hom.app (op ⊤) = 𝟙 _
    rw [homOfTop_app_top, homOfTop_app_top]
    exact e.hom_inv_id
  inv_hom_id := by
    apply hom_ext_top
    change (homOfTop G F e.inv).hom.app (op ⊤) ≫
      (homOfTop F G e.hom).hom.app (op ⊤) = 𝟙 _
    rw [homOfTop_app_top, homOfTop_app_top]
    exact e.inv_hom_id

theorem pointSheafIsoOfTop_hom_app_top {Y : TopCat.{0}} [Subsingleton Y]
    (F G : RealSheaf Y) (e : F.obj.obj (op ⊤) ≅ G.obj.obj (op ⊤)) :
    (pointSheafIsoOfTop F G e).hom.hom.app (op ⊤) = e.hom :=
  homOfTop_app_top F G e.hom

/-- A coefficient map with diagonal coordinates on the two-point global
section module has the required one-copy cokernel as an actual sheaf. -/
def pointCokernelIsoOfDiagonalCoordinates {Y : TopCat.{0}} [Subsingleton Y]
    (F G : RealSheaf Y) (eF : F.obj.obj (op ⊤) ≃ₗ[ℝ] ℝ)
    (eG : G.obj.obj (op ⊤) ≃ₗ[ℝ] ℝ × ℝ) (u : F ⟶ G)
    (hu : ∀ s : F.obj.obj (op ⊤), eG (u.hom.app (op ⊤) s) = (eF s, eF s)) :
    cokernel u ≅ F := by
  let diag : F ⟶ F ⊞ F := biprod.lift (𝟙 F) (𝟙 F)
  let eB := (sheafBiprodSectionsEquiv F F (op ⊤)).trans
    (LinearEquiv.prodCongr eF eF)
  let e := pointSheafIsoOfTop G (F ⊞ F) (eG.trans eB.symm).toModuleIso
  have hd (s : F.obj.obj (op ⊤)) :
      eB (diag.hom.app (op ⊤) s) = (eF s, eF s) := by
    have hf := congrArg (fun m : F ⟶ F => m.hom.app (op ⊤) s)
      (biprod.lift_fst (𝟙 F) (𝟙 F))
    have hg := congrArg (fun m : F ⟶ F => m.hom.app (op ⊤) s)
      (biprod.lift_snd (𝟙 F) (𝟙 F))
    change (biprod.fst : F ⊞ F ⟶ F).hom.app (op ⊤)
      (diag.hom.app (op ⊤) s) = s at hf
    change (biprod.snd : F ⊞ F ⟶ F).hom.app (op ⊤)
      (diag.hom.app (op ⊤) s) = s at hg
    change (eF ((biprod.fst : F ⊞ F ⟶ F).hom.app (op ⊤)
      (diag.hom.app (op ⊤) s)), eF ((biprod.snd : F ⊞ F ⟶ F).hom.app (op ⊤)
      (diag.hom.app (op ⊤) s))) = _
    rw [hf, hg]
  have he : u ≫ e.hom = diag := by
    apply hom_ext_top
    change u.hom.app (op ⊤) ≫
      (pointSheafIsoOfTop G (F ⊞ F) (eG.trans eB.symm).toModuleIso).hom.hom.app (op ⊤) = _
    rw [pointSheafIsoOfTop_hom_app_top]
    ext s
    apply eB.injective
    change eB (eB.symm (eG (u.hom.app (op ⊤) s))) = eB (diag.hom.app (op ⊤) s)
    rw [eB.apply_symm_apply, hu, hd]
  exact cokernel.mapIso u diag (Iso.refl F) e (by simpa using he) ≪≫ diagonalCokernelIso F

/-- The actual coefficient-one map from a point to the direct image of a
discrete two-point space has one actual constant sheaf as its cokernel. The
formula hypothesis permits any definitionally concrete coefficient model. -/
def twoPointLocallyConstantCokernelIso {X Y : TopCat.{0}} [DiscreteTopology X]
    [Subsingleton Y] (f : X ⟶ Y) (x₀ x₁ : X) (hne : x₀ ≠ x₁)
    (hcover : ∀ x : X, x = x₀ ∨ x = x₁)
    (u : LC Y ⟶ (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).obj (LC X))
    (hu : ∀ (s : LocallyConstant (⊤ : Opens Y) ℝ) (x : X),
      (show LocallyConstant ((Opens.map f).obj ⊤) ℝ from u.hom.app (op ⊤) s)
        ⟨x, trivial⟩ = s ⟨f x, trivial⟩) :
    cokernel u ≅ realConstant Y := by
  let V := (Opens.map f).obj (⊤ : Opens Y)
  let v₀ : V := ⟨x₀, trivial⟩
  let v₁ : V := ⟨x₁, trivial⟩
  have hvne : v₀ ≠ v₁ := fun h => hne (congrArg Subtype.val h)
  have hvc : ∀ v : V, v = v₀ ∨ v = v₁ := by
    intro v
    exact (hcover v.1).imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
  let eF := Submission.Obl.hs304_local_dual_stalk_costalk_zero.singletonLocallyConstantEquiv
    (⊤ : Opens Y) ⟨f x₀, trivial⟩
  let eG := twoPointLocallyConstantEquiv V v₀ v₁ hvne hvc
  have hc : ∀ s : (LC Y).obj.obj (op ⊤), eG (u.hom.app (op ⊤) s) = (eF s, eF s) := by
    intro s
    change LocallyConstant (⊤ : Opens Y) ℝ at s
    change ((show LocallyConstant V ℝ from u.hom.app (op ⊤) s) v₀,
      (show LocallyConstant V ℝ from u.hom.app (op ⊤) s) v₁) =
      (s ⟨f x₀, trivial⟩, s ⟨f x₀, trivial⟩)
    rw [hu s x₀, hu s x₁]
    exact Prod.ext rfl (congrArg s (Subtype.ext (Subsingleton.elim _ _)))
  exact pointCokernelIsoOfDiagonalCoordinates _ _ eF eG u hc ≪≫ (realConstantLCIso Y).symm

end
end Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation
