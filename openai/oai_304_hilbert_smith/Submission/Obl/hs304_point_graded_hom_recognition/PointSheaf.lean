import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_verdier_sphere_line.ConstantSheaf
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.PointStalks
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.PointPush

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_point_graded_hom_recognition

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_verdier_sphere_line
open Submission.Obl.hs304_open_core_image_duality.AmbientSupport
open Submission.Lib.HS304SheafCharacters

noncomputable section

local instance (X : TopCat.{0}) : Linear ℝ (RealSheaf X) := realSheafLinear X

/-- The actual Hom module out of the constant line is the module of global sections. -/
def constantHomSectionsLinearEquiv (X : TopCat.{0}) (F : RealSheaf X) :
    (realConstant X ⟶ F) ≃ₗ[ℝ] F.obj.obj (op ⊤) where
  toEquiv := (Iso.homCongr (realConstantIsoLC X) (Iso.refl F)).trans
    (Equiv.ofBijective evalOne ⟨fun _ _ h => evalOne_injective h, evalOne_surjective F⟩)
  map_add' f g := by
    change evalOne ((realConstantIsoLC X).inv ≫ (f + g)) = _
    rw [Preadditive.comp_add]
    rfl
  map_smul' r f := by
    change evalOne ((realConstantIsoLC X).inv ≫ (r • f)) = _
    rw [Linear.comp_smul, evalOne_smul]
    rfl

/-- On a one-point space, vanishing maps from the constant line force a sheaf to vanish. -/
theorem point_constant_generator (X : TopCat.{0}) [Subsingleton X]
    (F : RealSheaf X) (h : ∀ a : realConstant X ⟶ F, a = 0) : IsZero F := by
  have hz : IsZero (F.obj.obj (op ⊤)) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    constructor
    intro s t
    let e := constantHomSectionsLinearEquiv X F
    apply e.symm.injective
    exact (h _).trans (h _).symm
  rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  intro x
  exact hz.of_iso (subsingletonGlobalSectionsStalkIso F.obj x).symm

/-- The constant line on a one-point space is projective. -/
theorem point_constant_projective (X : TopCat.{0}) [Subsingleton X] (x : X) :
    Projective (realConstant X) := by
  let G := moduleSheafGlobalSections (K := ℝ) X
  let : PreservesColimitsOfSize.{0, 0} G := subsingletonGlobalSections_preservesColimits x
  let : G.PreservesEpimorphisms := inferInstance
  let : ((sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj (op ⊤)).PreservesEpimorphisms := by
    change G.PreservesEpimorphisms
    infer_instance
  let adj := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)
    (isTerminalTop (α := Opens X))
  exact adj.map_projective (ModuleCat.of ℝ ℝ) inferInstance


/-- A sheaf on a nonempty one-point space is the constant real line when its
Hom module from that line is a real line. -/
theorem point_sheaf_iso_of_hom_line (X : TopCat.{0}) [Subsingleton X] (x : X)
    (F : RealSheaf X) (h : Nonempty ((realConstant X ⟶ F) ≃ₗ[ℝ] ℝ)) :
    Nonempty (F ≅ realConstant X) := by
  obtain ⟨e⟩ := h
  let a : F.obj.obj (op ⊤) ≃ₗ[ℝ] ℝ :=
    (constantHomSectionsLinearEquiv X F).symm.trans e
  let s := a.symm (1 : ℝ)
  let f : lcSheaf X ⟶ F := homOfSection F s
  let c := Submission.Obl.hs304_local_dual_stalk_costalk_zero.singletonLocallyConstantEquiv
    (⊤ : Opens X) ⟨x, trivial⟩
  have hf : f.hom.app (op ⊤) = (c.trans a.symm).toModuleIso.hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change LocallyConstant (⊤ : Opens X) ℝ at t
    have ht : t = t ⟨x, trivial⟩ • lcOne X := by
      apply LocallyConstant.ext
      intro y
      change t y = t ⟨x, trivial⟩ * 1
      rw [mul_one]
      exact congrArg t (Subsingleton.elim _ _)
    change (f.hom.app (op ⊤)).hom t = a.symm (c t)
    rw [ht, map_smul]
    change t ⟨x, trivial⟩ • evalOne f = _
    rw [evalOne_homOfSection]
    change t ⟨x, trivial⟩ • a.symm 1 = a.symm (c (t ⟨x, trivial⟩ • lcOne X))
    simpa [c, lcOne, Submission.Obl.hs304_local_dual_stalk_costalk_zero.singletonLocallyConstantEquiv]
      using (a.symm.map_smul (t ⟨x, trivial⟩) (1 : ℝ)).symm
  have : IsIso ((moduleSheafGlobalSections (K := ℝ) X).map f) := by
    change IsIso (f.hom.app (op ⊤))
    rw [hf]
    infer_instance
  have : ∀ y : X, IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) y).map f.hom) := by
    intro y
    exact (NatIso.isIso_map_iff (subsingletonGlobalSectionsStalkNatIso (K := ℝ) y) f).mp
      inferInstance
  have : IsIso f := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso f
  exact ⟨(asIso f).symm ≪≫ (realConstantIsoLC X).symm⟩

end
end Submission.Obl.hs304_point_graded_hom_recognition
