import Submission.Obl.hs304_ball_basis_compact_cohomology.Basic
import Submission.Obl.hs304_ball_basis_compact_cohomology.PointSections
import Submission.Obl.hs304_semialgebraic_sphere_duality.ClosedCover

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_semialgebraic_sphere_duality

noncomputable section

local instance sphereQuotientPushAdditive {X Y : TopCat.{0}} (q : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) q).Additive where
  map_add := by intros; rfl

/-- For connected nonempty patches the restriction-difference quotient equals
the reduced coefficient quotient of their intersection. -/
def connectedPatchesDifferenceCokernelIso {X P : TopCat.{0}} [Subsingleton P]
    (q : X ⟶ P) (A B : Set X) (hA : A.Nonempty) (hB : B.Nonempty)
    [PreconnectedSpace A] [PreconnectedSpace B] :
    cokernel ((TopCat.Sheaf.pushforward (ModuleCat ℝ) q).map
      (closedCoverSheafComplex A B).g) ≅
    cokernel (locallyConstantDirectUnit (TopCat.ofHom
      ⟨fun x : ↥(A ∩ B) => q (x : X), q.hom.continuous.comp continuous_subtype_val⟩)) := by
  let F := TopCat.Sheaf.pushforward (ModuleCat ℝ) q
  let C := A ∩ B
  let S := closedCoverSheafComplex A B
  let uA := locallyConstantDirectUnit q ≫ F.map (ambientCoefficientRestriction A)
  let uB := locallyConstantDirectUnit q ≫ F.map (ambientCoefficientRestriction B)
  let uC := locallyConstantDirectUnit q ≫ F.map (ambientCoefficientRestriction C)
  letI : Nonempty A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  letI : Nonempty B := ⟨⟨hB.choose, hB.choose_spec⟩⟩
  haveI : IsIso uA := by
    dsimp [uA]
    rw [locallyConstantDirectUnit_restrict]
    exact locallyConstantDirectUnit_isIso _
  haveI : IsIso uB := by
    dsimp [uB]
    rw [locallyConstantDirectUnit_restrict]
    exact locallyConstantDirectUnit_isIso _
  have hAC : uA ≫ F.map (subsetCoefficientRestriction A C Set.inter_subset_left) = uC := by
    dsimp [uA, uC]
    rw [Category.assoc, ← Functor.map_comp, ambientCoefficientRestriction_comp]
  have hBC : uB ≫ F.map (subsetCoefficientRestriction B C Set.inter_subset_right) = uC := by
    dsimp [uB, uC]
    rw [Category.assoc, ← Functor.map_comp, ambientCoefficientRestriction_comp]
  let d : F.obj S.X₂ ⟶ LC P :=
    F.map biprod.fst ≫ inv uA - F.map biprod.snd ≫ inv uB
  have hd : (uA ≫ F.map (biprod.inl : subsetCoefficientSheaf A ⟶ S.X₂)) ≫ d = 𝟙 _ := by
    simp [d, Preadditive.comp_sub, ← Functor.map_comp_assoc]
  haveI : Epi d := epi_of_epi_fac hd
  have hA' : inv uA ≫ uC = F.map (subsetCoefficientRestriction A C Set.inter_subset_left) := by
    rw [← hAC, IsIso.inv_hom_id_assoc]
  have hB' : inv uB ≫ uC = F.map (subsetCoefficientRestriction B C Set.inter_subset_right) := by
    rw [← hBC, IsIso.inv_hom_id_assoc]
  have hfac : d ≫ uC = F.map S.g := by
    dsimp only [d]
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hA', hB']
    simp [S, closedCoverSheafComplex, C]
  exact cokernelIsoOfEq hfac.symm ≪≫ cokernelEpiComp d uC ≪≫
    cokernelIsoOfEq (locallyConstantDirectUnit_restrict q C)

/-- Homeomorphic sources identify the literal reduced ordinary coefficient
quotients, preserving their coefficient-one maps. -/
def pointCoefficientCokernelHomeomorphIso {X Y : TopCat.{0}} (e : X ≃ₜ Y) :
    cokernel (locallyConstantDirectUnit (toPoint X)) ≅
      cokernel (locallyConstantDirectUnit (toPoint Y)) := by
  let i := locallyConstantPushIsoOfHomeomorph e (toPoint X) (toPoint Y) (fun _ => rfl)
  exact cokernel.mapIso _ _ (Iso.refl _) i (by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    ext f x
    rfl)

end
end Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation
