import Submission.Obl.hs304_point_graded_hom_recognition.ProjectiveDetection
import Submission.Obl.hs304_point_graded_hom_recognition.PointSheaf

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_point_graded_hom_recognition

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_local_dual_stalk_costalk_zero

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : Linear ℝ (RealSheaf X) := realSheafLinear X
local instance (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X

/-- Single-degree embeddings identify the actual real Hom modules. -/
def plusSingleHomLinearEquiv (X : TopCat.{0}) (q : ℤ) (F G : RealSheaf X) :
    (F ⟶ G) ≃ₗ[ℝ]
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj F ⟶
        (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj G) := by
  let S := DerivedCategory.singleFunctor (RealSheaf X) q
  let e₁ : (F ⟶ G) ≃ₗ[ℝ] (S.obj F ⟶ S.obj G) :=
    LinearEquiv.ofBijective (S.mapLinearMap ℝ) ⟨S.map_injective, S.map_surjective⟩
  let e₂ : ((DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj F ⟶
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj G) ≃ₗ[ℝ]
      (S.obj F ⟶ S.obj G) :=
    { toFun := fun f => f.hom
      invFun := fun f => ObjectProperty.homMk f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e₁.trans e₂.symm

/-- Projective generation and the canonical t-structure recognize a shifted point line. -/
theorem point_graded_recognition (X : TopCat.{0}) [Subsingleton X] (x : X)
    (B : Ambient X) (d : ℤ)
    (h : ∀ r : ℤ, r ≠ d → Subsingleton (realConstantComplex X ⟶ B⟦r⟧))
    (e : Nonempty ((realConstantComplex X ⟶ B⟦d⟧) ≃ₗ[ℝ] ℝ)) :
    Nonempty (B ≅ (realConstantComplex X)⟦-d⟧) := by
  let : Projective (realConstant X) := point_constant_projective X x
  have hz (q : ℤ) (hq : q ≠ d) :
      IsZero ((DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).obj B) := by
    apply point_constant_generator X
    apply plus_projective_to_homology_zero B q (realConstant X)
    let v : ((DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj
        (realConstant X) ⟶ B) ≃ (realConstantComplex X ⟶ B⟦q⟧) :=
      (Iso.homCongr (shiftedConstantSingleIso X q).symm (Iso.refl B)).trans
        ((shiftEquiv' (Ambient X) (-q) q (by omega)).toAdjunction.homEquiv _ _)
    exact ⟨fun f g => v.injective ((h q hq).elim _ _)⟩
  let : (DerivedCategory.Plus.ι.obj B).IsGE d := by
    rw [DerivedCategory.isGE_iff]
    intro q hq
    exact hz q (by omega)
  let : (DerivedCategory.Plus.ι.obj B).IsLE d := by
    rw [DerivedCategory.isLE_iff]
    intro q hq
    exact hz q (by omega)
  obtain ⟨F, ⟨u⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    (DerivedCategory.Plus.ι.obj B) d
  let v : B ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X) d).obj F :=
    DerivedCategory.Plus.ι.preimageIso u
  let w : B⟦d⟧ ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj F :=
    (shiftFunctor (Ambient X) d).mapIso v ≪≫
      ((DerivedCategory.Plus.singleFunctors (RealSheaf X)).shiftIso d 0 d (by omega)).app F
  obtain ⟨e⟩ := e
  let eF : (realConstant X ⟶ F) ≃ₗ[ℝ] ℝ :=
    (plusSingleHomLinearEquiv X 0 (realConstant X) F).trans
      ((Linear.homCongr ℝ (Iso.refl (realConstantComplex X)) w).symm.trans e)
  obtain ⟨z⟩ := point_sheaf_iso_of_hom_line X x F ⟨eF⟩
  exact ⟨v ≪≫ (DerivedCategory.Plus.singleFunctor (RealSheaf X) d).mapIso z ≪≫
    (shiftedConstantSingleIso X d).symm⟩

end
end Submission.Obl.hs304_point_graded_hom_recognition
