import Submission.Obl.hs304_sphere_unit_degree.FormIsometries
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304SemialgebraicWitt

noncomputable section

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [HasBinaryBiproducts C] {D : Duality C}

local instance formSumsDualAdditive : (categoricalDuality D).functor.Additive := D.additive

/-- A canonical actual sum form in the fixed sheaf/Witt presentation. -/
def orthogonalSumForm (A B : D.Form) : D.Form :=
  nativeForm (({ obj := A.obj, pairing := A.pairing, symmetric := A.symmetric } :
    (categoricalDuality D).Form).orthogonalSum
    { obj := B.obj, pairing := B.pairing, symmetric := B.symmetric })

theorem orthogonalSumForm_isSum (A B : D.Form) :
    A.IsOrthogonalSum B (orthogonalSumForm A B) := by
  refine ⟨Iso.refl _, ?_⟩
  change 𝟙 _ ≫ _ ≫ D.map (𝟙 _) = _
  rw [D.map_id, Category.id_comp, Category.comp_id]
  rfl

/-- An orthogonal decomposition is an actual isometry to the canonical
sum; it retains the specified form pairing. -/
def orthogonalSumFormIsometry {A B E : D.Form} (h : A.IsOrthogonalSum B E) :
    E.Isometry (orthogonalSumForm A B) := by
  exact { iso := h.choose, preserves := h.choose_spec }

/-- Two actual forms decomposing into the same two summands are isometric. -/
def isometryOfOrthogonalSums {A B E F : D.Form}
    (hE : A.IsOrthogonalSum B E) (hF : A.IsOrthogonalSum B F) : E.Isometry F :=
  formIsometryTrans (orthogonalSumFormIsometry hE)
    (formIsometrySymm (orthogonalSumFormIsometry hF))

/-- The biproduct of two isometries is an isometry of the actual sum forms. -/
def orthogonalSumMapIsometry {A B A' B' : D.Form}
    (a : A.Isometry A') (b : B.Isometry B') :
    (orthogonalSumForm A B).Isometry (orthogonalSumForm A' B') where
  iso := biprod.mapIso a.iso b.iso
  preserves := by
    dsimp +instances only [orthogonalSumForm, nativeForm, categoricalForm, categoricalDuality,
      Submission.Lib.HS304CategoricalForms.Duality.Form.orthogonalSum,
      Submission.Lib.HS304CategoricalForms.Duality.Form.orthogonalPairing]
    change biprod.map a.iso.hom b.iso.hom ≫
      (biprod.fst ≫ A'.pairing.hom ≫ D.map biprod.fst +
        biprod.snd ≫ B'.pairing.hom ≫ D.map biprod.snd) ≫
      D.map (biprod.map a.iso.hom b.iso.hom) =
      biprod.fst ≫ A.pairing.hom ≫ D.map biprod.fst +
        biprod.snd ≫ B.pairing.hom ≫ D.map biprod.snd
    rw [Preadditive.add_comp, Preadditive.comp_add]
    congr 1
    · simp only [Category.assoc, ← D.map_comp, biprod.map_fst, biprod.map_fst_assoc]
      rw [D.map_comp]
      simpa only [Category.assoc] using congrArg
        (fun z => biprod.fst ≫ z ≫ D.map biprod.fst) a.preserves
    · simp only [Category.assoc, ← D.map_comp, biprod.map_snd, biprod.map_snd_assoc]
      rw [D.map_comp]
      simpa only [Category.assoc] using congrArg
        (fun z => biprod.snd ≫ z ≫ D.map biprod.snd) b.preserves

end

end Submission.Obl.hs304_sphere_unit_degree
