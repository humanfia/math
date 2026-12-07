-- Source: internal o166 session x1210 (branch x0899), commit 2f3c282f.
import Submission.Lib.HS304CategoricalForms.CoproductOrthogonality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304CategoricalForms

noncomputable section

variable {C B : Type*} [Category* C] [Preadditive C] [Category* B] [Preadditive B]
    (D : Duality C) [D.functor.Additive] (A : D.Form) (F : C ⥤ B) [F.Additive]

/-- The resolvent calculation only needs the adjoint identity after
the specified additive evaluation functor. -/
theorem map_cross_zero_of_invertible_adjoint {X Y : C}
    (i : X ⟶ A.obj) (j : Y ⟶ A.obj) (u v : A.obj ⟶ A.obj)
    (hadj : F.map (u ≫ A.pairing.hom) = F.map (A.pairing.hom ≫ D.map v))
    (hi : i ≫ u = 0) (R : Y ≅ Y) (hj : j ≫ v = R.hom ≫ j) :
    F.map (i ≫ A.pairing.hom ≫ D.map j) = 0 := by
  apply (cancel_mono (F.map (D.map R.hom))).mp
  rw [zero_comp]
  calc
    _ = F.map (i ≫ A.pairing.hom) ≫ F.map (D.map (R.hom ≫ j)) := by
      simp only [F.map_comp, D.map_comp, Category.assoc]
    _ = F.map (i ≫ A.pairing.hom) ≫ F.map (D.map (j ≫ v)) := by rw [hj]
    _ = F.map i ≫ F.map (A.pairing.hom ≫ D.map v) ≫ F.map (D.map j) := by
      simp only [F.map_comp, D.map_comp, Category.assoc]
    _ = F.map i ≫ F.map (u ≫ A.pairing.hom) ≫ F.map (D.map j) := by rw [← hadj]
    _ = F.map ((i ≫ u) ≫ A.pairing.hom ≫ D.map j) := by
      simp only [F.map_comp, Category.assoc]
    _ = 0 := by simp only [hi, zero_comp, F.map_zero]

/-- Pairing preservation after evaluation identifies the evaluated adjoint
with the inverse of the original actual isomorphism. -/
theorem map_unitary_adjoint (T : A.obj ≅ A.obj)
    (hT : F.map (T.hom ≫ A.pairing.hom ≫ D.map T.hom) = F.map A.pairing.hom) :
    F.map (T.hom ≫ A.pairing.hom) = F.map (A.pairing.hom ≫ D.map T.inv) := by
  have hc : (T.hom ≫ A.pairing.hom ≫ D.map T.hom) ≫ D.map T.inv =
      T.hom ≫ A.pairing.hom := by
    simp only [Category.assoc, ← D.map_comp, Iso.inv_hom_id, D.map_id, Category.comp_id]
  have h := congrArg (fun z => z ≫ F.map (D.map T.inv)) hT
  simpa only [← F.map_comp, hc] using h

/-- Cohomological unitarity suffices for each single-character cross term. -/
theorem map_cross_zero_of_unitary_resolvent {X Y : C}
    (i : X ⟶ A.obj) (j : Y ⟶ A.obj) (T M : A.obj ≅ A.obj)
    (hT : F.map (T.hom ≫ A.pairing.hom ≫ D.map T.hom) = F.map A.pairing.hom)
    (hM : F.map (M.hom ≫ A.pairing.hom ≫ D.map M.hom) = F.map A.pairing.hom)
    (hi : i ≫ (T.hom - M.hom) = 0) (R : Y ≅ Y)
    (hj : j ≫ (T.inv - M.inv) = R.hom ≫ j) :
    F.map (i ≫ A.pairing.hom ≫ D.map j) = 0 := by
  have hT' := map_unitary_adjoint D A F T hT
  have hM' := map_unitary_adjoint D A F M hM
  apply map_cross_zero_of_invertible_adjoint D A F i j
    (T.hom - M.hom) (T.inv - M.inv) ?_ hi R hj
  simpa only [Preadditive.sub_comp, Duality.Form.map_sub,
    Preadditive.comp_sub, F.map_sub] using congrArg₂ (fun a b => a - b) hT' hM'

/-- Evaluation of the actual cofan suffices to assemble its cross terms.
Preservation of an infinite coproduct is explicit in the hypothesis. -/
theorem map_cross_zero_of_coproduct {ι : Type*} {E : ι → C} (c : Cofan E)
    (hc : IsColimit (F.mapCocone c)) (i : c.pt ⟶ A.obj) {Y : C} (j : Y ⟶ A.obj)
    (h : ∀ a : ι, F.map ((c.inj a ≫ i) ≫ A.pairing.hom ≫ D.map j) = 0) :
    F.map (i ≫ A.pairing.hom ≫ D.map j) = 0 := by
  apply hc.hom_ext
  rintro ⟨a⟩
  change F.map (c.inj a) ≫ F.map (i ≫ A.pairing.hom ≫ D.map j) = F.map (c.inj a) ≫ 0
  rw [comp_zero, ← F.map_comp]
  simpa only [Category.assoc] using h a

/-- The entire character cross term vanishes after evaluation when the
literal generator is unitary there and the evaluated cofan is a coproduct. -/
theorem map_cross_zero_of_unitary_coproduct {ι : Type*} {E : ι → C}
    (c : Cofan E) (hc : IsColimit (F.mapCocone c)) (i : c.pt ⟶ A.obj)
    {Y : C} (j : Y ⟶ A.obj) (T : A.obj ≅ A.obj) (M : ι → (A.obj ≅ A.obj))
    (hT : F.map (T.hom ≫ A.pairing.hom ≫ D.map T.hom) = F.map A.pairing.hom)
    (hM : ∀ a, F.map ((M a).hom ≫ A.pairing.hom ≫ D.map (M a).hom) = F.map A.pairing.hom)
    (hi : ∀ a, (c.inj a ≫ i) ≫ (T.hom - (M a).hom) = 0)
    (R : ι → (Y ≅ Y))
    (hj : ∀ a, j ≫ (T.inv - (M a).inv) = (R a).hom ≫ j) :
    F.map (i ≫ A.pairing.hom ≫ D.map j) = 0 :=
  map_cross_zero_of_coproduct D A F c hc i j (fun a =>
    map_cross_zero_of_unitary_resolvent D A F (c.inj a ≫ i) j T (M a)
      hT (hM a) (hi a) (R a) (hj a))

end
end Submission.Obl.hs304_concrete_character_measures
