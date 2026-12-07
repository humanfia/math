-- Adapted from: here:o165
-- Point-category development by x0613 and x0723 in this LOT tree.
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt
import Submission.Lib.HS304CategoricalForms.CoproductOrthogonality

/-!
# Actual forms on orthogonal summands

A self-adjoint split projector restricts a nonsingular symmetric pairing to
its actual retract object. Orthogonal biproduct decompositions therefore give
actual nonsingular forms on both summands, before passing to the Witt quotient.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304PointWitt

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304SemialgebraicWitt

universe v u
noncomputable section

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  (D : Duality C) (A : D.Form)

/-- Restrict a pairing to the image object of a split self-adjoint projector.
The inverse is also explicit and uses the given retraction. -/
def formOnRetract {L : C} (i : L ⟶ A.obj) (p : A.obj ⟶ L)
    (hip : i ≫ p = 𝟙 L)
    (hself : (p ≫ i) ≫ A.pairing.hom = A.pairing.hom ≫ D.map (p ≫ i)) :
    D.Form where
  obj := L
  pairing :=
    { hom := i ≫ A.pairing.hom ≫ D.map i
      inv := D.map p ≫ A.pairing.inv ≫ p
      hom_inv_id := by
        calc
          _ = (i ≫ (A.pairing.hom ≫ D.map (p ≫ i))) ≫ A.pairing.inv ≫ p := by
            simp only [D.map_comp, Category.assoc]
          _ = (i ≫ ((p ≫ i) ≫ A.pairing.hom)) ≫ A.pairing.inv ≫ p := by rw [hself]
          _ = 𝟙 L := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
            simp only [← Category.assoc, hip, Category.id_comp]
      inv_hom_id := by
        calc
          _ = (D.map p ≫ A.pairing.inv) ≫ ((p ≫ i) ≫ A.pairing.hom) ≫ D.map i := by
            simp only [Category.assoc]
          _ = (D.map p ≫ A.pairing.inv) ≫
              (A.pairing.hom ≫ D.map (p ≫ i)) ≫ D.map i := by rw [hself]
          _ = D.map p ≫ D.map (p ≫ i) ≫ D.map i := by
            simp only [Category.assoc, Iso.inv_hom_id_assoc]
          _ = D.map (i ≫ ((p ≫ i) ≫ p)) := by simp only [D.map_comp, Category.assoc]
          _ = 𝟙 _ := by simp only [← Category.assoc, hip, Category.id_comp, D.map_id] }
  symmetric := by
    have hn := D.bidual.hom.naturality i
    change i ≫ (D.eta A.obj).hom = (D.eta L).hom ≫ D.map (D.map i) at hn
    calc
      _ = i ≫ ((D.eta A.obj).hom ≫ D.map A.pairing.hom) ≫ D.map i := by
        rw [← A.symmetric]
      _ = (D.eta L).hom ≫ D.map (D.map i) ≫ D.map A.pairing.hom ≫ D.map i := by
        simpa only [Category.assoc] using congrArg (fun f => f ≫ D.map A.pairing.hom ≫ D.map i) hn
      _ = _ := by simp only [D.map_comp, Category.assoc]

variable [HasBinaryBiproducts C]

/-- Vanishing of one cross block in a biproduct decomposition yields actual
forms on its two summands and the corresponding orthogonal-sum relation. -/
theorem forms_of_orthogonal_biprod {L M : C} (e : A.obj ≅ L ⊞ M)
    (hcross : (biprod.inl ≫ e.inv) ≫ A.pairing.hom ≫ D.map (biprod.inr ≫ e.inv) = 0) :
    ∃ (B E : D.Form) (_eL : B.obj ≅ L) (_eM : E.obj ≅ M),
      B.IsOrthogonalSum E A := by
  letI := D.additive
  letI : (categoricalDuality D).functor.Additive := D.additive
  let i : L ⟶ A.obj := biprod.inl ≫ e.inv
  let p : A.obj ⟶ L := e.hom ≫ biprod.fst
  let j : M ⟶ A.obj := biprod.inr ≫ e.inv
  let q : A.obj ⟶ M := e.hom ≫ biprod.snd
  have hip : i ≫ p = 𝟙 L := by simp [i, p]
  have hjq : j ≫ q = 𝟙 M := by simp [j, q]
  have hsum : p ≫ i + q ≫ j = 𝟙 A.obj := by
    calc
      _ = e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv := by
        simp only [p, i, q, j, Category.assoc, Preadditive.add_comp, Preadditive.comp_add]
      _ = _ := by rw [biprod.total, Category.id_comp, Iso.hom_inv_id]
  have hcomp : 𝟙 A.obj - p ≫ i = q ≫ j := by rw [← hsum]; abel
  have hcomp' : 𝟙 A.obj - q ≫ j = p ≫ i := by rw [← hsum]; abel
  have hself : (p ≫ i) ≫ A.pairing.hom = A.pairing.hom ≫ D.map (p ≫ i) :=
    (categoricalForm A).selfAdjoint_of_split_orthogonal i p j q hcomp hcross
  have hcross' : j ≫ A.pairing.hom ≫ D.map i = 0 :=
    (categoricalForm A).cross_zero_symm i j hcross
  have hself' : (q ≫ j) ≫ A.pairing.hom = A.pairing.hom ≫ D.map (q ≫ j) :=
    (categoricalForm A).selfAdjoint_of_split_orthogonal j q i p hcomp' hcross'
  have hid : (p ≫ i) ≫ (p ≫ i) = p ≫ i := by
    calc
      _ = p ≫ (i ≫ p) ≫ i := by simp only [Category.assoc]
      _ = _ := by rw [hip, Category.id_comp]
  have hid' : (q ≫ j) ≫ (q ≫ j) = q ≫ j := by
    calc
      _ = q ≫ (j ≫ q) ≫ j := by simp only [Category.assoc]
      _ = _ := by rw [hjq, Category.id_comp]
  let B := formOnRetract D A i p hip hself
  let E := formOnRetract D A j q hjq hself'
  refine ⟨B, E, Iso.refl _, Iso.refl _, e, ?_⟩
  change e.hom ≫ (((biprod.fst : L ⊞ M ⟶ L) ≫ (i ≫ A.pairing.hom ≫ D.map i) ≫
    D.map (biprod.fst : L ⊞ M ⟶ L)) +
    ((biprod.snd : L ⊞ M ⟶ M) ≫ (j ≫ A.pairing.hom ≫ D.map j) ≫
      D.map (biprod.snd : L ⊞ M ⟶ M))) ≫ D.map e.hom =
      A.pairing.hom
  calc
    _ = (p ≫ i) ≫ A.pairing.hom ≫ D.map (p ≫ i) +
        (q ≫ j) ≫ A.pairing.hom ≫ D.map (q ≫ j) := by
      simp only [D.map_comp, Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
        p, q, Category.assoc]
    _ = (p ≫ i) ≫ (p ≫ i) ≫ A.pairing.hom +
        (q ≫ j) ≫ (q ≫ j) ≫ A.pairing.hom := by
      simpa only [Category.assoc] using congrArg₂ (fun f g => (p ≫ i) ≫ f + (q ≫ j) ≫ g)
        hself.symm hself'.symm
    _ = (p ≫ i + q ≫ j) ≫ A.pairing.hom := by
      simp only [← Category.assoc, hid, hid', Preadditive.add_comp]
    _ = A.pairing.hom := by rw [hsum, Category.id_comp]

end
end Submission.Lib.HS304PointWitt
