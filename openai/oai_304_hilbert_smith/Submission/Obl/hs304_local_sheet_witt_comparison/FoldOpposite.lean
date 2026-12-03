import Submission.Lib.HS304SheafWitt.Forms

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_sheet_witt_comparison

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    [HasBinaryBiproducts C] (D : Duality C)

/-- An isotropic diagonal meeting both orthogonal summands isomorphically
identifies their actual pairings as opposites. This is the algebraic step in
the local fold calibration. -/
theorem opposite_of_isotropic_diagonal (A B E : D.Form)
    (s : E.obj ≅ A.obj ⊞ B.obj)
    (hs : s.hom ≫ ((biprod.fst ≫ A.pairing.hom ≫ D.map biprod.fst) +
        (biprod.snd ≫ B.pairing.hom ≫ D.map biprod.snd)) ≫ D.map s.hom = E.pairing.hom)
    {L : C} (v : L ⟶ E.obj)
    (hv : v ≫ E.pairing.hom ≫ D.map v = 0)
    [IsIso (v ≫ s.hom ≫ biprod.fst)] [IsIso (v ≫ s.hom ≫ biprod.snd)] :
    A.IsOpposite B := by
  let a := v ≫ s.hom ≫ biprod.fst
  let b := v ≫ s.hom ≫ biprod.snd
  let ia : L ≅ A.obj := asIso a
  let ib : L ≅ B.obj := asIso b
  let e : A.obj ≅ B.obj := ia.symm ≪≫ ib
  have hab : a ≫ A.pairing.hom ≫ D.map a + b ≫ B.pairing.hom ≫ D.map b = 0 := by
    rw [← hs] at hv
    simpa only [a, b, Duality.map_comp, Category.assoc,
      Preadditive.comp_add, Preadditive.add_comp] using hv
  have hea : ia.inv ≫ a = 𝟙 A.obj := ia.inv_hom_id
  have heb : ia.inv ≫ b = e.hom := rfl
  have hsum : A.pairing.hom + e.hom ≫ B.pairing.hom ≫ D.map e.hom = 0 := by
    calc
      _ = (ia.inv ≫ a) ≫ A.pairing.hom ≫ D.map (ia.inv ≫ a) +
          (ia.inv ≫ b) ≫ B.pairing.hom ≫ D.map (ia.inv ≫ b) := by
        rw [hea, heb]
        simp
      _ = ia.inv ≫ (a ≫ A.pairing.hom ≫ D.map a +
          b ≫ B.pairing.hom ≫ D.map b) ≫ D.map ia.inv := by
        simp only [Duality.map_comp, Category.assoc,
          Preadditive.comp_add, Preadditive.add_comp]
      _ = 0 := by rw [hab]; simp
  refine ⟨e, ?_⟩
  apply eq_neg_of_add_eq_zero_left
  simpa only [add_comm] using hsum

/-- Vanishing of the Hom from the even fold object to its dual supplies the
isotropy needed above, without assuming a sign law for the reflected sheet. -/
theorem opposite_of_fold_hom_vanishing (A B E : D.Form)
    (s : E.obj ≅ A.obj ⊞ B.obj)
    (hs : s.hom ≫ ((biprod.fst ≫ A.pairing.hom ≫ D.map biprod.fst) +
        (biprod.snd ≫ B.pairing.hom ≫ D.map biprod.snd)) ≫ D.map s.hom = E.pairing.hom)
    {L : C} (v : L ⟶ E.obj) [Subsingleton (L ⟶ D.obj L)]
    [IsIso (v ≫ s.hom ≫ biprod.fst)] [IsIso (v ≫ s.hom ≫ biprod.snd)] :
    A.IsOpposite B :=
  opposite_of_isotropic_diagonal D A B E s hs v (Subsingleton.elim _ _)

end

end Submission.Obl.hs304_local_sheet_witt_comparison
