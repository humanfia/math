import Mathlib

noncomputable section

open CategoryTheory Opposite

namespace Submission.Obl.dsol_d1_free_profinite_corepresentable

universe v₁ v₂ u₁ u₂

/-- A retract of an object in the image of a fully faithful functor from an
idempotent complete category is again in its essential image. -/
theorem retract_of_fullyFaithful
    {C : Type u₁} [Category.{v₁} C] [IsIdempotentComplete C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [F.Full] [F.Faithful]
    {X : C} {Z : D} (r : Retract Z (F.obj X)) :
    ∃ Y : C, Nonempty (F.obj Y ≅ Z) := by
  let p : X ⟶ X := F.preimage (r.r ≫ r.i)
  have hpmap : F.map p = r.r ≫ r.i := F.map_preimage _
  have hp : p ≫ p = p := by
    apply F.map_injective
    rw [F.map_comp, hpmap]
    simp only [Category.assoc, r.retract_assoc]
  obtain ⟨Y, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split X p hp
  refine ⟨Y, ⟨{
    hom := F.map i ≫ r.r
    inv := r.i ≫ F.map e
    hom_inv_id := ?_
    inv_hom_id := ?_ }⟩⟩
  · calc
      (F.map i ≫ r.r) ≫ r.i ≫ F.map e =
          F.map i ≫ F.map p ≫ F.map e := by rw [hpmap]; simp only [Category.assoc]
      _ = F.map (i ≫ (e ≫ i) ≫ e) := by rw [← hei]; simp only [F.map_comp]
      _ = 𝟙 _ := by simp only [← Category.assoc, hie, Category.id_comp, F.map_id]
  · calc
      (r.i ≫ F.map e) ≫ F.map i ≫ r.r = r.i ≫ F.map p ≫ r.r := by
        rw [Category.assoc, ← F.map_comp_assoc, hei]
      _ = 𝟙 _ := by rw [hpmap]; simp only [Category.assoc, r.retract_assoc, r.retract]

/-- A commutative finite-difference square with a section becomes a retract
under any contravariant functor which inverts the difference operator. -/
def contravariantShiftRetract
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (H : Cᵒᵖ ⥤ D) {X A B : C}
    (s : X ⟶ X) (b : X ⟶ B) (a : X ⟶ A) (g : A ⟶ B) (t : B ⟶ X)
    (comm : s ≫ b = a ≫ g) (sect : t ≫ b = 𝟙 B) [IsIso (H.map s.op)] :
    Retract (H.obj (op B)) (H.obj (op A)) where
  i := H.map g.op
  r := H.map a.op ≫ inv (H.map s.op) ≫ H.map t.op
  retract := by
    have hc : H.map b.op ≫ H.map s.op = H.map g.op ≫ H.map a.op := by
      rw [← H.map_comp, ← H.map_comp, ← op_comp, ← op_comp, comm]
    calc
      H.map g.op ≫ H.map a.op ≫ inv (H.map s.op) ≫ H.map t.op =
          (H.map b.op ≫ H.map s.op) ≫ inv (H.map s.op) ≫ H.map t.op := by
            simp only [← Category.assoc]
            rw [hc]
      _ = H.map b.op ≫ H.map t.op := by simp only [Category.assoc, IsIso.hom_inv_id_assoc]
      _ = 𝟙 _ := by rw [← H.map_comp, ← op_comp, sect, op_id, H.map_id]

end Submission.Obl.dsol_d1_free_profinite_corepresentable
