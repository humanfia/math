import Mathlib.CategoryTheory.Adjunction.Mates

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {L : A ⥤ B} {R : B ⥤ A} {M : C ⥤ D} {N : D ⥤ C}
  {F : A ⥤ C} {U : C ⥤ A} {G : B ⥤ D} {V : D ⥤ B}

/-- Inverting mates twice turns an isomorphism of right-adjoint
composites into an isomorphism of left-adjoint composites. -/
theorem iteratedInverseMate_isIso (a : L ⊣ R) (b : M ⊣ N)
    (c : F ⊣ U) (d : G ⊣ V) (e : V ⋙ R ≅ N ⋙ U) :
    IsIso (((mateEquiv a b).symm
      ((mateEquiv d c).symm (TwoSquare.mk _ _ _ _ e.hom))).natTrans) := by
  rw [iterated_mateEquiv_conjugateEquiv_symm a b c d]
  change IsIso ((conjugateEquiv (a.comp d) (c.comp b)).symm e.hom)
  infer_instance

/-- An invertible base-change mate transports the actual adjunction unit
across the other direction of the square. -/
theorem adjunction_unit_isIso_of_baseChange (a : L ⊣ R) (b : M ⊣ N)
    (c : F ⊣ U) (d : G ⊣ V) (e : V ⋙ R ≅ N ⋙ U)
    [IsIso (((mateEquiv d c).symm (TwoSquare.mk _ _ _ _ e.hom)).natTrans)]
    (X : A) [IsIso (a.unit.app X)] :
    IsIso (b.unit.app (F.obj X)) := by
  let bc := ((mateEquiv d c).symm (TwoSquare.mk _ _ _ _ e.hom))
  let m := ((mateEquiv a b).symm bc).natTrans
  have : IsIso m := iteratedInverseMate_isIso a b c d e
  have h := unit_mateEquiv_symm a b bc X
  change F.map (a.unit.app X) ≫ bc.natTrans.app (L.obj X) =
    b.unit.app (F.obj X) ≫ N.map (m.app X) at h
  have : IsIso (b.unit.app (F.obj X) ≫ N.map (m.app X)) := by
    rw [← h]
    infer_instance
  exact (isIso_comp_right_iff _ _).mp this

end
end Submission.Obl.hs304_compact_cylinder_neutral
