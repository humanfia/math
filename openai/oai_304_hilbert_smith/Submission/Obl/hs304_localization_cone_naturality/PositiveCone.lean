-- Relocated from same-tree o249/x1216, commit0aa98c50, PositiveCone.lean.
-- Earlier source credits below are retained.
import Submission.Lib.HS304TranslatedDuality
import Submission.Lib.HS304SignatureAlgebra.WittIsometry

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_localization_cone_naturality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality

universe v u

variable {K : Type u} [Category.{v} K] [Preadditive K] [HasShift K ℤ]
  [HasZeroObject K] [∀ n : ℤ, (shiftFunctor K n).Additive]
  [Pretriangulated K] [Linear ℚ K]

/-- The positive cone square identifies any actual neighboring cone form
with the library cone, by an actual isometry. -/
theorem isometry_of_positiveCone_square (D : Duality K) (hD : D.IsExact)
    {V : K} (s : V ⟶ D.obj V) (hs : s = (D.eta V).hom ≫ D.map s)
    (A : (neighborDuality D hD).Form)
    (u : D.obj V ⟶ A.obj) (v : A.obj ⟶ V⟦(1 : ℤ)⟧)
    (hT : Triangle.mk s u v ∈ distTriang K)
    (hA : A.pairing.hom ≫ (neighborDuality D hD).map u =
      v ≫ ((D.eta V).hom)⟦(1 : ℤ)⟧') :
    Nonempty (A.Isometry (symmetricConeForm D hD s hs u v hT)) := by
  let S := symmetricConeForm D hD s hs u v hT
  let L := symmetricConeLagrangian D hD s hs u v hT
  apply symmetric_completion_isometry (neighborDuality D hD) u
    S.pairing A.pairing S.symmetric A.symmetric L.connecting L.distinguished
  exact hA.trans (symmetricConeForm_pairing_square D hD s hs u v hT).symm

/-- Such a positive neighboring cone is actually neutral in the ambient
category, retaining the lagrangian rather than just its zero Witt class. -/
theorem neutral_of_positiveCone_square (D : Duality K) (hD : D.IsExact)
    {V : K} (s : V ⟶ D.obj V) (hs : s = (D.eta V).hom ≫ D.map s)
    (A : (neighborDuality D hD).Form)
    (u : D.obj V ⟶ A.obj) (v : A.obj ⟶ V⟦(1 : ℤ)⟧)
    (hT : Triangle.mk s u v ∈ distTriang K)
    (hA : A.pairing.hom ≫ (neighborDuality D hD).map u =
      v ≫ ((D.eta V).hom)⟦(1 : ℤ)⟧') : A.IsNeutral := by
  obtain ⟨e⟩ := isometry_of_positiveCone_square D hD s hs A u v hT hA
  exact ⟨Submission.Lib.HS304SignatureAlgebra.lagrangianOfIsometry
    (Submission.Lib.HS304SignatureAlgebra.isometrySymm e)
    (symmetricConeLagrangian D hD s hs u v hT)⟩

omit [Linear ℚ K] in
/-- An isometry transports the entire positive cone diagram to its target form. -/
theorem positiveCone_transport (D : Duality K) (hD : D.IsExact)
    {V : K} (s : V ⟶ D.obj V)
    (A B : (neighborDuality D hD).Form) (e : A.Isometry B)
    (u : D.obj V ⟶ A.obj) (v : A.obj ⟶ V⟦(1 : ℤ)⟧)
    (hT : Triangle.mk s u v ∈ distTriang K)
    (hA : A.pairing.hom ≫ (neighborDuality D hD).map u =
      v ≫ ((D.eta V).hom)⟦(1 : ℤ)⟧') :
    Triangle.mk s (u ≫ e.iso.hom) (e.iso.inv ≫ v) ∈ distTriang K ∧
      B.pairing.hom ≫ (neighborDuality D hD).map (u ≫ e.iso.hom) =
        (e.iso.inv ≫ v) ≫ ((D.eta V).hom)⟦(1 : ℤ)⟧' := by
  constructor
  · exact isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.iso.symm
        (by simp) (by simp [Category.assoc]) (by simp))
  · have he : B.pairing.hom ≫ (neighborDuality D hD).map e.iso.hom =
        e.iso.inv ≫ A.pairing.hom := by
      rw [← e.preserves]
      simp only [Category.assoc, e.iso.inv_hom_id_assoc]
    rw [Duality.map_comp, ← Category.assoc, he, Category.assoc, hA]
    exact (Category.assoc _ _ _).symm

omit [Linear ℚ K] in
/-- Negating the symmetric morphism negates its positive neighboring cone form. -/
theorem positiveCone_negative (D : Duality K) (hD : D.IsExact)
    {V : K} (s : V ⟶ D.obj V) (A : (neighborDuality D hD).Form)
    (u : D.obj V ⟶ A.obj) (v : A.obj ⟶ V⟦(1 : ℤ)⟧)
    (hT : Triangle.mk s u v ∈ distTriang K)
    (hA : A.pairing.hom ≫ (neighborDuality D hD).map u =
      v ≫ ((D.eta V).hom)⟦(1 : ℤ)⟧') :
    Triangle.mk (-s) u (-v) ∈ distTriang K ∧
      (Submission.Lib.HS304SignatureAlgebra.negForm A).pairing.hom ≫
        (neighborDuality D hD).map u = (-v) ≫ ((D.eta V).hom)⟦(1 : ℤ)⟧' := by
  constructor
  · let e : V ≅ V := ⟨-𝟙 V, -𝟙 V, by simp, by simp⟩
    exact isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _)
        (by simp [e]) (by simp) (by simp [e]))
  · change (-A.pairing.hom) ≫ (neighborDuality D hD).map u =
      (-v) ≫ ((D.eta V).hom)⟦(1 : ℤ)⟧'
    rw [Preadditive.neg_comp, hA, Preadditive.neg_comp]

end Submission.Obl.hs304_localization_cone_naturality
