import Submission.Obl.hs304_shift_dense_double_relation_reflection.Functor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_shift_dense_double_relation_reflection

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasBinaryBiproducts C] {D : Duality C}

/-- The duality carries a biproduct to the biproduct of its duals. -/
def dualBiprodIso (D : Duality C) (X Y : C) : D.obj (X ⊞ Y) ≅ D.obj X ⊞ D.obj Y where
  hom := biprod.lift (D.map biprod.inl) (D.map biprod.inr)
  inv := biprod.desc (D.map biprod.fst) (D.map biprod.snd)
  hom_inv_id := by
    rw [biprod.lift_desc, ← Duality.map_comp, ← Duality.map_comp,
      ← Dual.map_add', biprod.total, Duality.map_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [Category.assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
        biprod.lift_fst, biprod.lift_snd, ← Duality.map_comp, biprod.inl_fst,
        biprod.inl_snd, biprod.inr_fst, biprod.inr_snd, Duality.map_id,
        Dual.map_zero', Category.id_comp, Category.comp_id,
        biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd]

/-- The biproduct comparison for an additive functor. -/
def additiveBiprodIso {B : Type u'} [Category.{v'} B] [Preadditive B]
    [HasBinaryBiproducts B] (F : C ⥤ B) [F.Additive] (X Y : C) :
    F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y where
  hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← Functor.map_add,
      biprod.total, F.map_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [← F.map_comp]

/-- Evaluate a block orthogonal pairing on arbitrary morphisms. -/
theorem blockPairing_eval {X Y V W : C} (a : X ⟶ D.obj X) (b : Y ⟶ D.obj Y)
    (f : V ⟶ X ⊞ Y) (g : W ⟶ X ⊞ Y) :
    f ≫ blockPairing a b ≫ D.map g =
      (f ≫ biprod.fst) ≫ a ≫ D.map (g ≫ biprod.fst) +
        (f ≫ biprod.snd) ≫ b ≫ D.map (g ≫ biprod.snd) := by
  simp only [blockPairing, Preadditive.comp_add, Preadditive.add_comp,
    Duality.map_comp, Category.assoc]

/-- Evaluate a hyperbolic pairing on arbitrary morphisms. -/
theorem hypPairing_eval (X : C) {V W : C}
    (f : V ⟶ X ⊞ D.obj X) (g : W ⟶ X ⊞ D.obj X) :
    f ≫ hypPairing X ≫ D.map g =
      (f ≫ biprod.snd) ≫ D.map (g ≫ biprod.fst) +
        (f ≫ biprod.fst) ≫ (D.eta X).hom ≫ D.map (g ≫ biprod.snd) := by
  simp only [hypPairing, Preadditive.comp_add, Preadditive.add_comp,
    Duality.map_comp, Category.assoc]

/-- Interchange the middle two entries in a binary biproduct of biproducts. -/
def middleFourIso (W X Y Z : C) : (W ⊞ X) ⊞ (Y ⊞ Z) ≅ (W ⊞ Y) ⊞ (X ⊞ Z) where
  hom := biprod.lift
    (biprod.lift (biprod.fst ≫ biprod.fst) (biprod.snd ≫ biprod.fst))
    (biprod.lift (biprod.fst ≫ biprod.snd) (biprod.snd ≫ biprod.snd))
  inv := biprod.lift
    (biprod.lift (biprod.fst ≫ biprod.fst) (biprod.snd ≫ biprod.fst))
    (biprod.lift (biprod.fst ≫ biprod.snd) (biprod.snd ≫ biprod.snd))
  hom_inv_id := by ext <;> simp [Category.assoc]
  inv_hom_id := by ext <;> simp [Category.assoc]

namespace Form

/-- A hyperbolic form on a biproduct is the orthogonal sum of the hyperbolic forms. -/
def hypSumIsometry (X Y : C) :
    (hyperbolic D (X ⊞ Y)).Isometry (orthSum (hyperbolic D X) (hyperbolic D Y)) where
  iso := biprod.mapIso (Iso.refl _) (dualBiprodIso D X Y) ≪≫
    middleFourIso X Y (D.obj X) (D.obj Y)
  preserves := by
    dsimp only [hyperbolic, orthSum]
    change _ ≫ blockPairing (hypPairing X) (hypPairing Y) ≫ D.map _ = hypPairing (X ⊞ Y)
    rw [blockPairing_eval, hypPairing_eval, hypPairing_eval]
    simp only [Iso.trans_hom, biprod.mapIso_hom, Iso.refl_hom,
      middleFourIso, dualBiprodIso, Category.assoc,
      comp_biprod_lift, biprod.lift_fst, biprod.lift_snd,
      biprod.lift_fst_assoc, biprod.lift_snd_assoc,
      biprod.map_fst, biprod.map_snd, biprod.map_fst_assoc, biprod.map_snd_assoc,
      Category.id_comp, Category.comp_id]
    have ht : D.map (biprod.inl : X ⟶ X ⊞ Y) ≫ D.map biprod.fst +
        D.map (biprod.inr : Y ⟶ X ⊞ Y) ≫ D.map biprod.snd = 𝟙 _ := by
      rw [← Duality.map_comp, ← Duality.map_comp, ← Dual.map_add',
        biprod.total, Duality.map_id]
    calc
      _ = (biprod.snd : (X ⊞ Y) ⊞ D.obj (X ⊞ Y) ⟶ _) ≫
            (D.map (biprod.inl : X ⟶ X ⊞ Y) ≫ D.map biprod.fst +
              D.map (biprod.inr : Y ⟶ X ⊞ Y) ≫ D.map biprod.snd) ≫ D.map biprod.fst +
          (biprod.fst : (X ⊞ Y) ⊞ D.obj (X ⊞ Y) ⟶ _) ≫ (D.eta (X ⊞ Y)).hom ≫
            D.map (D.map (biprod.inl : X ⟶ X ⊞ Y) ≫ D.map biprod.fst +
              D.map (biprod.inr : Y ⟶ X ⊞ Y) ≫ D.map biprod.snd) ≫ D.map biprod.snd := by
        simp only [Duality.map_comp, Dual.map_add', Preadditive.comp_add,
          Preadditive.add_comp, Category.assoc]
        rw [reassoc_of% (Dual.bidual_naturality D (biprod.fst : X ⊞ Y ⟶ X)),
          reassoc_of% (Dual.bidual_naturality D (biprod.snd : X ⊞ Y ⟶ Y))]
        abel
      _ = _ := by
        rw [ht, Duality.map_id]
        simp only [Category.id_comp, Category.comp_id, hypPairing]

/-- Doubling stabilized by the hyperbolic form on the first shift. -/
def stabilizedDouble (b : D.Form) : D.Form :=
  orthSum (orthSum b b) (hyperbolic D (b.obj⟦(1 : ℤ)⟧))

/-- Isometries induce isometries of stabilized doubles. -/
def stabilizedDoubleIsometry {b c : D.Form} (f : b.Isometry c) :
    (stabilizedDouble b).Isometry (stabilizedDouble c) :=
  Isometry.sum (Isometry.sum f f)
    (hypIsometry ((shiftFunctor C (1 : ℤ)).mapIso f.iso))

/-- Stabilized doubling respects opposite pairings. -/
def stabilizedDoubleNegIsometry (b : D.Form) :
    (stabilizedDouble (neg b)).Isometry (neg (stabilizedDouble b)) :=
  Isometry.trans
    (Isometry.sum (Isometry.symm (negOrthSumIsometry b b))
      (Isometry.symm (hypNegIsometry (b.obj⟦(1 : ℤ)⟧))))
    (Isometry.symm (negOrthSumIsometry (orthSum b b) (hyperbolic D (b.obj⟦(1 : ℤ)⟧))))

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- Stabilized doubling respects the chosen orthogonal sums. -/
def stabilizedDoubleSumIsometry (b c : D.Form) :
    (stabilizedDouble (orthSum b c)).Isometry
      (orthSum (stabilizedDouble b) (stabilizedDouble c)) :=
  Isometry.trans
    (Isometry.sum (interchangeIsometry b c b c)
      (Isometry.trans
        (hypIsometry (additiveBiprodIso (shiftFunctor C (1 : ℤ)) b.obj c.obj))
        (hypSumIsometry (b.obj⟦(1 : ℤ)⟧) (c.obj⟦(1 : ℤ)⟧))))
    (interchangeIsometry (orthSum b b) (orthSum c c)
      (hyperbolic D (b.obj⟦(1 : ℤ)⟧)) (hyperbolic D (c.obj⟦(1 : ℤ)⟧)))

section WittClass

variable [HasZeroObject C] [Pretriangulated C]

/-- The hyperbolic stabilization changes the doubled form by zero in the native quotient. -/
theorem wittClass_stabilizedDouble (b : D.Form) :
    wittClass D (stabilizedDouble b) = 2 • wittClass D b := by
  rw [stabilizedDouble, wittClass_orthSum, wittClass_orthSum,
    wittClass_eq_zero_of_lagrangian (hypLagrangianFst (b.obj⟦(1 : ℤ)⟧)), add_zero,
    two_nsmul]

end WittClass

end Form

section MapDouble

variable {A : Type u'} [Category.{v'} A] [Preadditive A] [HasShift A ℤ]
  [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  [HasBinaryBiproducts A] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {DA : Duality A} {DC : Duality C}

/-- Exact duality functors commute with stabilized doubling up to isometry. -/
def mapStabilizedDoubleIsometry (G : ExactDualityFunctor DA DC) (a : DA.Form) :
    (G.toDualityFunctor.mapForm (Form.stabilizedDouble a)).Isometry
      (Form.stabilizedDouble (G.toDualityFunctor.mapForm a)) := by
  letI := G.additive
  letI := G.commShift
  exact Form.Isometry.trans (mapOrthSumIsometry G.toDualityFunctor _ _)
    (Form.Isometry.sum (mapOrthSumIsometry G.toDualityFunctor a a)
      (Form.Isometry.trans (mapHypIsometry G.toDualityFunctor (a.obj⟦(1 : ℤ)⟧))
        (Form.hypIsometry ((G.functor.commShiftIso (1 : ℤ)).app a.obj))))

/-- The stabilized double has an underlying object in the essential image. -/
theorem essImage_stabilizedDouble (G : ExactDualityFunctor DA DC)
    (hdense : ∀ Y : C, G.functor.essImage (Y ⊞ Y⟦(1 : ℤ)⟧))
    (b : DC.Form) : G.functor.essImage (Form.stabilizedDouble b).obj := by
  letI := G.additive
  obtain ⟨a, ⟨e⟩⟩ := hdense b.obj
  let k : G.functor.obj (DA.obj a) ≅ DC.obj (b.obj ⊞ b.obj⟦(1 : ℤ)⟧) :=
    G.toDualityFunctor.compare a ≪≫ Dual.mapIso DC e.symm
  let t : (Form.stabilizedDouble b).obj ≅
      (b.obj ⊞ b.obj⟦(1 : ℤ)⟧) ⊞ DC.obj (b.obj ⊞ b.obj⟦(1 : ℤ)⟧) :=
    Form.interchangeIso b.obj b.obj (b.obj⟦(1 : ℤ)⟧) (DC.obj (b.obj⟦(1 : ℤ)⟧)) ≪≫
      biprod.mapIso (Iso.refl _) ((biprod.mapIso b.pairing (Iso.refl _)) ≪≫
        (dualBiprodIso DC b.obj (b.obj⟦(1 : ℤ)⟧)).symm)
  exact ⟨a ⊞ DA.obj a, ⟨mapBiprodIso G.toDualityFunctor a (DA.obj a) ≪≫
    biprod.mapIso e k ≪≫ t.symm⟩⟩

end MapDouble

end
end Submission.Obl.hs304_shift_dense_double_relation_reflection
