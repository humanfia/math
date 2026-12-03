-- Adapted from: here:o028
-- Reused from same-tree o028, session x0406, commit 88ab4c5, WittIsometry.lean.
import Submission.Lib.HS304SignatureAlgebra.WittAlgebra

/-!
# Isometries of forms

Basic isometries (identity, composition, inverse), the isometries an orthogonal sum,
an opposite form and the hyperbolic form of a biproduct are built from, and the transport
of lagrangians along isometries; with the hyperbolic lagrangians.
-/

namespace Submission.Lib.HS304SignatureAlgebra

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt

universe v u

section IsoAlg

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
variable {D : Duality C}

/-- The identity isometry. -/
def isometryRefl (A : D.Form) : A.Isometry A := ⟨Iso.refl _, by simp⟩

/-- Composition of isometries. -/
def isometryTrans {A B E : D.Form} (f : A.Isometry B) (g : B.Isometry E) : A.Isometry E where
  iso := f.iso ≪≫ g.iso
  preserves := by
    simp only [Iso.trans_hom, Duality.map_comp, Category.assoc]
    rw [reassoc_of% g.preserves, f.preserves]

/-- The inverse of an isometry. -/
def isometrySymm {A B : D.Form} (f : A.Isometry B) : B.Isometry A where
  iso := f.iso.symm
  preserves := by
    simp only [Iso.symm_hom]
    rw [← f.preserves]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Duality.map_comp, Iso.inv_hom_id,
      Duality.map_id, Category.comp_id]

/-- An isometry of the negatives. -/
def isometryNeg {A B : D.Form} (f : A.Isometry B) : (negForm A).Isometry (negForm B) where
  iso := f.iso
  preserves := by
    change f.iso.hom ≫ (-B.pairing.hom) ≫ D.map f.iso.hom = -A.pairing.hom
    rw [Preadditive.neg_comp, Preadditive.comp_neg, f.preserves]

/-- An opposite form is isometric to the negative. -/
noncomputable def isometryOfIsOpposite {A B : D.Form} (h : A.IsOpposite B) :
    (negForm A).Isometry B where
  iso := h.choose
  preserves := h.choose_spec

variable [HasBinaryBiproducts C]

/-- An orthogonal sum is isometric to the concrete orthogonal sum. -/
noncomputable def isometryOfIsOrthogonalSum {A B E : D.Form} (h : A.IsOrthogonalSum B E) :
    E.Isometry (orthSum A B) where
  iso := h.choose
  preserves := h.choose_spec

/-- Orthogonal sums of isometries. -/
noncomputable def isometryOrthSum {A A' B B' : D.Form} (f : A.Isometry A') (g : B.Isometry B') :
    (orthSum A B).Isometry (orthSum A' B') where
  iso := biprod.mapIso f.iso g.iso
  preserves := by
    change biprod.map f.iso.hom g.iso.hom ≫ blockPairing A' B' ≫
      D.map (biprod.map f.iso.hom g.iso.hom) = blockPairing A B
    have d1 : D.map biprod.fst ≫ D.map (biprod.map f.iso.hom g.iso.hom) =
        D.map f.iso.hom ≫ D.map biprod.fst := by
      rw [← Duality.map_comp, ← Duality.map_comp, biprod.map_fst]
    have d2 : D.map biprod.snd ≫ D.map (biprod.map f.iso.hom g.iso.hom) =
        D.map g.iso.hom ≫ D.map biprod.snd := by
      rw [← Duality.map_comp, ← Duality.map_comp, biprod.map_snd]
    simp only [blockPairing, Preadditive.comp_add, Preadditive.add_comp, Category.assoc, d1, d2,
      biprod.map_fst_assoc, biprod.map_snd_assoc]
    rw [reassoc_of% f.preserves, reassoc_of% g.preserves]

lemma blockPairing_negForm (A B : D.Form) :
    blockPairing (negForm A) (negForm B) = -blockPairing A B := by
  change (biprod.fst ≫ (-A.pairing.hom) ≫ D.map (biprod.fst : A.obj ⊞ B.obj ⟶ A.obj)) +
      (biprod.snd ≫ (-B.pairing.hom) ≫ D.map (biprod.snd : A.obj ⊞ B.obj ⟶ B.obj)) =
    -((biprod.fst ≫ A.pairing.hom ≫ D.map (biprod.fst : A.obj ⊞ B.obj ⟶ A.obj)) +
      (biprod.snd ≫ B.pairing.hom ≫ D.map (biprod.snd : A.obj ⊞ B.obj ⟶ B.obj)))
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_add_rev]
  abel

/-- The negative of an orthogonal sum. -/
noncomputable def isometryNegOrthSum (A B : D.Form) :
    (negForm (orthSum A B)).Isometry (orthSum (negForm A) (negForm B)) where
  iso := Iso.refl _
  preserves := by
    change 𝟙 _ ≫ blockPairing (negForm A) (negForm B) ≫ D.map (𝟙 _) = -blockPairing A B
    rw [blockPairing_negForm, Category.id_comp, Duality.map_id, Category.comp_id]

/-- Hyperbolic forms on isomorphic objects are isometric. -/
noncomputable def isometryHyperbolic {y y' : C} (e : y ≅ y') :
    (hyperbolic (D := D) y).Isometry (hyperbolic y') where
  iso := biprod.mapIso e ⟨D.map e.inv, D.map e.hom, by rw [← Duality.map_comp, Iso.hom_inv_id,
    Duality.map_id], by rw [← Duality.map_comp, Iso.inv_hom_id, Duality.map_id]⟩
  preserves := by
    change biprod.map e.hom (D.map e.inv) ≫ hyperbolicPairing y' ≫
      D.map (biprod.map e.hom (D.map e.inv)) = hyperbolicPairing y
    have d1 : D.map biprod.fst ≫ D.map (biprod.map e.hom (D.map e.inv)) =
        D.map e.hom ≫ D.map biprod.fst := by
      rw [← Duality.map_comp, ← Duality.map_comp, biprod.map_fst]
    have d2 : D.map biprod.snd ≫ D.map (biprod.map e.hom (D.map e.inv)) =
        D.map (D.map e.inv) ≫ D.map biprod.snd := by
      rw [← Duality.map_comp, ← Duality.map_comp, biprod.map_snd]
    simp only [hyperbolicPairing, Preadditive.comp_add, Preadditive.add_comp, Category.assoc, d1,
      d2, biprod.map_fst_assoc, biprod.map_snd_assoc]
    congr 1
    · rw [reassoc_of% (eta_naturality D e.hom), ← Duality.map_comp_assoc, ← Duality.map_comp]
      rw [← Duality.map_comp D e.hom e.inv, Iso.hom_inv_id, Duality.map_id, Category.comp_id]
    · rw [← Duality.map_comp_assoc, Iso.hom_inv_id, Duality.map_id, Category.id_comp]

/-- A hyperbolic form is isometric to its negative. -/
noncomputable def isometryHyperbolicNeg (y : C) :
    (hyperbolic (D := D) y).Isometry (negForm (hyperbolic y)) where
  iso := biprod.mapIso (Iso.refl y) ⟨-𝟙 (D.obj y), -𝟙 (D.obj y), by simp, by simp⟩
  preserves := by
    change biprod.map (𝟙 y) (-𝟙 (D.obj y)) ≫ (-hyperbolicPairing y) ≫
      D.map (biprod.map (𝟙 y) (-𝟙 (D.obj y))) = hyperbolicPairing y
    have d1 : D.map biprod.fst ≫ D.map (biprod.map (𝟙 y) (-𝟙 (D.obj y))) =
        D.map (biprod.fst : y ⊞ D.obj y ⟶ y) := by
      rw [← Duality.map_comp, biprod.map_fst, Category.comp_id]
    have d2 : D.map biprod.snd ≫ D.map (biprod.map (𝟙 y) (-𝟙 (D.obj y))) =
        -D.map (biprod.snd : y ⊞ D.obj y ⟶ D.obj y) := by
      rw [← Duality.map_comp, biprod.map_snd, Preadditive.comp_neg, Category.comp_id,
        duality_map_neg]
    simp only [hyperbolicPairing, Preadditive.neg_comp, Preadditive.comp_neg, Preadditive.comp_add,
      Preadditive.add_comp, Category.assoc, d1, d2, biprod.map_fst_assoc, biprod.map_snd_assoc,
      Category.id_comp, neg_add_rev, neg_neg]
    abel

omit [HasBinaryBiproducts C] in
lemma dual_biprod_ext' [HasBinaryBiproducts C] {W X Y : C} {g g' : W ⟶ D.obj (X ⊞ Y)}
    (h1 : g ≫ D.map biprod.inl = g' ≫ D.map biprod.inl)
    (h2 : g ≫ D.map biprod.inr = g' ≫ D.map biprod.inr) : g = g' := by
  have e : biprod.lift (D.map biprod.inl) (D.map biprod.inr) ≫
      biprod.desc (D.map (biprod.fst : X ⊞ Y ⟶ X)) (D.map biprod.snd) = 𝟙 _ := by
    rw [biprod.lift_desc, ← Duality.map_comp, ← Duality.map_comp, ← duality_map_add,
      biprod.total, Duality.map_id]
  rw [← Category.comp_id g, ← Category.comp_id g', ← e, ← Category.assoc, ← Category.assoc]
  congr 1
  apply biprod.hom_ext <;> simpa

/-- Orthogonal sum is commutative up to isometry. -/
noncomputable def isometryOrthSumComm (A B : D.Form) :
    (orthSum A B).Isometry (orthSum B A) where
  iso := biprod.braiding A.obj B.obj
  preserves := by
    change (biprod.braiding A.obj B.obj).hom ≫ blockPairing B A ≫
      D.map (biprod.braiding A.obj B.obj).hom = blockPairing A B
    apply dual_biprod_ext' <;>
      simp [blockPairing, Preadditive.add_comp, ← Duality.map_comp, add_comm]

/-- Orthogonal sum is associative up to isometry. -/
noncomputable def isometryOrthSumAssoc (A B E : D.Form) :
    (orthSum (orthSum A B) E).Isometry (orthSum A (orthSum B E)) where
  iso := biprod.associator A.obj B.obj E.obj
  preserves := by
    change (biprod.associator A.obj B.obj E.obj).hom ≫ blockPairing A (orthSum B E) ≫
      D.map (biprod.associator A.obj B.obj E.obj).hom = blockPairing (orthSum A B) E
    apply dual_biprod_ext'
    · apply dual_biprod_ext' <;>
        simp [blockPairing, Preadditive.add_comp, Preadditive.comp_add, ← Duality.map_comp,
          duality_map_zero, add_assoc]
    · simp [blockPairing, Preadditive.add_comp, Preadditive.comp_add, ← Duality.map_comp,
        duality_map_zero, add_assoc]

omit [HasShift C ℤ] in
/-- Swapping the middle summands of a four-fold biproduct. -/
@[simps]
noncomputable def biprodSwap (A B E F : C) : (A ⊞ B) ⊞ (E ⊞ F) ≅ (A ⊞ E) ⊞ (B ⊞ F) where
  hom := biprod.lift (biprod.map biprod.fst biprod.fst) (biprod.map biprod.snd biprod.snd)
  inv := biprod.lift (biprod.map biprod.fst biprod.fst) (biprod.map biprod.snd biprod.snd)
  hom_inv_id := by
    apply biprod.hom_ext <;> apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
      apply biprod.hom_ext' <;> simp
  inv_hom_id := by
    apply biprod.hom_ext <;> apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
      apply biprod.hom_ext' <;> simp

/-- The middle swap of four orthogonal summands. -/
noncomputable def isometryMiddleSwap (X Y Z W : D.Form) :
    (orthSum (orthSum X Y) (orthSum Z W)).Isometry (orthSum (orthSum X Z) (orthSum Y W)) :=
  isometryTrans (isometryOrthSumAssoc X Y (orthSum Z W)) <|
  isometryTrans (isometryOrthSum (isometryRefl X) (isometrySymm (isometryOrthSumAssoc Y Z W))) <|
  isometryTrans (isometryOrthSum (isometryRefl X)
    (isometryOrthSum (isometryOrthSumComm Y Z) (isometryRefl W))) <|
  isometryTrans (isometryOrthSum (isometryRefl X) (isometryOrthSumAssoc Z Y W)) <|
  isometrySymm (isometryOrthSumAssoc X Z (orthSum Y W))

omit [HasBinaryBiproducts C] in
lemma bidual_app_comp_map_map {X Y : C} (f : X ⟶ Y) :
    D.bidual.hom.app X ≫ D.map (D.map f) = f ≫ D.bidual.hom.app Y :=
  (eta_naturality (D := D) f).symm

set_option linter.unusedSimpArgs false in
/-- The hyperbolic form of a biproduct is the orthogonal sum of the hyperbolic forms. -/
noncomputable def isometryHyperbolicBiprod (y y' : C) :
    (hyperbolic (D := D) (y ⊞ y')).Isometry (orthSum (hyperbolic y) (hyperbolic y')) where
  iso := biprod.mapIso (Iso.refl _) (dualBiprodIso (D := D) y y') ≪≫
    biprodSwap y y' (D.obj y) (D.obj y')
  preserves := by
    apply dual_biprod_ext'
    · apply dual_biprod_ext'
      · apply biprod.hom_ext'
        · apply biprod.hom_ext' <;>
            simp [biprodSwap, dualBiprodIso, blockPairing, hyperbolicPairing,
              Preadditive.add_comp, Preadditive.comp_add, ← Duality.map_comp, duality_map_zero,
              bidual_app_comp_map_map]
        · simp [biprodSwap, dualBiprodIso, blockPairing, hyperbolicPairing,
            Preadditive.add_comp, Preadditive.comp_add, ← Duality.map_comp, duality_map_zero,
              bidual_app_comp_map_map]
      · apply biprod.hom_ext'
        · apply biprod.hom_ext' <;>
            simp [biprodSwap, dualBiprodIso, blockPairing, hyperbolicPairing,
              Preadditive.add_comp, Preadditive.comp_add, ← Duality.map_comp, duality_map_zero,
              bidual_app_comp_map_map]
        · simp [biprodSwap, dualBiprodIso, blockPairing, hyperbolicPairing,
            Preadditive.add_comp, Preadditive.comp_add, ← Duality.map_comp, duality_map_zero,
              bidual_app_comp_map_map]
    · apply biprod.hom_ext'
      · apply biprod.hom_ext' <;>
          simp [biprodSwap, dualBiprodIso, blockPairing, hyperbolicPairing,
            Preadditive.add_comp, Preadditive.comp_add, ← Duality.map_comp, duality_map_zero,
              bidual_app_comp_map_map]
      · simp [biprodSwap, dualBiprodIso, blockPairing, hyperbolicPairing,
          Preadditive.add_comp, Preadditive.comp_add, ← Duality.map_comp, duality_map_zero,
              bidual_app_comp_map_map]

end IsoAlg

section LagIso

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {D : Duality C}

/-- Lagrangians are transported along isometries. -/
noncomputable def lagrangianOfIsometry {A B : D.Form} (f : A.Isometry B) (Λ : A.Lagrangian) :
    B.Lagrangian where
  obj := Λ.obj
  inclusion := Λ.inclusion ≫ f.iso.hom
  connecting := Λ.connecting
  distinguished := by
    refine isomorphic_distinguished _ Λ.distinguished _
      (Triangle.isoMk (B.lagrangianTriangle Λ.obj (Λ.inclusion ≫ f.iso.hom) Λ.connecting)
        (A.lagrangianTriangle Λ.obj Λ.inclusion Λ.connecting) (Iso.refl _)
      f.iso.symm (Iso.refl _) ?_ ?_ ?_)
    · change (Λ.inclusion ≫ f.iso.hom) ≫ f.iso.inv = 𝟙 _ ≫ Λ.inclusion
      simp
    · change (B.pairing.hom ≫ D.map (Λ.inclusion ≫ f.iso.hom)) ≫ 𝟙 _ =
        f.iso.inv ≫ A.pairing.hom ≫ D.map Λ.inclusion
      rw [Category.comp_id, ← f.preserves, Duality.map_comp]
      simp
    · change Λ.connecting ≫ (𝟙 Λ.obj)⟦(1 : ℤ)⟧' = 𝟙 _ ≫ Λ.connecting
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  selfdual := by
    have h := Λ.selfdual
    rw [dualTriangle_mor₃] at h ⊢
    exact h

/-- The first lagrangian `y ⟶ y ⊞ D y` of a hyperbolic form. -/
noncomputable def hyperbolicLagrangian [HasBinaryBiproducts C] (y : C) :
    (hyperbolic (D := D) y).Lagrangian where
  obj := y
  inclusion := biprod.inl
  connecting := 0
  distinguished := by
    refine isomorphic_distinguished _ (binaryBiproductTriangle_distinguished y (D.obj y)) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · change (hyperbolicPairing y ≫ D.map biprod.inl) ≫ 𝟙 _ = 𝟙 _ ≫ biprod.snd
      simp [hyperbolicPairing, Preadditive.add_comp]
    · exact (Limits.zero_comp).trans (Limits.comp_zero).symm
  selfdual := by
    rw [dualTriangle_mor₃]
    change (0 : D.obj y ⟶ y⟦(1 : ℤ)⟧) ≫ _ = _ ≫ (D.map (0 : D.obj y ⟶ y⟦(1 : ℤ)⟧))⟦(1 : ℤ)⟧'
    rw [duality_map_zero, Functor.map_zero, Limits.comp_zero, Limits.zero_comp]

/-- The second lagrangian `D y ⟶ y ⊞ D y` of a hyperbolic form. -/
noncomputable def hyperbolicLagrangian' [HasBinaryBiproducts C] (y : C) :
    (hyperbolic (D := D) y).Lagrangian where
  obj := D.obj y
  inclusion := biprod.inr
  connecting := 0
  distinguished := by
    refine isomorphic_distinguished _ (binaryBiproductTriangle_distinguished (D.obj y) y) _
      (Triangle.isoMk _ _ (Iso.refl _) (biprod.braiding _ _) (D.eta y).symm ?_ ?_ ?_)
    · change biprod.inr ≫ (biprod.braiding y (D.obj y)).hom = 𝟙 _ ≫ biprod.inl
      rw [Category.id_comp]
      apply biprod.hom_ext <;> simp
    · change (hyperbolicPairing y ≫ D.map biprod.inr) ≫ (D.eta y).inv =
        (biprod.braiding y (D.obj y)).hom ≫ biprod.snd
      simp [hyperbolicPairing, Preadditive.add_comp]
    · change (0 : D.obj (D.obj y) ⟶ (D.obj y)⟦(1 : ℤ)⟧) ≫ _ = (D.eta y).inv ≫ 0
      simp
  selfdual := by
    rw [dualTriangle_mor₃]
    change (0 : D.obj (D.obj y) ⟶ (D.obj y)⟦(1 : ℤ)⟧) ≫ _ =
      _ ≫ (D.map (0 : D.obj (D.obj y) ⟶ (D.obj y)⟦(1 : ℤ)⟧))⟦(1 : ℤ)⟧'
    rw [duality_map_zero, Functor.map_zero, Limits.comp_zero, Limits.zero_comp]

end LagIso

end Submission.Lib.HS304SignatureAlgebra
