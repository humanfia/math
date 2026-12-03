-- Adapted from: here:o218
-- Native symmetric cone construction and completion uniqueness developed by session x0781.
import Submission.Lib.HS304TranslatedDuality.Signs
import Submission.Lib.HS304WittBridge
import Submission.Lib.HS304CategoricalForms.SymmetricTriangle

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304TranslatedDuality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- The inverse-direction symmetric morphism associated with a symmetric
morphism into the dual. -/
def coneLagrangianArrow (D : Duality C) {X : C} (f : X ⟶ D.obj X) :
    D.obj (D.obj X) ⟶ D.obj X :=
  (D.eta X).inv ≫ f

/-- Rotate a cone triangle and identify its third object with the neighboring
dual of the first. -/
def coneLagrangianTriangle (D : Duality C) {X Z : C} (f : X ⟶ D.obj X)
    (u : D.obj X ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧) : Triangle C :=
  Triangle.mk u (δ ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧')
    (-((coneLagrangianArrow D f)⟦(1 : ℤ)⟧'))

theorem coneLagrangianTriangle_distinguished (D : Duality C) {X Z : C}
    (f : X ⟶ D.obj X) (u : D.obj X ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f u δ ∈ distTriang C) :
    coneLagrangianTriangle D f u δ ∈ distTriang C := by
  apply isomorphic_distinguished _ (rot_of_distTriang _ hT)
  refine (Triangle.isoMk (Triangle.mk f u δ).rotate (coneLagrangianTriangle D f u δ)
    (Iso.refl _) (Iso.refl _)
    ((shiftFunctor C (1 : ℤ)).mapIso (D.eta X)) ?_ ?_ ?_).symm
  · simp [coneLagrangianTriangle]
  · simp [coneLagrangianTriangle]
  · simp [coneLagrangianTriangle, coneLagrangianArrow, Functor.map_comp,
      ← Functor.map_comp_assoc]

/-- Symmetry of the original morphism gives the exact self-dual connecting
square of the rotated cone in the neighboring duality. -/
theorem coneLagrangianTriangle_selfdual (D : Duality C) (hD : D.IsExact) {X Z : C}
    (f : X ⟶ D.obj X) (hf : f = (D.eta X).hom ≫ D.map f)
    (u : D.obj X ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧) :
    (coneLagrangianTriangle D f u δ).mor₃ ≫
        (((neighborDuality D hD).eta (D.obj X)).hom)⟦(1 : ℤ)⟧' =
      ((neighborDuality D hD).dualTriangle (coneLagrangianTriangle D f u δ)).mor₃ := by
  let := D.additive
  let r := coneLagrangianArrow D f
  have hr₀ : r = D.map f := by
    change (D.eta X).inv ≫ f = D.map f
    calc
      _ = (D.eta X).inv ≫ ((D.eta X).hom ≫ D.map f) :=
        congrArg (fun z => (D.eta X).inv ≫ z) hf
      _ = _ := by simp
  have hn : f ≫ (D.eta (D.obj X)).hom = (D.eta X).hom ≫ D.map (D.map f) :=
    D.bidual.hom.naturality f
  have hr : r ≫ (D.eta (D.obj X)).hom = D.map r := by
    calc
      _ = D.map (D.map f) := by
        change ((D.eta X).inv ≫ f) ≫ (D.eta (D.obj X)).hom = _
        rw [Category.assoc, hn, Iso.inv_hom_id_assoc]
      _ = _ := congrArg (fun z => D.map z) hr₀.symm
  have hv : D.map r ≫ (dualConnectingIso D).hom.app (op (D.obj (D.obj X))) =
      (dualConnectingIso D).hom.app (op (D.obj X)) ≫
        (D.map (r⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧' :=
    (dualConnectingIso D).hom.naturality r.op
  rw [dualTriangle_mor₃]
  change (-r⟦(1 : ℤ)⟧') ≫
      (-((D.eta (D.obj X)).hom ≫
        (dualConnectingIso D).hom.app (op (D.obj (D.obj X)))))⟦(1 : ℤ)⟧' =
    (dualConnectingIso (neighborDuality D hD)).hom.app (op (D.obj X)) ≫
      ((D.map (-r⟦(1 : ℤ)⟧'))⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧'
  rw [neighborDuality_connecting]
  have hneg : D.map (-r⟦(1 : ℤ)⟧') = -D.map (r⟦(1 : ℤ)⟧') := by
    simp [Duality.map]
  simp only [hneg, Functor.map_neg, Preadditive.comp_neg,
    Preadditive.neg_comp, neg_neg]
  calc
    _ = ((r ≫ (D.eta (D.obj X)).hom) ≫
        (dualConnectingIso D).hom.app (op (D.obj (D.obj X))))⟦(1 : ℤ)⟧' := by
      simp only [Functor.map_comp, Category.assoc]
    _ = (D.map r ≫ (dualConnectingIso D).hom.app (op (D.obj (D.obj X))))⟦(1 : ℤ)⟧' := by
      rw [hr]
    _ = _ := by
      simpa only [Functor.map_comp] using congrArg (shiftFunctor C (1 : ℤ)).map hv

variable [CategoryTheory.Linear ℚ C]

/-- Apply the accepted symmetric-completion theorem to the native duality. -/
theorem exists_native_symmetric_completion (D : Duality C) (hD : D.IsExact)
    {L Z : C} (i : L ⟶ Z) (v : Z ⟶ D.obj L) (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧)
    (hT : Triangle.mk i v δ ∈ distTriang C)
    (hδ : δ ≫ ((D.eta L).hom)⟦(1 : ℤ)⟧' =
      (D.dualTriangle (Triangle.mk i v δ)).mor₃) :
    ∃ b : Z ≅ D.obj Z, b.hom = (D.eta Z).hom ≫ D.map b.hom ∧
      b.hom ≫ D.map i = v := by
  let : (parentDuality D).functor.Additive := D.additive
  let : (parentDuality D).functor.CommShift ℤ := D.commShift
  let := parentDuality_exact D hD
  exact (parentDuality D).exists_symmetric_completion i v δ hT hδ

/-- A cone on an actual symmetric morphism has a neighboring symmetric
pairing, with its specified lagrangian inclusion. -/
theorem exists_symmetricCone_pairing (D : Duality C) (hD : D.IsExact) {X Z : C}
    (f : X ⟶ D.obj X) (hf : f = (D.eta X).hom ≫ D.map f)
    (u : D.obj X ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f u δ ∈ distTriang C) :
    ∃ b : Z ≅ (neighborDuality D hD).obj Z,
      b.hom = ((neighborDuality D hD).eta Z).hom ≫ (neighborDuality D hD).map b.hom ∧
      b.hom ≫ (neighborDuality D hD).map u = δ ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧' :=
  exists_native_symmetric_completion (neighborDuality D hD) (neighborDuality_exact D hD)
    u (δ ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧') (-((coneLagrangianArrow D f)⟦(1 : ℤ)⟧'))
    (coneLagrangianTriangle_distinguished D f u δ hT)
    (coneLagrangianTriangle_selfdual D hD f hf u δ)

/-- Choose the actual neighboring symmetric form on a cone. -/
def symmetricConeForm (D : Duality C) (hD : D.IsExact) {X Z : C}
    (f : X ⟶ D.obj X) (hf : f = (D.eta X).hom ≫ D.map f)
    (u : D.obj X ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f u δ ∈ distTriang C) : (neighborDuality D hD).Form where
  obj := Z
  pairing := Classical.choose (exists_symmetricCone_pairing D hD f hf u δ hT)
  symmetric := (Classical.choose_spec (exists_symmetricCone_pairing D hD f hf u δ hT)).1

theorem symmetricConeForm_pairing_square (D : Duality C) (hD : D.IsExact) {X Z : C}
    (f : X ⟶ D.obj X) (hf : f = (D.eta X).hom ≫ D.map f)
    (u : D.obj X ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f u δ ∈ distTriang C) :
    (symmetricConeForm D hD f hf u δ hT).pairing.hom ≫ (neighborDuality D hD).map u =
      δ ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧' :=
  (Classical.choose_spec (exists_symmetricCone_pairing D hD f hf u δ hT)).2

/-- The actual ambient lagrangian of the neighboring cone form. -/
def symmetricConeLagrangian (D : Duality C) (hD : D.IsExact) {X Z : C}
    (f : X ⟶ D.obj X) (hf : f = (D.eta X).hom ≫ D.map f)
    (u : D.obj X ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f u δ ∈ distTriang C) :
    (symmetricConeForm D hD f hf u δ hT).Lagrangian := by
  refine {
    obj := D.obj X
    inclusion := u
    connecting := -((coneLagrangianArrow D f)⟦(1 : ℤ)⟧')
    distinguished := ?_
    selfdual := ?_ }
  · change Triangle.mk u
      ((symmetricConeForm D hD f hf u δ hT).pairing.hom ≫ (neighborDuality D hD).map u)
      (-((coneLagrangianArrow D f)⟦(1 : ℤ)⟧')) ∈ distTriang C
    rw [symmetricConeForm_pairing_square]
    exact coneLagrangianTriangle_distinguished D f u δ hT
  · exact coneLagrangianTriangle_selfdual D hD f hf u δ

/-- The cone form is neutral before passing to any quotient category. -/
theorem symmetricConeForm_neutral (D : Duality C) (hD : D.IsExact) {X Z : C}
    (f : X ⟶ D.obj X) (hf : f = (D.eta X).hom ≫ D.map f)
    (u : D.obj X ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f u δ ∈ distTriang C) :
    (symmetricConeForm D hD f hf u δ hT).IsNeutral :=
  ⟨symmetricConeLagrangian D hD f hf u δ hT⟩

variable [HasBinaryBiproducts C]

/-- The neighboring cone class is killed on passage to the ambient category. -/
theorem symmetricConeForm_wittClass_zero (D : Duality C) (hD : D.IsExact) {X Z : C}
    (f : X ⟶ D.obj X) (hf : f = (D.eta X).hom ≫ D.map f)
    (u : D.obj X ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f u δ ∈ distTriang C) :
    wittClass (neighborDuality D hD) (symmetricConeForm D hD f hf u δ hT) = 0 :=
  shared_class_neutral _ (symmetricConeForm_neutral D hD f hf u δ hT)

end

end Submission.Lib.HS304TranslatedDuality
