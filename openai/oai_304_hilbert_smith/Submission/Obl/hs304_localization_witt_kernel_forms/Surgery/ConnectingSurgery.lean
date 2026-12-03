-- Adapted from this LOT tree, obligation o238, session x0851,
-- commit 1c0dd9ac26bc37f9075242a29b5c56c8be225161, file Submission/Obl/hs304_localization_sublagrangian_reduction/ConnectingSurgery.lean.
-- Original provenance comments are retained below.
-- Connecting-map definitions and completion adapted from this LOT tree,
-- o185 session x0669, commit e75bd09,
-- Submission/Obl/hs304_open_support_witt_exactness/ConnectingTranspose.lean.
-- The surgery fixed-point argument at the end is by o238 session x0928.
import Submission.Lib.HS304WittBridge
import Submission.Lib.HS304CategoricalForms.SymmetricTriangle

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_localization_witt_kernel_forms.Surgery

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open scoped ZeroObject

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] (D : Duality C)

private abbrev surgeryCategoricalDuality :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentDuality D

local instance : D.functor.Additive := D.additive
local instance : (surgeryCategoricalDuality D).functor.Additive := D.additive
local instance : (surgeryCategoricalDuality D).functor.CommShift ℤ := D.commShift

/-- The zero-middle triangle isolates the transpose on a connecting morphism. -/
noncomputable def connectingTriangle (L M : C) (δ : D.obj L ⟶ M⟦(1 : ℤ)⟧) : Triangle C :=
  Triangle.mk (0 : M ⟶ 0) (0 : 0 ⟶ D.obj L) δ

/-- Transpose a connecting morphism, with the chosen duality and shift signs. -/
noncomputable def connectingTranspose {L M : C} (δ : D.obj L ⟶ M⟦(1 : ℤ)⟧) :
    D.obj M ⟶ L⟦(1 : ℤ)⟧ :=
  (D.dualTriangle (connectingTriangle D L M δ)).mor₃ ≫
    (shiftFunctor C (1 : ℤ)).map (D.eta L).inv

omit [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
theorem connectingTranspose_pre_dual {L L' M : C} (r : L ⟶ L')
    (δ : D.obj L ⟶ M⟦(1 : ℤ)⟧) :
    connectingTranspose D (D.map r ≫ δ) =
      connectingTranspose D δ ≫ (shiftFunctor C (1 : ℤ)).map r := by
  let K := connectingTriangle D L M δ
  let K' := connectingTriangle D L' M (D.map r ≫ δ)
  let φ : K' ⟶ K := {
    hom₁ := 𝟙 M
    hom₂ := 𝟙 (0 : C)
    hom₃ := D.map r
    comm₁ := by change (0 : M ⟶ 0) ≫ 𝟙 _ = 𝟙 _ ≫ 0; simp
    comm₂ := by change (0 : 0 ⟶ D.obj L') ≫ D.map r = 𝟙 _ ≫ 0; simp
    comm₃ := by
      change (D.map r ≫ δ) ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 M) = D.map r ≫ δ
      rw [(shiftFunctor C (1 : ℤ)).map_id, Category.comp_id] }
  let μ : D.obj M ⟶ (D.obj (D.obj L))⟦(1 : ℤ)⟧ := (D.dualTriangle K).mor₃
  let μ' : D.obj M ⟶ (D.obj (D.obj L'))⟦(1 : ℤ)⟧ := (D.dualTriangle K').mor₃
  have h := ((surgeryCategoricalDuality D).dualTriangleFunctor.map φ.op).comm₃
  change μ ≫ (shiftFunctor C (1 : ℤ)).map (D.map (D.map r)) = D.map (𝟙 M) ≫ μ' at h
  rw [D.map_id] at h
  have hμ : μ' = μ ≫ (shiftFunctor C (1 : ℤ)).map (D.map (D.map r)) :=
    (Category.id_comp μ').symm.trans h.symm
  have hη : D.map (D.map r) ≫ (D.eta L').inv = (D.eta L).inv ≫ r :=
    D.bidual.inv.naturality r
  change μ' ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L').inv =
    (μ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).inv) ≫
      (shiftFunctor C (1 : ℤ)).map r
  rw [hμ]
  simpa only [CategoryTheory.Functor.map_comp, Category.assoc] using
    congrArg (fun q => μ ≫ (shiftFunctor C (1 : ℤ)).map q) hη

omit [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- The fixed-point equation is exactly the connecting square in the
definition of an actual triangular lagrangian. -/
theorem connectingTranspose_fixed_iff {L : C} (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧) :
    connectingTranspose D δ = δ ↔
      δ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom =
        (D.dualTriangle (connectingTriangle D L L δ)).mor₃ := by
  let H := (shiftFunctor C (1 : ℤ)).mapIso (D.eta L)
  constructor
  · intro h
    calc
      _ = connectingTranspose D δ ≫ H.hom := by rw [h]; rfl
      _ = _ := by
        change ((D.dualTriangle (connectingTriangle D L L δ)).mor₃ ≫ H.inv) ≫ H.hom = _
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro h
    change (D.dualTriangle (connectingTriangle D L L δ)).mor₃ ≫ H.inv = δ
    change δ ≫ H.hom = _ at h
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A symmetric connecting map completes to a nonsingular neutral form,
with that exact first object and connecting morphism. -/
theorem exists_neutral_of_connecting [HasBinaryBiproducts C] [Linear ℚ C] (hD : D.IsExact) {L : C}
    (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧) (hδ : connectingTranspose D δ = δ) :
    ∃ (A : D.Form) (i : L ⟶ A.obj),
      A.lagrangianTriangle L i δ ∈ distTriang C ∧
      δ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom =
        (D.dualTriangle (A.lagrangianTriangle L i δ)).mor₃ ∧ A.IsNeutral := by
  let := Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentDuality_exact D hD
  obtain ⟨X, i, v, hT⟩ := distinguished_cocone_triangle₂ δ
  have hd : δ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom =
      (D.dualTriangle (Triangle.mk i v δ)).mor₃ :=
    (connectingTranspose_fixed_iff D δ).mp hδ
  obtain ⟨b, hb, hv⟩ := (surgeryCategoricalDuality D).exists_symmetric_completion i v δ hT hd
  change b.hom ≫ D.map i = v at hv
  let A : D.Form := ⟨X, b, hb⟩
  have hA : A.lagrangianTriangle L i δ ∈ distTriang C := by
    change Triangle.mk i (b.hom ≫ D.map i) δ ∈ distTriang C
    rw [hv]
    exact hT
  exact ⟨A, i, hA, hd, ⟨{
    obj := L
    inclusion := i
    connecting := δ
    distinguished := hA
    selfdual := hd }⟩⟩


/-- Dualizing the connecting map once more is governed by the exact
biduality square, independently of the other two arrows of the triangle. -/
theorem connectingTranspose_dualTriangle_mor₃ (hD : D.IsExact) (T : Triangle C) :
    connectingTranspose D (D.dualTriangle T).mor₃ =
      (D.eta T.obj₃).inv ≫ T.mor₃ := by
  change (D.dualTriangle (D.dualTriangle T)).mor₃ ≫
      (shiftFunctor C (1 : ℤ)).map (D.eta T.obj₁).inv = _
  calc
    _ = (D.eta T.obj₃).inv ≫
        ((D.eta T.obj₃).hom ≫ (D.dualTriangle (D.dualTriangle T)).mor₃) ≫
          (shiftFunctor C (1 : ℤ)).map (D.eta T.obj₁).inv := by simp
    _ = (D.eta T.obj₃).inv ≫
        (T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta T.obj₁).hom) ≫
          (shiftFunctor C (1 : ℤ)).map (D.eta T.obj₁).inv := by rw [hD.2 T]
    _ = _ := by
      simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id]
      rw [(shiftFunctor C (1 : ℤ)).map_id, Category.comp_id]

/-- The third square of a symmetric triangle morphism makes the surgery
connecting map symmetric. Only the transpose identity on the endpoints is
needed; no assertion about an enhanced cone is used here. -/
theorem surgeryConnecting_fixed (hD : D.IsExact) (T : Triangle C)
    (s : T ⟶ D.dualTriangle T)
    (hs : s.hom₃ = (D.eta T.obj₃).hom ≫ D.map s.hom₁) :
    connectingTranspose D ((D.eta T.obj₃).inv ≫ T.mor₃ ≫
      (shiftFunctor C (1 : ℤ)).map s.hom₁) =
      (D.eta T.obj₃).inv ≫ T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map s.hom₁ := by
  have hδ : (D.eta T.obj₃).inv ≫ T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map s.hom₁ =
      D.map s.hom₁ ≫ (D.dualTriangle T).mor₃ := by
    calc
      _ = (D.eta T.obj₃).inv ≫ (s.hom₃ ≫ (D.dualTriangle T).mor₃) :=
        congrArg (fun f => (D.eta T.obj₃).inv ≫ f) s.comm₃
      _ = _ := by simp only [hs, Category.assoc, Iso.inv_hom_id_assoc]
  calc
    _ = connectingTranspose D (D.map s.hom₁ ≫ (D.dualTriangle T).mor₃) :=
      congrArg (connectingTranspose D) hδ
    _ = connectingTranspose D (D.dualTriangle T).mor₃ ≫
        (shiftFunctor C (1 : ℤ)).map s.hom₁ :=
      connectingTranspose_pre_dual D s.hom₁ (D.dualTriangle T).mor₃
    _ = _ := by rw [connectingTranspose_dualTriangle_mor₃ D hD, Category.assoc]

/-- The symmetric triangle morphism supplies an actual neutral completion
with lagrangian the dual of its third object and with the exact surgery
connecting map. -/
theorem exists_neutral_surgery [HasBinaryBiproducts C] [Linear ℚ C]
    (hD : D.IsExact) (T : Triangle C) (s : T ⟶ D.dualTriangle T)
    (hs : s.hom₃ = (D.eta T.obj₃).hom ≫ D.map s.hom₁) :
    ∃ (N : D.Form) (r : D.obj T.obj₃ ⟶ N.obj),
      N.lagrangianTriangle (D.obj T.obj₃) r
        ((D.eta T.obj₃).inv ≫ T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map s.hom₁)
          ∈ distTriang C ∧ N.IsNeutral := by
  obtain ⟨N, r, hN, hδ, hneutral⟩ := exists_neutral_of_connecting D hD _
    (surgeryConnecting_fixed D hD T s hs)
  exact ⟨N, r, hN, hneutral⟩

end Submission.Obl.hs304_localization_witt_kernel_forms.Surgery
