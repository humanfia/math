-- Adapted from this LOT tree, obligation o237, session x0850,
-- commit be8f73a5c5bfd73435b5b07da65fce22f4a45079, file Submission/Obl/hs304_localization_neutral_form_lift/ConnectingTranspose.lean.
-- Original provenance comments are retained below.
-- Adapted from this LOT tree, o185, session x0669, commit 2cb23d3.
-- Source: Submission/Obl/hs304_open_support_witt_exactness/ConnectingTranspose.lean.
-- This helper was unaccepted when adapted; imports are accepted libraries and local helpers.
import Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift.FormsBridge

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open scoped ZeroObject

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] (D : Duality C)

local instance : D.functor.Additive := D.additive
local instance : (categoricalDuality D).functor.Additive := D.additive
local instance : (categoricalDuality D).functor.CommShift ℤ := D.commShift

/-- The zero-middle triangle isolates the transpose on a connecting morphism. -/
noncomputable def connectingTriangle (L M : C) (δ : D.obj L ⟶ M⟦(1 : ℤ)⟧) : Triangle C :=
  Triangle.mk (0 : M ⟶ 0) (0 : 0 ⟶ D.obj L) δ

/-- Transpose a connecting morphism, with the chosen duality and shift signs. -/
noncomputable def connectingTranspose {L M : C} (δ : D.obj L ⟶ M⟦(1 : ℤ)⟧) :
    D.obj M ⟶ L⟦(1 : ℤ)⟧ :=
  (D.dualTriangle (connectingTriangle D L M δ)).mor₃ ≫
    (shiftFunctor C (1 : ℤ)).map (D.eta L).inv

/-- Exact biduality makes the connecting transpose an involution. -/
theorem connectingTranspose_twice (hD : D.IsExact) {L M : C}
    (δ : D.obj L ⟶ M⟦(1 : ℤ)⟧) :
    connectingTranspose D (connectingTranspose D δ) = δ := by
  let K := connectingTriangle D L M δ
  let K' := connectingTriangle D M L (connectingTranspose D δ)
  have hD0 : IsZero (D.obj (0 : C)) :=
    Functor.map_isZero D.functor (isZero_zero C).op
  let e : K' ≅ D.dualTriangle K := Triangle.isoMk _ _ (D.eta L)
    ((isZero_zero C).iso hD0) (Iso.refl _) (by
      change (0 : L ⟶ 0) ≫ _ = _ ≫ D.map (0 : 0 ⟶ D.obj L)
      simp [Duality.map]) (by
      change (0 : 0 ⟶ D.obj M) ≫ 𝟙 _ = _ ≫ D.map (0 : M ⟶ 0)
      simp [Duality.map]) (by
      change ((D.dualTriangle K).mor₃ ≫
          (shiftFunctor C (1 : ℤ)).map (D.eta L).inv) ≫
            (shiftFunctor C (1 : ℤ)).map (D.eta L).hom =
        𝟙 _ ≫ (D.dualTriangle K).mor₃
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.comp_id, Category.id_comp])
  let ψ : D.dualTriangle (D.dualTriangle K) ⟶ D.dualTriangle K' :=
    (categoricalDuality D).dualTriangleFunctor.map e.hom.op
  have hψ : (D.dualTriangle (D.dualTriangle K)).mor₃ =
      D.map (D.eta L).hom ≫ (D.dualTriangle K').mor₃ := by
    have h := ψ.comm₃
    change (D.dualTriangle (D.dualTriangle K)).mor₃ ≫
        (shiftFunctor C (1 : ℤ)).map (D.map (𝟙 (D.obj M))) =
      D.map (D.eta L).hom ≫ (D.dualTriangle K').mor₃ at h
    have hid : (shiftFunctor C (1 : ℤ)).map (D.map (𝟙 (D.obj M))) =
        𝟙 ((D.obj (D.obj M))⟦(1 : ℤ)⟧) := by
      rw [D.map_id]
      exact (shiftFunctor C (1 : ℤ)).map_id _
    rw [hid] at h
    exact (Category.comp_id _).symm.trans h
  have ht : δ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta M).hom =
      (D.dualTriangle K').mor₃ := by
    calc
      _ = (D.eta (D.obj L)).hom ≫ (D.dualTriangle (D.dualTriangle K)).mor₃ := hD.2 K
      _ = (D.eta (D.obj L)).hom ≫ D.map (D.eta L).hom ≫
          (D.dualTriangle K').mor₃ := by rw [hψ]
      _ = _ := by
        rw [← Category.assoc, D.coherence]
        exact Category.id_comp _
  change (D.dualTriangle K').mor₃ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta M).inv = δ
  rw [← ht, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

omit [Pretriangulated C] in
theorem connectingTranspose_zero (L M : C) :
    connectingTranspose D (0 : D.obj L ⟶ M⟦(1 : ℤ)⟧) = 0 := by
  have h := (categoricalDuality D).dualTriangle_mor₃_zero
    (connectingTriangle D L M (0 : D.obj L ⟶ M⟦(1 : ℤ)⟧)) rfl
  exact (congrArg (fun f => f ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).inv) h).trans zero_comp

omit [Pretriangulated C] in
theorem connectingTranspose_add {L M : C} (δ ε : D.obj L ⟶ M⟦(1 : ℤ)⟧) :
    connectingTranspose D (δ + ε) = connectingTranspose D δ + connectingTranspose D ε := by
  simp [connectingTranspose, connectingTriangle, Duality.dualTriangle,
    TriangleOpEquivalence.functor, Functor.mapTriangle, Preadditive.add_comp,
    Preadditive.comp_add]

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
  have h := ((categoricalDuality D).dualTriangleFunctor.map φ.op).comm₃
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
theorem connectingTranspose_post_shift {L M M' : C} (t : M ⟶ M')
    (δ : D.obj L ⟶ M⟦(1 : ℤ)⟧) :
    connectingTranspose D (δ ≫ (shiftFunctor C (1 : ℤ)).map t) =
      D.map t ≫ connectingTranspose D δ := by
  let K := connectingTriangle D L M δ
  let K' := connectingTriangle D L M' (δ ≫ (shiftFunctor C (1 : ℤ)).map t)
  let φ : K ⟶ K' := {
    hom₁ := t
    hom₂ := 𝟙 (0 : C)
    hom₃ := 𝟙 (D.obj L)
    comm₁ := by change (0 : M ⟶ 0) ≫ 𝟙 _ = t ≫ 0; simp
    comm₂ := by change (0 : 0 ⟶ D.obj L) ≫ 𝟙 _ = 𝟙 _ ≫ 0; simp
    comm₃ := by
      change δ ≫ (shiftFunctor C (1 : ℤ)).map t =
        𝟙 (D.obj L) ≫ (δ ≫ (shiftFunctor C (1 : ℤ)).map t)
      rw [Category.id_comp] }
  let μ : D.obj M ⟶ (D.obj (D.obj L))⟦(1 : ℤ)⟧ := (D.dualTriangle K).mor₃
  let μ' : D.obj M' ⟶ (D.obj (D.obj L))⟦(1 : ℤ)⟧ := (D.dualTriangle K').mor₃
  have h := ((categoricalDuality D).dualTriangleFunctor.map φ.op).comm₃
  change μ' ≫ (shiftFunctor C (1 : ℤ)).map (D.map (𝟙 (D.obj L))) = D.map t ≫ μ at h
  have hid : (shiftFunctor C (1 : ℤ)).map (D.map (𝟙 (D.obj L))) =
      𝟙 ((D.obj (D.obj L))⟦(1 : ℤ)⟧) := by
    rw [D.map_id]
    exact (shiftFunctor C (1 : ℤ)).map_id _
  rw [hid] at h
  have hμ : μ' = D.map t ≫ μ := (Category.comp_id μ').symm.trans h
  change μ' ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).inv =
    D.map t ≫ (μ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).inv)
  rw [hμ, Category.assoc]

omit [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
theorem connectingTranspose_congruence {L L' : C} (r : L ⟶ L')
    (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧) :
    connectingTranspose D (D.map r ≫ δ ≫ (shiftFunctor C (1 : ℤ)).map r) =
      D.map r ≫ connectingTranspose D δ ≫ (shiftFunctor C (1 : ℤ)).map r := by
  rw [connectingTranspose_pre_dual, connectingTranspose_post_shift, Category.assoc]

noncomputable def connectingTransposeHom (L M : C) :
    (D.obj L ⟶ M⟦(1 : ℤ)⟧) →+ (D.obj M ⟶ L⟦(1 : ℤ)⟧) where
  toFun := connectingTranspose D
  map_zero' := connectingTranspose_zero D L M
  map_add' := connectingTranspose_add D

omit [Pretriangulated C] in
theorem connectingTranspose_smul [Linear ℚ C] {L M : C}
    (r : ℚ) (δ : D.obj L ⟶ M⟦(1 : ℤ)⟧) :
    connectingTranspose D (r • δ) = r • connectingTranspose D δ :=
  (connectingTransposeHom D L M).toRatLinearMap.map_smul r δ

noncomputable def symmetrizeConnecting [Linear ℚ C] {L : C}
    (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧) : D.obj L ⟶ L⟦(1 : ℤ)⟧ :=
  (1 / 2 : ℚ) • (δ + connectingTranspose D δ)

theorem symmetrizeConnecting_fixed [Linear ℚ C] (hD : D.IsExact) {L : C}
    (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧) :
    connectingTranspose D (symmetrizeConnecting D δ) = symmetrizeConnecting D δ := by
  simp only [symmetrizeConnecting, connectingTranspose_smul, connectingTranspose_add,
    connectingTranspose_twice D hD]
  rw [add_comm]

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
  let := categoricalExact D hD
  obtain ⟨X, i, v, hT⟩ := distinguished_cocone_triangle₂ δ
  have hd : δ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta L).hom =
      (D.dualTriangle (Triangle.mk i v δ)).mor₃ :=
    (connectingTranspose_fixed_iff D δ).mp hδ
  obtain ⟨b, hb, hv⟩ := (categoricalDuality D).exists_symmetric_completion i v δ hT hd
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

end Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift
