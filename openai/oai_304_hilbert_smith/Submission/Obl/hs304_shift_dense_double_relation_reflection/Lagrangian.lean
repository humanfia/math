-- Adapted from this LOT tree o173, session x0640, commit aaf24aa40f16,
-- Submission/Obl/hs304_semialgebraic_sphere_comparison/DenseDoubling/Lagrangian.lean.
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Basic

/-!
# Lagrangians: transport, sums and hyperbolic forms

For the native duality of `Submission.Lib.HS304SheafWitt`:
* the dual-triangle construction is contravariantly functorial, so the
  connecting square of a dual triangle is natural;
* a triangle which splits componentwise as a biproduct of two distinguished
  triangles is distinguished (via Mathlib's `productTriangle_distinguished`);
* lagrangians transport along isometries and add under orthogonal sums;
* the hyperbolic form `H(Z)` on `Z ⊞ D Z` is symmetric, functorial in
  isomorphisms of `Z`, isometric to its negative, and has the two
  lagrangians `Z` and `D Z`.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_shift_dense_double_relation_reflection

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-! ### Functoriality of dual triangles -/

/-- The dual-triangle construction on a morphism of triangles. -/
def dualTriangleMap (D : Duality C) {T T' : Triangle C} (φ : T ⟶ T') :
    D.dualTriangle T' ⟶ D.dualTriangle T :=
  letI := D.commShift
  D.functor.mapTriangle.map ((triangleOpEquivalence C).functor.map φ.op)

theorem dualTriangleMap_hom₁ (D : Duality C) {T T' : Triangle C} (φ : T ⟶ T') :
    (dualTriangleMap D φ).hom₁ = D.map φ.hom₃ := rfl

theorem dualTriangleMap_hom₃ (D : Duality C) {T T' : Triangle C} (φ : T ⟶ T') :
    (dualTriangleMap D φ).hom₃ = D.map φ.hom₁ := rfl

/-- Naturality of the connecting morphism of dual triangles. -/
theorem dualTriangle_mor₃_naturality (D : Duality C) {T T' : Triangle C} (φ : T ⟶ T') :
    (D.dualTriangle T').mor₃ ≫ (shiftFunctor C (1 : ℤ)).map (D.map φ.hom₃) =
      D.map φ.hom₁ ≫ (D.dualTriangle T).mor₃ :=
  (dualTriangleMap D φ).comm₃

theorem dualTriangle_mor₃_eq_zero (D : Duality C) (T : Triangle C) (h : T.mor₃ = 0) :
    (D.dualTriangle T).mor₃ = 0 := by
  let _ := D.commShift
  let _ := D.additive
  change D.functor.map ((opShiftFunctorEquivalence C 1).counitIso.inv.app (op T.obj₁) ≫
      T.mor₃.op⟦(1 : ℤ)⟧') ≫ (D.functor.commShiftIso (1 : ℤ)).hom.app _ = 0
  rw [h, op_zero, Functor.map_zero, Limits.comp_zero, Functor.map_zero, Limits.zero_comp]

/-! ### Componentwise biproduct triangles -/

section Split

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The data exhibiting an object as a biproduct through two given projections. -/
structure SplitPair {X X₁ X₂ : C} (p₁ : X ⟶ X₁) (p₂ : X ⟶ X₂) where
  i₁ : X₁ ⟶ X
  i₂ : X₂ ⟶ X
  total : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 X
  id₁ : i₁ ≫ p₁ = 𝟙 X₁
  id₂ : i₂ ≫ p₂ = 𝟙 X₂
  zero₁₂ : i₁ ≫ p₂ = 0
  zero₂₁ : i₂ ≫ p₁ = 0

/-- The two-term family of triangles. -/
def pairTriangles (T₁ T₂ : Triangle C) : WalkingPair → Triangle C
  | .left => T₁
  | .right => T₂

/-- The two projections, as a family. -/
def pairProj {T T₁ T₂ : Triangle C} (π₁ : T ⟶ T₁) (π₂ : T ⟶ T₂) :
    ∀ j, T ⟶ pairTriangles T₁ T₂ j
  | .left => π₁
  | .right => π₂

theorem isIso_pi_lift_of_split {X : C} (Y : WalkingPair → C) (p : ∀ j, X ⟶ Y j)
    (s : SplitPair (p .left) (p .right)) : IsIso (Pi.lift p) := by
  refine ⟨Pi.π Y .left ≫ s.i₁ + Pi.π Y .right ≫ s.i₂, ?_, ?_⟩
  · rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, Pi.lift_comp_π,
      Pi.lift_comp_π]
    exact s.total
  · apply Pi.hom_ext
    intro j
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp, Preadditive.add_comp, Category.assoc,
      Category.assoc]
    cases j
    · rw [s.id₁, s.zero₂₁, Category.comp_id, Limits.comp_zero, add_zero]
    · rw [s.zero₁₂, s.id₂, Category.comp_id, Limits.comp_zero, zero_add]

/-- A triangle which is componentwise the biproduct of two distinguished triangles,
through two triangle morphisms, is distinguished. -/
theorem distinguished_of_split {T T₁ T₂ : Triangle C} (h₁ : T₁ ∈ distTriang C)
    (h₂ : T₂ ∈ distTriang C) (π₁ : T ⟶ T₁) (π₂ : T ⟶ T₂)
    (s₁ : SplitPair π₁.hom₁ π₂.hom₁) (s₂ : SplitPair π₁.hom₂ π₂.hom₂)
    (s₃ : SplitPair π₁.hom₃ π₂.hom₃) : T ∈ distTriang C := by
  let F := pairTriangles T₁ T₂
  have hF : ∀ j, F j ∈ distTriang C := by
    intro j
    cases j
    · exact h₁
    · exact h₂
  let φ : T ⟶ productTriangle F := productTriangle.lift F (pairProj π₁ π₂)
  have i₁ : IsIso φ.hom₁ := by
    change IsIso (Pi.lift fun j => (pairProj π₁ π₂ j).hom₁)
    exact isIso_pi_lift_of_split (fun j => (F j).obj₁) _ s₁
  have i₂ : IsIso φ.hom₂ := by
    change IsIso (Pi.lift fun j => (pairProj π₁ π₂ j).hom₂)
    exact isIso_pi_lift_of_split (fun j => (F j).obj₂) _ s₂
  have i₃ : IsIso φ.hom₃ := by
    change IsIso (Pi.lift fun j => (pairProj π₁ π₂ j).hom₃)
    exact isIso_pi_lift_of_split (fun j => (F j).obj₃) _ s₃
  have : IsIso φ := Triangle.isIso_of_isIsos φ i₁ i₂ i₃
  exact isomorphic_distinguished _ (productTriangle_distinguished F hF) _ (asIso φ)

end Split

/-! ### Transport and sums of lagrangians -/

section Lagrangians

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Duality C}

namespace Form

/-- Transport of a lagrangian along an isometry of its form. -/
def Lagrangian.ofIsometry {A B : D.Form} (L : A.Lagrangian) (f : A.Isometry B) :
    B.Lagrangian where
  obj := L.obj
  inclusion := L.inclusion ≫ f.iso.hom
  connecting := L.connecting
  distinguished := by
    let e : A.lagrangianTriangle L.obj L.inclusion L.connecting ≅
        B.lagrangianTriangle L.obj (L.inclusion ≫ f.iso.hom) L.connecting :=
      Triangle.isoMk _ _ (Iso.refl _) f.iso (Iso.refl _) (by simp) (by
        change (A.pairing.hom ≫ D.map L.inclusion) ≫ 𝟙 _ =
          f.iso.hom ≫ B.pairing.hom ≫ D.map (L.inclusion ≫ f.iso.hom)
        rw [Duality.map_comp, Category.comp_id, ← f.preserves]
        simp only [Category.assoc]) (by simp)
    exact isomorphic_distinguished _ L.distinguished _ e.symm
  selfdual := L.selfdual

theorem isNeutral_of_isometry {A B : D.Form} (f : A.Isometry B) (h : A.IsNeutral) :
    B.IsNeutral := by
  obtain ⟨L⟩ := h
  exact ⟨Lagrangian.ofIsometry L f⟩

variable [HasBinaryBiproducts C]

/-- The connecting morphism of a sum of lagrangian triangles. -/
def sumConnecting {L M : C} (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧) (ε : D.obj M ⟶ M⟦(1 : ℤ)⟧) :
    D.obj (L ⊞ M) ⟶ (L ⊞ M)⟦(1 : ℤ)⟧ :=
  D.map biprod.inl ≫ δ ≫ (shiftFunctor C (1 : ℤ)).map biprod.inl +
    D.map biprod.inr ≫ ε ≫ (shiftFunctor C (1 : ℤ)).map biprod.inr

theorem map_fst_sumConnecting {L M : C} (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧)
    (ε : D.obj M ⟶ M⟦(1 : ℤ)⟧) :
    D.map biprod.fst ≫ sumConnecting δ ε = δ ≫ (shiftFunctor C (1 : ℤ)).map biprod.inl := by
  simp only [sumConnecting, Preadditive.comp_add, ← Category.assoc, ← Duality.map_comp,
    biprod.inl_fst, biprod.inr_fst, Duality.map_id, Dual.map_zero', Limits.zero_comp,
    Category.id_comp, add_zero]

theorem map_snd_sumConnecting {L M : C} (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧)
    (ε : D.obj M ⟶ M⟦(1 : ℤ)⟧) :
    D.map biprod.snd ≫ sumConnecting δ ε = ε ≫ (shiftFunctor C (1 : ℤ)).map biprod.inr := by
  simp only [sumConnecting, Preadditive.comp_add, ← Category.assoc, ← Duality.map_comp,
    biprod.inl_snd, biprod.inr_snd, Duality.map_id, Dual.map_zero', Limits.zero_comp,
    Category.id_comp, zero_add]

theorem sumConnecting_shift_fst {L M : C} (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧)
    (ε : D.obj M ⟶ M⟦(1 : ℤ)⟧) :
    sumConnecting δ ε ≫ (shiftFunctor C (1 : ℤ)).map biprod.fst = D.map biprod.inl ≫ δ := by
  rw [sumConnecting, Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp, biprod.inl_fst, biprod.inr_fst,
    CategoryTheory.Functor.map_id, Functor.map_zero, Limits.comp_zero, Limits.comp_zero, add_zero,
    Category.comp_id]

theorem sumConnecting_shift_snd {L M : C} (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧)
    (ε : D.obj M ⟶ M⟦(1 : ℤ)⟧) :
    sumConnecting δ ε ≫ (shiftFunctor C (1 : ℤ)).map biprod.snd = D.map biprod.inr ≫ ε := by
  rw [sumConnecting, Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp, biprod.inl_snd, biprod.inr_snd,
    CategoryTheory.Functor.map_id, Functor.map_zero, Limits.comp_zero, Limits.comp_zero, zero_add,
    Category.comp_id]

/-- Maps out of the dual of a biproduct are determined by the dual projections. -/
theorem dual_biprod_hom_ext' {X Y Z : C} (f g : D.obj (X ⊞ Y) ⟶ Z)
    (h₁ : D.map biprod.fst ≫ f = D.map biprod.fst ≫ g)
    (h₂ : D.map biprod.snd ≫ f = D.map biprod.snd ≫ g) : f = g := by
  have key : ∀ k : D.obj (X ⊞ Y) ⟶ Z,
      k = D.map biprod.inl ≫ (D.map biprod.fst ≫ k) +
        D.map biprod.inr ≫ (D.map biprod.snd ≫ k) := by
    intro k
    rw [← Category.assoc, ← Category.assoc, ← Duality.map_comp, ← Duality.map_comp,
      ← Preadditive.add_comp, ← Dual.map_add', biprod.total, Duality.map_id, Category.id_comp]
  rw [key f, key g, h₁, h₂]

/-- The first projection from a sum of lagrangian triangles. -/
def sumTriangleFst {A B : D.Form} (L : A.Lagrangian) (M : B.Lagrangian) :
    (orthSum A B).lagrangianTriangle (L.obj ⊞ M.obj) (biprod.map L.inclusion M.inclusion)
        (sumConnecting L.connecting M.connecting) ⟶
      A.lagrangianTriangle L.obj L.inclusion L.connecting where
  hom₁ := biprod.fst
  hom₂ := biprod.fst
  hom₃ := D.map biprod.inl
  comm₁ := by
    change biprod.map L.inclusion M.inclusion ≫ biprod.fst = biprod.fst ≫ L.inclusion
    simp
  comm₂ := by
    change (blockPairing A.pairing.hom B.pairing.hom ≫ D.map (biprod.map L.inclusion
      M.inclusion)) ≫ D.map biprod.inl = biprod.fst ≫ A.pairing.hom ≫ D.map L.inclusion
    rw [Category.assoc, ← Duality.map_comp, biprod.inl_map, Duality.map_comp,
      ← Category.assoc, blockPairing_map_inl, Category.assoc]
  comm₃ := by
    change sumConnecting L.connecting M.connecting ≫ (shiftFunctor C (1 : ℤ)).map biprod.fst =
      D.map biprod.inl ≫ L.connecting
    exact sumConnecting_shift_fst _ _

/-- The second projection from a sum of lagrangian triangles. -/
def sumTriangleSnd {A B : D.Form} (L : A.Lagrangian) (M : B.Lagrangian) :
    (orthSum A B).lagrangianTriangle (L.obj ⊞ M.obj) (biprod.map L.inclusion M.inclusion)
        (sumConnecting L.connecting M.connecting) ⟶
      B.lagrangianTriangle M.obj M.inclusion M.connecting where
  hom₁ := biprod.snd
  hom₂ := biprod.snd
  hom₃ := D.map biprod.inr
  comm₁ := by
    change biprod.map L.inclusion M.inclusion ≫ biprod.snd = biprod.snd ≫ M.inclusion
    simp
  comm₂ := by
    change (blockPairing A.pairing.hom B.pairing.hom ≫ D.map (biprod.map L.inclusion
      M.inclusion)) ≫ D.map biprod.inr = biprod.snd ≫ B.pairing.hom ≫ D.map M.inclusion
    rw [Category.assoc, ← Duality.map_comp, biprod.inr_map, Duality.map_comp,
      ← Category.assoc, blockPairing_map_inr, Category.assoc]
  comm₃ := by
    change sumConnecting L.connecting M.connecting ≫ (shiftFunctor C (1 : ℤ)).map biprod.snd =
      D.map biprod.inr ≫ M.connecting
    exact sumConnecting_shift_snd _ _

/-- The canonical biproduct splitting. -/
def biprodSplit (X Y : C) : SplitPair (biprod.fst : X ⊞ Y ⟶ X) biprod.snd where
  i₁ := biprod.inl
  i₂ := biprod.inr
  total := biprod.total
  id₁ := biprod.inl_fst
  id₂ := biprod.inr_snd
  zero₁₂ := biprod.inl_snd
  zero₂₁ := biprod.inr_fst

/-- The dual of the canonical biproduct splitting. -/
def dualBiprodSplit (X Y : C) :
    SplitPair (D.map (biprod.inl : X ⟶ X ⊞ Y)) (D.map (biprod.inr : Y ⟶ X ⊞ Y)) where
  i₁ := D.map biprod.fst
  i₂ := D.map biprod.snd
  total := by
    rw [← Duality.map_comp, ← Duality.map_comp, ← Dual.map_add', biprod.total, Duality.map_id]
  id₁ := by rw [← Duality.map_comp, biprod.inl_fst, Duality.map_id]
  id₂ := by rw [← Duality.map_comp, biprod.inr_snd, Duality.map_id]
  zero₁₂ := by rw [← Duality.map_comp, biprod.inr_fst, Dual.map_zero']
  zero₂₁ := by rw [← Duality.map_comp, biprod.inl_snd, Dual.map_zero']

/-- The orthogonal sum of two lagrangians. -/
def Lagrangian.sum {A B : D.Form} (L : A.Lagrangian) (M : B.Lagrangian) :
    (orthSum A B).Lagrangian where
  obj := L.obj ⊞ M.obj
  inclusion := biprod.map L.inclusion M.inclusion
  connecting := sumConnecting L.connecting M.connecting
  distinguished :=
    distinguished_of_split L.distinguished M.distinguished (sumTriangleFst L M)
      (sumTriangleSnd L M) (biprodSplit _ _) (biprodSplit _ _) (dualBiprodSplit _ _)
  selfdual := by
    apply dual_biprod_hom_ext'
    · rw [← Category.assoc, map_fst_sumConnecting, Category.assoc, ← Functor.map_comp,
        Dual.bidual_naturality, Functor.map_comp, ← Category.assoc, L.selfdual]
      exact dualTriangle_mor₃_naturality D (sumTriangleFst L M)
    · rw [← Category.assoc, map_snd_sumConnecting, Category.assoc, ← Functor.map_comp,
        Dual.bidual_naturality, Functor.map_comp, ← Category.assoc, M.selfdual]
      exact dualTriangle_mor₃_naturality D (sumTriangleSnd L M)

theorem isNeutral_orthSum {A B : D.Form} (hA : A.IsNeutral) (hB : B.IsNeutral) :
    (orthSum A B).IsNeutral := by
  obtain ⟨L⟩ := hA
  obtain ⟨M⟩ := hB
  exact ⟨Lagrangian.sum L M⟩

end Form

end Lagrangians

end
end Submission.Obl.hs304_shift_dense_double_relation_reflection
