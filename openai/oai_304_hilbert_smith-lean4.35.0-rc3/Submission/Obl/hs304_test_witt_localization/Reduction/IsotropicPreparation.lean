-- Adapted from LOT tree oai_304_hilbert_smith, obligation o238, session x0851,
-- commit d8a80319012a12eaf8b3472bda8bc7309a5ba842, file Submission/Obl/hs304_localization_sublagrangian_reduction/IsotropicPreparation.lean.
-- Original same-tree source credits below are retained unchanged.
-- Symmetric triangle averaging adapted from this LOT
-- tree, o185 session x0669, commit e75bd09, file
-- Submission/Obl/hs304_open_support_witt_exactness/SelfdualTriangles.lean
-- Split-lagrangian preparation is by o238 session x0928.
import Submission.Lib.HS304WittBridge
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Lagrangian

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_test_witt_localization.Reduction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt

universe u v u' v'

section SymmetricTriangle

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C] (D : Duality C)

private abbrev preparationCategoricalDuality :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentDuality D

theorem cross_transpose_transpose {X Y : C} (f : X ⟶ D.obj Y) :
    (D.eta X).hom ≫ D.map ((D.eta Y).hom ≫ D.map f) = f := by
  rw [D.map_comp, ← Category.assoc,
    ← show f ≫ (D.eta (D.obj Y)).hom = (D.eta X).hom ≫ D.map (D.map f) from
      D.bidual.hom.naturality f,
    Category.assoc, D.coherence]
  exact Category.comp_id f

/-- Transposition acts on full triangle morphisms, including their connecting square. -/
noncomputable def transposeTriangleMorphism (hD : D.IsExact)
    {T : Triangle C} (φ : T ⟶ D.dualTriangle T) : T ⟶ D.dualTriangle T := by
  letI : (preparationCategoricalDuality D).functor.Additive := D.additive
  letI : (preparationCategoricalDuality D).functor.CommShift ℤ := D.commShift
  letI := Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentDuality_exact D hD
  exact ((preparationCategoricalDuality D).bidualTriangleIso T).hom ≫
    (preparationCategoricalDuality D).dualTriangleFunctor.map φ.op

theorem transposeTriangleMorphism_hom₁ (hD : D.IsExact)
    {T : Triangle C} (φ : T ⟶ D.dualTriangle T) :
    (transposeTriangleMorphism D hD φ).hom₁ = (D.eta T.obj₁).hom ≫ D.map φ.hom₃ := rfl

theorem transposeTriangleMorphism_hom₂ (hD : D.IsExact)
    {T : Triangle C} (φ : T ⟶ D.dualTriangle T) :
    (transposeTriangleMorphism D hD φ).hom₂ = (D.eta T.obj₂).hom ≫ D.map φ.hom₂ := rfl

theorem transposeTriangleMorphism_hom₃ (hD : D.IsExact)
    {T : Triangle C} (φ : T ⟶ D.dualTriangle T) :
    (transposeTriangleMorphism D hD φ).hom₃ = (D.eta T.obj₃).hom ≫ D.map φ.hom₁ := rfl

variable [Linear ℚ C]

theorem average_cross_symmetric {X Y : C} (a : X ⟶ D.obj Y) (c : Y ⟶ D.obj X) :
    (1 / 2 : ℚ) • (a + (D.eta X).hom ≫ D.map c) =
      (D.eta X).hom ≫ D.map ((1 / 2 : ℚ) • (c + (D.eta Y).hom ≫ D.map a)) := by
  letI := D.additive
  have smulD {X Y : C} (r : ℚ) (f : X ⟶ Y) : D.map (r • f) = r • D.map f := by
    let μ : (X ⟶ Y) →+ (D.obj Y ⟶ D.obj X) := {
      toFun := D.map
      map_zero' := D.functor.map_zero _ _
      map_add' := by intro f g; exact D.functor.map_add }
    exact μ.toRatLinearMap.map_smul r f
  have addD {X Y : C} (f g : X ⟶ Y) : D.map (f + g) = D.map f + D.map g :=
    D.functor.map_add
  rw [smulD, Linear.comp_smul, addD, Preadditive.comp_add,
    cross_transpose_transpose D a, add_comm]

/-- An isotropic arrow admits a self-dual morphism from its cone triangle to
the dual triangle whose middle component is the given symmetric pairing. -/
theorem symmetric_isotropic_triangle (hD : D.IsExact)
    (T : Triangle C) (hT : T ∈ distTriang C)
    (α : T.obj₂ ⟶ D.obj T.obj₂)
    (hα : α = (D.eta T.obj₂).hom ≫ D.map α)
    (hi : T.mor₁ ≫ α ≫ D.map T.mor₁ = 0) :
    ∃ φ : T ⟶ D.dualTriangle T,
      φ.hom₂ = α ∧
      φ.hom₁ = (D.eta T.obj₁).hom ≫ D.map φ.hom₃ ∧
      φ.hom₃ = (D.eta T.obj₃).hom ≫ D.map φ.hom₁ := by
  letI := D.additive
  obtain ⟨c, hc⟩ := T.yoneda_exact₂ hT (α ≫ D.map T.mor₁) hi
  obtain ⟨a, ha, hδ⟩ := complete_distinguished_triangle_morphism₁
    T (D.dualTriangle T) hT (hD.1 T hT) α c hc.symm
  let a₀ : T.obj₁ ⟶ D.obj T.obj₃ := a
  let φ : T ⟶ D.dualTriangle T := {
    hom₁ := a₀
    hom₂ := α
    hom₃ := c
    comm₁ := ha
    comm₂ := hc.symm
    comm₃ := hδ }
  let ψ := transposeTriangleMorphism D hD φ
  let σ : T ⟶ D.dualTriangle T := (1 / 2 : ℚ) • (φ + ψ)
  have hσ₁ : σ.hom₁ = (1 / 2 : ℚ) • (a₀ + (D.eta T.obj₁).hom ≫ D.map c) := rfl
  have hσ₂ : σ.hom₂ = (1 / 2 : ℚ) • (α + (D.eta T.obj₂).hom ≫ D.map α) := rfl
  have hσ₃ : σ.hom₃ = (1 / 2 : ℚ) • (c + (D.eta T.obj₃).hom ≫ D.map a₀) := rfl
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [hσ₂, ← hα, ← two_smul ℚ, smul_smul]
    norm_num
  · rw [hσ₁, hσ₃]
    exact average_cross_symmetric D a₀ c
  · rw [hσ₁, hσ₃]
    exact average_cross_symmetric D c a₀

end SymmetricTriangle

end Submission.Obl.hs304_test_witt_localization.Reduction
