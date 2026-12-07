-- Adapted from this LOT tree, o249, session x1216, commit 9be79359018cffe3687963e25a2ca422ecae6215,
-- Submission/Obl/hs304_witt_localization_rows/ConeSums.lean. Earlier source credits are retained below.
-- Adapted from this LOT tree, o218, session x0781, commit a27641da,
-- Submission/Obl/hs304_neighbor_localization_boundary/ConeSums.lean.
-- Its independent dual-biproduct proof is replaced by the accepted library comparison.
import Submission.Lib.HS304TranslatedDuality
import Submission.Lib.HS304SignatureAlgebra.WittAlgebra
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Basic
import Submission.Obl.hs304_shift_dense_double_relation_reflection.EssImage

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_localization_cone_pullback

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [Preadditive C]
  [HasBinaryBiproducts C]

/-- The already accepted comparison with the dual of a direct sum. -/
abbrev coneDualBiprodIso (D : Duality C) (X Y : C) : D.obj X ⊞ D.obj Y ≅ D.obj (X ⊞ Y) :=
  (Submission.Lib.HS304SignatureAlgebra.dualBiprodIso (D := D) X Y).symm

def sumConeSecond (D : Duality C) {X Y Z W : C}
    (u : D.obj X ⟶ Z) (v : D.obj Y ⟶ W) : D.obj (X ⊞ Y) ⟶ Z ⊞ W :=
  (coneDualBiprodIso D X Y).inv ≫ biprod.map u v

def sumConeConnecting {X Y Z W : C} (δ : Z ⟶ X⟦(1 : ℤ)⟧)
    (ε : W ⟶ Y⟦(1 : ℤ)⟧) : Z ⊞ W ⟶ (X ⊞ Y)⟦(1 : ℤ)⟧ :=
  biprod.desc (δ ≫ (biprod.inl : X ⟶ X ⊞ Y)⟦(1 : ℤ)⟧')
    (ε ≫ (biprod.inr : Y ⟶ X ⊞ Y)⟦(1 : ℤ)⟧')

variable [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- Direct sums of symmetric morphisms have the direct sum of the actual
cone objects as a distinguished cone. -/
theorem sumCone_distinguished (D : Duality C) {X Y Z W : C}
    (f : X ⟶ D.obj X) (g : Y ⟶ D.obj Y)
    (u : D.obj X ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧)
    (v : D.obj Y ⟶ W) (ε : W ⟶ Y⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f u δ ∈ distTriang C) (hS : Triangle.mk g v ε ∈ distTriang C) :
    Triangle.mk (blockPairing f g) (sumConeSecond D u v) (sumConeConnecting δ ε) ∈
      distTriang C := by
  apply isomorphic_distinguished _ (Dense.sumTriangle_distinguished _ _ hT hS)
  refine (Triangle.isoMk (Dense.sumTriangle (Triangle.mk f u δ) (Triangle.mk g v ε))
    (Triangle.mk (blockPairing f g) (sumConeSecond D u v) (sumConeConnecting δ ε))
    (Iso.refl _) (coneDualBiprodIso D X Y) (Iso.refl _)
    ?_ ?_ ?_).symm
  · change biprod.map f g ≫ (coneDualBiprodIso D X Y).hom = 𝟙 _ ≫ blockPairing f g
    ext <;> simp [coneDualBiprodIso, Submission.Lib.HS304SignatureAlgebra.dualBiprodIso, blockPairing]
  · change biprod.map u v ≫ 𝟙 _ =
      (coneDualBiprodIso D X Y).hom ≫ sumConeSecond D u v
    simp [sumConeSecond]
  · simp [Dense.sumTriangle, sumConeConnecting]

/-- The sum of the two cone pairings satisfies the defining cone square
for the block symmetric morphism. -/
theorem sumCone_pairing_square_of (D : Duality C) (hD : D.IsExact) {X Y Z W : C}
    (u : D.obj X ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧)
    (v : D.obj Y ⟶ W) (ε : W ⟶ Y⟦(1 : ℤ)⟧)
    (b : Z ⟶ (neighborDuality D hD).obj Z) (c : W ⟶ (neighborDuality D hD).obj W)
    (hb : b ≫ (neighborDuality D hD).map u = δ ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧')
    (hc : c ≫ (neighborDuality D hD).map v = ε ≫ ((D.eta Y).hom)⟦(1 : ℤ)⟧') :
    blockPairing b c ≫
        (neighborDuality D hD).map (sumConeSecond D u v) =
      sumConeConnecting δ ε ≫ ((D.eta (X ⊞ Y)).hom)⟦(1 : ℤ)⟧' := by
  have hu₁ : sumConeSecond D u v ≫ (biprod.fst : Z ⊞ W ⟶ Z) =
      D.map (biprod.inl : X ⟶ X ⊞ Y) ≫ u := by
    simp [sumConeSecond, coneDualBiprodIso, Submission.Lib.HS304SignatureAlgebra.dualBiprodIso, Category.assoc]
  have hu₂ : sumConeSecond D u v ≫ (biprod.snd : Z ⊞ W ⟶ W) =
      D.map (biprod.inr : Y ⟶ X ⊞ Y) ≫ v := by
    simp [sumConeSecond, coneDualBiprodIso, Submission.Lib.HS304SignatureAlgebra.dualBiprodIso, Category.assoc]
  apply biprod.hom_ext'
  · rw [inl_blockPairing_assoc]
    rw [← Duality.map_comp, hu₁, Duality.map_comp, ← Category.assoc, hb]
    change (δ ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧') ≫
        (D.map (D.map (biprod.inl : X ⟶ X ⊞ Y)))⟦(1 : ℤ)⟧' = _
    rw [Category.assoc, ← Functor.map_comp, ← Dual.bidual_naturality]
    simp [sumConeConnecting, Functor.map_comp]
  · rw [inr_blockPairing_assoc]
    rw [← Duality.map_comp, hu₂, Duality.map_comp, ← Category.assoc, hc]
    change (ε ≫ ((D.eta Y).hom)⟦(1 : ℤ)⟧') ≫
        (D.map (D.map (biprod.inr : Y ⟶ X ⊞ Y)))⟦(1 : ℤ)⟧' = _
    rw [Category.assoc, ← Functor.map_comp, ← Dual.bidual_naturality]
    simp [sumConeConnecting, Functor.map_comp]


end

end Submission.Obl.hs304_localization_cone_pullback
