-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/PairingFactorAssembly.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.GlobalPairingBlocks

/-! Assemble the three scalar factors in a chart pairing calculation.
The common incoming weight cancels, while the source norm and the
outgoing comparison norm give the reciprocal full metric factor. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

section Assembly

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    (D : Duality C) {V : Type*} [Category* V] [Preadditive V] [Linear ℝ V] (H : C ⥤ V)

/-- Full metric scaling on an intertwined source block follows from
the incoming block weight, source-action norm and outgoing transported
block norm. The incoming weight need not be nonzero. -/
theorem map_pairing_factor_of_intertwining
    {P X Y : C} (φ : P ⟶ D.obj P) (u : End P)
    (m : X ⟶ P) (n : Y ⟶ P) (κ : Y ≅ X)
    (p : X ⟶ D.obj X) (p' : Y ⟶ D.obj Y)
    (β χ ℓ : ℝ) (hχ : χ ≠ 0) (hℓ : ℓ ≠ 0)
    (hin : H.map (m ≫ φ ≫ D.map m) = β • H.map p)
    (htrans : H.map (n ≫ φ ≫ D.map n) = (β * χ) • H.map p')
    (hout : H.map (κ.inv ≫ p' ≫ D.map κ.inv) = ℓ • H.map p)
    (ht : n ≫ u = κ.hom ≫ m) :
    H.map (n ≫ u ≫ φ ≫ D.map u ≫ D.map n) =
      (ℓ * χ)⁻¹ • H.map (n ≫ φ ≫ D.map n) := by
  have hdual : D.map κ.inv ≫ D.map κ.hom = 𝟙 _ := by
    rw [← D.map_comp, Iso.hom_inv_id, D.map_id]
  have hcancel : κ.hom ≫ (κ.inv ≫ p' ≫ D.map κ.inv) ≫ D.map κ.hom = p' := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, hdual, Category.comp_id]
  have hp' : H.map p' = ℓ • H.map (κ.hom ≫ p ≫ D.map κ.hom) := by
    have h := congrArg (fun z => H.map κ.hom ≫ z ≫ H.map (D.map κ.hom)) hout
    calc
      _ = H.map κ.hom ≫ H.map (κ.inv ≫ p' ≫ D.map κ.inv) ≫ H.map (D.map κ.hom) := by
        rw [← H.map_comp, ← H.map_comp, hcancel]
      _ = H.map κ.hom ≫ (ℓ • H.map p) ≫ H.map (D.map κ.hom) := h
      _ = _ := by simp only [H.map_comp, Linear.smul_comp, Linear.comp_smul]
  have hbase : H.map (κ.hom ≫ (m ≫ φ ≫ D.map m) ≫ D.map κ.hom) =
      β • H.map (κ.hom ≫ p ≫ D.map κ.hom) := by
    calc
      _ = H.map κ.hom ≫ H.map (m ≫ φ ≫ D.map m) ≫ H.map (D.map κ.hom) := by
        simp only [H.map_comp, Category.assoc]
      _ = _ := by
        rw [hin]
        simp only [H.map_comp, Linear.smul_comp, Linear.comp_smul]
  have hmetric : H.map (n ≫ u ≫ φ ≫ D.map u ≫ D.map n) =
      β • H.map (κ.hom ≫ p ≫ D.map κ.hom) := by
    calc
      _ = H.map ((n ≫ u) ≫ φ ≫ D.map (n ≫ u)) := by
        simp only [D.map_comp, Category.assoc]
      _ = H.map (κ.hom ≫ (m ≫ φ ≫ D.map m) ≫ D.map κ.hom) := by
        rw [ht]
        simp only [D.map_comp, Category.assoc]
      _ = _ := hbase
  have hcoeff : (ℓ * χ)⁻¹ * ((β * χ) * ℓ) = β := by
    field_simp [hℓ, hχ]
  rw [hmetric, htrans, hp']
  simp only [smul_smul, hcoeff]

end Assembly
end
end Submission.hs304_concrete_character_measures.Descent
