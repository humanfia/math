-- Adapted from: here:o218
-- Native symmetric cone construction and completion uniqueness developed by session x0781.
import Submission.Lib.HS304TranslatedDuality.SymmetricCone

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

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear ℚ C]

/-- The half-unipotent coordinate change associated with a square-zero map. -/
def halfUnipotentIso {Z : C} (n : Z ⟶ Z) (hn : n ≫ n = 0) : Z ≅ Z where
  hom := 𝟙 Z + (1 / 2 : ℚ) • n
  inv := 𝟙 Z - (1 / 2 : ℚ) • n
  hom_inv_id := by
    simp only [Preadditive.add_comp, Preadditive.comp_sub, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.comp_id, hn, smul_zero]
    module
  inv_hom_id := by
    simp only [Preadditive.sub_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Category.comp_id, hn, smul_zero]
    module

variable [HasShift C ℤ]

/-- A square-zero self-adjoint change of pairing is implemented by a genuine
half-unipotent isometry. -/
def isometryOfSquareZeroChange (D : Duality C) {Z : C} (b c : Z ≅ D.obj Z)
    (hb : b.hom = (D.eta Z).hom ≫ D.map b.hom)
    (hc : c.hom = (D.eta Z).hom ≫ D.map c.hom)
    (n : Z ⟶ Z) (hn : n ≫ n = 0)
    (ha : n ≫ b.hom = b.hom ≫ D.map n)
    (hp : n ≫ b.hom = c.hom - b.hom) :
    (⟨Z, c, hc⟩ : D.Form).Isometry (⟨Z, b, hb⟩ : D.Form) where
  iso := halfUnipotentIso n hn
  preserves := by
    let := D.additive
    have hcross : n ≫ b.hom ≫ D.map n = 0 := by
      rw [← ha, ← Category.assoc, hn, zero_comp]
    let τ : (Z ⟶ Z) →+ (D.obj Z ⟶ D.obj Z) :=
      { toFun := D.map
        map_zero' := by simp [Duality.map]
        map_add' := by intro x y; simp [Duality.map] }
    have hs : D.map ((1 / 2 : ℚ) • n) = (1 / 2 : ℚ) • D.map n :=
      τ.toRatLinearMap.map_smul _ _
    have hmap : D.map (𝟙 Z + (1 / 2 : ℚ) • n) = 𝟙 (D.obj Z) + (1 / 2 : ℚ) • D.map n := by
      calc
        _ = D.map (𝟙 Z) + D.map ((1 / 2 : ℚ) • n) := by simp [Duality.map]
        _ = _ := by rw [D.map_id, hs]
    change (𝟙 Z + (1 / 2 : ℚ) • n) ≫ b.hom ≫
      D.map (𝟙 Z + (1 / 2 : ℚ) • n) = c.hom
    rw [hmap]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
      Category.comp_id, Linear.smul_comp, Linear.comp_smul, hcross, smul_zero,
      add_zero]
    rw [← ha, hp]
    module

variable [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

/-- Two symmetric completions of the same self-dual triangle are isometric.
The correction factors through the lagrangian and therefore has square zero. -/
theorem symmetric_completion_isometry (D : Duality C) {L Z : C}
    (i : L ⟶ Z) (b c : Z ≅ D.obj Z)
    (hb : b.hom = (D.eta Z).hom ≫ D.map b.hom)
    (hc : c.hom = (D.eta Z).hom ≫ D.map c.hom)
    (δ : D.obj L ⟶ L⟦(1 : ℤ)⟧)
    (hT : Triangle.mk i (b.hom ≫ D.map i) δ ∈ distTriang C)
    (hv : c.hom ≫ D.map i = b.hom ≫ D.map i) :
    Nonempty ((⟨Z, c, hc⟩ : D.Form).Isometry (⟨Z, b, hb⟩ : D.Form)) := by
  let := D.additive
  have hb' : b.hom = (parentDuality D).transpose b.hom := hb
  have hc' : c.hom = (parentDuality D).transpose c.hom := hc
  have hlb := (parentDuality D).transpose_left_square i (b.hom ≫ D.map i) b.hom rfl
  have hlc := (parentDuality D).transpose_left_square i (b.hom ≫ D.map i) c.hom hv
  rw [← hb'] at hlb
  rw [← hc'] at hlc
  have hleft : i ≫ c.hom = i ≫ b.hom := hlc.trans hlb.symm
  let n := (c.hom - b.hom) ≫ b.inv
  have hnb : n ≫ b.hom = c.hom - b.hom := by simp [n]
  have hin : i ≫ n = 0 := by
    change i ≫ ((c.hom - b.hom) ≫ b.inv) = 0
    rw [← Category.assoc, Preadditive.comp_sub, hleft, sub_self, zero_comp]
  have hnv : n ≫ (b.hom ≫ D.map i) = 0 := by
    rw [← Category.assoc, hnb, Preadditive.sub_comp, hv, sub_self]
  obtain ⟨t, ht⟩ := (Triangle.mk i (b.hom ≫ D.map i) δ).coyoneda_exact₂ hT n hnv
  change n = t ≫ i at ht
  have hn : n ≫ n = 0 := by
    calc
      _ = (t ≫ i) ≫ n := congrArg (fun z => z ≫ n) ht
      _ = _ := by rw [Category.assoc, hin, comp_zero]
  have hbinv : b.hom ≫ D.map b.inv = (D.eta Z).hom := by
    calc
      _ = ((D.eta Z).hom ≫ D.map b.hom) ≫ D.map b.inv :=
        congrArg (fun z => z ≫ D.map b.inv) hb
      _ = _ := by simp [Category.assoc, ← D.map_comp]
  have hdiff : c.hom - b.hom = (D.eta Z).hom ≫ D.map (c.hom - b.hom) := by
    have hmap : D.map (c.hom - b.hom) = D.map c.hom - D.map b.hom := by
      simp [Duality.map]
    rw [hmap, Preadditive.comp_sub, ← hb, ← hc]
  have ha : n ≫ b.hom = b.hom ≫ D.map n := by
    calc
      _ = c.hom - b.hom := hnb
      _ = (D.eta Z).hom ≫ D.map (c.hom - b.hom) := hdiff
      _ = _ := by
        change _ = b.hom ≫ D.map ((c.hom - b.hom) ≫ b.inv)
        rw [D.map_comp, ← Category.assoc, hbinv]
  exact ⟨isometryOfSquareZeroChange D b c hb hc n hn ha hnb⟩

end

end Submission.Lib.HS304TranslatedDuality
