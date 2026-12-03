import Submission.Obl.hs304_shift_dense_double_relation_reflection.Hyperbolic
import Submission.Lib.HS304TranslatedDuality
import Submission.Obl.hs304_ball_basis_compact_cohomology.SubsetMayerVietoris

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

namespace Submission.Obl.hs304_localization_cone_pullback

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe v u

variable {K : Type u} [Category.{v} K] [Preadditive K] [HasBinaryBiproducts K]

/-- The elementary upper triangular change of coordinates. -/
def shearIso {V W : K} (r : W ⟶ V) : V ⊞ W ≅ V ⊞ W where
  hom := 𝟙 _ + biprod.snd ≫ r ≫ biprod.inl
  inv := 𝟙 _ - biprod.snd ≫ r ≫ biprod.inl
  hom_inv_id := by
    simp [Preadditive.add_comp, Preadditive.comp_sub, Category.assoc]
  inv_hom_id := by
    simp [Preadditive.sub_comp, Preadditive.comp_add, Category.assoc]

variable [HasShift K ℤ] [Linear ℚ K]

/-- The map into a hyperbolic object used for congruence surgery. -/
def hyperbolicFactor (D : Duality K) {V W : K}
    (s : V ⟶ D.obj V) (r : W ⟶ V) : V ⊞ W ⟶ (Form.hyperbolic D V).obj :=
  biprod.lift biprod.fst ((1 / 2 : ℚ) • (biprod.fst ≫ s) + biprod.snd ≫ r ≫ s)

/-- The zero-corner symmetric matrix. -/
def congruenceMatrix (D : Duality K) {V W : K}
    (s : V ⟶ D.obj V) (r : W ⟶ V) : V ⊞ W ⟶ D.obj (V ⊞ W) :=
  biprod.fst ≫ s ≫ D.map biprod.fst +
    biprod.fst ≫ s ≫ D.map r ≫ D.map biprod.snd +
    biprod.snd ≫ r ≫ s ≫ D.map biprod.fst

/-- Completing the square expresses the orthogonal difference as the
zero-corner matrix. -/
theorem shear_blockPairing (D : Duality K) {V W : K}
    (s : V ⟶ D.obj V) (r : W ⟶ V) :
    (shearIso r).hom ≫ blockPairing s (-(r ≫ s ≫ D.map r)) ≫
      D.map (shearIso r).hom = congruenceMatrix D s r := by
  letI := D.additive
  apply biprod.hom_ext' <;> apply dual_biprod_hom_ext <;>
    simp [shearIso, blockPairing, congruenceMatrix, Preadditive.comp_add,
      Preadditive.add_comp, Dual.map_add', Dual.map_neg', Dual.map_zero', Category.assoc,
      ← Duality.map_comp]

/-- The zero-corner matrix factors through an actual nonsingular
hyperbolic form. -/
theorem hyperbolicFactor_pairing (D : Duality K) {V W : K}
    (s : V ⟶ D.obj V) (r : W ⟶ V)
    (hs : s = (D.eta V).hom ≫ D.map s) :
    hyperbolicFactor D s r ≫ (Form.hyperbolic D V).pairing.hom ≫
      D.map (hyperbolicFactor D s r) = congruenceMatrix D s r := by
  letI := D.additive
  have hhalf {A B : K} (f : A ⟶ B) :
      D.map ((1 / 2 : ℚ) • f) = (1 / 2 : ℚ) • D.map f := by
    let t : (A ⟶ B) →+ (D.obj B ⟶ D.obj A) :=
      { toFun := D.map
        map_zero' := by simp [Duality.map]
        map_add' := by intro a b; simp [Duality.map] }
    exact t.toRatLinearMap.map_smul _ _
  change hyperbolicFactor D s r ≫ hypPairing V ≫
    D.map (hyperbolicFactor D s r) = _
  simp only [hypPairing, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
    ← Duality.map_comp, hyperbolicFactor, biprod.lift_fst, biprod.lift_snd,
    biprod.lift_fst_assoc, biprod.lift_snd_assoc]
  simp only [Dual.map_add', hhalf, Duality.map_comp, Preadditive.comp_add,
    Preadditive.add_comp, Linear.smul_comp, Linear.comp_smul, Category.assoc,
    congruenceMatrix]
  simp only [← reassoc_of% hs]
  module

/-- Factorization into a diagonal map followed by a shear. -/
theorem hyperbolicFactor_factor (D : Duality K) {V W : K}
    (s : V ⟶ D.obj V) (r : W ⟶ V) :
    hyperbolicFactor D s r =
      biprod.map (𝟙 V) (r ≫ s) ≫
        (𝟙 _ + biprod.fst ≫ ((1 / 2 : ℚ) • s) ≫ biprod.inr) := by
  apply biprod.hom_ext <;>
    simp [hyperbolicFactor, Preadditive.comp_add, Category.assoc,
      Linear.comp_smul, Linear.smul_comp, add_comm]

/-- A denominator map and a localized nonsingular pairing make the
hyperbolic factor invertible in the quotient. -/
theorem map_hyperbolicFactor_isIso {Q : Type*} [Category* Q] [Preadditive Q]
    [HasBinaryBiproducts Q] (F : K ⥤ Q) [F.Additive]
    (D : Duality K) {V W : K} (s : V ⟶ D.obj V) (r : W ⟶ V)
    (hr : IsIso (F.map r)) (hs : IsIso (F.map s)) :
    IsIso (F.map (hyperbolicFactor D s r)) := by
  letI := hr
  letI := hs
  letI : IsIso (F.map (r ≫ s)) := by rw [F.map_comp]; infer_instance
  have hd := Submission.Obl.hs304_ball_basis_compact_cohomology.Cylinder.mappedBiprod_isIso
    F (𝟙 V) (r ≫ s) (by rw [F.map_id]; infer_instance) inferInstance
  letI : IsIso (F.map (biprod.map (𝟙 V) (r ≫ s))) := hd
  let n : V ⊞ D.obj V ⟶ V ⊞ D.obj V :=
    biprod.fst ≫ ((1 / 2 : ℚ) • s) ≫ biprod.inr
  have hn : n ≫ n = 0 := by simp [n, Category.assoc]
  let e : V ⊞ D.obj V ≅ V ⊞ D.obj V := {
    hom := 𝟙 _ + n
    inv := 𝟙 _ - n
    hom_inv_id := by
      simp [Preadditive.add_comp, Preadditive.comp_sub, hn]
    inv_hom_id := by
      simp [Preadditive.sub_comp, Preadditive.comp_add, hn] }
  have he : hyperbolicFactor D s r = biprod.map (𝟙 V) (r ≫ s) ≫ e.hom :=
    hyperbolicFactor_factor D s r
  letI : IsIso e.hom := e.isIso_hom
  rw [he, F.map_comp]
  infer_instance

end

end Submission.Obl.hs304_localization_cone_pullback
