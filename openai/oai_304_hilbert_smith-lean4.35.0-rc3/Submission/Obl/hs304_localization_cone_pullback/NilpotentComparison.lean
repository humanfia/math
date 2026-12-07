import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Tactic.NoncommRing
import Submission.Lib.HS304TranslatedDuality
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
namespace Submission.Obl.hs304_localization_cone_pullback

/-- One-sided annihilation controls a unipotent comparison by its normalized skew part. -/
theorem nilpotent_comparison_of_skew_error {R : Type*} [Ring R]
    (u : Rˣ) (n z : R) (hu : (u : R) = 1 + n) (hnz : n * z = 0)
    (ht : IsNilpotent ((↑u⁻¹ : R) * (z - n))) : IsNilpotent n := by
  let t : R := (↑u⁻¹ : R) * (z - n)
  let r : R := -(↑u⁻¹ : R) * n
  have hnu : Commute n (u : R) := by rw [hu]; exact (Commute.one_right n).add_right (Commute.refl n)
  have hni : Commute n (↑u⁻¹ : R) := hnu.units_inv_right
  have hn : SemiconjBy n t r := by
    change n * ((↑u⁻¹ : R) * (z - n)) = (-(↑u⁻¹ : R) * n) * n
    rw [← mul_assoc, hni.eq, mul_assoc, mul_sub, hnz, zero_sub]
    simp only [mul_neg, neg_mul, mul_assoc]
  obtain ⟨k, hk⟩ := ht
  have hh := (hn.pow_right k).eq
  rw [show t ^ k = 0 from hk, mul_zero] at hh
  have hri : Commute (-(↑u⁻¹ : R)) n := hni.symm.neg_left
  have hz : (-(↑u⁻¹ : R)) ^ k * n ^ (k + 1) = 0 := by
    rw [pow_succ, ← mul_assoc, ← hri.mul_pow]
    exact hh.symm
  have hi : IsUnit ((-(↑u⁻¹ : R)) ^ k) := (u⁻¹.isUnit.neg).pow k
  exact ⟨k + 1, hi.mul_left_cancel (by simpa using hz)⟩
/-- Nilpotents with one vanishing ordered product have nilpotent sum. -/
theorem nilpotent_add_of_mul_zero {R : Type*} [Ring R] (x y : R)
    (hx : IsNilpotent x) (hy : IsNilpotent y) (hxy : x * y = 0) :
    IsNilpotent (x + y) := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  have hxs : SemiconjBy x (x + y) x := by
    change x * (x + y) = x * x
    rw [mul_add, hxy, add_zero]
  have hxm : x * (x + y) ^ m = 0 := by
    rw [(hxs.pow_right m).eq, hm, zero_mul]
  have hsm : SemiconjBy ((x + y) ^ m) (x + y) y := by
    change (x + y) ^ m * (x + y) = y * (x + y) ^ m
    rw [((Commute.refl (x + y)).pow_left m).eq, add_mul, hxm, zero_add]
  exact ⟨m + n, by rw [pow_add, (hsm.pow_right n).eq, hn, zero_mul]⟩

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Lib.HS304WittBridge.Witt.SharedBridge

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ k : ℤ, (shiftFunctor C k).Additive] [Pretriangulated C]

/-- A bilinear comparison agreeing with a symmetric pairing on the first
map of its triangle has nilpotent symmetric relative defect, provided its
normalized transpose error is nilpotent. No connecting selfduality is needed. -/
theorem nilpotent_symmetrized_comparison [Linear ℚ C]
    (D : Duality C) {L M : C} (a b : M ≅ D.obj M)
    (ha : a.hom = (D.eta M).hom ≫ D.map a.hom)
    (i : L ⟶ M) (κ : D.obj L ⟶ L⟦(1 : ℤ)⟧)
    (hT : Triangle.mk i (a.hom ≫ D.map i) κ ∈ distTriang C)
    (hi : i ≫ b.hom = i ≫ a.hom)
    (ht : IsNilpotent (R := End M)
      (((D.eta M).hom ≫ D.map b.hom - b.hom) ≫ b.inv)) :
    IsNilpotent (R := End M)
      (((1 / 2 : ℚ) • (b.hom + (D.eta M).hom ≫ D.map b.hom)) ≫ a.inv - 𝟙 M) := by
  letI := D.additive
  let n : End M := (b.hom - a.hom) ≫ a.inv
  let z : End M := a.hom ≫ D.map n ≫ a.inv
  let u : M ≅ M := b ≪≫ a.symm
  let uR : (End M)ˣ := (Aut.unitsEndEquivAut M).symm u
  have hu : (uR : End M) = 1 + n := by
    change b.hom ≫ a.inv = 𝟙 M + (b.hom - a.hom) ≫ a.inv
    rw [Preadditive.sub_comp, a.hom_inv_id]
    abel
  have hin : i ≫ n = 0 := by
    dsimp [n]
    rw [← Category.assoc, Preadditive.comp_sub, hi, sub_self, zero_comp]
  have hzp : z ≫ (a.hom ≫ D.map i) = 0 := by
    dsimp [z]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← D.map_comp, hin]
    simp [Duality.map]
  obtain ⟨r, hr⟩ := (Triangle.mk i (a.hom ≫ D.map i) κ).coyoneda_exact₂ hT z hzp
  have hnz : n * z = 0 := by
    change z ≫ n = 0
    change z = r ≫ i at hr
    rw [hr, Category.assoc, hin, comp_zero]
  have hai : a.hom ≫ D.map a.inv = (D.eta M).hom := by
    rw [ha, Category.assoc, ← D.map_comp, a.inv_hom_id, D.map_id, Category.comp_id]
  have hz : z = ((D.eta M).hom ≫ D.map b.hom - a.hom) ≫ a.inv := by
    dsimp [z, n]
    rw [D.map_comp]
    simp only [← Category.assoc]
    rw [hai]
    simp only [Duality.map, op_sub, Functor.map_sub, Preadditive.comp_sub, ← ha]
    rfl
  have htz : (↑uR⁻¹ : End M) * (z - n) =
      ((D.eta M).hom ≫ D.map b.hom - b.hom) ≫ b.inv := by
    change (z - n) ≫ (a.hom ≫ b.inv) = _
    rw [hz]
    dsimp [n]
    rw [← Preadditive.sub_comp]
    have hsub : ((D.eta M).hom ≫ D.map b.hom - a.hom) -
        (b.hom - a.hom) = (D.eta M).hom ≫ D.map b.hom - b.hom := by abel
    change ((((D.eta M).hom ≫ D.map b.hom - a.hom) - (b.hom - a.hom)) ≫ a.inv) ≫ a.hom ≫ b.inv = _
    rw [hsub]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  have hn : IsNilpotent n :=
    nilpotent_comparison_of_skew_error uR n z hu hnz (htz.symm ▸ ht)
  have hpow : ∀ k : ℕ, z ^ k = a.hom ≫ D.map (n ^ k) ≫ a.inv := by
    intro k
    induction k with
    | zero => simp [D.map_id]
    | succ k ih =>
      rw [pow_succ, pow_succ' n]
      change z ≫ (z ^ k) = a.hom ≫ D.map ((n ^ k) ≫ n) ≫ a.inv
      rw [ih, D.map_comp]
      dsimp [z]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hzn : IsNilpotent z := by
    obtain ⟨k, hk⟩ := hn
    refine ⟨k, ?_⟩
    rw [hpow, hk]
    simp [Duality.map]
  have hsum : IsNilpotent ((1 / 2 : ℚ) • (n + z)) :=
    (nilpotent_add_of_mul_zero n z hn hzn hnz).smul (1 / 2 : ℚ)
  convert hsum using 1
  dsimp [n]
  rw [hz]
  simp only [Preadditive.add_comp, Preadditive.sub_comp, Linear.smul_comp, a.hom_inv_id]
  change (1 / 2 : ℚ) • (b.hom ≫ a.inv + ((D.eta M).hom ≫ D.map b.hom) ≫ a.inv) - 𝟙 M =
    (1 / 2 : ℚ) • (b.hom ≫ a.inv - 𝟙 M + (((D.eta M).hom ≫ D.map b.hom) ≫ a.inv - 𝟙 M))
  module

end Submission.Obl.hs304_localization_cone_pullback
