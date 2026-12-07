import Submission.Obl.hs304_native_character_projectors_of_generator.SheafCharacterResolvents
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafCharacters
open Submission.Obl.hs304_native_character_projectors_of_generator.Character
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

/-- Every complex character in the actual primary index lies on the unit circle. -/
theorem powerRoot_norm_one (p : ℕ) (hp : 0 < p) (a : PowerRoot ℂ p) : ‖a.val‖ = 1 := by
  obtain ⟨k, hk⟩ := a.property
  exact Complex.norm_eq_one_of_pow_eq_one hk (pow_pos hp k).ne'

/-- A real factor off the two possible unit signs separates every two
primary characters, including characters of different finite orders. -/
theorem scaled_inverse_character_ne_zero (p : ℕ) (hp : 0 < p)
    (c : ℝ) (hc : c * c ≠ 1) (a b : PowerRoot ℂ p) :
    (c : ℂ) * b.val⁻¹ - a.val⁻¹ ≠ 0 := by
  intro h
  have hn := congrArg norm (sub_eq_zero.mp h)
  have ha := powerRoot_norm_one p hp a
  have hb := powerRoot_norm_one p hp b
  have hnorm : |c| = 1 := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, ha, hb,
      inv_one, mul_one] using hn
  apply hc
  have hs := sq_abs c
  rw [hnorm] at hs
  nlinarith

/-- Opposite characters cannot both have primary odd order. -/
theorem negative_inverse_character_ne_zero (p : ℕ) (hp : Odd p)
    (a b : PowerRoot ℂ p) : (-1 : ℂ) * b.val⁻¹ - a.val⁻¹ ≠ 0 := by
  intro h
  have hi := congrArg (fun z : ℂ => z⁻¹) (sub_eq_zero.mp h)
  have hab : a.val = -b.val := by simpa using hi.symm
  obtain ⟨k, hk⟩ := a.property
  obtain ⟨l, hl⟩ := b.property
  have ha : a.val ^ (p ^ (k + l)) = 1 := by
    rw [pow_add, pow_mul, hk, one_pow]
  have hb : b.val ^ (p ^ (k + l)) = 1 := by
    rw [Nat.add_comm k l, pow_add, pow_mul, hl, one_pow]
  rw [hab, hp.pow.neg_pow, hb] at ha
  norm_num at ha

/-- For odd primary order only the positive unit sign can obstruct the
full-space inverse resolvent. -/
theorem scaled_inverse_character_ne_zero_of_odd (p : ℕ) (hp : 0 < p)
    (hodd : Odd p) (c : ℝ) (hc : c ≠ 1) (a b : PowerRoot ℂ p) :
    (c : ℂ) * b.val⁻¹ - a.val⁻¹ ≠ 0 := by
  by_cases hs : c * c = 1
  · rcases mul_self_eq_one_iff.mp hs with h | h
    · exact (hc h).elim
    · simpa only [h, Complex.ofReal_neg, Complex.ofReal_one] using
        negative_inverse_character_ne_zero p hodd a b
  · exact scaled_inverse_character_ne_zero p hp c hs a b

variable {Z : TopCat.{0}} (F : TopCat.Sheaf (ModuleCat.{0} ℂ) Z) (T : F ⟶ F)
    (p : ℕ) (hp : 0 < p)
    (hT : ∀ (x : Z) (v : (sheafStalk x).obj F),
      ∃ k : ℕ, (stalkEnd F T x ^ (p ^ k)) v = v)

/-- An actual inverse for the full-space scaled inverse-generator
resolvent. The inverse is componentwise on the algebraic coproduct. -/
def sheafScaledInverseResolventIso (z : ℂ) (a : PowerRoot ℂ p)
    (hza : ∀ b : PowerRoot ℂ p, z * b.val⁻¹ - a.val⁻¹ ≠ 0) : F ≅ F :=
  (characterCoproductIso F T p hp hT).symm ≪≫
    coproductDiagonalIso (fun b : PowerRoot ℂ p => eigenSheaf F T b.val)
      (fun b => z * b.val⁻¹ - a.val⁻¹) hza ≪≫
    characterCoproductIso F T p hp hT

/-- The inverse constructed from the coproduct belongs to the literal
scaled resolvent, rather than to a replacement generator. -/
theorem sheafScaledInverseResolventIso_hom (z : ℂ) (a : PowerRoot ℂ p)
    (hza : ∀ b : PowerRoot ℂ p, z * b.val⁻¹ - a.val⁻¹ ≠ 0) :
    (sheafScaledInverseResolventIso F T p hp hT z a hza).hom =
      z • (sheafGeneratorIso F T p hp hT).inv - a.val⁻¹ • 𝟙 F := by
  apply sheaf_hom_ext_on_characters F T p hp hT
  intro b
  simp [sheafScaledInverseResolventIso, coproductDiagonalIso,
    Preadditive.comp_sub, Linear.comp_smul, smul_smul, sub_smul]

/-- Off the real unit signs the actual full-space scaled inverse
resolvent is invertible, with no finite-period or bounded-inverse premise. -/
theorem sheaf_scaled_inverse_resolvent_isIso (c : ℝ) (hc : c * c ≠ 1)
    (a : PowerRoot ℂ p) :
    IsIso ((c : ℂ) • (sheafGeneratorIso F T p hp hT).inv - a.val⁻¹ • 𝟙 F) := by
  rw [← sheafScaledInverseResolventIso_hom F T p hp hT (c : ℂ) a
    (scaled_inverse_character_ne_zero p hp c hc a)]
  infer_instance

end
end Submission.Obl.hs304_concrete_character_measures
