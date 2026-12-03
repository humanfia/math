import Submission.Obl.br3_affine_block_law_closure_rules.EndpointGeometry
import Submission.Obl.br3_affine_block_law_closure_rules.ThirdReference

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

namespace PairDirectionData

variable {x q z s σ ρ κ ε : ℝ} {D : TiedBlockLaw x q z s σ ρ κ}
    (P : PairDirectionData D ε)

noncomputable def pairAlpha (b : D.PairIndex) : ℝ :=
  frameX P.vertical (D.g (D.pairAt b).2 - D.g (D.pairAt b).1)
    (D.e (D.pairAt b).2 - D.e (D.pairAt b).1)

noncomputable def pairBeta (b : D.PairIndex) : ℝ :=
  frameY P.vertical (D.g (D.pairAt b).2 - D.g (D.pairAt b).1)
    (D.e (D.pairAt b).2 - D.e (D.pairAt b).1)

noncomputable def tangentU (k : Fin D.M) (a : Fin D.N) : ℝ :=
  frameX P.vertical (D.o a k 1) (D.o a k 2)

noncomputable def tangentV (k : Fin D.M) (a : Fin D.N) : ℝ :=
  frameY P.vertical (D.o a k 1) (D.o a k 2)

noncomputable def normalCoord (b : D.PairIndex) (a : Fin D.N) : ℝ :=
  P.tangentV (D.pairAt b).1 a - P.pairSlope b * P.tangentU (D.pairAt b).1 a

noncomputable def longCoord (b : D.PairIndex) (a : Fin D.N) : ℝ :=
  P.tangentU (D.pairAt b).2 a + P.pairSlope b * P.tangentV (D.pairAt b).2 a

theorem pairBeta_eq (hρ : 0 < ρ) {b : D.PairIndex} (hb : 0 < P.pairMass b) :
    P.pairBeta b = P.pairSlope b * P.pairAlpha b := by
  have hsep := P.separated _ _ hb
  have ha : P.pairAlpha b ≠ 0 := abs_pos.mp ((Real.rpow_pos_of_pos hρ ε).trans_le hsep)
  rw [pairSlope, P.slope_eq _ _ hb]
  exact (div_mul_cancel₀ _ ha).symm

theorem tangent_change (a : Fin D.N) (k l : Fin D.M) :
    P.tangentU l a = P.tangentU k a +
      frameX P.vertical (D.g l - D.g k) (D.e l - D.e k) * D.o a k 0 ∧
    P.tangentV l a = P.tangentV k a +
      frameY P.vertical (D.g l - D.g k) (D.e l - D.e k) * D.o a k 0 := by
  obtain ⟨_, h₁, h₂, _⟩ := D.change_label a k l
  cases hV : P.vertical
  · simpa [tangentU, tangentV, frameX, frameY, hV] using And.intro h₁ h₂
  · simpa [tangentU, tangentV, frameX, frameY, hV] using And.intro h₂ h₁

theorem normal_invariant (hρ : 0 < ρ) {b : D.PairIndex} (hb : 0 < P.pairMass b) (a : Fin D.N) :
    P.normalCoord b a = P.tangentV (D.pairAt b).2 a - P.pairSlope b * P.tangentU (D.pairAt b).2 a := by
  have h := P.tangent_change a (D.pairAt b).1 (D.pairAt b).2
  change P.tangentU (D.pairAt b).2 a = P.tangentU (D.pairAt b).1 a + P.pairAlpha b * D.o a (D.pairAt b).1 0 ∧
    P.tangentV (D.pairAt b).2 a = P.tangentV (D.pairAt b).1 a + P.pairBeta b * D.o a (D.pairAt b).1 0 at h
  rw [h.1, h.2, P.pairBeta_eq hρ hb]
  dsimp [normalCoord]
  ring

theorem long_change (hρ : 0 < ρ) {b : D.PairIndex} (hb : 0 < P.pairMass b) (a : Fin D.N) :
    P.longCoord b a = P.tangentU (D.pairAt b).1 a + P.pairSlope b * P.tangentV (D.pairAt b).1 a +
      (P.pairAlpha b * (1 + P.pairSlope b ^ 2)) * D.o a (D.pairAt b).1 0 := by
  have h := P.tangent_change a (D.pairAt b).1 (D.pairAt b).2
  change P.tangentU (D.pairAt b).2 a = P.tangentU (D.pairAt b).1 a + P.pairAlpha b * D.o a (D.pairAt b).1 0 ∧
    P.tangentV (D.pairAt b).2 a = P.tangentV (D.pairAt b).1 a + P.pairBeta b * D.o a (D.pairAt b).1 0 at h
  dsimp [longCoord]
  rw [h.1, h.2, P.pairBeta_eq hρ hb]
  ring

theorem tangent_bound (k : Fin D.M) (a : Fin D.N) :
    |P.tangentU k a| ≤ 1 / 2 ∧ |P.tangentV k a| ≤ 1 / 2 := by
  cases hV : P.vertical
  · simpa [tangentU, tangentV, frameX, frameY, hV] using
      And.intro (D.abs_o_le_half a k 1) (D.abs_o_le_half a k 2)
  · simpa [tangentU, tangentV, frameX, frameY, hV] using
      And.intro (D.abs_o_le_half a k 2) (D.abs_o_le_half a k 1)

theorem long_normal_bound (b : D.PairIndex) (a : Fin D.N) :
    |P.normalCoord b a| ≤ 1 ∧ |P.longCoord b a| ≤ 1 := by
  have hs := P.slope_bound (D.pairAt b).1 (D.pairAt b).2
  have h₀ := P.tangent_bound (D.pairAt b).1 a
  have h₁ := P.tangent_bound (D.pairAt b).2 a
  have hp₀ : |P.pairSlope b * P.tangentU (D.pairAt b).1 a| ≤ 1 / 2 := by
    rw [abs_mul]; exact (mul_le_mul hs h₀.1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hp₁ : |P.pairSlope b * P.tangentV (D.pairAt b).2 a| ≤ 1 / 2 := by
    rw [abs_mul]; exact (mul_le_mul hs h₁.2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact ⟨(abs_sub _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith)⟩

noncomputable def thirdSlope (b : D.PairIndex) (l : Fin D.M) : ℝ :=
  -(P.thirdScalar l b - P.thirdScalar (D.pairAt b).2 b) / (1 + P.pairSlope b ^ 2)

theorem third_shear (hρ : 0 < ρ) {b : D.PairIndex} (hb : 0 < P.pairMass b)
    (a : Fin D.N) (l : Fin D.M) :
    D.o a (D.pairAt b).2 3 - P.thirdSlope b l * P.longCoord b a = D.o a l 3 -
      ((frameX P.vertical (D.g l - D.g (D.pairAt b).2) (D.e l - D.e (D.pairAt b).2) -
        P.pairSlope b * frameY P.vertical (D.g l - D.g (D.pairAt b).2) (D.e l - D.e (D.pairAt b).2)) /
          (1 + P.pairSlope b ^ 2)) * P.normalCoord b a -
      ((D.g l - D.g (D.pairAt b).2) * (D.e l - D.e (D.pairAt b).2)) * D.o a (D.pairAt b).2 0 := by
  have hN := P.normal_invariant hρ hb a
  have hZ := (D.change_label a (D.pairAt b).2 l).2.2.2
  have hden : 1 + P.pairSlope b ^ 2 ≠ 0 := by nlinarith [sq_nonneg (P.pairSlope b)]
  rw [hN]
  simp only [thirdSlope, longCoord, thirdScalar, pairSlope, tangentU, tangentV]
  cases hV : P.vertical <;> simp [frameX, frameY, hV] <;> field_simp <;>
    nlinarith only [hZ]

end PairDirectionData
end Submission.Obl.br3_affine_block_law_closure_rules
