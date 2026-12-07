import Submission.Obl.br3_affine_block_law_closure_rules.ParameterLocal

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

namespace GroupedBlockLaw

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
    (D : GroupedBlockLaw r A s σ ρ κ)

noncomputable def parameterCorner (f : Fin D.M → ℝ) (b : ℕ) (k : Fin D.M) : ℝ :=
  ⌊(2 : ℝ) ^ b * f k⌋ / (2 : ℝ) ^ b

theorem localCoord_identity (f : Fin D.M → ℝ) (b : ℕ) (k a : Fin D.M)
    (ha : a ∈ D.parameterParent b k) :
    D.parameterCorner f b k + (1 / (2 : ℝ) ^ b) * D.localCoord f b k a = f a := by
  rw [localCoord, ite_eq_left ha, parameterCorner]
  field_simp
  <;> ring

theorem corner_close (f : Fin D.M → ℝ) (b : ℕ) (k : Fin D.M) :
    |f k - D.parameterCorner f b k| ≤ 1 / (2 : ℝ) ^ b := by
  have hp : 0 < (2 : ℝ) ^ b := by positivity
  have hlo := Int.floor_le ((2 : ℝ) ^ b * f k)
  have hhi := Int.lt_floor_add_one ((2 : ℝ) ^ b * f k)
  unfold parameterCorner
  rw [show f k - (⌊(2 : ℝ) ^ b * f k⌋ : ℝ) / (2 : ℝ) ^ b =
    ((2 : ℝ) ^ b * f k - ⌊(2 : ℝ) ^ b * f k⌋) / (2 : ℝ) ^ b by field_simp]
  rw [abs_div, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem corner_displacement_bound (f : Fin D.M → ℝ) (hf : ∀ k, |f k| ≤ 1 / 4)
    (b : ℕ) (hmesh : 1 / (2 : ℝ) ^ b ≤ 1 / 2) (k a : Fin D.M) :
    |f k - D.parameterCorner f b a| ≤ 1 := by
  calc
    _ = |(f k - f a) + (f a - D.parameterCorner f b a)| := by congr 1; ring
    _ ≤ |f k - f a| + |f a - D.parameterCorner f b a| := abs_add_le _ _
    _ ≤ (|f k| + |f a|) + 1 / (2 : ℝ) ^ b :=
      add_le_add (abs_sub _ _) (D.corner_close f b a)
    _ ≤ 1 := by linarith [hf k, hf a]

end GroupedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
