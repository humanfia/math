-- Adapted from this LOT tree, o241, session x0834, branch x0834 at 511ef044.
-- Original file: Submission/Obl/k4_contact_equal_rate_affine_palettes/LabelBoxFilling.lean
import Submission.Obl.k4_contact_fine_labels_from_coarse_cover.LabelChart

namespace Submission.Obl.k4_contact_fine_labels_from_coarse_cover

open Submission.Lib.K4QuadraticSheetCore

open Set

/-- All trajectories in a prescribed original true box. No hidden
coordinate or test fit is imposed on this auxiliary set. -/
def boxLines (K q g t₀ : ℝ) (c : Fin 5 → ℝ) : Set (Fin 6 → ℝ) :=
  {b | ∀ t ∈ Icc t₀ (t₀ + q),
    |b 0 + t * b 3 - c 0 - t * c 1| ≤ K * q ∧
    |b 1 + t * b 4 - c 2 - t * c 3 - c 4 * (b 0 + t * b 3)| ≤ K * q * g ∧
    |b 4 - c 3 - c 4 * b 3| ≤ K * g}

/-- Every point near a true box lies on an exact auxiliary trajectory in a
slightly enlarged box. This permits occupied mesh regions in the label adapter. -/
theorem exists_box_line_of_near {K q g σ t₀ : ℝ} (hK : 1 ≤ K)
    (hq : 0 ≤ q) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hσ : 0 ≤ σ) (hσqg : σ ≤ q * g)
    (c : Fin 5 → ℝ) (hc : ∀ i, |c i| ≤ K) (y z : Fin 3 → ℝ)
    (hmajor : |y 1 - c 0 - y 0 * c 1| ≤ K * q)
    (hminor : |y 2 - c 2 - y 0 * c 3 - c 4 * y 1| ≤ K * q * g)
    (hclose : ∀ i, |z i - y i| ≤ σ) :
    ∃ b ∈ boxLines (4 * K) q g t₀ c, z = basePt b (z 0) := by
  have hK0 : 0 ≤ K := by linarith
  have hqg : 0 ≤ q * g := mul_nonneg hq hg
  have hσq : σ ≤ q := hσqg.trans (mul_le_of_le_one_right hq hg1)
  have htime (i : Fin 5) : |(z 0 - y 0) * c i| ≤ σ * K := by
    rw [abs_mul]
    exact mul_le_mul (hclose 0) (hc i) (abs_nonneg _) hσ
  have hspace : |c 4 * (z 1 - y 1)| ≤ K * σ := by
    rw [abs_mul]
    exact mul_le_mul (hc 4) (hclose 1) (abs_nonneg _) hK0
  have hmaj : |z 1 - c 0 - z 0 * c 1| ≤ 4 * K * q := by
    calc
      _ = |(y 1 - c 0 - y 0 * c 1) + (z 1 - y 1) - (z 0 - y 0) * c 1| := by
        congr 1
        ring
      _ ≤ (|y 1 - c 0 - y 0 * c 1| + |z 1 - y 1|) + |(z 0 - y 0) * c 1| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (K * q + σ) + σ * K := add_le_add (add_le_add hmajor (hclose 1)) (htime 1)
      _ ≤ _ := by
        have h1 := mul_le_mul_of_nonneg_right hσq hK0
        have h2 : q ≤ K * q := le_mul_of_one_le_left hq hK
        nlinarith
  have hmin : |z 2 - c 2 - z 0 * c 3 - c 4 * z 1| ≤ 4 * K * q * g := by
    calc
      _ = |(y 2 - c 2 - y 0 * c 3 - c 4 * y 1) + (z 2 - y 2) -
          (z 0 - y 0) * c 3 - c 4 * (z 1 - y 1)| := by congr 1; ring
      _ ≤ ((|y 2 - c 2 - y 0 * c 3 - c 4 * y 1| + |z 2 - y 2|) +
          |(z 0 - y 0) * c 3|) + |c 4 * (z 1 - y 1)| :=
        (abs_sub _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ ((K * q * g + σ) + σ * K) + K * σ :=
        add_le_add (add_le_add (add_le_add hminor (hclose 2)) (htime 3)) hspace
      _ ≤ _ := by
        have h1 := mul_le_mul_of_nonneg_right hσqg hK0
        have h2 : q * g ≤ K * (q * g) := le_mul_of_one_le_left hqg hK
        nlinarith
  let b : Fin 6 → ℝ := ![z 1 - z 0 * c 1,
    z 2 - z 0 * (c 3 + c 4 * c 1), 0, c 1, c 3 + c 4 * c 1, 0]
  refine ⟨b, ?_, ?_⟩
  · intro t ht
    have h₁ : b 0 + t * b 3 - c 0 - t * c 1 = z 1 - c 0 - z 0 * c 1 := by
      simp [b]
      ring
    have h₂ : b 1 + t * b 4 - c 2 - t * c 3 - c 4 * (b 0 + t * b 3) =
        z 2 - c 2 - z 0 * c 3 - c 4 * z 1 := by simp [b]; ring
    have h₃ : b 4 - c 3 - c 4 * b 3 = 0 := by simp [b]
    rw [h₁, h₂, h₃, abs_zero]
    exact ⟨hmaj, hmin, mul_nonneg (by linarith) hg⟩
  · funext i
    fin_cases i <;> simp [basePt, b] <;> ring

end Submission.Obl.k4_contact_fine_labels_from_coarse_cover
