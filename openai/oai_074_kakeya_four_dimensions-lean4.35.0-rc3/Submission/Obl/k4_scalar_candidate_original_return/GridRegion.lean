import Submission.Obl.k4_scalar_candidate_original_return.GridCells

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return

open Set MvPolynomial

/-- Slightly enlarged moving rectangles contain every charged fine base
cell, while a unit graph variation preserves the polynomial sublevel bound. -/
lemma gridCell_subset_expanded_sublevel {h K Δ t₀ u v : ℝ} (hh : 0 < h) (hK : 1 ≤ K)
    (huv : |u| + |v| ≤ K) (G : Poly) (C : Set Inc)
    (hbase : ∀ p ∈ C, p.2 ∈ Icc t₀ (t₀ + Δ) ∧
      |y p.1 p.2 - (u + v * p.2)| ≤ K * Δ)
    (hsmall : ∀ p ∈ C, |eval ![p.2, y p.1 p.2] G| ≤ 2 * K)
    (hvar : ∀ p ∈ C, ∀ z ∈ scalarGridCell h (fun i => ⌊(![p.2, y p.1 p.2] : Fin 2 → ℝ) i / h⌋),
      |eval z G - eval ![p.2, y p.1 p.2] G| ≤ 1) :
    ∀ p ∈ C, scalarGridCell h (fun i => ⌊(![p.2, y p.1 p.2] : Fin 2 → ℝ) i / h⌋) ⊆
      {z | z 0 ∈ Icc (t₀ - h) (t₀ + Δ + h) ∧
        |z 1 - (u + v * z 0)| ≤ K * Δ + (K + 1) * h ∧ |eval z G| ≤ 3 * K} := by
  intro p hp z hz
  have hpbin : (![p.2, y p.1 p.2] : Fin 2 → ℝ) ∈
      scalarGridCell h (fun i => ⌊(![p.2, y p.1 p.2] : Fin 2 → ℝ) i / h⌋) := rfl
  have h₀ : |z 0 - p.2| ≤ h := by simpa only [Matrix.cons_val_zero] using scalarGridCell_distance hh hz hpbin 0
  have h₁ : |z 1 - y p.1 p.2| ≤ h := by simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using scalarGridCell_distance hh hz hpbin 1
  have hv : |v| ≤ K := by linarith only [huv, abs_nonneg u]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linarith only [(hbase p hp).1.1, (abs_le.mp h₀).1]
  · linarith only [(hbase p hp).1.2, (abs_le.mp h₀).2]
  · have hid : z 1 - (u + v * z 0) =
        (y p.1 p.2 - (u + v * p.2)) + (z 1 - y p.1 p.2) - v * (z 0 - p.2) := by ring
    rw [hid]
    calc
      _ ≤ |y p.1 p.2 - (u + v * p.2)| + |z 1 - y p.1 p.2| + |v * (z 0 - p.2)| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ K * Δ + h + K * h := by
        rw [abs_mul]
        exact add_le_add (add_le_add (hbase p hp).2 h₁)
          (mul_le_mul hv h₀ (abs_nonneg _) (by linarith only [hK]))
      _ = _ := by ring
  · calc
      _ = |(eval z G - eval ![p.2, y p.1 p.2] G) + eval ![p.2, y p.1 p.2] G| := by ring_nf
      _ ≤ |eval z G - eval ![p.2, y p.1 p.2] G| + |eval ![p.2, y p.1 p.2] G| := abs_add_le _ _
      _ ≤ 1 + 2 * K := add_le_add (hvar p hp z hz) (hsmall p hp)
      _ ≤ _ := by linarith only [hK]

lemma expanded_rectangle_area_le {K Δ h : ℝ} (hK : 1 ≤ K) (hΔ : 0 < Δ)
    (hh : 0 ≤ h) (hmesh : h ≤ Δ / 2) :
    (Δ + 2 * h) * (2 * (K * Δ + (K + 1) * h)) ≤ 8 * K * Δ ^ 2 := by
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hwidth : K * Δ + (K + 1) * h ≤ 2 * K * Δ := by
    have h₁ := mul_le_mul_of_nonneg_right (by linarith only [hK] : K + 1 ≤ 2 * K) hh
    have h₂ := mul_le_mul_of_nonneg_left (by linarith only [hmesh] : 2 * h ≤ Δ) hK0
    nlinarith only [h₁, h₂]
  calc
    _ ≤ (2 * Δ) * (2 * (2 * K * Δ)) :=
      mul_le_mul (by linarith only [hmesh]) (by linarith only [hwidth])
        (by positivity) (by positivity)
    _ = _ := by ring

end Submission.Obl.k4_scalar_candidate_original_return
