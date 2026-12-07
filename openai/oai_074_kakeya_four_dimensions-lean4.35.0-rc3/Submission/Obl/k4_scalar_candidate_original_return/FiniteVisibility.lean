import Submission.Obl.k4_scalar_candidate_original_return.GridVisibility
import Submission.Obl.k4_scalar_candidate_original_return.GridRegion
import Submission.Obl.k4_scalar_candidate_original_return.VisibilityNumerics
import Submission.Obl.k4_scalar_candidate_original_return.RectangleRemez

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return

open Set MeasureTheory MvPolynomial

/-- Finite-sample coefficient visibility from the unchanged witness floor,
pure grid caps and sufficiently small movement within original base cells. -/
theorem finite_candidate_visibility :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (ρ : Measure Inc) (N K Δ d r s center c σ t₀ u v : ℝ),
      1 < N → 1 ≤ K → 0 < Δ → 0 ≤ d → d ≤ 1 → 0 < σ →
      |s - center| ≤ σ / 4 → K ≤ N ^ σ → C₀ ≤ N ^ σ →
      N ^ (-r) ≤ Δ / 2 → |u| + |v| ≤ K →
      ∀ (P G : Poly) (C : Set Inc), G.totalDegree ≤ 2 →
        (∀ q b, ρ {p | baseBin N r p = q ∧ hiddenBin N (center + c - σ) p = b} ≤
          ENNReal.ofReal (K * N ^ (-2 * r - d * (center + c - σ)))) →
        ENNReal.ofReal (N ^ (-d * (s + c) - σ) * Δ ^ 2 / K) ≤ ρ C →
        (∀ p ∈ C, p.2 ∈ Icc t₀ (t₀ + Δ) ∧ |y p.1 p.2 - (u + v * p.2)| ≤ K * Δ) →
        (∀ p ∈ C, |x p.1 p.2 - eval (Cells.base p) P| ≤ N ^ (-(center + c - σ))) →
        (∀ p ∈ C, ∀ p' ∈ C, baseBin N r p = baseBin N r p' →
          |eval (Cells.base p) P - eval (Cells.base p') P| ≤ N ^ (-(center + c - σ))) →
        (∀ p ∈ C, |eval ![p.2, y p.1 p.2] G| ≤ 2 * K) →
        (∀ p ∈ C, ∀ z ∈ scalarGridCell (N ^ (-r)) (baseBin N r p),
          |eval z G - eval ![p.2, y p.1 p.2] G| ≤ 1) →
        ∀ b, |(rectanglePolynomial G t₀ Δ u v (K * Δ)).coeff b| ≤ N ^ (34 * σ) := by
  obtain ⟨Cvis, hCvis, hremez⟩ := expanded_sublevel_coefficient_bound
  refine ⟨max 40 Cvis, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro ρ N K Δ d r s center c σ t₀ u v hN hK hΔ hd hd1 hσ hclose hKsmall hconstant
    hmesh huv P G C hG hcap hlower hbase hfit hPvar hsmall hGvar b
  have hN0 : 0 < N := by linarith only [hN]
  have hK0 : 0 < K := by linarith only [hK]
  have hh : 0 < N ^ (-r) := Real.rpow_pos_of_pos hN0 _
  have h40 : 40 ≤ N ^ σ := (le_max_left 40 Cvis).trans hconstant
  have hCsmall : Cvis ≤ N ^ σ := (le_max_right 40 Cvis).trans hconstant
  let η := N ^ (-8 * σ)
  have hη : 0 < η := Real.rpow_pos_of_pos hN0 _
  let S : Set (Fin 2 → ℝ) := {z | z 0 ∈ Icc (t₀ - N ^ (-r)) (t₀ + Δ + N ^ (-r)) ∧
    |z 1 - (u + v * z 0)| ≤ K * Δ + (K + 1) * N ^ (-r) ∧ |eval z G| ≤ 3 * K}
  have hregion : ∀ p ∈ C, scalarGridCell (N ^ (-r)) (baseBin N r p) ⊆ S :=
    gridCell_subset_expanded_sublevel hh hK huv G C hbase hsmall hGvar
  have harea := scalar_candidate_area_floor ρ hN hK0
    (Real.rpow_pos_of_pos hN0 (-(center + c - σ))).le le_rfl C
    (by positivity) hlower hcap P hfit hPvar S hregion
  have hratio := visibility_grid_ratio_budget (Δ := Δ) (r := r) (c := c)
    hN hK hd hd1 hσ hclose hKsmall h40
  have harea' : ENNReal.ofReal (η * ((Δ + 2 * N ^ (-r)) *
      (2 * (K * Δ + (K + 1) * N ^ (-r))))) ≤ volume S := by
    apply le_trans _ ((ENNReal.ofReal_le_ofReal hratio).trans harea)
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ η * (8 * K * Δ ^ 2) := mul_le_mul_of_nonneg_left
        (expanded_rectangle_area_le hK hΔ hh.le hmesh) hη.le
      _ = _ := by dsimp [η]; ring
  let Z : Set (ℝ × ℝ) := {z | z.1 ∈ Icc (t₀ - N ^ (-r)) (t₀ + Δ + N ^ (-r)) ∧
    |z.2 - (u + v * z.1)| ≤ K * Δ + (K + 1) * N ^ (-r) ∧
    |eval ![z.1, z.2] G| ≤ 3 * K}
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hS : S = e ⁻¹' Z := by
    ext z
    have hz : (![z 0, z 1] : Fin 2 → ℝ) = z := by ext i; fin_cases i <;> rfl
    change (_ ∧ _ ∧ |eval z G| ≤ _) ↔ (_ ∧ _ ∧ |eval ![z 0, z 1] G| ≤ _)
    rw [hz]
    simp only [e, MeasurableEquiv.finTwoArrow_apply]
  have hvol : volume S = volume Z := by
    rw [hS]
    exact (volume_preserving_finTwoArrow ℝ).measure_preimage_emb e.measurableEmbedding Z
  rw [hvol] at harea'
  have hcoeff := hremez G hG K Δ (N ^ (-r)) t₀ u v η hK hΔ hh.le hη harea' b
  have hpower : (η ^ (4 : ℕ))⁻¹ = N ^ (32 * σ) := by
    dsimp [η]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_neg hN0.le]
    congr 1
    ring
  calc
    _ ≤ Cvis * K * (η ^ (4 : ℕ))⁻¹ := hcoeff
    _ = Cvis * K * N ^ (32 * σ) := by rw [hpower]
    _ ≤ N ^ σ * N ^ σ * N ^ (32 * σ) := by gcongr
    _ = _ := by rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring

end Submission.Obl.k4_scalar_candidate_original_return
