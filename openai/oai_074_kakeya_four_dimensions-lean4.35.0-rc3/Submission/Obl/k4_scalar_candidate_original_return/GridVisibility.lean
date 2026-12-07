import Submission.Obl.k4_scalar_candidate_original_return.GridCells
import Submission.Obl.k4_scalar_candidate_original_return.Core.Cells

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return

open MeasureTheory Set
open scoped ENNReal

/-- A candidate satisfying a pure grid cap must charge a large area of base
cells. The containing region can be a polynomial sublevel set on an enlarged
moving rectangle; no incidence density assumption is used. -/
theorem charged_scalar_grid_area (ρ : Measure Inc) {N K d r s δ : ℝ}
    (hN : 1 < N) (hδ : 0 ≤ δ) (hδs : δ ≤ N ^ (-s))
    (hcap : ∀ (q : Fin 2 → ℤ) (c : ℤ),
      ρ {p | baseBin N r p = q ∧ hiddenBin N s p = c} ≤
        ENNReal.ofReal (K * N ^ (-2 * r - d * s)))
    (P : Poly) (C : Set Inc)
    (hfit : ∀ p ∈ C, |x p.1 p.2 - MvPolynomial.eval (Cells.base p) P| ≤ δ)
    (hvar : ∀ p ∈ C, ∀ p' ∈ C, baseBin N r p = baseBin N r p' →
      |MvPolynomial.eval (Cells.base p) P - MvPolynomial.eval (Cells.base p') P| ≤ N ^ (-s))
    (S : Set (Fin 2 → ℝ))
    (hregion : ∀ p ∈ C, scalarGridCell (N ^ (-r)) (baseBin N r p) ⊆ S) :
    ρ C * ENNReal.ofReal ((N ^ (-r)) ^ 2) ≤
      ENNReal.ofReal (5 * K * N ^ (-2 * r - d * s)) * volume S := by
  let cell : (Fin 2 → ℤ) → Set Inc := fun q => {p | baseBin N r p = q}
  have hh : 0 < N ^ (-r) := Real.rpow_pos_of_pos (by linarith) _
  have hcover : C ⊆ ⋃ q, cell q := by
    intro p _
    exact mem_iUnion.mpr ⟨baseBin N r p, rfl⟩
  have hlocal (q : Fin 2 → ℤ) : ρ (C ∩ cell q) ≤
      ENNReal.ofReal (5 * K * N ^ (-2 * r - d * s)) :=
    Cells.cell_mass_le ρ hN hδ hδs hcap P C hfit hvar q
  have h := Cells.volume_charged_cells ρ C cell hcover _ hlocal
    (scalarGridCell (N ^ (-r))) (scalarGridCell_measurable _)
    (scalarGridCell_disjoint _) (ENNReal.ofReal ((N ^ (-r)) ^ 2))
    (fun q => le_of_eq (scalarGridCell_volume hh q).symm)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply measure_mono
  intro z hz
  simp only [mem_iUnion] at hz
  rcases hz with ⟨q, hq, hz⟩
  have hnonempty : (C ∩ cell q).Nonempty := by
    by_contra hempty
    have he : C ∩ cell q = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
    exact hq (by rw [he, measure_empty])
  obtain ⟨p, hp, hpq⟩ := hnonempty
  apply hregion p hp
  simpa only [show baseBin N r p = q from hpq] using hz

/-- The mass-to-area estimate in ordinary real units, ready to supply the
fractional area hypothesis of quadratic Remez. -/
theorem scalar_candidate_area_floor (ρ : Measure Inc) {N K d r s δ mass : ℝ}
    (hN : 1 < N) (hK : 0 < K) (hδ : 0 ≤ δ) (hδs : δ ≤ N ^ (-s))
    (C : Set Inc) (hmass : 0 ≤ mass) (hlower : ENNReal.ofReal mass ≤ ρ C)
    (hcap : ∀ (q : Fin 2 → ℤ) (c : ℤ),
      ρ {p | baseBin N r p = q ∧ hiddenBin N s p = c} ≤
        ENNReal.ofReal (K * N ^ (-2 * r - d * s)))
    (P : Poly)
    (hfit : ∀ p ∈ C, |x p.1 p.2 - MvPolynomial.eval (Cells.base p) P| ≤ δ)
    (hvar : ∀ p ∈ C, ∀ p' ∈ C, baseBin N r p = baseBin N r p' →
      |MvPolynomial.eval (Cells.base p) P - MvPolynomial.eval (Cells.base p') P| ≤ N ^ (-s))
    (S : Set (Fin 2 → ℝ))
    (hregion : ∀ p ∈ C, scalarGridCell (N ^ (-r)) (baseBin N r p) ⊆ S) :
    ENNReal.ofReal (mass * (N ^ (-r)) ^ 2 / (5 * K * N ^ (-2 * r - d * s))) ≤ volume S := by
  have hβ : 0 < 5 * K * N ^ (-2 * r - d * s) := by
    have hn : 0 < N := by linarith
    positivity
  rw [ENNReal.ofReal_div_of_pos hβ, ENNReal.ofReal_mul hmass]
  apply ENNReal.div_le_of_le_mul
  rw [mul_comm (volume S)]
  apply le_trans _ (charged_scalar_grid_area ρ hN hδ hδs hcap P C hfit hvar S hregion)
  exact mul_le_mul_of_nonneg_right hlower zero_le

end Submission.Obl.k4_scalar_candidate_original_return
