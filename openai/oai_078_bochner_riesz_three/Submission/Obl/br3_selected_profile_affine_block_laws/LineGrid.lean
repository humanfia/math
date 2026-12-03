/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/LineGrid.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/LineGrid.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 498fcf6cac4ae18827cb8f6d7c6ad88edd726f24.
Source: Submission/Obl/br3_transport_of_cap_bounds/LineGrid.lean.
Relocated into o080; original provenance comments retained.
-/

import Submission.Lib.BR3ScalarExpansion
import Submission.Obl.br3_selected_profile_affine_block_laws.InterceptCounts
import Submission.Obl.br3_selected_profile_affine_block_laws.ComplexGrid

namespace Submission.Obl.br3_selected_profile_affine_block_laws

/-- The physical space-time cell, including its time coordinate. -/
noncomputable def physicalPointCell {d : ℕ} (ρ c : ℝ) (x : Fin d → ℝ) :
    ℤ × (Fin d → ℤ) := (⌊c / ρ⌋, fun k => ⌊x k / ρ⌋)

/-- Intercepts of the lower grid representatives; the physical mesh cancels. -/
noncomputable def pointCellIntercept {d : ℕ} (v : Fin d → ℝ)
    (q : ℤ × (Fin d → ℤ)) (k : Fin d) : ℤ :=
  ⌊(q.2 k : ℝ) - v k * (q.1 : ℝ)⌋

lemma line_intercept_error {ρ T S R c x A u v : ℝ} (hρ : 0 < ρ)
    (hc : |c| ≤ T) (hslope : |u - v| ≤ S * ρ)
    (hline : |x - (A + c * u)| ≤ R * ρ) :
    |(x - c * v) / ρ - A / ρ| ≤ R + T * S := by
  have hT : 0 ≤ T := (abs_nonneg c).trans hc
  have hmul : |c * (u - v)| ≤ T * (S * ρ) := by
    rw [abs_mul]
    exact mul_le_mul hc hslope (abs_nonneg _) hT
  have hraw : |x - c * v - A| ≤ (R + T * S) * ρ := by
    calc
      _ = |(x - (A + c * u)) + c * (u - v)| := congrArg abs (by ring)
      _ ≤ |x - (A + c * u)| + |c * (u - v)| := abs_add_le _ _
      _ ≤ R * ρ + T * (S * ρ) := add_le_add hline hmul
      _ = _ := by ring
  rw [← sub_div, abs_div, abs_of_pos hρ]
  exact (div_le_iff₀ hρ).mpr hraw

/-- Rounding both coordinates costs at most `1+V` in intercept-cell units. -/
lemma rounded_line_intercept_error {ρ T S V R c x A u v : ℝ} (hρ : 0 < ρ)
    (hc : |c| ≤ T) (hv : |v| ≤ V) (hslope : |u - v| ≤ S * ρ)
    (hline : |x - (A + c * u)| ≤ R * ρ) :
    |((⌊x / ρ⌋ : ℝ) - v * (⌊c / ρ⌋ : ℝ)) - A / ρ| ≤
      R + T * S + 1 + V := by
  have hx : |ρ * (⌊x / ρ⌋ : ℝ) - x| ≤ ρ := by
    simpa only [Real.dist_eq, abs_sub_comm] using
      Submission.Lib.BR3ScalarExpansion.dist_floor_bin_le hρ x
  have ht : |c - ρ * (⌊c / ρ⌋ : ℝ)| ≤ ρ := by
    simpa only [Real.dist_eq] using
      Submission.Lib.BR3ScalarExpansion.dist_floor_bin_le hρ c
  have hT : 0 ≤ T := (abs_nonneg c).trans hc
  have hV : 0 ≤ V := (abs_nonneg v).trans hv
  have hmul : |c * (u - v)| ≤ T * (S * ρ) := by
    rw [abs_mul]
    exact mul_le_mul hc hslope (abs_nonneg _) hT
  have hround : |v * (c - ρ * (⌊c / ρ⌋ : ℝ))| ≤ V * ρ := by
    rw [abs_mul]
    exact mul_le_mul hv ht (abs_nonneg _) hV
  have hraw : |ρ * (⌊x / ρ⌋ : ℝ) - v * (ρ * (⌊c / ρ⌋ : ℝ)) - A| ≤
      (R + T * S + 1 + V) * ρ := by
    calc
      _ = |(ρ * (⌊x / ρ⌋ : ℝ) - x) + (x - (A + c * u)) +
          c * (u - v) + v * (c - ρ * (⌊c / ρ⌋ : ℝ))| := congrArg abs (by ring)
      _ ≤ |(ρ * (⌊x / ρ⌋ : ℝ) - x) + (x - (A + c * u)) + c * (u - v)| +
          |v * (c - ρ * (⌊c / ρ⌋ : ℝ))| := abs_add_le _ _
      _ ≤ (|ρ * (⌊x / ρ⌋ : ℝ) - x| + |x - (A + c * u)| + |c * (u - v)|) +
          |v * (c - ρ * (⌊c / ρ⌋ : ℝ))| := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (ρ + R * ρ + T * (S * ρ)) + V * ρ := by
        gcongr
      _ = _ := by ring
  have heq : ((⌊x / ρ⌋ : ℝ) - v * (⌊c / ρ⌋ : ℝ)) - A / ρ =
      (ρ * (⌊x / ρ⌋ : ℝ) - v * (ρ * (⌊c / ρ⌋ : ℝ)) - A) / ρ := by
    field_simp
  rw [heq, abs_div, abs_of_pos hρ]
  exact (div_le_iff₀ hρ).mpr hraw

/-- A retained child and a witnessing incidence on the same approximate line
have uniformly close intercept bins. -/
lemma retained_line_intercept_bins_close {ρ T S V R c c₀ x x₀ A u v : ℝ}
    (hρ : 0 < ρ) (hc : |c| ≤ T) (hc₀ : |c₀| ≤ T) (hv : |v| ≤ V)
    (hslope : |u - v| ≤ S * ρ)
    (hline : |x - (A + c * u)| ≤ R * ρ)
    (hline₀ : |x₀ - (A + c₀ * u)| ≤ R * ρ)
    (N : ℕ) (hN : 2 * R + 2 * T * S + 1 + V ≤ (N : ℝ)) :
    |⌊(x₀ - c₀ * v) / ρ⌋ - ⌊(⌊x / ρ⌋ : ℝ) - v * (⌊c / ρ⌋ : ℝ)⌋| ≤ (N : ℤ) := by
  have hchild := rounded_line_intercept_error hρ hc hv hslope hline
  have hanchor := line_intercept_error hρ hc₀ hslope hline₀
  have hclose : |((⌊x / ρ⌋ : ℝ) - v * (⌊c / ρ⌋ : ℝ)) - (x₀ - c₀ * v) / ρ| ≤
      (N : ℝ) := by
    calc
      _ ≤ |((⌊x / ρ⌋ : ℝ) - v * (⌊c / ρ⌋ : ℝ)) - A / ρ| +
          |A / ρ - (x₀ - c₀ * v) / ρ| := abs_sub_le _ _ _
      _ ≤ (R + T * S + 1 + V) + (R + T * S) :=
        add_le_add hchild (by simpa only [abs_sub_comm] using hanchor)
      _ ≤ _ := by linarith
  have hh := Finset.mem_Icc.mp (floor_mem_integer_neighbors N hclose)
  rw [abs_le]
  constructor <;> omega

/-- The retained-fiber intercept count with all physical-grid rounding and
slope-error hypotheses exposed. Distinct time children supply distinct point
cells even when exact particle labels have arbitrarily large multiplicity. -/
lemma retained_physical_line_intercept_count {d : ℕ} {ρ T S V R m : ℝ}
    (hρ : 0 < ρ) (v : Fin d → ℝ) (hv : ∀ k, |v k| ≤ V)
    (P : Finset (ℤ × (Fin d → ℤ))) (B : Finset (Fin d → ℤ))
    (children : (Fin d → ℤ) → Finset ℤ)
    (u A x₀ : (Fin d → ℤ) → Fin d → ℝ) (c₀ : (Fin d → ℤ) → ℝ)
    (time : (Fin d → ℤ) → ℤ → ℝ) (position : (Fin d → ℤ) → ℤ → Fin d → ℝ)
    (N : ℕ) (hN : 2 * R + 2 * T * S + 1 + V ≤ (N : ℝ))
    (hrich : ∀ b ∈ B, m ≤ ((children b).card : ℝ))
    (hslope : ∀ b ∈ B, ∀ k, |u b k - v k| ≤ S * ρ)
    (hanchor_time : ∀ b ∈ B, |c₀ b| ≤ T)
    (hanchor_line : ∀ b ∈ B, ∀ k, |x₀ b k - (A b k + c₀ b * u b k)| ≤ R * ρ)
    (hanchor_bin : ∀ b ∈ B, ∀ k, b k = ⌊(x₀ b k - c₀ b * v k) / ρ⌋)
    (htime_bin : ∀ b ∈ B, ∀ t ∈ children b, ⌊time b t / ρ⌋ = t)
    (hchild_time : ∀ b ∈ B, ∀ t ∈ children b, |time b t| ≤ T)
    (hchild_line : ∀ b ∈ B, ∀ t ∈ children b, ∀ k,
      |position b t k - (A b k + time b t * u b k)| ≤ R * ρ)
    (hpoint : ∀ b ∈ B, ∀ t ∈ children b,
      physicalPointCell ρ (time b t) (position b t) ∈ P) :
    m * (B.card : ℝ) ≤ (((2 * N + 1) ^ d : ℕ) : ℝ) * (P.card : ℝ) := by
  classical
  apply retained_time_children_intercept_count P B children
    (fun b t => physicalPointCell ρ (time b t) (position b t)) (pointCellIntercept v) N hrich
  · intro b hb t ht t' ht' heq
    have hh := congrArg Prod.fst heq
    simpa only [physicalPointCell, htime_bin b hb t ht, htime_bin b hb t' ht'] using hh
  · exact hpoint
  · intro b hb t ht k
    rw [hanchor_bin b hb k]
    exact retained_line_intercept_bins_close hρ (hchild_time b hb t ht)
      (hanchor_time b hb) (hv k) (hslope b hb k) (hchild_line b hb t ht k)
      (hanchor_line b hb k) N hN

end Submission.Obl.br3_selected_profile_affine_block_laws
