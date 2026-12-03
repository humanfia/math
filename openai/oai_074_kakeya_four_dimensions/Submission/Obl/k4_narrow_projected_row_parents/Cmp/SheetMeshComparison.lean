/- Adapted from this LOT tree, obligation o200, session x0934, commit 2510f40626244312a0552650c06c57bcfd48d368,
   Submission/Obl/k4_finite_projected_horizontal_candidates/SheetMeshComparison.lean.
   Namespace renamed from Submission.Obl.k4_finite_projected_horizontal_candidates to Submission.Obl.k4_narrow_projected_row_parents.Cmp; earlier source attributions retained. -/
import Mathlib
import Submission.Obl.k4_narrow_projected_row_parents.Cmp.SheetCellJitter
import Submission.Obl.k4_narrow_projected_row_parents.Cmp.SheetComparison
import Submission.Obl.k4_narrow_projected_row_parents.Cmp.ComparisonTables

/-!
# Sheet comparison from finite original mesh caps

The finite comparison mesh is sufficient for matching. We resample a base point inside
its original cell, apply `sheet_comparison`, and return to the original event law. A bad
pair is an event of the two original labels, so its mass is unchanged by this operation.
-/

namespace Submission.Obl.k4_narrow_projected_row_parents.Cmp.SheetComparison

open MeasureTheory Metric Set
open scoped ENNReal Classical

noncomputable section

/-- The actual matching theorem supplies the estimate consumed by finite tables. -/
theorem comparison_estimate (hTC : Submission.Lib.K4QuadSheetMatching.TwoColorStatement)
    (D : ℕ) (hD : 1 ≤ D) (d : ℝ) (hd₀ : 0 ≤ d) (hd₁ : d < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 1 ≤ C ∧ ComparisonEstimate D d ε C :=
  sheet_comparison hTC D hD d hd₀ hd₁

/-- Finite original cell caps suffice for the comparison bound. There is no hypothesis
of continuous domination for the original pair law, or of a floor on current pair masses. -/
theorem sheet_comparison_of_cell_caps
    (hTC : Submission.Lib.K4QuadSheetMatching.TwoColorStatement)
    (D : ℕ) (hD : 1 ≤ D) (d₀ : ℝ) (hd₀ : 0 ≤ d₀) (hd₁ : d₀ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 1 ≤ C ∧
    ∀ (a L CT Λ : ℝ), 0 < a → 1 ≤ L → 0 < CT → C * L ^ (1 / ε) ≤ Λ →
    ∀ (Ω Q : Type*) [MeasurableSpace Ω] [Fintype Q]
      (pieces : Q → Measure Ω) (cellLaw : Q → Measure (EuclideanSpace ℝ (Fin 3)))
      [∀ q, IsFiniteMeasure (pieces q)] [∀ q, IsProbabilityMeasure (cellLaw q)]
      (cell : Q → Set (EuclideanSpace ℝ (Fin 3)))
      (V : ℝ≥0∞), V ≠ 0 → V ≠ ⊤ →
    (∀ q, MeasurableSet (cell q)) →
    Pairwise (fun q q' => Disjoint (cell q) (cell q')) →
    (∀ q (U : Set (EuclideanSpace ℝ (Fin 3))), MeasurableSet U →
      cellLaw q U ≤ V⁻¹ * volume (U ∩ cell q)) →
    (∀ q, ∀ᵐ y ∂cellLaw q, y ∈ cell q) →
    ∀ (n₁ n₂ : ℕ) (i₁ : Ω → Fin n₁) (i₂ : Ω → Fin n₂),
    Measurable i₁ → Measurable i₂ →
    ∀ (f₁ : Fin n₁ → EuclideanSpace ℂ (Fin 3) → ℂ)
      (f₂ : Fin n₂ → EuclideanSpace ℂ (Fin 3) → ℂ)
      (T₁ : Fin n₁ → ℝ) (T₂ : Fin n₂ → ℝ),
    (∀ i, IsSheet D (f₁ i)) → (∀ j, IsSheet D (f₂ j)) →
    (∀ i, 0 ≤ T₁ i) → (∀ j, 0 ≤ T₂ j) →
    (∀ q i, pieces q {p | i₁ p = i} ≤ ENNReal.ofReal (CT * T₁ i) * V) →
    (∀ q j, pieces q {p | i₂ p = j} ≤ ENNReal.ofReal (CT * T₂ j) * V) →
    (∀ q, ∀ᵐ p ∂pieces q, ∀ y ∈ cell q,
      ‖y‖ ≤ 1 / 4 ∧ ‖f₁ (i₁ p) (emb y) - f₂ (i₂ p) (emb y)‖ ≤ a) →
    (∀ (i₀ : Fin n₁) (M : ℝ), a ≤ M →
      ((Finset.univ.filter fun i : Fin n₁ => ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ 1 / 2 →
        ‖f₁ i (emb x) - f₁ i₀ (emb x)‖ ≤ M).card : ℝ) ≤ L * (M / a) ^ d₀ ∧
      ((Finset.univ.filter fun j : Fin n₂ => ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ 1 / 2 →
        ‖f₂ j (emb x) - f₁ i₀ (emb x)‖ ≤ M).card : ℝ) ≤ L * (M / a) ^ d₀) →
    (∑ q, pieces q) {p | ∃ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ 1 / 4 ∧
      Λ * a ≤ ‖f₁ (i₁ p) (emb x) - f₂ (i₂ p) (emb x)‖} ≤
      ENNReal.ofReal (C * CT * Λ ^ (-ε) * (∑ i, T₁ i + ∑ j, T₂ j)) := by
  obtain ⟨ε, hε, C, hC, H⟩ := sheet_comparison hTC D hD d₀ hd₀ hd₁
  refine ⟨ε, hε, C, hC, ?_⟩
  intro a L CT Λ ha hL hCT hΛ Ω Q _ _ pieces cellLaw _ _ cell V hV hVtop hcell hdisj
    hk hc n₁ n₂ i₁ i₂ hi₁ hi₂ f₁ f₂ T₁ T₂ hs₁ hs₂ hT₁ hT₂ hcap₁ hcap₂ hclose hlist
  have hfin := meshPairLaw_finite pieces cellLaw i₁ i₂
  have hmar₁ := fun i U hU => meshPairLaw_first_cap pieces cellLaw i₁ i₂ hi₁ hi₂ volume cell
    hcell hdisj V (ENNReal.ofReal (CT * T₁ i)) hV hVtop i
      (fun q => hcap₁ q i) hk U hU
  have hmar₂ := fun j U hU => meshPairLaw_second_cap pieces cellLaw i₁ i₂ hi₁ hi₂ volume cell
    hcell hdisj V (ENNReal.ofReal (CT * T₂ j)) hV hVtop j
      (fun q => hcap₂ q j) hk U hU
  have hae := meshPairLaw_ae pieces cellLaw i₁ i₂ hi₁ hi₂ cell hc
    (fun p => ‖p.2‖ ≤ 1 / 4 ∧ ‖f₁ p.1.1 (emb p.2) - f₂ p.1.2 (emb p.2)‖ ≤ a)
    (measurableSet_pair_sheet_close f₁ f₂ hs₁ hs₂ (by norm_num) a) hclose
  have h := H a L CT Λ ha hL hCT hΛ n₁ n₂ f₁ f₂ T₁ T₂
    (meshPairLaw pieces cellLaw i₁ i₂) hfin hs₁ hs₂ hT₁ hT₂ hmar₁ hmar₂ hae hlist
  have hmass := meshPairLaw_index_mass pieces cellLaw i₁ i₂ hi₁ hi₂
    {ij | ∃ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ 1 / 4 ∧
      Λ * a ≤ ‖f₁ ij.1 (emb x) - f₂ ij.2 (emb x)‖}
  exact hmass ▸ h

end

end Submission.Obl.k4_narrow_projected_row_parents.Cmp.SheetComparison
