import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.RetainedCellCap

/-! The actual coarse cell cap and old fine-cell certificates give the thin T1 cover. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4ContinuousPlanks Submission.Lib.K4FinitePlankAtlases
open Submission.Obl.k4_initial_horizon_bound

noncomputable section

/-- Assemble T1 on the original retained prior. The coarse cap scale and the fine
averaging mesh are independent. No thick-plank or visited-table oracle is supplied. -/
theorem thin_plank_cover_of_retained_cell_caps (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (Df Dc : ℕ), 1 ≤ Df → 0 < Dc →
    ∀ (α : Type*) [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
      (S : Set α), MeasurableSet S →
    ∀ (b u : α → Plane), Measurable b → Measurable u →
      (∀ x ∈ S, ‖b x‖ ≤ 1 ∧ ‖u x‖ ≤ 1) →
    ∀ E : Set (α × ℝ), MeasurableSet E → E ⊆ S ×ˢ Icc (0 : ℝ) 1 →
    ∀ θ : ℝ, 0 < θ → (Df : ℝ) ^ (-η) ≤ θ →
      (∀ x ∈ S, ENNReal.ofReal θ ≤ incidenceDuration E x) →
    ∀ (X : Type*) [MeasurableSpace X] (old : Measure X) [IsFiniteMeasure old]
      (oldCode : X → ℕ × (Fin 2 → ℤ)), Measurable oldCode →
    ∀ (F : Finset (ℕ × (Fin 2 → ℤ))) (mass floor : ℝ),
      0 < old.real univ → 0 < mass → 0 < floor → mass ≤ (μ.restrict S).real univ →
      (∀ z ∈ F, floor / (Df : ℝ) ^ 3 ≤ old.real (oldCode ⁻¹' {z})) →
      (∀ p ∈ E, actualBaseCell Df b u p ∈ F) →
    ∀ φc : ℝ, 0 ≤ φc →
      (∀ cell, ((μ.restrict S).prod volume).real (E ∩ actualBaseCell Dc b u ⁻¹' {cell}) ≤
        φc / (Dc : ℝ) ^ 3) →
      512 * φc / θ < oldCellDensity mass floor (old.real univ) / (C * (Df : ℝ) ^ ε) →
    ∃ n : ℕ, ∃ q : Fin n → PhysicalPlank Df,
      (n : ℝ) ≤ (C * (Df : ℝ) ^ (2 + ε) /
        oldCellDensity mass floor (old.real univ)) * (μ.restrict S).real univ ∧
      (∀ j, (q j).narrow < 1 / (Dc : ℝ)) ∧
      (∀ j, (oldCellDensity mass floor (old.real univ) / (C * (Df : ℝ) ^ ε)) *
        (q j).narrow * (q j).wide ≤
        (μ.restrict S).real (firstAssignment (fun j => (q j).fitSet b u) j)) ∧
      mass / 2 ≤ ∑ j, (μ.restrict S).real (firstAssignment (fun j => (q j).fitSet b u) j) := by
  obtain ⟨η, hη, C, hC, hcover⟩ := thin_plank_cover_of_retained_old_cells ε hε
  refine ⟨η, hη, C, hC, ?_⟩
  intro Df Dc hDf hDc α _ μ _ S hS b u hb hu hbu E hE hunit θ hθ hlong hdur X _ old _
    oldCode hcode F mass floor hold hmass hfloor hm hcells hvisited φc hφc hcap hsparse
  have hthick := retained_thick_plank_cap_of_cell_caps hDc (Dp := Df) μ S hS b u hb hu
    (fun x hx => (hbu x hx).2) E hE hunit hθ hdur hφc hcap
  exact hcover Df hDf α μ S hS b u hb hu hbu E hE hunit
    (fun x hx => (ENNReal.ofReal_le_ofReal hlong).trans (hdur x hx))
    X old oldCode hcode F mass floor hold hmass hfloor hm hcells hvisited
    (1 / (Dc : ℝ)) (512 * φc / θ) hsparse hthick

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
