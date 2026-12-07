import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ThinPlanks
import Submission.Obl.k4_initial_horizon_bound.CellCount
import Submission.Obl.k4_initial_horizon_bound.VisitedCells

/-!
The T1 input table is made from actual positive-duration incidences, using the
accepted neighboring-cell transfer. Its size is charged to an earlier measure's
whole-cell floors. No floor is required to survive the current source selection.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open scoped ENNReal BigOperators
open Submission.Lib.K4ContinuousPlanks Submission.Lib.K4FinitePlankAtlases
open Submission.Obl.k4_initial_horizon_bound
open Submission.Obl.k4_plank_projected_multiplicity
  (expandProjectedCells localCellOffsets)

noncomputable section

/-- The effective density after the fixed neighboring-cell expansion. The
denominator is the earlier whole-class mass, not a selected conditional prior. -/
def oldCellDensity (mass floor oldMass : ℝ) : ℝ :=
  mass * floor / (121 * oldMass)

/-- Actual incidence duration and original whole-cell mass witnesses manufacture
the mark table of the thin-plank cover. The original witnesses may precede every
cut defining `E` and the current line law `μ`. -/
theorem thin_plank_cover_of_old_cells (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ), 1 ≤ D →
    ∀ (α : Type*) [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
      (b u : α → Plane), Measurable b → Measurable u →
      (∀ x, ‖b x‖ ≤ 1 ∧ ‖u x‖ ≤ 1) →
    ∀ E : Set (α × ℝ), MeasurableSet E → E ⊆ univ ×ˢ Icc (0 : ℝ) 1 →
      (∀ x, ENNReal.ofReal ((D : ℝ) ^ (-η)) ≤ incidenceDuration E x) →
    ∀ (X : Type*) [MeasurableSpace X] (old : Measure X) [IsFiniteMeasure old]
      (oldCode : X → ℕ × (Fin 2 → ℤ)), Measurable oldCode →
    ∀ (F : Finset (ℕ × (Fin 2 → ℤ))) (mass floor : ℝ),
      0 < old.real univ → 0 < mass → 0 < floor → mass ≤ μ.real univ →
      (∀ z ∈ F, floor / (D : ℝ) ^ 3 ≤
        old.real (oldCode ⁻¹' {z})) →
      (∀ p ∈ E, actualBaseCell D b u p ∈ F) →
    ∀ s₀ φ : ℝ,
      φ < oldCellDensity mass floor (old.real univ) / (C * (D : ℝ) ^ ε) →
      (∀ p : PhysicalPlank D, s₀ ≤ p.narrow →
        μ.real (p.fitSet b u) ≤ φ * p.narrow * p.wide) →
    ∃ m : ℕ, ∃ p : Fin m → PhysicalPlank D,
      (m : ℝ) ≤ (C * (D : ℝ) ^ (2 + ε) /
        oldCellDensity mass floor (old.real univ)) * μ.real univ ∧
      (∀ j, (p j).narrow < s₀) ∧
      (∀ j, (oldCellDensity mass floor (old.real univ) / (C * (D : ℝ) ^ ε)) *
        (p j).narrow * (p j).wide ≤
        μ.real (firstAssignment (fun j => (p j).fitSet b u) j)) ∧
      mass / 2 ≤ ∑ j, μ.real (firstAssignment (fun j => (p j).fitSet b u) j) := by
  obtain ⟨η, hη, C, hC, hcover⟩ := thin_plank_cover ε hε
  refine ⟨η, hη, C, hC, ?_⟩
  intro D hD α _ μ _ b u hb hu hbu E hE hunit hlong X _ old _ oldCode hcode F
    mass floor hold hmass hfloor hm hcells hvisited s₀ φ hφ hthick
  classical
  have hDp : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  let J : α → Finset (Fin D) := positiveTimeMarks D E
  let V := expandProjectedCells F localCellOffsets
  have hJ : Measurable J := measurable_positiveTimeMarks D hE
  have hJlong (x : α) : (D : ℝ) ^ (1 - η) ≤ ((J x).card : ℝ) := by
    rw [sub_eq_add_neg, Real.rpow_add hDp, Real.rpow_one]
    exact positiveTimeMarks_card_lower hD E hunit x (by positivity) (hlong x)
  have hmark (x : α) (j : Fin D) (hj : j ∈ J x) :
      ((j : ℕ), fun k : Fin 2 =>
        ⌊(D : ℝ) * (b x + (((((j : ℕ) : ℝ) + 1 / 2) / D) • u x)) k⌋) ∈ V :=
    positiveTimeMarks_visited_table hD b u (fun x => (hbu x).2) E F hvisited x j hj
  have hcard : (V.card : ℝ) ≤ mass * (D : ℝ) ^ 3 /
      oldCellDensity mass floor (old.real univ) := by
    have hF : (F.card : ℝ) ≤ old.real univ / (floor / (D : ℝ) ^ 3) :=
      original_cell_card_le old oldCode hcode F (by positivity) hcells
    calc
      _ ≤ 121 * (F.card : ℝ) := by exact_mod_cast expanded_visited_table_card F
      _ ≤ 121 * (old.real univ / (floor / (D : ℝ) ^ 3)) :=
        mul_le_mul_of_nonneg_left hF (by norm_num)
      _ = _ := by
        unfold oldCellDensity
        field_simp [hmass.ne', hfloor.ne', hold.ne']
  exact hcover D hD α μ b u hb hu hbu J
    (fun S => hJ (measurableSet_singleton S)) hJlong V hmark mass
    (oldCellDensity mass floor (old.real univ)) hmass
    (by unfold oldCellDensity; positivity) hm hcard s₀ φ hφ hthick

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
