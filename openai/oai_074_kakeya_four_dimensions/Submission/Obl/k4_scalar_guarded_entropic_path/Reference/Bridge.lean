import Submission.Obl.k4_scalar_guarded_entropic_path.Reference.Stage
import Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.PreparedViews

/-!
# The reference hypotheses from the prepared common mask

The exceptional sets of `Reference` are literally those of `PathGeometry.PathMeasures`.
A selected world law of a candidate view on a set `E` inside the prepared common core
charges none of the pure and angular exceptions requested by the candidate's
`DensityTests`; with the test menus containing `pureGrid scale m`, the terminal depth
and an angular grid, this gives the `pure_null`, `terminal_null` and `angular_null`
fields of `CandidateInput`.
-/

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_guarded_entropic_path.Reference

open MeasureTheory Set
open Submission.Obl.k4_scalar_linear_critical_extremizers
open Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry
open Submission.Obl.k4_scalar_guarded_entropic_path.PathGeometry.PathMeasures

noncomputable section

theorem pureExc_eq_pureException (p : Code) (k : ℕ) (g : Fin (p.1 k)) (r τ : ℝ) :
    pureExc p k g r τ = pureException p k g r τ := rfl

theorem angExc_eq_angularException (p : Code) (k : ℕ) (g : Fin (p.1 k)) (u τ : ℝ) :
    angExc p k g u τ = angularException p k g u τ := rfl

variable {α : Type*} [Fintype α] {root final : Code} {D S₀ η : ℝ}

/-- A selected world law on a subset of the prepared core charges no requested pure
exception. -/
theorem selected_pure_null (views : α → OriginalView root final D S₀ η) (ε u : α → ℝ)
    (tests : (a : α) → DensityTests (views a).parent) (k : ℕ)
    {E : Set (Fin (Split.W final k) × State)} (hE : E ⊆ PreparedViews.core views ε u tests k)
    (a : α) {r : ℝ} (hr : r ∈ (tests a).pure)
    (g : Fin (Split.W (views a).parent ((views a).suffixChain.sample k))) :
    (views a).suffixChain.selectedWorldLaw k E g
      (pureExc (views a).parent ((views a).suffixChain.sample k) g r (tests a).tolerance) = 0 :=
  PreparedViews.current_pure_null views ε u tests k
    ((PathMeasures.normalizedWorldMixture final k).restrict E) (Measure.restrict_mono hE le_rfl) a r hr g

/-- A selected world law on a subset of the prepared core charges no requested angular
exception. -/
theorem selected_angular_null (views : α → OriginalView root final D S₀ η) (ε u : α → ℝ)
    (tests : (a : α) → DensityTests (views a).parent) (k : ℕ)
    {E : Set (Fin (Split.W final k) × State)} (hE : E ⊆ PreparedViews.core views ε u tests k)
    (a : α) {b : ℝ} (hb : b ∈ (tests a).angular)
    (g : Fin (Split.W (views a).parent ((views a).suffixChain.sample k))) :
    (views a).suffixChain.selectedWorldLaw k E g
      (angExc (views a).parent ((views a).suffixChain.sample k) g b (tests a).tolerance) = 0 :=
  PreparedViews.current_angular_null views ε u tests k
    ((PathMeasures.normalizedWorldMixture final k).restrict E) (Measure.restrict_mono hE le_rfl) a b hb g

/-- The three null fields of `CandidateInput` for a selected world law on a subset of the
prepared core, when the candidate's test menus contain the mesh depths, the terminal
depth and the angular grid. -/
theorem selected_nulls (views : α → OriginalView root final D S₀ η) (ε u : α → ℝ)
    (tests : (a : α) → DensityTests (views a).parent) (k : ℕ)
    {E : Set (Fin (Split.W final k) × State)} (hE : E ⊆ PreparedViews.core views ε u tests k)
    (a : α) {scale : ℝ} {m : ℕ} {us : Finset ℝ}
    (hpure : pureGrid scale m ⊆ (tests a).pure) (hL : Split.L (views a).parent ∈ (tests a).pure)
    (hang : us ⊆ (tests a).angular) :
    (∀ g (j : Fin (m ^ 2 + 1)), (views a).suffixChain.selectedWorldLaw k E g
        (pureExc (views a).parent ((views a).suffixChain.sample k) g
          (scale * ((j : ℝ) / (m : ℝ))) (tests a).tolerance) = 0) ∧
      (∀ g, (views a).suffixChain.selectedWorldLaw k E g
        (pureExc (views a).parent ((views a).suffixChain.sample k) g
          (Split.L (views a).parent) (tests a).tolerance) = 0) ∧
      (∀ g, ∀ u ∈ us, (views a).suffixChain.selectedWorldLaw k E g
        (angExc (views a).parent ((views a).suffixChain.sample k) g u (tests a).tolerance) = 0) :=
  ⟨fun g j => selected_pure_null views ε u tests k hE a (hpure (mem_pureGrid scale m j)) g,
    fun g => selected_pure_null views ε u tests k hE a hL g,
    fun g b hb => selected_angular_null views ε u tests k hE a (hang hb) g⟩

end

end Submission.Obl.k4_scalar_guarded_entropic_path.Reference
