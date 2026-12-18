import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordGraph
import Submission.Lib.CliffordTransport
import Submission.Lib.CliffordDisplacement
import Submission.Lib.CliffordAnchor
import Submission.Obl.Clifford__uniformDisplacementCharts
import Submission.Obl.Clifford__prescribedDisplacementFlow
import Submission.Obl.Clifford__displacementSpatialBounds
import Submission.Obl.Clifford__displacementMixedBounds
import Submission.Obl.Clifford__displacementPhysicalJets
import Submission.Obl.Clifford__closedOfPhysicalEstimates
set_option linter.unusedVariables false

/-!
# `Submission.Clifford.prescribedClosed`

Closedness of the reachable parameters follows from compactness once every
physical jet of a prescribed guarded graph is bounded a priori. The bound at
order `k` is assembled at each point of the domain from one displacement
chart: the chart carries the scalar flow, the flow gives spatial and then
mixed bounds through order `2k` at the centre, and these descend to the
physical jet of order `k`. All constants are chosen before the graph.
-/

namespace Submission.Obl.Clifford__prescribedClosed

open Submission.Lib.CliffordGraph Submission.Lib.CliffordTransport
open Submission.Lib.CliffordDisplacement

/-- The a priori estimate: uniform bounds of every order on the physical
domain for prescribed graphs with a fixed guard and third-jet bound. -/
theorem estimates (f : Scalar) (δ B : ℝ) (hf : SmoothOdd f) (hδ : 0 < δ) (k : ℕ) :
    ∃ A : ℝ, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → ∀ g : Scalar, SmoothOdd g → Guard g δ →
      (∀ z ∈ domain g, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j g z‖ ≤ B) →
      Prescribed f t g → ∀ z ∈ domain g, ‖iteratedFDeriv ℝ k g z‖ ≤ A := by
  obtain ⟨R, M, hR, hcharts⟩ := Submission.Clifford.uniformDisplacementCharts δ B hδ
  obtain ⟨D, hD⟩ := Submission.Clifford.displacementMixedBounds f R M hf hR
    (Submission.Clifford.displacementSpatialBounds f R M hf hR) (2 * k)
  obtain ⟨C, hC⟩ := Submission.Clifford.displacementPhysicalJets k B R M D hR
  refine ⟨C, fun t ht g hg hG hB hP z hz => ?_⟩
  obtain ⟨i, U, hU⟩ := hcharts g hg hG hB z hz
  obtain ⟨c, hc, hF⟩ := Submission.Clifford.prescribedDisplacementFlow f g t R M hf
    (Submission.Lib.CliffordAnchor.shape_of_guard hg hδ hG) ht hP hR z hz i U hU
  exact hC g hg hB z hz i U hU (hD (chart g z) i U hU.control c hc hF)

end Submission.Obl.Clifford__prescribedClosed

theorem Submission.Clifford.prescribedClosed : ∀ (a f : Submission.Lib.CliffordGraph.Scalar) (η δ : ℝ), 0 < η → 0 < δ → Submission.Lib.CliffordGraph.SmoothOdd a → Submission.Lib.CliffordGraph.SmoothOdd f → (∀ g, Submission.Lib.CliffordTransport.Band a η g → Submission.Lib.CliffordTransport.Guard g δ) → IsClosed {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ g : Submission.Lib.CliffordGraph.Scalar, Submission.Lib.CliffordTransport.Band a ((1-t)*η) g ∧ Submission.Lib.CliffordGraph.Prescribed f t g} :=
  Submission.Clifford.closedOfPhysicalEstimates
    fun f δ B hf hδ j => Submission.Obl.Clifford__prescribedClosed.estimates f δ B hf hδ j
