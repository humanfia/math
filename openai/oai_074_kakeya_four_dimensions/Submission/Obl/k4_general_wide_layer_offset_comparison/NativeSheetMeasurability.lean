-- Adapted from this LOT tree, obligation o254, branch x0898, commit 91a4f454, file Submission/Obl/k4_general_parent_wide_layer_candidates/NativeSheetMeasurability.lean. Namespace and internal imports renamed to Submission.Obl.k4_general_wide_layer_offset_comparison.
import Submission.Obl.k4_general_wide_layer_offset_comparison.ActualNativeSheets

namespace Submission.Obl.k4_general_wide_layer_offset_comparison

open MeasureTheory MvPolynomial
open Submission.Obl.k4_stable_native_signal_oscillation
open Submission.Obl.k4_general_parent_projected_layers.NativeMesh
open Native.SheetComparison

noncomputable section

namespace Parent

variable {α : Type} [MeasurableSpace α] (p : Parent α)

theorem measurable_nativeSheetPoint (hbase : p.Basic) (M : ℕ → ℝ) (k : ℕ) (s : ℝ)
    (Q : Fin (p.n k s)) : Measurable (p.nativeSheetPoint M k s Q) := by
  exact (p.toModel.parentSupportZoom (p.withLoss M).toParams k s Q).measurable_nativePoint.comp
    (p.toModel.measurable_nativePoint k (hbase k).1)

theorem measurable_nativeSheetBase (hbase : p.Basic) (M : ℕ → ℝ) (k : ℕ) (s : ℝ)
    (Q : Fin (p.n k s)) : Measurable (p.nativeSheetBase M k s Q) := by
  exact (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_rootBaseCoordinates.comp (p.measurable_nativeSheetPoint hbase M k s Q))

/-- The native branch is read measurably from the original incidence.
This uses only the measurable trajectory data, on an arbitrary measurable α. -/
theorem measurable_nativeSheetBranch (hbase : p.Basic) (M : ℕ → ℝ) (k : ℕ) (s : ℝ)
    (Q : Fin (p.n k s)) : Measurable (p.nativeSheetBranch M k s Q) := by
  let F := (p.toModel.parentSupportZoom (p.withLoss M).toParams k s Q).push (p.F k s Q)
  let d := fun ω : α × ℝ => eval (fun i => p.nativeSheetPoint M k s Q ω i) (pderiv 3 F)
  have hd : Measurable d := (pderiv 3 F).continuous_eval.measurable.comp
    ((PiLp.continuous_ofLp 2 _).measurable.comp (p.measurable_nativeSheetPoint hbase M k s Q))
  have heq : p.nativeSheetBranch M k s Q = fun ω => decide (0 < d ω) := by
    funext ω
    simp only [nativeSheetBranch, branch, snoc_rootBase]
    rfl
  rw [heq]
  apply measurable_to_countable'
  intro b
  cases b
  · simpa [Set.preimage] using (measurableSet_le hd measurable_const : MeasurableSet {ω | d ω ≤ 0})
  · simpa [Set.preimage] using (measurableSet_lt measurable_const hd : MeasurableSet {ω | 0 < d ω})

end Parent
end
end Submission.Obl.k4_general_wide_layer_offset_comparison
