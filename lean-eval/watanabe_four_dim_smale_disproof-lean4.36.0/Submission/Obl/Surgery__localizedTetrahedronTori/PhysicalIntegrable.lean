import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalCorrection
import Submission.Obl.Surgery__localizedTetrahedronTori.SquareIntegrability

/-! Absolute convergence of the corrected physical graph integrals. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels.Selection
open PairMapPolar PhysicalSurgerySystem Set Filter Topology Function MeasureTheory
open Submission.Lib TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Obl.Surgery__cutTorusClutchingPeriod
open scoped ContDiff
noncomputable section

variable {S : PhysicalSurgerySystem.System} (F : Selection S) (a b : Bool)

def squareCoordinates : Panels.SquareCoordinates where
  position := F.farField a b
  smooth := F.smooth_farField a b
  outside q _ x hx := F.farField_fixed a b q (by linarith)

def squareForm (A : Potential) (hA : ContDiff ℝ ∞ A) (hs : Prism.pull swap A = A)
    {r : ℝ} (hr : ∀ z : PairChart, r < max ‖z.2.1‖ ‖z.2.2‖ → A =ᶠ[𝓝 z] 0) : Panels.SquarePairForm where
  coordinates := F.squareCoordinates a b
  form := F.corrected a b A
  smooth z _ _ hu := F.smooth_corrected a b A (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)) hA.contDiffAt
  symmetric _ _ hn := F.symmetric_corrected a b A hn hA hs
  exterior := by
    obtain ⟨R,hR,h⟩ := F.exterior_corrected a b A hr
    exact ⟨R,hR,fun z _ hn he ↦ h z hn he⟩

theorem integrable_corrected (A : Potential) (hA : ContDiff ℝ ∞ A) (hs : Prism.pull swap A = A)
    {r : ℝ} (hr : ∀ z : PairChart, r < max ‖z.2.1‖ ‖z.2.2‖ → A =ᶠ[𝓝 z] 0) :
    IntegrableOn (density (F.corrected a b A)) configurations :=
  SquareIntegrability.of_form (F.squareForm a b A hA hs hr) (F.corrected a b A) rfl

end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels.Selection
