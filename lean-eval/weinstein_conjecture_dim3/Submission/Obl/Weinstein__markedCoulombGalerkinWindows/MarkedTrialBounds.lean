-- Adapted from this LOT tree, o070/x0171 at deb4397, MarkedTrialBounds.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.StationaryDefect
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.StationaryEnergy
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialSobolevRadius

/-! Raw stationary measurements on the reference and sample cutoffs. -/
noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (onSmooth scalarBlock reference_solves connectionForm connection_components)
open MeasureTheory MorseIndex
open scoped Manifold ContDiff NNReal
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "C" => spatialSpace D (onSmooth g scalarBlock)
local notation "G₀" => GraphHilbert.testGraph (operator g (And.left (reference_solves g 0)) 0 1)

/-- A raw graph ball has one Sobolev radius for all cutoffs and all couplings at least one. -/
theorem fieldConfig_size (B : ℝ≥0) : ∃ R ≥ (0:ℝ), ∀ (v : Domain g) {r : ℝ},
    1 ≤ r → ‖G₀ v‖ ≤ B → sobolevSize g (fieldConfig g h r v) ≤ R := by
  have hh : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ (g.frame.components h) :=
    contMDiff_pi_module_iff.mpr fun j => Submission.Lib.ReebFlow.contMDiff_oneForm_apply h (g.frame.vec j)
  let d := ofSmooth g (hh.prodMk_space (contMDiff_const (c := ((0:Spinor),(0:ℝ)))))
  obtain ⟨R,hR,bound⟩ := CorrectedInterior.trial_sobolev_radius g 0 d 1 B
  refine ⟨R,hR,fun v r hr hv => ?_⟩
  have hroot : 1 ≤ Real.sqrt (2*r) := Real.one_le_sqrt.mpr (by linarith)
  have inv : |(Real.sqrt (2*r))⁻¹| ≤ (1:ℝ) := by
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_le_one_of_one_le₀ hroot
  apply bound v _ (Real.sqrt (2*r))⁻¹ inv hv
  · intro x
    funext j
    change g.frame.components h x j + g.frame.components (connectionForm g v) x j = _
    rw [connection_components]
    rfl
  · exact fun _ => rfl

/-- The fourth-moment cap is chosen before the graph ball. The raw Sobolev
radius can then be chosen before the cutoff on both marked backgrounds. -/
theorem marked_trial_bounds (T : ℝ) :
    ∃ S ≥ (0:ℝ), ∀ B : ℝ≥0, ∃ R ≥ (0:ℝ), ∀ (h' : OneForm I (M := M)), h'=0 ∨ h'=h →
      ∀ {n : ℕ} (d : C n) {r δ : ℝ} {z : ℤ}, 1 ≤ r → r ≤ T → δ ≤ 1 → ‖G₀ d.val‖ ≤ B →
      ‖monopoleResidual g (And.left (reference_solves g h')) 0
          (GraphHilbert.testGraph (operator g (And.left (reference_solves g h')) 0 1) d.val,r)‖^2 ≤ δ →
      degreeBand g r (fieldConfig g h' r d.val) n δ z →
      StationaryTrial g h' r S R δ n (fieldConfig g h' r d.val) z := by
  obtain ⟨S₀,hS₀,spin₀⟩ := StationaryEnergy.fourth_moment g 0 T
  obtain ⟨S₁,hS₁,spin₁⟩ := StationaryEnergy.fourth_moment g h T
  refine ⟨max S₀ S₁,hS₀.trans (le_max_left ..),fun B => ?_⟩
  obtain ⟨R₀,hR₀,size₀⟩ := fieldConfig_size g 0 B
  obtain ⟨R₁,hR₁,size₁⟩ := fieldConfig_size g h B
  refine ⟨max R₀ R₁,hR₀.trans (le_max_left ..),?_⟩
  intro h' mark n d r δ z hr hrT hδ hd residual band
  have low := ((fieldConfig_defect g h' hr d.val
    (no_scalar g ((mem_spatialSpace ..).mp d.property).2.1)).trans residual).trans hδ
  have sm := fieldConfig_smooth g h' r d.val
  have ext := fieldConfig_curvature g h' r d.val
  apply fieldConfig_trial g h' d hr z _ _ residual band
  · rcases mark with rfl | rfl
    · exact (spin₀ hr hrT _ sm ext low).trans (le_max_left ..)
    · exact (spin₁ hr hrT _ sm ext low).trans (le_max_right ..)
  · rcases mark with rfl | rfl
    · exact (size₀ _ hr hd).trans (le_max_left ..)
    · exact (size₁ _ hr hd).trans (le_max_right ..)

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
