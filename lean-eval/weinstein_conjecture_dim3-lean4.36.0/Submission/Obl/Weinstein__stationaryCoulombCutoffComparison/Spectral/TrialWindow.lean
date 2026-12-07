-- The nullity estimate is adapted from o058/x0167, KernelWindow.lean at 8aee451.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.FullOrbit
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.KernelConjugate
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.DegenerateOrbitBand

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombGrading

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Module Set Filter DiscreteSpectral
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M} (hu : Solves g h r u)

local notation "A" => operator g (And.left hu) r 1

theorem nullity_le_window : finrank ℝ (LinearMap.ker A) ≤ windowRank g r u 1 1 := by
  change _ ≤ finrank ℝ (SpectralBands.band g r u 1 (Ico 0 1))
  rw [← VariationHilbert.band_rank g hu.1 r 1 (Ico 0 1)]
  let b := (hessian_resolution_of_weak_eigen g hu.1 r 1
    (fun e _ he => weakEigen_smooth_rep g r u 1 e hu.1 he)).some
  let := b.finite_band (operator_symmetric g hu.1 r 1) (J := Ico 0 1) (R := 1)
    (fun e he => by rw [abs_of_nonneg he.1]; exact he.2.le)
  exact Submodule.finrank_mono (fun v hv => Submodule.subset_span
    ⟨0, ⟨le_rfl,zero_lt_one⟩, by simpa only [zero_smul] using LinearMap.mem_ker.mp hv⟩)

/-- The endpoints of the index interval can be taken from the original stationary representative. -/
theorem fixed_index_window {j : ℤ} (grade : HasGrading g r u j) :
    ∃ κ > (0 : ℝ), TrialGauge.FullIndexWindow g hu κ (j - (windowRank g r u 1 1 : ℤ)) j := by
  obtain ⟨κ,hκ,cut⟩ := full_orbit_window g hu grade
  have rank := Int.ofNat_le.mpr (nullity_le_window g hu)
  refine ⟨κ,hκ,?_⟩
  intro q hq unit
  let sq := solves_gaugeChange g hq unit hu
  let B := operator g sq.1 r 1
  let e := TrialGauge.tests g hq unit
  have inter (v : Domain g) : B (e v) = e (A v) := TrialGauge.conjugate g hq unit hu.1 r v
  have kr := KernelLift.kernel_rank e inter
  filter_upwards [cut hq unit] with n hn U hU near
  obtain ⟨lo,hi⟩ := hn U hU near
  change j - (finrank ℝ B.ker : ℤ) ≤ _ at lo
  rw [kr] at lo
  exact ⟨(sub_le_sub_left rank j).trans lo,hi⟩

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombGrading
