import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Comparison
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.GaugeInverse
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialWindow
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.StationaryOrbitCalibration

/-! The ordinary Coulomb cutoffs detect the index on a neighborhood of each smooth gauge orbit. -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.CoulombTrialData
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade (coefficientDistance)
open Submission.Obl.Weinstein__chargeBoundInFixedGrading (regular_hessian_square frame_components_continuous)
open Filter
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {h : OneForm I (M := M)} {r : ℝ} {w : Configuration I M} (sol : Solves g h r w)

theorem orbit_comparison (h : OneForm I (M := M)) {r : ℝ} (hr : 0 < r) : OrbitComparison g h r := by
  intro w sol
  have square := regular_hessian_square g r (fun _ => w) Prod.fst (fun _ => sol.1)
    ((frame_components_continuous g w.potential).comp continuous_snd) (sol.1.continuous.comp continuous_snd)
    continuous_fst
  obtain ⟨j,_,_,_,hj,_⟩ := square.indices
  have grade := (Submission.Obl.Weinstein__chargeBoundInFixedGrading.hasGrading_iff_windowIndex g r w j).mpr hj
  obtain ⟨ε,hε,orbit⟩ := Spectral.TrialGauge.stationary_grade_band g sol hr grade
    (Spectral.CoulombGrading.fixed_index_window g sol grade)
  refine ⟨j,grade,ε,hε,?_⟩
  intro q hq unit
  let qc := Complex.conjCLE.contDiff.contMDiff.comp hq
  have h1 (x : M) : (star (q x))*star (star (q x)) = 1 := by rw [star_star,mul_comm]; exact unit x
  obtain ⟨B,cut⟩ := eventually_atTop.mp (orbit qc h1)
  refine ⟨B,?_⟩
  intro k hk u hu δ z pos small near band
  have close := (TrialGauge.inverse_distance hq g unit sol.1 hu r).le.trans near
  exact (cut k hk hu r hr close δ pos small z band).2

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison
