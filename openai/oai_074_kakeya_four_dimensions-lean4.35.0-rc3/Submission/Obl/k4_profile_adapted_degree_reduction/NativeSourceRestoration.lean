import Submission.Obl.k4_profile_adapted_degree_reduction.ActualEngineTests
import Submission.Obl.k4_physical_parent_potential_candidates.Restoration

namespace Submission.Obl.k4_profile_adapted_degree_reduction.ConicEngine

open Set MeasureTheory MvPolynomial
open Submission.Lib.K4ChartLifting
open Submission.Obl.k4_physical_parent_potential_candidates (RestorationOutput)

noncomputable section

/-- The final coordinate and measurable-selection bridge for an already
constructed pair of global native tests. Every hypothesis concerns the
literal source and the literal polynomial lift. -/
def NativeSourceRestoration : Prop :=
  ∀ (ν : Measure Ln) [IsFiniteMeasure ν] (Fr : Frame)
    (delta B K Ceng Aeng Kc root width Mcoef : ℝ) (T j : ℕ)
    (Lines : Set Ln) (Source : Set Ev),
    Fr.q = ((2 : ℝ)^T)⁻¹ → Fr.t₀ = (j : ℝ)/(2 : ℝ)^T →
    0 < delta → 0 < B → 0 < width → width/delta ≤ 1 →
    1 ≤ Ceng → 2 ≤ Aeng → root ≤ width/delta →
    MeasurableSet Source →
    (∀ p ∈ Source, p.1 ∈ Lines ∧
      p.2 ∈ Icc ((j : ℝ)/(2 : ℝ)^T) (((j : ℝ)+1)/(2 : ℝ)^T)) →
    SourceTestPair Fr delta B K Ceng Aeng Kc root (width/delta) Source
      (fun p => (p.2-Fr.t₀)/Fr.q) →
    (∀ Test : Po, Test.totalDegree ≤ 2 →
      (∀ d, |Test.coeff d| ≤ Ceng*(Aeng*Kc)^Ceng) →
      ∀ d, |(liftOrig Fr delta B K Test).coeff d| ≤ Mcoef) →
    RestorationOutput (ν.prod volume) Mcoef (1280*Ceng*Aeng^Ceng) B width 1 T j Lines Source

end
end Submission.Obl.k4_profile_adapted_degree_reduction.ConicEngine
