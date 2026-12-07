import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.AdaptedFrame
import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.FramedMeasure

/-! # The contact background constructed from three independent vector fields -/

namespace Submission.Obl.Weinstein__fixedDegreeCriticalFamily

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [Fact (Module.finrank ℝ E = 3)] [MeasurableSpace M] [BorelSpace M]

/-- Adapt an ordinary smooth tangent framing and glue its metric density to obtain
the full background for the framed contact monopole equations. -/
theorem background_of_frame {a : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (ha : IsContactForm3 I a F) (c : BoxCover I M) (f : Frame I M) : Nonempty (Background a c) := by
  obtain ⟨g, hunit, hcurl⟩ := AdaptedFrame.exists_adapted_frame f ha
  obtain ⟨ν, hν⟩ := FramedMeasure.exists_frame_volume g c
  exact ⟨⟨g, hunit, hcurl, ν, hν⟩⟩

/-- Pointwise independence of three global smooth vector fields suffices.
No metric, dual coframe, orientation of the chosen fields, or measure is required as input. -/
theorem background_of_independent {a : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (ha : IsContactForm3 I a F) (c : BoxCover I M) (v : Fin 3 → SmoothVectorField I (M := M))
    (hv : ∀ x, LinearIndependent ℝ (fun i => v i x)) : Nonempty (Background a c) :=
  background_of_frame ha c (AdaptedFrame.frameOfIndependent ha v hv)

end Submission.Obl.Weinstein__fixedDegreeCriticalFamily
