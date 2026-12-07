import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__framedPrimitivePairing.PairingBounds

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open scoped ContDiff Manifold

/-- Uniform chart curvature bounds and a primitive-independent upper bound for
the adjusted Chern--Simons charge of a framed solution. -/
theorem Submission.Weinstein.framedPrimitivePairing
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]
    [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
    (a : OneForm I (M := M)) (c : BoxCover I M) (g : Background a c)
    (h : OneForm I (M := M)) (L b : ℝ) :
    1 ≤ L → ∃ D : ℝ, L ≤ D ∧ ∀ (r : ℝ) (u : Configuration I M), 1 ≤ r →
      Solves g h r u → Pointwise g L r u →
      CurvaturePairing I c D r (energy g b u) (charge g h u) :=
  Submission.Obl.Weinstein__framedPrimitivePairing.framed_primitive_pairing g h L b
