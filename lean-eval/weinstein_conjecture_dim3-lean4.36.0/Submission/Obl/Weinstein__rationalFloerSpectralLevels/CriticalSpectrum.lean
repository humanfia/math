import Submission.Lib.FramedFloerTransport
import Submission.Obl.Weinstein__chargeBoundInFixedGrading
import Submission.Obl.Weinstein__gradedMonopoleTubeCompactness
import Submission.Obl.Weinstein__rationalFloerSpectralLevels.CompactValues

/-! Adapted from the o028 split by x0061/x0106, commit e62667c.

Compact action spectra at regular fibers of a fixed degree. -/

namespace Submission.Obl.Weinstein__rationalFloerSpectralLevels

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.MonopoleCurve Submission.Lib.FramedFloerTransport
open Filter Set
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

theorem compact_spectrum_on_tail (d : ℤ) :
    ∃ S : ℝ, ∀ r > S,
      (∀ u, Solves g h r u → u.spinor ≠ 0 → inGap g r u 1 0) →
      IsCompact (criticalValues g h r d) := by
  obtain ⟨T, K, p, hp, hcharge⟩ :=
    Weinstein.chargeBoundInFixedGrading E H I M a c g h 1 1 d le_rfl
  obtain ⟨S, htubes⟩ :=
    Weinstein.gradedMonopoleTubeCompactness E H I M a c g h d T K p hp (by
      simpa only [one_mul] using hcharge)
  refine ⟨S, ?_⟩
  intro r hr hregular
  apply compact_values_of_tubes g h r d hregular
  intro ρ hρ
  obtain ⟨F, hcover⟩ := htubes r hr ρ hρ
  exact ⟨F, hcover.self_of_nhds⟩

end Submission.Obl.Weinstein__rationalFloerSpectralLevels
