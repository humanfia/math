-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/NoncompactPointedLimit.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Compact
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardSliceSequence

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem pointedLimit_noncompact_of_connected_noncompact_sources
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps (I := I) X L phi)
    (hconnected : ∀ k : ℕ,
      @ConnectedSpace (X.obj (phi k)).M (X.obj (phi k)).topology)
    (hnoncompact : ∀ k : ℕ,
      @NoncompactSpace (X.obj (phi k)).M (X.obj (phi k)).topology) :
    @NoncompactSpace L.M L.topology := by
  let _ : TopologicalSpace L.M := L.topology
  constructor
  intro hcompact
  have hcompactSpace : CompactSpace L.M := ⟨hcompact⟩
  obtain ⟨k0, hk0⟩ := compactLimit_eventually_globalizes Phi hcompactSpace hconnected
  obtain ⟨_, _, _, _, _, _, hsourceCompact⟩ := hk0 k0 le_rfl
  exact (hnoncompact k0).noncompact_univ hsourceCompact.isCompact_univ

variable [FiniteDimensional ℝ E] [CompleteSpace E]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

theorem backwardSliceLimit_noncompact
    (hconnected : @ConnectedSpace F.M F.topology)
    (hnoncompact : @NoncompactSpace F.M F.topology)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps (I := I) (backwardSliceSequence F tau htau q) L phi) :
    @NoncompactSpace L.M L.topology :=
  pointedLimit_noncompact_of_connected_noncompact_sources Phi
    (fun _ => hconnected) (fun _ => hnoncompact)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
