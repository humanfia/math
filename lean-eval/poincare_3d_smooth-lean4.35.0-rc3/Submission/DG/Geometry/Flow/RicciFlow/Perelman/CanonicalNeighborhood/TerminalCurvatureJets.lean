-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalCurvatureJets.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeFields
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.TerminalRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalRegularity.lean ======
section


set_option autoImplicit false

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood

universe u uE uH

open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}

def TerminalJetContinuous (F : PointedFlowData.{u, uE, uH} (I := I) D) (b : ℝ) : Prop :=
  letI : TopologicalSpace F.M := F.topology
  letI : ChartedSpace H F.M := F.charted
  letI : IsManifold I ∞ F.M := F.smooth
  letI : IsManifold I 1 F.M :=
    IsManifold.of_le (I := I) (M := F.M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) F.M := by
    change IsManifold I ∞ F.M
    infer_instance
  letI : SigmaCompactSpace F.M := F.sigmaCompact
  letI : T2Space F.M := F.t2
  ∀ (k : ℕ) (x : F.M) (v : Fin (4 + k) → TangentSpace I x),
    ContinuousWithinAt (fun t : ℝ => nablaKRm04Field (I := I) F.S t k x v) (Set.Iic b) b

structure IsAncientKappaSolutionTerminal (kappa : ℝ)
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : Prop where
  toAncient : IsAncientKappaSolution (I := I) kappa F
  terminalJets : TerminalJetContinuous (I := I) F 0

theorem IsAncientKappaSolutionTerminal.ancient {kappa : ℝ}
    {F : PointedFlowData.{u, uE, uH} (I := I) D}
    (h : IsAncientKappaSolutionTerminal (I := I) kappa F) :
    IsAncientKappaSolution (I := I) kappa F :=
  h.toAncient

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalCurvatureJets.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

section Ancient

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem terminalJetContinuous_of_ancientFlow
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) :
    TerminalJetContinuous (I := I3) F 0 := by
  intro k x v
  exact solution_nablaKRm04_eval_continuousWithinAt_terminal F.S F.isSolution
    (a := (-1 : ℝ)) (b := 0) (by norm_num) (fun _ ht => ht.2)
    (fun _ ht => ht.2) k x v

theorem isAncientKappaSolutionTerminal_of_ancient {kappa : ℝ} {D : RealTimeInterval}
    {F : PointedFlowData.{u, 0, 0} I3 D}
    (hF : IsAncientKappaSolution (I := I3) kappa F) :
    IsAncientKappaSolutionTerminal (I := I3) kappa F := by
  refine ⟨hF, ?_⟩
  intro k x v
  apply solution_nablaKRm04_eval_continuousWithinAt_terminal F.S F.isSolution
    (a := (-1 : ℝ)) (b := 0) (by norm_num) _ _ k x v
  · intro t ht
    rw [hF.carrier_eq]
    exact ht.2
  · intro t ht
    rw [hF.regular_eq]
    exact ht.2

end Ancient

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalCurvatureJets.lean ======
