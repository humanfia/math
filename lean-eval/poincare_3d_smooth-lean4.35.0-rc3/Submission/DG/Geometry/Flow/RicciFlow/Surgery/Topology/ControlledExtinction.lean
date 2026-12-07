-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PoincareControl.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ControlledExtinction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ThreeManifold.PoincareStandard
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.FiniteHistory
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PoincareControl.lean ======
section


namespace DifferentialGeometry.PDE.RicciFlow.Surgery

universe u

namespace FiniteSurgeryHistory

def poincareControlled (H : FiniteSurgeryHistory.{u}) : Prop := H.cutCapTrace.poincareControlled

theorem poincareControlled_iff (H : FiniteSurgeryHistory.{u}) :
    H.poincareControlled ↔ H.controlledBy Topology.componentIsPoincareStandard := Iff.rfl

theorem discarded_poincareStandard (H : FiniteSurgeryHistory.{u}) (h : H.poincareControlled)
    (i : Fin H.eventCount) (C : ConnectedComponents (H.event i).transition.discarded.Carrier) :
    Topology.isPoincareStandard ((H.event i).transition.discarded.component C).Carrier := h i C

theorem extinct_poincareControlled_trace (H : FiniteSurgeryHistory.{u})
    (h : H.poincareControlled) {T : ℝ} (hext : H.extinctAt T) :
    H.cutCapTrace.poincareControlled ∧ H.cutCapTrace.extinct := ⟨h, H.extinct_trace hext⟩

end FiniteSurgeryHistory

end DifferentialGeometry.PDE.RicciFlow.Surgery
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/PoincareControl.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ControlledExtinction.lean ======
section


noncomputable section

open Manifold
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery

universe u

structure PoincareControlledExtinction (M : ClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) where
  history : FiniteSurgeryHistory.{u}
  time : ℝ
  time_pos : 0 < time
  initial : history.InitialIdentification M g
  controlled : history.poincareControlled
  extinct : history.extinctAt time

namespace PoincareControlledExtinction

variable {M : ClosedOrientedManifold.{u} 3} {g : SmoothRiemannianMetric (𝓡 3) M.Carrier}
  (W : PoincareControlledExtinction M g)

theorem time_eq : W.time = W.history.terminalTime := W.extinct.1

theorem terminal_isEmpty : IsEmpty (W.history.stage (Fin.last W.history.eventCount)).Carrier :=
  W.extinct.2

def initialCutCapIdentification : W.history.cutCapTrace.InitialIdentification M :=
  W.initial.cutCapIdentification

theorem initialCutCapIdentification_map :
    W.initialCutCapIdentification.1 = W.initial.diffeomorph := rfl

theorem initial_metric_eq (x : M.Carrier) (v w : TangentSpace (𝓡 3) x) :
    (W.history.initialMetric 0).inner (W.initial.diffeomorph x)
      (mfderiv (𝓡 3) (𝓡 3) W.initial.diffeomorph x v)
      (mfderiv (𝓡 3) (𝓡 3) W.initial.diffeomorph x w) = g.inner x v w :=
  W.initial.metric_eq x v w

theorem controlled_extinct_trace :
    W.history.cutCapTrace.poincareControlled ∧ W.history.cutCapTrace.extinct :=
  W.history.extinct_poincareControlled_trace W.controlled W.extinct

end PoincareControlledExtinction

end DifferentialGeometry.PDE.RicciFlow.Surgery
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ControlledExtinction.lean ======
