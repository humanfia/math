import Submission.Lib.FiniteBorelFiltration
import Submission.Obl.Weinstein__finiteBorelCriticalCrossings.FromLocalization
import Submission.Obl.Weinstein__finiteBorelCriticalCrossings.SignedDegrees
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees
import Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration

/-! Apply the single-orbit and autonomous children to the finite Borel space
used by the capped continuation maps. -/

noncomputable section

namespace Submission.Obl.Weinstein__finiteBorelCriticalCrossings.FiberLayers

open Set FamilyIndex ProjectiveCell BorelDegree
open Submission.Lib.FiniteBorelFiltration Submission.Lib.FiniteMorseApproximation

variable {Q : Type*} (P : Family Q) {L C : ℝ} (iso : P.Isolated L C)
  (D : Collars P L C) (N : ℕ)

def model : Presentation P.realDim P.complexDim N (BorelSpace P N) where
  project := BorelLift.project _ _ _
  quotient := BorelLift.project_open
  fiber _ _ := BorelLift.project_eq

abbrev Layers (p : Parameter) (lo : Option ℝ) (v : ℝ) :=
  Filtration (model P N) (P.action L p) P.block ((system P iso D N).flow p)
    D.T ((system P iso D N).action p) lo v

theorem layers (hN : 0 < N) (p : Parameter) {lo : Option ℝ} {v : ℝ}
    (hlt : ∀ r, lo = some r → r < v)
    (hreg : ∀ x, P.LowCritical L v p x → regularOrbit (P.action L p) x) :
    Nonempty (Layers P iso D N p lo v) := by
  apply Submission.Weinstein.stoppedBorelMorseFiltration P.realDim P.complexDim N
    (BorelSpace P N) (model P N) (P.action L p) P.block (P.flow p) _ _
    D.T lo v hN D.time_nonneg hlt iso.compact iso.invariant
    (SelectorSlope.action_smooth P iso p) (SelectorSlope.action_invariant P iso p)
    ((P.ramps.segments zero_le_one D.time_nonneg D.window).isolates_midpoint p)
    (iso.resting p) (iso.descent p) (fun x hK hc hv => hreg x ⟨hK,hc,hv⟩)
  · intro t x w
    exact BorelLift.flow_project (Coord N) P.ramps (equivariance P iso) p t x w
  · intro x w
    exact BorelLift.observe_project (potential P iso) (invariant P iso) p x w

include iso in
theorem free (hN : 0 < N) (p : Parameter) {x : P.Space} {n : ℕ} (hn : 0 < n)
    (hc : critical (P.action L p) x) (hr : regularOrbit (P.action L p) x) (hx : x.2 ≠ 0) :
    ¬ (model P N).localExact (P.action L p) x n → FreeDegree (index (P.action L p) x) n N :=
  Submission.Weinstein.freeBorelOrbitCriticalDegrees _ _ N _ (model P N) (P.action L p)
    x n hN hn (SelectorSlope.action_smooth P iso p) (SelectorSlope.action_invariant P iso p) hc hr hx

include iso in
theorem fixed (hN : 0 < N) (p : Parameter) {x : P.Space} {n : ℕ} (hn : 0 < n)
    (hc : critical (P.action L p) x) (hr : regularOrbit (P.action L p) x) (hx : x.2 = 0) :
    (¬ (model P N).localExact (P.action L p) x n ↔ FixedDegree (index (P.action L p) x) n N) ∧
      (model P N).localRankAtMostOne (P.action L p) x n :=
  Submission.Weinstein.fixedBorelOrbitCriticalGroups _ _ N _ (model P N) (P.action L p)
    x n hN hn (SelectorSlope.action_smooth P iso p) (SelectorSlope.action_invariant P iso p) hc hr hx

end Submission.Obl.Weinstein__finiteBorelCriticalCrossings.FiberLayers
