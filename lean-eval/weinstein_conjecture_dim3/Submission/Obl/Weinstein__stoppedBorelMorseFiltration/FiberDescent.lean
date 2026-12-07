-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, FiberDescent.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.UpperDescent

/-! Rest values in the finite Borel block are exactly physical critical values. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.FamilyIndex

open Set Topology
open Submission.Lib.FiniteMorseApproximation
open ProjectiveCell BorelCoordinates
open StoppedFlow

variable {Q : Type*} (P : Family Q) {L C : ℝ} (iso : P.Isolated L C) (D : Collars P L C) (N : ℕ)

abbrev project := BorelLift.project (Fin P.realDim → ℝ) (Fin P.complexDim → ℂ) (Coord N)

variable (p : Parameter)

theorem act_project (x : P.Space) (w : AuxSphere (Coord N)) :
    (system P iso D N).action p (project P N (x,w)) = P.action L p x :=
  BorelLift.observe_project (potential P iso) (invariant P iso) p x w

theorem flow_project (t : ℝ) (x : P.Space) (w : AuxSphere (Coord N)) :
    (system P iso D N).flow p t (project P N (x,w)) = project P N (P.flow p t x,w) :=
  BorelLift.flow_project _ _ _ _ _ _ _

theorem critical_rest {x : P.Space} (hx : x ∈ P.block) (w : AuxSphere (Coord N)) :
    critical (P.action L p) x ↔ Rest (system P iso D N) p (project P N (x,w)) := by
  constructor
  · intro h t
    rw [flow_project,iso.resting p x hx h t]
  · intro h
    apply (iso.descent p x 1 zero_lt_one (fun t _ => (BorelLift.project_mem iso.invariant _ w).mp ?_)).2
    · have he := congrArg ((system P iso D N).action p) (h 1)
      rwa [flow_project,act_project,act_project] at he
    · rw [← flow_project P iso D N p,h t]
      exact (BorelLift.project_mem iso.invariant x w).mpr hx

theorem strict : Strict (system P iso D N) p := by
  intro z hz he
  obtain ⟨⟨x,w⟩,rfl⟩ := BorelLift.project_open.surjective z
  have hc (t) (ht : t ∈ Icc (0:ℝ) 1) : P.flow p t x ∈ P.block := by
    apply (BorelLift.project_mem iso.invariant _ w).mp
    rw [← flow_project P iso D N p]
    exact hz t ht
  apply (critical_rest P iso D N p (by simpa only [Flow.map_zero_apply] using hc 0 ⟨le_rfl,zero_le_one⟩) w).mp
  apply (iso.descent p x 1 zero_lt_one hc).2
  simpa only [flow_project,act_project] using he

theorem gap_of_no_critical {s : Set ℝ}
    (gap : ∀ x ∈ P.block, critical (P.action L p) x → P.action L p x ∉ s) :
    ∀ z ∈ (system P iso D N).block, Rest (system P iso D N) p z → (system P iso D N).action p z ∉ s := by
  intro z hz h
  obtain ⟨⟨x,w⟩,rfl⟩ := BorelLift.project_open.surjective z
  have hx := (BorelLift.project_mem iso.invariant x w).mp hz
  rw [act_project]
  exact gap x hx ((critical_rest P iso D N p hx w).mpr h)

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.FamilyIndex
