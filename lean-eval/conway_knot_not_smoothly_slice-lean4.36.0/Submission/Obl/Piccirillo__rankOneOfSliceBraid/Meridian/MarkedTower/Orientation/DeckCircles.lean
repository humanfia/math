-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/DeckCircles.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/DeckCircles.lean.
-- Adapted from LOT o011, branch x0328, 712cc4e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/DeckCircles.lean.
import Mathlib

/-! Pairing the polygonal double curves of a marked immersed disk. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Equiv.Perm

/-- Reversing the direction of a cycle forces a fixed vertex or a reversed
edge on every component carried to itself. This applies without choosing a
base vertex or a particular subdivision of the cycle. -/
theorem fixed_vertex_or_edge_of_reflection {V : Type*} (next exchange : Equiv.Perm V)
    (reverse : ∀ v, exchange (next v) = next.symm (exchange v)) {v : V}
    (same : next.SameCycle v (exchange v)) :
    ∃ w, next.SameCycle v w ∧ (exchange w = w ∨ exchange w = next w) := by
  obtain ⟨i, hi⟩ := same
  let m := i / 2
  have reversal : SemiconjBy exchange next next⁻¹ := Equiv.ext reverse
  have step := congrArg (fun g : Equiv.Perm V => g v) (reversal.zpow_right m).eq
  change exchange ((next ^ m) v) = (next⁻¹ ^ m) (exchange v) at step
  have meet : exchange ((next ^ m) v) = (next ^ (i - m)) v := by
    rw [step, ← hi, ← mul_apply, inv_zpow, ← zpow_neg, ← zpow_add]
    rw [show -m + i = i - m by abel]
  refine ⟨(next ^ m) v, ⟨m, rfl⟩, ?_⟩
  by_cases even : i % 2 = 0
  · left
    rwa [show i - m = m by dsimp [m]; omega] at meet
  · right
    rwa [show i - m = 1 + m by dsimp [m]; omega, zpow_add, zpow_one, mul_apply] at meet

/-- At a point of an ordered double curve, the two parameters are distinct.
When the order of its two sheets reverses the directed edges, it exchanges
distinct components. A setwise fixed edge would meet the diagonal at its
midpoint. -/
theorem exchanged_double_curves_distinct {V P E : Type*} [AddCommGroup E] [Module ℝ E]
    [AddTorsor E P] (next exchange : Equiv.Perm V) (point : V → P × P)
    (swap : ∀ v, point (exchange v) = (point v).swap)
    (reverse : ∀ v, exchange (next v) = next.symm (exchange v))
    (distinct : ∀ v, (point v).1 ≠ (point v).2)
    (mid : ∀ v, midpoint ℝ (point v).1 (point (next v)).1 ≠
        midpoint ℝ (point v).2 (point (next v)).2) (v : V) :
    ¬ next.SameCycle v (exchange v) := by
  intro same
  obtain ⟨w, _, fixed | edge⟩ := fixed_vertex_or_edge_of_reflection next exchange reverse same
  · have h := congrArg Prod.fst (swap w)
    rw [fixed] at h
    exact distinct w h
  · have h := swap w
    rw [edge] at h
    apply mid w
    rw [h]
    exact midpoint_comm _ _

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
