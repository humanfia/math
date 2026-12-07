import Submission.P2M.Sol_4419cc18849b4ecba08ee020a1003113
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic

open Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.sequential_directLimit_shift_fiber_homeomorph (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (d : ∀ n, X (n + 1) → X n)
    (hpull : ∀ n (x : X n) (y : X (n + 2)),
      d (n + 1) y = f n (n + 1) (by omega) x →
      ∃ z : X (n + 1), d n z = x ∧ f (n + 1) (n + 2) (by omega) z = y)
    (σ : DirectLimit X f → DirectLimit X f)
    (hσ : ∀ n (x : X (n + 1)), σ ⟦⟨n + 1, x⟩⟧ = ⟦⟨n, d n x⟩⟧) :
    ∀ n (x : X n),
      ∃ e : {y : X (n + 1) // d n y = x} ≃ₜ
        {y : DirectLimit X f // σ y = ⟦⟨n, x⟩⟧},
        ∀ y, (e y).val = (⟦⟨n + 1, y.val⟩⟧ : DirectLimit X f) := by
  first
    | (revert X f hf d hpull σ hσ; exact @_root_.P2M_Sol_4419cc18849b4ecba08ee020a1003113.solution)
    | (revert X f hf d hpull σ hσ; exact no_implicit_lambda% _root_.P2M_Sol_4419cc18849b4ecba08ee020a1003113.solution)
    | (revert X f hf d hpull σ hσ; exact _root_.P2M_Sol_4419cc18849b4ecba08ee020a1003113.solution)
    | (apply _root_.P2M_Sol_4419cc18849b4ecba08ee020a1003113.solution <;> assumption)
    | exact _root_.P2M_Sol_4419cc18849b4ecba08ee020a1003113.solution
    | (intros; apply _root_.P2M_Sol_4419cc18849b4ecba08ee020a1003113.solution <;> assumption)
