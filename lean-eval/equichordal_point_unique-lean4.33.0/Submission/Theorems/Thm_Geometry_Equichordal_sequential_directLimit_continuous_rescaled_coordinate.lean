import Submission.P2M.Sol_e7756a1f42a949c78e5fa9dbfe77fc18
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Constructions
import Mathlib.Tactic

open Set Topology Filter Metric
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.sequential_directLimit_continuous_rescaled_coordinate (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (μ : ℂ) (hμ : μ ≠ 0) (hμlt : ‖μ‖ < 1)
    (p : ∀ n, X n → ℂ) (hp : ∀ n, Continuous (p n))
    (hstep : ∀ n x, p (n + 1) (f n (n + 1) (Nat.le_succ n) x) = μ * p n x)
    (r : ℝ) (hr : 0 < r) (hcover : ∀ n, ball (0 : ℂ) r ⊆ range (p n)) :
    ∃! Ψ : DirectLimit X f → ℂ,
      Continuous Ψ ∧
      (∀ n (x : X n), Ψ ⟦⟨n, x⟩⟧ = (μ ^ n)⁻¹ * p n x) ∧
      Function.Surjective Ψ ∧
      (∀ (d : ∀ n, X (n + 1) → X n)
        (σ : DirectLimit X f → DirectLimit X f),
        (∀ n x, p n (d n x) = p (n + 1) x) →
        (∀ n (x : X (n + 1)), σ ⟦⟨n + 1, x⟩⟧ = ⟦⟨n, d n x⟩⟧) →
        ∀ x, Ψ (σ x) = μ * Ψ x) := by
  first
    | (revert X f μ hμ hμlt p hp hstep r hr hcover; exact @_root_.P2M_Sol_e7756a1f42a949c78e5fa9dbfe77fc18.solution)
    | (revert X f μ hμ hμlt p hp hstep r hr hcover; exact no_implicit_lambda% _root_.P2M_Sol_e7756a1f42a949c78e5fa9dbfe77fc18.solution)
    | (revert X f μ hμ hμlt p hp hstep r hr hcover; exact _root_.P2M_Sol_e7756a1f42a949c78e5fa9dbfe77fc18.solution)
    | (apply _root_.P2M_Sol_e7756a1f42a949c78e5fa9dbfe77fc18.solution <;> assumption)
    | exact _root_.P2M_Sol_e7756a1f42a949c78e5fa9dbfe77fc18.solution
    | (intros; apply _root_.P2M_Sol_e7756a1f42a949c78e5fa9dbfe77fc18.solution <;> assumption)
