import Submission.P2M.Sol_5c27b48c01ba449aab34c432b55e4f84
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.SigmaCompact

open Set Topology Filter
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.directLimit_precompact_stage_exhaustion (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    [∀ n, T2Space (X n)] [∀ n, SecondCountableTopology (X n)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (hc : ∀ n, IsCompact (closure (range (f n (n + 1) (Nat.le_succ n))))) :
    LocallyCompactSpace (DirectLimit X f) ∧
      (∀ n, IsCompact (closure (range (fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f))))) ∧
      (∃ K : CompactExhaustion (DirectLimit X f), ∀ n, ∃ i, ∃ L : Set (X i),
        IsCompact L ∧ (fun x : X i => (⟦⟨i, x⟩⟧ : DirectLimit X f)) '' L = K n) := by
  first
    | (revert X f hf hc; exact @_root_.P2M_Sol_5c27b48c01ba449aab34c432b55e4f84.solution)
    | (revert X f hf hc; exact no_implicit_lambda% _root_.P2M_Sol_5c27b48c01ba449aab34c432b55e4f84.solution)
    | (revert X f hf hc; exact _root_.P2M_Sol_5c27b48c01ba449aab34c432b55e4f84.solution)
    | (apply _root_.P2M_Sol_5c27b48c01ba449aab34c432b55e4f84.solution <;> assumption)
    | exact _root_.P2M_Sol_5c27b48c01ba449aab34c432b55e4f84.solution
    | (intros; apply _root_.P2M_Sol_5c27b48c01ba449aab34c432b55e4f84.solution <;> assumption)
