import Submission.P2M.Sol_78ac363b7ba94daca5f785e25dd06f65
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Constructions

open Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.sequential_directLimit_continuous_shift (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (s : X 0 → X 0) (hs : Continuous s)
    (d : ∀ n, X (n + 1) → X n) (hd : ∀ n, Continuous (d n))
    (hzero : ∀ x, d 0 (f 0 1 (Nat.le_succ 0) x) = s x)
    (hsquare : ∀ n x,
      d (n + 1) (f (n + 1) (n + 2) (Nat.le_succ (n + 1)) x) =
        f n (n + 1) (Nat.le_succ n) (d n x)) :
    ∃! σ : DirectLimit X f → DirectLimit X f,
      Continuous σ ∧
      (∀ x : X 0, σ ⟦⟨0, x⟩⟧ = ⟦⟨0, s x⟩⟧) ∧
      (∀ n (x : X (n + 1)), σ ⟦⟨n + 1, x⟩⟧ = ⟦⟨n, d n x⟩⟧) ∧
      (Function.Injective σ ↔ ∀ n, Function.Injective (d n)) ∧
      ((∀ n, Function.Surjective (d n)) → Function.Surjective σ) := by
  first
    | (revert X f hf s hs d hd hzero hsquare; exact @_root_.P2M_Sol_78ac363b7ba94daca5f785e25dd06f65.solution)
    | (revert X f hf s hs d hd hzero hsquare; exact no_implicit_lambda% _root_.P2M_Sol_78ac363b7ba94daca5f785e25dd06f65.solution)
    | (revert X f hf s hs d hd hzero hsquare; exact _root_.P2M_Sol_78ac363b7ba94daca5f785e25dd06f65.solution)
    | (apply _root_.P2M_Sol_78ac363b7ba94daca5f785e25dd06f65.solution <;> assumption)
    | exact _root_.P2M_Sol_78ac363b7ba94daca5f785e25dd06f65.solution
    | (intros; apply _root_.P2M_Sol_78ac363b7ba94daca5f785e25dd06f65.solution <;> assumption)
