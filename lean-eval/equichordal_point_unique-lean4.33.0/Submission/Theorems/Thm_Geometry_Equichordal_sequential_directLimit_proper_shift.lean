import Submission.P2M.Sol_85a36428343c4715a30b999e5e01d691
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Data.Set.Card

open Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.sequential_directLimit_proper_shift (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (d : ∀ n, X (n + 1) → X n)
    (hpull : ∀ n (x : X n) (y : X (n + 2)),
      d (n + 1) y = f n (n + 1) (by omega) x →
      ∃ z : X (n + 1), d n z = x ∧ f (n + 1) (n + 2) (by omega) z = y)
    (σ : DirectLimit X f → DirectLimit X f) (hc : Continuous σ)
    (hσ : ∀ n (x : X (n + 1)), σ ⟦⟨n + 1, x⟩⟧ = ⟦⟨n, d n x⟩⟧)
    (hd : ∀ n, IsProperMap (d n)) :
    IsProperMap σ ∧
    (∀ n (S : Set (X n)),
      σ ⁻¹' ((fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f)) '' S) =
      (fun x : X (n + 1) => (⟦⟨n + 1, x⟩⟧ : DirectLimit X f)) '' (d n ⁻¹' S)) ∧
    (∀ n (x : X n), (σ ⁻¹' {(⟦⟨n, x⟩⟧ : DirectLimit X f)}).ncard =
      (d n ⁻¹' {x}).ncard) := by
  first
    | (revert X f hf d hpull σ hc hσ hd; exact @_root_.P2M_Sol_85a36428343c4715a30b999e5e01d691.solution)
    | (revert X f hf d hpull σ hc hσ hd; exact no_implicit_lambda% _root_.P2M_Sol_85a36428343c4715a30b999e5e01d691.solution)
    | (revert X f hf d hpull σ hc hσ hd; exact _root_.P2M_Sol_85a36428343c4715a30b999e5e01d691.solution)
    | (apply _root_.P2M_Sol_85a36428343c4715a30b999e5e01d691.solution <;> assumption)
    | exact _root_.P2M_Sol_85a36428343c4715a30b999e5e01d691.solution
    | (intros; apply _root_.P2M_Sol_85a36428343c4715a30b999e5e01d691.solution <;> assumption)
