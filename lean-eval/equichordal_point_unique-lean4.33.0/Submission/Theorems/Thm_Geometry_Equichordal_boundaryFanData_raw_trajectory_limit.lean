import Submission.P2M.Sol_b6252ba38589489f85fe4d7a3596d884
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveHistoryTopology
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Data.Set.Card

open Geometry.Equichordal Metric Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_raw_trajectory_limit (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) :
    ∃ h : ∀ z, CartesianProjectiveRelation (cfg.b : ℂ)
        (boundaryHistoryAnchor D z) (boundaryHistoryAnchor D (boundaryHistoryScale D z)),
    ∃ f : ∀ i j, i ≤ j → C(BoundaryAnchoredHistory D i, BoundaryAnchoredHistory D j),
    ∃ ds : DirectedSystem (BoundaryAnchoredHistory D) (f · · ·),
      (∀ i j hij x, f i j hij x = Nat.leRecOn hij
        (fun {n} => anchoredHistoryAppend (boundaryHistoryScale D) h n) x) ∧
      (letI := ds;
        T2Space (DirectLimit (BoundaryAnchoredHistory D) f) ∧
        SecondCountableTopology (DirectLimit (BoundaryAnchoredHistory D) f) ∧
        LocallyCompactSpace (DirectLimit (BoundaryAnchoredHistory D) f) ∧
        (∀ n, IsOpenEmbedding (fun x : BoundaryAnchoredHistory D n =>
          (⟦⟨n, x⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) f))) ∧
        (∀ n, IsCompact (closure (range (fun x : BoundaryAnchoredHistory D n =>
          (⟦⟨n, x⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) f))))) ∧
        (∃ K : CompactExhaustion (DirectLimit (BoundaryAnchoredHistory D) f),
          ∀ n, ∃ i, ∃ L : Set (BoundaryAnchoredHistory D i), IsCompact L ∧
            (fun x : BoundaryAnchoredHistory D i =>
              (⟦⟨i, x⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) f)) '' L = K n) ∧
        ∃ σ : DirectLimit (BoundaryAnchoredHistory D) f →
            DirectLimit (BoundaryAnchoredHistory D) f,
          IsProperMap σ ∧ Function.Surjective σ ∧
          (∀ n (x : BoundaryAnchoredHistory D (n + 1)),
            σ ⟦⟨n + 1, x⟩⟧ = ⟦⟨n, anchoredHistoryDrop n x⟩⟧) ∧
          (∀ n (x : BoundaryAnchoredHistory D n),
            (σ ⁻¹' {(⟦⟨n, x⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) f)}).ncard =
              (anchoredHistoryDrop n ⁻¹' {x}).ncard)) := by
  first
    | (revert cfg D; exact @_root_.P2M_Sol_b6252ba38589489f85fe4d7a3596d884.solution)
    | (revert cfg D; exact no_implicit_lambda% _root_.P2M_Sol_b6252ba38589489f85fe4d7a3596d884.solution)
    | (revert cfg D; exact _root_.P2M_Sol_b6252ba38589489f85fe4d7a3596d884.solution)
    | (apply _root_.P2M_Sol_b6252ba38589489f85fe4d7a3596d884.solution <;> assumption)
    | exact _root_.P2M_Sol_b6252ba38589489f85fe4d7a3596d884.solution
    | (intros; apply _root_.P2M_Sol_b6252ba38589489f85fe4d7a3596d884.solution <;> assumption)
