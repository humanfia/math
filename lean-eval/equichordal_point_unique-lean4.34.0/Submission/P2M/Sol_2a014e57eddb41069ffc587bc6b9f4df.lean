import Submission.P2M.Context_27dfd1b35c524b9aaa1f5153ae5147ad
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_open_embeddings
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_complex_manifold
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_hausdorff_secondCountable
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_compact_subset_lifts
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Logic.Relation
                                                                    
                                                                     
                                                                              
                                                                         
                                                
                             

open Geometry.Equichordal Set Topology Filter
open scoped Manifold ContDiff

private theorem eqv_of_iterate {X : ℕ → Type*} (step : ∀ n, X n → X (n + 1))
    (i j : ℕ) (h : i ≤ j) (x : X i) :
    Relation.EqvGen
      (fun a b : Σ n, X n => ∃ n y, a = ⟨n, y⟩ ∧ b = ⟨n + 1, step n y⟩)
      ⟨i, x⟩ ⟨j, Nat.leRecOn h (fun {n} => step n) x⟩ := by
  induction j, h using Nat.le_induction with
  | base =>
      rw [Nat.leRecOn_self]
      exact Relation.EqvGen.refl _
  | succ j h ih =>
      rw [Nat.leRecOn_succ h]
      exact Relation.EqvGen.trans _ _ _ ih
        (Relation.EqvGen.rel _ _ ⟨j, _, rfl, rfl⟩)

theorem _root_.P2M_Sol_2a014e57eddb41069ffc587bc6b9f4df.solution (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    [∀ n, T2Space (X n)] [∀ n, SecondCountableTopology (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ, ℂ) ω (X n)]
    (step : ∀ n, X n → X (n + 1))
    (ho : ∀ n, IsOpenEmbedding (step n))
    (ha : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (step n)) :
    ∃ f : ∀ i j, i ≤ j → C(X i, X j), ∃ ds : DirectedSystem X (f · · ·),
      (∀ i j h x, f i j h x = Nat.leRecOn h (fun {n} => step n) x) ∧
      (letI := ds;
        (∀ a b : Σ n, X n, (⟦a⟧ : DirectLimit X f) = ⟦b⟧ ↔
          Relation.EqvGen
            (fun p q : Σ n, X n => ∃ n x, p = ⟨n, x⟩ ∧ q = ⟨n + 1, step n x⟩) a b) ∧
        T2Space (DirectLimit X f) ∧ SecondCountableTopology (DirectLimit X f) ∧
        (∀ n, IsOpenEmbedding (fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f))) ∧
        (∃ K : CompactExhaustion (DirectLimit X f), ∀ n, ∃ i, ∃ L : Set (X i),
          IsCompact L ∧ (fun x : X i => (⟦⟨i, x⟩⟧ : DirectLimit X f)) '' L = K n) ∧
        ∃ c : ChartedSpace ℂ (DirectLimit X f),
          (letI := c; IsManifold 𝓘(ℂ, ℂ) ω (DirectLimit X f) ∧
            ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
              (fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f)))) := by
  classical
  let g (i j : ℕ) (h : i ≤ j) : X i → X j := Nat.leRecOn h (fun {n} => step n)
  have hga : ∀ i j h, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (g i j h) := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base =>
        rw [show g i i le_rfl = id from funext fun x => Nat.leRecOn_self x]
        exact contMDiff_id
    | succ j h ih =>
        simpa only [g, Nat.leRecOn_succ h, Function.comp_def] using (ha j).comp ih
  have hgo : ∀ i j h, IsOpenEmbedding (g i j h) := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base =>
        rw [show g i i le_rfl = id from funext fun x => Nat.leRecOn_self x]
        exact IsOpenEmbedding.id
    | succ j h ih =>
        simpa only [g, Nat.leRecOn_succ h, Function.comp_def] using (ho j).comp ih
  let f : ∀ i j, i ≤ j → C(X i, X j) := fun i j h => ⟨g i j h, (hga i j h).continuous⟩
  let ds : DirectedSystem X (f · · ·) := {
    map_self := fun {_} x => Nat.leRecOn_self x
    map_map := fun {_ _ _} h₁ h₂ x => (Nat.leRecOn_trans h₁ h₂ x).symm }
  refine ⟨f, ds, fun _ _ _ _ => rfl, ?_⟩
  let := ds
  have hfo : ∀ i j h, IsOpenEmbedding (f i j h) := hgo
  have hfa : ∀ i j h, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f i j h) := hga
  have hq := directLimit_open_embeddings X f hfo
  obtain ⟨hT2, hcount⟩ := directLimit_hausdorff_secondCountable X f hfo
  obtain ⟨c, hm, hqa⟩ := directLimit_complex_manifold X f hfo hfa
  refine ⟨?_, hT2, hcount, hq, ?_, c, hm, hqa⟩
  · intro a b
    constructor
    · intro hab
      obtain ⟨k, hak, hbk, heq⟩ := Quotient.eq.mp hab
      have ea := eqv_of_iterate step a.1 k hak a.2
      have eb := eqv_of_iterate step b.1 k hbk b.2
      change g a.1 k hak a.2 = g b.1 k hbk b.2 at heq
      change Relation.EqvGen _ a ⟨k, g a.1 k hak a.2⟩ at ea
      change Relation.EqvGen _ b ⟨k, g b.1 k hbk b.2⟩ at eb
      rw [heq] at ea
      exact Relation.EqvGen.trans _ _ _ ea (Relation.EqvGen.symm _ _ eb)
    · intro hab
      induction hab with
      | rel a b h =>
          rcases h with ⟨n, x, rfl, rfl⟩
          have h := DirectLimit.mk_apply (f := f) n (n + 1) x (Nat.le_succ n)
          simpa only [f, g, ContinuousMap.coe_mk, Nat.leRecOn_succ'] using h.symm
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b d _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · let := c
    let := hcount
    let := ChartedSpace.locallyCompactSpace ℂ (DirectLimit X f)
    let K := CompactExhaustion.choice (DirectLimit X f)
    exact ⟨K, fun n => directLimit_compact_subset_lifts X f hfo (K n) (K.isCompact n)⟩

