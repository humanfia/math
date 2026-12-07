import Mathlib
import ChallengeDeps
import Submission.Obl.RankGraphSubdivision.Finish
set_option linter.unusedVariables false

/-!
# Finite subdivision of word-labelled graphs

Each letter position becomes an edge, and each nonterminal position becomes a
fresh interior vertex. The construction preserves rank and based loop values.
Finite enumeration transports its arc partition and interior certificates to
the indices required by the theorem.
-/

open Submission.Obl.RankMinimalGraph Submission.Obl.RankGraphSubdivision

theorem Submission.RankGraphSubdivision : ∀ (n : ℕ) (G : Type) (_ : Group G) (x : Fin n → G) (k v m : ℕ) (s t : Fin m → Fin v) (w : Fin m → List (Fin n × Bool)) (p : Fin v), (∀ e : Fin m, w e ≠ []) → ((∀ a b : Fin v, Relation.EqvGen (fun u z : Fin v => ∃ e : Fin m, s e = u ∧ t e = z) a b) ∧ m + 1 ≤ v + k ∧ (∀ g : G, ∃ P : List (Fin m × Bool), (List.IsChain (fun u z : Fin v × Fin v => u.2 = z.1) ([(p, p)] ++ (P).map (fun d : Fin m × Bool => if d.2 then (s d.1, t d.1) else (t d.1, s d.1)) ++ [(p, p)])) ∧ ((((((P).map (fun d : Fin m × Bool => if d.2 then (w) d.1 else (((w) d.1).reverse.map (fun d : Fin n × Bool => (d.1, !d.2))))).flatten)).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod) = g)) → ∃ (v₁ m₁ : ℕ) (s₁ t₁ : Fin m₁ → Fin v₁) (l : Fin m₁ → Fin n × Bool) (i : Fin v ↪ Fin v₁) (arcs : Fin m → List (Fin m₁)), ((∀ a b : Fin v₁, Relation.EqvGen (fun u z : Fin v₁ => ∃ e : Fin m₁, s₁ e = u ∧ t₁ e = z) a b) ∧ m₁ + 1 ≤ v₁ + k ∧ (∀ g : G, ∃ P : List (Fin m₁ × Bool), (List.IsChain (fun u z : Fin v₁ × Fin v₁ => u.2 = z.1) ([(i p, i p)] ++ (P).map (fun d : Fin m₁ × Bool => if d.2 then (s₁ d.1, t₁ d.1) else (t₁ d.1, s₁ d.1)) ++ [(i p, i p)])) ∧ ((((((P).map (fun d : Fin m₁ × Bool => if d.2 then (fun e : Fin m₁ => [l e]) d.1 else (((fun e : Fin m₁ => [l e]) d.1).reverse.map (fun d : Fin n × Bool => (d.1, !d.2))))).flatten)).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod) = g)) ∧ m₁ = ((List.ofFn (fun e : Fin m => ((w) e).length)).sum) ∧ (((List.ofFn arcs).flatten).Nodup ∧ (∀ e : Fin m₁, e ∈ (List.ofFn arcs).flatten) ∧ ∀ e : Fin m, (List.IsChain (fun u z : Fin v₁ × Fin v₁ => u.2 = z.1) ([(i (s e), i (s e))] ++ ((arcs e).map (fun f : Fin m₁ => (f, true))).map (fun d : Fin m₁ × Bool => if d.2 then (s₁ d.1, t₁ d.1) else (t₁ d.1, s₁ d.1)) ++ [(i (t e), i (t e))])) ∧ (arcs e).map l = w e ∧ ((((arcs e).dropLast).map t₁)).Nodup ∧ (∀ z ∈ (((arcs e).dropLast).map t₁), ∀ u : Fin v, z ≠ i u) ∧ ∀ f : Fin m, e ≠ f → ∀ z : Fin v₁, z ∈ (((arcs e).dropLast).map t₁) → z ∉ (((arcs f).dropLast).map t₁)) := by
  intro n G instG x k v m s t w p hne h
  classical
  have hbase : (Graph.ofFin s t w p).Admissible x k :=
    ofFin_admissible x s t w p h.1 h.2.1 h.2.2
  let H := unitGraph s t w p
  let K := H.enumerate
  let ev := Fintype.equivFin H.V
  let ee := Fintype.equivFin H.E
  let l : Fin H.edges → Fin n × Bool := fun f => letter w (ee.symm f)
  let i : Fin v ↪ Fin H.vertices := (oldEmbedding w).trans ev.toEmbedding
  let arcs : Fin m → List (Fin H.edges) := fun e => (arc w e).map ee
  have hadm : K.Admissible x k :=
    Graph.enumerate_admissible (unit_admissible x k s t w p hne hbase)
  have hcert : Certificate s t w K l i arcs := by
    refine Certificate.map (H := H) (K := K) (lK := l) ev.toEmbedding ee ?_ ?_ ?_
      (unit_certificate s t w p hne)
    · intro e
      change ev (H.s (ee.symm (ee e))) = ev (H.s e)
      rw [ee.symm_apply_apply]
    · intro e
      change ev (H.t (ee.symm (ee e))) = ev (H.t e)
      rw [ee.symm_apply_apply]
    · intro e
      change letter w (ee.symm (ee e)) = letter w e
      rw [ee.symm_apply_apply]
  obtain ⟨hc, hr, hv⟩ := (Graph.admissible_iff K x k).mp hadm
  refine ⟨H.vertices, H.edges, K.s, K.t, l, i, arcs, ⟨hc, ?_, ?_⟩, ?_, ?_⟩
  · simpa [K] using hr
  · intro g
    obtain ⟨P, hP, hg⟩ := hv g
    refine ⟨P, ?_, hg⟩
    exact (Graph.trace_iff K (i p) (i p) P).mp hP
  · simpa only [H, List.sum_ofFn] using unit_edges s t w p
  · refine ⟨hcert.1, hcert.2.1, ?_⟩
    intro e
    obtain ⟨hP, hl, hn, hfresh, hdisj⟩ := hcert.2.2 e
    exact ⟨(Graph.trace_iff K (i (s e)) (i (t e))
      ((arcs e).map (fun f => (f, true)))).mp hP, hl, hn, hfresh, hdisj⟩
