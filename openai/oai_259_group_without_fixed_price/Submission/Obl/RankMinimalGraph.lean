import Mathlib
import ChallengeDeps
import Submission.Obl.RankMinimalGraph.Encoding
set_option linter.unusedVariables false

/-!
# `Submission.RankMinimalGraph`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.RankMinimalGraph`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/RankMinimalGraph/`
belong to this obligation.
-/

theorem Submission.RankMinimalGraph : ∀ (n : ℕ) (G : Type) (_ : Group G) (x : Fin n → G), Subgroup.closure (Set.range x) = ⊤ → ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ → ∃ (v m : ℕ) (s t : Fin m → Fin v) (w : Fin m → List (Fin n × Bool)) (p : Fin v), (∀ e : Fin m, w e ≠ []) ∧ m ≤ 3 * S.card ∧ ((∀ a b : Fin v, Relation.EqvGen (fun u z : Fin v => ∃ e : Fin m, s e = u ∧ t e = z) a b) ∧ m + 1 ≤ v + S.card ∧ (∀ g : G, ∃ P : List (Fin m × Bool), List.IsChain (fun u z : Fin v × Fin v => u.2 = z.1) ([(p, p)] ++ (P).map (fun d : Fin m × Bool => if d.2 then (s d.1, t d.1) else (t d.1, s d.1)) ++ [(p, p)]) ∧ (((((P).map (fun d : Fin m × Bool => if d.2 then w d.1 else ((w d.1).reverse.map (fun d : Fin n × Bool => (d.1, !d.2))))).flatten)).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod = g)) ∧ (∀ (v₂ m₂ : ℕ) (s₂ t₂ : Fin m₂ → Fin v₂) (w₂ : Fin m₂ → List (Fin n × Bool)) (p₂ : Fin v₂), ((∀ a b : Fin v₂, Relation.EqvGen (fun u z : Fin v₂ => ∃ e : Fin m₂, s₂ e = u ∧ t₂ e = z) a b) ∧ m₂ + 1 ≤ v₂ + S.card ∧ (∀ g : G, ∃ P : List (Fin m₂ × Bool), List.IsChain (fun u z : Fin v₂ × Fin v₂ => u.2 = z.1) ([(p₂, p₂)] ++ (P).map (fun d : Fin m₂ × Bool => if d.2 then (s₂ d.1, t₂ d.1) else (t₂ d.1, s₂ d.1)) ++ [(p₂, p₂)]) ∧ (((((P).map (fun d : Fin m₂ × Bool => if d.2 then w₂ d.1 else ((w₂ d.1).reverse.map (fun d : Fin n × Bool => (d.1, !d.2))))).flatten)).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod = g)) → (List.ofFn (fun e : Fin m => (w e).length)).sum ≤ (List.ofFn (fun e : Fin m₂ => (w₂ e).length)).sum) := by
  intro n G inst x hx S hS
  obtain ⟨H, hH⟩ := Submission.Obl.RankMinimalGraph.Graph.exists_minimal x S.card
    (Submission.Obl.RankMinimalGraph.Graph.exists_admissible x hx S hS)
  let K := H.enumerate
  have hK : K.IsMinimal x S.card := hH.enumerate
  refine ⟨H.vertices, H.edges, K.s, K.t, K.word, K.point,
    hK.nonempty_words, ?_, ?_, ?_⟩
  · simpa only [K, Submission.Obl.RankMinimalGraph.Graph.enumerate_edges] using hK.edges_bound
  · refine ⟨(Submission.Obl.RankMinimalGraph.Graph.connected_iff_eqvGen K x).mp
      hK.admissible.1, ?_, ?_⟩
    · simpa only [K, Submission.Obl.RankMinimalGraph.Graph.enumerate_edges,
        Submission.Obl.RankMinimalGraph.Graph.enumerate_vertices] using hK.admissible.2.1
    · intro g
      obtain ⟨P,hP,hVal⟩ := (hK.admissible.2.2 g).exists_trace
      refine ⟨P, ?_, hVal⟩
      exact (Submission.Obl.RankMinimalGraph.Graph.trace_iff K _ _ P).mp hP
  · intro v₂ m₂ s₂ t₂ w₂ p₂ h₂
    let L := Submission.Obl.RankMinimalGraph.Graph.ofFin s₂ t₂ w₂ p₂
    have hL : L.Admissible x S.card := by
      refine ⟨(Submission.Obl.RankMinimalGraph.Graph.connected_iff_eqvGen L x).mpr
        h₂.1, ?_, ?_⟩
      · simpa only [L, Submission.Obl.RankMinimalGraph.Graph.ofFin_edges,
          Submission.Obl.RankMinimalGraph.Graph.ofFin_vertices] using h₂.2.1
      · intro g
        obtain ⟨P,hP,hVal⟩ := h₂.2.2 g
        have hTrace : L.Trace L.point P L.point := by
          exact (Submission.Obl.RankMinimalGraph.Graph.trace_iff L _ _ P).mpr hP
        have hValue : Submission.Obl.RankMinimalGraph.wordValue x (L.pathWord P) = g := hVal
        rw [← hValue]
        exact hTrace.path x
    rw [List.sum_ofFn, List.sum_ofFn]
    exact hK.cost_le L hL
