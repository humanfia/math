import ChallengeDeps

namespace Submission.SpanningForest

open scoped Classical Finset

variable {V : Type*} [Fintype V]

/-- The edge set of a finite forest has at most as many elements as its
ambient vertex type.  The deliberately weak `|V|` bound is convenient when
the vertex type may be empty. -/
lemma card_edgeFinset_le_card
    (F : SimpleGraph V) (hF : F.IsAcyclic) :
    #F.edgeFinset ≤ Fintype.card V := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hV =>
      letI : IsEmpty V := hV
      have hFbot : F = ⊥ := by
        ext v
        exact isEmptyElim v
      simp [hFbot]
  | inr hV =>
      letI : Nonempty V := hV
      obtain ⟨T, hFT, _hTtop, hT⟩ :=
        SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic
          (G := (⊤ : SimpleGraph V)) (H := F) le_top hF
      have hcard : #T.edgeFinset + 1 = Fintype.card V :=
        hT.card_edgeFinset
      have hmono : #F.edgeFinset ≤ #T.edgeFinset := by
        exact Finset.card_mono
          (SimpleGraph.edgeFinset_mono hFT)
      omega

/-- A spanning forest of a finite simple edge family, retained as a graph
so that its unique paths can be used by the contour construction. -/
structure Selection (V : Type*) [Fintype V]
    (E : Finset (Sym2 V)) where
  graph : SimpleGraph V
  graph_le : graph ≤ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  acyclic : graph.IsAcyclic
  reachable_eq :
    graph.Reachable =
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable

namespace Selection

variable {E : Finset (Sym2 V)}

lemma edgeFinset_subset (S : Selection V E) :
    S.graph.edgeFinset ⊆ E := by
  classical
  intro e he
  have heSet : e ∈ S.graph.edgeSet :=
    SimpleGraph.mem_edgeFinset.1 he
  have heInput :
      e ∈ (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeSet :=
    SimpleGraph.edgeSet_mono S.graph_le heSet
  rw [SimpleGraph.edgeSet_fromEdgeSet] at heInput
  exact heInput.1

lemma card_edgeFinset_le (S : Selection V E) :
    #S.graph.edgeFinset ≤ Fintype.card V :=
  card_edgeFinset_le_card S.graph S.acyclic

end Selection

/-- Every finite simple edge family admits a spanning-forest selection. -/
noncomputable def choose (E : Finset (Sym2 V)) : Selection V E := by
  let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  let h :=
    G.exists_isAcyclic_reachable_eq_le
  let F := Classical.choose h
  have hF := Classical.choose_spec h
  exact
    { graph := F
      graph_le := hF.1
      acyclic := hF.2.1
      reachable_eq := hF.2.2 }

end Submission.SpanningForest
