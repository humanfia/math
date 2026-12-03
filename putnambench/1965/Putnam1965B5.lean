import Mathlib

open EuclideanGeometry Topology Filter Complex SimpleGraph.Walk

private lemma putnam_1965_b5_edgeSet_ncard_eq_edgeFinset_card {α : Type*} (G : SimpleGraph α)
    [Fintype G.edgeSet] : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [Set.ncard_eq_toFinset_card']
  rfl

private lemma putnam_1965_b5_turan_capacity (V E : ℕ) (hE : 4 * E ≤ V ^ 2) :
    E ≤ (SimpleGraph.turanGraph V 2).edgeSet.ncard := by
  classical
  have hcard :
      (SimpleGraph.turanGraph V 2).edgeSet.ncard =
        (SimpleGraph.turanGraph V 2).edgeFinset.card :=
    putnam_1965_b5_edgeSet_ncard_eq_edgeFinset_card _
  rw [hcard, SimpleGraph.card_edgeFinset_turanGraph]
  rcases Nat.mod_two_eq_zero_or_one V with hmod | hmod
  · rw [hmod]
    norm_num
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).2 (by simpa [mul_comm] using hE)
  · rw [hmod]
    norm_num
    let q := V / 2
    have hVeq : V = 2 * q + 1 := by
      have h := Nat.mod_add_div V 2
      omega
    have hdiv : (V ^ 2 - 1) / 4 = q * (q + 1) := by
      rw [hVeq]
      have hnum : (2 * q + 1) ^ 2 - 1 = 4 * (q * (q + 1)) := by
        ring_nf
        omega
      rw [hnum, Nat.mul_div_right _ (by norm_num : 0 < 4)]
    rw [hdiv]
    have hE' : 4 * E ≤ 4 * (q * (q + 1)) + 1 := by
      nlinarith
    omega

private lemma putnam_1965_b5_exists_fin_colored_graph (V E : ℕ) (hE : 4 * E ≤ V ^ 2) :
    ∃ G : SimpleGraph (Fin V), G.edgeSet.ncard = E ∧ Nonempty (G.Coloring Bool) := by
  classical
  let T : SimpleGraph (Fin V) := SimpleGraph.turanGraph V 2
  have hcap : E ≤ T.edgeSet.ncard := by
    simpa [T] using putnam_1965_b5_turan_capacity V E hE
  obtain ⟨S, hSsub, hScard⟩ := Set.exists_subset_card_eq hcap
  let G : SimpleGraph (Fin V) := SimpleGraph.fromEdgeSet S
  have hGedgeSet : G.edgeSet = S := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    constructor
    · intro he
      exact he.1
    · intro he
      exact ⟨he, fun hdiag =>
        (T.not_isDiag_of_mem_edgeSet (hSsub he)) ((Sym2.mem_diagSet_iff_isDiag e).mp hdiag)⟩
  have hGcard : G.edgeSet.ncard = E := by
    simpa [hGedgeSet] using hScard
  have hAdjT {v w : Fin V} (h : G.Adj v w) : T.Adj v w := by
    have heG : s(v, w) ∈ G.edgeSet := (SimpleGraph.mem_edgeSet G).2 h
    have heS : s(v, w) ∈ S := by simpa [hGedgeSet] using heG
    exact (SimpleGraph.mem_edgeSet T).1 (hSsub heS)
  let c : G.Coloring Bool := SimpleGraph.Coloring.mk
    (fun v : Fin V => decide (v.val % 2 = 1))
    (by
      intro v w h
      have hpar : v.val % 2 ≠ w.val % 2 := by
        have ht := hAdjT h
        simpa [T, SimpleGraph.turanGraph_adj] using ht
      by_cases hv : v.val % 2 = 1
      · have hw : w.val % 2 ≠ 1 := by
          intro hw
          exact hpar (hv.trans hw.symm)
        simp [hv, hw]
      · have hv0 : v.val % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one v.val with h0 | h1
          · exact h0
          · exact False.elim (hv h1)
        have hw1 : w.val % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one w.val with h0 | h1
          · exact False.elim (hpar (hv0.trans h0.symm))
          · exact h1
        simp [hv, hw1])
  exact ⟨G, hGcard, ⟨c⟩⟩

/--
Prove that, if $4E \le V^2$, there exists a graph with $E$ edges and $V$ vertices with no triangles (cycles of length $3$).
-/
theorem putnam_1965_b5
{K : Type*}
[Fintype K]
(V E : ℕ)
(hV : V = Nat.card K)
(hE: 4*E ≤ V^2)
: ∃ G : SimpleGraph K, G.edgeSet.ncard = E ∧ ∀ a : K, ∀ w : G.Walk a a, w.length ≠ 3 :=
by
  classical
  have hcard : Fintype.card K = V := by
    rw [Fintype.card_eq_nat_card]
    exact hV.symm
  let e : K ≃ Fin V := Fintype.equivFinOfCardEq hcard
  obtain ⟨Gfin, hGfin_card, ⟨cfin⟩⟩ := putnam_1965_b5_exists_fin_colored_graph V E hE
  let G : SimpleGraph K := SimpleGraph.comap e.toEmbedding Gfin
  let c : G.Coloring Bool := cfin.comp (SimpleGraph.Hom.comap e.toEmbedding Gfin)
  have hG_edgeSet_card : G.edgeSet.ncard = E := by
    have hiso : G ≃g Gfin := SimpleGraph.Iso.comap e Gfin
    rw [putnam_1965_b5_edgeSet_ncard_eq_edgeFinset_card G, hiso.card_edgeFinset_eq,
      ← putnam_1965_b5_edgeSet_ncard_eq_edgeFinset_card Gfin, hGfin_card]
  refine ⟨G, hG_edgeSet_card, ?_⟩
  intro a w hw
  have heven : Even w.length := (c.even_length_iff_congr w).2 (by simp)
  rw [hw] at heven
  norm_num at heven
