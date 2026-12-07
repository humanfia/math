import Submission.Obl.RankMinimalGraph.Contraction

namespace Submission.Obl.RankMinimalGraph

noncomputable section

variable {α G : Type} [Group G]

namespace Graph

def reverse (H : Graph α) : Graph α where
  V := H.V
  E := H.E
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  s := H.t
  t := H.s
  word := fun e => inverseWord (H.word e)
  point := H.point

@[simp] theorem reverse_edges (H : Graph α) : H.reverse.edges = H.edges := rfl
@[simp] theorem reverse_vertices (H : Graph α) : H.reverse.vertices = H.vertices := rfl
@[simp] theorem reverse_cost (H : Graph α) : H.reverse.cost = H.cost := by
  unfold cost
  apply Fintype.sum_equiv (Equiv.refl H.E)
  intro e
  exact length_inverseWord _

@[simp] theorem reverse_degree (H : Graph α) (a : H.V) : H.reverse.degree a = H.degree a := by
  classical
  unfold degree
  apply Fintype.sum_equiv (Equiv.refl H.E)
  intro e
  by_cases hs : H.s e = a <;> by_cases ht : H.t e = a <;>
    simp [incidence, reverse, hs, ht]

theorem reverse_admissible {H : Graph α} {x : α → G} {k : ℕ}
    (hH : H.Admissible x k) : H.reverse.Admissible x k := by
  have he : ∀ e : H.E, H.reverse.Path x (H.s e) (H.t e) (wordValue x (H.word e)) := by
    intro e
    simpa [reverse] using (Path.edge (H := H.reverse) (x := x) e).symm
  refine ⟨?_, hH.2.1, ?_⟩
  · intro a b
    obtain ⟨g,P⟩ := hH.1 a b
    exact ⟨g, Path.map_plain (H := H) (K := H.reverse) id he P⟩
  · intro g
    exact Path.map_plain (H := H) (K := H.reverse) id he (hH.2.2 g)

theorem IsMinimal.reverse {H : Graph α} {x : α → G} {k : ℕ}
    (hH : H.IsMinimal x k) : H.reverse.IsMinimal x k := by
  refine ⟨reverse_admissible hH.admissible, ?_, ?_⟩
  · intro K hK
    simpa using hH.cost_le K hK
  · intro K hK hc
    exact hH.edges_le K hK (by simpa using hc)

theorem IsMinimal.nonempty_words {H : Graph α} {x : α → G} {k : ℕ}
    (hH : H.IsMinimal x k) : ∀ e : H.E, H.word e ≠ [] := by
  intro e hw
  by_cases hl : H.s e = H.t e
  · have ha := delete_empty_loop_admissible hH.admissible e hl hw
    have hc : (H.deleteEdge e).cost ≤ H.cost := by
      have hc := H.deleteEdge_cost e
      simp [hw] at hc
      omega
    have hm := hH.edges_le _ ha hc
    have hn := H.deleteEdge_edges e
    omega
  · have ha := contract_admissible hH.admissible e hl
    have hc := H.contract_cost_eq_of_empty e hl hw
    have hm := hH.edges_le _ ha hc.le
    have hn := H.contract_edges e hl
    omega

theorem IsMinimal.three_le_degree_target {H : Graph α} {x : α → G} {k : ℕ}
    (hH : H.IsMinimal x k) (e : H.E) (hne : H.s e ≠ H.t e) :
    3 ≤ H.degree (H.t e) := by
  by_contra hd
  have hd : H.degree (H.t e) ≤ 2 := by omega
  have ha := contract_admissible hH.admissible e hne
  have hc := H.contract_cost_le_of_degree e hne hd
  have hm := hH.edges_le _ ha hc
  have hn := H.contract_edges e hne
  omega

theorem IsMinimal.three_le_degree_source {H : Graph α} {x : α → G} {k : ℕ}
    (hH : H.IsMinimal x k) (e : H.E) (hne : H.s e ≠ H.t e) :
    3 ≤ H.degree (H.s e) := by
  have he : H.reverse.s e ≠ H.reverse.t e := Ne.symm hne
  have hd := hH.reverse.three_le_degree_target e he
  change 3 ≤ H.reverse.degree (H.s e) at hd
  rwa [reverse_degree] at hd

theorem Connected.exists_nonloop_incident {H : Graph α} {x : α → G}
    (hc : H.Connected x) (hv : 1 < H.vertices) (a : H.V) :
    ∃ e : H.E, H.s e ≠ H.t e ∧ (H.s e = a ∨ H.t e = a) := by
  classical
  by_contra hn
  have he (e : H.E) : H.s e = a ↔ H.t e = a := by
    by_cases hst : H.s e = H.t e
    · rw [hst]
    · have h := not_exists.mp hn e
      simp only [not_and, not_or] at h
      have h := h hst
      exact ⟨fun ha => False.elim (h.1 ha), fun ha => False.elim (h.2 ha)⟩
  have hpath {u v : H.V} {g : G} (P : H.Path x u v g) : u = a ↔ v = a := by
    induction P with
    | refl u => rfl
    | edge e => exact he e
    | symm P ih => exact ih.symm
    | trans P Q ihP ihQ => exact ihP.trans ihQ
  have hall (b : H.V) : b = a := by
    obtain ⟨g,P⟩ := hc a b
    exact (hpath P).mp rfl
  let : Unique H.V := { default := a, uniq := hall }
  have hv1 : H.vertices = 1 := Fintype.card_unique
  omega

theorem IsMinimal.three_le_degree {H : Graph α} {x : α → G} {k : ℕ}
    (hH : H.IsMinimal x k) (hv : 1 < H.vertices) (a : H.V) : 3 ≤ H.degree a := by
  obtain ⟨e,hne,ha⟩ := hH.admissible.1.exists_nonloop_incident hv a
  rcases ha with ha | ha
  · simpa [← ha] using hH.three_le_degree_source e hne
  · simpa [← ha] using hH.three_le_degree_target e hne

theorem sum_degree (H : Graph α) : (∑ a : H.V, H.degree a) = 2 * H.edges := by
  classical
  simp only [degree]
  rw [Finset.sum_comm]
  simp [incidence, Finset.sum_add_distrib, edges, Nat.mul_comm]

theorem IsMinimal.edges_bound {H : Graph α} {x : α → G} {k : ℕ}
    (hH : H.IsMinimal x k) : H.edges ≤ 3 * k := by
  have hr := hH.admissible.2.1
  by_cases hv : 1 < H.vertices
  · have hd : 3 * H.vertices ≤ ∑ a : H.V, H.degree a := by
      have hd := Finset.sum_le_sum (s := (Finset.univ : Finset H.V))
        (f := fun _ => 3) (g := H.degree) (fun a _ => hH.three_le_degree hv a)
      simpa [vertices, Nat.mul_comm] using hd
    rw [sum_degree] at hd
    omega
  · have hp : 0 < H.vertices := Fintype.card_pos_iff.mpr ⟨H.point⟩
    omega

end Graph
end
end Submission.Obl.RankMinimalGraph
