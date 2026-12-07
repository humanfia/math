import Submission.Obl.RankMinimalGraph.Existence

namespace Submission.Obl.RankMinimalGraph

noncomputable section

variable {α G : Type} [Group G]

theorem card_without {T : Type} [Fintype T] [DecidableEq T] (e : T) :
    Fintype.card {f : T // f ≠ e} + 1 = Fintype.card T := by
  have hc : Fintype.card {f : T // f ≠ e} = Fintype.card T - 1 := by
    simp
  have hp : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨e⟩
  omega

theorem sum_without {T : Type} [Fintype T] [DecidableEq T] (e : T) (f : T → ℕ) :
    (∑ a : {a : T // a ≠ e}, f a) + f e = ∑ a : T, f a := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun a : T => a = e) f
  have hd : ((default : {a : T // a = e}) : T) = e := (default : {a : T // a = e}).property
  simpa [hd, add_comm] using h

namespace Graph

def incidence (H : Graph α) (a : H.V) (e : H.E) : ℕ := by
  classical
  exact (if H.s e = a then 1 else 0) + (if H.t e = a then 1 else 0)

def degree (H : Graph α) (a : H.V) : ℕ := ∑ e : H.E, H.incidence a e

def deleteEdge (H : Graph α) (e : H.E) : Graph α := by
  classical
  exact {
    V := H.V
    E := {f : H.E // f ≠ e}
    vertexFintype := inferInstance
    edgeFintype := inferInstance
    s := fun f => H.s f
    t := fun f => H.t f
    word := fun f => H.word f
    point := H.point }

theorem deleteEdge_edges (H : Graph α) (e : H.E) : (H.deleteEdge e).edges + 1 = H.edges := by
  classical
  exact card_without e

theorem deleteEdge_cost (H : Graph α) (e : H.E) :
    (H.deleteEdge e).cost + (H.word e).length = H.cost := by
  classical
  exact sum_without e (fun f => (H.word f).length)

theorem delete_empty_loop_admissible {H : Graph α} {x : α → G} {k : ℕ}
    (hH : H.Admissible x k) (e : H.E) (hloop : H.s e = H.t e) (hw : H.word e = []) :
    (H.deleteEdge e).Admissible x k := by
  classical
  let K := H.deleteEdge e
  have he : ∀ f : H.E, K.Path x (H.s f) (H.t f) (wordValue x (H.word f)) := by
    intro f
    by_cases hf : f = e
    · subst f
      simpa [hloop, hw] using Path.refl (H := K) (x := x) (H.t e)
    · exact Path.edge (H := K) (x := x) ⟨f,hf⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    obtain ⟨g,P⟩ := hH.1 a b
    exact ⟨g, Path.map_plain (H := H) (K := K) id he P⟩
  · have hm := H.deleteEdge_edges e
    have hv : K.vertices = H.vertices := rfl
    have hr := hH.2.1
    change K.edges + 1 = H.edges at hm
    change K.edges + 1 ≤ K.vertices + k
    omega
  · intro g
    exact Path.map_plain (H := H) (K := K) id he (hH.2.2 g)

def collapseVertex (H : Graph α) (e : H.E) (hne : H.s e ≠ H.t e)
    (a : H.V) : {a : H.V // a ≠ H.t e} := by
  classical
  exact if ha : a = H.t e then ⟨H.s e,hne⟩ else ⟨a,ha⟩

theorem collapseVertex_surjective (H : Graph α) (e : H.E) (hne : H.s e ≠ H.t e) :
    Function.Surjective (H.collapseVertex e hne) := by
  classical
  intro a
  refine ⟨a, ?_⟩
  simp [collapseVertex, a.property]

def prefixWord (H : Graph α) (e : H.E) (a : H.V) : List (α × Bool) := by
  classical
  exact if a = H.t e then H.word e else []

def contract (H : Graph α) (e : H.E) (hne : H.s e ≠ H.t e) : Graph α := by
  classical
  exact {
    V := {a : H.V // a ≠ H.t e}
    E := {f : H.E // f ≠ e}
    vertexFintype := inferInstance
    edgeFintype := inferInstance
    s := fun f => H.collapseVertex e hne (H.s f)
    t := fun f => H.collapseVertex e hne (H.t f)
    word := fun f => H.prefixWord e (H.s f) ++ H.word f ++ inverseWord (H.prefixWord e (H.t f))
    point := H.collapseVertex e hne H.point }

theorem contract_edges (H : Graph α) (e : H.E) (hne : H.s e ≠ H.t e) :
    (H.contract e hne).edges + 1 = H.edges := by
  classical
  exact card_without e

theorem contract_vertices (H : Graph α) (e : H.E) (hne : H.s e ≠ H.t e) :
    (H.contract e hne).vertices + 1 = H.vertices := by
  classical
  exact card_without (H.t e)

theorem contract_edge_path (H : Graph α) (x : α → G) (e : H.E)
    (hne : H.s e ≠ H.t e) (f : H.E) :
    (H.contract e hne).Path x (H.collapseVertex e hne (H.s f))
      (H.collapseVertex e hne (H.t f))
      (wordValue x (H.prefixWord e (H.s f)) * wordValue x (H.word f) *
        (wordValue x (H.prefixWord e (H.t f)))⁻¹) := by
  classical
  by_cases hf : f = e
  · subst f
    simpa [prefixWord, collapseVertex, hne] using
      Path.refl (H := H.contract e hne) (x := x) ⟨H.s e,hne⟩
  · simpa [contract, mul_assoc] using Path.edge (H := H.contract e hne) (x := x) ⟨f,hf⟩

theorem contract_admissible {H : Graph α} {x : α → G} {k : ℕ}
    (hH : H.Admissible x k) (e : H.E) (hne : H.s e ≠ H.t e) :
    (H.contract e hne).Admissible x k := by
  let f := H.collapseVertex e hne
  let h := fun a => wordValue x (H.prefixWord e a)
  refine ⟨connected_of_map f (H.collapseVertex_surjective e hne) h
      (H.contract_edge_path x e hne) hH.1, ?_, ?_⟩
  · have hm := H.contract_edges e hne
    have hv := H.contract_vertices e hne
    have hr := hH.2.1
    omega
  · exact surjective_loops_of_map f h rfl (H.contract_edge_path x e hne) hH.2.2

theorem contract_cost_identity (H : Graph α) (e : H.E) (hne : H.s e ≠ H.t e) :
    (H.contract e hne).cost + 2 * (H.word e).length =
      H.cost + (H.word e).length * H.degree (H.t e) := by
  classical
  let L := (H.word e).length
  have hlen (f : {f : H.E // f ≠ e}) :
      ((H.contract e hne).word f).length = (H.word f).length + L * H.incidence (H.t e) f := by
    by_cases hs : H.s f = H.t e <;> by_cases ht : H.t f = H.t e <;>
      simp [contract, prefixWord, incidence, hs, ht, L] <;> omega
  have hc := sum_without e (fun f => (H.word f).length)
  have hd := sum_without e (fun f => H.incidence (H.t e) f)
  have hie : H.incidence (H.t e) e = 1 := by simp [incidence, hne]
  rw [hie] at hd
  have hm := congrArg (fun d => L * d) hd
  simp only [Nat.mul_add, Nat.mul_one] at hm
  have hnew : (H.contract e hne).cost =
      (∑ f : {f : H.E // f ≠ e}, (H.word f).length) +
        L * (∑ f : {f : H.E // f ≠ e}, H.incidence (H.t e) f) := by
    change (∑ f : {f : H.E // f ≠ e}, ((H.contract e hne).word f).length) = _
    simp_rw [hlen]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  change _ + L = H.cost at hc
  change _ + L = L * H.degree (H.t e) at hm
  change _ + 2 * L = H.cost + L * H.degree (H.t e)
  omega

theorem contract_cost_le_of_degree (H : Graph α) (e : H.E) (hne : H.s e ≠ H.t e)
    (hd : H.degree (H.t e) ≤ 2) : (H.contract e hne).cost ≤ H.cost := by
  have hc := H.contract_cost_identity e hne
  have hm := Nat.mul_le_mul_left (H.word e).length hd
  omega

theorem contract_cost_eq_of_empty (H : Graph α) (e : H.E) (hne : H.s e ≠ H.t e)
    (hw : H.word e = []) : (H.contract e hne).cost = H.cost := by
  simpa [hw] using H.contract_cost_identity e hne

end Graph
end
end Submission.Obl.RankMinimalGraph
