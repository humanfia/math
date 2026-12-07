import Submission.Obl.RankMinimalGraph.Walks

namespace Submission.Obl.RankMinimalGraph

noncomputable section

variable {α G : Type} [Group G]

theorem exists_word_of_generates (x : α → G) (hx : Subgroup.closure (Set.range x) = ⊤)
    (g : G) : ∃ w : List (α × Bool), wordValue x w = g := by
  have hg : g ∈ Subgroup.closure (Set.range x) := by rw [hx]; trivial
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a,rfl⟩ := hy
    exact ⟨[(a,true)], by simp [wordValue]⟩
  | one => exact ⟨[], rfl⟩
  | mul a b ha hb ihA ihB =>
    obtain ⟨u,rfl⟩ := ihA
    obtain ⟨v,rfl⟩ := ihB
    exact ⟨u ++ v, by simp⟩
  | inv a ha ih =>
    obtain ⟨u,rfl⟩ := ih
    exact ⟨inverseWord u, by simp⟩

namespace Graph

def rose {E : Type} [Fintype E] (w : E → List (α × Bool)) : Graph α where
  V := Unit
  E := E
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  s := fun _ => ()
  t := fun _ => ()
  word := w
  point := ()

theorem exists_admissible (x : α → G) (hx : Subgroup.closure (Set.range x) = ⊤)
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ H : Graph α, H.Admissible x S.card := by
  classical
  choose w hw using fun e : S => exists_word_of_generates x hx (e : G)
  let H : Graph α := rose w
  refine ⟨H, ?_, ?_, ?_⟩
  · intro a b
    have hab : a = b := @Subsingleton.elim Unit inferInstance a b
    subst b
    exact ⟨1, Path.refl a⟩
  · simp [H, rose, edges, vertices]
  · intro g
    have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hS]; trivial
    induction hg using Subgroup.closure_induction with
    | mem y hy =>
      have P := Path.edge (H := H) (x := x) (⟨y,hy⟩ : S)
      simpa [H, rose, hw] using P
    | one => exact Path.refl _
    | mul a b ha hb ihA ihB => exact ihA.trans ihB
    | inv a ha ih => exact ih.symm

structure IsMinimal (H : Graph α) (x : α → G) (k : ℕ) : Prop where
  admissible : H.Admissible x k
  cost_le : ∀ K : Graph α, K.Admissible x k → H.cost ≤ K.cost
  edges_le : ∀ K : Graph α, K.Admissible x k → K.cost ≤ H.cost → H.edges ≤ K.edges

theorem exists_minimal (x : α → G) (k : ℕ) (hex : ∃ H : Graph α, H.Admissible x k) :
    ∃ H : Graph α, H.IsMinimal x k := by
  classical
  have hc : ∃ c : ℕ, ∃ H : Graph α, H.Admissible x k ∧ H.cost = c := by
    obtain ⟨H,hH⟩ := hex
    exact ⟨H.cost,H,hH,rfl⟩
  have he : ∃ m : ℕ, ∃ H : Graph α,
      H.Admissible x k ∧ H.cost = Nat.find hc ∧ H.edges = m := by
    obtain ⟨H,hH,hcost⟩ := Nat.find_spec hc
    exact ⟨H.edges,H,hH,hcost,rfl⟩
  obtain ⟨H,hH,hcost,hedges⟩ := Nat.find_spec he
  refine ⟨H, hH, ?_, ?_⟩
  · intro K hK
    rw [hcost]
    exact Nat.find_min' hc ⟨K,hK,rfl⟩
  · intro K hK hle
    have hKeq : K.cost = Nat.find hc := by
      have hmin := Nat.find_min' hc ⟨K,hK,rfl⟩
      omega
    rw [hedges]
    exact Nat.find_min' he ⟨K,hK,hKeq,rfl⟩

end Graph
end
end Submission.Obl.RankMinimalGraph
