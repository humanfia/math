import Submission.Obl.RankGraphSubdivision.Partition

namespace Submission.Obl.RankGraphSubdivision

open Submission.Obl.RankMinimalGraph

noncomputable section

variable {α G : Type} [Group G] {v m : ℕ}

theorem unit_edges (s t : Fin m → Fin v) (w : Fin m → List (α × Bool))
    (p : Fin v) : (unitGraph s t w p).edges = ∑ e, (w e).length := by
  simp [Graph.edges, unitGraph, Fintype.card_sigma]

theorem unit_vertices (s t : Fin m → Fin v) (w : Fin m → List (α × Bool))
    (p : Fin v) : (unitGraph s t w p).vertices = v + ∑ e, ((w e).length - 1) := by
  simp [Graph.vertices, unitGraph, Fintype.card_sum, Fintype.card_sigma]

theorem unit_count (s t : Fin m → Fin v) (w : Fin m → List (α × Bool))
    (p : Fin v) (hne : ∀ e, w e ≠ []) :
    (unitGraph s t w p).vertices + m = v + (unitGraph s t w p).edges := by
  rw [unit_edges, unit_vertices]
  have he (e : Fin m) : (w e).length - 1 + 1 = (w e).length := by
    have hlen := List.length_pos_iff.mpr (hne e)
    omega
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin m))) rfl
    (fun e _ => he e)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  omega

theorem arc_word (s t : Fin m → Fin v) (w : Fin m → List (α × Bool))
    (p : Fin v) (e : Fin m) :
    (unitGraph s t w p).pathWord ((arc w e).map (fun f => (f, true))) = w e := by
  change (((arc w e).map (fun f => (f, true))).map
    (unitGraph s t w p).dartWord).flatten = w e
  simp only [List.map_map]
  change ((arc w e).map (fun f => [letter w f])).flatten = w e
  rw [← List.flatMap_def, ← List.map_eq_flatMap]
  exact arc_labels w e

theorem arc_path (x : α → G) (s t : Fin m → Fin v)
    (w : Fin m → List (α × Bool)) (p : Fin v) (e : Fin m) (hne : w e ≠ []) :
    (unitGraph s t w p).Path x (Sum.inl (s e)) (Sum.inl (t e)) (wordValue x (w e)) := by
  have h := (arc_trace s t w p e hne).path x
  rwa [arc_word] at h

theorem interior_path (x : α → G) (s t : Fin m → Fin v)
    (w : Fin m → List (α × Bool)) (p : Fin v) (e : Fin m)
    (j : Fin ((w e).length - 1)) :
    ∃ g : G, (unitGraph s t w p).Path x (Sum.inl (s e)) (Sum.inr ⟨e,j⟩) g := by
  have hj := j.isLt
  let d : Fin (j.val + 1) → (unitGraph s t w p).E × Bool :=
    fun i => (⟨e, ⟨i.val, by omega⟩⟩, true)
  have h := trace_ofFn (unitGraph s t w p) d (node s t w e)
    (by intro i; rfl) (by intro i; rfl)
  refine ⟨wordValue x ((unitGraph s t w p).pathWord (List.ofFn d)), ?_⟩
  simpa only [node_zero, node_interior] using h.path x

theorem unit_admissible (x : α → G) (k : ℕ) (s t : Fin m → Fin v)
    (w : Fin m → List (α × Bool)) (p : Fin v) (hne : ∀ e, w e ≠ [])
    (hH : (Graph.ofFin s t w p).Admissible x k) :
    (unitGraph s t w p).Admissible x k := by
  let H := Graph.ofFin s t w p
  let K := unitGraph s t w p
  have he (e : H.E) : K.Path x (Sum.inl (H.s e)) (Sum.inl (H.t e))
      (wordValue x (H.word e)) := arc_path x s t w p e (hne e)
  have hold {a b : Fin v} {g : G} (h : H.Path x a b g) :
      K.Path x (Sum.inl a) (Sum.inl b) g :=
    Graph.Path.map_plain (H := H) (K := K) Sum.inl he h
  have hto (a : K.V) : ∃ b : Fin v, ∃ g : G, K.Path x (Sum.inl b) a g := by
    rcases a with a | ⟨e,j⟩
    · exact ⟨a, 1, Graph.Path.refl _⟩
    · obtain ⟨g,h⟩ := interior_path x s t w p e j
      exact ⟨s e,g,h⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    obtain ⟨a₀,g,ha⟩ := hto a
    obtain ⟨b₀,h,hb⟩ := hto b
    obtain ⟨q,hq⟩ := hH.1 a₀ b₀
    exact ⟨_, ha.symm.trans ((hold hq).trans hb)⟩
  · have hc := unit_count s t w p hne
    have hr : m + 1 ≤ v + k := by simpa using hH.2.1
    change K.edges + 1 ≤ K.vertices + k
    change K.vertices + m = v + K.edges at hc
    omega
  · intro g
    exact hold (hH.2.2 g)

end
end Submission.Obl.RankGraphSubdivision
