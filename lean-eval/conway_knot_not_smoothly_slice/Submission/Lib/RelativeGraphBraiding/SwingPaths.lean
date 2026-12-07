-- Adapted from: here:o004
import Submission.Lib.RelativeGraphBraiding.EdgeRefinement

namespace Submission.Lib.RelativeGraphBraiding

open LeanEval.KnotTheory Set Function AffineMap
open GraphPerturbation

noncomputable section

/-- A finite concatenation, recording the direction and carrier of each arc. -/
inductive DirectedPath (edge : R3 → R3 → Set R3 → Prop) : R3 → R3 → Set R3 → Prop
  | point (x : R3) : DirectedPath edge x x {x}
  | step {x y S} : edge x y S → DirectedPath edge x y S
  | join {x y z S T} : DirectedPath edge x y S → DirectedPath edge y z T → DirectedPath edge x z (S ∪ T)

def GraphEdge {ι : Type*} (a b : ι → R3) (x y : R3) (S : Set R3) : Prop :=
  ∃ i, x = a i ∧ y = b i ∧ S = segment ℝ (a i) (b i)

abbrev PositivePath := DirectedPath (fun x y S => 0 < turn (horizontal x) (horizontal y) ∧ S = segment ℝ x y)

theorem DirectedPath.onEdge {ι : Type*} (a b : ι → R3) (i : ι) :
    DirectedPath (GraphEdge a b) (a i) (b i) (segment ℝ (a i) (b i)) := .step ⟨i,rfl,rfl,rfl⟩

theorem DirectedPath.map {A B : R3 → R3 → Set R3 → Prop} {x y : R3} {S : Set R3}
    (path : DirectedPath A x y S) (f : R3 → R3)
    (step : ∀ x y S, A x y S → DirectedPath B (f x) (f y) (f '' S)) :
    DirectedPath B (f x) (f y) (f '' S) := by
  induction path with
  | point x => simpa using DirectedPath.point (edge := B) (f x)
  | step h => exact step _ _ _ h
  | join _ _ ih₁ ih₂ => simpa only [image_union] using ih₁.join ih₂

theorem EdgeCuts.prefix_union {ι : Type*} {a b : R3} {f g : ι → R3} (C : EdgeCuts f g a b)
    (j : Fin C.size) : segment ℝ (C.point 0) (C.point j.castSucc) ∪
      segment ℝ (C.point j.castSucc) (C.point j.succ) = segment ℝ (C.point 0) (C.point j.succ) := by
  have rep (u v : Fin (C.size+1)) (le : u ≤ v) : segment ℝ (C.point u) (C.point v) =
      lineMap a b '' Icc (C.parameter u) (C.parameter v) := by
    rw [← segment_eq_Icc (C.increasing.monotone le),image_segment]
    rfl
  rw [rep 0 _ (Fin.zero_le _),rep _ _ j.castSucc_le_succ,rep 0 _ (Fin.zero_le _),← image_union,
    Icc_union_Icc_eq_Icc (C.increasing.monotone (Fin.zero_le _)) (C.increasing.monotone j.castSucc_le_succ)]

namespace Swing

variable {ι : Type*} {a b : ι → R3} {i : ι} {C : CutsAt a b i} (M : Swing C)

theorem paths (j : ι) :
    DirectedPath (GraphEdge M.first M.last) (M.isotopy.H 1 (a j)) (M.isotopy.H 1 (b j))
      (M.isotopy.H 1 '' segment ℝ (a j) (b j)) := by
  rcases eq_or_ne j i with rfl | ne
  · have piece (k : Fin C.size) : DirectedPath (GraphEdge M.first M.last)
        (M.isotopy.H 1 (C.point k.castSucc)) (M.isotopy.H 1 (C.point k.succ))
        (M.isotopy.H 1 '' segment ℝ (C.point k.castSucc) (C.point k.succ)) := by
      rw [M.points,M.points,M.images,segment_symm ℝ (C.point k.succ) (M.apex k)]
      exact (DirectedPath.onEdge M.first M.last (.inr (k,false))).join
        (DirectedPath.onEdge M.first M.last (.inr (k,true)))
    have partialPath (k : Fin (C.size+1)) : DirectedPath (GraphEdge M.first M.last)
        (M.isotopy.H 1 (C.point 0)) (M.isotopy.H 1 (C.point k))
        (M.isotopy.H 1 '' segment ℝ (C.point 0) (C.point k)) := by
      induction k using Fin.induction with
      | zero => simpa using DirectedPath.point (edge := GraphEdge M.first M.last) (M.isotopy.H 1 (C.point 0))
      | succ l ih =>
        rw [← C.prefix_union l,image_union]
        exact ih.join (piece l)
    simpa only [C.endpoint_zero,C.endpoint_last] using partialPath (Fin.last _)
  · rw [M.fixes_vertices 1 (first_vertex j),M.fixes_vertices 1 (last_vertex j),
      image_congr (M.obstacles 1 ⟨j,ne⟩),image_id,id_eq,id_eq]
    exact DirectedPath.onEdge M.first M.last (.inl ⟨j,ne⟩)

theorem old_vertices : vertices a b ⊆ vertices M.first M.last := by
  have left : a i ∈ vertices M.first M.last := by
    let k : Fin C.size := ⟨0,C.positive⟩
    have eq : k.castSucc = 0 := rfl
    simpa only [first,Sum.elim_inr,Bool.false_eq_true,ite_false,eq,C.endpoint_zero] using
      first_vertex (first := M.first) (last := M.last) (.inr (k,false))
  have right : b i ∈ vertices M.first M.last := by
    let k : Fin C.size := ⟨C.size-1,by have := C.positive; omega⟩
    have eq : k.succ = Fin.last C.size := Fin.ext (by change C.size-1+1 = C.size; have := C.positive; omega)
    simpa only [last,Sum.elim_inr,ite_true,eq,C.endpoint_last] using
      last_vertex (first := M.first) (last := M.last) (.inr (k,true))
  rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
  · rcases eq_or_ne j i with rfl | ne
    · exact left
    · exact first_vertex (first := M.first) (last := M.last) (.inl ⟨j,ne⟩)
  · rcases eq_or_ne j i with rfl | ne
    · exact right
    · exact last_vertex (first := M.first) (last := M.last) (.inl ⟨j,ne⟩)

theorem side_subset (k : Fin C.size × Bool) :
    segment ℝ (M.first (.inr k)) (M.last (.inr k)) ⊆ M.isotopy.H 1 '' segment ℝ (a i) (b i) := by
  apply Subset.trans _ (image_mono (C.piece_subset k.1))
  rw [M.images]
  rcases k with ⟨k,_|_⟩
  · exact subset_union_left
  · exact (segment_symm ℝ (M.apex k) (C.point k.succ)).subset.trans subset_union_right

end Swing

end
end Submission.Lib.RelativeGraphBraiding
