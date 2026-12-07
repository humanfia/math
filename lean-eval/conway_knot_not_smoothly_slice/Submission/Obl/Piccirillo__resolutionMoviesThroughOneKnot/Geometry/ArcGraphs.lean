-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Geometry/ArcGraphs.lean.
-- Adapted from this LOT tree, o030 at c6c4a31, Submission/Obl/Piccirillo__bandsOfPlanarRibbon/ArcGraphs.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Geometry.PolygonalPieces
import Submission.Lib.RelativeGraphBraiding.GraphPerturbation

/-! Subdividing parameter arcs which meet only at their endpoints gives an
embedded finite graph. The increasing parameter records the direction of each edge. -/

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.PolygonalArcs

open Set Function LeanEval.KnotTheory
open Submission.Lib.RelativeGraphBraiding.GraphPerturbation
noncomputable section

/-- A finite increasing subdivision with affine pieces in the original parameter. -/
structure Chain (a b : ℝ) (f : ℝ → R3) where
  size : ℕ
  positive : 0 < size
  cut : Fin (size+1) ↪o ℝ
  first : cut 0 = a
  last : cut (Fin.last size) = b
  affine : ∀ i : Fin size, ∃ p : R3×R3, EqOn f (formula p) (Icc (cut i.castSucc) (cut i.succ))

theorem has_chain {a b : ℝ} (hab : a < b) {f : ℝ → R3} (hc : Continuous f)
    (hp : Pieces a b f) : Nonempty (Chain a b f) := by
  obtain ⟨n,hn,c,first,last,affine⟩ := subdivision hab f hc hp
  exact ⟨⟨n,hn,c,first,last,affine⟩⟩

variable {a b : ℝ} {f : ℝ → R3}

def Chain.lo (C : Chain a b f) (i : Fin C.size) := C.cut i.castSucc
def Chain.hi (C : Chain a b f) (i : Fin C.size) := C.cut i.succ

theorem Chain.ordered (C : Chain a b f) (i : Fin C.size) : C.lo i < C.hi i :=
  C.cut.strictMono i.castSucc_lt_succ

theorem Chain.bounds (C : Chain a b f) (i : Fin C.size) : a ≤ C.lo i ∧ C.hi i ≤ b :=
  ⟨C.first.symm.le.trans (C.cut.monotone (Fin.zero_le _)),
    (C.cut.monotone (Fin.le_last _)).trans C.last.le⟩

theorem Chain.inside (C : Chain a b f) (i : Fin C.size) : Icc (C.lo i) (C.hi i) ⊆ Icc a b :=
  Icc_subset_Icc (C.bounds i).1 (C.bounds i).2

theorem Chain.lineMap (C : Chain a b f) (i : Fin C.size) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    f (AffineMap.lineMap (C.lo i) (C.hi i) t) = AffineMap.lineMap (f (C.lo i)) (f (C.hi i)) t := by
  obtain ⟨p,h⟩ := C.affine i
  have le := (C.ordered i).le
  have ht' : AffineMap.lineMap (C.lo i) (C.hi i) t ∈ Icc (C.lo i) (C.hi i) :=
    (segment_eq_Icc le) ▸ lineMap_mem_segment ℝ _ _ ht
  change EqOn f (formula p) (Icc (C.lo i) (C.hi i)) at h
  rw [h ht',h (x := C.lo i) ⟨le_rfl,le⟩, h (x := C.hi i) ⟨le,le_rfl⟩]
  simp only [AffineMap.lineMap_apply_module,formula,smul_eq_mul]
  module

theorem Chain.image_cell (C : Chain a b f) (i : Fin C.size) :
    f '' Icc (C.lo i) (C.hi i) = segment ℝ (f (C.lo i)) (f (C.hi i)) := by
  rw [← segment_eq_Icc (C.ordered i).le,segment_eq_image_lineMap,← image_comp,segment_eq_image_lineMap]
  exact image_congr (fun t ht => C.lineMap i t ht)

private theorem cell_end (C : Chain a b f) (i : Fin C.size) {s : ℝ}
    (hs : s ∈ Icc (C.lo i) (C.hi i)) (edge : s = a ∨ s = b) :
    s = C.lo i ∨ s = C.hi i := by
  rcases edge with rfl | rfl
  · exact Or.inl (le_antisymm (C.bounds i).1 hs.1)
  · exact Or.inr (le_antisymm hs.2 (C.bounds i).2)

private theorem same_end (C : Chain a b f) {i j : Fin C.size} (ne : i ≠ j) {s : ℝ}
    (hi : s ∈ Icc (C.lo i) (C.hi i)) (hj : s ∈ Icc (C.lo j) (C.hi j)) :
    (s = C.lo i ∨ s = C.hi i) ∧ (s = C.lo j ∨ s = C.hi j) := by
  have before {k l : Fin C.size} (lt : k < l) : C.hi k ≤ C.lo l :=
    C.cut.monotone (show k.succ ≤ l.castSucc from lt)
  rcases lt_or_gt_of_ne ne with lt | lt
  · have le := before lt
    exact ⟨Or.inr (le_antisymm hi.2 (le.trans hj.1)),Or.inl (le_antisymm (hi.2.trans le) hj.1)⟩
  · have le := before lt
    exact ⟨Or.inl (le_antisymm (hj.2.trans le) hi.1),Or.inr (le_antisymm hj.2 (le.trans hi.1))⟩

private theorem subsingleton_of_ends {x y z w : R3}
    (ends : ∀ p ∈ segment ℝ x y ∩ segment ℝ z w, p = x ∨ p = y) :
    (segment ℝ x y ∩ segment ℝ z w).Subsingleton := by
  intro p hp q hq
  have m := ((convex_segment x y).inter (convex_segment z w)).midpoint_mem hp hq
  rcases ends p hp with rfl | rfl <;> rcases ends q hq with rfl | rfl <;> try rfl
  all_goals rcases ends _ m with eq | eq <;> simpa using eq

/-- Two distinct parameter arcs are permitted to meet at any of their four
endpoint pairs. Segments of the same arc can meet across an adjacent cut. -/
theorem embedded_chains {ι : Type*} {a b : ι → ℝ} {f : ι → ℝ → R3}
    (C : ∀ i, Chain (a i) (b i) (f i)) (simple : ∀ i, InjOn (f i) (Icc (a i) (b i)))
    (meets : ∀ i j, i ≠ j → ∀ s ∈ Icc (a i) (b i), ∀ t ∈ Icc (a j) (b j),
      f i s = f j t → (s = a i ∨ s = b i) ∧ (t = a j ∨ t = b j)) :
    EmbeddedEdges (fun e : Σ i, Fin (C i).size => f e.1 ((C e.1).lo e.2))
      (fun e => f e.1 ((C e.1).hi e.2)) := by
  let start := fun e : Σ i, Fin (C i).size => f e.1 ((C e.1).lo e.2)
  let stop := fun e : Σ i, Fin (C i).size => f e.1 ((C e.1).hi e.2)
  have ends (e g : Σ i, Fin (C i).size) (ne : e ≠ g) (x : R3)
      (hx : x ∈ segment ℝ (start e) (stop e) ∩ segment ℝ (start g) (stop g)) :
      (x = start e ∨ x = stop e) ∧ (x = start g ∨ x = stop g) := by
    rcases e with ⟨i,k⟩
    rcases g with ⟨j,l⟩
    obtain ⟨s,hs,se⟩ := (C i).image_cell k ▸ hx.1
    obtain ⟨t,ht,te⟩ := (C j).image_cell l ▸ hx.2
    have inS := (C i).inside k hs
    have inT := (C j).inside l ht
    have en : (s = (C i).lo k ∨ s = (C i).hi k) ∧ (t = (C j).lo l ∨ t = (C j).hi l) := by
      by_cases eq : i = j
      · subst j
        obtain rfl := simple i inS inT (se.trans te.symm)
        exact same_end (C i) (fun eq => ne (congrArg (Sigma.mk i) eq)) hs ht
      · have hit := meets i j eq s inS t inT (se.trans te.symm)
        exact ⟨cell_end _ _ hs hit.1,cell_end _ _ ht hit.2⟩
    exact ⟨en.1.imp (fun eq => se.symm.trans (congrArg _ eq)) (fun eq => se.symm.trans (congrArg _ eq)),
      en.2.imp (fun eq => te.symm.trans (congrArg _ eq)) (fun eq => te.symm.trans (congrArg _ eq))⟩
  refine ⟨?_,fun i j ne => subsingleton_of_ends (fun x hx => (ends i j ne x hx).1),ends⟩
  rintro ⟨i,k⟩ eq
  have lt := (C i).ordered k
  exact lt.ne (simple i ((C i).inside k ⟨le_rfl,lt.le⟩) ((C i).inside k ⟨lt.le,le_rfl⟩) eq)

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.PolygonalArcs
