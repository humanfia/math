-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/ArcSubdivisions.lean.
-- Adapted from o004/x0003 7c25b66, Submission/Obl/Piccirillo__rankOneOfSliceBraid/ArcSubdivisions.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.ProjectiveChains

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function AffineMap LeanEval.KnotTheory
open Lib.RelativeGraphBraiding GraphPerturbation
open Piccirillo__readOpenedGridByVertexMotions (Partition)

noncomputable section

theorem ArcChain.mono {R Q : R3 → R3 → Prop} (h : ∀ x y, R x y → Q x y)
    {x y : R3} {S : Set R3} (p : ArcChain R x y S) : ArcChain Q x y S := by
  induction p with
  | point x => exact .point x
  | step hp => exact .step ⟨h _ _ hp.1,hp.2⟩
  | join _ _ h₁ h₂ => exact h₁.join h₂

def cellRelation (f : ℝ → R3) (T : Set (ℝ × ℝ)) (x y : R3) :=
  ∃ e ∈ T, x = f e.1 ∧ y = f e.2

/-- Finitely many labelled subintervals covering one arc in order, with the
closed image on every piece equal to the segment joining its endpoints. -/
structure SegmentSubdivision (f : ℝ → R3) (a b : ℝ) where
  cells : Set (ℝ × ℝ)
  finite : cells.Finite
  bounds : ∀ e ∈ cells, a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ b
  ordered : ∀ e ∈ cells, ∀ g ∈ cells, e ≠ g → e.2 ≤ g.1 ∨ g.2 ≤ e.1
  straight : ∀ e ∈ cells, SegmentOn f e.1 e.2
  follows : ArcChain (cellRelation f cells) (f a) (f b) (f '' Icc a b)

namespace SegmentSubdivision

def single {f : ℝ → R3} {a b : ℝ} (ab : a < b) (h : SegmentOn f a b) : SegmentSubdivision f a b where
  cells := {(a,b)}
  finite := finite_singleton _
  bounds := by rintro _ (rfl : _ = _); exact ⟨le_rfl,ab,le_rfl⟩
  ordered := by rintro _ (rfl : _ = _) _ (rfl : _ = _) ne; exact (ne rfl).elim
  straight := by rintro _ (rfl : _ = _); exact h
  follows := .step ⟨⟨(a,b),rfl,rfl,rfl⟩,h⟩

def join {f : ℝ → R3} {a b c : ℝ} (ab : a < b) (bc : b < c)
    (A : SegmentSubdivision f a b) (B : SegmentSubdivision f b c) : SegmentSubdivision f a c where
  cells := A.cells ∪ B.cells
  finite := A.finite.union B.finite
  bounds := by
    rintro e (h|h)
    · obtain ⟨l,lt,r⟩ := A.bounds e h; exact ⟨l,lt,r.trans bc.le⟩
    · obtain ⟨l,lt,r⟩ := B.bounds e h; exact ⟨ab.le.trans l,lt,r⟩
  ordered := by
    rintro e (ha|hb) g (hc|hd) ne
    · exact A.ordered e ha g hc ne
    · exact Or.inl ((A.bounds _ ha).2.2.trans (B.bounds _ hd).1)
    · exact Or.inr ((A.bounds _ hc).2.2.trans (B.bounds _ hb).1)
    · exact B.ordered e hb g hd ne
  straight := fun e h => h.elim (A.straight e) (B.straight e)
  follows := by
    rw [←Icc_union_Icc_eq_Icc ab.le bc.le,image_union]
    apply DirectedPath.join
    · exact ArcChain.mono (by rintro x y ⟨e,he,eq,eq'⟩; exact ⟨e,Or.inl he,eq,eq'⟩) A.follows
    · exact ArcChain.mono (by rintro x y ⟨e,he,eq,eq'⟩; exact ⟨e,Or.inr he,eq,eq'⟩) B.follows

theorem of_partition {f : ℝ → R3} {a b : ℝ} (p : Partition (SegmentOn f) a b) :
    Nonempty (SegmentSubdivision f a b) := by
  induction p with
  | single lt h => exact ⟨single lt h⟩
  | join u v ih jh =>
    obtain ⟨A⟩ := ih
    obtain ⟨B⟩ := jh
    exact ⟨join u.lt v.lt A B⟩

variable {ι : Type*} {l r : ι → ℝ} {f : ι → ℝ → R3} (C : ∀ i, SegmentSubdivision (f i) (l i) (r i))

abbrev Cell := Σ i, ↥(C i).cells
def first (e : Cell C) := f e.1 e.2.val.1
def last (e : Cell C) := f e.1 e.2.val.2

theorem finite_cells [Finite ι] : Finite (Cell C) := by
  let (i : ι) : Finite ↥(C i).cells := (C i).finite
  infer_instance

theorem following (i : ι) : DirectedPath (GraphEdge (first C) (last C))
    (f i (l i)) (f i (r i)) (f i '' Icc (l i) (r i)) := by
  let T := (C i).cells
  have lift {x y : R3} {S : Set R3} (p : ArcChain (cellRelation (f i) T) x y S) :
      DirectedPath (GraphEdge (first C) (last C)) x y S := by
    induction p with
    | point x => exact .point x
    | step h =>
      obtain ⟨⟨e,he,rfl,rfl⟩,rfl⟩ := h
      exact DirectedPath.onEdge (first C) (last C) (⟨i,e,he⟩ : Cell C)
    | join _ _ h₁ h₂ => exact h₁.join h₂
  exact lift (C i).follows

-- The midpoint argument also appears in o030/x0056 ArcGraphs.lean, c6c4a31.
private theorem singleton_of_ends {x y z w : R3}
    (ends : ∀ p ∈ segment ℝ x y ∩ segment ℝ z w, p = x ∨ p = y) :
    (segment ℝ x y ∩ segment ℝ z w).Subsingleton := by
  intro p hp q hq
  have m := ((convex_segment x y).inter (convex_segment z w)).midpoint_mem hp hq
  rcases ends p hp with rfl | rfl <;> rcases ends q hq with rfl | rfl <;> try rfl
  all_goals rcases ends _ m with eq | eq <;> simpa using eq

/-- Subdividing all arcs in an embedded finite graph still gives exactly the
endpoint incidences, even with nonlinear parameters on the resulting pieces. -/
theorem embedded (simple : ∀ i, InjOn (f i) (Icc (l i) (r i)))
    (meets : ∀ i j, i ≠ j → ∀ s ∈ Icc (l i) (r i), ∀ t ∈ Icc (l j) (r j), f i s = f j t →
      (s = l i ∨ s = r i) ∧ (t = l j ∨ t = r j)) : EmbeddedEdges (first C) (last C) := by
  have inside {i} (e : ↥(C i).cells) : Icc e.val.1 e.val.2 ⊆ Icc (l i) (r i) :=
    Icc_subset_Icc ((C i).bounds _ e.property).1 ((C i).bounds _ e.property).2.2
  have end_of_global {i} (e : ↥(C i).cells) {t : ℝ} (ht : t ∈ Icc e.val.1 e.val.2) (he : t = l i ∨ t = r i) :
      t = e.val.1 ∨ t = e.val.2 := by
    rcases he with rfl|rfl
    · exact Or.inl (le_antisymm ((C i).bounds _ e.property).1 ht.1)
    · exact Or.inr (le_antisymm ht.2 ((C i).bounds _ e.property).2.2)
  have ends (e g : Cell C) (ne : e ≠ g) (x : R3)
      (hx : x ∈ segment ℝ (first C e) (last C e) ∩ segment ℝ (first C g) (last C g)) :
      (x = first C e ∨ x = last C e) ∧ (x = first C g ∨ x = last C g) := by
    rcases e with ⟨i,e⟩
    rcases g with ⟨j,g⟩
    obtain ⟨s,hs,se⟩ := ((C i).straight _ e.property).symm ▸ hx.1
    obtain ⟨t,ht,te⟩ := ((C j).straight _ g.property).symm ▸ hx.2
    have marks : (s = e.val.1 ∨ s = e.val.2) ∧ (t = g.val.1 ∨ t = g.val.2) := by
      by_cases eq : i = j
      · subst j
        obtain rfl := simple i (inside e hs) (inside g ht) (se.trans te.symm)
        have diff : e.val ≠ g.val := fun he => ne (congrArg (Sigma.mk i) (Subtype.ext he))
        rcases (C i).ordered _ e.property _ g.property diff with before|after
        · exact ⟨Or.inr (le_antisymm hs.2 (before.trans ht.1)),Or.inl (le_antisymm (hs.2.trans before) ht.1)⟩
        · exact ⟨Or.inl (le_antisymm (ht.2.trans after) hs.1),Or.inr (le_antisymm ht.2 (after.trans hs.1))⟩
      · have hit := meets i j eq s (inside e hs) t (inside g ht) (se.trans te.symm)
        exact ⟨end_of_global e hs hit.1,end_of_global g ht hit.2⟩
    exact ⟨marks.1.imp (fun h => se.symm.trans (congrArg _ h)) (fun h => se.symm.trans (congrArg _ h)),
      marks.2.imp (fun h => te.symm.trans (congrArg _ h)) (fun h => te.symm.trans (congrArg _ h))⟩
  refine ⟨?_,fun e g ne => singleton_of_ends (fun x hx => (ends e g ne x hx).1),ends⟩
  rintro ⟨i,e⟩ he
  have bnd := (C i).bounds _ e.property
  exact bnd.2.1.ne (simple i (inside e ⟨le_rfl,bnd.2.1.le⟩) (inside e ⟨bnd.2.1.le,le_rfl⟩) he)

end SegmentSubdivision
end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
