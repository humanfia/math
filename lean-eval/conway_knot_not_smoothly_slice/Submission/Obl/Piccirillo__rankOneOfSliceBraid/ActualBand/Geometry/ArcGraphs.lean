-- Adapted from this LOT tree, o011 3406c20, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Geometry/ArcGraphs.lean.
-- Adapted from o108/x0322 964a44b, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Geometry/ArcGraphs.lean.
-- Adapted from this LOT tree, o030 at c6c4a31, Submission/Obl/Piccirillo__bandsOfPlanarRibbon/ArcGraphs.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Geometry.PolygonalPieces

/-! Subdividing parameter arcs which meet only at their endpoints gives an
embedded finite graph. The increasing parameter records the direction of each edge. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.PolygonalArcs

open Set Function LeanEval.KnotTheory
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


end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.PolygonalArcs
