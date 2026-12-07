import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HorizontalFrame
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.FormalSlabs

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HorizontalFrame

open LeanEval.KnotTheory Set AffineMap

variable {V : Type*} {D : SlicedCycle V} {a : V} (F : HorizontalFrame D a)

noncomputable abbrev projected (p : D.Node) (s : ℝ) := screen (F.geometry.edge p.1 (F.parameter p s))

theorem same_edge {p q : D.Node} {s t : ℝ} (hs : s∈Ico 0 1) (ht : t∈Ico 0 1)
    (plane : D.formal p s=D.formal q t) (height : D.physical F.height p s=D.physical F.height q t)
    (point : F.projected p s=F.projected q t) : p.1=q.1 :=
  (F.cut p hs).same_origin_of_heights (F.cut q ht) plane height
    (F.only_level p (Ico_subset_Icc_self hs)) point

theorem section_injective {p q : D.Node} (plane : D.ord p=D.ord q)
    (point : screen (F.sample p)=screen (F.sample q)) : p=q := by
  apply D.node_eq_of_edge_slice _ ((D.cast_ord p).symm.trans ((congrArg Nat.cast plane).trans (D.cast_ord q)))
  have zero : (0:ℝ)∈Ico 0 1 := by norm_num
  exact F.same_edge zero zero (by simp [SlicedCycle.formal,plane]) (by simp [SlicedCycle.physical,plane]) point

theorem open_segments {p q : D.Node} (band : D.lowOrd p=D.lowOrd q) {s : ℝ} (hs : s∈Ioo 0 1)
    (eq : F.projected p (D.dir p s)=F.projected q (D.dir q s)) : p=q := by
  apply D.same_low _ band
  apply F.same_edge (D.dir_mem p hs) (D.dir_mem q hs) _ _ eq
  · change D.physical Nat.cast p (D.dir p s)=D.physical Nat.cast q (D.dir q s)
    rw [D.physical_directed,D.physical_directed,band]
  · rw [D.physical_directed,D.physical_directed,band]

theorem projected_line (p : D.Node) (s : ℝ) :
    lineMap (screen (F.sample p)) (screen (F.sample (D.perm p))) s=F.projected p s := by
  change _=screen (F.geometry.edge p.1 (F.parameter p s))
  rw [← F.sample_line p s]
  simp only [lineMap_apply_module,map_add,map_smul]

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HorizontalFrame
