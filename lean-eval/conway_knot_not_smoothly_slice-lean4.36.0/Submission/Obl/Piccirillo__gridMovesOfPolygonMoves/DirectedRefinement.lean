import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SampleRange
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HeightChambers

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set AffineMap LeanEval.KnotTheory

variable {V W : Type*} {M : CycleMovie V} {K : CycleMovie W}

/-- Every oriented edge of the first presentation traverses part of an
edge of the second. The two presentations cover the same point set. -/
structure DirectedRefinement (M : CycleMovie V) (K : CycleMovie W) (t u : unitInterval) : Prop where
  carrier : M.carrier t = K.carrier u
  directed : ∀ v, ∃ w, ∃ a ∈ Icc (0:ℝ) 1, ∃ b ∈ Icc (0:ℝ) 1, a < b ∧
    M.point t v = K.edge u w a ∧ M.point t (M.next v) = K.edge u w b

namespace DirectedRefinement

variable {t u : unitInterval} (d : DirectedRefinement M K t u)
  (r : HeightRuler M) (q : HeightRuler K) (normal : M.height = K.height) (planes : r.height = q.height)

include d normal planes

theorem ranges : range (r.sample t) = range (q.sample u) := by
  rw [r.range_sample,q.range_sample,d.carrier,normal,planes]

private theorem same_successor (p : r.cycle.Node) (j : q.cycle.Node)
    (start : r.sample t p = q.sample u j) :
    r.sample t (r.cycle.perm p) = q.sample u (q.cycle.perm j) := by
  obtain ⟨w,a,ha,b,hb,ab,src,dst⟩ := d.directed p.1
  let f (s : ℝ) := (1-s)*a+s*b
  have affine (s : ℝ) : M.edge t p.1 s = K.edge u w (f s) := by
    simp only [CycleMovie.edge,src,dst,lineMap_apply_module,f]
    module
  have inc : StrictMono f := by
    intro x y xy
    dsimp [f]
    nlinarith [mul_pos (sub_pos.mpr xy) (sub_pos.mpr ab)]
  have fa : f 0 = a := by simp [f]
  have fb : f 1 = b := by simp [f]
  let x := r.cut p.1 p.2.val
  let y := r.cut p.1 (p.2.val+1)
  have xy : x < y := (r.cut_pos_order _ (Nat.lt_succ_self _)).mpr p.2.isLt
  have xmem := r.cut_mem p.1 p.2.val
  have ymem := r.cut_mem p.1 (p.2.val+1)
  have fx : f x ∈ Ico (0:ℝ) 1 :=
    ⟨ha.1.trans (fa ▸ inc.monotone xmem.1), (inc (xy.trans_le ymem.2)).trans_le (fb ▸ hb.2)⟩
  have xeq : K.edge u w (f x) = q.sample u j := (affine x).symm.trans ((r.edge_cut t p).trans start)
  have marks := K.edge_injective u (a₁ := (w,⟨f x,fx⟩)) (a₂ := (j.1,⟨q.fraction j,q.fraction_mem j⟩)) xeq
  obtain rfl : w=j.1 := congrArg Prod.fst marks
  have atx : f x = q.cut j.1 j.2.val := by
    rw [HeightRuler.cut,dite_eq_left j.2.isLt]
    exact congrArg (fun z : W × Ico (0:ℝ) 1 => z.2.val) marks
  let z := q.cut j.1 (j.2.val+1)
  have xz : f x < z := atx ▸ (q.cut_pos_order _ (Nat.lt_succ_self _)).mpr j.2.isLt
  have right : K.edge u j.1 (f y) = r.sample t (r.cycle.perm p) :=
    (affine y).symm.trans (r.edge_next_cut t p)
  have left : K.edge u j.1 z = q.sample u (q.cycle.perm j) := q.edge_next_cut u j
  have same := d.ranges r q normal planes
  rcases lt_trichotomy (f y) z with lt|he|gt
  · have bad := q.no_sample_between u j (s := f y) ⟨atx ▸ inc xy,lt⟩
    rw [right,← same] at bad
    exact (bad (mem_range_self _)).elim
  · exact right.symm.trans ((congrArg (K.edge u j.1) he).trans left)
  · let s := (z-a)/(b-a)
    have fs : f s = z := by
      dsimp [f,s]
      field_simp [sub_ne_zero.mpr ab.ne']
      ring
    have bad := r.no_sample_between t p (s := s)
      ⟨inc.lt_iff_lt.mp (fs ▸ xz),inc.lt_iff_lt.mp (fs ▸ gt)⟩
    rw [affine,fs,left,same] at bad
    exact (bad (mem_range_self _)).elim

/-- Subdivision does not change which section point comes next, even when
a cutting plane passes through several original vertices. -/
noncomputable def sectionMatch : SectionMatch r q t u := by
  let a := Equiv.ofInjective _ (r.sample_injective t)
  let b := Equiv.ofInjective _ (q.sample_injective u)
  let f := Equiv.subtypeEquivRight (Set.ext_iff.mp (d.ranges r q normal planes))
  let e := (a.trans f).trans b.symm
  have pos (p) : q.sample u (e p) = r.sample t p :=
    congrArg Subtype.val (b.apply_symm_apply (f (a p)))
  refine ⟨e,fun p => q.sample_injective u ((d.same_successor r q normal planes p (e p)
    (pos p).symm).symm.trans (pos _).symm),?_,fun p => congrArg screen (pos p)⟩
  intro p
  apply q.increasing.injective
  rw [← q.height_sample,← planes,← r.height_sample,← normal,pos]

end DirectedRefinement
end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
