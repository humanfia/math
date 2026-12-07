import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SectionHeights

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap

namespace HeightRuler

variable {V : Type*} {M : CycleMovie V} (r : HeightRuler M)

/-- Directed edge times of the cuts, including the terminal vertex. -/
noncomputable def cut (v : V) (k : ℕ) : ℝ :=
  if h : k < r.cycle.width v then r.fraction ⟨v,k,h⟩ else 1

theorem cut_pos_order (v : V) {i j : ℕ} (hij : i < j) :
    r.cut v i < r.cut v j ↔ i < r.cycle.width v := by
  by_cases hi : i < r.cycle.width v
  · rw [iff_true_intro hi,iff_true,cut,dite_eq_left hi]
    by_cases hj : j < r.cycle.width v
    · rw [cut,dite_eq_left hj]
      have ne := r.cycle.sloped v
      change r.number (M.next v) ≠ r.number v at ne
      by_cases inc : r.number v < r.number (M.next v)
      · have pos := sub_pos.mpr (r.increasing inc)
        apply (div_lt_div_iff_of_pos_right pos).mpr
        apply sub_lt_sub_right
        exact r.increasing (by simp [ordinal,inc,hij])
      · have neg := sub_neg.mpr (r.increasing (show r.number (M.next v) < r.number v by omega))
        apply div_lt_div_of_neg_of_lt neg
        apply sub_lt_sub_right
        apply r.increasing
        simp [SlicedCycle.width,cycle,inc] at hj
        simp [ordinal,inc]
        omega
    · rw [cut,dite_eq_right hj]
      exact (r.fraction_mem ⟨v,i,hi⟩).2
  · have hj : ¬j < r.cycle.width v := by omega
    simp [cut,hi,hj]

private theorem cut_mono (v : V) : Monotone (r.cut v) := by
  intro i j h
  rcases h.lt_or_eq with e | rfl
  · by_cases hi : i < r.cycle.width v
    · exact ((r.cut_pos_order v e).mpr hi).le
    · have hj : ¬j < r.cycle.width v := by omega
      simp [cut,hi,hj]
  · rfl

theorem sample_start (t : unitInterval) (v : V) :
    r.sample t (r.cycle.start v) = M.point t v := by
  have ord : r.ordinal (r.cycle.start v) = r.number v := by simp [ordinal,SlicedCycle.start]
  have e : r.fraction (r.cycle.start v) = 0 := by
    rw [fraction,ord]
    change (r.height (r.number v)-r.height (r.number v)) / _ = _
    simp
  rw [sample,e]
  exact lineMap_apply_zero _ _

theorem edge_cut (t : unitInterval) (p : r.cycle.Node) :
    M.edge t p.1 (r.cut p.1 p.2.val) = r.sample t p := by
  simp [cut,p.2.isLt,sample]

theorem edge_next_cut (t : unitInterval) (p : r.cycle.Node) :
    M.edge t p.1 (r.cut p.1 (p.2.val+1)) = r.sample t (r.cycle.perm p) := by
  change _ = r.sample t (r.cycle.advance p)
  by_cases hi : p.2.val+1 < r.cycle.width p.1
  · rw [r.cycle.advance_inside hi,cut,dite_eq_left hi]
    rfl
  · rw [r.cycle.advance_end hi,r.sample_start,cut,dite_eq_right hi]
    simp [CycleMovie.edge,cycle]

theorem cut_mem (v : V) (k : ℕ) : r.cut v k ∈ Icc 0 1 := by
  unfold cut
  split
  · exact Ico_subset_Icc_self (r.fraction_mem _)
  · exact ⟨zero_le_one,le_rfl⟩

/-- No section point lies strictly between successive cuts of an oriented edge. -/
theorem no_sample_between (t : unitInterval) (p : r.cycle.Node) {s : ℝ}
    (hs : s ∈ Ioo (r.cut p.1 p.2.val) (r.cut p.1 (p.2.val+1))) :
    M.edge t p.1 s ∉ range (r.sample t) := by
  rintro ⟨q,hq⟩
  have mem : s ∈ Ico (0:ℝ) 1 :=
    ⟨(r.cut_mem _ _).1.trans hs.1.le,hs.2.trans_le (r.cut_mem _ _).2⟩
  have eq := M.edge_injective t (a₁ := (q.1,⟨r.fraction q,r.fraction_mem q⟩))
    (a₂ := (p.1,⟨s,mem⟩)) hq
  have edgeEq : q.1=p.1 := congrArg Prod.fst eq
  have timeEq : r.fraction q=s := congrArg (fun a : V × Ico (0:ℝ) 1 => a.2.val) eq
  have atCut : r.cut p.1 q.2.val = s := by
    rw [← edgeEq,cut,dite_eq_left q.2.isLt]
    exact timeEq
  rcases le_or_gt q.2.val p.2.val with le | gt
  · exact hs.1.not_ge (atCut ▸ r.cut_mono p.1 le)
  · exact hs.2.not_ge (atCut ▸ r.cut_mono p.1 gt)

/-- Position along one of the sampled edges follows the original oriented edge
between its two cut parameters. -/
noncomputable def subedge (t : unitInterval) (p : r.cycle.Node) (s : ℝ) : R3 :=
  lineMap (r.sample t p) (r.sample t (r.cycle.perm p)) s

private noncomputable def clock (p : r.cycle.Node) (s : ℝ) : ℝ :=
  (1-s) * r.cut p.1 p.2.val + s * r.cut p.1 (p.2.val+1)

private theorem subedge_eq (t : unitInterval) (p : r.cycle.Node) (s : ℝ) :
    r.subedge t p s = M.edge t p.1 (r.clock p s) := by
  unfold subedge
  rw [← r.edge_cut,← r.edge_next_cut]
  simp only [CycleMovie.edge,lineMap_apply_module,clock]
  module

theorem subedge_on_edge (t : unitInterval) (p : r.cycle.Node) (s : ℝ) :
    ∃ u, r.subedge t p s=M.edge t p.1 u := ⟨r.clock p s,r.subedge_eq t p s⟩

private theorem clock_bounds (p : r.cycle.Node) {s : ℝ} (hs : s ∈ Ico 0 1) :
    r.cut p.1 p.2.val ≤ r.clock p s ∧ r.clock p s < r.cut p.1 (p.2.val+1) := by
  have inc := (r.cut_pos_order p.1 (Nat.lt_succ_self _)).mpr p.2.isLt
  unfold clock
  constructor
  · nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr inc.le)]
  · nlinarith [mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr inc)]

private theorem clock_mem (p : r.cycle.Node) {s : ℝ} (hs : s ∈ Ico 0 1) :
    r.clock p s ∈ Ico 0 1 := by
  obtain ⟨lo,hi⟩ := r.clock_bounds p hs
  have zero : 0 ≤ r.cut p.1 p.2.val := by
    rw [cut,dite_eq_left p.2.isLt]
    exact (r.fraction_mem p).1
  have one : r.cut p.1 (p.2.val+1) ≤ 1 := by
    delta cut
    split <;> first | exact (r.fraction_mem _).2.le | rfl
  exact ⟨zero.trans lo,hi.trans_le one⟩

theorem subedge_injective (t : unitInterval) :
    Function.Injective (fun a : r.cycle.Node × Ico (0:ℝ) 1 => r.subedge t a.1 a.2.val) := by
  rintro ⟨⟨v,i⟩,⟨x,hx⟩⟩ ⟨⟨w,j⟩,⟨y,hy⟩⟩ e
  change r.subedge t ⟨v,i⟩ x = r.subedge t ⟨w,j⟩ y at e
  rw [r.subedge_eq t ⟨v,i⟩ x,r.subedge_eq t ⟨w,j⟩ y] at e
  let u : Ico (0:ℝ) 1 := ⟨r.clock ⟨v,i⟩ x,r.clock_mem ⟨v,i⟩ hx⟩
  let z : Ico (0:ℝ) 1 := ⟨r.clock ⟨w,j⟩ y,r.clock_mem ⟨w,j⟩ hy⟩
  have sources : (v,u) = (w,z) := M.edge_injective t (a₁ := (v,u)) (a₂ := (w,z)) e
  have beq : v=w := congrArg Prod.fst sources
  have times : r.clock ⟨v,i⟩ x = r.clock ⟨w,j⟩ y :=
    congrArg (fun a : V × Ico (0:ℝ) 1 => a.2.val) sources
  clear sources e
  subst w
  have li := r.clock_bounds ⟨v,i⟩ hx
  have lj := r.clock_bounds ⟨v,j⟩ hy
  obtain rfl : i=j := by
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (li.2.trans_le ((r.cut_mono v h).trans lj.1)).ne times |>.elim
    · exact Fin.ext h
    · exact (lj.2.trans_le ((r.cut_mono v h).trans li.1)).ne times.symm |>.elim
  have inc := (r.cut_pos_order v (Nat.lt_succ_self i.val)).mpr i.isLt
  have xy : x=y := by
    change (1-x)*r.cut v i.val + x*r.cut v (i.val+1) =
      (1-y)*r.cut v i.val + y*r.cut v (i.val+1) at times
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (x-y)*(r.cut v (i.val+1)-r.cut v i.val) = 0 by
      linarith)).resolve_right (sub_ne_zero.mpr inc.ne'))
  subst y
  rfl

end HeightRuler

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
