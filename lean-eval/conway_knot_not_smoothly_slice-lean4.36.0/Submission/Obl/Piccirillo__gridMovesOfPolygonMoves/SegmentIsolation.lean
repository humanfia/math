import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.PlaneBasis

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set AffineMap
open scoped Topology

namespace PlaneBasis

/-- Coordinates parallel and perpendicular to the target segment. -/
private def align (a b : ℝ × ℝ) (ne : a≠b) : PlaneBasis where
  xx := b.1-a.1
  xy := b.2-a.2
  yx := -(b.2-a.2)
  yy := b.1-a.1
  positive := by
    have pos : 0<(b.1-a.1)^2+(b.2-a.2)^2 := by
      by_cases h : b.1=a.1
      · have k : b.2≠a.2 := fun eq => ne (Prod.ext h.symm eq.symm)
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr k))
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
    linarith only [pos]

private theorem align_ends (a b : ℝ × ℝ) (ne : a≠b) :
    ((align a b ne).linear a).1 < ((align a b ne).linear b).1 ∧
    ((align a b ne).linear a).2 = ((align a b ne).linear b).2 := by
  have det := (align a b ne).positive
  simp only [values,align] at det ⊢
  exact ⟨by linarith only [det],by ring⟩

def comp (B A : PlaneBasis) : PlaneBasis where
  xx := B.xx*A.xx+B.xy*A.yx
  xy := B.xx*A.xy+B.xy*A.yy
  yx := B.yx*A.xx+B.yy*A.yx
  yy := B.yx*A.xy+B.yy*A.yy
  positive := by
    convert mul_pos B.positive A.positive using 1
    ring

theorem comp_apply (B A : PlaneBasis) (z : ℝ × ℝ) : (B.comp A).linear z=B.linear (A.linear z) := by
  ext <;> simp only [values,comp] <;> ring

private def closeAxes (s t : ℝ) (lt : t<s) : PlaneBasis :=
  ⟨s,1,t,1,by simpa using sub_pos.mpr lt⟩

private def reading (s : ℝ) (p : ℝ × ℝ) := p.2+s*p.1

private theorem between_on_line {a b q : ℝ × ℝ} (inc : a.1<b.1) (hb : a.2=b.2) (hq : q.2=a.2)
    (left : a.1≤q.1) (right : q.1≤b.1) : q∈segment ℝ a b := by
  let u := (q.1-a.1)/(b.1-a.1)
  have den := sub_pos.mpr inc
  have eq : u*(b.1-a.1)=q.1-a.1 := div_mul_cancel₀ _ den.ne'
  have ub : u∈Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr left) den.le,(div_le_one den).mpr (by linarith)⟩
  have hit : lineMap a b u=q := by
    rw [lineMap_apply_module]
    apply Prod.ext
    · change (1-u)*a.1+u*b.1=q.1
      linarith only [eq]
    · change (1-u)*a.2+u*b.2=q.2
      rw [← hb,hq]
      ring
  exact hit ▸ lineMap_mem_segment ℝ a b ub

private theorem outside_near {a b : ℝ × ℝ} (inc : a.1<b.1) (height : a.2=b.2)
    {q : ℝ × ℝ} (away : q∉segment ℝ a b) :
    ∀ᶠ s in 𝓝 0, 0<s → reading s q<reading s a ∨ reading s b<reading s q := by
  have cont (v : ℝ × ℝ) : Continuous (fun s => reading s v) := by unfold reading; fun_prop
  rcases lt_trichotomy q.2 a.2 with below|atH|above
  · have lt : reading 0 q<reading 0 a := by simpa [reading] using below
    filter_upwards [(cont q).continuousAt.eventually_lt (cont a).continuousAt lt] with s h
    exact fun _ => .inl h
  · have side : q.1<a.1 ∨ b.1<q.1 := by
      by_contra! mid
      exact away (between_on_line inc height atH mid.1 mid.2)
    apply Filter.Eventually.of_forall
    intro s pos
    rcases side with l|r
    · exact .inl (by simpa only [reading,atH] using add_lt_add_right (mul_lt_mul_of_pos_left l pos) a.2)
    · exact .inr (by simpa only [reading,atH,height] using add_lt_add_right (mul_lt_mul_of_pos_left r pos) b.2)
  · have lt : reading 0 b<reading 0 q := by simpa [reading,← height] using above
    filter_upwards [(cont b).continuousAt.eventually_lt (cont q).continuousAt lt] with s h
    exact fun _ => .inr h

private theorem choose_axis (C : Set (ℝ × ℝ)) (count : C.Countable) {δ : ℝ} (pos : 0<δ) :
    ∃ s ∈ Ioo 0 δ, InjOn (reading s) C := by
  let D := Prod.swap '' C
  obtain ⟨s,hs,good⟩ := generic_screen_turn (P := D) (count.image Prod.swap) pos
  refine ⟨s,hs,fun p hp q hq hit => ?_⟩
  have eq := good true (mem_image_of_mem Prod.swap hp) (mem_image_of_mem Prod.swap hq) hit
  exact Prod.swap_injective eq

/-- Choose independent, consistently oriented axes. Every point in the
finite obstacle set falls outside the endpoint interval in each coordinate,
while each coordinate separates all distinct points in a countable set. -/
theorem isolate_segment {a b : ℝ × ℝ} (ne : a≠b) {E C : Set (ℝ × ℝ)}
    (finite : E.Finite) (away : Disjoint E (segment ℝ a b)) (count : C.Countable) :
    ∃ A : PlaneBasis, ∀ i : Bool,
      InjOn (fun p => axis i (A.linear p)) C ∧
      axis i (A.linear a)<axis i (A.linear b) ∧
      ∀ q∈E, axis i (A.linear q)<axis i (A.linear a) ∨ axis i (A.linear b)<axis i (A.linear q) := by
  let R := align a b ne
  obtain ⟨inc,height⟩ := align_ends a b ne
  change (R.linear a).1 < (R.linear b).1 at inc
  change (R.linear a).2 = (R.linear b).2 at height
  have near : ∀ᶠ s in 𝓝 0, ∀ q∈E, 0<s →
      reading s (R.linear q)<reading s (R.linear a) ∨ reading s (R.linear b)<reading s (R.linear q) := by
    apply finite.eventually_all.mpr
    intro q hq
    apply outside_near inc height
    intro bad
    have im := image_segment ℝ R.linear.toLinearMap.toAffineMap a b
    change R.linear '' segment ℝ a b=segment ℝ (R.linear a) (R.linear b) at im
    rw [← im] at bad
    obtain ⟨z,hz,eq⟩ := bad
    exact Set.disjoint_left.mp away hq (R.injective eq ▸ hz)
  obtain ⟨δ,pos,clear⟩ := Metric.eventually_nhds_iff.mp near
  obtain ⟨s,hs,cs⟩ := choose_axis _ (count.image R.linear) pos
  obtain ⟨t,ht,ct⟩ := choose_axis _ (count.image R.linear) hs.1
  let B := (closeAxes s t ht.2).comp R
  have coord {u : ℝ} (hu : u∈Ioo 0 δ) (inj : InjOn (reading u) (R.linear '' C)) :
      InjOn (fun p => reading u (R.linear p)) C ∧
      reading u (R.linear a)<reading u (R.linear b) ∧
      ∀ q∈E, reading u (R.linear q)<reading u (R.linear a) ∨ reading u (R.linear b)<reading u (R.linear q) := by
    refine ⟨fun p hp q hq eq => R.injective (inj (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) eq),?_,?_⟩
    · simpa only [reading,height] using add_lt_add_right (mul_lt_mul_of_pos_left inc hu.1) ((R.linear b).2)
    · exact fun q hq => clear (by simpa [Real.dist_eq,abs_of_pos hu.1] using hu.2) q hq hu.1
  have fx (p : ℝ × ℝ) : axis true (B.linear p)=reading s (R.linear p) := by
    rw [show B=(closeAxes s t ht.2).comp R from rfl,comp_apply]
    change s*(R.linear p).1+1*(R.linear p).2=_
    simp [reading,add_comm]
  have fy (p : ℝ × ℝ) : axis false (B.linear p)=reading t (R.linear p) := by
    rw [show B=(closeAxes s t ht.2).comp R from rfl,comp_apply]
    change t*(R.linear p).1+1*(R.linear p).2=_
    simp [reading,add_comm]
  refine ⟨B,fun i => ?_⟩
  cases i
  · simpa only [fy] using coord ⟨ht.1,ht.2.trans hs.2⟩ ct
  · simpa only [fx] using coord hs cs

end PlaneBasis

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
