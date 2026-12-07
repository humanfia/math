import Submission.Obl.Surgery__stationaryMeridianMoment.Excursion

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Readouts

open Submission.Lib.SurgeryVertex Coordinates Excursion Area.StaticVertexFields Area.TunnelAxes
open Filter Set
open scoped ContDiff Topology unitInterval
noncomputable section

variable (S : Stationary) (F : S.Flags)

def clock (s : ℝ) := Real.smoothTransition s
theorem clock_mem (s : ℝ) : clock s ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

def scale (S : Stationary) := S.push.R + 1
theorem scale_pos : 0 < scale S := bound_pos S
theorem scale_room : S.push.R ≤ scale S := by dsimp [scale]; linarith

def threshold (c : Leaf) (v : V) :=
  (clearance false c v)^2/(epsilon S F c)^2-1

def weight (c : Leaf) (v : V) := Real.smoothTransition (threshold S F c v)

theorem smooth_weight (c : Leaf) : ContDiff ℝ ∞ (weight S F c) := by
  apply Real.smoothTransition.contDiff.comp
  have h : ContDiff ℝ ∞ (fun v : V ↦ (clearance false c v)^2) := by
    cases c
    · exact contDiff_norm_sq ℝ
    all_goals exact (((WithLp.fstL 2 ℝ ℂ ℝ).contDiff.sub contDiff_const).norm_sq ℝ)
  exact (h.div_const _).sub contDiff_const

theorem weight_one (c : Leaf) {v : V} (h : 2*epsilon S F c < clearance false c v) :
    weight S F c v = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have he := pos S F c
  unfold threshold
  rw [le_sub_iff_add_le,le_div_iff₀ (sq_pos_of_pos he)]
  nlinarith [sq_nonneg (epsilon S F c),mul_self_lt_mul_self (by linarith : 0 ≤ 2*epsilon S F c) h]

theorem weight_zero (c : Leaf) {v : V} (h : clearance false c v ≤ epsilon S F c) :
    weight S F c v = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have he := pos S F c
  unfold threshold
  rw [sub_nonpos,div_le_iff₀ (sq_pos_of_pos he),one_mul]
  exact pow_le_pow_left₀ (by cases c <;> exact norm_nonneg _) h 2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def extend (c : Leaf) (base : E) (f : ℝ × V → E) (p : ℝ × V) :=
  base + weight S F c p.2 • (f p-base)

theorem smooth_extend (c : Leaf) (base : E) (f : ℝ × V → E)
    (hf : ∀ p, 0 < clearance false c p.2 → ContDiffAt ℝ ∞ f p) :
    ContDiff ℝ ∞ (extend S F c base f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : 0 < clearance false c p.2
  · exact contDiffAt_const.add (((smooth_weight S F c).comp contDiff_snd).contDiffAt.smul
      ((hf p hp).sub contDiffAt_const))
  · apply (contDiffAt_const (c := base)).congr_of_eventuallyEq
    have h : clearance false c p.2 < epsilon S F c := lt_of_le_of_lt (le_of_not_gt hp) (pos S F c)
    filter_upwards [((clearance_cont c).comp continuous_snd).continuousAt.eventually (gt_mem_nhds h)]
      with y hy
    simp [extend,weight_zero S F c hy.le]

theorem extend_eq (c : Leaf) (base : E) (f : ℝ × V → E) {p : ℝ × V}
    (h : 2*epsilon S F c < clearance false c p.2) :
    extend S F c base f p = f p := by simp [extend,weight_one S F c h]

theorem extend_base (c : Leaf) (base : E) (f : ℝ × V → E) {p : ℝ × V} (h : f p = base) :
    extend S F c base f p = base := by simp [extend,h]

def leftRaw (p : ℝ × V) := circle (deform (clock p.1) (-p.2.fst))
def rightRaw (p : ℝ × V) := circle (deform (clock p.1) p.2.fst)
def pointRaw (S : Stationary) (p : ℝ × V) := sphere
  ((1-clock p.1) • p.2 + clock p.1 • Cap.direction (scale S) p.2)

private theorem smooth_complex (b : Bool) :
    ContDiff ℝ ∞ (fun p : ℝ × V ↦ deform (clock p.1) (if b then p.2.fst else -p.2.fst)) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × V ↦ p.2.fst) := (WithLp.fstL 2 ℝ ℂ ℝ).contDiff.comp (contDiff_snd (E := ℝ))
  have hc : ContDiff ℝ ∞ (fun p : ℝ × V ↦ clock p.1) := Real.smoothTransition.contDiff.comp contDiff_fst
  cases b
  · change ContDiff ℝ ∞ (deform.uncurry ∘ (fun p : ℝ × V ↦ (clock p.1,-p.2.fst)))
    exact deform_smooth.comp (hc.prodMk h.neg)
  · change ContDiff ℝ ∞ (deform.uncurry ∘ (fun p : ℝ × V ↦ (clock p.1,p.2.fst)))
    exact deform_smooth.comp (hc.prodMk h)

theorem left_regular {p : ℝ × V} (hp : 0 < clearance false .tunnel p.2) :
    deform (clock p.1) (-p.2.fst) ≠ 0 := by
  apply deform_ne (clock_mem _)
  exact fun e ↦ (sub_ne_zero.mp (norm_pos_iff.mp hp)) (neg_eq_iff_eq_neg.mp e)

theorem right_regular {p : ℝ × V} (hp : 0 < clearance false .peg p.2) :
    deform (clock p.1) p.2.fst ≠ 0 := deform_ne (clock_mem _) (sub_ne_zero.mp (norm_pos_iff.mp hp))

theorem point_regular {p : ℝ × V} (hp : 0 < clearance false .mark p.2) :
    (1-clock p.1) • p.2 + clock p.1 • Cap.direction (scale S) p.2 ≠ 0 :=
  Cap.chord_ne (scale_pos S) (norm_pos_iff.mp hp) (clock_mem _)

def left := extend S F .tunnel (circle 1) leftRaw
def right := extend S F .peg (circle 1) rightRaw
def marked := extend S F .mark (vec3 Cap.south) (pointRaw S)

theorem smooth_left : ContDiff ℝ ∞ (left S F) := smooth_extend S F _ _ _ fun p hp ↦
  (smooth_circle (left_regular hp)).comp p (smooth_complex false).contDiffAt
theorem smooth_right : ContDiff ℝ ∞ (right S F) := smooth_extend S F _ _ _ fun p hp ↦
  (smooth_circle (right_regular hp)).comp p (smooth_complex true).contDiffAt

theorem smooth_marked : ContDiff ℝ ∞ (marked S F) := by
  apply smooth_extend
  intro p hp
  have hs : ContDiffAt ℝ ∞ (fun y : ℝ × V ↦ clock y.1) p :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt
  exact (smooth_sphere (point_regular S hp)).comp p
    (((contDiffAt_const.sub hs).smul contDiffAt_snd).add (hs.smul
      ((Cap.smooth_direction (scale_pos S) (norm_pos_iff.mp hp)).comp p contDiffAt_snd)))

def eval (u : ℝ) (a b c : V) : MeridianForm.Target :=
  (left S F (u,a),right S F (u,b),marked S F (u,c))

theorem smooth_eval {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : X → ℝ} {a b c : X → V} (hu : ContDiff ℝ ∞ u) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun x ↦ eval S F (u x) (a x) (b x) (c x)) :=
  ((smooth_left S F).comp (hu.prodMk ha)).prodMk
    (((smooth_right S F).comp (hu.prodMk hb)).prodMk ((smooth_marked S F).comp (hu.prodMk hc)))

theorem eval_eq {u : ℝ} {a b c : V} (ha : 2*epsilon S F .tunnel < clearance false .tunnel a)
    (hb : 2*epsilon S F .peg < clearance false .peg b)
    (hc : 2*epsilon S F .mark < clearance false .mark c) :
    eval S F u a b c = (leftRaw (u,a),rightRaw (u,b),pointRaw S (u,c)) :=
  Prod.ext (extend_eq S F _ _ _ ha) (Prod.ext (extend_eq S F _ _ _ hb) (extend_eq S F _ _ _ hc))

theorem eval_unit {u : ℝ} {a b c : V} (ha : 2*epsilon S F .tunnel < clearance false .tunnel a)
    (hb : 2*epsilon S F .peg < clearance false .peg b)
    (hc : 2*epsilon S F .mark < clearance false .mark c) :
    MeridianForm.UnitValues (eval S F u a b c) := by
  rw [eval_eq S F ha hb hc]
  exact ⟨circle_unit (left_regular (by linarith [pos S F .tunnel])),
    circle_unit (right_regular (by linarith [pos S F .peg])),
    sphere_unit (point_regular S (by linarith [pos S F .mark]))⟩

theorem left_flat {v : V} (h : -v.fst.re ≤ 1/4) : left S F (1,v) = circle 1 := by
  apply extend_base
  simp [leftRaw,clock,coordinate_flat (z := -v.fst) (by simpa using h)]

theorem right_flat {v : V} (h : v.fst.re ≤ 1/4) : right S F (1,v) = circle 1 := by
  apply extend_base
  simp [rightRaw,clock,coordinate_flat h]

end
end Submission.Obl.Surgery__stationaryMeridianMoment.Readouts
