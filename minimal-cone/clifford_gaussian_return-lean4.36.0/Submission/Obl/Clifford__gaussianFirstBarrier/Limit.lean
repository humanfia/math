import Submission.Obl.Clifford__gaussianFirstBarrier.Corners

/-! ## Continuous coverage and the sign of the radial differential test -/
open Set
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
open Arithmetic Angle.Intervals
open Angle (sym height_mem)
open scoped Angle.Step

theorem grid {m : List ℤ} {s : ℤ} {x : ℝ} {n : ℕ}
    (hl : (mark m s 0 : ℝ) ≤ scale*x) (hu : scale*x ≤ mark m s (n+1)) :
    ∃ i : Fin (n+1), (cell m s i).Has x := by
  induction n with
  | zero => exact ⟨0,hl,hu⟩
  | succ n ih =>
    rcases le_total (scale*x) (mark m s (n+1):ℝ) with h|h
    · obtain ⟨i,hi⟩ := ih h
      exact ⟨i.castSucc,hi⟩
    exact ⟨⟨n+1,by omega⟩,h,hu⟩

structure Limits (x : Input ℝ) : Prop where
  radius : x.R₀ ∈ Icc (0.93:ℝ) 1
  gap : x.ξ ∈ Icc (0:ℝ) 0.07
  drift : x.D ∈ Icc (-2:ℝ) (-1.3)
  half : x.H ∈ Icc (-0.31:ℝ) 0
  drift' : x.D' ∈ Icc (-11:ℝ) (-4)
  half' : |x.H'| ≤ 8
  angle : x.z ∈ Icc (0:ℝ) 1
  height : 0.93 ≤ x.b ∧ x.b ≤ 0.991 + 0.16*(1-x.z^2)
  a : |x.a| ≤ 0.5
  w : x.w ∈ Icc (-0.32:ℝ) (-0.04)
  c : |x.c| ≤ 500
  u : |x.u| ≤ 20
  e : |x.e| ≤ 14
  cr : |x.cr| ≤ 10^10
  dr : |x.dr| ≤ 5000
  er : |x.er| ≤ 300
  wr : |x.wr| ≤ 300
  sign : |x.σ| ≤ 1
  price : |x.k| ≤ 10^9
  value : |x.y| ≤ 1e-12
  slope : x.α ∈ Icc (2e-7:ℝ) 5.1e-7
  beta : |x.β| ≤ 5e-8
  cost : |x.y'| ≤ 7e-7
  inward : x.δ ∈ Icc (0:ℝ) 0.4
  side : x.ξ ≤ 2e-7 → 0.2 ≤ x.δ
  tilt : x.τ = 1e-12

theorem cover {x : Input ℝ} (h : Limits x) :
    ∃ (i : Fin 9) (j : Fin 5), (angular i).Has x.z ∧ (gap j).Has x.ξ ∧ (inward j).Has x.δ := by
  have a : ∃ i : Fin 9, (angular i).Has x.z := by
    apply grid (n := 8) (m := angleMarks) (s := 1000000000)
    all_goals norm_num [mark,angleMarks,scale]; linarith [h.angle.1,h.angle.2]
  have b : ∃ j : Fin 5, (gap j).Has x.ξ := by
    apply grid (n := 4) (m := radialMarks) (s := 100000)
    all_goals norm_num [mark,radialMarks,scale]; linarith [h.gap.1,h.gap.2]
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  refine ⟨i,j,hi,hj,?_⟩
  by_cases he : j.val = 0
  · rw [he] at hj ⊢
    norm_num [inward,gap,cell,mark,radialMarks,Segment.Has,scale] at hj ⊢
    have he := h.side (by linarith [hj.2])
    constructor <;> linarith [h.inward.2]
  norm_num [inward,he,Segment.Has,scale]
  constructor <;> linarith [h.inward.1,h.inward.2]

def Input.map {R T : Type} (x : Input R) (f : R → T) : Input T :=
  ⟨f x.R₀,f x.ξ,f x.D,f x.H,f x.D',f x.H',f x.z,f x.b,f x.a,f x.w,f x.c,f x.u,f x.e,
    f x.cr,f x.dr,f x.er,f x.wr,f x.σ,f x.k,f x.y,f x.α,f x.β,f x.y',f x.δ,f x.τ⟩

set_option maxHeartbeats 800000 in
theorem range (x : Input ℝ) (h : Limits x) :
    ∃ (i : Fin 9) (j : Fin 5) (p : Input Entry),
      p.map Entry.box = boxes i j ∧ p.map Entry.val = x := by
  obtain ⟨i,j,hz,hg,hδ⟩ := cover h
  refine ⟨i,j,⟨⟨(boxes i j).R₀,x.R₀,?_⟩,⟨(boxes i j).ξ,x.ξ,hg⟩,⟨(boxes i j).D,x.D,?_⟩,
    ⟨(boxes i j).H,x.H,?_⟩,⟨(boxes i j).D',x.D',?_⟩,⟨(boxes i j).H',x.H',?_⟩,
    ⟨(boxes i j).z,x.z,hz⟩,⟨(boxes i j).b,x.b,height_mem hz h.height⟩,
    ⟨(boxes i j).a,x.a,?_⟩,⟨(boxes i j).w,x.w,?_⟩,⟨(boxes i j).c,x.c,?_⟩,
    ⟨(boxes i j).u,x.u,?_⟩,⟨(boxes i j).e,x.e,?_⟩,⟨(boxes i j).cr,x.cr,?_⟩,
    ⟨(boxes i j).dr,x.dr,?_⟩,⟨(boxes i j).er,x.er,?_⟩,⟨(boxes i j).wr,x.wr,?_⟩,
    ⟨(boxes i j).σ,x.σ,?_⟩,⟨(boxes i j).k,x.k,?_⟩,⟨(boxes i j).y,x.y,?_⟩,
    ⟨(boxes i j).α,x.α,?_⟩,⟨(boxes i j).β,x.β,?_⟩,⟨(boxes i j).y',x.y',?_⟩,
    ⟨(boxes i j).δ,x.δ,hδ⟩,⟨(boxes i j).τ,x.τ,?_⟩⟩,rfl,rfl⟩
  all_goals norm_num [boxes,sym,Segment.Has,scale,h.tilt]
  all_goals constructor
  all_goals linarith only [h.radius.1,h.radius.2,h.drift.1,h.drift.2,h.half.1,h.half.2,
    h.drift'.1,h.drift'.2,abs_le.mp h.half',abs_le.mp h.a,h.w.1,h.w.2,abs_le.mp h.c,abs_le.mp h.u,
    abs_le.mp h.e,abs_le.mp h.cr,abs_le.mp h.dr,abs_le.mp h.er,abs_le.mp h.wr,abs_le.mp h.sign,
    abs_le.mp h.price,abs_le.mp h.value,h.slope.1,h.slope.2,abs_le.mp h.beta,abs_le.mp h.cost]
structure Positive (x : Input ℝ) : Prop where
  margin : 1/1000 ≤ score x
  positive : 0 < (sample x).Y.finish
  upper : (sample x).Y.finish ≤ 20
  speed : |(sample x).Y.slope| ≤ 10^6

set_option maxHeartbeats 1200000 in
theorem certify {x : Input ℝ} (h : Limits x) : Positive x := by
  obtain ⟨i,j,p,hb,rfl⟩ := range x h
  have h₁ : (score (p.map Entry.box)).Has (score (p.map Entry.val)) := (score p).has
  have h₂ : (sample (p.map Entry.box)).Y.finish.Has (sample (p.map Entry.val)).Y.finish :=
    (sample p).Y.finish.has
  have h₃ : (sample (p.map Entry.box)).Y.slope.Has (sample (p.map Entry.val)).Y.slope :=
    (sample p).Y.slope.has
  rw [hb] at h₁ h₂ h₃
  have hh := checked i j
  simp only [check,decide_eq_true_eq] at hh
  obtain ⟨hf,hc,hu,hs,ht⟩ := hh
  have h₄ : (1000000000:ℝ) ≤ scale*score (p.map Entry.val) :=
    (Int.cast_le.mpr hf).trans h₁.1
  have h₅ : (0:ℝ) < scale*(sample (p.map Entry.val)).Y.finish :=
    lt_of_lt_of_le (by exact_mod_cast hc) h₂.1
  have h₆ := h₂.2.trans (Int.cast_le.mpr hu)
  have h₇ := (Int.cast_le.mpr hs).trans h₃.1
  have h₈ := h₃.2.trans (Int.cast_le.mpr ht)
  norm_num [scale] at h₄ h₅ h₆ h₇ h₈
  exact ⟨by linarith only [h₄],by linarith only [h₅],by linarith only [h₆],
    abs_le.mpr ⟨by linarith only [h₇],by linarith only [h₈]⟩⟩

end Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
