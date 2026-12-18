import Submission.Obl.Clifford__gaussianFirstBarrier.Cells

/-! ## Cover the continuous parameter range by the validated intervals -/
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Angle
open Arithmetic Set Intervals
open scoped Step

variable {z b B α : ℝ}

theorem angular_cover (hz : z ∈ Icc (0:ℝ) 1) : ∃ i ≤ 14, (cell i).Has z := by
  have h (n : ℕ) (hn : n ≤ 15) (hu : scale*z ≤ (mark n:ℝ)) :
      ∃ i ≤ 14, (cell i).Has z := by
    induction n with
    | zero =>
      refine ⟨0,by decide,?_,?_⟩
      · simpa [cell,mark,marks] using mul_nonneg pos.le hz.1
      · norm_num [cell,mark,marks] at hu ⊢
        linarith only [hu]
    | succ n ih =>
      rcases le_total (scale*z) (mark n:ℝ) with h|h
      · exact ih (by omega) h
      · refine ⟨n,by omega,?_⟩
        rw [cell,min_eq_right (by omega : n ≤ 14)]
        exact ⟨h,hu⟩
  exact h 15 (by decide) (by norm_num [scale,mark,marks]; linarith [hz.2])

theorem cover (hz : z ∈ Icc (0:ℝ) 1) (hB : B ∈ Icc (0:ℝ) 0.018) (ha : |α| ≤ 1.2/10^6) :
    ∃ i : Fin 17, (cell i).Has z ∧ (radii i).Has B ∧
      (slopeBox i).Has α ∧ (squared i).Has (10^16*α^2) := by
  have h₀ : (upto 18000000000).Has B := by
    norm_num [upto,Segment.Has,scale]
    constructor <;> linarith only [hB.1,hB.2]
  have h₁ : (sym 1200000).Has α := by
    norm_num [sym,Segment.Has,scale]
    constructor <;> linarith only [abs_le.mp ha]
  have h₂ : (upto 14400000000000000).Has (10^16*α^2) := by
    norm_num [upto,Segment.Has,scale]
    constructor <;> linarith only [sq_nonneg α,sq_le_sq.mpr (ha.trans (le_abs_self _))]
  obtain ⟨i,hi,hh⟩ := angular_cover hz
  rcases hi.eq_or_lt with rfl|hi
  · rcases le_total B 0.0003 with he|he
    · refine ⟨14,hh,?_,h₁,h₂⟩
      change (upto 300000000).Has _
      norm_num [upto,Segment.Has,scale]
      constructor <;> linarith only [hB.1,he]
    rcases le_total |α| (1.5/10^8) with hα|hα
    · refine ⟨15,hh,h₀,?_,h₂⟩
      change (sym 15000).Has _
      norm_num [sym,Segment.Has,scale]
      constructor <;> linarith only [abs_le.mp hα]
    refine ⟨16,hh,⟨?_,h₀.2⟩,h₁,⟨?_,h₂.2⟩⟩
    · norm_num [radii,scale]
      linarith only [he]
    · norm_num [squared,scale]
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1.5/10^8) hα 2,sq_abs α]
  · refine ⟨⟨i,by omega⟩,hh,?_⟩
    simp only [radii,slopeBox,squared,ite_eq_right (by omega : i ≠ 14),
      ite_eq_right (by omega : i ≠ 15),ite_eq_right (by omega : i ≠ 16)]
    exact ⟨h₀,h₁,h₂⟩

theorem height_mem {I : Segment} (hz : I.Has z)
    (hy : 0.93 ≤ b ∧ b ≤ 0.991+0.16*(1-z^2)) : (height I).Has b := by
  let L : Segment := ⟨930000000000,991000000000⟩
  let U := upto 160000000000
  have h₁ : L.Has 0.93 := by norm_num [L,Segment.Has,scale]
  have h₂ : L.Has 0.991 := by norm_num [L,Segment.Has,scale]
  have h₃ : U.Has 0 := by norm_num [U,upto,Segment.Has,scale]
  have h₄ : U.Has 0.16 := by norm_num [U,upto,Segment.Has,scale]
  have h := (Segment.exact_has 1).sub (hz.mul hz)
  norm_num only [Int.cast_one] at h
  refine ⟨(h₁.add (h₃.mul h)).1.trans ?_,le_trans ?_ (h₂.add (h₄.mul h)).2⟩
  · simpa using mul_le_mul_of_nonneg_left hy.1 pos.le
  · rw [← sq]
    exact mul_le_mul_of_nonneg_left hy.2 pos.le

structure Limits (x : Inputs ℝ) : Prop where
  radial : x.B ∈ Icc (0:ℝ) 0.018
  drift : x.D ∈ Icc (-2:ℝ) (-1.3)
  half : x.H ∈ Icc (-0.31:ℝ) 0
  angle : x.z ∈ Icc (0:ℝ) 1
  height : 0.93 ≤ x.b ∧ x.b ≤ 0.991 + 0.16*(1-x.z^2)
  a : |x.a| ≤ 0.5
  v : ∃ w ∈ Icc (-0.32:ℝ) (-0.04), x.v = x.z*w
  c : |x.c| ≤ 500
  d : |x.d| ≤ 40
  e : |x.e| ≤ 14
  az : |x.az| ≤ 20
  cz : |x.cz| ≤ 2500
  dz : |x.dz| ≤ 600
  ez : |x.ez| ≤ 400
  sign : |x.σ| ≤ 1
  price : x.k ∈ Icc (8*10^7:ℝ) (12*10^7)
  value : |x.w| ≤ 1/10^12
  diff : |x.α| ≤ 1.2/10^6
  beta : x.β ∈ Icc (2.8/10^8:ℝ) (1/10^6)
  slope : |x.w'| ≤ 1.2/10^6
  square : x.square = 10^16*x.α^2

def Inputs.map {R S : Type} (f : R → S) (x : Inputs R) : Inputs S :=
  ⟨f x.B,f x.D,f x.H,f x.z,f x.b,f x.a,f x.v,
    f x.c,f x.d,f x.e,f x.az,f x.cz,f x.dz,f x.ez,
    f x.σ,f x.k,f x.w,f x.α,f x.β,f x.w',f x.square⟩

theorem range (x : Inputs ℝ) (h : Limits x) :
    ∃ (i : Fin 17) (p : Inputs Entry), p.map Entry.box = values i ∧ p.map Entry.val = x := by
  obtain ⟨i,hz,hB,ha,hq⟩ := cover h.angle h.radial h.diff
  rw [← h.square] at hq
  have hv : ((cell i)*(⟨-320000000000,-40000000000⟩ : Segment)).Has x.v := by
    obtain ⟨w,hw,he⟩ := h.v
    rw [he]
    apply hz.mul
    norm_num [Segment.Has,scale]
    constructor <;> linarith only [hw.1,hw.2]
  refine ⟨i,⟨⟨(values i).B,x.B,hB⟩,⟨(values i).D,x.D,?_⟩,
    ⟨(values i).H,x.H,?_⟩,⟨(values i).z,x.z,hz⟩,
    ⟨(values i).b,x.b,height_mem hz h.height⟩,⟨(values i).a,x.a,?_⟩,
    ⟨(values i).v,x.v,hv⟩,⟨(values i).c,x.c,?_⟩,
    ⟨(values i).d,x.d,?_⟩,⟨(values i).e,x.e,?_⟩,
    ⟨(values i).az,x.az,?_⟩,⟨(values i).cz,x.cz,?_⟩,
    ⟨(values i).dz,x.dz,?_⟩,⟨(values i).ez,x.ez,?_⟩,
    ⟨(values i).σ,x.σ,?_⟩,⟨(values i).k,x.k,?_⟩,
    ⟨(values i).w,x.w,?_⟩,⟨(values i).α,x.α,ha⟩,
    ⟨(values i).β,x.β,?_⟩,⟨(values i).w',x.w',?_⟩,
    ⟨(values i).square,x.square,hq⟩⟩,rfl,rfl⟩
  all_goals norm_num [values,sym,Segment.Has,scale]
  all_goals constructor
  all_goals linarith only [h.drift.1,h.drift.2,h.half.1,h.half.2,abs_le.mp h.a,
    abs_le.mp h.c,abs_le.mp h.d,abs_le.mp h.e,abs_le.mp h.az,abs_le.mp h.cz,
    abs_le.mp h.dz,abs_le.mp h.ez,abs_le.mp h.sign,h.price.1,h.price.2,
    abs_le.mp h.value,h.beta.1,h.beta.2,abs_le.mp h.slope]

structure Positive (x : Inputs ℝ) : Prop where
  margin : 1/10^6 ≤ score x
  positive : 0 < (samples x).C.finish
  upper : (samples x).C.finish ≤ 40
  speed : |(samples x).C.slope| ≤ 10^6

set_option maxHeartbeats 1200000 in
theorem certify {x : Inputs ℝ} (h : Limits x) : Positive x := by
  obtain ⟨i,p,hb,rfl⟩ := range x h
  have h₁ : (score (p.map Entry.box)).Has (score (p.map Entry.val)) := (score p).has
  have h₂ : (samples (p.map Entry.box)).C.finish.Has (samples (p.map Entry.val)).C.finish :=
    (samples p).C.finish.has
  have h₃ : (samples (p.map Entry.box)).C.slope.Has (samples (p.map Entry.val)).C.slope :=
    (samples p).C.slope.has
  rw [hb] at h₁ h₂ h₃
  have hh := checked i
  simp only [check,decide_eq_true_eq] at hh
  obtain ⟨hf,hc,hu,hs,ht⟩ := hh
  have h₄ : (1000000:ℝ) ≤ scale*score (p.map Entry.val) :=
    (Int.cast_le.mpr hf).trans h₁.1
  have h₅ : (0:ℝ) < scale*(samples (p.map Entry.val)).C.finish :=
    lt_of_lt_of_le (by exact_mod_cast hc) h₂.1
  have h₆ := h₂.2.trans (Int.cast_le.mpr hu)
  have h₇ := (Int.cast_le.mpr hs).trans h₃.1
  have h₈ := h₃.2.trans (Int.cast_le.mpr ht)
  norm_num [scale] at h₄ h₅ h₆ h₇ h₈
  exact ⟨by linarith only [h₄],by linarith only [h₅],by linarith only [h₆],
    abs_le.mpr ⟨by linarith only [h₇],by linarith only [h₈]⟩⟩

end Submission.Obl.Clifford__gaussianFirstBarrier.Angle
