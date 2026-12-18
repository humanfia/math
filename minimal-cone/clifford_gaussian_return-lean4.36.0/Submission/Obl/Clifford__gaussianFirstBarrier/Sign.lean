import Submission.Obl.Clifford__gaussianFirstBarrier.Check

/-! # Real-variable interpretation of the sign certificate -/
open Set
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Arithmetic
open scoped Enclosure Delta

variable {z B D H w b a c d e t u : ℝ}

theorem coverage (hz : z ∈ Icc (0:ℝ) 1) :
    ∃ i : Fin 16, (coord i).Has z := by
  have h (n : ℕ) (hn : scale*z < (cut n:ℝ)*7812500000) : ∃ i < n, (coord i).Has z := by
    induction n with
    | zero =>
      exfalso
      simp only [cut,Nat.cast_zero,zero_mul] at hn
      exact hn.not_ge (mul_nonneg pos.le hz.1)
    | succ n ih =>
      rcases lt_or_ge (scale*z) ((cut n:ℝ)*7812500000) with h|h
      · obtain ⟨i,hi,h'⟩ := ih h
        exact ⟨i,by omega,h'⟩
      · refine ⟨n,by omega,?_⟩
        norm_num [Segment.Has,coord] at *
        exact ⟨h,hn.le⟩
  rcases hz.2.eq_or_lt with h₁|h₁
  · subst z
    exact ⟨15,by norm_num [coord,Segment.Has,scale,cut]⟩
  obtain ⟨i,hi,h'⟩ := h 16 (by norm_num [cut,scale]; linarith)
  exact ⟨⟨i,hi⟩,h'⟩

theorem height_has {I : Segment} (hz : I.Has z)
    (hb : 96/100 ≤ b) (hb' : b ≤ 979/1000 + 14/100*(1-z*z)) :
    (height I).Has b := by
  let L : Segment := ⟨960000000000,979000000000⟩
  let R : Segment := ⟨0,140000000000⟩
  have hl₁ : L.Has (96/100) := by norm_num [L,Segment.Has,scale]
  have hl₂ : L.Has (979/1000) := by norm_num [L,Segment.Has,scale]
  have hr₁ : R.Has 0 := by norm_num [R,Segment.Has,scale]
  have hr₂ : R.Has (14/100) := by norm_num [R,Segment.Has,scale]
  have h₀ := (Segment.exact_has 1).sub (hz.mul hz)
  norm_num only [Int.cast_one] at h₀
  have hw := (hl₁.add (hr₁.mul h₀)).1
  rw [zero_mul,add_zero] at hw
  exact ⟨hw.trans (mul_le_mul_of_nonneg_left hb pos.le),
    (mul_le_mul_of_nonneg_left hb' pos.le).trans (hl₂.add (hr₂.mul h₀)).2⟩

structure Bounds (B D H z w b a c d e t u : ℝ) : Prop where
  radius : B ∈ Icc 0 (16/10000)
  drift : D ∈ Icc (-2) (-183/100)
  half : H ∈ Icc (-1/10) 0
  ang : z ∈ Icc 0 1
  slope : w ∈ Icc (-35/100) (-5/100)
  amplitude : b ∈ Icc (96/100) (979/1000 + 14/100*(1-z*z))
  first : |a| ≤ 4/10
  second : |c| ≤ 350
  mixed : |d| ≤ 40
  angular : |e| ≤ 14
  step : |t| ≤ 1/10^6
  rate : u ∈ Icc (-11/1000) (-1/100)

def input {I : Segment} {x : ℝ} (t : ℝ) (h : I.Has x) : Enclosure t :=
  ⟨.const I,x,x,Delta.fixed h t⟩

def moved (h : |t| ≤ 1/10^6) : Enclosure t :=
  ⟨⟨⟨-1000000,1000000⟩,.exactInt 1⟩,0,t,by
    refine ⟨?_,?_,1,?_,by ring⟩
    · norm_num [Segment.Has,scale]
    · norm_num [Segment.Has,scale]
      constructor <;> linarith only [abs_le.mp h]
    · simpa using Segment.exact_has 1⟩

theorem variation (h : Bounds B D H z w b a c d e t u) :
    t^2 ≤ t * (poly B D H z w (b+t) (a+220*t) (z*w+u*t) (c+48400*t)
      (d+440*u*t) e - poly B D H z w b a (z*w) c d e) := by
  obtain ⟨i,hi⟩ := coverage h.ang
  have hB : (⟨0,1600000000⟩ : Segment).Has B := by
    norm_num [Segment.Has,scale]
    constructor <;> linarith only [h.radius.1,h.radius.2]
  have hD : (⟨-2000000000000,-1830000000000⟩ : Segment).Has D := by
    norm_num [Segment.Has,scale]
    constructor <;> linarith only [h.drift.1,h.drift.2]
  have hH : (⟨-100000000000,0⟩ : Segment).Has H := by
    norm_num [Segment.Has,scale]
    constructor <;> linarith only [h.half.1,h.half.2]
  have hw : (⟨-350000000000,-50000000000⟩ : Segment).Has w := by
    norm_num [Segment.Has,scale]
    constructor <;> linarith only [h.slope.1,h.slope.2]
  have hb := height_has hi h.amplitude.1 h.amplitude.2
  have ha : (⟨-400000000000,400000000000⟩ : Segment).Has a := by
    norm_num [Segment.Has,scale]
    constructor <;> linarith only [abs_le.mp h.first]
  have hc : (⟨-350000000000000,350000000000000⟩ : Segment).Has c := by
    norm_num [Segment.Has,scale]
    constructor <;> linarith only [abs_le.mp h.second]
  have hd : (⟨-40000000000000,40000000000000⟩ : Segment).Has d := by
    norm_num [Segment.Has,scale]
    constructor <;> linarith only [abs_le.mp h.mixed]
  have he : (⟨-14000000000000,14000000000000⟩ : Segment).Has e := by
    norm_num [Segment.Has,scale]
    constructor <;> linarith only [abs_le.mp h.angular]
  have hu : (⟨-11000000000,-10000000000⟩ : Segment).Has u := by
    norm_num [Segment.Has,scale]
    constructor <;> linarith only [h.rate.1,h.rate.2]
  let p : Inputs (Enclosure t) :=
    ⟨input _ hB,input _ hD,input _ hH,input _ hi,input _ hw,input _ hb,
      input _ ha,input _ hc,input _ hd,input _ he,moved h.step,input _ hu⟩
  have hp : (value (cells i)).Has t
      (poly B D H z w (b+0) (a+220*0) (z*w+u*0) (c+48400*0) (d+440*u*0) e)
      (poly B D H z w (b+t) (a+220*t) (z*w+u*t) (c+48400*t) (d+440*u*t) e) :=
    (value p).valid
  simpa only [mul_zero,add_zero] using hp.minimum (certified i)

end Submission.Obl.Clifford__gaussianFirstBarrier.Arithmetic
