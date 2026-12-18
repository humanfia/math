import Submission.Obl.Clifford__gaussianFirstBarrier.Difference

/-! ## Angular differentiation of a finite difference

In a pair of curves f,g the four slots represent f, σ(g-f), f' and
σ(g'-f')-kσ(g-f), at zero. We use σ² = 1. The last slot records the
cancellation from stationarity of the angular derivative test.
-/
set_option autoImplicit false
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Angle
open Arithmetic

structure Step {R : Type} (σ k : R) where
  start : R
  gap : R
  rate : R
  cost : R

namespace Step
section
variable {R : Type} {σ k : R}

def finish [Add R] [Mul R] (p : Step σ k) := p.start + σ*p.gap

def slope [Add R] [Mul R] (p : Step σ k) := p.rate + σ*(p.cost+k*p.gap)

def fixed [OfNat R 0] (a : R) : Step σ k := ⟨a,0,0,0⟩

scoped instance [OfNat R 0] (n : ℕ) [OfNat R n] : OfNat (Step σ k) n :=
  ⟨fixed (OfNat.ofNat n)⟩

scoped instance [Add R] : Add (Step σ k) := ⟨fun p q =>
  ⟨p.start+q.start,p.gap+q.gap,p.rate+q.rate,p.cost+q.cost⟩⟩
scoped instance [Neg R] : Neg (Step σ k) := ⟨fun p =>
  ⟨-p.start,-p.gap,-p.rate,-p.cost⟩⟩
scoped instance [Add R] [Neg R] : Sub (Step σ k) := ⟨fun p q => p + -q⟩
scoped instance [Add R] [Mul R] : Mul (Step σ k) := ⟨fun p q =>
  ⟨p.start*q.start,p.start*q.gap+p.gap*q.finish,p.start*q.rate+p.rate*q.start,
    p.finish*q.cost+p.cost*q.finish+p.gap*q.rate+p.rate*q.gap+σ*k*p.gap*q.gap⟩⟩
end

variable {σ k : ℝ} {p q : Step σ k} {f g u v : ℝ → ℝ}

structure Tracks (p : Step σ k) (f g : ℝ → ℝ) : Prop where
  first : f 0 = p.start
  last : g 0 = p.finish
  df : HasDerivAt f p.rate 0
  dg : HasDerivAt g p.slope 0

theorem tracks_fixed (a : ℝ) :
    Tracks (fixed a : Step σ k) (fun _ => a) (fun _ => a) := by
  refine ⟨rfl,by simp [fixed,finish],hasDerivAt_const _ _,?_⟩
  simpa [fixed,slope] using (hasDerivAt_const (0:ℝ) a)

theorem Tracks.add (h : p.Tracks f g) (l : q.Tracks u v) :
    (p+q).Tracks (fun t => f t + u t) (fun t => g t + v t) := by
  have ha : (p+q).finish = p.finish+q.finish := by
    change p.start+q.start+σ*(p.gap+q.gap) = _
    unfold finish; ring
  have hb : (p+q).slope = p.slope+q.slope := by
    change p.rate+q.rate+σ*(p.cost+q.cost+k*(p.gap+q.gap)) = _
    unfold slope; ring
  exact ⟨congrArg₂ (· + ·) h.first l.first,(congrArg₂ (· + ·) h.last l.last).trans ha.symm,
    h.df.fun_add l.df,(h.dg.fun_add l.dg).congr_deriv hb.symm⟩

theorem Tracks.neg (h : p.Tracks f g) :
    (-p).Tracks (fun t => -f t) (fun t => -g t) := by
  have ha : (-p).finish = -p.finish := by
    change -p.start+σ*(-p.gap) = _
    unfold finish; ring
  have hb : (-p).slope = -p.slope := by
    change -p.rate+σ*(-p.cost+k*(-p.gap)) = _
    unfold slope; ring
  exact ⟨congrArg Neg.neg h.first,(congrArg Neg.neg h.last).trans ha.symm,
    h.df.neg,h.dg.neg.congr_deriv hb.symm⟩

theorem Tracks.sub (h : p.Tracks f g) (l : q.Tracks u v) :
    (p-q).Tracks (fun t => f t - u t) (fun t => g t - v t) := by
  simp only [sub_eq_add_neg]
  exact h.add l.neg

theorem Tracks.mul (h : p.Tracks f g) (l : q.Tracks u v) :
    (p*q).Tracks (fun t => f t * u t) (fun t => g t * v t) := by
  have ha : (p*q).finish = p.finish*q.finish := by
    change p.start*q.start+σ*(p.start*q.gap+p.gap*q.finish) = _
    unfold finish; ring
  have hb : (p*q).slope = p.slope*q.finish+p.finish*q.slope := by
    change p.start*q.rate+p.rate*q.start + σ*((p.finish*q.cost+p.cost*q.finish+
      p.gap*q.rate+p.rate*q.gap+σ*k*p.gap*q.gap)+k*(p.start*q.gap+p.gap*q.finish)) = _
    unfold finish slope; ring
  refine ⟨congrArg₂ (· * ·) h.first l.first,(congrArg₂ (· * ·) h.last l.last).trans ha.symm,
    (h.df.fun_mul l.df).congr_deriv ?_,(h.dg.fun_mul l.dg).congr_deriv ?_⟩
  · rw [l.first,h.first,add_comm]; rfl
  · rw [l.last,h.last,hb]

end Step

/-- Interpreting a polynomial on these objects proves the chain rule for both paths. -/
structure Motion (σ k : ℝ) where
  data : Step σ k
  left : ℝ → ℝ
  right : ℝ → ℝ
  sound : data.Tracks left right

namespace Motion
open scoped Step
variable {σ k : ℝ}

def constant (x : ℝ) : Motion σ k :=
  ⟨_,_,_,Step.tracks_fixed x⟩

noncomputable scoped instance (n : ℕ) : OfNat (Motion σ k) n := ⟨constant n⟩
noncomputable scoped instance : Add (Motion σ k) := ⟨fun p q => ⟨_,_,_,p.sound.add q.sound⟩⟩
noncomputable scoped instance : Neg (Motion σ k) := ⟨fun p => ⟨_,_,_,p.sound.neg⟩⟩
noncomputable scoped instance : Sub (Motion σ k) := ⟨fun p q => ⟨_,_,_,p.sound.sub q.sound⟩⟩
noncomputable scoped instance : Mul (Motion σ k) := ⟨fun p q => ⟨_,_,_,p.sound.mul q.sound⟩⟩

def ofData (p : Step σ k) : Motion σ k :=
  ⟨p,fun t => p.start+t*p.rate,fun t => p.finish+t*p.slope,by
    refine ⟨by simp,by simp,?_,?_⟩
    · simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const p.rate).const_add p.start
    · simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const p.slope).const_add p.finish⟩

end Motion

namespace Intervals
scoped instance (n : ℕ) : OfNat Segment n := ⟨Segment.exactInt n⟩
scoped instance : Add Segment := ⟨Segment.add⟩
scoped instance : Neg Segment := ⟨Segment.neg⟩
scoped instance : Sub Segment := ⟨Segment.sub⟩
scoped instance : Mul Segment := ⟨Segment.mul⟩

structure Entry where
  box : Segment
  val : ℝ
  has : box.Has val

noncomputable scoped instance (n : ℕ) : OfNat Entry n :=
  ⟨⟨Segment.exactInt n,n,by simpa using Segment.exact_has (n:ℤ)⟩⟩
noncomputable scoped instance : Add Entry := ⟨fun p q => ⟨_,_,p.has.add q.has⟩⟩
noncomputable scoped instance : Neg Entry := ⟨fun p => ⟨_,_,p.has.neg⟩⟩
noncomputable scoped instance : Sub Entry := ⟨fun p q => ⟨_,_,p.has.sub q.has⟩⟩
noncomputable scoped instance : Mul Entry := ⟨fun p q => ⟨_,_,p.has.mul q.has⟩⟩
end Intervals

end Submission.Obl.Clifford__gaussianFirstBarrier.Angle
