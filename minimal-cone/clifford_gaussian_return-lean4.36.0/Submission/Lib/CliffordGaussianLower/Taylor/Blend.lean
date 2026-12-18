import Submission.Lib.CliffordGaussianLower.Taylor.Domain

/-! # Linear combinations with a single rescaling

A batch holds an integer linear combination of biased coefficient vectors.
The weights approximate real scalars in units of 2⁻⁵⁰. We keep the full
precision until the final sum, and need no bit masks in the inner loop. -/

open Finset
open Submission.Lib.CliffordPacked
open Submission.Lib.CliffordPackedWindow
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGaussianLower.Taylor

structure Batch where
  data : ℕ
  count : ℕ
  err : ℕ

namespace Batch

def Has (a : Batch) (u : Point) (x : ℝ) : Prop :=
  ∃ p, (a.data:ℤ) = ↑a.count * ↑(bias grid.size) + Submission.Lib.CliffordPacked.code grid.size p ∧
    weight grid.size p ≤ a.count*W ∧
    |x*K*K-value grid u.x u.y p| ≤ a.err

def add (a b : Batch) : Batch :=
  ⟨a.data+b.data,a.count+b.count,a.err+b.err⟩
def zero : Batch := ⟨0,0,0⟩

def term (n : ℕ) (s : M) : Batch := ⟨s.data*n,n,s.err*n+s.top⟩
def scaled (d : ℕ) (i : ℤ) (s : M) : Batch :=
  term (i.natAbs*K/d) (if i < 0 then s.neg else s)

variable {a b : Batch} {u : Point} {x y : ℝ}

theorem zero_has (u : Point) : zero.Has u 0 := by
  refine ⟨fun _ => 0,?_⟩
  simp [zero,Submission.Lib.CliffordPacked.code,weight,value]

theorem Has.add (ha : a.Has u x) (hb : b.Has u y) : (a.add b).Has u (x+y) := by
  obtain ⟨p,hp,hp',he⟩ := ha
  obtain ⟨q,hq,hq',hf⟩ := hb
  refine ⟨fun i => p i+q i,?_,?_,?_⟩
  · simp only [Batch.add,Nat.cast_add,hp,hq,Submission.Lib.CliffordPacked.code,add_mul,sum_add_distrib]
    ring
  · simp only [Batch.add,add_mul]
    refine le_trans ?_ (add_le_add hp' hq')
    delta weight
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => Int.natAbs_add_le _ _
  · simp only [Batch.add,Nat.cast_add,value,Int.cast_add,add_mul,sum_add_distrib]
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add he hf))
    delta value
    apply congrArg (abs : ℝ → ℝ)
    ring

theorem term_has {n : ℕ} {s : M} (hs : s.Has u x) (hn : |y*K - n| ≤ 1) :
    (term n s).Has u (x*y) := by
  have hu := hs.abs
  rw [← abs_of_pos Model.K_pos,← abs_mul] at hu
  obtain ⟨p,hp,_,hw,he⟩ := hs
  refine ⟨fun i => p i*n,?_,?_,?_⟩
  · have hq : Submission.Lib.CliffordPacked.code grid.size (fun i => p i * ↑n) = Submission.Lib.CliffordPacked.code grid.size p * ↑n := by
      delta Submission.Lib.CliffordPacked.code
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    simp only [term,Nat.cast_mul,hp.eq,hq]
    ring
  · simp only [term,weight,Int.natAbs_mul,Int.natAbs_natCast,← sum_mul]
    rw [mul_comm n W]
    exact Nat.mul_le_mul_right n hw
  · have hq : value grid u.x u.y (fun i => p i * ↑n) = value grid u.x u.y p * ↑n := by
      delta value
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by rw [Int.cast_mul,Int.cast_natCast]; ring
    rw [hq]
    have h₁ := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) n)
    have h₂ := mul_le_mul_of_nonneg_right hn (abs_nonneg (x*K))
    rw [one_mul,← abs_mul] at h₂
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),← abs_mul] at h₁
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h₁
    simp only [term,Nat.cast_add,Nat.cast_mul]
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add h₁ (h₂.trans hu)))
    apply congrArg (abs : ℝ → ℝ)
    ring

theorem scaled_has {d : ℕ} (hd : 0 < d) (i : ℤ) {s : M} (hs : s.Has u x) :
    (scaled d i s).Has u (x * ((i:ℝ)/d)) := by
  have hk (n : ℕ) : |(n:ℝ)/d*K - ↑(n*K/d:ℕ)| ≤ 1 := by
    have he : (↑(n*K/d:ℕ) : ℝ) * d ≤ (n:ℝ)*K ∧ (n:ℝ)*K ≤ ((↑(n*K/d:ℕ) : ℝ)+1)*d := by
      exact ⟨by exact_mod_cast Nat.div_mul_le_self (n*K) d,
        by exact_mod_cast (Nat.lt_mul_div_succ (n*K) hd).le.trans_eq (mul_comm _ _)⟩
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    apply abs_le.mpr
    rw [div_mul_eq_mul_div]
    exact ⟨by linarith only [(le_div_iff₀ hd').mpr he.1],
      by linarith only [(div_le_iff₀ hd').mpr he.2]⟩
  delta scaled
  split
  next h =>
    have hz : (i.natAbs:ℝ) = -(i:ℝ) := by rw [Nat.cast_natAbs,abs_of_neg h,Int.cast_neg]
    simpa only [hz,neg_div,neg_mul_neg] using term_has hs.neg (hk i.natAbs)
  next h =>
    have hz : (i.natAbs:ℝ) = (i:ℝ) := by rw [Nat.cast_natAbs,abs_of_nonneg (le_of_not_gt h)]
    simpa only [hz] using term_has hs (hk i.natAbs)

def reduce (a : Batch) : M :=
  let n := grid.size
  if a.count*W < C then
    let p := a.data + bias n - a.count*bias n
    let q := trim grid.keep n p
    Model.fit grid q ((a.err+(mag n p-K*mag n q))/K+1)
  else Model.atom grid 0 0 ((a.err+a.count*W)/K+1)

theorem Has.reduce (ha : a.Has u x) : a.reduce.Has u x := by
  obtain ⟨p,he,hw,herr⟩ := ha
  dsimp only [Batch.reduce]
  split
  next h =>
    have hp : Fits grid.size (a.data+bias grid.size-a.count*bias grid.size) p := by
      apply Fits.sub _ (hw.trans_lt h)
      rw [Nat.cast_add,he,Nat.cast_mul]
      ring
    have hq := hp.trim_eq grid.keep
    apply Model.fit_has hq
    · intro i _ hn
      by_contra h'
      exact hn (by simp [cut,h'])
    · rw [hp.mag_eq,hq.mag_eq]
      apply le_of_mul_le_mul_right _ Model.K_pos
      apply le_trans _ (Model.round_up _)
      rw [← abs_of_pos Model.K_pos,← abs_mul,abs_of_pos Model.K_pos,Nat.cast_add]
      refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans
        (add_le_add herr (cut_error grid u p)))
      apply congrArg (abs : ℝ → ℝ)
      ring
  next h =>
    apply Model.atom_has
    rw [Nat.cast_zero,sub_zero,sub_zero]
    apply le_of_mul_le_mul_right _ Model.K_pos
    apply le_trans _ (Model.round_up _)
    rw [← abs_of_pos Model.K_pos,← abs_mul,abs_of_pos Model.K_pos,Nat.cast_add]
    simpa only [sub_add_cancel] using (abs_add_le _ _).trans
      (add_le_add herr ((value_bound _ u p).trans (Nat.cast_le.mpr hw)))

end Batch
end Submission.Lib.CliffordGaussianLower.Taylor
