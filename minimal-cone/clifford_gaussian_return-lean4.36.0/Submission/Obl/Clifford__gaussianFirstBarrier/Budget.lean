import Submission.Obl.Clifford__gaussianFirstBarrier.Balance

/-! ## Outward rounding for positive bounds on the diagonal test -/
set_option autoImplicit false
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open Angle (Step)
open scoped Angle.Step

structure N where
  val : ℕ
  deriving Repr

namespace N

def scale := 10^24
def dec (m n : ℕ) : N := ⟨m*10^(24-n)⟩
scoped instance (n : ℕ) : OfNat N n := ⟨⟨n*scale⟩⟩
scoped instance : Add N := ⟨fun a b => ⟨a.val+b.val⟩⟩
scoped instance : Neg N := ⟨id⟩
scoped instance : Sub N := ⟨fun a b => a+b⟩
scoped instance : Mul N := ⟨fun a b => ⟨a.val*b.val/scale+1⟩⟩
scoped instance : Div N := ⟨fun a b => ⟨a.val*scale/b.val+1⟩⟩

def floor (a b : N) : N := ⟨a.val*b.val/scale⟩
def diff (a b : N) : N := ⟨a.val-b.val⟩
def smaller (a b : N) : N := ⟨min a.val b.val⟩

noncomputable def real (a : N) := (a.val:ℝ)/scale

theorem pos : (0:ℝ) < scale := by norm_num [scale]

variable {a b : N} {x y : ℝ}

theorem nn (a : N) : 0 ≤ a.real := by unfold real; positivity

theorem mono (h : a.val ≤ b.val) : a.real ≤ b.real :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) pos.le
theorem strict (h : a.val < b.val) : a.real < b.real :=
  (div_lt_div_iff_of_pos_right pos).mpr (Nat.cast_lt.mpr h)

theorem num (n : ℕ) : (OfNat.ofNat n : N).real = (n:ℝ) := by
  change ((↑(n*scale) : ℝ) / scale) = _
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ pos.ne']

theorem real_add (a b : N) : (a+b).real = a.real+b.real := by
  change ((↑(a.val+b.val):ℝ) / scale) = _
  rw [Nat.cast_add,add_div]; rfl

theorem rounding (n m : ℕ) (h : 0 < m) :
    (n:ℝ) ≤ (↑(n/m+1:ℕ):ℝ)*m := by
  exact_mod_cast ((Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self (n/m))).le

theorem real_mul (a b : N) : a.real*b.real ≤ (a*b).real := by
  unfold real
  rw [div_mul_div_comm,div_mul_eq_div_div,div_le_div_iff_of_pos_right pos,div_le_iff₀ pos]
  have h := rounding (a.val*b.val) scale (by decide)
  rw [Nat.cast_mul] at h
  exact h

theorem real_div (a b : N) (hb : 0 < b.real) :
    a.real/b.real ≤ (a/b).real := by
  have hv : 0 < (b.val:ℝ) :=
    (div_pos_iff_of_pos_right pos).mp hb
  unfold real
  rw [div_div_div_cancel_right₀ pos.ne',div_le_div_iff₀ hv pos]
  have h := rounding (a.val*scale) b.val (by exact_mod_cast hv)
  rw [Nat.cast_mul] at h
  exact h

theorem real_floor (a b : N) : (a.floor b).real ≤ a.real*b.real := by
  have h : (↑(a.val*b.val/scale:ℕ):ℝ)*scale ≤ (a.val:ℝ)*b.val := by
    exact_mod_cast Nat.div_mul_le_self (a.val*b.val) scale
  unfold real
  rw [div_mul_div_comm,div_mul_eq_div_div,div_le_div_iff_of_pos_right pos,
    le_div_iff₀ pos]
  exact h

theorem real_diff (h : b.real ≤ a.real) : (a.diff b).real = a.real - b.real := by
  have h' : b.val ≤ a.val := Nat.cast_le (α := ℝ) |>.mp
    ((div_le_div_iff_of_pos_right pos).mp h)
  unfold real diff
  rw [Nat.cast_sub h',sub_div]

theorem real_smaller (a b : N) : (a.smaller b).real = min a.real b.real := by
  rcases le_total a.val b.val with h|h
  · rw [min_eq_left (mono h),smaller,min_eq_left h]
  · rw [min_eq_right (mono h),smaller,min_eq_right h]

def Has (a : N) (x : ℝ) := |x| ≤ a.real

theorem Has.bound (h : a.Has x) : |x| ≤ a.real := h
theorem Has.upper (h : a.Has x) : x ≤ a.real := (le_abs_self _).trans h
theorem Has.add (h : a.Has x) (j : b.Has y) : (a+b).Has (x+y) := by
  rw [Has,real_add]
  exact (abs_add_le ..).trans (add_le_add h j)
theorem Has.neg (h : a.Has x) : (-a).Has (-x) := by
  change |-x| ≤ a.real
  rw [abs_neg]
  exact h
theorem Has.sub (h : a.Has x) (j : b.Has y) : (a-b).Has (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add j.neg
theorem Has.mul (h : a.Has x) (j : b.Has y) : (a*b).Has (x*y) := by
  rw [Has,abs_mul]
  exact (mul_le_mul h j (abs_nonneg _) (nn _)).trans (real_mul ..)
theorem Has.div (h : a.Has x) (j : b.real ≤ y) (hb : 0 < b.real) : (a/b).Has (x/y) := by
  rw [Has,abs_div,abs_of_pos (hb.trans_le j)]
  exact (div_le_div₀ (nn _) h.bound hb j).trans (real_div _ _ hb)
theorem numeral (n : ℕ) : (OfNat.ofNat n : N).Has (n:ℝ) := by
  rw [Has,num,abs_of_nonneg (by positivity)]

end N
end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
