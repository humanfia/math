import Submission.Lib.CliffordLaurent

/-! ## Explicit stability estimate for the square numerator

Evaluate the same formula on two inputs. Carry a common upper
bound for their absolute values and an upper bound on the change,
in units of the error in the Laurent coefficients.
-/
open Set Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordLaurent.Candidate (polynomial)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Repair
open Submission.Lib.CliffordLaurent.Compute (scaled)

structure Cost where
  size : ℕ
  change : ℕ

namespace Cost
scoped instance : Add Cost := ⟨fun a b => ⟨a.size+b.size,a.change+b.change⟩⟩
scoped instance : Sub Cost := ⟨fun a b => a + b⟩
scoped instance : Mul Cost := ⟨fun a b =>
  ⟨a.size*b.size,a.size*b.change+a.change*b.size⟩⟩
scoped instance : SMul ℤ Cost := ⟨fun i a => (⟨i.natAbs,0⟩ : Cost) * a⟩
end Cost
open Cost

structure Close (ε : ℝ) (c : Cost) (x y : ℝ) : Prop where
  left : |x| ≤ c.size
  right : |y| ≤ c.size
  dist : |x-y| ≤ c.change * ε

namespace Close
variable {ε x y s t : ℝ} {a b : Cost}

theorem fixed {n : ℕ} (h : |x| ≤ n) : Close ε ⟨n,0⟩ x x :=
  ⟨h,h,by simp⟩

theorem add (h : Close ε a x y) (k : Close ε b s t) :
    Close ε (a+b) (x+s) (y+t) := by
  refine ⟨(abs_add_le x s).trans ((add_le_add h.left k.left).trans ?_),
    (abs_add_le y t).trans ((add_le_add h.right k.right).trans ?_),?_⟩
  · exact (Nat.cast_add _ _).symm.le
  · exact (Nat.cast_add _ _).symm.le
  rw [add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add h.dist k.dist).trans ?_)
  rw [← add_mul,← Nat.cast_add]
  exact le_rfl

theorem sub (h : Close ε a x y) (k : Close ε b s t) :
    Close ε (a-b) (x-s) (y-t) := by
  refine ⟨(abs_sub x s).trans ((add_le_add h.left k.left).trans ?_),
    (abs_sub y t).trans ((add_le_add h.right k.right).trans ?_),?_⟩
  · exact (Nat.cast_add _ _).symm.le
  · exact (Nat.cast_add _ _).symm.le
  rw [show x-s-(y-t) = (x-y)-(s-t) by ring]
  refine (abs_sub _ _).trans ((add_le_add h.dist k.dist).trans ?_)
  rw [← add_mul,← Nat.cast_add]
  exact le_rfl

theorem mul (h : Close ε a x y) (k : Close ε b s t) :
    Close ε (a*b) (x*s) (y*t) := by
  constructor
  · rw [abs_mul]
    exact (mul_le_mul h.left k.left (abs_nonneg _) (by positivity)).trans (Nat.cast_mul _ _).symm.le
  · rw [abs_mul]
    exact (mul_le_mul h.right k.right (abs_nonneg _) (by positivity)).trans (Nat.cast_mul _ _).symm.le
  rw [show x*s-y*t = x*(s-t)+(x-y)*t by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul h.left k.dist (abs_nonneg _) (by positivity))
    (mul_le_mul h.dist k.right (abs_nonneg _) ((abs_nonneg _).trans h.dist))).trans ?_
  change _ ≤ ((↑(a.size*b.change+a.change*b.size : ℕ)) : ℝ)*ε
  push_cast
  exact le_of_eq (by ring)

theorem times (i : ℤ) (h : Close ε a x y) : Close ε (i • a) (i • x) (i • y) := by
  simp only [zsmul_eq_mul]
  exact (fixed (n := i.natAbs) (by simp : |(i:ℝ)| ≤ (i.natAbs:ℝ))).mul h

end Close

structure Test (ε : ℝ) where
  cost : Cost
  x : ℝ
  y : ℝ
  valid : Close ε cost x y

namespace Test
variable {ε : ℝ}
scoped instance : Add (Test ε) := ⟨fun a b => ⟨_,_,_,a.valid.add b.valid⟩⟩
scoped instance : Sub (Test ε) := ⟨fun a b => ⟨_,_,_,a.valid.sub b.valid⟩⟩
scoped instance : Mul (Test ε) := ⟨fun a b => ⟨_,_,_,a.valid.mul b.valid⟩⟩
scoped instance : SMul ℤ (Test ε) := ⟨fun i a => ⟨_,_,_,a.valid.times i⟩⟩

theorem sound (o c d s x U r t rr xx rx : Test ε) :
    Close ε (scaled o.cost c.cost d.cost s.cost x.cost U.cost r.cost t.cost rr.cost xx.cost rx.cost)
      (scaled o.x c.x d.x s.x x.x U.x r.x t.x rr.x xx.x rx.x)
      (scaled o.y c.y d.y s.y x.y U.y r.y t.y rr.y xx.y rx.y) :=
  (scaled o c d s x U r t rr xx rx).valid
end Test

def growth : ℕ := 180000

structure Tolerated (ε : ℝ) (J K : Jet) : Prop where
  y : Close ε ⟨10,1⟩ J.y K.y
  a : Close ε ⟨12,growth⟩ J.a K.a
  b : Close ε ⟨2,growth⟩ J.b K.b
  c : Close ε ⟨245,growth^2⟩ J.c K.c
  e : Close ε ⟨4,growth^2⟩ J.e K.e
  d : Close ε ⟨6,growth^2⟩ (J.d/2) (K.d/2)

def total : Cost :=
  scaled ⟨1,0⟩ ⟨1,0⟩ ⟨2,0⟩ ⟨1,0⟩ ⟨1,0⟩ ⟨10,1⟩ ⟨12,growth⟩ ⟨2,growth⟩
    ⟨245,growth^2⟩ ⟨4,growth^2⟩ ⟨6,growth^2⟩

theorem total_bound : total.change ≤ 2*10^22 := by decide +kernel

theorem stability {s x ε : ℝ} {J K : Jet} (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ ε) (h : Tolerated ε J K) :
    |polynomial s x J - polynomial s x K| ≤ 2*10^22*ε := by
  have hz : Close ε total (polynomial s x J) (polynomial s x K) :=
    Test.sound ⟨⟨1,0⟩,1,1,.fixed (by norm_num)⟩
      ⟨⟨1,0⟩,5/32,5/32,.fixed (by norm_num)⟩ ⟨⟨2,0⟩,3/2,3/2,.fixed (by norm_num)⟩
      ⟨⟨1,0⟩,s,s,.fixed (by rw [abs_of_nonneg hs.1,Nat.cast_one]; exact hs.2)⟩
      ⟨⟨1,0⟩,x,x,.fixed (by rw [abs_of_nonneg hx.1,Nat.cast_one]; exact hx.2)⟩
      ⟨_,_,_,h.y⟩ ⟨_,_,_,h.a⟩ ⟨_,_,_,h.b⟩ ⟨_,_,_,h.c⟩ ⟨_,_,_,h.e⟩ ⟨_,_,_,h.d⟩
  exact hz.dist.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast total_bound) he)

end Submission.Obl.Clifford__trialGrowth.Repair
