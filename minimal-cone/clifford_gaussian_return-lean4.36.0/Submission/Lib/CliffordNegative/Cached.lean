import Submission.Lib.CliffordNegative.Angles

/-! # Grouping the checks of the negative trial plane by radial intervals -/

open Submission.Lib.CliffordRanges
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordNegative

def cache (t : Box) (i : ℕ) : Jet :=
  let x := radial t
  let y := angleTable i
  let u := t.mul (Box.one.sub (t.mul t))
  ⟨(sumBox 12 fun j => (x j).1.mul (y j).1).spread 10000000000,
    (u.mul (sumBox 12 fun j => (x j).2.mul (y j).1)).spread 100000000000,
    (sumBox 12 fun j => (x j).1.mul (y j).2).spread 100000000000⟩

def cachedCell (t : Box) (i : ℕ) :=
  let d := node 72 (i+1)-node 72 i
  (matrix (Z i) (cache t i)).mul (frac d d (72^3))

def cachedStep (i : ℕ) : Q :=
  let t := argBox i (i+1) 96
  let r := frac i (i+1) 96
  let w := (tail 96 i).sub (tail 96 (i+1))
  (pull (total (cachedCell t) 72) r).mul w

attribute [local irreducible] total enclose angular sumBox matrix

theorem total_congr {n : ℕ} {f g : ℕ → Q} (h : ∀ i < n, f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rw [total,total]
  | succ n ih => rw [total,total,ih fun i hi => h i (by omega), h _ (by omega : n < n+1)]

theorem cached_eq (i : ℕ) : cachedStep i = step 96 72 i := by
  have he (t : Box) : total (cachedCell t) 72 = total (cell 72 t) 72 := by
    refine total_congr (fun j hj => ?_)
    have h : cache t j = enclose t (Z j) := by
      delta cache
      rw [table j hj]
      delta enclose tabulate
      rfl
    delta cachedCell
    rw [h]
    rfl
  delta cachedStep step
  dsimp only
  rw [he]

structure Cap where
  h : ℤ
  l : ℤ
  u : ℤ
  m : ℤ

def Cap.valid (p : Cap) (q : Q) : Bool :=
  (q.h.p + q.h.e : ℤ) ≤ q.h.n + p.h && (q.g.p : ℤ) ≥ q.g.n + q.g.e + p.l &&
  (q.g.p + q.g.e : ℤ) ≤ q.g.n + p.u && (q.m.p + q.m.e : ℤ) ≤ q.m.n + p.m

def group (start count : ℕ) := total (fun i => cachedStep (start+i)) count

end Submission.Lib.CliffordNegative

namespace Submission.Lib.CliffordNegative

def Cap.add (p q : Cap) : Cap := ⟨p.h+q.h, p.l+q.l, p.u+q.u, p.m+q.m⟩

theorem add_valid {p q : Cap} {a b : Q} (ha : p.valid a) (hb : q.valid b) :
    (p.add q).valid (a.add b) := by
  simp only [Cap.valid,Bool.and_eq_true,decide_eq_true_eq, Q.add,Box.add,Cap.add,
    Nat.cast_add] at ha hb ⊢
  omega

theorem Q.add_assoc (a b c : Q) : (a.add b).add c = a.add (b.add c) := by
  simp only [Q.add,Box.add,Nat.add_assoc]

def Recorded (i : ℕ) (p : Cap) : Prop := p.valid (total cachedStep i) = true

theorem init : Recorded 0 ⟨0,0,0,0⟩ := by rw [Recorded]; decide +kernel

theorem advance {i : ℕ} {p q : Cap} (h : Recorded i p) (h' : q.valid (group i 2)) :
    Recorded (i+2) (p.add q) := by
  have hx : total cachedStep (i+2) = (total cachedStep i).add (group i 2) := by
    simp only [group,total,Nat.add_zero]
    rw [Q.add_assoc]
    congr 2
    simp [Q.add,Box.add,Box.zero]
  rw [Recorded,hx]
  exact add_valid h h'

end Submission.Lib.CliffordNegative
