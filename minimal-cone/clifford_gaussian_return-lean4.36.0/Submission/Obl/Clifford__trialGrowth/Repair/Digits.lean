import Submission.Obl.Clifford__trialGrowth.Basis

/-! ## Packing in a tree of binary shifts

A full row has over a million bits. Adjacent coefficients are paired at
each stage so that intermediate integers remain small until the very end.
-/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.Digits
open Series

def join (b : ℕ) : List ℤ → List ℤ
  | x::y::l => (x + slide b y) :: join b l
  | l => l

def horner (X : ℤ) : List ℤ → ℤ
  | [] => 0
  | x::l => x + X*horner X l

def blocks : ℕ → ℕ → List ℤ → ℤ
  | 0,b,l => horner ((2:ℤ)^b) l
  | t+1,b,l => blocks t (b+b) (join b l)

theorem join_eq (b : ℕ) (l : List ℤ) :
    horner (2^(b+b)) (join b l) = horner (2^b) l := by
  induction l using List.twoStepInduction with
  | nil => rfl
  | singleton => simp [join,horner]
  | cons_cons x y l ih _ =>
    rw [join,horner,ih,horner,horner,slide_eq,pow_add]
    ring

theorem blocks_eq (t b : ℕ) (l : List ℤ) :
    blocks t b l = horner (2^b) l := by
  induction t generalizing b l with
  | zero => rfl
  | succ t ih => rw [blocks,ih,join_eq]

theorem horner_push (X : ℤ) (l : List ℤ) (a : ℤ) :
    horner X (l ++ [a]) = horner X l + X^l.length*a := by
  induction l with
  | nil => simp [horner]
  | cons x l ih =>
    rw [List.cons_append,horner,ih,horner,List.length_cons,pow_succ]
    ring

theorem pair (X : ℤ) (m i : ℕ) (l : List ℤ) (h : i + l.length ≤ m) :
    outer m X i l = X^(m+(i+1))*horner X l +
      X^(m-(i+l.length))*horner X l.reverse := by
  induction l generalizing i with
  | nil => simp [outer,horner]
  | cons x l ih =>
    rw [List.length_cons] at h
    rw [outer,ih _ (by omega),horner,List.reverse_cons,horner_push,
      List.length_reverse,List.length_cons,show i+1+l.length=i+(l.length+1) by omega,
      show m+(i+1+1) = m+(i+1)+1 by omega,pow_succ X (m+(i+1)),
      show m-(i+1) = m-(i+(l.length+1)) + l.length by omega,pow_add X _ l.length]
    ring

def fast (b m : ℕ) (l : List ℤ) : ℤ :=
  if l.tail.length ≤ m then
    slide (b*m) (blocks 8 b l) +
      slide (b*(m-l.tail.length)) (blocks 8 b l.tail.reverse)
  else place b m l

theorem fast_eq (b m : ℕ) (l : List ℤ) : fast b m l = place b m l := by
  unfold fast
  split
  next h =>
    simp only [slide_eq,blocks_eq,pow_mul,place_eq,sym,pair _ _ _ _ (by simpa using h :
      0 + l.tail.length ≤ m),zero_add]
    cases l with
    | nil => simp [horner]
    | cons a l => simp only [List.tail_cons,List.headD_cons,horner,pow_succ]; ring
  next => rfl

end Submission.Obl.Clifford__trialGrowth.Repair.Digits
