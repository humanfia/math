-- Adapted from o046 x0136:371041e, Clifford__stripDescent/Euler.lean
import Submission.Obl.Clifford__trialGrowth.Join
import Submission.Obl.Clifford__trialRealBound.Weight

/-! # Differentiating a row by a weighted packed sum

For s=(2+X+X⁻¹)/4 the Euler derivative X d/dX is (X−X⁻¹)/4
times d/ds. Clear all denominators and apply this at the integer
radix, with the rows first centered at power m.
-/
open Finset
set_option autoImplicit false
open Submission.Obl.Clifford__trialGrowth
namespace Submission.Obl.Clifford__trialRealBound.Euler
open Series Pack Weight

def linear (f : ℕ → ℤ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | i, a::l => f i*a + linear f (i+1) l

def coord (m : ℕ) (l : List ℤ) (i : ℕ) := l[Nat.dist i m]?.getD 0

variable {m i n b a : ℕ} {l : List ℤ}

theorem linear_sum (f : ℕ → ℤ) (i : ℕ) (l : List ℤ) (hn : l.length ≤ n) :
    ∑ j ∈ range n, f (i+j) * l[j]?.getD 0 = linear f i l := by
  induction n generalizing i l with
  | zero =>
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    simp [he,linear]
  | succ n ih =>
    cases l with
    | nil => simp [linear]
    | cons x l =>
      rw [sum_range_succ',linear]
      simp only [List.length_cons,Nat.add_le_add_iff_right] at hn
      rw [add_comm (f i*x),← ih (i+1) l hn]
      simp only [List.getElem?_cons_succ,add_zero,List.getElem?_cons_zero,Option.getD_some]
      exact congrArg (fun z => z + f i*x) (sum_congr rfl fun j _ => by
        rw [show i+(j+1) = i+1+j by omega])

theorem centered (f : ℕ → ℤ) (hl : l.length ≤ m+1) (hn : 2*m < n) :
    ∑ i ∈ range n, f i * coord m l i =
      f m*l.headD 0 + linear (fun j => f (m+(j+1))+f (m-(j+1))) 0 l.tail := by
  have hw : ∑ i ∈ range n, f i * coord m l i =
      ∑ i ∈ range (m+(m+1)), f i * coord m l i := by
    symm
    refine sum_subset (range_mono (by omega)) (fun i _ hi => ?_)
    rw [mem_range] at hi
    simp [coord,Nat.dist_eq_sub_of_le_right (show m ≤ i by omega),
      List.getElem?_eq_none (by omega : l.length ≤ i-m)]
  rw [hw,sum_range_add,← sum_range_reflect _ m,sum_range_succ',
    ← linear_sum (n := m) _ _ _ (by simp;omega)]
  cases l with
  | nil => simp [coord]
  | cons a l =>
    simp only [coord,add_zero,Nat.dist_self,List.headD_cons,List.tail_cons,
      List.getElem?_cons_zero,Option.getD_some,zero_add]
    rw [add_left_comm,add_comm _ (f m*a),add_left_comm,←sum_add_distrib]
    congr 1
    refine sum_congr rfl (fun j hj => ?_)
    rw [mem_range] at hj
    rw [Nat.dist_eq_sub_of_le (by omega : m-1-j ≤ m),
      Nat.dist_eq_sub_of_le_right (by omega : m ≤ m+(j+1)),
      show m-(m-1-j) = j+1 by omega, show m+(j+1)-m = j+1 by omega,
      show m-1-j = m-(j+1) by omega, List.getElem?_cons_succ]
    ring

theorem outer_as_linear (m : ℕ) (X : ℤ) (i : ℕ) (l : List ℤ) :
    outer m X i l = linear (fun j => X^(m+(j+1))+X^(m-(j+1))) i l := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => rw [linear,outer,ih]

theorem place_value (b : ℕ) (hl : l.length ≤ m+1) (hn : 2*m < n) :
    value b n (coord m l) = place b m l := by
  unfold value
  simp_rw [mul_comm (coord m l _)]
  rw [centered _ hl hn,place_eq,sym,outer_as_linear]


theorem linear_step (f : ℕ → ℤ) (i : ℕ) (l : List ℤ) :
    linear f i l = f i * l.headD 0 + linear f (i+1) l.tail := by
  cases l <;> simp [linear]

theorem linear_back (f : ℕ → ℤ) (i : ℕ) (l : List ℤ) :
    linear f i (back i l) =
      linear (fun j => f j*(4*((j:ℤ)+1))) i l + linear f i (back i l).tail.tail := by
  induction l generalizing i with
  | nil => simp [back,linear]
  | cons a l ih =>
    rw [back,linear,ih,linear,List.tail_cons,linear_step f i (back _ _).tail]
    rw [zsmul_eq_mul,Int.cast_id]
    ring

def terms (m : ℕ) (X : ℤ) (i : ℕ) := X^(m+i+2)-X^(m-i)

theorem linear_tail (m : ℕ) (X : ℤ) (i : ℕ) (l : List ℤ)
    (hl : i+1+l.length ≤ m) :
    linear (terms m X) (i+2) l - linear (terms m X) i l =
      (X^2-1)*outer m X (i+1) l := by
  induction l generalizing i with
  | nil => simp [linear,outer]
  | cons a l ih =>
    rw [List.length_cons] at hl
    rw [linear,linear,outer,add_sub_add_comm,
      show i+2+1=i+1+2 from rfl,ih (i+1) (by omega),mul_add]
    congr 1
    unfold terms
    rw [show m+i+2 = m+(i+1+1) by omega,show m-i=m-(i+1+1)+2 by omega,
      show m-(i+2)=m-(i+1+1) from rfl,show m+(i+2)+2=m+(i+1+1)+2 from rfl,
      pow_add X _ 2, pow_add X (m-(i+1+1))]
    ring

theorem linear_diff (m : ℕ) (X : ℤ) (l : List ℤ) (hl : l.length ≤ m+1) :
    linear (terms m X) 0 l - linear (terms m X) 0 l.tail.tail =
      (X^2-1)*sym m X l := by
  match l with
  | [] => simp [linear,sym,outer]
  | [a] =>
    simp only [sym,linear,List.tail_cons,List.headD_cons,outer,add_zero,terms,
      Nat.sub_zero, List.tail_nil,sub_zero,pow_add]
    ring
  | a::c::l =>
    simp only [List.length_cons] at hl
    rw [linear,linear,List.tail_cons,List.tail_cons,add_sub_assoc,add_sub_assoc,
      linear_tail m X 0 l (by omega),sym,List.headD_cons,List.tail_cons,outer]
    have hm : X^(m+1) = X^(m-1)*X^2 := by rw [←pow_add]; congr 1; omega
    simp only [terms,Nat.add_zero,Nat.sub_zero,zero_add]
    rw [pow_add X m 2,pow_add X (m+1) 2,hm]
    ring


theorem moment_tail (X : ℤ) (hl : i+l.length ≤ m) :
    4*X*linear (fun j =>
      ((↑(m+(j+1)):ℤ)-m)*X^(m+(j+1))+((↑(m-(j+1)):ℤ)-m)*X^(m-(j+1))) i l =
    linear (fun j => terms m X j * (4*((j:ℤ)+1))) i l := by
  induction l generalizing i with
  | nil => simp [linear]
  | cons a l ih =>
    rw [List.length_cons] at hl
    rw [linear,linear,mul_add,ih (by omega)]
    congr 1
    rw [Nat.cast_sub (by omega : i+1 ≤ m)]
    unfold terms
    push_cast
    rw [show m+i+2=m+(i+1)+1 from rfl,pow_succ X (m+(i+1)),
      show m-i=m-(i+1)+1 by omega,pow_succ X (m-(i+1))]
    ring

theorem euler (b : ℕ) (hl : l.length ≤ m+1) (hn : 2*m < n) :
    (((2:ℤ)^b)^2 - 1)*place b m (diff l) =
    4*2^b*(value b n (fun i => (i:ℤ)*coord m l i) - m*place b m l) := by
  let X := (2:ℤ)^b
  have hu : value b n (fun i => (i:ℤ)*coord m l i) - m*place b m l =
      ∑ i ∈ range n, (((i:ℤ)-m)*X^i) * coord m l i := by
    rw [←place_value b hl hn, value,value,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold X; ring
  rw [hu,centered _ hl hn,sub_self,zero_mul,zero_mul,zero_add,place_eq,
    ← linear_diff _ _ _ (by rw [length_diff];omega),diff,linear_back,add_sub_cancel_right]
  exact (moment_tail X (by simp;omega)).symm

def different (b k m : ℕ) (z : ℤ) :=
  4 * (bit (b+2) : ℤ) * (weight b k 1 z - (m:ℤ)*z) /
    ((bit (b+2):ℤ)^2-1)

theorem different_eq {k : ℕ} (hn : 2*m < 2^k) (hl : l.length ≤ m+1)
    (hb : ∀ a ∈ l, |a| < (2:ℤ)^(b+1)) :
    different b k m (place (b+2) m l) = place (b+2) m (diff l) := by
  have hw := weight_eq (b := b) (a := coord m l) (r := 1) zero_lt_one k (by
    intro i _
    unfold coord
    generalize he : l[Nat.dist i m]? = u
    cases u with
    | none => simp
    | some a =>
      obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp he
      exact hb _ (List.getElem_mem h))
  simp only [one_mul,Nat.div_one,place_value _ hl hn] at hw
  have h : ((2:ℤ)^(b+2))^2 - 1 ≠ 0 := by
    apply ne_of_gt
    exact sub_pos.mpr (one_lt_pow₀ (one_lt_pow₀ (by decide) (by omega)) (by decide))
  rw [different,hw,bit_eq,Nat.cast_pow,Nat.cast_ofNat,←euler _ hl hn,
    Int.mul_ediv_cancel_left _ h]

end Submission.Obl.Clifford__trialRealBound.Euler
