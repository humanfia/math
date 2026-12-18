-- Adapted from o046 x0120 14384ee, WeightBound/Transform.lean
import Submission.Obl.Clifford__trialWeight.WeightBound.Bezier

/-! ## Computing a complex triangle polynomial with nested binomial sums -/
open Finset
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialWeight.Bezier

section
variable {R : Type} [CommRing R]

def mix (a b : R) : ℕ → (ℕ → R) → R
  | 0, f => f 0
  | n+1, f => a * mix a b n (fun i => f (i+1)) + b * mix a b n f

theorem mix_lin (a b u v : R) (n : ℕ) (f g : ℕ → R) :
    mix a b n (fun i => u * f i + v * g i) = u * mix a b n f + v * mix a b n g := by
  induction n generalizing f g with
  | zero => simp [mix]
  | succ n ih =>
    simp only [mix]
    rw [ih (fun i => f (i+1)) (fun i => g (i+1)),ih f g]
    ring

theorem mix_sum (a b : R) (n : ℕ) (f : ℕ → R) :
    mix a b n f = ∑ i ∈ range (n+1), n.choose i * a^i * b^(n-i) * f i := by
  induction n generalizing f with
  | zero => simp [mix]
  | succ n ih =>
    rw [mix,ih,ih,mul_sum,mul_sum]
    let A (i : ℕ) := a * (n.choose i * a^i * b^(n-i) * f (i+1))
    let B (i : ℕ) := b * (n.choose i * a^i * b^(n-i) * f i)
    change ∑ i ∈ range (n+1), A i + ∑ i ∈ range (n+1), B i = _
    rw [show ∑ i ∈ range (n+1), B i = ∑ i ∈ range (n+1+1), B i by
      rw [sum_range_succ B (n+1)]
      simp [B],sum_range_succ' B,← add_assoc,← sum_add_distrib,sum_range_succ' _ (n+1)]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have hi : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      simp only [A,B,Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub,pow_succ]
      rcases hi.eq_or_lt with rfl|h
      · simp
        ring
      · rw [show n-i=n-(i+1)+1 by omega,pow_succ]
        ring
    · simp [B,pow_succ,mul_assoc,mul_left_comm,mul_comm]

end

def fast (a b : ℤ) (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  ((List.range (n+1)).map (fun i => (Nat.fast_choose n i : ℤ) * a^i * b^(n-i) * f i)).sum

theorem fast_eq (a b : ℤ) (n : ℕ) (f : ℕ → ℤ) : fast a b n f = mix a b n f := by
  rw [mix_sum,fast,Nat.choose_eq_fast_choose]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

/-- The variable x represents the angular Laurent monomial. The
radial monomial y has higher weight in the Kronecker substitution. -/
def number (x y : ℤ) (n : ℕ) (c : ℕ → ℕ → ℤ) : ℤ :=
  fast ((1+y)^2) (-4*x*(1-y)^2) n (fun k =>
    fast ((1+x)^2) (-(1-x)^2) k (c k))

def recurrence (a b h : ℤ) (c : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0,k,i => c k i
  | d+1,k,i => h * recurrence a b h c d k i + a * recurrence a b h c d (k+1) (i+1) +
      b * recurrence a b h c d (k+1) i

theorem nested (a b r t : ℤ) (c : ℕ → ℕ → ℤ) (n k i : ℕ) :
    recurrence (r*a) (r*b) t c n k i =
      mix r t n (fun j => mix a b j (fun l => c (k+j) (i+l))) := by
  induction n generalizing k i with
  | zero => simp [recurrence,mix]
  | succ n ih =>
    rw [recurrence,ih,ih,ih,mix]
    have e : (fun j => mix a b (j+1) (fun l => c (k+(j+1)) (i+l))) =
        (fun j => a * mix a b j (fun l => c (k+1+j) (i+1+l)) +
          b * mix a b j (fun l => c (k+1+j) (i+l))) := by
      funext j
      rw [mix]
      simp only [add_comm,add_left_comm]
    rw [e,mix_lin]
    ring

theorem number_eq (x y : ℤ) (n : ℕ) (c : ℕ → ℕ → ℤ) :
    number x y n c = recurrence ((1+y)^2*(1+x)^2) ((1+y)^2*(-(1-x)^2))
      (-4*x*(1-y)^2) c n 0 0 := by
  simp only [number,fast_eq,nested,zero_add]

end Submission.Obl.Clifford__trialWeight.Bezier
