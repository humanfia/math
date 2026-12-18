import Submission.Lib.CliffordAngular.Cheb

/-! # Chebyshev differentiation by sums on coefficient lists

On [0,1] use the expansion c₀ + 2 Σ_{j>0} cⱼ Tⱼ(2t-1).
Thus both Laurent coefficients of frequencies ±j are cⱼ. Computing
the derivative takes only a backward sum on each parity.
-/

open Polynomial.Chebyshev Submission.Lib.CliffordAngular.Spectral
open scoped ContDiff
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Series

section
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

def back (i : ℕ) : List M → List M
  | [] => []
  | a :: l =>
    let r := back (i+1) l
    ((4*((i:ℤ)+1)) • a + r.tail.headD 0) :: r

def diff (l : List M) := back 0 l.tail

theorem length_back (i : ℕ) (l : List M) : (back i l).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => simp only [back,List.length_cons,ih]

theorem length_diff (l : List M) : (diff l).length = l.length-1 := by
  rw [diff,length_back,List.length_tail]

theorem head_map (f : M →+ N) (l : List M) :
    (l.map f).headD 0 = f (l.headD 0) := by
  cases l <;> simp

theorem map_back (f : M →+ N) (i : ℕ) (l : List M) :
    (back i l).map f = back i (l.map f) := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    simp only [back,List.map_cons,map_add,map_zsmul,← head_map,List.map_tail,ih]

theorem map_diff (f : M →+ N) (l : List M) : (diff l).map f = diff (l.map f) := by
  rw [diff,diff,map_back,List.map_tail]

end

noncomputable section

def rest (i : ℕ) : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: l, t => 2 * cheb (i+1) (2*t-1) * a + rest (i+1) l t

def run (l : List ℝ) (t : ℝ) := l.headD 0 + rest 0 l.tail t

theorem smooth_rest (i : ℕ) (l : List ℝ) : ContDiff ℝ ∞ (rest i l) := by
  induction l generalizing i with
  | nil => exact contDiff_const
  | cons a l ih =>
    have h : ContDiff ℝ ∞ (fun t : ℝ => 2*t-1) := by fun_prop
    exact ((contDiff_const.mul ((cheb_smooth _).comp h)).mul contDiff_const).add (ih _)

theorem smooth (l : List ℝ) : ContDiff ℝ ∞ (run l) :=
  contDiff_const.add (smooth_rest _ _)

def aux (i : ℕ) (t : ℝ) := (U ℝ i).eval (2*t-1)

theorem step (i : ℕ) (t : ℝ) :
    aux (i+2) t = aux i t + 2 * cheb (i+2) (2*t-1) := by
  have h : U ℝ ((i:ℤ)+2) = U ℝ i + 2*T ℝ ((i:ℤ)+2) := by
    have e := U_eq_X_mul_U_add_T ℝ ((i:ℤ)+1)
    rw [show (i:ℤ)+1+1 = i+2 by ring] at e
    linear_combination 2*e - U_add_two ℝ (i:ℤ)
  delta aux cheb
  push_cast
  rw [h,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat]

theorem term_deriv (i : ℕ) (a t : ℝ) :
    HasDerivAt (fun s => 2*cheb (i+1) (2*s-1)*a)
      (aux i t * (4*((i:ℝ)+1)*a)) t := by
  have hh := ((hasDerivAt_id' t).const_mul (2:ℝ)).sub_const 1
  have h := ((T ℝ ((i:ℤ)+1)).hasDerivAt (2*t-1)).comp t (h := fun s : ℝ => 2*s-1) hh
  rw [T_derivative_eq_U,Polynomial.eval_mul,Polynomial.eval_intCast,
    add_sub_cancel_right,Int.cast_add,Int.cast_natCast,Int.cast_one] at h
  delta cheb aux
  rw [Nat.cast_add,Nat.cast_one]
  rw [show (U ℝ i).eval (2*t-1) * (4*((i:ℝ)+1)*a) =
    2*(((i:ℝ)+1)*(U ℝ i).eval (2*t-1)*(2*1))*a by ring]
  exact (h.const_mul 2).mul_const a

theorem rest_head (i : ℕ) (l : List ℝ) (t : ℝ) :
    rest i l t = 2 * cheb (i+1) (2*t-1) * l.headD 0 + rest (i+1) l.tail t := by
  cases l <;> simp [rest]

theorem rest_deriv (i : ℕ) (l : List ℝ) (t : ℝ) :
    let d := back i l
    HasDerivAt (rest i l)
      (aux i t * d.headD 0 + aux (i+1) t * d.tail.headD 0 +
        rest (i+1) d.tail.tail t) t := by
  induction l generalizing i with
  | nil =>
    simpa [back,rest] using hasDerivAt_const t (0:ℝ)
  | cons a l ih =>
    have h := (term_deriv i a t).fun_add (ih (i+1))
    dsimp only
    convert h using 1
    · rfl
    simp only [back,List.tail_cons,List.headD_cons,zsmul_eq_mul,Int.cast_mul,
      Int.cast_ofNat,Int.cast_add,Int.cast_natCast,Int.cast_one]
    rw [rest_head (i+1) (back (i+1) l).tail,show i+1+1=i+2 by omega,step]
    ring

theorem derivative (l : List ℝ) (t : ℝ) :
    HasDerivAt (run l) (run (diff l) t) t := by
  have h := (rest_deriv 0 l.tail t).const_add (l.headD 0)
  convert h using 1
  · rfl
  unfold run diff
  rw [rest_head 0]
  delta cheb
  simp [aux,Polynomial.eval_mul,Polynomial.eval_ofNat]
  ring

end
end Submission.Obl.Clifford__trialGrowth.Series

