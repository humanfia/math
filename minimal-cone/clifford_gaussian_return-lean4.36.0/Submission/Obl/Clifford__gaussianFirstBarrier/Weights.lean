import Submission.Obl.Clifford__trialGrowth.Arrays

/-! # Radial weights for the short Chebyshev table

Multiplying the series by a power of s damps the contribution from near
the tip before summing absolute values to bound it near the opposite edge.
The lists use the paired coefficients of the two Laurent frequencies. -/
open Submission.Obl.Clifford__trialGrowth.Series
open Submission.Lib.CliffordAngular.Spectral (cheb cheb_bound cheb_smooth)
open Set
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Weights

def blend (p : ℤ) : List ℤ → List ℤ
  | [] => [p]
  | c :: l => (p+2*c+l.headD 0) :: blend c l

def shift (l : List ℤ) := blend (l.tail.headD 0) l

def cast (l : List ℤ) := l.map (Int.castRingHom ℝ)

theorem recurrence (k : ℕ) (x : ℝ) : cheb (k+2) x =
    2*x*cheb (k+1) x - cheb k x := by
  simp only [cheb,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
    Polynomial.Chebyshev.T_add_two,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_ofNat]

theorem unroll (k : ℕ) (p : ℤ) (l : List ℤ) (s : ℝ) :
    rest k (cast (blend p l)) s = 4*s*rest k (cast l) s +
      2*cheb (k+1) (2*s-1)*p - 2*cheb k (2*s-1)*(l.headD 0:ℤ) := by
  induction l generalizing p k with
  | nil => simp [blend,cast,rest]
  | cons c l ih =>
    rw [blend]
    change 2 * cheb (k+1) (2*s-1) * ((p+2*c+l.headD 0 : ℤ):ℝ) +
      rest (k+1) (cast (blend c l)) s =
      4*s*(2*cheb (k+1) (2*s-1)*c + rest (k+1) (cast l) s) +
      2*cheb (k+1) (2*s-1)*p-2*cheb k (2*s-1)*c
    rw [ih,show k+1+1=k+2 from rfl,recurrence]
    push_cast
    ring

theorem move (l : List ℤ) (s : ℝ) :
    run (cast (shift l)) s = 4*s*run (cast l) s := by
  cases l with
  | nil => simp [shift,blend,cast,run,rest]
  | cons c l =>
    change ((l.headD 0+2*c+l.headD 0 : ℤ):ℝ) + rest 0 (cast (blend c l)) s =
      4*s*(c+rest 0 (cast l) s)
    rw [unroll]
    simp [cheb]
    ring

def cost (l : List ℤ) := (l.headD 0).natAbs + 2*(l.tail.map Int.natAbs).sum

def charge (n : ℕ) (l : List ℤ) := cost ((shift^[n]) l)

def correct (l : List ℤ) (c : ℤ) := (l.headD 0 + c) :: l.tail

def total (l : List ℤ) := l.headD 0 + 2*l.tail.sum

variable {s x : ℝ}

theorem cheb_le (hs : s ∈ Icc (0:ℝ) 1) (i : ℕ) :
    |cheb i (2*s-1)| ≤ 1 := by
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,mul_zero,pow_zero] using
    cheb_bound i 0 (show |2*s-1| ≤ 1 by rw [abs_le]; constructor <;> linarith [hs.1,hs.2])

theorem tail (hs : s ∈ Icc (0:ℝ) 1) (k : ℕ) (l : List ℤ) :
    |rest k (cast l) s| ≤ 2*((l.map Int.natAbs).sum : ℝ) := by
  induction l generalizing k with
  | nil => simp [cast,rest]
  | cons c l ih =>
    change |2*cheb (k+1) (2*s-1)*c + rest (k+1) (cast l) s| ≤ _
    refine (abs_add_le ..).trans ((add_le_add (show _ ≤ 2*|(c:ℝ)| from ?_) (ih (k+1))).trans_eq ?_)
    · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
        (by norm_num : (0:ℝ) ≤ 2) (cheb_le hs _)) (abs_nonneg (c:ℝ))
    · simp [mul_add]

theorem amount (hs : s ∈ Icc (0:ℝ) 1) (l : List ℤ) :
    |run (cast l) s| ≤ cost l := by
  have hh := tail hs 0 l.tail
  have ht : (cast l).headD 0 = (l.headD 0:ℤ) := by cases l <;> simp [cast]
  rw [run,ht,show (cast l).tail = cast l.tail from List.map_tail.symm]
  apply (abs_add_le ..).trans
  simpa [cost] using add_le_add (le_refl |((l.headD 0:ℤ):ℝ)|) hh

theorem powers (n : ℕ) (l : List ℤ) (s : ℝ) :
    run (cast ((shift^[n]) l)) s = (4*s)^n * run (cast l) s := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',move,ih,pow_succ',← mul_assoc (4*s) ((4*s)^n)]

theorem weight (hs : s ∈ Icc (0:ℝ) 1) (n : ℕ) (l : List ℤ) :
    (4*s)^n * |run (cast l) s| ≤ charge n l := by
  have hh := amount hs ((shift^[n]) l)
  rwa [powers,abs_mul,abs_of_nonneg (pow_nonneg (mul_nonneg
    (by norm_num : (0:ℝ) ≤ 4) hs.1) _)] at hh

theorem correct_run (l : List ℤ) (c : ℤ) (s : ℝ) :
    run (cast (correct l c)) s = run (cast l) s + c := by
  cases l <;> simp [run,correct,cast] <;> ring

theorem cast_run (i : ℕ) (l : List ℤ) (s : ℝ) :
    run (cast (repeatDiff i l)) s = scalar i l s := by
  have hh := map_repeat (Int.castRingHom ℝ).toAddMonoidHom i l
  exact congrArg (fun t => run t s) hh

theorem corrected (hs : s ∈ Icc (0:ℝ) 1) (n i : ℕ) (l : List ℤ) (c : ℤ) :
    (4*s)^n * |scalar i l s + c| ≤ charge n (correct (repeatDiff i l) c) := by
  have hh := weight hs n (correct (repeatDiff i l) c)
  rwa [correct_run,cast_run] at hh

theorem tail_one (k : ℕ) (l : List ℤ) :
    rest k (cast l) 1 = 2 * (l.sum:ℝ) := by
  induction l generalizing k with
  | nil => simp [cast,rest]
  | cons c l ih =>
    change 2*cheb (k+1) (2*1-1)*c + rest (k+1) (cast l) 1 = _
    rw [ih,cheb,show (2:ℝ)*1-1=1 by ring,Polynomial.Chebyshev.T_eval_one]
    simp [mul_add]

theorem run_one (l : List ℤ) : run (cast l) 1 = total l := by
  cases l with
  | nil => simp [run,cast,rest,total]
  | cons c l =>
    change (c:ℝ)+rest 0 (cast l) 1 = _
    rw [tail_one]
    simp [total]

def restCharge (n i : ℕ) : Rows → ℕ
  | [] => 0
  | l::L => 2*charge n (repeatDiff i l) + restCharge n i L

def angularCharge (n k : ℕ) : Rows → ℕ
  | [] => 0
  | l::L => 4*(k+1)^2*charge n l + angularCharge n (k+1) L

def atRow (s : ℝ) (i : ℕ) (l : List ℤ) := scalar i l s

theorem row_bound (hs : s ∈ Icc (0:ℝ) 1) (n i : ℕ) (l : List ℤ) :
    (4*s)^n * |atRow s i l| ≤ charge n (repeatDiff i l) := by
  rw [atRow,← cast_run]
  exact weight hs n _

theorem rest_bound (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    (n i k : ℕ) (L : Rows) :
    (4*s)^n * |rest k (L.map (atRow s i)) x| ≤ restCharge n i L := by
  induction L generalizing k with
  | nil => simp [restCharge,rest]
  | cons l L ih =>
    rw [restCharge,List.map_cons,rest]
    push_cast
    have hq : 0 ≤ (4*s)^n := pow_nonneg (mul_nonneg (by norm_num) hs.1) n
    apply (mul_le_mul_of_nonneg_left (abs_add_le ..) hq).trans
    rw [mul_add,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply add_le_add _ (ih (k+1))
    linarith only [row_bound hs n i l,
      mul_le_of_le_one_right (mul_nonneg hq (abs_nonneg (atRow s i l))) (cheb_le hx (k+1))]

theorem harmonic (hx : x ∈ Icc (0:ℝ) 1) (k : ℕ) (a : ℝ) :
    |aux k x * (4*((k:ℝ)+1)*a)| ≤ 4*((k:ℝ)+1)^2*|a| := by
  have hd := ((cheb_smooth (k+1)).differentiable (by simp) (2*x-1)).hasDerivAt
  have hn :=
    (((hd.comp x (((hasDerivAt_id' x).const_mul 2).sub_const 1)).const_mul 2).mul_const a)
  have he := (term_deriv k a x).unique hn
  have hb := cheb_bound (k+1) 1 (show |2*x-1| ≤ 1 by
    rw [abs_le]; constructor <;> linarith [hx.1,hx.2])
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_one,Real.norm_eq_abs,
    Nat.cast_add,Nat.cast_one,mul_one] at hb
  rw [he,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  simp only [abs_mul,mul_one,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hb]

theorem angular_bound (hs : s ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    (n k : ℕ) (L : Rows) :
    ∃ D : ℝ, HasDerivAt (rest k (L.map (atRow s 0))) D x ∧
      (4*s)^n * |D| ≤ angularCharge n k L := by
  induction L generalizing k with
  | nil => exact ⟨0,hasDerivAt_const _ _,by simp [angularCharge]⟩
  | cons l L ih =>
    obtain ⟨D,hd,hb⟩ := ih (k+1)
    refine ⟨_,(term_deriv k (atRow s 0 l) x).fun_add hd,?_⟩
    rw [angularCharge]
    push_cast
    have hq : 0 ≤ (4*s)^n := pow_nonneg (mul_nonneg (by norm_num) hs.1) n
    apply (mul_le_mul_of_nonneg_left (abs_add_le ..) hq).trans
    rw [mul_add]
    apply add_le_add _ hb
    apply (mul_le_mul_of_nonneg_left (harmonic hx k _) hq).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (row_bound hs n 0 l) (by positivity)

end Submission.Obl.Clifford__gaussianFirstBarrier.Weights
