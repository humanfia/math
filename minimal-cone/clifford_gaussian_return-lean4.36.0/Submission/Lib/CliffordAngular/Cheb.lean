import Mathlib
import Submission.Lib.CliffordAngular.Tests

/-! # Coefficient bounds for the derivative estimates

Odd Chebyshev modes in height and unconstrained Chebyshev modes in
squared radius on a rectangle containing the larger section ball.
-/
open Filter Set CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordPolynomial
  Submission.Lib.CliffordCollocation Polynomial.Chebyshev
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordAngular.Spectral
open BlockGraph Mode Angular

def cheb (n : ℕ) (x : ℝ) := (T ℝ n).eval x

theorem smooth_eval (p : Polynomial ℝ) : ContDiff ℝ ∞ (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    fun_prop

theorem cheb_smooth (n : ℕ) : ContDiff ℝ ∞ (cheb n) := smooth_eval _

theorem cheb_odd (n : ℕ) (x : ℝ) : cheb (2*n+1) (-x) = -cheb (2*n+1) x := by
  unfold cheb
  rw [T_eval_neg]
  simp [Int.negOnePow_add,Int.negOnePow_two_mul]

theorem iter_eval (p : Polynomial ℝ) (j : ℕ) :
    iteratedDeriv j (fun x => p.eval x) = fun x =>
      (Polynomial.derivative^[j] p).eval x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    rw [Polynomial.deriv,Function.iterate_succ_apply']

theorem endpoint (n j : ℕ) :
    (Polynomial.derivative^[j] (T ℝ n)).eval 1 ≤ (n : ℝ)^(2*j) := by
  have hn (k : ℕ) : 0 ≤ (Polynomial.derivative^[k] (T ℝ n)).eval 1 :=
    (abs_nonneg _).trans (abs_iterate_derivative_T_real_le n k (x := 1) (by simp))
  induction j with
  | zero => simp
  | succ k ih =>
    have he := iterate_derivative_T_eval_one_recurrence (R := ℝ) n k
    push_cast at he
    rw [Nat.mul_succ,pow_add]
    nlinarith only [he, mul_nonneg (show (0 : ℝ) ≤ k by positivity) (hn (k+1)),
      mul_nonneg (sq_nonneg (k : ℝ)) (hn k),mul_le_mul_of_nonneg_right ih (sq_nonneg (n : ℝ))]

theorem cheb_bound (n j : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    ‖iteratedFDeriv ℝ j (cheb n) x‖ ≤ (n : ℝ)^(2*j) := by
  delta cheb
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iter_eval,Real.norm_eq_abs]
  exact (abs_iterate_derivative_T_real_le n j hx).trans (endpoint n j)

def outer := {x : X | dot x x ≤ 4}

theorem outer_compact : IsCompact outer := by
  refine (isCompact_closedBall (0 : X) 2).of_isClosed_subset
    (isClosed_le radius_smooth.continuous continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  have h := (Submission.Lib.CliffordJacobi.norm_sq_le x).trans (show dot x x ≤ 4 from hx)
  nlinarith

theorem derivative_bound {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ outer, ‖iteratedFDeriv ℝ j f x‖ ≤ B := by
  obtain ⟨D,hD⟩ := outer_compact.exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  exact ⟨max D 0,le_max_right _ _,fun x hx => (hD x hx).trans (le_max_left _ _)⟩

theorem comp_bound {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ x ∈ outer, |f x| ≤ 1) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (x : X), x ∈ outer →
      ‖iteratedFDeriv ℝ j (cheb n ∘ f) x‖ ≤ B * (1+n : ℝ)^(2*j) := by
  choose D hD hbd using derivative_bound hf
  let M := 1 + ∑ i ∈ Finset.range (j+1), D i
  have hm : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hD i)
  refine ⟨(j.factorial : ℝ) * M^j,by have := zero_le_one.trans hm; positivity,?_⟩
  intro n x hx
  rw [mul_right_comm]
  refine norm_iteratedFDeriv_comp_le (cheb_smooth n) hf (by simp) x ?_ ?_
  · intro i hi
    exact (cheb_bound n i (h x hx)).trans
      ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by omega)))
  · intro i hi hi'
    have hd : D i ≤ ∑ i ∈ Finset.range (j+1), D i :=
      Finset.single_le_sum (f := D) (fun k _ => hD k) (Finset.mem_range.mpr (by omega))
    exact (hbd i x hx).trans ((hd.trans (le_add_of_nonneg_left zero_le_one)).trans
      (le_self_pow₀ hm (by omega)))


abbrev Index := ℕ × ℕ

def weight (p : Index) := 1 + (p.1 : ℝ) + ((2*p.2+1 : ℕ) : ℝ)

def aCoord (x : X) := radius x / 2 - 1
def bCoord (x : X) := x 4 / 2

def mode (p : Index) (x : X) :=
  cheb p.1 (aCoord x) * cheb (2*p.2+1) (bCoord x)

theorem a_smooth : ContDiff ℝ ∞ aCoord :=
  (radius_smooth.div_const 2).sub contDiff_const
theorem b_smooth : ContDiff ℝ ∞ bCoord :=
  (contDiff_apply ℝ _ 4).div_const 2
theorem mode_smooth (p : Index) : ContDiff ℝ ∞ (mode p) :=
  ((cheb_smooth _).comp a_smooth).mul ((cheb_smooth _).comp b_smooth)

theorem a_bound (x : X) (hx : x ∈ outer) : |aCoord x| ≤ 1 := by
  have hh : dot x x ≤ 4 := hx
  rw [aCoord,radius,abs_le]
  constructor <;> linarith [dot_nonneg x]

theorem b_bound (x : X) (hx : x ∈ outer) : |bCoord x| ≤ 1 := by
  have hh : dot x x ≤ 4 := hx
  rw [normX] at hh
  have h : x 4 ^ 2 ≤ 4 := by
    linarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 3)]
  rw [bCoord,abs_le]
  constructor <;> nlinarith

theorem mode_abs (p : Index) (x : X) (hx : x ∈ outer) : |mode p x| ≤ 1 := by
  rw [mode,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (abs_eval_T_real_le_one _ (b_bound x hx))).trans
    (abs_eval_T_real_le_one _ (a_bound x hx))

theorem mode_bound (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p x, x ∈ outer →
      ‖iteratedFDeriv ℝ j (mode p) x‖ ≤ B * weight p ^ (2*j) := by
  choose c hc h using comp_bound a_smooth a_bound
  choose d hd g using comp_bound b_smooth b_bound
  refine ⟨∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * c i * d (j-i),
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (by positivity) (hc i)) (hd _)),?_⟩
  intro p x hx
  have ha := (cheb_smooth p.1).comp a_smooth
  have hb := (cheb_smooth (2*p.2+1)).comp b_smooth
  refine (norm_iteratedFDeriv_mul_le ha hb x (by simp : (j : ℕ∞ω) ≤ ∞)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h₁ : ‖iteratedFDeriv ℝ i (cheb p.1 ∘ aCoord) x‖ ≤ c i * weight p^(2*i) :=
    (h _ _ _ hx).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) _) (hc _))
  have h₂ : ‖iteratedFDeriv ℝ (j-i) (cheb (2*p.2+1) ∘ bCoord) x‖ ≤
      d (j-i) * weight p^(2*(j-i)) :=
    (g _ _ _ hx).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_left
        (le_add_of_nonneg_right (by positivity)) _) _) (hd _))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (j.choose i : ℝ)))
     h₂ (norm_nonneg _) (by have := hc i; unfold weight; positivity)).trans_eq ?_
  rw [show 2*j = 2*i + 2*(j-i) by omega,pow_add]
  ring

end Submission.Lib.CliffordAngular.Spectral
