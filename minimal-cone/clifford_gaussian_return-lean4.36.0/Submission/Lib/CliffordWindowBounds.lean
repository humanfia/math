import Submission.Lib.CliffordWindow

/-! # Uniform margins from the comparison table -/
open Filter Set
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordAngular.Spectral
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordWindow
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordWindowBounds

/-- The two-variable polynomial left after removing the factor √y.
The second argument is z itself. -/
def P (y z : ℝ) :=
  (∑ i : Fin 12, ∑ j : Fin 20, (coeff i j : ℝ) *
    cheb i.val (2*z^2-1) * cheb j.val (2*y-1)) / 1000000000

theorem even (y z : ℝ) : P y (-z) = P y z := by simp only [P, neg_sq]

theorem smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => P p.1 p.2) :=
  (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (contDiff_const.mul ((cheb_smooth i.val).comp
      ((contDiff_const.mul (contDiff_snd.pow 2)).sub contDiff_const))).mul
      ((cheb_smooth j.val).comp ((contDiff_const.mul contDiff_fst).sub contDiff_const))).div_const _

theorem smooth_at (y : ℝ) : ContDiff ℝ ∞ (P y) :=
  smooth.comp (f := fun t : ℝ => (y,t)) (contDiff_const.prodMk contDiff_id)

private def total : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => f 0 + total n (fun i => f i.succ)

private theorem sum_eq_total {n : ℕ} (f : Fin n → ℤ) :
    ∑ i, f i = total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [Fin.sum_univ_succ,ih,total]

private theorem mass :
    ∑ i : Fin 12, ∑ j : Fin 20, |(coeff i j : ℝ)| = 2491620079 := by
  have e : ∑ i : Fin 12, ∑ j : Fin 20, |coeff i j| = 2491620079 := by
    simp only [sum_eq_total]
    decide +kernel
  exact_mod_cast e

private theorem moment :
    ∑ i : Fin 12, ∑ j : Fin 20, |(coeff i j : ℝ)| * 4 * (i.val : ℝ)^2 = 451908904 := by
  have e : ∑ i : Fin 12, ∑ j : Fin 20, |coeff i j| * 4 * (i.val : ℤ)^2 = 451908904 := by
    simp only [sum_eq_total]
    decide +kernel
  exact_mod_cast e

private theorem cb (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |cheb n x| ≤ 1 :=
  Polynomial.Chebyshev.abs_eval_T_real_le_one _ hx

private theorem zd {z : ℝ} (hz : |z| ≤ 1) : |2*z^2-1| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [abs_le.mp hz]

private theorem yd {y : ℝ} (hy : y ∈ Icc 0 1) : |2*y-1| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [hy.1,hy.2]

theorem range_P {y z : ℝ} (hy : y ∈ Icc 0 1) (hz : |z| ≤ 1) :
    54 / 100 ≤ P y z ∧ P y z ≤ 5 / 2 := by
  let f (i : Fin 12) (j : Fin 20) := (coeff i j : ℝ) *
    cheb i.val (2*z^2-1) * cheb j.val (2*y-1)
  have ha (i : Fin 12) (j : Fin 20) : |f i j| ≤ |(coeff i j : ℝ)| := by
    simp only [f,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (cb j.val (yd hy))).trans
      (mul_le_of_le_one_right (by positivity) (cb i.val (zd hz)))
  have hb := Finset.single_le_sum (s := Finset.univ) (f := fun i =>
    ∑ j, (|(coeff i j : ℝ)| + f i j)) (fun i _ => Finset.sum_nonneg
      fun j _ => by linarith [(abs_le.mp (ha i j)).1]) (Finset.mem_univ 0)
  have hc := Finset.single_le_sum (s := Finset.univ) (f := fun j =>
    |(coeff 0 j : ℝ)| + f 0 j) (fun j _ => by linarith [(abs_le.mp (ha 0 j)).1])
    (Finset.mem_univ 0)
  have hd := hc.trans hb
  have hi : coeff 0 0 = 1516960418 := by decide +kernel
  have h0 : f 0 0 = 1516960418 := by
    simp [f, hi, cheb, Polynomial.Chebyshev.T_zero]
  simp only [Finset.sum_add_distrib,mass,h0,hi] at hd
  norm_num at hd
  have he : ∑ i, ∑ j, f i j ≤ 2491620079 := by
    rw [← mass]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      (le_abs_self _).trans (ha i j)
  change 54 / 100 ≤ (∑ i, ∑ j, f i j) / 1000000000 ∧
    (∑ i, ∑ j, f i j) / 1000000000 ≤ 5 / 2
  constructor <;> linarith

theorem angular {y z : ℝ} (hy : y ∈ Icc 0 1) (hz : |z| ≤ 1) :
    |deriv (P y) z| ≤ 46 / 100 := by
  let f (i : Fin 12) (j : Fin 20) (t : ℝ) := (coeff i j : ℝ) *
    cheb i.val (2*t^2-1) * cheb j.val (2*y-1)
  let D (i : Fin 12) (j : Fin 20) := (coeff i j : ℝ) *
    (deriv (cheb i.val) (2*z^2-1) * (4*z)) * cheb j.val (2*y-1)
  have hd (i : Fin 12) (j : Fin 20) : HasDerivAt (f i j) (D i j) z := by
    have h : HasDerivAt (fun t : ℝ => 2*t^2-1) (4*z) z := by
      convert (((hasDerivAt_id' z).pow 2).const_mul 2).sub_const 1 using 1
      norm_num
      ring
    exact ((((cheb_smooth i.val).differentiable (by simp) _).hasDerivAt.comp z h).const_mul
      (coeff i j : ℝ)).mul_const _
  have de : HasDerivAt (P y) ((∑ i, ∑ j, D i j) / 1000000000) z :=
    (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hd i j).div_const _
  rw [de.deriv,abs_div,abs_of_pos (by norm_num : (0:ℝ)<1000000000)]
  have hm : |∑ i, ∑ j, D i j| ≤ 451908904 := by
    rw [← moment]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    have he := cheb_bound i.val 1 (zd hz)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_one,Real.norm_eq_abs,
      Nat.mul_one] at he
    simp only [D,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    refine (mul_le_of_le_one_right (by positivity) (cb j.val (yd hy))).trans ?_
    rw [mul_assoc _ 4 ((i.val : ℝ)^2), mul_comm 4 ((i.val : ℝ)^2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul he (mul_le_of_le_one_right (by norm_num) hz)
      (by positivity) (by positivity)) (by positivity)
  linarith

private def main : Fin 20 → ℤ :=
  ![1476666382, -628830273, 185035818, -74885645, 23532262, -10482681, 3008363,
    -1282123, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem tail :
    ∑ j : Fin 20, |(∑ i : Fin 12, (coeff i j : ℝ)) - (main j : ℝ)| = 440620 := by
  have e : ∑ j : Fin 20, |(∑ i : Fin 12, coeff i j) - main j| = 440620 := by
    simp only [sum_eq_total]
    decide +kernel
  exact_mod_cast e

private theorem recur (n : ℕ) (x : ℝ) :
    cheb (n+2) x = 2*x*cheb (n+1) x - cheb n x := by
  delta cheb
  push_cast
  rw [Polynomial.Chebyshev.T_add_two]
  simp

private def maj (y : ℝ) := (∑ j : Fin 20, (main j : ℝ) * cheb j.val (2*y-1)) + 440620

private theorem majorant {y : ℝ} (hy : y ∈ Icc 0 1) :
    P y 1 ≤ maj y / 1000000000 := by
  have h1 (i : Fin 12) : cheb i.val (2*1^2-1) = 1 := by
    norm_num [cheb,Polynomial.Chebyshev.T_eval_one]
  unfold P maj
  simp only [h1,mul_one]
  rw [Finset.sum_comm]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [add_comm, ← sub_le_iff_le_add, ← Finset.sum_sub_distrib, ← tail]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_mul, ← sub_mul]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (cb j.val (yd hy)))

private theorem maj_eval (y : ℝ) :
    maj y = 2404164167 - 5705305324*y + 17570425608*y^2 - 43005388608*y^3 +
      71687232512*y^4 - 74396932096*y^5 + 42922158080*y^6 - 10503151616*y^7 := by
  have h0 : cheb 0 (2*y-1) = 1 := by simp [cheb,Polynomial.Chebyshev.T_zero]
  have h1 : cheb 1 (2*y-1) = 2*y-1 := by simp [cheb,Polynomial.Chebyshev.T_one]
  simp only [maj,main,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    Fin.val_succ,Fin.val_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Int.cast_zero,zero_mul,add_zero,Int.cast_neg,Int.cast_ofNat]
  norm_num only [show ∀ n : ℕ, cheb (n+1+1) (2*y-1) =
    2*(2*y-1)*cheb (n+1) (2*y-1) - cheb n (2*y-1) from fun n => recur n _,h0,h1]
  ring

set_option maxHeartbeats 2200000 in
private theorem bernstein {y : ℝ} (hy : y ∈ Icc 0 1) :
    y * (maj y / 1000000000)^2 ≤ 99 / 100 := by
  have identity : 990000000000000000 - y * (maj y)^2 =
      990000000000000000 * y^0 * (1-y)^15 +
      9069994658113196111 * y^1 * (1-y)^14 +
      50462906457094995770 * y^2 * (1-y)^13 +
      164063385922485776861 * y^3 * (1-y)^12 +
      390055297060686929732 * y^4 * (1-y)^11 +
      644588038249773974679 * y^5 * (1-y)^10 +
      895951073573465302790 * y^6 * (1-y)^9 +
      860150500749846649613 * y^7 * (1-y)^8 +
      681224496246337030840 * y^8 * (1-y)^7 +
      337675970250306327765 * y^9 * (1-y)^6 +
      134651118015934241446 * y^10 * (1-y)^5 +
      34691861307499971807 * y^11 * (1-y)^4 +
      7915954198790502084 * y^12 * (1-y)^3 +
      674536573642737477 * y^13 * (1-y)^2 +
      22512487988428378 * y^14 * (1-y)^1 +
      42876459945385271 * y^15 * (1-y)^0 := by
    rw [maj_eval]
    ring
  have h : 0 ≤ 990000000000000000 - y * (maj y)^2 := by
    rw [identity]
    have : 0 ≤ 1-y := sub_nonneg.mpr hy.2
    have : 0 ≤ y := hy.1
    positivity
  linarith

theorem edge {y : ℝ} (hy : y ∈ Icc 0 1) :
    √y * P y 1 ≤ 995 / 1000 := by
  have hm := mul_le_mul_of_nonneg_left (majorant hy) (Real.sqrt_nonneg y)
  refine hm.trans ?_
  have e : (√y * (maj y / 1000000000))^2 ≤ 99 / 100 := by
    rw [mul_pow,Real.sq_sqrt hy.1]
    exact bernstein hy
  nlinarith

/-- Linear envelope for √y P obtained from the bound at z=1. -/
theorem envelope {y z : ℝ} (hy : y ∈ Icc 0 1) (hz : |z| ≤ 1) :
    |√y * P y z| ≤ 995 / 1000 + 46 / 100 * (1 - |z|) := by
  have ht : √y ≤ 1 := by rw [Real.sqrt_le_iff]; simpa using hy.2
  have hd := Convex.norm_image_sub_le_of_norm_deriv_le (f := P y)
    (fun x _ => (smooth_at y).differentiable (by simp) x)
    (fun x (hx : x ∈ Icc (-1 : ℝ) 1) => Real.norm_eq_abs _ ▸
      angular hy (abs_le.mpr hx)) (convex_Icc _ _) (by simp : (1 : ℝ) ∈ Icc (-1 : ℝ) 1)
    (show |z| ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [abs_nonneg z], hz⟩)
  have hev : P y |z| = P y z := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,even]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hev,abs_of_nonpos (sub_nonpos.mpr hz)] at hd
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hd).2 (Real.sqrt_nonneg y)
  have h₂ := mul_le_of_le_one_left (show 0 ≤ 46 / 100 * (-(|z|-1)) from
    mul_nonneg (by norm_num) (neg_nonneg.mpr (sub_nonpos.mpr hz))) ht
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith [(range_P hy hz).1]))]
  linarith [edge hy]

def coord (r : ℝ) := 8*r / (1 + 7*r)

theorem coord_mem {r : ℝ} (hr : r ∈ Icc 0 1) : coord r ∈ Icc 0 1 := by
  have := hr.1
  unfold coord
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith [hr.2]

theorem center_eq (r z : ℝ) : center (r,z) = √(coord r) * P (coord r) z := by
  delta Submission.Lib.CliffordWindow.center P coord
  dsimp only
  rw [mul_div_assoc]

theorem cylinder_bound {r z b : ℝ} (hr : r ∈ Icc 0 1) (hz : |z| ≤ 1)
    (hb : |b - center (r,z)| ≤ 1 / 1000) : |z| * b^2 ≤ 993 / 1000 := by
  have hs : |b| ≤ 996 / 1000 + 46 / 100 * (1 - |z|) := by
    rw [center_eq] at hb
    linarith [abs_sub_abs_le_abs_sub b (√(coord r) * P (coord r) z), envelope (coord_mem hr) hz]
  have h := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [(abs_le.mp hs).1])
    (abs_le.mp hs).2) (abs_nonneg z)
  have hn := sub_nonneg.mpr hz
  nlinarith only [h,hn,sq_nonneg (1-|z|),pow_nonneg hn 3]

theorem upper {A : Function2} (h : Window A) {r q : ℝ} (hr : r ≤ 1) (hq : |q| ≤ r) :
    |q| * A (r,q)^2 ≤ 993 / 1000 := by
  have ht := (abs_nonneg _).trans hq
  rcases ht.eq_or_lt with h0|hp
  · rw [show q = 0 from abs_nonpos_iff.mp (hq.trans h0.ge)]
    norm_num
  have hz : |q/r| ≤ 1 := by
    rw [abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr (by simpa)
  have he := cylinder_bound ⟨hp.le,hr⟩ hz ((h r _ hp hr hz).1.trans (by norm_num))
  change |q/r| * (√r * A (r,r*(q/r)))^2 ≤ 993 / 1000 at he
  rw [mul_div_cancel₀ _ hp.ne',mul_pow,Real.sq_sqrt hp.le,abs_div,abs_of_pos hp,
    ← mul_assoc,div_mul_cancel₀ _ hp.ne'] at he
  exact he

theorem center_ang {r z : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hz : |z| ≤ 1) :
    |dt center (r,z)| ≤ √(coord r) * (46 / 100) := by
  have hy := coord_mem ⟨hr.le,hr'⟩
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => coord p.1) (r,z) := by
    unfold coord
    fun_prop (disch := dsimp; positivity)
  have hpos : 0 < coord r := by unfold coord; positivity
  have hc : DifferentiableAt ℝ center (r,z) := by
    rw [show Submission.Lib.CliffordWindow.center = (fun p : ℝ × ℝ => √(coord p.1) * P (coord p.1) p.2) from
      funext fun p => center_eq p.1 p.2]
    exact (hd.sqrt hpos.ne').mul ((smooth.differentiable (by simp) _).comp
      (f := fun p : ℝ × ℝ => (coord p.1,p.2)) _ (hd.prodMk differentiableAt_snd))
  have hv : HasDerivAt (fun t => center (r,t)) (dt center (r,z)) z :=
    hc.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z r).prodMk (hasDerivAt_id' z))
  simp only [center_eq] at hv
  rw [hv.unique (((smooth_at _).differentiable (by simp) z).hasDerivAt.const_mul _),
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (angular hy hz) (Real.sqrt_nonneg _)

theorem center_slope {r z : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hz : |z| ≤ 1) :
    √(coord r) * (8 / 100) ≤ center (r,z) + z * dt center (r,z) := by
  have hw := mul_le_mul_of_nonneg_left (range_P (coord_mem ⟨hr.le,hr'⟩) hz).1
    (Real.sqrt_nonneg (coord r))
  have h : |z * dt center (r,z)| ≤ √(coord r) * (46 / 100) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans (center_ang hr hr' hz)
  rw [center_eq]
  linarith [(abs_le.mp h).1]

end Submission.Lib.CliffordWindowBounds
