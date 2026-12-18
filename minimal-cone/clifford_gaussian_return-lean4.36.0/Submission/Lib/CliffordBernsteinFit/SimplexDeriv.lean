import Submission.Lib.CliffordBernsteinFit.Approx

/-! # Directional derivatives of the simplex model -/

open Finset
open scoped ContDiff
open Submission.Lib.CliffordEllipse.Ellipse (Space Plane emb left right bottom)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordBernsteinFit

variable {x y w : ℂ → ℂ} {dx dy t : ℂ}

def along (n : ℕ) (a : ℕ → ℤ) (x y dx dy : ℂ) :=
  ∑ j ∈ range n, ((a (j+1):ℂ)*↑(j+1)*dx + (a j:ℂ)*↑(n-j)*dy)*x^j*y^(n-1-j)

theorem along_deriv (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t)
    (n : ℕ) (a : ℕ → ℤ) :
    HasDerivAt (fun r => value n a (x r) (y r)) (along n a (x t) (y t) dx dy) t := by
  have h := HasDerivAt.fun_sum (u := range (n+1))
    (fun j _ => ((hx.fun_pow j).const_mul (a j:ℂ)).fun_mul (hy.fun_pow (n-j)))
  convert h using 1
  · rfl
  unfold along
  rw [sum_add_distrib,sum_range_succ',sum_range_succ
    (fun j => (a j:ℂ) * x t ^ j * ((↑(n-j):ℂ) * y t ^ (n-j-1) * dy))]
  simp only [Nat.cast_zero,Nat.sub_self,zero_mul,mul_zero,add_zero,Nat.add_sub_cancel]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [show n-(j+1) = n-1-j by omega,show n-j-1 = n-1-j by omega]
  ring

theorem simplex_deriv (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t)
    (hw : HasDerivAt w (-dx-dy) t) (n : ℕ) (a : Net) :
    HasDerivAt (fun r => simplex (n+1) a (x r) (y r) (w r))
      (dx * simplex n (dp (n+1) a) (x t) (y t) (w t) +
       dy * simplex n (dm (n+1) a) (x t) (y t) (w t)) t := by
  have h := HasDerivAt.fun_sum (u := range (n+1+1))
    (fun i _ => (along_deriv hx hy i (a i)).fun_mul (hw.fun_pow (n+1-i)))
  convert h using 1
  · rfl
  rw [sum_add_distrib, sum_range_succ',sum_range_succ
    (fun i => value i (a i) (x t) (y t) *
      ((↑(n+1-i):ℂ) * w t ^ (n+1-i-1) * (-dx-dy)))]
  have hz : along 0 (a 0) (x t) (y t) dx dy = 0 := by simp [along]
  simp only [hz,Nat.cast_zero,Nat.sub_self,zero_mul,mul_zero,add_zero]
  unfold simplex
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.succ_sub_succ_eq_sub,show n+1-i-1 = n-i by omega]
  unfold along value
  simp only [Nat.add_sub_cancel, sum_mul, mul_sum]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold dp dm
  push_cast
  ring

theorem model_smooth (n : ℕ) (a : Net) : ContDiff ℂ ∞ (model n a) := by
  delta model simplex value left right bottom
  fun_prop

theorem model_diff (n : ℕ) (a : Net) (p v : Space) :
    fderiv ℂ (model (n+1) a) p v =
    left v * model n (dp (n+1) a) p + right v * model n (dm (n+1) a) p := by
  let l := fun t : ℂ => p + t • v
  have hl : HasDerivAt l v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add p
  have h0 : l 0 = p := by simp [l]
  have hs : HasDerivAt (fun t => (l t).1) v.1 0 :=
    (hasFDerivAt_fst (p := l 0)).comp_hasDerivAt 0 hl
  have ht : HasDerivAt (fun t => (l t).2) v.2 0 :=
    (hasFDerivAt_snd (p := l 0)).comp_hasDerivAt 0 hl
  have hx : HasDerivAt (left ∘ l) (left v) 0 := (hs.fun_add ht).div_const 2
  have hy : HasDerivAt (right ∘ l) (right v) 0 := (hs.fun_sub ht).div_const 2
  have hw : HasDerivAt (bottom ∘ l) (-left v-right v) 0 := by
    rw [show -left v-right v = -v.1 by delta left right; ring]
    exact hs.const_sub _
  have h := (simplex_deriv hx hy hw n a).div_const (S:ℂ)
  have hf := ((model_smooth (n+1) a).differentiable (by simp) (l 0)).hasFDerivAt
  have he := (hf.comp_hasDerivAt 0 hl).unique h
  simp only [Function.comp_apply,h0] at he
  rw [he]
  unfold model
  ring

theorem model_diff₂ (n : ℕ) (a : Net) (p v u : Space) :
    fderiv ℂ (fderiv ℂ (model (n+1) a)) p v u =
    left u * fderiv ℂ (model n (dp (n+1) a)) p v +
    right u * fderiv ℂ (model n (dm (n+1) a)) p v := by
  let ev := ContinuousLinearMap.apply ℂ ℂ u
  have h := ev.hasFDerivAt.comp p
    (((model_smooth (n+1) a).fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt
  have he : ev ∘ fderiv ℂ (model (n+1) a) = fun q =>
      left u * model n (dp (n+1) a) q + right u * model n (dm (n+1) a) q :=
    funext fun q => model_diff n a q u
  rw [he] at h
  have hp := ((model_smooth n (dp (n+1) a)).differentiable (by simp) p).hasFDerivAt
  have hm := ((model_smooth n (dm (n+1) a)).differentiable (by simp) p).hasFDerivAt
  exact DFunLike.congr_fun (h.unique ((hp.const_mul (left u)).add (hm.const_mul (right u)))) v

theorem complex_axes (v : Space) : ‖left v‖ + ‖right v‖ ≤ Real.sqrt 2 * ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg v),← Real.sqrt_mul (by norm_num)]
  refine (Real.le_sqrt (by positivity) (by positivity)).mpr ?_
  delta left right
  rw [norm_div,norm_div,Complex.norm_ofNat]
  linarith [parallelogram_law_with_norm ℂ v.1 v.2,
    sq_nonneg (‖v.1+v.2‖-‖v.1-v.2‖),
    pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le v) 2,
    pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le v) 2]

theorem real_axes (v : Plane) : ‖left (emb v)‖ + ‖right (emb v)‖ ≤ ‖v‖ := by
  change ‖((v.1:ℂ)+v.2)/2‖ + ‖((v.1:ℂ)-v.2)/2‖ ≤ _
  rw [norm_div,norm_div,← Complex.ofReal_add,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Complex.norm_ofNat,Real.norm_eq_abs,Real.norm_eq_abs]
  have a := abs_le.mp (show |v.1| ≤ ‖v‖ by rw [← Real.norm_eq_abs]; exact norm_fst_le _)
  have b := abs_le.mp (show |v.2| ≤ ‖v‖ by rw [← Real.norm_eq_abs]; exact norm_snd_le _)
  rw [abs_eq_max_neg,abs_eq_max_neg,max_def,max_def]
  split_ifs <;> linarith

open Submission.Lib.CliffordEllipse.Ellipse (gauge gauge_one)

theorem commute (a : Net) (n : ℕ) : dp (n-1) (dm n a) = dm (n-1) (dp n a) := by
  funext i j
  simp only [dp,dm, Nat.succ_sub_succ_eq_sub,show n-(i+1) = n-1-i by omega]
  ring

theorem combine {d e : ℂ} {B : ℝ} (hd : ‖d‖ ≤ B) (he : ‖e‖ ≤ B) (v : Space) :
    ‖left v * d + right v * e‖ ≤ B * (‖left v‖ + ‖right v‖) := by
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,mul_add,mul_comm B,mul_comm B]
  gcongr

theorem directional {a : Net} {n M : ℕ}
    (hp : Bounded n (dp (n+1) a) M) (hm : Bounded n (dm (n+1) a) M) (p v : Space) :
    ‖fderiv ℂ (model (n+1) a) p v‖ ≤ M * gauge p ^ n * (‖left v‖ + ‖right v‖) := by
  rw [model_diff]
  exact combine (hp.size p) (hm.size p) v

theorem proxy_first (p v : Space) :
    ‖fderiv ℂ proxy p v‖ ≤ 5 * gauge p ^ N * (‖left v‖ + ‖right v‖) := by
  obtain ⟨_,hp,hm,_⟩ := bounded
  have h := directional (n := N-1) (M := 5) (a := c) hp hm p v
  rw [Nat.cast_ofNat] at h
  apply h.trans
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (gauge_one p) (Nat.sub_le N 1)) (by norm_num)) (by positivity))

theorem proxy_second (p v u : Space) :
    ‖fderiv ℂ (fderiv ℂ proxy) p v u‖ ≤
      80 * gauge p ^ N * (‖left v‖ + ‖right v‖) * (‖left u‖ + ‖right u‖) := by
  obtain ⟨_,_,_,hpp,hmp,hmm⟩ := bounded
  have hpm : Bounded (N-2) (dp (N-1) (dm N c)) 80 := by
    rw [commute]
    exact hmp
  have hp := directional (n := N-2) (M := 80) (a := dc) hpp hmp p v
  have hm := directional (n := N-2) (M := 80) (a := dm N c) hpm hmm p v
  change ‖fderiv ℂ (fderiv ℂ (model (N-1+1) c)) p v u‖ ≤ _
  rw [model_diff₂]
  have h := combine hp hm u
  rw [Nat.cast_ofNat] at h
  apply h.trans
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (gauge_one p) (Nat.sub_le N 2)) (by norm_num)) (by positivity)) (by positivity))

theorem complex_first (p : Space) :
    ‖fderiv ℂ proxy p‖ ≤ 5 * gauge p ^ N * Real.sqrt 2 := by
  have h : 0 ≤ gauge p := zero_le_one.trans (gauge_one p)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [mul_assoc (5 * _)]
  exact (proxy_first p v).trans (mul_le_mul_of_nonneg_left (complex_axes v) (by positivity))

theorem complex_second (p : Space) :
    ‖fderiv ℂ (fderiv ℂ proxy) p‖ ≤ 160 * gauge p ^ N := by
  have h : 0 ≤ gauge p := zero_le_one.trans (gauge_one p)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  apply (proxy_second p v u).trans
  calc
    _ ≤ 80 * gauge p ^ N * (Real.sqrt 2 * ‖v‖) * (Real.sqrt 2 * ‖u‖) := by
      gcongr <;> exact complex_axes _
    _ = _ := by
      rw [show 160 * gauge p ^ N = 80 * gauge p ^ N * (Real.sqrt 2)^2 by
        rw [Real.sq_sqrt (by norm_num)]; ring]
      ring

end Submission.Lib.CliffordBernsteinFit
