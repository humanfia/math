import Submission.Obl.Clifford__gaussianFirstBarrier.Stationary

/-! ## Bounds for the prescribed term after division by the angle coordinate

Oddness makes the numerator vanish on the axis. A Taylor estimate
cancels the apparent inverse square of the angle in the derivative.
-/
open Set Filter Metric
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordStripDrive (Reference)
open Submission.Lib.CliffordTriangle.Cylinder (D_split)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian

variable {a f : ℝ × ℝ → ℝ} {P Q : ℝ × ℝ} {r q v u t : ℝ}

theorem gradient (hf : Reference 1 a f) (hp : ‖P‖ ≤ 2) :
    ‖fderiv ℝ f P‖ ≤ 1e-15 := by
  have h := hf.small 1 (by decide) _ hp
  rw [norm_iteratedFDeriv_one] at h
  exact h.trans (by norm_num)

theorem distance (hf : Reference 1 a f) (hp : ‖P‖ ≤ 2) (hq : ‖Q‖ ≤ 2) :
    ‖fderiv ℝ f P-fderiv ℝ f Q‖ ≤ 1e-10 * ‖P-Q‖ := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.smooth.fderiv_right (by simp)
  have hl (x : ℝ × ℝ) (hx : x ∈ closedBall 0 2) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 1e-10 := by
    rw [mem_closedBall,dist_zero_right] at hx
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact (hf.small 2 (by decide) _ hx).trans (by norm_num : (100000:ℝ)^2/10^20 ≤ 1e-10)
  exact (convex_closedBall (0 : ℝ × ℝ) 2).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hd.differentiable (by simp) x) hl (by simpa using hq) (by simpa using hp)

theorem taylor (hf : Reference 1 a f) (hp : ‖P‖ ≤ 2) (hq : ‖Q‖ ≤ 2) :
    |f Q-f P-fderiv ℝ f P (Q-P)| ≤ 1e-10 * ‖Q-P‖ * ‖Q-P‖ := by
  have hp' : P ∈ closedBall (0 : ℝ × ℝ) 2 := by simpa using hp
  have hq' : Q ∈ closedBall (0 : ℝ × ℝ) 2 := by simpa using hq
  let s := closedBall (0 : ℝ × ℝ) 2 ∩ closedBall P ‖Q-P‖
  have hc : Convex ℝ s := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hl (x) (hx : x ∈ s) :
      ‖fderiv ℝ f x-fderiv ℝ f P‖ ≤ 1e-10 * ‖Q-P‖ := by
    have h₀ := hx.1
    have h₁ := hx.2
    rw [mem_closedBall,dist_zero_right] at h₀
    rw [mem_closedBall,dist_eq_norm] at h₁
    exact (distance hf h₀ hp).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  rw [← Real.norm_eq_abs]
  exact hc.norm_image_sub_le_of_norm_fderiv_le' (fun x _ => hf.smooth.differentiable (by simp) x)
    hl ⟨hp',mem_closedBall_self (norm_nonneg _)⟩ ⟨hq',by rw [mem_closedBall,dist_eq_norm]⟩

theorem vanish (hf : Reference 1 a f) (r : ℝ) : f (r,0) = 0 ∧ dr f (r,0) = 0 := by
  have hz (r : ℝ) : f (r,0) = 0 := by
    have h := hf.odd r 0
    rw [neg_zero] at h
    linarith
  have hd := Submission.Lib.CliffordStripCommute.shift_r
    (hf.smooth.differentiable (by simp) (r,0))
  simp_rw [hz] at hd
  exact ⟨hz r,hd.unique (hasDerivAt_const _ _)⟩

def drive (f : Function2) (r q v u s : ℝ) :=
  f (r+s,(q+s)*(v+s*u))/(q+s)

theorem drive_small (hf : Reference 1 a f) (hh : ∀ p, |f p| ≤ 2/10^30 * |p.2|)
    (hr : |r| ≤ 1) (hq : q ≠ 0) (hv : |v| ≤ 9) (hu : |u| ≤ 1000)
    (h : |q*v| ≤ 2) :
    |drive f r q v u 0| ≤ 2e-29 ∧
    ∃ d : ℝ, HasDerivAt (drive f r q v u) d 0 ∧ |d| ≤ 1e-8 := by
  let P := (r,q*v)
  let Q : ℝ × ℝ := (r,0)
  have hp : ‖P‖ ≤ 2 := by
    rw [Prod.norm_def,max_le_iff]
    exact ⟨by simpa [P,Real.norm_eq_abs] using hr.trans (by norm_num : (1:ℝ) ≤ 2),
      by simpa [P,Real.norm_eq_abs] using h⟩
  have hq' : ‖Q‖ ≤ 2 := by simp [Q,Prod.norm_def,Real.norm_eq_abs,hr.trans (by norm_num : (1:ℝ) ≤ 2)]
  have he : ‖P-Q‖ = |q*v| := by simp [P,Q,Prod.norm_def,Real.norm_eq_abs]; positivity
  have ha : 0 < |q| := abs_pos.mpr hq
  constructor
  · simp only [drive,zero_mul,add_zero,abs_div,div_le_iff₀ ha]
    apply (hh _).trans
    change 2/10^30*|q*v| ≤ _
    rw [abs_mul]
    nlinarith
  have h₀ := hasDerivAt_id' (0:ℝ)
  have h₁ := (h₀.const_add q).fun_mul ((h₀.mul_const u).const_add v)
  have h₂ : HasDerivAt (fun s : ℝ => (r+s,(q+s)*(v+s*u))) (1,v+q*u) 0 :=
    (h₀.const_add r).prodMk (h₁.congr_deriv (by ring))
  have h₃ := (hf.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h₂
  refine ⟨_,h₃.fun_div (h₀.const_add q) (by simpa using hq),?_⟩
  have hb := (distance hf hp hq').trans_eq (congrArg (fun t : ℝ => 1e-10*t) he)
  have h₄ : |dr f P| ≤ 1e-10*|q*v| := by
    have hm := (fderiv ℝ f P-fderiv ℝ f Q).le_opNorm ((1:ℝ),(0:ℝ))
    rw [sub_apply,Real.norm_eq_abs,show fderiv ℝ f Q (1,0) = 0 from (vanish hf r).2] at hm
    simpa [Prod.norm_def,dr] using hm.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have h₅ : |dt f P| ≤ 1e-15 := by
    have hm := (fderiv ℝ f P).le_opNorm ((0:ℝ),(1:ℝ))
    simpa [Prod.norm_def,dt,Real.norm_eq_abs] using
      hm.trans (mul_le_mul_of_nonneg_right (gradient hf hp) (norm_nonneg _))
  have h₆ : |q*v*dt f P-f P| ≤ 1e-10*|q*v| *|q*v| := by
    have hl := taylor hf hp hq'
    rw [norm_sub_rev,he,show f Q = 0 from (vanish hf r).1,
      show fderiv ℝ f P (Q-P) = _ from D_split f (Q-P) P,
      show Q-P = (0,-(q*v)) by simp [P,Q]] at hl
    dsimp only at hl
    convert hl using 2
    ring
  simp only [Function.comp_apply,add_zero,zero_mul,mul_one]
  change |(fderiv ℝ f P (1,v+q*u)*q-f P)/q^2| ≤ _
  rw [show fderiv ℝ f P (1,v+q*u) = _ from D_split f (1,v+q*u) P,abs_div,abs_pow,
    div_le_iff₀ (by positivity)]
  dsimp only
  rw [show (1*dr f P+(v+q*u)*dt f P)*q-f P =
    q*dr f P + q^2*u*dt f P + (q*v*dt f P-f P) by ring]
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_add_le ..) h₆).trans
  rw [abs_mul,abs_mul,abs_mul,abs_pow]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₄ (abs_nonneg _))
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) h₅ (abs_nonneg _) (by positivity)))
      le_rfl).trans
  rw [abs_mul]
  calc
    _ ≤ |q| *(1e-10*(|q| *9)) + |q|^2*1000*1e-15 + 1e-10*(|q| *9)*(|q| *9) := by gcongr
    _ ≤ _ := by linarith only [sq_nonneg |q|]


theorem small_force {p z : Grid} {d : ℝ}
    (hf : Reference 1 a f) (hh : ∀ p, |f p| ≤ 2/10^30 * |p.2|)
    (hr : |r| ≤ 1) (hq : q ≠ 0) (hv : |p.a| ≤ 9) (hu : |z.a| ≤ 1000)
    (h : |q*p.a| ≤ 2) (ht : |t| ≤ 1) (hp : 0 < size r q p)
    (hs : size r q p ≤ 1e4) (hd : |d| ≤ 1e16)
    (hj : HasDerivAt (fun s => size (r+s) (q+s) (line p z s)) d 0) :
    ∃ u : ℝ, HasDerivAt (fun s => loadAt f t (r+s) (q+s) (line p z s)) u 0 ∧
      |loadAt f t (r+0) (q+0) (line p z 0)| ≤ 2e-23 ∧ |u| ≤ 0.02 := by
  obtain ⟨h₁,b,hb,h₂⟩ := drive_small hf hh hr hq hv hu h
  let m := size r q p
  have hs₀ : size (r+0) (q+0) (line p z 0) = m := by simp [m,line]
  have hs₁ : 0 < √m := Real.sqrt_pos.mpr hp
  have hs₂ : √m ≤ 100 := Real.sqrt_le_iff.mpr ⟨by norm_num,hs.trans (by norm_num)⟩
  have hd' : HasDerivAt (fun s => Real.sqrt (size (r+s) (q+s) (line p z s))^3)
      (3/2*√m*d) 0 := by
    apply ((hj.sqrt (hs₀.trans_ne hp.ne')).fun_pow 3).congr_deriv
    rw [hs₀,Nat.cast_ofNat]
    change 3*(√m)^2*(d/(2*√m)) = _
    field_simp
  refine ⟨_,(hb.fun_mul hd').const_mul t,?_,?_⟩
  · change |t*(drive f r q p.a z.a 0*Real.sqrt _^3)| ≤ _
    rw [hs₀,abs_mul,abs_mul,abs_pow,abs_of_nonneg hs₁.le]
    calc
      _ ≤ 1* (2e-29*(100:ℝ)^3) := by gcongr
      _ ≤ _ := by norm_num
  · rw [abs_mul,hs₀]
    apply (mul_le_of_le_one_left (abs_nonneg _) ht).trans
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_mul (3/2*√m),abs_pow,abs_of_nonneg hs₁.le,
      abs_of_nonneg (show 0 ≤ 3/2*√m by positivity)]
    calc
      _ ≤ 1e-8*100^3+2e-29*(3/2*100*(1e16:ℝ)) := by gcongr
      _ ≤ _ := by norm_num

theorem force_cost {a b u v k g : ℝ}
    (ha : |a| ≤ 2e-23) (hb : |b| ≤ 2e-23) (hu : |u| ≤ 0.02) (hv : |v| ≤ 0.02)
    (hk : |k| ≤ 1e13) (hg : |g| ≤ 1e16) :
    |v-u-(k+g)*(b-a)| ≤ 0.05 := by
  apply (abs_sub ..).trans
  rw [abs_mul]
  apply (add_le_add (abs_sub ..) (mul_le_mul (abs_add_le ..) (abs_sub ..)
    (abs_nonneg _) (by positivity))).trans
  calc
    _ ≤ 0.02+0.02+(1e13+1e16)*((2e-23:ℝ)+2e-23) := by gcongr
    _ ≤ _ := by norm_num

end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
