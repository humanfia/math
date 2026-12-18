import Submission.Obl.Clifford__gaussianFirstBarrier.Identity
import Submission.Obl.Clifford__gaussianFirstBarrier.Force

/-! ## Size of the prescription and its differential along radial paths -/
open Set
open Submission.Lib.CliffordAngular.Angular (Function2 Jet)
open Submission.Lib.CliffordTriangle.Cylinder (radial)
open Submission.Lib.CliffordStripPrincipal hiding split
open Submission.Lib.CliffordStripVariation (line)
open Submission.Lib.CliffordStripDrive (Reference)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Spoke

structure Small (p q : Jet) : Prop where
  y : |p.y| ≤ 1.2
  a : |p.a| ≤ 1
  b : |p.b| ≤ 0.4
  y' : |q.y| ≤ 1
  a' : |q.a| ≤ 2000
  b' : |q.b| ≤ 100

variable {x : Input ℝ} {r z B t : ℝ} {p q : Jet} {a f : Function2}

theorem Limits.both (h : Limits x) : Small x.before x.initial ∧ Small x.after x.later := by
  have hy : |x.b| ≤ 1.16 := abs_le.mpr ⟨by linarith [h.height.1],
    by linarith [h.height.2,sq_nonneg x.z]⟩
  have hv : |x.z*x.w| ≤ 0.32 := by
    rw [abs_mul,abs_of_nonneg h.angle.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.angle.2).trans
      (abs_le.mpr ⟨h.w.1,h.w.2.trans (by norm_num)⟩)
  have hs := h.sign
  have ha := h.a
  have hc := h.value
  have hu := h.u
  have hb := h.beta
  have hk := h.price
  have hd : |x.δ| ≤ 0.4 := by rw [abs_of_nonneg h.inward.1]; exact h.inward.2
  have he : |x.α| ≤ 5.1e-7 := by rw [abs_of_nonneg (le_trans (by norm_num) h.slope.1)]; exact h.slope.2
  have hw : |x.y'+x.k*x.y| ≤ 0.01 := by
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact (add_le_add h.cost (mul_le_mul hk hc (abs_nonneg _) (by norm_num))).trans (by norm_num)
  have hf : |x.δ+x.k*x.α| ≤ 511 := by
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact (add_le_add hd (mul_le_mul hk he (abs_nonneg _) (by norm_num))).trans (by norm_num)
  have hg : |-x.τ+x.k*x.β| ≤ 51 := by
    apply (abs_add_le ..).trans
    rw [abs_mul,h.tilt,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1e-12)]
    exact (add_le_add le_rfl (mul_le_mul hk hb (abs_nonneg _) (by norm_num))).trans (by norm_num)
  have h₀ := h.c
  refine ⟨⟨hy.trans (by norm_num),ha.trans (by norm_num),hv.trans (by norm_num),
    ha.trans (by norm_num),h₀.trans (by norm_num),hu.trans (by norm_num)⟩,?_⟩
  constructor
  all_goals
    simp only [Input.after,Input.later]
    apply (abs_add_le ..).trans
    rw [abs_mul x.σ]
    apply (add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hs)).trans
    linarith only [hy,hv,ha,hc,hu,hb,he,hw,hf,hg,h₀]

def changeM (r z : ℝ) (p q : Jet) : ℝ :=
  let B := radial 0 r
  let a := 8*r*(1-r)*(1-2*r)
  let u := 2*p.y*q.y
  let v := q.y+2*z*q.b
  let w := -(4*z^2*p.y^3*q.y)
  u*(P z p + (1-z^2)*(J z p)^2+B*z^2*h p*p.a^2)+
    h p*(w+(1-z^2)*2*J z p*v +
      (a*z^2*h p+B*z^2*u)*p.a^2+B*z^2*h p*(2*p.a*q.a))

theorem radial_diff (r : ℝ) :
    HasDerivAt (fun s => radial 0 (r+s)) (8*r*(1-r)*(1-2*r)) 0 := by
  have a := (hasDerivAt_id' (0:ℝ)).const_add r
  have b := a.const_sub 1
  simp only [radial,zero_mul,add_zero]
  apply ((((a.fun_pow 2).const_mul 4).fun_mul b).fun_mul b).congr_deriv
  norm_num
  ring

theorem M_deriv (r z : ℝ) (p q : Jet) :
    HasDerivAt (fun s => M (radial 0 (r+s)) z (line p q s)) (changeM r z p q) 0 := by
  have id := hasDerivAt_id' (0:ℝ)
  have hy := (id.mul_const q.y).const_add p.y
  have ha := (id.mul_const q.a).const_add p.a
  have hb := (id.mul_const q.b).const_add p.b
  have hh := (hy.fun_pow 2).const_add 1
  have hp := ((hy.fun_pow 4).const_mul (z^2)).const_sub 1
  have hj := hy.fun_add (hb.const_mul (2*z))
  have h₁ := (hj.fun_pow 2).const_mul (1-z^2)
  have h₂ := (((radial_diff r).mul_const (z^2)).fun_mul hh).fun_mul (ha.fun_pow 2)
  simp only [area_split,P,h,J,line]
  apply (hh.fun_mul ((hp.fun_add h₁).fun_add h₂)).congr_deriv
  norm_num [changeM,P,h,J]
  left
  ring

theorem M_bounds (hs : Small p q) (hr : r ∈ Icc (0.93:ℝ) 1)
    (hB : radial 0 r ∈ Icc (0:ℝ) 0.018)
    (hz : z ∈ Icc (0:ℝ) 1) (hp : 0 < P z p) :
    0 < M (radial 0 r) z p ∧ M (radial 0 r) z p ≤ 16 ∧ |changeM r z p q| ≤ 10^9 := by
  have h₀ : Angle.Small p ⟨0,0,0,0,0,0⟩ :=
    ⟨hs.y,hs.a,hs.b,by norm_num,by norm_num,by norm_num⟩
  obtain ⟨hm,hu,_⟩ := Angle.sizes h₀ hB hz hp
  refine ⟨hm,hu,?_⟩
  obtain ⟨hy,ha,hb,hy',ha',hb'⟩ := hs
  have hh : 0 < h p := by unfold h; positivity
  have hh' : h p ≤ 3 := by
    unfold h
    linarith [sq_le_sq.mpr (hy.trans (le_abs_self _))]
  have hn := hz.1
  have hz' := hz.2
  have hz2 : z^2 ≤ 1 := by nlinarith
  have hb₀ := hB.1
  have hb₁ : radial 0 r ≤ 1 := hB.2.trans (by norm_num)
  have hl : 0 ≤ 1-z^2 := sub_nonneg.mpr hz2
  have hl' : 1-z^2 ≤ 1 := sub_le_self _ (by positivity)
  have hj : |J z p| ≤ 2 := by
    unfold J
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*z)]
    linarith only [hy,hb,mul_le_of_le_one_left (abs_nonneg p.b) hz']
  have hp' : P z p ≤ 1 := sub_le_self _ (by positivity)
  have h1 : 0 ≤ r := by linarith [hr.1]
  have h2 : |1-r| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hr.2]
  have h3 : |1-2*r| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hr.2]
  have h4 := hr.2
  dsimp only [changeM]
  -- Bound the differentiated polynomial using the same three first-jet slots.
  have h5 : |q.y+2*z*q.b| ≤ 201 := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*z)]
    calc
      _ ≤ 1+2*1*(100:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have h6 : |8*r*(1-r)*(1-2*r)*z^2*h p+radial 0 r*z^2*(2*p.y*q.y)| ≤ 30 := by
    apply (abs_add_le ..).trans
    simp only [abs_mul,abs_of_nonneg hb₀,abs_of_nonneg h1,abs_of_pos hh,abs_of_nonneg (sq_nonneg z),
      abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<8)]
    calc
      _ ≤ 8*1*1*1*1*3+1*1*(2*1.2*(1:ℝ)) := by gcongr
      _ ≤ _ := by norm_num
  have h7 : 0 ≤ P z p + (1-z^2)*(J z p)^2 + radial 0 r*z^2*h p*p.a^2 := by positivity
  have ha2 : p.a^2 ≤ 1 := by linarith [sq_le_sq.mpr (ha.trans (le_abs_self _))]
  have hj2 : (J z p)^2 ≤ 4 := by linarith [sq_le_sq.mpr (hj.trans (le_abs_self _))]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg h7,abs_mul (h p),abs_of_pos hh]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_add_le ..) hh.le)).trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (abs_add_le ..) le_rfl) hh.le)).trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (abs_add_le ..) le_rfl) le_rfl) hh.le)).trans
  simp only [abs_mul,abs_pow,abs_neg,abs_of_pos hh,abs_of_nonneg hn,abs_of_nonneg hb₀,
    abs_of_nonneg hl,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<4)]
  calc
    _ ≤ 2*1.2*1*(1+1*4+1*1*3*1)+3*(4*1^2*1.2^3*1+1*2*2*201+30*1^2+
         1*1*3*(2*1*(2000:ℝ))) := by gcongr
    _ ≤ _ := by norm_num

def rhs (f : Function2) (t r z : ℝ) (p q : Jet) (s : ℝ) :=
  t*√(r+s) * f (r+s,√(r+s)*z*(p.y+s*q.y)) *
    (√(M (radial 0 (r+s)) z (line p q s)))^3

theorem small_argument (hs : Small p q) (hr : r ∈ Icc (0.93:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) (hf : Reference 1 a f) :
    ∃ d : ℝ, HasDerivAt (fun s => f (r+s,√(r+s)*z*(p.y+s*q.y))) d 0 ∧
      |d| ≤ 3e-15 := by
  let g := fun s : ℝ => ((r+s,√(r+s)*z*(p.y+s*q.y)) : ℝ × ℝ)
  let v : ℝ × ℝ := (1,1/(2*√r)*z*p.y+√r*z*q.y)
  have id := hasDerivAt_id' (0:ℝ)
  have hr₀ : 0 < r := by linarith [hr.1]
  have hg : HasDerivAt g v 0 := by
    apply (id.const_add r).prodMk
    apply ((((id.const_add r).sqrt (by simpa using hr₀.ne')).mul_const z).fun_mul
      ((id.mul_const q.y).const_add p.y)).congr_deriv
    simp
  have h0 : g 0 = (r,√r*z*p.y) := by simp [g]
  have ha := Real.sqrt_nonneg r
  have hb := Real.sqrt_le_one.mpr hr.2
  have hc := hz.1
  have hd := hz.2
  have he := hs.y
  have he' := hs.y'
  have hl : 0.9 ≤ √r := Real.le_sqrt_of_sq_le (by linarith [hr.1])
  have h1 : ‖g 0‖ ≤ 2 := by
    rw [h0,Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_of_pos hr₀,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg (show 0 ≤ √r*z by positivity)]
    exact ⟨hr.2.trans (by norm_num), by
      calc
        _ ≤ 1*1*(1.2:ℝ) := by gcongr
        _ ≤ _ := by norm_num⟩
  have h2 : ‖v‖ ≤ 3 := by
    rw [Prod.norm_def,max_le_iff]
    refine ⟨by norm_num [v],?_⟩
    change ‖1/(2*√r)*z*p.y+√r*z*q.y‖ ≤ _
    rw [Real.norm_eq_abs]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul _ q.y,abs_of_nonneg (show 0 ≤ 1/(2*√r)*z by positivity),
      abs_of_nonneg (show 0 ≤ √r*z by positivity)]
    calc
      _ ≤ 1/(2*0.9)*1*1.2+1*1*(1:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  refine ⟨_,(hf.smooth.differentiable (by simp) (g 0)).hasFDerivAt.comp_hasDerivAt 0 hg,?_⟩
  have h := hf.small 1 (by decide) _ h1
  rw [norm_iteratedFDeriv_one,pow_one] at h
  rw [← Real.norm_eq_abs]
  exact ((ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul h h2 (norm_nonneg _) (by norm_num))).trans (by norm_num)

theorem small_rhs (hs : Small p q) (hr : r ∈ Icc (0.93:ℝ) 1)
    (hB : radial 0 r ∈ Icc (0:ℝ) 0.018) (hz : z ∈ Icc (0:ℝ) 1) (hp : 0 < P z p)
    (hf : Reference 1 a f) (ht : t ∈ Icc (0:ℝ) 1) (hζ : ∀ y, |f y| ≤ 1/10^37) :
    ∃ d, HasDerivAt (rhs f t r z p q) d 0 ∧ |rhs f t r z p q 0| ≤ 1e-34 ∧
      |d| ≤ 2e-13 := by
  obtain ⟨d,hd,hf₁⟩ := small_argument hs hr hz hf
  obtain ⟨hm,hu,hv⟩ := M_bounds hs hr hB hz hp
  have hq : line p q 0 = p := by simp [line]
  have h₀ : M (radial 0 (r+0)) z (line p q 0) ≠ 0 := by rw [add_zero,hq]; exact hm.ne'
  have hc := (((M_deriv r z p q).sqrt h₀).fun_pow 3)
  let m := M (radial 0 r) z p
  have hn : 0 < √m := Real.sqrt_pos.mpr hm
  have h₁ : √m ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num,hu.trans (by norm_num)⟩
  have h₂ : |t*√r| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg ht.1 (Real.sqrt_nonneg _))]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2).trans (Real.sqrt_le_one.mpr hr.2)
  have he : HasDerivAt (fun s => (√(M (radial 0 (r+s)) z (line p q s)))^3)
      (3/2*√m*changeM r z p q) 0 := by
    apply hc.congr_deriv
    rw [hq,add_zero,Nat.cast_ofNat]
    change 3*(√m)^2*(changeM r z p q/(2*√m)) = _
    field_simp
  have hr₀ : 0 < r := by linarith [hr.1]
  have hr' : HasDerivAt (fun s => t*√(r+s)) (t*(1/(2*√r))) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add r).sqrt (by simpa using hr₀.ne')).const_mul t
  have hr₁ : |t*(1/(2*√r))| ≤ 1 := by
    have hl : 0.9 ≤ √r := Real.le_sqrt_of_sq_le (by linarith [hr.1])
    rw [abs_of_nonneg (mul_nonneg ht.1 (by positivity))]
    apply (mul_le_of_le_one_left (by positivity) ht.2).trans
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hf₀ := hζ (r,√r*z*p.y)
  have hp' : |t*(1/(2*√r))*f (r,√r*z*p.y)+t*√r*d| ≤ 3.01e-15 := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul _ d]
    exact (add_le_add (mul_le_mul hr₁ hf₀ (abs_nonneg _) zero_le_one)
      (mul_le_mul h₂ hf₁ (abs_nonneg _) zero_le_one)).trans (by norm_num)
  refine ⟨_,(hr'.fun_mul hd).fun_mul he,?_,?_⟩
  · simp only [rhs,hq,add_zero,zero_mul]
    rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ 1*(1/10^37)*(4:ℝ)^3 := by unfold m at h₁; gcongr
      _ ≤ _ := by norm_num
  · apply (abs_add_le ..).trans
    simp only [hq,zero_mul,add_zero]
    rw [abs_mul,abs_pow,abs_of_nonneg (Real.sqrt_nonneg _),
      abs_mul (t*√r*f _),abs_mul (t*√r) (f _),abs_mul (3/2*√m),
      abs_of_nonneg (show 0 ≤ 3/2*√m by positivity)]
    calc
      _ ≤ 3.01e-15*4^3+1*(1/10^37)*(3/2*4*(10:ℝ)^9) := by
        unfold m at *
        gcongr
      _ ≤ _ := by norm_num

end Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
