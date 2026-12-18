import Submission.Lib.CliffordStripCommute
import Submission.Obl.Clifford__gaussianFirstBarrier.Splice
import Submission.Obl.Clifford__gaussianFirstBarrier.Cover

/-! ## Charge for a small prescribed curvature in the angular derivative test -/
open Set
open Submission.Lib.CliffordAngular.Angular (Function2 Jet)
open Submission.Lib.CliffordTriangle.Cylinder (radial)
open Submission.Lib.CliffordStripPrincipal hiding split
open Submission.Lib.CliffordStripVariation (line)
open Submission.Lib.CliffordStripDrive (Reference)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Angle

structure Small (p q : Jet) : Prop where
  y : |p.y| ≤ 1.2
  a : |p.a| ≤ 1
  b : |p.b| ≤ 0.4
  y' : |q.y| ≤ 0.4
  a' : |q.a| ≤ 200
  b' : |q.b| ≤ 200

variable {x : Inputs ℝ} {r z B t : ℝ} {p q : Jet} {a f : Function2}

theorem Limits.both (h : Limits x) : Small x.before x.initial ∧ Small x.after x.later := by
  have hy : |x.b| ≤ 1.16 := abs_le.mpr ⟨by linarith [h.height.1],
    by linarith [h.height.2,sq_nonneg x.z]⟩
  have hv : |x.v| ≤ 0.32 := by
    obtain ⟨u,hu,hv⟩ := h.v
    rw [hv,abs_mul,abs_of_nonneg h.angle.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.angle.2).trans
      (abs_le.mpr ⟨hu.1,hu.2.trans (by norm_num)⟩)
  have hk : |x.k| ≤ 12*10^7 := by rw [abs_of_nonneg (le_trans (by norm_num) h.price.1)]; exact h.price.2
  have hs := h.sign
  have ha := h.a
  have had := h.diff
  have hb := h.beta.2
  have hb' : |x.β| ≤ 1/10^6 := by rw [abs_of_nonneg (le_trans (by norm_num) h.beta.1)]; exact hb
  have hc := h.value
  have hd := h.az
  have he := h.e
  refine ⟨⟨hy.trans (by norm_num),ha.trans (by norm_num),hv.trans (by norm_num),
    hv.trans (by norm_num),hd.trans (by norm_num),he.trans (by norm_num)⟩,?_⟩
  have hw : |x.w'+x.k*x.w| ≤ 1/10^3 := by
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact (add_le_add h.slope (mul_le_mul hk hc (abs_nonneg _) (by norm_num))).trans (by norm_num)
  constructor
  all_goals
    simp only [Inputs.after,Inputs.later]
    apply (abs_add_le ..).trans
    simp only [abs_mul]
  · exact (add_le_add hy (mul_le_mul hs hc (abs_nonneg _) zero_le_one)).trans (by norm_num)
  · exact (add_le_add ha (mul_le_mul hs had (abs_nonneg _) zero_le_one)).trans (by norm_num)
  · exact (add_le_add hv (mul_le_mul hs hb' (abs_nonneg _) zero_le_one)).trans (by norm_num)
  · exact (add_le_add hv (mul_le_mul hs hw (abs_nonneg _) zero_le_one)).trans (by norm_num)
  · calc
      _ ≤ 20+1*(12*10^7*(1.2/10^6:ℝ)) := by gcongr
      _ ≤ _ := by norm_num
  · calc
      _ ≤ 14+1*(12*10^7*(1/10^6:ℝ)) := by gcongr
      _ ≤ _ := by norm_num

def variation (B z : ℝ) (p q : Jet) :=
  let u := 2*p.y*q.y
  let v := q.y+2*p.b+2*z*q.b
  let w := -2*z*p.y^4-4*z^2*p.y^3*q.y
  u*(P z p + (1-z^2)*(J z p)^2+B*z^2*h p*p.a^2)+
    h p*(w-2*z*(J z p)^2+(1-z^2)*2*J z p*v +
      B*(2*z*h p*p.a^2+z^2*u*p.a^2+z^2*h p*2*p.a*q.a))

theorem M_deriv (B z : ℝ) (p q : Jet) :
    HasDerivAt (fun u => M B (z+u) (line p q u)) (variation B z p q) 0 := by
  have id := hasDerivAt_id' (0:ℝ)
  have hz := id.const_add z
  have hy := (id.mul_const q.y).const_add p.y
  have ha := (id.mul_const q.a).const_add p.a
  have hb := (id.mul_const q.b).const_add p.b
  have hh := (hy.fun_pow 2).const_add 1
  have hp := ((hz.fun_pow 2).fun_mul (hy.fun_pow 4)).const_sub 1
  have hj := hy.fun_add ((hz.const_mul 2).fun_mul hb)
  have h₁ := ((hz.fun_pow 2).const_sub 1).fun_mul (hj.fun_pow 2)
  have h₂ := (((hz.fun_pow 2).const_mul B).fun_mul hh).fun_mul (ha.fun_pow 2)
  simp only [area_split,P,h,J,line]
  apply (hh.fun_mul ((hp.fun_add h₁).fun_add h₂)).congr_deriv
  norm_num [variation,P,h,J]
  left
  ring

theorem sizes (hs : Small p q) (hB : B ∈ Icc (0:ℝ) 0.018)
    (hz : z ∈ Icc (0:ℝ) 1) (hp : 0 < P z p) :
    0 < M B z p ∧ M B z p ≤ 16 ∧ |variation B z p q| ≤ 10^5 := by
  obtain ⟨hy,ha,hb,hy',ha',hb'⟩ := hs
  have hh : 0 < h p := by unfold h; positivity
  have hh' : h p ≤ 2.5 := by
    unfold h
    linarith [sq_le_sq.mpr (hy.trans (le_abs_self _))]
  have hn := hz.1
  have hz' := hz.2
  have hz2 : z^2 ≤ 1 := by nlinarith
  have ha2 : p.a^2 ≤ 1 := by linarith [sq_le_sq.mpr (ha.trans (le_abs_self _))]
  have hb₀ := hB.1
  have hb₁ := hB.2
  have hl : 0 ≤ 1-z^2 := sub_nonneg.mpr hz2
  have hl' : 1-z^2 ≤ 1 := sub_le_self _ (by positivity)
  have hj : |J z p| ≤ 2 := by
    unfold J
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*z)]
    linarith only [hy,hb,mul_le_of_le_one_left (abs_nonneg p.b) hz']
  have hj' : (J z p)^2 ≤ 4 := by linarith only [sq_le_sq.mpr (hj.trans (le_abs_self _))]
  have hu : |2*p.y*q.y| ≤ 1 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 2*1.2*(0.4:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have hv : |q.y+2*p.b+2*z*q.b| ≤ 500 := by
    apply (abs_add_le ..).trans
    apply (add_le_add (abs_add_le ..) le_rfl).trans
    simp only [abs_mul,abs_of_nonneg hn,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 0.4+2*0.4+2*1*(200:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have hw : |-2*z*p.y^4-4*z^2*p.y^3*q.y| ≤ 10 := by
    apply (abs_sub ..).trans
    simp only [abs_mul,abs_pow,abs_neg,abs_of_nonneg hn,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by norm_num : (0:ℝ)<4)]
    calc
      _ ≤ 2*1*1.2^4+4*1^2*1.2^3*(0.4:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have hp' : P z p ≤ 1 := sub_le_self _ (by positivity)
  have hd : P z p+(1-z^2)*(J z p)^2+B*z^2*h p*p.a^2 ≤ 6 := by
    calc
      _ ≤ 1+1*4+0.018*1*2.5*(1:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have hd' : 0 ≤ P z p+(1-z^2)*(J z p)^2+B*z^2*h p*p.a^2 := by positivity
  have hx : |2*z*h p*p.a^2+z^2*(2*p.y*q.y)*p.a^2+z^2*h p*2*p.a*q.a| ≤ 1100 := by
    apply (abs_add_le ..).trans
    apply (add_le_add (abs_add_le ..) le_rfl).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*z*h p*p.a^2),abs_mul,abs_mul,
      abs_of_nonneg (sq_nonneg z),abs_of_nonneg (sq_nonneg p.a),
      abs_mul _ q.a,abs_mul _ p.a,abs_of_nonneg (by positivity : 0 ≤ z^2*h p*2)]
    calc
      _ ≤ 2*1*2.5*1+1*1*1+1*2.5*2*1*(200:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  rw [area_split]
  refine ⟨by positivity, (mul_le_mul hh' hd hd' (by norm_num)).trans (by norm_num),?_⟩
  unfold variation
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg hd',abs_mul (h p),abs_of_pos hh]
  apply (add_le_add (mul_le_mul hu hd hd' zero_le_one) <|
    mul_le_mul_of_nonneg_left (abs_add_le ..) hh.le).trans
  apply (add_le_add le_rfl <| mul_le_mul_of_nonneg_left
    (add_le_add (abs_add_le ..) le_rfl) hh.le).trans
  apply (add_le_add le_rfl <| mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (abs_sub ..) le_rfl) le_rfl) hh.le).trans
  rw [abs_of_nonneg (show 0 ≤ 2*z*(J z p)^2 by positivity),abs_mul _ (q.y+2*p.b+2*z*q.b),abs_mul _ (J z p),
    abs_of_nonneg (show 0 ≤ (1-z^2)*2 by positivity),abs_mul B,abs_of_nonneg hb₀]
  calc
    _ ≤ 1*6+2.5*(10+2*1*4+1*2*2*500+0.018*(1100:ℝ)) := by gcongr
    _ ≤ _ := by norm_num

def rhs (f : Function2) (t r z : ℝ) (p q : Jet) (s : ℝ) :=
  t*√r * f (r,√r*(z+s)*(p.y+s*q.y)) * (√(M (radial 0 r) (z+s) (line p q s)))^3

theorem small_argument (hs : Small p q) (hr : r ∈ Ioc (0:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) (hf : Reference 1 a f) :
    ∃ d : ℝ, HasDerivAt (fun s => f (r,√r*(z+s)*(p.y+s*q.y))) d 0 ∧
      |f (r,√r*z*p.y)| ≤ 1/10^20 ∧ |d| ≤ 2/10^15 := by
  let g := fun s : ℝ => ((r,√r*(z+s)*(p.y+s*q.y)) : ℝ × ℝ)
  let v : ℝ × ℝ := (0,√r*p.y+√r*z*q.y)
  have id := hasDerivAt_id' (0:ℝ)
  have hg : HasDerivAt g v 0 := by
    apply (hasDerivAt_const (0:ℝ) r).prodMk
    apply (((id.const_add z).const_mul (√r)).fun_mul ((id.mul_const q.y).const_add p.y)).congr_deriv
    simp
  have h0 : g 0 = (r,√r*z*p.y) := by simp [g]
  have ha := Real.sqrt_nonneg r
  have hb := Real.sqrt_le_one.mpr hr.2
  have hc := hz.1
  have hd := hz.2
  have he := hs.y
  have he' := hs.y'
  have h1 : ‖g 0‖ ≤ 2 := by
    rw [h0,Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_of_pos hr.1,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg (show 0 ≤ √r*z by positivity)]
    exact ⟨hr.2.trans (by norm_num), by
      calc
        _ ≤ 1*1*(1.2:ℝ) := by gcongr
        _ ≤ _ := by norm_num⟩
  have h2 : ‖v‖ ≤ 2 := by
    rw [Prod.norm_def,max_le_iff]
    refine ⟨by simp [v],?_⟩
    change ‖√r*p.y+√r*z*q.y‖ ≤ _
    rw [Real.norm_eq_abs]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (show 0 ≤ √r*z by positivity)]
    calc
      _ ≤ 1*1.2+1*1*(0.4:ℝ) := by gcongr
      _ ≤ _ := by norm_num
  refine ⟨_,(hf.smooth.differentiable (by simp) (g 0)).hasFDerivAt.comp_hasDerivAt 0 hg,?_,?_⟩
  · have h := hf.small 0 (by decide) _ h1
    rwa [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,h0] at h
  · have h := hf.small 1 (by decide) _ h1
    rw [norm_iteratedFDeriv_one,pow_one] at h
    rw [← Real.norm_eq_abs]
    exact ((ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul h h2 (norm_nonneg _) (by norm_num))).trans (by norm_num)

theorem small_rhs (hs : Small p q) (hr : r ∈ Ioc (0:ℝ) 1)
    (hB : radial 0 r ∈ Icc (0:ℝ) 0.018) (hz : z ∈ Icc (0:ℝ) 1) (hp : 0 < P z p)
    (hf : Reference 1 a f) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ d, HasDerivAt (rhs f t r z p q) d 0 ∧ |rhs f t r z p q 0| ≤ 1/10^18 ∧
      |d| ≤ 1/10^11 := by
  obtain ⟨d,hd,hf₀,hf₁⟩ := small_argument hs hr hz hf
  obtain ⟨hm,hu,hv⟩ := sizes hs hB hz hp
  have hq : line p q 0 = p := by simp [line]
  have h₀ : M (radial 0 r) (z+0) (line p q 0) ≠ 0 := by rw [add_zero,hq]; exact hm.ne'
  have hc := (((M_deriv (radial 0 r) z p q).sqrt h₀).fun_pow 3)
  let m := M (radial 0 r) z p
  have hn : 0 < √m := Real.sqrt_pos.mpr hm
  have h₁ : √m ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num,hu.trans (by norm_num)⟩
  have h₂ : |t*√r| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg ht.1 (Real.sqrt_nonneg _))]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2).trans (Real.sqrt_le_one.mpr hr.2)
  have he : HasDerivAt (fun s => (√(M (radial 0 r) (z+s) (line p q s)))^3)
      (3/2*√m*variation (radial 0 r) z p q) 0 := by
    apply hc.congr_deriv
    rw [hq,add_zero,Nat.cast_ofNat]
    change 3*(√m)^2*(variation (radial 0 r) z p q/(2*√m)) = _
    field_simp
  refine ⟨_,(hd.const_mul (t*√r)).fun_mul he,?_,?_⟩
  · simp only [rhs,hq,add_zero,zero_mul]
    rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ 1*(1/10^20)*(4:ℝ)^3 := by unfold m at h₁; gcongr
      _ ≤ _ := by norm_num
  · apply (abs_add_le ..).trans
    simp only [hq,zero_mul,add_zero]
    rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (Real.sqrt_nonneg _),
      abs_mul (t*√r*f _),abs_mul (t*√r) (f _),abs_mul (3/2*√m),
      abs_of_nonneg (show 0 ≤ 3/2*√m by positivity)]
    calc
      _ ≤ 1*(2/10^15)*4^3+1*(1/10^20)*(3/2*4*(10:ℝ)^5) := by
        unfold m at *
        gcongr
      _ ≤ _ := by norm_num

theorem cost_bound {σ k h J d d' g g' : ℝ}
    (hs : |σ| ≤ 1) (hz : z ∈ Icc (0:ℝ) 1) (hk : k ∈ Icc (8*10^7:ℝ) (12*10^7))
    (hh : 0 < h) (hu : h ≤ 40) (hv : |J| ≤ 10^6)
    (hd : |d| ≤ 1/10^11) (hd' : |d'| ≤ 1/10^11)
    (hg : |g| ≤ 1/10^18) (hg' : |g'| ≤ 1/10^18) :
    σ*(z*h*(d-d') - (h+z*(k*h+J))*(g-g')) < 1/10^6 := by
  have h₁ := hz.1
  have h₂ := hz.2
  have h₃ : 0 ≤ k := le_trans (by norm_num) hk.1
  have h₄ := hk.2
  have h₅ : |h+z*(k*h+J)| ≤ 10^10 := by
    apply (abs_add_le ..).trans
    rw [abs_of_pos hh,abs_mul,abs_of_nonneg h₁]
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_add_le ..) h₁)).trans
    rw [abs_of_nonneg (show 0 ≤ k*h by positivity)]
    calc
      _ ≤ 40+1*(12*10^7*40+(10:ℝ)^6) := by gcongr
      _ ≤ _ := by norm_num
  apply lt_of_le_of_lt (le_abs_self _)
  rw [abs_mul]
  apply lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hs)
  apply lt_of_le_of_lt (abs_sub ..)
  rw [abs_mul,abs_mul _ (g-g'),abs_of_nonneg (show 0 ≤ z*h by positivity)]
  have ha := (abs_sub d d').trans (add_le_add hd hd')
  have hb := (abs_sub g g').trans (add_le_add hg hg')
  calc
    _ ≤ 1*40*(1/10^11+1/10^11)+10^10*(1/(10:ℝ)^18+1/10^18) := by gcongr
    _ < _ := by norm_num

end Submission.Obl.Clifford__gaussianFirstBarrier.Angle
