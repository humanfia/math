import Submission.Lib.CliffordStripDrive
import Submission.Lib.CliffordEnergy
import Submission.Lib.CliffordWindowChart

/-! # Quantitative sampling and interpolation for the strip mass

Work in the max norm on the closed triangle. The mass can control a variation
close to the axis even though the weight vanishes there. We choose a box of
strip coordinates on one side of the axis. The radial weight is bounded
below away from the outer face.
-/

open MeasureTheory Set Filter
open scoped ContDiff
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordWindow (rho strip)
open Submission.Lib.CliffordEnergy (weight weight_eq weight_cont)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordAngular.Angular (Function2)

noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordStripMass

abbrev Point := ℝ × ℝ

variable {V : ℝ × ℝ → ℝ} {p : Point} {r q d : ℝ}

def density (V : Function2) (p : Point) : ℝ :=
  weight p.1 * ((p.1 * p.2) * V (p.1,p.1*p.2))^2

theorem mass_eq (V : Function2) : mass V = ∫ p in strip, density V p := by
  apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
  intro x hx
  dsimp only [density]
  rw [weight_eq hx.1.2]
  ring

theorem integrable (hv : Continuous V) : IntegrableOn (density V) strip := by
  have hc : Continuous (density V) := by
    delta density
    have hw := weight_cont
    fun_prop
  exact (hc.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioo_subset_Icc_self
      Ioo_subset_Icc_self)

theorem density_nonneg (V : Function2) (hp : p ∈ strip) : 0 ≤ density V p := by
  have h : 0 < 2 * (1 - p.1) := mul_pos (by norm_num) (sub_pos.mpr hp.1.2)
  rw [density,weight_eq hp.1.2]
  delta rho
  positivity

private theorem exp_bound {x : ℝ} (hx : 1/6 ≤ x) (hu : x ≤ 3) :
    Real.exp x ≤ 9*x := by
  have hl : Real.exp (1/6) ≤ 9*(1/6) := by
    apply (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    norm_num
  have hr : Real.exp 3 ≤ 9*3 := by
    have e := Real.exp_nat_mul 1 3
    simp only [Nat.cast_ofNat,mul_one] at e
    rw [e]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le
      (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) 3).trans (by norm_num)
  let a := (3-x) * 6/17
  let b := (x-1/6) * 6/17
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have h := convexOn_exp.2 (mem_univ (1/6)) (mem_univ 3) ha hb
    (by dsimp [a,b]; ring)
  simp only [smul_eq_mul] at h
  rw [show a*(1/6)+b*3=x by dsimp [a,b]; ring] at h
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hl ha)
    (mul_le_mul_of_nonneg_left hr hb)).trans (by dsimp [a,b]; apply le_of_eq; ring))

theorem weight_lower (hr : 0 ≤ r) (hu : r ≤ 17/18) : 1/27 ≤ weight r := by
  let t := 2*(1-r)
  have ht : 0 < t := by dsimp [t]; linarith
  have hl : 1/6 ≤ t⁻¹/3 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3), le_inv_comm₀ (by norm_num) ht]
    dsimp [t]
    norm_num
    linarith
  have hh : t⁻¹/3 ≤ 3 := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3), inv_le_comm₀ ht (by norm_num)]
    dsimp [t]
    norm_num
    linarith
  have hb : Real.exp (t⁻¹/3) * t ≤ 3 := by
    rw [← le_div_iff₀ ht]
    apply (exp_bound hl hh).trans
    field_simp
    norm_num
  have hc := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le ht.le) hb 3
  rw [mul_pow,← Real.exp_nat_mul,show (↑(3:ℕ):ℝ)*(t⁻¹/3)=t⁻¹ by norm_num; ring] at hc
  rw [weight_eq (by linarith)]
  change 1/27 ≤ Real.exp (-t⁻¹) / t^3
  rw [Real.exp_neg, inv_eq_one_div]
  field_simp
  rw [one_div]
  linarith

theorem nonneg (V : ℝ × ℝ → ℝ) : 0 ≤ mass V := by
  rw [mass_eq]
  exact setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_Ioo)
    (fun p hp => density_nonneg _ hp)

private def box (r q d : ℝ) : Set Point :=
  Ioo r (r+d) ×ˢ Ioo ((q+d)/r) ((q+2*d)/r)

private theorem size (hd : 0 < d) (hr : 0 < r) (hu : r ≤ 1) :
    d^2 ≤ volume.real (box r q d) := by
  have he : volume.real (box r q d) =
      volume.real (Ioo r (r+d)) * volume.real (Ioo ((q+d)/r) ((q+2*d)/r)) := by
    change (Measure.prod (volume : Measure ℝ) volume _).toReal = _
    rw [box,Measure.prod_prod,ENNReal.toReal_mul]
    rfl
  rw [he,Real.volume_real_Ioo,Real.volume_real_Ioo,
    add_sub_cancel_left,← sub_div,show q+2*d-(q+d) = d by ring,
    max_eq_left hd.le,max_eq_left (div_pos hd hr).le,sq]
  exact mul_le_mul_of_nonneg_left (le_div_self hd.le hr hu) hd.le

private theorem box_prop (_hd : 0 < d) (hq : 0 ≤ q) (hm : q+2*d ≤ r) (hr : r+d ≤ 17/18)
    (hp : p ∈ box r q d) :
    p ∈ strip ∧ p.1 ≤ 17/18 ∧ d ≤ p.1*p.2 ∧ ‖(p.1,p.1*p.2) - (r,q)‖ ≤ 3*d := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hp
  have hr0 : 0 < r := by linarith
  have h₅ : 0 < p.2 := (div_pos (by linarith) hr0).trans h₃
  have h₆ := h₄.trans_le ((div_le_one hr0).mpr hm)
  have hz := (div_lt_iff₀ hr0).mp h₃
  have hz' := (lt_div_iff₀ hr0).mp h₄
  have hlo := mul_le_mul_of_nonneg_right h₁.le h₅.le
  have hhi := mul_le_of_le_one_right (sub_nonneg.mpr h₁.le) h₆.le
  refine ⟨⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩, by linarith,
    by nlinarith, ?_⟩
  rw [Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff,abs_le]
  constructor <;> constructor <;> linarith

theorem sample_pos (hv : Continuous V) (hd : 0 < d)
    (hq : 0 ≤ q) (hm : q+2*d ≤ r) (hr : r+d ≤ 17/18)
    {S : ℝ} (hs : 0 ≤ S) (hb : mass V < d^4 * S^2 / 27) :
    ∃ y ∈ domain, ‖y - (r,q)‖ ≤ 3*d ∧ |V y| ≤ S := by
  by_contra! h
  have hr0 : 0 < r := by linarith
  have hw {x : Point} := box_prop (p := x) hd hq hm hr
  have hsub : box r q d ⊆ strip := fun x hx => (hw hx).1
  have hlow (x : Point) (hx : x ∈ box r q d) : 1/27 * (d*S)^2 ≤ density V x := by
    obtain ⟨hp,ht,ha,hc⟩ := hw hx
    have ha' : 0 < x.1*x.2 := hd.trans_le ha
    have hy : (x.1,x.1*x.2) ∈ domain :=
      ⟨(abs_of_pos ha').trans_le (mul_le_of_le_one_right hp.1.1.le hp.2.2.le),hp.1.2.le⟩
    apply mul_le_mul (weight_lower hp.1.1.le ht) _ (sq_nonneg _) ((by norm_num : (0:ℝ) ≤ 1/27).trans
      (weight_lower hp.1.1.le ht))
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (mul_nonneg hd.le hs), abs_mul, abs_of_pos ha']
    exact mul_le_mul ha (h _ hy hc).le hs ha'.le
  have hi := integrable hv
  have hfi := hi.mono_set hsub
  have hfin : volume (box r q d) ≠ ⊤ :=
    ((measure_mono (hsub.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  have hl := setIntegral_mono_on (integrableOn_const hfin) hfi
    (measurableSet_Ioo.prod measurableSet_Ioo) hlow
  have hu := setIntegral_mono_set hi
    ((ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono
      (fun _ hp => density_nonneg V hp)) (Eventually.of_forall hsub)
  rw [mass_eq] at hb
  rw [setIntegral_const,smul_eq_mul] at hl
  exact hb.not_ge (calc
    _ = d^2 * (1/27 * (d*S)^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (size hd hr0 (by linarith))
      (by positivity : (0:ℝ) ≤ 1/27 * (d*S)^2)).trans (hl.trans hu))

/-- The off-axis sample reflected to either half of the triangle. -/
theorem sample (hv : Amplitude V) (hd : 0 < d)
    (hm : |p.2|+2*d ≤ p.1) (hr : p.1+d ≤ 17/18)
    {S : ℝ} (hs : 0 ≤ S) (hb : mass V < d^4 * S^2 / 27) :
    ∃ y ∈ domain, ‖y - p‖ ≤ 3*d ∧ |V y| ≤ S := by
  obtain ⟨⟨s,z⟩,hy,hc,hh⟩ := sample_pos hv.1.continuous hd (abs_nonneg _) hm hr hs hb
  rcases le_total 0 p.2 with hp|hp
  · rw [abs_of_nonneg hp] at hc
    exact ⟨_,hy,hc,hh⟩
  rw [abs_of_nonpos hp] at hc
  refine ⟨(s,-z),⟨?_,hy.2⟩,?_,by rw [hv.2]; exact hh⟩
  · exact (abs_neg z).trans_le hy.1
  · simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] at hc ⊢
    rwa [show -z-p.2 = -(z - -p.2) by ring,abs_neg]

/-- At the given mass threshold these boxes give a sample with amplitude
at most 1.3 × 10⁻⁹ within distance 0.006. -/
theorem small_sample (hv : Amplitude V) (hb : mass V ≤ 1/10^30)
    (hm : |p.2| + 0.004 ≤ p.1) (hr : p.1 ≤ 0.942) :
    ∃ y ∈ domain, ‖y - p‖ ≤ 0.006 ∧ |V y| ≤ 1.3e-9 := by
  convert sample hv (show (0:ℝ) < 0.002 by norm_num) (p := p)
    (by linarith) (by linarith) (show (0:ℝ) ≤ 1.3e-9 by norm_num)
    (hb.trans_lt (by norm_num)) using 4
  norm_num

/-- Leave a margin `a` on the sloping edges and `b` on the outer edge. -/
def inside (a b : ℝ) : Set Point :=
  {y | |y.2| + a ≤ y.1 ∧ y.1 ≤ 1-b}

variable {a b h B K R : ℝ}

theorem inside_sub (ha : 0 ≤ a) (hb : 0 ≤ b) : inside a b ⊆ domain := by
  intro y hy
  obtain ⟨hs,hr⟩ := hy
  exact ⟨by linarith, by linarith⟩

/-- A full ball in the smaller triangle within a controlled distance
of an arbitrary boundary or interior point. -/
theorem probe (hp : p ∈ domain) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : 0 ≤ h) (hs : 3*h+a+b ≤ 1) :
    ∃ c : Point, ∀ w : Point, ‖w‖ ≤ h →
      c+w ∈ inside a b ∧ ‖c+w-p‖ ≤ 4*h+a+b := by
  let s := 3*h+a+b
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs1 : 0 ≤ 1-s := sub_nonneg.mpr hs
  refine ⟨((1-s)*p.1+(2*h+a),(1-s)*p.2),fun w hw => ?_⟩
  have hp0 : 0 ≤ p.1 := (abs_nonneg _).trans hp.1
  have hp1 : p.1 ≤ 1 := hp.2
  have hp2 := abs_le.mp hp.1
  have h1 := mul_le_mul_of_nonneg_left hp1 hs1
  have h2 := mul_le_mul_of_nonneg_left hp2.2 hs1
  have h3 := mul_le_mul_of_nonneg_left hp2.1 hs1
  have h4 := mul_le_mul_of_nonneg_left hp1 hs0
  have h5 := mul_nonneg hs0 hp0
  have h6 := mul_le_mul_of_nonneg_left hp2.1 hs0
  have h7 := mul_le_mul_of_nonneg_left hp2.2 hs0
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le] at hw
  change (|_ + w.2| + a ≤ _ ∧ _) ∧ _
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le] 
  have he : s = 3*h+a+b := rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith
  · linarith
  · constructor <;> constructor <;> linarith

variable (hc : Convex ℝ domain)

include hc in
theorem derivative_probe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Point → E} (hf : Differentiable ℝ F) (hp : p ∈ domain)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h) (hs : 3*h+a+b ≤ 1)
    (hfB : ∀ y ∈ inside a b, ‖F y‖ ≤ B)
    (ho : ∀ y ∈ domain, ‖y-p‖ ≤ 4*h+a+b → ‖fderiv ℝ F y - fderiv ℝ F p‖ ≤ K) :
    h * ‖fderiv ℝ F p‖ ≤ B + h * K := by
  obtain ⟨c,hw⟩ := probe hp ha hb hh.le hs
  have hB : 0 ≤ B := (norm_nonneg _).trans (hfB _ (hw 0 (by simpa using hh.le)).1)
  have hK : 0 ≤ K := (norm_nonneg _).trans (ho p hp (by rw [sub_self,norm_zero]; positivity))
  rw [mul_comm,← le_div_iff₀ hh]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let w := h • v
  have hn : ‖w‖ = h := by simp [w,norm_smul,hv,abs_of_pos hh]
  obtain ⟨hp₁,hp₂⟩ := hw (-w) (by rw [norm_neg,hn])
  obtain ⟨hq₁,hq₂⟩ := hw w hn.le
  let T := domain ∩ Metric.closedBall p (4*h+a+b)
  have hT : Convex ℝ T := hc.inter (convex_closedBall _ _)
  have hP : c+-w ∈ T :=
    ⟨inside_sub ha hb hp₁,Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩
  have hQ : c+w ∈ T :=
    ⟨inside_sub ha hb hq₁,Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩
  have he := hT.norm_image_sub_le_of_norm_fderiv_le' (φ := fderiv ℝ F p)
    (fun x _ => hf x) (fun x (hx : x ∈ T) => ho x hx.1 (by
      rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hx.2)) hP hQ
  have ha' := norm_le_norm_add_norm_sub (F (c+w) - F (c+-w))
    (fderiv ℝ F p (c+w-(c+-w)))
  have hlt := ha'.trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hfB _ hq₁) (hfB _ hp₁))) he)
  have he' : c+w-(c+-w) = (2*h) • v := by dsimp [w]; module
  rw [he',map_smul,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*h),hv]
    at hlt
  rw [le_div_iff₀ hh]
  linarith

include hc in
theorem value_inside (hv : Amplitude V) (hm : mass V ≤ 1/10^30)
    (hB : ∀ x ∈ domain, ‖fderiv ℝ V x‖ ≤ B)
    (hp : p ∈ inside 0.004 0.058) :
    ‖V p‖ ≤ 1.3e-9 + 0.006 * B := by
  obtain ⟨y,hy,hd,hs⟩ := small_sample hv hm hp.1 (by linarith [hp.2])
  have hp' := inside_sub (by norm_num) (by norm_num) hp
  have hh := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hv.1.differentiable (by simp) x) hB hp' hy
  rw [← Real.norm_eq_abs] at hs
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB y hy)
  exact (norm_le_norm_add_norm_sub (V y) (V p)).trans
    (add_le_add hs (hh.trans (by rw [mul_comm]; gcongr)))

include hc in
theorem value (hv : Amplitude V) (hm : mass V ≤ 1/10^30)
    (hB : ∀ x ∈ domain, ‖fderiv ℝ V x‖ ≤ B)
    (hp : p ∈ domain) :
    ‖V p‖ ≤ 1.3e-9 + 0.068 * B := by
  obtain ⟨y,hy⟩ := probe hp (show (0:ℝ) ≤ 0.004 by norm_num)
    (show (0:ℝ) ≤ 0.058 by norm_num) le_rfl (by norm_num)
  obtain ⟨hu,hd⟩ := hy 0 (by simp)
  have h0 := value_inside hc hv hm hB hu
  have hh := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hv.1.differentiable (by simp) x) hB hp
      (inside_sub (by norm_num) (by norm_num) hu)
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB p hp)
  have H := hh.trans (mul_le_mul_of_nonneg_left hd hb)
  linarith only [H,h0,norm_le_norm_add_norm_sub (V (y+0)) (V p)]

include hc in
/-- The amplitude oscillation on a compact core controls all first derivatives
as soon as the oscillation of the derivative on short segments is bounded. -/
theorem gradient (hv : Amplitude V) (hm : mass V ≤ 1/10^30)
    (hB : ∀ x ∈ domain, ‖fderiv ℝ V x‖ ≤ B)
    (hp : p ∈ domain)
    (ho : ∀ y ∈ domain, ‖y-p‖ ≤ 0.162 → ‖fderiv ℝ V y - fderiv ℝ V p‖ ≤ K) :
    ‖fderiv ℝ V p‖ ≤ 5.2e-8 + 0.24 * B + K := by
  have h := derivative_probe hc (hv.1.differentiable (by simp)) hp
    (by norm_num) (by norm_num) (show (0:ℝ) < 0.025 by norm_num) (by norm_num)
    (fun _ hy => value_inside hc hv hm hB hy)
    (fun y hy hd => ho y hy (by linarith))
  linarith

include hc in
theorem higher (hv : Amplitude V) {n : ℕ}
    (hB : ∀ x ∈ domain, ‖iteratedFDeriv ℝ n V x‖ ≤ B)
    (hp : p ∈ domain) (hh : 0 < h) (hu : 3*h ≤ 1)
    (ho : ∀ y ∈ domain, ‖y-p‖ ≤ 4*h →
      ‖iteratedFDeriv ℝ (n+1) V y - iteratedFDeriv ℝ (n+1) V p‖ ≤ K) :
    h * ‖iteratedFDeriv ℝ (n+1) V p‖ ≤ B + h * K := by
  have hf : Differentiable ℝ (iteratedFDeriv ℝ n V) :=
    hv.1.differentiable_iteratedFDeriv (m := n) (by exact_mod_cast ENat.natCast_lt_top n)
  rw [← norm_fderiv_iteratedFDeriv]
  apply derivative_probe hc hf hp (show (0:ℝ) ≤ 0 from le_rfl) le_rfl
    hh (by linarith) (fun y hy => hB y (inside_sub le_rfl le_rfl hy))
  intro y hy hd
  have H := ho y hy (by linarith)
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, Function.comp_apply,
    ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map] at H
  exact H

include hc in
/-- A sufficient estimate retaining only the top two orders. -/
theorem slow_of_high (hv : Amplitude V) (hm : mass V ≤ 1/10^30)
    (h₂ : ∀ x ∈ domain, ‖iteratedFDeriv ℝ 2 V x‖ ≤ 2e-6)
    (h₃ : ∀ x ∈ domain, ‖iteratedFDeriv ℝ 3 V x‖ ≤ 50) : Slow V := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ V) := hv.1.fderiv_right (by simp)
  obtain ⟨x,hx,hmax⟩ := Submission.Lib.CliffordWindowChart.compact.exists_isMaxOn
    ⟨(0,0),by constructor <;> norm_num⟩ hf.continuous.norm.continuousOn
  have he (y) (hy : y ∈ domain) : ‖fderiv ℝ (fderiv ℝ V) y‖ ≤ 2e-6 := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h₂ _ hy
  have hM (y) (hy : y ∈ domain) : ‖fderiv ℝ V y‖ ≤ ‖fderiv ℝ V x‖ := hmax hy
  have hG := gradient hc hv hm hM hx (K := 2e-6 * 0.162)
    (fun y hy hd => (hc.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable (by simp) z) he hx hy).trans
        (mul_le_mul_of_nonneg_left hd (by norm_num)))
  have h₁ (y) (hy : y ∈ domain) : ‖fderiv ℝ V y‖ ≤ 5e-7 := (hM y hy).trans (by linarith)
  intro j hj y hy
  interval_cases j
  · rw [norm_iteratedFDeriv_zero]
    exact (value hc hv hm h₁ hy).trans (by delta allowance; norm_num)
  · rw [norm_iteratedFDeriv_one]
    exact (h₁ y hy).trans (by delta allowance; norm_num)
  · exact (h₂ y hy).trans (by delta allowance; norm_num)
  · exact (h₃ y hy).trans (by delta allowance; norm_num)

variable {k : ℕ} {f A : Function2} {t : ℝ}

theorem linearized_smul (hl : Linearized k f t A V 1) (d : ℝ) :
    Linearized k f t A (d • V) d := by
  refine ⟨⟨contDiff_const.smul hl.1.1,fun r q => ?_⟩,fun p hp => ?_⟩
  · simp only [Pi.smul_apply,hl.1.2]
  · have h := deriv_comp_mul_left d
      (fun u : ℝ => defect k f (t + u*1) (A + u • V) p) 0
    rw [mul_zero,hl.2 p hp,smul_zero] at h
    simp only [mul_one] at h
    simp only [smul_smul, mul_comm _ d]
    exact h

theorem mass_smul (V : Function2) (d : ℝ) : mass (d • V) = d^2 * mass V := by
  rw [mass_eq, mass_eq, ← integral_const_mul]
  congr 1
  ext x
  simp only [density,Pi.smul_apply,smul_eq_mul]
  ring

/-- If a driven solution violates the desired bound, normalize by the
largest ratio of a jet norm to its permitted size. -/
theorem normalize (hl : Linearized k f t A V 1) (hm : mass V ≤ 1/10^30)
    (h : ¬ Slow V) :
    ∃ d ∈ Ioo (0:ℝ) 1, ∃ U, Linearized k f t A U d ∧ mass U ≤ d^2/10^30 ∧
      Slow U ∧ ∃ j ≤ 3, ∃ p ∈ domain, ‖iteratedFDeriv ℝ j U p‖ = allowance j / 2 := by
  let ratio (p : ℕ × Point) := ‖iteratedFDeriv ℝ p.1 V p.2‖ / (allowance p.1 / 2)
  have hratio : Continuous ratio := by
    rw [continuous_prod_of_discrete_left]
    intro n
    exact (hl.1.1.continuous_iteratedFDeriv (m := n) (by simp)).norm.div_const (allowance n / 2)
  obtain ⟨⟨j,x⟩,⟨hj,hx⟩,hmax⟩ :=
    ((finite_Iic 3).isCompact.prod Submission.Lib.CliffordWindowChart.compact).exists_isMaxOn
      ⟨(0,0),by simp [domain]⟩ hratio.continuousOn
  let M := ratio (j,x)
  have hp (n : ℕ) : 0 < allowance n / 2 := by delta allowance; positivity
  have hM (i : ℕ) (hi : i ≤ 3) (y) (hy : y ∈ domain) :
      ‖iteratedFDeriv ℝ i V y‖ ≤ M * (allowance i / 2) :=
    (div_le_iff₀ (hp i)).mp (hmax (show (i,y) ∈ Iic 3 ×ˢ domain from ⟨hi,hy⟩))
  have he : 1 < M := by
    by_contra! he
    exact h (fun i hi y hy => (hM i hi y hy).trans
      (mul_le_of_le_one_left (hp i).le he))
  have hpos : 0 < M := by linarith
  have hs (i : ℕ) (y : Point) : ‖iteratedFDeriv ℝ i (M⁻¹ • V) y‖ =
      M⁻¹ * ‖iteratedFDeriv ℝ i V y‖ := by
    rw [iteratedFDeriv_const_smul_apply (hl.1.1.contDiffAt.of_le (by simp)),norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hpos).le]
  refine ⟨M⁻¹,⟨inv_pos.mpr hpos,inv_lt_one_of_one_lt₀ he⟩,_,linearized_smul hl _,?_,?_,
    j,hj,x,hx,?_⟩
  · rw [mass_smul]
    exact (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans (by apply le_of_eq; ring)
  · intro i hi y hy
    rw [hs,inv_mul_le_iff₀ hpos]
    exact hM i hi y hy
  · rw [hs,← mul_right_inj' hpos.ne',← mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul]
    exact (div_mul_cancel₀ _ (hp j).ne').symm

def radius (j : ℕ) : ℝ := if j = 1 then 0.162 else 0.0008

/-- At order j the norm has reached the permitted size and the jet
changes by almost half that much within distance `radius j`. -/
def Peak (U : Function2) (j : ℕ) (x : Point) : Prop :=
  ‖iteratedFDeriv ℝ j U x‖ = allowance j / 2 ∧
    ∃ y ∈ domain, ‖y-x‖ ≤ radius j ∧
      0.24 * allowance j < ‖iteratedFDeriv ℝ j U y - iteratedFDeriv ℝ j U x‖

theorem diff_one (V : Function2) (x y : Point) :
    ‖iteratedFDeriv ℝ 1 V y - iteratedFDeriv ℝ 1 V x‖ =
    ‖fderiv ℝ V y - fderiv ℝ V x‖ := by
  rw [iteratedFDeriv_succ_eq_comp_right (n := 0),
    iteratedFDeriv_succ_eq_comp_right (n := 0),Function.comp_apply, Function.comp_apply,
    ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map,
    iteratedFDeriv_zero_eq_comp,Function.comp_apply, Function.comp_apply,
    ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]

include hc in
/-- Any violation yields an already bounded solution with a peak at
positive order, small values, and a detectable change of the jet. -/
theorem obstruction (hl : Linearized k f t A V 1) (hm : mass V ≤ 1/10^30)
    (h : ¬ Slow V) :
    ∃ d ∈ Ioo (0:ℝ) 1, ∃ U, Linearized k f t A U d ∧ mass U ≤ d^2/10^30 ∧
      Slow U ∧ (∀ y ∈ domain, ‖U y‖ ≤ 3.53e-8) ∧
      (∀ y ∈ inside 0.004 0.058, ‖U y‖ ≤ 4.3e-9) ∧
      ∃ j ∈ Icc 1 3, ∃ x ∈ domain, Peak U j x := by
  obtain ⟨d,hd,U,hu,hb,hs,j,hj,x,hx,he⟩ := normalize hl hm h
  have hb' : mass U ≤ 1/10^30 :=
    hb.trans (by gcongr; nlinarith [hd.1,hd.2])
  have h₁ (y) (hy : y ∈ domain) : ‖fderiv ℝ U y‖ ≤ 5e-7 := by
    rw [← norm_iteratedFDeriv_one]
    exact (hs 1 (by decide) y hy).trans (by delta allowance; norm_num)
  have h₀ (y) (hy : y ∈ domain) : ‖U y‖ ≤ 3.53e-8 :=
    (value hc hu.1 hb' h₁ hy).trans (by norm_num)
  have hpos : 1 ≤ j := by
    by_contra! hn
    have : j = 0 := by omega
    subst j
    rw [norm_iteratedFDeriv_zero] at he
    delta allowance at he
    norm_num at he
    rw [← Real.norm_eq_abs] at he
    linarith [h₀ _ hx]
  refine ⟨d,hd,U,hu,hb,hs,h₀,fun y hy =>
    (value_inside hc hu.1 hb' h₁ hy).trans (by norm_num), j,⟨hpos,hj⟩,x,hx,he,?_⟩
  by_contra! hn
  rcases j with _|n
  · omega
  by_cases hn0 : n = 0
  · subst n
    change ‖iteratedFDeriv ℝ 1 U x‖ = allowance 1 / 2 at he
    rw [norm_iteratedFDeriv_one] at he
    have hg := gradient hc hu.1 hb' h₁ hx (K := 0.24 * allowance 1)
      (fun y hy hd' => by rw [← diff_one]; exact hn y hy hd')
    have ha : allowance 1 = 1e-6 := by delta allowance; norm_num
    rw [ha] at he hg
    norm_num at he hg
    linarith
  have ht := higher hc hu.1 (hs n (by omega)) hx (show (0:ℝ) < 0.0002 by norm_num)
    (by norm_num) (K := 0.24 * allowance (n+1))
    (fun y hy hd' => hn y hy (by
      rw [radius,ite_eq_right (by omega)]
      linarith))
  rw [he] at ht
  have hn' : 1 ≤ n := by omega
  have hn'' : n ≤ 2 := by omega
  interval_cases n <;> delta allowance at ht <;> norm_num at ht

end Submission.Lib.CliffordStripMass
