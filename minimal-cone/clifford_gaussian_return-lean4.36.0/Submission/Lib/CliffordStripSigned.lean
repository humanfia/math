import Mathlib
import Submission.Lib.CliffordStripMass
import Submission.Lib.CliffordSupport

/-! # Pointwise bounds for the signed displacement from the strip mass

The mass is the weighted square integral of W = qU in strip coordinates,
`mass U = ∫ ρ(r) W(r,rz)² dr dz`. A box of radial width η and angular width ζ
therefore contains a point where |W| ≤ √(27 mass/(η ζ)), with no loss from
dividing by q. Near the tip the angular width may be taken of order one, and
on r ≤ 1/32 this gives |qU| ≤ 2·10⁻¹¹ for a variation satisfying `Slow`.
-/

open MeasureTheory Set
open scoped ContDiff
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordWindow (rho strip)
open Submission.Lib.CliffordEnergy (weight weight_eq weight_cont)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripMass
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordSupport.Quadratic (T)

noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordStripSigned

variable {V : Function2} {p : Point} {r c η ζ S L : ℝ}

/-- The closed triangle is convex. -/
theorem domain_convex : Convex ℝ domain := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1,hx2⟩ := hx
  obtain ⟨hy1,hy2⟩ := hy
  rw [abs_le] at hx1 hy1
  refine ⟨?_,?_⟩
  · simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    rw [abs_le]
    constructor <;> nlinarith
  · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    nlinarith

/-- A box in strip coordinates contains a point where the signed displacement
is at most the root mean square allowed by the mass. -/
theorem cell_sample (hv : Continuous V) (hη : 0 < η) (hζ : 0 < ζ) (hr : 0 ≤ r)
    (hru : r + η ≤ 17/18) (hc : -1 ≤ c) (hcu : c + ζ ≤ 1) (hS : 0 ≤ S)
    (hb : mass V < η*ζ*S^2/27) :
    ∃ x ∈ Ioo r (r+η) ×ˢ Ioo c (c+ζ), |(x.1*x.2) * V (x.1,x.1*x.2)| ≤ S := by
  by_contra! h
  have hsub : Ioo r (r+η) ×ˢ Ioo c (c+ζ) ⊆ strip := by
    rintro x ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hlow : ∀ x ∈ Ioo r (r+η) ×ˢ Ioo c (c+ζ), 1/27 * S^2 ≤ density V x := by
    intro x hx
    have hw := weight_lower (r := x.1) (by linarith [hx.1.1]) (by linarith [hx.1.2])
    have h2 : S^2 ≤ ((x.1*x.2) * V (x.1,x.1*x.2))^2 := by
      rw [← sq_abs ((x.1*x.2) * V (x.1,x.1*x.2))]
      exact pow_le_pow_left₀ hS (h x hx).le 2
    exact mul_le_mul hw h2 (sq_nonneg _) (by linarith)
  have he : volume.real (Ioo r (r+η) ×ˢ Ioo c (c+ζ)) = η * ζ := by
    have h1 : volume.real (Ioo r (r+η) ×ˢ Ioo c (c+ζ)) =
        volume.real (Ioo r (r+η)) * volume.real (Ioo c (c+ζ)) := by
      change (Measure.prod (volume : Measure ℝ) volume _).toReal = _
      rw [Measure.prod_prod,ENNReal.toReal_mul]
      rfl
    rw [h1,Real.volume_real_Ioo,Real.volume_real_Ioo,add_sub_cancel_left,add_sub_cancel_left,
      max_eq_left hη.le,max_eq_left hζ.le]
  have hi := integrable hv
  have hfi := hi.mono_set hsub
  have hfin : volume (Ioo r (r+η) ×ˢ Ioo c (c+ζ)) ≠ ⊤ :=
    ((measure_mono (hsub.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  have hl := setIntegral_mono_on (integrableOn_const hfin) hfi
    (measurableSet_Ioo.prod measurableSet_Ioo) hlow
  have hu := setIntegral_mono_set hi
    ((ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono
      (fun _ hp => density_nonneg V hp)) (Filter.Eventually.of_forall hsub)
  rw [mass_eq] at hb
  rw [setIntegral_const,smul_eq_mul,he] at hl
  linarith

/-- Near any point of the triangle below the outer collar there is a point
where the signed displacement is controlled by the mass alone. The angular
width ζ of the sampling box is free, at the price of a distance p.1 ζ. -/
theorem signed_sample (hv : Continuous V) (hp : p ∈ domain) (hη : 0 < η) (hζ0 : 0 < ζ)
    (hζ : ζ ≤ 1) (hr : p.1 + η ≤ 17/18) (hS : 0 ≤ S) (hb : mass V < η*ζ*S^2/27) :
    ∃ y ∈ domain, ‖y - p‖ ≤ η + p.1*ζ ∧ |T V y| ≤ S := by
  obtain ⟨hq,hr1⟩ := hp
  have hr0 : 0 ≤ p.1 := (abs_nonneg _).trans hq
  obtain ⟨z,hzq,hz1⟩ : ∃ z : ℝ, p.1 * z = p.2 ∧ |z| ≤ 1 := by
    rcases hr0.eq_or_lt with h|h
    · have h2 : p.2 = 0 := abs_nonpos_iff.mp (hq.trans h.ge)
      exact ⟨0,by rw [h2,mul_zero],by simp⟩
    · refine ⟨p.2/p.1,by field_simp,?_⟩
      rw [abs_div,abs_of_pos h]
      exact (div_le_one h).mpr hq
  have hz := abs_le.mp hz1
  obtain ⟨c,hc1,hc2,hc3,hc4⟩ : ∃ c : ℝ, -1 ≤ c ∧ c + ζ ≤ 1 ∧ z - ζ ≤ c ∧ c ≤ z := by
    rcases le_total 0 z with h|h
    · exact ⟨z-ζ,by linarith,by linarith,le_rfl,by linarith⟩
    · exact ⟨z,by linarith,by linarith,by linarith,le_rfl⟩
  obtain ⟨x,⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,hx⟩ := cell_sample hv hη hζ0 hr0 hr hc1 hc2 hS hb
  have hx1 : 0 ≤ x.1 := by linarith
  have hx2 : |x.2| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨(x.1,x.1*x.2),⟨?_,by linarith⟩,?_,hx⟩
  · change |x.1*x.2| ≤ x.1
    rw [abs_mul,abs_of_nonneg hx1]
    exact mul_le_of_le_one_right hx1 hx2
  · have hd : x.1*x.2 - p.2 = (x.1-p.1)*x.2 + p.1*(x.2-z) := by rw [← hzq]; ring
    have ha : |(x.1-p.1)*x.2| ≤ η := by
      rw [abs_mul]
      have : |x.1-p.1| ≤ η := abs_le.mpr ⟨by linarith,by linarith⟩
      calc |x.1-p.1| * |x.2| ≤ η * 1 := mul_le_mul this hx2 (abs_nonneg _) hη.le
        _ = η := mul_one η
    have hb' : |p.1*(x.2-z)| ≤ p.1*ζ := by
      rw [abs_mul,abs_of_nonneg hr0]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) hr0
    rw [Prod.norm_def]
    simp only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
    apply max_le
    · have : |x.1-p.1| ≤ η := abs_le.mpr ⟨by linarith,by linarith⟩
      linarith [mul_nonneg hr0 hζ0.le]
    · rw [hd]
      exact (abs_add_le _ _).trans (add_le_add ha hb')

/-- The pointwise bound: sample value plus the Lipschitz constant of qV
on the part of the triangle within the sampling distance. -/
theorem signed_value (hv : ContDiff ℝ ∞ V) (hp : p ∈ domain) (hη : 0 < η) (hζ0 : 0 < ζ)
    (hζ : ζ ≤ 1) (hr : p.1 + η ≤ 17/18) (hS : 0 ≤ S) (hb : mass V < η*ζ*S^2/27)
    (hL : ∀ x ∈ domain, ‖x - p‖ ≤ η + p.1*ζ → ‖fderiv ℝ (T V) x‖ ≤ L) :
    |T V p| ≤ S + L * (η + p.1*ζ) := by
  obtain ⟨y,hy,hd,hs⟩ := signed_sample hv.continuous hp hη hζ0 hζ hr hS hb
  have hr0 : 0 ≤ p.1 := (abs_nonneg _).trans hp.1
  have hρ : 0 ≤ η + p.1*ζ := by positivity
  have hK : Convex ℝ (domain ∩ Metric.closedBall p (η + p.1*ζ)) :=
    domain_convex.inter (convex_closedBall _ _)
  have hT : ContDiff ℝ ∞ (T V) := contDiff_snd.mul hv
  have hpK : p ∈ domain ∩ Metric.closedBall p (η + p.1*ζ) :=
    ⟨hp,Metric.mem_closedBall_self hρ⟩
  have hyK : y ∈ domain ∩ Metric.closedBall p (η + p.1*ζ) :=
    ⟨hy,by rw [Metric.mem_closedBall,dist_eq_norm]; exact hd⟩
  have h := hK.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hT.differentiable (by simp) x)
    (fun x (hx : x ∈ domain ∩ Metric.closedBall p (η + p.1*ζ)) =>
      hL x hx.1 (by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hx.2))
    hyK hpK
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL p hp (by rw [sub_self,norm_zero]; exact hρ))
  have h' : ‖T V p - T V y‖ ≤ L * (η + p.1*ζ) :=
    h.trans (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hd) hL0)
  rw [Real.norm_eq_abs] at h'
  have := abs_sub_abs_le_abs_sub (T V p) (T V y)
  linarith

/-- The derivative of qV is bounded by |V| + |q| ‖DV‖. -/
theorem fderiv_signed (hv : ContDiff ℝ ∞ V) (x : Point) :
    ‖fderiv ℝ (T V) x‖ ≤ |V x| + |x.2| * ‖fderiv ℝ V x‖ := by
  have hV := (hv.differentiable (by simp) x).hasFDerivAt
  have h : HasFDerivAt (T V) (x.2 • fderiv ℝ V x + V x • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)).mul hV
  rw [h.fderiv,add_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
  · rw [norm_smul,Real.norm_eq_abs]

/-- On r ≤ 1/32 the signed displacement of a slow variation of mass at most
10⁻³⁰ is at most 2·10⁻¹¹. -/
theorem tip_value (hv : Amplitude V) (hs : Slow V) (hm : mass V ≤ 1/10^30)
    (hp : p ∈ domain) (hr : p.1 ≤ 1/32) : |T V p| ≤ 2e-11 := by
  have hr0 : 0 ≤ p.1 := (abs_nonneg _).trans hp.1
  have h₁ (y) (hy : y ∈ domain) : ‖fderiv ℝ V y‖ ≤ 5e-7 := by
    rw [← norm_iteratedFDeriv_one]
    exact (hs 1 (by decide) y hy).trans (by delta allowance; norm_num)
  have h₀ (y) (hy : y ∈ domain) : |V y| ≤ 3.53e-8 := by
    rw [← Real.norm_eq_abs]
    exact (value domain_convex hv hm h₁ hy).trans (by norm_num)
  have hz : p.1 * (32/10000) ≤ 1/10000 := by linarith
  have h := signed_value (S := 9.2e-12) (L := 5.1025e-8) hv.1 hp
    (show (0:ℝ) < 1/10000 by norm_num) (show (0:ℝ) < 32/10000 by norm_num) (by norm_num)
    (by linarith) (by norm_num) (hm.trans_lt (by norm_num)) (fun x hx hd => by
      have hx1 : x.1 - p.1 ≤ ‖x - p‖ := (le_abs_self _).trans (norm_fst_le (x - p))
      have hx2 : |x.2| ≤ 0.03145 := hx.1.trans (by linarith)
      have h5 : |x.2| * ‖fderiv ℝ V x‖ ≤ 0.03145 * 5e-7 :=
        mul_le_mul hx2 (h₁ x hx) (norm_nonneg _) (by norm_num)
      exact (fderiv_signed hv.1 x).trans (by linarith [h₀ x hx]))
  have h6 : (5.1025e-8:ℝ) * (1/10000 + p.1*(32/10000)) ≤ 5.1025e-8 * (2/10000) :=
    mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  linarith

/-- Below the outer collar the signed displacement of a slow variation of
mass at most 10⁻³⁰ is at most 1.5·10⁻¹⁰. -/
theorem signed_small (hv : Amplitude V) (hs : Slow V) (hm : mass V ≤ 1/10^30)
    (hp : p ∈ domain) (hr : p.1 ≤ 9/10) : |T V p| ≤ 1.5e-10 := by
  have hr0 : 0 ≤ p.1 := (abs_nonneg _).trans hp.1
  have h₁ (y) (hy : y ∈ domain) : ‖fderiv ℝ V y‖ ≤ 5e-7 := by
    rw [← norm_iteratedFDeriv_one]
    exact (hs 1 (by decide) y hy).trans (by delta allowance; norm_num)
  have h₀ (y) (hy : y ∈ domain) : |V y| ≤ 3.53e-8 := by
    rw [← Real.norm_eq_abs]
    exact (value domain_convex hv hm h₁ hy).trans (by norm_num)
  have h := signed_value (S := 7.43e-11) (L := 5.353e-7) hv.1 hp
    (show (0:ℝ) < 7/100000 by norm_num) (show (0:ℝ) < 7/100000 by norm_num) (by norm_num)
    (by linarith) (by norm_num) (hm.trans_lt (by norm_num)) (fun x hx hd => by
      have hx2 : |x.2| ≤ 1 := hx.1.trans hx.2
      have h5 : |x.2| * ‖fderiv ℝ V x‖ ≤ 1 * 5e-7 :=
        mul_le_mul hx2 (h₁ x hx) (norm_nonneg _) (by norm_num)
      exact (fderiv_signed hv.1 x).trans (by linarith [h₀ x hx]))
  have h6 : (5.353e-7:ℝ) * (7/100000 + p.1*(7/100000)) ≤ 5.353e-7 * (14/100000) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by norm_num)
  linarith

/-- The normalized mass bound of a variation of velocity d < 1. -/
theorem mass_le {d : ℝ} (hd : d ∈ Ioo (0:ℝ) 1) (h : mass V ≤ d^2/(10:ℝ)^30) :
    mass V ≤ 1/10^30 :=
  h.trans (by gcongr; nlinarith [hd.1,hd.2])

/-- Away from the axis the variation itself is bounded by the signed
displacement divided by |q|. -/
theorem value_of_signed {B : ℝ} (h : |T V p| ≤ B) : |p.2| * |V p| ≤ B := by
  rwa [← abs_mul]

end Submission.Lib.CliffordStripSigned
