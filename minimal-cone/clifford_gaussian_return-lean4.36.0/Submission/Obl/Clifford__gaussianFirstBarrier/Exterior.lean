import Submission.Obl.Clifford__gaussianFirstBarrier.Third
import Submission.Obl.Clifford__gaussianFirstBarrier.Pull

/-! ## Uniform trial bounds for angular comparison down to r = 0.93 -/
open Set Real
open Submission.Lib.CliffordAngular.Angular (Function2 jet Jet dt)
open Submission.Lib.CliffordTriangle.Cylinder (composeR)
open Submission.Lib.CliffordTrialChart (Model)
open Submission.Lib.CliffordFixed (U F)
open Submission.Obl.Clifford__trialComplexBound.ExtensionBound (adjusted)
open Submission.Obl.Clifford__trialComplexBound.RadialChart (radius)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Rim

variable {z v s m n : ℝ} {p q J K : Jet}

/-- Bounds on the signed low derivatives. We retain the dependence of
the height bound on the angular variable to control the area. -/
structure Low (v z : ℝ) (p : Jet) : Prop where
  height : 0.972 ≤ p.y ∧ p.y ≤ 0.9736+0.71*(1-v^2)+0.15*(1-z^2)
  a : -0.71 ≤ p.a ∧ p.a ≤ -0.35
  b : -0.15 ≤ p.b ∧ p.b ≤ -0.04
  c : |p.c| ≤ 245
  d : |p.d| ≤ 11
  e : |p.e| ≤ 3.1

theorem small_low (hs : s ∈ Icc (0.93:ℝ) 1) (hx : z^2 ∈ Icc (0:ℝ) 1) :
    Low (√s) z (jet F (s,z^2)) := by
  have h0 : 0 ≤ s := by linarith [hs.1]
  have hd := wide hs hx
  obtain ⟨hc,he,hb⟩ := Weights.second ⟨h0,hs.2⟩ hx
  refine ⟨?_,hd.1,hd.2,hc,he,hb⟩
  rw [sq_sqrt h0]
  exact wide_height hs hx

theorem radial_low (hv : v ∈ Icc (0.964:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1)
    (hm : 0.95 ≤ m) (h : Low v z J)
    (he : composeR m n p = translate v z J) :
    (0.93 ≤ p.y ∧ p.y ≤ 0.991 + 0.16*(1-z^2)) ∧ |p.a| ≤ 0.5 ∧
    ∃ w ∈ Icc (-0.32:ℝ) (-0.04), p.b = z*w := by
  have hv0 : 0 < v := by linarith [hv.1]
  have hx : J.y ≤ 1.18 := by nlinarith [h.height.2,hv.1,sq_nonneg z]
  have h1 : 0.5 ≤ 1/(2*v) := by rw [le_div_iff₀ (by positivity)]; linarith [hv.2]
  have h2 : 1/(2*v) ≤ 0.53 := by rw [div_le_iff₀ (by positivity)]; linarith [hv.1]
  simp only [composeR,translate,Submission.Lib.CliffordTriangle.Cylinder.prod,adjusted,Jet.mk.injEq] at he
  refine ⟨⟨?_,?_⟩,?_,?_,⟨?_,?_⟩,?_⟩
  · linarith only [he.1,mul_le_mul hv.1 h.height.1 (by norm_num) hv0.le]
  · have ht : (1-v)*J.y ≥ (1-v)*0.972 :=
      mul_le_mul_of_nonneg_left h.height.1 (sub_nonneg.mpr hv.2)
    nlinarith only [ht,he.1,sq_nonneg (1-v),h.height.2,hv.1,hv.2,
      show z^2 ≤ 1 by nlinarith [hz.1,hz.2]]
  · have h3 := mul_le_mul h1 h.height.1 (by norm_num) (by positivity)
    have h4 := mul_le_mul h2 hx (by linarith [h.height.1]) (by norm_num)
    have h5 : v*J.a ≤ 0.964*(-0.35) := by
      nlinarith only [mul_le_mul_of_nonneg_left h.a.2 hv0.le,hv.1]
    have h6 : -0.71 ≤ v*J.a := by
      nlinarith only [mul_le_mul_of_nonneg_left h.a.1 hv0.le,hv.2]
    rw [abs_le]
    constructor <;> nlinarith only [he.2.1,hm,h3,h4,h5,h6]
  · exact v*2*J.b
  · linarith only [mul_le_mul_of_nonneg_left h.b.1 hv0.le,hv.2]
  · linarith only [mul_le_mul_of_nonneg_left h.b.2 hv0.le,hv.1]
  · rw [he.2.2.1]
    ring

theorem transport (hv : v ∈ Icc (0.964:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1) (J : Jet) :
    let p := translate v z J
    |p.a| ≤ |J.y|+|J.a| ∧ |p.b| ≤ 2*|J.b| ∧
    |p.c| ≤ |J.y|+2*|J.a|+|J.c| ∧ |p.d| ≤ 4*|J.b|+2*|J.d| ∧
    |p.e| ≤ 2*|J.b|+4*|J.e| := by
  have hv₀ : 0 < v := by linarith [hv.1]
  have hv' := hv.2
  have hz₀ := hz.1
  have hz' := hz.2
  have hu : 1/(2*v) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith [hv.1]
  have hw : |-1/(4*v^3)| ≤ 1 := by
    rw [abs_div,abs_of_pos (show 0 < 4*v^3 by positivity),div_le_iff₀ (by positivity)]
    norm_num
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.964) hv.1 3]
  have h1 (a : ℝ) : |v*a| ≤ |a| := by
    rw [abs_mul,abs_of_pos hv₀]
    exact mul_le_of_le_one_left (abs_nonneg _) hv'
  have h2 (a : ℝ) : |1/(2*v)*a| ≤ |a| := by
    rw [abs_mul,abs_of_pos (show 0 < 1/(2*v) by positivity)]
    exact mul_le_of_le_one_left (abs_nonneg _) hu
  have h3 (a : ℝ) : |2*z*a| ≤ 2*|a| := by
    rw [abs_mul,abs_of_pos (show 0 < 2*z by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have h4 (a : ℝ) : |2*(1/(2*v))*a| ≤ 2*|a| := by
    rw [mul_assoc,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_mul_of_nonneg_left (h2 a) (by norm_num)
  simp only [translate,Submission.Lib.CliffordTriangle.Cylinder.prod,adjusted,zero_mul,
    mul_zero,zero_add,add_zero]
  refine ⟨(abs_add_le ..).trans (add_le_add (h2 _) (h1 _)),(h1 _).trans (h3 _),?_,?_,?_⟩
  · apply (abs_add_le ..).trans
    refine add_le_add ((abs_add_le ..).trans (add_le_add ?_ (h4 _))) (h1 _)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hw
  · apply (abs_add_le ..).trans
    apply add_le_add _ ((h1 _).trans (h3 _))
    exact (h4 _).trans (by linarith only [h3 J.b])
  · apply ((h1 _).trans (abs_add_le ..)).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (show 0 < 4*z^2 by positivity)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _))

theorem scaled_second (hm : 0.95 ≤ m) (hn : |n| ≤ 60) {L : Jet}
    (he : composeR m n p = L)
    {X : ℝ} (hc : |L.c| ≤ X) :
    0.95^2*|p.c| ≤ X+60*|p.a| := by
  have h : m^2*p.c+n*p.a = L.c := congrArg Jet.c he
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hm 2) (abs_nonneg _)).trans
  rw [← abs_of_nonneg (sq_nonneg m),← abs_mul,eq_sub_of_add_eq h]
  apply (abs_sub ..).trans
  rw [abs_mul]
  exact add_le_add hc (mul_le_mul_of_nonneg_right hn (abs_nonneg _))

theorem scaled_bound (hm : 0.95 ≤ m) {a : ℝ} : 0.95*|a| ≤ |m*a| := by
  rw [abs_mul,abs_of_pos (by linarith : 0 < m)]
  exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)

theorem full (hv : v ∈ Icc (0.964:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1)
    (hm : 0.95 ≤ m) (hn : |n| ≤ 60) (h : Low v z J) (h' : Third K)
    (he : composeR m n p = translate v z J)
    (hf : composeR m n q = translateSlope v z K) : Angle.Regular z p q := by
  obtain ⟨h₀,h₁,h₂⟩ := radial_low hv hz hm h he
  obtain ⟨_,_,hc,hd,hh⟩ := transport hv hz J
  have hy : |J.y| ≤ 1.18 := by
    rw [abs_le]
    constructor <;> nlinarith [h.height.1,h.height.2,hv.1,sq_nonneg z]
  have ha : |J.a| ≤ 0.71 := abs_le.mpr ⟨h.a.1,h.a.2.trans (by norm_num)⟩
  have hb : |J.b| ≤ 0.15 := abs_le.mpr ⟨h.b.1,h.b.2.trans (by norm_num)⟩
  have hc' := scaled_second hm hn he hc
  rw [← he] at hd hh
  change |m*p.d| ≤ _ at hd
  change |p.e| ≤ _ at hh
  obtain ⟨hy',ha',hb',hd',he'⟩ := transport hv hz K
  have h3 : |(translate v z K).a| ≤ 6 := by linarith only [hy',h'.y,h'.a]
  have h4 : |(translate v z K).b| ≤ 7 := by linarith only [ha',h'.b]
  have h5 : |(translate v z K).c| ≤ 350 := by linarith only [hb',h'.y,h'.a,h'.c]
  have h6 : |(translate v z K).d| ≤ 170 := by linarith only [hd',h'.b,h'.d]
  have h7 : |(translate v z K).e| ≤ 171 := by linarith only [he',h'.b,h'.e]
  have hs : |2*z| ≤ 2 := by rw [abs_of_pos (mul_pos (by norm_num) hz.1)]; linarith [hz.2]
  have hs' := hf
  simp only [composeR,translateSlope,Submission.Lib.CliffordTriangle.Cylinder.prod,Jet.mk.injEq,
    zero_mul,mul_zero,add_zero,zero_add] at hs'
  obtain ⟨_,hu,_,hw,hi,hj⟩ := hs'
  have h8 : |q.a| ≤ 20 := by
    have hx := scaled_bound hm (a := q.a)
    rw [hu,abs_mul] at hx
    linarith only [hx,mul_le_mul hs h3 (abs_nonneg _) (by norm_num)]
  refine ⟨h₀,h₁,h₂,?_,?_,?_,h8,?_,?_,?_⟩
  · linarith only [hc',hy,ha,h.c,h₁]
  · linarith only [scaled_bound hm (a := p.d),hd,hb,h.d]
  · linarith only [hh,hb,h.e]
  · have hx : |(translateSlope v z K).c| ≤ 700 := by
      rw [← hf,composeR,hw,abs_mul]
      exact (mul_le_mul hs h5 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    linarith only [scaled_second hm hn hf hx,h8]
  · have hx := scaled_bound hm (a := q.d)
    rw [hi] at hx
    have H := hx.trans (abs_add_le ..)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2*2),abs_mul] at H
    linarith only [H,h3,mul_le_mul hs h6 (abs_nonneg _) (by norm_num)]
  · rw [hj]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2*2),abs_mul]
    linarith only [h4,mul_le_mul hs h7 (abs_nonneg _) (by norm_num)]

theorem ready {a : Function2} (ha : Model U a) : Angle.Ready a := by
  intro r hr z hz
  obtain ⟨s,hs,rfl⟩ := covers (by norm_num) hr
  have hm := coefficients hs
  have hv : √s ∈ Icc (0.964:ℝ) 1 :=
    ⟨Real.le_sqrt_of_sq_le (by linarith [hs.1]),Real.sqrt_le_one.mpr hs.2⟩
  have hx : z^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [hz.1,hz.2]⟩
  exact full hv hz hm.1 hm.2 (small_low hs hx) (third hs hx) (height ha hs hz) (slope_height ha hs hz)

end Submission.Obl.Clifford__gaussianFirstBarrier.Rim
