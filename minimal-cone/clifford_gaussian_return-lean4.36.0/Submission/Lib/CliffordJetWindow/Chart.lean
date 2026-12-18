import Submission.Lib.CliffordJetWindow.Table
import Submission.Lib.CliffordStripDrive

/-! # Logarithmic derivatives of the radial change of variables -/
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordTriangle.Triangle (shape)
open Submission.Lib.CliffordWindowBounds (coord center_eq)
open Submission.Lib.CliffordWindow (center)
open Submission.Lib.CliffordStripDrive (Amplitude)
open Submission.Lib.CliffordRanges (center_diff)
open Set
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordJetWindow

def radius (s : ℝ) :=
  (5/32*s*(1+3/2*s)^2) / (1-s+5/32*s*(1+3/2*s)^2)

def Matches (a F : Function2) : Prop := ∀ s ∈ Ioc (0:ℝ) 1, ∀ z : ℝ, |z| ≤ 1 →
  shape a (radius s,z) = √s * F (s,z^2)

variable {s r z : ℝ}

theorem denom (hs : s ∈ Icc (0:ℝ) 1) :
    0 < 1-s+5/32*s*(1+3/2*s)^2 := by
  have h := hs.1
  rcases hs.2.eq_or_lt with he|he
  · rw [he]; norm_num
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr he) (by positivity)

theorem radius_pos (hs : s ∈ Ioc (0:ℝ) 1) : 0 < radius s := by
  have h := hs.1
  exact div_pos (by positivity) (denom ⟨h.le,hs.2⟩)

theorem radius_onto (hr : 0 < r) (hr' : r ≤ 1) : ∃ s ∈ Ioc (0:ℝ) 1, radius s = r := by
  have h : ContinuousOn radius (Icc 0 1) := by
    delta radius
    intro x hx
    have h := (denom hx).ne'
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := assumption)
  have h₀ : radius 0 = 0 := by norm_num [radius]
  have h₁ : radius 1 = 1 := by norm_num [radius]
  have h' := intermediate_value_Icc zero_le_one h
  rw [h₀,h₁] at h'
  obtain ⟨s,hs,he⟩ := h' (show r ∈ Icc (0:ℝ) 1 from ⟨hr.le,hr'⟩)
  refine ⟨s,⟨lt_of_le_of_ne hs.1 ?_,hs.2⟩,he⟩
  rintro rfl
  linarith

theorem coord_radius (hs : s ∈ Ioc (0:ℝ) 1) : coord (radius s) = w s := by
  have hc : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have hd := denom hc
  have hu := zero_lt_one.trans_le (den_ge hc)
  delta coord
  have hp := radius_pos hs
  have hv : 0 < 1 + 7*radius s := by positivity
  rw [div_eq_iff hv.ne']
  delta w gain
  rw [← mul_assoc,← div_eq_mul_inv,div_mul_eq_mul_div,eq_div_iff hu.ne']
  delta radius num q
  linear_combination 8 * div_mul_cancel₀ (5/32*s*(1+3/2*s)^2) hd.ne'

theorem radius_speed (hs : s ∈ Ioc (0:ℝ) 1) :
    ∃ v, HasDerivAt radius v s ∧ 2*s*rate s*v = 2*radius s*(1-radius s) := by
  have hc : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have hd := denom hc
  have hq := zero_lt_one.trans_le (q_ge hc)
  have ha := hs.1
  have hb := sub_nonneg.mpr hs.2
  have he : 0 < q s + s*(1-s)*3 := by positivity
  have hv := hasDerivAt_id' s
  have hn := (hv.const_mul (5/32)).fun_mul (((hv.const_mul (3/2)).const_add 1).fun_pow 2)
  have hm := (hv.const_sub 1).fun_add hn
  refine ⟨_,hn.div hm hd.ne',?_⟩
  dsimp only [rate,radius]
  delta q at he ⊢
  field_simp
  ring

theorem coord_speed (hr : 0 < r) :
    ∃ v, HasDerivAt coord v r ∧ 2*r*(1-r)*v = 2*coord r*(1-coord r) := by
  have hd : 0 < 1+7*r := by positivity
  have hv := hasDerivAt_id' r
  refine ⟨_,(hv.const_mul 8).div ((hv.const_mul 7).const_add 1) hd.ne',?_⟩
  dsimp only [coord]
  field_simp
  ring

theorem mul_speed {x b d ℓ : ℝ} (hx : 0 < x) :
    2*x*ℓ*(1/(2*√x)*b+√x*d) = √x * (ℓ * (b+x*d*2)) := by
  have h := Real.sqrt_pos.mpr hx
  have e := Real.sq_sqrt hx.le
  field_simp
  rw [e]
  ring

theorem compare_within {f g : ℝ → ℝ} {v w x : ℝ} {S : Set ℝ}
    (hf : HasDerivAt f v x) (hg : HasDerivAt g w x) (hu : UniqueDiffOn ℝ S)
    (hx : x ∈ S) (he : EqOn f g S) : v = w := by
  have h : HasDerivWithinAt f w S x := hg.hasDerivWithinAt.congr he (he hx)
  exact (hf.hasDerivWithinAt.derivWithin (hu x hx)).symm.trans (h.derivWithin (hu x hx))

theorem squared_deriv (z : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*z) z := by
  simpa using (hasDerivAt_id' z).fun_pow 2

theorem shape_diff {a : Function2} (ha : Amplitude a) (hr : 0 < r) (z : ℝ) :
    DifferentiableAt ℝ (shape a) (r,z) :=
  (differentiableAt_fst.sqrt hr.ne').mul
    ((ha.1.differentiable (by simp) _).comp (f := fun p : ℝ × ℝ => (p.1,p.1*p.2))
      (r,z) (differentiableAt_fst.prodMk (differentiableAt_fst.mul differentiableAt_snd)))

theorem shape_r {a F : Function2} (ha : Amplitude a) (hf : Differentiable ℝ F) (he : Matches a F)
    (hs : s ∈ Ioc (0:ℝ) 1) (hz : |z| ≤ 1) :
    2*radius s*(1-radius s) * dr (shape a) (radius s,z) =
      √s * (rate s * (F (s,z^2)+s*dr F (s,z^2)*2)) := by
  obtain ⟨v,hv,hd⟩ := radius_speed hs
  have h₁ := (derivR (shape_diff ha (radius_pos hs) z)).comp_of_eq s hv rfl
  have h₂ := ((hasDerivAt_id' s).sqrt hs.1.ne').fun_mul (derivR (hf (s,z^2)))
  have h := compare_within h₁ h₂ (uniqueDiffOn_Ioc 0 1) hs (fun t ht => he t ht z hz)
  rw [← hd, mul_assoc (2*s*rate s),mul_comm v, h]
  exact mul_speed hs.1

theorem shape_z {a F : Function2} (ha : Amplitude a) (hf : Differentiable ℝ F) (he : Matches a F)
    (hs : s ∈ Ioc (0:ℝ) 1) (hz : |z| ≤ 1) :
    dt (shape a) (radius s,z) = √s * (dt F (s,z^2) * (2*z)) := by
  have h₁ := derivZ (shape_diff ha (radius_pos hs) z)
  have h₂ := ((derivZ (hf (s,z^2))).comp_of_eq z (squared_deriv z) rfl).const_mul (√s)
  exact compare_within h₁ h₂ (uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 1))
    (abs_le.mp hz) (fun x hx => he s hs x (abs_le.mpr hx))

theorem center_poly (r z : ℝ) :
    center (r,z) = √(coord r) * poly reference (coord r) (z^2) := by
  rw [center_eq,P_formula]

theorem center_r (hr : 0 < r) (z : ℝ) :
    2*r*(1-r) * dr center (r,z) =
      √(coord r) * ((1-coord r) * (poly reference (coord r) (z^2)+
        coord r*polyR reference (coord r) (z^2)*2)) := by
  have hp : 0 < coord r := by delta coord; positivity
  obtain ⟨v,hv,hd⟩ := coord_speed hr
  have h₁ := derivR (center_diff hr z)
  have h₂ := (((hasDerivAt_id' (coord r)).sqrt hp.ne').fun_mul
    (poly_r (a := reference) (fun _ => series_diff _) (coord r) (z^2))).comp r hv
  simp only [center_poly] at h₁
  rw [h₁.unique h₂,mul_comm _ v,← mul_assoc _ v,hd]
  exact mul_speed hp

theorem center_z (hr : 0 < r) (z : ℝ) :
    dt center (r,z) = √(coord r) * (polyX reference (coord r) (z^2) * (2*z)) := by
  have h₁ := derivZ (center_diff hr z)
  simp only [center_poly] at h₁
  exact h₁.unique (((poly_x _ _ _).comp_of_eq z (squared_deriv z) rfl).const_mul _)

end Submission.Lib.CliffordJetWindow
