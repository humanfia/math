import Submission.Obl.Clifford__gaussianFirstBarrier.Compare

/-! # Two-sided tilted barriers for the outer strip

The slope in z selects the positive half-strip. At the axis the error has
zero angular derivative by symmetry, so a positive contact is impossible. -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (Function2 Jet dr dt jet)
open Submission.Lib.CliffordTriangle.Triangle (shape)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripTrials (Margins domain)
open Submission.Lib.CliffordStripPrincipal (P margin)
open Submission.Lib.CliffordStripMaximum (region)
open Submission.Lib.CliffordStripModel.Scalar (shape_regular)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Drive.Outer

variable {a A U V f : Function2} {r z t ρ k s L : ℝ} {x : Pair}

def tilt (ρ k : ℝ) (p : Pair) := Real.exp (k * (p.1-ρ)) * (1-p.2/100)

theorem regular (ρ k : ℝ) : ContDiff ℝ ∞ (tilt ρ k) := by
  unfold tilt
  fun_prop

theorem tilt_pos (k : ℝ) (hx : x ∈ region ρ) : 0 < tilt ρ k x := by
  exact mul_pos (Real.exp_pos _) (by linarith [show x.2 ≤ 1 from hx.2.2])

theorem axis_deriv (hu : ContDiffAt ℝ ∞ U (r,0)) (he : ∀ z : ℝ, U (r,-z) = U (r,z)) :
    dt U (r,0) = 0 := by
  let g (z : ℝ) := U (r,z)
  have hd : HasDerivAt g (dt U (r,0)) 0 :=
    (hu.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const _ r).prodMk (hasDerivAt_id' _))
  have hd' : HasDerivAt g (dt U (r,0)) (-0) := by simpa using hd
  have hs : HasDerivAt g (dt U (r,0) * -1) 0 := by
    rw [show g = (g ∘ (fun x => -x)) from (funext he).symm]
    exact hd'.comp 0 (hasDerivAt_id' _).neg
  linarith only [hs.unique hd]

theorem off_axis (hx : (r,z) ∈ region ρ) (hr : ρ < r)
    (hu : ContDiffAt ℝ ∞ U (r,z)) (he : ∀ z, U (r,-z) = U (r,z))
    (hl : 0 < L) (hm : IsMaxOn (U-L • tilt ρ k) (region ρ) (r,z))
    (hy : U (r,z) = L * tilt ρ k (r,z)) : 0 < z := by
  rcases lt_trichotomy z 0 with h|h|h
  · have hx' : (r,-z) ∈ region ρ :=
      ⟨hx.1,abs_le.mp (by rw [abs_neg]; exact abs_le.mpr hx.2)⟩
    have hw := hm hx'
    simp only [mem_ofPred,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,he,hy,tilt] at hw
    linarith only [hw,mul_neg_of_pos_of_neg (mul_pos hl (Real.exp_pos (k*(r-ρ)))) h]
  · subst z
    have hd := CliffordStripMaximum.drift (f := U-L • tilt ρ k)
      (hu.sub (contDiffAt_const.smul (regular ρ k).contDiffAt)) hx hr hm
      (d := 0) (e := 1) (by simp) (by simp) (by simp)
    have hf : HasDerivAt (fun z => (U - L • tilt ρ k) (r,z))
        (dt (U-L • tilt ρ k) (r,0)) 0 :=
      ((show ContDiffAt ℝ ∞ (U-L • tilt ρ k) (r,0) from
        hu.sub (contDiffAt_const.smul (regular ρ k).contDiffAt)).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt 0
            ((hasDerivAt_const _ r).prodMk (hasDerivAt_id' _))
    have hg : HasDerivAt (fun z => U (r,z)) (dt U (r,0)) 0 :=
      (hu.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const _ r).prodMk (hasDerivAt_id' _))
    rw [axis_deriv hu he] at hg
    have heq := hf.unique (hg.sub ((((hasDerivAt_id' (0:ℝ)).div_const 100).const_sub 1
      |>.const_mul (Real.exp (k*(r-ρ)))).const_mul L))
    linarith only [hd,heq,mul_pos hl (Real.exp_pos (k*(r-ρ)))]
  exact h

/-- A positive violation touches a rescaled comparison function from below. -/
theorem first {C : ℝ} (hc : 0 < C) (hu : ∀ x ∈ region ρ, ContDiffAt ℝ ∞ U x)
    (he : ∀ r z, U (r,-z) = U (r,z))
    (hi : ∀ z ∈ Icc (-1:ℝ) 1, U (ρ,z) ≤ C * tilt ρ k (ρ,z))
    (hx : x ∈ region ρ) (hb : C * tilt ρ k x < U x) :
    ∃ r ∈ Ioc ρ 1, ∃ z ∈ Ioc (0:ℝ) 1, ∃ L : ℝ, C < L ∧
      IsMaxOn (U-L • tilt ρ k) (region ρ) (r,z) ∧ U (r,z) = L * tilt ρ k (r,z) := by
  let g (x : Pair) := U x / tilt ρ k x
  have hg : ContinuousOn g (region ρ) := fun y hy =>
    ((hu _ hy).continuousAt.div (regular ρ k).continuous.continuousAt
      (tilt_pos k hy).ne').continuousWithinAt
  have hd : IsCompact (region ρ) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨r,z⟩,hy,hm⟩ := hd.exists_isMaxOn ⟨x,hx⟩ hg
  let L := g (r,z)
  have hl : C < L := lt_of_lt_of_le ((lt_div_iff₀ (tilt_pos k hx)).mpr hb) (hm hx)
  have ht : U (r,z) = L * tilt ρ k (r,z) :=
    (div_mul_cancel₀ _ (tilt_pos k hy).ne').symm
  have hr : ρ < r := by
    refine lt_of_le_of_ne hy.1.1 ?_
    intro h
    subst r
    exact hl.not_ge ((div_le_iff₀ (tilt_pos k hy)).mpr (hi _ hy.2))
  have hw : IsMaxOn (U-L • tilt ρ k) (region ρ) (r,z) := by
    intro y hy'
    change U y - L*tilt ρ k y ≤ U (r,z) - L*tilt ρ k (r,z)
    rw [ht,sub_self]
    exact sub_nonpos.mpr ((div_le_iff₀ (tilt_pos k hy')).mp (hm hy'))
  have hz := off_axis hy hr (hu _ hy) (he r) (hc.trans hl) hw ht
  exact ⟨r,⟨hr,hy.1.2⟩,z,⟨hz,hy.2.2⟩,L,hl,hw,ht⟩

def adjusted (a : Function2) (ρ k c : ℝ) := shape a + c • tilt ρ k

def Test (a f : Function2) (t ρ k C : ℝ) : Prop :=
  ∀ r ∈ Ioc ρ 1, ∀ z ∈ Ioc (0:ℝ) 1, ∀ c : ℝ, C < |c| → |c * tilt ρ k (r,z)| ≤ 1/10^6 →
    0 < c * prescribed f t r z (jet (adjusted a ρ k c) (r,z))

theorem data (hA : Amplitude A) (ha : Amplitude a) (s : ℝ)
    (hx : x ∈ region ρ) (hr : 0 < ρ) :
    ContDiffAt ℝ ∞ (s • (shape A - shape a)) x := by
  have hp : 0 < x.1 := hr.trans_le hx.1.1
  exact contDiffAt_const.smul ((shape_regular hA.1 hp x.2).sub (shape_regular ha.1 hp x.2))

theorem cap (m : Margins (1/100) A)
    (hr : 0 < r) (hu : r ≤ 1) (hz : |z| ≤ 1) :
    0 ≤ P z (jet (shape A) (r,z)) := by
  have hh : (r,r*z) ∈ domain := ⟨by
    change |r*z| ≤ r
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hz,hu⟩
  refine le_trans (by norm_num) (margin ?_)
  change |z| * (√r*A (r,r*z))^2 ≤ _
  rw [mul_pow,Real.sq_sqrt hr.le,← mul_assoc,mul_comm _ r]
  have hb := m.upper _ hh
  change |r*z| * A (r,r*z)^2 ≤ _ at hb
  rw [abs_mul,abs_of_pos hr] at hb
  exact hb

theorem trapped (hA : Amplitude A) (ha : Amplitude a) (m : Margins (1/100) A)
    (hs : Solves 1 f t A) (hr : 0 < ρ) (hx : (r,z) ∈ region ρ) (hr' : ρ < r)
    (hz : 0 < z) (ht : s = 1 ∨ s = -1)
    (hm : IsMaxOn (s • (shape A - shape a)-L • tilt ρ k) (region ρ) (r,z))
    (he : s * (shape A (r,z) - shape a (r,z)) = L * tilt ρ k (r,z)) :
    s * prescribed f t r z (jet (adjusted a ρ k (s*L)) (r,z)) ≤ 0 := by
  have hp := hr.trans hr'
  have hu : |z| ≤ 1 := abs_le.mpr hx.2
  have hy : 0 ≤ P z (jet (shape A) (r,z)) := cap m hp hx.1.2 hu
  have h₁ := shape_regular hA.1 hp z
  have h₂ (c : ℝ) : ContDiffAt ℝ ∞ (adjusted a ρ k c) (r,z) :=
    (shape_regular ha.1 hp z).add (contDiffAt_const.smul (regular ρ k).contDiffAt)
  have hh := solved hA hs hp hx.1.2 hu
  rw [← hh]
  rcases ht with rfl|rfl
  · rw [one_mul,one_mul]
    rw [one_smul,sub_sub] at hm
    have hv : shape A (r,z) = adjusted a ρ k L (r,z) := by
      change shape A (r,z) = shape a (r,z) + L * tilt ρ k (r,z)
      linarith
    exact order hz hx hr' h₁ (h₂ _) hv hm hy
  · rw [neg_one_mul,neg_one_mul,hh,neg_nonpos,← hh]
    have hv : adjusted a ρ k (-L) (r,z) = shape A (r,z) := by
      change shape a (r,z) + -L * tilt ρ k (r,z) = shape A (r,z)
      linarith
    have ho : (-1:ℝ) • (shape A - shape a)-L • tilt ρ k =
        adjusted a ρ k (-L) - shape A := by rw [adjusted,neg_one_smul,neg_smul]; abel
    rw [ho] at hm
    apply order hz hx hr' (h₂ _) h₁ hv hm
    simpa only [P,jet,hv] using hy

theorem shape_bound {C : ℝ} (hA : Amplitude A) (ha : Amplitude a)
    (m : Margins (1/100) A) (hs : Solves 1 f t A) (hr : 0 < ρ) (hc : 0 < C)
    (hi : ∀ z ∈ Icc (-1:ℝ) 1, |shape A (ρ,z) - shape a (ρ,z)| ≤ C * tilt ρ k (ρ,z))
    (hb : ∀ p ∈ domain, |(A-a) p| ≤ 1/10^6)
    (hu : Test a f t ρ k C) (hx : x ∈ region ρ) :
    |shape A x - shape a x| ≤ C * tilt ρ k x := by
  by_contra! h
  obtain ⟨s,hsg,hsx⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      |shape A x - shape a x| = s * (shape A x - shape a x) := by
    rcases le_total 0 (shape A x - shape a x) with hh|hh
    · exact ⟨1,.inl rfl,by rw [abs_of_nonneg hh,one_mul]⟩
    exact ⟨-1,.inr rfl,by rw [abs_of_nonpos hh,neg_one_mul]⟩
  let U := s • (shape A - shape a)
  have he : ∀ r z, U (r,-z) = U (r,z) := by
    intro r z
    simp [U,shape,mul_neg,hA.2,ha.2]
  have h₀ (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) :
      U (ρ,z) ≤ C * tilt ρ k (ρ,z) := by
    refine (le_abs_self _).trans (le_trans ?_ (hi z hz))
    simp only [U,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,abs_mul]
    rcases hsg with rfl|rfl <;> simp
  rw [hsx] at h
  obtain ⟨u,hr',z,hz,L,hl,hm,hy⟩ :=
    first hc (fun _ hx => data hA ha s hx hr) he h₀ hx h
  have hd : (u,z) ∈ region ρ := ⟨⟨hr'.1.le,hr'.2⟩,by linarith [hz.1],hz.2⟩
  have ht := trapped hA ha m hs hr hd hr'.1 hz.1 hsg hm hy
  refine (hu u hr' z hz (s*L) ?_ ?_).not_ge ?_
  · rw [abs_mul,abs_of_pos (hc.trans hl)]
    rcases hsg with rfl|rfl <;> simpa using hl
  · have hq : (u,u*z) ∈ domain := by
      refine ⟨?_,hr'.2⟩
      change |u*z| ≤ u
      rw [abs_mul,abs_of_pos (hr.trans hr'.1)]
      exact mul_le_of_le_one_right (hr.trans hr'.1).le (abs_le.mpr hd.2)
    have hv : s*L*tilt ρ k (u,z) = √u * (A-a) (u,u*z) := by
      rw [mul_assoc,← hy]
      simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,shape]
      rcases hsg with rfl|rfl <;> ring
    rw [hv,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr hr'.2)).trans
      (hb _ hq)
  · rw [mul_right_comm,mul_comm _ L]
    exact mul_nonpos_of_nonneg_of_nonpos (hc.trans hl).le ht

end Submission.Obl.Clifford__gaussianFirstBarrier.Drive.Outer
