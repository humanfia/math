import Submission.Lib.CliffordThinTrial
import Submission.Lib.CliffordStripMass
import Submission.Lib.CliffordStripSpeed
import Submission.Lib.CliffordStripSigned

/-! # A comparison of the two partial derivatives suffices for a sharp trial -/
open Set
open scoped ContDiff
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt dr_smooth dt_smooth)
open Submission.Lib.CliffordTriangle.Triangle (time)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripSeed (Seed)
open Submission.Lib.CliffordThinTrial (Sharp inside time_partial)
open Submission.Lib.CliffordStripSigned (domain_convex)
open Submission.Lib.CliffordSliceFit (Small)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Drive

abbrev Pair := ℝ × ℝ

structure Range (A : Function2) : Prop where
  margin : CliffordStripTrials.Margins (1/100) A
  cap : ∀ p ∈ domain, |A p| ≤ 10^10 ∧ |dr (time A) p| ≤ 10^10 ∧ dt (time A) p ≤ 10^10

abbrev Position := Pair × ℝ × ℝ × ℝ

def Meets (S : Set Position) (A : Function2) :=
  ∀ p ∈ domain, (p,A p,dr A p,dt A p) ∈ S

variable {a f : Function2}

theorem reference (r : CliffordStripSeed.Seed a f) : Reference 1 a f := by
  refine ⟨r.amplitude,r.smooth,r.odd,fun j hj p hp => (r.small j hj p hp).le,?_,r.room⟩
  have hm := (r.room a r.amplitude fun j _ p _ => by
    simp only [sub_self,norm_zero,allowance]; positivity).1
  intro p hp
  have hn := CliffordStripSpeed.speedSq_pos le_rfl (by norm_num) r.amplitude.1 hm hp
  unfold defect
  rw [show CliffordProfile.scale 1 = 0 by simp [CliffordProfile.scale],one_mul,
    show (p.1,CliffordSupport.Quadratic.T a p) = CliffordTriangle.Triangle.chart a p from rfl,
    ← r.start p hp,CliffordStripSeed.raw,div_mul_cancel₀ _ (pow_ne_zero 3
      (Real.sqrt_pos.mpr hn).ne'),sub_self]

/-- The radial bound can increase near the outer face. -/
structure Band where
  R : Function2
  Q : Function2
  rad : Continuous R
  ang : Continuous Q
  size : ∀ p ∈ domain, 0 < R p ∧ R p ≤ 1/10^5 ∧ |p.1-1| * R p ≤ 1/10^6 ∧
    0 < Q p ∧ Q p ≤ 1/10^6

namespace Band
variable (b : Band) {a f A V : Function2} {p : Pair}

def Fits (V : Function2) : Prop :=
  ∀ p ∈ domain, |dr V p| ≤ b.R p ∧ |dt V p| ≤ b.Q p

def Inner (V : Function2) : Prop :=
  ∀ p ∈ domain, |dr V p| < b.R p ∧ |dt V p| < b.Q p

def tube (a : Function2) : Set Position :=
  {x | |x.2.1 - a x.1| ≤ 1/10^6 ∧ |x.2.2.1 - dr a x.1| ≤ b.R x.1 ∧
    |x.2.2.2 - dt a x.1| ≤ b.Q x.1}

theorem initial (a : Function2) : Meets (b.tube a) a := by
  intro p hp
  obtain ⟨hr,_,_,ht,_⟩ := b.size p hp
  simp only [tube,mem_ofPred,sub_self,abs_zero]
  exact ⟨by norm_num,hr.le,ht.le⟩

theorem difference (ha : Amplitude a) (hA : Amplitude A) : Amplitude (A-a) :=
  ⟨hA.1.sub ha.1,fun r q => by simp [hA.2,ha.2]⟩

theorem bounds (ha : Amplitude a) (hA : Amplitude A) (hm : Meets (b.tube a) A) :
    (∀ p ∈ domain, |(A-a) p| ≤ 1/10^6) ∧ b.Fits (A-a) := by
  refine ⟨fun p hp => (hm p hp).1,fun p hp => ?_⟩
  rw [dr,dt,fderiv_sub (hA.1.differentiable (by simp) _) (ha.1.differentiable (by simp) _)]
  exact (hm p hp).2

theorem small (ha : Amplitude a) (hA : Amplitude A) (hm : Meets (b.tube a) A) :
    Small (1/10^6) (A-a) := by
  have he := difference ha hA
  refine ⟨he.1,he.2,fun p hp => ?_⟩
  obtain ⟨h₀,h₁⟩ := b.bounds ha hA hm
  obtain ⟨_,_,hr,_,hq⟩ := b.size p hp
  refine ⟨h₀ p hp,((h₁ p hp).2.trans hq),?_⟩
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (h₁ p hp).1 (abs_nonneg _)).trans hr

theorem gradient (h : b.Fits V) (hp : p ∈ domain) : ‖fderiv ℝ V p‖ ≤ 11/10^6 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [show fderiv ℝ V p v = _ from CliffordTriangle.Cylinder.D_split V v p,Real.norm_eq_abs]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  obtain ⟨_,hr,_,_,hq⟩ := b.size p hp
  have h₁ : |v.1| ≤ ‖v‖ := by simp [← Real.norm_eq_abs,Prod.norm_def]
  have h₂ : |v.2| ≤ ‖v‖ := by simp [← Real.norm_eq_abs,Prod.norm_def]
  exact (add_le_add (mul_le_mul h₁ ((h p hp).1.trans hr) (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul h₂ ((h p hp).2.trans hq) (abs_nonneg _) (norm_nonneg _))).trans_eq (by ring)

theorem value (hv : Amplitude V) (h : b.Fits V) (hm : mass V ≤ 7/10^68)
    (hp : p ∈ domain) : |V p| < 1/10^6 := by
  rw [← Real.norm_eq_abs]
  exact (CliffordStripMass.value domain_convex hv (hm.trans (by norm_num))
    (fun p hp => b.gradient h hp) hp).trans_lt (by norm_num)

theorem boundA (h : Sharp a) (hA : Amplitude A) (hm : Meets (b.tube a) A)
    (hp : p ∈ domain) :
    |A p| ≤ 2*10^9 ∧ ‖fderiv ℝ A p‖ ≤ 2*10^9 := by
  have h₀ := h.size 0 (by decide) p hp
  have h₁ := h.size 1 (by decide) p hp
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h₀
  rw [norm_iteratedFDeriv_one] at h₁
  obtain ⟨hv,hf⟩ := b.bounds h.amplitude hA hm
  have hu := b.gradient hf hp
  rw [fderiv_sub (hA.1.differentiable (by simp) _) (h.amplitude.1.differentiable (by simp) _)] at hu
  constructor
  · have hv' : |A p - a p| ≤ 1/10^6 := hv _ hp
    linarith only [hv',h₀,abs_sub_abs_le_abs_sub (A p) (a p)]
  · linarith only [hu,h₁,norm_sub_norm_le (fderiv ℝ A p) (fderiv ℝ a p)]

theorem range (h : Sharp a) (hA : Amplitude A) (hm : Meets (b.tube a) A) : Range A := by
  have hv := b.small h.amplitude hA hm
  have hw := h.stable hv
  rw [add_sub_cancel] at hw
  refine ⟨⟨hA.2,?_,?_,?_,hw⟩,?_⟩
  · intro p hp
    obtain ⟨g,_,he,hg⟩ := h.global
    have hl := hg p
    rw [he (inside hp)] at hl
    have hv' : |A p - a p| ≤ 1/10^6 := (hv.test p hp).1
    linarith [(abs_le.mp hv').1]
  · intro p hp
    have hl := h.dt_le p (inside hp)
    rw [time_partial h.amplitude] at hl
    rw [time_partial hA]
    have hz : |p.2 * (dt A p - dt a p)| ≤ 1/10^6 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hp.1.trans hp.2)).trans
        ((hm p hp).2.2.trans (b.size p hp).2.2.2.2)
    have hv' : |A p - a p| ≤ 1/10^6 := (hv.test p hp).1
    linarith only [hl,(abs_le.mp hv').1,(abs_le.mp hz).1]
  · intro p hp
    have hv' : |A p - a p| ≤ 1/10^6 := (hv.test p hp).1
    have ht : (A p - a p)^2 ≤ (1/10^6)^2 := sq_le_sq.mpr (hv'.trans (le_abs_self _))
    have hd : A p ^ 2 ≤ 1001/1000 * a p ^ 2 + 1001*(A p - a p)^2 := by
      linarith only [sq_nonneg (1000*A p - 1001*a p)]
    have hu := (mul_le_of_le_one_left (sq_nonneg (A p-a p)) (hp.1.trans hp.2)).trans ht
    linarith only [hu,mul_le_mul_of_nonneg_left hd (abs_nonneg p.2),h.upper _ hp]
  · intro p hp
    obtain ⟨hv',hf⟩ := b.boundA h hA hm hp
    have ht : ‖fderiv ℝ (time A) p‖ ≤ 5*10^9 := by
      change ‖fderiv ℝ (Prod.snd * A) p‖ ≤ _
      rw [fderiv_mul differentiableAt_snd (hA.1.differentiable (by simp) _)]
      apply (norm_add_le ..).trans
      rw [norm_smul,norm_smul,fderiv_snd,Real.norm_eq_abs,Real.norm_eq_abs]
      have hh : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
      linarith only [mul_le_of_le_one_right (abs_nonneg (A p)) hh,
        mul_le_of_le_one_left (norm_nonneg (fderiv ℝ A p)) (hp.1.trans hp.2),hv',hf]
    have hb (v : Pair) (hv : ‖v‖ = 1) : |fderiv ℝ (time A) p v| ≤ 10^10 := by
      rw [← Real.norm_eq_abs]
      apply ((fderiv ℝ (time A) p).le_opNorm v).trans
      rw [hv,mul_one]
      exact ht.trans (by norm_num)
    exact ⟨hv'.trans (by norm_num),hb (1,0) (by simp),
      (le_abs_self _).trans (hb (0,1) (by simp))⟩

end Band
end Submission.Obl.Clifford__gaussianFirstBarrier.Drive
