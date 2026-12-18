import Submission.Obl.Clifford__gaussianProfile.Integral
import Submission.Lib.CliffordThinTrial

/-! # Keeping the accuracy of the trial inside the mass estimate

At the moving chart we need only a small first derivative of the prescription.
The stronger zeroth order bound is used on the initial chart alone. -/
open Set Metric MeasureTheory
open scoped ContDiff
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordTriangle.Triangle (chart time)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripSeed (Seed)
open Submission.Lib.CliffordThinTrial (Sharp inside)
open Submission.Lib.CliffordWindow (strip variation)
open Submission.Lib.CliffordGaussianGap
open Submission.Lib.CliffordEnergy (amp strip_measurable)
open Submission.Obl.Clifford__gaussianDriveEnergy (lower)
open Submission.Obl.Clifford__gaussianDriveEnergy.Force (weak)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Drive

variable {a f A V F : Function2} {x p : Pair} {t : ℝ}

def Accurate (a f : Function2) : Prop :=
  ∀ x ∈ domain, |f (chart a x)| ≤ 1/10^44

theorem in_ball (m : Margins (1/100) A) (hx : x ∈ domain) :
    chart A x ∈ closedBall (0 : Pair) 2 := by
  have hv : (time A x)^2 ≤ 1 := by
    rw [time,mul_pow,← sq_abs x.2,sq, mul_assoc]
    exact (mul_le_mul (hx.1.trans hx.2) (m.upper x hx) (by positivity) zero_le_one).trans
      (by norm_num)
  rw [mem_closedBall,dist_zero_right,chart,Prod.norm_def,max_le_iff]
  simp only [Real.norm_eq_abs,abs_of_nonneg ((abs_nonneg _).trans hx.1)]
  exact ⟨hx.2.trans (by norm_num),by nlinarith [sq_abs (time A x)]⟩

theorem shifted (r : Reference 1 a f) (h : Accurate a f) (m : Margins (1/100) A)
    (hx : x ∈ domain) :
    |f (chart A x)| ≤ 1/10^44 + 1/10^15 * |x.2 * (A-a) x| := by
  have ma := (r.room a r.amplitude fun j _ y _ => by
    simp only [sub_self,norm_zero,allowance]; positivity).1
  have hd (y : Pair) (hy : y ∈ closedBall (0 : Pair) 2) : ‖fderiv ℝ f y‖ ≤ 1/10^15 := by
    rw [mem_closedBall,dist_zero_right] at hy
    have hb := r.small 1 (by decide) y hy
    rw [norm_iteratedFDeriv_one] at hb
    exact hb.trans (by norm_num)
  have hl := (convex_closedBall (0 : Pair) (2:ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => r.smooth.differentiable (by simp) y) hd (in_ball ma hx) (in_ball m hx)
  rw [show chart A x - chart a x = ((0:ℝ),x.2*(A-a) x) by
    ext <;> simp [chart,time,mul_sub],Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),
    Real.norm_eq_abs,Real.norm_eq_abs] at hl
  exact (abs_sub_abs_le_abs_sub (f (chart A x)) (f (chart a x))).trans hl |>
    fun hh => by linarith only [hh,h x hx]

theorem signed (r : Reference 1 a f) (h : Accurate a f) (m : Margins (1/100) A)
    (hp : p ∈ strip) :
    f (p.1,p.1*p.2*amp A p) ^ 2 ≤ 2/10^88 + 2/10^30*(component (amp (A-a)) p)^2 := by
  have hl := shifted r h m (Cost.cone _ hp)
  let y := (p.1,p.1*p.2*amp A p)
  let v := p.1*p.2*amp (A-a) p
  have hd : v^2 ≤ (component (amp (A-a)) p)^2 := by
    rw [component_sq _ _ hp,show v = p.1*(p.2*amp (A-a) p) by unfold v; ring,mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hp.1.1,hp.1.2]) (sq_nonneg _)
  change |f y| ≤ 1/10^44 + 1/10^15 * |v| at hl
  have hv := sq_le_sq.mpr (hl.trans (le_abs_self _))
  have hh := sq_nonneg ((1:ℝ)/10^44 - 1/10^15 * |v|)
  change f y ^ 2 ≤ _
  rw [add_sq,mul_pow,sq_abs] at hv
  rw [sub_sq,mul_pow,sq_abs] at hh
  linarith only [hv,hh,hd]

theorem pointwise (r : Reference 1 a f) (h : Accurate a f) (m : Margins (1/100) A)
    (ht : t ∈ Ioc (0:ℝ) 1) (F : Function2) (hp : p ∈ strip) :
    (drive f t 1 A F p)^2 ≤ 4/10^86 + 4/10^28*(component (amp (A-a)) p)^2 +
      4/10^24*(component F p)^2 := by
  let b := variation (amp A) p
  let z := f (p.1,p.1*p.2*amp A p)
  have hb : b ^ 2 ≤ 3^2 := sq_le_sq.mpr
    ((CliffordScaleEnergy.shape_bound m.window hp).trans (le_abs_self _))
  have hc : (1+b^2)^2 ≤ 100 := by
    apply (pow_le_pow_left₀ (by positivity) (add_le_add_right hb 1) 2).trans
    norm_num
  have he : drive f t 1 A F p - drive f t 0 A F p = √p.1 * z * (1+b^2) := by
    unfold drive b z
    ring
  have hu : (drive f t 1 A F p - drive f t 0 A F p)^2 ≤
      (2/10^88 + 2/10^30*(component (amp (A-a)) p)^2)*100 := by
    rw [he,mul_pow,mul_pow,Real.sq_sqrt hp.1.1.le]
    exact mul_le_mul ((mul_le_of_le_one_left (sq_nonneg z) hp.1.2.le).trans
      (signed r h m hp)) hc (sq_nonneg _) (by positivity)
  linarith only [hu,drive_bound r ht m F 0 p hp,
    sq_nonneg (drive f t 1 A F p - 2*drive f t 0 A F p)]

theorem sharpNorm (r : Reference 1 a f) (h : Accurate a f) (m : Margins (1/100) A)
    (ht : t ∈ Ioc (0:ℝ) 1) (ha : Continuous A) (hf : Continuous F) :
    normSq (drive f t 1 A F) ≤ 4/10^86 + 4/10^28*mass (A-a) + 4/10^24*N F := by
  have hc : Continuous (amp (A-a)) := (ha.sub r.amplitude.1.continuous).comp
    (continuous_fst.prodMk (continuous_fst.mul continuous_snd))
  have h₀ := density_integrable.mul_const (4/10^86)
  have h₁ := (component_integrable hc).const_mul (4/10^28)
  have h₂ := (component_integrable hf).const_mul (4/10^24)
  have hj := normSq_integrable (drive_continuous r.smooth ha hf t 1)
  have hi := setIntegral_mono_on hj ((h₀.add h₁).add h₂) strip_measurable (by
    intro p hp
    simp only [Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (pointwise r h m ht F hp)
      (density_pos _ hp).le).trans_eq (by ring))
  rw [integral_add' (h₀.add h₁) h₂,integral_add' h₀ h₁,integral_const_mul,integral_const_mul,
    integral_mul_const] at hi
  rw [← amp_mass,N_eq,N_eq]
  exact hi.trans (add_le_add (add_le_add (mul_le_of_le_one_left (by norm_num) density_bound)
    le_rfl) le_rfl)

theorem sharpInverse (r : Reference 1 a f) (h : Accurate a f) (ht : t ∈ Ioc (0:ℝ) 1)
    (s : Leaf) (hs : Solves 1 f t s.A) (hb : mass (s.A-a) ≤ budget 43 t ^ 2) :
    Invert 43 f t s.A := by
  refine ⟨(inversion r ht hs).1,?_⟩
  intro V hv
  have hc := CliffordScaleEnergy.amp_test hv.1
  have ha := s.matchG.data
  have hm := s.range.margin
  have hi := inverse ha hm.window (by norm_num : (0:ℝ) < 1/100) le_rfl
    (lower _ ha hm.window) hc (normSq_integrable
      (drive_continuous r.smooth s.amp.1.continuous hc.1.continuous t 1))
    (weak f t _ r.smooth s.amp hm hs V 1 hv)
  have hu := sharpNorm r h hm ht s.amp.1.continuous hc.1.continuous
  have hw : budget 43 t ^ 2 ≤ ((264:ℝ)/10^43)^2 :=
    pow_le_pow_left₀ (positive 43 ⟨ht.1.le,ht.2⟩).le (by unfold budget; linarith [ht.1]) 2
  rw [← amp_mass]
  linarith only [hi,hu,hb.trans hw]

end Submission.Obl.Clifford__gaussianProfile.Drive
