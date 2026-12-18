import Submission.Lib.CliffordReflection.Coercive

/-! # Finite differences along the Gaussian prescribed path -/

open MeasureTheory Set
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordTriangle.Triangle (Data)
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordWindow (Window strip variation)
open Submission.Lib.CliffordSecant
open Submission.Lib.CliffordGaussianGap (N component)
open Submission.Lib.CliffordScaleEnergy (shape_bound small_prescription)
open Submission.Lib.CliffordStripDrive (Reference)
noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordReflection

variable {a f A B : Function2} {p : Point} {s t δ : ℝ}

def height (A : Function2) (p : Point) := p.1*p.2*amp A p

def force (f : Function2) (t : ℝ) (A : Function2) (p : Point) :=
  √p.1 * t * f (p.1,height A p) * (1 + variation (amp A) p ^ 2)

theorem height_bound (ha : Data A) (hp : p ∈ strip) : |height A p| ≤ 1 := by
  have hq : |p.1*p.2| ≤ p.1 := by
    rw [abs_mul,abs_of_pos hp.1.1]
    exact mul_le_of_le_one_right hp.1.1.le (abs_le.mpr (strip_subset hp).2)
  have he : |p.1*p.2| * (amp A p)^2 ≤ 1 := (ha.upper _ _ hq hp.1.2.le).le
  have h := mul_le_mul (hq.trans hp.1.2.le) he (by positivity) zero_le_one
  rw [← mul_assoc,← sq,sq_abs,← mul_pow,one_mul] at h
  change height A p ^ 2 ≤ 1 at h
  nlinarith [sq_abs (height A p)]

theorem prescription_diff (h : Reference 1 a f) (ha : Data A) (hb : Data B)
    (hp : p ∈ strip) :
    |f (p.1,height B p) - f (p.1,height A p)| ≤ |component (diff A B) p| / 10^15 := by
  have hm {W} (hw : Data W) : (p.1,height W p) ∈ Metric.closedBall (0:Point) 2 := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    simp only [Real.norm_eq_abs,abs_of_pos hp.1.1]
    constructor <;> linarith [height_bound hw hp,hp.1.2]
  have hd (x : Point) (hx : x ∈ Metric.closedBall (0:Point) 2) : ‖fderiv ℝ f x‖ ≤ 1/10^15 := by
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    have h' := h.small 1 (by decide) x hx
    rw [norm_iteratedFDeriv_one] at h'
    norm_num at h' ⊢
    exact h'
  have he := (convex_closedBall (0:Point) 2).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h.smooth.differentiable (by simp) x) hd (hm ha) (hm hb)
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_right (norm_nonneg _),
    Real.norm_eq_abs,Real.norm_eq_abs] at he
  have hh : height B p - height A p = √p.1 * component (diff A B) p := by
    delta height component diff
    simp only [Pi.sub_apply]
    linear_combination -p.2*(amp B p-amp A p)*Real.sq_sqrt hp.1.1.le
  rw [hh,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at he
  have hh' := mul_le_of_le_one_left (abs_nonneg (component (diff A B) p))
    (Real.sqrt_le_one.mpr hp.1.2.le)
  linarith only [he,hh']

theorem bound_force (h : Reference 1 a f) (ha : Data A) (hb : Data B)
    (wa : Window A) (wb : Window B) (hp : p ∈ strip) (ht : |t| ≤ 1)
    (hf : |f (p.1,height A p)| ≤ δ) :
    |force f t B p - force f s A p| ≤ 10*δ*|t-s| + |component (diff A B) p| / 10000 := by
  let x := variation (amp A) p
  let y := variation (amp B) p
  let u := f (p.1,height A p)
  let v := f (p.1,height B p)
  let m := component (diff A B) p
  have hx : |x| ≤ 3 := shape_bound wa hp
  have hy : |y| ≤ 3 := shape_bound wb hp
  have hm : p.2 * (y-x) = m := by
    dsimp only [x,y,m]
    delta variation component diff
    simp only [Pi.sub_apply]
    ring
  have h₀ : |√p.1| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr hp.1.2.le
  have hh : |u| ≤ 3/10^15 * |p.2| := by
    have he : height A p = √p.1 * p.2 * x := by
      dsimp only [x]
      delta height variation
      linear_combination -p.2*amp A p*Real.sq_sqrt hp.1.1.le
    apply (small_prescription h (strip_subset hp).1 (height_bound ha hp)).2.2.trans
    rw [he,abs_mul,abs_mul]
    calc
      _ ≤ 1/10^15 * (1*|p.2| *3) := by gcongr
      _ = _ := by ring
  have h1 : |1+x^2| ≤ 10 := by rw [abs_of_nonneg (by positivity)]; nlinarith [sq_abs x,abs_nonneg x]
  have h2 : |1+y^2| ≤ 10 := by rw [abs_of_nonneg (by positivity)]; nlinarith [sq_abs y,abs_nonneg y]
  have h3 : |y+x| ≤ 6 := (abs_add_le _ _).trans (by linarith)
  have hd : |v-u| ≤ |m| / 10^15 := prescription_diff h ha hb hp
  have hmain : |√p.1*(t-s)*u*(1+x^2)| ≤ 10*δ*|t-s| := by
    rw [abs_mul,abs_mul,abs_mul]
    change |u| ≤ δ at hf
    have hδ := (abs_nonneg _).trans hf
    calc
      _ ≤ 1*|t-s| *δ*10 := by gcongr
      _ = _ := by ring
  have hdiff : |√p.1*t*(v-u)*(1+y^2)| ≤ 10*|m| / 10^15 := by
    rw [abs_mul,abs_mul,abs_mul]
    calc
      _ ≤ 1*1*(|m|/10^15)*10 := by gcongr
      _ = _ := by ring
  have hcross : |√p.1*t*u*(y-x)*(y+x)| ≤ 18*|m|/10^15 := by
    rw [abs_mul,abs_mul,abs_mul,abs_mul]
    calc
      _ ≤ 1*1*(3/10^15*|p.2|)*|y-x| *6 := by gcongr
      _ = _ := by rw [← hm,abs_mul]; ring
  have eq : force f t B p - force f s A p = √p.1*(t-s)*u*(1+x^2) +
      √p.1*t*(v-u)*(1+y^2) + √p.1*t*u*(y-x)*(y+x) := by
    change √p.1*t*v*(1+y^2) - √p.1*s*u*(1+x^2) = _
    ring
  rw [eq]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  change _ ≤ 10*δ*|t-s| + |m|/10000
  linarith only [hmain,hdiff,hcross,abs_nonneg m]

open Submission.Lib.CliffordGaussianGap (amp_mass amp_zero mass_nonneg)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive (Amplitude)

theorem Reflects.path {R : Function2 →ₗ[ℝ] Function2} (hr : Reflects R)
    (h : Reference 1 a f) (ha : Data A) (hb : Data B) (wa : Window A) (wb : Window B)
    (hi : Represents A (force f s A)) (hj : Represents B (force f t B)) (ht : |t| ≤ 1)
    (hf : ∀ p ∈ strip, |f (p.1,height A p)| ≤ δ) :
    Submission.Lib.CliffordStripDrive.mass (B-A) ≤ (1100*δ*|t-s|)^2 := by
  rw [← amp_mass]
  change N (diff A B) ≤ _
  rw [show 1100*δ*|t-s| = 110*(10*δ*|t-s|) by ring]
  exact hr.error ha hb wa wb hi hj fun p hp => bound_force h ha hb wa wb hp ht (hf p hp)

theorem Reflects.unique {R : Function2 →ₗ[ℝ] Function2} (hr : Reflects R)
    (h : Reference 1 a f) (ha : Data A) (hb : Data B) (wa : Window A) (wb : Window B)
    (hi : Represents A (force f t A)) (hj : Represents B (force f t B)) (ht : |t| ≤ 1) :
    EqOn A B domain := by
  have hz := hr.path h ha hb wa wb hi hj ht (δ := 1/10^20) (fun p hp =>
    (small_prescription h (strip_subset hp).1 (height_bound ha hp)).1)
  simp only [sub_self,abs_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),← amp_mass] at hz
  have hd : Amplitude (B-A) :=
    ⟨hb.smooth.sub ha.smooth, fun r q => by simp only [Pi.sub_apply,hb.even,ha.even]⟩
  intro p hp
  exact (sub_eq_zero.mp (amp_zero hd (le_antisymm hz (mass_nonneg _)) p hp)).symm

end Submission.Lib.CliffordReflection
