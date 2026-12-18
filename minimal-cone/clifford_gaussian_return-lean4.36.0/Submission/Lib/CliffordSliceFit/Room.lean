import Submission.Lib.CliffordSliceFit.Tip

/-! # Window slack for changes with small weighted first derivatives -/

open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordTriangle.Cylinder (jet_prod jet_congr jet_comp jet_fst jet_snd)
open Submission.Lib.CliffordSquare
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordStripTrials (Margins domain)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSliceFit

variable {A B f g : ℝ × ℝ → ℝ} {r x z : ℝ} {p : ℝ × ℝ}

open Submission.Lib.CliffordWindowSeed (measure window_of_bound)
open Submission.Lib.CliffordWindowChart (height_deriv shape_germ)
open Submission.Lib.CliffordStripModel.Scalar (shape_regular)

def Sym (A : ℝ × ℝ → ℝ) := ∀ r q : ℝ, A (r,-q) = A (r,q)

structure Small (ε : ℝ) (B : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ B
  sym : Sym B
  test : ∀ p ∈ domain, |B p| ≤ ε ∧ |dt B p| ≤ ε ∧ |(p.1-1)*dr B p| ≤ ε

def Room (c ε : ℝ) (A : ℝ × ℝ → ℝ) :=
  ∀ B : ℝ × ℝ → ℝ, Small ε B → Margins c (A+B)

variable {c ε : ℝ}

theorem Room.window (hr : Room c ε A) (hε : 0 < ε) : Window A := by
  have h : Small ε 0 := by
    refine ⟨contDiff_const,fun _ _ => rfl,fun p _ => ?_⟩
    simp [dr,dt,hε.le]
  have hh := hr _ h
  rw [add_zero] at hh
  exact hh.window

theorem combine {u v : ℝ} (hu : |u| ≤ ε/2) (hv : |v| ≤ ε/2) : |u+v| ≤ ε :=
  (abs_add_le _ _).trans ((add_le_add hu hv).trans_eq (add_halves _))

theorem Room.change (h : Room c ε A) (hb : Small (ε/2) B) : Room c (ε/2) (A+B) := by
  intro C hc
  rw [add_assoc]
  apply h
  refine ⟨hb.smooth.add hc.smooth, fun r q => by simp only [Pi.add_apply,hb.sym r q,hc.sym r q],?_⟩
  intro p hp
  obtain ⟨a,b,d⟩ := hb.test p hp
  obtain ⟨a',b',d'⟩ := hc.test p hp
  rw [dr_add hb.smooth hc.smooth,dt_add hb.smooth hc.smooth,Pi.add_apply,Pi.add_apply,Pi.add_apply,mul_add]
  exact ⟨combine a a',combine b b',combine d d'⟩

theorem mult {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ ε) : |a*b| ≤ ε := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg b) ha).trans hb

theorem norm_measure (hb : Small ε B) (hr : 0 < r) (hr' : r ≤ 1) (hz : |z| ≤ 1) :
    ‖measure (shape B) r z‖ ≤ 5 * ε := by
  have hq : |r*z| ≤ r := by
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hz
  obtain ⟨hb₀,hb₁,hb₂⟩ := hb.test (r,r*z) ⟨hq,hr'⟩
  have hε := (abs_nonneg _).trans hb₀
  have hs : |√r| ≤ 1 := by rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_one]; exact hr'
  have hu : |1-r| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hv : |r| ≤ 1 := by rwa [abs_of_pos hr]
  have hd := (hb.smooth.differentiable (by simp) (r,r*z)).hasFDerivAt
  have hrB := hd.comp_hasDerivAt (f := fun t => (t,t*z)) r
    ((hasDerivAt_id' r).prodMk ((hasDerivAt_id' r).mul_const z))
  have htB := hd.comp_hasDerivAt (f := fun t => (r,r*t)) z
    ((hasDerivAt_const z r).prodMk ((hasDerivAt_id' z).const_mul r))
  have hy := shape_regular hb.smooth hr z
  have hd₁ := (along_r hy).unique (((hasDerivAt_id' r).sqrt hr.ne').fun_mul hrB)
  have hd₂ := (along_x hy).unique (htB.const_mul (√r))
  have split (w : ℝ × ℝ) : fderiv ℝ B (r,r*z) w =
      w.1 * dr B (r,r*z) + w.2 * dt B (r,r*z) :=
    Submission.Lib.CliffordTriangle.Cylinder.D_split B w _
  simp only [split,one_mul,mul_one,zero_mul,zero_add] at hd₁ hd₂
  have he : 2*r*(1-r)*dr (shape B) (r,z) =
      √r*((1-r)*B (r,r*z) - 2*r*((r-1)*dr B (r,r*z)) +
        2*r*((1-r)*(z*dt B (r,r*z)))) := by
    rw [hd₁,show 1/(2*√r) = √r/(2*r) by
      have h := Real.sqrt_pos.mpr hr
      field_simp
      nlinarith [Real.sq_sqrt hr.le]]
    field_simp
    ring
  simp only [CliffordWindowSeed.measure,Prod.norm_def,Real.norm_eq_abs,max_le_iff,he,hd₂]
  refine ⟨(mult hs hb₀).trans (by linarith),mult hs ?_,(mult hs (mult hv hb₁)).trans
    (by linarith)⟩
  have ha := mult hu hb₀
  have h₂ := mult hv hb₂
  have h₃ := mult hv (mult hu (mult hz hb₁))
  rw [mul_assoc 2,mul_assoc 2]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add_left (abs_sub _ _) _).trans ?_
  rw [abs_mul 2,abs_mul 2,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem measure_sum (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B)
    (hr : 0 < r) (z : ℝ) :
    measure (shape (A+B)) r z = measure (shape A) r z + measure (shape B) r z := by
  have he : shape (A+B) = shape A + shape B := by
    ext p
    simp only [shape,Pi.add_apply,mul_add]
  rw [he]
  have h₁ := (shape_regular ha hr z).differentiableAt (by simp)
  have h₂ := (shape_regular hb hr z).differentiableAt (by simp)
  simp [CliffordWindowSeed.measure,dr,dt,fderiv_add h₁ h₂,mul_add,Prod.mk_add_mk]

theorem start :
    ∃ (A : ℝ × ℝ → ℝ) (c ε : ℝ), ContDiff ℝ ∞ A ∧ Sym A ∧
      A =ᶠ[𝓝 (0,0)] affine ∧ 0 < c ∧ 0 < ε ∧ Room c ε A := by
  obtain ⟨A,ha,_,ht,hw⟩ := CliffordTip.prescribe affine_smooth (fun _ _ => rfl)
    (by norm_num [affine]) (by norm_num : (0:ℝ)<1/1000000)
  obtain ⟨a,ha',hl⟩ := ha.bound
  obtain ⟨b,hb',hb⟩ := CliffordWindowChart.compact.exists_forall_le'
    (dt_smooth (time_smooth ha)).continuous.continuousOn (fun p _ => ha.slope p)
  let ε := min (min (a/2) (b/4)) (1/1000000)
  have hp : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ : (ε ≤ a/2 ∧ ε ≤ b/4) ∧ ε ≤ 1/1000000 :=
    by rw [← le_min_iff,← le_min_iff]
  refine ⟨A,ε,ε,ha.smooth,ha.even,ht,hp,hp,?_⟩
  intro B hB
  have hu : Window (A+B) := by
    apply window_of_bound
    intro r z hr hr' hz
    rw [measure_sum ha.smooth hB.smooth hr,add_sub_right_comm]
    exact (norm_add_le _ _).trans_lt (by
      linarith [(hw r z hr hr' hz).1,norm_measure hB hr hr' hz])
  refine ⟨fun r q => by simp only [Pi.add_apply,ha.even,hB.sym r q],?_,?_,?_,hu⟩
  · intro p h
    rw [Pi.add_apply]
    linarith [hl p,(abs_le.mp (hB.test p h).1).1]
  · rintro ⟨r,q⟩ h
    have he : time (A+B) = time A + time B := by ext; simp [time,mul_add]
    have hd := (height_deriv (r := r) (q := q) hB.smooth.contDiffAt).unique
      ((hasDerivAt_id' q).fun_mul (along_x hB.smooth.contDiffAt))
    obtain ⟨u,v,_⟩ := hB.test (r,q) h
    rw [he,dt_add (time_smooth ha) (show ContDiff ℝ ∞ (time B) from contDiff_snd.mul hB.smooth),
      Pi.add_apply,hd,one_mul]
    linarith [hb _ h,(abs_le.mp u).1,(abs_le.mp (mult (show |q| ≤ 1 from h.1.trans h.2) v)).1]
  · intro p h
    exact (CliffordWindowBounds.upper hu h.2 h.1).trans (by linarith)

end Submission.Lib.CliffordSliceFit
