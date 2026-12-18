import Submission.Lib.CliffordWindow

/-! # Mixed second variation on the fixed triangle strip

The jet uses the derivative along logarithmic affine radius. Its continuous
extension to both radial ends gives absolute integrability.

Adapted from: here:o022
The proof of weight_cont uses the smooth cutoff computation in x0063's
Submission/Lib/CliffordGreen/Weight.lean (028df1f). -/
open MeasureTheory Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordWindow
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordEnergy

abbrev Point := ℝ × ℝ
abbrev Space := ℝ × ℝ × ℝ × ℝ

def closedStrip : Set Point := Icc 0 1 ×ˢ Icc (-1) 1
def amp (A : Function2) : Function2 := fun p => A (p.1,p.1*p.2)

/-- Jet of √r F, with first component reserved for the fixed angular coordinate. -/
def vel (F : Function2) (p : Point) : Space :=
  (0, Real.sqrt p.1 * F p, Real.sqrt p.1 * (1-p.1) * (F p + 2*p.1*dr F p),
     Real.sqrt p.1 * dt F p)
def base (A : Function2) (p : Point) : Space := (p.2,(vel (amp A) p).2)
def mass (x : Space) : ℝ := Cylinder.area 1 x.1 x.2.1 x.2.2.1 x.2.2.2
def lag (x : Space) : ℝ := Real.sqrt (mass x)
def hess := fderiv ℝ (fderiv ℝ lag)

variable {A F Y Z : ℝ × ℝ → ℝ} {p : Point}

theorem amp_smooth (h : Triangle.Data A) : ContDiff ℝ ∞ (amp A) :=
  h.smooth.comp (contDiff_fst.prodMk (contDiff_fst.mul contDiff_snd))

theorem vel_cont (hf : ContDiff ℝ ∞ F) : Continuous (vel F) := by
  have hr := (dr_smooth hf).continuous
  have hz := (dt_smooth hf).continuous
  have h := hf.continuous
  delta vel
  fun_prop

theorem base_cont (h : Triangle.Data A) : Continuous (base A) :=
  continuous_snd.prodMk (vel_cont (amp_smooth h)).snd

theorem strip_subset : strip ⊆ closedStrip :=
  Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem strip_measurable : MeasurableSet strip := measurableSet_Ioo.prod measurableSet_Ioo

theorem mass_pos (h : Triangle.Data A) (hp : p ∈ closedStrip) : 0 < mass (base A p) := by
  have hr : 0 ≤ p.1 := hp.1.1
  have hz : |p.2| ≤ 1 := abs_le.mpr hp.2
  apply Cylinder.area_pos zero_le_one hz
  change |p.2 * (Real.sqrt p.1 * A (p.1,p.1*p.2))^2| < 1
  rw [mul_pow,Real.sq_sqrt hr,← mul_assoc,mul_comm p.2,
    abs_mul,abs_of_nonneg (sq_nonneg (A _))]
  exact h.upper _ _ (by rw [abs_mul,abs_of_nonneg hr]; exact mul_le_of_le_one_right hr hz) hp.1.2

theorem lag_smooth {x : Space} (hx : 0 < mass x) : ContDiffAt ℝ ∞ lag x := by
  have h : ContDiff ℝ ∞ mass := by delta mass Cylinder.area; fun_prop
  exact h.contDiffAt.sqrt hx.ne'

theorem vel_eq (hf : ContDiff ℝ ∞ F) (hr : 0 < p.1) :
    vel F p = (0, variation F p, 2*p.1*(1-p.1) * dr (variation F) p,
      dt (variation F) p) := by
  have hq : DifferentiableAt ℝ (variation F) p :=
    (differentiableAt_fst.sqrt hr.ne').mul (hf.differentiable (by simp) p)
  rcases p with ⟨r,z⟩
  change 0 < r at hr
  have hd := (hf.differentiable (by simp) (r,z)).hasFDerivAt
  have ar : HasDerivAt (fun s => (s,z)) (1,0) r :=
    (hasDerivAt_id' r).prodMk (hasDerivAt_const r z)
  have az : HasDerivAt (fun s => (r,s)) (0,1) z :=
    (hasDerivAt_const z r).prodMk (hasDerivAt_id' z)
  have hd1 : dr (variation F) (r,z) = 1 / (2 * Real.sqrt r) * F (r,z) +
      Real.sqrt r * dr F (r,z) :=
    (hq.hasFDerivAt.comp_hasDerivAt (l := variation F) (f := fun s => (s,z)) r ar).unique
      ((Real.hasDerivAt_sqrt hr.ne').fun_mul (hd.comp_hasDerivAt (l := F) (f := fun s => (s,z)) r ar))
  have hd2 : dt (variation F) (r,z) = Real.sqrt r * dt F (r,z) :=
    (hq.hasFDerivAt.comp_hasDerivAt z az).unique
      ((hd.comp_hasDerivAt z az).const_mul (Real.sqrt r))
  rw [hd1,hd2]
  dsimp only [vel,variation]
  congr 3
  field_simp
  rw [Real.sq_sqrt hr.le]

theorem second_line (x v : Space) (hx : 0 < mass x) :
    deriv (deriv (fun s : ℝ => lag (x + s • v))) 0 = hess x v v := by
  let f := fun s : ℝ => x + s • v
  have d (s : ℝ) : HasDerivAt f v s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add x
  have eq : f 0 = x := by simp [f]
  have hh : ContDiffAt ℝ ∞ lag (f 0) := eq.symm ▸ lag_smooth hx
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ lag) (f 0) := hh.fderiv_right (by simp)
  have hd := ((h1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (d 0)).clm_apply
    (hasDerivAt_const (0:ℝ) v)
  change deriv (deriv (lag ∘ f)) 0 = _
  refine (Filter.EventuallyEq.deriv_eq (show deriv (lag ∘ f) =ᶠ[𝓝 (0:ℝ)]
    fun s => fderiv ℝ lag (f s) v from ?_)).trans ?_
  swap
  · simpa only [Function.comp_apply,map_zero,add_zero,eq,hess] using hd.deriv
  · have hmass : Continuous mass := by delta mass Cylinder.area; fun_prop
    have hm : 0 < mass (f 0) := by rwa [eq]
    filter_upwards [((hmass.continuousAt.comp (d 0).continuousAt).eventually
      (lt_mem_nhds hm))] with s hs
    exact (((lag_smooth hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (d s)).deriv

theorem second_eq (h : Triangle.Data A) (hf : ContDiff ℝ ∞ F) (hp : p ∈ strip) :
    second (Triangle.shape A) (variation F) p = hess (base A p) (vel F p) (vel F p) := by
  have hr : 0 < p.1 := hp.1.1
  rw [← second_line _ _ (mass_pos h (strip_subset hp))]
  have eb : base A p = (p.2, Triangle.shape A p, 2*p.1*(1-p.1)*dr (Triangle.shape A) p,
      dt (Triangle.shape A) p) := by
    delta base
    rw [vel_eq (amp_smooth h) hr]
    rfl
  rw [eb,vel_eq hf hr]
  delta second
  congr 2
  funext s
  dsimp only [lag,mass,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_zero,add_zero]
  congr 1
  delta Cylinder.area Cylinder.radial
  ring

/-- A continuous version of the radial density. -/
def weight (r : ℝ) : ℝ := ((2*(1-r))⁻¹)^3 * expNegInvGlue (2*(1-r))

theorem weight_cont : Continuous weight := by
  have he := (expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤)
    ((Polynomial.X : Polynomial ℝ)^3)).continuous.comp
    (show Continuous (fun r : ℝ => 2*(1-r)) by fun_prop)
  convert! he using 1
  funext x
  dsimp only [Function.comp,weight]
  rw [Polynomial.eval_pow,Polynomial.eval_X]

theorem weight_eq {r : ℝ} (hr : r < 1) : weight r = rho r := by
  delta weight rho expNegInvGlue
  rw [ite_eq_right (by linarith : ¬ 2*(1-r) ≤ 0),div_eq_mul_inv,inv_pow,mul_comm]

def pair (A F Y : Function2) (p : Point) : ℝ :=
  p.1 * weight p.1 * hess (base A p) (vel F p) (vel Y p)

def form (A F Y : Function2) := ∫ p in strip, pair A F Y p

theorem pair_cont (h : Triangle.Data A) (hf : ContDiff ℝ ∞ F) (hy : ContDiff ℝ ∞ Y) :
    ContinuousOn (pair A F Y) closedStrip := by
  intro p hp
  have hd := lag_smooth (mass_pos h hp)
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ lag) (base A p) := hd.fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ hess (base A p) := h1.fderiv_right (by simp)
  apply ContinuousAt.continuousWithinAt
  exact (continuousAt_fst.mul (weight_cont.continuousAt.comp continuousAt_fst)).mul
    (((h2.continuousAt.comp (base_cont h).continuousAt).clm_apply
      (vel_cont hf).continuousAt).clm_apply (vel_cont hy).continuousAt)

theorem pair_int (h : Triangle.Data A) (hf : ContDiff ℝ ∞ F) (hy : ContDiff ℝ ∞ Y) :
    IntegrableOn (pair A F Y) strip :=
  ((pair_cont h hf hy).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set strip_subset

theorem eq_diag (h : Triangle.Data A) (hf : ContDiff ℝ ∞ F) :
    EqOn (fun p : Point => p.1 * rho p.1 *
      second (Triangle.shape A) (variation F) p) (pair A F F) strip := by
  intro p hp
  change p.1 * rho p.1 * _ = _
  delta pair
  rw [second_eq h hf hp,weight_eq hp.1.2]

/-- Absolute integrability of the exact integrand used in CliffordWindow.energy. -/
theorem integrable (h : Triangle.Data A) (hf : ContDiff ℝ ∞ F) :
    IntegrableOn (fun p : Point => p.1 * rho p.1 *
      second (Triangle.shape A) (variation F) p) strip :=
  (pair_int h hf hf).congr_fun (eq_diag h hf).symm strip_measurable

theorem energy_eq (h : Triangle.Data A) (hf : ContDiff ℝ ∞ F) :
    energy A F = form A F F :=
  setIntegral_congr_fun strip_measurable (eq_diag h hf)

theorem symm (h : Triangle.Data A) (F Y : Function2) :
    form A F Y = form A Y F := by
  apply setIntegral_congr_fun strip_measurable
  intro p hp
  have hs := (lag_smooth (mass_pos h (strip_subset hp))).isSymmSndFDerivAt (by simp)
  exact congrArg (p.1 * weight p.1 * ·) (hs (vel F p) (vel Y p))

theorem vel_add (hf : ContDiff ℝ ∞ F) (hy : ContDiff ℝ ∞ Y) (x : Point) :
    vel (F + Y) x = vel F x + vel Y x := by
  delta vel dr dt
  rw [fderiv_add (hf.differentiable (by simp) x) (hy.differentiable (by simp) x)]
  simp only [Pi.add_apply,Prod.mk_add_mk,add_apply,zero_add]
  congr 1
  ext <;> dsimp <;> ring

theorem vel_smul (hf : ContDiff ℝ ∞ F) (s : ℝ) (x : Point) :
    vel (s • F) x = s • vel F x := by
  delta vel dr dt
  rw [fderiv_const_smul (hf.differentiable (by simp) x)]
  simp only [Pi.smul_apply,Prod.smul_mk,smul_apply,smul_eq_mul,mul_zero]
  congr 1
  ext <;> dsimp <;> ring

theorem add_left (h : Triangle.Data A) (hf : ContDiff ℝ ∞ F)
    (hy : ContDiff ℝ ∞ Y) (hz : ContDiff ℝ ∞ Z) :
    form A (F+Y) Z = form A F Z + form A Y Z := by
  have e : pair A (F+Y) Z = fun x => pair A F Z x + pair A Y Z x := by
    funext x
    delta pair
    rw [vel_add hf hy,map_add,add_apply,mul_add]
  delta form
  rw [e,integral_add (pair_int h hf hz) (pair_int h hy hz)]

theorem smul_left (A : Function2) (hf : ContDiff ℝ ∞ F) (s : ℝ) (Y : Function2) :
    form A (s • F) Y = s * form A F Y := by
  have e : pair A (s • F) Y = fun x => s * pair A F Y x := by
    funext x
    delta pair
    rw [vel_smul hf,map_smul,smul_apply,smul_eq_mul,mul_left_comm]
  delta form
  rw [e,integral_const_mul]

/-- The cross term uses one mixed Hessian integral. -/
theorem energy_add (h : Triangle.Data A) (hf : ContDiff ℝ ∞ F)
    (hy : ContDiff ℝ ∞ Y) :
    energy A (F+Y) = energy A F + 2 * form A F Y + energy A Y := by
  rw [energy_eq (F := F + Y) h (hf.add hy),energy_eq h hf,energy_eq h hy,
    add_left (Z := F + Y) h hf hy (hf.add hy),symm h F (F+Y),symm h Y (F+Y),
    add_left h hf hy hf,add_left h hf hy hy,symm h Y F]
  ring

theorem energy_smul (h : Triangle.Data A) (hf : ContDiff ℝ ∞ F) (s : ℝ) :
    energy A (s • F) = s^2 * energy A F := by
  rw [energy_eq (F := s • F) h ((contDiff_const (c := s)).smul hf),energy_eq h hf,smul_left A hf,
    symm h F,smul_left A hf]
  ring

theorem energy_add_of_null (h : Triangle.Data A) (hf : ContDiff ℝ ∞ F)
    (hn : ∀ Y : Function2, ContDiff ℝ ∞ Y → form A F Y = 0)
    (hy : ContDiff ℝ ∞ Y) :
    energy A (F+Y) = energy A Y := by
  rw [energy_add h hf hy,energy_eq h hf,hn F hf,hn Y hy]
  ring

end Submission.Lib.CliffordEnergy
