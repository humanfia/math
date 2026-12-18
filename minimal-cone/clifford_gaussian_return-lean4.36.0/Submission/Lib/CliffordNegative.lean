-- Adapted from: here:o050
import Submission.Lib.CliffordNegative.Batch11
import Submission.Lib.CliffordNegative.Matrix
import Submission.Lib.CliffordNegative.Grid
import Submission.Lib.CliffordSecant

/-! # A common negative plane throughout the first-jet window

Use trial amplitudes 1 and (1-r)^3. The estimate uses no field equation.
For each of 96 radial intervals we integrate an enclosure of the quadratic
form on the 72 positive angular intervals of a cubic grid. The weight in
each radial cell has an explicit primitive. All interval inequalities for
the grid are checked in Lean.

The radial primitive in Weight.lean is due to session x0150 on o050.
-/

open Set MeasureTheory
open scoped ContDiff
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordAngular.Angular hiding Data sq Jet
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordSecant
open Submission.Lib.CliffordRanges
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordNegative

def trial : (Fin 2 → ℝ) →ₗ[ℝ] Function2 where
  toFun e p := e 0 + (1-p.1)^3 * e 1
  map_add' e f := by ext p; simp; ring
  map_smul' a e := by ext p; simp; ring

theorem trial_apply (e : Fin 2 → ℝ) (p : Point) :
    trial e p = e 0 + (1-p.1)^3 * e 1 := rfl

theorem test (e : Fin 2 → ℝ) : Test (trial e) := by
  refine ⟨?_, fun r z => rfl⟩
  change ContDiff ℝ ∞ (fun p : Point => e 0 + (1-p.1)^3 * e 1)
  fun_prop

def radialV (r : ℝ) (e : Fin 2 → ℝ) : Space :=
  (0, e 0+(1-r)^3*e 1, (1-r)*e 0+(1-r)^3*((1-r)-r*6)*e 1, 0)

theorem trial_vel (e : Fin 2 → ℝ) (r z : ℝ) :
    vel (trial e) (r,z) = √r • radialV r e := by
  have hd := ((test e).1.differentiable (by simp) (r,z)).hasFDerivAt
  have hr : HasDerivAt (fun x => trial e (x,z)) (dr (trial e) (r,z)) r :=
    hd.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const _ z))
  have hz : HasDerivAt (fun x => trial e (r,x)) (dt (trial e) (r,z)) z :=
    hd.comp_hasDerivAt z ((hasDerivAt_const _ r).prodMk (hasDerivAt_id' z))
  simp only [trial_apply] at hr hz
  have he := hr.unique (((((hasDerivAt_id' r).const_sub 1).pow 3).mul_const (e 1)).const_add (e 0))
  have he' := hz.unique (hasDerivAt_const z _)
  simp only [vel,radialV,he,he',trial_apply,Prod.smul_mk,smul_eq_mul]
  ext <;> dsimp <;> ring

def sectionVal (A : Function2) (r z : ℝ) (e : Fin 2 → ℝ) :=
  hess (base A (r,z)) (radialV r e) (radialV r e)

theorem pair_eq (A : Function2) (e : Fin 2 → ℝ) {r : ℝ} (hr : 0 ≤ r) (z : ℝ) :
    pair A (trial e) (trial e) (r,z) = r*weight r*r * sectionVal A r z e := by
  simp only [pair,trial_vel,map_smul,smul_apply,smul_eq_mul,sectionVal]
  rw [← mul_assoc (√r),Real.mul_self_sqrt hr,mul_assoc (r*weight r)]

variable {A : Function2} {r z : ℝ}

theorem base_eq (ha : Data A) (hr : 0 < r) (z : ℝ) :
    base A (r,z) = (z,shape A (r,z),2*r*(1-r)*dr (shape A) (r,z),dt (shape A) (r,z)) := by
  delta base
  rw [vel_eq (amp_smooth ha) (p := (r,z)) hr]
  rfl

theorem limit_b (hw : Window A) (hr : r ∈ Ioo (0:ℝ) 1) (hz : |z| ≤ 1) :
    |z| * shape A (r,z)^2 ≤ 993/1000 :=
  Submission.Lib.CliffordWindowBounds.cylinder_bound ⟨hr.1.le,hr.2.le⟩ hz
    ((hw r z hr.1 hr.2.le hz).1.trans (by norm_num))

theorem section_even (ha : Data A) (hw : Window A) (e : Fin 2 → ℝ)
    (hr : r ∈ Ioo (0:ℝ) 1) (hz : |z| ≤ 1) :
    sectionVal A r (-z) e = sectionVal A r z e := by
  have he (x y : ℝ) : shape A (x,-y) = shape A (x,y) := by
    simp only [shape,mul_neg,ha.even]
  have dr' (t : ℝ) : HasDerivAt (fun u => shape A (u,t)) (dr (shape A) (r,t)) r :=
    ((shape_smooth ha r t hr.1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun u => (u,t)) (l := shape A) r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const _ t))
  have dz' (t : ℝ) : HasDerivAt (fun u => shape A (r,u)) (dt (shape A) (r,t)) t :=
    ((shape_smooth ha r t hr.1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const _ r).prodMk (hasDerivAt_id' t))
  have hr' : dr (shape A) (r,-z) = dr (shape A) (r,z) := by
    have h := dr' (-z)
    simp only [he] at h
    exact h.unique (dr' z)
  have hz' : dt (shape A) (r,-z) = -dt (shape A) (r,z) := by
    have h := (dz' (-z)).comp z (hasDerivAt_id' z).neg
    simp only [Function.comp_def,he,mul_neg,mul_one] at h
    linarith only [h.unique (dz' z)]
  rw [sectionVal,sectionVal,base_eq ha hr.1,base_eq ha hr.1,he,hr',hz']
  exact reflected hz (limit_b hw hr hz) _ _

def slice (A : Function2) (e : Fin 2 → ℝ) (r : ℝ) :=
  ∫ z in Ioo (-1:ℝ) 1, pair A (trial e) (trial e) (r,z)

theorem slice_le (ha : Data A) (hw : Window A) (e : Fin 2 → ℝ) (m : ℕ) (hm : 0 < m)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (t : Box) (ht : t.Has (arg r)) :
    slice A e r ≤ 2*(r*weight r)*(r*(total (cell m t) m).high
      (e 0+(1-r)^3*e 1) ((1-r)*e 0+(1-r)^3*((1-r)-r*6)*e 1)) := by
  let f := fun z => pair A (trial e) (trial e) (r,z)
  have hc : ContinuousOn f (Icc (-1:ℝ) 1) :=
    (pair_cont ha (test e).1 (test e).1).comp (f := fun z => (r,z))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨⟨hr.1.le,hr.2.le⟩,hz⟩)
  have hp : (∫ z in (-1:ℝ)..0, f z) = ∫ z in (0:ℝ)..1, f z := by
    have hh := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1) f
    rw [neg_zero] at hh
    rw [← hh,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc (fun z hz => ?_)
    dsimp only [f]
    rw [pair_eq _ _ hr.1.le,pair_eq _ _ hr.1.le,section_even ha hw e hr
      (abs_le.mpr ⟨by linarith [hz.1],hz.2⟩)]
  have hint := hc.mono (Icc_subset_Icc_left (by norm_num : (-1:ℝ) ≤ 0))
  have he : slice A e r = 2*(∫ z in Ioo (0:ℝ) 1, f z) := by
    change (∫ z in Ioo (-1:ℝ) 1, f z) = _
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num),
      ← intervalIntegral.integral_add_adjacent_intervals
        ((hc.mono (Icc_subset_Icc_right zero_le_one)).intervalIntegrable_of_Icc (by norm_num))
        (hint.intervalIntegrable_of_Icc zero_le_one),hp,
      intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,two_mul]
  rw [he,mul_assoc (2:ℝ),← mul_assoc (r*weight r)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hn := mul_nonneg (weight_nonneg hr) hr.1.le
  refine angle_bound hm ((hint.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
    hn (fun z hz a hZ => ?_)
  have hz' : |z| ≤ 1 := by rw [abs_of_pos hz.1]; exact hz.2.le
  dsimp only [f]
  rw [pair_eq A e hr.1.le,sectionVal,base_eq ha hr.1]
  exact mul_le_mul_of_nonneg_left (matrix_bound hz' (limit_b hw hr hz') hZ
    (enclose_has hw hr.1 hr.2.le hz' ht hZ) _ _) hn

theorem energy_le (ha : Data A) (hw : Window A) (e : Fin 2 → ℝ) {n m : ℕ}
    (hn : 0 < n) (hn' : n ≤ 4194304) (hm : 0 < m) :
    energy A (trial e) ≤ 2*(total (step n m) n).high (e 0) (e 1) := by
  have hi : IntegrableOn (pair A (trial e) (trial e))
      (Ioo (0:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1) (volume.prod volume) :=
    pair_int ha (test e).1 (test e).1
  have hp : Integrable (Function.uncurry (fun r z => pair A (trial e) (trial e) (r,z)))
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (-1:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hi
  rw [energy_eq ha (test e).1]
  refine le_trans (le_of_eq (setIntegral_prod _ hi)) ?_
  exact step_bound (f := slice A e) hn hn' hp.integral_prod_left (slice_le ha hw e m hm)

attribute [local irreducible] total Q.high Cap.valid cachedStep

theorem negative (ha : Data A) (hw : Window A) (e : Fin 2 → ℝ) (hne : e ≠ 0) :
    energy A (trial e) < 0 := by
  have he : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
    by_contra! h
    exact hne (by ext i; fin_cases i; exact h.1; exact h.2)
  have hc : (total cachedStep 96).high (e 0) (e 1) < 0 :=
    verified (q := total cachedStep 96) bound96 _ _ he
  rw [show cachedStep = step 96 72 from funext cached_eq] at hc
  exact lt_of_le_of_lt (energy_le ha hw e (n := 96) (m := 72) (by decide)
    (by decide) (by decide)) (mul_neg_of_pos_of_neg (by norm_num) hc)

theorem plane : ∃ V : (Fin 2 → ℝ) →ₗ[ℝ] Function2,
    ∀ A, Data A → Window A → Negative (energy A) V :=
  ⟨trial, fun _ ha hw => ⟨test,negative ha hw⟩⟩

end Submission.Lib.CliffordNegative
