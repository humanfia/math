import Submission.Lib.CliffordStripDrive
import Submission.Lib.CliffordEnergy

/-! # The strip Hessian at positive scale

The derivative in the radial slot is taken at speed 2 r √((1-r)(1-r+l r)).
The density solves the radial integrating factor equation.
-/

open Set MeasureTheory
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordProfile (scale)
open Submission.Lib.CliffordWindow (strip variation)
open Submission.Lib.CliffordEnergy (Space Point amp hess closedStrip strip_subset)
open Submission.Lib.CliffordStripDrive

noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordScaleEnergy

def density (k : ℕ) (r : ℝ) : ℝ :=
  r * Real.exp (-(1/2)) / 8 *
    (1-r) ^ (((k:ℝ)-2)/2) / (1-r+scale k*r) ^ (((k:ℝ)+4)/2)

def speed (k : ℕ) (r : ℝ) : ℝ := Real.sqrt ((1-r)*(1-r+scale k*r))

def tangent (k : ℕ) (F : Function2) (p : Point) : Space :=
  (0, √p.1 * F p, √p.1 * speed k p.1 * (F p + 2*p.1*dr F p), √p.1 * dt F p)

def chart (k : ℕ) (A : Function2) (p : Point) : Space :=
  (p.2, (tangent k (amp A) p).2)

def E (k : ℕ) (A F : Function2) : ℝ :=
  ∫ p in strip, density k p.1 * hess (chart k A p) (tangent k F p) (tangent k F p)

def N (k : ℕ) (F : Function2) : ℝ :=
  ∫ p in strip, density k p.1 * p.1 * (p.2 * F p)^2

/-- Linearized prescription evaluated against the variation of G. -/
def source (k : ℕ) (f : Function2) (t d : ℝ) (A F G : Function2) (p : Point) : ℝ :=
  let b := variation (amp A) p
  let v := variation F p
  let y := (p.1,p.1*p.2*amp A p)
  density k p.1 * p.2 * √p.1 *
    ((d * f y + t * dt f y * (p.1*p.2*F p)) * (1 + b^2) + t * f y * (2*b*v)) *
      variation G p

def Weak (k : ℕ) (f : Function2) (t d : ℝ) (A F : Function2) : Prop :=
  ∀ Y : Function2, ContDiff ℝ ∞ Y →
    E k A (F + Y) - E k A Y = ∫ p in strip, source k f t d A F (F + Y + Y) p

def Lower (k : ℕ) (A : Function2) : Prop :=
  ∃ obs : Function2 →ₗ[ℝ] (Fin 2 → ℝ),
    ∀ F, Amplitude F → obs F = 0 → N k F / 2000 ≤ E k A F

def Upper (k : ℕ) (A : Function2) : Prop :=
  ∃ trial : (Fin 2 → ℝ) →ₗ[ℝ] Function2,
    (∀ e, Amplitude (trial e)) ∧
    (∀ e, e ≠ 0 → E k A (trial e) < 0) ∧
    (∀ e, E k A (trial e) ≤ -(N k (trial e) / 2000))

variable {k : ℕ} {r : ℝ}

theorem scale_pos (hk : 3 ≤ k) : 0 < scale k := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  exact inv_pos.mpr (by linarith)

theorem factor_pos (hk : 3 ≤ k) (hr : r ∈ Icc (0:ℝ) 1) : 0 < 1-r+scale k*r := by
  have hs := scale_pos hk
  rcases hr.1.eq_or_lt with h|h
  · simp [← h]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hr.2) (mul_pos hs h)

theorem density_pos (hk : 3 ≤ k) (hr : r ∈ Ioo (0:ℝ) 1) : 0 < density k r := by
  have h := factor_pos hk (Ioo_subset_Icc_self hr)
  have hu := sub_pos.mpr hr.2
  have hl := hr.1
  delta density
  positivity

theorem density_cont (hk : 3 ≤ k) : ContinuousOn (density k) (Icc 0 1) := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hc : Continuous (fun r : ℝ => (1-r)^(((k:ℝ)-2)/2)) :=
    (continuous_const.sub continuous_id').rpow_const (fun _ => .inr (by linarith))
  have hd : ContinuousOn (fun r => (1-r+scale k*r)^(((k:ℝ)+4)/2)) (Icc (0:ℝ) 1) :=
    ((continuous_const.sub continuous_id').add (continuous_const.mul continuous_id')).continuousOn.rpow_const
      (fun r hr => .inl (factor_pos hk hr).ne')
  exact ((((continuous_id'.mul continuous_const).div_const _).mul hc).continuousOn).div hd
    (fun _ hr => (Real.rpow_pos_of_pos (factor_pos hk hr) _).ne')

theorem on_strip {g : Function2} (hg : ContinuousOn g closedStrip) : IntegrableOn g strip :=
  (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set strip_subset

theorem density_strip (hk : 3 ≤ k) :
    ContinuousOn (fun p : Point => density k p.1) closedStrip :=
  (density_cont hk).comp continuous_fst.continuousOn (fun _ hp => hp.1)

theorem norm_integrable (hk : 3 ≤ k) {F : Function2} (hf : Continuous F) :
    IntegrableOn (fun p : Point => density k p.1 * p.1 * (p.2 * F p)^2) strip :=
  on_strip (((density_strip hk).mul continuous_fst.continuousOn).mul
    ((continuous_snd.mul hf).pow 2).continuousOn)

theorem N_nonneg (hk : 3 ≤ k) (F : Function2) : 0 ≤ N k F :=
  setIntegral_nonneg Submission.Lib.CliffordEnergy.strip_measurable
    (fun _ hp => mul_nonneg (mul_nonneg (density_pos hk hp.1).le hp.1.1.le) (sq_nonneg _))

end Submission.Lib.CliffordScaleEnergy
