-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/ComplexPlane/LaplacianMinimum.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/LogarithmicPotential/LogSumLaplacian.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/LogarithmicPotential/LogSumAtZeros.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Regularization/Defs.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Complex.Basic
import Submission.DG.Analysis.Elliptic.Euclidean.MaximumPrinciple
import Submission.DG.Analysis.Elliptic.ComplexPlane.LaplacianCalculus
import Submission.DG.Analysis.Elliptic.ComplexPlane.Gradient

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/LaplacianMinimum.lean ======
section




open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis



theorem differential_laplacian_at_nonnegative_zero {f : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hn : ∀ᶠ q in 𝓝 z, 0 ≤ f q) (hz : f z = 0) :
    fderiv ℝ f z = 0 ∧ 0 ≤ Laplacian.laplacian f z := by
  have hm : IsLocalMin f z := by
    change ∀ᶠ q in 𝓝 z, f z ≤ f q
    simpa only [hz] using hn
  exact ⟨hm.fderiv_eq_zero, laplacian_nonneg_of_localMin hf hm⟩

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/LaplacianMinimum.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/LogarithmicPotential/LogSumLaplacian.lean ======
section




noncomputable section

open InnerProductSpace
open scoped ContDiff

namespace DifferentialGeometry.Analysis

private theorem partial_log {f : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hz : f z ≠ 0) (v : ℂ) :
    fderiv ℝ (fun q => Real.log (f q)) z v = fderiv ℝ f z v / f z := by
  rw [(hf.hasFDerivAt.log hz).fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring




theorem laplacian_log_add {a b : ℂ → ℝ} {z : ℂ}
    (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z)
    (hapos : 0 < a z) (hbpos : 0 < b z) :
    Laplacian.laplacian (fun q => Real.log (a q + b q)) z =
      a z / (a z + b z) * Laplacian.laplacian (fun q => Real.log (a q)) z +
      b z / (a z + b z) * Laplacian.laplacian (fun q => Real.log (b q)) z +
      (a z * b z / (a z + b z) ^ 2) *
        ‖gradient (fun q => Real.log (a q)) z - gradient (fun q => Real.log (b q)) z‖ ^ 2 := by
  have ha0 := hapos.ne'
  have hb0 := hbpos.ne'
  have hab0 := (add_pos hapos hbpos).ne'
  rw [laplacian_log (ha.add hb) hab0, laplacian_log ha ha0, laplacian_log hb hb0,
    norm_gradient_sub_complex_sq]
  erw [ha.laplacian_add hb, fderiv_fun_add (ha.differentiableAt (by norm_num))
    (hb.differentiableAt (by norm_num))]
  simp only [_root_.add_apply, partial_log (ha.differentiableAt (by norm_num)) ha0,
    partial_log (hb.differentiableAt (by norm_num)) hb0]
  field_simp
  ring




theorem neg_half_laplacian_log_add_le {a b : ℂ → ℝ} {z : ℂ}
    (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z)
    (hapos : 0 < a z) (hbpos : 0 < b z) :
    -(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (a q + b q)) z ≤
      a z / (a z + b z) * (-(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (a q)) z) +
      b z / (a z + b z) * (-(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (b q)) z) := by
  rw [laplacian_log_add ha hb hapos hbpos]
  have hn : 0 ≤ (a z * b z / (a z + b z) ^ 2) *
      ‖gradient (fun q => Real.log (a q)) z - gradient (fun q => Real.log (b q)) z‖ ^ 2 := by
    positivity
  linarith

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/LogarithmicPotential/LogSumLaplacian.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/LogarithmicPotential/LogSumAtZeros.lean ======
section




noncomputable section

open InnerProductSpace Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis



theorem neg_half_laplacian_log_add_at_zero {a b : ℂ → ℝ} {z : ℂ}
    (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z)
    (han : ∀ᶠ q in 𝓝 z, 0 ≤ a q) (ha0 : a z = 0) (hbpos : 0 < b z) :
    -(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (a q + b q)) z =
      -(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (b q)) z -
        Laplacian.laplacian a z / (2 * b z) := by
  have hd := (differential_laplacian_at_nonnegative_zero ha han ha0).1
  have hab0 : a z + b z ≠ 0 := by simpa only [ha0, zero_add] using hbpos.ne'
  rw [laplacian_log (ha.add hb) hab0, laplacian_log hb hbpos.ne']
  erw [ha.laplacian_add hb, fderiv_fun_add (ha.differentiableAt (by norm_num))
    (hb.differentiableAt (by norm_num))]
  simp only [ha0, zero_add, hd]
  ring



theorem neg_half_laplacian_log_add_le_at_zero {a b : ℂ → ℝ} {z : ℂ}
    (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z)
    (han : ∀ᶠ q in 𝓝 z, 0 ≤ a q) (ha0 : a z = 0) (hbpos : 0 < b z) :
    -(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (a q + b q)) z ≤
      -(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (b q)) z := by
  rw [neg_half_laplacian_log_add_at_zero ha hb han ha0 hbpos]
  exact sub_le_self _ (div_nonneg
    (differential_laplacian_at_nonnegative_zero ha han ha0).2 (by positivity))




theorem neg_half_laplacian_log_add_le_nonnegative {a b : ℂ → ℝ} {z : ℂ}
    (ha : ContDiffAt ℝ 2 a z) (hb : ContDiffAt ℝ 2 b z)
    (han : ∀ᶠ q in 𝓝 z, 0 ≤ a q) (hbpos : 0 < b z) :
    -(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (a q + b q)) z ≤
      (if a z = 0 then 0 else a z / (a z + b z) *
        (-(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (a q)) z)) +
      b z / (a z + b z) *
        (-(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (b q)) z) := by
  by_cases ha0 : a z = 0
  · simpa [ha0, hbpos.ne'] using
      neg_half_laplacian_log_add_le_at_zero ha hb han ha0 hbpos
  · rw [ite_eq_right ha0]
    exact neg_half_laplacian_log_add_le ha hb
      (lt_of_le_of_ne han.self_of_nhds (Ne.symm ha0)) hbpos

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/LogarithmicPotential/LogSumAtZeros.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Regularization/Defs.lean ======
section




noncomputable section

open InnerProductSpace Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis


def regularizedConformalCoefficient (a f : ℂ → ℝ) (ε : ℝ) (z : ℂ) : ℝ :=
  a z + ε ^ 2 * Real.exp (2 * f z)


def regularizedConformalWeight (a f : ℂ → ℝ) (ε : ℝ) (z : ℂ) : ℝ :=
  a z / regularizedConformalCoefficient a f ε z


def regularizedConformalLogFactor (a f : ℂ → ℝ) (ε : ℝ) (z : ℂ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (regularizedConformalCoefficient a f ε z)

theorem regularizedConformalCoefficient_pos {a f : ℂ → ℝ} {ε : ℝ} {z : ℂ}
    (ha : 0 ≤ a z) (hε : ε ≠ 0) : 0 < regularizedConformalCoefficient a f ε z :=
  add_pos_of_nonneg_of_pos ha (mul_pos (sq_pos_of_ne_zero hε) (Real.exp_pos _))

theorem regularizedConformalWeight_mem_Icc {a f : ℂ → ℝ} {ε : ℝ} {z : ℂ}
    (ha : 0 ≤ a z) (hε : ε ≠ 0) : regularizedConformalWeight a f ε z ∈ Set.Icc 0 1 := by
  have hp := regularizedConformalCoefficient_pos (f := f) ha hε
  refine ⟨div_nonneg ha hp.le, (div_le_one hp).mpr ?_⟩
  change a z ≤ a z + ε ^ 2 * Real.exp (2 * f z)
  exact le_add_of_nonneg_right (by positivity)



theorem contDiff_regularizedConformalLogFactor {a f : ℂ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (han : ∀ z, 0 ≤ a z)
    {ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ ∞ (regularizedConformalLogFactor a f ε) := by
  apply contDiff_const.mul
  exact (ha.add (contDiff_const.mul ((contDiff_const.mul hf).exp))).log
    (fun z => (regularizedConformalCoefficient_pos (f := f) (han z) hε).ne')



theorem exp_two_regularizedConformalLogFactor {a f : ℂ → ℝ} {z : ℂ}
    (ha : 0 ≤ a z) {ε : ℝ} (hε : ε ≠ 0) :
    Real.exp (2 * regularizedConformalLogFactor a f ε z) =
      regularizedConformalCoefficient a f ε z := by
  unfold regularizedConformalLogFactor
  rw [show 2 * ((1 / 2 : ℝ) * Real.log (regularizedConformalCoefficient a f ε z)) =
      Real.log (regularizedConformalCoefficient a f ε z) by ring]
  exact Real.exp_log (regularizedConformalCoefficient_pos ha hε)



theorem laplacian_regularizedConformalLogFactor {a f : ℂ → ℝ} {z : ℂ}
    (ha : ContDiffAt ℝ 2 a z) (hf : ContDiffAt ℝ 2 f z) (han : 0 ≤ a z)
    {ε : ℝ} (hε : ε ≠ 0) :
    Laplacian.laplacian (regularizedConformalLogFactor a f ε) z =
      (1 / 2 : ℝ) * Laplacian.laplacian
        (fun q => Real.log (regularizedConformalCoefficient a f ε q)) z := by
  have hc : ContDiffAt ℝ 2 (regularizedConformalCoefficient a f ε) z :=
    ha.add (contDiffAt_const.mul ((contDiffAt_const.mul hf).exp))
  have hl := hc.log (regularizedConformalCoefficient_pos (f := f) han hε).ne'
  change Laplacian.laplacian ((1 / 2 : ℝ) •
    (fun q => Real.log (regularizedConformalCoefficient a f ε q))) z = _
  exact laplacian_smul (1 / 2 : ℝ) hl


theorem neg_half_laplacian_log_const_mul_exp {f : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) {c : ℝ} (hc : c ≠ 0) :
    -(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (c * Real.exp (2 * f q))) z =
      -Laplacian.laplacian f z := by
  have he : (fun q => Real.log (c * Real.exp (2 * f q))) =
      (fun q => Real.log c + 2 * f q) := by
    funext q
    rw [Real.log_mul hc (Real.exp_ne_zero _), Real.log_exp]
  rw [he]
  change -(1 / 2 : ℝ) * Laplacian.laplacian
    ((fun _ : ℂ => Real.log c) + (2 : ℝ) • f) z = _
  erw [contDiffAt_const.laplacian_add (hf.const_smul (2 : ℝ)), laplacian_const,
    laplacian_smul (2 : ℝ) hf]
  change -(1 / 2 : ℝ) * (0 + 2 * Laplacian.laplacian f z) = _
  ring



theorem regularizedConformal_curvature_at_zero {a f : ℂ → ℝ} {z : ℂ}
    (ha : ContDiffAt ℝ 2 a z) (hf : ContDiffAt ℝ 2 f z)
    (han : ∀ᶠ q in 𝓝 z, 0 ≤ a q) (ha0 : a z = 0) {ε : ℝ} (hε : ε ≠ 0) :
    -(1 / 2 : ℝ) * Laplacian.laplacian
        (fun q => Real.log (regularizedConformalCoefficient a f ε q)) z =
      -Laplacian.laplacian f z - Laplacian.laplacian a z / (2 * ε ^ 2 * Real.exp (2 * f z)) := by
  have hb : ContDiffAt ℝ 2 (fun q => ε ^ 2 * Real.exp (2 * f q)) z :=
    contDiffAt_const.mul ((contDiffAt_const.mul hf).exp)
  simp only [regularizedConformalCoefficient]
  rw [neg_half_laplacian_log_add_at_zero ha hb han ha0 (by positivity),
    neg_half_laplacian_log_const_mul_exp hf (pow_ne_zero 2 hε)]
  ring



theorem regularizedConformal_curvature_le {a f : ℂ → ℝ} {z : ℂ}
    (ha : ContDiffAt ℝ 2 a z) (hf : ContDiffAt ℝ 2 f z)
    (han : ∀ᶠ q in 𝓝 z, 0 ≤ a q) {ε : ℝ} (hε : ε ≠ 0) :
    -(1 / 2 : ℝ) * Laplacian.laplacian
        (fun q => Real.log (regularizedConformalCoefficient a f ε q)) z ≤
      (if a z = 0 then 0 else regularizedConformalWeight a f ε z *
        (-(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (a q)) z)) +
      (1 - regularizedConformalWeight a f ε z) * (-Laplacian.laplacian f z) := by
  have hb : ContDiffAt ℝ 2 (fun q => ε ^ 2 * Real.exp (2 * f q)) z :=
    contDiffAt_const.mul ((contDiffAt_const.mul hf).exp)
  have h := neg_half_laplacian_log_add_le_nonnegative ha hb han
    (by positivity : 0 < ε ^ 2 * Real.exp (2 * f z))
  rw [neg_half_laplacian_log_const_mul_exp hf (pow_ne_zero 2 hε)] at h
  have hw : ε ^ 2 * Real.exp (2 * f z) / (a z + ε ^ 2 * Real.exp (2 * f z)) =
      1 - regularizedConformalWeight a f ε z := by
    have hp := (regularizedConformalCoefficient_pos (f := f) han.self_of_nhds hε).ne'
    dsimp [regularizedConformalWeight, regularizedConformalCoefficient] at hp ⊢
    field_simp
    ring
  rw [hw] at h
  exact h

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Regularization/Defs.lean ======
