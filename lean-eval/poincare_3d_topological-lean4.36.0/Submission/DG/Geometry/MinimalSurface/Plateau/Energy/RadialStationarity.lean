-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Measure/ComplexSlitPlane.lean, DifferentialGeometry/Analysis/Calculus/Complex/RadialExtension.lean, DifferentialGeometry/Tensor/LinearAlgebra/PlanarBilinear.lean, DifferentialGeometry/Analysis/Integration/Integral/AffineReciprocal.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/Reparametrization.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/RadialVariation.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/RadialStationarity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Submission.DG.Topology.LoopSpace.RadialHomeomorphism
import Submission.DG.Tensor.LinearAlgebra.ComplexDeterminant
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.MinimizingSequence
import Submission.DG.Analysis.Integration.Measure.LipschitzChangeOfVariables
import Submission.DG.Geometry.Measure.Area.ManifoldRademacher
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskDifferential
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Lipschitz
import Submission.DG.Topology.Homeomorph.AffinePeriodic
import Submission.DG.Topology.LoopSpace.AffineLift
import Submission.DG.Geometry.MinimalSurface.Plateau.MorreyDisk
import Submission.DG.Analysis.Calculus.Variation.Quadratic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/ComplexSlitPlane.lean ======
section


open MeasureTheory Set Filter

namespace DifferentialGeometry.Topology

theorem ae_mem_complex_slitPlane : ∀ᵐ z : ℂ ∂volume, z ∈ Complex.slitPlane := by
  have hslit :=
    Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.preimage_ae_eq
      polarCoord_source_ae_eq_univ
  filter_upwards [hslit] with z hz
  have hm := hz.mpr (mem_univ z)
  change 0 < z.re ∨ z.im ≠ 0 at hm
  exact hm

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/ComplexSlitPlane.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/Complex/RadialExtension.lean ======
section


noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

private theorem radialDirection_eq_exp_arg {z : ℂ} (hz : z ≠ 0) :
    (radialDirection z : ℂ) = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
  have he := radialDirection_reconstruct z
  rw [Complex.real_smul] at he
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  exact mul_left_cancel₀ hn (he.trans (Complex.norm_mul_exp_arg_mul_I z).symm)

theorem radialExtension_geometricCircleHomeomorph_eq_exp_log
    (δ : loopCircle ≃ₜ loopCircle) {f : ℝ → ℝ}
    (hδ : ∀ s : ℝ, δ (s : loopCircle) = (f s : loopCircle))
    {z : ℂ} (hz : z ≠ 0) :
    radialExtension (geometricCircleHomeomorph δ) z =
      Complex.exp ((Complex.log z).re +
        (2 * Real.pi * f ((Complex.log z).im / (2 * Real.pi)) : ℝ) * Complex.I) := by
  have hz0 := hz
  have hdir : radialDirection z = AddCircle.toCircle ((Complex.arg z / (2 * Real.pi) : ℝ) : loopCircle) := by
    apply Subtype.ext
    rw [radialDirection_eq_exp_arg hz0]
    simp only [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]
    congr 1
    push_cast
    field_simp
  rw [radialExtension, hdir, geometricCircleHomeomorph_boundary, hδ]
  simp only [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one,
    Complex.real_smul, Complex.log_im]
  rw [Complex.exp_add]
  congr 1
  rw [Complex.log_re, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hz0)]

def radialStretchLinearMap (a : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp Complex.reCLM +
    Complex.I • (Complex.ofRealCLM.comp (a • Complex.imCLM))

theorem radialStretchLinearMap_apply (a : ℝ) (w : ℂ) :
    radialStretchLinearMap a w = (w.re : ℂ) + (a * w.im : ℝ) * Complex.I := by
  simp only [radialStretchLinearMap, _root_.add_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, _root_.smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    smul_eq_mul, mul_comm Complex.I]

theorem hasFDerivAt_radialExtension_geometricCircleHomeomorph
    (δ : loopCircle ≃ₜ loopCircle) {f : ℝ → ℝ}
    (hδ : ∀ s : ℝ, δ (s : loopCircle) = (f s : loopCircle))
    {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (hf : DifferentiableAt ℝ f (Complex.arg z / (2 * Real.pi))) :
    HasFDerivAt (radialExtension (geometricCircleHomeomorph δ))
      ((Complex.exp ((Complex.log z).re +
          (2 * Real.pi * f ((Complex.log z).im / (2 * Real.pi)) : ℝ) * Complex.I)) •
        (radialStretchLinearMap (deriv f (Complex.arg z / (2 * Real.pi)))).comp
          (z⁻¹ • (1 : ℂ →L[ℝ] ℂ))) z := by
  let p := Complex.log z
  have hlog := (Complex.hasStrictFDerivAt_log_real hz).hasFDerivAt
  have hr := Complex.reCLM.hasFDerivAt.comp z hlog
  have hi := Complex.imCLM.hasFDerivAt.comp z hlog
  have hf' : HasDerivAt f (deriv f (p.im / (2 * Real.pi))) (p.im / (2 * Real.pi)) := by
    simpa only [p, Complex.log_im] using hf.hasDerivAt
  have hangle := hf'.comp_hasFDerivAt z (hi.mul_const (2 * Real.pi)⁻¹)
  have hangle' := Complex.ofRealCLM.hasFDerivAt.comp z (hangle.const_smul (2 * Real.pi))
  have hreal := Complex.ofRealCLM.hasFDerivAt.comp z hr
  have hsum := hreal.add (hangle'.mul_const Complex.I)
  have hexp := (Complex.hasDerivAt_exp _).comp_hasFDerivAt z hsum
  have heq : (radialExtension (geometricCircleHomeomorph δ)) =ᶠ[𝓝 z]
      (fun w : ℂ => Complex.exp ((Complex.log w).re +
        (2 * Real.pi * f ((Complex.log w).im / (2 * Real.pi)) : ℝ) * Complex.I)) :=
    Filter.eventuallyEq_of_mem (Complex.isOpen_slitPlane.mem_nhds hz)
      (fun w hw => radialExtension_geometricCircleHomeomorph_eq_exp_log δ hδ (Complex.slitPlane_ne_zero hw))
  apply (hexp.congr_of_eventuallyEq heq).congr_fderiv
  ext w
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
    Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    radialStretchLinearMap_apply, p, Complex.log_im, div_eq_mul_inv]
  push_cast
  field_simp


theorem det_radialStretchLinearMap (a : ℝ) :
    (radialStretchLinearMap a).toLinearMap.det = a := by
  rw [DifferentialGeometry.Geometry.complex_linearMap_det]
  simp [radialStretchLinearMap_apply]

private theorem complex_smul_det (c : ℂ) (A : ℂ →L[ℝ] ℂ) :
    (c • A).toLinearMap.det = Complex.normSq c * A.toLinearMap.det := by
  rw [DifferentialGeometry.Geometry.complex_linearMap_det,
    DifferentialGeometry.Geometry.complex_linearMap_det]
  simp only [ContinuousLinearMap.coe_coe, _root_.smul_apply, smul_eq_mul,
    Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

theorem det_fderiv_radialExtension_geometricCircleHomeomorph
    (δ : loopCircle ≃ₜ loopCircle) {f : ℝ → ℝ}
    (hδ : ∀ s : ℝ, δ (s : loopCircle) = (f s : loopCircle))
    {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (hf : DifferentiableAt ℝ f (Complex.arg z / (2 * Real.pi))) :
    (fderiv ℝ (radialExtension (geometricCircleHomeomorph δ)) z).toLinearMap.det =
      deriv f (Complex.arg z / (2 * Real.pi)) := by
  rw [(hasFDerivAt_radialExtension_geometricCircleHomeomorph δ hδ hz hf).fderiv,
    complex_smul_det]
  rw [show ((radialStretchLinearMap (deriv f (Complex.arg z / (2 * Real.pi)))).comp
      (z⁻¹ • (1 : ℂ →L[ℝ] ℂ))).toLinearMap =
        (radialStretchLinearMap (deriv f (Complex.arg z / (2 * Real.pi)))).toLinearMap.comp
          (z⁻¹ • (1 : ℂ →L[ℝ] ℂ)).toLinearMap from rfl,
    LinearMap.det_comp, det_radialStretchLinearMap, complex_smul_det]
  have hnorm : Complex.normSq
      (Complex.exp ((Complex.log z).re +
        (2 * Real.pi * f ((Complex.log z).im / (2 * Real.pi)) : ℝ) * Complex.I)) =
      Complex.normSq z := by
    rw [← radialExtension_geometricCircleHomeomorph_eq_exp_log δ hδ (Complex.slitPlane_ne_zero hz),
      Complex.normSq_eq_norm_sq, radialExtension_norm, Complex.normSq_eq_norm_sq]
  rw [hnorm, Complex.normSq_inv]
  have hz0 : Complex.normSq z ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero hz))
  have hid : (1 : ℂ →L[ℝ] ℂ).toLinearMap.det = 1 := LinearMap.det_id
  rw [hid]
  field_simp

end DifferentialGeometry.Topology

end

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology


theorem fderiv_radialExtension_radialDirection
    (δ : loopCircle ≃ₜ loopCircle) {f : ℝ → ℝ}
    (hδ : ∀ s : ℝ, δ (s : loopCircle) = (f s : loopCircle))
    {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (hf : DifferentiableAt ℝ f (Complex.arg z / (2 * Real.pi))) :
    fderiv ℝ (radialExtension (geometricCircleHomeomorph δ)) z (radialDirection z) =
      (geometricCircleHomeomorph δ (radialDirection z) : ℂ) := by
  have hz0 := Complex.slitPlane_ne_zero hz
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  have hnC : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [(hasFDerivAt_radialExtension_geometricCircleHomeomorph δ hδ hz hf).fderiv,
    ← radialExtension_geometricCircleHomeomorph_eq_exp_log δ hδ hz0]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    one_apply_eq_self, radialDirection_coe hz0, NormedSpace.normalize,
    Complex.real_smul, Complex.ofReal_inv]
  have hi : z⁻¹ * ((↑‖z‖)⁻¹ * z) = (↑‖z‖)⁻¹ := by field_simp
  rw [hi, radialStretchLinearMap_apply]
  simp only [← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    Complex.ofReal_zero, zero_mul, add_zero]
  rw [radialExtension, Complex.real_smul]
  push_cast
  field_simp

theorem fderiv_radialExtension_tangentDirection
    (δ : loopCircle ≃ₜ loopCircle) {f : ℝ → ℝ}
    (hδ : ∀ s : ℝ, δ (s : loopCircle) = (f s : loopCircle))
    {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (hf : DifferentiableAt ℝ f (Complex.arg z / (2 * Real.pi))) :
    fderiv ℝ (radialExtension (geometricCircleHomeomorph δ)) z
        (Complex.I * (radialDirection z : ℂ)) =
      deriv f (Complex.arg z / (2 * Real.pi)) •
        (Complex.I * (geometricCircleHomeomorph δ (radialDirection z) : ℂ)) := by
  have hz0 := Complex.slitPlane_ne_zero hz
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  have hnC : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [(hasFDerivAt_radialExtension_geometricCircleHomeomorph δ hδ hz hf).fderiv,
    ← radialExtension_geometricCircleHomeomorph_eq_exp_log δ hδ hz0]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    one_apply_eq_self, radialDirection_coe hz0, NormedSpace.normalize,
    Complex.real_smul, Complex.ofReal_inv]
  have hi : z⁻¹ * (Complex.I * ((↑‖z‖)⁻¹ * z)) = (↑‖z‖)⁻¹ * Complex.I := by field_simp
  rw [hi, radialStretchLinearMap_apply]
  simp only [← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
    mul_one, zero_add, Complex.ofReal_zero]
  rw [radialExtension, Complex.real_smul]
  push_cast
  field_simp
  simp

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Complex/RadialExtension.lean ======

-- ====== begin DifferentialGeometry/Tensor/LinearAlgebra/PlanarBilinear.lean ======
section


noncomputable section

namespace DifferentialGeometry.Analysis

private theorem complex_eq_real_smul_add (z : ℂ) :
    z = z.re • (1 : ℂ) + z.im • Complex.I := by
  apply Complex.ext <;> simp [Complex.real_smul]

theorem bilinear_trace_unit_rotation
    (Q : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) {e : ℂ} (he : ‖e‖ = 1) :
    Q e e + Q (Complex.I * e) (Complex.I * e) = Q 1 1 + Q Complex.I Complex.I := by
  have hnorm : e.re ^ 2 + e.im ^ 2 = 1 := by
    have h := Complex.sq_norm e
    rw [he] at h
    simpa only [Complex.normSq_apply, one_pow, pow_two, one_mul] using h.symm
  have heI : Complex.I * e = (-e.im) • (1 : ℂ) + e.re • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  calc
    _ = Q (e.re • 1 + e.im • Complex.I) (e.re • 1 + e.im • Complex.I) +
        Q ((-e.im) • 1 + e.re • Complex.I) ((-e.im) • 1 + e.re • Complex.I) := by
      rw [← heI, ← complex_eq_real_smul_add e]
    _ = _ := by
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      linear_combination (Q 1 1 + Q Complex.I Complex.I) * hnorm

theorem radial_inverse_quadratic_energy
    (Q : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (B : ℂ →L[ℝ] ℂ)
    {e e' : ℂ} (he' : ‖e'‖ = 1) {a : ℝ}
    (hr : B e' = e) (ht : B (Complex.I * e') = a⁻¹ • (Complex.I * e)) :
    a * (Q (B 1) (B 1) + Q (B Complex.I) (B Complex.I)) / 2 =
      (a * Q e e + a⁻¹ * Q (Complex.I * e) (Complex.I * e)) / 2 := by
  by_cases ha : a = 0
  · simp [ha]
  have hrot := bilinear_trace_unit_rotation (Q.bilinearComp B B) he'
  change Q (B e') (B e') + Q (B (Complex.I * e')) (B (Complex.I * e')) =
    Q (B 1) (B 1) + Q (B Complex.I) (B Complex.I) at hrot
  rw [← hrot, hr, ht]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  field_simp

end DifferentialGeometry.Analysis

end

section

namespace DifferentialGeometry.Analysis

theorem bilinear_quadratic_sub_quarter_turn
    (Q : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (e : ℂ) :
    Q e e - Q (Complex.I * e) (Complex.I * e) =
      (e.re ^ 2 - e.im ^ 2) * Q 1 1 +
        (2 * e.re * e.im) * Q 1 Complex.I +
        (2 * e.re * e.im) * Q Complex.I 1 +
        (e.im ^ 2 - e.re ^ 2) * Q Complex.I Complex.I := by
  have hcoord (z : ℂ) : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm
  have hexpand (z : ℂ) :
      Q z z =
        z.re * (z.re * Q 1 1 + z.im * Q 1 Complex.I) +
          z.im * (z.re * Q Complex.I 1 + z.im * Q Complex.I Complex.I) := by
    calc
      Q z z = Q (z.re • (1 : ℂ) + z.im • Complex.I)
          (z.re • (1 : ℂ) + z.im • Complex.I) :=
        congrArg₂ (fun x y : ℂ => Q x y) (hcoord z) (hcoord z)
      _ = _ := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        ring
  rw [hexpand e, hexpand (Complex.I * e), Complex.I_mul_re, Complex.I_mul_im]
  ring

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Tensor/LinearAlgebra/PlanarBilinear.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/AffineReciprocal.lean ======
section


noncomputable section

open MeasureTheory

namespace DifferentialGeometry.Analysis

theorem affine_reciprocal_taylor_remainder
    (A B t a : ℝ) (h : 1 + t * a ≠ 0) :
    ((1 + t * a) * A + (1 + t * a)⁻¹ * B) / 2 - (A + B) / 2 -
        t * a * (A - B) / 2 = t ^ 2 * a ^ 2 * B / (2 * (1 + t * a)) := by
  field_simp
  ring

theorem abs_affine_reciprocal_taylor_remainder_le
    (A B t a C : ℝ) (hB : 0 ≤ B) (ht : |t * a| ≤ 1 / 2) (ha : |a| ≤ C) :
    |((1 + t * a) * A + (1 + t * a)⁻¹ * B) / 2 - (A + B) / 2 -
        t * a * (A - B) / 2| ≤ C ^ 2 * t ^ 2 * B := by
  have hlow : 1 / 2 ≤ 1 + t * a := by linarith [(abs_le.mp ht).1]
  have hpos : 0 < 1 + t * a := by linarith
  have hsq : a ^ 2 ≤ C ^ 2 := sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
  rw [affine_reciprocal_taylor_remainder A B t a (ne_of_gt hpos),
    abs_of_nonneg (by positivity)]
  calc
    t ^ 2 * a ^ 2 * B / (2 * (1 + t * a)) ≤ t ^ 2 * a ^ 2 * B :=
      div_le_self (by positivity) (by linarith)
    _ ≤ t ^ 2 * C ^ 2 * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg t)) hB
    _ = C ^ 2 * t ^ 2 * B := by ring

theorem abs_affine_reciprocal_taylor_remainder_le_sum
    (A B t a C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : |t * a| ≤ 1 / 2) (ha : |a| ≤ C) :
    |((1 + t * a) * A + (1 + t * a)⁻¹ * B) / 2 - (A + B) / 2 -
        t * a * (A - B) / 2| ≤ C ^ 2 * t ^ 2 * (A + B) := by
  apply (abs_affine_reciprocal_taylor_remainder_le A B t a C hB ht ha).trans
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (sq_nonneg C) (sq_nonneg t))

private theorem integrable_affine_reciprocal_sum
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {A B a : α → ℝ}
    (hA : Integrable A μ) (hB : Integrable B μ) (ha : AEStronglyMeasurable a μ)
    {t : ℝ} (ht : ∀ᵐ x ∂μ, |t * a x| ≤ 1 / 2) :
    Integrable (fun x => ((1 + t * a x) * A x + (1 + t * a x)⁻¹ * B x) / 2) μ := by
  have hweight : AEStronglyMeasurable (fun x => 1 + t * a x) μ :=
    aestronglyMeasurable_const.add (ha.const_mul t)
  have hweight_bound : ∀ᵐ x ∂μ, ‖1 + t * a x‖ ≤ (3 : ℝ) / 2 := by
    filter_upwards [ht] with x hx
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  have hinvbound : ∀ᵐ x ∂μ, ‖(1 + t * a x)⁻¹‖ ≤ (2 : ℝ) := by
    filter_upwards [ht] with x hx
    have hpos : 0 < 1 + t * a x := by linarith [(abs_le.mp hx).1]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_eq_one_div]
    apply (div_le_iff₀ hpos).mpr
    linarith [(abs_le.mp hx).1]
  exact ((hA.bdd_mul hweight hweight_bound).add (hB.bdd_mul hweight.inv₀ hinvbound)).div_const 2

theorem abs_integral_affine_reciprocal_taylor_remainder_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {A B a : α → ℝ}
    (hA : Integrable A μ) (hB : Integrable B μ) (ha : AEStronglyMeasurable a μ)
    {t C : ℝ} (hBpos : ∀ᵐ x ∂μ, 0 ≤ B x)
    (ht : ∀ᵐ x ∂μ, |t * a x| ≤ 1 / 2) (haC : ∀ᵐ x ∂μ, |a x| ≤ C) :
    |(∫ x, ((1 + t * a x) * A x + (1 + t * a x)⁻¹ * B x) / 2 ∂μ) -
        (∫ x, (A x + B x) / 2 ∂μ) - t * ∫ x, a x * (A x - B x) / 2 ∂μ| ≤
      C ^ 2 * t ^ 2 * ∫ x, B x ∂μ := by
  have hW := integrable_affine_reciprocal_sum hA hB ha ht
  have hE : Integrable (fun x => (A x + B x) / 2) μ := (hA.add hB).div_const 2
  have hR : Integrable (fun x => ((1 + t * a x) * A x +
      (1 + t * a x)⁻¹ * B x) / 2 - (A x + B x) / 2) μ := hW.sub hE
  have hS : Integrable (fun x => a x * (A x - B x) / 2) μ :=
    ((hA.sub hB).bdd_mul ha (by simpa only [Real.norm_eq_abs] using haC)).div_const 2
  calc
    _ = |∫ x, (((1 + t * a x) * A x + (1 + t * a x)⁻¹ * B x) / 2 -
        (A x + B x) / 2) - t * (a x * (A x - B x) / 2) ∂μ| := by
      rw [integral_sub hR (hS.const_mul t), integral_sub hW hE,
        integral_const_mul]
    _ ≤ ∫ x, C ^ 2 * t ^ 2 * B x ∂μ := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (hB.const_mul (C ^ 2 * t ^ 2))
      filter_upwards [hBpos, ht, haC] with x hxB hxt hxa
      rw [Real.norm_eq_abs]
      have hrewrite : t * (a x * (A x - B x) / 2) =
          t * a x * (A x - B x) / 2 := by ring
      rw [hrewrite]
      exact abs_affine_reciprocal_taylor_remainder_le
        (A x) (B x) t (a x) C hxB hxt hxa
    _ = C ^ 2 * t ^ 2 * ∫ x, B x ∂μ := integral_const_mul _ _

theorem abs_integral_affine_reciprocal_taylor_remainder_le_sum
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {A B a : α → ℝ}
    (hA : Integrable A μ) (hB : Integrable B μ) (ha : AEStronglyMeasurable a μ)
    {t C : ℝ} (hApos : ∀ᵐ x ∂μ, 0 ≤ A x) (hBpos : ∀ᵐ x ∂μ, 0 ≤ B x)
    (ht : ∀ᵐ x ∂μ, |t * a x| ≤ 1 / 2) (haC : ∀ᵐ x ∂μ, |a x| ≤ C) :
    |(∫ x, ((1 + t * a x) * A x + (1 + t * a x)⁻¹ * B x) / 2 ∂μ) -
        (∫ x, (A x + B x) / 2 ∂μ) - t * ∫ x, a x * (A x - B x) / 2 ∂μ| ≤
      C ^ 2 * t ^ 2 * ∫ x, A x + B x ∂μ := by
  apply (abs_integral_affine_reciprocal_taylor_remainder_le hA hB ha hBpos ht haC).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg C) (sq_nonneg t))
  apply integral_mono_ae hB (hA.add hB)
  filter_upwards [hApos] with x hx
  change B x ≤ A x + B x
  linarith

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/AffineReciprocal.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/Reparametrization.lean ======
section


noncomputable section

open Manifold MeasureTheory Set Filter
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem riemannianDiskEnergy_inverse_reparametrize
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : closedDisk → M} {C K L : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    (φ : closedDisk ≃ₜ closedDisk) (hφ : LipschitzWith K φ) (hψ : LipschitzWith L φ.symm) :
    let Φ : ℂ → ℂ := diskExtension (fun z => (φ z : ℂ))
    let Ψ : ℂ → ℂ := diskExtension (fun z => (φ.symm z : ℂ))
    let U := diskExtension u
    riemannianDiskEnergy g (u ∘ φ.symm) =
      ∫ z in Metric.closedBall (0 : ℂ) 1,
        |(fderiv ℝ Φ z).toLinearMap.det| *
          (g.inner (U z)
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z (fderiv ℝ Ψ (Φ z) 1))
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z (fderiv ℝ Ψ (Φ z) 1)) +
            g.inner (U z)
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z (fderiv ℝ Ψ (Φ z) Complex.I))
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z (fderiv ℝ Ψ (Φ z) Complex.I))) / 2 := by
  let Φ : ℂ → ℂ := diskExtension (fun z => (φ z : ℂ))
  let Ψ : ℂ → ℂ := diskExtension (fun z => (φ.symm z : ℂ))
  let U := diskExtension u
  have hΦ : LipschitzWith K Φ := diskExtension_lipschitz (fun x y => hφ x y)
  have hΨ : LipschitzWith L Ψ := diskExtension_lipschitz (fun x y => hψ x y)
  have hΦcoe (z : closedDisk) : Φ z = φ z := diskExtension_coe _ z
  have hΨcoe (z : closedDisk) : Ψ z = φ.symm z := diskExtension_coe _ z
  have hinv (z : ℂ) (hz : z ∈ Metric.closedBall 0 1) : Ψ (Φ z) = z := by
    rw [hΦcoe ⟨z, hz⟩, hΨcoe (φ ⟨z, hz⟩), φ.symm_apply_apply]
  have himage : Φ '' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [hΦcoe ⟨z, hz⟩]
      exact (φ ⟨z, hz⟩).property
    · intro z hz
      refine ⟨φ.symm ⟨z, hz⟩, (φ.symm ⟨z, hz⟩).property, ?_⟩
      rw [hΦcoe, φ.apply_symm_apply]
  have hinj : InjOn Φ (Metric.closedBall (0 : ℂ) 1) := by
    intro x hx y hy hxy
    simpa only [hinv x hx, hinv y hy] using congrArg Ψ hxy
  have hcomp : diskExtension (u ∘ φ.symm) = U ∘ Ψ := by
    funext z
    change u (φ.symm (diskRetraction z)) = u (diskRetraction (Ψ z))
    rw [show Ψ z = (φ.symm (diskRetraction z) : ℂ) from rfl, diskRetraction_coe]
  change (∫ z in Metric.closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension (u ∘ φ.symm)) z) = _
  rw [hcomp]
  conv_lhs => rw [← himage]
  rw [integral_image_eq_integral_abs_det_of_lipschitz hΦ measurableSet_closedBall hinj]
  have hDU := ae_mdifferentiableAt_of_riemannian_lipschitz g
    (diskExtension_riemannian_lipschitz g hu)
  have hDΨ := ae_comp_of_lipschitz_leftInverse_on hΨ hinv
    (hΨ.ae_differentiableAt (μ := volume))
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hDU, ae_restrict_of_ae hDΨ,
    ae_restrict_mem measurableSet_closedBall] with z hUz hΨz hz
  have hUΦ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (Ψ (Φ z)) := by
    rw [hinv z hz]
    exact hUz
  have hchain := mfderiv_comp (Φ z) hUΦ (hΨz hz).mdifferentiableAt
  rw [mfderiv_eq_fderiv] at hchain
  change |(fderiv ℝ Φ z).toLinearMap.det| • diskMapEnergyDensity g (U ∘ Ψ) (Φ z) = _
  unfold diskMapEnergyDensity diskMapPartial
  rw [hchain]
  simp only [Function.comp_apply]
  rw [hinv z hz]
  change |(fderiv ℝ Φ z).toLinearMap.det| *
    ((g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z (fderiv ℝ Ψ (Φ z) 1))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z (fderiv ℝ Ψ (Φ z) 1)) +
    g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z (fderiv ℝ Ψ (Φ z) Complex.I))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z (fderiv ℝ Ψ (Φ z) Complex.I))) / 2) = _
  dsimp only [Φ, Ψ, U]
  ring

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold MeasureTheory Set Filter
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]

theorem riemannianDiskEnergy_inverse_radial_reparametrize
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : closedDisk → M} {C K L : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    (δ : loopCircle ≃ₜ loopCircle) {f : ℝ → ℝ}
    (hδ : ∀ s : ℝ, δ (s : loopCircle) = (f s : loopCircle))
    (hf : Differentiable ℝ f) (hpos : ∀ s, 0 < deriv f s)
    (hF : LipschitzWith K (geometricCircleHomeomorph δ))
    (hG : LipschitzWith L (geometricCircleHomeomorph δ).symm) :
    let φ := radialDiskHomeomorph (geometricCircleHomeomorph δ) hF hG
    let U := diskExtension u
    riemannianDiskEnergy g (u ∘ φ.symm) =
      ∫ z in Metric.closedBall (0 : ℂ) 1,
        (deriv f (Complex.arg z / (2 * Real.pi)) *
            g.inner (U z) (diskMapPartial U z (radialDirection z))
              (diskMapPartial U z (radialDirection z)) +
          (deriv f (Complex.arg z / (2 * Real.pi)))⁻¹ *
            g.inner (U z) (diskMapPartial U z (Complex.I * (radialDirection z : ℂ)))
              (diskMapPartial U z (Complex.I * (radialDirection z : ℂ)))) / 2 := by
  let φ := radialDiskHomeomorph (geometricCircleHomeomorph δ) hF hG
  let Φ : ℂ → ℂ := diskExtension (fun z => (φ z : ℂ))
  let Ψ : ℂ → ℂ := diskExtension (fun z => (φ.symm z : ℂ))
  let U := diskExtension u
  have hΨ : LipschitzWith (2 * L + 1) Ψ :=
    diskExtension_lipschitz (radialDiskHomeomorph_symm_lipschitz _ hF hG)
  have hΦcoe (z : closedDisk) : Φ z = φ z := diskExtension_coe _ z
  have hΨcoe (z : closedDisk) : Ψ z = φ.symm z := diskExtension_coe _ z
  have hinv (z : ℂ) (hz : z ∈ Metric.closedBall 0 1) : Ψ (Φ z) = z := by
    rw [hΦcoe ⟨z, hz⟩, hΨcoe (φ ⟨z, hz⟩), φ.symm_apply_apply]
  have hDΨ := ae_comp_of_lipschitz_leftInverse_on hΨ hinv
    (hΨ.ae_differentiableAt (μ := volume))
  change riemannianDiskEnergy g (u ∘ φ.symm) = _
  rw [riemannianDiskEnergy_inverse_reparametrize g hu φ
    (radialDiskHomeomorph_lipschitz _ hF hG)
    (radialDiskHomeomorph_symm_lipschitz _ hF hG)]
  apply integral_congr_ae
  filter_upwards [ae_disk_interior, ae_restrict_of_ae ae_mem_complex_slitPlane,
    ae_restrict_of_ae hDΨ] with z hz hzs hDz
  have hzclosed := Metric.ball_subset_closedBall hz
  have heqΦ : Φ =ᶠ[𝓝 z] radialExtension (geometricCircleHomeomorph δ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact hΦcoe ⟨w, Metric.ball_subset_closedBall hw⟩
  have hdiffΦ : DifferentiableAt ℝ Φ z :=
    (hasFDerivAt_radialExtension_geometricCircleHomeomorph δ hδ hzs (hf _)).differentiableAt.congr_of_eventuallyEq heqΦ
  have heqcomp : Ψ ∘ Φ =ᶠ[𝓝 z] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact hinv w (Metric.ball_subset_closedBall hw)
  have hBA : (fderiv ℝ Ψ (Φ z)).comp (fderiv ℝ Φ z) = 1 := by
    rw [← fderiv_comp z (hDz hzclosed) hdiffΦ, heqcomp.fderiv_eq]
    exact fderiv_id
  let e : ℂ := radialDirection z
  let e' : ℂ := geometricCircleHomeomorph δ (radialDirection z)
  let a := deriv f (Complex.arg z / (2 * Real.pi))
  have hrad : fderiv ℝ Φ z e = e' := by
    rw [heqΦ.fderiv_eq]
    exact fderiv_radialExtension_radialDirection δ hδ hzs (hf _)
  have htan : fderiv ℝ Φ z (Complex.I * e) = a • (Complex.I * e') := by
    rw [heqΦ.fderiv_eq]
    exact fderiv_radialExtension_tangentDirection δ hδ hzs (hf _)
  have hBr : fderiv ℝ Ψ (Φ z) e' = e := by
    have h := congrArg (fun A : ℂ →L[ℝ] ℂ => A e) hBA
    simpa only [ContinuousLinearMap.comp_apply, hrad, one_apply_eq_self] using h
  have hBt : fderiv ℝ Ψ (Φ z) (Complex.I * e') = a⁻¹ • (Complex.I * e) := by
    have h := congrArg (fun A : ℂ →L[ℝ] ℂ => A (Complex.I * e)) hBA
    simp only [ContinuousLinearMap.comp_apply, htan, map_smul, one_apply_eq_self] at h
    calc
      _ = a⁻¹ • (a • fderiv ℝ Ψ (Φ z) (Complex.I * e')) := by
        rw [inv_smul_smul₀ (ne_of_gt (hpos _))]
      _ = _ := by rw [h]
  have hdet : |(fderiv ℝ Φ z).toLinearMap.det| = a := by
    rw [heqΦ.fderiv_eq, det_fderiv_radialExtension_geometricCircleHomeomorph δ hδ hzs (hf _)]
    exact abs_of_pos (hpos _)
  let Q := (g.inner (U z)).bilinearComp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)
  change |(fderiv ℝ Φ z).toLinearMap.det| *
      (Q (fderiv ℝ Ψ (Φ z) 1) (fderiv ℝ Ψ (Φ z) 1) +
        Q (fderiv ℝ Ψ (Φ z) Complex.I) (fderiv ℝ Ψ (Φ z) Complex.I)) / 2 =
    (a * Q e e + a⁻¹ * Q (Complex.I * e) (Complex.I * e)) / 2
  rw [hdet]
  exact radial_inverse_quadratic_energy Q _ (Circle.norm_coe _) hBr hBt

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/Reparametrization.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/RadialVariation.lean ======
section


noncomputable section

open Manifold MeasureTheory Set Filter
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def radialDiskEnergyFirstVariation (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (u : closedDisk → M) (ψ : ℝ → ℝ) : ℝ :=
  ∫ z in Metric.closedBall (0 : ℂ) 1, deriv ψ (Complex.arg z / (2 * Real.pi)) *
    (diskMapDirectionalEnergyDensity g (diskExtension u) (fun z => radialDirection z) z -
      diskMapDirectionalEnergyDensity g (diskExtension u)
        (fun z => Complex.I * (radialDirection z : ℂ)) z) / 2

theorem diskMapEnergyDensity_eq_radial_add_tangential
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M) (z : ℂ) :
    diskMapEnergyDensity g U z =
      (diskMapDirectionalEnergyDensity g U (fun z => radialDirection z) z +
        diskMapDirectionalEnergyDensity g U (fun z => Complex.I * (radialDirection z : ℂ)) z) / 2 := by
  let Q := (g.inner (U z)).bilinearComp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)
  exact congrArg (fun x : ℝ => x / 2)
    (bilinear_trace_unit_rotation Q (Circle.norm_coe (radialDirection z))).symm

variable [FiniteDimensional ℝ E] [T3Space M]

theorem abs_riemannianDiskEnergy_inverse_radial_sub_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : closedDisk → M} {Cu C K L : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (Cu : ℝ≥0∞) * edist x y)
    {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (hψLip : LipschitzWith C ψ)
    {t : ℝ} (ht : |t| * (C : ℝ) ≤ 1 / 2)
    (δ : loopCircle ≃ₜ loopCircle)
    (hδ : ∀ s : ℝ, δ (s : loopCircle) = ((s + t * ψ s : ℝ) : loopCircle))
    (hF : LipschitzWith K (geometricCircleHomeomorph δ))
    (hG : LipschitzWith L (geometricCircleHomeomorph δ).symm) :
    let φ := radialDiskHomeomorph (geometricCircleHomeomorph δ) hF hG
    |riemannianDiskEnergy g (u ∘ φ.symm) - riemannianDiskEnergy g u -
        t * radialDiskEnergyFirstVariation g u ψ| ≤
      2 * (C : ℝ) ^ 2 * t ^ 2 * riemannianDiskEnergy g u := by
  let U := diskExtension u
  let A := diskMapDirectionalEnergyDensity g U (fun z => radialDirection z)
  let B := diskMapDirectionalEnergyDensity g U (fun z => Complex.I * (radialDirection z : ℂ))
  let a := fun z : ℂ => deriv ψ (Complex.arg z / (2 * Real.pi))
  let μ := volume.restrict (Metric.closedBall (0 : ℂ) 1)
  have haC (z : ℂ) : |a z| ≤ C := by
    exact norm_deriv_le_of_lipschitz hψLip
  have hta (z : ℂ) : |t * a z| ≤ 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (haC z) (abs_nonneg t)).trans ht
  have hderiv (s : ℝ) : deriv (fun s => s + t * ψ s) s = 1 + t * deriv ψ s := by
    exact ((hasDerivAt_id s).add ((hψ s).hasDerivAt.const_mul t)).deriv
  have hdiff : Differentiable ℝ (fun s => s + t * ψ s) :=
    differentiable_id.add (hψ.const_mul t)
  have hpos (s : ℝ) : 0 < deriv (fun s => s + t * ψ s) s := by
    rw [hderiv]
    have hd : |deriv ψ s| ≤ (C : ℝ) := norm_deriv_le_of_lipschitz hψLip
    have hb : |t * deriv ψ s| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hd (abs_nonneg t)).trans ht
    linarith [(abs_le.mp hb).1]
  have hApos (z : ℂ) : 0 ≤ A z := metric_inner_self_nonneg g _ _
  have hBpos (z : ℂ) : 0 ≤ B z := metric_inner_self_nonneg g _ _
  have hU := diskExtension_riemannian_lipschitz g hu
  have hmA : Measurable A := measurable_diskMapDirectionalEnergyDensity g
    (continuous_of_riemannian_lipschitz g hU) measurable_coe_radialDirection
  have hmB : Measurable B := measurable_diskMapDirectionalEnergyDensity g
    (continuous_of_riemannian_lipschitz g hU) (measurable_coe_radialDirection.const_mul Complex.I)
  have hsum (z : ℂ) : A z + B z = 2 * diskMapEnergyDensity g U z := by
    have h := diskMapEnergyDensity_eq_radial_add_tangential g U z
    change diskMapEnergyDensity g U z = (A z + B z) / 2 at h
    linarith
  have htotal : Integrable (fun z => 2 * diskMapEnergyDensity g U z) μ :=
    (integrable_diskMapEnergyDensity g hu).const_mul 2
  have hA : Integrable A μ := htotal.mono' hmA.aestronglyMeasurable (by
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hApos z), ← hsum]
    linarith [hBpos z])
  have hB : Integrable B μ := htotal.mono' hmB.aestronglyMeasurable (by
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hBpos z), ← hsum]
    linarith [hApos z])
  have ha : AEStronglyMeasurable a μ :=
    ((measurable_deriv ψ).comp (Complex.measurable_arg.div_const (2 * Real.pi))).aestronglyMeasurable
  have hbound := abs_integral_affine_reciprocal_taylor_remainder_le_sum hA hB ha
    (Eventually.of_forall hApos) (Eventually.of_forall hBpos)
    (Eventually.of_forall hta) (Eventually.of_forall haC)
  have henergy : (∫ z, (A z + B z) / 2 ∂μ) = riemannianDiskEnergy g u := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => (diskMapEnergyDensity_eq_radial_add_tangential g U z).symm)
  have hsumint : (∫ z, A z + B z ∂μ) = 2 * riemannianDiskEnergy g u := by
    simp_rw [hsum]
    exact integral_const_mul _ _
  have hvar := riemannianDiskEnergy_inverse_radial_reparametrize g hu δ hδ hdiff hpos hF hG
  simp_rw [hderiv] at hvar
  change _ = ∫ z, ((1 + t * a z) * A z + (1 + t * a z)⁻¹ * B z) / 2 ∂μ at hvar
  rw [henergy, hsumint] at hbound
  dsimp only
  rw [hvar]
  have hstress : radialDiskEnergyFirstVariation g u ψ =
      ∫ z, a z * (A z - B z) / 2 ∂μ := rfl
  rw [hstress]
  calc
    _ ≤ (C : ℝ) ^ 2 * t ^ 2 * (2 * riemannianDiskEnergy g u) := hbound
    _ = _ := by ring

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/RadialVariation.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/RadialStationarity.lean ======
section


noncomputable section

open Set Filter Function MeasureTheory ContinuousMap
open DifferentialGeometry.Topology
open scoped Topology NNReal ENNReal Manifold ContDiff

namespace DifferentialGeometry.Geometry

theorem exists_circle_variation_of_periodic_lipschitz
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : LipschitzWith C ψ) (hper : Periodic ψ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
      ∃ δ : loopCircle ≃ₜ loopCircle,
        (∀ s : ℝ, δ (s : loopCircle) = ((s + t * ψ s : ℝ) : loopCircle)) ∧
        IsWeaklyMonotoneOnce (⟨δ, δ.continuous⟩ : C(loopCircle, loopCircle)) ∧
        ∃ K L : ℝ≥0, LipschitzWith K δ ∧ LipschitzWith L δ.symm := by
  refine ⟨(2 * ((C : ℝ) + 1))⁻¹, inv_pos.mpr (by positivity), ?_⟩
  intro t ht
  let F : ℝ → ℝ := fun s => s + t * ψ s
  have hfc : Continuous F := continuous_id.add (continuous_const.mul hψ.continuous)
  have hfp : ∀ s, F (s + 1) = F s + 1 := by
    intro s
    dsimp only [F]
    rw [hper]
    ring
  have hsmall : |t| * (C : ℝ) < 1 / 2 := by
    have hd : 0 < 2 * ((C : ℝ) + 1) := by positivity
    have h := (lt_div_iff₀ hd).mp (show |t| < 1 / (2 * ((C : ℝ) + 1)) by
      simpa only [one_div] using ht)
    nlinarith [abs_nonneg t, C.coe_nonneg]
  have hlower : ∀ x y, x ≤ y → (1 / 2 : ℝ) * (y - x) ≤ F y - F x := by
    intro x y hxy
    have hdiff := hψ.dist_le_mul y x
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)] at hdiff
    have hb : |t * (ψ y - ψ x)| ≤ |t| * (C : ℝ) * (y - x) := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg t)
    have hbot := (abs_le.mp hb).1
    have hc := mul_le_mul_of_nonneg_right hsmall.le (sub_nonneg.mpr hxy)
    dsimp only [F]
    nlinarith
  obtain ⟨e, L, he, hL⟩ := DifferentialGeometry.Analysis.exists_homeomorph_affinePeriodic_of_lowerSlope
    hfc hfp (by norm_num : (0 : ℝ) < 1 / 2) hlower
  have hep : ∀ s, e (s + 1) = e s + 1 := by simpa only [he] using hfp
  have hemono : Monotone e := by
    intro x y hxy
    have hh := hlower x y hxy
    simp only [he]
    nlinarith
  have hFm : LipschitzWith (‖t‖₊ * C) (fun s => t * ψ s) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hψ.dist_le_mul x y) (abs_nonneg t)
  have heLip : LipschitzWith (1 + ‖t‖₊ * C) e := by
    have h := LipschitzWith.id.add hFm
    intro x y
    simpa only [he, F, id_eq] using h x y
  let δ := affineCircleHomeomorph e hep
  refine ⟨δ, ?_, ?_, 1 + ‖t‖₊ * C, L, ?_⟩
  · intro s
    change (e s : loopCircle) = ((s + t * ψ s : ℝ) : loopCircle)
    rw [he]
  · refine ⟨e, e.continuous, (fun _ => rfl), Or.inl ⟨hemono, hep⟩⟩
  · exact affineCircleHomeomorph_lipschitz e hep heLip hL


end DifferentialGeometry.Geometry

end

noncomputable section

open Set Filter Function MeasureTheory ContinuousMap
open DifferentialGeometry.Topology
open scoped Topology NNReal ENNReal Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem mem_weaklyMonotoneDiskCompetitors_comp_of_boundary_reparametrization
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : u ∈ weaklyMonotoneDiskCompetitors g γ)
    (φ : C(closedDisk, closedDisk)) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (δ : C(loopCircle, loopCircle)) (hδ : IsWeaklyMonotoneOnce δ)
    (hboundary : ∀ θ, φ (diskBoundary θ) = diskBoundary (δ θ)) :
    u.comp φ ∈ weaklyMonotoneDiskCompetitors g γ ∧
      diskTrace (u.comp φ) = (diskTrace u).comp δ := by
  obtain ⟨⟨σ, hσ, htrace⟩, L, hL⟩ := hu
  have htr : diskTrace (u.comp φ) = (diskTrace u).comp δ := by
    ext θ
    change u (φ (diskBoundary θ)) = u (diskBoundary (δ θ))
    rw [hboundary]
  refine ⟨⟨⟨σ.comp δ, hσ.comp hδ, ?_⟩, L * K, ?_⟩, htr⟩
  · rw [htr, htrace]
    rfl
  · intro z w
    exact (hL (φ z) (φ w)).trans (by
      change (L : ℝ≥0∞) * edist (φ z) (φ w) ≤ (↑(L * K) : ℝ≥0∞) * edist z w
      rw [ENNReal.coe_mul, mul_assoc]
      gcongr
      exact hφ z w)

theorem disk_energy_inf_le_comp_of_boundary_reparametrization
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : u ∈ weaklyMonotoneDiskCompetitors g γ)
    (φ : C(closedDisk, closedDisk)) {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (δ : C(loopCircle, loopCircle)) (hδ : IsWeaklyMonotoneOnce δ)
    (hboundary : ∀ θ, φ (diskBoundary θ) = diskBoundary (δ θ)) :
    sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
      weaklyMonotoneDiskCompetitors g γ) ≤ riemannianDiskEnergy g (u.comp φ) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    exact riemannianDiskEnergy_nonneg g v
  · exact mem_image_of_mem _
      (mem_weaklyMonotoneDiskCompetitors_comp_of_boundary_reparametrization g hu φ hφ δ hδ hboundary).1

theorem exists_free_boundary_disk_variations
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : LipschitzWith C ψ) (hper : Periodic ψ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
      ∃ δ : loopCircle ≃ₜ loopCircle, ∃ φ : closedDisk ≃ₜ closedDisk,
        (∀ s : ℝ, δ (s : loopCircle) = ((s + t * ψ s : ℝ) : loopCircle)) ∧
        (∀ z : closedDisk, (φ z : ℂ) = radialExtension (geometricCircleHomeomorph δ) z) ∧
        (∀ θ, φ (diskBoundary θ) = diskBoundary (δ θ)) ∧
        (∃ K L : ℝ≥0, LipschitzWith K φ ∧ LipschitzWith L φ.symm) ∧
        ∀ u : C(closedDisk, M), u ∈ weaklyMonotoneDiskCompetitors g γ →
          u.comp ⟨φ, φ.continuous⟩ ∈ weaklyMonotoneDiskCompetitors g γ ∧
          diskTrace (u.comp ⟨φ, φ.continuous⟩) =
            (diskTrace u).comp ⟨δ, δ.continuous⟩ ∧
          sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
            weaklyMonotoneDiskCompetitors g γ) ≤ riemannianDiskEnergy g (u.comp ⟨φ, φ.continuous⟩) := by
  obtain ⟨ε, hε, hvar⟩ := exists_circle_variation_of_periodic_lipschitz hψ hper
  refine ⟨ε, hε, fun t ht => ?_⟩
  obtain ⟨δ, hδ, hδmono, K, L, hK, hL⟩ := hvar t ht
  obtain ⟨Cf, hf⟩ := geometricCircleHomeomorph_lipschitz δ hK
  obtain ⟨Ci, hi⟩ := geometricCircleHomeomorph_lipschitz δ.symm hL
  rw [← geometricCircleHomeomorph_symm] at hi
  let φ := radialDiskHomeomorph (geometricCircleHomeomorph δ) hf hi
  have hφLip := radialDiskHomeomorph_lipschitz (geometricCircleHomeomorph δ) hf hi
  have hbdry (θ : loopCircle) : φ (diskBoundary θ) = diskBoundary (δ θ) := by
    apply Subtype.ext
    change radialExtension (geometricCircleHomeomorph δ) (AddCircle.toCircle θ : ℂ) =
      (AddCircle.toCircle (δ θ) : ℂ)
    rw [radialExtension_circle, geometricCircleHomeomorph_boundary]
  refine ⟨δ, φ, hδ, fun _ => rfl, hbdry,
    ⟨_, _, hφLip, radialDiskHomeomorph_symm_lipschitz _ hf hi⟩, fun u hu => ?_⟩
  have hcomp := mem_weaklyMonotoneDiskCompetitors_comp_of_boundary_reparametrization
    g hu ⟨φ, φ.continuous⟩ hφLip ⟨δ, δ.continuous⟩ hδmono hbdry
  exact ⟨hcomp.1, hcomp.2, disk_energy_inf_le_comp_of_boundary_reparametrization
    g hu ⟨φ, φ.continuous⟩ hφLip ⟨δ, δ.continuous⟩ hδmono hbdry⟩

end DifferentialGeometry.Geometry

end

noncomputable section

open Set Filter Function MeasureTheory ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology NNReal ENNReal Manifold ContDiff

namespace DifferentialGeometry.Geometry


private theorem isWeaklyMonotoneOnce_symm_of_circle_variation
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : LipschitzWith C ψ) (hper : Periodic ψ 1)
    {t : ℝ} (ht : |t| * (C : ℝ) < 1 / 2)
    (δ : loopCircle ≃ₜ loopCircle)
    (hδ : ∀ s : ℝ, δ (s : loopCircle) = ((s + t * ψ s : ℝ) : loopCircle)) :
    IsWeaklyMonotoneOnce (⟨δ.symm, δ.symm.continuous⟩ : C(loopCircle, loopCircle)) := by
  let F : ℝ → ℝ := fun s => s + t * ψ s
  have hfc : Continuous F := continuous_id.add (continuous_const.mul hψ.continuous)
  have hfp : ∀ s, F (s + 1) = F s + 1 := by
    intro s
    dsimp only [F]
    rw [hper]
    ring
  have hlower : ∀ x y, x ≤ y → (1 / 2 : ℝ) * (y - x) ≤ F y - F x := by
    intro x y hxy
    have hdiff := hψ.dist_le_mul y x
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)] at hdiff
    have hb : |t * (ψ y - ψ x)| ≤ |t| * (C : ℝ) * (y - x) := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg t)
    have hbot := (abs_le.mp hb).1
    have hc := mul_le_mul_of_nonneg_right ht.le (sub_nonneg.mpr hxy)
    dsimp only [F]
    nlinarith
  obtain ⟨e, L, he, hL⟩ := exists_homeomorph_affinePeriodic_of_lowerSlope
    hfc hfp (by norm_num : (0 : ℝ) < 1 / 2) hlower
  have heperiod : ∀ s, e (s + 1) = e s + 1 := by simpa only [he] using hfp
  have hemono : Monotone e := by
    intro x y hxy
    have h := hlower x y hxy
    simp only [he]
    linarith
  have helift : ∀ s : ℝ, δ (s : loopCircle) = (e s : loopCircle) := by
    intro s
    rw [hδ, he]
  exact isWeaklyMonotoneOnce_symm_of_monotone_lift δ e helift hemono heperiod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]

theorem tendsto_radialDiskEnergyFirstVariation_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    {u : ℕ → C(closedDisk, M)} (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : Differentiable ℝ ψ)
    (hψLip : LipschitzWith C ψ) (hper : Periodic ψ 1) :
    Tendsto (fun n => radialDiskEnergyFirstVariation g (u n) ψ) atTop (𝓝 0) := by
  classical
  let m := sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
    weaklyMonotoneDiskCompetitors g γ)
  obtain ⟨ε, hε, hcircle⟩ := exists_circle_variation_of_periodic_lipschitz hψLip hper
  let r := min ε (2 * ((C : ℝ) + 1))⁻¹
  have hr : 0 < r := lt_min hε (inv_pos.mpr (by positivity))
  have hscalar : ∀ t : ℝ, |t| < r → ∀ n : ℕ, ∃ q : ℝ,
      m ≤ q ∧ |q - riemannianDiskEnergy g (u n) -
        t * radialDiskEnergyFirstVariation g (u n) ψ| ≤
      (2 * (C : ℝ) ^ 2) * t ^ 2 * riemannianDiskEnergy g (u n) := by
    intro t ht n
    have hteps : |t| < ε := ht.trans_le (min_le_left _ _)
    have htsmall : |t| * (C : ℝ) < 1 / 2 := by
      have hd : 0 < 2 * ((C : ℝ) + 1) := by positivity
      have htr : |t| < 1 / (2 * ((C : ℝ) + 1)) := by
        simpa only [one_div] using ht.trans_le (min_le_right _ _)
      have h := (lt_div_iff₀ hd).mp htr
      nlinarith [abs_nonneg t, C.coe_nonneg]
    obtain ⟨δ, hδ, hδmono, K, L, hK, hL⟩ := hcircle t hteps
    obtain ⟨Cf, hf⟩ := geometricCircleHomeomorph_lipschitz δ hK
    obtain ⟨Ci, hi⟩ := geometricCircleHomeomorph_lipschitz δ.symm hL
    rw [← geometricCircleHomeomorph_symm] at hi
    let φ := radialDiskHomeomorph (geometricCircleHomeomorph δ) hf hi
    have hφLip := radialDiskHomeomorph_symm_lipschitz _ hf hi
    have hbdry (θ : loopCircle) : φ.symm (diskBoundary θ) = diskBoundary (δ.symm θ) := by
      apply Subtype.ext
      change radialExtension (geometricCircleHomeomorph δ).symm (AddCircle.toCircle θ : ℂ) =
        (AddCircle.toCircle (δ.symm θ) : ℂ)
      rw [radialExtension_circle, geometricCircleHomeomorph_symm, geometricCircleHomeomorph_boundary]
    have hmono := isWeaklyMonotoneOnce_symm_of_circle_variation hψLip hper htsmall δ hδ
    refine ⟨riemannianDiskEnergy g ((u n).comp ⟨φ.symm, φ.symm.continuous⟩), ?_, ?_⟩
    · exact disk_energy_inf_le_comp_of_boundary_reparametrization g (hu n)
        ⟨φ.symm, φ.symm.continuous⟩ hφLip ⟨δ.symm, δ.symm.continuous⟩ hmono hbdry
    · obtain ⟨_, Cu, hCu⟩ := hu n
      exact abs_riemannianDiskEnergy_inverse_radial_sub_le g hCu hψ hψLip htsmall.le δ hδ hf hi
  let Q : ℕ → ℝ → ℝ := fun n t => if ht : |t| < r then (hscalar t ht n).choose else 0
  apply tendsto_zero_of_quadratic_variations (Q := Q) hr hmin
  · intro t ht
    apply Eventually.of_forall
    intro n
    simp only [Q, dite_eq_left ht]
    exact (hscalar t ht n).choose_spec.1
  · intro t ht
    apply Eventually.of_forall
    intro n
    simp only [Q, dite_eq_left ht]
    exact (hscalar t ht n).choose_spec.2

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/RadialStationarity.lean ======
