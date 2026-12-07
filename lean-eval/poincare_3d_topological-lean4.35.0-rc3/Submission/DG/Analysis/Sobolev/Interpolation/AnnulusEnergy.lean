-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Interpolation/AffineLipschitz.lean, DifferentialGeometry/Analysis/Sobolev/Interpolation/Cylinder.lean, DifferentialGeometry/Topology/LoopSpace/ThinAnnulus.lean, DifferentialGeometry/Analysis/Sobolev/Interpolation/AnnulusEnergy.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.MulAction
import Submission.DG.Topology.LoopSpace.AttachAnnulus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Submission.DG.Analysis.Sobolev.Euclidean.DirichletEnergy.Polar
import Submission.DG.Analysis.Integration.PlaneScaling
import Submission.DG.Analysis.Integration.BallBoundary

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Interpolation/AffineLipschitz.lean ======
section


open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis

theorem lipschitzOnWith_affine_interpolation
    {X F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set X} {t : X → ℝ} {a b : X → F} {Lt La Lb δ : ℝ≥0}
    (ht : LipschitzOnWith Lt t s) (ha : LipschitzOnWith La a s)
    (hb : LipschitzOnWith Lb b s) (ht01 : ∀ x ∈ s, t x ∈ Icc (0 : ℝ) 1)
    (hgap : ∀ x ∈ s, ‖b x - a x‖ ≤ (δ : ℝ)) :
    LipschitzOnWith (max La Lb + Lt * δ)
      (fun x => (1 - t x) • a x + t x • b x) s := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have htx : 0 ≤ t x := (ht01 x hx).1
  have htx' : 0 ≤ 1 - t x := sub_nonneg.mpr (ht01 x hx).2
  have ha' : ‖a x - a y‖ ≤ (max La Lb : ℝ≥0) * dist x y := by
    simpa only [dist_eq_norm] using
      (ha.weaken (le_max_left La Lb)).dist_le_mul x hx y hy
  have hb' : ‖b x - b y‖ ≤ (max La Lb : ℝ≥0) * dist x y := by
    simpa only [dist_eq_norm] using
      (hb.weaken (le_max_right La Lb)).dist_le_mul x hx y hy
  have ht' : |t x - t y| ≤ (Lt : ℝ) * dist x y := by
    simpa only [Real.dist_eq] using ht.dist_le_mul x hx y hy
  have hdiff :
      ((1 - t x) • a x + t x • b x) - ((1 - t y) • a y + t y • b y) =
        (1 - t x) • (a x - a y) + t x • (b x - b y) +
          (t x - t y) • (b y - a y) := by
    module
  calc
    dist ((1 - t x) • a x + t x • b x) ((1 - t y) • a y + t y • b y) =
        ‖(1 - t x) • (a x - a y) + t x • (b x - b y) +
          (t x - t y) • (b y - a y)‖ := by
      rw [dist_eq_norm, hdiff]
    _ ≤ (‖(1 - t x) • (a x - a y)‖ + ‖t x • (b x - b y)‖) +
        ‖(t x - t y) • (b y - a y)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = (1 - t x) * ‖a x - a y‖ + t x * ‖b x - b y‖ +
        |t x - t y| * ‖b y - a y‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg htx', abs_of_nonneg htx]
    _ ≤ (1 - t x) * ((max La Lb : ℝ≥0) * dist x y) +
        t x * ((max La Lb : ℝ≥0) * dist x y) +
        ((Lt : ℝ) * dist x y) * (δ : ℝ) :=
      add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left ha' htx')
          (mul_le_mul_of_nonneg_left hb' htx))
        (mul_le_mul ht' (hgap y hy) (norm_nonneg _)
          (mul_nonneg Lt.coe_nonneg dist_nonneg))
    _ = ((max La Lb + Lt * δ : ℝ≥0) : ℝ) * dist x y := by
      simp only [NNReal.coe_add, NNReal.coe_mul]
      ring

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Interpolation/AffineLipschitz.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Interpolation/Cylinder.lean ======
section


noncomputable section

open Set MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def affineCylinderInterpolation (h : ℝ) (a b : ℝ → F) (z : ℝ × ℝ) : F :=
  (1 - z.1 / h) • a z.2 + (z.1 / h) • b z.2

private theorem fderiv_affineCylinderInterpolation
    {h : ℝ} {a b : ℝ → F} {z : ℝ × ℝ}
    (ha : DifferentiableAt ℝ a z.2) (hb : DifferentiableAt ℝ b z.2) :
    fderiv ℝ (affineCylinderInterpolation h a b) z =
      (1 - z.1 / h) • ((fderiv ℝ a z.2).comp (snd ℝ ℝ ℝ)) +
      (0 - h⁻¹ • fst ℝ ℝ ℝ).smulRight (a z.2) +
      ((z.1 / h) • ((fderiv ℝ b z.2).comp (snd ℝ ℝ ℝ)) +
        (h⁻¹ • fst ℝ ℝ ℝ).smulRight (b z.2)) := by
  have hs : HasFDerivAt (fun z : ℝ × ℝ => z.1 / h) (h⁻¹ • fst ℝ ℝ ℝ) z := by
    simpa only [div_eq_mul_inv, mul_comm] using (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_mul h⁻¹
  have ht := (hasFDerivAt_const (1 : ℝ) z).sub hs
  exact ((ht.smul (ha.hasFDerivAt.comp z hasFDerivAt_snd)).add
    (hs.smul (hb.hasFDerivAt.comp z hasFDerivAt_snd))).fderiv

theorem fderiv_affineCylinderInterpolation_fst
    {h : ℝ} {a b : ℝ → F} {z : ℝ × ℝ}
    (ha : DifferentiableAt ℝ a z.2) (hb : DifferentiableAt ℝ b z.2) :
    fderiv ℝ (affineCylinderInterpolation h a b) z (1, 0) =
      h⁻¹ • (b z.2 - a z.2) := by
  rw [fderiv_affineCylinderInterpolation ha hb]
  simp only [add_apply, zero_sub, neg_apply, smul_apply, comp_apply, coe_snd', map_zero, smul_zero,
    coe_fst', smulRight_apply, smul_eq_mul, mul_one, zero_add, neg_smul]
  rw [smul_sub]
  abel

theorem fderiv_affineCylinderInterpolation_snd
    {h : ℝ} {a b : ℝ → F} {z : ℝ × ℝ}
    (ha : DifferentiableAt ℝ a z.2) (hb : DifferentiableAt ℝ b z.2) :
    fderiv ℝ (affineCylinderInterpolation h a b) z (0, 1) =
      (1 - z.1 / h) • deriv a z.2 + (z.1 / h) • deriv b z.2 := by
  rw [fderiv_affineCylinderInterpolation ha hb]
  simp only [add_apply, zero_sub, neg_apply, smul_apply, comp_apply, coe_snd', coe_fst',
    smulRight_apply, smul_eq_mul, mul_zero, neg_zero, zero_smul, add_zero,
    fderiv_apply_one_eq_deriv]

private theorem norm_affineCombination_sq_le (v w : F) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(1 - t) • v + t • w‖ ^ 2 ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have ht : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hn : ‖(1 - t) • v + t • w‖ ≤ (1 - t) * ‖v‖ + t * ‖w‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, abs_of_nonneg ht0] using
      norm_add_le ((1 - t) • v) (t • w)
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn
  have hc : ((1 - t) * ‖v‖ + t * ‖w‖) ^ 2 ≤ (1 - t) * ‖v‖ ^ 2 + t * ‖w‖ ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ht ht0) (sq_nonneg (‖v‖ - ‖w‖))]
  apply hs.trans (hc.trans ?_)
  nlinarith [mul_nonneg ht0 (sq_nonneg (‖v‖)), mul_nonneg ht (sq_nonneg (‖w‖))]

variable [FiniteDimensional ℝ F]

theorem integral_energy_affineCylinderInterpolation_le
    {h : ℝ} (hh : 0 < h) {a b : ℝ → F} {Ka Kb : ℝ≥0}
    (ha : LipschitzWith Ka a) (hb : LipschitzWith Kb b) :
    (∫ z in Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) 1,
      (‖fderiv ℝ (affineCylinderInterpolation h a b) z (1, 0)‖ ^ 2 +
        ‖fderiv ℝ (affineCylinderInterpolation h a b) z (0, 1)‖ ^ 2) / 2) ≤
      (1 / (2 * h)) * (∫ t in Icc (0 : ℝ) 1, ‖a t - b t‖ ^ 2) +
        (h / 2) * (∫ t in Icc (0 : ℝ) 1, ‖deriv a t‖ ^ 2 + ‖deriv b t‖ ^ 2) := by
  borelize F
  let μ : Measure ℝ := volume.restrict (Icc 0 h)
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  let q (t : ℝ) := (h⁻¹ ^ 2 * ‖a t - b t‖ ^ 2 +
    (‖deriv a t‖ ^ 2 + ‖deriv b t‖ ^ 2)) / 2
  let e (z : ℝ × ℝ) :=
    (‖fderiv ℝ (affineCylinderInterpolation h a b) z (1, 0)‖ ^ 2 +
      ‖fderiv ℝ (affineCylinderInterpolation h a b) z (0, 1)‖ ^ 2) / 2
  have hval : Integrable (fun t => ‖a t - b t‖ ^ 2) ν :=
    (((ha.continuous.sub hb.continuous).norm).pow 2).integrableOn_Icc
  have hda : MemLp (deriv a) 2 ν :=
    MemLp.of_bound (measurable_deriv a).aestronglyMeasurable Ka
      (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz ha)
  have hdb : MemLp (deriv b) 2 ν :=
    MemLp.of_bound (measurable_deriv b).aestronglyMeasurable Kb
      (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hb)
  have hder : Integrable (fun t => ‖deriv a t‖ ^ 2 + ‖deriv b t‖ ^ 2) ν :=
    hda.norm.integrable_sq.add hdb.norm.integrable_sq
  have hq : Integrable q ν := ((hval.const_mul (h⁻¹ ^ 2)).add hder).div_const 2
  have hqprod : Integrable (fun z : ℝ × ℝ => q z.2) (μ.prod ν) := hq.comp_snd μ
  have hader : ∀ᵐ z ∂μ.prod ν, DifferentiableAt ℝ a z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (s := Icc 0 1) ha.ae_differentiableAt)
  have hbder : ∀ᵐ z ∂μ.prod ν, DifferentiableAt ℝ b z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (s := Icc 0 1) hb.ae_differentiableAt)
  have hzfst : ∀ᵐ z ∂μ.prod ν, z.1 ∈ Icc (0 : ℝ) h :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hbound : ∀ᵐ z ∂μ.prod ν, e z ≤ q z.2 := by
    filter_upwards [hader, hbder, hzfst] with z hza hzb hz
    have hs0 : 0 ≤ z.1 / h := div_nonneg hz.1 hh.le
    have hs1 : z.1 / h ≤ 1 := (div_le_one hh).mpr hz.2
    dsimp only [e, q]
    rw [fderiv_affineCylinderInterpolation_fst hza hzb,
      fderiv_affineCylinderInterpolation_snd hza hzb, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, norm_sub_rev (b z.2)]
    exact div_le_div_of_nonneg_right
      (add_le_add le_rfl (norm_affineCombination_sq_le (deriv a z.2) (deriv b z.2) hs0 hs1))
      (by norm_num)
  have he : Integrable e (μ.prod ν) := by
    have h₁ := (measurable_fderiv_apply_const ℝ (affineCylinderInterpolation h a b) (1, 0))
      |>.norm.pow_const 2
    have h₂ := (measurable_fderiv_apply_const ℝ (affineCylinderInterpolation h a b) (0, 1))
      |>.norm.pow_const 2
    apply hqprod.mono' (((h₁.add h₂).div_const 2).aestronglyMeasurable)
    filter_upwards [hbound] with z hz
    rw [Real.norm_of_nonneg (by dsimp [e]; positivity)]
    exact hz
  have hle := integral_mono_ae he hqprod hbound
  have hprod : volume.restrict (Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) 1) = μ.prod ν := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  change (∫ z in Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) 1, e z) ≤ _
  rw [hprod]
  apply hle.trans_eq
  rw [integral_prod _ hqprod]
  change (∫ s in Icc (0 : ℝ) h, ∫ t in Icc (0 : ℝ) 1, q t) = _
  rw [setIntegral_const]
  simp only [Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hh.le, smul_eq_mul]
  change h * (∫ t, q t ∂ν) = _
  dsimp only [q]
  rw [integral_div, integral_add (hval.const_mul _) hder, integral_const_mul]
  field_simp
  ring

end DifferentialGeometry.Analysis.Sobolev

end

noncomputable section

open Set MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem memLp_Icc_of_continuous
    {H : Type*} [NormedAddCommGroup H] {f : ℝ → H} (hf : Continuous f)
    (a b : ℝ) (p : ℝ≥0∞) : MemLp f p (volume.restrict (Icc a b)) := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc : IsCompact (Icc a b)).image hf).isBounded.exists_norm_le
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hC _ (mem_image_of_mem _ hx)

omit [FiniteDimensional ℝ F] in
private theorem differentiableAt_affineCylinderInterpolation
    {h : ℝ} {a b : ℝ → F} {z : ℝ × ℝ}
    (ha : DifferentiableAt ℝ a z.2) (hb : DifferentiableAt ℝ b z.2) :
    DifferentiableAt ℝ (affineCylinderInterpolation h a b) z := by
  have hs : DifferentiableAt ℝ (fun z : ℝ × ℝ => z.1 / h) z := by
    have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_mul h⁻¹
    simpa only [div_eq_mul_inv, mul_comm] using hd.differentiableAt
  exact (((differentiableAt_const (1 : ℝ)).sub hs).smul
    (ha.comp z differentiableAt_snd)).add
      (hs.smul (hb.comp z differentiableAt_snd))

theorem integrableOn_energy_affineCylinderInterpolation
    (h : ℝ) {a b : ℝ → F} {Ka Kb : ℝ≥0}
    (ha : LipschitzWith Ka a) (hb : LipschitzWith Kb b) :
    IntegrableOn (fun z =>
      (‖fderiv ℝ (affineCylinderInterpolation h a b) z (1, 0)‖ ^ 2 +
        ‖fderiv ℝ (affineCylinderInterpolation h a b) z (0, 1)‖ ^ 2) / 2)
      (Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) 1) := by
  borelize F
  let μ : Measure ℝ := volume.restrict (Icc 0 h)
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  have hda : MemLp (deriv a) 2 ν :=
    MemLp.of_bound (measurable_deriv a).aestronglyMeasurable Ka
      (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz ha)
  have hdb : MemLp (deriv b) 2 ν :=
    MemLp.of_bound (measurable_deriv b).aestronglyMeasurable Kb
      (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hb)
  have hdiff : MemLp (fun t => b t - a t) 2 ν :=
    memLp_Icc_of_continuous (hb.continuous.sub ha.continuous) 0 1 2
  have h₁ : MemLp (fun s : ℝ => 1 - s / h) ∞ μ :=
    memLp_Icc_of_continuous (by fun_prop) 0 h ∞
  have h₂ : MemLp (fun s : ℝ => s / h) ∞ μ :=
    memLp_Icc_of_continuous (by fun_prop) 0 h ∞
  have hfirst : MemLp (fun z : ℝ × ℝ => h⁻¹ • (b z.2 - a z.2)) 2 (μ.prod ν) :=
    (hdiff.comp_snd μ).const_smul h⁻¹
  have hsecond : MemLp (fun z : ℝ × ℝ =>
      (1 - z.1 / h) • deriv a z.2 + (z.1 / h) • deriv b z.2) 2 (μ.prod ν) :=
    ((h₁.comp_fst ν).smul (hda.comp_snd μ)).add
      ((h₂.comp_fst ν).smul (hdb.comp_snd μ))
  have hader : ∀ᵐ z ∂μ.prod ν, DifferentiableAt ℝ a z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (s := Icc 0 1) ha.ae_differentiableAt)
  have hbder : ∀ᵐ z ∂μ.prod ν, DifferentiableAt ℝ b z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (s := Icc 0 1) hb.ae_differentiableAt)
  have hf : MemLp (fun z => fderiv ℝ (affineCylinderInterpolation h a b) z (1, 0))
      2 (μ.prod ν) := by
    apply (memLp_congr_ae ?_).mpr hfirst
    filter_upwards [hader, hbder] with z hza hzb
    exact fderiv_affineCylinderInterpolation_fst hza hzb
  have hg : MemLp (fun z => fderiv ℝ (affineCylinderInterpolation h a b) z (0, 1))
      2 (μ.prod ν) := by
    apply (memLp_congr_ae ?_).mpr hsecond
    filter_upwards [hader, hbder] with z hza hzb
    exact fderiv_affineCylinderInterpolation_snd hza hzb
  have hi := (hf.norm.integrable_sq.add hg.norm.integrable_sq).div_const 2
  change Integrable _ (volume.restrict (Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) 1))
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hi

theorem integral_energy_comp_affineCylinderInterpolation_le
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (h : ℝ) {a b : ℝ → F} {Ka Kb : ℝ≥0}
    (ha : LipschitzWith Ka a) (hb : LipschitzWith Kb b)
    (R : F → G) (hR : Differentiable ℝ R) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ R x‖ ≤ L) :
    (∫ z in Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) 1,
      (‖fderiv ℝ (R ∘ affineCylinderInterpolation h a b) z (1, 0)‖ ^ 2 +
        ‖fderiv ℝ (R ∘ affineCylinderInterpolation h a b) z (0, 1)‖ ^ 2) / 2) ≤
      L ^ 2 * (∫ z in Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) 1,
        (‖fderiv ℝ (affineCylinderInterpolation h a b) z (1, 0)‖ ^ 2 +
          ‖fderiv ℝ (affineCylinderInterpolation h a b) z (0, 1)‖ ^ 2) / 2) := by
  borelize F G
  let A := affineCylinderInterpolation h a b
  let S := Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) 1
  let e (z : ℝ × ℝ) :=
    (‖fderiv ℝ A z (1, 0)‖ ^ 2 + ‖fderiv ℝ A z (0, 1)‖ ^ 2) / 2
  let er (z : ℝ × ℝ) :=
    (‖fderiv ℝ (R ∘ A) z (1, 0)‖ ^ 2 + ‖fderiv ℝ (R ∘ A) z (0, 1)‖ ^ 2) / 2
  have hprod : volume.restrict S =
      (volume.restrict (Icc (0 : ℝ) h)).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hader : ∀ᵐ z ∂volume.restrict S, DifferentiableAt ℝ a z.2 := by
    rw [hprod]
    exact Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_of_ae (s := Icc 0 1) ha.ae_differentiableAt)
  have hbder : ∀ᵐ z ∂volume.restrict S, DifferentiableAt ℝ b z.2 := by
    rw [hprod]
    exact Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_of_ae (s := Icc 0 1) hb.ae_differentiableAt)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hbound : ∀ᵐ z ∂volume.restrict S, er z ≤ L ^ 2 * e z := by
    filter_upwards [hader, hbder] with z hza hzb
    have hA : DifferentiableAt ℝ A z := differentiableAt_affineCylinderInterpolation hza hzb
    have hcol (v : ℝ × ℝ) : ‖fderiv ℝ (R ∘ A) z v‖ ^ 2 ≤
        L ^ 2 * ‖fderiv ℝ A z v‖ ^ 2 := by
      rw [fderiv_comp z (hR (A z)) hA]
      have hnorm : ‖fderiv ℝ R (A z) (fderiv ℝ A z v)‖ ≤ L * ‖fderiv ℝ A z v‖ :=
        ((fderiv ℝ R (A z)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hL (A z)) (norm_nonneg _))
      simpa only [mul_pow, comp_apply] using
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL0 (norm_nonneg _))).mpr hnorm
    have h₁ := hcol (1, 0)
    have h₂ := hcol (0, 1)
    dsimp only [e, er]
    nlinarith
  have he : Integrable e (volume.restrict S) :=
    integrableOn_energy_affineCylinderInterpolation h ha hb
  have her : Integrable er (volume.restrict S) := by
    have h₁ := (measurable_fderiv_apply_const ℝ (R ∘ A) (1, 0)).norm.pow_const 2
    have h₂ := (measurable_fderiv_apply_const ℝ (R ∘ A) (0, 1)).norm.pow_const 2
    apply (he.const_mul (L ^ 2)).mono' ((h₁.add h₂).div_const 2).aestronglyMeasurable
    filter_upwards [hbound] with z hz
    rw [Real.norm_of_nonneg (by dsimp [er]; positivity)]
    exact hz
  simpa only [integral_const_mul] using integral_mono_ae her (he.const_mul (L ^ 2)) hbound

end DifferentialGeometry.Analysis.Sobolev

end

noncomputable section

open Set MeasureTheory Filter
open scoped NNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem tendsto_energy_affineCylinderInterpolation_of_tendsto_integral_norm_sub_sq
    (a b : ℕ → ℝ → F) (Ka Kb : ℕ → ℝ≥0)
    (ha : ∀ n, LipschitzWith (Ka n) (a n)) (hb : ∀ n, LipschitzWith (Kb n) (b n))
    (hgap : Tendsto (fun n => ∫ t in Icc (0 : ℝ) 1, ‖a n t - b n t‖ ^ 2) atTop (𝓝 0))
    {B : ℝ} (hder : ∀ n,
      (∫ t in Icc (0 : ℝ) 1, ‖deriv (a n) t‖ ^ 2 + ‖deriv (b n) t‖ ^ 2) ≤ B) :
    let h : ℕ → ℝ := fun n =>
      Real.sqrt (∫ t in Icc (0 : ℝ) 1, ‖a n t - b n t‖ ^ 2) + 1 / ((n : ℝ) + 1)
    (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧
      (∀ n, (∫ z in Icc (0 : ℝ) (h n) ×ˢ Icc (0 : ℝ) 1,
        (‖fderiv ℝ (affineCylinderInterpolation (h n) (a n) (b n)) z (1, 0)‖ ^ 2 +
          ‖fderiv ℝ (affineCylinderInterpolation (h n) (a n) (b n)) z (0, 1)‖ ^ 2) / 2) ≤
        Real.sqrt (∫ t in Icc (0 : ℝ) 1, ‖a n t - b n t‖ ^ 2) / 2 + (h n / 2) * B) ∧
      Tendsto (fun n => ∫ z in Icc (0 : ℝ) (h n) ×ˢ Icc (0 : ℝ) 1,
        (‖fderiv ℝ (affineCylinderInterpolation (h n) (a n) (b n)) z (1, 0)‖ ^ 2 +
          ‖fderiv ℝ (affineCylinderInterpolation (h n) (a n) (b n)) z (0, 1)‖ ^ 2) / 2)
        atTop (𝓝 0) := by
  let δ (n : ℕ) : ℝ := ∫ t in Icc (0 : ℝ) 1, ‖a n t - b n t‖ ^ 2
  let h (n : ℕ) := Real.sqrt (δ n) + 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 ≤ δ n := integral_nonneg fun _ => sq_nonneg _
  have hh (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have hsqrt : Tendsto (fun n => Real.sqrt (δ n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def, δ] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hgap
  have hwidth : Tendsto h atTop (𝓝 0) := by
    simpa only [add_zero] using hsqrt.add tendsto_one_div_add_atTop_nhds_zero_nat
  let energy (n : ℕ) : ℝ := ∫ z in Icc (0 : ℝ) (h n) ×ˢ Icc (0 : ℝ) 1,
    (‖fderiv ℝ (affineCylinderInterpolation (h n) (a n) (b n)) z (1, 0)‖ ^ 2 +
      ‖fderiv ℝ (affineCylinderInterpolation (h n) (a n) (b n)) z (0, 1)‖ ^ 2) / 2
  have hbound (n : ℕ) : energy n ≤ Real.sqrt (δ n) / 2 + (h n / 2) * B := by
    have hbase := integral_energy_affineCylinderInterpolation_le (hh n) (ha n) (hb n)
    have hsmall : (1 / (2 * h n)) * δ n ≤ Real.sqrt (δ n) / 2 := by
      have hge : Real.sqrt (δ n) ≤ h n := le_add_of_nonneg_right (by positivity)
      have hm := mul_le_mul_of_nonneg_right hge (Real.sqrt_nonneg (δ n))
      have hsquare := Real.sq_sqrt (hδ n)
      calc
        (1 / (2 * h n)) * δ n = δ n / (2 * h n) := by ring
        _ ≤ Real.sqrt (δ n) / 2 := (div_le_iff₀ (by positivity : 0 < 2 * h n)).mpr
          (by nlinarith)
    exact hbase.trans (add_le_add hsmall
      (mul_le_mul_of_nonneg_left (hder n) (by positivity)))
  refine ⟨hh, hwidth, hbound, ?_⟩
  have hup : Tendsto (fun n => Real.sqrt (δ n) / 2 + (h n / 2) * B) atTop (𝓝 0) := by
    simpa only [zero_div, zero_mul, add_zero] using
      (hsqrt.div_const 2).add ((hwidth.div_const 2).mul_const B)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n => integral_nonneg fun _ => by positivity) hbound

end DifferentialGeometry.Analysis.Sobolev

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Interpolation/Cylinder.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/ThinAnnulus.lean ======
section


noncomputable section

open Set Metric
open DifferentialGeometry.Analysis
open scoped NNReal

namespace DifferentialGeometry.Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def thinAnnulusProjection (R : ℝ) (z : ℂ) : ℂ :=
  R • (radialDirection z : ℂ)

def thinAnnulusParameter (R h : ℝ) (z : ℂ) : ℝ :=
  (‖z‖ - (R - h)) / h

def thinAnnulusInterpolation (u v : ℂ → F) (R h : ℝ) (z : ℂ) : F :=
  (1 - thinAnnulusParameter R h z) • v (thinAnnulusProjection R z) +
    thinAnnulusParameter R h z • u (thinAnnulusProjection R z)

def attachThinAnnulus (u v : ℂ → F) (r : F → F) (R h : ℝ) (z : ℂ) : F :=
  if ‖z‖ ≤ R - h then v ((R / (R - h)) • z)
  else if R ≤ ‖z‖ then u z
  else r (thinAnnulusInterpolation u v R h z)

theorem thinAnnulusProjection_norm {R : ℝ} (hR : 0 ≤ R) (z : ℂ) :
    ‖thinAnnulusProjection R z‖ = R := by
  simp only [thinAnnulusProjection, norm_smul, Real.norm_eq_abs,
    Circle.norm_coe, mul_one, abs_of_nonneg hR]

theorem thinAnnulusProjection_eq {R : ℝ} {z : ℂ} (hz : ‖z‖ = R) :
    thinAnnulusProjection R z = z := by
  rw [thinAnnulusProjection, ← hz, radialDirection_reconstruct]

theorem thinAnnulusProjection_eq_scale {R h : ℝ} (ha : R - h ≠ 0)
    {z : ℂ} (hz : ‖z‖ = R - h) :
    thinAnnulusProjection R z = (R / (R - h)) • z := by
  symm
  calc
    (R / (R - h)) • z =
        (R / (R - h)) • (‖z‖ • (radialDirection z : ℂ)) :=
      congrArg (fun w : ℂ => (R / (R - h)) • w)
        (radialDirection_reconstruct z).symm
    _ = thinAnnulusProjection R z := by
      rw [hz, smul_smul, div_mul_cancel₀ _ ha]
      rfl

theorem thinAnnulusParameter_inner {R h : ℝ} {z : ℂ}
    (hz : ‖z‖ = R - h) : thinAnnulusParameter R h z = 0 := by
  simp only [thinAnnulusParameter, hz, sub_self, zero_div]

theorem thinAnnulusParameter_outer {R h : ℝ} (hh : h ≠ 0) {z : ℂ}
    (hz : ‖z‖ = R) : thinAnnulusParameter R h z = 1 := by
  rw [thinAnnulusParameter, hz, sub_sub_cancel, div_self hh]

theorem thinAnnulusParameter_mem_Icc {R h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : R - h ≤ ‖z‖ ∧ ‖z‖ ≤ R) : thinAnnulusParameter R h z ∈ Icc 0 1 := by
  constructor
  · exact div_nonneg (sub_nonneg.mpr hz.1) hh.le
  · exact (div_le_one hh).mpr (by linarith [hz.2])

theorem attachThinAnnulus_inner (u v : ℂ → F) (r : F → F) (R h : ℝ)
    {z : ℂ} (hz : ‖z‖ ≤ R - h) :
    attachThinAnnulus u v r R h z = v ((R / (R - h)) • z) :=
  ite_eq_left hz

theorem attachThinAnnulus_outer (u v : ℂ → F) (r : F → F) {R h : ℝ}
    (hh : 0 < h) {z : ℂ} (hz : R ≤ ‖z‖) :
    attachThinAnnulus u v r R h z = u z := by
  rw [attachThinAnnulus, ite_eq_right (by linarith), ite_eq_left hz]

theorem attachThinAnnulus_shell (u v : ℂ → F) (r : F → F) {R h : ℝ}
    (hh : 0 < h) (hhR : h < R)
    (hru : ∀ z, ‖z‖ = R → r (u z) = u z)
    (hrv : ∀ z, ‖z‖ = R → r (v z) = v z)
    {z : ℂ} (hz : R - h ≤ ‖z‖ ∧ ‖z‖ ≤ R) :
    attachThinAnnulus u v r R h z = r (thinAnnulusInterpolation u v R h z) := by
  by_cases hzin : ‖z‖ ≤ R - h
  · have hnorm : ‖z‖ = R - h := le_antisymm hzin hz.1
    rw [attachThinAnnulus_inner u v r R h hzin, thinAnnulusInterpolation,
      thinAnnulusParameter_inner hnorm, sub_zero, one_smul, zero_smul, add_zero,
      thinAnnulusProjection_eq_scale (sub_pos.mpr hhR).ne' hnorm,
      hrv _ (by
        rw [← thinAnnulusProjection_eq_scale (sub_pos.mpr hhR).ne' hnorm]
        exact thinAnnulusProjection_norm (hh.trans hhR).le z)]
  · by_cases hzout : R ≤ ‖z‖
    · have hnorm : ‖z‖ = R := le_antisymm hz.2 hzout
      rw [attachThinAnnulus_outer u v r hh hzout, thinAnnulusInterpolation,
        thinAnnulusParameter_outer hh.ne' hnorm, sub_self, zero_smul, one_smul,
        zero_add, thinAnnulusProjection_eq hnorm, hru z hnorm]
    · simp only [attachThinAnnulus, ite_eq_right hzin, ite_eq_right hzout]

theorem thinAnnulusProjection_lipschitzOn {R h : ℝ} (hh : 0 < h) (hhR : h < R) :
    LipschitzOnWith (Real.toNNReal (2 * R / (R - h))) (thinAnnulusProjection R)
      {z : ℂ | R - h ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
  have ha : 0 < R - h := sub_pos.mpr hhR
  have hR : 0 < R := hh.trans hhR
  apply LipschitzOnWith.of_dist_le'
  intro z hz w hw
  have hz0 : z ≠ 0 := norm_pos_iff.mp (ha.trans_le hz.1)
  have hw0 : w ≠ 0 := norm_pos_iff.mp (ha.trans_le hw.1)
  have hdir : dist (radialDirection z : ℂ) (radialDirection w : ℂ) ≤
      (2 / (R - h)) * dist z w := by
    rw [radialDirection_coe hz0, radialDirection_coe hw0]
    exact normalize_dist_le ha hz.1 hw.1
  calc
    dist (thinAnnulusProjection R z) (thinAnnulusProjection R w) =
        R * dist (radialDirection z : ℂ) (radialDirection w : ℂ) := by
      simp only [thinAnnulusProjection, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_pos hR]
    _ ≤ R * ((2 / (R - h)) * dist z w) :=
      mul_le_mul_of_nonneg_left hdir hR.le
    _ = (2 * R / (R - h)) * dist z w := by ring

theorem thinAnnulusParameter_lipschitz {R h : ℝ} (hh : 0 < h) :
    LipschitzWith (Real.toNNReal (1 / h)) (thinAnnulusParameter R h) := by
  apply LipschitzWith.of_dist_le'
  intro z w
  have hn : |‖z‖ - ‖w‖| ≤ dist z w := by
    simpa only [dist_eq_norm] using abs_norm_sub_norm_le z w
  calc
    dist (thinAnnulusParameter R h z) (thinAnnulusParameter R h w) =
        |‖z‖ - ‖w‖| / h := by
      rw [Real.dist_eq, thinAnnulusParameter, thinAnnulusParameter, ← sub_div,
        sub_sub_sub_cancel_right, abs_div, abs_of_pos hh]
    _ ≤ dist z w / h := div_le_div_of_nonneg_right hn hh.le
    _ = (1 / h) * dist z w := by ring

theorem thinAnnulusInterpolation_lipschitzOn {u v : ℂ → F} {R h : ℝ}
    {Ku Kv δ : ℝ≥0} (hh : 0 < h) (hhR : h < R)
    (hu : LipschitzWith Ku u) (hv : LipschitzWith Kv v)
    (hgap : ∀ z : ℂ, ‖z‖ = R → ‖u z - v z‖ ≤ δ) :
    LipschitzOnWith
      (max (Kv * Real.toNNReal (2 * R / (R - h)))
        (Ku * Real.toNNReal (2 * R / (R - h))) + Real.toNNReal (1 / h) * δ)
      (thinAnnulusInterpolation u v R h)
      {z : ℂ | R - h ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
  have hp := thinAnnulusProjection_lipschitzOn hh hhR
  exact lipschitzOnWith_affine_interpolation
    (thinAnnulusParameter_lipschitz hh).lipschitzOnWith
    (hv.comp_lipschitzOnWith hp) (hu.comp_lipschitzOnWith hp)
    (fun z hz => thinAnnulusParameter_mem_Icc hh hz)
    (fun z _ => hgap _ (thinAnnulusProjection_norm (hh.trans hhR).le z))

theorem attachThinAnnulus_lipschitz_of_sphere_gap {u v : ℂ → F} {r : F → F}
    {R h : ℝ} {Ku Kv Kr δ : ℝ≥0} {T : Set F} (hh : 0 < h) (hhR : h < R)
    (hu : LipschitzWith Ku u) (hv : LipschitzWith Kv v) (hr : LipschitzOnWith Kr r T)
    (hT : MapsTo (thinAnnulusInterpolation u v R h)
      {z : ℂ | R - h ≤ ‖z‖ ∧ ‖z‖ ≤ R} T)
    (hru : ∀ z, ‖z‖ = R → r (u z) = u z)
    (hrv : ∀ z, ‖z‖ = R → r (v z) = v z)
    (hgap : ∀ z : ℂ, ‖z‖ = R → ‖u z - v z‖ ≤ δ) :
    ∃ K : ℝ≥0, LipschitzWith K (attachThinAnnulus u v r R h) := by
  let Ki : ℝ≥0 := Kv * ‖R / (R - h)‖₊
  let Ks : ℝ≥0 := Kr *
    (max (Kv * Real.toNNReal (2 * R / (R - h)))
      (Ku * Real.toNNReal (2 * R / (R - h))) + Real.toNNReal (1 / h) * δ)
  let K : ℝ≥0 := max Ku (max Ki Ks)
  have hKi : Ki ≤ K := (le_max_left Ki Ks).trans (le_max_right Ku (max Ki Ks))
  have hKs : Ks ≤ K := (le_max_right Ki Ks).trans (le_max_right Ku (max Ki Ks))
  have hKu : Ku ≤ K := le_max_left Ku (max Ki Ks)
  have hinner : LipschitzWith K (fun z : ℂ => v ((R / (R - h)) • z)) :=
    (hv.comp (lipschitzWith_smul (R / (R - h)))).weaken hKi
  have hshell : LipschitzOnWith K (fun z => r (thinAnnulusInterpolation u v R h z))
      {z : ℂ | R - h ≤ ‖z‖ ∧ ‖z‖ ≤ R} :=
    (hr.comp (thinAnnulusInterpolation_lipschitzOn hh hhR hu hv hgap) hT).weaken hKs
  have hball : LipschitzOnWith K (attachThinAnnulus u v r R h)
      (Metric.closedBall (0 : ℂ) R) := by
    apply lipschitzOnWith_of_radial_pieces (r := R - h) (convex_closedBall 0 R)
    · intro z hz w hw
      rw [attachThinAnnulus_inner u v r R h hz.2,
        attachThinAnnulus_inner u v r R h hw.2]
      exact hinner z w
    · intro z hz w hw
      have hzR : ‖z‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hz.1
      have hwR : ‖w‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hw.1
      rw [attachThinAnnulus_shell u v r hh hhR hru hrv ⟨hz.2, hzR⟩,
        attachThinAnnulus_shell u v r hh hhR hru hrv ⟨hw.2, hwR⟩]
      exact hshell ⟨hz.2, hzR⟩ ⟨hw.2, hwR⟩
  refine ⟨K, lipschitzOnWith_univ.mp ?_⟩
  apply lipschitzOnWith_of_radial_pieces (r := R) convex_univ
  · intro z hz w hw
    exact hball (by simpa only [mem_closedBall, dist_zero_right, mem_ofPred_eq] using hz.2)
      (by simpa only [mem_closedBall, dist_zero_right, mem_ofPred_eq] using hw.2)
  · intro z hz w hw
    rw [attachThinAnnulus_outer u v r hh hz.2,
      attachThinAnnulus_outer u v r hh hw.2]
    exact (hu.weaken hKu) z w

theorem attachThinAnnulus_lipschitz {u v : ℂ → F} {r : F → F}
    {R h : ℝ} {Ku Kv Kr : ℝ≥0} (hh : 0 < h) (hhR : h < R)
    (hu : LipschitzWith Ku u) (hv : LipschitzWith Kv v) (hr : LipschitzWith Kr r)
    (hru : ∀ z, ‖z‖ = R → r (u z) = u z)
    (hrv : ∀ z, ‖z‖ = R → r (v z) = v z) :
    ∃ K : ℝ≥0, LipschitzWith K (attachThinAnnulus u v r R h) := by
  let δ : ℝ≥0 := Real.toNNReal
    ((Ku : ℝ) * R + dist (u 0) (v 0) + (Kv : ℝ) * R)
  apply attachThinAnnulus_lipschitz_of_sphere_gap hh hhR hu hv hr.lipschitzOnWith
    (fun _ _ => mem_univ _) hru hrv
    (δ := δ)
  intro z hz
  rw [← dist_eq_norm]
  calc
    dist (u z) (v z) ≤ dist (u z) (u 0) + dist (u 0) (v 0) +
        dist (v 0) (v z) := (dist_triangle (u z) (u 0) (v z)).trans
      (by linarith [dist_triangle (u 0) (v 0) (v z)])
    _ ≤ (Ku : ℝ) * R + dist (u 0) (v 0) + (Kv : ℝ) * R := by
      have hau := hu.dist_le_mul z 0
      have hav := hv.dist_le_mul 0 z
      simp only [dist_zero_right, dist_zero_left, hz] at hau hav
      linarith
    _ ≤ (δ : ℝ) := Real.le_coe_toNNReal _

theorem attachThinAnnulus_mapsTo {u v : ℂ → F} {r : F → F} {R h : ℝ}
    {S T : Set F} (hh : 0 < h) (hhR : h < R)
    (hu : MapsTo u {z : ℂ | R ≤ ‖z‖} S)
    (hv : MapsTo v (Metric.closedBall (0 : ℂ) R) S)
    (hr : MapsTo r T S)
    (hT : MapsTo (thinAnnulusInterpolation u v R h)
      {z : ℂ | R - h < ‖z‖ ∧ ‖z‖ < R} T) :
    MapsTo (attachThinAnnulus u v r R h) univ S := by
  intro z _
  unfold attachThinAnnulus
  split_ifs with hi ho
  · apply hv
    have ha : 0 < R - h := sub_pos.mpr hhR
    have hR : 0 < R := hh.trans hhR
    have hscale : ‖(R / (R - h)) • z‖ ≤ R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR ha)]
      exact (mul_le_mul_of_nonneg_left hi (div_nonneg hR.le ha.le)).trans_eq
        (div_mul_cancel₀ R ha.ne')
    simpa only [mem_closedBall, dist_zero_right] using hscale
  · exact hu ho
  · exact hr (hT ⟨lt_of_not_ge hi, lt_of_not_ge ho⟩)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/ThinAnnulus.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Interpolation/AnnulusEnergy.lean ======
section


noncomputable section

open Set MeasureTheory Filter
open DifferentialGeometry.Topology
open DifferentialGeometry.Analysis.Sobolev
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem thinAnnulusProjection_normalized_polar (R : ℝ) {p : ℝ × ℝ}
    (hp : 0 < p.1) :
    thinAnnulusProjection R
        (Complex.polarCoord.symm (p.1, 2 * Real.pi * p.2 - Real.pi)) =
      circleMap 0 R (2 * Real.pi * p.2 - Real.pi) := by
  let θ : ℝ := 2 * Real.pi * p.2 - Real.pi
  let c : Circle := ⟨circleMap 0 1 θ, by
    apply mem_sphere_zero_iff_norm.mpr
    simp only [norm_circleMap_zero, abs_one]⟩
  have hpolar : Complex.polarCoord.symm (p.1, θ) = p.1 • (c : ℂ) := by
    simp [c, Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I,
      Complex.real_smul, mul_add]
  change thinAnnulusProjection R (Complex.polarCoord.symm (p.1, θ)) = circleMap 0 R θ
  rw [hpolar, thinAnnulusProjection, radialDirection_pos_smul hp]
  simp only [c, circleMap_zero, Complex.ofReal_one, one_mul, Complex.real_smul]

theorem attachThinAnnulus_normalized_polar
    (u v : ℂ → F) (r : F → F) {R h : ℝ} (hhR : h < R)
    {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (R - h) R) :
    attachThinAnnulus u v r R h
        (Complex.polarCoord.symm (p.1, 2 * Real.pi * p.2 - Real.pi)) =
      (r ∘ affineCylinderInterpolation h
        (fun t => v (circleMap 0 R (2 * Real.pi * t - Real.pi)))
        (fun t => u (circleMap 0 R (2 * Real.pi * t - Real.pi))))
          (p.1 - (R - h), p.2) := by
  have hp0 : 0 < p.1 := (sub_pos.mpr hhR).trans hp.1
  have hnorm : ‖Complex.polarCoord.symm
      (p.1, 2 * Real.pi * p.2 - Real.pi)‖ = p.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hp0]
  rw [attachThinAnnulus, ite_eq_right (by simpa only [hnorm] using not_le.mpr hp.1),
    ite_eq_right (by simpa only [hnorm] using not_le.mpr hp.2)]
  rw [thinAnnulusInterpolation, thinAnnulusProjection_normalized_polar R hp0,
    thinAnnulusParameter, hnorm]
  rfl

theorem fderiv_attachThinAnnulus_normalized_polar
    (u v : ℂ → F) (r : F → F) {R h : ℝ} (hhR : h < R)
    {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (R - h) R) :
    fderiv ℝ (fun q : ℝ × ℝ => attachThinAnnulus u v r R h
      (Complex.polarCoord.symm (q.1, 2 * Real.pi * q.2 - Real.pi))) p =
      fderiv ℝ (r ∘ affineCylinderInterpolation h
        (fun t => v (circleMap 0 R (2 * Real.pi * t - Real.pi)))
        (fun t => u (circleMap 0 R (2 * Real.pi * t - Real.pi))))
          (p.1 - (R - h), p.2) := by
  let H : ℝ × ℝ → F := r ∘ affineCylinderInterpolation h
    (fun t => v (circleMap 0 R (2 * Real.pi * t - Real.pi)))
    (fun t => u (circleMap 0 R (2 * Real.pi * t - Real.pi)))
  have heq : (fun q : ℝ × ℝ => attachThinAnnulus u v r R h
      (Complex.polarCoord.symm (q.1, 2 * Real.pi * q.2 - Real.pi))) =ᶠ[𝓝 p]
      (fun q => H (q - (R - h, 0))) := by
    filter_upwards [(continuous_fst.tendsto p) (isOpen_Ioo.mem_nhds hp)] with q hq
    simpa only [H, Prod.sub_def, sub_zero] using
      attachThinAnnulus_normalized_polar u v r hhR hq
  rw [heq.fderiv_eq]
  simpa only [Prod.sub_def, sub_zero, H] using
    (fderiv_comp_sub (𝕜 := ℝ) (f := H) (x := p) ((R - h, 0) : ℝ × ℝ))

private theorem integral_rectangle_translate_fst (f : ℝ × ℝ → ℝ) (R h : ℝ) :
    (∫ p in Icc (R - h) R ×ˢ Icc (0 : ℝ) 1, f (p.1 - (R - h), p.2)) =
      ∫ p in Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) 1, f p := by
  let c : ℝ × ℝ := (R - h, 0)
  have hpre : (fun p : ℝ × ℝ => p + -c) ⁻¹'
      (Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) 1) =
      Icc (R - h) R ×ˢ Icc (0 : ℝ) 1 := by
    ext p
    change ((0 ≤ p.1 + -(R - h) ∧ p.1 + -(R - h) ≤ h) ∧
        0 ≤ p.2 + -0 ∧ p.2 + -0 ≤ 1) ↔
      ((R - h ≤ p.1 ∧ p.1 ≤ R) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1)
    simp only [neg_zero, add_zero]
    constructor
    · rintro ⟨hp, ht⟩
      exact ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, ht⟩
    · rintro ⟨hp, ht⟩
      exact ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, ht⟩
  have hi := (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (-c)).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (-c)).measurableEmbedding
      f (Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) 1)
  rw [hpre] at hi
  simpa only [c, Prod.add_def, Prod.neg_mk, neg_zero, add_zero, ← sub_eq_add_neg] using hi

theorem integral_normalized_polar_energy_attachThinAnnulus_eq
    (u v : ℂ → F) (r : F → F) {R h : ℝ} (hhR : h < R) :
    (∫ p in Icc (R - h) R ×ˢ Icc (0 : ℝ) 1,
      (‖fderiv ℝ (fun q : ℝ × ℝ => attachThinAnnulus u v r R h
          (Complex.polarCoord.symm (q.1, 2 * Real.pi * q.2 - Real.pi))) p (1, 0)‖ ^ 2 +
        ‖fderiv ℝ (fun q : ℝ × ℝ => attachThinAnnulus u v r R h
          (Complex.polarCoord.symm (q.1, 2 * Real.pi * q.2 - Real.pi))) p (0, 1)‖ ^ 2) / 2) =
      ∫ p in Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) 1,
        (‖fderiv ℝ (r ∘ affineCylinderInterpolation h
            (fun t => v (circleMap 0 R (2 * Real.pi * t - Real.pi)))
            (fun t => u (circleMap 0 R (2 * Real.pi * t - Real.pi)))) p (1, 0)‖ ^ 2 +
          ‖fderiv ℝ (r ∘ affineCylinderInterpolation h
            (fun t => v (circleMap 0 R (2 * Real.pi * t - Real.pi)))
            (fun t => u (circleMap 0 R (2 * Real.pi * t - Real.pi)))) p (0, 1)‖ ^ 2) / 2 := by
  let H : ℝ × ℝ → F := r ∘ affineCylinderInterpolation h
    (fun t => v (circleMap 0 R (2 * Real.pi * t - Real.pi)))
    (fun t => u (circleMap 0 R (2 * Real.pi * t - Real.pi)))
  let e : ℝ × ℝ → ℝ := fun p =>
    (‖fderiv ℝ H p (1, 0)‖ ^ 2 + ‖fderiv ℝ H p (0, 1)‖ ^ 2) / 2
  have hrad : ∀ᵐ p ∂volume.restrict (Icc (R - h) R ×ˢ Icc (0 : ℝ) 1),
      p.1 ∈ Ioo (R - h) R := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    apply Measure.quasiMeasurePreserving_fst.ae
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  trans ∫ p in Icc (R - h) R ×ˢ Icc (0 : ℝ) 1, e (p.1 - (R - h), p.2)
  · apply integral_congr_ae
    filter_upwards [hrad] with p hp
    rw [fderiv_attachThinAnnulus_normalized_polar u v r hhR hp]
  · exact integral_rectangle_translate_fst e R h

end Normed

section InnerProduct

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem integral_annulus_energy_attachThinAnnulus_le
    (u v : ℂ → F) (r : F → F) {R h : ℝ} (hhR : h < R) {K : ℝ≥0}
    (hg : LipschitzWith K (attachThinAnnulus u v r R h)) :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc (R - h) R},
      (‖fderiv ℝ (attachThinAnnulus u v r R h) z 1‖ ^ 2 +
        ‖fderiv ℝ (attachThinAnnulus u v r R h) z Complex.I‖ ^ 2) / 2) ≤
      (2 * Real.pi) * max R (((2 * Real.pi) ^ 2 * (R - h))⁻¹) *
        ∫ p in Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) 1,
          (‖fderiv ℝ (r ∘ affineCylinderInterpolation h
              (fun t => v (circleMap 0 R (2 * Real.pi * t - Real.pi)))
              (fun t => u (circleMap 0 R (2 * Real.pi * t - Real.pi)))) p (1, 0)‖ ^ 2 +
            ‖fderiv ℝ (r ∘ affineCylinderInterpolation h
              (fun t => v (circleMap 0 R (2 * Real.pi * t - Real.pi)))
              (fun t => u (circleMap 0 R (2 * Real.pi * t - Real.pi)))) p (0, 1)‖ ^ 2) / 2 := by
  have hi := integral_annulus_fderiv_energy_le hg (R := R) (sub_pos.mpr hhR)
  rw [integral_normalized_polar_energy_attachThinAnnulus_eq u v r hhR] at hi
  exact hi

theorem integral_annulus_energy_attachThinAnnulus_le_of_lipschitz
    {u v : ℂ → F} {r : F → F} {R h : ℝ} {Ku Kv Kr : ℝ≥0}
    (hh : 0 < h) (hhR : h < R) (hu : LipschitzWith Ku u)
    (hv : LipschitzWith Kv v) (hr : LipschitzWith Kr r)
    (hru : ∀ z, ‖z‖ = R → r (u z) = u z)
    (hrv : ∀ z, ‖z‖ = R → r (v z) = v z) :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc (R - h) R},
      (‖fderiv ℝ (attachThinAnnulus u v r R h) z 1‖ ^ 2 +
        ‖fderiv ℝ (attachThinAnnulus u v r R h) z Complex.I‖ ^ 2) / 2) ≤
      (2 * Real.pi) * max R (((2 * Real.pi) ^ 2 * (R - h))⁻¹) *
        ∫ p in Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) 1,
          (‖fderiv ℝ (r ∘ affineCylinderInterpolation h
              (fun t => v (circleMap 0 R (2 * Real.pi * t - Real.pi)))
              (fun t => u (circleMap 0 R (2 * Real.pi * t - Real.pi)))) p (1, 0)‖ ^ 2 +
            ‖fderiv ℝ (r ∘ affineCylinderInterpolation h
              (fun t => v (circleMap 0 R (2 * Real.pi * t - Real.pi)))
              (fun t => u (circleMap 0 R (2 * Real.pi * t - Real.pi)))) p (0, 1)‖ ^ 2) / 2 := by
  obtain ⟨K, hK⟩ := attachThinAnnulus_lipschitz hh hhR hu hv hr hru hrv
  exact integral_annulus_energy_attachThinAnnulus_le u v r hhR hK

end InnerProduct

end DifferentialGeometry.Analysis

end

noncomputable section

open Set Metric MeasureTheory Filter
open DifferentialGeometry.Topology
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def quadraticPlaneEnergyDensity
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (f : ℂ → F) (z : ℂ) : ℝ :=
  (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
    A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2

private theorem quadraticPlaneEnergyDensity_congr
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) {f g : ℂ → F} {z : ℂ}
    (h : f =ᶠ[𝓝 z] g) :
    quadraticPlaneEnergyDensity A f z = quadraticPlaneEnergyDensity A g z := by
  unfold quadraticPlaneEnergyDensity
  rw [h.fderiv_eq, h.eq_of_nhds]

theorem attachThinAnnulus_eventuallyEq_inner
    (u v : ℂ → F) (r : F → F) (R h : ℝ) {z : ℂ} (hz : ‖z‖ < R - h) :
    attachThinAnnulus u v r R h =ᶠ[𝓝 z]
      (fun w => v ((R / (R - h)) • w)) := by
  have hnb : Metric.ball (0 : ℂ) (R - h) ∈ 𝓝 z :=
    isOpen_ball.mem_nhds (by simpa only [mem_ball, dist_zero_right] using hz)
  filter_upwards [hnb] with w hw
  exact attachThinAnnulus_inner u v r R h
    (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hw))

theorem attachThinAnnulus_eventuallyEq_outer
    (u v : ℂ → F) (r : F → F) {R h : ℝ} (hh : 0 < h)
    {z : ℂ} (hz : R < ‖z‖) : attachThinAnnulus u v r R h =ᶠ[𝓝 z] u := by
  have hnb : {w : ℂ | R < ‖w‖} ∈ 𝓝 z :=
    (continuous_norm.tendsto z) (isOpen_Ioi.mem_nhds hz)
  filter_upwards [hnb] with w hw
  exact attachThinAnnulus_outer u v r hh hw.le

theorem integral_quadratic_fderiv_attachThinAnnulus_inner
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (u v : ℂ → F) (r : F → F)
    {R h : ℝ} (hh : 0 < h) (hhR : h < R) :
    (∫ z in Metric.closedBall (0 : ℂ) (R - h),
      (A (attachThinAnnulus u v r R h z)
          (fderiv ℝ (attachThinAnnulus u v r R h) z 1)
          (fderiv ℝ (attachThinAnnulus u v r R h) z 1) +
        A (attachThinAnnulus u v r R h z)
          (fderiv ℝ (attachThinAnnulus u v r R h) z Complex.I)
          (fderiv ℝ (attachThinAnnulus u v r R h) z Complex.I)) / 2) =
      ∫ z in Metric.closedBall (0 : ℂ) R,
        (A (v z) (fderiv ℝ v z 1) (fderiv ℝ v z 1) +
          A (v z) (fderiv ℝ v z Complex.I) (fderiv ℝ v z Complex.I)) / 2 := by
  change (∫ z in Metric.closedBall (0 : ℂ) (R - h),
      quadraticPlaneEnergyDensity A (attachThinAnnulus u v r R h) z) =
    ∫ z in Metric.closedBall (0 : ℂ) R, quadraticPlaneEnergyDensity A v z
  trans ∫ z in Metric.closedBall (0 : ℂ) (R - h),
    quadraticPlaneEnergyDensity A (fun w => v ((R / (R - h)) • w)) z
  · apply integral_congr_ae
    filter_upwards [ae_mem_ball_of_measure_sphere_eq_zero
      (Measure.addHaar_sphere volume (0 : ℂ) (R - h))] with z hz
    apply quadraticPlaneEnergyDensity_congr
    exact attachThinAnnulus_eventuallyEq_inner u v r R h
      (by simpa only [mem_ball, dist_zero_right] using hz)
  · exact integral_quadratic_fderiv_comp_smul_closedBall A v
      (sub_pos.mpr hhR) (hh.trans hhR)

theorem integral_quadratic_fderiv_attachThinAnnulus_outer
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (u v : ℂ → F) (r : F → F)
    {R h : ℝ} (hh : 0 < h) (Q : ℝ) :
    (∫ z in Metric.closedBall (0 : ℂ) Q \ Metric.closedBall (0 : ℂ) R,
      (A (attachThinAnnulus u v r R h z)
          (fderiv ℝ (attachThinAnnulus u v r R h) z 1)
          (fderiv ℝ (attachThinAnnulus u v r R h) z 1) +
        A (attachThinAnnulus u v r R h z)
          (fderiv ℝ (attachThinAnnulus u v r R h) z Complex.I)
          (fderiv ℝ (attachThinAnnulus u v r R h) z Complex.I)) / 2) =
      ∫ z in Metric.closedBall (0 : ℂ) Q \ Metric.closedBall (0 : ℂ) R,
        (A (u z) (fderiv ℝ u z 1) (fderiv ℝ u z 1) +
          A (u z) (fderiv ℝ u z Complex.I) (fderiv ℝ u z Complex.I)) / 2 := by
  apply setIntegral_congr_fun (measurableSet_closedBall.diff measurableSet_closedBall)
  intro z hz
  apply quadraticPlaneEnergyDensity_congr
  exact attachThinAnnulus_eventuallyEq_outer u v r hh
    (lt_of_not_ge (by simpa only [mem_closedBall, dist_zero_right] using hz.2))

theorem integral_quadratic_fderiv_attachThinAnnulus_closedBall
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (u v : ℂ → F) (r : F → F)
    {R h Q : ℝ} (hh : 0 < h) (hhR : h < R) (hRQ : R ≤ Q)
    (hg : IntegrableOn (fun z =>
      (A (attachThinAnnulus u v r R h z)
          (fderiv ℝ (attachThinAnnulus u v r R h) z 1)
          (fderiv ℝ (attachThinAnnulus u v r R h) z 1) +
        A (attachThinAnnulus u v r R h z)
          (fderiv ℝ (attachThinAnnulus u v r R h) z Complex.I)
          (fderiv ℝ (attachThinAnnulus u v r R h) z Complex.I)) / 2)
      (Metric.closedBall (0 : ℂ) Q)) :
    let e : (ℂ → F) → ℂ → ℝ := fun f z =>
      (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
        A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2
    (∫ z in Metric.closedBall (0 : ℂ) Q, e (attachThinAnnulus u v r R h) z) =
      (∫ z in Metric.closedBall (0 : ℂ) R, e v z) +
        (∫ z in Metric.closedBall (0 : ℂ) R \ Metric.closedBall (0 : ℂ) (R - h),
          e (attachThinAnnulus u v r R h) z) +
        ∫ z in Metric.closedBall (0 : ℂ) Q \ Metric.closedBall (0 : ℂ) R, e u z := by
  let e : (ℂ → F) → ℂ → ℝ := quadraticPlaneEnergyDensity A
  let g := attachThinAnnulus u v r R h
  change (∫ z in Metric.closedBall (0 : ℂ) Q, e g z) =
    (∫ z in Metric.closedBall (0 : ℂ) R, e v z) +
      (∫ z in Metric.closedBall (0 : ℂ) R \ Metric.closedBall (0 : ℂ) (R - h), e g z) +
      ∫ z in Metric.closedBall (0 : ℂ) Q \ Metric.closedBall (0 : ℂ) R, e u z
  have hsubR : Metric.closedBall (0 : ℂ) R ⊆ Metric.closedBall (0 : ℂ) Q :=
    closedBall_subset_closedBall hRQ
  have hsuba : Metric.closedBall (0 : ℂ) (R - h) ⊆ Metric.closedBall (0 : ℂ) R :=
    closedBall_subset_closedBall (sub_le_self R hh.le)
  have hsplitR := setIntegral_sdiff measurableSet_closedBall hg hsubR
  have hsplita := setIntegral_sdiff measurableSet_closedBall (hg.mono_set hsubR) hsuba
  have hinner := integral_quadratic_fderiv_attachThinAnnulus_inner A u v r hh hhR
  have houter := integral_quadratic_fderiv_attachThinAnnulus_outer A u v r (R := R) hh Q
  change (∫ z in Metric.closedBall (0 : ℂ) Q \ Metric.closedBall (0 : ℂ) R, e g z) =
    (∫ z in Metric.closedBall (0 : ℂ) Q, e g z) -
      ∫ z in Metric.closedBall (0 : ℂ) R, e g z at hsplitR
  change (∫ z in Metric.closedBall (0 : ℂ) R \ Metric.closedBall (0 : ℂ) (R - h), e g z) =
    (∫ z in Metric.closedBall (0 : ℂ) R, e g z) -
      ∫ z in Metric.closedBall (0 : ℂ) (R - h), e g z at hsplita
  change (∫ z in Metric.closedBall (0 : ℂ) (R - h), e g z) =
    ∫ z in Metric.closedBall (0 : ℂ) R, e v z at hinner
  change (∫ z in Metric.closedBall (0 : ℂ) Q \ Metric.closedBall (0 : ℂ) R, e g z) =
    ∫ z in Metric.closedBall (0 : ℂ) Q \ Metric.closedBall (0 : ℂ) R, e u z at houter
  linarith

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Interpolation/AnnulusEnergy.lean ======
