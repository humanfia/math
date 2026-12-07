-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Integral/AverageDifference.lean, DifferentialGeometry/Analysis/Integration/Measure/BallIntersection.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Poincare/Convex.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/TruncatedCampanato.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.Average
import Submission.DG.Analysis.Calculus.AbsolutelyContinuous.Energy
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Submission.DG.External.DeGiorgi.UnitBallApproximation
import Submission.DG.External.DeGiorgi.Poincare
import Submission.DG.Analysis.Integration.L2Convergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/AverageDifference.lean ======
section


noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem norm_setAverage_sub_const_sq_le {s : Set X} {f : X → F}
    (hs : 0 < μ.real s) (hf : MemLp f 2 (μ.restrict s)) (m : F) :
    ‖(⨍ x in s, f x ∂μ) - m‖ ^ 2 ≤
      (μ.real s)⁻¹ * ∫ x in s, ‖f x - m‖ ^ 2 ∂μ := by
  have hsfinite : μ s ≠ ∞ := (ENNReal.toReal_pos_iff.mp hs).2.ne
  let : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hsfinite
  have hfm : MemLp (fun x => f x - m) 2 (μ.restrict s) := hf.sub (memLp_const m)
  have hfi : IntegrableOn f s μ := hf.integrable (by norm_num)
  have hsub : (∫ x in s, f x - m ∂μ) = (∫ x in s, f x ∂μ) - μ.real s • m := by
    rw [integral_sub hfi (integrable_const m), setIntegral_const]
  have heq : (⨍ x in s, f x ∂μ) - m =
      (μ.real s)⁻¹ • ∫ x in s, f x - m ∂μ := by
    rw [setAverage_eq, hsub, smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hnonneg : 0 ≤ ∫ x in s, ‖f x - m‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have hnorm : ‖∫ x in s, f x - m ∂μ‖ ^ 2 ≤ (∫ x in s, ‖f x - m‖ ∂μ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hnonneg).mpr (norm_integral_le_integral_norm _)
  have hcs : (∫ x in s, ‖f x - m‖ ∂μ) ^ 2 ≤
      μ.real s * ∫ x in s, ‖f x - m‖ ^ 2 ∂μ := by
    simpa only [Measure.real, Measure.restrict_apply_univ] using
      integral_sq_le_measure_mul_integral_sq hfm.norm
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le), mul_pow]
  calc
    _ ≤ ((μ.real s)⁻¹) ^ 2 *
        (μ.real s * ∫ x in s, ‖f x - m‖ ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_left (hnorm.trans hcs) (sq_nonneg _)
    _ = (μ.real s)⁻¹ * ∫ x in s, ‖f x - m‖ ^ 2 ∂μ := by field_simp

theorem norm_setAverage_sub_setAverage_sq_le {s t : Set X} {f : X → F}
    (hst : s ⊆ t) (hs : 0 < μ.real s) (ht : μ t ≠ ∞)
    (hf : MemLp f 2 (μ.restrict t)) :
    ‖(⨍ x in s, f x ∂μ) - (⨍ x in t, f x ∂μ)‖ ^ 2 ≤
      (μ.real s)⁻¹ * ∫ x in t, ‖f x - ⨍ y in t, f y ∂μ‖ ^ 2 ∂μ := by
  let : IsFiniteMeasure (μ.restrict t) := isFiniteMeasure_restrict.mpr ht
  have hfs : MemLp f 2 (μ.restrict s) := hf.mono_measure (Measure.restrict_mono_set μ hst)
  have hosc : IntegrableOn (fun x => ‖f x - ⨍ y in t, f y ∂μ‖ ^ 2) t μ :=
    (hf.sub (memLp_const _)).norm.integrable_sq
  apply (norm_setAverage_sub_const_sq_le hs hfs (⨍ y in t, f y ∂μ)).trans
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hs.le)
  exact setIntegral_mono_set hosc (Filter.Eventually.of_forall fun x => sq_nonneg _)
    (Filter.Eventually.of_forall hst)

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/AverageDifference.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/BallIntersection.lean ======
section


noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ball_subset_ball_inter_ball_of_mem_closedBall
    {c x : E} {R r : ℝ} (hR : 0 < R) (hx : x ∈ closedBall c R)
    (hr : 0 < r) (hrR : r ≤ 2 * R) :
    ball (c + (1 - r / (2 * R)) • (x - c)) (r / 2) ⊆ ball c R ∩ ball x r := by
  let t := r / (2 * R)
  have ht : 0 ≤ t := div_nonneg hr.le (by positivity)
  have ht1 : t ≤ 1 := (div_le_one (by positivity : 0 < 2 * R)).mpr hrR
  have htR : t * R = r / 2 := by dsimp only [t]; field_simp
  have hxc : ‖x - c‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hx
  have hcenter : dist (c + (1 - t) • (x - c)) c ≤ R - r / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht1)]
    calc
      (1 - t) * ‖x - c‖ ≤ (1 - t) * R :=
        mul_le_mul_of_nonneg_left hxc (sub_nonneg.mpr ht1)
      _ = R - r / 2 := by rw [sub_mul, one_mul, htR]
  have hcenterx : dist (c + (1 - t) • (x - c)) x ≤ r / 2 := by
    have heq : c + (1 - t) • (x - c) - x = -t • (x - c) := by module
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left hxc ht).trans_eq htR
  intro y hy
  change dist y (c + (1 - t) • (x - c)) < r / 2 at hy
  constructor
  · change dist y c < R
    exact (dist_triangle y _ c).trans_lt (by linarith)
  · change dist y x < r
    exact (dist_triangle y _ x).trans_lt (by linarith)

theorem ball_inter_ball_geometry
    {c x : E} {R r : ℝ} (hr : 0 ≤ r) :
    IsOpen (ball c R ∩ ball x r) ∧ Convex ℝ (ball c R ∩ ball x r) ∧
      diam (ball c R ∩ ball x r) ≤ 2 * r := by
  refine ⟨isOpen_ball.inter isOpen_ball, (convex_ball c R).inter (convex_ball x r), ?_⟩
  exact diam_le_of_subset_closedBall hr (inter_subset_right.trans ball_subset_closedBall)

theorem addHaar_real_ball_inter_ball_lower_bound
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {c x : E} {R r : ℝ} (hR : 0 < R) (hx : x ∈ closedBall c R)
    (hr : 0 < r) (hrR : r ≤ 2 * R) :
    (r / 2) ^ Module.finrank ℝ E * μ.real (ball (0 : E) 1) ≤
      μ.real (ball c R ∩ ball x r) := by
  have hsub := ball_subset_ball_inter_ball_of_mem_closedBall hR hx hr hrR
  have hfinite : μ (ball c R ∩ ball x r) ≠ ∞ :=
    (measure_mono inter_subset_left).trans_lt measure_ball_lt_top |>.ne
  have h := measureReal_mono (μ := μ) hsub hfinite
  rw [Measure.real, Measure.addHaar_ball_of_pos μ _ (half_pos hr), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (half_pos hr).le _)] at h
  exact h

theorem volume_real_ball_inter_ball_fin_two_lower_bound
    {c x : EuclideanSpace ℝ (Fin 2)} {R r : ℝ} (hR : 0 < R)
    (hx : x ∈ closedBall c R) (hr : 0 < r) (hrR : r ≤ 2 * R) :
    Real.pi * r ^ 2 / 4 ≤ volume.real (ball c R ∩ ball x r) := by
  have h := addHaar_real_ball_inter_ball_lower_bound volume hR hx hr hrR
  have hunit : volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    simp [Measure.real, EuclideanSpace.volume_ball_fin_two, Real.pi_pos.le]
  rw [finrank_euclideanSpace_fin, hunit] at h
  convert h using 1
  ring

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/BallIntersection.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Poincare/Convex.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology Pointwise

namespace DifferentialGeometry.Analysis.Sobolev

private theorem integrable_prod_restrict_of_continuous
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [ProperSpace X] [ProperSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    {s : Set X} {t : Set Y} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hbs : Bornology.IsBounded s) (hbt : Bornology.IsBounded t)
    {f : X × Y → ℝ} (hf : Continuous f) :
    Integrable f ((μ.restrict s).prod (ν.restrict t)) := by
  rw [Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_of_subset_isCompact
    (hbs.isCompact_closure.prod hbt.isCompact_closure) (hs.prod ht)
    (prod_mono subset_closure subset_closure) (hbs.prod hbt).measure_lt_top.ne

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem integral_affine_le_of_convex
    {Ω : Set E} (hΩ : MeasurableSet Ω) (hbΩ : Bornology.IsBounded Ω)
    (hcΩ : Convex ℝ Ω) (h : E → ℝ) (hh : Continuous h) (hpos : ∀ z ∈ Ω, 0 ≤ h z)
    {x : E} (hx : x ∈ Ω) {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    (∫ y in Ω, h ((1 - t) • x + t • y)) ≤ (2 : ℝ) ^ d * ∫ y in Ω, h y := by
  have ht0 : 0 < t := by linarith [ht.1]
  let S : Set E := (fun y => (1 - t) • x + t • y) '' Ω
  have hS : S ⊆ Ω := by
    rintro z ⟨y, hy, rfl⟩
    exact hcΩ hx hy (sub_nonneg.mpr ht.2) ht0.le (by ring)
  have hi : IntegrableOn h Ω volume := hh.continuousOn.integrableOn_of_subset_isCompact
    hbΩ.isCompact_closure hΩ subset_closure hbΩ.measure_lt_top.ne
  have heq : (∫ y in Ω, h ((1 - t) • x + t • y)) =
      (t ^ d)⁻¹ * ∫ z in S, h z := by
    rw [Measure.setIntegral_comp_smul_of_pos volume (fun y => h ((1 - t) • x + y)) Ω ht0]
    rw [finrank_euclideanSpace_fin, smul_eq_mul]
    congr 1
    have himage : S = ((1 - t) • x + ·) '' (t • Ω) := by
      ext z
      simp only [S, mem_image, mem_smul_set]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨t • y, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, rfl⟩
    rw [himage]
    exact ((measurePreserving_add_left volume ((1 - t) • x)).setIntegral_image_emb
      (MeasurableEquiv.addLeft ((1 - t) • x)).measurableEmbedding h (t • Ω)).symm
  have hsmall : (∫ z in S, h z) ≤ ∫ z in Ω, h z :=
    setIntegral_mono_set hi ((ae_restrict_iff' hΩ).mpr (Eventually.of_forall hpos)) hS.eventuallySubset
  have hpow : (t ^ d)⁻¹ ≤ (2 : ℝ) ^ d := by
    rw [← inv_pow]
    apply pow_le_pow_left₀ (inv_nonneg.mpr ht0.le)
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) ht.1
    norm_num only [one_div, inv_div, inv_one, div_one] at h
    exact h
  rw [heq]
  exact (mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr (pow_nonneg ht0.le d))).trans
    (mul_le_mul_of_nonneg_right hpow
      (setIntegral_nonneg_of_ae_restrict ((ae_restrict_iff' hΩ).mpr (Eventually.of_forall hpos))))

private theorem integral_pair_lineMap_le_of_convex
    {Ω : Set E} (hΩ : MeasurableSet Ω) (hbΩ : Bornology.IsBounded Ω)
    (hcΩ : Convex ℝ Ω) (h : E → ℝ) (hh : Continuous h) (hpos : ∀ z ∈ Ω, 0 ≤ h z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ x in Ω, ∫ y in Ω, h (AffineMap.lineMap x y t)) ≤
      (2 : ℝ) ^ d * volume.real Ω * ∫ z in Ω, h z := by
  let ν := volume.restrict Ω
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hbΩ.measure_lt_top.ne
  have hcont : Continuous (fun z : E × E => h (AffineMap.lineMap z.1 z.2 t)) := by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hi : Integrable (fun z : E × E => h (AffineMap.lineMap z.1 z.2 t)) (ν.prod ν) :=
    integrable_prod_restrict_of_continuous hΩ hΩ hbΩ hbΩ hcont
  have hbound (q : ℝ) (hq : q ∈ Icc (1 / 2 : ℝ) 1) :
      (∫ x in Ω, ∫ y in Ω, h (AffineMap.lineMap x y q)) ≤
        (2 : ℝ) ^ d * volume.real Ω * ∫ z in Ω, h z := by
    have hic : Continuous (fun z : E × E => h (AffineMap.lineMap z.1 z.2 q)) := by
      simp only [AffineMap.lineMap_apply_module]
      fun_prop
    have hii : Integrable (fun z : E × E => h (AffineMap.lineMap z.1 z.2 q)) (ν.prod ν) :=
      integrable_prod_restrict_of_continuous hΩ hΩ hbΩ hbΩ hic
    calc
      _ ≤ ∫ _ in Ω, (2 : ℝ) ^ d * ∫ z in Ω, h z := by
        apply setIntegral_mono_on hii.integral_prod_left (integrable_const _) hΩ
        intro x hx
        simpa only [AffineMap.lineMap_apply_module] using
          integral_affine_le_of_convex hΩ hbΩ hcΩ h hh hpos hx hq
      _ = _ := by rw [setIntegral_const, smul_eq_mul]; ring
  by_cases hhalf : (1 / 2 : ℝ) ≤ t
  · exact hbound t ⟨hhalf, ht.2⟩
  · have hq : 1 - t ∈ Icc (1 / 2 : ℝ) 1 := by constructor <;> linarith [ht.1]
    have heq : (∫ x in Ω, ∫ y in Ω, h (AffineMap.lineMap x y t)) =
        ∫ x in Ω, ∫ y in Ω, h (AffineMap.lineMap x y (1 - t)) := by
      rw [integral_integral_swap hi]
      congr 1
      funext x
      congr 1
      funext y
      congr 1
      simp only [AffineMap.lineMap_apply_module, sub_sub_cancel]
      exact add_comm _ _
    rw [heq]
    exact hbound (1 - t) hq

private theorem norm_sub_sq_le_integral_lineMap_fderiv
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (x y : E) :
    ‖u x - u y‖ ^ 2 ≤ ‖x - y‖ ^ 2 *
      ∫ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (AffineMap.lineMap x y t)‖ ^ 2 := by
  let v : ℝ → ℝ := u ∘ AffineMap.lineMap x y
  have hv (t : ℝ) : HasDerivAt v
      (fderiv ℝ u (AffineMap.lineMap x y t) (y - x)) t :=
    hu.differentiable (by norm_num) |>.differentiableAt.hasFDerivAt.comp_hasDerivAt t
      AffineMap.hasDerivAt_lineMap
  have hline : Continuous (fun t : ℝ => AffineMap.lineMap x y t) := by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hcont : Continuous (fun t => fderiv ℝ u (AffineMap.lineMap x y t) (y - x)) :=
    ((hu.continuous_fderiv (by norm_num)).comp hline).clm_apply continuous_const
  have heq : (∫ t in Icc (0 : ℝ) 1,
      fderiv ℝ u (AffineMap.lineMap x y t) (y - x)) = u y - u x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simpa only [v, Function.comp_apply, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hv t)
        (hcont.intervalIntegrable 0 1)
  have hm : MemLp (fun t => fderiv ℝ u (AffineMap.lineMap x y t) (y - x)) 2
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    obtain ⟨R, hR⟩ := (isCompact_Icc.image hcont).isBounded.exists_norm_le
    apply MemLp.of_bound hcont.aestronglyMeasurable R
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hR _ (mem_image_of_mem _ ht)
  have hcs := integral_sq_le_measure_mul_integral_sq hm
  rw [heq] at hcs
  have hmeasure : (volume.restrict (Icc (0 : ℝ) 1)).real univ = 1 := by
    simp [Measure.real]
  rw [hmeasure, one_mul] at hcs
  have hi : IntegrableOn (fun t => ‖fderiv ℝ u (AffineMap.lineMap x y t)‖ ^ 2)
      (Icc (0 : ℝ) 1) := by
    apply Continuous.integrableOn_Icc
    exact (((hu.continuous_fderiv (by norm_num)).comp hline).norm).pow 2
  calc
    _ = (u y - u x) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]; ring
    _ ≤ ∫ t in Icc (0 : ℝ) 1, (fderiv ℝ u (AffineMap.lineMap x y t) (y - x)) ^ 2 := hcs
    _ ≤ ∫ t in Icc (0 : ℝ) 1, ‖x - y‖ ^ 2 * ‖fderiv ℝ u (AffineMap.lineMap x y t)‖ ^ 2 := by
      apply integral_mono_ae hm.integrable_sq (hi.const_mul _)
      apply Eventually.of_forall
      intro t
      have h := (fderiv ℝ u (AffineMap.lineMap x y t)).le_opNorm (y - x)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
      simpa only [Real.norm_eq_abs, sq_abs, mul_pow, norm_sub_rev y x, mul_comm] using hsq
    _ = _ := integral_const_mul _ _

theorem integral_integral_norm_sub_sq_le_of_convex
    {Ω : Set E} (hΩ : MeasurableSet Ω) (hbΩ : Bornology.IsBounded Ω)
    (hcΩ : Convex ℝ Ω) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    {D : ℝ} (hdiam : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D) :
    (∫ x in Ω, ∫ y in Ω, ‖u x - u y‖ ^ 2) ≤
      (2 : ℝ) ^ d * D ^ 2 * volume.real Ω * ∫ z in Ω, ‖fderiv ℝ u z‖ ^ 2 := by
  let ν := volume.restrict Ω
  let τm := volume.restrict (Icc (0 : ℝ) 1)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hbΩ.measure_lt_top.ne
  let h (z : E) := ‖fderiv ℝ u z‖ ^ 2
  have hh : Continuous h := (hu.continuous_fderiv (by norm_num)).norm.pow 2
  let H (z : ℝ × (E × E)) := h (AffineMap.lineMap z.2.1 z.2.2 z.1)
  have hHc : Continuous H := by
    dsimp only [H]
    apply hh.comp
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hHi : Integrable H (τm.prod (ν.prod ν)) := by
    rw [show ν.prod ν = (volume.prod volume).restrict (Ω ×ˢ Ω) from Measure.prod_restrict Ω Ω]
    exact integrable_prod_restrict_of_continuous measurableSet_Icc (hΩ.prod hΩ)
      isCompact_Icc.isBounded (hbΩ.prod hbΩ) hHc
  have hPi : Integrable (fun z : E × E => ‖u z.1 - u z.2‖ ^ 2) (ν.prod ν) :=
    integrable_prod_restrict_of_continuous hΩ hΩ hbΩ hbΩ (by fun_prop)
  have hswap : (∫ z : E × E, ∫ t, H (t, z) ∂τm ∂ν.prod ν) =
      ∫ t, ∫ z : E × E, H (t, z) ∂ν.prod ν ∂τm :=
    (integral_integral_swap hHi).symm
  have hinner (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (∫ z : E × E, H (t, z) ∂ν.prod ν) ≤
        (2 : ℝ) ^ d * volume.real Ω * ∫ z in Ω, h z := by
    have hit : Integrable (fun z : E × E => H (t, z)) (ν.prod ν) :=
      integrable_prod_restrict_of_continuous hΩ hΩ hbΩ hbΩ (hHc.comp (by fun_prop))
    rw [integral_prod _ hit]
    exact integral_pair_lineMap_le_of_convex hΩ hbΩ hcΩ h hh (fun z _ => sq_nonneg _) ht
  calc
    _ = ∫ z : E × E, ‖u z.1 - u z.2‖ ^ 2 ∂ν.prod ν := (integral_prod _ hPi).symm
    _ ≤ ∫ z : E × E, D ^ 2 * ∫ t, H (t, z) ∂τm ∂ν.prod ν := by
      apply integral_mono_ae hPi (hHi.integral_prod_right.const_mul _)
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (hΩ.prod hΩ)] with z hz
      exact (norm_sub_sq_le_integral_lineMap_fderiv hu z.1 z.2).trans
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hdiam z.1 hz.1 z.2 hz.2) 2)
          (integral_nonneg fun t => sq_nonneg _))
    _ = D ^ 2 * ∫ t, ∫ z : E × E, H (t, z) ∂ν.prod ν ∂τm := by
      rw [integral_const_mul, hswap]
    _ ≤ D ^ 2 * ∫ _t : ℝ, ((2 : ℝ) ^ d * volume.real Ω * ∫ z in Ω, h z) ∂τm := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg D)
      apply integral_mono_ae hHi.integral_prod_left (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hinner t ht
    _ = _ := by
      have hm : τm.real univ = 1 := by simp [τm, Measure.real]
      rw [integral_const, hm, one_smul]
      dsimp only [h]
      ring

theorem integral_norm_sub_average_sq_le_of_convex
    {Ω : Set E} (hΩ : MeasurableSet Ω) (hbΩ : Bornology.IsBounded Ω)
    (hcΩ : Convex ℝ Ω) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    {D : ℝ} (hdiam : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D) :
    (∫ x in Ω, ‖u x - ⨍ y in Ω, u y‖ ^ 2) ≤
      (2 : ℝ) ^ d * D ^ 2 * ∫ z in Ω, ‖fderiv ℝ u z‖ ^ 2 := by
  by_cases hzero : volume Ω = 0
  · simp only [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure, mul_zero, le_refl]
  let ν := volume.restrict Ω
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hbΩ.measure_lt_top.ne
  let m := volume.real Ω
  have hm : 0 < m := ENNReal.toReal_pos hzero hbΩ.measure_lt_top.ne
  have hmeasure : ν.real univ = m := by simp [ν, m, Measure.real]
  let av := ⨍ y in Ω, u y
  have hum : MemLp u 2 ν := by
    obtain ⟨R, hR⟩ := (hbΩ.isCompact_closure.image hu.continuous).isBounded.exists_norm_le
    apply MemLp.of_bound hu.continuous.aestronglyMeasurable R
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact hR _ (mem_image_of_mem u (subset_closure hx))
  have hui : Integrable u ν := hum.integrable (by norm_num)
  have hav : m * av = ∫ y, u y ∂ν := by
    have h := measure_smul_average (μ := ν) u
    simpa only [hmeasure, smul_eq_mul] using h
  have hpoint (x : E) : m * ‖u x - av‖ ^ 2 ≤ ∫ y, ‖u x - u y‖ ^ 2 ∂ν := by
    have hd : MemLp (fun y => u x - u y) 2 ν := (memLp_const (u x)).sub hum
    have hcs := integral_sq_le_measure_mul_integral_sq hd
    have heq : (∫ y, u x - u y ∂ν) = m * (u x - av) := by
      rw [integral_sub (integrable_const _) hui, integral_const, hmeasure, smul_eq_mul, ← hav]
      ring
    rw [heq, hmeasure] at hcs
    simp only [Real.norm_eq_abs, sq_abs]
    apply (mul_le_mul_iff_right₀ hm).mp
    simpa only [mul_pow, pow_two, mul_assoc, mul_left_comm] using hcs
  have hvi : Integrable (fun x => ‖u x - av‖ ^ 2) ν := by
    have hv := (hum.sub (memLp_const av)).norm.integrable_sq
    exact hv
  have hPi : Integrable (fun z : E × E => ‖u z.1 - u z.2‖ ^ 2) (ν.prod ν) :=
    integrable_prod_restrict_of_continuous hΩ hΩ hbΩ hbΩ (by fun_prop)
  have hmean : m * (∫ x, ‖u x - av‖ ^ 2 ∂ν) ≤
      ∫ x, ∫ y, ‖u x - u y‖ ^ 2 ∂ν ∂ν := by
    rw [← integral_const_mul]
    exact integral_mono_ae (hvi.const_mul m) hPi.integral_prod_left (Eventually.of_forall hpoint)
  have hp := integral_integral_norm_sub_sq_le_of_convex hΩ hbΩ hcΩ hu hdiam
  have hprod : m * (∫ x, ‖u x - av‖ ^ 2 ∂ν) ≤
      m * ((2 : ℝ) ^ d * D ^ 2 * ∫ z in Ω, ‖fderiv ℝ u z‖ ^ 2) := by
    apply (hmean.trans hp).trans_eq
    dsimp only [m]
    ring
  exact (mul_le_mul_iff_right₀ hm).mp hprod

theorem integral_norm_sub_average_sq_le_diam_of_convex
    {Ω : Set E} (hΩ : MeasurableSet Ω) (hbΩ : Bornology.IsBounded Ω)
    (hcΩ : Convex ℝ Ω) {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    (∫ x in Ω, ‖u x - ⨍ y in Ω, u y‖ ^ 2) ≤
      (2 : ℝ) ^ d * Metric.diam Ω ^ 2 * ∫ z in Ω, ‖fderiv ℝ u z‖ ^ 2 := by
  apply integral_norm_sub_average_sq_le_of_convex hΩ hbΩ hcΩ hu
  intro x hx y hy
  simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hbΩ hx hy

end DifferentialGeometry.Analysis.Sobolev

end

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

private theorem integral_sub_average_sq_eq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, (f x - ⨍ y, f y ∂μ) ^ 2 ∂μ) =
      (∫ x, f x ^ 2 ∂μ) - μ.real univ * (⨍ y, f y ∂μ) ^ 2 := by
  let m := ⨍ y, f y ∂μ
  have hfm : Integrable f μ := hf.integrable (by norm_num)
  have hav : μ.real univ * m = ∫ x, f x ∂μ := by
    simpa only [m, smul_eq_mul] using measure_smul_average (μ := μ) f
  have heq (x : X) : (f x - m) ^ 2 = f x ^ 2 - 2 * m * f x + m ^ 2 := by ring
  change (∫ x, (f x - m) ^ 2 ∂μ) = (∫ x, f x ^ 2 ∂μ) - μ.real univ * m ^ 2
  simp_rw [heq]
  have hsub : Integrable (fun x => f x ^ 2 - 2 * m * f x) μ := by
    simpa only [Pi.sub_def] using hf.integrable_sq.sub (hfm.const_mul (2 * m))
  rw [integral_add hsub (integrable_const _),
    integral_sub hf.integrable_sq (hfm.const_mul (2 * m)), integral_const_mul, integral_const,
    smul_eq_mul, ← hav]
  ring

private theorem tendsto_integral_sub_average_sq_of_tendsto_eLpNorm
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℕ → X → ℝ} {u : X → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hu : MemLp u 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - u x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (f n x - ⨍ y, f n y ∂μ) ^ 2 ∂μ) atTop
      (𝓝 (∫ x, (u x - ⨍ y, u y ∂μ) ^ 2 ∂μ)) := by
  have hint : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
    simpa only [mul_one] using
      DifferentialGeometry.Analysis.Integration.tendsto_integral_mul_of_eLpNorm_two
        hf hu (memLp_const (1 : ℝ)) hlim
  have hav : Tendsto (fun n => ⨍ x, f n x ∂μ) atTop (𝓝 (⨍ x, u x ∂μ)) := by
    simpa only [average_eq, smul_eq_mul] using hint.const_mul (μ.real univ)⁻¹
  have hsq :=
    DifferentialGeometry.Analysis.Integration.tendsto_integral_sq_of_eLpNorm_two hf hu hlim
  simp_rw [integral_sub_average_sq_eq (hf _), integral_sub_average_sq_eq hu]
  exact hsq.sub ((hav.pow 2).const_mul (μ.real univ))

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem integral_sub_average_sq_le_of_convex_subset_unitBall_posdim
    [NeZero d] {S : Set E} (hS : MeasurableSet S) (hconv : Convex ℝ S)
    (hsub : S ⊆ Metric.ball (0 : E) 1) {u : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    {D : ℝ} (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D) :
    (∫ x in S, (u x - ⨍ y in S, u y) ^ 2) ≤
      (2 : ℝ) ^ d * D ^ 2 * ∫ x in S, ‖hu.weakGrad x‖ ^ 2 := by
  let μ := volume.restrict S
  have hSb : Bornology.IsBounded S := Metric.isBounded_ball.subset hsub
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hSb.measure_lt_top.ne
  obtain ⟨φ, hφ, hφc, hval, hder⟩ := DeGiorgi.exists_smooth_W12_approx_on_unitBall hu
  have hum : MemLp u 2 μ := hu.memLp.mono_measure (Measure.restrict_mono_set volume hsub)
  have hφm (n : ℕ) : MemLp (φ n) 2 μ :=
    ((hφ n).continuous.memLp_of_hasCompactSupport (hφc n)).restrict S
  have hvalS : Tendsto (fun n => eLpNorm (fun x => φ n x - u x) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hval
      (fun _ => zero_le) (fun n => eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hsub))
  have hvar := tendsto_integral_sub_average_sq_of_tendsto_eLpNorm hφm hum hvalS
  have hdm (n : ℕ) (i : Fin d) : MemLp (fun x => fderiv ℝ (φ n) x
      (EuclideanSpace.single i 1)) 2 μ :=
    ((((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hφc n).fderiv_apply ℝ (EuclideanSpace.single i 1))).restrict S
  have hgm (i : Fin d) : MemLp (fun x => hu.weakGrad x i) 2 μ :=
    (hu.weakGrad_component_memLp i).mono_measure (Measure.restrict_mono_set volume hsub)
  have hderS (i : Fin d) : Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (φ n) x (EuclideanSpace.single i 1) - hu.weakGrad x i) 2 μ)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hder i)
      (fun _ => zero_le) (fun n => eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hsub))
  have hgrad : Tendsto (fun n => ∫ x in S, ‖fderiv ℝ (φ n) x‖ ^ 2) atTop
      (𝓝 (∫ x in S, ‖hu.weakGrad x‖ ^ 2)) := by
    have hn (n : ℕ) : (∫ x in S, ‖fderiv ℝ (φ n) x‖ ^ 2) =
        ∑ i : Fin d, ∫ x in S, (fderiv ℝ (φ n) x (EuclideanSpace.single i 1)) ^ 2 := by
      simp only [DeGiorgi.norm_fderiv_eq_smoothGradNorm, DeGiorgi.smoothGradNorm,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      exact integral_finsetSum _ fun i _ => (hdm n i).integrable_sq
    have hg : (∫ x in S, ‖hu.weakGrad x‖ ^ 2) =
        ∑ i : Fin d, ∫ x in S, (hu.weakGrad x i) ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      exact integral_finsetSum _ fun i _ => (hgm i).integrable_sq
    simp_rw [hn, hg]
    exact tendsto_finsetSum Finset.univ fun i _ =>
      DifferentialGeometry.Analysis.Integration.tendsto_integral_sq_of_eLpNorm_two
        (fun n => hdm n i) (hgm i) (hderS i)
  apply le_of_tendsto_of_tendsto hvar (hgrad.const_mul ((2 : ℝ) ^ d * D ^ 2))
  apply Eventually.of_forall
  intro n
  simpa only [Real.norm_eq_abs, sq_abs] using
    DifferentialGeometry.Analysis.Sobolev.integral_norm_sub_average_sq_le_of_convex
      hS hSb hconv ((hφ n).of_le (by simp)) hdiam

theorem integral_sub_average_sq_le_of_convex_subset_unitBall
    {S : Set E} (hS : MeasurableSet S) (hconv : Convex ℝ S)
    (hsub : S ⊆ Metric.ball (0 : E) 1) {u : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    {D : ℝ} (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D) :
    (∫ x in S, (u x - ⨍ y in S, u y) ^ 2) ≤
      (2 : ℝ) ^ d * D ^ 2 * ∫ x in S, ‖hu.weakGrad x‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have heq : u = fun _ => u 0 := funext fun x => congrArg u (Subsingleton.elim x 0)
    have huc : ContDiff ℝ 1 u := by rw [heq]; exact contDiff_const
    have h := DifferentialGeometry.Analysis.Sobolev.integral_norm_sub_average_sq_le_of_convex
      hS (Metric.isBounded_ball.subset hsub) hconv huc hdiam
    have hd0 (x : EuclideanSpace ℝ (Fin 0)) : fderiv ℝ u x = 0 := by
      rw [heq]
      exact fderiv_const_apply _
    simp only [hd0, ContinuousLinearMap.opNorm_zero, zero_pow (by decide : 2 ≠ 0),
      integral_zero, mul_zero, Real.norm_eq_abs, sq_abs] at h
    exact h.trans (by positivity)
  · let _ : NeZero d := ⟨hd.ne'⟩
    exact integral_sub_average_sq_le_of_convex_subset_unitBall_posdim hS hconv hsub hu hdiam

theorem integral_norm_sub_average_sq_le_of_convex_subset_unitBall
    {ι : Type*} [Fintype ι] {S : Set E} (hS : MeasurableSet S) (hconv : Convex ℝ S)
    (hsub : S ⊆ Metric.ball (0 : E) 1) {u : E → EuclideanSpace ℝ ι}
    (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) (Metric.ball (0 : E) 1))
    {D : ℝ} (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D) :
    (∫ x in S, ‖u x - ⨍ y in S, u y‖ ^ 2) ≤
      (2 : ℝ) ^ d * D ^ 2 * ∑ i, ∫ x in S, ‖(hu i).weakGrad x‖ ^ 2 := by
  classical
  let μ := volume.restrict S
  have hSb : Bornology.IsBounded S := Metric.isBounded_ball.subset hsub
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hSb.measure_lt_top.ne
  have hm (i : ι) : MemLp (fun x => u x i) 2 μ :=
    (hu i).memLp.mono_measure (Measure.restrict_mono_set volume hsub)
  have hum : MemLp u 2 μ := MemLp.of_eval_piLp hm
  have hui : Integrable u μ := hum.integrable (by norm_num)
  have hav (i : ι) : (⨍ y in S, u y) i = ⨍ y in S, u y i := by
    rw [setAverage_eq, setAverage_eq]
    change (volume.real S)⁻¹ * (∫ y in S, u y) i = _
    have he := (EuclideanSpace.proj i).integral_comp_comm hui
    change (∫ y in S, u y i) = (∫ y in S, u y) i at he
    rw [he, smul_eq_mul]
  have hi (i : ι) : Integrable (fun x => (u x i - ⨍ y in S, u y i) ^ 2) μ :=
    ((hm i).sub (memLp_const _)).integrable_sq
  have heq : (∫ x in S, ‖u x - ⨍ y in S, u y‖ ^ 2) =
      ∑ i, ∫ x in S, (u x i - ⨍ y in S, u y i) ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, hav, Real.norm_eq_abs, sq_abs]
    exact integral_finsetSum _ fun i _ => hi i
  rw [heq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    integral_sub_average_sq_le_of_convex_subset_unitBall hS hconv hsub (hu i) hdiam

theorem integral_norm_sub_average_sq_inter_ball_le_weakGrad
    {ι : Type*} [Fintype ι] {u : E → EuclideanSpace ℝ ι}
    (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) (Metric.ball (0 : E) 1))
    (x₀ : E) (r : ℝ) :
    (∫ x in Metric.ball (0 : E) 1 ∩ Metric.ball x₀ r,
      ‖u x - ⨍ y in Metric.ball (0 : E) 1 ∩ Metric.ball x₀ r, u y‖ ^ 2) ≤
      (2 : ℝ) ^ (d + 2) * r ^ 2 *
        ∑ i, ∫ x in Metric.ball (0 : E) 1 ∩ Metric.ball x₀ r, ‖(hu i).weakGrad x‖ ^ 2 := by
  have h := integral_norm_sub_average_sq_le_of_convex_subset_unitBall
    (Metric.isOpen_ball.measurableSet.inter Metric.isOpen_ball.measurableSet)
    ((convex_ball (0 : E) 1).inter (convex_ball x₀ r)) inter_subset_left hu
    (D := 2 * r) (fun x hx y hy => by
      have hx' : dist x x₀ < r := hx.2
      have hy' : dist y x₀ < r := hy.2
      simpa only [dist_eq_norm] using (dist_triangle_right x y x₀).trans
        (show dist x x₀ + dist y x₀ ≤ 2 * r from by linarith [hx', hy']))
  have hc : (2 : ℝ) ^ d * (2 * r) ^ 2 = (2 : ℝ) ^ (d + 2) * r ^ 2 := by
    rw [pow_add, mul_pow]
    ring
  simpa only [hc] using h

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Poincare/Convex.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/TruncatedCampanato.lean ======
section


noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0 : E) 1

private theorem truncated_ball_measure_pos
    {x : E} (hx : x ∈ closedBall (0 : E) 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    0 < volume.real (D ∩ ball x r) := by
  have h := volume_real_ball_inter_ball_fin_two_lower_bound (by norm_num : (0 : ℝ) < 1)
    hx hr (by linarith)
  exact (by positivity : (0 : ℝ) < Real.pi * r ^ 2 / 4).trans_le h

theorem tendsto_setAverage_truncated_ball_of_continuousAt
    {v : E → F} (hvm : MemLp v 2 (volume.restrict D))
    {x : E} (hx : x ∈ D) (hv : ContinuousAt v x)
    (rn : ℕ → ℝ) (hrn : ∀ n, 0 < rn n) (hrn1 : ∀ n, rn n ≤ 1)
    (hrlim : Tendsto rn atTop (𝓝 0)) :
    Tendsto (fun n => ⨍ y in D ∩ ball x (rn n), v y) atTop (𝓝 (v x)) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hiD : IntegrableOn v D := hvm.integrable (by norm_num)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδv⟩ := (Metric.continuousAt_iff.1 hv) (ε / 2) (half_pos hε)
  filter_upwards [(tendsto_order.1 hrlim).2 δ hδ] with n hn
  let S := D ∩ ball x (rn n)
  have hS : MeasurableSet S := measurableSet_ball.inter measurableSet_ball
  have hfinite : volume S < ∞ := (measure_mono inter_subset_left).trans_lt measure_ball_lt_top
  have hpos : 0 < volume.real S :=
    truncated_ball_measure_pos (ball_subset_closedBall hx) (hrn n) (hrn1 n)
  have hi : IntegrableOn v S := hiD.mono_set inter_subset_left
  have heq : (⨍ y in S, v y) - v x =
      (volume.real S)⁻¹ • ∫ y in S, v y - v x := by
    rw [setAverage_eq, integral_sub hi (integrableOn_const hfinite.ne),
      setIntegral_const, smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  have hb : ‖∫ y in S, v y - v x‖ ≤ (ε / 2) * volume.real S := by
    apply norm_setIntegral_le_of_norm_le_const_ae hfinite
    filter_upwards [ae_restrict_mem hS] with y hy
    have hdist : dist (v y) (v x) < ε / 2 := hδv (hy.2.trans hn)
    simpa only [dist_eq_norm] using hdist.le
  rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  calc
    _ ≤ (volume.real S)⁻¹ * ((ε / 2) * volume.real S) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hpos.le)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

private theorem norm_setAverage_truncated_half_sub_le
    {v : E → F} (hvm : MemLp v 2 (volume.restrict D))
    {x : E} (hx : x ∈ closedBall (0 : E) 1) {r α V : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hV : 0 ≤ V)
    (hvar : (∫ y in D ∩ ball x r, ‖v y - ⨍ z in D ∩ ball x r, v z‖ ^ 2) ≤
      V * r ^ (2 + 2 * α)) :
    ‖(⨍ y in D ∩ ball x (r / 2), v y) - (⨍ y in D ∩ ball x r, v y)‖ ≤
      Real.sqrt (16 * V / Real.pi) * r ^ α := by
  let S := D ∩ ball x (r / 2)
  let T := D ∩ ball x r
  have hST : S ⊆ T := inter_subset_inter_right D (ball_subset_ball (by linarith))
  have hSpos : 0 < volume.real S :=
    truncated_ball_measure_pos hx (half_pos hr) (by linarith)
  have hTfin : volume T ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hfT : MemLp v 2 (volume.restrict T) :=
    hvm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hstep := norm_setAverage_sub_setAverage_sq_le hST hSpos hTfin hfT
  have hdensity : Real.pi * r ^ 2 / 16 ≤ volume.real S := by
    have h := volume_real_ball_inter_ball_fin_two_lower_bound (by norm_num : (0 : ℝ) < 1)
      hx (half_pos hr) (by linarith)
    convert h using 1
    ring
  have hinv : (volume.real S)⁻¹ ≤ (Real.pi * r ^ 2 / 16)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hdensity
  have hrpow : r ^ (2 + 2 * α) = r ^ 2 * (r ^ α) ^ 2 := by
    rw [Real.rpow_add hr, Real.rpow_two]
    congr 1
    rw [mul_comm (2 : ℝ) α, Real.rpow_mul hr.le, Real.rpow_two]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hr.le _))).mp
  calc
    _ ≤ (volume.real S)⁻¹ * ∫ y in T, ‖v y - ⨍ z in T, v z‖ ^ 2 := hstep
    _ ≤ (volume.real S)⁻¹ * (V * r ^ (2 + 2 * α)) :=
      mul_le_mul_of_nonneg_left hvar (inv_nonneg.mpr hSpos.le)
    _ ≤ (Real.pi * r ^ 2 / 16)⁻¹ * (V * r ^ (2 + 2 * α)) :=
      mul_le_mul_of_nonneg_right hinv (mul_nonneg hV (Real.rpow_nonneg hr.le _))
    _ = (Real.sqrt (16 * V / Real.pi) * r ^ α) ^ 2 := by
      rw [hrpow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp

theorem norm_sub_setAverage_truncated_ball_le_of_variance_bound
    {v : E → F} (hvm : MemLp v 2 (volume.restrict D)) (hv : ContinuousOn v D)
    {V α R₀ : ℝ} (hV : 0 ≤ V) (hα : 0 < α) (hR₀ : R₀ ≤ 1)
    {x : E} (hx : x ∈ D)
    (hvar : ∀ r : ℝ, 0 < r → r ≤ R₀ →
      (∫ y in D ∩ ball x r, ‖v y - ⨍ z in D ∩ ball x r, v z‖ ^ 2) ≤
        V * r ^ (2 + 2 * α))
    {r : ℝ} (hr : 0 < r) (hrR₀ : r ≤ R₀) :
    ‖v x - ⨍ y in D ∩ ball x r, v y‖ ≤
      Real.sqrt (16 * V / Real.pi) * r ^ α / (1 - (1 / 2 : ℝ) ^ α) := by
  let rn (n : ℕ) := r * (1 / 2 : ℝ) ^ n
  let av (n : ℕ) := ⨍ y in D ∩ ball x (rn n), v y
  have hrn (n : ℕ) : 0 < rn n := mul_pos hr (pow_pos (by norm_num) n)
  have hrnr (n : ℕ) : rn n ≤ r := by
    dsimp only [rn]
    exact mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hrnlim : Tendsto rn atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul r
  have havlim : Tendsto av atTop (𝓝 (v x)) :=
    tendsto_setAverage_truncated_ball_of_continuousAt hvm hx
      (hv.continuousAt (isOpen_ball.mem_nhds hx)) rn hrn
      (fun n => (hrnr n).trans (hrR₀.trans hR₀)) hrnlim
  have hρ : (1 / 2 : ℝ) ^ α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hstep (n : ℕ) : dist (av n) (av (n + 1)) ≤
      (Real.sqrt (16 * V / Real.pi) * r ^ α) * ((1 / 2 : ℝ) ^ α) ^ n := by
    have h := norm_setAverage_truncated_half_sub_le hvm (ball_subset_closedBall hx)
      (hrn n) ((hrnr n).trans (hrR₀.trans hR₀)) hV
      (hvar (rn n) (hrn n) ((hrnr n).trans hrR₀))
    have hnext : rn (n + 1) = rn n / 2 := by dsimp only [rn]; rw [pow_succ]; ring
    have hrpow : (rn n) ^ α = r ^ α * ((1 / 2 : ℝ) ^ α) ^ n := by
      dsimp only [rn]
      rw [Real.mul_rpow hr.le (pow_nonneg (by norm_num) n),
        ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 1 / 2) α n]
    simpa only [av, hnext, dist_eq_norm, norm_sub_rev, hrpow, mul_assoc] using h
  have h := dist_le_of_le_geometric_of_tendsto₀ ((1 / 2 : ℝ) ^ α)
    (Real.sqrt (16 * V / Real.pi) * r ^ α) hρ hstep havlim
  simpa only [av, rn, pow_zero, mul_one, dist_eq_norm, norm_sub_rev] using h

end DifferentialGeometry.Analysis

end

noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0 : E) 1

private theorem norm_setAverage_truncated_sub_double_le
    {v : E → F} (hvm : MemLp v 2 (volume.restrict D)) {x y : E}
    (hy : y ∈ closedBall (0 : E) 1) {r α V : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hV : 0 ≤ V)
    (hsub : D ∩ ball y r ⊆ D ∩ ball x (2 * r))
    (hvar : (∫ z in D ∩ ball x (2 * r),
      ‖v z - ⨍ w in D ∩ ball x (2 * r), v w‖ ^ 2) ≤ V * (2 * r) ^ (2 + 2 * α)) :
    ‖(⨍ z in D ∩ ball y r, v z) - (⨍ z in D ∩ ball x (2 * r), v z)‖ ≤
      Real.sqrt (16 * V / Real.pi) * (2 * r) ^ α := by
  let S := D ∩ ball y r
  let T := D ∩ ball x (2 * r)
  have hdensity : Real.pi * r ^ 2 / 4 ≤ volume.real S :=
    volume_real_ball_inter_ball_fin_two_lower_bound (by norm_num : (0 : ℝ) < 1)
      hy hr (by linarith)
  have hSpos : 0 < volume.real S := (by positivity : 0 < Real.pi * r ^ 2 / 4).trans_le hdensity
  have hTfin : volume T ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hfT : MemLp v 2 (volume.restrict T) :=
    hvm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hmean := norm_setAverage_sub_setAverage_sq_le hsub hSpos hTfin hfT
  have hinv : (volume.real S)⁻¹ ≤ (Real.pi * r ^ 2 / 4)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hdensity
  have hrpow : (2 * r) ^ (2 + 2 * α) = (2 * r) ^ 2 * ((2 * r) ^ α) ^ 2 := by
    rw [Real.rpow_add (by positivity : 0 < 2 * r), Real.rpow_two]
    congr 1
    rw [mul_comm (2 : ℝ) α, Real.rpow_mul (by positivity : 0 ≤ 2 * r), Real.rpow_two]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg (by positivity : 0 ≤ 2 * r) _))).mp
  calc
    _ ≤ (volume.real S)⁻¹ * ∫ z in T, ‖v z - ⨍ w in T, v w‖ ^ 2 := hmean
    _ ≤ (volume.real S)⁻¹ * (V * (2 * r) ^ (2 + 2 * α)) :=
      mul_le_mul_of_nonneg_left hvar (inv_nonneg.mpr hSpos.le)
    _ ≤ (Real.pi * r ^ 2 / 4)⁻¹ * (V * (2 * r) ^ (2 + 2 * α)) :=
      mul_le_mul_of_nonneg_right hinv (mul_nonneg hV (Real.rpow_nonneg (by positivity) _))
    _ = (Real.sqrt (16 * V / Real.pi) * (2 * r) ^ α) ^ 2 := by
      rw [hrpow]
      simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 16 * V / Real.pi)]
      field_simp
      ring

theorem exists_local_holder_bound_of_truncated_variance_bound
    {v : E → F} (hvm : MemLp v 2 (volume.restrict D)) (hv : ContinuousOn v D)
    {V α R₀ : ℝ} (hV : 0 ≤ V) (hα : 0 < α) (hR₀ : R₀ ≤ 1)
    (hvar : ∀ x ∈ closedBall (0 : E) 1, ∀ r : ℝ, 0 < r → r ≤ R₀ →
      (∫ y in D ∩ ball x r, ‖v y - ⨍ z in D ∩ ball x r, v z‖ ^ 2) ≤
        V * r ^ (2 + 2 * α)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ D, ∀ y ∈ D, dist x y < R₀ / 2 →
      ‖v x - v y‖ ≤ C * (dist x y) ^ α := by
  let A := Real.sqrt (16 * V / Real.pi)
  let q := (1 / 2 : ℝ) ^ α
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hden : 0 < 1 - q := sub_pos.mpr hq
  let C := 2 * A * ((1 - q)⁻¹ + (2 : ℝ) ^ α)
  have hC : 0 ≤ C := by dsimp only [C, A]; positivity
  refine ⟨C, hC, ?_⟩
  intro x hx y hy hdist
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero, dist_self, Real.zero_rpow hα.ne', mul_zero, le_refl]
  let r := dist x y
  have hr : 0 < r := dist_pos.mpr hxy
  have hrR : r ≤ R₀ := by dsimp only [r]; linarith
  have hr1 : r ≤ 1 := hrR.trans hR₀
  have h2rR : 2 * r ≤ R₀ := by dsimp only [r]; linarith
  let mx := ⨍ z in D ∩ ball x r, v z
  let my := ⨍ z in D ∩ ball y r, v z
  let m := ⨍ z in D ∩ ball x (2 * r), v z
  have htailx : ‖v x - mx‖ ≤ A * r ^ α / (1 - q) :=
    norm_sub_setAverage_truncated_ball_le_of_variance_bound hvm hv hV hα hR₀ hx
      (hvar x (ball_subset_closedBall hx)) hr hrR
  have htaily : ‖v y - my‖ ≤ A * r ^ α / (1 - q) :=
    norm_sub_setAverage_truncated_ball_le_of_variance_bound hvm hv hV hα hR₀ hy
      (hvar y (ball_subset_closedBall hy)) hr hrR
  have hdouble := hvar x (ball_subset_closedBall hx) (2 * r) (by positivity) h2rR
  have hcrossx : ‖mx - m‖ ≤ A * (2 * r) ^ α :=
    norm_setAverage_truncated_sub_double_le hvm (ball_subset_closedBall hx) hr hr1 hV
      (inter_subset_inter_right D (ball_subset_ball (by linarith))) hdouble
  have hsuby : D ∩ ball y r ⊆ D ∩ ball x (2 * r) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hzy : dist z y < r := hz.2
    have hyx : dist y x = r := dist_comm y x
    exact Metric.mem_ball.mpr ((dist_triangle z y x).trans_lt (by linarith))
  have hcrossy : ‖my - m‖ ≤ A * (2 * r) ^ α :=
    norm_setAverage_truncated_sub_double_le hvm (ball_subset_closedBall hy) hr hr1 hV hsuby hdouble
  have htri : ‖v x - v y‖ ≤ ‖v x - mx‖ + ‖mx - m‖ + ‖my - m‖ + ‖v y - my‖ := by
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (v x) mx (v y)
    have h₂ := norm_sub_le_norm_sub_add_norm_sub mx m (v y)
    have h₃ := norm_sub_le_norm_sub_add_norm_sub m my (v y)
    rw [norm_sub_rev m my, norm_sub_rev my (v y)] at h₃
    linarith
  calc
    ‖v x - v y‖ ≤ 2 * (A * r ^ α / (1 - q)) + 2 * (A * (2 * r) ^ α) := by
      linarith
    _ = C * (dist x y) ^ α := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
      dsimp only [C, r]
      ring

theorem uniformContinuousOn_of_truncated_variance_bound
    {v : E → F} (hvm : MemLp v 2 (volume.restrict D)) (hv : ContinuousOn v D)
    {V α R₀ : ℝ} (hV : 0 ≤ V) (hα : 0 < α) (hR₀ : 0 < R₀) (hR₀1 : R₀ ≤ 1)
    (hvar : ∀ x ∈ closedBall (0 : E) 1, ∀ r : ℝ, 0 < r → r ≤ R₀ →
      (∫ y in D ∩ ball x r, ‖v y - ⨍ z in D ∩ ball x r, v z‖ ^ 2) ≤
        V * r ^ (2 + 2 * α)) :
    UniformContinuousOn v D := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_local_holder_bound_of_truncated_variance_bound hvm hv hV hα hR₀1 hvar
  have hzero : ContinuousAt (fun r : ℝ => C * r ^ α) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 α (Or.inr hα.le))
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδbound⟩ := Metric.continuousAt_iff.mp hzero ε hε
  refine ⟨min δ (R₀ / 2), lt_min hδ (half_pos hR₀), ?_⟩
  intro x hx y hy hxy
  have hsmall : dist x y < R₀ / 2 := hxy.trans_le (min_le_right _ _)
  have hclose : dist (dist x y) 0 < δ := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using
      hxy.trans_le (min_le_left _ _)
  have h := hδbound hclose
  simp only [Real.zero_rpow hα.ne', mul_zero, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hC (Real.rpow_nonneg dist_nonneg _))] at h
  rw [dist_eq_norm]
  exact (hbound x hx y hy hsmall).trans_lt h

end DifferentialGeometry.Analysis

end

noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {ι : Type*} [Fintype ι]
local notation "F" => EuclideanSpace ℝ ι

theorem uniformContinuousOn_of_weak_gradient_power_bound_on_truncated_balls
    {v : E → F}
    (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) (ball (0 : E) 1))
    (hvc : ContinuousOn v (ball (0 : E) 1))
    {α C R₀ : ℝ} (hα : 0 < α) (hR₀ : 0 < R₀)
    (hpower : ∀ x ∈ closedBall (0 : E) 1, ∀ s : ℝ, 0 < s → s ≤ R₀ →
      (∫ y in ball (0 : E) 1 ∩ ball x s,
        ∑ j : Fin 2, ‖WithLp.toLp 2 (fun i => (hv i).weakGrad y j)‖ ^ 2) ≤
          C * s ^ (2 * α)) :
    UniformContinuousOn v (ball (0 : E) 1) := by
  have hC : 0 ≤ C := by
    have h := (integral_nonneg fun y =>
      Finset.sum_nonneg fun j _ => sq_nonneg
        ‖(WithLp.toLp 2 (fun i => (hv i).weakGrad y j) : F)‖).trans
      (hpower 0 (mem_closedBall_self zero_le_one) R₀ hR₀ le_rfl)
    nlinarith [Real.rpow_pos_of_pos hR₀ (2 * α)]
  have hvm : MemLp v 2 (volume.restrict (ball (0 : E) 1)) :=
    MemLp.of_eval_piLp fun i => (hv i).memLp
  apply DifferentialGeometry.Analysis.uniformContinuousOn_of_truncated_variance_bound
    hvm hvc (V := 16 * C) (mul_nonneg (by norm_num) hC) hα
    (lt_min hR₀ zero_lt_one) (min_le_right R₀ 1)
  intro x hx s hs hsR
  have hsum : (∑ i, ∫ y in ball (0 : E) 1 ∩ ball x s, ‖(hv i).weakGrad y‖ ^ 2) =
      ∫ y in ball (0 : E) 1 ∩ ball x s,
        ∑ j : Fin 2, ‖WithLp.toLp 2 (fun i => (hv i).weakGrad y j)‖ ^ 2 := by
    rw [← integral_finsetSum Finset.univ (fun i _ =>
      ((hv i).weakGrad_memLp.norm.integrable_sq).mono_measure
        (Measure.restrict_mono_set volume inter_subset_left))]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      simp only [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_comm]
  have hvar := integral_norm_sub_average_sq_inter_ball_le_weakGrad hv x s
  rw [hsum] at hvar
  norm_num only [Nat.reduceAdd, Nat.reducePow, Nat.cast_ofNat] at hvar
  calc
    _ ≤ 16 * s ^ 2 * (∫ y in ball (0 : E) 1 ∩ ball x s,
        ∑ j : Fin 2, ‖WithLp.toLp 2 (fun i => (hv i).weakGrad y j)‖ ^ 2) := hvar
    _ ≤ 16 * s ^ 2 * (C * s ^ (2 * α)) :=
      mul_le_mul_of_nonneg_left (hpower x hx s hs (hsR.trans (min_le_left R₀ 1))) (by positivity)
    _ = (16 * C) * s ^ (2 + 2 * α) := by
      rw [Real.rpow_add hs, Real.rpow_two]
      ring

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/TruncatedCampanato.lean ======
