-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Lp/AffineDilation.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/ZeroTrace/Ball.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/Barrier/Exponential.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Submission.DG.Analysis.Integration.Measure.Affine
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Affine
import Submission.DG.Analysis.Integration.LpNorm
import Submission.DG.Analysis.Sobolev.Euclidean.ZeroBoundaryGraph
import Submission.DG.External.DeGiorgi.SobolevSpace.Approximation
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Classical
import Submission.DG.Analysis.Sobolev.Euclidean.ZeroTrace.Composition
import Submission.DG.Analysis.Calculus.Cutoff.Ball
import Submission.DG.External.DeGiorgi.PositivePart
import Submission.DG.External.DeGiorgi.BallExtension.RoughInput
import Submission.DG.External.DeGiorgi.WeakFormulation.SmoothTests
import Submission.DG.Analysis.Elliptic.Coefficients
import Submission.DG.Analysis.Sobolev.Nirenberg.H2Regularity.Defs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Lp/AffineDilation.lean ======
section


section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem map_affine_le_volume_of_one_le (b : E) {r : ℝ} (hr : 1 ≤ r) :
    (volume : Measure E).map (fun x => b + r • x) ≤ volume := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [Measure.map_add_smul_addHaar volume b hr0.ne']
  have hcoef : ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr0.le _))]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hr)
  calc
    _ ≤ (1 : ℝ≥0∞) • (volume : Measure E) := by gcongr
    _ = _ := one_smul _ _

theorem eLpNorm_comp_add_smul_le_of_one_le
    {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} {f : E → F}
    (hf : MemLp f p volume) (b : E) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (fun x => f (b + r • x)) p volume ≤ eLpNorm f p volume := by
  have hm := map_affine_le_volume_of_one_le b hr
  have hfm := hf.mono_measure hm
  change eLpNorm (f ∘ fun x => b + r • x) p volume ≤ _
  rw [← eLpNorm_map_measure hfm.aestronglyMeasurable
    ((measurable_const_add b).comp (measurable_const_smul r)).aemeasurable]
  exact eLpNorm_mono_measure f hm

theorem tendsto_eLpNorm_comp_add_smul_sub_on_ball
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : MemLp f 2 volume) (c : E) (R : ℝ)
    {rn : ℕ → ℝ} (hrn : ∀ n, 1 ≤ rn n) (hrlim : Tendsto rn atTop (𝓝 1)) :
    Tendsto (fun n => eLpNorm (fun x => f ((1 - rn n) • c + rn n • x) - f x) 2
      (volume.restrict (Metric.ball c R))) atTop (𝓝 0) := by
  let μ := volume.restrict (Metric.ball c R)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let S (n : ℕ) (x : E) := (1 - rn n) • c + rn n • x
  have hSc (n : ℕ) : Continuous (S n) := by dsimp only [S]; fun_prop
  have hSlim (x : E) : Tendsto (fun n => S n x) atTop (𝓝 x) := by
    simpa only [S, sub_self, zero_smul, one_smul, zero_add] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hrlim).smul_const c).add (hrlim.smul_const x)
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases hεtop : ε = ∞
  · simp only [hεtop, le_top, eventually_true]
  let δ : ℝ := ε.toReal / 3
  have hδ : 0 < δ := div_pos (ENNReal.toReal_pos hε.ne' hεtop) (by norm_num)
  obtain ⟨g, hfg, hgm⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le
    (by norm_num) (ENNReal.ofReal_pos.mpr hδ).ne'
  have hmidInt : Tendsto (fun n => ∫ x, ‖g (S n x) - g x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n x => ‖g (S n x) - g x‖ ^ 2) (f := fun _ : E => (0 : ℝ))
      (fun _ : E => (2 * ‖g‖) ^ 2)
      (fun n => (((g.continuous.comp (hSc n)).sub g.continuous).norm.pow 2).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · simpa only [integral_zero] using h
    · rw [norm_pow, norm_norm]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_sub_le _ _).trans (by
          change ‖g (S n x)‖ + ‖g x‖ ≤ 2 * ‖g‖
          linarith [g.norm_coe_le_norm (S n x), g.norm_coe_le_norm x])
    · simpa only [Function.comp_apply, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using
        (((g.continuous.tendsto x).comp (hSlim x)).sub (tendsto_const_nhds (x := g x))).norm.pow 2
  have hmid : Tendsto (fun n => eLpNorm (fun x => g (S n x) - g x) 2 μ) atTop (𝓝 0) := by
    have hlim := (ENNReal.continuous_ofReal.tendsto (Real.sqrt 0)).comp
      (Real.continuous_sqrt.tendsto 0 |>.comp hmidInt)
    simp only [Real.sqrt_zero, ENNReal.ofReal_zero] at hlim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    intro n
    have hm : MemLp (fun x => g (S n x) - g x) 2 μ := by
      apply MemLp.of_bound
        (((g.continuous.comp (hSc n)).sub g.continuous).aestronglyMeasurable) (2 * ‖g‖)
      exact Eventually.of_forall fun x =>
        (norm_sub_le _ _).trans (by
          change ‖g (S n x)‖ + ‖g x‖ ≤ 2 * ‖g‖
          linarith [g.norm_coe_le_norm (S n x), g.norm_coe_le_norm x])
    exact DifferentialGeometry.Analysis.Integration.eLpNorm_two_le_of_integral_norm_sq_le hm le_rfl
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hmid (ENNReal.ofReal δ)
    (ENNReal.ofReal_pos.mpr hδ)] with n hn
  have hfirst : eLpNorm (fun x => f (S n x) - g (S n x)) 2 μ ≤ ENNReal.ofReal δ :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((eLpNorm_comp_add_smul_le_of_one_le (hf.sub hgm) ((1 - rn n) • c) (hrn n)).trans hfg)
  have hlast : eLpNorm (fun x => g x - f x) 2 μ ≤ ENNReal.ofReal δ := by
    change eLpNorm ((g : E → F) - f) 2 μ ≤ _
    rw [eLpNorm_sub_comm]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hfg
  have htri := eLpNorm_add_le (μ := μ)
    (f := fun x => f (S n x) - g (S n x)) (g := fun x => g (S n x) - g x)
    (by norm_num : 1 ≤ (2 : ℝ≥0∞))
  have htri' := eLpNorm_add_le (μ := μ)
    (f := (fun x => f (S n x) - g (S n x)) + (fun x => g (S n x) - g x))
    (g := fun x => g x - f x) (by norm_num : 1 ≤ (2 : ℝ≥0∞))
  have hbound : eLpNorm (fun x => f (S n x) - f x) 2 μ ≤
      ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ := by
    calc
      _ = eLpNorm ((fun x => f (S n x) - g (S n x)) +
          (fun x => g (S n x) - g x) + (fun x => g x - f x)) 2 μ := by
        congr 1
        funext x
        simp only [Pi.add_apply, sub_add_sub_cancel]
      _ ≤ _ := htri'.trans (add_le_add (htri.trans (add_le_add hfirst hn)) hlast)
  apply hbound.trans
  rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (by positivity) hδ.le,
    ← ENNReal.ofReal_toReal hεtop]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [δ]
  linarith

end MeasureTheory

end

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Lp/AffineDilation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/ZeroTrace/Ball.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem memW01p_ball_of_global_memW1pWitness_of_zero_outside_closedBall_posdim
    {f : E → ℝ} (hf : MemW1pWitness 2 f Set.univ)
    (c : E) {R : ℝ} (hR : 0 < R)
    (hzero : ∀ x, x ∉ Metric.closedBall c R → f x = 0) :
    MemW01p 2 f (Metric.ball c R) := by
  let rn (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)
  have hrn (n : ℕ) : 1 < rn n := by
    dsimp only [rn]
    have h : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    linarith
  have hrn0 (n : ℕ) : 0 < rn n := zero_lt_one.trans (hrn n)
  have hrn2 (n : ℕ) : rn n ≤ 2 := by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have h := Nat.cast_nonneg (α := ℝ) n; linarith
    have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hn
    dsimp only [rn]
    norm_num only [div_one] at hinv
    linarith
  have hrlim : Tendsto rn atTop (𝓝 1) := by
    simpa only [rn, add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  let S (n : ℕ) (x : E) := (1 - rn n) • c + rn n • x
  let fn (n : ℕ) (x : E) := f (S n x)
  let hnGlobal (n : ℕ) : MemW1pWitness 2 (fn n) Set.univ := by
    simpa only [preimage_univ] using hf.compAddSmul ((1 - rn n) • c) (hrn0 n).ne'
  let hn (n : ℕ) : MemW1pWitness 2 (fn n) (Metric.ball c R) :=
    MemW1pWitness.restrict Metric.isOpen_ball (subset_univ _) (hnGlobal n)
  have hSsub (n : ℕ) (x : E) : S n x - c = rn n • (x - c) := by
    dsimp only [S]
    module
  have hfnSupport (n : ℕ) : tsupport (fn n) ⊆ Metric.closedBall c (R / rn n) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have hS : S n x ∈ Metric.closedBall c R := by
      by_contra h
      exact hx (hzero (S n x) h)
    rw [Metric.mem_closedBall, dist_eq_norm] at hS ⊢
    rw [hSsub n x, norm_smul, Real.norm_of_nonneg (hrn0 n).le] at hS
    exact (le_div_iff₀ (hrn0 n)).mpr (by simpa only [mul_comm] using hS)
  have hfnCompact (n : ℕ) : HasCompactSupport (fn n) :=
    (isCompact_closedBall c (R / rn n)).of_isClosed_subset (isClosed_tsupport _) (hfnSupport n)
  have hfnInside (n : ℕ) : tsupport (fn n) ⊆ Metric.ball c R :=
    (hfnSupport n).trans (Metric.closedBall_subset_ball (div_lt_self hR (hrn n)))
  have hfnW0 (n : ℕ) : MemW01p 2 (fn n) (Metric.ball c R) := by
    simpa only [ENNReal.ofReal_ofNat] using memW01p_of_memW1p_of_tsupport_subset
      Metric.isOpen_ball (by norm_num : (1 : ℝ) < 2)
      (by simpa only [ENNReal.ofReal_ofNat] using (hn n).memW1p) (hfnCompact n) (hfnInside n)
  have hfLp : MemLp f 2 volume := by simpa only [Measure.restrict_univ] using hf.memLp
  have hGLp : MemLp hf.weakGrad 2 volume := by
    simpa only [Measure.restrict_univ] using hf.weakGrad_memLp
  have hgradBound (n : ℕ) : ‖gradLpOfWitness (hn n)‖ ≤
      2 * (eLpNorm hf.weakGrad 2 volume).toReal := by
    rw [gradLpOfWitness, Lp.norm_toLp]
    change (eLpNorm (fun x => rn n • hf.weakGrad (S n x)) 2
      (volume.restrict (Metric.ball c R))).toReal ≤ _
    have hb : eLpNorm (fun x => rn n • hf.weakGrad (S n x)) 2
        (volume.restrict (Metric.ball c R)) ≤
          ENNReal.ofReal 2 * eLpNorm hf.weakGrad 2 volume := by
      calc
        _ ≤ eLpNorm (fun x => rn n • hf.weakGrad (S n x)) 2 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
        _ ≤ ENNReal.ofReal (rn n) * eLpNorm (fun x => hf.weakGrad (S n x)) 2 volume := by
          simpa only [Pi.smul_def, Real.enorm_eq_ofReal (hrn0 n).le] using
            eLpNorm_const_smul_le (c := rn n)
              (f := fun x => hf.weakGrad (S n x)) (p := 2) (μ := volume)
        _ ≤ ENNReal.ofReal 2 * eLpNorm hf.weakGrad 2 volume :=
          mul_le_mul (ENNReal.ofReal_le_ofReal (hrn2 n))
            (eLpNorm_comp_add_smul_le_of_one_le hGLp ((1 - rn n) • c) (hrn n).le) zero_le zero_le
    have hfinite : ENNReal.ofReal 2 * eLpNorm hf.weakGrad 2 volume ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGLp.eLpNorm_lt_top.ne
    have h := ENNReal.toReal_mono hfinite hb
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] using h
  have hbound (n : ℕ) :
      ‖gradLpOfWitness (Classical.choose (hfnW0 n).2)‖ ≤
        2 * (eLpNorm hf.weakGrad 2 volume).toReal := by
    have hae := MemW1pWitness.ae_eq Metric.isOpen_ball (Classical.choose (hfnW0 n).2) (hn n)
    have heq : gradLpOfWitness (Classical.choose (hfnW0 n).2) = gradLpOfWitness (hn n) := by
      apply Lp.ext
      exact (Classical.choose (hfnW0 n).2).weakGrad_memLp.coeFn_toLp.trans
        (hae.trans (hn n).weakGrad_memLp.coeFn_toLp.symm)
    rw [heq]
    exact hgradBound n
  have hlim : Tendsto (fun n => eLpNorm (fun x => fn n x - f x) 2
      (volume.restrict (Metric.ball c R))) atTop (𝓝 0) :=
    tendsto_eLpNorm_comp_add_smul_sub_on_ball hfLp c R (fun n => (hrn n).le) hrlim
  open DifferentialGeometry.Analysis.Sobolev.Euclidean in
  exact (exists_weakly_convergent_gradients_of_tendsto_L2
    Metric.isOpen_ball hfnW0 (hfLp.restrict _) hbound hlim).1

omit [NeZero d] in
theorem memW01p_ball_of_global_memW1pWitness_of_zero_outside_closedBall
    {f : E → ℝ} (hf : MemW1pWitness 2 f Set.univ)
    (c : E) {R : ℝ} (hR : 0 < R)
    (hzero : ∀ x, x ∉ Metric.closedBall c R → f x = 0) :
    MemW01p 2 f (Metric.ball c R) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have heq : f = fun _ => f 0 := funext fun x => congrArg f (Subsingleton.elim x 0)
    have hfc : ContDiff ℝ (⊤ : ℕ∞) f := by rw [heq]; exact contDiff_const
    have hcomp : HasCompactSupport f :=
      isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)
    have hsub : tsupport f ⊆ Metric.ball c R := by
      intro x _
      simpa only [Subsingleton.elim x c] using Metric.mem_ball_self hR
    let hfb : MemW1pWitness 2 f (Metric.ball c R) :=
      hf.restrict Metric.isOpen_ball (subset_univ _)
    refine ⟨hfb.memW1p, hfb, fun _ => f, fun _ => hfc, fun _ => hcomp, fun _ => hsub, ?_, ?_⟩
    · simpa only [sub_self, eLpNorm_fun_zero, Pi.zero_def] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
    · exact fun i => Fin.elim0 i
  · let _ : NeZero d := ⟨hd.ne'⟩
    exact memW01p_ball_of_global_memW1pWitness_of_zero_outside_closedBall_posdim hf c hR hzero

end DeGiorgi

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem memW01p_pos_part_of_nonpos_outside_closedBall
    {f : V → ℝ} (hf : ContDiff ℝ 1 f) (c : V) {R : ℝ} (hR : 0 < R)
    (hzero : ∀ x, x ∉ Metric.closedBall c R → f x ≤ 0) :
    MemW01p 2 (fun x => max (f x) 0) (Metric.ball c R) := by
  let χ := ballCutoff c R (R + 1)
  let F := fun x => χ x * f x
  have hFc : ContDiff ℝ 1 F := ((ballCutoff_contDiff c R (R + 1)).of_le (by norm_cast)).mul hf
  have hFs : HasCompactSupport F :=
    (ballCutoff_hasCompactSupport hR.le (by linarith : R < R + 1)).mul_right
  let Ω := Metric.ball c (R + 2)
  let : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨hw, hgrad⟩ := exists_memW1pWitness_of_contDiffOn_closedBall isOpen_univ hFc.contDiffOn
    (subset_univ (Metric.closedBall c (R + 2))) 2
  let hpw := hw.posPart Metric.isOpen_ball ⟨fun _ => F, fun _ => hFc, fun _ => hFs,
    by simp, fun i => by simp [hgrad]⟩
  have hpz (x : V) (hx : x ∉ Metric.closedBall c R) : max (F x) 0 = 0 := by
    apply max_eq_right
    exact mul_nonpos_of_nonneg_of_nonpos (ballCutoff_mem_Icc c R (R + 1) x).1 (hzero x hx)
  have hps : tsupport (fun x => max (F x) 0) ⊆ Metric.closedBall c R :=
    closure_minimal (fun x hx => by by_contra h; exact hx (hpz x h)) Metric.isClosed_closedBall
  have hpc : HasCompactSupport (fun x => max (F x) 0) :=
    (isCompact_closedBall c R).of_isClosed_subset (isClosed_tsupport _) hps
  have hp0 : MemW01p 2 (fun x => max (F x) 0) Ω := by
    have hh : MemW1p (ENNReal.ofReal 2) (fun x => max (F x) 0) Ω := by
      simpa only [ENNReal.ofReal_ofNat] using hpw.memW1p
    simpa only [ENNReal.ofReal_ofNat] using memW01p_of_memW1p_of_tsupport_subset
      Metric.isOpen_ball (by norm_num : (1 : ℝ) < 2) hh hpc
      (hps.trans (Metric.closedBall_subset_ball (by linarith : R < R + 2)))
  have hglobal : MemW01p 2 (Ω.indicator (fun x => max (F x) 0)) univ := by
    have hh : MemW01p (ENNReal.ofReal 2) (fun x => max (F x) 0) Ω := by
      simpa only [ENNReal.ofReal_ofNat] using hp0
    simpa only [ENNReal.ofReal_ofNat] using zeroExtend_memW01p_p Metric.isOpen_ball
      (by norm_num : (1 : ℝ) < 2) hh
  have hbound := memW01p_ball_of_global_memW1pWitness_of_zero_outside_closedBall
    hglobal.memW1p.someWitness c hR (fun x hx => by
      by_cases hxm : x ∈ Ω
      · rw [indicator_of_mem hxm, hpz x hx]
      · exact indicator_of_notMem hxm _)
  apply hbound.congr
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  have hxΩ : x ∈ Ω := Metric.ball_subset_ball (by linarith : R ≤ R + 2) hx
  rw [indicator_of_mem hxΩ]
  have hχx : χ x = 1 := ballCutoff_eq_one_of_mem_closedBall hR.le
    (by linarith : R < R + 1) (Metric.ball_subset_closedBall hx)
  simp only [F, hχx, one_mul]

end DeGiorgi

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/ZeroTrace/Ball.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/Barrier/Exponential.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def exponentialBallBarrier (R k : ℝ) (x : V) : ℝ :=
  Real.exp (k * R ^ 2) - Real.exp (k * ‖x‖ ^ 2)

theorem contDiff_exponentialBallBarrier (R k : ℝ) :
    ContDiff ℝ ∞ (exponentialBallBarrier (d := d) R k) :=
  contDiff_const.sub ((contDiff_const.mul (contDiff_id.norm_sq ℝ)).exp)

theorem exponentialBallBarrier_nonneg {R k : ℝ} (hR : 0 ≤ R) (hk : 0 ≤ k)
    {x : V} (hx : x ∈ Metric.closedBall (0 : V) R) :
    0 ≤ exponentialBallBarrier R k x := by
  apply sub_nonneg.mpr
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hk
  exact (sq_le_sq₀ (norm_nonneg x) hR).mpr (by simpa using hx)

theorem exponentialBallBarrier_nonpos {R k : ℝ} (hR : 0 ≤ R) (hk : 0 ≤ k)
    {x : V} (hx : x ∉ Metric.closedBall (0 : V) R) :
    exponentialBallBarrier R k x ≤ 0 := by
  apply sub_nonpos.mpr
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hk
  apply (sq_le_sq₀ hR (norm_nonneg x)).mpr
  exact le_of_lt (by simpa using hx)

theorem exponentialBallBarrier_eq_zero {R k : ℝ}
    {x : V} (hx : x ∈ Metric.sphere (0 : V) R) : exponentialBallBarrier R k x = 0 := by
  have he : ‖x‖ = R := by simpa using hx
  simp only [exponentialBallBarrier, he, sub_self]

theorem memW01p_exponentialBallBarrier [NeZero d] {R k : ℝ} (hR : 0 < R) (hk : 0 ≤ k) :
    DeGiorgi.MemW01p 2 (exponentialBallBarrier (d := d) R k) (Metric.ball (0 : V) R) := by
  have hp := DeGiorgi.memW01p_pos_part_of_nonpos_outside_closedBall (d := d)
    ((contDiff_exponentialBallBarrier R k).of_le (by norm_cast)) 0 hR
    (fun x hx => exponentialBallBarrier_nonpos hR.le hk hx)
  apply hp.congr
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact max_eq_left (exponentialBallBarrier_nonneg hR.le hk (Metric.ball_subset_closedBall hx))

theorem smoothGradField_exponentialBallBarrier (R k : ℝ) (x : V) (j : Fin d) :
    DeGiorgi.smoothGradField (exponentialBallBarrier R k) x j =
      -(2 * k * Real.exp (k * ‖x‖ ^ 2) * x j) := by
  have hs := ((hasFDerivAt_id x).norm_sq.const_mul k).exp
  have hb := (hasFDerivAt_const (Real.exp (k * R ^ 2)) x).sub hs
  have he := hb.fderiv
  change fderiv ℝ (exponentialBallBarrier R k) x = _ at he
  change fderiv ℝ (exponentialBallBarrier R k) x (EuclideanSpace.single j 1) = _
  rw [he]
  simp [PiLp.inner_apply]
  ring


theorem fderiv_smoothGradField_exponentialBallBarrier
    (R k : ℝ) (x : V) (i j : Fin d) :
    fderiv ℝ (fun y => DeGiorgi.smoothGradField (exponentialBallBarrier R k) y j)
      x (EuclideanSpace.single i 1) =
      -(2 * k * Real.exp (k * ‖x‖ ^ 2) *
        (2 * k * x i * x j + if i = j then 1 else 0)) := by
  have hs := ((hasFDerivAt_id x).norm_sq.const_mul k).exp
  have hp := (EuclideanSpace.proj j : V →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hd := (((hs.const_mul k).const_mul 2).mul hp).neg
  have he := hd.fderiv
  change fderiv ℝ (fun y => -(2 * (k * Real.exp (k * ‖y‖ ^ 2)) * y j)) x = _ at he
  have hf : (fun y => DeGiorgi.smoothGradField (exponentialBallBarrier R k) y j) =
      fun y => -(2 * (k * Real.exp (k * ‖y‖ ^ 2)) * y j) := by
    funext y
    rw [smoothGradField_exponentialBallBarrier]
    ring
  rw [hf, he]
  simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, id_eq, innerSL_apply_apply, smul_eq_mul]
  simp only [EuclideanSpace.coe_proj, EuclideanSpace.inner_single_right,
    one_mul, conj_trivial, PiLp.single_apply]
  by_cases hij : i = j
  · subst j
    ring
  · simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    ring

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Analysis

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem divergence_exponentialBallBarrier
    (R k : ℝ) (A : V → Matrix (Fin d) (Fin d) ℝ) (x : V)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) :
    (∑ i, fderiv ℝ (fun y => DeGiorgi.matMulE (A y)
        (DeGiorgi.smoothGradField (exponentialBallBarrier R k) y) i) x
      (EuclideanSpace.single i 1)) =
      -(2 * k * Real.exp (k * ‖x‖ ^ 2)) *
        ((∑ i, A x i i) +
          (∑ i, ∑ j, fderiv ℝ (fun y => A y i j) x (EuclideanSpace.single i 1) * x j) +
          2 * k * inner ℝ x (DeGiorgi.matMulE (A x) x)) := by
  let G := DeGiorgi.smoothGradField (exponentialBallBarrier (d := d) R k)
  have hG (j : Fin d) : DifferentiableAt ℝ (fun y => G y j) x := by
    have he : (fun y => G y j) = fun y =>
        -(2 * k * Real.exp (k * ‖y‖ ^ 2) * y j) := by
      funext y
      exact smoothGradField_exponentialBallBarrier R k y j
    rw [he]
    have hE : ContDiff ℝ 1 (fun y : V => Real.exp (k * ‖y‖ ^ 2)) :=
      (contDiff_const.mul (contDiff_id.norm_sq ℝ)).exp
    have hP : ContDiff ℝ 1 (fun y : V => y j) := contDiff_piLp_apply 2
    have hc : ContDiff ℝ 1 (fun y : V => -(2 * k * Real.exp (k * ‖y‖ ^ 2) * y j)) :=
      ((contDiff_const.mul hE).mul hP).neg
    exact hc.differentiable one_ne_zero x
  have hpart (i j : Fin d) :
      fderiv ℝ (fun y => A y i j * G y j) x (EuclideanSpace.single i 1) =
        -(2 * k * Real.exp (k * ‖x‖ ^ 2)) *
          (fderiv ℝ (fun y => A y i j) x (EuclideanSpace.single i 1) * x j +
            A x i j * (if i = j then 1 else 0) + 2 * k * x i * A x i j * x j) := by
    have hh := ((hA i j).hasFDerivAt.mul (hG j).hasFDerivAt).fderiv
    change fderiv ℝ (fun y : V => A y i j * G y j) x = _ at hh
    rw [hh]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [show G x j = _ from smoothGradField_exponentialBallBarrier R k x j]
    rw [show fderiv ℝ (fun y => G y j) x (EuclideanSpace.single i 1) = _ from
      fderiv_smoothGradField_exponentialBallBarrier R k x i j]
    ring
  have hsum (i : Fin d) :
      fderiv ℝ (fun y => DeGiorgi.matMulE (A y) (G y) i) x (EuclideanSpace.single i 1) =
        ∑ j, fderiv ℝ (fun y => A y i j * G y j) x (EuclideanSpace.single i 1) := by
    change fderiv ℝ (fun y => ∑ j, A y i j * G y j) x (EuclideanSpace.single i 1) = _
    have hh := HasFDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => ((hA i j).mul (hG j)).hasFDerivAt)
    have he := hh.fderiv
    change fderiv ℝ (fun y : V => ∑ j, A y i j * G y j) x = _ at he
    rw [he]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    have hf : ((fun y : V => A y i j) * (fun y => G y j)) =
        (fun y => A y i j * G y j) := by funext y; rfl
    rw [hf]
  change (∑ i, fderiv ℝ (fun y => DeGiorgi.matMulE (A y) (G y) i) x
    (EuclideanSpace.single i 1)) = _
  simp_rw [hsum, hpart, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_add_distrib]
  have hdiag : (∑ i, ∑ j, A x i j * (if i = j then 1 else 0)) = ∑ i, A x i i := by
    simp [mul_ite]
  rw [hdiag]
  have hquad : (∑ i, ∑ j, 2 * k * x i * A x i j * x j) =
      2 * k * inner ℝ x (DeGiorgi.matMulE (A x) x) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, DeGiorgi.matMulE_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hquad]
  ring

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Analysis
open Sobolev.NirenbergEuclidean

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem trace_ge_ellipticity
    (B : SmoothEllipticBilinearForm d (univ : Set V)) (x : V) :
    B.lam ≤ ∑ i, B.a x i i := by
  have hi (i : Fin d) : B.lam ≤ B.a x i i := by
    have hh := B.coercive x (mem_univ x) (EuclideanSpace.single i 1)
    simpa [PiLp.inner_apply, DeGiorgi.matMulE_apply, Matrix.mulVec, dotProduct] using hh
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  calc
    B.lam ≤ d * B.lam := by nlinarith [B.ellipticity_pos]
    _ = ∑ _i : Fin d, B.lam := by simp
    _ ≤ _ := hs

theorem exists_exponentialBallBarrier_divergence_le_neg_one
    (B : SmoothEllipticBilinearForm d (univ : Set V)) (R : ℝ) :
    ∃ k : ℝ, 0 < k ∧ ∀ x ∈ Metric.closedBall (0 : V) R,
      (∑ i, fderiv ℝ (fun y => DeGiorgi.matMulE (B.a y)
          (DeGiorgi.smoothGradField (exponentialBallBarrier R k) y) i) x
        (EuclideanSpace.single i 1)) ≤ -1 := by
  let D (x : V) : V := WithLp.toLp 2 fun j =>
    ∑ i, fderiv ℝ (fun y => B.a y i j) x (EuclideanSpace.single i 1)
  have hDc : Continuous D := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    apply continuous_pi
    intro j
    apply continuous_finsetSum
    intro i _
    exact ((B.smooth_a i j).continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn hDc.continuousOn
  let M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  have hlam := B.ellipticity_pos
  let k := M ^ 2 / B.lam ^ 2 + B.lam⁻¹ + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hklam : 1 ≤ k * B.lam := by
    have hh : k * B.lam = M ^ 2 / B.lam + 1 + B.lam := by
      dsimp only [k]
      field_simp [B.ellipticity_pos.ne']
    rw [hh]
    have hn : 0 ≤ M ^ 2 / B.lam := by positivity
    linarith
  have hkquad : M ^ 2 / B.lam ≤ 4 * k * B.lam := by
    have he : 4 * k * B.lam - M ^ 2 / B.lam =
        3 * (M ^ 2 / B.lam) + 4 + 4 * B.lam := by
      dsimp only [k]
      field_simp [B.ellipticity_pos.ne']
      ring
    have hn : 0 ≤ 3 * (M ^ 2 / B.lam) + 4 + 4 * B.lam := by positivity
    linarith
  refine ⟨k, hk, ?_⟩
  intro x hx
  rw [divergence_exponentialBallBarrier R k B.a x
    (fun i j => (B.smooth_a i j).differentiable (by simp) x)]
  have hD : ‖D x‖ ≤ M := (hC x hx).trans (le_max_left _ _)
  have hde : (∑ i, ∑ j,
      fderiv ℝ (fun y => B.a y i j) x (EuclideanSpace.single i 1) * x j) =
        inner ℝ (D x) x := by
    rw [Finset.sum_comm]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, D,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hde]
  have hDrift : -(M * ‖x‖) ≤ inner ℝ (D x) x :=
    (neg_le_neg (mul_le_mul_of_nonneg_right hD (norm_nonneg x))).trans
      (neg_le_of_abs_le (abs_real_inner_le_norm (D x) x))
  have hYoung : 2 * M * ‖x‖ ≤ B.lam + B.lam⁻¹ * (M * ‖x‖) ^ 2 := by
    simpa only [one_pow, mul_one, one_mul, mul_assoc] using
      (two_mul_le_add_mul_sq (a := (1 : ℝ)) (b := M * ‖x‖) B.ellipticity_pos)
  have hQ := B.coercive x (mem_univ x) x
  have hQmul := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 4 * k)
  have hkbound := mul_le_mul_of_nonneg_right hkquad (sq_nonneg ‖x‖)
  have hT := trace_ge_ellipticity B x
  have hbracket : B.lam / 2 ≤ (∑ i, B.a x i i) +
      inner ℝ (D x) x + 2 * k * inner ℝ x (DeGiorgi.matMulE (B.a x) x) := by
    have he : B.lam⁻¹ * (M * ‖x‖) ^ 2 = M ^ 2 / B.lam * ‖x‖ ^ 2 := by ring
    rw [he] at hYoung
    nlinarith
  have he : 1 ≤ Real.exp (k * ‖x‖ ^ 2) := Real.one_le_exp_iff.mpr (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hbracket
    (by positivity : 0 ≤ 2 * k * Real.exp (k * ‖x‖ ^ 2))
  have hh : 1 ≤ k * B.lam * Real.exp (k * ‖x‖ ^ 2) := by nlinarith
  nlinarith

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/Barrier/Exponential.lean ======
