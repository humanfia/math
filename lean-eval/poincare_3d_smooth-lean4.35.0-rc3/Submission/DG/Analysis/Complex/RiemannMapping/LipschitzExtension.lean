-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Taylor/QuadraticBound.lean, DifferentialGeometry/Analysis/Complex/LogarithmicGradient.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/LogarithmicPotential/BoundaryBarrier.lean, DifferentialGeometry/Geometry/Boundary/StrictExteriorBall.lean, DifferentialGeometry/Analysis/Complex/RiemannMapping/DiskImage.lean, DifferentialGeometry/Analysis/Complex/RiemannMapping/BoundaryModulus.lean, DifferentialGeometry/Analysis/Complex/RiemannMapping/BoundaryGrowth.lean, DifferentialGeometry/Topology/MetricSpace/FrontierBall.lean, DifferentialGeometry/Analysis/Elliptic/ComplexPlane/HarmonicGradient.lean, DifferentialGeometry/Analysis/Complex/RiemannMapping/LipschitzExtension.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Gradient.Basic
import Submission.DG.Analysis.Elliptic.ComplexPlane.LogarithmicPotential.FundamentalSolution
import Submission.DG.Analysis.Elliptic.Euclidean.MaximumPrinciple
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Piecewise
import Submission.DG.Geometry.Measure.Area.EuclideanDisk
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Calculus.MeanValue

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Taylor/QuadraticBound.lean ======
section


section

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem norm_sub_sub_fderiv_le_of_iteratedFDeriv_two_le
    {f : E → F} {q y : E} {M : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (q + t • (y - q)))
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 f (q + t • (y - q))‖ ≤ M) :
    ‖f y - f q - fderiv ℝ f q (y - q)‖ ≤ M / 2 * ‖y - q‖ ^ 2 := by
  have ht := map_add_eq_sum_add_integral_iteratedFDeriv
    (f := f) (x := q) (y := y - q) (n := 1) hf
  have he : f y = f q + fderiv ℝ f q (y - q) +
      ∫ t in (0 : ℝ)..1, (1 - t) •
        iteratedFDeriv ℝ 2 f (q + t • (y - q)) (fun _ => y - q) := by
    simpa [Finset.sum_range_succ, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply] using ht
  have hremainder : f y - f q - fderiv ℝ f q (y - q) =
      ∫ t in (0 : ℝ)..1, (1 - t) •
        iteratedFDeriv ℝ 2 f (q + t • (y - q)) (fun _ => y - q) := by
    rw [he]
    abel
  rw [hremainder]
  have hweight : IntervalIntegrable (fun t : ℝ => 1 - t) volume 0 1 :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, (1 - t) * (M * ‖y - q‖ ^ 2) := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
        (hweight.mul_const _)
      exact Filter.Eventually.of_forall fun t ht => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
        simpa using ContinuousMultilinearMap.le_of_opNorm_le
          (hM t ⟨ht.1.le, ht.2⟩) (fun _ => y - q)
    _ = M / 2 * ‖y - q‖ ^ 2 := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun t : ℝ => t)
          intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
      norm_num [integral_id]
      ring

theorem norm_sub_sub_fderiv_le_of_contDiffOn
    {f : E → F} {U : Set E} {q y : E} {M : ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hf : ContDiffOn ℝ 2 f U)
    (hM : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M) (hq : q ∈ U) (hy : y ∈ U) :
    ‖f y - f q - fderiv ℝ f q (y - q)‖ ≤ M / 2 * ‖y - q‖ ^ 2 := by
  apply norm_sub_sub_fderiv_le_of_iteratedFDeriv_two_le
  · intro t ht
    exact hf.contDiffAt (hU.mem_nhds (hconv.add_smul_sub_mem hq hy ht))
  · intro t ht
    exact hM _ (hconv.add_smul_sub_mem hq hy ht)

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Taylor/QuadraticBound.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/LogarithmicGradient.lean ======
section


section

noncomputable section

open InnerProductSpace
open scoped ComplexConjugate

namespace DifferentialGeometry.Analysis

theorem gradient_re_eq_conj_deriv {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    gradient (fun y => (f y).re) z = conj (deriv f z) := by
  have hd := Complex.reCLM.hasFDerivAt.comp z hf.hasDerivAt.complexToReal_fderiv
  have hmap : Complex.reCLM.comp (deriv f z • (1 : ℂ →L[ℝ] ℂ)) =
      toDual ℝ ℂ (conj (deriv f z)) := by
    ext v
    simp [toDual_apply_apply, Complex.inner, mul_comm]
  rw [hmap] at hd
  exact (hasGradientAt_iff_hasFDerivAt.mpr hd).gradient

theorem norm_gradient_re_eq_norm_deriv {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    ‖gradient (fun y => (f y).re) z‖ = ‖deriv f z‖ := by
  rw [gradient_re_eq_conj_deriv hf, Complex.norm_conj]

theorem gradient_log_norm_eq {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hz : f z ≠ 0) :
    gradient (fun y => Real.log ‖f y‖) z =
      ((‖f z‖ ^ 2)⁻¹ : ℝ) • (conj (deriv f z) * f z) := by
  have hd := (hasFDerivAt_log_norm_complex hz).comp z hf.hasDerivAt.complexToReal_fderiv
  have hmap : ((‖f z‖ ^ 2)⁻¹ • innerSL ℝ (f z)).comp
        (deriv f z • (1 : ℂ →L[ℝ] ℂ)) =
      toDual ℝ ℂ (((‖f z‖ ^ 2)⁻¹ : ℝ) • (conj (deriv f z) * f z)) := by
    ext v
    change ((‖f z‖ ^ 2)⁻¹ : ℝ) * inner ℝ (f z) (deriv f z * v) =
      inner ℝ (((‖f z‖ ^ 2)⁻¹ : ℝ) • (conj (deriv f z) * f z)) v
    rw [real_inner_smul_left]
    congr 1
    simp [Complex.inner, mul_comm, mul_assoc]
  rw [hmap] at hd
  exact (hasGradientAt_iff_hasFDerivAt.mpr hd).gradient

theorem norm_deriv_eq_norm_mul_norm_gradient_log_norm {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hz : f z ≠ 0) :
    ‖deriv f z‖ = ‖f z‖ * ‖gradient (fun y => Real.log ‖f y‖) z‖ := by
  rw [gradient_log_norm_eq hf hz, norm_smul, norm_mul, Complex.norm_conj,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  have hnorm : ‖f z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  field_simp [hnorm]

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/LogarithmicGradient.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/LogarithmicPotential/BoundaryBarrier.lean ======
section


section

noncomputable section

open Set Filter Metric InnerProductSpace
open scoped Topology

namespace DifferentialGeometry.Analysis

private theorem abs_le_of_harmonic_boundary_comparison
    {s : Set ℂ} (hs : IsCompact (closure s)) {u v : ℂ → ℝ}
    (huc : ContinuousOn u (closure s)) (hvc : ContinuousOn v (closure s))
    (hu : HarmonicOnNhd u (interior s)) (hv : HarmonicOnNhd v (interior s))
    (hb : ∀ z ∈ frontier s, |u z| ≤ v z) :
    ∀ z ∈ closure s, |u z| ≤ v z := by
  have hup : ∀ z ∈ closure s, u z - v z ≤ 0 :=
    le_of_laplacian_nonneg_of_le_frontier hs (huc.sub hvc).upperSemicontinuousOn
      (fun z hz => ((hu z hz).sub (hv z hz)).1)
      (fun z hz => by
        have h := ((hu z hz).sub (hv z hz)).2.self_of_nhds
        change Laplacian.laplacian (fun y => u y - v y) z = 0 at h
        exact h.ge)
      (fun z hz => sub_nonpos.mpr ((le_abs_self (u z)).trans (hb z hz)))
  have hlo : ∀ z ∈ closure s, -u z - v z ≤ 0 :=
    le_of_laplacian_nonneg_of_le_frontier hs (huc.neg.sub hvc).upperSemicontinuousOn
      (fun z hz => ((hu z hz).neg.sub (hv z hz)).1)
      (fun z hz => by
        have h := ((hu z hz).neg.sub (hv z hz)).2.self_of_nhds
        change Laplacian.laplacian (fun y => -u y - v y) z = 0 at h
        exact h.ge)
      (fun z hz => sub_nonpos.mpr ((neg_le_abs (u z)).trans (hb z hz)))
  intro z hz
  exact abs_le.mpr ⟨by linarith [hlo z hz], by linarith [hup z hz]⟩

theorem abs_le_logarithmic_boundary_barrier
    {D : Set ℂ} (hD : IsOpen D) {p a : ℂ} {δ ρ gap M : ℝ}
    (hρ : 0 < ρ) (hgap : 0 < gap) (hM : 0 ≤ M) {u : ℂ → ℝ}
    (huc : ContinuousOn u (closure (D ∩ ball p δ)))
    (hu : HarmonicOnNhd u (D ∩ ball p δ))
    (hzero : ∀ z ∈ frontier D ∩ closedBall p δ, u z = 0)
    (hbound : ∀ z ∈ closure D ∩ sphere p δ, |u z| ≤ M)
    (hexterior : ∀ z ∈ closure D ∩ closedBall p δ, ρ ≤ ‖z - a‖)
    (hrim : ∀ z ∈ closure D ∩ sphere p δ, ρ + gap ≤ ‖z - a‖) :
    ∀ z ∈ closure (D ∩ ball p δ),
      |u z| ≤ M / Real.log ((ρ + gap) / ρ) * Real.log (‖z - a‖ / ρ) := by
  let s := D ∩ ball p δ
  let L := Real.log ((ρ + gap) / ρ)
  let C := M / L
  let B : ℂ → ℝ := fun z => C * (Real.log ‖z - a‖ - Real.log ρ)
  have hL : 0 < L := Real.log_pos ((one_lt_div hρ).mpr (by linarith))
  have hC : 0 ≤ C := div_nonneg hM hL.le
  have hsopen : IsOpen s := hD.inter isOpen_ball
  have hscl : closure s ⊆ closure D ∩ closedBall p δ := by
    intro z hz
    exact ⟨closure_mono inter_subset_left hz,
      closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall hz⟩
  have hscompact : IsCompact (closure s) :=
    (isCompact_closedBall p δ).of_isClosed_subset isClosed_closure
      (fun z hz => (hscl hz).2)
  have hnorm (z : ℂ) (hz : z ∈ closure s) : 0 < ‖z - a‖ :=
    hρ.trans_le (hexterior z (hscl hz))
  have hB : HarmonicOnNhd B (closure s) := by
    intro z hz
    have hh : HarmonicAt (fun y : ℂ => Real.log ‖y - a‖) z :=
      (show AnalyticAt ℂ (fun y : ℂ => y - a) z by fun_prop).harmonicAt_log_norm
        (norm_ne_zero_iff.mp (hnorm z hz).ne')
    exact (hh.sub (harmonicAt_const (Real.log ρ))).const_smul (c := C)
  have hBnonneg (z : ℂ) (hz : z ∈ closure s) : 0 ≤ B z := by
    exact mul_nonneg hC (sub_nonneg.mpr
      (Real.log_le_log hρ (hexterior z (hscl hz))))
  have hfront (z : ℂ) (hz : z ∈ frontier s) :
      z ∈ frontier D ∨ z ∈ sphere p δ := by
    rcases frontier_inter_subset D (ball p δ) hz with hzD | hzB
    · exact Or.inl hzD.1
    · exact Or.inr (frontier_ball_subset_sphere hzB.2)
  have hboundary (z : ℂ) (hz : z ∈ frontier s) : |u z| ≤ B z := by
    have hzcl : z ∈ closure s := frontier_subset_closure hz
    rcases hfront z hz with hzD | hzR
    · rw [hzero z ⟨hzD, (hscl hzcl).2⟩, abs_zero]
      exact hBnonneg z hzcl
    · have hzrim : z ∈ closure D ∩ sphere p δ := ⟨(hscl hzcl).1, hzR⟩
      have hlog : L ≤ Real.log ‖z - a‖ - Real.log ρ := by
        dsimp only [L]
        rw [Real.log_div (by positivity : ρ + gap ≠ 0) hρ.ne']
        exact sub_le_sub_right (Real.log_le_log (by linarith) (hrim z hzrim)) _
      have hML : M = C * L := by dsimp [C]; rw [div_mul_cancel₀ _ hL.ne']
      exact (hbound z hzrim).trans (by rw [hML]; exact mul_le_mul_of_nonneg_left hlog hC)
  have hcmp := abs_le_of_harmonic_boundary_comparison hscompact huc hB.continuousOn
    (by simpa only [hsopen.interior_eq] using hu)
    (hB.mono interior_subset_closure) hboundary
  intro z hz
  have hh := hcmp z hz
  simpa only [B, C, L, Real.log_div (hnorm z hz).ne' hρ.ne'] using hh

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/LogarithmicPotential/BoundaryBarrier.lean ======

-- ====== begin DifferentialGeometry/Geometry/Boundary/StrictExteriorBall.lean ======
section


section

noncomputable section

open Set Metric
open scoped RealInnerProductSpace ContDiff

namespace DifferentialGeometry.Analysis

private theorem dist_sq_lower_bound_of_inner_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q y G : E} {ρ M c : ℝ} (hρ : 0 ≤ ρ) (hc : 0 < c) (hG : c ≤ ‖G‖)
    (hρM : ρ * M ≤ c / 2)
    (hinner : inner ℝ G (y - q) ≤ M / 2 * ‖y - q‖ ^ 2) :
    ρ ^ 2 + dist y q ^ 2 / 2 ≤ dist y (q + ρ • (‖G‖⁻¹ • G)) ^ 2 := by
  have hGpos : 0 < ‖G‖ := hc.trans_le hG
  let n : E := ‖G‖⁻¹ • G
  have hn : ‖n‖ = 1 := by
    dsimp only [n]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hGpos),
      inv_mul_cancel₀ hGpos.ne']
  have hinnern : ‖G‖ * inner ℝ (y - q) n = inner ℝ G (y - q) := by
    simp only [n, inner_smul_right, real_inner_comm (y - q) G]
    field_simp [ne_of_gt hGpos]
  have hscaled : ‖G‖ * (2 * ρ * inner ℝ (y - q) n) ≤ ‖G‖ * (‖y - q‖ ^ 2 / 2) := by
    calc
      _ = 2 * ρ * (‖G‖ * inner ℝ (y - q) n) := by ring
      _ = 2 * ρ * inner ℝ G (y - q) := by rw [hinnern]
      _ ≤ 2 * ρ * (M / 2 * ‖y - q‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = ρ * M * ‖y - q‖ ^ 2 := by ring
      _ ≤ (c / 2) * ‖y - q‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hρM (sq_nonneg _)
      _ ≤ (‖G‖ / 2) * ‖y - q‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hG (by norm_num))
          (sq_nonneg _)
      _ = _ := by ring
  have hcross := (mul_le_mul_iff_right₀ hGpos).mp hscaled
  change ρ ^ 2 + dist y q ^ 2 / 2 ≤ dist y (q + ρ • n) ^ 2
  rw [dist_eq_norm, dist_eq_norm,
    show y - (q + ρ • n) = (y - q) - ρ • n by abel,
    norm_sub_sq_real (y - q) (ρ • n), inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hρ, hn, mul_one]
  linarith

theorem dist_sq_lower_bound_of_regular_sublevel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {g : E → ℝ} {U : Set E} {q y : E} {M c ρ : ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hg : ContDiffOn ℝ 2 g U)
    (hM : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 g x‖ ≤ M)
    (hq : q ∈ U) (hy : y ∈ U) (hgq : g q = 0) (hgy : g y ≤ 0)
    (hc : 0 < c) (hgrad : c ≤ ‖gradient g q‖) (hρ : 0 ≤ ρ) (hρM : ρ * M ≤ c / 2) :
    ρ ^ 2 + dist y q ^ 2 / 2 ≤
      dist y (q + ρ • (‖gradient g q‖⁻¹ • gradient g q)) ^ 2 := by
  have hTaylor := norm_sub_sub_fderiv_le_of_contDiffOn hU hconv hg hM hq hy
  rw [Real.norm_eq_abs, hgq, sub_zero] at hTaylor
  have hinner : inner ℝ (gradient g q) (y - q) ≤ M / 2 * ‖y - q‖ ^ 2 := by
    rw [inner_gradient_left]
    have hh := (abs_le.mp hTaylor).1
    linarith
  exact dist_sq_lower_bound_of_inner_le hρ hc hgrad hρM hinner

theorem exists_uniform_strict_exterior_ball_on_compact_regular_level
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} {U K : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hzero : ∀ q ∈ K, g q = 0)
    (hregular : ∀ q ∈ K, gradient g q ≠ 0) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ ∀ q ∈ K,
      dist (q + ρ • (‖gradient g q‖⁻¹ • gradient g q)) q = ρ ∧
      ∀ y ∈ Metric.ball q δ, g y ≤ 0 →
        ρ ^ 2 + dist y q ^ 2 / 2 ≤
          dist y (q + ρ • (‖gradient g q‖⁻¹ • gradient g q)) ^ 2 := by
  have hgradc : ContinuousOn (gradient g) U := by
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hg.continuousOn_fderiv_of_isOpen hU (by norm_num))
  have hinv : ContinuousOn (fun q => ‖gradient g q‖⁻¹) K :=
    (hgradc.mono hKU).norm.inv₀ (fun q hq => norm_ne_zero_iff.mpr (hregular q hq))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hinv
  let c : ℝ := (max B 1)⁻¹
  have hBpos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc : 0 < c := inv_pos.mpr hBpos
  have hgrad (q : E) (hq : q ∈ K) : c ≤ ‖gradient g q‖ := by
    have hp : 0 < ‖gradient g q‖ := norm_pos_iff.mpr (hregular q hq)
    have hh : ‖gradient g q‖⁻¹ ≤ max B 1 := by
      have ht := hB q hq
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)] at ht
      exact ht.trans (le_max_left _ _)
    exact (inv_le_comm₀ hBpos hp).mpr hh
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hH : ContinuousOn (iteratedFDeriv ℝ 2 g) (cthickening δ K) :=
    (ContinuousOn.continuousOn_iteratedFDeriv hg hU (by norm_num)).mono hδU
  obtain ⟨M₀, hM₀⟩ := hK.cthickening.exists_bound_of_continuousOn hH
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  let ρ : ℝ := c / (2 * (M + 1))
  have hρ : 0 < ρ := div_pos hc (by positivity)
  have hρM : ρ * M ≤ c / 2 := by
    have hden : 0 < 2 * (M + 1) := by positivity
    have hid : ρ * (2 * (M + 1)) = c := div_mul_cancel₀ c (ne_of_gt hden)
    nlinarith
  refine ⟨δ, ρ, hδ, hρ, ?_⟩
  intro q hq
  have hgp : 0 < ‖gradient g q‖ := hc.trans_le (hgrad q hq)
  refine ⟨?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ, abs_of_pos (inv_pos.mpr hgp),
      inv_mul_cancel₀ hgp.ne', mul_one]
  · intro y hy hgy
    have hball : Metric.ball q δ ⊆ cthickening δ K :=
      Metric.ball_subset_closedBall.trans (closedBall_subset_cthickening hq δ)
    exact dist_sq_lower_bound_of_regular_sublevel Metric.isOpen_ball (convex_ball q δ)
      (hg.mono (hball.trans hδU))
      (fun x hx => (hM₀ x (hball hx)).trans (le_max_left _ _))
      (Metric.mem_ball_self hδ) hy (hzero q hq) hgy hc (hgrad q hq) hρ.le hρM

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Geometry/Boundary/StrictExteriorBall.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/RiemannMapping/DiskImage.lean ======
section


section

noncomputable section

open Set Metric Filter
open scoped Topology ContDiff

namespace Complex

private theorem closed_unit_disk_subset_source
    (e : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hsource : e.source = ball (0 : ℂ) r) :
    closedBall (0 : ℂ) 1 ⊆ e.source := by
  rw [hsource]
  exact closedBall_subset_ball hr

theorem buffered_disk_image_geometry
    (e : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hsource : e.source = ball (0 : ℂ) r) :
    IsOpen (e '' ball (0 : ℂ) 1) ∧
      IsCompact (e '' closedBall (0 : ℂ) 1) ∧
      closure (e '' ball (0 : ℂ) 1) = e '' closedBall (0 : ℂ) 1 ∧
      frontier (e '' ball (0 : ℂ) 1) = e '' sphere (0 : ℂ) 1 ∧
      e '' closedBall (0 : ℂ) 1 ⊆ e.target ∧
      e '' sphere (0 : ℂ) 1 ⊆ e.target ∧
      Bornology.IsBounded (e '' ball (0 : ℂ) 1) := by
  have hclosed := closed_unit_disk_subset_source e hr hsource
  have hball : ball (0 : ℂ) 1 ⊆ e.source := ball_subset_closedBall.trans hclosed
  have hsphere : sphere (0 : ℂ) 1 ⊆ e.source := sphere_subset_closedBall.trans hclosed
  have hcompact : IsCompact (e '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (e.continuousOn.mono hclosed)
  have htarget : e '' closedBall (0 : ℂ) 1 ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hclosed hx)
  have hclsub : closure (e '' ball (0 : ℂ) 1) ⊆ e '' closedBall (0 : ℂ) 1 :=
    closure_minimal (image_mono ball_subset_closedBall) hcompact.isClosed
  have himage : e.IsImage (ball (0 : ℂ) 1) (e '' ball (0 : ℂ) 1) := by
    intro x hx
    constructor
    · rintro ⟨y, hy, heq⟩
      have hyx := e.injOn (hball hy) hx heq
      simpa only [hyx] using hy
    · intro h
      exact mem_image_of_mem e h
  have hclosure : closure (e '' ball (0 : ℂ) 1) = e '' closedBall (0 : ℂ) 1 := by
    have h := himage.closure.image_eq
    rw [closure_ball (0 : ℂ) one_ne_zero,
      inter_eq_right.mpr hclosed, inter_eq_right.mpr (hclsub.trans htarget)] at h
    exact h.symm
  have hfrontier : frontier (e '' ball (0 : ℂ) 1) = e '' sphere (0 : ℂ) 1 := by
    have h := himage.frontier.image_eq
    have hfsub : frontier (e '' ball (0 : ℂ) 1) ⊆ e.target :=
      frontier_subset_closure.trans (hclsub.trans htarget)
    rw [frontier_ball (0 : ℂ) one_ne_zero, inter_eq_right.mpr hsphere,
      inter_eq_right.mpr hfsub] at h
    exact h.symm
  refine ⟨e.isOpen_image_of_subset_source isOpen_ball hball, hcompact, hclosure,
    hfrontier, htarget, ?_, ?_⟩
  · exact (image_mono sphere_subset_closedBall).trans htarget
  · exact hcompact.isBounded.subset (image_mono ball_subset_closedBall)

theorem buffered_disk_image_defining_function
    (e : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hsource : e.source = ball (0 : ℂ) r)
    (he : ContDiffOn ℝ ∞ e e.source) (hinv : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (fun y => ‖e.symm y‖ ^ 2 - 1) e.target ∧
      (∀ y ∈ closure (e '' ball (0 : ℂ) 1), ‖e.symm y‖ ^ 2 - 1 ≤ 0) ∧
      ∀ y ∈ frontier (e '' ball (0 : ℂ) 1),
        ‖e.symm y‖ ^ 2 - 1 = 0 ∧
          fderiv ℝ (fun z => ‖e.symm z‖ ^ 2 - 1) y ≠ 0 := by
  let g : ℂ → ℝ := fun y => ‖e.symm y‖ ^ 2 - 1
  have hgs : ContDiffOn ℝ ∞ g e.target :=
    (ContDiffOn.norm_sq (𝕜 := ℝ) hinv).sub contDiffOn_const
  have hclosed := closed_unit_disk_subset_source e hr hsource
  obtain ⟨_, _, hclosure, hfrontier, _, _, _⟩ := buffered_disk_image_geometry e hr hsource
  refine ⟨hgs, ?_, ?_⟩
  · intro y hy
    rw [hclosure] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [e.left_inv (hclosed hx)]
    have hxnorm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    nlinarith [norm_nonneg x]
  · intro y hy
    rw [hfrontier] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hxs : x ∈ e.source := hclosed (sphere_subset_closedBall hx)
    have hxnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    constructor
    · rw [e.left_inv hxs, hxnorm]
      norm_num
    · intro hzero
      have hdg : DifferentiableAt ℝ g (e x) :=
        (hgs.contDiffAt (e.open_target.mem_nhds (e.map_source hxs))).differentiableAt (by simp)
      have hde : DifferentiableAt ℝ e x :=
        (he.contDiffAt (e.open_source.mem_nhds hxs)).differentiableAt (by simp)
      have hgerm : g ∘ e =ᶠ[𝓝 x] (fun z : ℂ => ‖z‖ ^ 2 - 1) := by
        filter_upwards [e.open_source.mem_nhds hxs] with z hz
        simp only [Function.comp_apply, g, e.left_inv hz]
      have hchain := fderiv_comp x hdg hde
      change fderiv ℝ (g ∘ e) x = _ at hchain
      have hrad : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2 - 1) ((2 : ℕ) • innerSL ℝ x) x :=
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
      rw [hgerm.fderiv_eq, hrad.fderiv] at hchain
      change fderiv ℝ g (e x) = 0 at hzero
      rw [hzero, ContinuousLinearMap.zero_comp] at hchain
      have hv := congrArg (fun L : ℂ →L[ℝ] ℝ => L x) hchain
      simp only [two_smul, _root_.add_apply, _root_.zero_apply] at hv
      change inner ℝ x x + inner ℝ x x = 0 at hv
      rw [real_inner_self_eq_norm_sq, hxnorm] at hv
      norm_num at hv

end Complex

end

end

section

noncomputable section

open Set Metric Filter
open scoped Topology ContDiff NNReal

namespace Complex

theorem interior_closure_buffered_disk_image
    (e : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hsource : e.source = ball (0 : ℂ) r) :
    interior (closure (e '' ball (0 : ℂ) 1)) = e '' ball (0 : ℂ) 1 := by
  obtain ⟨_, _, hclosure, _, hKtarget, _, _⟩ := buffered_disk_image_geometry e hr hsource
  have hclosed : closedBall (0 : ℂ) 1 ⊆ e.source := by
    rw [hsource]
    exact closedBall_subset_ball hr
  have hball : ball (0 : ℂ) 1 ⊆ e.source := ball_subset_closedBall.trans hclosed
  have htarget : e '' ball (0 : ℂ) 1 ⊆ e.target :=
    (image_mono ball_subset_closedBall).trans hKtarget
  have himage : e.IsImage (ball (0 : ℂ) 1) (e '' ball (0 : ℂ) 1) := by
    apply OpenPartialHomeomorph.IsImage.of_image_eq
    rw [inter_eq_right.mpr hball, inter_eq_right.mpr htarget]
  have hi : interior (closure (e '' ball (0 : ℂ) 1)) ⊆ e.target := by
    apply interior_subset.trans
    rw [hclosure]
    exact hKtarget
  have h := himage.closure.interior.image_eq
  rw [closure_ball (0 : ℂ) one_ne_zero, interior_closedBall (0 : ℂ) one_ne_zero,
    inter_eq_right.mpr hball, inter_eq_right.mpr hi] at h
  exact h.symm

theorem exists_exterior_point_near_frontier_buffered_disk_image
    (e : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hsource : e.source = ball (0 : ℂ) r)
    {p : ℂ} (hp : p ∈ frontier (e '' ball (0 : ℂ) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ ball p ε, z ∉ closure (e '' ball (0 : ℂ) 1) := by
  have hU := (buffered_disk_image_geometry e hr hsource).1
  have hpout : p ∉ e '' ball (0 : ℂ) 1 := by
    rw [hU.frontier_eq] at hp
    exact hp.2
  have hpext : p ∈ closure (closure (e '' ball (0 : ℂ) 1))ᶜ := by
    rw [closure_compl, interior_closure_buffered_disk_image e hr hsource]
    exact hpout
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hpext ε hε
  exact ⟨z, by simpa only [mem_ball, dist_comm] using hdist, hz⟩

theorem exists_lipschitzOnWith_inverse_ball_of_contDiffOn
    (e : OpenPartialHomeomorph ℂ ℂ) (hinv : ContDiffOn ℝ 1 e.symm e.target)
    {p : ℂ} (hp : p ∈ e.target) :
    ∃ ε : ℝ, 0 < ε ∧ ball p ε ⊆ e.target ∧
      ∃ C : ℝ≥0, LipschitzOnWith C e.symm (ball p ε) := by
  obtain ⟨C, s, hs, hLip⟩ :=
    (hinv.contDiffAt (e.open_target.mem_nhds hp)).exists_lipschitzOnWith
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (e.open_target.mem_nhds hp))
  exact ⟨ε, hε, hsub.trans inter_subset_right, C, hLip.mono (hsub.trans inter_subset_left)⟩

end Complex

end

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/RiemannMapping/DiskImage.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/RiemannMapping/BoundaryModulus.lean ======
section


section

noncomputable section

open Set Filter Metric
open scoped Topology

namespace Complex

theorem tendsto_norm_at_frontier_of_unit_disk_homeomorph
    (e : OpenPartialHomeomorph ℂ ℂ) (htarget : e.target = ball (0 : ℂ) 1)
    {p : ℂ} (hp : p ∈ frontier e.source) :
    Tendsto (fun z => ‖e z‖) (𝓝[e.source] p) (𝓝 (1 : ℝ)) := by
  have hps : p ∉ e.source := by
    rw [e.open_source.frontier_eq] at hp
    exact hp.2
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hsub : closedBall (0 : ℂ) a ⊆ e.target := by
      rw [htarget]
      exact closedBall_subset_ball ha
    have hK : IsCompact (e.symm '' closedBall (0 : ℂ) a) :=
      (isCompact_closedBall (0 : ℂ) a).image_of_continuousOn
        (e.continuousOn_invFun.mono hsub)
    have hpK : p ∉ e.symm '' closedBall (0 : ℂ) a := by
      rintro ⟨w, hw, hpw⟩
      exact hps (hpw ▸ e.map_target (hsub hw))
    have hnear : (e.symm '' closedBall (0 : ℂ) a)ᶜ ∈ 𝓝 p :=
      hK.isClosed.isOpen_compl.mem_nhds hpK
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with z hz hzs
    apply lt_of_not_ge
    intro hza
    have hez : e z ∈ closedBall (0 : ℂ) a := by
      simpa only [mem_closedBall, dist_zero_right] using hza
    exact hz ⟨e z, hez, e.left_inv hzs⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hez := e.map_source hz
    rw [htarget] at hez
    exact (mem_ball_zero_iff.mp hez).trans ha

theorem tendsto_log_norm_at_frontier_of_unit_disk_homeomorph
    (e : OpenPartialHomeomorph ℂ ℂ) (htarget : e.target = ball (0 : ℂ) 1)
    {p : ℂ} (hp : p ∈ frontier e.source) :
    Tendsto (fun z => Real.log ‖e z‖) (𝓝[e.source] p) (𝓝 (0 : ℝ)) := by
  simpa only [Function.comp_def, Real.log_one] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp
      (tendsto_norm_at_frontier_of_unit_disk_homeomorph e htarget hp)

open scoped Classical in
theorem continuousAt_piecewise_log_norm_of_unit_disk_homeomorph
    (e : OpenPartialHomeomorph ℂ ℂ) (htarget : e.target = ball (0 : ℂ) 1)
    {p : ℂ} (hp : p ∈ frontier e.source) :
    ContinuousAt (e.source.piecewise (fun z => Real.log ‖e z‖) (fun _ => 0)) p := by
  classical
  have hps : p ∉ e.source := by
    rw [e.open_source.frontier_eq] at hp
    exact hp.2
  have ht := (tendsto_log_norm_at_frontier_of_unit_disk_homeomorph e htarget hp).piecewise
    (s := e.source)
    (tendsto_const_nhds : Tendsto (fun _ : ℂ => (0 : ℝ)) (𝓝 p ⊓ 𝓟 e.sourceᶜ) (𝓝 0))
  simpa only [ContinuousAt, Set.piecewise, ite_eq_right hps] using ht

end Complex

end

end

section

noncomputable section

open Set Filter Metric
open DifferentialGeometry.Geometry
open scoped Topology

namespace Complex

theorem norm_extension_eq_one_on_sphere
    (e : OpenPartialHomeomorph ℂ ℂ)
    (hes : e.source = ball (0 : ℂ) 1) (het : e.target = ball (0 : ℂ) 1)
    (G : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1))
    (hG : ∀ z (hz : z ∈ ball (0 : ℂ) 1),
      (G ⟨z, ball_subset_closedBall hz⟩ : ℂ) = e z)
    {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) :
    ‖(G ⟨p, sphere_subset_closedBall hp⟩ : ℂ)‖ = 1 := by
  let v : ℂ → ℂ := fun z => (G (diskRetraction z) : ℂ)
  have hvc : Continuous v := continuous_subtype_val.comp
    (G.continuous.comp diskRetraction_lipschitz.continuous)
  have hpcl : p ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact sphere_subset_closedBall hp
  let _ : (𝓝[ball (0 : ℂ) 1] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hpcl
  have hlim : Tendsto (fun z => ‖e z‖) (𝓝[ball (0 : ℂ) 1] p) (𝓝 1) := by
    have hpf : p ∈ frontier e.source := by rw [hes, frontier_ball (0 : ℂ) one_ne_zero]; exact hp
    simpa only [hes] using tendsto_norm_at_frontier_of_unit_disk_homeomorph e het hpf
  have heq : (fun z => ‖e z‖) =ᶠ[𝓝[ball (0 : ℂ) 1] p] fun z => ‖v z‖ := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [show v z = (G ⟨z, ball_subset_closedBall hz⟩ : ℂ) by
      dsimp only [v]; rw [diskRetraction_coe ⟨z, ball_subset_closedBall hz⟩], hG z hz]
  have hlimv := hlim.congr' heq
  have hnorm : ‖v p‖ = 1 := tendsto_nhds_unique
    (hvc.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlimv
  simpa only [v, diskRetraction_coe ⟨p, sphere_subset_closedBall hp⟩] using hnorm

end Complex

end

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/RiemannMapping/BoundaryModulus.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/RiemannMapping/BoundaryGrowth.lean ======
section


section

noncomputable section

open Set Filter Metric InnerProductSpace
open scoped Topology

namespace Complex

theorem exists_norm_gt_on_cthickening_frontier_of_unit_disk_homeomorph
    (e : OpenPartialHomeomorph ℂ ℂ) (htarget : e.target = ball (0 : ℂ) 1)
    (hfrontier : IsCompact (frontier e.source)) {a : ℝ} (ha : a < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ cthickening δ (frontier e.source),
      z ∈ e.source → a < ‖e z‖ := by
  have hsub : closedBall (0 : ℂ) a ⊆ e.target := by
    rw [htarget]
    exact closedBall_subset_ball ha
  let K := e.symm '' closedBall (0 : ℂ) a
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) a).image_of_continuousOn
    (e.continuousOn_invFun.mono hsub)
  have hFK : frontier e.source ⊆ Kᶜ := by
    intro z hz hKz
    obtain ⟨y, hy, rfl⟩ := hKz
    have hs := e.map_target (hsub hy)
    exact (e.open_source.frontier_eq ▸ hz).2 hs
  obtain ⟨δ, hδ, hd⟩ := hfrontier.exists_cthickening_subset_open hK.isClosed.isOpen_compl hFK
  refine ⟨δ, hδ, ?_⟩
  intro z hz hzs
  apply lt_of_not_ge
  intro hnorm
  exact hd hz ⟨e z, mem_closedBall_zero_iff.mpr hnorm, e.left_inv hzs⟩

open scoped Classical in
theorem exists_bounded_harmonic_log_norm_collar
    (e : OpenPartialHomeomorph ℂ ℂ) (htarget : e.target = ball (0 : ℂ) 1)
    (hfrontier : IsCompact (frontier e.source))
    (he : DifferentiableOn ℂ e e.source) :
    ∃ δ : ℝ, 0 < δ ∧
      ContinuousOn (e.source.piecewise (fun z => Real.log ‖e z‖) (fun _ => 0))
        (cthickening δ (frontier e.source)) ∧
      (∀ z ∈ cthickening δ (frontier e.source),
        |e.source.piecewise (fun z => Real.log ‖e z‖) (fun _ => 0) z| ≤ Real.log 2) ∧
      ∀ z ∈ thickening δ (frontier e.source) ∩ e.source,
        HarmonicAt (fun z => Real.log ‖e z‖) z := by
  classical
  obtain ⟨δ, hδ, hnorm⟩ :=
    exists_norm_gt_on_cthickening_frontier_of_unit_disk_homeomorph e htarget hfrontier
      (show (1 / 2 : ℝ) < 1 by norm_num)
  let u := e.source.piecewise (fun z => Real.log ‖e z‖) (fun _ => 0)
  have hne (z : ℂ) (hz : z ∈ cthickening δ (frontier e.source)) (hzs : z ∈ e.source) :
      e z ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hnorm z hz hzs))
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hzs : z ∈ e.source
    · have huc : ContinuousAt (fun z => Real.log ‖e z‖) z :=
        ((e.continuousOn_toFun z hzs).continuousAt (e.open_source.mem_nhds hzs)).norm.log
          (norm_ne_zero_iff.mpr (hne z hz hzs))
      have heq : u =ᶠ[𝓝 z] fun z => Real.log ‖e z‖ := by
        filter_upwards [e.open_source.mem_nhds hzs] with w hw
        exact piecewise_eq_of_mem e.source _ _ hw
      exact (huc.congr_of_eventuallyEq heq).continuousWithinAt
    · by_cases hzf : z ∈ frontier e.source
      · exact (continuousAt_piecewise_log_norm_of_unit_disk_homeomorph e
        htarget hzf).continuousWithinAt
      · have hzc : z ∉ closure e.source := by
          intro hzcl
          apply hzf
          rw [e.open_source.frontier_eq]
          exact ⟨hzcl, hzs⟩
        have heq : u =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzc] with w hw
          exact piecewise_eq_of_notMem e.source _ _ (fun hws => hw (subset_closure hws))
        exact (continuousAt_const.congr_of_eventuallyEq heq).continuousWithinAt
  · intro z hz
    by_cases hzs : z ∈ e.source
    · rw [piecewise_eq_of_mem e.source _ _ hzs]
      have hnorm1 : ‖e z‖ < 1 := mem_ball_zero_iff.mp (htarget ▸ e.map_source hzs)
      have hnormpos : 0 < ‖e z‖ := norm_pos_iff.mpr (hne z hz hzs)
      have hlognonpos : Real.log ‖e z‖ ≤ 0 := Real.log_nonpos hnormpos.le hnorm1.le
      rw [abs_of_nonpos hlognonpos]
      have hlow := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) (hnorm z hz hzs).le
      have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      rw [hhalf] at hlow
      linarith
    · rw [piecewise_eq_of_notMem e.source _ _ hzs, abs_zero]
      exact Real.log_nonneg (by norm_num)
  · intro z hz
    have hz' : z ∈ cthickening δ (frontier e.source) :=
      thickening_subset_cthickening δ (frontier e.source) hz.1
    exact (he.analyticOnNhd e.open_source z hz.2).harmonicAt_log_norm (hne z hz' hz.2)

end Complex

end

end

section

noncomputable section

open Set Filter Metric InnerProductSpace
open DifferentialGeometry.Analysis
open scoped Topology ContDiff

namespace Complex

theorem exists_log_norm_boundary_growth_of_buffered_disk
    (W f : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hWsource : W.source = ball (0 : ℂ) r)
    (hW : ContDiffOn ℝ ∞ W W.source) (hWi : ContDiffOn ℝ ∞ W.symm W.target)
    (hfsource : f.source = W '' ball (0 : ℂ) 1)
    (hftarget : f.target = ball (0 : ℂ) 1)
    (hf : DifferentiableOn ℂ f f.source) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ p ∈ frontier f.source,
      ∀ z ∈ f.source ∩ ball p ε, |Real.log ‖f z‖| ≤ C * dist z p := by
  classical
  let U := f.source
  let K := frontier U
  let g : ℂ → ℝ := fun y => ‖W.symm y‖ ^ 2 - 1
  let u : ℂ → ℝ := U.piecewise (fun z => Real.log ‖f z‖) (fun _ => 0)
  obtain ⟨hUopen, hcompact, hclosure, hfrontier, hKt, hKft, _⟩ :=
    buffered_disk_image_geometry W hr hWsource
  have hKcompact : IsCompact K := by
    apply hcompact.of_isClosed_subset isClosed_frontier
    rw [← hclosure]
    simpa only [K, U, hfsource] using (frontier_subset_closure (s := W '' ball (0 : ℂ) 1))
  have hKtarget : K ⊆ W.target := by simpa only [K, U, hfsource, hfrontier] using hKft
  obtain ⟨hgs, hgle, hgreg⟩ := buffered_disk_image_defining_function W hr hWsource hW hWi
  have hzero : ∀ p ∈ K, g p = 0 := by
    intro p hp
    exact (hgreg p (by simpa only [K, U, hfsource] using hp)).1
  have hreg : ∀ p ∈ K, gradient g p ≠ 0 := by
    intro p hp hgrad
    have hn := (hgreg p (by simpa only [K, U, hfsource] using hp)).2
    apply hn
    ext v
    have h := inner_gradient_left (f := g) (x := p) (y := v)
    rw [hgrad, inner_zero_left] at h
    exact h.symm
  obtain ⟨δg, ρ, hδg, hρ, hsphere⟩ :=
    exists_uniform_strict_exterior_ball_on_compact_regular_level W.open_target
      (hgs.of_le (by decide)) hKcompact hKtarget hzero hreg
  obtain ⟨δu, hδu, huc, hubound, huh⟩ :=
    exists_bounded_harmonic_log_norm_collar f hftarget hKcompact hf
  let δ := min δg δu / 2
  have hδ : 0 < δ := half_pos (lt_min hδg hδu)
  have hδg' : δ < δg := by dsimp only [δ]; linarith [min_le_left δg δu]
  have hδu' : δ < δu := by dsimp only [δ]; linarith [min_le_right δg δu]
  let gap := Real.sqrt (ρ ^ 2 + δ ^ 2 / 2) - ρ
  have hgap : 0 < gap := by
    dsimp only [gap]
    apply sub_pos.mpr
    exact (Real.lt_sqrt hρ.le).mpr (by nlinarith)
  let C := Real.log 2 / Real.log ((ρ + gap) / ρ) / ρ
  have hlog : 0 < Real.log ((ρ + gap) / ρ) :=
    Real.log_pos ((one_lt_div hρ).mpr (by linarith))
  have hM : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hC : 0 ≤ C := div_nonneg (div_nonneg hM hlog.le) hρ.le
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro p hp z hz
  let a := p + ρ • (‖gradient g p‖⁻¹ • gradient g p)
  have ha : dist a p = ρ := (hsphere p hp).1
  have hcap : closedBall p δ ⊆ cthickening δu K :=
    (closedBall_subset_closedBall hδu'.le).trans (closedBall_subset_cthickening hp δu)
  have hcapOpen : ball p δ ⊆ thickening δu K := by
    intro y hy
    apply mem_thickening_iff.mpr
    exact ⟨p, hp, (mem_ball.mp hy).trans hδu'⟩
  have hsep (y : ℂ) (hy : y ∈ closure U ∩ closedBall p δ) :
      ρ ^ 2 + dist y p ^ 2 / 2 ≤ ‖y - a‖ ^ 2 := by
    have hyg : g y ≤ 0 := hgle y (by simpa only [U, hfsource] using hy.1)
    simpa only [dist_eq_norm, a, g] using (hsphere p hp).2 y
      (mem_ball.mpr ((mem_closedBall.mp hy.2).trans_lt hδg')) hyg
  have hext (y : ℂ) (hy : y ∈ closure U ∩ closedBall p δ) : ρ ≤ ‖y - a‖ := by
    have h := hsep y hy
    nlinarith [norm_nonneg (y - a), sq_nonneg (dist y p)]
  have hrim (y : ℂ) (hy : y ∈ closure U ∩ sphere p δ) : ρ + gap ≤ ‖y - a‖ := by
    have h := hsep y ⟨hy.1, sphere_subset_closedBall hy.2⟩
    rw [mem_sphere.mp hy.2] at h
    dsimp only [gap]
    rw [add_sub_cancel]
    exact (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, h⟩
  have hclcap : closure (U ∩ ball p δ) ⊆ cthickening δu K :=
    (closure_minimal (inter_subset_right.trans ball_subset_closedBall)
      isClosed_closedBall).trans hcap
  have hharm : HarmonicOnNhd u (U ∩ ball p δ) := by
    intro y hy
    have heq : u =ᶠ[𝓝 y] fun z => Real.log ‖f z‖ := by
      filter_upwards [f.open_source.mem_nhds hy.1] with x hx
      exact piecewise_eq_of_mem U _ _ hx
    exact (harmonicAt_congr_nhds heq).mpr (huh y ⟨hcapOpen hy.2, hy.1⟩)
  have hu0 (y : ℂ) (hy : y ∈ frontier U ∩ closedBall p δ) : u y = 0 := by
    have hnot : y ∉ U := (f.open_source.frontier_eq ▸ hy.1).2
    exact piecewise_eq_of_notMem U _ _ hnot
  have hub (y : ℂ) (hy : y ∈ closure U ∩ sphere p δ) : |u y| ≤ Real.log 2 :=
    hubound y (hcap (sphere_subset_closedBall hy.2))
  have hcompare := abs_le_logarithmic_boundary_barrier f.open_source hρ hgap hM
    (huc.mono hclcap) hharm hu0 hub hext hrim z (subset_closure hz)
  have hzs : z ∈ f.source := hz.1
  rw [piecewise_eq_of_mem f.source _ _ hzs] at hcompare
  have hznorm : 0 < ‖z - a‖ := hρ.trans_le (hext z ⟨subset_closure hz.1,
    ball_subset_closedBall hz.2⟩)
  have hnormle : ‖z - a‖ ≤ ρ + dist z p := by
    have h := dist_triangle z p a
    rw [dist_comm p a, ha, dist_eq_norm z a] at h
    linarith
  have hlogle : Real.log (‖z - a‖ / ρ) ≤ dist z p / ρ := by
    have h := Real.log_le_sub_one_of_pos (div_pos hznorm hρ)
    have hd : ‖z - a‖ / ρ ≤ (ρ + dist z p) / ρ := (div_le_div_iff_of_pos_right hρ).mpr hnormle
    have he : (ρ + dist z p) / ρ - 1 = dist z p / ρ := by field_simp; ring
    linarith
  exact hcompare.trans ((mul_le_mul_of_nonneg_left hlogle (div_nonneg hM hlog.le)).trans_eq
    (by dsimp only [C]; ring))

end Complex

end

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/RiemannMapping/BoundaryGrowth.lean ======

-- ====== begin DifferentialGeometry/Topology/MetricSpace/FrontierBall.lean ======
section


section

open Set Metric

namespace DifferentialGeometry.Analysis

theorem ball_infDist_frontier_subset_of_isOpen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hfrontier : (frontier U).Nonempty) :
    ball x (infDist x (frontier U)) ⊆ U := by
  let V := ball x (infDist x (frontier U))
  have hxn : x ∉ frontier U := by
    rw [hU.frontier_eq]
    exact fun h => h.2 hx
  have hd : 0 < infDist x (frontier U) :=
    (isClosed_frontier.notMem_iff_infDist_pos hfrontier).mp hxn
  have hdis : Disjoint (frontier U) V := (disjoint_ball_infDist (x := x) (s := frontier U)).symm
  let _ : PreconnectedSpace V :=
    Subtype.preconnectedSpace (convex_ball x (infDist x (frontier U))).isPreconnected
  have hc : IsClopen (Subtype.val ⁻¹' U : Set V) := isClopen_preimage_val hU hdis
  have he : (Subtype.val ⁻¹' U : Set V) = univ := hc.eq_univ ⟨⟨x, mem_ball_self hd⟩, hx⟩
  intro y hy
  have hmem : (⟨y, hy⟩ : V) ∈ (Subtype.val ⁻¹' U : Set V) := he ▸ mem_univ _
  exact hmem

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Topology/MetricSpace/FrontierBall.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/HarmonicGradient.lean ======
section


section

noncomputable section

open Set Metric InnerProductSpace Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem norm_gradient_le_of_harmonicOnNhd_ball
    {u : ℂ → ℝ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (ball c R))
    (hbound : ∀ z ∈ ball c R, |u z| ≤ M) :
    ‖gradient u c‖ ≤ 8 * M / R := by
  have hc : c ∈ ball c R := mem_ball_self hR
  have hM : 0 ≤ M := (abs_nonneg (u c)).trans (hbound c hc)
  rcases eq_or_lt_of_le hM with hMzero | hMpos
  · have hueq : u =ᶠ[𝓝 c] (fun _ => 0) := by
      filter_upwards [ball_mem_nhds c hR] with z hz
      have hh : |u z| ≤ 0 := by simpa [← hMzero] using hbound z hz
      exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
    rw [hueq.gradient_eq]
    simp [← hMzero]
  obtain ⟨F, hF, hFu⟩ := hu.exists_analyticOnNhd_ball_re_eq
  let G : ℂ → ℂ := fun z => F (c + z) - F c
  have htranslate (z : ℂ) (hz : z ∈ ball 0 R) : c + z ∈ ball c R := by
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hz
  have hG : DifferentiableOn ℂ G (ball 0 R) := by
    intro z hz
    exact (((hF (c + z) (htranslate z hz)).differentiableAt.comp z
      ((differentiableAt_const c).add differentiableAt_id)).sub_const (F c)).differentiableWithinAt
  have hGre : MapsTo G (ball 0 R) {z : ℂ | z.re ≤ 2 * M} := by
    intro z hz
    change (F (c + z)).re - (F c).re ≤ 2 * M
    have hez : (F (c + z)).re = u (c + z) := hFu (htranslate z hz)
    have hec : (F c).re = u c := hFu hc
    rw [hez, hec]
    have h1 := (abs_le.mp (hbound (c + z) (htranslate z hz))).2
    have h2 := (abs_le.mp (hbound c hc)).1
    linarith
  have hG0 : G 0 = 0 := by simp [G]
  have hGcirc (z : ℂ) (hz : z ∈ sphere 0 (R / 2)) : ‖G z‖ ≤ 4 * M := by
    have hzn : ‖z‖ = R / 2 := by simpa only [mem_sphere, dist_zero_right] using hz
    have hzB : z ∈ ball 0 R := by rw [mem_ball_zero_iff, hzn]; linarith
    have hh := Complex.borelCaratheodory_zero (by positivity : 0 < 2 * M)
      hG hGre hR hzB hG0
    rw [hzn] at hh
    have hconst : 2 * (2 * M) * (R / 2) / (R - R / 2) = 4 * M := by
      field_simp [hR.ne']
      ring
    rwa [hconst] at hh
  have hGderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (half_pos hR) (hG.diffContOnCl_ball (closedBall_subset_ball (by linarith))) hGcirc
  have hdG : deriv G 0 = deriv F c := by
    dsimp only [G]
    rw [deriv_sub_const, deriv_comp_const_add, add_zero]
  rw [hdG] at hGderiv
  have hgrad : gradient u c = gradient (fun z => (F z).re) c :=
    (hFu.eventuallyEq_of_mem (ball_mem_nhds c hR)).gradient_eq.symm
  rw [hgrad, norm_gradient_re_eq_norm_deriv (hF c hc).differentiableAt]
  calc
    _ ≤ 4 * M / (R / 2) := hGderiv
    _ = 8 * M / R := by ring

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/HarmonicGradient.lean ======

-- ====== begin DifferentialGeometry/Analysis/Complex/RiemannMapping/LipschitzExtension.lean ======
section


section

noncomputable section

open Set Filter Metric InnerProductSpace
open DifferentialGeometry.Analysis
open scoped Topology ContDiff

namespace Complex

theorem exists_deriv_bound_of_buffered_disk
    (W f : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hWsource : W.source = ball (0 : ℂ) r)
    (hW : ContDiffOn ℝ ∞ W W.source) (hWi : ContDiffOn ℝ ∞ W.symm W.target)
    (hfsource : f.source = W '' ball (0 : ℂ) 1)
    (hftarget : f.target = ball (0 : ℂ) 1)
    (hf : DifferentiableOn ℂ f f.source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ f.source, ‖deriv f z‖ ≤ B := by
  let U := f.source
  let K := frontier U
  obtain ⟨hUopen, hcompact, hclosure, hfrontier, hKt, hKft, _⟩ :=
    buffered_disk_image_geometry W hr hWsource
  have hKcompact : IsCompact K := by
    apply hcompact.of_isClosed_subset isClosed_frontier
    rw [← hclosure]
    simpa only [K, U, hfsource] using (frontier_subset_closure (s := W '' ball (0 : ℂ) 1))
  have hKne : K.Nonempty := by
    rw [show K = frontier (W '' ball (0 : ℂ) 1) by simp only [K, U, hfsource], hfrontier]
    exact ⟨W 1, mem_image_of_mem W (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1)⟩
  obtain ⟨ε, C, hε, hC, hgrowth⟩ := exists_log_norm_boundary_growth_of_buffered_disk
    W f hr hWsource hW hWi hfsource hftarget hf
  obtain ⟨δ, hδ, hnorm⟩ := exists_norm_gt_on_cthickening_frontier_of_unit_disk_homeomorph
    f hftarget hKcompact (show (1 / 2 : ℝ) < 1 by norm_num)
  let η := min ε δ / 2
  have hη : 0 < η := half_pos (lt_min hε hδ)
  have hηε : 2 * η ≤ ε := by dsimp only [η]; linarith [min_le_left ε δ]
  have hηδ : 2 * η ≤ δ := by dsimp only [η]; linarith [min_le_right ε δ]
  have hnear (z : ℂ) (hz : z ∈ U) (hzη : infDist z K < η) : ‖deriv f z‖ ≤ 32 * C := by
    let d := infDist z K
    have hzK : z ∉ K := by
      change z ∉ frontier f.source
      rw [f.open_source.frontier_eq]
      exact fun h => h.2 hz
    have hd : 0 < d := (isClosed_frontier.notMem_iff_infDist_pos hKne).mp hzK
    obtain ⟨p, hp, hdp⟩ := hKcompact.exists_infDist_eq_dist hKne z
    have hballU : ball z (d / 2) ⊆ U :=
      (ball_subset_ball (by linarith : d / 2 ≤ d)).trans
        (ball_infDist_frontier_subset_of_isOpen f.open_source hz hKne)
    have hynear (y : ℂ) (hy : y ∈ ball z (d / 2)) : dist y p < 2 * d := by
      have h := dist_triangle y z p
      change d = dist z p at hdp
      rw [← hdp] at h
      have hdist := mem_ball.mp hy
      linarith
    have hyδ (y : ℂ) (hy : y ∈ ball z (d / 2)) : y ∈ cthickening δ K := by
      apply mem_cthickening_of_dist_le y p δ K hp
      exact (hynear y hy).le.trans (by change 2 * d ≤ δ; linarith)
    have hne (y : ℂ) (hy : y ∈ ball z (d / 2)) : f y ≠ 0 :=
      norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans
        (hnorm y (hyδ y hy) (hballU hy)))
    have hu : HarmonicOnNhd (fun y => Real.log ‖f y‖) (ball z (d / 2)) := fun y hy =>
      (hf.analyticOnNhd f.open_source y (hballU hy)).harmonicAt_log_norm (hne y hy)
    have huBound : ∀ y ∈ ball z (d / 2), |Real.log ‖f y‖| ≤ 2 * C * d := by
      intro y hy
      have h := hgrowth p hp y ⟨hballU hy, mem_ball.mpr ((hynear y hy).trans_le (by linarith))⟩
      exact h.trans ((mul_le_mul_of_nonneg_left (hynear y hy).le hC).trans_eq (by ring))
    have hgrad := norm_gradient_le_of_harmonicOnNhd_ball (half_pos hd) hu huBound
    have hgrad' : ‖gradient (fun y => Real.log ‖f y‖) z‖ ≤ 32 * C := by
      convert hgrad using 1
      field_simp
      ring
    rw [norm_deriv_eq_norm_mul_norm_gradient_log_norm
      ((hf z hz).differentiableAt (f.open_source.mem_nhds hz))
      (hne z (mem_ball_self (half_pos hd)))]
    have hn : ‖f z‖ ≤ 1 := (mem_ball_zero_iff.mp (hftarget ▸ f.map_source hz)).le
    exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (by simpa
      only [one_mul] using hgrad')
  let L := closure U ∩ {z : ℂ | η ≤ infDist z K}
  have hLcompact : IsCompact L := by
    have hclosed : IsClosed {z : ℂ | η ≤ infDist z K} :=
      isClosed_le continuous_const (continuous_infDist_pt K)
    apply hcompact.of_isClosed_subset (isClosed_closure.inter hclosed)
    intro z hz
    rw [← hclosure]
    simpa only [U, hfsource] using hz.1
  have hLU : L ⊆ U := by
    intro z hz
    by_contra hzu
    have hzK : z ∈ K := by
      change z ∈ frontier f.source
      rw [f.open_source.frontier_eq]
      exact ⟨hz.1, hzu⟩
    have hi : infDist z K = 0 := infDist_zero_of_mem hzK
    have hh : η ≤ infDist z K := hz.2
    rw [hi] at hh
    exact (not_le_of_gt hη) hh
  have hcont : ContinuousOn (deriv f) L :=
    (hf.analyticOnNhd f.open_source).deriv.continuousOn.mono hLU
  obtain ⟨B, hB⟩ := hLcompact.exists_bound_of_continuousOn hcont
  refine ⟨max (32 * C) B, (by positivity), ?_⟩
  intro z hz
  by_cases hn : infDist z K < η
  · exact (hnear z hz hn).trans (le_max_left _ _)
  · exact (hB z ⟨subset_closure hz, le_of_not_gt hn⟩).trans (le_max_right _ _)

end Complex

end

end

section

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff NNReal

namespace Complex

theorem exists_lipschitzOnWith_riemann_map_comp_of_buffered_disk
    (W f : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hWsource : W.source = ball (0 : ℂ) r)
    (hW : ContDiffOn ℝ ∞ W W.source) (hWi : ContDiffOn ℝ ∞ W.symm W.target)
    (hfsource : f.source = W '' ball (0 : ℂ) 1)
    (hftarget : f.target = ball (0 : ℂ) 1)
    (hf : DifferentiableOn ℂ f f.source) :
    ∃ C : ℝ≥0, LipschitzOnWith C (f ∘ W) (ball (0 : ℂ) 1) := by
  obtain ⟨B, hB, hfB⟩ := exists_deriv_bound_of_buffered_disk W f hr hWsource hW hWi
    hfsource hftarget hf
  have hball : closedBall (0 : ℂ) 1 ⊆ W.source := by
    rw [hWsource]
    exact closedBall_subset_ball hr
  have hcont : ContinuousOn (fderiv ℝ W) (closedBall (0 : ℂ) 1) :=
    (hW.continuousOn_fderiv_of_isOpen W.open_source (by simp)).mono hball
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
  let C : ℝ≥0 := Real.toNNReal (B * max L 0)
  have hC : (C : ℝ) = B * max L 0 := Real.coe_toNNReal _ (by positivity)
  have hdiff (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : DifferentiableAt ℝ (f ∘ W) z := by
    have hzW : W z ∈ f.source := hfsource ▸ mem_image_of_mem W hz
    have hdW := (hW.contDiffAt (W.open_source.mem_nhds (hball
      (ball_subset_closedBall hz)))).differentiableAt (by simp)
    exact (((hf _ hzW).differentiableAt (f.open_source.mem_nhds hzW)).restrictScalars ℝ).comp z hdW
  refine ⟨C, (convex_ball (0 : ℂ) 1).lipschitzOnWith_of_nnnorm_fderiv_le hdiff ?_⟩
  intro z hz
  apply NNReal.coe_le_coe.mp
  rw [coe_nnnorm, hC]
  have hzW : W z ∈ f.source := hfsource ▸ mem_image_of_mem W hz
  have hdf := (hf _ hzW).differentiableAt (f.open_source.mem_nhds hzW)
  have hdW := (hW.contDiffAt (W.open_source.mem_nhds (hball
    (ball_subset_closedBall hz)))).differentiableAt (by simp)
  rw [fderiv_comp z (hdf.restrictScalars ℝ) hdW]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  have hreal : ‖fderiv ℝ f (W z)‖ = ‖deriv f (W z)‖ := by
    rw [hdf.hasDerivAt.complexToReal_fderiv.fderiv, norm_smul]
    simp
  rw [hreal]
  exact mul_le_mul (hfB _ hzW) ((hL z (ball_subset_closedBall hz)).trans (le_max_left _ _))
    (norm_nonneg _) hB

theorem exists_continuous_closed_unit_disk_extension
    {g : ℂ → ℂ} (hg : UniformContinuousOn g (ball (0 : ℂ) 1))
    (hmap : MapsTo g (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)) :
    ∃ G : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1),
      ∀ z (hz : z ∈ ball (0 : ℂ) 1),
        (G ⟨z, ball_subset_closedBall hz⟩ : ℂ) = g z := by
  let i : ball (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := Set.inclusion ball_subset_closedBall
  have hi : Isometry i := fun _ _ => rfl
  have hd : DenseRange i := (denseRange_inclusion_iff ball_subset_closedBall).mpr (by
    rw [closure_ball (0 : ℂ) one_ne_zero])
  let g₀ : ball (0 : ℂ) 1 → ℂ := fun z => g z
  let G₀ := (hi.isUniformInducing.isDenseInducing hd).extend g₀
  have hGc : UniformContinuous G₀ :=
    uniformContinuous_uniformly_extend hi.isUniformInducing hd hg.restrict
  have heq (z : ball (0 : ℂ) 1) : G₀ (i z) = g z :=
    uniformly_extend_of_ind hi.isUniformInducing hd hg.restrict z
  have hGmap (z : closedBall (0 : ℂ) 1) : G₀ z ∈ closedBall (0 : ℂ) 1 := by
    refine hd.induction_on z (isClosed_closedBall.preimage hGc.continuous) ?_
    intro x
    rw [heq]
    exact hmap x.property
  refine ⟨⟨fun z => ⟨G₀ z, hGmap z⟩, hGc.continuous.subtype_mk _⟩, ?_⟩
  intro z hz
  exact heq ⟨z, hz⟩

theorem lipschitzWith_of_eq_on_open_unit_disk
    {g : ℂ → ℂ} {C : ℝ≥0} (hg : LipschitzOnWith C g (ball (0 : ℂ) 1))
    (G : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1))
    (heq : ∀ z (hz : z ∈ ball (0 : ℂ) 1),
      (G ⟨z, ball_subset_closedBall hz⟩ : ℂ) = g z) : LipschitzWith C G := by
  let i : ball (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := Set.inclusion ball_subset_closedBall
  have hd : DenseRange i := (denseRange_inclusion_iff ball_subset_closedBall).mpr (by
    rw [closure_ball (0 : ℂ) one_ne_zero])
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply hd.induction_on₂ (p := fun x y => dist (G x) (G y) ≤ (C : ℝ) * dist x y) ?_ ?_ x y
  · exact isClosed_le
      ((G.continuous.comp continuous_fst).dist (G.continuous.comp continuous_snd))
      (continuous_const.mul (continuous_fst.dist continuous_snd))
  · intro z w
    change dist (G (i z) : ℂ) (G (i w) : ℂ) ≤ (C : ℝ) * dist (z : ℂ) (w : ℂ)
    rw [heq z z.property, heq w w.property]
    exact hg.dist_le_mul z z.property w w.property

theorem exists_lipschitz_riemann_map_comp_extension_of_buffered_disk
    (W f : OpenPartialHomeomorph ℂ ℂ) {r : ℝ} (hr : 1 < r)
    (hWsource : W.source = ball (0 : ℂ) r)
    (hW : ContDiffOn ℝ ∞ W W.source) (hWi : ContDiffOn ℝ ∞ W.symm W.target)
    (hfsource : f.source = W '' ball (0 : ℂ) 1)
    (hftarget : f.target = ball (0 : ℂ) 1)
    (hf : DifferentiableOn ℂ f f.source) :
    ∃ (C : ℝ≥0) (G : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)),
      LipschitzWith C G ∧ ∀ z (hz : z ∈ ball (0 : ℂ) 1),
        (G ⟨z, ball_subset_closedBall hz⟩ : ℂ) = f (W z) := by
  obtain ⟨C, hC⟩ := exists_lipschitzOnWith_riemann_map_comp_of_buffered_disk
    W f hr hWsource hW hWi hfsource hftarget hf
  obtain ⟨G, hG⟩ := exists_continuous_closed_unit_disk_extension hC.uniformContinuousOn (fun z hz =>
    ball_subset_closedBall (hftarget ▸ f.map_source (hfsource ▸ mem_image_of_mem W hz)))
  exact ⟨C, G, lipschitzWith_of_eq_on_open_unit_disk hC G hG, hG⟩

end Complex

end

end
end
-- ====== end DifferentialGeometry/Analysis/Complex/RiemannMapping/LipschitzExtension.lean ======
