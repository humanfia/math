-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Convex/Proximal.lean, DifferentialGeometry/Analysis/Convex/Differentiability.lean, DifferentialGeometry/Analysis/Convex/Integral.lean, DifferentialGeometry/Analysis/Convex/Convolution.lean, DifferentialGeometry/Analysis/Integration/Integral/Convergence.lean, DifferentialGeometry/Analysis/Integration/Convolution/Derivative.lean, DifferentialGeometry/Analysis/Integration/Convolution/SecondDifference.lean, DifferentialGeometry/Analysis/Integration/Fatou.lean, DifferentialGeometry/Analysis/Convex/Distribution.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Compact
import Submission.DG.Analysis.Calculus.Taylor
import Submission.DG.Analysis.Calculus.Sard
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Submission.DG.Analysis.Calculus.SecondDifference
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Submission.DG.Analysis.Integration.Integral.LocalIntegrationByParts
import Submission.DG.Analysis.Integration.Convolution.Approximation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Convex/Proximal.lean ======
section


noncomputable section
open Set Filter
open scoped Topology

theorem ConvexOn.isMinOn_add_norm_sq_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {s : Set E} (hf : ConvexOn ℝ s f)
    {ε : ℝ} (hε : 0 < ε) (x : E) {y : E} (hy : y ∈ s) :
    IsMinOn (fun z => f z + ‖z - x‖ ^ 2 / (2 * ε)) s y ↔
      ∀ z ∈ s, inner ℝ (x - y) (z - y) ≤ ε * (f z - f y) := by
  have hnorm (z : E) (t : ℝ) :
      ‖(1 - t) • y + t • z - x‖ ^ 2 = ‖y - x‖ ^ 2 -
        2 * t * inner ℝ (x - y) (z - y) + t ^ 2 * ‖z - y‖ ^ 2 := by
    have hv : (1 - t) • y + t • z - x = (y - x) + t • (z - y) := by
      simp only [sub_smul, one_smul, smul_sub]
      abel
    rw [hv, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [show y - x = -(x - y) by abel, inner_neg_left]
    ring
  constructor
  · intro hmin z hz
    have hbound (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
        inner ℝ (x - y) (z - y) ≤ ε * (f z - f y) + t / 2 * ‖z - y‖ ^ 2 := by
      have hmem := hf.1 hy hz (sub_nonneg.mpr ht1) ht.le (by ring : 1 - t + t = 1)
      have hm := hmin hmem
      have hc := hf.2 hy hz (sub_nonneg.mpr ht1) ht.le (by ring : 1 - t + t = 1)
      simp only [smul_eq_mul] at hc
      change f y + ‖y - x‖ ^ 2 / (2 * ε) ≤
        f ((1 - t) • y + t • z) + ‖(1 - t) • y + t • z - x‖ ^ 2 / (2 * ε) at hm
      rw [hnorm] at hm
      have hm' : 2 * ε * (f y - f ((1 - t) • y + t • z)) ≤
          -2 * t * inner ℝ (x - y) (z - y) + t ^ 2 * ‖z - y‖ ^ 2 := by
        have hh := (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * ε))
        field_simp at hh
        nlinarith
      have h := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * ε)
      nlinarith
    have htend : Tendsto (fun t : ℝ => ε * (f z - f y) + t / 2 * ‖z - y‖ ^ 2)
        (𝓝[>] 0) (𝓝 (ε * (f z - f y))) := by
      have hc : Continuous (fun t : ℝ => ε * (f z - f y) + t / 2 * ‖z - y‖ ^ 2) := by fun_prop
      simpa only [zero_div, zero_mul, add_zero] using
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto htend
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with t ht ht1
    exact hbound t ht ht1.le
  · intro h z hz
    have hn := hnorm z 1
    simp only [sub_self, zero_smul, one_smul, zero_add, one_pow, one_mul] at hn
    have hs := h z hz
    change f y + ‖y - x‖ ^ 2 / (2 * ε) ≤ f z + ‖z - x‖ ^ 2 / (2 * ε)
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * ε)).mp
    field_simp
    nlinarith [sq_nonneg ‖z - y‖]

theorem ConvexOn.norm_sub_sq_le_inner_sub_of_isMinOn_add_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {s : Set E} (hf : ConvexOn ℝ s f)
    {ε : ℝ} (hε : 0 < ε) {x y p q : E} (hp : p ∈ s) (hq : q ∈ s)
    (hpx : IsMinOn (fun z => f z + ‖z - x‖ ^ 2 / (2 * ε)) s p)
    (hqy : IsMinOn (fun z => f z + ‖z - y‖ ^ 2 / (2 * ε)) s q) :
    ‖p - q‖ ^ 2 ≤ inner ℝ (x - y) (p - q) := by
  have h₁ := (hf.isMinOn_add_norm_sq_iff hε x hp).mp hpx q hq
  have h₂ := (hf.isMinOn_add_norm_sq_iff hε y hq).mp hqy p hp
  have heq : inner ℝ (x - p) (q - p) + inner ℝ (y - q) (p - q) =
      ‖p - q‖ ^ 2 - inner ℝ (x - y) (p - q) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right]
    ring
  linarith

theorem ConvexOn.lipschitzWith_of_isMinOn_add_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {s : Set E} (hf : ConvexOn ℝ s f)
    {ε : ℝ} (hε : 0 < ε) {P : E → E} (hP : ∀ x, P x ∈ s)
    (hmin : ∀ x, IsMinOn (fun z => f z + ‖z - x‖ ^ 2 / (2 * ε)) s (P x)) :
    LipschitzWith 1 P := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (hf.norm_sub_sq_le_inner_sub_of_isMinOn_add_norm_sq hε (hP x) (hP y)
    (hmin x) (hmin y)).trans (real_inner_le_norm _ _)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  nlinarith [norm_nonneg (P x - P y), norm_nonneg (x - y)]
end
end
-- ====== end DifferentialGeometry/Analysis/Convex/Proximal.lean ======

-- ====== begin DifferentialGeometry/Analysis/Convex/Differentiability.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped Topology

theorem ConvexOn.le_sub_of_hasFDerivWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} (hf : ConvexOn ℝ s f)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) {D : E →L[ℝ] ℝ}
    (hd : HasFDerivWithinAt f D s x) : D (y - x) ≤ f y - f x := by
  let γ : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have hmaps : MapsTo γ (Icc 0 1) s := fun t ht => hf.1.lineMap_mem hx hy ht
  have hg : ConvexOn ℝ (Icc 0 1) (f ∘ γ) :=
    (hf.comp_affineMap γ).subset hmaps (convex_Icc _ _)
  have hd' : HasDerivWithinAt (f ∘ γ) (D (y - x)) (Icc 0 1) 0 := by
    have hdx : HasFDerivWithinAt f D s (γ 0) := by simpa only [γ, AffineMap.lineMap_apply_zero] using hd
    exact hdx.comp_hasDerivWithinAt 0 AffineMap.hasDerivWithinAt_lineMap hmaps
  have h := hg.le_slope_of_hasDerivWithinAt (by simp) (by simp) zero_lt_one hd'
  simpa only [slope_def_field, Function.comp_apply, γ, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, sub_zero, div_one] using h

theorem ConvexOn.fderiv_fderiv_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} (hf : ConvexOn ℝ s f)
    {x : E} (hs : s ∈ 𝓝 x) (hd : DifferentiableOn ℝ f s) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  by_cases hdd : DifferentiableAt ℝ (fderiv ℝ f) x
  swap
  · simp only [fderiv_zero_of_not_differentiableAt hdd, zero_apply, le_refl]
  let γ : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x (x + v)
  have hγ (t : ℝ) : HasDerivAt γ v t := by
    simpa only [γ, add_sub_cancel_left] using
      (AffineMap.hasDerivAt_lineMap (a := x) (b := x + v) (x := t))
  let S := γ ⁻¹' interior s
  have hS : S ∈ 𝓝 (0 : ℝ) := by
    have hγ0 : γ 0 = x := AffineMap.lineMap_apply_zero _ _
    exact (hγ 0).continuousAt.preimage_mem_nhds (hγ0.symm ▸ interior_mem_nhds.mpr hs)
  have hD (t : ℝ) (ht : t ∈ S) : HasDerivAt (f ∘ γ) (fderiv ℝ f (γ t) v) t :=
    (hd.differentiableAt (mem_interior_iff_mem_nhds.mp ht)).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hconv : ConvexOn ℝ S (f ∘ γ) := (hf.subset interior_subset hf.1.interior).comp_affineMap γ
  have hmon := hconv.monotoneOn_deriv (fun t ht => (hD t ht).differentiableAt)
  have hDD : HasDerivAt (fun t : ℝ => fderiv ℝ f (γ t) v)
      (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    have hg : HasDerivAt (fun t : ℝ => fderiv ℝ f (γ t))
        (fderiv ℝ (fderiv ℝ f) x v) 0 := by
      have hh : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (γ 0) := by
        simpa only [γ, AffineMap.lineMap_apply_zero] using hdd.hasFDerivAt
      exact hh.comp_hasDerivAt 0 (hγ 0)
    simpa only [map_zero, add_zero] using hg.clm_apply (hasDerivAt_const (0 : ℝ) v)
  have heq : deriv (f ∘ γ) =ᶠ[𝓝 (0 : ℝ)] (fun t => fderiv ℝ f (γ t) v) := by
    filter_upwards [hS] with t ht
    exact (hD t ht).deriv
  have h := hmon.derivWithin_nonneg (x := (0 : ℝ))
  rw [derivWithin_of_mem_nhds hS, (hDD.congr_of_eventuallyEq heq).deriv] at h
  exact h

theorem ConvexOn.continuousWithinAt_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} (hf : ConvexOn ℝ s f)
    {x : E} (hs : s ∈ 𝓝 x) (hd : DifferentiableAt ℝ f x) :
    ContinuousWithinAt (fderiv ℝ f) {y | DifferentiableAt ℝ f y} x := by
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro δ hδ
  let D := fderiv ℝ f x
  let q : E → ℝ := fun z => f z - D z - (f x - D x)
  have hrem : ∀ᶠ z in 𝓝 x, ‖f z - f x - D (z - x)‖ ≤ (δ / 8) * ‖z - x‖ :=
    hd.hasFDerivAt.isLittleO.bound (by positivity)
  obtain ⟨r, hr, hrb⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hrem)
  have hq : ConvexOn ℝ (Metric.ball x r) q := by
    exact ((hf.sub (D.toLinearMap.concaveOn hf.1)).sub
      (concaveOn_const (f x - D x) hf.1)).subset (fun _ hz => (hrb hz).1) (convex_ball _ _)
  have hqbound : ∀ z, dist z x < r → |q z| ≤ (δ / 8) * r := by
    intro z hz
    have heq : q z = f z - f x - D (z - x) := by simp only [q, map_sub]; ring
    rw [heq, ← Real.norm_eq_abs]
    exact (hrb hz).2.trans (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hz.le) (by positivity))
  have hlip := hq.lipschitzOnWith_of_abs_le (by positivity : 0 < r / 2) hqbound
  have hradius : r - r / 2 = r / 2 := by ring
  rw [hradius] at hlip
  have hconst : 2 * (δ / 8 * r) / (r / 2) = δ / 2 := by field_simp; ring
  rw [hconst] at hlip
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (half_pos hr)), self_mem_nhdsWithin]
    with z hz hzd
  have hn := norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds hz) hlip
  have heq : fderiv ℝ q z = fderiv ℝ f z - D := by
    exact ((hzd.hasFDerivAt.sub D.hasFDerivAt).sub_const (f x - D x)).fderiv
  rw [heq] at hn
  have hn' : ‖fderiv ℝ f z - D‖ ≤ δ / 2 := by
    simpa only [Real.coe_toNNReal _ (by positivity : 0 ≤ δ / 2)] using hn
  exact lt_of_le_of_lt (by simpa only [dist_eq_norm] using hn') (half_lt_self hδ)

private theorem ae_differentiableWithinAt_fderiv_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → ℝ} {s : Set E} (hf : ConvexOn ℝ s f) (hs : IsCompact s)
    (hc : ContinuousOn f s) :
    ∀ᵐ x ∂μ.restrict (interior s),
      DifferentiableWithinAt ℝ (fderiv ℝ f) {y | DifferentiableAt ℝ f y} x := by
  by_cases hne : s.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp
  have hex (x : E) : ∃ y ∈ s, IsMinOn (fun z => f z + ‖z - x‖ ^ 2 / (2 * (1 : ℝ))) s y := by
    apply hs.exists_isMinOn hne
    exact hc.add (by fun_prop : ContinuousOn (fun z : E => ‖z - x‖ ^ 2 / (2 * (1 : ℝ))) s)
  choose P hPs hPmin using hex
  have hPlip : LipschitzWith 1 P := hf.lipschitzWith_of_isMinOn_add_norm_sq (by norm_num) hPs hPmin
  let R : E ≃L[ℝ] (E →L[ℝ] ℝ) := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv
  let Q : E → E := fun y => y + R.symm (fderiv ℝ f y)
  let D : Set E := {y | DifferentiableAt ℝ f y}
  have hinverse {y : E} (hy : y ∈ s) (hdy : DifferentiableAt ℝ f y) : P (Q y) = y := by
    have hymin : IsMinOn (fun z => f z + ‖z - Q y‖ ^ 2 / (2 * (1 : ℝ))) s y := by
      apply (hf.isMinOn_add_norm_sq_iff (by norm_num) (Q y) hy).mpr
      intro z hz
      have h := hf.le_sub_of_hasFDerivWithinAt hy hz hdy.hasFDerivAt.hasFDerivWithinAt
      simp only [Q, add_sub_cancel_left, one_mul]
      change inner ℝ ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y)) (z - y) ≤ f z - f y
      rw [InnerProductSpace.toDual_symm_apply]
      exact h
    have h := hf.norm_sub_sq_le_inner_sub_of_isMinOn_add_norm_sq (by norm_num)
      (hPs (Q y)) hy (hPmin (Q y)) hymin
    rw [sub_self, inner_zero_left] at h
    have hz : ‖P (Q y) - y‖ = 0 := by nlinarith [norm_nonneg (P (Q y) - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  have hgood := hPlip.locallyLipschitz.locallyLipschitzOn.ae_forall_hasFDerivAt_equiv
    (ν := μ) (Ω := univ) isOpen_univ rfl
  have hdiff : ∀ᵐ x ∂μ.restrict (interior s), DifferentiableAt ℝ f x :=
    ((hf.subset interior_subset hf.1.interior).locallyLipschitzOn_iff_continuousOn
      isOpen_interior).mpr (hc.mono interior_subset) |>.ae_differentiableAt isOpen_interior
  filter_upwards [ae_restrict_of_ae hgood, hdiff, ae_restrict_mem isOpen_interior.measurableSet]
    with x hx hdx hxs
  obtain ⟨A, hA⟩ := hx (Q x) (mem_univ _) (hinverse (interior_subset hxs) hdx)
  have hQc : ContinuousWithinAt Q D x :=
    continuousWithinAt_id.add (R.symm.continuousAt.comp_continuousWithinAt
      (hf.continuousWithinAt_fderiv (mem_interior_iff_mem_nhds.mp hxs) hdx))
  have hQinv : ∀ᶠ y in 𝓝[D] x, P (Q y) = y := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hxs)]
      with y hyd hys
    exact hinverse hys hyd
  have hQ : HasFDerivWithinAt Q (A.symm : E →L[ℝ] E) D x :=
    HasFDerivWithinAt.of_local_left_inverse (t := univ)
      (by simpa only [nhdsWithin_univ, ContinuousWithinAt] using hQc)
      hA.hasFDerivWithinAt hdx hQinv
  have hgradient := R.hasFDerivAt.comp_hasFDerivWithinAt x (hQ.sub (hasFDerivWithinAt_id x D))
  have heq : (R ∘ (Q - id)) = fderiv ℝ f := by
    funext y
    change R (Q y - y) = fderiv ℝ f y
    simp only [Q, add_sub_cancel_left, R.apply_symm_apply]
  rw [heq] at hgradient
  exact hgradient.differentiableWithinAt

private theorem ae_differentiableWithinAt_fderiv_of_innerProductSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → ℝ} {s : Set E} (hf : ConvexOn ℝ s f) (hs : IsOpen s) :
    ∀ᵐ x ∂μ.restrict s,
      DifferentiableWithinAt ℝ (fderiv ℝ f) {y | DifferentiableAt ℝ f y} x := by
  have hc := hf.continuousOn hs
  have hlocal (x : s) : ∃ V : Set E, IsOpen V ∧ x.1 ∈ V ∧
      ∀ᵐ y ∂μ, y ∈ V → DifferentiableWithinAt ℝ (fderiv ℝ f) {z | DifferentiableAt ℝ f z} y := by
    obtain ⟨r, hr, hrb⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds x.2)
    have hsub : Metric.closedBall x.1 (r / 2) ⊆ s :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrb
    have h := ae_differentiableWithinAt_fderiv_of_isCompact (μ := μ)
      (hf.subset hsub (convex_closedBall _ _)) (isCompact_closedBall _ _) (hc.mono hsub)
    have hh := (ae_restrict_iff' isOpen_interior.measurableSet).mp h
    refine ⟨Metric.ball x.1 (r / 2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr), ?_⟩
    filter_upwards [hh] with y hy
    exact fun hyb => hy (Metric.ball_subset_interior_closedBall hyb)
  choose V hV hxV hdiff using hlocal
  obtain ⟨S, hS, hcover⟩ := (HereditarilyLindelofSpace.isLindelof s).elim_countable_subcover
    V hV (fun x hx => mem_iUnion_of_mem ⟨x, hx⟩ (hxV ⟨x, hx⟩))
  have hcommon : ∀ᵐ y ∂μ, ∀ x ∈ S, y ∈ V x →
      DifferentiableWithinAt ℝ (fderiv ℝ f) {z | DifferentiableAt ℝ f z} y :=
    (ae_ball_iff hS).mpr (fun x _ => hdiff x)
  apply (ae_restrict_iff' hs.measurableSet).mpr
  filter_upwards [hcommon] with y hy
  intro hys
  obtain ⟨x, hx, hyV⟩ := mem_iUnion₂.mp (hcover hys)
  exact hy x hx hyV

theorem ConvexOn.ae_differentiableWithinAt_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → ℝ} {s : Set E} (hf : ConvexOn ℝ s f) :
    ∀ᵐ x ∂μ.restrict (interior s),
      DifferentiableWithinAt ℝ (fderiv ℝ f) {y | DifferentiableAt ℝ f y} x := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by simp [F])
  let g : F → ℝ := f ∘ e.symm
  let t : Set F := e.symm ⁻¹' interior s
  let _ : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have ht : IsOpen t := isOpen_interior.preimage e.symm.continuous
  have hg : ConvexOn ℝ t g :=
    (hf.subset interior_subset hf.1.interior).comp_linearMap e.symm.toLinearMap
  have ha := ae_differentiableWithinAt_fderiv_of_innerProductSpace (μ := μ.map e) hg ht
  have hb := ae_of_ae_map e.continuous.measurable.aemeasurable
    ((ae_restrict_iff' ht.measurableSet).mp ha)
  apply (ae_restrict_iff' isOpen_interior.measurableSet).mpr
  filter_upwards [hb] with x hx
  intro hxs
  have hgx := hx (by simpa only [t, mem_preimage, e.symm_apply_apply] using hxs)
  have hmaps : MapsTo e {y | DifferentiableAt ℝ f y} {z | DifferentiableAt ℝ g z} := by
    intro y hyd
    change DifferentiableAt ℝ f y at hyd
    apply e.symm.comp_right_differentiableAt_iff.mpr
    simpa only [e.symm_apply_apply] using hyd
  have hcomp := hgx.comp x e.differentiableWithinAt hmaps
  have hout := hcomp.clm_comp (differentiableWithinAt_const (e : E →L[ℝ] F))
  have heq : (fun z => (fderiv ℝ g (e z)).comp (e : E →L[ℝ] F)) = fderiv ℝ f := by
    have hge : g ∘ e = f := by funext z; simp only [g, Function.comp_apply, e.symm_apply_apply]
    funext z
    have hh := e.comp_right_fderiv (f := g) (x := z)
    rw [hge] at hh
    exact hh.symm
  change DifferentiableWithinAt ℝ (fun z => (fderiv ℝ g (e z)).comp (e : E →L[ℝ] F))
    {y | DifferentiableAt ℝ f y} x at hout
  rw [heq] at hout
  exact hout

theorem ConvexOn.alexandrov
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → ℝ} {s : Set E} (hf : ConvexOn ℝ s f) :
    ∀ᵐ x ∂μ.restrict (interior s), DifferentiableAt ℝ f x ∧
      ∃ B : E →L[ℝ] E →L[ℝ] ℝ, B.flip = B ∧
        (fun y => f y - f x - fderiv ℝ f x (y - x) - (1 / 2 : ℝ) * B (y - x) (y - x))
          =o[𝓝 x] (fun y => ‖y - x‖ ^ 2) := by
  have hlip := (hf.subset interior_subset hf.1.interior).locallyLipschitzOn isOpen_interior
  filter_upwards [hf.ae_differentiableWithinAt_fderiv (μ := μ),
    hlip.ae_differentiableAt isOpen_interior, ae_restrict_mem isOpen_interior.measurableSet]
    with x hx hdx hxs
  obtain ⟨L, U, hU, hfU⟩ := hlip hxs
  rw [isOpen_interior.nhdsWithin_eq hxs] at hU
  let A := fderivWithin ℝ (fderiv ℝ f) {y | DifferentiableAt ℝ f y} x
  let B := (1 / 2 : ℝ) • (A + A.flip)
  have hsym : B.flip = B := by
    simp only [B, ContinuousLinearMap.flip_smul, ContinuousLinearMap.flip_add,
      ContinuousLinearMap.flip_flip, add_comm]
  have hdiag (v : E) : B v v = A v v := by
    simp only [B, smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring
  have h := DifferentialGeometry.Analysis.second_order_taylor_isLittleO_of_hasFDerivWithinAt_fderiv
    hU hfU hx.hasFDerivWithinAt
  refine ⟨hdx, B, hsym, ?_⟩
  simpa only [hdiag, smul_eq_mul] using h

theorem ConvexOn.alexandrov_sub_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f g : E → ℝ} {s : Set E} (hf : ConvexOn ℝ s f)
    (hg : ContDiffOn ℝ 2 g (interior s)) :
    ∀ᵐ x ∂μ.restrict (interior s), DifferentiableAt ℝ (f - g) x ∧
      ∃ B : E →L[ℝ] E →L[ℝ] ℝ, B.flip = B ∧
        (fun y => (f - g) y - (f - g) x - fderiv ℝ (f - g) x (y - x) -
          (1 / 2 : ℝ) * B (y - x) (y - x)) =o[𝓝 x] (fun y => ‖y - x‖ ^ 2) := by
  filter_upwards [hf.alexandrov (μ := μ), ae_restrict_mem isOpen_interior.measurableSet]
    with x hx hxs
  obtain ⟨hdx, B, hB, hjet⟩ := hx
  have hgx : ContDiffAt ℝ 2 g x := (hg x hxs).contDiffAt (isOpen_interior.mem_nhds hxs)
  have hdg := hgx.differentiableAt (by norm_num)
  have hnear : ∀ᶠ y in 𝓝 x, HasFDerivAt g (fderiv ℝ g y) y :=
    (hgx.eventually (by norm_num)).mono (fun _ h => (h.differentiableAt (by norm_num)).hasFDerivAt)
  have hDD : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
    ((hgx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  let C := fderiv ℝ (fderiv ℝ g) x
  have hC : C.flip = C := by
    ext v w
    exact (second_derivative_symmetric_of_eventually_of_real hnear hDD v w).symm
  refine ⟨hdx.sub hdg, B - C, ?_, ?_⟩
  · ext v w
    change B w v - C w v = B v w - C v w
    rw [show B w v = B v w from congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A v w) hB,
      show C w v = C v w from congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A v w) hC]
  · have h := hjet.sub (DifferentialGeometry.Analysis.second_order_taylor_isLittleO hnear hDD)
    have heq : (fun y => (f - g) y - (f - g) x - fderiv ℝ (f - g) x (y - x) -
        (1 / 2 : ℝ) * (B - C) (y - x) (y - x)) =
        (fun y => f y - f x - fderiv ℝ f x (y - x) - (1 / 2 : ℝ) * B (y - x) (y - x)) -
        (fun y => g y - g x - fderiv ℝ g x (y - x) - (1 / 2 : ℝ) • C (y - x) (y - x)) := by
      funext y
      rw [fderiv_sub hdx hdg]
      simp only [Pi.sub_apply, sub_apply, smul_eq_mul]
      ring
    rw [heq]
    exact h
end
end
-- ====== end DifferentialGeometry/Analysis/Convex/Differentiability.lean ======

-- ====== begin DifferentialGeometry/Analysis/Convex/Integral.lean ======
section


noncomputable section
open MeasureTheory

theorem convexOn_integral
    {α E : Type*} [MeasurableSpace α] [AddCommMonoid E] [Module ℝ E]
    {μ : Measure α} {s : Set E} (hs : Convex ℝ s) {f : α → E → ℝ}
    (hf : ∀ᵐ z ∂μ, ConvexOn ℝ s (f z))
    (hi : ∀ x ∈ s, Integrable (fun z => f z x) μ) :
    ConvexOn ℝ s (fun x => ∫ z, f z x ∂μ) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
  calc
    _ ≤ ∫ z, a • f z x + b • f z y ∂μ := by
      apply integral_mono_ae (hi _ (hs hx hy ha hb hab))
        (((hi x hx).smul a).add ((hi y hy).smul b))
      filter_upwards [hf] with z hz
      exact hz.2 hx hy ha hb hab
    _ = _ := by
      change (∫ z, (a • (fun z => f z x)) z + (b • (fun z => f z y)) z ∂μ) = _
      rw [integral_add ((hi x hx).smul a) ((hi y hy).smul b)]
      simp only [Pi.smul_apply, integral_smul]
end
end
-- ====== end DifferentialGeometry/Analysis/Convex/Integral.lean ======

-- ====== begin DifferentialGeometry/Analysis/Convex/Convolution.lean ======
section


noncomputable section
open Set MeasureTheory
open scoped Convolution

theorem ConvexOn.convolution_left
    {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {μ : Measure E} {κ f : E → ℝ} (hf : ConvexOn ℝ univ f)
    (hκ : ∀ᵐ z ∂μ, 0 ≤ κ z)
    (hi : ConvolutionExists κ f (ContinuousLinearMap.lsmul ℝ ℝ) μ) :
    ConvexOn ℝ univ (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) := by
  apply convexOn_integral convex_univ _ (fun x _ => hi x)
  filter_upwards [hκ] with z hz
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have heq : (a • x + b • y) - z = a • (x - z) + b • (y - z) := by
    simp only [smul_sub]
    rw [sub_add_sub_comm, ← add_smul, hab, one_smul]
  change κ z * f ((a • x + b • y) - z) ≤ a * (κ z * f (x - z)) + b * (κ z * f (y - z))
  rw [heq]
  have h := mul_le_mul_of_nonneg_left (hf.2 (mem_univ (x - z)) (mem_univ (y - z)) ha hb hab) hz
  simpa only [smul_eq_mul, mul_add, mul_left_comm (κ z)] using h

theorem ConvexOn.convolution_add_quadratic
    {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {μ : Measure E} {κ f : E → ℝ} (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hf : ConvexOn ℝ univ (fun x => f x + (1 / 2 : ℝ) * B x x))
    (hκ : ∀ᵐ z ∂μ, 0 ≤ κ z) (hκi : Integrable κ μ)
    (hi : ConvolutionExists κ f (ContinuousLinearMap.lsmul ℝ ℝ) μ) :
    ConvexOn ℝ univ (fun x => (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x +
      (∫ z, κ z ∂μ) * ((1 / 2 : ℝ) * B x x)) := by
  let Q : E → ℝ := fun x => (1 / 2 : ℝ) * B x x
  have hconv (z : E) : ConvexOn ℝ univ (fun x => f (x - z) + Q x) := by
    have hbase : ConvexOn ℝ univ (fun x => f (x - z) + Q (x - z)) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      have heq : (a • x + b • y) - z = a • (x - z) + b • (y - z) := by
        simp only [smul_sub]
        rw [sub_add_sub_comm, ← add_smul, hab, one_smul]
      change f ((a • x + b • y) - z) + Q ((a • x + b • y) - z) ≤ _
      rw [heq]
      exact hf.2 (mem_univ _) (mem_univ _) ha hb hab
    let D : E →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • (B z + B.flip z)
    have hlin := (D.convexOn convex_univ).sub (concaveOn_const (Q z) convex_univ)
    apply (hbase.add hlin).congr
    intro x _
    change f (x - z) + Q (x - z) + (D x - Q z) = f (x - z) + Q x
    simp only [Q, D, map_sub, LinearMap.sub_apply, LinearMap.flip_apply,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hint (x : E) : Integrable (fun z => κ z * f (x - z)) μ := hi x
  have hi' (x : E) : Integrable (fun z => κ z * (f (x - z) + Q x)) μ := by
    have h : Integrable (fun z => κ z * f (x - z) + κ z * Q x) μ :=
      (hint x).add (hκi.mul_const (Q x))
    simpa only [mul_add] using h
  have h := convexOn_integral convex_univ
    (hκ.mono fun z hz => (hconv z).smul hz) (fun x _ => hi' x)
  apply h.congr
  intro x _
  change (∫ z, κ z * (f (x - z) + Q x) ∂μ) = _
  simp_rw [mul_add]
  rw [integral_add (hint x) (hκi.mul_const (Q x)), integral_mul_const]
  rfl

theorem ConvexOn.fderiv_fderiv_convolution_left_lower_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {κ f : E → ℝ} (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : B.flip = B)
    (hf : ConvexOn ℝ univ (fun x => f x + (1 / 2 : ℝ) * B x x))
    (hκ : ∀ᵐ z ∂μ, 0 ≤ κ z) (hκi : Integrable κ μ)
    (hκd : ContDiff ℝ 2 κ) (hκc : HasCompactSupport κ)
    (hfi : LocallyIntegrable f μ) (x v : E) :
    -(∫ z, κ z ∂μ) * B v v ≤
      fderiv ℝ (fderiv ℝ (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f)) x v v := by
  let g := κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  let m := ∫ z, κ z ∂μ
  let C := m • B
  let Q : E → ℝ := fun y => (1 / 2 : ℝ) * C y y
  have hCsym : C.flip = C := by change m • B.flip = m • B; rw [hB]
  have hQall := DifferentialGeometry.Analysis.second_order_polynomial_derivatives
    (0 : E) (0 : ℝ) (0 : E →L[ℝ] ℝ) C hCsym
  simp only [sub_zero, zero_apply, zero_add, smul_eq_mul] at hQall
  have hQ : ContDiff ℝ 2 Q := hQall.1.of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hQg : fderiv ℝ (fderiv ℝ Q) x = C := (hQall.2.2 x).2
  have hg : ContDiff ℝ 2 g := hκc.contDiff_convolution_left _ hκd hfi
  have hconv : ConvexOn ℝ univ (fun y => g y + Q y) := by
    have h := hf.convolution_add_quadratic
      ((ContinuousLinearMap.coeLM ℝ).comp B.toLinearMap) hκ hκi
      (hκc.convolutionExists_left _ hκd.continuous hfi)
    convert h using 1
    funext y
    change g y + (1 / 2 : ℝ) * (m * B y y) = g y + m * ((1 / 2 : ℝ) * B y y)
    ring
  have hnonneg := hconv.fderiv_fderiv_nonneg (x := x) Filter.univ_mem
    ((hg.add hQ).differentiable (by norm_num)).differentiableOn
  have heq : fderiv ℝ (fun y => g y + Q y) = fderiv ℝ g + fderiv ℝ Q := by
    funext y
    exact fderiv_add (hg.differentiable (by norm_num) y) (hQ.differentiable (by norm_num) y)
  have h := hnonneg v
  rw [heq, fderiv_add ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
    ((hQ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x), hQg] at h
  change 0 ≤ fderiv ℝ (fderiv ℝ g) x v v + m * B v v at h
  linarith
end
end
-- ====== end DifferentialGeometry/Analysis/Convex/Convolution.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/Convergence.lean ======
section


noncomputable section
open Filter MeasureTheory
open scoped Topology

private theorem integral_le_of_tendsto_ae_of_nonneg
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {F : ι → α → ℝ} {f : α → ℝ} {L : ℝ}
    (hFi : ∀ i, Integrable (F i) μ) (hF0 : ∀ i, 0 ≤ᵐ[μ] F i)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (f x)))
    (hint : Tendsto (fun i => ∫ x, F i x ∂μ) l (𝓝 L)) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ L := by
  have hfm : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae l (fun i => (hFi i).aestronglyMeasurable) hlim
  obtain ⟨seq, hseq⟩ := l.exists_seq_tendsto
  have hf0 : 0 ≤ᵐ[μ] f := by
    filter_upwards [hlim, ae_all_iff.mpr (fun n => hF0 (seq n))] with x hx hpos
    exact ge_of_tendsto (hx.comp hseq) (Eventually.of_forall hpos)
  have hL0 : 0 ≤ L := ge_of_tendsto hint
    (Eventually.of_forall fun i => integral_nonneg_of_ae (hF0 i))
  have hfatou : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal L := by
    calc
      _ = ∫⁻ x, liminf (fun i => ENNReal.ofReal (F i x)) l ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hlim] with x hx
        exact (ENNReal.tendsto_ofReal hx).liminf_eq.symm
      _ ≤ liminf (fun i => ∫⁻ x, ENNReal.ofReal (F i x) ∂μ) l :=
        lintegral_liminf_le' (fun i => (hFi i).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      _ = ENNReal.ofReal L := by
        simp_rw [← ofReal_integral_eq_lintegral_ofReal (hFi _) (hF0 _)]
        exact (ENNReal.tendsto_ofReal hint).liminf_eq
  have hfi : Integrable f μ := (lintegral_ofReal_ne_top_iff_integrable hfm hf0).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfatou)
  refine ⟨hfi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hf0] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff hL0).mp hfatou

theorem MeasureTheory.integrable_and_integral_le_of_tendsto_ae
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {F : ι → α → ℝ} {f g : α → ℝ} {L : ℝ}
    (hFi : ∀ i, Integrable (F i) μ) (hg : Integrable g μ)
    (hFg : ∀ i, g ≤ᵐ[μ] F i)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (f x)))
    (hint : Tendsto (fun i => ∫ x, F i x ∂μ) l (𝓝 L)) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ L := by
  have hi (i : ι) : Integrable (fun x => F i x - g x) μ := (hFi i).sub hg
  have hpos (i : ι) : 0 ≤ᵐ[μ] (fun x => F i x - g x) :=
    (hFg i).mono fun x hx => sub_nonneg.mpr hx
  have hp : ∀ᵐ x ∂μ, Tendsto (fun i => F i x - g x) l (𝓝 (f x - g x)) :=
    hlim.mono fun x hx => hx.sub_const (g x)
  have hI : Tendsto (fun i => ∫ x, F i x - g x ∂μ) l (𝓝 (L - ∫ x, g x ∂μ)) := by
    simp_rw [integral_sub (hFi _) hg]
    exact hint.sub_const _
  obtain ⟨hfg, hle⟩ := integral_le_of_tendsto_ae_of_nonneg hi hpos hp hI
  have hf : Integrable f μ := by
    have h : Integrable (fun x => (f x - g x) + g x) μ := hfg.add hg
    simpa only [sub_add_cancel] using h
  rw [integral_sub hf hg] at hle
  exact ⟨hf, by linarith⟩

theorem TendstoUniformlyOn.integral_smul
    {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    {l : Filter ι} {F : ι → α → E} {f : α → E} {w : α → ℝ}
    (h : TendstoUniformlyOn F f l (Function.support w)) (hw : Integrable w μ)
    (hFi : ∀ᶠ i in l, Integrable (fun x => w x • F i x) μ)
    (hfi : Integrable (fun x => w x • f x) μ) :
    Tendsto (fun i => ∫ x, w x • F i x ∂μ) l (𝓝 (∫ x, w x • f x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let I := ∫ x, ‖w x‖ ∂μ
  have hI : 0 ≤ I := integral_nonneg (fun x => norm_nonneg _)
  let η := ε / (I + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  filter_upwards [hFi, Metric.tendstoUniformlyOn_iff.mp h η hη] with i hi hclose
  rw [dist_eq_norm, ← integral_sub hi hfi]
  have hb (x : α) : ‖w x • F i x - w x • f x‖ ≤ η * ‖w x‖ := by
    by_cases hx : w x = 0
    · simp only [hx, zero_smul, sub_self, norm_zero, mul_zero, le_refl]
    rw [← smul_sub, norm_smul]
    have hn : ‖F i x - f x‖ ≤ η := by
      rw [norm_sub_rev]
      simpa only [dist_eq_norm] using (hclose x hx).le
    exact (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hnorm := norm_integral_le_of_norm_le (hw.norm.const_mul η) (ae_of_all μ hb)
  rw [integral_const_mul] at hnorm
  refine hnorm.trans_lt ?_
  change η * I < ε
  have heq : η * (I + 1) = ε := div_mul_cancel₀ ε (by positivity : I + 1 ≠ 0)
  nlinarith
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/Convergence.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Convolution/Derivative.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Convolution Pointwise Topology

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E}
  [SFinite mu] [mu.IsAddLeftInvariant] [mu.IsNegInvariant]

theorem HasCompactSupport.fderiv_convolution_left_apply
    {phi f : E → Real} (hsupp : HasCompactSupport phi)
    (hphi : ContDiff Real 1 phi) (hf : LocallyIntegrable f mu) (x v : E) :
    fderiv Real (phi ⋆[ContinuousLinearMap.mul Real Real, mu] f) x v =
      ((fun y ↦ fderiv Real phi y v) ⋆[ContinuousLinearMap.mul Real Real, mu] f) x := by
  have hd := (hsupp.hasFDerivAt_convolution_left
    (ContinuousLinearMap.mul Real Real) hphi hf x).fderiv
  rw [hd]
  have hI := (hsupp.fderiv Real).convolutionExists_left
    ((ContinuousLinearMap.mul Real Real).precompL E)
    (hphi.continuous_fderiv one_ne_zero) hf x
  simp only [MeasureTheory.convolution_def]
  rw [ContinuousLinearMap.integral_apply hI]
  rfl

end NormedSpace

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Convolution/Derivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Convolution/SecondDifference.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Convolution Pointwise Topology

namespace MeasureTheory

theorem Integrable.tendsto_integral_mul_centered_second_difference
    {f phi : Real → Real} (hf : Integrable f)
    (hphi : ContDiff Real 2 phi) (hsupp : HasCompactSupport phi)
    (h : Nat → Real) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    Tendsto (fun n ↦ ∫ x,
      (f (x + h n) - 2 * f x + f (x - h n)) / (h n) ^ 2 * phi x)
      atTop (𝓝 (∫ x, f x * deriv (deriv phi) x)) := by
  let g : Real → Real := fun x ↦ f (-x)
  have hgint : Integrable g := hf.comp_neg
  let F : Real → Real := phi ⋆[ContinuousLinearMap.mul Real Real] g
  have hF : ContDiff Real 2 F :=
    hsupp.contDiff_convolution_left (ContinuousLinearMap.mul Real Real)
      hphi hgint.locallyIntegrable
  have hphi_one : ContDiff Real 1 phi := hphi.of_le (by norm_num)
  have hphi_deriv_one : ContDiff Real 1 (deriv phi) := hphi.deriv'
  have hFderiv : deriv F =
      deriv phi ⋆[ContinuousLinearMap.mul Real Real] g := by
    funext x
    exact (hsupp.hasDerivAt_convolution_left (ContinuousLinearMap.mul Real Real)
      hphi_one hgint.locallyIntegrable x).deriv
  have hFsecond : deriv (deriv F) 0 = ∫ x, f x * deriv (deriv phi) x := by
    rw [hFderiv]
    have hraw := (hsupp.deriv.hasDerivAt_convolution_left
      (μ := volume) (ContinuousLinearMap.mul Real Real) hphi_deriv_one
      hgint.locallyIntegrable 0).deriv
    simpa only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply',
      g, zero_sub, neg_neg, mul_comm] using hraw
  have hFvalue : ∀ a, F a = ∫ x, f (x - a) * phi x := by
    intro a
    simp only [F, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply', g]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by simp only [neg_sub, mul_comm]
  let D : Nat → Real → Real := fun n x ↦
    (f (x + h n) - 2 * f x + f (x - h n)) / (h n) ^ 2 * phi x
  have hpair : ∀ n, (∫ x, D n x) =
      (F (h n) - 2 * F 0 + F (-h n)) / (h n) ^ 2 := by
    intro n
    have hp : Integrable (fun x ↦ f (x + h n) * phi x) := by
      have hi := (hf.comp_add_right (h n)).locallyIntegrable
      simpa only [smul_eq_mul] using
        hi.integrable_smul_right_of_hasCompactSupport hphi.continuous hsupp
    have hm : Integrable (fun x ↦ f (x - h n) * phi x) := by
      have hi := (hf.comp_sub_right (h n)).locallyIntegrable
      simpa only [smul_eq_mul] using
        hi.integrable_smul_right_of_hasCompactSupport hphi.continuous hsupp
    have hz : Integrable (fun x ↦ f x * phi x) := by
      simpa only [smul_eq_mul] using
        hf.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hphi.continuous hsupp
    calc
      (∫ x, D n x) =
          ∫ x, ((f (x + h n) * phi x - 2 * (f x * phi x)) +
            f (x - h n) * phi x) / (h n) ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ by dsimp only [D]; ring
      _ = ((∫ x, f (x + h n) * phi x) - 2 * (∫ x, f x * phi x) +
          (∫ x, f (x - h n) * phi x)) / (h n) ^ 2 := by
        have hadd := integral_add (hp.sub (hz.const_mul 2)) hm
        have hsub := integral_sub hp (hz.const_mul 2)
        simp only [Pi.sub_apply] at hadd hsub
        rw [integral_div, hadd, hsub, integral_const_mul]
      _ = _ := by
        rw [hFvalue, hFvalue, hFvalue]
        simp only [sub_zero, sub_neg_eq_add]
        ring
  have hhne : Tendsto h atTop (𝓝[≠] (0 : Real)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh, Eventually.of_forall hne⟩
  have hpairlim : Tendsto (fun n ↦ ∫ x, D n x) atTop
      (𝓝 (∫ x, f x * deriv (deriv phi) x)) := by
    have hraw := (hF.tendsto_centered_second_difference 0).comp hhne
    simp only [Function.comp_def, zero_add, zero_sub, hFsecond] at hraw
    exact hraw.congr (fun n ↦ (hpair n).symm)
  exact hpairlim

end MeasureTheory

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E}
  [SFinite mu] [mu.IsAddLeftInvariant] [mu.IsNegInvariant]

theorem MeasureTheory.Integrable.tendsto_integral_mul_directional_second_difference
    {f phi : E → Real} (hf : Integrable f mu)
    (hphi : ContDiff Real 2 phi) (hsupp : HasCompactSupport phi) (v : E)
    (h : Nat → Real) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    Tendsto (fun n ↦ ∫ x,
      (f (x + h n • v) - 2 * f x + f (x - h n • v)) / (h n) ^ 2 * phi x ∂mu)
      atTop (𝓝 (∫ x, f x * fderiv Real (fun y ↦ fderiv Real phi y v) x v ∂mu)) := by
  let g : E → Real := fun x ↦ f (-x)
  have hgint : Integrable g mu := hf.comp_neg
  let F : E → Real := phi ⋆[ContinuousLinearMap.mul Real Real, mu] g
  have hF : ContDiff Real 2 F :=
    hsupp.contDiff_convolution_left (ContinuousLinearMap.mul Real Real)
      hphi hgint.locallyIntegrable
  let psi : E → Real := fun x ↦ fderiv Real phi x v
  have hpsi : ContDiff Real 1 psi :=
    (hphi.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hpsisupp : HasCompactSupport psi := hsupp.fderiv_apply Real v
  let G : E → Real := psi ⋆[ContinuousLinearMap.mul Real Real, mu] g
  have hG : ContDiff Real 1 G :=
    hpsisupp.contDiff_convolution_left (ContinuousLinearMap.mul Real Real)
      hpsi hgint.locallyIntegrable
  have hFderiv : ∀ x, fderiv Real F x v = G x := fun x ↦
    hsupp.fderiv_convolution_left_apply (hphi.of_le (by norm_num))
      hgint.locallyIntegrable x v
  let A : Real → Real := fun t ↦ F (t • v)
  have hA : ContDiff Real 2 A := hF.comp (contDiff_id.smul_const v)
  have hAderiv : deriv A = fun t ↦ G (t • v) := by
    funext t
    have hfd : HasFDerivAt F (fderiv Real F (t • v)) (t • v) :=
      (hF.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    have hraw := (hfd.comp_hasDerivAt t ((hasDerivAt_id t).smul_const v)).deriv
    simpa only [Function.comp_def, id_eq, one_smul, hFderiv, A] using hraw
  have hAsecond : deriv (deriv A) 0 =
      ∫ x, f x * fderiv Real psi x v ∂mu := by
    rw [hAderiv]
    have hgd : HasFDerivAt G (fderiv Real G ((0 : Real) • v)) ((0 : Real) • v) :=
      (hG.differentiable one_ne_zero).differentiableAt.hasFDerivAt
    have hraw := (hgd.comp_hasDerivAt 0 ((hasDerivAt_id (0 : Real)).smul_const v)).deriv
    have hGderiv := hpsisupp.fderiv_convolution_left_apply hpsi
      hgint.locallyIntegrable (0 : E) v
    simp only [Function.comp_def, id_eq, one_smul, zero_smul] at hraw
    rw [hGderiv] at hraw
    simpa only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply',
      g, zero_sub, neg_neg, mul_comm] using hraw
  have hAvalue : ∀ a, A a = ∫ x, f (x - a • v) * phi x ∂mu := by
    intro a
    simp only [A, F, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply', g]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by simp only [neg_sub, mul_comm]
  let D : Nat → E → Real := fun n x ↦
    (f (x + h n • v) - 2 * f x + f (x - h n • v)) / (h n) ^ 2 * phi x
  have hpair : ∀ n, (∫ x, D n x ∂mu) =
      (A (h n) - 2 * A 0 + A (-h n)) / (h n) ^ 2 := by
    intro n
    have hp : Integrable (fun x ↦ f (x + h n • v) * phi x) mu := by
      have hi := (hf.comp_add_right (h n • v)).locallyIntegrable
      simpa only [smul_eq_mul] using
        hi.integrable_smul_right_of_hasCompactSupport hphi.continuous hsupp
    have hm : Integrable (fun x ↦ f (x - h n • v) * phi x) mu := by
      have hi := (hf.comp_sub_right (h n • v)).locallyIntegrable
      simpa only [smul_eq_mul] using
        hi.integrable_smul_right_of_hasCompactSupport hphi.continuous hsupp
    have hz : Integrable (fun x ↦ f x * phi x) mu := by
      simpa only [smul_eq_mul] using
        hf.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hphi.continuous hsupp
    calc
      (∫ x, D n x ∂mu) =
          ∫ x, ((f (x + h n • v) * phi x - 2 * (f x * phi x)) +
            f (x - h n • v) * phi x) / (h n) ^ 2 ∂mu := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ by dsimp only [D]; ring
      _ = ((∫ x, f (x + h n • v) * phi x ∂mu) - 2 * (∫ x, f x * phi x ∂mu) +
          (∫ x, f (x - h n • v) * phi x ∂mu)) / (h n) ^ 2 := by
        have hadd := integral_add (hp.sub (hz.const_mul 2)) hm
        have hsub := integral_sub hp (hz.const_mul 2)
        simp only [Pi.sub_apply] at hadd hsub
        rw [integral_div, hadd, hsub, integral_const_mul]
      _ = _ := by
        rw [hAvalue, hAvalue, hAvalue]
        simp only [zero_smul, sub_zero, neg_smul, sub_neg_eq_add]
        ring
  have hhne : Tendsto h atTop (𝓝[≠] (0 : Real)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh, Eventually.of_forall hne⟩
  have hraw := (hA.tendsto_centered_second_difference 0).comp hhne
  simp only [Function.comp_def, zero_add, zero_sub, hAsecond] at hraw
  exact hraw.congr (fun n ↦ (hpair n).symm)

end NormedSpace

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Convolution/SecondDifference.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Fatou.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace MeasureTheory

theorem tendsto_integral_le_integral_of_nonpos
    {A : Type*} [MeasurableSpace A] {mu : Measure A}
    {F : Nat → A → Real} {f : A → Real} {L : Real}
    (hF : ∀ n, Integrable (F n) mu) (hf : Integrable f mu)
    (hF_nonpos : ∀ n, ∀ᵐ x ∂mu, F n x ≤ 0)
    (hlim : ∀ᵐ x ∂mu, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hint : Tendsto (fun n ↦ ∫ x, F n x ∂mu) atTop (𝓝 L)) :
    L ≤ ∫ x, f x ∂mu := by
  have hall : ∀ᵐ x ∂mu, ∀ n, F n x ≤ 0 :=
    ae_all_iff.mpr hF_nonpos
  have hf_nonpos : ∀ᵐ x ∂mu, f x ≤ 0 := by
    filter_upwards [hall, hlim] with x hx hxlim
    exact le_of_tendsto hxlim (Eventually.of_forall hx)
  have hL : L ≤ 0 := le_of_tendsto hint
    (Eventually.of_forall fun n ↦ integral_nonpos_of_ae (hF_nonpos n))
  have hfatou := lintegral_liminf_le' (μ := mu) (u := atTop)
    (f := fun n x ↦ ENNReal.ofReal (-F n x))
    (fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable
      (hF n).neg.aestronglyMeasurable.aemeasurable)
  have hpoint : (fun x ↦ liminf (fun n ↦ ENNReal.ofReal (-F n x)) atTop) =ᵐ[mu]
      (fun x ↦ ENNReal.ofReal (-f x)) := by
    filter_upwards [hlim] with x hx
    exact (ENNReal.tendsto_ofReal hx.neg).liminf_eq
  have hlimint : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (-F n x) ∂mu)
      atTop (𝓝 (ENNReal.ofReal (-L))) := by
    have heq : (fun n ↦ ∫⁻ x, ENNReal.ofReal (-F n x) ∂mu) =
        (fun n ↦ ENNReal.ofReal (-(∫ x, F n x ∂mu))) := by
      funext n
      have heq := ofReal_integral_eq_lintegral_ofReal (hF n).neg
        ((hF_nonpos n).mono fun x hx ↦ neg_nonneg.mpr hx)
      simpa only [Pi.neg_apply, integral_neg] using heq.symm
    rw [heq]
    exact ENNReal.tendsto_ofReal hint.neg
  rw [lintegral_congr_ae hpoint, hlimint.liminf_eq] at hfatou
  have hfeq := ofReal_integral_eq_lintegral_ofReal hf.neg
    (hf_nonpos.mono fun x hx ↦ neg_nonneg.mpr hx)
  simp only [Pi.neg_apply, integral_neg] at hfeq
  rw [← hfeq] at hfatou
  have hreal := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hfatou
  rw [ENNReal.toReal_ofReal (neg_nonneg.mpr (integral_nonpos_of_ae hf_nonpos)),
    ENNReal.toReal_ofReal (neg_nonneg.mpr hL)] at hreal
  linarith

theorem tendsto_integral_le_integral_of_eventually_le
    {A : Type*} [MeasurableSpace A] {mu : Measure A}
    {F : Nat → A → Real} {f B : A → Real} {L : Real}
    (hF : ∀ n, Integrable (F n) mu) (hf : Integrable f mu) (hB : Integrable B mu)
    (hF_le : ∀ᶠ n in atTop, ∀ᵐ x ∂mu, F n x ≤ B x)
    (hlim : ∀ᵐ x ∂mu, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hint : Tendsto (fun n ↦ ∫ x, F n x ∂mu) atTop (𝓝 L)) :
    L ≤ ∫ x, f x ∂mu := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hF_le
  have hlimsub : ∀ᵐ x ∂mu, Tendsto (fun n ↦ F (n + N) x - B x)
      atTop (𝓝 (f x - B x)) := by
    filter_upwards [hlim] with x hx
    exact (hx.comp (tendsto_add_atTop_nat N)).sub_const (B x)
  have hintsub : Tendsto (fun n ↦ ∫ x, F (n + N) x - B x ∂mu)
      atTop (𝓝 (L - ∫ x, B x ∂mu)) := by
    have hraw := (hint.comp (tendsto_add_atTop_nat N)).sub_const (∫ x, B x ∂mu)
    apply hraw.congr
    intro n
    exact (integral_sub (hF (n + N)) hB).symm
  have hbound := tendsto_integral_le_integral_of_nonpos
    (fun n ↦ (hF (n + N)).sub hB) (hf.sub hB)
    (fun n ↦ (hN (n + N) (Nat.le_add_left N n)).mono
      fun x hx ↦ sub_nonpos.mpr hx) hlimsub hintsub
  simp only [Pi.sub_apply] at hbound
  rw [integral_sub hf hB] at hbound
  linarith

end MeasureTheory

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Fatou.lean ======

-- ====== begin DifferentialGeometry/Analysis/Convex/Distribution.lean ======
section


section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Convolution Pointwise Topology

namespace ConcaveOn

private theorem convolution_nonneg_left
    {f phi : Real → Real} (hf : ConcaveOn Real univ f)
    (hphi : Continuous phi) (hsupp : HasCompactSupport phi)
    (hphi_nonneg : ∀ x, 0 ≤ phi x) :
    ConcaveOn Real univ (phi ⋆[ContinuousLinearMap.mul Real Real] f) := by
  have hfcont : Continuous f :=
    continuousOn_univ.mp (ConcaveOn.continuousOn isOpen_univ hf)
  have hint : ∀ x : Real, Integrable (fun t ↦ phi t * f (x - t)) := by
    intro x
    simpa only [MeasureTheory.ConvolutionExistsAt, ContinuousLinearMap.mul_apply'] using
      hsupp.convolutionExists_left (ContinuousLinearMap.mul Real Real)
        hphi hfcont.locallyIntegrable x
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul, MeasureTheory.convolution_def,
    ContinuousLinearMap.mul_apply']
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint x).const_mul a) ((hint y).const_mul b)]
  apply integral_mono
    (((hint x).const_mul a).add ((hint y).const_mul b)) (hint (a * x + b * y))
  intro t
  have hconc := hf.2 (mem_univ (x - t)) (mem_univ (y - t)) ha hb hab
  simp only [smul_eq_mul] at hconc
  have harg : a * (x - t) + b * (y - t) = a * x + b * y - t := by
    calc
      _ = a * x + b * y - (a + b) * t := by ring
      _ = _ := by rw [hab, one_mul]
  rw [harg] at hconc
  calc
    _ = phi t * (a * f (x - t) + b * f (y - t)) := by
      simp only [Pi.add_apply]
      ring
    _ ≤ phi t * f (a * x + b * y - t) :=
      mul_le_mul_of_nonneg_left hconc (hphi_nonneg t)

theorem integral_mul_deriv_deriv_nonpos
    {f phi : Real → Real} (hf : ConcaveOn Real univ f)
    (hphi : ContDiff Real 2 phi) (hsupp : HasCompactSupport phi)
    (hphi_nonneg : ∀ x, 0 ≤ phi x) :
    (∫ x, f x * deriv (deriv phi) x) ≤ 0 := by
  let g : Real → Real := fun x ↦ f (-x)
  have hg : ConcaveOn Real univ g := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := hf.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
    simpa only [g, smul_eq_mul, mul_neg, ← neg_add] using h
  have hgcont : Continuous g :=
    continuousOn_univ.mp (ConcaveOn.continuousOn isOpen_univ hg)
  let F : Real → Real := phi ⋆[ContinuousLinearMap.mul Real Real] g
  have hF : ContDiff Real 2 F :=
    hsupp.contDiff_convolution_left (ContinuousLinearMap.mul Real Real)
      hphi hgcont.locallyIntegrable
  have hFconc : ConcaveOn Real univ F :=
    convolution_nonneg_left hg hphi.continuous hsupp hphi_nonneg
  have hFanti : Antitone (deriv F) :=
    antitoneOn_univ.mp (hFconc.antitoneOn_deriv
      (fun x _ ↦ (hF.differentiable (by norm_num)).differentiableAt))
  have hnonpos : deriv (deriv F) 0 ≤ 0 := hFanti.deriv_nonpos
  have hphi_one : ContDiff Real 1 phi := hphi.of_le (by norm_num)
  have hphi_deriv_one : ContDiff Real 1 (deriv phi) := by
    exact hphi.deriv'
  have hFderiv : deriv F =
      deriv phi ⋆[ContinuousLinearMap.mul Real Real] g := by
    funext x
    exact (hsupp.hasDerivAt_convolution_left (ContinuousLinearMap.mul Real Real)
      hphi_one hgcont.locallyIntegrable x).deriv
  have hFsecond : deriv (deriv F) 0 =
      (deriv (deriv phi) ⋆[ContinuousLinearMap.mul Real Real] g) 0 := by
    rw [hFderiv]
    exact (hsupp.deriv.hasDerivAt_convolution_left (ContinuousLinearMap.mul Real Real)
      hphi_deriv_one hgcont.locallyIntegrable 0).deriv
  rw [hFsecond] at hnonpos
  simpa only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply',
    zero_sub, g, neg_neg, mul_comm] using hnonpos

theorem integral_mul_deriv_deriv_le_of_centered_second_difference_tendsto_ae
    {f phi q : Real → Real} (hf : ConcaveOn Real univ f)
    (hphi : ContDiff Real 2 phi) (hsupp : HasCompactSupport phi)
    (hphi_nonneg : ∀ x, 0 ≤ phi x)
    (h : Nat → Real) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0)
    (hq : Integrable (fun x ↦ q x * phi x))
    (hlim : ∀ᵐ x ∂volume, Tendsto
      (fun n ↦ (f (x + h n) - 2 * f x + f (x - h n)) / (h n) ^ 2)
      atTop (𝓝 (q x))) :
    (∫ x, f x * deriv (deriv phi) x) ≤ ∫ x, q x * phi x := by
  have hfcont : Continuous f :=
    continuousOn_univ.mp (ConcaveOn.continuousOn isOpen_univ hf)
  let g : Real → Real := fun x ↦ f (-x)
  have hgcont : Continuous g := hfcont.comp continuous_neg
  let F : Real → Real := phi ⋆[ContinuousLinearMap.mul Real Real] g
  have hF : ContDiff Real 2 F :=
    hsupp.contDiff_convolution_left (ContinuousLinearMap.mul Real Real)
      hphi hgcont.locallyIntegrable
  have hphi_one : ContDiff Real 1 phi := hphi.of_le (by norm_num)
  have hphi_deriv_one : ContDiff Real 1 (deriv phi) := hphi.deriv'
  have hFderiv : deriv F =
      deriv phi ⋆[ContinuousLinearMap.mul Real Real] g := by
    funext x
    exact (hsupp.hasDerivAt_convolution_left (ContinuousLinearMap.mul Real Real)
      hphi_one hgcont.locallyIntegrable x).deriv
  have hFsecond : deriv (deriv F) 0 = ∫ x, f x * deriv (deriv phi) x := by
    rw [hFderiv]
    have hraw := (hsupp.deriv.hasDerivAt_convolution_left
      (μ := volume) (ContinuousLinearMap.mul Real Real) hphi_deriv_one
      hgcont.locallyIntegrable 0).deriv
    simpa only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply',
      g, zero_sub, neg_neg, mul_comm] using hraw
  have hFvalue : ∀ a, F a = ∫ x, f (x - a) * phi x := by
    intro a
    simp only [F, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply', g]
    apply integral_congr_ae
    exact Eventually.of_forall fun x ↦ by simp only [neg_sub, mul_comm]
  let D : Nat → Real → Real := fun n x ↦
    (f (x + h n) - 2 * f x + f (x - h n)) / (h n) ^ 2 * phi x
  have hDint : ∀ n, Integrable (D n) := by
    intro n
    have hcont : Continuous (D n) := by
      dsimp only [D]
      fun_prop
    exact hcont.integrable_of_hasCompactSupport hsupp.mul_left
  have hDnonpos : ∀ n, ∀ x, D n x ≤ 0 := by
    intro n x
    have hconc := hf.2 (mem_univ (x + h n)) (mem_univ (x - h n))
      (show (0 : Real) ≤ 1 / 2 by norm_num)
      (show (0 : Real) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hconc
    have hmid : (1 / 2 : Real) * (x + h n) + 1 / 2 * (x - h n) = x := by ring
    rw [hmid] at hconc
    have hnum : f (x + h n) - 2 * f x + f (x - h n) ≤ 0 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg (h n))) (hphi_nonneg x)
  have hpair : ∀ n, (∫ x, D n x) =
      (F (h n) - 2 * F 0 + F (-h n)) / (h n) ^ 2 := by
    intro n
    have hp : Integrable (fun x ↦ f (x + h n) * phi x) := by
      apply Continuous.integrable_of_hasCompactSupport _ hsupp.mul_left
      exact (hfcont.comp (continuous_id.add continuous_const)).mul hphi.continuous
    have hm : Integrable (fun x ↦ f (x - h n) * phi x) := by
      apply Continuous.integrable_of_hasCompactSupport _ hsupp.mul_left
      exact (hfcont.comp (continuous_id.sub continuous_const)).mul hphi.continuous
    have hz : Integrable (fun x ↦ f x * phi x) :=
      (hfcont.mul hphi.continuous).integrable_of_hasCompactSupport hsupp.mul_left
    calc
      (∫ x, D n x) =
          ∫ x, ((f (x + h n) * phi x - 2 * (f x * phi x)) +
            f (x - h n) * phi x) / (h n) ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ by dsimp only [D]; ring
      _ = ((∫ x, f (x + h n) * phi x) - 2 * (∫ x, f x * phi x) +
          (∫ x, f (x - h n) * phi x)) / (h n) ^ 2 := by
        have hadd := integral_add (hp.sub (hz.const_mul 2)) hm
        have hsub := integral_sub hp (hz.const_mul 2)
        simp only [Pi.sub_apply] at hadd hsub
        rw [integral_div, hadd, hsub, integral_const_mul]
      _ = _ := by
        rw [hFvalue, hFvalue, hFvalue]
        simp only [sub_zero, sub_neg_eq_add]
        ring
  have hhne : Tendsto h atTop (𝓝[≠] (0 : Real)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh, Eventually.of_forall hne⟩
  have hpairlim : Tendsto (fun n ↦ ∫ x, D n x) atTop
      (𝓝 (∫ x, f x * deriv (deriv phi) x)) := by
    have hraw := (hF.tendsto_centered_second_difference 0).comp hhne
    simp only [Function.comp_def, zero_add, zero_sub, hFsecond] at hraw
    exact hraw.congr (fun n ↦ (hpair n).symm)
  apply MeasureTheory.tendsto_integral_le_integral_of_nonpos hDint hq
    (fun n ↦ Eventually.of_forall (hDnonpos n)) ?_ hpairlim
  filter_upwards [hlim] with x hx
  exact hx.mul_const (phi x)

end ConcaveOn

namespace DifferentialGeometry.Analysis

theorem integral_mul_deriv_deriv_le_of_concaveOn_sub_quadratic
    {f phi q : Real → Real} {U : Set Real} (C : Real)
    (hf : ConcaveOn Real U (fun x ↦ f x - C * x ^ 2 / 2)) (hU : IsOpen U)
    (hphi : ContDiff Real 2 phi) (hsupp : HasCompactSupport phi)
    (hsuppU : tsupport phi ⊆ U) (hphi_nonneg : ∀ x, 0 ≤ phi x)
    (h : Nat → Real) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0)
    (hq : Integrable (fun x ↦ q x * phi x))
    (hlim : ∀ᵐ x ∂volume, x ∈ U → Tendsto
      (fun n ↦ (f (x + h n) - 2 * f x + f (x - h n)) / (h n) ^ 2)
      atTop (𝓝 (q x))) :
    (∫ x, f x * deriv (deriv phi) x) ≤ ∫ x, q x * phi x := by
  classical
  obtain ⟨V, hV, hVU⟩ := compact_open_separated_add_right hsupp.isCompact hU hsuppU
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.mem_nhds_iff.mp hV
  let delta : Real := epsilon / 2
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  let K : Set Real := tsupport phi + Metric.closedBall 0 delta
  have hK : IsCompact K := hsupp.isCompact.add (isCompact_closedBall 0 delta)
  have hKU : K ⊆ U := by
    intro z hz
    rcases hz with ⟨x, hx, v, hv, rfl⟩
    apply hVU
    refine ⟨x, hx, v, hball ?_, rfl⟩
    apply Metric.mem_ball.mpr
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hv) (by dsimp only [delta]; linarith)
  have hsuppK : tsupport phi ⊆ K := by
    intro x hx
    exact ⟨x, hx, 0, Metric.mem_closedBall_self hdelta.le, add_zero x⟩
  have hshift : ∀ x ∈ tsupport phi, ∀ a : Real, |a| ≤ delta →
      x + a ∈ K ∧ x - a ∈ K := by
    intro x hx a ha
    constructor
    · exact ⟨x, hx, a, by simpa only [Metric.mem_closedBall, dist_zero_right,
        Real.norm_eq_abs] using ha, rfl⟩
    · exact ⟨x, hx, -a, by simpa only [Metric.mem_closedBall, dist_zero_right,
        Real.norm_eq_abs, abs_neg] using ha, (sub_eq_add_neg x a).symm⟩
  have hpoly : Continuous (fun x : Real ↦ C * x ^ 2 / 2) := by fun_prop
  have hfcont : ContinuousOn f U := by
    have hsum : ContinuousOn (fun x ↦ (f x - C * x ^ 2 / 2) + C * x ^ 2 / 2) U :=
      (ConcaveOn.continuousOn hU hf).add hpoly.continuousOn
    simpa only [sub_add_cancel] using hsum
  let F : Real → Real := K.indicator f
  have hFint : Integrable F :=
    (ContinuousOn.integrableOn_compact hK (hfcont.mono hKU)).integrable_indicator
      hK.measurableSet
  have hsmall : ∀ᶠ n in atTop, |h n| ≤ delta := by
    have hevent := hh (Metric.ball_mem_nhds (0 : Real) hdelta)
    filter_upwards [hevent] with n hn
    have hnabs : |h n| < delta := by
      simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hn
    exact hnabs.le
  let D : Nat → Real → Real := fun n x ↦
    (F (x + h n) - 2 * F x + F (x - h n)) / (h n) ^ 2 * phi x
  have hDint : ∀ n, Integrable (D n) := by
    intro n
    have hraw : Integrable (fun x ↦
        (F (x + h n) - 2 * F x + F (x - h n)) / (h n) ^ 2) :=
      (((hFint.comp_add_right (h n)).sub (hFint.const_mul 2)).add
        (hFint.comp_sub_right (h n))).div_const _
    simpa only [D, smul_eq_mul] using
      hraw.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hphi.continuous hsupp
  have hDevent : ∀ᶠ n in atTop, ∀ᵐ x ∂volume, D n x ≤ C * phi x := by
    filter_upwards [hsmall] with n hn
    apply Eventually.of_forall
    intro x
    by_cases hx : phi x = 0
    · simp only [D, hx, mul_zero, le_refl]
    have hxK : x ∈ tsupport phi := subset_tsupport phi hx
    have hplus := (hshift x hxK (h n) hn).1
    have hminus := (hshift x hxK (h n) hn).2
    have hconc := hf.2 (hKU hplus) (hKU hminus)
      (show (0 : Real) ≤ 1 / 2 by norm_num)
      (show (0 : Real) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hconc
    have hmid : (1 / 2 : Real) * (x + h n) + 1 / 2 * (x - h n) = x := by ring
    rw [hmid] at hconc
    have hnum : f (x + h n) - 2 * f x + f (x - h n) ≤ C * (h n) ^ 2 := by
      nlinarith [hconc]
    dsimp only [D, F]
    rw [indicator_of_mem hplus, indicator_of_mem (hsuppK hxK), indicator_of_mem hminus]
    exact mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (sq_pos_of_ne_zero (hne n))).mpr hnum) (hphi_nonneg x)
  have hDlim : ∀ᵐ x ∂volume,
      Tendsto (fun n ↦ D n x) atTop (𝓝 (q x * phi x)) := by
    filter_upwards [hlim] with x hx
    by_cases hxzero : phi x = 0
    · simpa only [D, hxzero, mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : Nat ↦ (0 : Real)) atTop (𝓝 0))
    have hxK : x ∈ tsupport phi := subset_tsupport phi hxzero
    apply ((hx (hsuppU hxK)).mul_const (phi x)).congr'
    filter_upwards [hsmall] with n hn
    have hplus := (hshift x hxK (h n) hn).1
    have hminus := (hshift x hxK (h n) hn).2
    simp only [D, F, indicator_of_mem hplus,
      indicator_of_mem (hsuppK hxK), indicator_of_mem hminus]
  have hpair := hFint.tendsto_integral_mul_centered_second_difference hphi hsupp h hh hne
  have hCint : Integrable (fun x ↦ C * phi x) :=
    (hphi.continuous.integrable_of_hasCompactSupport hsupp).const_mul C
  have hbound := MeasureTheory.tendsto_integral_le_integral_of_eventually_le
    hDint hq hCint hDevent hDlim hpair
  have heq : (∫ x, F x * deriv (deriv phi) x) =
      ∫ x, f x * deriv (deriv phi) x := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ tsupport phi
    · simp only [F, indicator_of_mem (hsuppK hx)]
    · have hx' : x ∉ tsupport (deriv phi) :=
        fun hmem ↦ hx (tsupport_deriv_subset hmem)
      simp only [deriv_of_notMem_tsupport hx', mul_zero]
  rwa [heq] at hbound

end DifferentialGeometry.Analysis

namespace ConcaveOn

theorem integral_mul_deriv_deriv_le_of_centered_second_difference_tendsto_ae_on
    {f phi q : Real → Real} {U : Set Real}
    (hf : ConcaveOn Real U f) (hU : IsOpen U)
    (hphi : ContDiff Real 2 phi) (hsupp : HasCompactSupport phi)
    (hsuppU : tsupport phi ⊆ U) (hphi_nonneg : ∀ x, 0 ≤ phi x)
    (h : Nat → Real) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0)
    (hq : Integrable (fun x ↦ q x * phi x))
    (hlim : ∀ᵐ x ∂volume, x ∈ U → Tendsto
      (fun n ↦ (f (x + h n) - 2 * f x + f (x - h n)) / (h n) ^ 2)
      atTop (𝓝 (q x))) :
    (∫ x, f x * deriv (deriv phi) x) ≤ ∫ x, q x * phi x := by
  have hfzero : ConcaveOn Real U (fun x ↦ f x - (0 : Real) * x ^ 2 / 2) := by
    simpa only [zero_mul, zero_div, sub_zero] using hf
  exact DifferentialGeometry.Analysis.integral_mul_deriv_deriv_le_of_concaveOn_sub_quadratic
    0 hfzero hU hphi hsupp hsuppU hphi_nonneg h hh hne hq hlim

end ConcaveOn

namespace DifferentialGeometry.Analysis

theorem integral_mul_fderiv_fderiv_le_of_concaveOn_sub_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
    [MeasurableSpace E] [BorelSpace E] {mu : Measure E}
    [SFinite mu] [mu.IsAddLeftInvariant] [mu.IsNegInvariant] [IsFiniteMeasureOnCompacts mu]
    {f phi q : E → Real} {U : Set E} (B : E →L[Real] E →L[Real] Real)
    (hf : ConcaveOn Real U (fun x ↦ f x - B x x / 2)) (hU : IsOpen U)
    (hphi : ContDiff Real 2 phi) (hsupp : HasCompactSupport phi)
    (hsuppU : tsupport phi ⊆ U) (hphi_nonneg : ∀ x, 0 ≤ phi x) (v : E)
    (h : Nat → Real) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0)
    (hq : Integrable (fun x ↦ q x * phi x) mu)
    (hlim : ∀ᵐ x ∂mu, x ∈ U → Tendsto
      (fun n ↦ (f (x + h n • v) - 2 * f x + f (x - h n • v)) / (h n) ^ 2)
      atTop (𝓝 (q x))) :
    (∫ x, f x * fderiv Real (fun y ↦ fderiv Real phi y v) x v ∂mu) ≤
      ∫ x, q x * phi x ∂mu := by
  classical
  obtain ⟨V, hV, hVU⟩ := compact_open_separated_add_right hsupp.isCompact hU hsuppU
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.mem_nhds_iff.mp hV
  let delta : Real := epsilon / 2
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  let K : Set E := tsupport phi + Metric.closedBall 0 delta
  have hK : IsCompact K := hsupp.isCompact.add (isCompact_closedBall 0 delta)
  have hKU : K ⊆ U := by
    intro z hz
    rcases hz with ⟨x, hx, w, hw, rfl⟩
    apply hVU
    refine ⟨x, hx, w, hball ?_, rfl⟩
    apply Metric.mem_ball.mpr
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by dsimp only [delta]; linarith)
  have hsuppK : tsupport phi ⊆ K := by
    intro x hx
    exact ⟨x, hx, 0, Metric.mem_closedBall_self hdelta.le, add_zero x⟩
  have hshift : ∀ x ∈ tsupport phi, ∀ w : E, ‖w‖ ≤ delta →
      x + w ∈ K ∧ x - w ∈ K := by
    intro x hx w hw
    constructor
    · exact ⟨x, hx, w, by simpa only [Metric.mem_closedBall, dist_zero_right] using hw, rfl⟩
    · exact ⟨x, hx, -w, by simpa only [Metric.mem_closedBall, dist_zero_right,
        norm_neg] using hw, (sub_eq_add_neg x w).symm⟩
  have hpoly : Continuous (fun x : E ↦ B x x / 2) := by fun_prop
  have hfcont : ContinuousOn f U := by
    have hsum : ContinuousOn (fun x ↦ (f x - B x x / 2) + B x x / 2) U :=
      (ConcaveOn.continuousOn hU hf).add hpoly.continuousOn
    simpa only [sub_add_cancel] using hsum
  let F : E → Real := K.indicator f
  have hFint : Integrable F mu :=
    (ContinuousOn.integrableOn_compact hK (hfcont.mono hKU)).integrable_indicator
      hK.measurableSet
  have hsmall : ∀ᶠ n in atTop, ‖h n • v‖ ≤ delta := by
    have hvec : Tendsto (fun n ↦ h n • v) atTop (𝓝 (0 : E)) := by
      simpa only [zero_smul] using hh.smul_const v
    have hevent := hvec (Metric.ball_mem_nhds (0 : E) hdelta)
    filter_upwards [hevent] with n hn
    have hnorm : ‖h n • v‖ < delta := by
      simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hn
    exact hnorm.le
  let D : Nat → E → Real := fun n x ↦
    (F (x + h n • v) - 2 * F x + F (x - h n • v)) / (h n) ^ 2 * phi x
  have hDint : ∀ n, Integrable (D n) mu := by
    intro n
    have hraw : Integrable (fun x ↦
        (F (x + h n • v) - 2 * F x + F (x - h n • v)) / (h n) ^ 2) mu :=
      (((hFint.comp_add_right (h n • v)).sub (hFint.const_mul 2)).add
        (hFint.comp_sub_right (h n • v))).div_const _
    simpa only [D, smul_eq_mul] using
      hraw.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hphi.continuous hsupp
  have hDevent : ∀ᶠ n in atTop, ∀ᵐ x ∂mu, D n x ≤ B v v * phi x := by
    filter_upwards [hsmall] with n hn
    apply Eventually.of_forall
    intro x
    by_cases hx : phi x = 0
    · simp only [D, hx, mul_zero, le_refl]
    have hxK : x ∈ tsupport phi := subset_tsupport phi hx
    have hplus := (hshift x hxK (h n • v) hn).1
    have hminus := (hshift x hxK (h n • v) hn).2
    have hconc := hf.2 (hKU hplus) (hKU hminus)
      (show (0 : Real) ≤ 1 / 2 by norm_num)
      (show (0 : Real) ≤ 1 / 2 by norm_num) (by norm_num)
    have hmid : (1 / 2 : Real) • (x + h n • v) + (1 / 2 : Real) • (x - h n • v) = x := by
      module
    rw [hmid] at hconc
    simp only [smul_eq_mul, map_add, map_sub, map_smul,
      add_apply, sub_apply, smul_apply] at hconc
    have hnum : f (x + h n • v) - 2 * f x + f (x - h n • v) ≤
        B v v * (h n) ^ 2 := by nlinarith [hconc]
    dsimp only [D, F]
    rw [indicator_of_mem hplus, indicator_of_mem (hsuppK hxK), indicator_of_mem hminus]
    exact mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (sq_pos_of_ne_zero (hne n))).mpr hnum) (hphi_nonneg x)
  have hDlim : ∀ᵐ x ∂mu,
      Tendsto (fun n ↦ D n x) atTop (𝓝 (q x * phi x)) := by
    filter_upwards [hlim] with x hx
    by_cases hxzero : phi x = 0
    · simpa only [D, hxzero, mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : Nat ↦ (0 : Real)) atTop (𝓝 0))
    have hxK : x ∈ tsupport phi := subset_tsupport phi hxzero
    apply ((hx (hsuppU hxK)).mul_const (phi x)).congr'
    filter_upwards [hsmall] with n hn
    have hplus := (hshift x hxK (h n • v) hn).1
    have hminus := (hshift x hxK (h n • v) hn).2
    simp only [D, F, indicator_of_mem hplus,
      indicator_of_mem (hsuppK hxK), indicator_of_mem hminus]
  have hpair := hFint.tendsto_integral_mul_directional_second_difference
    hphi hsupp v h hh hne
  have hBint : Integrable (fun x ↦ B v v * phi x) mu :=
    (hphi.continuous.integrable_of_hasCompactSupport hsupp).const_mul (B v v)
  have hbound := MeasureTheory.tendsto_integral_le_integral_of_eventually_le
    hDint hq hBint hDevent hDlim hpair
  have heq : (∫ x, F x * fderiv Real (fun y ↦ fderiv Real phi y v) x v ∂mu) =
      ∫ x, f x * fderiv Real (fun y ↦ fderiv Real phi y v) x v ∂mu := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ tsupport phi
    · simp only [F, indicator_of_mem (hsuppK hx)]
    · have hx' : x ∉ tsupport (fun y ↦ fderiv Real phi y v) :=
        fun hmem ↦ hx (tsupport_fderiv_apply_subset Real v hmem)
      simp only [fderiv_of_notMem_tsupport Real hx', zero_apply, mul_zero]
  rwa [heq] at hbound

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Convolution

private theorem integral_hessian_apply_le_of_integral_identity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {u : E → ℝ} (A : E →L[ℝ] E →L[ℝ] ℝ) (hA : A.flip = A)
    (hu : ConvexOn ℝ univ (fun x => u x + (1 / 2 : ℝ) * A x x))
    {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ᵐ x ∂μ, (B x).flip = B x ∧ ∃ p : E →L[ℝ] ℝ,
      (fun y => u y - u x - p (y - x) - (1 / 2 : ℝ) * B x (y - x) (y - x))
        =o[𝓝 x] (fun y => ‖y - x‖ ^ 2))
    {Ω : Set E} (hΩ : IsOpen Ω)
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) (hφ0 : ∀ x, 0 ≤ φ x)
    {V : E → E} (hV : ContinuousOn V Ω)
    {K : E → ℝ} (hK : Continuous K) (hKc : HasCompactSupport K)
    (hidentity : ∀ g : E → ℝ, ContDiff ℝ 2 g →
      (∫ x, fderiv ℝ (fderiv ℝ g) x (V x) (V x) * φ x ∂μ) = ∫ x, g x * K x ∂μ) :
    Integrable (fun x => B x (V x) (V x) * φ x) μ ∧
      (∫ x, B x (V x) (V x) * φ x ∂μ) ≤ ∫ x, u x * K x ∂μ := by
  have huc : Continuous u := by
    have hq : Continuous (fun x => (1 / 2 : ℝ) * A x x) := by fun_prop
    have h : Continuous (fun x => (u x + (1 / 2 : ℝ) * A x x) - (1 / 2 : ℝ) * A x x) :=
      (continuousOn_univ.mp (hu.continuousOn isOpen_univ)).sub hq
    simpa only [add_sub_cancel_right] using h
  let χ : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  let κ := χ.normed μ
  have hκd : ContDiff ℝ 2 κ := χ.contDiff_normed
  have hκc : HasCompactSupport κ := χ.hasCompactSupport_normed
  have hκ0 : ∀ x, 0 ≤ κ x := χ.nonneg_normed
  have hκm : ∫ x, κ x ∂μ = 1 := χ.integral_normed
  let k : ℝ → E → ℝ := fun r z => (r ^ Module.finrank ℝ E)⁻¹ * κ (r⁻¹ • z)
  let g : ℝ → E → ℝ := fun r => k r ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u
  have hkd (r : ℝ) : ContDiff ℝ 2 (k r) :=
    contDiff_const.mul (hκd.comp (contDiff_const.smul contDiff_id))
  have hkc {r : ℝ} (hr : 0 < r) : HasCompactSupport (k r) := by
    have h : HasCompactSupport (fun z : E => κ (r⁻¹ • z)) :=
      hκc.comp_homeomorph (Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero hr.ne')).unit)
    exact h.mul_left
  have hkm {r : ℝ} (hr : 0 < r) : ∫ x, k r x ∂μ = 1 := by
    dsimp only [k]
    rw [integral_const_mul, μ.integral_comp_inv_smul_of_nonneg κ hr.le, hκm]
    simp only [smul_eq_mul, mul_one, inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]
  have hg {r : ℝ} (hr : 0 < r) : ContDiff ℝ 2 (g r) :=
    (hkc hr).contDiff_convolution_left _ (hkd r) huc.locallyIntegrable
  have hlow {r : ℝ} (hr : 0 < r) (x : E) :
      -A (V x) (V x) ≤ fderiv ℝ (fderiv ℝ (g r)) x (V x) (V x) := by
    have hk0 : ∀ᵐ z ∂μ, 0 ≤ k r z := ae_of_all μ fun z =>
      mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) (hκ0 _)
    have h := hu.fderiv_fderiv_convolution_left_lower_bound A hA hk0
      ((hkd r).continuous.integrable_of_hasCompactSupport (hkc hr))
      (hkd r) (hkc hr) huc.locallyIntegrable x (V x)
    simpa only [hkm hr, neg_one_mul] using h
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hrt : Tendsto r atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hr⟩
  have huni := DifferentialGeometry.Analysis.tendstoLocallyUniformly_convolution_rescale
    (μ := μ) hκ0 (hκc.isCompact.isBounded.subset (subset_tsupport κ)) hκm huc
  have hKuni : TendstoUniformlyOn g u (𝓝[>] (0 : ℝ)) (Function.support K) :=
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKc.isCompact).mp
      huni.tendstoLocallyUniformlyOn).mono (subset_tsupport K)
  have hgi : ∀ᶠ t in 𝓝[>] (0 : ℝ), Integrable (fun x => K x • g t x) μ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hK.smul (hg ht).continuous).integrable_of_hasCompactSupport hKc.smul_right
  have hui : Integrable (fun x => K x • u x) μ :=
    (hK.smul huc).integrable_of_hasCompactSupport hKc.smul_right
  have hI := hKuni.integral_smul (hK.integrable_of_hasCompactSupport hKc) hgi hui
  have hIBP (n : ℕ) : (∫ x, fderiv ℝ (fderiv ℝ (g (r n))) x (V x) (V x) * φ x ∂μ) =
      ∫ x, g (r n) x * K x ∂μ := hidentity _ (hg (hr n))
  have hint : Tendsto (fun n => ∫ x, fderiv ℝ (fderiv ℝ (g (r n))) x (V x) (V x) * φ x ∂μ)
      atTop (𝓝 (∫ x, u x * K x ∂μ)) := by
    simp_rw [hIBP]
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using hI.comp hrt
  have hFi (n : ℕ) : Integrable (fun x => fderiv ℝ (fderiv ℝ (g (r n))) x (V x) (V x) * φ x) μ := by
    have hc : ContinuousOn (fun x => fderiv ℝ (fderiv ℝ (g (r n))) x (V x) (V x)) Ω :=
      ((((hg (hr n)).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).continuousOn.clm_apply
        hV).clm_apply hV
    exact ((hc.mul hφ.continuousOn).continuous_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hφs)).integrable_of_hasCompactSupport hφc.mul_left
  have hlower : Integrable (fun x => -A (V x) (V x) * φ x) μ := by
    have hc : ContinuousOn (fun x => -A (V x) (V x) * φ x) Ω :=
      (((A.continuous.comp_continuousOn hV).clm_apply hV).neg).mul hφ.continuousOn
    exact (hc.continuous_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hφs)).integrable_of_hasCompactSupport hφc.mul_left
  have hbound (n : ℕ) : (fun x => -A (V x) (V x) * φ x) ≤ᵐ[μ]
      (fun x => fderiv ℝ (fderiv ℝ (g (r n))) x (V x) (V x) * φ x) :=
    ae_of_all μ fun x => mul_le_mul_of_nonneg_right (hlow (hr n) x) (hφ0 x)
  have hlim : ∀ᵐ x ∂μ, Tendsto
      (fun n => fderiv ℝ (fderiv ℝ (g (r n))) x (V x) (V x) * φ x)
      atTop (𝓝 (B x (V x) (V x) * φ x)) := by
    filter_upwards [hB] with x hx
    obtain ⟨hsym, p, hp⟩ := hx
    have ht := DifferentialGeometry.Analysis.tendsto_fderiv_fderiv_convolution_rescale_of_isLittleO
      hκd hκc hκm huc.locallyIntegrable hsym hp
    have heval : Continuous (fun D : E →L[ℝ] E →L[ℝ] ℝ => D (V x) (V x)) := by fun_prop
    exact ((heval.tendsto (B x)).comp (ht.comp hrt)).mul_const _
  exact MeasureTheory.integrable_and_integral_le_of_tendsto_ae hFi hlower hbound hlim hint

theorem ConvexOn.integral_hessian_vector_field_le
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) {u : E → ℝ} (A : E →L[ℝ] E →L[ℝ] ℝ) (hA : A.flip = A)
    (hu : ConvexOn ℝ univ (fun x => u x + (1 / 2 : ℝ) * A x x))
    {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ᵐ x ∂μ, (B x).flip = B x ∧ ∃ p : E →L[ℝ] ℝ,
      (fun y => u y - u x - p (y - x) - (1 / 2 : ℝ) * B x (y - x) (y - x))
        =o[𝓝 x] (fun y => ‖y - x‖ ^ 2))
    {Ω : Set E} (hΩ : IsOpen Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) (hφ0 : ∀ x, 0 ≤ φ x)
    {V : E → E} (hV : ContDiffOn ℝ 2 V Ω) :
    Integrable (fun x => B x (V x) (V x) * φ x) μ ∧
      (∫ x, B x (V x) (V x) * φ x ∂μ) ≤
        ∑ i, ∑ j, ∫ x, u x * fderiv ℝ
          (fderiv ℝ (fun y => b.repr (V y) i * b.repr (V y) j * φ y)) x (b j) (b i) ∂μ := by
  let : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have huc : Continuous u := by
    have hq : Continuous (fun x => (1 / 2 : ℝ) * A x x) := by fun_prop
    have h : Continuous (fun x => (u x + (1 / 2 : ℝ) * A x x) - (1 / 2 : ℝ) * A x x) :=
      (continuousOn_univ.mp (hu.continuousOn isOpen_univ)).sub hq
    simpa only [add_sub_cancel_right] using h
  let ψ (i j : ι) : E → ℝ := fun x => b.repr (V x) i * b.repr (V x) j * φ x
  have hψs (i j : ι) : tsupport (ψ i j) ⊆ Ω := tsupport_mul_subset_right.trans hφs
  have hψ (i j : ι) : ContDiff ℝ 2 (ψ i j) :=
    ((((b.coord i).toContinuousLinearMap.contDiff.comp_contDiffOn hV).mul
      ((b.coord j).toContinuousLinearMap.contDiff.comp_contDiffOn hV)).mul
        hφ.contDiffOn).contDiff_of_tsupport_subset hΩ (hψs i j)
  have hψc (i j : ι) : HasCompactSupport (ψ i j) := hφc.mul_left
  let D (i j : ι) : E → ℝ := fun x => fderiv ℝ (fderiv ℝ (ψ i j)) x (b j) (b i)
  have hD (i j : ι) : Continuous (D i j) :=
    ((((hψ i j).fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).clm_apply continuous_const
  have hDc (i j : ι) : HasCompactSupport (D i j) :=
    (((hψc i j).fderiv ℝ).fderiv_apply ℝ (b j)).comp_left
      (g := fun C : E →L[ℝ] ℝ => C (b i)) rfl
  have hDs (i j : ι) : tsupport (D i j) ⊆ Ω :=
    ((tsupport_comp_subset (g := fun C : E →L[ℝ] ℝ => C (b i)) rfl _).trans
      ((tsupport_fderiv_apply_subset ℝ (b j)).trans (tsupport_fderiv_subset ℝ))).trans (hψs i j)
  let K : E → ℝ := fun x => ∑ i, ∑ j, D i j x
  have hK : Continuous K := continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => hD i j
  have hKc : HasCompactSupport K := by
    have h : HasCompactSupport (∑ i, ∑ j, D i j) :=
      HasCompactSupport.finset_sum (fun i _ =>
        HasCompactSupport.finset_sum (fun j _ => hDc i j))
    convert h using 1
    funext x
    simp only [K, Finset.sum_apply]
  have hsum (f : E → ℝ) (hf : Continuous f) : (∫ x, f x * K x ∂μ) =
      ∑ i, ∑ j, ∫ x, f x * D i j x ∂μ := by
    have hi (i j : ι) : Integrable (fun x => f x * D i j x) μ :=
      (hf.mul (hD i j)).integrable_of_hasCompactSupport (hDc i j).mul_left
    simp only [K, Finset.mul_sum]
    rw [integral_finsetSum Finset.univ
      (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hi i j))]
    exact Finset.sum_congr rfl (fun i _ => integral_finsetSum Finset.univ (fun j _ => hi i j))
  obtain ⟨hi, hle⟩ := integral_hessian_apply_le_of_integral_identity A hA hu hB
    hΩ hφ.continuous hφc hφs hφ0 hV.continuousOn hK hKc (fun f hf => by
      rw [hsum f hf.continuous]
      have h := DifferentialGeometry.Analysis.integral_fderiv_fderiv_apply_mul_eq
        (μ := μ) b hΩ (hf.differentiable (by norm_num)).differentiableOn
        (hf.fderiv_right (m := 1) (by norm_num)).locallyLipschitz.locallyLipschitzOn
        hV hV hφ hφc hφs
      have hz (x : E) (hx : x ∉ Ω) :
          fderiv ℝ (fderiv ℝ f) x (V x) (V x) * φ x = 0 := by
        rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun h => hx (hφs h)), mul_zero]
      have hDz (i j : ι) : (∫ x in Ω, f x * D i j x ∂μ) = ∫ x, f x * D i j x ∂μ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (f := D i j) (fun h => hx (hDs i j h)), mul_zero])
      change (∫ x in Ω, fderiv ℝ (fderiv ℝ f) x (V x) (V x) * φ x ∂μ) =
        ∑ i, ∑ j, ∫ x in Ω, f x * D i j x ∂μ at h
      simpa only [setIntegral_eq_integral_of_forall_compl_eq_zero hz, hDz] using h)
  exact ⟨hi, hle.trans_eq (hsum u huc)⟩

theorem ConvexOn.integral_hessian_apply_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {u : E → ℝ} (A : E →L[ℝ] E →L[ℝ] ℝ) (hA : A.flip = A)
    (hu : ConvexOn ℝ univ (fun x => u x + (1 / 2 : ℝ) * A x x))
    {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ᵐ x ∂μ, (B x).flip = B x ∧ ∃ p : E →L[ℝ] ℝ,
      (fun y => u y - u x - p (y - x) - (1 / 2 : ℝ) * B x (y - x) (y - x))
        =o[𝓝 x] (fun y => ‖y - x‖ ^ 2))
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (v : E) :
    Integrable (fun x => B x v v * φ x) μ ∧
      (∫ x, B x v v * φ x ∂μ) ≤ ∫ x, u x * fderiv ℝ (fderiv ℝ φ) x v v ∂μ := by
  let b := Module.finBasis ℝ E
  obtain ⟨hi, hle⟩ := hu.integral_hessian_vector_field_le b A hA hB isOpen_univ hφ hφc (subset_univ _) hφ0
    (V := fun _ => v) contDiffOn_const
  have huc : Continuous u := by
    have hq : Continuous (fun x => (1 / 2 : ℝ) * A x x) := by fun_prop
    have h : Continuous (fun x => (u x + (1 / 2 : ℝ) * A x x) - (1 / 2 : ℝ) * A x x) :=
      (continuousOn_univ.mp (hu.continuousOn isOpen_univ)).sub hq
    simpa only [add_sub_cancel_right] using h
  have hcoeff (i j : Fin (Module.finrank ℝ E)) (x : E) :
      fderiv ℝ (fderiv ℝ (fun y => b.repr v i * b.repr v j * φ y)) x (b j) (b i) =
        b.repr v i * b.repr v j * fderiv ℝ (fderiv ℝ φ) x (b j) (b i) := by
    change fderiv ℝ (fderiv ℝ ((b.repr v i * b.repr v j) • φ)) x (b j) (b i) = _
    rw [fderiv_const_smul_field, fderiv_const_smul_field]
    rfl
  simp_rw [hcoeff] at hle
  have hDi (i j : Fin (Module.finrank ℝ E)) :
      Integrable (fun x => u x * (b.repr v i * b.repr v j *
        fderiv ℝ (fderiv ℝ φ) x (b j) (b i))) μ := by
    have hc : Continuous (fun x => u x * (b.repr v i * b.repr v j *
        fderiv ℝ (fderiv ℝ φ) x (b j) (b i))) := by
      exact huc.mul (continuous_const.mul
        ((((hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
          continuous_const).clm_apply continuous_const))
    have hs : HasCompactSupport (fun x => fderiv ℝ (fderiv ℝ φ) x (b j) (b i)) :=
      ((hφc.fderiv ℝ).fderiv_apply ℝ (b j)).comp_left
        (g := fun C : E →L[ℝ] ℝ => C (b i)) rfl
    exact hc.integrable_of_hasCompactSupport hs.mul_left.mul_left
  have hexp (x : E) : (∑ i, ∑ j, b.repr v i * b.repr v j *
      fderiv ℝ (fderiv ℝ φ) x (b j) (b i)) = fderiv ℝ (fderiv ℝ φ) x v v := by
    conv_rhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have heq : (∑ i, ∑ j, ∫ x, u x * (b.repr v i * b.repr v j *
      fderiv ℝ (fderiv ℝ φ) x (b j) (b i)) ∂μ) =
      ∫ x, u x * fderiv ℝ (fderiv ℝ φ) x v v ∂μ := by
    have hinner (i : Fin (Module.finrank ℝ E)) :
        (∑ j, ∫ x, u x * (b.repr v i * b.repr v j *
          fderiv ℝ (fderiv ℝ φ) x (b j) (b i)) ∂μ) =
        ∫ x, ∑ j, u x * (b.repr v i * b.repr v j *
          fderiv ℝ (fderiv ℝ φ) x (b j) (b i)) ∂μ :=
      (integral_finsetSum Finset.univ (fun j _ => hDi i j)).symm
    simp_rw [hinner]
    rw [← integral_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => hDi i j))]
    apply integral_congr_ae
    filter_upwards with x
    simpa only [Finset.mul_sum] using congrArg (fun z : ℝ => u x * z) (hexp x)
  exact ⟨hi, hle.trans_eq heq⟩

end

end
end
-- ====== end DifferentialGeometry/Analysis/Convex/Distribution.lean ======
