-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Derivative/ProductTest.lean, DifferentialGeometry/Analysis/Calculus/Derivative/RankOneDivergence.lean, DifferentialGeometry/Analysis/Calculus/Derivative/UpperContact.lean, DifferentialGeometry/Analysis/Integration/Integral/ProductComparison.lean, DifferentialGeometry/Analysis/Convex/SpacetimeDirectionalDistribution.lean, DifferentialGeometry/Analysis/Convex/SpacetimeWeightedDistribution.lean, DifferentialGeometry/Analysis/Convex/SpacetimeUpperContact.lean, DifferentialGeometry/Analysis/Integration/Integral/LipschitzProductIntegrationByParts.lean, DifferentialGeometry/Analysis/Parabolic/WeakEquation/DirectionalDrift.lean, DifferentialGeometry/Analysis/Parabolic/WeakEquation/MatrixDrift.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith
import Submission.DG.Analysis.Calculus.SecondDifference
import Mathlib.MeasureTheory.Integral.Prod
import Submission.DG.Analysis.Convex.DirectionalSecondDerivativeProduct
import Submission.DG.Analysis.Calculus.SmoothExtension.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Compactness.LocallyCompact
import Submission.DG.Analysis.Integration.Integral.Prod
import Submission.DG.Analysis.Calculus.Derivative.RankOneContraction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Derivative/ProductTest.lean ======
section


theorem HasCompactSupport.comp_prodMk_right
    {T E A : Type*} [TopologicalSpace T] [TopologicalSpace E] [Zero A]
    {φ : T × E → A} (hφ : HasCompactSupport φ) (t : T) :
    HasCompactSupport (fun x => φ (t, x)) := by
  apply (hφ.isCompact.image continuous_snd).of_isClosed_subset (isClosed_tsupport _)
  intro x hx
  exact ⟨(t, x), tsupport_comp_subset_preimage φ
    (continuous_const.prodMk continuous_id) hx, rfl⟩

theorem DifferentiableAt.fderiv_prodMk_right_apply
    {𝕜 T E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup T] [NormedSpace 𝕜 T]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {φ : T × E → F} {t : T} {x : E} (hφ : DifferentiableAt 𝕜 φ (t, x)) (v : E) :
    fderiv 𝕜 (fun y => φ (t, y)) x v = fderiv 𝕜 φ (t, x) (0, v) := by
  have heq := (hφ.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  exact congrArg (fun L => L v) heq

theorem ContDiff.fderiv_fderiv_prodMk_right_apply
    {𝕜 T E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup T] [NormedSpace 𝕜 T]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {φ : T × E → F} (hφ : ContDiff 𝕜 2 φ) (t : T) (x v : E) :
    fderiv 𝕜 (fun y => fderiv 𝕜 (fun z => φ (t, z)) y v) x v =
      fderiv 𝕜 (fun p => fderiv 𝕜 φ p (0, v)) (t, x) (0, v) := by
  have hfirst : ∀ y, fderiv 𝕜 (fun z => φ (t, z)) y v =
      fderiv 𝕜 φ (t, y) (0, v) := fun y =>
    (hφ.differentiable (by norm_num) (t, y)).fderiv_prodMk_right_apply v
  simp only [hfirst]
  have hD : ContDiff 𝕜 1 (fun p => fderiv 𝕜 φ p (0, v)) :=
    (hφ.fderiv_right (by norm_num)).clm_apply contDiff_const
  exact (hD.differentiable one_ne_zero (t, x)).fderiv_prodMk_right_apply v
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Derivative/ProductTest.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/Derivative/RankOneDivergence.lean ======
section


open scoped BigOperators Topology

namespace DifferentialGeometry.Analysis.Calculus

theorem sum_fderiv_mul_eq_of_rank_one_coefficients
    {𝕜 E ι κ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
    (e : Module.Basis ι 𝕜 E) (s : Finset κ) (a : κ → E → 𝕜) (v : κ → E)
    (C : ι → ι → E → 𝕜) (x : E) (df : E →L[𝕜] 𝕜)
    (ha : ∀ k ∈ s, DifferentiableAt 𝕜 (a k) x)
    (hC : ∀ i j, C i j =ᶠ[𝓝 x]
      fun y => ∑ k ∈ s, a k y * e.repr (v k) i * e.repr (v k) j) :
    (∑ i, ∑ j, fderiv 𝕜 (C i j) x (e i) * df (e j)) =
      ∑ k ∈ s, fderiv 𝕜 (a k) x (v k) * df (v k) := by
  have hderiv (i j : ι) (z : E) :
      fderiv 𝕜 (C i j) x z = ∑ k ∈ s,
        fderiv 𝕜 (a k) x z * e.repr (v k) i * e.repr (v k) j := by
    have hsum : HasFDerivAt
        (fun y => ∑ k ∈ s, a k y * e.repr (v k) i * e.repr (v k) j)
        (∑ k ∈ s, e.repr (v k) j •
          (e.repr (v k) i • fderiv 𝕜 (a k) x)) x := by
      exact HasFDerivAt.fun_sum fun k hk =>
        ((ha k hk).hasFDerivAt.mul_const (e.repr (v k) i)).mul_const
          (e.repr (v k) j)
    rw [(hsum.congr_of_eventuallyEq (hC i j)).fderiv]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hrepr (l : E →L[𝕜] 𝕜) (z : E) :
      (∑ i, e.repr z i * l (e i)) = l z := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg l (e.sum_repr z)
  calc
    (∑ i, ∑ j, fderiv 𝕜 (C i j) x (e i) * df (e j)) =
        ∑ i, ∑ j, ∑ k ∈ s,
          (fderiv 𝕜 (a k) x (e i) * e.repr (v k) i * e.repr (v k) j) *
            df (e j) := by
      simp_rw [hderiv, Finset.sum_mul]
    _ = ∑ k ∈ s, ∑ i, ∑ j,
        (fderiv 𝕜 (a k) x (e i) * e.repr (v k) i * e.repr (v k) j) *
          df (e j) := Finset.sum_comm_cycle
    _ = ∑ k ∈ s,
        (∑ i, e.repr (v k) i * fderiv 𝕜 (a k) x (e i)) *
          (∑ j, e.repr (v k) j * df (e j)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ k ∈ s, fderiv 𝕜 (a k) x (v k) * df (v k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hrepr, hrepr]

end DifferentialGeometry.Analysis.Calculus
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Derivative/RankOneDivergence.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/Derivative/UpperContact.lean ======
section


section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis



theorem limsup_right_slope_le_of_upper_contact
    {f F : ℝ → ℝ} {x d : ℝ} (hF : HasDerivAt F d x)
    (hle : ∀ᶠ t in 𝓝[>] x, f t ≤ F t) (heq : f x = F x) :
    limsup (fun t => (slope f x t : EReal)) (𝓝[>] x) ≤ (d : EReal) := by
  have hsl : (fun t => (slope f x t : EReal)) ≤ᶠ[𝓝[>] x]
      (fun t => (slope F x t : EReal)) := by
    filter_upwards [hle, self_mem_nhdsWithin] with t ht hxt
    apply EReal.coe_le_coe_iff.mpr
    rw [slope_def_field, slope_def_field, heq]
    exact div_le_div_of_nonneg_right (sub_le_sub_right ht _) (sub_nonneg.mpr (le_of_lt hxt))
  have ht : Tendsto (slope F x) (𝓝[>] x) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Ioi x from lt_irrefl x)).mp
      hF.hasDerivWithinAt
  exact (limsup_le_limsup hsl).trans_eq
    ((continuous_coe_real_ereal.tendsto d).comp ht).limsup_eq

end DifferentialGeometry.Analysis

end

set_option autoImplicit false

noncomputable section

open Filter
open scoped BigOperators Topology

namespace DifferentialGeometry.Analysis

theorem directional_second_difference_limit_le_of_scalar_upper_contact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {f : E → Real} {psi : Real → Real} {x : E} {q : Real} (v : E)
    (hpsi : ContDiffAt Real 2 psi 0)
    (hle : ∀ᶠ t in 𝓝 0, f (x + t • v) ≤ psi t) (heq : f x = psi 0)
    {α : Type*} {l : Filter α} [NeBot l] (h : α → Real)
    (hh : Tendsto h l (𝓝 0)) (hne : ∀ᶠ i in l, h i ≠ 0)
    (hlim : Tendsto
      (fun i ↦ (f (x + h i • v) - 2 * f x + f (x - h i • v)) / (h i) ^ 2)
      l (𝓝 q)) :
    q ≤ deriv (deriv psi) 0 := by
  have hm : Tendsto (fun i ↦ -h i) l (𝓝 0) := by
    simpa only [neg_zero] using hh.neg
  have hhne : Tendsto h l (𝓝[≠] (0 : Real)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh, hne⟩
  have hpsilim : Tendsto
      (fun i ↦ (psi (h i) - 2 * psi 0 + psi (-h i)) / (h i) ^ 2)
      l (𝓝 (deriv (deriv psi) 0)) := by
    simpa only [Function.comp_def, zero_add, zero_sub] using
      hpsi.tendsto_centered_second_difference.comp hhne
  apply le_of_tendsto_of_tendsto hlim hpsilim
  filter_upwards [hh.eventually hle, hm.eventually hle] with i hip him
  have him' : f (x - h i • v) ≤ psi (-h i) := by
    simpa only [neg_smul, ← sub_eq_add_neg] using him
  apply div_le_div_of_nonneg_right _ (sq_nonneg (h i))
  rw [heq]
  linarith

theorem sum_mul_directional_second_difference_limit_le_of_scalar_upper_contact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {f : E → Real} {x : E} {κ : Type*} (s : Finset κ)
    (a q : κ → Real) (v : κ → E) (psi : κ → Real → Real)
    (ha : ∀ k ∈ s, 0 ≤ a k) (hpsi : ∀ k ∈ s, ContDiffAt Real 2 (psi k) 0)
    (hle : ∀ k ∈ s, ∀ᶠ t in 𝓝 0, f (x + t • v k) ≤ psi k t)
    (heq : ∀ k ∈ s, f x = psi k 0)
    {α : Type*} {l : Filter α} [NeBot l] (h : α → Real)
    (hh : Tendsto h l (𝓝 0)) (hne : ∀ᶠ i in l, h i ≠ 0)
    (hlim : ∀ k ∈ s, Tendsto
      (fun i ↦ (f (x + h i • v k) - 2 * f x + f (x - h i • v k)) / (h i) ^ 2)
      l (𝓝 (q k))) :
    (∑ k ∈ s, a k * q k) ≤ ∑ k ∈ s, a k * deriv (deriv (psi k)) 0 := by
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_left
    (directional_second_difference_limit_le_of_scalar_upper_contact
      (v k) (hpsi k hk) (hle k hk) (heq k hk) h hh hne (hlim k hk)) (ha k hk)

theorem directional_second_difference_limit_le_of_upper_contact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {f psi : E → Real} {x : E} {q : Real} (hpsi : ContDiffAt Real 2 psi x)
    (hle : ∀ᶠ y in 𝓝 x, f y ≤ psi y) (heq : f x = psi x) (v : E)
    {α : Type*} {l : Filter α} [NeBot l] (h : α → Real)
    (hh : Tendsto h l (𝓝 0)) (hne : ∀ᶠ i in l, h i ≠ 0)
    (hlim : Tendsto
      (fun i ↦ (f (x + h i • v) - 2 * f x + f (x - h i • v)) / (h i) ^ 2)
      l (𝓝 q)) :
    q ≤ fderiv Real (fun y ↦ fderiv Real psi y v) x v := by
  have hline : ContDiff Real 2 (fun t : Real ↦ x + t • v) :=
    contDiff_const.add (contDiff_id.smul_const v)
  have hline_lim : Tendsto (fun t : Real ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using hline.continuous.tendsto (0 : Real)
  have hpsi_line : ContDiffAt Real 2 psi (x + (0 : Real) • v) := by
    simpa only [zero_smul, add_zero] using hpsi
  have hcomp : ContDiffAt Real 2 (fun t : Real ↦ psi (x + t • v)) 0 := by
    simpa only [Function.comp_def] using hpsi_line.comp 0 hline.contDiffAt
  have hcontact : f x = psi (x + (0 : Real) • v) := by
    simpa only [zero_smul, add_zero] using heq
  have hbound := directional_second_difference_limit_le_of_scalar_upper_contact
    v hcomp (hline_lim.eventually hle) hcontact h hh hne hlim
  rwa [hpsi.deriv_deriv_comp_affine v] at hbound

theorem sum_mul_directional_second_difference_limit_le_of_upper_contact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {f psi : E → Real} {x : E} (hpsi : ContDiffAt Real 2 psi x)
    (hle : ∀ᶠ y in 𝓝 x, f y ≤ psi y) (heq : f x = psi x)
    {κ : Type*} (s : Finset κ) (a q : κ → Real) (v : κ → E)
    (ha : ∀ k ∈ s, 0 ≤ a k)
    {α : Type*} {l : Filter α} [NeBot l] (h : α → Real)
    (hh : Tendsto h l (𝓝 0)) (hne : ∀ᶠ i in l, h i ≠ 0)
    (hlim : ∀ k ∈ s, Tendsto
      (fun i ↦ (f (x + h i • v k) - 2 * f x + f (x - h i • v k)) / (h i) ^ 2)
      l (𝓝 (q k))) :
    (∑ k ∈ s, a k * q k) ≤
      ∑ k ∈ s, a k * fderiv Real (fun y ↦ fderiv Real psi y (v k)) x (v k) := by
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_left
    (directional_second_difference_limit_le_of_upper_contact
      hpsi hle heq (v k) h hh hne (hlim k hk)) (ha k hk)

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Derivative/UpperContact.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/ProductComparison.lean ======
section


namespace MeasureTheory

theorem integrable_prod_and_integral_le_of_fiber_integral_le
    {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    {ν : Measure T} {μ : Measure X} [SFinite ν] [SFinite μ]
    {F G H : T × X → ℝ} (hFmeas : AEStronglyMeasurable F (ν.prod μ))
    (hG : Integrable G (ν.prod μ)) (hH : Integrable H (ν.prod μ))
    (hF : ∀ᵐ t ∂ν, Integrable (fun x => F (t, x)) μ)
    (hFG : ∀ᵐ p ∂ν.prod μ, F p ≤ G p)
    (hHF : ∀ᵐ t ∂ν, (∫ x, H (t, x) ∂μ) ≤ ∫ x, F (t, x) ∂μ) :
    Integrable F (ν.prod μ) ∧ (∫ p, H p ∂ν.prod μ) ≤ ∫ p, F p ∂ν.prod μ := by
  have hmajor : Integrable
      (fun t => 2 * (∫ x, ‖G (t, x)‖ ∂μ) - ∫ x, H (t, x) ∂μ) ν :=
    (hG.integral_norm_prod_left.const_mul 2).sub hH.integral_prod_left
  have hnorm : Integrable (fun t => ∫ x, ‖F (t, x)‖ ∂μ) ν := by
    apply hmajor.mono' hFmeas.norm.integral_prod_right'
    filter_upwards [hF, hG.prod_right_ae, Measure.ae_ae_of_ae_prod hFG, hHF] with t ht htG htFG htHF
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg (F (t, x)))]
    have hbound : (∫ x, ‖F (t, x)‖ ∂μ) ≤
        ∫ x, 2 * ‖G (t, x)‖ - F (t, x) ∂μ := by
      apply integral_mono_ae ht.norm ((htG.norm.const_mul 2).sub ht)
      filter_upwards [htFG] with x hx
      change ‖F (t, x)‖ ≤ 2 * ‖G (t, x)‖ - F (t, x)
      have hGnorm : G (t, x) ≤ ‖G (t, x)‖ := le_abs_self _
      rw [Real.norm_eq_abs]
      apply abs_le.mpr
      constructor
      · linarith [norm_nonneg (G (t, x))]
      · linarith
    rw [integral_sub (htG.norm.const_mul 2) ht, integral_const_mul] at hbound
    linarith
  have hFprod : Integrable F (ν.prod μ) := (integrable_prod_iff hFmeas).mpr ⟨hF, hnorm⟩
  refine ⟨hFprod, ?_⟩
  rw [integral_prod H hH, integral_prod F hFprod]
  exact integral_mono_ae hH.integral_prod_left hFprod.integral_prod_left hHF

end MeasureTheory
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/ProductComparison.lean ======

-- ====== begin DifferentialGeometry/Analysis/Convex/SpacetimeDirectionalDistribution.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus

theorem integrable_mul_and_integral_mul_spatial_fderiv_fderiv_le_of_concaveOn_sub_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure ℝ} {μ : Measure E}
    [IsFiniteMeasureOnCompacts ν] [Measure.IsAddHaarMeasure μ]
    {f φ q : ℝ × E → ℝ} {S : Set ℝ} {U : Set E}
    (hfcont : ContinuousOn f (S ×ˢ U)) (hU : IsOpen U)
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - B x x / 2))
    (hqmeas : Measurable q) (hφ : ContDiff ℝ 2 φ) (hφsupp : HasCompactSupport φ)
    (hφSU : tsupport φ ⊆ S ×ˢ U) (hφnonneg : ∀ p, 0 ≤ φ p)
    (v : E) (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0)
    (hslice : ∀ t ∈ S, ∀ᵐ x ∂μ, x ∈ U → Tendsto
      (fun n => (f (t, x + h n • v) - 2 * f (t, x) + f (t, x - h n • v)) /
        (h n) ^ 2) atTop (𝓝 (q (t, x))))
    (hprod : ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Tendsto
      (fun n => (f (p.1, p.2 + h n • v) - 2 * f p + f (p.1, p.2 - h n • v)) /
        (h n) ^ 2) atTop (𝓝 (q p))) :
    Integrable (fun p => q p * φ p) (ν.prod μ) ∧
      (∫ p, f p * fderiv ℝ (fun z => fderiv ℝ φ z (0, v)) p (0, v) ∂ν.prod μ) ≤
        ∫ p, q p * φ p ∂ν.prod μ := by
  let J : ℝ × E → ℝ := fun p =>
    fderiv ℝ (fun z => fderiv ℝ φ z (0, v)) p (0, v)
  have hD : ContDiff ℝ 1 (fun p => fderiv ℝ φ p (0, v)) :=
    (hφ.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hJcont : Continuous J :=
    (hD.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hJsupp : HasCompactSupport J :=
    (hφsupp.fderiv_apply ℝ (0, v)).fderiv_apply ℝ (0, v)
  have hJφ : tsupport J ⊆ tsupport φ :=
    (tsupport_fderiv_apply_subset ℝ (0, v)).trans
      (tsupport_fderiv_apply_subset ℝ (0, v))
  have hHint : Integrable (fun p => f p * J p) (ν.prod μ) := by
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right f J).trans (subset_tsupport J))).mp
    exact ContinuousOn.integrableOn_compact hJsupp.isCompact
      ((hfcont.mono (hJφ.trans hφSU)).mul hJcont.continuousOn)
  have hGint : Integrable (fun p => B v v * φ p) (ν.prod μ) :=
    (hφ.continuous.integrable_of_hasCompactSupport hφsupp).const_mul (B v v)
  have hφsliceU : ∀ t, tsupport (fun x => φ (t, x)) ⊆ U := by
    intro t x hx
    exact (hφSU (tsupport_comp_subset_preimage φ
      (continuous_const.prodMk continuous_id) hx)).2
  have hφzero : ∀ t, t ∉ S → ∀ x, φ (t, x) = 0 := by
    intro t ht x
    by_contra hx
    exact ht (hφSU (subset_tsupport φ hx)).1
  have hJzero : ∀ t, t ∉ S → ∀ x, J (t, x) = 0 := by
    intro t ht x
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    exact ht (hφSU (hJφ hx)).1
  have hresult : ∀ t ∈ S,
      Integrable (fun x => q (t, x) * φ (t, x)) μ ∧
      (∫ x, f (t, x) * J (t, x) ∂μ) ≤ ∫ x, q (t, x) * φ (t, x) ∂μ := by
    intro t ht
    have htφ : ContDiff ℝ 2 (fun x => φ (t, x)) := hφ.comp (contDiff_prodMk_right t)
    have hcmp := integrable_mul_and_integral_mul_fderiv_fderiv_le_of_concaveOn_sub_quadratic
      B (hf t ht) hU htφ (hφsupp.comp_prodMk_right t) (hφsliceU t)
      (fun x => hφnonneg (t, x)) v h hh hne (hslice t ht)
    simpa only [hφ.fderiv_fderiv_prodMk_right_apply, J] using hcmp
  have hFint : ∀ᵐ t ∂ν, Integrable (fun x => q (t, x) * φ (t, x)) μ := by
    apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ S
    · exact (hresult t ht).1
    · simpa only [hφzero t ht, mul_zero] using
        (integrable_const_iff.mpr (Or.inl rfl) : Integrable (fun _ : E => (0 : ℝ)) μ)
  have hFle : ∀ᵐ p ∂ν.prod μ, q p * φ p ≤ B v v * φ p := by
    filter_upwards [hprod] with p hp
    by_cases hpφ : φ p = 0
    · simp only [hpφ, mul_zero, le_refl]
    have hpSU := hφSU (subset_tsupport φ hpφ)
    exact mul_le_mul_of_nonneg_right
      (le_of_tendsto_second_central_difference_of_concaveOn_sub_quadratic
        B (hf p.1 hpSU.1) hU hpSU.2 v h hh hne (hp hpSU)) (hφnonneg p)
  have hHle : ∀ᵐ t ∂ν,
      (∫ x, f (t, x) * J (t, x) ∂μ) ≤ ∫ x, q (t, x) * φ (t, x) ∂μ := by
    apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ S
    · exact (hresult t ht).2
    · simp only [hφzero t ht, hJzero t ht, mul_zero, integral_zero, le_refl]
  exact MeasureTheory.integrable_prod_and_integral_le_of_fiber_integral_le
    (hqmeas.mul hφ.continuous.measurable).aestronglyMeasurable hGint hHint hFint hFle hHle

theorem exists_locallyIntegrableOn_directional_second_derivative_prod_of_concave_sub_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure ℝ} {μ : Measure E}
    [IsFiniteMeasureOnCompacts ν] [Measure.IsAddHaarMeasure μ]
    {f : ℝ × E → ℝ} {S : Set ℝ} {U : Set E}
    (hfcont : ContinuousOn f (S ×ˢ U))
    (hS : IsOpen S) (hU : IsOpen U) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - B x x / 2))
    (v : E) (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    ∃ q : ℝ × E → ℝ, Measurable q ∧ LocallyIntegrableOn q (S ×ˢ U) (ν.prod μ) ∧
      (∀ p, q p = limUnder atTop (fun n =>
        ((S ×ˢ U).indicator f (p.1, p.2 + h n • v) -
          2 * (S ×ˢ U).indicator f p +
          (S ×ˢ U).indicator f (p.1, p.2 - h n • v)) / (h n) ^ 2)) ∧
      (∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Tendsto
        (fun n => (f (p.1, p.2 + h n • v) - 2 * f p + f (p.1, p.2 - h n • v)) /
          (h n) ^ 2) atTop (𝓝 (q p))) ∧
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ S ×ˢ U →
        (∀ p, 0 ≤ φ p) →
        (∫ p, f p * fderiv ℝ (fun z => fderiv ℝ φ z (0, v)) p (0, v) ∂ν.prod μ) ≤
          ∫ p, q p * φ p ∂ν.prod μ := by
  classical
  let F : ℝ × E → ℝ := (S ×ˢ U).indicator f
  have hFmeas : Measurable F := by
    simpa only [Set.piecewise_eq_indicator, F] using
      (hfcont.measurable_piecewise (g := (0 : ℝ × E → ℝ))
        continuousOn_const (hS.prod hU).measurableSet)
  have hFconc : ∀ t ∈ S, ConcaveOn ℝ U (fun x => F (t, x) - B x x / 2) := by
    intro t ht
    apply (hf t ht).congr
    intro x hx
    simp only [F, indicator_of_mem (show (t, x) ∈ S ×ˢ U from ⟨ht, hx⟩)]
  obtain ⟨q, hqmeas, hqFeq, hsliceF, hprodF, _⟩ :=
    exists_measurable_directional_second_derivative_prod_of_concave_sub_quadratic
      (ν := ν) (μ := μ) hFmeas hS.measurableSet hU (fun _ => B) hFconc v h hh hne
  have hFind : ∀ t x, U.indicator (fun y => F (t, y)) x = F (t, x) := by
    intro t x
    by_cases hx : x ∈ U <;> simp [F, hx]
  have hqeq : ∀ p, q p = limUnder atTop (fun n =>
      ((S ×ˢ U).indicator f (p.1, p.2 + h n • v) -
        2 * (S ×ˢ U).indicator f p +
        (S ×ˢ U).indicator f (p.1, p.2 - h n • v)) / (h n) ^ 2) := by
    intro p
    simpa only [hFind, F] using hqFeq p
  have hevent : ∀ p ∈ S ×ˢ U,
      (fun n => (F (p.1, p.2 + h n • v) - 2 * F p + F (p.1, p.2 - h n • v)) /
        (h n) ^ 2) =ᶠ[atTop]
      (fun n => (f (p.1, p.2 + h n • v) - 2 * f p + f (p.1, p.2 - h n • v)) /
        (h n) ^ 2) := by
    intro p hp
    have hp' : Tendsto (fun n => p.2 + h n • v) atTop (𝓝 p.2) := by
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hh.smul_const v)
    have hm' : Tendsto (fun n => p.2 - h n • v) atTop (𝓝 p.2) := by
      simpa only [zero_smul, sub_zero] using tendsto_const_nhds.sub (hh.smul_const v)
    filter_upwards [hp'.eventually (hU.mem_nhds hp.2),
      hm'.eventually (hU.mem_nhds hp.2)] with n hn hm
    simp only [F, indicator_of_mem hp,
      indicator_of_mem (show (p.1, p.2 + h n • v) ∈ S ×ˢ U from ⟨hp.1, hn⟩),
      indicator_of_mem (show (p.1, p.2 - h n • v) ∈ S ×ˢ U from ⟨hp.1, hm⟩)]
  have hslice : ∀ t ∈ S, ∀ᵐ x ∂μ, x ∈ U → Tendsto
      (fun n => (f (t, x + h n • v) - 2 * f (t, x) + f (t, x - h n • v)) /
        (h n) ^ 2) atTop (𝓝 (q (t, x))) := by
    intro t ht
    filter_upwards [hsliceF t ht] with x hx
    intro hxU
    exact (hx hxU).congr' (hevent (t, x) ⟨ht, hxU⟩)
  have hprod : ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Tendsto
      (fun n => (f (p.1, p.2 + h n • v) - 2 * f p + f (p.1, p.2 - h n • v)) /
        (h n) ^ 2) atTop (𝓝 (q p)) := by
    filter_upwards [hprodF] with p hp
    intro hpSU
    exact (hp hpSU).congr' (hevent p hpSU)
  have hcmp : ∀ φ : ℝ × E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ S ×ˢ U → (∀ p, 0 ≤ φ p) →
      Integrable (fun p => q p * φ p) (ν.prod μ) ∧
      (∫ p, f p * fderiv ℝ (fun z => fderiv ℝ φ z (0, v)) p (0, v) ∂ν.prod μ) ≤
        ∫ p, q p * φ p ∂ν.prod μ := by
    intro φ hφ hφsupp hφSU hφnonneg
    exact integrable_mul_and_integral_mul_spatial_fderiv_fderiv_le_of_concaveOn_sub_quadratic
      hfcont hU B hf hqmeas hφ hφsupp hφSU hφnonneg v h hh hne hslice hprod
  refine ⟨q, hqmeas, ?_, hqeq, hprod, ?_⟩
  · exact MeasureTheory.locallyIntegrableOn_of_integrable_mul_contDiff (n := 2) (hS.prod hU)
      (fun φ hφ hφsupp hφSU hφnonneg => (hcmp φ hφ hφsupp hφSU hφnonneg).1)
  · intro φ hφ hφsupp hφSU hφnonneg
    exact (hcmp φ hφ hφsupp hφSU hφnonneg).2

end DifferentialGeometry.Analysis.Calculus
end
end
-- ====== end DifferentialGeometry/Analysis/Convex/SpacetimeDirectionalDistribution.lean ======

-- ====== begin DifferentialGeometry/Analysis/Convex/SpacetimeWeightedDistribution.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace DifferentialGeometry.Analysis.Calculus

theorem exists_locallyIntegrableOn_sum_directional_second_derivative_prod_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure ℝ} {μ : Measure E}
    [IsFiniteMeasureOnCompacts ν] [Measure.IsAddHaarMeasure μ]
    {κ : Type*} [Fintype κ] {f : ℝ × E → ℝ} {S : Set ℝ} {U : Set E}
    (hfcont : ContinuousOn f (S ×ˢ U))
    (hS : IsOpen S) (hU : IsOpen U) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - B x x / 2))
    (v : κ → E) (a : κ → ℝ × E → ℝ) (ha : ∀ k, ContDiffOn ℝ 2 (a k) (S ×ˢ U))
    (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    ∃ Q : ℝ × E → ℝ, Measurable Q ∧ LocallyIntegrableOn Q (S ×ˢ U) (ν.prod μ) ∧
      (∀ p, Q p = (S ×ˢ U).indicator (fun z => ∑ k, a k z * limUnder atTop (fun n =>
        ((S ×ˢ U).indicator f (z.1, z.2 + h n • v k) -
          2 * (S ×ˢ U).indicator f z +
          (S ×ˢ U).indicator f (z.1, z.2 - h n • v k)) / (h n) ^ 2)) p) ∧
      (∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Tendsto
        (fun n => ∑ k, a k p *
          ((f (p.1, p.2 + h n • v k) - 2 * f p + f (p.1, p.2 - h n • v k)) /
            (h n) ^ 2)) atTop (𝓝 (Q p))) ∧
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ S ×ˢ U →
        (∀ p, 0 ≤ φ p) → (∀ k, ∀ p ∈ tsupport φ, 0 ≤ a k p) →
        (∫ p, f p * ∑ k, fderiv ℝ
          (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
          ∫ p, Q p * φ p ∂ν.prod μ := by
  classical
  choose q hqmeas hqint hqeq hqdiff hqcmp using fun k =>
    exists_locallyIntegrableOn_directional_second_derivative_prod_of_concave_sub_quadratic
      (ν := ν) (μ := μ) hfcont hS hU B hf (v k) h hh hne
  let Q : ℝ × E → ℝ := (S ×ˢ U).indicator (fun p => ∑ k, a k p * q k p)
  have hameas : ∀ k, Measurable ((S ×ˢ U).indicator (a k)) := by
    intro k
    simpa only [Set.piecewise_eq_indicator] using
      ((ha k).continuousOn.measurable_piecewise (g := (0 : ℝ × E → ℝ))
        continuousOn_const (hS.prod hU).measurableSet)
  have hQsum : Q = fun p => ∑ k, ((S ×ˢ U).indicator (a k)) p * q k p := by
    funext p
    by_cases hp : p ∈ S ×ˢ U <;> simp [Q, hp]
  have hQmeas : Measurable Q := by
    rw [hQsum]
    exact Finset.measurable_fun_sum Finset.univ fun k _ => (hameas k).mul (hqmeas k)
  have hrawint : LocallyIntegrableOn (fun p => ∑ k, a k p * q k p)
      (S ×ˢ U) (ν.prod μ) := by
    apply (locallyIntegrableOn_iff (hS.prod hU).isLocallyClosed).mpr
    intro K hKU hK
    apply integrable_finsetSum Finset.univ
    intro k hk
    exact ((hqint k).continuousOn_mul (ha k).continuousOn
      (hS.prod hU).isLocallyClosed).integrableOn_compact_subset hKU hK
  have hQint : LocallyIntegrableOn Q (S ×ˢ U) (ν.prod μ) :=
    hrawint.congr (ae_restrict_of_forall_mem (hS.prod hU).measurableSet
      fun p hp => (indicator_of_mem hp _).symm)
  have hQdiff : ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Tendsto
      (fun n => ∑ k, a k p *
        ((f (p.1, p.2 + h n • v k) - 2 * f p + f (p.1, p.2 - h n • v k)) /
          (h n) ^ 2)) atTop (𝓝 (Q p)) := by
    filter_upwards [ae_all_iff.mpr hqdiff] with p hp
    intro hpSU
    change Tendsto _ atTop (𝓝 ((S ×ˢ U).indicator _ p))
    rw [indicator_of_mem hpSU]
    exact tendsto_finsetSum Finset.univ fun k _ => (hp k hpSU).const_mul (a k p)
  refine ⟨Q, hQmeas, hQint, ?_, hQdiff, ?_⟩
  · intro p
    simp only [Q, hqeq]
  · intro φ hφ hφsupp hφSU hφnonneg hanonneg
    let ψ : κ → ℝ × E → ℝ := fun k p => a k p * φ p
    have hψ : ∀ k, ContDiff ℝ 2 (ψ k) := by
      intro k
      obtain ⟨aExt, haExt, _, heq⟩ := exists_contDiff_compactSupport_extension_on_isCompact
        hφsupp.isCompact (hS.prod hU) hφSU (ha k)
      have hproduct : (fun p => aExt p * φ p) = ψ k := by
        funext p
        by_cases hp : p ∈ tsupport φ
        · exact congrArg (fun z => z * φ p) (heq.self_of_nhdsSet hp)
        · simp only [ψ, image_eq_zero_of_notMem_tsupport hp, mul_zero]
      exact hproduct ▸ haExt.mul hφ
    have hψsupp : ∀ k, HasCompactSupport (ψ k) := fun _ => hφsupp.mul_left
    have hψSU : ∀ k, tsupport (ψ k) ⊆ S ×ˢ U := fun _ =>
      tsupport_mul_subset_right.trans hφSU
    have hψnonneg : ∀ k, ∀ p, 0 ≤ ψ k p := by
      intro k p
      by_cases hp : φ p = 0
      · simp only [ψ, hp, mul_zero, le_refl]
      · exact mul_nonneg (hanonneg k p (subset_tsupport φ hp)) (hφnonneg p)
    let J : κ → ℝ × E → ℝ := fun k p =>
      fderiv ℝ (fun z => fderiv ℝ (ψ k) z (0, v k)) p (0, v k)
    have hJcont : ∀ k, Continuous (J k) := by
      intro k
      have hD : ContDiff ℝ 1 (fun p => fderiv ℝ (ψ k) p (0, v k)) :=
        ((hψ k).fderiv_right (by norm_num)).clm_apply contDiff_const
      exact (hD.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hJsupp : ∀ k, HasCompactSupport (J k) := fun k =>
      ((hψsupp k).fderiv_apply ℝ (0, v k)).fderiv_apply ℝ (0, v k)
    have hJSU : ∀ k, tsupport (J k) ⊆ S ×ˢ U := fun k =>
      (tsupport_fderiv_apply_subset ℝ (0, v k)).trans
        ((tsupport_fderiv_apply_subset ℝ (0, v k)).trans (hψSU k))
    have hLint : ∀ k, Integrable (fun p => f p * J k p) (ν.prod μ) := by
      intro k
      apply (integrableOn_iff_integrable_of_support_subset
        ((Function.support_mul_subset_right f (J k)).trans (subset_tsupport (J k)))).mp
      exact ContinuousOn.integrableOn_compact (hJsupp k).isCompact
        ((hfcont.mono (hJSU k)).mul (hJcont k).continuousOn)
    have hRint : ∀ k, Integrable (fun p => q k p * ψ k p) (ν.prod μ) := by
      intro k
      apply (integrableOn_iff_integrable_of_support_subset
        ((Function.support_mul_subset_right (q k) (ψ k)).trans (subset_tsupport (ψ k)))).mp
      exact IntegrableOn.mul_continuousOn
        ((hqint k).integrableOn_compact_subset (hψSU k) (hψsupp k).isCompact)
        (hψ k).continuous.continuousOn (hψsupp k).isCompact
    have hcmp : ∀ k, (∫ p, f p * J k p ∂ν.prod μ) ≤
        ∫ p, q k p * ψ k p ∂ν.prod μ := fun k =>
      hqcmp k (ψ k) (hψ k) (hψsupp k) (hψSU k) (hψnonneg k)
    have hLsum : (∫ p, f p * ∑ k, J k p ∂ν.prod μ) =
        ∑ k, ∫ p, f p * J k p ∂ν.prod μ := by
      calc
        (∫ p, f p * ∑ k, J k p ∂ν.prod μ) =
            ∫ p, ∑ k, f p * J k p ∂ν.prod μ := by
          apply integral_congr_ae
          exact Eventually.of_forall fun p => Finset.mul_sum _ _ _
        _ = _ := integral_finsetSum Finset.univ fun k _ => hLint k
    have hQmul : ∀ p, Q p * φ p = (∑ k, a k p * q k p) * φ p := by
      intro p
      by_cases hp : φ p = 0
      · simp only [hp, mul_zero]
      · simp only [Q, indicator_of_mem (hφSU (subset_tsupport φ hp))]
    have hRsum : (∫ p, Q p * φ p ∂ν.prod μ) =
        ∑ k, ∫ p, q k p * ψ k p ∂ν.prod μ := by
      calc
        (∫ p, Q p * φ p ∂ν.prod μ) = ∫ p, ∑ k, q k p * ψ k p ∂ν.prod μ := by
          apply integral_congr_ae
          apply Eventually.of_forall
          intro p
          change Q p * φ p = ∑ k, q k p * ψ k p
          rw [hQmul p, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k hk
          dsimp only [ψ]
          ring
        _ = _ := integral_finsetSum Finset.univ fun k _ => hRint k
    change (∫ p, f p * ∑ k, J k p ∂ν.prod μ) ≤ ∫ p, Q p * φ p ∂ν.prod μ
    rw [hLsum, hRsum]
    exact Finset.sum_le_sum fun k _ => hcmp k

theorem exists_locallyIntegrableOn_sum_directional_second_derivative_prod_of_concave_sub_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure ℝ} {μ : Measure E}
    [IsFiniteMeasureOnCompacts ν] [Measure.IsAddHaarMeasure μ]
    {κ : Type*} [Fintype κ] {f : ℝ × E → ℝ} {S : Set ℝ} {U : Set E}
    (hfcont : ContinuousOn f (S ×ˢ U))
    (hS : IsOpen S) (hU : IsOpen U) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - B x x / 2))
    (v : κ → E) (a : κ → ℝ × E → ℝ) (ha : ∀ k, ContDiff ℝ 2 (a k))
    (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    ∃ Q : ℝ × E → ℝ, Measurable Q ∧ LocallyIntegrableOn Q (S ×ˢ U) (ν.prod μ) ∧
      (∀ p, Q p = ∑ k, a k p * limUnder atTop (fun n =>
        ((S ×ˢ U).indicator f (p.1, p.2 + h n • v k) -
          2 * (S ×ˢ U).indicator f p +
          (S ×ˢ U).indicator f (p.1, p.2 - h n • v k)) / (h n) ^ 2)) ∧
      (∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Tendsto
        (fun n => ∑ k, a k p *
          ((f (p.1, p.2 + h n • v k) - 2 * f p + f (p.1, p.2 - h n • v k)) /
            (h n) ^ 2)) atTop (𝓝 (Q p))) ∧
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ S ×ˢ U →
        (∀ p, 0 ≤ φ p) → (∀ k, ∀ p ∈ tsupport φ, 0 ≤ a k p) →
        (∫ p, f p * ∑ k, fderiv ℝ
          (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
          ∫ p, Q p * φ p ∂ν.prod μ := by
  classical
  obtain ⟨Q, _, hQint, hQeq, hQdiff, hQcmp⟩ :=
    exists_locallyIntegrableOn_sum_directional_second_derivative_prod_of_contDiffOn
      (ν := ν) (μ := μ) hfcont hS hU B hf v a (fun k => (ha k).contDiffOn) h hh hne
  choose q hqmeas _ hqeq _ _ using fun k =>
    exists_locallyIntegrableOn_directional_second_derivative_prod_of_concave_sub_quadratic
      (ν := ν) (μ := μ) hfcont hS hU B hf (v k) h hh hne
  let R : ℝ × E → ℝ := fun p => ∑ k, a k p * q k p
  have hRmeas : Measurable R :=
    Finset.measurable_fun_sum Finset.univ fun k _ =>
      (ha k).continuous.measurable.mul (hqmeas k)
  have hRcanon : ∀ p, R p = ∑ k, a k p * limUnder atTop (fun n =>
      ((S ×ˢ U).indicator f (p.1, p.2 + h n • v k) -
        2 * (S ×ˢ U).indicator f p +
        (S ×ˢ U).indicator f (p.1, p.2 - h n • v k)) / (h n) ^ 2) := by
    intro p
    simp only [R, hqeq]
  have hRQ : ∀ p ∈ S ×ˢ U, R p = Q p := by
    intro p hp
    rw [hQeq p, indicator_of_mem hp]
    exact hRcanon p
  have hRint : LocallyIntegrableOn R (S ×ˢ U) (ν.prod μ) :=
    hQint.congr (ae_restrict_of_forall_mem (hS.prod hU).measurableSet
      fun p hp => (hRQ p hp).symm)
  refine ⟨R, hRmeas, hRint, hRcanon, ?_, ?_⟩
  · filter_upwards [hQdiff] with p hp
    intro hpSU
    rw [hRQ p hpSU]
    exact hp hpSU
  · intro φ hφ hφsupp hφSU hφnonneg hanonneg
    calc
      (∫ p, f p * ∑ k, fderiv ℝ
          (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
          ∫ p, Q p * φ p ∂ν.prod μ := hQcmp φ hφ hφsupp hφSU hφnonneg hanonneg
      _ = ∫ p, R p * φ p ∂ν.prod μ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro p
        change Q p * φ p = R p * φ p
        by_cases hp : φ p = 0
        · simp only [hp, mul_zero]
        · rw [← hRQ p (hφSU (subset_tsupport φ hp))]

end DifferentialGeometry.Analysis.Calculus
end
end
-- ====== end DifferentialGeometry/Analysis/Convex/SpacetimeWeightedDistribution.lean ======

-- ====== begin DifferentialGeometry/Analysis/Convex/SpacetimeUpperContact.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace DifferentialGeometry.Analysis.Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure ℝ} {μ : Measure E}
  [IsFiniteMeasureOnCompacts ν] [Measure.IsAddHaarMeasure μ]
  {κ : Type*} [Fintype κ] {f : ℝ × E → ℝ} {S : Set ℝ} {U : Set E}

theorem exists_spatial_second_derivative_le_of_ae_approximate_upper_contacts
    (hfcont : ContinuousOn f (S ×ˢ U))
    (hS : IsOpen S) (hU : IsOpen U) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - A x x / 2))
    (v : κ → E) (a : κ → ℝ × E → ℝ) (ha : ∀ k, ContDiffOn ℝ 2 (a k) (S ×ˢ U))
    (hanonneg : ∀ k, ∀ p ∈ S ×ˢ U, 0 ≤ a k p) (B : ℝ × E → ℝ)
    (hcontact : ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → ∀ ε : ℝ, 0 < ε → ∃ ψ : κ → ℝ → ℝ,
      (∀ k, ContDiffAt ℝ 2 (ψ k) 0) ∧
      (∀ k, ∀ᶠ t in 𝓝 0, f (p.1, p.2 + t • v k) ≤ ψ k t) ∧
      (∀ k, f p = ψ k 0) ∧ (∑ k, a k p * deriv (deriv (ψ k)) 0) ≤ B p + ε)
    (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    ∃ Q : ℝ × E → ℝ, Measurable Q ∧ LocallyIntegrableOn Q (S ×ˢ U) (ν.prod μ) ∧
      (∀ p, Q p = (S ×ˢ U).indicator (fun z => ∑ k, a k z * limUnder atTop (fun n =>
        ((S ×ˢ U).indicator f (z.1, z.2 + h n • v k) -
          2 * (S ×ˢ U).indicator f z +
          (S ×ˢ U).indicator f (z.1, z.2 - h n • v k)) / (h n) ^ 2)) p) ∧
      (∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Q p ≤ B p) ∧
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ S ×ˢ U →
        (∀ p, 0 ≤ φ p) →
        (∫ p, f p * ∑ k, fderiv ℝ
          (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
          ∫ p, Q p * φ p ∂ν.prod μ := by
  classical
  obtain ⟨Q, hQmeas, hQint, hQeq, _, hQcmp⟩ :=
    exists_locallyIntegrableOn_sum_directional_second_derivative_prod_of_contDiffOn
      (ν := ν) (μ := μ) hfcont hS hU A hf v a ha h hh hne
  choose q _ _ hqeq hqdiff _ using fun k =>
    exists_locallyIntegrableOn_directional_second_derivative_prod_of_concave_sub_quadratic
      (ν := ν) (μ := μ) hfcont hS hU A hf (v k) h hh hne
  have hQsum : ∀ p ∈ S ×ˢ U, Q p = ∑ k, a k p * q k p := by
    intro p hp
    rw [hQeq p, indicator_of_mem hp]
    simp only [hqeq]
  have hQle : ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Q p ≤ B p := by
    filter_upwards [ae_all_iff.mpr hqdiff, hcontact] with p hp hpcontact
    intro hpSU
    have hbound : ∀ ε : ℝ, 0 < ε → Q p ≤ B p + ε := by
      intro ε hε
      obtain ⟨ψ, hψ, hle, heq, hsum⟩ := hpcontact hpSU ε hε
      rw [hQsum p hpSU]
      apply le_trans _ hsum
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (hanonneg k p hpSU)
      exact
        DifferentialGeometry.Analysis.directional_second_difference_limit_le_of_scalar_upper_contact
        (f := fun x => f (p.1, x)) (x := p.2) (v k) (hψ k) (hle k) (heq k)
        h hh (Eventually.of_forall hne) (hp k hpSU)
    by_contra hnot
    have hlt : B p < Q p := lt_of_not_ge hnot
    have hmid := hbound ((Q p - B p) / 2) (by linarith)
    linarith
  refine ⟨Q, hQmeas, hQint, hQeq, hQle, ?_⟩
  intro φ hφ hφsupp hφSU hφnonneg
  exact hQcmp φ hφ hφsupp hφSU hφnonneg fun k p hp => hanonneg k p (hφSU hp)

theorem exists_spatial_second_derivative_le_of_approximate_upper_contacts
    (hfcont : ContinuousOn f (S ×ˢ U))
    (hS : IsOpen S) (hU : IsOpen U) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - A x x / 2))
    (v : κ → E) (a : κ → ℝ × E → ℝ) (ha : ∀ k, ContDiffOn ℝ 2 (a k) (S ×ˢ U))
    (hanonneg : ∀ k, ∀ p ∈ S ×ˢ U, 0 ≤ a k p) (B : ℝ × E → ℝ)
    (hcontact : ∀ p ∈ S ×ˢ U, ∀ ε : ℝ, 0 < ε → ∃ ψ : κ → ℝ → ℝ,
      (∀ k, ContDiffAt ℝ 2 (ψ k) 0) ∧
      (∀ k, ∀ᶠ t in 𝓝 0, f (p.1, p.2 + t • v k) ≤ ψ k t) ∧
      (∀ k, f p = ψ k 0) ∧ (∑ k, a k p * deriv (deriv (ψ k)) 0) ≤ B p + ε)
    (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    ∃ Q : ℝ × E → ℝ, Measurable Q ∧ LocallyIntegrableOn Q (S ×ˢ U) (ν.prod μ) ∧
      (∀ p, Q p = (S ×ˢ U).indicator (fun z => ∑ k, a k z * limUnder atTop (fun n =>
        ((S ×ˢ U).indicator f (z.1, z.2 + h n • v k) -
          2 * (S ×ˢ U).indicator f z +
          (S ×ˢ U).indicator f (z.1, z.2 - h n • v k)) / (h n) ^ 2)) p) ∧
      (∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Q p ≤ B p) ∧
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ S ×ˢ U →
        (∀ p, 0 ≤ φ p) →
        (∫ p, f p * ∑ k, fderiv ℝ
          (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
          ∫ p, Q p * φ p ∂ν.prod μ := by
  apply exists_spatial_second_derivative_le_of_ae_approximate_upper_contacts
    (ν := ν) (μ := μ) hfcont hS hU A hf v a ha hanonneg B
      (Eventually.of_forall hcontact) h hh hne

theorem exists_spatial_second_derivative_le_of_upper_contacts
    (hfcont : ContinuousOn f (S ×ˢ U))
    (hS : IsOpen S) (hU : IsOpen U) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - A x x / 2))
    (v : κ → E) (a : κ → ℝ × E → ℝ) (ha : ∀ k, ContDiffOn ℝ 2 (a k) (S ×ˢ U))
    (hanonneg : ∀ k, ∀ p ∈ S ×ˢ U, 0 ≤ a k p) (B : ℝ × E → ℝ)
    (hcontact : ∀ p ∈ S ×ˢ U, ∃ ψ : κ → ℝ → ℝ,
      (∀ k, ContDiffAt ℝ 2 (ψ k) 0) ∧
      (∀ k, ∀ᶠ t in 𝓝 0, f (p.1, p.2 + t • v k) ≤ ψ k t) ∧
      (∀ k, f p = ψ k 0) ∧ (∑ k, a k p * deriv (deriv (ψ k)) 0) ≤ B p)
    (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    ∃ Q : ℝ × E → ℝ, Measurable Q ∧ LocallyIntegrableOn Q (S ×ˢ U) (ν.prod μ) ∧
      (∀ p, Q p = (S ×ˢ U).indicator (fun z => ∑ k, a k z * limUnder atTop (fun n =>
        ((S ×ˢ U).indicator f (z.1, z.2 + h n • v k) -
          2 * (S ×ˢ U).indicator f z +
          (S ×ˢ U).indicator f (z.1, z.2 - h n • v k)) / (h n) ^ 2)) p) ∧
      (∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Q p ≤ B p) ∧
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ S ×ˢ U →
        (∀ p, 0 ≤ φ p) →
        (∫ p, f p * ∑ k, fderiv ℝ
          (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
          ∫ p, Q p * φ p ∂ν.prod μ := by
  apply exists_spatial_second_derivative_le_of_approximate_upper_contacts
    (ν := ν) (μ := μ) hfcont hS hU A hf v a ha hanonneg B ?_ h hh hne
  intro p hp ε hε
  obtain ⟨ψ, hψ, hle, heq, hbound⟩ := hcontact p hp
  exact ⟨ψ, hψ, hle, heq, by linarith⟩

theorem integral_sum_spatial_second_derivative_le_of_ae_approximate_upper_contacts
    (hfcont : ContinuousOn f (S ×ˢ U))
    (hS : IsOpen S) (hU : IsOpen U) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - A x x / 2))
    (v : κ → E) (a : κ → ℝ × E → ℝ) (ha : ∀ k, ContDiffOn ℝ 2 (a k) (S ×ˢ U))
    (hanonneg : ∀ k, ∀ p ∈ S ×ˢ U, 0 ≤ a k p) (B : ℝ × E → ℝ)
    (hB : LocallyIntegrableOn B (S ×ˢ U) (ν.prod μ))
    (hcontact : ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → ∀ ε : ℝ, 0 < ε → ∃ ψ : κ → ℝ → ℝ,
      (∀ k, ContDiffAt ℝ 2 (ψ k) 0) ∧
      (∀ k, ∀ᶠ t in 𝓝 0, f (p.1, p.2 + t • v k) ≤ ψ k t) ∧
      (∀ k, f p = ψ k 0) ∧ (∑ k, a k p * deriv (deriv (ψ k)) 0) ≤ B p + ε)
    (φ : ℝ × E → ℝ) (hφ : ContDiff ℝ 2 φ) (hφsupp : HasCompactSupport φ)
    (hφSU : tsupport φ ⊆ S ×ˢ U) (hφnonneg : ∀ p, 0 ≤ φ p) :
    (∫ p, f p * ∑ k, fderiv ℝ
      (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
      ∫ p, B p * φ p ∂ν.prod μ := by
  obtain ⟨Q, _, hQint, _, hQle, hQcmp⟩ :=
    exists_spatial_second_derivative_le_of_ae_approximate_upper_contacts
      (ν := ν) (μ := μ) hfcont hS hU A hf v a ha
      hanonneg B hcontact (fun n => 1 / ((n : ℝ) + 1))
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => by positivity)
  have hint : ∀ g : ℝ × E → ℝ, LocallyIntegrableOn g (S ×ˢ U) (ν.prod μ) →
      Integrable (fun p => g p * φ p) (ν.prod μ) := by
    intro g hg
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right g φ).trans (subset_tsupport φ))).mp
    exact IntegrableOn.mul_continuousOn
      (hg.integrableOn_compact_subset hφSU hφsupp.isCompact)
      hφ.continuous.continuousOn hφsupp.isCompact
  apply (hQcmp φ hφ hφsupp hφSU hφnonneg).trans
  apply integral_mono_ae (hint Q hQint) (hint B hB)
  filter_upwards [hQle] with p hp
  by_cases hpφ : φ p = 0
  · simp only [hpφ, mul_zero, le_refl]
  exact mul_le_mul_of_nonneg_right (hp (hφSU (subset_tsupport φ hpφ))) (hφnonneg p)

theorem integral_sum_spatial_second_derivative_le_of_approximate_upper_contacts
    (hfcont : ContinuousOn f (S ×ˢ U))
    (hS : IsOpen S) (hU : IsOpen U) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - A x x / 2))
    (v : κ → E) (a : κ → ℝ × E → ℝ) (ha : ∀ k, ContDiffOn ℝ 2 (a k) (S ×ˢ U))
    (hanonneg : ∀ k, ∀ p ∈ S ×ˢ U, 0 ≤ a k p) (B : ℝ × E → ℝ)
    (hB : LocallyIntegrableOn B (S ×ˢ U) (ν.prod μ))
    (hcontact : ∀ p ∈ S ×ˢ U, ∀ ε : ℝ, 0 < ε → ∃ ψ : κ → ℝ → ℝ,
      (∀ k, ContDiffAt ℝ 2 (ψ k) 0) ∧
      (∀ k, ∀ᶠ t in 𝓝 0, f (p.1, p.2 + t • v k) ≤ ψ k t) ∧
      (∀ k, f p = ψ k 0) ∧ (∑ k, a k p * deriv (deriv (ψ k)) 0) ≤ B p + ε)
    (φ : ℝ × E → ℝ) (hφ : ContDiff ℝ 2 φ) (hφsupp : HasCompactSupport φ)
    (hφSU : tsupport φ ⊆ S ×ˢ U) (hφnonneg : ∀ p, 0 ≤ φ p) :
    (∫ p, f p * ∑ k, fderiv ℝ
      (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
      ∫ p, B p * φ p ∂ν.prod μ := by
  apply integral_sum_spatial_second_derivative_le_of_ae_approximate_upper_contacts
    (ν := ν) (μ := μ) hfcont hS hU A hf v a ha hanonneg B hB
      (Eventually.of_forall hcontact) φ hφ hφsupp hφSU hφnonneg

theorem integral_sum_spatial_second_derivative_le_of_upper_contacts
    (hfcont : ContinuousOn f (S ×ˢ U))
    (hS : IsOpen S) (hU : IsOpen U) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - A x x / 2))
    (v : κ → E) (a : κ → ℝ × E → ℝ) (ha : ∀ k, ContDiffOn ℝ 2 (a k) (S ×ˢ U))
    (hanonneg : ∀ k, ∀ p ∈ S ×ˢ U, 0 ≤ a k p) (B : ℝ × E → ℝ)
    (hB : LocallyIntegrableOn B (S ×ˢ U) (ν.prod μ))
    (hcontact : ∀ p ∈ S ×ˢ U, ∃ ψ : κ → ℝ → ℝ,
      (∀ k, ContDiffAt ℝ 2 (ψ k) 0) ∧
      (∀ k, ∀ᶠ t in 𝓝 0, f (p.1, p.2 + t • v k) ≤ ψ k t) ∧
      (∀ k, f p = ψ k 0) ∧ (∑ k, a k p * deriv (deriv (ψ k)) 0) ≤ B p)
    (φ : ℝ × E → ℝ) (hφ : ContDiff ℝ 2 φ) (hφsupp : HasCompactSupport φ)
    (hφSU : tsupport φ ⊆ S ×ˢ U) (hφnonneg : ∀ p, 0 ≤ φ p) :
    (∫ p, f p * ∑ k, fderiv ℝ
      (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
      ∫ p, B p * φ p ∂ν.prod μ := by
  apply integral_sum_spatial_second_derivative_le_of_approximate_upper_contacts
    hfcont hS hU A hf v a ha hanonneg B hB ?_ φ hφ hφsupp hφSU hφnonneg
  intro p hp ε hε
  obtain ⟨ψ, hψ, hle, heq, hbound⟩ := hcontact p hp
  exact ⟨ψ, hψ, hle, heq, by linarith⟩

end DifferentialGeometry.Analysis.Calculus
end
end
-- ====== end DifferentialGeometry/Analysis/Convex/SpacetimeUpperContact.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/LipschitzProductIntegrationByParts.lean ======
section


open MeasureTheory Set Filter
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure ℝ} [IsFiniteMeasureOnCompacts ν]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

private theorem integral_fderiv_prod_eq_neg_of_lipschitzWith
    {f h : ℝ × E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h) (v : E) :
    Integrable (fun p => f p * fderiv ℝ h p (0, v)) (ν.prod μ) ∧
      Integrable (fun p => fderiv ℝ (fun x => f (p.1, x)) p.2 v * h p) (ν.prod μ) ∧
      (∫ p, f p * fderiv ℝ h p (0, v) ∂ν.prod μ) =
        -(∫ p, fderiv ℝ (fun x => f (p.1, x)) p.2 v * h p ∂ν.prod μ) := by
  have hf_slice (t : ℝ) : LipschitzWith L (fun x : E => f (t, x)) := by
    simpa only [Function.comp_def, mul_one] using
      hf.comp (LipschitzWith.prodMk_left t)
  have hd : Continuous (fun p => fderiv ℝ h p (0, v)) :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hleft : Integrable (fun p => f p * fderiv ℝ h p (0, v)) (ν.prod μ) :=
    (hf.continuous.mul hd).integrable_of_hasCompactSupport
      (hhc.fderiv_apply (𝕜 := ℝ) (0, v)).mul_left
  have hmeas : Measurable (fun p : ℝ × E =>
      fderiv ℝ (fun x => f (p.1, x)) p.2 v) :=
    measurable_fderiv_apply_const_with_param ℝ
      (f := fun t x => f (t, x)) hf.continuous v
  have hright : Integrable
      (fun p => fderiv ℝ (fun x => f (p.1, x)) p.2 v * h p) (ν.prod μ) := by
    apply ((hh.continuous.integrable_of_hasCompactSupport hhc).norm.const_mul
      ((L : ℝ) * ‖v‖)).mono'
        (hmeas.aestronglyMeasurable.mul hh.continuous.aestronglyMeasurable)
    filter_upwards with p
    change ‖fderiv ℝ (fun x => f (p.1, x)) p.2 v * h p‖ ≤
      (L : ℝ) * ‖v‖ * ‖h p‖
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact ((fderiv ℝ (fun x => f (p.1, x)) p.2).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right
        (norm_fderiv_le_of_lipschitz ℝ (hf_slice p.1)) (norm_nonneg v))
  refine ⟨hleft, hright, ?_⟩
  rw [hleft.integral_prod, hright.integral_prod, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with t
  have hs : ContDiff ℝ 1 (fun x : E => h (t, x)) :=
    hh.comp (contDiff_const.prodMk contDiff_id)
  have hsupport : tsupport (fun x : E => h (t, x)) ⊆ Prod.snd '' tsupport h := by
    intro x hx
    exact ⟨(t, x), tsupport_comp_subset_preimage
      (f := fun y : E => (t, y)) h (by fun_prop) hx, rfl⟩
  have hsc : HasCompactSupport (fun x : E => h (t, x)) :=
    IsCompact.of_isClosed_subset (hhc.image continuous_snd) (isClosed_tsupport _) hsupport
  obtain ⟨D, hsl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsc hs one_ne_zero
  have hderiv (x : E) :
      fderiv ℝ (fun y : E => h (t, y)) x v = fderiv ℝ h (t, x) (0, v) := by
    have hcomp := (hh.differentiable one_ne_zero (t, x)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    exact congrArg (fun A => A v) hcomp.fderiv
  have hline (x : E) :
      lineDeriv ℝ (fun y : E => h (t, y)) x (-v) * f (t, x) =
        -(f (t, x) * fderiv ℝ h (t, x) (0, v)) := by
    rw [(hs.differentiable one_ne_zero x).lineDeriv_eq_fderiv, map_neg, hderiv]
    ring
  have hdf :
      (∫ x, fderiv ℝ (fun y => f (t, y)) x v * h (t, x) ∂μ) =
        ∫ x, lineDeriv ℝ (fun y => f (t, y)) x v * h (t, x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [(hf_slice t).ae_differentiableAt (μ := μ)] with x hx
    rw [hx.lineDeriv_eq_fderiv]
  have hibp := (hf_slice t).integral_lineDeriv_mul_eq (μ := μ) hsl hsc v
  simp_rw [hline] at hibp
  rw [integral_neg] at hibp
  have heq := hdf.trans hibp
  calc
    (∫ x, f (t, x) * fderiv ℝ h (t, x) (0, v) ∂μ) =
        -(-(∫ x, f (t, x) * fderiv ℝ h (t, x) (0, v) ∂μ)) := (neg_neg _).symm
    _ = -(∫ x, fderiv ℝ (fun y => f (t, y)) x v * h (t, x) ∂μ) :=
      congrArg Neg.neg heq.symm

namespace LocallyLipschitzOn

theorem integral_fderiv_prod_eq_neg
    {W : Set (ℝ × E)} {f h : ℝ × E → ℝ}
    (hf : LocallyLipschitzOn W f) (hW : IsOpen W)
    (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h)
    (hhs : tsupport h ⊆ W) (v : E) :
    Integrable (fun p => f p * fderiv ℝ h p (0, v)) (ν.prod μ) ∧
      Integrable (fun p => fderiv ℝ (fun x => f (p.1, x)) p.2 v * h p) (ν.prod μ) ∧
      (∫ p, f p * fderiv ℝ h p (0, v) ∂ν.prod μ) =
        -(∫ p, fderiv ℝ (fun x => f (p.1, x)) p.2 v * h p ∂ν.prod μ) := by
  obtain ⟨K, hK, hhK, hKW⟩ := exists_compact_between hhc hW hhs
  obtain ⟨L, hL⟩ := (hf.mono hKW).exists_lipschitzOnWith_of_compact hK
  obtain ⟨g, hg, hfg⟩ := hL.extend_real
  have heq {p : ℝ × E} (hp : p ∈ tsupport h) : f =ᶠ[𝓝 p] g :=
    hfg.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp (hhK hp))
  have hleft_eq :
      (fun p => g p * fderiv ℝ h p (0, v)) =
        (fun p => f p * fderiv ℝ h p (0, v)) := by
    funext p
    by_cases hp : p ∈ tsupport h
    · rw [(heq hp).self_of_nhds]
    · rw [fderiv_of_notMem_tsupport ℝ hp]
      simp only [zero_apply, mul_zero]
  have hright_eq :
      (fun p => fderiv ℝ (fun x => g (p.1, x)) p.2 v * h p) =
        (fun p => fderiv ℝ (fun x => f (p.1, x)) p.2 v * h p) := by
    funext p
    by_cases hp : p ∈ tsupport h
    · have hslice : (fun x => f (p.1, x)) =ᶠ[𝓝 p.2] (fun x => g (p.1, x)) :=
        (heq hp).comp_tendsto (continuousAt_const.prodMk continuousAt_id)
      rw [hslice.fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hp]
      simp only [mul_zero]
  simpa only [hleft_eq, hright_eq] using
    integral_fderiv_prod_eq_neg_of_lipschitzWith (ν := ν) (μ := μ) hg hh hhc v

end LocallyLipschitzOn
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/LipschitzProductIntegrationByParts.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/WeakEquation/DirectionalDrift.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace DifferentialGeometry.Analysis.Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure ℝ} {μ : Measure E}
  [IsFiniteMeasureOnCompacts ν] [Measure.IsAddHaarMeasure μ]
  {κ : Type*} [Fintype κ] {f : ℝ × E → ℝ} {S : Set ℝ} {U : Set E}

private theorem contDiff_mul_of_tsupport_subset
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {W : Set P} (hW : IsOpen W) {a φ : P → ℝ}
    (ha : ContDiffOn ℝ 2 a W) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W) :
    ContDiff ℝ 2 (fun p => a p * φ p) := by
  obtain ⟨aExt, haExt, _, heq⟩ := exists_contDiff_compactSupport_extension_on_isCompact
    hφc.isCompact hW hφW ha
  have hproduct : (fun p => aExt p * φ p) = (fun p => a p * φ p) := by
    funext p
    by_cases hp : p ∈ tsupport φ
    · exact congrArg (fun z => z * φ p) (heq.self_of_nhdsSet hp)
    · simp only [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  exact hproduct ▸ haExt.mul hφ

private theorem fderiv_mul_of_tsupport_subset
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {W : Set P} (hW : IsOpen W) {a φ : P → ℝ}
    (ha : ContDiffOn ℝ 2 a W) (hφ : ContDiff ℝ 2 φ)
    (hφW : tsupport φ ⊆ W) (p v : P) :
    fderiv ℝ (fun y => a y * φ y) p v =
      fderiv ℝ a p v * φ p + a p * fderiv ℝ φ p v := by
  by_cases hp : p ∈ tsupport φ
  · have had : DifferentiableAt ℝ a p :=
      ((ha p (hφW hp)).contDiffAt (hW.mem_nhds (hφW hp))).differentiableAt (by norm_num)
    rw [fderiv_fun_mul had (hφ.differentiable (by norm_num) p)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  · have hz : p ∉ tsupport (fun y => a y * φ y) :=
      fun h => hp (tsupport_mul_subset_right h)
    rw [fderiv_of_notMem_tsupport ℝ hz, fderiv_of_notMem_tsupport ℝ hp,
      image_eq_zero_of_notMem_tsupport hp]
    simp

omit [IsFiniteMeasureOnCompacts ν] [Measure.IsAddHaarMeasure μ] in
private theorem integrable_mul_compact_test
    {q w : ℝ × E → ℝ} (hq : LocallyIntegrableOn q (S ×ˢ U) (ν.prod μ))
    (hw : ContinuousOn w (S ×ˢ U)) (hwc : HasCompactSupport w)
    (hwU : tsupport w ⊆ S ×ˢ U) :
    Integrable (fun p => q p * w p) (ν.prod μ) := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right q w).trans (subset_tsupport w))).mp
  exact (hq.integrableOn_compact_subset hwU hwc.isCompact).mul_continuousOn
    (hw.mono hwU) hwc.isCompact

theorem integral_add_sum_spatial_derivative_mul_nonneg_of_ae_approximate_upper_contacts
    (hlip : LocallyLipschitzOn (S ×ˢ U) f)
    (hS : IsOpen S) (hU : IsOpen U) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - A x x / 2))
    (v : κ → E) (a : κ → ℝ × E → ℝ)
    (ha : ∀ k, ContDiffOn ℝ 2 (a k) (S ×ˢ U))
    (hanonneg : ∀ k, ∀ p ∈ S ×ˢ U, 0 ≤ a k p)
    (B : ℝ × E → ℝ) (hB : LocallyIntegrableOn B (S ×ˢ U) (ν.prod μ))
    (hcontact : ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → ∀ ε : ℝ, 0 < ε → ∃ ψ : κ → ℝ → ℝ,
      (∀ k, ContDiffAt ℝ 2 (ψ k) 0) ∧
      (∀ k, ∀ᶠ t in 𝓝 0, f (p.1, p.2 + t • v k) ≤ ψ k t) ∧
      (∀ k, f p = ψ k 0) ∧
      (∑ k, a k p * deriv (deriv (ψ k)) 0) ≤ B p -
        (∑ k, fderiv ℝ (a k) p (0, v k) *
          fderiv ℝ (fun x => f (p.1, x)) p.2 (v k)) + ε)
    (φ : ℝ × E → ℝ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ S ×ˢ U) (hφnonneg : ∀ p, 0 ≤ φ p) :
    0 ≤ ∫ p, B p * φ p + ∑ k, a k p *
      fderiv ℝ (fun x => f (p.1, x)) p.2 (v k) * fderiv ℝ φ p (0, v k) ∂ν.prod μ := by
  classical
  let d : κ → ℝ × E → ℝ := fun k p => fderiv ℝ (fun x => f (p.1, x)) p.2 (v k)
  let da : κ → ℝ × E → ℝ := fun k p => fderiv ℝ (a k) p (0, v k)
  let drift : ℝ × E → ℝ := fun p => ∑ k, da k p * d k p
  have hdint : ∀ k, LocallyIntegrableOn (d k) (S ×ˢ U) (ν.prod μ) := by
    intro k
    apply MeasureTheory.locallyIntegrableOn_of_integrable_mul_contDiff (n := 1) (hS.prod hU)
    intro θ hθ hθc hθU _
    exact (hlip.integral_fderiv_prod_eq_neg (hS.prod hU) hθ hθc hθU (v k)).2.1
  have hdacont : ∀ k, ContinuousOn (da k) (S ×ˢ U) := by
    intro k
    exact ((ha k).continuousOn_fderiv_of_isOpen (hS.prod hU) (by norm_num)).clm_apply
      continuousOn_const
  have hdrift : LocallyIntegrableOn drift (S ×ˢ U) (ν.prod μ) := by
    apply (locallyIntegrableOn_iff (hS.prod hU).isLocallyClosed).mpr
    intro K hKU hK
    apply integrable_finsetSum Finset.univ
    intro k _
    exact ((hdint k).continuousOn_mul (hdacont k)
      (hS.prod hU).isLocallyClosed).integrableOn_compact_subset hKU hK
  have hcmp := integral_sum_spatial_second_derivative_le_of_ae_approximate_upper_contacts
    hlip.continuousOn hS hU A hf v a ha hanonneg (fun p => B p - drift p)
    (hB.sub hdrift) hcontact φ hφ hφc hφU hφnonneg
  let w : κ → ℝ × E → ℝ := fun k p => a k p * φ p
  have hw : ∀ k, ContDiff ℝ 2 (w k) := fun k =>
    contDiff_mul_of_tsupport_subset (hS.prod hU) (ha k) hφ hφc hφU
  have hwc : ∀ k, HasCompactSupport (w k) := fun _ => hφc.mul_left
  have hwU : ∀ k, tsupport (w k) ⊆ S ×ˢ U :=
    fun _ => tsupport_mul_subset_right.trans hφU
  let dw : κ → ℝ × E → ℝ := fun k p => fderiv ℝ (w k) p (0, v k)
  have hdw : ∀ k, ContDiff ℝ 1 (dw k) := fun k =>
    ((hw k).fderiv_right (by norm_num)).clm_apply contDiff_const
  have hdwc : ∀ k, HasCompactSupport (dw k) := fun k =>
    (hwc k).fderiv_apply ℝ (0, v k)
  have hdwU : ∀ k, tsupport (dw k) ⊆ S ×ˢ U := fun k =>
    (tsupport_fderiv_apply_subset ℝ (0, v k)).trans (hwU k)
  have hibp (k) := hlip.integral_fderiv_prod_eq_neg (ν := ν) (μ := μ) (hS.prod hU)
    (hdw k) (hdwc k) (hdwU k) (v k)
  have hpair (k) : (∫ p, f p * fderiv ℝ (dw k) p (0, v k) ∂ν.prod μ) =
      -(∫ p, d k p * dw k p ∂ν.prod μ) := (hibp k).2.2
  have hdweq (k) (p) : dw k p = da k p * φ p + a k p * fderiv ℝ φ p (0, v k) :=
    fderiv_mul_of_tsupport_subset (hS.prod hU) (ha k) hφ hφU p (0, v k)
  let flux : ℝ × E → ℝ := fun p => ∑ k, a k p * d k p * fderiv ℝ φ p (0, v k)
  have hfluxint : Integrable flux (ν.prod μ) := by
    apply integrable_finsetSum Finset.univ
    intro k _
    have hwgt : ContinuousOn (fun p => a k p * fderiv ℝ φ p (0, v k)) (S ×ˢ U) :=
      (ha k).continuousOn.mul
        ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousOn
    have hi := integrable_mul_compact_test (hdint k) hwgt
      ((hφc.fderiv_apply ℝ (0, v k)).mul_left)
      (tsupport_mul_subset_right.trans
        ((tsupport_fderiv_apply_subset ℝ (0, v k)).trans hφU))
    apply hi.congr
    exact Eventually.of_forall fun p => by dsimp [d]; ring
  have hBint : Integrable (fun p => B p * φ p) (ν.prod μ) :=
    integrable_mul_compact_test hB hφ.continuous.continuousOn hφc hφU
  have hdriftint : Integrable (fun p => drift p * φ p) (ν.prod μ) :=
    integrable_mul_compact_test hdrift hφ.continuous.continuousOn hφc hφU
  have hleft : (∫ p, f p * ∑ k, fderiv ℝ (dw k) p (0, v k) ∂ν.prod μ) =
      -((∫ p, drift p * φ p ∂ν.prod μ) + ∫ p, flux p ∂ν.prod μ) := by
    calc
      _ = ∑ k, ∫ p, f p * fderiv ℝ (dw k) p (0, v k) ∂ν.prod μ := by
        simp_rw [Finset.mul_sum]
        exact integral_finsetSum Finset.univ fun k _ => (hibp k).1
      _ = -(∑ k, ∫ p, d k p * dw k p ∂ν.prod μ) := by
        simp only [hpair, Finset.sum_neg_distrib]
      _ = -(∫ p, ∑ k, d k p * dw k p ∂ν.prod μ) := by
        rw [integral_finsetSum Finset.univ fun k _ => (hibp k).2.1]
      _ = -(∫ p, drift p * φ p + flux p ∂ν.prod μ) := by
        congr 1
        apply integral_congr_ae
        apply Eventually.of_forall
        intro p
        dsimp only [drift, flux]
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [hdweq]
        ring
      _ = _ := by rw [integral_add hdriftint hfluxint]
  have hright : (∫ p, (B p - drift p) * φ p ∂ν.prod μ) =
      (∫ p, B p * φ p ∂ν.prod μ) - ∫ p, drift p * φ p ∂ν.prod μ := by
    simp_rw [sub_mul]
    exact integral_sub hBint hdriftint
  change (∫ p, f p * ∑ k, fderiv ℝ (dw k) p (0, v k) ∂ν.prod μ) ≤
    ∫ p, (B p - drift p) * φ p ∂ν.prod μ at hcmp
  rw [hleft, hright] at hcmp
  change 0 ≤ ∫ p, B p * φ p + flux p ∂ν.prod μ
  rw [integral_add hBint hfluxint]
  linarith

end DifferentialGeometry.Analysis.Calculus
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/WeakEquation/DirectionalDrift.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/WeakEquation/MatrixDrift.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace DifferentialGeometry.Analysis.Calculus

theorem integral_add_matrix_spatial_derivative_mul_nonneg_of_ae_approximate_upper_contacts
    {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] [Fintype κ]
    {ν : Measure ℝ} {μ : Measure E} [IsFiniteMeasureOnCompacts ν] [Measure.IsAddHaarMeasure μ]
    {f : ℝ × E → ℝ} {J : Set ℝ} {V : Set E}
    (hlip : LocallyLipschitzOn (J ×ˢ V) f) (hJ : IsOpen J) (hV : IsOpen V)
    (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hconc : ∀ s ∈ J, ConcaveOn ℝ V (fun z => f (s, z) - A z z / 2))
    (e : Module.Basis ι ℝ E) (v : κ → E) (w : κ → ℝ × E → ℝ)
    (hw : ∀ j, ContDiffOn ℝ 2 (w j) (J ×ˢ V))
    (hwn : ∀ j, ∀ p ∈ J ×ˢ V, 0 ≤ w j p)
    (C : ι → ι → ℝ × E → ℝ)
    (hC : ∀ p ∈ J ×ˢ V, ∀ i j,
      C i j p = ∑ m, w m p * e.repr (v m) i * e.repr (v m) j)
    (B : ℝ × E → ℝ) (hB : LocallyIntegrableOn B (J ×ˢ V) (ν.prod μ))
    (hcontact : ∀ᵐ p ∂ν.prod μ, p ∈ J ×ˢ V → ∀ ε : ℝ, 0 < ε →
      ∃ ψ : κ → ℝ → ℝ, (∀ j, ContDiffAt ℝ 2 (ψ j) 0) ∧
        (∀ j, ∀ᶠ t in 𝓝 0, f (p.1, p.2 + t • v j) ≤ ψ j t) ∧
        (∀ j, f p = ψ j 0) ∧
        (∑ j, w j p * deriv (deriv (ψ j)) 0) ≤ B p -
          (∑ ij : ι × ι, fderiv ℝ (fun z => C ij.1 ij.2 (p.1, z)) p.2 (e ij.1) *
            fderiv ℝ (fun z => f (p.1, z)) p.2 (e ij.2)) + ε)
    (φ : ℝ × E → ℝ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφV : tsupport φ ⊆ J ×ˢ V) (hφn : ∀ p, 0 ≤ φ p) :
    0 ≤ ∫ p, B p * φ p + ∑ ij : ι × ι, C ij.1 ij.2 p *
      fderiv ℝ (fun z => f (p.1, z)) p.2 (e ij.1) *
        fderiv ℝ φ p (0, e ij.2) ∂ν.prod μ := by
  classical
  have hcontact' : ∀ᵐ p ∂ν.prod μ, p ∈ J ×ˢ V → ∀ ε : ℝ, 0 < ε →
      ∃ ψ : κ → ℝ → ℝ, (∀ j, ContDiffAt ℝ 2 (ψ j) 0) ∧
        (∀ j, ∀ᶠ t in 𝓝 0, f (p.1, p.2 + t • v j) ≤ ψ j t) ∧
        (∀ j, f p = ψ j 0) ∧
        (∑ j, w j p * deriv (deriv (ψ j)) 0) ≤ B p -
          (∑ j, fderiv ℝ (w j) p (0, v j) *
            fderiv ℝ (fun z => f (p.1, z)) p.2 (v j)) + ε := by
    filter_upwards [hcontact] with p hp hpJV ε hε
    obtain ⟨ψ, hψ, hu, heq, hb⟩ := hp hpJV ε hε
    have hslice : DifferentiableAt ℝ (fun z : E => (p.1, z)) p.2 :=
      (differentiableAt_const p.1).prodMk differentiableAt_id
    have hwd (j : κ) : DifferentiableAt ℝ (w j) p :=
      ((hw j p hpJV).contDiffAt ((hJ.prod hV).mem_nhds hpJV)).differentiableAt
        (by norm_num)
    have hws (j : κ) : DifferentiableAt ℝ (fun z => w j (p.1, z)) p.2 := by
      simpa only [Function.comp_def] using
        DifferentiableAt.comp (𝕜 := ℝ) (g := w j) (f := fun z : E => (p.1, z))
          p.2 (hwd j) hslice
    have hwder (j : κ) (z : E) :
        fderiv ℝ (fun u => w j (p.1, u)) p.2 z = fderiv ℝ (w j) p (0, z) := by
      have hcomp := HasFDerivAt.comp (𝕜 := ℝ)
        (g := w j) (f := fun z : E => (p.1, z)) p.2 (hwd j).hasFDerivAt
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
      exact congrArg (fun D => D z) hcomp.fderiv
    have hdiv := sum_fderiv_mul_eq_of_rank_one_coefficients
      e Finset.univ (fun j z => w j (p.1, z)) v (fun i j z => C i j (p.1, z))
      p.2 (fderiv ℝ (fun z => f (p.1, z)) p.2)
      (fun j _ => hws j) (fun i j => by
        filter_upwards [hV.mem_nhds hpJV.2] with z hz
        exact hC (p.1, z) ⟨hpJV.1, hz⟩ i j)
    simp only [hwder] at hdiv
    refine ⟨ψ, hψ, hu, heq, ?_⟩
    simpa only [Fintype.sum_prod_type, hdiv] using hb
  have hweak :=
    integral_add_sum_spatial_derivative_mul_nonneg_of_ae_approximate_upper_contacts
      hlip hJ hV A hconc v w hw hwn B hB hcontact' φ hφ hφc hφV hφn
  convert hweak using 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  apply congrArg (fun z : ℝ => B p * φ p + z)
  by_cases hp : p ∈ tsupport φ
  · let df := fderiv ℝ (fun z => f (p.1, z)) p.2
    let dt : E →L[ℝ] ℝ := (fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ E)
    have hsum := ContinuousLinearMap.sum_mul_apply_diagonal_eq_sum_coordinates
      (df.smulRight dt) e Finset.univ (fun j => w j p) v (fun i j => C i j p)
      (fun i j => hC p (hφV hp) i j)
    simpa only [Fintype.sum_prod_type, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      df, dt, mul_assoc] using hsum.symm
  · rw [fderiv_of_notMem_tsupport ℝ hp]
    simp only [zero_apply, mul_zero, Finset.sum_const_zero]

end DifferentialGeometry.Analysis.Calculus
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/WeakEquation/MatrixDrift.lean ======
