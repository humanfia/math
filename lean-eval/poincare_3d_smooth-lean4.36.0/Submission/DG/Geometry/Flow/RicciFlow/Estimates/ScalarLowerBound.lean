-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/CutoffIntegral.lean, DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Scalar/Localized.lean, DifferentialGeometry/Geometry/Comparison/DistanceIndex.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Distance/LocalRicciBound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Distance/Laplacian.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Distance/LocalCutoff.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/ScalarLowerBound.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Submission.DG.Analysis.Calculus.Cutoff.Profile
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.FirstContact
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization
import Submission.DG.Geometry.Comparison.Variation.PerpendicularFrame.IndexForm
import Submission.DG.Geometry.Comparison.Variation.Jacobi.Basic
import Submission.DG.Geometry.Comparison.Laplacian.Radial
import Submission.DG.Geometry.Exponential.Variation.Radial
import Submission.DG.Geometry.Comparison.Variation.RicciIntegral
import Submission.DG.Geometry.Comparison.DistanceCutoff
import Submission.DG.Geometry.Metric.Family.QuadraticBounds
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic
import Submission.DG.Geometry.Comparison.Distance.Calabi
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Distance.CalabiSupport
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Distance.Barrier
import Submission.DG.Geometry.Curvature.Bounds.ScalarNorm
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Regularity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/CutoffIntegral.lean ======
section


noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem CutoffProfile.integral_deriv_sq_add_weighted_le_of_bound_near_zero
    {R : ℝ → ℝ} {L r n K : ℝ} (hr : 0 < r) (hrL : r ≤ L)
    (hn : 0 ≤ n) (hK : 0 ≤ K)
    (hR : IntervalIntegrable R volume 0 L)
    (hRic : ∀ s ∈ Icc (0 : ℝ) r, R s ≤ K) :
    let φ := fun s => 1 - CutoffProfile.value (1 + s / r)
    (∫ s in (0 : ℝ)..L,
      (n * deriv φ s ^ 2 + (1 - φ s ^ 2) * R s)) ≤
        n * CutoffProfile.derivBound ^ 2 / r + K * r := by
  let φ : ℝ → ℝ := fun s => 1 - CutoffProfile.value (1 + s / r)
  have hφ : ContDiff ℝ ∞ φ :=
    contDiff_const.sub (CutoffProfile.contDiff.comp (contDiff_const.add (contDiff_id.div_const r)))
  have hφd : deriv φ = fun s => -deriv CutoffProfile.value (1 + s / r) / r := by
    funext s
    have harg : HasDerivAt (fun s : ℝ => 1 + s / r) (1 / r) s :=
      ((hasDerivAt_id s).div_const r).const_add 1
    have hcomp := ((CutoffProfile.contDiff.differentiable (by simp) (1 + s / r)).hasDerivAt.comp s harg).const_sub 1
    simpa only [φ, Function.comp_def, zero_sub, div_eq_mul_inv, one_mul, neg_mul] using hcomp.deriv
  have hφrange (s : ℝ) : φ s ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨h0, h1⟩ := CutoffProfile.mem_Icc (1 + s / r)
    constructor <;> dsimp only [φ] <;> linarith
  have hφone (s : ℝ) (hs : r ≤ s) : φ s = 1 := by
    have harg : 2 ≤ 1 + s / r := by
      have : 1 ≤ s / r := (le_div_iff₀ hr).mpr (by simpa using hs)
      linarith
    simp only [φ, CutoffProfile.zero_of_two_le harg, sub_zero]
  have hφd0 (s : ℝ) (hs : r ≤ s) : deriv φ s = 0 := by
    have harg : 2 ≤ 1 + s / r := by
      have : 1 ≤ s / r := (le_div_iff₀ hr).mpr (by simpa using hs)
      linarith
    simp only [hφd, CutoffProfile.deriv_zero_of_ge harg, neg_zero, zero_div]
  have hbound (s : ℝ) : deriv φ s ^ 2 ≤ CutoffProfile.derivBound ^ 2 / r ^ 2 := by
    rw [hφd, div_pow, neg_sq]
    have hsq : (deriv CutoffProfile.value (1 + s / r)) ^ 2 ≤ CutoffProfile.derivBound ^ 2 := by
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) CutoffProfile.derivBound_nonneg).mpr
          (CutoffProfile.abs_deriv_le_derivBound (1 + s / r))
    exact div_le_div_of_nonneg_right hsq (sq_nonneg r)
  let f := fun s => n * deriv φ s ^ 2 + (1 - φ s ^ 2) * R s
  have hf : IntervalIntegrable f volume 0 L := by
    apply IntervalIntegrable.add
    · exact ((contDiff_infty_iff_deriv.mp hφ).2.continuous.pow 2).intervalIntegrable 0 L |>.const_mul n
    · exact hR.continuousOn_mul (continuous_const.sub (hφ.continuous.pow 2)).continuousOn
  have h0L : 0 ≤ L := hr.le.trans hrL
  have hf0r : IntervalIntegrable f volume 0 r := hf.mono_set (by
    simpa only [uIcc_of_le h0L, uIcc_of_le hr.le] using Icc_subset_Icc le_rfl hrL)
  have hfrL : IntervalIntegrable f volume r L := hf.mono_set (by
    simpa only [uIcc_of_le h0L, uIcc_of_le hrL] using Icc_subset_Icc hr.le le_rfl)
  have htail : ∫ s in r..L, f s = 0 := by
    have hz : (∫ s in r..L, f s) = ∫ s in r..L, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hs' : r ≤ s := (by simpa [uIcc_of_le hrL] using hs : s ∈ Icc r L).1
      simp only [f, hφone s hs', hφd0 s hs', zero_pow (by decide : 2 ≠ 0),
        mul_zero, one_pow, sub_self, zero_mul, add_zero]
    simpa using hz
  have hlocal : ∫ s in (0 : ℝ)..r, f s ≤
      r * (n * CutoffProfile.derivBound ^ 2 / r ^ 2 + K) := by
    have h := intervalIntegral.integral_mono_on hr.le hf0r
      (intervalIntegrable_const (c := n * CutoffProfile.derivBound ^ 2 / r ^ 2 + K))
      (fun s hs => by
        have hsq0 : 0 ≤ 1 - φ s ^ 2 := by nlinarith [(hφrange s).1, (hφrange s).2]
        have hric := mul_le_mul_of_nonneg_left (hRic s hs) hsq0
        have hsqK : (1 - φ s ^ 2) * K ≤ K := by nlinarith [mul_nonneg (sq_nonneg (φ s)) hK]
        have hd := mul_le_mul_of_nonneg_left (hbound s) hn
        dsimp only [f]
        calc
          n * deriv φ s ^ 2 + (1 - φ s ^ 2) * R s ≤
              n * (CutoffProfile.derivBound ^ 2 / r ^ 2) + K := add_le_add hd (hric.trans hsqK)
          _ = n * CutoffProfile.derivBound ^ 2 / r ^ 2 + K := by ring)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h
  change (∫ s in (0 : ℝ)..L, f s) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hf0r hfrL, htail, add_zero]
  convert hlocal using 1
  field_simp [hr.ne']

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/CutoffIntegral.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Scalar/Localized.lean ======
section


noncomputable section

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [VectorBundle ℝ E (TangentSpace I : M → Type _)]

private theorem parabolic_time_mul_at
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (X : ℝ → (x : M) → TangentSpace I x)
    {T t : ℝ} {u : ℝ → M → ℝ} {x : M}
    (huniq : UniqueDiffWithinAt ℝ (Icc 0 T) t)
    (hu_time : DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 T) t)
    (hu : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y)
    (hgu : MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (u t) y) x) :
    parabolicOperatorWithDrift (I := I) G T X (fun s y => s * u s y) t x =
      u t x + t * parabolicOperatorWithDrift (I := I) G T X u t x := by
  unfold parabolicOperatorWithDrift heatOperatorWithDrift
  rw [derivWithin_fun_mul differentiableWithinAt_fun_id hu_time, derivWithin_id' (𝕜 := ℝ) (s := Icc 0 T) (x := t) huniq]
  change _ - (laplacianAt (I := I) G t (t • u t) x +
    driftTerm (I := I) G t (X t) (t • u t) x) = _
  rw [laplacianAt_smul_at (I := I) G t t hu hgu,
    driftTerm_const_smul (I := I) G t (X t) t hu.self_of_nhds]
  ring

private theorem parabolic_time_mul_nonpos_at_spacetime_min
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (X : ℝ → (x : M) → TangentSpace I x)
    {t : ℝ} (ht : 0 < t) {x : M} (hx : I.IsInteriorPoint x)
    (q : ℝ → M → ℝ)
    (hq_time : DifferentiableWithinAt ℝ (fun s => q s x) (Icc 0 t) t)
    (hq : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (q t) y)
    (hgq : MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (q t) y) x)
    (hmin : IsLocalMinOn (fun p : ℝ × M => p.1 * q p.1 p.2)
      (Icc 0 t ×ˢ (Set.univ : Set M)) (t, x)) :
    q t x + t * parabolicOperatorWithDrift (I := I) G t X q t x ≤ 0 := by
  have hgtq : MDiffAt (T% fun y =>
      gradientFun (I := I) (G.metric t) (fun z => t * q t z) y) x := by
    refine (hgq.smul_const_section (a := t)).congr_of_eventuallyEq ?_
    filter_upwards [hq] with y hy
    exact congrArg (fun w => (⟨y, w⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      (gradientFun_const_smul (I := I) (G.metric t) t hy)
  have hL := derivWithin_sub_heatOperatorWithDrift_nonpos_at_spacetime_min
    (I := I) G X (psi := fun s y => s * q s y)
    ht hmin hx (hq.self_of_nhds.const_smul t)
    (hq.mono fun y hy => hy.const_smul t) hgtq
  change parabolicOperatorWithDrift (I := I) G t X (fun s y => s * q s y) t x ≤ 0 at hL
  rw [parabolic_time_mul_at G X ((uniqueDiffOn_Icc ht) t ⟨ht.le, le_rfl⟩)
    hq_time hq hgq] at hL
  exact hL

private theorem isLocalMin_of_time_mul_spacetime_min
    {t : ℝ} (ht : 0 < t) {x : M} {q : ℝ → M → ℝ}
    (hmin : IsLocalMinOn (fun p : ℝ × M => p.1 * q p.1 p.2)
      (Icc 0 t ×ˢ (Set.univ : Set M)) (t, x)) :
    IsLocalMin (q t) x := by
  have hspace : IsLocalMin (fun y => t * q t y) x := by
    rw [← isLocalMinOn_univ_iff]
    exact hmin.comp_continuousOn
      (s := Set.univ) (g := fun y : M => (t, y))
      (by intro y hy; exact ⟨⟨ht.le, le_rfl⟩, hy⟩)
      (continuous_const.prodMk continuous_id).continuousOn (Set.mem_univ x)
  filter_upwards [hspace] with y hy
  exact (mul_le_mul_iff_right₀ ht).mp hy

omit [VectorBundle ℝ E (TangentSpace I : M → Type _)] in
private theorem gradient_inner_eq_at_product_min
    (g : SmoothRiemannianMetric I M) {φ u : M → ℝ} {x : M}
    (hx : I.IsInteriorPoint x)
    (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ x)
    (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u x)
    (hmin : IsLocalMin (fun y => φ y * u y) x) :
    φ x * g.inner x (gradientFun (I := I) g φ x) (gradientFun (I := I) g u x) +
      u x * g.inner x (gradientFun (I := I) g φ x) (gradientFun (I := I) g φ x) = 0 := by
  have hzero := gradientFun_eq_zero_at_spatial_min_of_isInteriorPoint
    (I := I) g hmin hx (hφ.mul hu)
  rw [gradientFun_mul (I := I) g hφ hu] at hzero
  have hcross := congrArg (fun w => g.inner x (gradientFun (I := I) g φ x) w) hzero
  simpa only [map_add, map_smul, map_zero, smul_eq_mul] using hcross

private theorem cutoff_parabolic_inequality_at_spacetime_min
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (X : ℝ → (x : M) → TangentSpace I x)
    {t : ℝ} (ht : 0 < t) {x : M} (hx : I.IsInteriorPoint x)
    (φ u : ℝ → M → ℝ)
    (hφ_time : DifferentiableWithinAt ℝ (fun s => φ s x) (Icc 0 t) t)
    (hu_time : DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 t) t)
    (hφ : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y)
    (hu : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y)
    (hgφ : MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (φ t) y) x)
    (hgu : MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (u t) y) x)
    (hmin : IsLocalMinOn (fun p : ℝ × M => p.1 * (φ p.1 p.2 * u p.1 p.2))
      (Icc 0 t ×ˢ (Set.univ : Set M)) (t, x))
    (hφnonneg : 0 ≤ φ t x) :
    φ t x ^ 2 * u t x + t * φ t x ^ 2 *
      parabolicOperatorWithDrift (I := I) G t X u t x +
      t * φ t x * u t x * parabolicOperatorWithDrift (I := I) G t X φ t x +
      2 * t * u t x * (G.metric t).inner x (gradientAt (I := I) G t (φ t) x)
        (gradientAt (I := I) G t (φ t) x) ≤ 0 := by
  let q : ℝ → M → ℝ := fun s y => φ s y * u s y
  have hq : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (q t) y := by
    filter_upwards [hφ, hu] with y hφy huy
    exact hφy.mul huy
  have hgq := mdifferentiableAt_gradientFun_mul (G.metric t) hφ hu hgφ hgu
  have hL := parabolic_time_mul_nonpos_at_spacetime_min G X ht hx q
    (hφ_time.mul hu_time) hq hgq hmin
  have hminq := isLocalMin_of_time_mul_spacetime_min (q := q) (x := x) ht hmin
  have hcross := gradient_inner_eq_at_product_min (G.metric t) hx
    hφ.self_of_nhds hu.self_of_nhds hminq
  change φ t x * (G.metric t).inner x (gradientAt (I := I) G t (φ t) x)
    (gradientAt (I := I) G t (u t) x) +
    u t x * (G.metric t).inner x (gradientAt (I := I) G t (φ t) x)
      (gradientAt (I := I) G t (φ t) x) = 0 at hcross
  have hproduct := parabolic_mul_nhds (I := I) (G := G) t X φ u t x
    hφ_time hu_time hφ hu hgφ hgu
  change parabolicOperatorWithDrift (I := I) G t X q t x = _ at hproduct
  rw [hproduct] at hL
  dsimp only [q] at hL
  have hscaled := mul_le_mul_of_nonneg_left hL hφnonneg
  linear_combination hscaled + 2 * t * hcross

private theorem cutoff_quadratic_bound
    {t φ u c δ ε Pu Pφ B : ℝ}
    (ht : 0 < t) (hφpos : 0 < φ) (hφle : φ ≤ 1) (huneg : u < 0)
    (hc : 0 < c) (hPu : c * u ^ 2 ≤ Pu) (hPφ : Pφ ≤ δ)
    (hgrad : B ≤ ε * φ)
    (hL : φ ^ 2 * u + t * φ ^ 2 * Pu + t * φ * u * Pφ + 2 * t * u * B ≤ 0) :
    -(1 + t * (δ + 2 * ε)) / c ≤ t * (φ * u) := by
  have hscaled := mul_le_mul_of_nonneg_left hL ht.le
  have hreac := mul_le_mul_of_nonneg_left hPu (sq_nonneg (t * φ))
  have hcut := mul_le_mul_of_nonpos_left hPφ
    (show t ^ 2 * φ * u ≤ 0 from
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg t) hφpos.le) huneg.le)
  have hgradient := mul_le_mul_of_nonpos_left hgrad
    (show 2 * t ^ 2 * u ≤ 0 from
      mul_nonpos_of_nonneg_of_nonpos (by positivity) huneg.le)
  have hbound : c * (t * (φ * u)) ^ 2 +
      (t * (φ * u)) * φ + t * (t * (φ * u)) * (δ + 2 * ε) ≤ 0 := by
    nlinarith only [hscaled, hreac, hcut, hgradient]
  have hvneg : t * (φ * u) < 0 :=
    mul_neg_of_pos_of_neg ht (mul_neg_of_pos_of_neg hφpos huneg)
  have hplateau := mul_le_mul_of_nonpos_left hφle hvneg.le
  have hfactor : (t * (φ * u)) * (c * (t * (φ * u)) + 1 + t * (δ + 2 * ε)) ≤ 0 := by
    nlinarith only [hbound, hplateau]
  have hnonneg := nonneg_of_mul_nonpos_right hfactor hvneg
  apply (div_le_iff₀ hc).2
  nlinarith only [hnonneg]

theorem cutoff_quadratic_lower_bound_at_spacetime_min
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (X : ℝ → (x : M) → TangentSpace I x)
    {t : ℝ} (ht : 0 < t) {x : M} (hx : I.IsInteriorPoint x)
    (φ u : ℝ → M → ℝ)
    (hφ_time : DifferentiableWithinAt ℝ (fun s => φ s x) (Icc 0 t) t)
    (hu_time : DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 t) t)
    (hφ : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y)
    (hu : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y)
    (hgφ : MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (φ t) y) x)
    (hgu : MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (u t) y) x)
    (hmin : IsLocalMinOn (fun p : ℝ × M => p.1 * (φ p.1 p.2 * u p.1 p.2))
      (Icc 0 t ×ˢ (Set.univ : Set M)) (t, x))
    (hφpos : 0 < φ t x) (hφle : φ t x ≤ 1) (huneg : u t x < 0)
    {c δ ε : ℝ} (hc : 0 < c)
    (hPu : c * u t x ^ 2 ≤ parabolicOperatorWithDrift (I := I) G t X u t x)
    (hPφ : parabolicOperatorWithDrift (I := I) G t X φ t x ≤ δ)
    (hgrad : (G.metric t).inner x (gradientAt (I := I) G t (φ t) x)
      (gradientAt (I := I) G t (φ t) x) ≤ ε * φ t x) :
    -(1 + t * (δ + 2 * ε)) / c ≤ t * (φ t x * u t x) := by
  exact cutoff_quadratic_bound ht hφpos hφle huneg hc hPu hPφ hgrad
    (cutoff_parabolic_inequality_at_spacetime_min G X ht hx φ u
      hφ_time hu_time hφ hu hgφ hgu hmin hφpos.le)


theorem cutoff_quadratic_lower_bound_of_lower_support_at_spacetime_min
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (X : ℝ → (x : M) → TangentSpace I x)
    {t : ℝ} (ht : 0 < t) {x : M} (hx : I.IsInteriorPoint x)
    (χ φ u : ℝ → M → ℝ)
    (hφ_time : DifferentiableWithinAt ℝ (fun s => φ s x) (Icc 0 t) t)
    (hu_time : DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 t) t)
    (hφ : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y)
    (hu : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y)
    (hgφ : MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (φ t) y) x)
    (hgu : MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (u t) y) x)
    (hu_cont : ContinuousWithinAt (fun p : ℝ × M => u p.1 p.2)
      (Icc 0 t ×ˢ (Set.univ : Set M)) (t, x))
    (hφχ : ∀ᶠ p in 𝓝[Icc 0 t ×ˢ (Set.univ : Set M)] (t, x), φ p.1 p.2 ≤ χ p.1 p.2)
    (hφeq : φ t x = χ t x)
    (hχpos : 0 < χ t x) (hχle : χ t x ≤ 1) (huneg : u t x < 0)
    (hmin : IsLocalMinOn (fun p : ℝ × M => p.1 * (χ p.1 p.2 * u p.1 p.2))
      (Icc 0 t ×ˢ (Set.univ : Set M)) (t, x))
    {c δ ε : ℝ} (hc : 0 < c)
    (hPu : c * u t x ^ 2 ≤ parabolicOperatorWithDrift (I := I) G t X u t x)
    (hPφ : parabolicOperatorWithDrift (I := I) G t X φ t x ≤ δ)
    (hgrad : (G.metric t).inner x (gradientAt (I := I) G t (φ t) x)
      (gradientAt (I := I) G t (φ t) x) ≤ ε * φ t x) :
    -(1 + t * (δ + 2 * ε)) / c ≤ t * (χ t x * u t x) := by
  have hminφ : IsLocalMinOn (fun p : ℝ × M => p.1 * (φ p.1 p.2 * u p.1 p.2))
      (Icc 0 t ×ˢ (Set.univ : Set M)) (t, x) := by
    have hunear : ∀ᶠ p in 𝓝[Icc 0 t ×ˢ (Set.univ : Set M)] (t, x), u p.1 p.2 < 0 :=
      hu_cont.preimage_mem_nhdsWithin (Iio_mem_nhds huneg)
    filter_upwards [hmin, hφχ, hunear, self_mem_nhdsWithin] with p hminp hφχp hunegp hp
    rw [hφeq]
    exact hminp.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonpos_right hφχp hunegp.le) hp.1.1)
  rw [← hφeq]
  exact cutoff_quadratic_lower_bound_at_spacetime_min G X ht hx φ u
    hφ_time hu_time hφ hu hgφ hgu hminφ (hφeq.symm ▸ hχpos)
    (hφeq.symm ▸ hχle) huneg hc hPu hPφ hgrad


theorem cutoff_quadratic_lower_bound_on_compact_support
    [I.Boundaryless]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (X : ℝ → (x : M) → TangentSpace I x)
    {T c δ ε : ℝ} (hT : 0 ≤ T) (hc : 0 < c) (herror : 0 ≤ δ + 2 * ε)
    (χ u : ℝ → M → ℝ)
    (K : Set M) (hK : IsCompact K)
    (hχ : ∀ t ∈ Icc 0 T, ∀ x, χ t x ∈ Icc 0 1)
    (hsupport : ∀ t ∈ Icc 0 T, ∀ x ∉ K, χ t x = 0)
    (hcont : ContinuousOn (fun p : ℝ × M => p.1 * (χ p.1 p.2 * u p.1 p.2))
      (Icc 0 T ×ˢ K))
    (hu_cont : ContinuousOn (fun p : ℝ × M => u p.1 p.2)
      (Icc 0 T ×ˢ (Set.univ : Set M)))
    (hu_time : ∀ t ∈ Ioc 0 T, ∀ x,
      DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 t) t)
    (hu_space : ∀ t ∈ Ioc 0 T, ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) x)
    (hu_grad : ∀ t ∈ Ioc 0 T, ∀ x,
      MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (u t) y) x)
    (hPu : ∀ t ∈ Ioc 0 T, ∀ x,
      c * u t x ^ 2 ≤ parabolicOperatorWithDrift (I := I) G t X u t x)
    (hcut : ∀ t ∈ Ioc 0 T, ∀ x, 0 < χ t x → u t x < 0 →
      ∃ φ : ℝ → M → ℝ,
        φ t x = χ t x ∧
        (∀ᶠ p in 𝓝[Icc 0 t ×ˢ (Set.univ : Set M)] (t, x), φ p.1 p.2 ≤ χ p.1 p.2) ∧
        DifferentiableWithinAt ℝ (fun s => φ s x) (Icc 0 t) t ∧
        (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y) ∧
        MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (φ t) y) x ∧
        parabolicOperatorWithDrift (I := I) G t X φ t x ≤ δ ∧
        (G.metric t).inner x (gradientAt (I := I) G t (φ t) x)
          (gradientAt (I := I) G t (φ t) x) ≤ ε * φ t x) :
    ∀ t ∈ Icc 0 T, ∀ x, -(1 + T * (δ + 2 * ε)) / c ≤ t * (χ t x * u t x) := by
  classical
  let w : ℝ × M → ℝ := fun p => p.1 * (χ p.1 p.2 * u p.1 p.2)
  have hboundneg : -(1 + T * (δ + 2 * ε)) / c < 0 := by
    exact div_neg_of_neg_of_pos (by nlinarith [mul_nonneg hT herror]) hc
  intro t ht x
  by_contra hnot
  have hbad : w (t, x) < -(1 + T * (δ + 2 * ε)) / c := lt_of_not_ge hnot
  have hbadneg : w (t, x) < 0 := hbad.trans hboundneg
  have hxK : x ∈ K := by
    by_contra hx
    have hzero := hsupport t ht x hx
    simp only [w, hzero, zero_mul, mul_zero] at hbadneg
    exact (lt_irrefl 0 hbadneg)
  obtain ⟨p, hp, hpmin⟩ := (isCompact_Icc.prod hK).exists_isMinOn
    (show (Icc 0 T ×ˢ K).Nonempty from ⟨(t, x), ht, hxK⟩) hcont
  have hpbad : w p < -(1 + T * (δ + 2 * ε)) / c :=
    (hpmin (show (t, x) ∈ Icc 0 T ×ˢ K from ⟨ht, hxK⟩)).trans_lt hbad
  have hpneg : w p < 0 := hpbad.trans hboundneg
  have hptime : 0 < p.1 := by
    have hpne : p.1 ≠ 0 := by
      intro heq
      simp only [w, heq, zero_mul] at hpneg
      exact (lt_irrefl 0 hpneg)
    exact lt_of_le_of_ne hp.1.1 (Ne.symm hpne)
  have hpreg : p.1 ∈ Ioc 0 T := ⟨hptime, hp.1.2⟩
  have hχp := hχ p.1 hp.1 p.2
  have hχpos : 0 < χ p.1 p.2 := by
    have hχne : χ p.1 p.2 ≠ 0 := by
      intro heq
      simp only [w, heq, zero_mul, mul_zero] at hpneg
      exact (lt_irrefl 0 hpneg)
    exact lt_of_le_of_ne hχp.1 (Ne.symm hχne)
  have huneg : u p.1 p.2 < 0 := by
    have hmul : χ p.1 p.2 * u p.1 p.2 < 0 :=
      (neg_of_mul_neg_right hpneg hptime.le)
    exact (neg_of_mul_neg_right hmul hχpos.le)
  have hmin : IsMinOn w (Icc 0 p.1 ×ˢ (Set.univ : Set M)) p := by
    intro q hq
    have hqT : q.1 ∈ Icc 0 T := ⟨hq.1.1, hq.1.2.trans hp.1.2⟩
    by_cases hqK : q.2 ∈ K
    · exact hpmin ⟨hqT, hqK⟩
    · have hzero : w q = 0 := by simp only [w, hsupport q.1 hqT q.2 hqK, zero_mul, mul_zero]
      exact hpneg.le.trans_eq hzero.symm
  obtain ⟨φ, hφeq, hφχ, hφtime, hφspace, hφgrad, hφP, hφg⟩ :=
    hcut p.1 hpreg p.2 hχpos huneg
  have hucont : ContinuousWithinAt (fun q : ℝ × M => u q.1 q.2)
      (Icc 0 p.1 ×ˢ (Set.univ : Set M)) p := by
    apply (hu_cont p (show p ∈ Icc 0 T ×ˢ (Set.univ : Set M) from ⟨hp.1, mem_univ _⟩)).mono
    intro q hq
    exact ⟨⟨hq.1.1, hq.1.2.trans hp.1.2⟩, hq.2⟩
  have hlocal := cutoff_quadratic_lower_bound_of_lower_support_at_spacetime_min
    G X hptime BoundarylessManifold.isInteriorPoint χ φ u hφtime
    (hu_time p.1 hpreg p.2) hφspace (Eventually.of_forall (hu_space p.1 hpreg))
    hφgrad (hu_grad p.1 hpreg p.2) hucont hφχ hφeq hχpos hχp.2 huneg
    hmin.isLocalMinOn hc (hPu p.1 hpreg p.2) hφP hφg
  have hmono : -(1 + T * (δ + 2 * ε)) / c ≤ -(1 + p.1 * (δ + 2 * ε)) / c := by
    apply div_le_div_of_nonneg_right _ hc.le
    linarith [mul_le_mul_of_nonneg_right hp.1.2 herror]
  exact not_lt_of_ge (hmono.trans hlocal) hpbad

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Scalar/Localized.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/DistanceIndex.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

open Bundle Filter Function Manifold Set
open scoped ContDiff Manifold Matrix Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian

open Exponential
open Variation
open CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem intrinsicJacobi_endpoint_indexForm_le_of_minimizing
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u w : TangentSpace I p) (L : Real)
    (hL : 0 < L)
    (hu : g.inner p u u = 1)
    (huw : g.inner p u w = 0)
    (hmin : ∀ η : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 η (Set.Icc 0 L) →
      η 0 = p →
      η L = intrinsicGeodesic (I := I) g hEnorm p u L →
      arcLength (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u) 0 L ≤
        arcLength (I := I) g η 0 L)
    (F : Fin (Module.finrank Real E - 1) →
      ∀ t : Real, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm p u t))
    (hFdiff : ∀ i, ∀ t ∈ Set.Icc (0 : Real) L,
      DifferentiableAt Real (chartRepAt (I := I)
        (intrinsicGeodesic (I := I) g hEnorm p u) (F i) t) t)
    (hFpar : ∀ i, ∀ t ∈ Set.Icc (0 : Real) L,
      covDerivAlong (I := I) g (intrinsicGeodesic (I := I) g hEnorm p u) (F i) t = 0)
    (hFON : ∀ t ∈ Set.Icc (0 : Real) L, ∀ i j,
      g.inner (intrinsicGeodesic (I := I) g hEnorm p u t) (F i t) (F j t) =
        if i = j then 1 else 0)
    (hFperp : ∀ t ∈ Set.Icc (0 : Real) L, ∀ i,
      g.inner (intrinsicGeodesic (I := I) g hEnorm p u t) (F i t)
        (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm p u) t) = 0)
    (hFbundle : ∀ i, ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun t => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (intrinsicGeodesic (I := I) g hEnorm p u t) (F i t)))
    (φ : Real → Real) (hφ : ContDiff Real ∞ φ)
    (hφ0 : φ 0 = 0) (hφL : φ L = 1) :
    let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
    let J := intrinsicJacobi (I := I) g hEnorm p u w
    let c := perpCoeff (I := I) g F J L
    let V := fun s => perpFrameLift (I := I) F (fun q => φ q • c) s
    g.inner (γ L) (covDerivAlong (I := I) g γ J L) (J L) ≤
      indexForm (I := I) g γ 0 L V V := by
  classical
  dsimp only
  let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
  let J : ∀ t, TangentSpace I (γ t) :=
    intrinsicJacobi (I := I) g hEnorm p u w
  let DJ : ∀ t, TangentSpace I (γ t) :=
    fun t => covDerivAlong (I := I) g γ J t
  have hγ_smooth : ContMDiff 𝓘(Real, Real) I ∞ γ := by
    apply contMDiffOn_univ.mp
    refine Geodesic.isGeodesicOn_contMDiffOn_infty
      (I := I) g isOpen_univ ?_ ?_
    · exact
        (intrinsicGeodesic_isGeodesic (I := I) g hEnorm p u).isGeodesicOn
          Set.univ
    · exact
        (intrinsicGeodesic_continuous (I := I) g hEnorm p u).continuousOn
  have hgeo : Geodesic.IsGeodesic (I := I) g γ := by
    simpa only [γ] using
      intrinsicGeodesic_isGeodesic (I := I) g hEnorm p u
  have hUnit : ∀ t ∈ Set.Icc (0 : Real) L,
      g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) = 1 := by
    intro t _
    exact (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u t).trans hu
  have hJdiff : ∀ t, DifferentiableAt Real
      (chartRepAt (I := I) γ J t) t := by
    intro t
    simpa only [γ, J] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u w t).1
  have hDJdiff : ∀ t, DifferentiableAt Real
      (chartRepAt (I := I) γ DJ t) t := by
    intro t
    simpa only [γ, J, DJ] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u w t).2
  have hJac : IsJacobiAlong (I := I) g γ J := by
    rw [show γ = fun t =>
      intrinsicGeodesic (I := I) g hEnorm p u t by rfl]
    with_unfolding_all exact
      (intrinsic_jacobi (I := I) g hEnorm p (u : E) (w : E))
  have hJ0 : J 0 = 0 := by
    simpa only [γ, J] using
      intrinsicJacobi_zero (I := I) g hEnorm p u w
  have hJperp : ∀ t,
      g.inner (γ t) (J t) (curveVelocity (I := I) γ t) = 0 := by
    intro t
    by_cases ht : t = 0
    · subst t
      rw [hJ0]
      simp
    · rw [g.symm (γ t) (J t) (curveVelocity (I := I) γ t)]
      simpa only [γ, J] using
        intrinsicJacobi_perp_ne (I := I) g hEnorm p u w ht huw
  let f : Real → Real → M := fun s t =>
    intrinsicGeodesic (I := I) g hEnorm p
      (show TangentSpace I p from (u : E) + s • (w : E)) t
  have hf : IsSmoothVariation (I := I) f := by
    change ContMDiff (𝓘(Real, Real).prod 𝓘(Real, Real)) I (8 : Nat)
      (fun q : Real × Real =>
        intrinsicGeodesic (I := I) g hEnorm p (u + q.1 • w) q.2)
    with_unfolding_all exact
      ((intrinsicVar_smooth (I := I) g hEnorm p (u : E) (w : E)).of_le
        ENat.LEInfty.out)
  have hf_infty : ContMDiff
      (𝓘(Real, Real).prod 𝓘(Real, Real)) I ∞
      (fun q : Real × Real => f q.1 q.2) := by
    with_unfolding_all exact
      (intrinsicVar_smooth (I := I) g hEnorm p (u : E) (w : E))
  have hJ_bundle : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun t => TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (γ t) (J t)) := by
    have hbase : (fun t => f 0 t) = γ := by
      funext t
      simp only [f, γ, zero_smul, add_zero]
    have hfield :
        (fun t => mfderiv 𝓘(Real, Real) I (fun s => f s t) 0 (1 : Real)) =
          J := by
      funext t
      with_unfolding_all rfl
    have hraw := varField_smooth (I := I) f hf_infty
    refine hraw.congr fun t => ?_
    refine TotalSpace.ext (congrFun hbase t).symm ?_
    exact heq_of_eq (congrFun hfield t).symm
  let e : Fin (Module.finrank Real E - 1) →
      ∀ t, TangentSpace I (γ t) := F
  let R : Real →
      EuclideanSpace Real (Fin (Module.finrank Real E - 1)) →L[Real]
        EuclideanSpace Real (Fin (Module.finrank Real E - 1)) :=
    perpCurvOp (I := I) g γ e
  let y : Real → EuclideanSpace Real (Fin (Module.finrank Real E - 1)) :=
    perpCoeff (I := I) g e J
  let v : Real → EuclideanSpace Real (Fin (Module.finrank Real E - 1)) :=
    perpCoeff (I := I) g e DJ
  have hspeed (t : Real) (ht : t ∈ Set.Icc (0 : Real) L) :
      0 < g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) := by
    rw [hUnit t ht]
    exact zero_lt_one
  have hode (t : Real) (ht : t ∈ Set.Icc (0 : Real) L) :
      HasDerivAt y (v t) t ∧
        HasDerivAt v (-(R t) (y t)) t := by
    simpa only [y, v, R, e, DJ] using
      perpCoeff_ode (I := I) (n := ∞) (by simp) g γ e J t
        hγ_smooth.contMDiffAt
        (fun i => hFdiff i t ht)
        (hJdiff t) (hDJdiff t)
        (fun i => hFpar i t ht)
        (hJac t) (by simp) (hspeed t ht)
        (fun i => hFperp t ht i)
        (hJperp t) (fun i j => hFON t ht i j)
  have hsol : DifferentialGeometry.Analysis.ODE.IsJacobiFieldOn R 0 L y v :=
    { deriv_fst := fun t ht => (hode t ht).1.hasDerivWithinAt
      deriv_snd := fun t ht => (hode t ht).2.hasDerivWithinAt }
  have hR_smooth : ContDiff Real ∞ R := by
    simpa only [R, e] using
      perpCurv_smooth (I := I) g γ hγ_smooth e
        (fun i => hFbundle i)
  have hR_symm : ∀ t, ∀ a b :
      EuclideanSpace Real (Fin (Module.finrank Real E - 1)),
      inner Real (R t a) b = inner Real a (R t b) := by
    intro t a b
    simpa only [R, e] using
      perpCurv_symm (I := I) g γ e t a b
  have hy_smooth : ContDiff Real ∞ y := by
    simpa only [y, e] using
      perpCoeff_smooth (I := I) g e J
        (fun i => hFbundle i) hJ_bundle
  have hy0 : y 0 = 0 := by
    exact perpCoeff_zero (I := I) g e J 0 hJ0
  let c : EuclideanSpace Real (Fin (Module.finrank Real E - 1)) := y L
  let z : Real → EuclideanSpace Real (Fin (Module.finrank Real E - 1)) :=
    fun t => φ t • c
  let dz : Real → EuclideanSpace Real (Fin (Module.finrank Real E - 1)) :=
    fun t => deriv φ t • c
  have hz_deriv (t : Real) : HasDerivAt z (dz t) t :=
    (hφ.differentiable (by simp) t).hasDerivAt.smul_const c
  have hz_smooth : ContDiff Real ∞ z := hφ.smul_const c
  have hdz_smooth : ContDiff Real ∞ dz :=
    (contDiff_infty_iff_deriv.mp hφ).2.smul_const c
  have hz0 : z 0 = y 0 := by
    rw [hy0]
    simp only [z, hφ0, zero_smul]
  have hzL : z L = y L := by
    simp only [z, hφL, one_smul, c]
  let d := z - y
  let de := dz - v
  have hd_smooth : ContDiff Real ∞ d := hz_smooth.sub hy_smooth
  have hd_deriv (t : Real) (ht : t ∈ Set.Icc (0 : Real) L) :
      HasDerivAt d (de t) t := by
    exact (hz_deriv t).sub (hode t ht).1
  let D : ∀ t, TangentSpace I (γ t) :=
    fun t => perpFrameLift (I := I) e d t
  have hD_bundle : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun t => TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (γ t) (D t)) := by
    simpa only [D] using
      perpLift_smooth (I := I) hγ_smooth e d hd_smooth
        (fun i => hFbundle i)
  have hDperp : ∀ t ∈ Set.Icc (0 : Real) L,
      g.inner (γ t) (D t) (curveVelocity (I := I) γ t) = 0 := by
    intro t ht
    exact perpLift_perp (I := I) g e d t
      (curveVelocity (I := I) γ t) (fun i => hFperp t ht i)
  have hd0 : d 0 = 0 := by
    dsimp only [d]
    exact sub_eq_zero.mpr hz0
  have hdL : d L = 0 := by
    dsimp only [d]
    exact sub_eq_zero.mpr hzL
  have hD0 : D 0 = 0 :=
    perpLift_zero (I := I) e d 0 hd0
  have hDL : D L = 0 :=
    perpLift_zero (I := I) e d L hdL
  have hD_nonneg : 0 ≤ indexForm (I := I) g γ 0 L D D :=
    indexForm_nonneg_of_minimising_geodesic
      (I := I) g γ L D hL.le
      (hD_bundle.of_le
        (show (8 : ℕ∞ω) ≤ (∞ : ℕ∞ω) from ENat.LEInfty.out))
      (hgeo.isGeodesicOn (Set.Icc 0 L))
      (by
        intro η hη hη0 hηL
        apply hmin η hη
        · simpa only [γ, intrinsicGeodesic_zero] using hη0
        · simpa only [γ] using hηL)
      hUnit hDperp hD0 hDL
  have hindex_D := perpLift_indexForm (I := I) g γ e d d 0 L
    (fun t _ => hd_smooth.differentiable (by simp) t)
    (fun t _ => hd_smooth.differentiable (by simp) t)
    (fun i t ht => hFdiff i t (by simpa [Set.uIcc_of_le hL.le] using ht))
    (fun i t ht => hFpar i t (by simpa [Set.uIcc_of_le hL.le] using ht))
    (fun t ht i j => hFON t (by simpa [Set.uIcc_of_le hL.le] using ht) i j)
  have hderiv_d : ∀ t ∈ Set.Icc (0 : Real) L, deriv d t = de t := by
    intro t ht
    exact (hd_deriv t ht).deriv
  have hindex_deriv :
      DifferentialGeometry.Analysis.ODE.indexForm R 0 L d (deriv d) d (deriv d) =
        DifferentialGeometry.Analysis.ODE.indexForm R 0 L d de d de := by
    rw [DifferentialGeometry.Analysis.ODE.indexForm_def,
      DifferentialGeometry.Analysis.ODE.indexForm_def]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hL.le] at ht
    simp only [DifferentialGeometry.Analysis.ODE.indexIntegrand,
      hderiv_d t ht]
  have hsub : 0 ≤
      DifferentialGeometry.Analysis.ODE.indexForm R 0 L d de d de := by
    rw [hindex_D, hindex_deriv] at hD_nonneg
    exact hD_nonneg
  have hindex_le :
      DifferentialGeometry.Analysis.ODE.indexForm R 0 L y v y v ≤
        DifferentialGeometry.Analysis.ODE.indexForm R 0 L z dz z dz := by
    exact hsol.indexForm_le hL.le hR_smooth.continuous.continuousOn
      hR_symm
      (fun t ht => (hz_deriv t).hasDerivWithinAt)
      hdz_smooth.continuous.continuousOn hz0 hzL hsub
  have hindex_y :
      DifferentialGeometry.Analysis.ODE.indexForm R 0 L y v y v =
        inner Real (v L) (y L) := by
    rw [hsol.indexForm_eq_sub hL.le hR_smooth.continuous.continuousOn
      hsol.deriv_fst hsol.contOn_snd, hy0]
    simp
  have hJLperp :
      g.inner (γ L) (J L) (curveVelocity (I := I) γ L) = 0 :=
    hJperp L
  have hDJLperp :
      g.inner (γ L) (DJ L) (curveVelocity (I := I) γ L) = 0 := by
    rw [g.symm (γ L)]
    simpa only [γ, J, DJ] using
      intrinsicJacobi_dperp (I := I) g hEnorm p u w hL.ne' huw
  have hJ_expand : perpFrameLift (I := I) e y L = J L :=
    perpLift_coeff (I := I) g e J L (by simp)
      (hspeed L ⟨hL.le, le_rfl⟩)
      (fun i => hFperp L ⟨hL.le, le_rfl⟩ i) hJLperp
      (fun i j => hFON L ⟨hL.le, le_rfl⟩ i j)
  have hDJ_expand : perpFrameLift (I := I) e v L = DJ L :=
    perpLift_coeff (I := I) g e DJ L (by simp)
      (hspeed L ⟨hL.le, le_rfl⟩)
      (fun i => hFperp L ⟨hL.le, le_rfl⟩ i) hDJLperp
      (fun i j => hFON L ⟨hL.le, le_rfl⟩ i j)
  have hinner_coeff :
      g.inner (γ L) (DJ L) (J L) = inner Real (v L) (y L) := by
    rw [← hDJ_expand, ← hJ_expand]
    exact perpLift_inner (I := I) g e (v L) (y L) L
      (fun i j => hFON L ⟨hL.le, le_rfl⟩ i j)
  have hindex_z := perpLift_indexForm (I := I) g γ e z z 0 L
    (fun t _ => hz_smooth.differentiable (by simp) t)
    (fun t _ => hz_smooth.differentiable (by simp) t)
    (fun i t ht => hFdiff i t (by simpa [Set.uIcc_of_le hL.le] using ht))
    (fun i t ht => hFpar i t (by simpa [Set.uIcc_of_le hL.le] using ht))
    (fun t ht => hFON t (by simpa [Set.uIcc_of_le hL.le] using ht))
  have hdz : deriv z = dz := funext fun t => (hz_deriv t).deriv
  rw [hdz] at hindex_z
  change g.inner (γ L) (DJ L) (J L) ≤
    indexForm (I := I) g γ 0 L
      (fun t => perpFrameLift (I := I) e z t)
      (fun t => perpFrameLift (I := I) e z t)
  rw [hinner_coeff, hindex_z, ← hindex_y]
  exact hindex_le

private theorem sum_intrinsicJacobi_endpoint_deriv_le_weighted_ricci
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p)
    (w : Fin (Module.finrank Real E - 1) → TangentSpace I p) (L : Real)
    (hL : 0 < L)
    (hu : g.inner p u u = 1)
    (huw : ∀ i, g.inner p u (w i) = 0)
    (hmin : ∀ η : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 η (Set.Icc 0 L) →
      η 0 = p →
      η L = intrinsicGeodesic (I := I) g hEnorm p u L →
      arcLength (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u) 0 L ≤
        arcLength (I := I) g η 0 L)
    (F : Fin (Module.finrank Real E - 1) →
      ∀ t : Real, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm p u t))
    (hFdiff : ∀ i, ∀ t ∈ Set.Icc (0 : Real) L,
      DifferentiableAt Real (chartRepAt (I := I)
        (intrinsicGeodesic (I := I) g hEnorm p u) (F i) t) t)
    (hFpar : ∀ i, ∀ t ∈ Set.Icc (0 : Real) L,
      covDerivAlong (I := I) g (intrinsicGeodesic (I := I) g hEnorm p u) (F i) t = 0)
    (hFON : ∀ t ∈ Set.Icc (0 : Real) L, ∀ i j,
      g.inner (intrinsicGeodesic (I := I) g hEnorm p u t) (F i t) (F j t) =
        if i = j then 1 else 0)
    (hFperp : ∀ t ∈ Set.Icc (0 : Real) L, ∀ i,
      g.inner (intrinsicGeodesic (I := I) g hEnorm p u t) (F i t)
        (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm p u) t) = 0)
    (hFbundle : ∀ i, ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun t => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (intrinsicGeodesic (I := I) g hEnorm p u t) (F i t)))
    (hJ : ∀ i, intrinsicJacobi (I := I) g hEnorm p u (w i) L = F i L)
    (φ : Real → Real) (hφ : ContDiff Real ∞ φ)
    (hφ0 : φ 0 = 0) (hφL : φ L = 1) :
    let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
    let J := fun i => intrinsicJacobi (I := I) g hEnorm p u (w i)
    (∑ i, g.inner (γ L) (covDerivAlong (I := I) g γ (J i) L) (J i L)) ≤
      ∫ t in (0 : Real)..L,
        ((Module.finrank Real E - 1 : Real) * deriv φ t ^ 2 -
          φ t ^ 2 * ricciTensor (I := I) g (γ t)
            (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) := by
  classical
  dsimp only
  let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
  let J := fun i => intrinsicJacobi (I := I) g hEnorm p u (w i)
  let y : Fin (Module.finrank Real E - 1) →
      Real → EuclideanSpace Real (Fin (Module.finrank Real E - 1)) :=
    fun i t => φ t • EuclideanSpace.single i (1 : Real)
  let dy : Fin (Module.finrank Real E - 1) →
      Real → EuclideanSpace Real (Fin (Module.finrank Real E - 1)) :=
    fun i t => deriv φ t • EuclideanSpace.single i (1 : Real)
  have hy (i) : ContDiff Real ∞ (y i) := hφ.smul_const _
  have hdy (i) : ContDiff Real ∞ (dy i) :=
    (contDiff_infty_iff_deriv.mp hφ).2.smul_const _
  have hyder (i) : deriv (y i) = dy i := by
    funext t
    exact ((hφ.differentiable (by simp) t).hasDerivAt.smul_const _).deriv
  have hcoeff (i) : perpCoeff (I := I) g F (J i) L =
      EuclideanSpace.single i (1 : Real) := by
    ext j
    simp only [perpCoeff_apply, J, hJ, hFON L ⟨hL.le, le_rfl⟩]
    simp [eq_comm]
  have hbound (i) :
      g.inner (γ L) (covDerivAlong (I := I) g γ (J i) L) (J i L) ≤
        DifferentialGeometry.Analysis.ODE.indexForm
          (perpCurvOp (I := I) g γ F) 0 L (y i) (dy i) (y i) (dy i) := by
    have h := intrinsicJacobi_endpoint_indexForm_le_of_minimizing
      (I := I) g hEnorm p u (w i) L hL hu (huw i) hmin
      F hFdiff hFpar hFON hFperp hFbundle φ hφ hφ0 hφL
    dsimp only at h
    change g.inner (γ L) (covDerivAlong (I := I) g γ (J i) L) (J i L) ≤
      indexForm (I := I) g γ 0 L
        (fun t => perpFrameLift (I := I) F
          (fun q => φ q • perpCoeff (I := I) g F (J i) L) t)
        (fun t => perpFrameLift (I := I) F
          (fun q => φ q • perpCoeff (I := I) g F (J i) L) t) at h
    rw [hcoeff i] at h
    have hidx := perpLift_indexForm (I := I) g γ F (y i) (y i) 0 L
      (fun t _ => (hy i).differentiable (by simp) t)
      (fun t _ => (hy i).differentiable (by simp) t)
      (fun j t ht => hFdiff j t (by simpa [Set.uIcc_of_le hL.le] using ht))
      (fun j t ht => hFpar j t (by simpa [Set.uIcc_of_le hL.le] using ht))
      (fun t ht => hFON t (by simpa [Set.uIcc_of_le hL.le] using ht))
    rw [hyder i] at hidx
    exact h.trans_eq hidx
  have hγ : ContMDiff 𝓘(Real, Real) I ∞ γ :=
    intrinsicGeodesic_contMDiff (I := I) g hEnorm p u
  have hR : ContDiff Real ∞ (perpCurvOp (I := I) g γ F) :=
    perpCurv_smooth (I := I) g γ hγ F hFbundle
  have hint (i) : IntervalIntegrable
      (DifferentialGeometry.Analysis.ODE.indexIntegrand
        (perpCurvOp (I := I) g γ F) (y i) (dy i) (y i) (dy i))
      MeasureTheory.volume 0 L :=
    DifferentialGeometry.Analysis.ODE.intInt_indexIntegrand
      hR.continuous.continuousOn (hy i).continuous.continuousOn
      (hdy i).continuous.continuousOn (hy i).continuous.continuousOn
      (hdy i).continuous.continuousOn
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hbound i)
  apply hsum.trans_eq
  simp only [DifferentialGeometry.Analysis.ODE.indexForm_def]
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hint i)]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : Real) L := by simpa [uIcc_of_le hL.le] using ht
  have hunit : g.inner (γ t) (curveVelocity (I := I) γ t)
      (curveVelocity (I := I) γ t) = 1 :=
    (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u t).trans hu
  simpa only [y, dy, γ, curveVelocity, DifferentialGeometry.Analysis.ODE.indexIntegrand] using
    sum_indexIntegrand_eq_weighted_ricci (I := I) g γ F t (φ t) (deriv φ t)
      hunit (hFON t ht') (hFperp t ht')

theorem branchHess_intrinsicJacobi_eq_endpoint
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u w : TangentSpace I p) (L : Real)
    (B : ExponentialInverseBranch (I := I) g hEnorm p)
    (hL : 0 < L) (hu : g.inner p u u = 1)
    (hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) p (L • u) ∈ B.hom.source)
    (huw : g.inner p u w = 0) :
    let γ := intrinsicGeodesic (I := I) g hEnorm p u
    let J := intrinsicJacobi (I := I) g hEnorm p u w
    hessFun (I := I) g (branchRadius (I := I) g B) (γ L) (J L) (J L) =
      g.inner (γ L) (covDerivAlong (I := I) g γ J L) (J L) := by
  let uL : TangentSpace I p := L • u
  let W : TangentSpace I p := L • w
  let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
  let γL : Real → M := intrinsicGeodesic (I := I) g hEnorm p uL
  let J : ∀ t, TangentSpace I (γ t) := intrinsicJacobi (I := I) g hEnorm p u w
  let JL : ∀ t, TangentSpace I (γL t) := intrinsicJacobi (I := I) g hEnorm p uL W
  have hsrc' : tangentSpaceModelContinuousLinearEquiv (I := I) p uL ∈ B.hom.source := hsrc
  have huLW : g.inner p uL W = 0 := by
    simp only [uL, W, map_smul, smul_apply, smul_eq_mul, huw, mul_zero]
  have hγscale (t : Real) : γL t = γ (L * t) := by
    dsimp only [γL, γ, uL]
    rw [← intrinsicGeodesic_smul (I := I) g hEnorm p u (L * t)]
    rw [← intrinsicGeodesic_smul (I := I) g hEnorm p (L • u) t]
    apply congrArg (fun v : TangentSpace I p => intrinsicGeodesic (I := I) g hEnorm p v 1)
    module
  have hJLscale (t : Real) : @Eq E (JL t : E) (J (L * t) : E) := by
    with_unfolding_all exact intrinsicJacobi_smul (I := I) g hEnorm p u w L t
  have hDJscale : @Eq E (covDerivAlong (I := I) g γL JL 1 : E)
      (L • covDerivAlong (I := I) g γ J L : E) := by
    have hcong := covDerivAlong_congr_curve (I := I) (t := (1 : Real)) g JL
      (fun t => J (L * t))
      (Filter.Eventually.of_forall hγscale) (Filter.Eventually.of_forall hJLscale)
    have hcomp := covDeriv_comp_mul (I := I) g γ J L 1
    rw [mul_one] at hcomp
    exact hcong.trans hcomp
  have hJoneScale : @Eq E (JL 1 : E) (J L : E) := by
    have h := hJLscale 1
    rw [mul_one] at h
    exact h
  have hq : γL 1 = γ L := by simpa only [mul_one] using hγscale 1
  have huL_pos : 0 < g.inner p uL uL := by
    dsimp only [uL]
    rw [gInner_smul_self (I := I) g p L u, hu]
    positivity
  have hroot : Real.sqrt (g.inner p uL uL) = L := by
    dsimp only [uL]
    rw [sqrt_gInner_smul_self (I := I) g p hL.le u, hu, Real.sqrt_one, mul_one]
  have hshape := branchHess_shape (I := I) B hsrc' huL_pos
    (w₁ := W) (w₂ := W) huLW huLW
  dsimp only at hshape
  rw [show intrinsicGeodesic (I := I) g hEnorm p uL = γL by rfl] at hshape
  rw [show intrinsicJacobi (I := I) g hEnorm p uL W = JL by rfl] at hshape
  rw [hroot, hq, hJoneScale, hDJscale] at hshape
  simpa only [map_smul, smul_apply, smul_eq_mul,
    mul_div_cancel_left₀ _ hL.ne'] using hshape

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem linIndep_ortho
    {ι : Type*} [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M)
    (v : ι → TangentSpace I p)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) :
    LinearIndependent Real v := by
  let b : TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] ℝ :=
    { toFun := fun x => (g.inner p x).toLinearMap
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  apply LinearMap.linearIndependent_of_isOrthoᵢ (B := b)
  · intro i j hij
    change g.inner p (v i) (v j) = 0
    rw [hON i j, ite_eq_right hij]
  · intro i
    change g.inner p (v i) (v i) ≠ 0
    simp [hON]


theorem branchLap_eq_sum_hessian_of_orthonormal_perp_frame
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p)
    (B : ExponentialInverseBranch (I := I) g hEnorm p)
    (hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source)
    (hu : 0 < g.inner p u u)
    (F : Fin (Module.finrank Real E - 1) →
      TangentSpace I (intrinsicGeodesic (I := I) g hEnorm p u 1))
    (hFON : ∀ i j, g.inner (intrinsicGeodesic (I := I) g hEnorm p u 1)
      (F i) (F j) = if i = j then 1 else 0)
    (hFperp : ∀ i, g.inner (intrinsicGeodesic (I := I) g hEnorm p u 1)
      (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm p u) 1) (F i) = 0) :
    laplacian (I := I) (LeviCivita (I := I) g) g (branchRadius (I := I) g B)
        (intrinsicGeodesic (I := I) g hEnorm p u 1) =
      ∑ i, hessFun (I := I) g (branchRadius (I := I) g B)
        (intrinsicGeodesic (I := I) g hEnorm p u 1) (F i) (F i) := by
  classical
  let γ := intrinsicGeodesic (I := I) g hEnorm p u
  let q := γ 1
  let Z : TangentSpace I q := curveVelocity (I := I) γ 1
  let Hess := hessTensorAt (I := I) g (branchRadius (I := I) g B) q
  obtain ⟨U, hUopen, hqU, hrU⟩ := branchRadius_open (I := I) B hsrc hu
  have hqU' : q ∈ U := by convert hqU using 1; rfl
  have hZ : 0 < g.inner q Z Z := by
    change 0 < g.inner (γ 1) (curveVelocity (I := I) γ 1) (curveVelocity (I := I) γ 1)
    exact (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u 1).symm ▸ hu
  have hsplit := Tensor.RSTensor.trace_eq_line_add (I := I) g Z F Hess
    hZ hFperp (linIndep_ortho (I := I) g q F hFON) (Fintype.card_fin _)
  have hradial : Hess (vec2 (I := I) Z Z) = 0 := by
    rw [hessTensorAt_apply]
    exact branchHess_radial (I := I) B hsrc hu
  have hGram : (Matrix.of fun i j => g.inner q (F i) (F j)) =
      (1 : Matrix (Fin (Module.finrank Real E - 1)) (Fin (Module.finrank Real E - 1)) Real) := by
    ext i j
    simpa only [Matrix.of_apply, Matrix.one_apply] using hFON i j
  have hlap := lap_eq_hess_on
    (I := I) g hUopen hrU hqU'
  rw [hlap]
  dsimp only at hsplit
  rw [hradial, mul_zero, zero_add, hGram, inv_one, Matrix.one_mul] at hsplit
  simpa only [Matrix.trace, Matrix.diag, Matrix.of_apply, Hess, hessTensorAt_apply] using hsplit

private theorem branchLap_le_weighted_ricci_of_minimizing
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p)
    (w : Fin (Module.finrank Real E - 1) → TangentSpace I p) (L : Real)
    (hL : 0 < L)
    (hu : g.inner p u u = 1)
    (huw : ∀ i, g.inner p u (w i) = 0)
    (B : ExponentialInverseBranch (I := I) g hEnorm p)
    (hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) p (L • u) ∈ B.hom.source)
    (hmin : ∀ η : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 η (Set.Icc 0 L) →
      η 0 = p →
      η L = intrinsicGeodesic (I := I) g hEnorm p u L →
      arcLength (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u) 0 L ≤
        arcLength (I := I) g η 0 L)
    (F : Fin (Module.finrank Real E - 1) →
      ∀ t : Real, TangentSpace I (intrinsicGeodesic (I := I) g hEnorm p u t))
    (hFdiff : ∀ i, ∀ t ∈ Set.Icc (0 : Real) L,
      DifferentiableAt Real (chartRepAt (I := I)
        (intrinsicGeodesic (I := I) g hEnorm p u) (F i) t) t)
    (hFpar : ∀ i, ∀ t ∈ Set.Icc (0 : Real) L,
      covDerivAlong (I := I) g (intrinsicGeodesic (I := I) g hEnorm p u) (F i) t = 0)
    (hFON : ∀ t ∈ Set.Icc (0 : Real) L, ∀ i j,
      g.inner (intrinsicGeodesic (I := I) g hEnorm p u t) (F i t) (F j t) =
        if i = j then 1 else 0)
    (hFperp : ∀ t ∈ Set.Icc (0 : Real) L, ∀ i,
      g.inner (intrinsicGeodesic (I := I) g hEnorm p u t) (F i t)
        (curveVelocity (I := I) (intrinsicGeodesic (I := I) g hEnorm p u) t) = 0)
    (hFbundle : ∀ i, ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun t => TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (intrinsicGeodesic (I := I) g hEnorm p u t) (F i t)))
    (hJ : ∀ i, intrinsicJacobi (I := I) g hEnorm p u (w i) L = F i L)
    (φ : Real → Real) (hφ : ContDiff Real ∞ φ)
    (hφ0 : φ 0 = 0) (hφL : φ L = 1) :
    let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
    laplacian (I := I) (LeviCivita (I := I) g) g
        (branchRadius (I := I) g B) (γ L) ≤
      ∫ t in (0 : Real)..L,
        ((Module.finrank Real E - 1 : Real) * deriv φ t ^ 2 -
          φ t ^ 2 * ricciTensor (I := I) g (γ t)
            (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) := by
  classical
  dsimp only
  let γ := intrinsicGeodesic (I := I) g hEnorm p u
  let γL := intrinsicGeodesic (I := I) g hEnorm p (L • u)
  let F' : Fin (Module.finrank Real E - 1) → TangentSpace I (γL 1) :=
    fun i => (F i L : E)
  have hq : γL 1 = γ L := intrinsicGeodesic_smul (I := I) g hEnorm p u L
  have hJL (i) : @Eq E
      (intrinsicJacobi (I := I) g hEnorm p (L • u) (L • w i) 1 : E)
      (F i L : E) := by
    have h := intrinsicJacobi_smul (I := I) g hEnorm p u (w i) L 1
    rw [mul_one, hJ] at h
    exact h
  have hFON' : ∀ i j, g.inner (γL 1) (F' i) (F' j) =
      if i = j then 1 else 0 := by
    intro i j
    dsimp only [F']
    rw [hq]
    exact hFON L ⟨hL.le, le_rfl⟩ i j
  have hFperp' : ∀ i, g.inner (γL 1) (curveVelocity (I := I) γL 1) (F' i) = 0 := by
    intro i
    change g.inner (γL 1) (curveVelocity (I := I) γL 1) (F i L : E) = 0
    rw [← hJL i]
    have hgauss := intrinsicJacobi_perp (I := I) g hEnorm p (L • u) (L • w i)
    change g.inner (γL 1) (curveVelocity (I := I) γL 1)
      (intrinsicJacobi (I := I) g hEnorm p (L • u) (L • w i) 1) = _ at hgauss
    rw [hgauss]
    simp only [map_smul, smul_apply, smul_eq_mul, huw, mul_zero]
  have huL : 0 < g.inner p (L • u) (L • u) := by
    rw [gInner_smul_self (I := I) g p L u, hu]
    positivity
  have htrace := branchLap_eq_sum_hessian_of_orthonormal_perp_frame
    (I := I) g hEnorm p (L • u) B hsrc huL F' hFON' hFperp'
  change laplacian (I := I) (LeviCivita (I := I) g) g (branchRadius (I := I) g B) (γL 1) =
    ∑ i, hessFun (I := I) g (branchRadius (I := I) g B) (γL 1) (F' i) (F' i) at htrace
  dsimp only [F'] at htrace
  rw [hq] at htrace
  rw [htrace]
  have hindex := sum_intrinsicJacobi_endpoint_deriv_le_weighted_ricci
    (I := I) g hEnorm p u w L hL hu huw hmin F hFdiff hFpar hFON hFperp hFbundle hJ φ hφ hφ0 hφL
  dsimp only at hindex
  convert hindex using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← hJ i]
  exact branchHess_intrinsicJacobi_eq_endpoint (I := I) g hEnorm p u (w i) L B hL hu hsrc (huw i)

theorem branchLap_le_ricci_integral_of_minimizing
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (L : Real)
    (hL : 0 < L) (hu : g.inner p u u = 1)
    (B : ExponentialInverseBranch (I := I) g hEnorm p)
    (hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) p (L • u) ∈ B.hom.source)
    (hmin : ∀ η : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 η (Set.Icc 0 L) →
      η 0 = p → η L = intrinsicGeodesic (I := I) g hEnorm p u L →
      arcLength (I := I) g (intrinsicGeodesic (I := I) g hEnorm p u) 0 L ≤
        arcLength (I := I) g η 0 L)
    (φ : Real → Real) (hφ : ContDiff Real ∞ φ)
    (hφ0 : φ 0 = 0) (hφL : φ L = 1) :
    let γ := intrinsicGeodesic (I := I) g hEnorm p u
    laplacian (I := I) (LeviCivita (I := I) g) g
        (branchRadius (I := I) g B) (γ L) ≤
      ∫ t in (0 : Real)..L,
        ((Module.finrank Real E - 1 : Real) * deriv φ t ^ 2 -
          φ t ^ 2 * ricciTensor (I := I) g (γ t)
            (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) := by
  classical
  let γ := intrinsicGeodesic (I := I) g hEnorm p u
  let γL := intrinsicGeodesic (I := I) g hEnorm p (L • u)
  have hγ : ContMDiff 𝓘(Real, Real) I ∞ γ := intrinsicGeodesic_contMDiff (I := I) g hEnorm p u
  have hgeo : Geodesic.IsGeodesic (I := I) g γ := intrinsicGeodesic_isGeodesic (I := I) g hEnorm p u
  have hunit0 : g.inner (γ 0) (curveVelocity (I := I) γ 0) (curveVelocity (I := I) γ 0) = 1 :=
    (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm p u 0).trans hu
  obtain ⟨F, hFdiff, hFpar, hFON, hFperp, hFbundle⟩ :=
    exists_parallel_perp_frame (I := I) g γ hγ hL (hgeo.isGeodesicOn (Icc 0 L)) hunit0
  let e : Fin (Module.finrank Real E - 1) → ∀ t, TangentSpace I (γ t) := fun i => (F i).toFun
  have hq : γL 1 = γ L := intrinsicGeodesic_smul (I := I) g hEnorm p u L
  have hγscale : γL = fun s => γ (L * s + 0) := by
    funext t
    dsimp only [γL, γ]
    rw [add_zero, ← intrinsicGeodesic_smul (I := I) g hEnorm p u (L * t),
      ← intrinsicGeodesic_smul (I := I) g hEnorm p (L • u) t]
    congr 1
    module
  have hvelscale : @Eq E (curveVelocity (I := I) γL 1 : E)
      (L • curveVelocity (I := I) γ L : E) := by
    have h := curveVelocity_comp_affine (I := I) γ L 0 1
      (hγ.contMDiffAt.mdifferentiableAt (by simp))
    rw [mul_one, add_zero] at h
    rw [hγscale]
    exact h
  have hpre (i : Fin (Module.finrank Real E - 1)) :
      ∃ w : TangentSpace I p,
        g.inner p u w = 0 ∧ intrinsicJacobi (I := I) g hEnorm p u w L = e i L := by
    let Y : TangentSpace I (γL 1) := (e i L : E)
    obtain ⟨W, hW⟩ := exists_intrinsicJacobi_one_eq (I := I) g hEnorm p B hsrc Y
    have hYperp : g.inner (γL 1) (curveVelocity (I := I) γL 1) Y = 0 := by
      dsimp only [Y]
      rw [hq, hvelscale, map_smul, smul_apply, smul_eq_mul, g.symm]
      have hperp : g.inner (γ L) (e i L) (curveVelocity (I := I) γ L) = 0 :=
        hFperp L ⟨hL.le, le_rfl⟩ i
      rw [hperp, mul_zero]
    have hgauss := intrinsicJacobi_perp (I := I) g hEnorm p (L • u) W
    change g.inner (γL 1) (curveVelocity (I := I) γL 1)
      (intrinsicJacobi (I := I) g hEnorm p (L • u) W 1) = g.inner p (L • u) W at hgauss
    rw [hW, hYperp, map_smul, smul_apply, smul_eq_mul] at hgauss
    have huW : g.inner p u W = 0 := (mul_eq_zero.mp hgauss.symm).resolve_left hL.ne'
    let w : TangentSpace I p := L⁻¹ • W
    have hLw : L • w = W := by simp only [w, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    refine ⟨w, ?_, ?_⟩
    · simp only [w, map_smul, smul_eq_mul, huW, mul_zero]
    · have hscale := intrinsicJacobi_smul (I := I) g hEnorm p u w L 1
      rw [← hLw] at hW
      rw [mul_one] at hscale
      exact hscale.symm.trans hW
  choose w huw hw using hpre
  exact branchLap_le_weighted_ricci_of_minimizing (I := I) g hEnorm p u w L hL hu huw
    B hsrc hmin e hFdiff hFpar hFON hFperp hFbundle hw φ hφ hφ0 hφL

end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/DistanceIndex.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Distance/LocalRicciBound.lean ======
section


noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

theorem exists_ricci_bound_on_distance_ball_on_compact
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {J : Set ℝ} (hJ : IsCompact J)
    (hslab : J ⊆ D.carrier)
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (I := I) (S.base.metric t))
    (O : M) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ J, ∀ y : M,
      riemannianEDistOf (I := I) (S.base.metric t) O y ≤ ENNReal.ofReal R →
      ∀ v : TangentSpace I y, |ricciTensor (I := I) (S.base.metric t) y v v| ≤
        K * (S.base.metric t).inner y v v := by
  obtain ⟨L, hL, hcover⟩ := exists_compact_riemannianEDistOf_le_of_isCompact
    (I := I) S.base.metric (hS.smoothMetric.metricTensor_cont.mono hslab)
    hJ Set.Subset.rfl hcomplete O R
  obtain ⟨K, hK, hbound⟩ := exists_tensor_quadratic_bound_on_compact
    S.base.metric (fun t y => S.ricci t y) hJ hL
    (hS.smoothMetric.metricTensor_cont.mono hslab) (hS.ricciCont.mono hslab)
  refine ⟨K, hK, ?_⟩
  intro t ht y hy v
  have hyL : y ∈ L := hcover t ht y hy
  have hquad : quad02 (I := I) (M := M) (S.ricci t y) v =
      ricciTensor (I := I) (S.base.metric t) y v v := by
    simp only [quad02, SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionFamily.ricciAt]
    convert metricRicciAt_apply_eq_ricciTensor (I := I) (S.base.metric t) y v v using 2
    funext i
    fin_cases i <;> rfl
  rw [← hquad]
  exact hbound t ht y hyL v

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Distance/LocalRicciBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Distance/Laplacian.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open Manifold (riemannianEDist)
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem ricci_velocity_continuousOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {t : Real} (ht : t ∈ D.regular)
    (γ : Real → M) (hγ : ContMDiff 𝓘(Real, Real) I 1 γ)
    (a b : Real) :
    ContinuousOn (fun u => ricciTensor (I := I) (S.base.metric t) (γ u)
      (mfderiv 𝓘(Real, Real) I γ u (1 : Real))
      (mfderiv 𝓘(Real, Real) I γ u (1 : Real))) (Icc a b) := by
  let v : (u : Real) → TangentSpace I (γ u) :=
    fun u => mfderiv 𝓘(Real, Real) I γ u (1 : Real)
  have hvLift : Continuous (fun u : Real =>
      TotalSpace.mk' E (E := fun y : M => TangentSpace I y) (γ u) (v u)) := by
    have h := DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.continuous_tangentMap_unitLift
      (I := I) (M := M) (γ := γ) (by norm_num) hγ
    simpa only [v, tangentMap] using h
  have hRicAtCont : ContinuousOn
      (fun u => S.ricciAt t (γ u) (vec2 (I := I) (v u) (v u))) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hbase : Continuous (fun u : ↥(Icc a b) => γ (u : Real)) :=
      hγ.continuous.comp continuous_subtype_val
    have hvec : ∀ _i : Fin 2, Continuous (fun u : ↥(Icc a b) =>
        TotalSpace.mk' E (E := fun y : M => TangentSpace I y) (γ (u : Real)) (v (u : Real))) :=
      fun _i => hvLift.comp continuous_subtype_val
    have heval := hS.ricciCont.eval_continuous (P := ↥(Icc a b))
      (τ := fun _u => t) (b := fun u => γ (u : Real)) continuous_const
      (fun _u => D.regular_subset ht) hbase (v := fun _i u => v (u : Real)) hvec
    refine heval.congr (fun u => ?_)
    simp only [SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionFamily.ricciAt]
    change Geometry.Curvature.metricRicciAt (I := I) (S.base.metric t) (γ (u : Real))
        (fun _i : Fin 2 => v (u : Real)) =
      Geometry.Curvature.metricRicciAt (I := I) (S.base.metric t) (γ (u : Real))
        (vec2 (I := I) (v (u : Real)) (v (u : Real)))
    congr 1
    funext i
    fin_cases i <;> rfl
  refine hRicAtCont.congr (fun u _ => ?_)
  simpa only [v, SolutionOn.ricciAt, SolutionFamily.ricciAt] using
    (metricRicciAt_apply_eq_ricciTensor (I := I) (S.base.metric t) (γ u) (v u) (v u)).symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem arcLength_deriv_sub_laplacian_branchRadius_ge_of_ricci_le_near_start
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {t : Real} (ht : t ∈ D.regular)
    (hEnorm : IsMetricNorm (I := I) (M := M) (S.base.metric t))
    (p : M) (u : TangentSpace I p) {L r K : Real}
    (hr : 0 < r) (hrL : r ≤ L) (hK : 0 ≤ K)
    (hu : (S.base.metric t).inner p u u = 1)
    (B : ExponentialInverseBranch (I := I) (S.base.metric t) hEnorm p)
    (hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) p (L • u) ∈ B.hom.source)
    (hmin : ∀ η : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 η (Icc 0 L) →
      η 0 = p → η L = intrinsicGeodesic (I := I) (S.base.metric t) hEnorm p u L →
      arcLength (I := I) (S.base.metric t)
        (intrinsicGeodesic (I := I) (S.base.metric t) hEnorm p u) 0 L ≤
          arcLength (I := I) (S.base.metric t) η 0 L)
    (hRic : ∀ s ∈ Icc (0 : Real) r,
      let γ := intrinsicGeodesic (I := I) (S.base.metric t) hEnorm p u
      ricciTensor (I := I) (S.base.metric t) (γ s)
        (curveVelocity (I := I) γ s) (curveVelocity (I := I) γ s) ≤ K) :
    let γ := intrinsicGeodesic (I := I) (S.base.metric t) hEnorm p u;
    -((Module.finrank Real E - 1 : Real) * Analysis.CutoffProfile.derivBound ^ 2 / r + K * r) ≤
      deriv (fun s => arcLength (I := I) (S.base.metric s) γ 0 L) t -
        laplacian (I := I) (LeviCivita (I := I) (S.base.metric t)) (S.base.metric t)
          (branchRadius (I := I) (S.base.metric t) B) (γ L) := by
  let γ := intrinsicGeodesic (I := I) (S.base.metric t) hEnorm p u
  let Ric := fun s => ricciTensor (I := I) (S.base.metric t) (γ s)
    (curveVelocity (I := I) γ s) (curveVelocity (I := I) γ s)
  let φ : Real → Real := fun s => 1 - Analysis.CutoffProfile.value (1 + s / r)
  have hL : 0 < L := hr.trans_le hrL
  have hγ : ContMDiff 𝓘(Real, Real) I ∞ γ := intrinsicGeodesic_contMDiff (I := I) (S.base.metric t) hEnorm p u
  have hunit (s : Real) : (S.base.metric t).inner (γ s)
      (curveVelocity (I := I) γ s) (curveVelocity (I := I) γ s) = 1 :=
    (intrinsicGeodesic_speedSq_eq (I := I) (S.base.metric t) hEnorm p u s).trans hu
  have hvel (s : Real) : curveVelocity (I := I) γ s ≠ 0 := by
    intro hv
    have hs := hunit s
    rw [hv, map_zero] at hs
    exact zero_ne_one hs
  have hderiv := pathLength_timeDeriv_of_ricciFlow (I := I) S hS hL.le ht γ (hγ.of_le (by simp))
    (fun s _ => hvel s)
  have htime : deriv (fun s => arcLength (I := I) (S.base.metric s) γ 0 L) t =
      -(∫ s in (0 : Real)..L, Ric s) := by
    rw [hderiv.deriv, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s _
    change -Ric s / Real.sqrt ((S.base.metric t).inner (γ s)
      (curveVelocity (I := I) γ s) (curveVelocity (I := I) γ s)) = -Ric s
    rw [hunit, Real.sqrt_one, div_one]
  have hφ : ContDiff Real ∞ φ :=
    contDiff_const.sub (Analysis.CutoffProfile.contDiff.comp (contDiff_const.add (contDiff_id.div_const r)))
  have hφ0 : φ 0 = 0 := by simp only [φ, zero_div, add_zero, Analysis.CutoffProfile.one_of_le_one le_rfl, sub_self]
  have hφL : φ L = 1 := by
    have harg : 2 ≤ 1 + L / r := by
      have h : 1 ≤ L / r := (le_div_iff₀ hr).mpr (by simpa using hrL)
      linarith
    simp only [φ, Analysis.CutoffProfile.zero_of_two_le harg, sub_zero]
  have hlap := branchLap_le_ricci_integral_of_minimizing (I := I) (S.base.metric t) hEnorm p u L hL hu B hsrc hmin φ hφ hφ0 hφL
  have hR : IntervalIntegrable Ric MeasureTheory.volume 0 L :=
    (ricci_velocity_continuousOn (I := I) S hS ht γ (hγ.of_le (by simp)) 0 L).intervalIntegrable_of_Icc hL.le
  have hn : 0 ≤ (Module.finrank Real E - 1 : Real) := by
    have hdim : 1 ≤ Module.finrank Real E := Nat.pos_of_ne_zero (NeZero.ne _)
    have hdimR : (1 : Real) ≤ Module.finrank Real E := by exact_mod_cast hdim
    linarith
  have hcancel := Analysis.CutoffProfile.integral_deriv_sq_add_weighted_le_of_bound_near_zero hr hrL hn hK hR hRic
  have hint1 : IntervalIntegrable (fun s => (Module.finrank Real E - 1 : Real) * deriv φ s ^ 2) MeasureTheory.volume 0 L :=
    ((contDiff_infty_iff_deriv.mp hφ).2.continuous.pow 2).intervalIntegrable 0 L |>.const_mul _
  have hint2 : IntervalIntegrable (fun s => φ s ^ 2 * Ric s) MeasureTheory.volume 0 L :=
    hR.continuousOn_mul (hφ.continuous.pow 2).continuousOn
  have hid : (∫ s in (0 : Real)..L, ((Module.finrank Real E - 1 : Real) * deriv φ s ^ 2 + (1 - φ s ^ 2) * Ric s)) =
      (∫ s in (0 : Real)..L, ((Module.finrank Real E - 1 : Real) * deriv φ s ^ 2 - φ s ^ 2 * Ric s)) +
        ∫ s in (0 : Real)..L, Ric s := by
    rw [← intervalIntegral.integral_add (hint1.sub hint2) hR]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  change (∫ s in (0 : Real)..L, ((Module.finrank Real E - 1 : Real) * deriv φ s ^ 2 + (1 - φ s ^ 2) * Ric s)) ≤ _ at hcancel
  rw [hid] at hcancel
  dsimp only at hlap
  change laplacian (I := I) (LeviCivita (I := I) (S.base.metric t)) (S.base.metric t)
      (branchRadius (I := I) (S.base.metric t) B) (γ L) ≤
    (∫ s in (0 : Real)..L, ((Module.finrank Real E - 1 : Real) * deriv φ s ^ 2 - φ s ^ 2 * Ric s)) at hlap
  change _ ≤ deriv (fun s => arcLength (I := I) (S.base.metric s) γ 0 L) t - _
  rw [htime]
  linarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem calabi_support_regularity
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {O x : M} {r : ℝ} (tail : CalabiTail (I := I) g hEnorm O x r) :
    let ρ := fun y => tail.initialLength + branchRadius (I := I) g tail.branch y;
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ρ x ∧ ρ x = r ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) ρ y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) g ρ y) x ∧
      g.inner x (gradientFun (I := I) g ρ x) (gradientFun (I := I) g ρ x) = 1 := by
  have hu : 0 < g.inner tail.splitPoint tail.endpointVector tail.endpointVector := by
    apply Real.sqrt_pos.mp
    rw [tail.endpointVector_norm]
    exact tail.terminalLength_pos
  obtain ⟨w, hw, hperp⟩ := exists_perp_pos (I := I) g tail.splitPoint tail.endpointVector hu
  have hwLI : LinearIndependent ℝ w := by
    let b : TangentSpace I tail.splitPoint →ₗ[ℝ] TangentSpace I tail.splitPoint →ₗ[ℝ] ℝ :=
      { toFun := fun v => (g.inner tail.splitPoint v).toLinearMap
        map_add' := by intros; ext; simp
        map_smul' := by intros; ext; simp }
    apply LinearMap.linearIndependent_of_isOrthoᵢ (B := b)
    · intro i j hij
      change g.inner tail.splitPoint (w i) (w j) = 0
      rw [hw i j, ite_eq_right hij]
    · intro i
      change g.inner tail.splitPoint (w i) (w i) ≠ 0
      simp [hw]
  have hperp' (i) : g.inner tail.splitPoint tail.endpointVector (w i) = 0 := by
    rw [g.symm]
    exact hperp i
  obtain ⟨hρ, hρx, _, hspace, hgrad, hnorm, _⟩ :=
    calabi_support_of_tail_of_frame (I := I) g hEnorm tail w hwLI hperp'
  exact ⟨hρ, hρx, hspace, hgrad, hnorm⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem distance_upper_support_of_tail
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {t : ℝ} (ht : t ∈ D.regular)
    (hEnorm : IsMetricNorm (I := I) (M := M) (S.base.metric t))
    {O x : M} {r R a K : ℝ}
    (tail : CalabiTail (I := I) (S.base.metric t) hEnorm O x r)
    (hr : r = (riemannianEDist I O x).toReal)
    (ha : 0 < a) (haell : a ≤ tail.terminalLength) (hreach : tail.initialLength + a < R)
    (hK : 0 ≤ K)
    (hRic : ∀ y : M, riemannianEDist I O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (I := I) (S.base.metric t) y v v ≤
        K * (S.base.metric t).inner y v v) :
    ∃ ρ : ℝ → M → ℝ,
      ρ t x = r ∧
      (∀ᶠ y in 𝓝 x, ∀ s : ℝ,
        riemannianEDistOf (I := I) (S.base.metric s) O y ≤ ENNReal.ofReal (ρ s y)) ∧
      DifferentiableAt ℝ (fun s => ρ s x) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (S.base.metric t) (ρ t) y) x ∧
      (S.base.metric t).inner x (gradientFun (I := I) (S.base.metric t) (ρ t) x)
        (gradientFun (I := I) (S.base.metric t) (ρ t) x) = 1 ∧
      -((Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / a +
        K * (tail.initialLength + a)) ≤
        deriv (fun s => ρ s x) t - laplacian (I := I)
          (LeviCivita (I := I) (S.base.metric t)) (S.base.metric t) (ρ t) x := by
  classical
  have hleft_fin : riemannianEDist I O tail.splitPoint ≠ (⊤ : ENNReal) := by
    rw [tail.initial_edist]
    exact ENNReal.ofReal_ne_top
  obtain ⟨vLeft, hvLeft_exp, hvLeft_norm⟩ :=
    minExp_of_ne_top (I := I) (S.base.metric t) hEnorm O tail.splitPoint hleft_fin
  have hvLeft_norm' : Real.sqrt ((S.base.metric t).inner O vLeft vLeft) = tail.initialLength := by
    rw [hvLeft_norm, tail.initial_edist, ENNReal.toReal_ofReal tail.initialLength_nonneg]
  let eLeft : TangentSpace I O := tail.initialLength⁻¹ • vLeft
  let γ := intrinsicGeodesic (I := I) (S.base.metric t) hEnorm O eLeft
  let e : TangentSpace I tail.splitPoint := tail.terminalLength⁻¹ • tail.endpointVector
  let δ : M → ℝ → M := fun y => intrinsicGeodesic (I := I) (S.base.metric t) hEnorm tail.splitPoint
    (tail.terminalLength⁻¹ • (tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint).symm (tail.branch.inv y))
  let L₁ := fun s => arcLength (I := I) (S.base.metric s) γ 0 tail.initialLength
  let L₂ := fun s y => arcLength (I := I) (S.base.metric s) (δ y) 0 tail.terminalLength
  let ρ := fun s y => L₁ s + L₂ s y
  let ρ₀ := fun y => tail.initialLength + branchRadius (I := I) (S.base.metric t) tail.branch y
  have hleft_sq : (S.base.metric t).inner O vLeft vLeft = tail.initialLength ^ 2 := by
    rw [← Real.sq_sqrt (gInner_self_nonneg (I := I) (S.base.metric t) O vLeft), hvLeft_norm']
  have heLeft : (S.base.metric t).inner O eLeft eLeft = 1 := by
    dsimp only [eLeft]
    rw [gInner_smul_self, hleft_sq]
    field_simp [tail.initialLength_pos.ne']
  have hleft_scale : tail.initialLength • eLeft = vLeft := by
    dsimp only [eLeft]
    rw [smul_smul, mul_inv_cancel₀ tail.initialLength_pos.ne', one_smul]
  have hγzero : γ 0 = O := intrinsicGeodesic_zero (I := I) (S.base.metric t) hEnorm O eLeft
  have hγend : γ tail.initialLength = tail.splitPoint := by
    dsimp only [γ]
    rw [← intrinsicGeodesic_smul (I := I) (S.base.metric t) hEnorm O eLeft tail.initialLength,
      hleft_scale, ← expMapIntrinsic_def]
    exact hvLeft_exp
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := intrinsicGeodesic_contMDiff (I := I) (S.base.metric t) hEnorm O eLeft
  have hδ (y : M) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (δ y) := intrinsicGeodesic_contMDiff (I := I) (S.base.metric t) hEnorm tail.splitPoint _
  have hδzero (y : M) : δ y 0 = tail.splitPoint := intrinsicGeodesic_zero (I := I) (S.base.metric t) hEnorm tail.splitPoint _
  have hδend (y : M) (hy : y ∈ tail.branch.dom) : δ y tail.terminalLength = y := by
    dsimp only [δ]
    rw [← intrinsicGeodesic_smul, smul_smul, mul_inv_cancel₀ tail.terminalLength_pos.ne', one_smul,
      ← expMapIntrinsic_def]
    exact tail.branch.right_inv hy
  have hL₁ : L₁ t = tail.initialLength := by
    dsimp only [L₁, γ]
    rw [arcLength_radial, heLeft, Real.sqrt_one, sub_zero, mul_one]
  have hL₂ (y : M) : L₂ t y = branchRadius (I := I) (S.base.metric t) tail.branch y := by
    dsimp only [L₂, δ]
    rw [arcLength_radial, sub_zero, gInner_smul_self,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos (inv_pos.mpr tail.terminalLength_pos),
      ← mul_assoc, mul_inv_cancel₀ tail.terminalLength_pos.ne', one_mul]
    rfl
  have hρslice : ρ t = ρ₀ := by
    funext y
    exact congrArg₂ (· + ·) hL₁ (hL₂ y)
  have hupper : ∀ᶠ y in 𝓝 x, ∀ s : ℝ,
      riemannianEDistOf (I := I) (S.base.metric s) O y ≤ ENNReal.ofReal (ρ s y) := by
    filter_upwards [tail.branch.hom.open_target.mem_nhds tail.target_mem] with y hy s
    have hed := edistOf_le_two_arcs (I := I) (S.base.metric s) tail.initialLength_nonneg tail.terminalLength_pos.le
      (hγ.of_le (by simp)).contMDiffOn ((hδ y).of_le (by simp)).contMDiffOn
      (hγend.trans (hδzero y).symm)
    rw [hγzero, hδend y hy] at hed
    have hL₁n : 0 ≤ L₁ s := intervalIntegral.integral_nonneg tail.initialLength_nonneg (fun _ _ => Real.sqrt_nonneg _)
    have hL₂n : 0 ≤ L₂ s y := intervalIntegral.integral_nonneg tail.terminalLength_pos.le (fun _ _ => Real.sqrt_nonneg _)
    simpa only [ρ, L₁, L₂, ENNReal.ofReal_add hL₁n hL₂n] using hed
  have hγunit (q : ℝ) : (S.base.metric t).inner (γ q)
      (curveVelocity (I := I) γ q) (curveVelocity (I := I) γ q) = 1 :=
    (intrinsicGeodesic_speedSq_eq (I := I) (S.base.metric t) hEnorm O eLeft q).trans heLeft
  have hγvel (q : ℝ) : curveVelocity (I := I) γ q ≠ 0 := by
    intro hzero
    have h := hγunit q
    rw [hzero, map_zero] at h
    exact zero_ne_one h
  have hδxeq : δ x = intrinsicGeodesic (I := I) (S.base.metric t) hEnorm tail.splitPoint e := by
    have hinv : tail.branch.inv x = (tail.endpointVector : E) := by
      have h := tail.branch.left_inv tail.source_mem
      have hexp : expMapIntrinsic (I := I) (S.base.metric t) hEnorm tail.splitPoint
          ((tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint).symm (tail.endpointVector : E)) = x := by
        convert! tail.exp_eq using 1
      rw [hexp] at h
      exact h
    have hround : (tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint).symm
        (tail.endpointVector : E) = tail.endpointVector := by
      with_unfolding_all
        exact (tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint).symm_apply_apply tail.endpointVector
    dsimp only [δ, e]
    rw [hinv, hround]
  have he : (S.base.metric t).inner tail.splitPoint e e = 1 :=
    tail.inner_normalized_tangent
  have hδunit (q : ℝ) : (S.base.metric t).inner (δ x q)
      (curveVelocity (I := I) (δ x) q) (curveVelocity (I := I) (δ x) q) = 1 := by
    rw [hδxeq]
    exact (intrinsicGeodesic_speedSq_eq (I := I) (S.base.metric t) hEnorm tail.splitPoint e q).trans he
  have hδvel (q : ℝ) : curveVelocity (I := I) (δ x) q ≠ 0 := by
    intro hzero
    have h := hδunit q
    rw [hzero, map_zero] at h
    exact zero_ne_one h
  have hR : 0 < R := (add_pos tail.initialLength_pos ha).trans hreach
  have hγball (q : ℝ) (hq : q ∈ Icc (0 : ℝ) tail.initialLength) :
      riemannianEDist I O (γ q) < ENNReal.ofReal R := by
    have hd := intrinsicGeodesic_riemannianEDist_le (I := I) (S.base.metric t) hEnorm O eLeft hq.1
    rw [intrinsicGeodesic_zero, heLeft, Real.sqrt_one, sub_zero, one_mul] at hd
    have hqR : q < R := by linarith [hq.2]
    exact hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hqR)
  have hδball (q : ℝ) (hq : q ∈ Icc (0 : ℝ) a) :
      riemannianEDist I O (δ x q) < ENNReal.ofReal R := by
    have hd := intrinsicGeodesic_riemannianEDist_le (I := I) (S.base.metric t) hEnorm tail.splitPoint e hq.1
    rw [intrinsicGeodesic_zero, he, Real.sqrt_one, sub_zero, one_mul] at hd
    rw [← hδxeq] at hd
    calc
      riemannianEDist I O (δ x q) ≤ riemannianEDist I O tail.splitPoint + riemannianEDist I tail.splitPoint (δ x q) := Manifold.riemannianEDist_triangle
      _ ≤ ENNReal.ofReal tail.initialLength + ENNReal.ofReal q := add_le_add tail.initial_edist.le hd
      _ = ENNReal.ofReal (tail.initialLength + q) := (ENNReal.ofReal_add tail.initialLength_nonneg hq.1).symm
      _ < ENNReal.ofReal R := (ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith [hq.2])
  have hleftTime := pathLength_timeDeriv_of_ricciFlow (I := I) S hS tail.initialLength_nonneg ht γ
    (hγ.of_le (by simp)) (fun q _ => hγvel q)
  have hrightTime := pathLength_timeDeriv_of_ricciFlow (I := I) S hS tail.terminalLength_pos.le ht (δ x)
    ((hδ x).of_le (by simp)) (fun q _ => hδvel q)
  have hL₁diff : DifferentiableAt ℝ L₁ t := hleftTime.differentiableAt
  have hL₂diff : DifferentiableAt ℝ (fun s => L₂ s x) t := hrightTime.differentiableAt
  have hL₁lower : -K * tail.initialLength ≤ deriv L₁ t := by
    rw [← hL₁]
    exact pathLength_deriv_ge_of_ricci_le (I := I) S hS tail.initialLength_nonneg ht γ
      (hγ.of_le (by simp)) (fun q _ => hγvel q)
      (fun q hq => hRic (γ q) (hγball q hq) _)
  have hend : intrinsicGeodesic (I := I) (S.base.metric t) hEnorm tail.splitPoint e tail.terminalLength = x :=
    tail.intrinsicGeodesic_normalized_tangent_ell
  have hscale : tail.terminalLength • e = tail.endpointVector := by
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ tail.terminalLength_pos.ne', one_smul]
  have hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint (tail.terminalLength • e) ∈ tail.branch.hom.source := by
    rw [hscale]
    with_unfolding_all exact tail.source_mem
  have hmin : ∀ η : ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 tail.terminalLength) →
      η 0 = tail.splitPoint → η tail.terminalLength = intrinsicGeodesic (I := I) (S.base.metric t) hEnorm tail.splitPoint e tail.terminalLength →
      arcLength (I := I) (S.base.metric t)
        (intrinsicGeodesic (I := I) (S.base.metric t) hEnorm tail.splitPoint e) 0 tail.terminalLength ≤
        arcLength (I := I) (S.base.metric t) η 0 tail.terminalLength := by
    intro η hη hη0 hηell
    exact tail.arcLength_normalized_tangent_le hr hη hη0 (hηell.trans hend)
  have hRicNear : ∀ q ∈ Icc (0 : ℝ) a,
      let σ := intrinsicGeodesic (I := I) (S.base.metric t) hEnorm tail.splitPoint e;
      ricciTensor (I := I) (S.base.metric t) (σ q)
        (curveVelocity (I := I) σ q) (curveVelocity (I := I) σ q) ≤ K := by
    intro q hq
    have h := hRic (δ x q) (hδball q hq) (curveVelocity (I := I) (δ x) q)
    rw [hδunit, mul_one] at h
    rw [hδxeq] at h
    exact h
  have hrightLower := arcLength_deriv_sub_laplacian_branchRadius_ge_of_ricci_le_near_start
    (I := I) S hS ht hEnorm tail.splitPoint e ha haell hK he tail.branch hsrc hmin hRicNear
  dsimp only at hrightLower
  rw [hend, ← hδxeq] at hrightLower
  have hu : 0 < (S.base.metric t).inner tail.splitPoint tail.endpointVector tail.endpointVector := by
    apply Real.sqrt_pos.mp
    rw [tail.endpointVector_norm]
    exact tail.terminalLength_pos
  obtain ⟨U, hUopen, hxU, hbrU⟩ := branchRadius_open (I := I) tail.branch tail.source_mem hu
  rw [tail.exp_eq] at hxU
  have hbrSpace : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (branchRadius (I := I) (S.base.metric t) tail.branch) y := by
    filter_upwards [hUopen.mem_nhds hxU] with y hy
    exact ((hbrU y hy).contMDiffAt (hUopen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hbrGrad : MDiffAt (T% fun y : M => gradientFun (I := I) (S.base.metric t)
      (branchRadius (I := I) (S.base.metric t) tail.branch) y) x :=
    gradientFun_mdiffOn (I := I) (S.base.metric t) hUopen hbrU hxU
  have hlap : laplacian (I := I) (LeviCivita (I := I) (S.base.metric t))
      (S.base.metric t) ρ₀ x = laplacian (I := I) (LeviCivita (I := I) (S.base.metric t))
      (S.base.metric t) (branchRadius (I := I) (S.base.metric t) tail.branch) x :=
    laplacian_add_const (I := I) (LeviCivita (I := I) (S.base.metric t))
      (S.base.metric t) tail.initialLength hbrSpace hbrGrad
  obtain ⟨_, hρ₀x, hρ₀space, hρ₀grad, hρ₀sq⟩ :=
    calabi_support_regularity (I := I) (S.base.metric t) hEnorm tail
  refine ⟨ρ, ?_, hupper, hL₁diff.add hL₂diff, ?_, ?_, ?_, ?_⟩
  · rw [hρslice]
    exact hρ₀x
  · rw [hρslice]
    exact hρ₀space
  · rw [hρslice]
    exact hρ₀grad
  · rw [hρslice]
    exact hρ₀sq
  · have hd : deriv (fun s => ρ s x) t = deriv L₁ t + deriv (fun s => L₂ s x) t :=
      hL₁diff.hasDerivAt.add hL₂diff.hasDerivAt |>.deriv
    rw [hd, hρslice, hlap]
    change -(_ + K * (tail.initialLength + a)) ≤ deriv L₁ t + deriv (fun s => L₂ s x) t - _
    change -(_ + K * a) ≤ deriv (fun s => L₂ s x) t - _ at hrightLower
    linarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_distance_upper_support_of_ricci_le_on_ball
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {t R K : ℝ} (ht : t ∈ D.regular)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric t))
    (O : M) (hR : 0 < R) (hK : 0 ≤ K)
    (hRic : ∀ y : M, riemannianEDistOf (I := I) (S.base.metric t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (I := I) (S.base.metric t) y v v ≤
        K * (S.base.metric t).inner y v v)
    (x : M) (hx : R ≤ (riemannianEDistOf (I := I) (S.base.metric t) O x).toReal) :
    ∃ ρ : ℝ → M → ℝ,
      ρ t x = (riemannianEDistOf (I := I) (S.base.metric t) O x).toReal ∧
      (∀ᶠ y in 𝓝 x, ∀ s : ℝ,
        riemannianEDistOf (I := I) (S.base.metric s) O y ≤ ENNReal.ofReal (ρ s y)) ∧
      DifferentiableAt ℝ (fun s => ρ s x) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (S.base.metric t) (ρ t) y) x ∧
      (S.base.metric t).inner x (gradientFun (I := I) (S.base.metric t) (ρ t) x)
        (gradientFun (I := I) (S.base.metric t) (ρ t) x) = 1 ∧
      -(2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R + K * R) ≤
        deriv (fun s => ρ s x) t - laplacian (I := I)
          (LeviCivita (I := I) (S.base.metric t)) (S.base.metric t) (ρ t) x := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨(S.base.metric t).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨(S.base.metric t).inner, (S.base.metric t).contMDiff.continuous,
      by intro y v w; rfl⟩⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) (S.base.metric t) := by
    intro y w
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    congr 2
  let r := (riemannianEDist I O x).toReal
  have hx' : R ≤ r := hx
  have hr : 0 < r := hR.trans_le hx'
  have hfin : riemannianEDist I O x ≠ (⊤ : ENNReal) := by
    intro htop
    have hz : r = 0 := by simp only [r, htop, ENNReal.toReal_top]
    linarith
  obtain ⟨v, hv_exp, hv_norm⟩ := minExp_of_ne_top (I := I) (S.base.metric t) hEnorm O x hfin
  let s₀ := R / (4 * r)
  have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos hR (mul_pos (by norm_num) hr), ?_⟩
    apply (div_lt_one (mul_pos (by norm_num) hr)).mpr
    linarith
  have hs₀half : s₀ ≤ 1 / 2 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hr)).mpr
    linarith
  obtain ⟨tail, hleft, hell⟩ := exists_calabiTail_of_split (I := I) (S.base.metric t) hEnorm (r := r) v hv_exp hv_norm hr rfl s₀ hs₀ hs₀half
  have hleft' : tail.initialLength = R / 4 := by
    rw [hleft]
    dsimp only [s₀]
    field_simp [hr.ne']
  have hell' : R / 2 ≤ tail.terminalLength := by
    linarith [tail.length_sum]
  have hreach : tail.initialLength + R / 2 < R := by rw [hleft']; linarith
  obtain ⟨ρ, hρx, hupper, htime, hspace, hgrad, hnorm, hbound⟩ :=
    distance_upper_support_of_tail (I := I) S hS ht hEnorm tail rfl (half_pos hR) hell' hreach hK hRic
  refine ⟨ρ, hρx, hupper, htime, hspace, hgrad, hnorm, ?_⟩
  have hcoef : (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / (R / 2) =
      2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R := by ring
  rw [hcoef, hleft'] at hbound
  have hKpart : K * (R / 4 + R / 2) ≤ K * R := mul_le_mul_of_nonneg_left (by linarith) hK
  linarith

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Distance/Laplacian.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Distance/LocalCutoff.lean ======
section

noncomputable section

open Bundle Filter Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

private theorem mul_sqrt_div_eq_sqrt_mul {n Λ : ℝ} (hn : 0 ≤ n) (hΛ : 0 ≤ Λ) :
    n * Real.sqrt (Λ / n) = Real.sqrt (n * Λ) := by
  by_cases hn0 : n = 0
  · simp [hn0]
  have hsq : (n * Real.sqrt (Λ / n)) ^ 2 = n * Λ := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hΛ hn)]
    field_simp
  have hleft := mul_nonneg hn (Real.sqrt_nonneg (Λ / n))
  have hright := Real.sqrt_nonneg (n * Λ)
  have hsqr := Real.sq_sqrt (mul_nonneg hn hΛ)
  nlinarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem eventually_finite_of_calabi_tail
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {O x : M} {r : ℝ} (tail : CalabiTail (I := I) g hEnorm O x r) :
    ∀ᶠ y in 𝓝 x, ∀ g' : SmoothRiemannianMetric I M,
      riemannianEDistOf (I := I) g' O y ≠ ⊤ := by
  have hleft_fin : Manifold.riemannianEDist I O tail.splitPoint ≠ ⊤ := by
    rw [tail.initial_edist]
    exact ENNReal.ofReal_ne_top
  obtain ⟨v, hv, _⟩ := minExp_of_ne_top (I := I) g hEnorm O tail.splitPoint hleft_fin
  let γ := intrinsicGeodesic (I := I) g hEnorm O v
  let δ := fun y => intrinsicGeodesic (I := I) g hEnorm tail.splitPoint
    ((tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint).symm (tail.branch.inv y))
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ :=
    contMDiffOn_univ.mp (intrinsicGeodesic_contMDiffOn (I := I) g hEnorm O v)
  have hδ (y : M) : ContMDiff 𝓘(ℝ, ℝ) I 1 (δ y) :=
    contMDiffOn_univ.mp (intrinsicGeodesic_contMDiffOn (I := I) g hEnorm tail.splitPoint _)
  have hγzero : γ 0 = O := intrinsicGeodesic_zero (I := I) g hEnorm O v
  have hγone : γ 1 = tail.splitPoint := by simpa only [γ, expMapIntrinsic_def] using hv
  have hδzero (y : M) : δ y 0 = tail.splitPoint := intrinsicGeodesic_zero (I := I) g hEnorm _ _
  filter_upwards [tail.branch.hom.open_target.mem_nhds tail.target_mem] with y hy
  have hδone : δ y 1 = y := by
    simpa only [δ, expMapIntrinsic_def] using tail.branch.right_inv hy
  intro g'
  have hdist := edistOf_le_two_arcs (I := I) g' zero_le_one zero_le_one
    hγ.contMDiffOn (hδ y).contMDiffOn (hγone.trans (hδzero y).symm)
  rw [hγzero, hδone] at hdist
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hdist

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_scaled_distance_upper_support_of_ricci_bound_on_ball
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (O : M)
    {T t Λ R : ℝ} (hT : 0 < T)
    (hreg : Ioc 0 T ⊆ D.regular) (ht : t ∈ Icc 0 T) (htpos : 0 < t)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric t))
    (hΛ : 0 ≤ Λ)
    (hRic : ∀ y : M, riemannianEDistOf (I := I) (S.base.metric t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, |ricciTensor (I := I) (S.base.metric t) y v v| ≤
        Λ * (S.base.metric t).inner y v v)
    (x : M) (hOx : O ≠ x)
    (hx : riemannianEDistOf (I := I) (S.base.metric t) O x < ENNReal.ofReal R) :
    let d : ℝ := Module.finrank ℝ E
    let r := (riemannianEDistOf (I := I) (S.base.metric t) O x).toReal
    (∀ᶠ y in 𝓝 x, ∀ s : ℝ, riemannianEDistOf (I := I) (S.base.metric s) O y ≠ ⊤) ∧
    ∃ ρ : ℝ → M → ℝ,
      ρ t x = Real.exp (Λ * t) * r ∧
      (∀ᶠ p in 𝓝[Icc 0 T ×ˢ (Set.univ : Set M)] (t, x),
        Real.exp (Λ * p.1) *
          (riemannianEDistOf (I := I) (S.base.metric p.1) O p.2).toReal ≤ ρ p.1 p.2) ∧
      DifferentiableWithinAt ℝ (fun s => ρ s x) (Icc 0 T) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (S.base.metric t) (ρ t) y) x ∧
      (S.base.metric t).inner x
        (gradientFun (I := I) (S.base.metric t) (ρ t) x)
        (gradientFun (I := I) (S.base.metric t) (ρ t) x) ≤ Real.exp (2 * Λ * t) ∧
      -Real.exp (Λ * t) * (2 * (d - 1) / r + Real.sqrt ((d - 1) * Λ)) ≤
        parabolicOperatorWithDrift (I := I) (flowG (I := I) S) T
          (fun _ y => (0 : TangentSpace I y)) ρ t x := by
  classical
  let d : ℝ := Module.finrank ℝ E
  let n : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  let q := Real.sqrt (Λ / n)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hd : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hdn : d - 1 = n := by
    dsimp only [d, n]
    rw [Nat.cast_sub hd]
    norm_num
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hnq : n * q = Real.sqrt ((d - 1) * Λ) := by
    rw [hdn]
    exact mul_sqrt_div_eq_sqrt_mul hn hΛ
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun y : M => TangentSpace I y) :=
    ⟨(S.base.metric t).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨(S.base.metric t).inner, (S.base.metric t).contMDiff.continuous,
      by intro y v w; rfl⟩⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) (S.base.metric t) := by
    intro y w
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    congr 2
  have hricBall : ∀ y ∈ Metric.eball O (ENNReal.ofReal R),
      ∀ v : TangentSpace I y, |ricciTensor (I := I) (S.base.metric t) y v v| ≤
        Λ * (S.base.metric t).inner y v v := by
    intro y hy v
    have hball : Manifold.riemannianEDist I O y < ENNReal.ofReal R := by
      rw [Metric.mem_eball', IsRiemannianManifold.out (I := I) O y] at hy
      exact hy
    exact hRic y hball v
  have hx' : Manifold.riemannianEDist I O x < ENNReal.ofReal R := hx
  have hfin : Manifold.riemannianEDist I O x ≠ ⊤ := ne_top_of_lt hx'
  have hRpos : 0 < R := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hx')
  have hR : (Manifold.riemannianEDist I O x).toReal < R :=
    (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hx' |>.trans_eq
      (ENNReal.toReal_ofReal hRpos.le)
  have hlower : 0 < Module.finrank ℝ E - 1 →
      ∀ y ∈ Metric.eball O (ENNReal.ofReal R), ∀ w : TangentSpace I y,
        -(n * q ^ 2) * (S.base.metric t).inner y w w ≤
          ricciTensor (I := I) (S.base.metric t) y w w := by
    intro hnpos y hy w
    have hnreal : 0 < n := by
      dsimp only [n]
      exact_mod_cast hnpos
    have hqsq : q ^ 2 = Λ / n := Real.sq_sqrt (div_nonneg hΛ hn)
    rw [hqsq, mul_div_cancel₀ Λ hnreal.ne']
    simpa only [neg_mul] using neg_le_of_abs_le (hricBall y hy w)
  obtain ⟨tail, hreach, _⟩ := exists_calabiData_lt
    (I := I) (S.base.metric t) hEnorm q hq hlower hOx hfin hR
  have htail : 0 < Module.finrank ℝ E - 1 →
      let γ := intrinsicGeodesic (I := I) (S.base.metric t) hEnorm tail.splitPoint tail.endpointVector
      ∀ u ∈ Ioo (0 : ℝ) tail.conjugateScale,
        -(n * q ^ 2) * (S.base.metric t).inner (γ u)
          (Variation.curveVelocity (I := I) γ u) (Variation.curveVelocity (I := I) γ u) ≤
        ricciTensor (I := I) (S.base.metric t) (γ u)
          (Variation.curveVelocity (I := I) γ u) (Variation.curveVelocity (I := I) γ u) := by
    intro hnpos
    dsimp only
    intro u hu
    exact hlower hnpos _ (tail.mem_eball hreach ⟨hu.1.le, hu.2.le⟩) _
  have hcoef : 2 * (d - 1) / (Manifold.riemannianEDist I O x).toReal +
      Real.sqrt ((d - 1) * Λ) =
      2 * n / (Manifold.riemannianEDist I O x).toReal + n * q := by rw [← hnq, hdn]
  obtain ⟨h⟩ := DistanceBarrier.exists_scaled_distance_support_of_calabi_tail
    (I := I) (d := d) S hS O hT hreg ht htpos x hEnorm tail hreach hq htail hricBall hcoef
  refine ⟨?_, h.exists_support_function⟩
  filter_upwards [eventually_finite_of_calabi_tail (I := I) (S.base.metric t) hEnorm tail]
    with y hy s
  exact hy (S.base.metric s)

private theorem cutoff_parabolic_bound
    {B D H K a : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hH : 0 ≤ H) (hHle : H ≤ K) {p e e' : ℝ}
    (hp : -B ≤ p) (he : e ≤ 0) (hebound : |e| ≤ D) (he'bound : |e'| ≤ D)
    (hB : 0 ≤ B) :
    e * (a * p) - e' * H ≤ D * (a * B + K) := by
  have hp' : -(a * B) ≤ a * p := by nlinarith [mul_le_mul_of_nonneg_left hp ha]
  have hfirst := mul_le_mul_of_nonpos_left hp' he
  have heb := (abs_le.mp hebound).1
  have he'b := (abs_le.mp he'bound).1
  have h1 : e * (a * p) ≤ D * (a * B) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ D + e) (mul_nonneg ha hB)]
  have h2 : -e' * H ≤ D * K := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ D + e') hH,
      mul_nonneg hD (sub_nonneg.mpr hHle)]
  nlinarith

theorem exists_distance_cutoff_lower_support_of_ricci_bound_on_ball
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (O : M)
    {T t Λ R : ℝ} (hT : 0 < T)
    (hreg : Ioc 0 T ⊆ D.regular) (ht : t ∈ Icc 0 T) (htpos : 0 < t)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric t))
    (hΛ : 0 ≤ Λ)
    (hRic : ∀ y : M, riemannianEDistOf (I := I) (S.base.metric t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, |ricciTensor (I := I) (S.base.metric t) y v v| ≤
        Λ * (S.base.metric t).inner y v v)
    (a : ℝ) (ha : 0 ≤ a)
    (x : M) (hOx : O ≠ x)
    (hx : riemannianEDistOf (I := I) (S.base.metric t) O x < ENNReal.ofReal R) :
    let d : ℝ := Module.finrank ℝ E
    let r := (riemannianEDistOf (I := I) (S.base.metric t) O x).toReal
    let z := a * Real.exp (Λ * t) * r
    let χ := fun s y => Analysis.CutoffProfile.evalue
      (ENNReal.ofReal (a * Real.exp (Λ * s)) *
        riemannianEDistOf (I := I) (S.base.metric s) O y)
    ∃ φ : ℝ → M → ℝ,
      φ t x = χ t x ∧
      (∀ᶠ p in 𝓝[Icc 0 T ×ˢ (Set.univ : Set M)] (t, x),
        0 ≤ φ p.1 p.2 ∧ φ p.1 p.2 ≤ χ p.1 p.2) ∧
      DifferentiableWithinAt ℝ (fun s => φ s x) (Icc 0 T) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (S.base.metric t) (φ t) y) x ∧
      (S.base.metric t).inner x
        (gradientFun (I := I) (S.base.metric t) (φ t) x)
        (gradientFun (I := I) (S.base.metric t) (φ t) x) ≤
          (deriv Analysis.CutoffProfile.value z) ^ 2 * a ^ 2 * Real.exp (2 * Λ * t) ∧
      parabolicOperatorWithDrift (I := I) (flowG (I := I) S) T
        (fun _ y => (0 : TangentSpace I y)) φ t x ≤
          Analysis.CutoffProfile.derivBound *
            (a * Real.exp (Λ * t) * (2 * (d - 1) / r + Real.sqrt ((d - 1) * Λ)) +
              a ^ 2 * Real.exp (2 * Λ * t)) := by
  obtain ⟨hfinite, ρ, hρeq, hρupper, hρtime, hρspace, hρgrad, hρsq, hρpar⟩ :=
    exists_scaled_distance_upper_support_of_ricci_bound_on_ball
      (I := I) S hS O hT hreg ht htpos hcomplete hΛ hRic x hOx hx
  let u : ℝ → M → ℝ := fun s y => a * ρ s y
  let φ : ℝ → M → ℝ := fun s y => Analysis.CutoffProfile.value (u s y)
  have hvalue : Differentiable ℝ Analysis.CutoffProfile.value :=
    Analysis.CutoffProfile.contDiff.differentiable (by simp)
  have hvalueC2 : ContDiff ℝ 2 Analysis.CutoffProfile.value :=
    Analysis.CutoffProfile.contDiff.of_le (by decide : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  have hvalue' : Differentiable ℝ (deriv Analysis.CutoffProfile.value) :=
    (hvalueC2.deriv' (n := 1)).differentiable (by simp)
  have hlin : Differentiable ℝ (fun q : ℝ => a * q) := fun q =>
    (hasDerivAt_const_mul (x := q) a).differentiableAt
  have hlin' : Differentiable ℝ (deriv fun q : ℝ => a * q) := by
    have hder : (deriv fun q : ℝ => a * q) = fun _ => a :=
      funext fun q => (hasDerivAt_const_mul (x := q) a).deriv
    rw [hder]
    exact differentiable_const a
  have hutime : DifferentiableWithinAt ℝ (fun s => u s x) (Icc 0 T) t :=
    hρtime.const_mul a
  have huspace : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y := by
    filter_upwards [hρspace] with y hy
    exact hy.const_smul a
  have hugrad : MDiffAt (T% fun y : M => gradientFun (I := I) (S.base.metric t) (u t) y) x :=
    grad_comp_mdiffAt (I := I) (S.base.metric t) hlin (hlin' (ρ t x)) hρspace hρgrad
  have hftime : DifferentiableWithinAt ℝ (fun s => φ s x) (Icc 0 T) t := by
    with_unfolding_all exact
      (hvalue (u t x)).comp_differentiableWithinAt (f := fun s => u s x) t hutime
  have hfspace : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y := by
    filter_upwards [huspace] with y hy
    exact (hvalue (u t y)).mdifferentiableAt.comp y hy
  have hfgrad : MDiffAt (T% fun y : M => gradientFun (I := I) (S.base.metric t) (φ t) y) x :=
    grad_comp_mdiffAt (I := I) (S.base.metric t) hvalue (hvalue' (u t x)) huspace hugrad
  have hfinite' : ∀ᶠ p in 𝓝[Icc 0 T ×ˢ (Set.univ : Set M)] (t, x),
      riemannianEDistOf (I := I) (S.base.metric p.1) O p.2 ≠ ⊤ := by
    have h := (continuous_snd.continuousAt :
      ContinuousAt (fun p : ℝ × M => p.2) (t, x)).eventually hfinite
    filter_upwards [h.filter_mono inf_le_left] with p hp
    exact hp p.1
  have hχreal (s : ℝ) (y : M)
      (hfin : riemannianEDistOf (I := I) (S.base.metric s) O y ≠ ⊤) :
      Analysis.CutoffProfile.evalue
        (ENNReal.ofReal (a * Real.exp (Λ * s)) *
          riemannianEDistOf (I := I) (S.base.metric s) O y) =
      Analysis.CutoffProfile.value (a * (Real.exp (Λ * s) *
        (riemannianEDistOf (I := I) (S.base.metric s) O y).toReal)) := by
    rw [Analysis.CutoffProfile.evalue_eq_value (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg ha (Real.exp_pos _).le)]
    congr 1
    ring
  have heq : φ t x = Analysis.CutoffProfile.evalue
      (ENNReal.ofReal (a * Real.exp (Λ * t)) *
        riemannianEDistOf (I := I) (S.base.metric t) O x) := by
    rw [hχreal t x (ne_top_of_lt hx)]
    change Analysis.CutoffProfile.value (a * ρ t x) = _
    rw [hρeq]
  have hlower : ∀ᶠ p in 𝓝[Icc 0 T ×ˢ (Set.univ : Set M)] (t, x),
      0 ≤ φ p.1 p.2 ∧ φ p.1 p.2 ≤ Analysis.CutoffProfile.evalue
        (ENNReal.ofReal (a * Real.exp (Λ * p.1)) *
          riemannianEDistOf (I := I) (S.base.metric p.1) O p.2) := by
    filter_upwards [hρupper, hfinite'] with p hp hfin
    refine ⟨(Analysis.CutoffProfile.mem_Icc _).1, ?_⟩
    rw [hχreal p.1 p.2 hfin]
    exact Analysis.CutoffProfile.antitone_value (mul_le_mul_of_nonneg_left hp ha)
  have hgu : gradientFun (I := I) (S.base.metric t) (u t) x =
      a • gradientFun (I := I) (S.base.metric t) (ρ t) x :=
    gradientFun_const_smul (I := I) (S.base.metric t) a hρspace.self_of_nhds
  have hgf : gradientFun (I := I) (S.base.metric t) (φ t) x =
      deriv Analysis.CutoffProfile.value (u t x) • gradientFun (I := I) (S.base.metric t) (u t) x :=
    gradientFun_comp (I := I) (S.base.metric t) (hvalue (u t x)) huspace.self_of_nhds
  have husq : (S.base.metric t).inner x
      (gradientFun (I := I) (S.base.metric t) (u t) x)
      (gradientFun (I := I) (S.base.metric t) (u t) x) ≤ a ^ 2 * Real.exp (2 * Λ * t) := by
    rw [hgu]
    simpa only [map_smul, smul_apply, smul_eq_mul, pow_two, mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_left hρsq (sq_nonneg a)
  have huz : u t x = a * Real.exp (Λ * t) *
      (riemannianEDistOf (I := I) (S.base.metric t) O x).toReal := by
    dsimp only [u]
    rw [hρeq]
    ring
  refine ⟨φ, heq, hlower, hftime, hfspace, hfgrad, ?_, ?_⟩
  · rw [hgf]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← huz]
    nlinarith [mul_le_mul_of_nonneg_left husq
      (sq_nonneg (deriv Analysis.CutoffProfile.value (u t x)))]
  · have hcomp := parabolic_comp_nhds (I := I) (flowG (I := I) S) T
      (fun _ y => (0 : TangentSpace I y)) u t x hvalue (hvalue' (u t x)) hutime huspace hugrad
    have hscale := parabolic_smul_nhds (I := I) (G := flowG (I := I) S) T
      (fun _ y => (0 : TangentSpace I y)) a ρ t x hρspace hρgrad
    change parabolicOperatorWithDrift (I := I) (flowG (I := I) S) T
      (fun _ y => (0 : TangentSpace I y)) φ t x = _ at hcomp
    rw [hcomp, hscale]
    have hnonneg : 0 ≤ (S.base.metric t).inner x
        (gradientFun (I := I) (S.base.metric t) (u t) x)
        (gradientFun (I := I) (S.base.metric t) (u t) x) := by
      by_cases hv : gradientFun (I := I) (S.base.metric t) (u t) x = 0
      · rw [hv]
        simp
      · exact ((S.base.metric t).pos x _ hv).le
    have hd : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := by
      have hdim : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
      have hdimR : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
      linarith
    have hB : 0 ≤ Real.exp (Λ * t) *
        (2 * ((Module.finrank ℝ E : ℝ) - 1) /
          (riemannianEDistOf (I := I) (S.base.metric t) O x).toReal +
            Real.sqrt (((Module.finrank ℝ E : ℝ) - 1) * Λ)) := by positivity
    have hbound := cutoff_parabolic_bound ha Analysis.CutoffProfile.derivBound_nonneg
      hnonneg husq (by simpa only [neg_mul] using hρpar)
      (Analysis.CutoffProfile.deriv_nonpos (u t x))
      (Analysis.CutoffProfile.abs_deriv_le_derivBound (u t x))
      (Analysis.CutoffProfile.abs_deriv2_le_derivBound (u t x)) hB
    simpa only [mul_assoc, gradientAt, flowG] using hbound

theorem exists_distance_cutoff_lower_support_of_ricci_le_on_ball
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {t R K : ℝ} (ht : t ∈ D.regular)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric t))
    (O : M) (hR : 0 < R) (hK : 0 ≤ K)
    (hRic : ∀ y : M, riemannianEDistOf (I := I) (S.base.metric t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (I := I) (S.base.metric t) y v v ≤
        K * (S.base.metric t).inner y v v)
    (a : ℝ) (ha : 0 ≤ a)
    (x : M) (hx : R ≤ (riemannianEDistOf (I := I) (S.base.metric t) O x).toReal) :
    let r := (riemannianEDistOf (I := I) (S.base.metric t) O x).toReal
    let χ := fun s y => Analysis.CutoffProfile.evalue
      (ENNReal.ofReal a * riemannianEDistOf (I := I) (S.base.metric s) O y)
    ∃ φ : ℝ → M → ℝ,
      φ t x = χ t x ∧
      (∀ᶠ y in 𝓝 x, ∀ s : ℝ, 0 ≤ φ s y ∧ φ s y ≤ χ s y) ∧
      DifferentiableAt ℝ (fun s => φ s x) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (S.base.metric t) (φ t) y) x ∧
      (S.base.metric t).inner x
        (gradientFun (I := I) (S.base.metric t) (φ t) x)
        (gradientFun (I := I) (S.base.metric t) (φ t) x) ≤
          (deriv Analysis.CutoffProfile.value (a * r)) ^ 2 * a ^ 2 ∧
      deriv (fun s => φ s x) t - laplacian (I := I)
          (LeviCivita (I := I) (S.base.metric t)) (S.base.metric t) (φ t) x ≤
        Analysis.CutoffProfile.derivBound *
          (a * (2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R +
            K * R) + a ^ 2) := by
  obtain ⟨ρ, hρeq, hρupper, hρtime, hρspace, hρgrad, hρsq, hρpar⟩ :=
    exists_distance_upper_support_of_ricci_le_on_ball
      (I := I) S hS ht hcomplete O hR hK hRic x hx
  let u : ℝ → M → ℝ := fun s y => a * ρ s y
  let φ : ℝ → M → ℝ := fun s y => Analysis.CutoffProfile.value (u s y)
  have hvalue : Differentiable ℝ Analysis.CutoffProfile.value :=
    Analysis.CutoffProfile.contDiff.differentiable (by simp)
  have hvalueC2 : ContDiff ℝ 2 Analysis.CutoffProfile.value :=
    Analysis.CutoffProfile.contDiff.of_le (by decide : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  have hvalue' : Differentiable ℝ (deriv Analysis.CutoffProfile.value) :=
    (hvalueC2.deriv' (n := 1)).differentiable (by simp)
  have hlin : Differentiable ℝ (fun q : ℝ => a * q) := fun q =>
    (hasDerivAt_const_mul (x := q) a).differentiableAt
  have hlin' : Differentiable ℝ (deriv fun q : ℝ => a * q) := by
    have hder : (deriv fun q : ℝ => a * q) = fun _ => a :=
      funext fun q => (hasDerivAt_const_mul (x := q) a).deriv
    rw [hder]
    exact differentiable_const a
  have hutime : DifferentiableAt ℝ (fun s => u s x) t := hρtime.const_mul a
  have huspace : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y := by
    filter_upwards [hρspace] with y hy
    exact hy.const_smul a
  have hugrad : MDiffAt (T% fun y : M => gradientFun (I := I) (S.base.metric t) (u t) y) x :=
    grad_comp_mdiffAt (I := I) (S.base.metric t) hlin (hlin' (ρ t x)) hρspace hρgrad
  have hftime : DifferentiableAt ℝ (fun s => φ s x) t := by
    with_unfolding_all exact (hvalue (u t x)).comp (f := fun s => u s x) t hutime
  have hfspace : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y := by
    filter_upwards [huspace] with y hy
    exact (hvalue (u t y)).mdifferentiableAt.comp y hy
  have hfgrad : MDiffAt (T% fun y : M => gradientFun (I := I) (S.base.metric t) (φ t) y) x :=
    grad_comp_mdiffAt (I := I) (S.base.metric t) hvalue (hvalue' (u t x)) huspace hugrad
  have hfin : riemannianEDistOf (I := I) (S.base.metric t) O x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hρupper.self_of_nhds t)
  have heq : φ t x = Analysis.CutoffProfile.evalue
      (ENNReal.ofReal a * riemannianEDistOf (I := I) (S.base.metric t) O x) := by
    rw [Analysis.CutoffProfile.evalue_eq_value
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ha]
    change Analysis.CutoffProfile.value (a * ρ t x) = _
    rw [hρeq]
  have hlower : ∀ᶠ y in 𝓝 x, ∀ s : ℝ,
      0 ≤ φ s y ∧ φ s y ≤ Analysis.CutoffProfile.evalue
        (ENNReal.ofReal a * riemannianEDistOf (I := I) (S.base.metric s) O y) := by
    filter_upwards [hρupper] with y hy s
    refine ⟨(Analysis.CutoffProfile.mem_Icc _).1, ?_⟩
    have h := Analysis.CutoffProfile.antitone_evalue
      (mul_le_mul_right (hy s) (ENNReal.ofReal a))
    rw [← ENNReal.ofReal_mul ha, Analysis.CutoffProfile.evalue_ofReal] at h
    exact h
  have hgu : gradientFun (I := I) (S.base.metric t) (u t) x =
      a • gradientFun (I := I) (S.base.metric t) (ρ t) x :=
    gradientFun_const_smul (I := I) (S.base.metric t) a hρspace.self_of_nhds
  have hgf : gradientFun (I := I) (S.base.metric t) (φ t) x =
      deriv Analysis.CutoffProfile.value (u t x) • gradientFun (I := I) (S.base.metric t) (u t) x :=
    gradientFun_comp (I := I) (S.base.metric t) (hvalue (u t x)) huspace.self_of_nhds
  have husq : (S.base.metric t).inner x
      (gradientFun (I := I) (S.base.metric t) (u t) x)
      (gradientFun (I := I) (S.base.metric t) (u t) x) = a ^ 2 := by
    rw [hgu, gInner_smul_self, hρsq, mul_one]
  have huz : u t x = a * (riemannianEDistOf (I := I) (S.base.metric t) O x).toReal := by
    dsimp only [u]
    rw [hρeq]
  refine ⟨φ, heq, hlower, hftime, hfspace, hfgrad, ?_, ?_⟩
  · rw [hgf, gInner_smul_self, husq, huz]
  · have hd : deriv (fun s => φ s x) t =
        deriv Analysis.CutoffProfile.value (u t x) * (a * deriv (fun s => ρ s x) t) := by
      with_unfolding_all exact
        ((hvalue (u t x)).hasDerivAt.comp (h := fun s => u s x) t
          (hρtime.hasDerivAt.const_mul a)).deriv
    have hlap := laplacian_comp_of_eventually_differentiable (I := I)
      (LeviCivita (I := I) (S.base.metric t)) (S.base.metric t)
      (Filter.Eventually.of_forall hvalue) (hvalue' (u t x)) huspace hugrad
    have hscale := laplacian_smul_at (I := I)
      (LeviCivita (I := I) (S.base.metric t)) (S.base.metric t) a hρspace hρgrad
    change laplacian (I := I) _ _ (φ t) x = _ at hlap
    change laplacian (I := I) _ _ (u t) x = _ at hscale
    rw [hd, hlap, hscale]
    have hdimen : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := by
      have hdim : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
      have hdimR : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
      linarith
    have hB : 0 ≤ 2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R +
        K * R := by positivity
    have hbound := cutoff_parabolic_bound ha Analysis.CutoffProfile.derivBound_nonneg
      (show 0 ≤ (S.base.metric t).inner x
        (gradientFun (I := I) (S.base.metric t) (u t) x)
        (gradientFun (I := I) (S.base.metric t) (u t) x) by rw [husq]; positivity)
      husq.le hρpar (Analysis.CutoffProfile.deriv_nonpos (u t x))
      (Analysis.CutoffProfile.abs_deriv_le_derivBound (u t x))
      (Analysis.CutoffProfile.abs_deriv2_le_derivBound (u t x)) hB
    nlinarith

omit [NeZero (Module.finrank ℝ E)] in
private theorem eventually_distance_cutoff_eq_one
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 J
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (g t) x))
    {t : ℝ} (ht : J ∈ nhds t)
    (hcomplete : RiemannianMetricComplete (I := I) (g t))
    (O x : M) (hfin : riemannianEDistOf (I := I) (g t) O x ≠ ⊤)
    {a : ℝ} (ha : 0 ≤ a)
    (hx : a * (riemannianEDistOf (I := I) (g t) O x).toReal < 1) :
    ∀ᶠ p in nhds (t, x), DifferentialGeometry.Analysis.CutoffProfile.evalue
      (ENNReal.ofReal a * riemannianEDistOf (I := I) (g p.1) O p.2) = 1 := by
  obtain ⟨F, hF, hFx, hupper⟩ := exists_riemannianEDistOf_upper_support_continuousAt
    (I := I) g hg ht hcomplete O x hfin
  have hcenter : a * F (t, x) < 1 := by simpa [hFx] using hx
  have hsmall : ∀ᶠ p in nhds (t, x), a * F p < 1 := by
    exact (continuousAt_const.mul hF).eventually (Iio_mem_nhds hcenter)
  filter_upwards [hsmall, hupper] with p hp hdist
  apply DifferentialGeometry.Analysis.CutoffProfile.evalue_one_of_le
  have hmul := mul_le_mul_right hdist (ENNReal.ofReal a)
  rw [← ENNReal.ofReal_mul ha] at hmul
  exact hmul.trans (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le)


theorem exists_distance_cutoff_lower_support_at
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {t R K : ℝ} (ht : t ∈ D.regular)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric t))
    (O : M) (hR : 0 < R) (hK : 0 ≤ K)
    (hRic : ∀ y : M, riemannianEDistOf (I := I) (S.base.metric t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (I := I) (S.base.metric t) y v v ≤
        K * (S.base.metric t).inner y v v)
    (a : ℝ) (ha : 0 ≤ a) (haR : a * R < 1) (x : M) :
    let r := (riemannianEDistOf (I := I) (S.base.metric t) O x).toReal
    let χ := fun s y => Analysis.CutoffProfile.evalue
      (ENNReal.ofReal a * riemannianEDistOf (I := I) (S.base.metric s) O y)
    ∃ φ : ℝ → M → ℝ,
      φ t x = χ t x ∧
      (∀ᶠ p : ℝ × M in 𝓝 (t, x), 0 ≤ φ p.1 p.2 ∧ φ p.1 p.2 ≤ χ p.1 p.2) ∧
      DifferentiableAt ℝ (fun s => φ s x) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (S.base.metric t) (φ t) y) x ∧
      (S.base.metric t).inner x
        (gradientFun (I := I) (S.base.metric t) (φ t) x)
        (gradientFun (I := I) (S.base.metric t) (φ t) x) ≤
          (deriv Analysis.CutoffProfile.value (a * r)) ^ 2 * a ^ 2 ∧
      deriv (fun s => φ s x) t - laplacian (I := I)
          (LeviCivita (I := I) (S.base.metric t)) (S.base.metric t) (φ t) x ≤
        Analysis.CutoffProfile.derivBound *
          (a * (2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R +
            K * R) + a ^ 2) := by
  let r := (riemannianEDistOf (I := I) (S.base.metric t) O x).toReal
  let χ := fun s y => Analysis.CutoffProfile.evalue
    (ENNReal.ofReal a * riemannianEDistOf (I := I) (S.base.metric s) O y)
  dsimp only
  have hgrad_nonneg : 0 ≤ (deriv Analysis.CutoffProfile.value (a * r)) ^ 2 * a ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hdim : (1 : ℝ) ≤ Module.finrank ℝ E := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E)))
  have hpar_nonneg : 0 ≤ Analysis.CutoffProfile.derivBound *
      (a * (2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R +
        K * R) + a ^ 2) := by
    apply mul_nonneg Analysis.CutoffProfile.derivBound_nonneg
    exact add_nonneg (mul_nonneg ha (add_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hdim)) (sq_nonneg _)) hR.le)
      (mul_nonneg hK hR.le))) (sq_nonneg _)
  have hconst (c : ℝ) (hc : c = χ t x) (hc0 : 0 ≤ c)
      (hcl : ∀ᶠ p : ℝ × M in 𝓝 (t, x), c ≤ χ p.1 p.2) :
      ∃ φ : ℝ → M → ℝ,
        φ t x = χ t x ∧
        (∀ᶠ p : ℝ × M in 𝓝 (t, x), 0 ≤ φ p.1 p.2 ∧ φ p.1 p.2 ≤ χ p.1 p.2) ∧
        DifferentiableAt ℝ (fun s => φ s x) t ∧
        (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y) ∧
        MDiffAt (T% fun y : M => gradientFun (I := I) (S.base.metric t) (φ t) y) x ∧
        (S.base.metric t).inner x
          (gradientFun (I := I) (S.base.metric t) (φ t) x)
          (gradientFun (I := I) (S.base.metric t) (φ t) x) ≤
            (deriv Analysis.CutoffProfile.value (a * r)) ^ 2 * a ^ 2 ∧
        deriv (fun s => φ s x) t - laplacian (I := I)
            (LeviCivita (I := I) (S.base.metric t)) (S.base.metric t) (φ t) x ≤
          Analysis.CutoffProfile.derivBound *
            (a * (2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R +
              K * R) + a ^ 2) := by
    refine ⟨fun _ _ => c, hc, hcl.mono (fun p hp => ⟨hc0, hp⟩),
      differentiableAt_const c, Filter.Eventually.of_forall (fun _ => mdifferentiableAt_const), ?_, ?_, ?_⟩
    · simpa only [gradientFun_const] using!
        (contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).contMDiffAt.mdifferentiableAt one_ne_zero
    · simpa only [gradientFun_const, map_zero] using hgrad_nonneg
    · simpa only [deriv_const, laplacian_const, sub_zero] using hpar_nonneg
  by_cases ha0 : a = 0
  · have hχ : ∀ s y, χ s y = 1 := by
      intro s y
      apply Analysis.CutoffProfile.evalue_one_of_le
      simp [ha0]
    exact hconst 1 (hχ t x).symm zero_le_one
      (Filter.Eventually.of_forall (fun p => (hχ p.1 p.2).ge))
  by_cases hfin : riemannianEDistOf (I := I) (S.base.metric t) O x = ⊤
  · have hχ : χ t x = 0 := by
      dsimp only [χ]
      rw [hfin, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne ha (Ne.symm ha0))),
        Analysis.CutoffProfile.evalue_top]
    exact hconst 0 hχ.symm le_rfl (Filter.Eventually.of_forall (fun p =>
      (Analysis.CutoffProfile.evalue_mem_Icc _).1))
  by_cases hx : R ≤ r
  · obtain ⟨φ, heq, hlow, htime, hspace, hgrad, hgsq, hpar⟩ :=
      exists_distance_cutoff_lower_support_of_ricci_le_on_ball
        (I := I) S hS ht hcomplete O hR hK hRic a ha x hx
    refine ⟨φ, heq, ?_, htime, hspace, hgrad, hgsq, hpar⟩
    have hlow' : ∀ᶠ p : ℝ × M in nhds (t, x), ∀ s : ℝ,
        0 ≤ φ s p.2 ∧ φ s p.2 ≤ χ s p.2 :=
      (continuousAt_snd : ContinuousAt (fun p : ℝ × M => p.2) (t, x)).eventually hlow
    exact hlow'.mono (fun p hp => hp p.1)
  · have hinner : a * r < 1 :=
      (mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hx)) ha).trans_lt haR
    have hJ : D.carrier ∈ nhds t := by
      obtain ⟨α, β, ht', hwin⟩ := D.exists_Icc_regular ht
      exact Filter.mem_of_superset (Icc_mem_nhds ht'.1 ht'.2)
        (fun _ hs => D.regular_subset (hwin hs))
    have hone := eventually_distance_cutoff_eq_one (I := I) S.base.metric
      hS.smoothMetric.metricTensor_cont hJ hcomplete O x hfin ha hinner
    exact hconst 1 hone.self_of_nhds.symm zero_le_one
      (hone.mono (fun _ hp => hp.ge))

theorem distance_cutoff_lower_support_with_gradient_ratio
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {t R K : ℝ} (ht : t ∈ D.regular) (htpos : 0 < t)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric t))
    (O : M) (hR : 0 < R) (hK : 0 ≤ K)
    (hRic : ∀ y : M, riemannianEDistOf (I := I) (S.base.metric t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (I := I) (S.base.metric t) y v v ≤
        K * (S.base.metric t).inner y v v)
    {a C : ℝ} (ha : 0 ≤ a) (haR : a * R < 1)
    (hC : ∀ s : ℝ, (deriv Analysis.CutoffProfile.value s) ^ 2 ≤ C * Analysis.CutoffProfile.value s)
    (x : M) :
    let χ := fun s y => Analysis.CutoffProfile.evalue
      (ENNReal.ofReal a * riemannianEDistOf (I := I) (S.base.metric s) O y)
    ∃ φ : ℝ → M → ℝ,
      φ t x = χ t x ∧
      (∀ᶠ p in 𝓝[Icc 0 t ×ˢ (Set.univ : Set M)] (t, x), φ p.1 p.2 ≤ χ p.1 p.2) ∧
      DifferentiableWithinAt ℝ (fun s => φ s x) (Icc 0 t) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y) ∧
      MDiffAt (T% fun y => gradientFun (I := I) (S.base.metric t) (φ t) y) x ∧
      parabolicOperatorWithDrift (I := I) (flowG (I := I) S) t
        (fun _ y => (0 : TangentSpace I y)) φ t x ≤
        Analysis.CutoffProfile.derivBound *
          (a * (2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R +
            K * R) + a ^ 2) ∧
      (S.base.metric t).inner x (gradientFun (I := I) (S.base.metric t) (φ t) x)
        (gradientFun (I := I) (S.base.metric t) (φ t) x) ≤ (C * a ^ 2) * φ t x := by
  let d := riemannianEDistOf (I := I) (S.base.metric t) O x
  obtain ⟨φ, hφeq, hφχ, hφtime, hφspace, hφgrad, hφg, hφP⟩ :=
    exists_distance_cutoff_lower_support_at S hS ht hcomplete O hR hK hRic a ha haR x
  refine ⟨φ, hφeq, (hφχ.mono fun p hp => hp.2).filter_mono nhdsWithin_le_nhds,
    hφtime.differentiableWithinAt, hφspace, hφgrad, ?_, ?_⟩
  · unfold parabolicOperatorWithDrift heatOperatorWithDrift
    rw [hφtime.hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc htpos) t ⟨htpos.le, le_rfl⟩)]
    simpa only [laplacianAt, flowG, driftTerm, SolutionFamily.connection,
      LeviCivita_eq_leviCivitaConnectionOfMetric, map_zero, Pi.zero_apply,
      zero_apply, add_zero] using hφP
  · rw [hφeq]
    change _ ≤ C * a ^ 2 * Analysis.CutoffProfile.evalue (ENNReal.ofReal a * d)
    by_cases ha0 : a = 0
    · simpa only [ha0, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_mul] using hφg
    by_cases hd : d = ⊤
    · have ha0' : ENNReal.ofReal a ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne ha (Ne.symm ha0))
      change _ ≤ (deriv Analysis.CutoffProfile.value (a * d.toReal)) ^ 2 * a ^ 2 at hφg
      rw [hd, ENNReal.toReal_top, mul_zero,
        Analysis.CutoffProfile.deriv_zero_of_le (by norm_num : (0 : ℝ) ≤ 1),
        zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul] at hφg
      simpa only [hd, ENNReal.mul_top ha0', Analysis.CutoffProfile.evalue_top, mul_zero] using hφg
    have hvalue : Analysis.CutoffProfile.evalue (ENNReal.ofReal a * d) =
        Analysis.CutoffProfile.value (a * d.toReal) := by
      rw [Analysis.CutoffProfile.evalue_eq_value (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal ha]
    have hscaled := mul_le_mul_of_nonneg_right (hC (a * d.toReal)) (sq_nonneg a)
    rw [hvalue]
    change _ ≤ (deriv Analysis.CutoffProfile.value (a * d.toReal)) ^ 2 * a ^ 2 at hφg
    nlinarith only [hφg, hscaled]

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Distance/LocalCutoff.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/ScalarLowerBound.lean ======
section


noncomputable section

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

private theorem scalar_trace_norm_bound
    [NeZero (Module.finrank ℝ E)]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (t : ℝ) (x : M) :
    (1 / (Module.finrank ℝ E : ℝ)) * S.scalar t x ^ 2 ≤
      normSq0S (I := I) (S.base.metric t) x 2 (S.ricci t x) := by
  classical
  let : Nonempty (CoordinateIdx (𝕜 := ℝ) E) :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
  let basis := coordinateFrameAtToBasis (I := I) x
  let gInv := fun k l => inverseMetricFlatModelInChartComponent
    (I := I) (S.family.metric t) x k l (extChartAt I x x)
  have hinv : MetricInverseInBasis (I := I) (S.family.metric t) x basis gInv :=
    inverseMetricFlatModelInChart_metricInverseInBasis_center (I := I) (S.family.metric t) x
  have h := metricTracePair0SAt_sq_div_rank_le_normSq0S
    (I := I) (S.family.metric t) basis gInv hinv (S.ricci t x)
  rw [SolutionOn.scalar_eq_metricTrace]
  simpa only [CoordinateIdx, Fintype.card_fin, SolutionOn.family_metric, SolutionOn.ricci,
    SolutionFamily.ricci_apply, SolutionOn.ricciAt] using h

theorem scalar_parabolic_inequality_of_isSolution
    [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {t : ℝ} (ht : 0 < t) (hregular : t ∈ D.regular)
    (hslab : Icc 0 t ⊆ D.carrier) (x : M) :
    (2 / (Module.finrank ℝ E : ℝ)) * S.scalar t x ^ 2 ≤
      parabolicOperatorWithDrift (I := I) (flowG (I := I) S) t
        (fun _ y => (0 : TangentSpace I y)) S.scalar t x := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M)
    (n := (∞ : WithTop ℕ∞)) (by decide)
  have hderiv := ((scalar_curvature_evolution (I := I) S hS
    (⟨t, hregular⟩ : D.RegularTime) x).mono hslab).derivWithin
      ((uniqueDiffOn_Icc ht) t ⟨ht.le, le_rfl⟩)
  have htrace := scalar_trace_norm_bound S t x
  unfold parabolicOperatorWithDrift heatOperatorWithDrift
  rw [hderiv]
  have hzero : driftTerm (I := I) (flowG (I := I) S) t
      (fun y => (0 : TangentSpace I y)) (S.scalar t) x = 0 := by
    simp [driftTerm]
  rw [hzero]
  have hscaled := mul_le_mul_of_nonneg_left htrace (show (0 : ℝ) ≤ 2 by norm_num)
  change _ ≤ laplacianAt (I := I) (flowG (I := I) S) t (S.scalar t) x +
    2 * normSq0S (I := I) (S.base.metric t) x 2 (S.ricci t x) -
    (laplacianAt (I := I) (flowG (I := I) S) t (S.scalar t) x + 0)
  rw [show (2 : ℝ) / (Module.finrank ℝ E : ℝ) =
    2 * (1 / (Module.finrank ℝ E : ℝ)) by ring]
  nlinarith only [hscaled]


private theorem scalar_curvature_lower_bound_of_compactly_supported_cutoff
    [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {T δ ε : ℝ} (hT : 0 ≤ T) (herror : 0 ≤ δ + 2 * ε)
    (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioc 0 T ⊆ D.regular)
    (χ : ℝ → M → ℝ) (K : Set M) (hK : IsCompact K)
    (hχ : ∀ t ∈ Icc 0 T, ∀ x, χ t x ∈ Icc 0 1)
    (hsupport : ∀ t ∈ Icc 0 T, ∀ x ∉ K, χ t x = 0)
    (hcont : ContinuousOn (fun p : ℝ × M => χ p.1 p.2) (Icc 0 T ×ˢ K))
    (hcut : ∀ t ∈ Ioc 0 T, ∀ x, 0 < χ t x → S.scalar t x < 0 →
      ∃ φ : ℝ → M → ℝ,
        φ t x = χ t x ∧
        (∀ᶠ p in 𝓝[Icc 0 t ×ˢ (Set.univ : Set M)] (t, x), φ p.1 p.2 ≤ χ p.1 p.2) ∧
        DifferentiableWithinAt ℝ (fun s => φ s x) (Icc 0 t) t ∧
        (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y) ∧
        MDiffAt (T% fun y => gradientFun (I := I) (S.base.metric t) (φ t) y) x ∧
        parabolicOperatorWithDrift (I := I) (flowG (I := I) S) t
          (fun _ y => (0 : TangentSpace I y)) φ t x ≤ δ ∧
        (S.base.metric t).inner x (gradientFun (I := I) (S.base.metric t) (φ t) x)
          (gradientFun (I := I) (S.base.metric t) (φ t) x) ≤ ε * φ t x) :
    ∀ t ∈ Icc 0 T, ∀ x,
      -((Module.finrank ℝ E : ℝ) / 2) * (1 + T * (δ + 2 * ε)) ≤
        t * (χ t x * S.scalar t x) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M)
    (n := (∞ : WithTop ℕ∞)) (by decide)
  have hn : 0 < (Module.finrank ℝ E : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hureg := scalarRegularityOfSolution (I := I) S hS
  have hucont := hureg.scalar_continuousOn.mono (Set.prod_mono hslab Set.Subset.rfl)
  have hcontprod : ContinuousOn
      (fun p : ℝ × M => p.1 * (χ p.1 p.2 * S.scalar p.1 p.2)) (Icc 0 T ×ˢ K) :=
    continuous_fst.continuousOn.mul (hcont.mul
      (hucont.mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ K))))
  have hsmall : ∀ t ∈ Icc 0 T, Icc 0 t ⊆ D.carrier := by
    intro t ht s hs
    exact hslab ⟨hs.1, hs.2.trans ht.2⟩
  have hbound := cutoff_quadratic_lower_bound_on_compact_support
    (flowG (I := I) S) (fun _ y => (0 : TangentSpace I y)) hT (div_pos two_pos hn)
    herror χ S.scalar K hK hχ hsupport hcontprod hucont
    (fun t ht x => hureg.scalar_time_within (K := Icc 0 t) (show t ∈ Icc 0 t from ⟨ht.1.le, le_rfl⟩) (hsmall t (show t ∈ Icc 0 T from ⟨ht.1.le, ht.2⟩)) x)
    (fun t ht x => hureg.scalar_space t (hslab ⟨ht.1.le, ht.2⟩) x)
    (fun t ht x => hureg.scalar_grad t (hslab ⟨ht.1.le, ht.2⟩) x)
    (fun t ht x => scalar_parabolic_inequality_of_isSolution S hS ht.1
      (hregular ht) (hsmall t ⟨ht.1.le, ht.2⟩) x) hcut
  intro t ht x
  have hcoef : -(1 + T * (δ + 2 * ε)) / (2 / (Module.finrank ℝ E : ℝ)) =
      -((Module.finrank ℝ E : ℝ) / 2) * (1 + T * (δ + 2 * ε)) := by
    field_simp
  rw [← hcoef]
  exact hbound t ht x

end DifferentialGeometry.PDE.RicciFlow

end

noncomputable section

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

private theorem scalar_curvature_distance_cutoff_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {T R K C a : ℝ} (hT : 0 ≤ T)
    (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioc 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.base.metric t))
    (O : M) (hR : 0 < R) (hK : 0 ≤ K)
    (hRic : ∀ t ∈ Ioc 0 T, ∀ y : M,
      riemannianEDistOf (I := I) (S.base.metric t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (I := I) (S.base.metric t) y v v ≤
        K * (S.base.metric t).inner y v v)
    (ha : 0 < a) (haR : a * R < 1) (hC : 0 ≤ C)
    (hprofile : ∀ s : ℝ, (deriv Analysis.CutoffProfile.value s) ^ 2 ≤ C * Analysis.CutoffProfile.value s) :
    -((Module.finrank ℝ E : ℝ) / 2) *
      (1 + T * (Analysis.CutoffProfile.derivBound *
        (a * (2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R +
          K * R) + a ^ 2) + 2 * (C * a ^ 2))) ≤ T * S.scalar T O := by
  let χ : ℝ → M → ℝ := fun s y => Analysis.CutoffProfile.evalue
    (ENNReal.ofReal a * riemannianEDistOf (I := I) (S.base.metric s) O y)
  let δ := Analysis.CutoffProfile.derivBound *
    (a * (2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R +
      K * R) + a ^ 2)
  let ε := C * a ^ 2
  have hn : (1 : ℝ) ≤ Module.finrank ℝ E := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  have hδ : 0 ≤ δ := by
    apply mul_nonneg Analysis.CutoffProfile.derivBound_nonneg
    apply add_nonneg _ (sq_nonneg a)
    exact mul_nonneg ha.le (add_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hn))
        (sq_nonneg _)) hR.le) (mul_nonneg hK hR.le))
  have hε : 0 ≤ ε := mul_nonneg hC (sq_nonneg a)
  obtain ⟨L, hL, hsupport⟩ := exists_compact_distance_cutoff_support S.base.metric
    hS.smoothMetric.metricTensor_cont isCompact_Icc hslab hcomplete O ha
  have hcont := continuousOn_distance_cutoff S.base.metric ordConnected_Icc
    (hS.smoothMetric.metricTensor_cont.mono hslab) hcomplete O a
  have hbound := scalar_curvature_lower_bound_of_compactly_supported_cutoff S hS hT
    (show 0 ≤ δ + 2 * ε from add_nonneg hδ (mul_nonneg (by norm_num) hε))
    hslab hregular χ L hL (fun s hs y => Analysis.CutoffProfile.evalue_mem_Icc _)
    hsupport (hcont.mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ L)))
    (fun s hs y _ _ => distance_cutoff_lower_support_with_gradient_ratio S hS (hregular hs)
      hs.1 (hcomplete s ⟨hs.1.le, hs.2⟩) O hR hK (hRic s hs) ha.le haR hprofile y)
  have hself : χ T O = 1 := by
    simp only [χ, riemannianEDistOf_self, mul_zero]
    exact Analysis.CutoffProfile.evalue_one_of_le (by norm_num)
  simpa only [hself, one_mul, δ, ε] using hbound T ⟨hT, le_rfl⟩ O


private theorem scalar_curvature_lower_bound_of_local_ricci_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {T R K : ℝ} (hT : 0 ≤ T)
    (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioc 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.base.metric t))
    (O : M) (hR : 0 < R) (hK : 0 ≤ K)
    (hRic : ∀ t ∈ Ioc 0 T, ∀ y : M,
      riemannianEDistOf (I := I) (S.base.metric t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (I := I) (S.base.metric t) y v v ≤
        K * (S.base.metric t).inner y v v) :
    -((Module.finrank ℝ E : ℝ) / 2) ≤ T * S.scalar T O := by
  obtain ⟨C, hC, hprofile⟩ := Analysis.CutoffProfile.exists_deriv_sq
  let F : ℝ → ℝ := fun a => -((Module.finrank ℝ E : ℝ) / 2) *
    (1 + T * (Analysis.CutoffProfile.derivBound *
      (a * (2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R +
        K * R) + a ^ 2) + 2 * (C * a ^ 2)))
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a * R < 1 := by
    have hmul : ∀ᶠ a : ℝ in 𝓝 0, a * R < 1 :=
      (continuousAt_id.mul continuousAt_const).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) * R < 1))
    filter_upwards [self_mem_nhdsWithin, hmul.filter_mono nhdsWithin_le_nhds] with a ha hamul
    exact ⟨ha, hamul⟩
  have hbound : ∀ᶠ a : ℝ in 𝓝[>] 0, F a ≤ T * S.scalar T O := by
    filter_upwards [hsmall] with a ha
    exact scalar_curvature_distance_cutoff_bound S hS hT hslab hregular hcomplete
      O hR hK hRic ha.1 ha.2 hC hprofile
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 (-((Module.finrank ℝ E : ℝ) / 2))) := by
    simpa only [F, zero_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, mul_zero,
      mul_one] using (hF.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  exact le_of_tendsto hlim hbound


omit [NeZero (Module.finrank ℝ E)] in
private theorem scalar_curvature_lower_bound_of_regular_endpoint
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {T : ℝ} (hT : 0 ≤ T)
    (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioc 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.base.metric t))
    (x : M) :
    -((Module.finrank ℝ E : ℝ) / 2) ≤ T * S.scalar T x := by
  by_cases hn : Module.finrank ℝ E = 0
  · have hscalar : S.scalar T x = 0 := metricScalarAt_eq_zero_of_finrank_eq_zero
      (I := I) (S.base.metric T) hn x
    simp only [hn, Nat.cast_zero, zero_div, neg_zero, hscalar, mul_zero, le_refl]
  · let _ : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    obtain ⟨K, hK, hRic⟩ := exists_ricci_bound_on_distance_ball_on_compact S hS
      isCompact_Icc hslab hcomplete x 1
    exact scalar_curvature_lower_bound_of_local_ricci_bound S hS hT hslab hregular hcomplete
      x (show (0 : ℝ) < 1 by norm_num) hK
      (fun t ht y hy v => (le_abs_self _).trans (hRic t ⟨ht.1.le, ht.2⟩ y hy.le v))


private theorem scalar_product_bound_at_right_endpoint
    {M : Type*} [TopologicalSpace M] (u : ℝ → M → ℝ)
    {J : Set ℝ}
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (J ×ˢ (univ : Set M)))
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ J) (x : M) (c : ℝ)
    (hbound : ∀ t ∈ Ioo 0 T, c ≤ t * u t x) :
    c ≤ T * u T x := by
  have hmap : Continuous (fun t : ℝ => (t, x)) :=
    continuous_id.prodMk continuous_const
  have hcont : ContinuousOn (fun t : ℝ => u t x) (Icc 0 T) :=
    hu.comp hmap.continuousOn (fun t ht => ⟨hslab ht, Set.mem_univ x⟩)
  have hclosure : closure (Ioo 0 T) = Icc 0 T := closure_Ioo hT.ne
  have hprod : ContinuousOn (fun t : ℝ => t * u t x) (closure (Ioo 0 T)) := by
    rw [hclosure]
    exact continuousOn_id.mul hcont
  have hmem : T ∈ closure (Ioo 0 T) := by
    rw [hclosure]
    exact ⟨hT.le, le_rfl⟩
  exact le_on_closure hbound continuousOn_const hprod hmem

omit [NeZero (Module.finrank ℝ E)] in
theorem scalar_curvature_lower_bound_of_complete
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {T : ℝ} (hT : 0 ≤ T)
    (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioo 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.base.metric t))
    (x : M) :
    -((Module.finrank ℝ E : ℝ) / 2) ≤ T * S.scalar T x := by
  by_cases hzero : T = 0
  · rw [hzero, zero_mul]
    exact neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) (by norm_num))
  have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hzero)
  have hbound : ∀ t ∈ Ioo 0 T,
      -((Module.finrank ℝ E : ℝ) / 2) ≤ t * S.scalar t x := by
    intro t ht
    exact scalar_curvature_lower_bound_of_regular_endpoint (I := I) S hS ht.1.le
      (fun s hs => hslab ⟨hs.1, hs.2.trans ht.2.le⟩)
      (fun s hs => hregular ⟨hs.1, hs.2.trans_lt ht.2⟩)
      (fun s hs => hcomplete s ⟨hs.1, hs.2.trans ht.2.le⟩) x
  exact scalar_product_bound_at_right_endpoint S.scalar hS.scalarCont hTpos hslab x _ hbound


omit [NeZero (Module.finrank ℝ E)] in
theorem scalar_curvature_lower_bound_on_interval_of_complete
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {a b : ℝ} (hab : a ≤ b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (S.base.metric t))
    (x : M) :
    -((Module.finrank ℝ E : ℝ) / 2) ≤ (b - a) * S.scalar b x := by
  have hslab' : Icc 0 (b - a) ⊆ (D.timeShift a).carrier := by
    intro t ht
    apply hslab
    constructor <;> linarith [ht.1, ht.2]
  have hreg' : Ioo 0 (b - a) ⊆ (D.timeShift a).regular := by
    intro t ht
    apply hregular
    constructor <;> linarith [ht.1, ht.2]
  have hcomplete' : ∀ t ∈ Icc 0 (b - a),
      RiemannianMetricComplete (I := I) ((S.timeShift a).base.metric t) := by
    intro t ht
    apply hcomplete
    constructor <;> linarith [ht.1, ht.2]
  simpa only [SolutionOn.timeShift_scalar, sub_add_cancel] using
    scalar_curvature_lower_bound_of_complete (S.timeShift a) (isSolutionOn_timeShift hS a)
      (sub_nonneg.mpr hab) hslab' hreg' hcomplete' x

omit [NeZero (Module.finrank ℝ E)] in
theorem scalar_curvature_ge_neg_dim_div_two_time_of_complete
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {a b : ℝ} (hab : a < b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (S.base.metric t))
    (x : M) :
    -(Module.finrank ℝ E : ℝ) / (2 * (b - a)) ≤ S.scalar b x := by
  have h := scalar_curvature_lower_bound_on_interval_of_complete S hS hab.le hslab hregular hcomplete x
  apply (div_le_iff₀ (mul_pos two_pos (sub_pos.mpr hab))).2
  linarith only [h]

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/ScalarLowerBound.lean ======
