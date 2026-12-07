-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/HamiltonIvey.lean, DifferentialGeometry/Analysis/Spectral/CurvatureOperatorSpectrum.lean, DifferentialGeometry/Geometry/Curvature/CurvatureOperator/MetricConjugation.lean, DifferentialGeometry/Geometry/Curvature/DimensionThree/ExteriorTrace.lean, DifferentialGeometry/Geometry/Curvature/DimensionThree/ExteriorTracePullback.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/Complete.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.FirstContact
import Submission.DG.Geometry.Curvature.DimensionThree.HamiltonIvey.Region
import Submission.DG.Analysis.Parabolic.CurvatureOperatorLocalized
import Submission.DG.Geometry.Curvature.DimensionThree.ExteriorSpectrum
import Submission.DG.Analysis.InnerProductSpace.SpectralBounds
import Submission.DG.Geometry.Metric.BundlePullback
import Submission.DG.Geometry.Curvature.Algebraic.TensorMetric
import Submission.DG.Geometry.Curvature.DimensionThree.ExteriorReaction
import Submission.DG.Geometry.Curvature.DimensionThree.RicciReaction
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.Continuity
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Restriction
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureOperatorSectionEvolution
import Submission.DG.Geometry.Metric.BundleMultilinear
import Submission.DG.Geometry.Connection.ModelNorm
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.ScalarLowerBound
import Submission.DG.Bundle.ContinuousLinearMapSection.Basic
import Submission.DG.Analysis.Spectral.BundleLowerKyFan

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/HamiltonIvey.lean ======
section


noncomputable section
open Bundle CovariantDerivative Filter Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

theorem cutoff_hamilton_ivey_inequality_of_compact_support
    [BoundarylessManifold I M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞] (hcov : ∀ t, (cov t).IsMetricCompatible)
    {T : ℝ}
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    (X : ℝ → (y : M) → TangentSpace I y)
    (hGconn : ∀ t ∈ Ioc 0 T, G.connection t = LeviCivita (I := I) (G.metric t))
    (hdim : ∀ x, Module.finrank ℝ (V x) = 3)
    (hPDE : ∀ t ∈ Ioc 0 T, ∀ x,
      letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
      HasDerivWithinAt (fun s => A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t) (fun y => A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V (cov t) (cov t)
            (fun y => A t y) x (X t x) +
          (curvatureOperatorReactionEndomorphism3 (A t x).toLinearMap).toContinuousLinearMap)
        (Icc 0 t) t)
    (hA : ∀ t ∈ Icc 0 T, ∀ x, (A t x).toLinearMap.IsSymmetric)
    (χ : ℝ → M → ℝ) {K : Set M} (hK : IsCompact K)
    (hχ : ContinuousOn (fun p : ℝ × M => χ p.1 p.2) (Icc 0 T ×ˢ K))
    (hr : ContinuousOn (fun p : ℝ × M => LinearMap.trace ℝ (V p.2) (A p.1 p.2).toLinearMap)
      (Icc 0 T ×ˢ K))
    (hQ : ContinuousOn (fun p : ℝ × M =>
      max (-(⨅ w : {w : V p.2 // w ≠ 0}, (A p.1 p.2).rayleighQuotient w)) 0)
      (Icc 0 T ×ˢ K))
    (hχrange : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ χ t x ∧ χ t x ≤ 1)
    (hχsupport : ∀ t ∈ Icc 0 T, ∀ x, x ∉ K → χ t x = 0)
    (hscalar : ∀ t ∈ Ioc 0 T, ∀ x,
      -3 ≤ t * LinearMap.trace ℝ (V x) (A t x).toLinearMap)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (herror : T * (δ + 2 * ε) < 1)
    (hcutoff : ∀ t ∈ Ioc 0 T, ∀ x, 0 < χ t x → ∃ φ : ℝ → M → ℝ,
      (∀ᶠ p in 𝓝[Icc 0 t ×ˢ (Set.univ : Set M)] (t, x), φ p.1 p.2 ≤ χ p.1 p.2) ∧
      φ t x = χ t x ∧
      DifferentiableWithinAt ℝ (fun s => φ s x) (Icc 0 t) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y) ∧
      MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (φ t) y) x ∧
      parabolicOperatorWithDrift (I := I) G t X φ t x ≤ δ ∧
      (G.metric t).inner x (gradientAt (I := I) G t (φ t) x)
        (gradientAt (I := I) G t (φ t) x) ≤ ε * φ t x) :
    ∀ t ∈ Icc 0 T, ∀ x,
      (t * χ t x * max (-(⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w)) 0) *
        (Real.log (t * χ t x * max (-(⨅ w : {w : V x // w ≠ 0},
          (A t x).rayleighQuotient w)) 0) - 3) ≤
      t * χ t x * LinearMap.trace ℝ (V x) (A t x).toLinearMap := by
  let r : ℝ → M → ℝ := fun s y => LinearMap.trace ℝ (V y) (A s y).toLinearMap
  let Q : ℝ → M → ℝ := fun s y => max (-(⨅ w : {w : V y // w ≠ 0},
    (A s y).rayleighQuotient w)) 0
  let z : ℝ → M → ℝ := fun s y => s * χ s y * Q s y
  have hznonneg (s : ℝ) (hs : s ∈ Icc 0 T) (y : M) : 0 ≤ z s y :=
    mul_nonneg (mul_nonneg hs.1 (hχrange s hs y).1) (le_max_right _ _)
  have heigen (s : ℝ) (y : M) : -3 * Q s y ≤ r s y := by
    let : FiniteDimensional ℝ (V y) := VectorBundle.finiteDimensional ℝ F V y
    have h := (A s y).finrank_mul_iInf_rayleighQuotient_le_re_trace
    rw [hdim y] at h
    simp only [Nat.cast_ofNat, RCLike.re_to_real] at h
    dsimp only [Q, r]
    nlinarith [le_max_left (-(⨅ w : {w : V y // w ≠ 0}, (A s y).rayleighQuotient w)) 0]
  have hscaled (s : ℝ) (hs : s ∈ Icc 0 T) (y : M) : -3 * z s y ≤ s * χ s y * r s y := by
    have h := mul_le_mul_of_nonneg_left (heigen s y) (mul_nonneg hs.1 (hχrange s hs y).1)
    dsimp only [z]
    nlinarith
  have hscalarscaled (s : ℝ) (hs : s ∈ Ioc 0 T) (y : M) : -3 ≤ s * χ s y * r s y := by
    have h := mul_le_mul_of_nonneg_left (hscalar s hs y) (hχrange s ⟨hs.1.le, hs.2⟩ y).1
    have hχone := (hχrange s ⟨hs.1.le, hs.2⟩ y).2
    dsimp only [r] at *
    nlinarith
  have hzcontinuous : ContinuousOn (fun p : ℝ × M => z p.1 p.2) (Icc 0 T ×ˢ K) :=
    (continuous_fst.continuousOn.mul hχ).mul hQ
  have hperturb (η : ℝ) (hη : 0 < η) : ∀ s ∈ Icc 0 T, ∀ y,
      z s y * (Real.log (z s y) - 3 - η) ≤ s * χ s y * r s y := by
    let f : ℝ → M → ℝ := fun s y => s * χ s y * r s y -
      z s y * (Real.log (z s y) - 3 - η)
    have hfcontinuous : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (Icc 0 T ×ˢ K) := by
      have hlog : ContinuousOn (fun p : ℝ × M => z p.1 p.2 * Real.log (z p.1 p.2))
          (Icc 0 T ×ˢ K) := Real.continuous_mul_log.comp_continuousOn hzcontinuous
      have hfun : (fun p : ℝ × M => f p.1 p.2) =
          fun p => p.1 * χ p.1 p.2 * r p.1 p.2 -
            (z p.1 p.2 * Real.log (z p.1 p.2) - (3 + η) * z p.1 p.2) := by
        funext p
        dsimp only [f]
        ring
      rw [hfun]
      exact ((continuous_fst.continuousOn.mul hχ).mul hr).sub
        (hlog.sub (continuousOn_const.mul hzcontinuous))
    by_contra! hfail
    have hfail' : ∃ s ∈ Icc 0 T, ∃ y ∈ K, f s y < 0 := by
      obtain ⟨s, hs, y, hy⟩ := hfail
      refine ⟨s, hs, y, ?_, ?_⟩
      · by_contra hout
        have hz0 : z s y = 0 := by dsimp only [z]; rw [hχsupport s hs y hout]; ring
        rw [hz0, hχsupport s hs y hout] at hy
        simp at hy
      · dsimp only [f]
        linarith
    obtain ⟨s, hs, y, hy, hz1, hfzero, hnonneg⟩ := exists_first_zero_on_compact_superlevel
      (f := f) (z := z) 1 hK hfcontinuous hzcontinuous
      (by intro y hy; simp [z])
      (by intro s hs y hy; simp [f, z, hχsupport s hs y hy])
      (by
        intro s hs y hy hz1
        exact hamilton_ivey_perturbed_defect_nonneg_of_le_one
          (hznonneg s hs y) hz1 hη.le (hscaled s hs y))
      (by intro s hs y hy hz1; dsimp only [f]; rw [hz1]; have he := hscaled s hs y; rw [hz1] at he; simp only [Real.log_one] at *; nlinarith)
      hfail'
    have hsmem : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
    have hχpos : 0 < χ s y := by
      by_contra! hn
      have hz0 : z s y = 0 := by dsimp only [z]; rw [le_antisymm hn (hχrange s hsmem y).1]; ring
      rw [hz0] at hz1
      norm_num at hz1
    have hQpos : 0 < Q s y := by
      by_contra! hn
      have hz0 : z s y = 0 := by dsimp only [z]; rw [le_antisymm hn (le_max_right _ _)]; ring
      rw [hz0] at hz1
      norm_num at hz1
    have hneg : (⨅ w : {w : V y // w ≠ 0}, (A s y).rayleighQuotient w) < 0 := by
      by_contra! hn
      have heq : Q s y = 0 := max_eq_right (neg_nonpos.mpr hn)
      rw [heq] at hQpos
      exact (lt_irrefl _ hQpos).elim
    have hQeq : Q s y = -(⨅ w : {w : V y // w ≠ 0}, (A s y).rayleighQuotient w) :=
      max_eq_left (neg_nonneg.mpr hneg.le)
    have hcontact : s * χ s y * r s y = z s y * (Real.log (z s y) - 3 - η) := by
      dsimp only [f] at hfzero
      linarith
    have hslopeCore := hamilton_ivey_perturbed_boundary_slope_pos
      (lt_trans zero_lt_one hz1) hη (hscaled s hsmem y) (hscalarscaled s hs y) hcontact
    obtain ⟨φ, hφχ, hφeq, hφtime, hφspace, hφgrad, hφpar, hφsq⟩ := hcutoff s hs y hχpos
    let c : ℝ → ℝ := fun q => Real.log q - 3 - η
    let θ : ℝ → M → ℝ := fun q w => χ q w * r q w -
      (χ q w * Q q w) * (Real.log (χ q w * Q q w) + c q)
    have hlink (q : ℝ) (hq : 0 < q) (w : M) : f q w = q * θ q w := by
      by_cases hQzero : χ q w * Q q w = 0
      · dsimp only [f, θ, z, c]
        rw [show q * χ q w * Q q w = q * (χ q w * Q q w) by ring, hQzero]
        ring
      · have hzq : z q w = q * (χ q w * Q q w) := by dsimp only [z]; ring
        dsimp only [f, θ, c]
        rw [hzq, Real.log_mul hq.ne' hQzero]
        ring
    have hθzero : θ s y = 0 := by
      have h := hlink s hs.1 y
      rw [hfzero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hs.1.ne'
    have hθtime : IsLocalMinOn (fun q => θ q y) (Icc 0 s) s := by
      have hpos : ∀ᶠ q in 𝓝[Icc 0 s] s, 0 < q :=
        (eventually_gt_nhds hs.1).filter_mono inf_le_left
      filter_upwards [self_mem_nhdsWithin, hpos] with q hq hqpos
      rw [hθzero]
      have h := hnonneg q hq y
      rw [hlink q hqpos y] at h
      exact nonneg_of_mul_nonneg_right h hqpos
    have hθspace : IsLocalMin (θ s) y := by
      filter_upwards [] with w
      rw [hθzero]
      have h := hnonneg s ⟨hs.1.le, le_rfl⟩ w
      rw [hlink s hs.1 w] at h
      exact nonneg_of_mul_nonneg_right h hs.1
    have hlogsplit : Real.log (z s y) = Real.log s + Real.log (χ s y * Q s y) := by
      rw [show z s y = s * (χ s y * Q s y) by dsimp only [z]; ring,
        Real.log_mul hs.1.ne' (mul_pos hχpos hQpos).ne']
    have hslope : 0 < Real.log (χ s y * (-(⨅ w : {w : V y // w ≠ 0},
        (A s y).rayleighQuotient w))) + c s + 1 := by
      rw [← hQeq]
      dsimp only [c]
      linarith [hslopeCore.2]
    have hbd : r s y = (-(⨅ w : {w : V y // w ≠ 0}, (A s y).rayleighQuotient w)) *
        (Real.log (χ s y * (-(⨅ w : {w : V y // w ≠ 0},
          (A s y).rayleighQuotient w))) + c s) := by
      rw [← hQeq]
      dsimp only [θ] at hθzero
      have h : χ s y * (r s y - Q s y * (Real.log (χ s y * Q s y) + c s)) = 0 := by
        nlinarith only [hθzero]
      have heq := (mul_eq_zero.mp h).resolve_left hχpos.ne'
      linarith
    have hd : HasDerivAt c s⁻¹ s := ((Real.hasDerivAt_log hs.1.ne').sub_const 3).sub_const η
    have hbound := cutoff_hamilton_ivey_bound_at_time_and_space_min G (cov s) (hcov s) hs.1
      A y X (hGconn s hs) (hdim y) (hPDE s hs y) (hA s hsmem y) hneg χ φ c hφχ hφeq hχpos
      hφtime hφspace hφgrad hd.differentiableAt.differentiableWithinAt hslope hbd
      hθtime hθspace hφpar hφsq
    rw [hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hs.1).uniqueDiffWithinAt ⟨hs.1.le, le_rfl⟩),
      hφeq, ← hQeq] at hbound
    have hscaledbound := mul_le_mul_of_nonneg_left hbound hs.1.le
    have hcancel : s * (χ s y * s⁻¹) = χ s y := by field_simp [hs.1.ne']
    have htimebound := mul_le_mul_of_nonneg_right hs.2 (show 0 ≤ δ + 2 * ε by positivity)
    have hzbound : z s y < 2 := by
      dsimp only [z]
      nlinarith [hscaledbound, htimebound, (hχrange s hsmem y).2, herror]
    linarith [hslopeCore.1]
  intro s hs y
  change z s y * (Real.log (z s y) - 3) ≤ s * χ s y * r s y
  by_contra! hfail
  have hzpos : 0 < z s y := by
    by_contra! hn
    have hz0 : z s y = 0 := le_antisymm hn (hznonneg s hs y)
    have hlow := hscaled s hs y
    rw [hz0] at hlow hfail
    simp only [mul_zero, zero_mul] at hlow hfail
    linarith
  let η := (z s y * (Real.log (z s y) - 3) - s * χ s y * r s y) / (2 * z s y)
  have hη : 0 < η := div_pos (sub_pos.mpr hfail) (mul_pos (by norm_num) hzpos)
  have hpert := hperturb η hη s hs y
  have hηeq : η * (2 * z s y) = z s y * (Real.log (z s y) - 3) - s * χ s y * r s y := by
    exact div_mul_cancel₀ _ (mul_pos (by norm_num) hzpos).ne'
  nlinarith [hpert, hηeq]


theorem hamilton_ivey_inequality_of_compactly_supported_cutoff
    [BoundarylessManifold I M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞] (hcov : ∀ t, (cov t).IsMetricCompatible)
    {T : ℝ}
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    (X : ℝ → (y : M) → TangentSpace I y)
    (hGconn : ∀ t ∈ Ioc 0 T, G.connection t = LeviCivita (I := I) (G.metric t))
    (hdim : ∀ x, Module.finrank ℝ (V x) = 3)
    (hPDE : ∀ t ∈ Ioc 0 T, ∀ x,
      letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
      HasDerivWithinAt (fun s => A s x)
        (rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t) (fun y => A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen I M F V F V (cov t) (cov t)
            (fun y => A t y) x (X t x) +
          (curvatureOperatorReactionEndomorphism3 (A t x).toLinearMap).toContinuousLinearMap)
        (Icc 0 t) t)
    (hA : ∀ t ∈ Icc 0 T, ∀ x, (A t x).toLinearMap.IsSymmetric)
    (χ : ℝ → M → ℝ) {K : Set M} (hK : IsCompact K)
    (hχ : ContinuousOn (fun p : ℝ × M => χ p.1 p.2) (Icc 0 T ×ˢ K))
    (hr : ContinuousOn (fun p : ℝ × M => LinearMap.trace ℝ (V p.2) (A p.1 p.2).toLinearMap)
      (Icc 0 T ×ˢ K))
    (hQ : ContinuousOn (fun p : ℝ × M =>
      max (-(⨅ w : {w : V p.2 // w ≠ 0}, (A p.1 p.2).rayleighQuotient w)) 0)
      (Icc 0 T ×ˢ K))
    (hχrange : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ χ t x ∧ χ t x ≤ 1)
    (hχsupport : ∀ t ∈ Icc 0 T, ∀ x, x ∉ K → χ t x = 0)
    (hscalar : ∀ t ∈ Ioc 0 T, ∀ x,
      -3 ≤ t * LinearMap.trace ℝ (V x) (A t x).toLinearMap)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (herror : T * (δ + 2 * ε) < 1)
    (hcutoff : ∀ t ∈ Ioc 0 T, ∀ x, 0 < χ t x → ∃ φ : ℝ → M → ℝ,
      (∀ᶠ p in 𝓝[Icc 0 t ×ˢ (Set.univ : Set M)] (t, x), φ p.1 p.2 ≤ χ p.1 p.2) ∧
      φ t x = χ t x ∧
      DifferentiableWithinAt ℝ (fun s => φ s x) (Icc 0 t) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y) ∧
      MDiffAt (T% fun y => gradientFun (I := I) (G.metric t) (φ t) y) x ∧
      parabolicOperatorWithDrift (I := I) G t X φ t x ≤ δ ∧
      (G.metric t).inner x (gradientAt (I := I) G t (φ t) x)
        (gradientAt (I := I) G t (φ t) x) ≤ ε * φ t x)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : M) (hχone : χ t x = 1)
    (hneg : (⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w) < 0) :
    (-(⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w)) *
        (Real.log (t * (-(⨅ w : {w : V x // w ≠ 0},
          (A t x).rayleighQuotient w))) - 3) ≤
      LinearMap.trace ℝ (V x) (A t x).toLinearMap := by
  have h := cutoff_hamilton_ivey_inequality_of_compact_support G cov hcov A X hGconn hdim
    hPDE hA χ hK hχ hr hQ hχrange hχsupport hscalar hδ hε herror hcutoff
    t ⟨ht.1.le, ht.2⟩ x
  rw [hχone, mul_one, max_eq_left (neg_nonneg.mpr hneg.le)] at h
  have hscaled : t * ((-(⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w)) *
      (Real.log (t * (-(⨅ w : {w : V x // w ≠ 0}, (A t x).rayleighQuotient w))) - 3)) ≤
      t * LinearMap.trace ℝ (V x) (A t x).toLinearMap := by
    simpa only [mul_assoc] using h
  exact (mul_le_mul_iff_right₀ ht.1).mp hscaled

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/HamiltonIvey.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/CurvatureOperatorSpectrum.lean ======
section


set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Geometry.Curvature.DimensionThree
open Bundle
open scoped Manifold ContDiff RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]

theorem traceNormalizedCurvatureEndomorphism_metric_pullback_iInf_rayleighQuotient
    (g : SmoothRiemannianMetric I M) (h : RiemannianMetric V)
    (ι : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι : ∀ x v w, g.inner x (ι x v) (ι x w) = h.inner x v w) (x : M)
    (hdim : Module.finrank ℝ (V x) = 3)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    let T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ := (A : Tensor04At (I := I) (M := M) x)
    let hT : IsAlgCurvForm (fun a b c d => T ![a, b, c, d]) := by
      have heq : tensor04StandardAt (A : Tensor04At (I := I) (M := M) x) =
          fun a b c d => T ![a, b, c, d] := by
        funext a b c d
        unfold tensor04StandardAt
        congr 1
        ext k
        fin_cases k <;> rfl
      rw [← heq]
      exact mem_algebraicCurvatureTensorSubmodule.mp A.property
    letI : FiniteDimensional ℝ (V x) := (ι x).symm.toLinearEquiv.finiteDimensional
    letI : RiemannianBundle V := ⟨h⟩
    letI sourceNorm : ∀ y, NormedAddCommGroup (V y) := fun y =>
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
    letI : ∀ y, SeminormedAddCommGroup (V y) := fun y => (sourceNorm y).toSeminormedAddCommGroup
    letI : ∀ y, InnerProductSpace ℝ (V y) := fun y => Bundle.instInnerProductSpaceReal y
    let Rbar := exteriorPower.traceNormalizedCurvatureEndomorphism
      (T.compContinuousLinearMap (fun _ => (ι x).toContinuousLinearMap))
      (hT.compContinuousLinearMap (ι x).toContinuousLinearMap)
    (⨅ v : {v : ⋀[ℝ]^2 (V x) // v ≠ 0}, Rbar.rayleighQuotient v) =
      2 * leastCurvatureOperatorEigenvalueAt (I := I) g x A := by
  intro T hT Rbar
  let _ : FiniteDimensional ℝ (V x) := (ι x).symm.toLinearEquiv.finiteDimensional
  let _ : RiemannianBundle V := ⟨h⟩
  let sourceNorm : ∀ y, NormedAddCommGroup (V y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let _ : ∀ y, SeminormedAddCommGroup (V y) := fun y => (sourceNorm y).toSeminormedAddCommGroup
  let _ : ∀ y, InnerProductSpace ℝ (V y) := fun y => Bundle.instInnerProductSpaceReal y
  let hRbar : Rbar.toLinearMap.IsSymmetric := exteriorPower.traceNormalizedCurvatureEndomorphism_isSymmetric
    (T.compContinuousLinearMap (fun _ => (ι x).toContinuousLinearMap))
    (hT.compContinuousLinearMap (ι x).toContinuousLinearMap)
  let hdbar : Module.finrank ℝ (⋀[ℝ]^2 (V x)) = 3 := by
    rw [exteriorPower.finrank_eq, hdim]
    norm_num
  rw [hRbar.iInf_rayleighQuotient_eq_eigenvalues_last (n := 2) hdbar]
  exact traceNormalizedCurvatureEndomorphism_metric_pullback_eigenvalues_last g h ι hι x hdim A

end DifferentialGeometry.Geometry.Curvature.DimensionThree
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/CurvatureOperatorSpectrum.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/CurvatureOperator/MetricConjugation.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle
open scoped Manifold ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]

theorem traceNormalizedCurvatureEndomorphism_metric_pullback_eq_conjugate
    (g : SmoothRiemannianMetric I M) (h : RiemannianMetric V)
    (ι : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι : ∀ x v w, g.inner x (ι x v) (ι x w) = h.inner x v w) (x : M) :
    let T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ := metricRm04At g x
    let hT : IsAlgCurvForm (fun a b c d => T ![a, b, c, d]) := by
      exact mem_algebraicCurvatureTensorSubmodule.mp
        (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
    let e := g.toRiemannianMetric.toLinearIsometryEquiv h id ι hι x
    letI : FiniteDimensional ℝ (V x) := (ι x).symm.toLinearEquiv.finiteDimensional
    letI : RiemannianBundle V := ⟨h⟩
    letI sourceNorm : ∀ y, NormedAddCommGroup (V y) := fun y =>
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
    letI : ∀ y, SeminormedAddCommGroup (V y) := fun y => (sourceNorm y).toSeminormedAddCommGroup
    letI : ∀ y, InnerProductSpace ℝ (V y) := fun y => Bundle.instInnerProductSpaceReal y
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI targetNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
    letI : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) :=
      fun y => (targetNorm y).toSeminormedAddCommGroup
    letI : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
      fun y => Bundle.instInnerProductSpaceReal y
    let F₂ := exteriorPower.mapLinearIsometryEquiv 2 e
    let Rg := exteriorPower.traceNormalizedCurvatureEndomorphism T hT
    let Rbar := exteriorPower.traceNormalizedCurvatureEndomorphism
      (T.compContinuousLinearMap (fun _ => (ι x).toContinuousLinearMap))
      (hT.compContinuousLinearMap (ι x).toContinuousLinearMap)
    e.toContinuousLinearEquiv = ι x ∧
      Rbar = F₂.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (Rg.comp F₂.toContinuousLinearEquiv.toContinuousLinearMap) ∧
      (∀ a b c d : V x,
        ⟪Rbar (exteriorPower.ιMulti ℝ 2 ![a, b]), exteriorPower.ιMulti ℝ 2 ![c, d]⟫ =
          2 * T ![ι x a, ι x b, ι x d, ι x c]) ∧
      IsSelfAdjoint Rbar := by
  intro T hT e F₂ Rg Rbar
  let _ : FiniteDimensional ℝ (V x) := (ι x).symm.toLinearEquiv.finiteDimensional
  let _ : RiemannianBundle V := ⟨h⟩
  let sourceNorm : ∀ y, NormedAddCommGroup (V y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let _ : ∀ y, SeminormedAddCommGroup (V y) := fun y => (sourceNorm y).toSeminormedAddCommGroup
  let _ : ∀ y, InnerProductSpace ℝ (V y) := fun y => Bundle.instInnerProductSpaceReal y
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let targetNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let _ : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) :=
    fun y => (targetNorm y).toSeminormedAddCommGroup
  let _ : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
    fun y => Bundle.instInnerProductSpaceReal y
  refine ⟨?_, ?_, ?_, ?_⟩
  · rfl
  · exact exteriorPower.traceNormalizedCurvatureEndomorphism_pullback_eq_conjugate e T hT
  · intro a b c d
    rw [exteriorPower.inner_traceNormalizedCurvatureEndomorphism_ιMulti]
    congr 1
  · exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (exteriorPower.traceNormalizedCurvatureEndomorphism_isSymmetric _ _)

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CurvatureOperator/MetricConjugation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/DimensionThree/ExteriorTrace.lean ======
section


noncomputable section

open Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem trace_traceNormalizedCurvatureEndomorphism_metricRm04At
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3) :
    let T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ := metricRm04At g x
    let hT : IsAlgCurvForm (fun a b c d => T ![a, b, c, d]) := by
      exact mem_algebraicCurvatureTensorSubmodule.mp
        (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI targetNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
    letI : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) :=
      fun y => (targetNorm y).toSeminormedAddCommGroup
    letI : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
      fun y => Bundle.instInnerProductSpaceReal y
    LinearMap.trace ℝ (⋀[ℝ]^2 (TangentSpace I x))
      (exteriorPower.traceNormalizedCurvatureEndomorphism T hT).toLinearMap =
      metricScalarAt g x := by
  intro T hT
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let targetNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let _ : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) :=
    fun y => (targetNorm y).toSeminormedAddCommGroup
  let _ : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
    fun y => Bundle.instInnerProductSpaceReal y
  let b := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdim)
  have horth : OrthonormalBasisAt g x b.toBasis := by
    intro i j
    exact b.inner_eq_ite i j
  rw [LinearMap.trace_eq_matrix_trace ℝ (curvatureBivectorBasis b).toBasis,
    traceNormalizedCurvatureEndomorphism_toMatrix]
  exact traceNormalizedMetricCurvatureOperatorMatrixAt_trace_eq_metricScalarAt g x b.toBasis horth

end DifferentialGeometry.Geometry.Curvature.DimensionThree
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DimensionThree/ExteriorTrace.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/DimensionThree/ExteriorTracePullback.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open Bundle
open scoped Manifold ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]

theorem trace_traceNormalizedCurvatureEndomorphism_metric_pullback
    (g : SmoothRiemannianMetric I M) (h : RiemannianMetric V)
    (ι : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι : ∀ x v w, g.inner x (ι x v) (ι x w) = h.inner x v w) (x : M)
    (hdim : Module.finrank ℝ (V x) = 3) :
    let T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ := metricRm04At g x
    let hT : IsAlgCurvForm (fun a b c d => T ![a, b, c, d]) := by
      exact mem_algebraicCurvatureTensorSubmodule.mp
        (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
    letI : FiniteDimensional ℝ (V x) := (ι x).symm.toLinearEquiv.finiteDimensional
    letI : RiemannianBundle V := ⟨h⟩
    letI sourceNorm : ∀ y, NormedAddCommGroup (V y) := fun y =>
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
    letI : ∀ y, SeminormedAddCommGroup (V y) := fun y => (sourceNorm y).toSeminormedAddCommGroup
    letI : ∀ y, InnerProductSpace ℝ (V y) := fun y => Bundle.instInnerProductSpaceReal y
    let Rbar := exteriorPower.traceNormalizedCurvatureEndomorphism
      (T.compContinuousLinearMap (fun _ => (ι x).toContinuousLinearMap))
      (hT.compContinuousLinearMap (ι x).toContinuousLinearMap)
    LinearMap.trace ℝ (⋀[ℝ]^2 (V x)) Rbar.toLinearMap = metricScalarAt g x := by
  intro T hT Rbar
  let _ : FiniteDimensional ℝ (V x) := (ι x).symm.toLinearEquiv.finiteDimensional
  let _ : RiemannianBundle V := ⟨h⟩
  let sourceNorm : ∀ y, NormedAddCommGroup (V y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let _ : ∀ y, SeminormedAddCommGroup (V y) := fun y => (sourceNorm y).toSeminormedAddCommGroup
  let _ : ∀ y, InnerProductSpace ℝ (V y) := fun y => Bundle.instInnerProductSpaceReal y
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let targetNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let _ : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) :=
    fun y => (targetNorm y).toSeminormedAddCommGroup
  let _ : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := fun y => Bundle.instInnerProductSpaceReal y
  let e := g.toRiemannianMetric.toLinearIsometryEquiv h id ι hι x
  have hconj := traceNormalizedCurvatureEndomorphism_metric_pullback_eq_conjugate
    (g := g) h ι hι x
  have hdimT : Module.finrank ℝ (TangentSpace I x) = 3 := by
    rw [← (ι x).toLinearEquiv.finrank_eq]
    exact hdim
  have htrace := trace_traceNormalizedCurvatureEndomorphism_metricRm04At g x hdimT
  let F₂ := exteriorPower.mapLinearIsometryEquiv 2 e
  let Rg := exteriorPower.traceNormalizedCurvatureEndomorphism T hT
  have heq : Rbar = F₂.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (Rg.comp F₂.toContinuousLinearEquiv.toContinuousLinearMap) := hconj.2.1
  rw [heq]
  change LinearMap.trace ℝ _ (F₂.symm.toLinearEquiv.conj Rg.toLinearMap) = _
  rw [LinearMap.trace_conj']
  exact htrace

theorem trace_curvatureOperatorReactionEndomorphism3_metric_pullback
    (g : SmoothRiemannianMetric I M) (h : RiemannianMetric V)
    (ι : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι : ∀ x v w, g.inner x (ι x v) (ι x w) = h.inner x v w) (x : M)
    (hdim : Module.finrank ℝ (V x) = 3) :
    let T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ := metricRm04At g x
    let hT : IsAlgCurvForm (fun a b c d => T ![a, b, c, d]) := by
      exact mem_algebraicCurvatureTensorSubmodule.mp
        (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
    letI : FiniteDimensional ℝ (V x) := (ι x).symm.toLinearEquiv.finiteDimensional
    letI : RiemannianBundle V := ⟨h⟩
    letI sourceNorm : ∀ y, NormedAddCommGroup (V y) := fun y =>
      Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
    letI : ∀ y, SeminormedAddCommGroup (V y) := fun y => (sourceNorm y).toSeminormedAddCommGroup
    letI : ∀ y, InnerProductSpace ℝ (V y) := fun y => Bundle.instInnerProductSpaceReal y
    let Rbar := exteriorPower.traceNormalizedCurvatureEndomorphism
      (T.compContinuousLinearMap (fun _ => (ι x).toContinuousLinearMap))
      (hT.compContinuousLinearMap (ι x).toContinuousLinearMap)
    LinearMap.trace ℝ (⋀[ℝ]^2 (V x))
      (curvatureOperatorReactionEndomorphism3 Rbar.toLinearMap) =
        2 * Tensor0SBundle.normSq0S g x 2 (metricRicciAt g x) := by
  intro T hT Rbar
  let _ : FiniteDimensional ℝ (V x) := (ι x).symm.toLinearEquiv.finiteDimensional
  let _ : RiemannianBundle V := ⟨h⟩
  let sourceNorm : ∀ y, NormedAddCommGroup (V y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let _ : ∀ y, SeminormedAddCommGroup (V y) := fun y => (sourceNorm y).toSeminormedAddCommGroup
  let _ : ∀ y, InnerProductSpace ℝ (V y) := fun y => Bundle.instInnerProductSpaceReal y
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let targetNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let _ : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) :=
    fun y => (targetNorm y).toSeminormedAddCommGroup
  let _ : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := fun y => Bundle.instInnerProductSpaceReal y
  let e := g.toRiemannianMetric.toLinearIsometryEquiv h id ι hι x
  have hconj := traceNormalizedCurvatureEndomorphism_metric_pullback_eq_conjugate
    (g := g) h ι hι x
  have hdimT : Module.finrank ℝ (TangentSpace I x) = 3 := by
    rw [← (ι x).toLinearEquiv.finrank_eq]
    exact hdim
  have htrace := trace_curvatureOperatorReactionEndomorphism3_metricRm04At g x hdimT
  let F₂ := exteriorPower.mapLinearIsometryEquiv 2 e
  let Rg := exteriorPower.traceNormalizedCurvatureEndomorphism T hT
  have heq : Rbar = F₂.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (Rg.comp F₂.toContinuousLinearEquiv.toContinuousLinearMap) := hconj.2.1
  rw [heq]
  change LinearMap.trace ℝ _ (curvatureOperatorReactionEndomorphism3
    (F₂.symm.toLinearEquiv.conj Rg.toLinearMap)) = _
  rw [curvatureOperatorReactionEndomorphism3_conj]
  rw [LinearMap.trace_conj']
  exact htrace

end DifferentialGeometry.Geometry.Curvature.DimensionThree
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DimensionThree/ExteriorTracePullback.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/Complete.lean ======
section


noncomputable section
open Bundle CovariantDerivative Filter Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow

section Endomorphism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

private theorem exists_pos_cutoff_scale (T R B L C : ℝ) :
    ∃ a : ℝ, 0 < a ∧ a * R < 1 ∧ T * (B * (a * L + a ^ 2) + 2 * (C * a ^ 2)) < 1 := by
  have hmul : ContinuousAt (fun a : ℝ => a * R) 0 := by fun_prop
  have herror : ContinuousAt (fun a : ℝ => T * (B * (a * L + a ^ 2) + 2 * (C * a ^ 2))) 0 := by
    fun_prop
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0,
      0 < a ∧ a * R < 1 ∧ T * (B * (a * L + a ^ 2) + 2 * (C * a ^ 2)) < 1 := by
    have hmul' := hmul.eventually (Iio_mem_nhds (by simp : (0 : ℝ) * R < 1))
    have herror' := herror.eventually (Iio_mem_nhds (by
      simp : T * (B * ((0 : ℝ) * L + 0 ^ 2) + 2 * (C * 0 ^ 2)) < 1))
    filter_upwards [self_mem_nhdsWithin, hmul'.filter_mono nhdsWithin_le_nhds,
      herror'.filter_mono nhdsWithin_le_nhds] with a ha haR haerror
    exact ⟨ha, haR, haerror⟩
  exact hsmall.exists

private theorem hamilton_ivey_of_complete_endomorphism_evolution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.carrier)
    (hregular : Ioc 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.base.metric t))
    (hdimE : Module.finrank ℝ E = 3) (hdim : ∀ x, Module.finrank ℝ (V x) = 3)
    (cov : ℝ → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞] (hcov : ∀ t, (cov t).IsMetricCompatible)
    (A : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun x : M => V x →L[ℝ] V x)⟯)
    (hPDE : ∀ t ∈ Ioc 0 T, ∀ x,
      letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
      HasDerivWithinAt (fun s => A s x)
        (rawBundleEndomorphismConnLap (I := I) (S.base.metric t) (cov t) (fun y => A t y) x +
          (curvatureOperatorReactionEndomorphism3 (A t x).toLinearMap).toContinuousLinearMap)
        (Icc 0 t) t)
    (hA : ∀ t x, (A t x).toLinearMap.IsSymmetric)
    (hAcont : ContinuousOn (fun p : ℝ × M =>
      (⟨p.2, A p.1 p.2⟩ : TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x)))
      (Icc 0 T ×ˢ (univ : Set M)))
    (htrace : ∀ t ∈ Icc 0 T, ∀ x,
      LinearMap.trace ℝ (V x) (A t x).toLinearMap = S.scalar t x)
    (O : M) (hneg : (⨅ v : {v : V O // v ≠ 0}, (A T O).rayleighQuotient v) < 0) :
    (-(⨅ v : {v : V O // v ≠ 0}, (A T O).rayleighQuotient v)) *
      (Real.log (T * (-(⨅ v : {v : V O // v ≠ 0}, (A T O).rayleighQuotient v))) - 3) ≤
      S.scalar T O := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  obtain ⟨K, hK, hRic⟩ := exists_ricci_bound_on_distance_ball_on_compact
    S hS isCompact_Icc hslab hcomplete O 1
  obtain ⟨C, hC, hprofile⟩ := Analysis.CutoffProfile.exists_deriv_sq
  let B := Analysis.CutoffProfile.derivBound
  obtain ⟨a, ha, haR, haerror⟩ := exists_pos_cutoff_scale T 1 B
    (2 * (Module.finrank ℝ E - 1 : ℝ) * B ^ 2 / 1 + K * 1) C
  let χ : ℝ → M → ℝ := fun s y => Analysis.CutoffProfile.evalue
    (ENNReal.ofReal a * riemannianEDistOf (I := I) (S.base.metric s) O y)
  let δ := B * (a * (2 * (Module.finrank ℝ E - 1 : ℝ) * B ^ 2 / 1 + K * 1) + a ^ 2)
  let ε := C * a ^ 2
  have hδ : 0 ≤ δ := by
    dsimp only [δ]
    rw [hdimE]
    have hB : 0 ≤ B := Analysis.CutoffProfile.derivBound_nonneg
    norm_num
    positivity
  have hε : 0 ≤ ε := mul_nonneg hC (sq_nonneg a)
  obtain ⟨L, hL, hsupport⟩ := exists_compact_distance_cutoff_support S.base.metric
    hS.smoothMetric.metricTensor_cont isCompact_Icc hslab hcomplete O ha
  have hχcont := continuousOn_distance_cutoff S.base.metric ordConnected_Icc
    (hS.smoothMetric.metricTensor_cont.mono hslab) hcomplete O a
  let : IsContinuousRiemannianBundle F V := by
    obtain ⟨g, hg, hinner⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := ∞) (F := F) (E := V)
    exact ⟨g, hg.continuous, hinner⟩
  have hQcont := hAcont.iInf_rayleighQuotient_bundle.neg.sup (continuousOn_const (c := (0 : ℝ)))
  have hscalar (t : ℝ) (ht : t ∈ Ioc 0 T) (x : M) :
      -3 ≤ t * LinearMap.trace ℝ (V x) (A t x).toLinearMap := by
    rw [htrace t ⟨ht.1.le, ht.2⟩ x]
    have h := scalar_curvature_lower_bound_of_complete S hS ht.1.le
      (fun s hs => hslab ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs => hregular ⟨hs.1, hs.2.le.trans ht.2⟩)
      (fun s hs => hcomplete s ⟨hs.1, hs.2.trans ht.2⟩) x
    rw [hdimE] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith
  have hcut (t : ℝ) (ht : t ∈ Ioc 0 T) (x : M) :=
    distance_cutoff_lower_support_with_gradient_ratio S hS (hregular ht) ht.1
      (hcomplete t ⟨ht.1.le, ht.2⟩) O (show (0 : ℝ) < 1 by norm_num) hK
      (fun y hy v => (le_abs_self _).trans (hRic t ⟨ht.1.le, ht.2⟩ y hy.le v))
      ha.le haR hprofile x
  have hself : χ T O = 1 := by
    simp only [χ, riemannianEDistOf_self, mul_zero]
    exact Analysis.CutoffProfile.evalue_one_of_le (by norm_num)
  rw [← htrace T ⟨hT.le, le_rfl⟩ O]
  apply hamilton_ivey_inequality_of_compactly_supported_cutoff
    (flowG (I := I) S) cov hcov A (fun _ y => (0 : TangentSpace I y))
    (fun t ht => rfl) hdim
    (fun t ht x => by simpa only [flowG, map_zero, zero_apply, add_zero] using hPDE t ht x)
    (fun t ht x => hA t x) χ hL
    (hχcont.mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ L)))
    (hAcont.trace_bundle.mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ L)))
    (hQcont.mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ L)))
    (fun t ht x => Analysis.CutoffProfile.evalue_mem_Icc _) hsupport hscalar hδ hε haerror
    (fun t ht x _ => by
      obtain ⟨φ, heq, hle, htime, hspace, hgrad, hP, hG⟩ := hcut t ht x
      exact ⟨φ, hle, heq, htime, hspace, hgrad, hP, hG⟩)
    ⟨hT, le_rfl⟩ O hself hneg

end Endomorphism

section FixedInnerProduct
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

variable [SigmaCompactSpace M]

omit [I.Boundaryless] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [SigmaCompactSpace M] in
private theorem actual_curvature_operator_minimum {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ)
    (ι : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hmetric : ∀ x v w, (S.family.metric t).inner x (ι x v) (ι x w) = ⟪v, w⟫_ℝ)
    (x : M) (hdim : Module.finrank ℝ (V x) = 3) :
    letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
    (⨅ v : {v : ⋀[ℝ]^2 (V x) // v ≠ 0},
      (exteriorPower.traceNormalizedCurvatureEndomorphism
        ((S.base.rm04 t x).compContinuousLinearMap (fun _ => (ι x).toContinuousLinearMap))
        ((mem_algebraicCurvatureTensorSubmodule.mp
          (metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.base.metric t) x)).compContinuousLinearMap
            (ι x).toContinuousLinearMap)).rayleighQuotient v) =
      2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ := by
  let : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  exact traceNormalizedCurvatureEndomorphism_metric_pullback_iInf_rayleighQuotient
    (I := I) (M := M) (E := E) (V := V) (S.family.metric t)
    (RiemannianMetric.ofInnerProductSpace V) ι hmetric x hdim
    ⟨metricRm04At (S.family.metric t) x,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩

private theorem hamilton_ivey_of_complete_fixed_inner_product
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.carrier)
    (hregular : Icc 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.base.metric t))
    (hdimE : Module.finrank ℝ E = 3) (hdim : Module.finrank ℝ F = 3)
    (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι₀ x).toContinuousLinearMap))
    (h₀ : ∀ x v w, (S.family.metric 0).inner x (ι₀ x v) (ι₀ x w) = ⟪v, w⟫_ℝ)
    (O : M)
    (hneg : leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric T) O
      ⟨metricRm04At (S.family.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric T) O⟩ < 0) :
    let ν := 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric T) O
      ⟨metricRm04At (S.family.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric T) O⟩
    (-ν) * (Real.log (T * (-ν)) - 3) ≤ S.scalar T O := by
  let _ : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let _ := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let _ := Bundle.ExteriorPower.fiberBundle F V 2
  let _ := Bundle.ExteriorPower.vector_bundle F V 2
  let _ := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  let _ := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
  obtain ⟨ι, hinit, hmetric, A, hAeq, hAsym, hAsmooth, hAcont, hPDE⟩ :=
    exists_uhlenbeck_curvatureOperator_sections_evolution
      (F := F) (V := V) S hS ordConnected_Icc (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)
      hregular hdim ι₀ hι₀ h₀
  classical
  have hcov (t : Icc (0 : ℝ) T) := hPDE t.val t.property
  choose covJ hcovsmooth hcovmetric hcovPDE using hcov
  let cov : ℝ → CovariantDerivative I (⋀[ℝ]^2 F) (fun y => ⋀[ℝ]^2 (V y)) :=
    fun t => if ht : t ∈ Icc 0 T then covJ ⟨t, ht⟩ else covJ ⟨0, le_rfl, hT.le⟩
  have hsmooth (t : ℝ) : ContMDiffCovariantDerivative (cov t) ∞ := by
    dsimp only [cov]
    split_ifs <;> exact hcovsmooth _
  have hmetriccov (t : ℝ) : (cov t).IsMetricCompatible := by
    dsimp only [cov]
    split_ifs <;> exact hcovmetric _
  have hPDEcov (t : ℝ) (ht : t ∈ Ioc 0 T) (x : M) :=
    (hcovPDE ⟨t, ht.1.le, ht.2⟩ x).mono
      (show Icc 0 t ⊆ Icc 0 T from fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)
  have htrace (t : ℝ) (ht : t ∈ Icc 0 T) (x : M) :
      LinearMap.trace ℝ (⋀[ℝ]^2 (V x)) (A t x).toLinearMap = S.scalar t x := by
    rw [hAeq t ht x]
    exact trace_traceNormalizedCurvatureEndomorphism_metric_pullback (S.family.metric t)
      (RiemannianMetric.ofInnerProductSpace V) (ι t) (hmetric t ht) x
      ((VectorBundle.finrank_eq ℝ F V x).trans hdim)
  have hmin : (⨅ v : {v : ⋀[ℝ]^2 (V O) // v ≠ 0}, (A T O).rayleighQuotient v) =
      2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric T) O
        ⟨metricRm04At (S.family.metric T) O,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric T) O⟩ := by
    rw [hAeq T ⟨hT.le, le_rfl⟩ O]
    exact actual_curvature_operator_minimum (F := F) S T (ι T)
      (hmetric T ⟨hT.le, le_rfl⟩) O ((VectorBundle.finrank_eq ℝ F V O).trans hdim)
  let _ : ∀ t, ContMDiffCovariantDerivative (cov t) ∞ := hsmooth
  have hdimext (x : M) : Module.finrank ℝ (⋀[ℝ]^2 (V x)) = 3 := by
    rw [exteriorPower.finrank_eq, VectorBundle.finrank_eq ℝ F V x, hdim]
    norm_num
  have hp (t : ℝ) (ht : t ∈ Ioc 0 T) (x : M) :
      HasDerivWithinAt (fun s => A s x)
        (rawBundleEndomorphismConnLap (I := I) (S.base.metric t) (cov t) (fun y => A t y) x +
          (curvatureOperatorReactionEndomorphism3 (A t x).toLinearMap).toContinuousLinearMap)
        (Icc 0 t) t := by
    have htcc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    change HasDerivWithinAt (fun s => A s x)
      (rawBundleEndomorphismConnLap (I := I) (S.base.metric t)
        (if h : t ∈ Icc 0 T then covJ ⟨t, h⟩ else covJ ⟨0, le_rfl, hT.le⟩)
        (fun y => A t y) x +
        (curvatureOperatorReactionEndomorphism3 (A t x).toLinearMap).toContinuousLinearMap) _ _
    rw [dite_eq_left htcc]
    exact hPDEcov t ht x
  have hbound := hamilton_ivey_of_complete_endomorphism_evolution
    (I := I) (M := M) (F := ⋀[ℝ]^2 F) (V := fun x => ⋀[ℝ]^2 (V x))
    S hS hT hslab (fun _ ht => hregular ⟨ht.1.le, ht.2⟩) hcomplete hdimE hdimext
    cov hmetriccov A hp hAsym hAcont htrace O (by rw [hmin]; linarith)
  simpa only [hmin] using hbound

end FixedInnerProduct


section FixedMetric
open DifferentialGeometry.Tensor0SBundle (MetricFiberData)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [oldNorm : NormedAddCommGroup F] [oldSpace : NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

variable [SigmaCompactSpace M]

private theorem hamilton_ivey_of_complete_fixed_metric
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.carrier)
    (hregular : Icc 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.base.metric t))
    (hdimE : Module.finrank ℝ E = 3) (hdim : Module.finrank ℝ F = 3)
    (h : ContMDiffRiemannianMetric I ∞ F V)
    (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι₀ x).toContinuousLinearMap))
    (h₀ : ∀ x v w, (S.family.metric 0).inner x (ι₀ x v) (ι₀ x w) = h.inner x v w)
    (O : M)
    (hneg : leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric T) O
      ⟨metricRm04At (S.family.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric T) O⟩ < 0) :
    let ν := 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric T) O
      ⟨metricRm04At (S.family.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric T) O⟩
    (-ν) * (Real.log (T * (-ν)) - 3) ≤ S.scalar T O := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  let sourceNorm : ∀ y, NormedAddCommGroup (V y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let : ∀ y, NormedAddCommGroup (V y) := sourceNorm
  let : ∀ y, SeminormedAddCommGroup (V y) := fun y => (sourceNorm y).toSeminormedAddCommGroup
  let : ∀ y, InnerProductSpace ℝ (V y) := fun y => Bundle.instInnerProductSpaceReal y
  let : IsContMDiffRiemannianBundle I ∞ F V := ⟨h.inner, h.contMDiff, fun _ _ _ => rfl⟩
  let m := MetricFiberData.ofFiniteDimensional F
  have hιwithin := fun y =>
    (contMDiffWithinAt_hom_totalSpace_domain_model_metric_iff
      (IA := I) (IB := I) (F := E) (V := TangentSpace I) (W := V) m
      (n := ∞) (f := fun z => TotalSpace.mk' (F →L[ℝ] E) z (ι₀ z).toContinuousLinearMap)
      (s := Set.univ) (x := y)).mpr ((hι₀ y).contMDiffWithinAt (s := Set.univ))
  let vb := vector_bundle_model_metric (V := V) m
  let svb := contMDiffVectorBundle_model_metric (IB := I) (V := V) (n := ∞) m
  let rm := isContMDiffRiemannianBundle_model_metric (IB := I) (V := V) (n := ∞) m
  let : NormedAddCommGroup F := m.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ F := @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ F := oldSpace
              infer_instance) _ _ m
  let : VectorBundle ℝ F V := vb
  let : ContMDiffVectorBundle ∞ F V I := svb
  let : IsContMDiffRiemannianBundle I ∞ F V := rm
  have hιnew : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] E) y (ι₀ y).toContinuousLinearMap) :=
    fun y => contMDiffWithinAt_univ.mp (hιwithin y)
  exact hamilton_ivey_of_complete_fixed_inner_product S hS hT hslab hregular hcomplete
    hdimE hdim ι₀ hιnew h₀ O hneg

end FixedMetric

section Intrinsic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

private theorem hamilton_ivey_of_complete_regular_slab
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.carrier)
    (hregular : Icc 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.base.metric t))
    (hdim : Module.finrank ℝ E = 3) (O : M)
    (hneg : leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric T) O
      ⟨metricRm04At (S.family.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric T) O⟩ < 0) :
    let ν := 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric T) O
      ⟨metricRm04At (S.family.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric T) O⟩
    (-ν) * (Real.log (T * (-ν)) - 3) ≤ S.scalar T O := by
  exact hamilton_ivey_of_complete_fixed_metric (F := E) (V := TangentSpace I)
    S hS hT hslab hregular hcomplete hdim hdim (S.family.metric 0)
    (fun x => ContinuousLinearEquiv.refl ℝ (TangentSpace I x))
    (show ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E) x
        (ContinuousLinearMap.id ℝ (TangentSpace I x))) from
      (contMDiff_id : ContMDiff I I ∞ (fun x : M => x)).clm_bundle_id)
    (fun _ _ _ => rfl) O hneg

private theorem logarithmic_bound_of_time_shifts {T q r : ℝ} (hT : 0 < T) (hq : 0 < q)
    (hbound : ∀ σ ∈ Ioo 0 T, q * (Real.log ((T - σ) * q) - 3) ≤ r) :
    q * (Real.log (T * q) - 3) ≤ r := by
  have harg : ContinuousAt (fun σ : ℝ => (T - σ) * q) 0 := by fun_prop
  have hlog : ContinuousAt (fun σ : ℝ => Real.log ((T - σ) * q)) 0 :=
    harg.log (by simpa only [sub_zero] using (mul_pos hT hq).ne')
  have hcont : ContinuousAt (fun σ : ℝ => q * (Real.log ((T - σ) * q) - 3)) 0 :=
    continuousAt_const.mul (hlog.sub continuousAt_const)
  have hlim : Tendsto (fun σ : ℝ => q * (Real.log ((T - σ) * q) - 3))
      (𝓝[>] 0) (𝓝 (q * (Real.log (T * q) - 3))) := by
    simpa only [sub_zero] using
      (hcont.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT hT] with σ hσ
  exact hbound σ hσ


private theorem hamilton_ivey_of_complete_regular_endpoint
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.carrier)
    (hregular : Ioc 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.base.metric t))
    (hdim : Module.finrank ℝ E = 3) (O : M)
    (hneg : leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric T) O
      ⟨metricRm04At (S.family.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric T) O⟩ < 0) :
    let ν := 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric T) O
      ⟨metricRm04At (S.family.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric T) O⟩
    (-ν) * (Real.log (T * (-ν)) - 3) ≤ S.scalar T O := by
  let ν := 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric T) O
    ⟨metricRm04At (S.family.metric T) O,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric T) O⟩
  have hν : 0 < -ν := by dsimp only [ν]; linarith
  change (-ν) * (Real.log (T * (-ν)) - 3) ≤ S.scalar T O
  apply logarithmic_bound_of_time_shifts hT hν
  intro σ hσ
  have hslab' : Icc 0 (T - σ) ⊆ (D.timeShift σ).carrier := by
    intro t ht
    change t + σ ∈ D.carrier
    apply hslab
    constructor <;> linarith [ht.1, ht.2, hσ.1, hσ.2]
  have hregular' : Icc 0 (T - σ) ⊆ (D.timeShift σ).regular := by
    intro t ht
    change t + σ ∈ D.regular
    apply hregular
    constructor <;> linarith [ht.1, ht.2, hσ.1, hσ.2]
  have hcomplete' : ∀ t ∈ Icc 0 (T - σ),
      RiemannianMetricComplete (I := I) ((S.timeShift σ).base.metric t) := by
    intro t ht
    change RiemannianMetricComplete (I := I) (S.base.metric (t + σ))
    apply hcomplete
    constructor <;> linarith [ht.1, ht.2, hσ.1, hσ.2]
  have hneg' : leastCurvatureOperatorEigenvalueAt (I := I) ((S.timeShift σ).family.metric (T - σ)) O
      ⟨metricRm04At ((S.timeShift σ).family.metric (T - σ)) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule ((S.timeShift σ).family.metric (T - σ)) O⟩ < 0 := by
    simpa only [SolutionOn.timeShift_family_metric, sub_add_cancel] using hneg
  have hbound := hamilton_ivey_of_complete_regular_slab (S.timeShift σ) (isSolutionOn_timeShift hS σ)
    (sub_pos.mpr hσ.2) hslab' hregular' hcomplete' hdim O hneg'
  simpa only [SolutionOn.timeShift_family_metric, SolutionOn.timeShift_scalar, sub_add_cancel, ν] using hbound

private theorem endpoint_logarithmic_estimate {T : ℝ} {q r : ℝ → ℝ}
    (hT : 0 < T) (hqcont : ContinuousOn q (Icc 0 T))
    (hrcont : ContinuousOn r (Icc 0 T)) (hqT : 0 < q T)
    (hbound : ∀ t ∈ Ioo 0 T, 0 < q t → q t * (Real.log (t * q t) - 3) ≤ r t) :
    q T * (Real.log (T * q T) - 3) ≤ r T := by
  have hTmem : T ∈ Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  have hqTcont : ContinuousWithinAt q (Icc 0 T) T := hqcont T hTmem
  have hrTcont : ContinuousWithinAt r (Icc 0 T) T := hrcont T hTmem
  have hqIoo : ContinuousWithinAt q (Ioo 0 T) T :=
    hqTcont.mono Ioo_subset_Icc_self
  have harg : ContinuousWithinAt (fun t : ℝ => t * q t) (Ioo 0 T) T :=
    continuousWithinAt_id.mul hqIoo
  have hlog : ContinuousWithinAt (fun t : ℝ => Real.log (t * q t)) (Ioo 0 T) T :=
    harg.log (by simpa using (mul_pos hT hqT).ne')
  have hrIoo : ContinuousWithinAt r (Ioo 0 T) T :=
    hrTcont.mono Ioo_subset_Icc_self
  have hF : ContinuousWithinAt (fun t : ℝ => q t * (Real.log (t * q t) - 3))
      (Ioo 0 T) T := hqIoo.mul (hlog.sub_const 3)
  have hlim : Tendsto (fun t : ℝ => q t * (Real.log (t * q t) - 3))
      (𝓝[Ioo 0 T] T) (𝓝 (q T * (Real.log (T * q T) - 3))) := by
    exact hF.tendsto
  let : (𝓝[Ioo 0 T] T).NeBot := right_nhdsWithin_Ioo_neBot hT
  apply le_of_tendsto_of_tendsto hlim hrIoo.tendsto
  filter_upwards [self_mem_nhdsWithin, hqIoo.tendsto.eventually (Ioi_mem_nhds hqT)] with t ht hqt
  exact hbound t ht hqt


omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem continuousOn_least_curvature_eigenvalue_on_slab
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.carrier)
    (hregular : Ioo 0 T ⊆ D.regular) (hdim : Module.finrank ℝ E = 3) (O : M) :
    ContinuousOn (fun t => leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric t) O
      ⟨metricRm04At (S.family.metric t) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) O⟩) (Icc 0 T) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hclosed : IsSolutionOn (S.timeRestrict (RealTimeInterval.closed 0 T hT.le)) :=
    isSolutionOn_timeRestrict hS hslab hregular
  exact continuousOn_leastCurvatureOperatorEigenvalueAt_rm04_time hT
    (S.timeRestrict (RealTimeInterval.closed 0 T hT.le)) hclosed
    (fun x => (VectorBundle.finrank_eq ℝ E (TangentSpace I) x).trans hdim) O

private theorem continuousOn_time_slice
    {M : Type*} [TopologicalSpace M] (u : ℝ → M → ℝ) {J : Set ℝ}
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (J ×ˢ (univ : Set M)))
    {T : ℝ} (hslab : Icc 0 T ⊆ J) (O : M) :
    ContinuousOn (fun t => u t O) (Icc 0 T) := by
  have hmap : Continuous (fun t : ℝ => (t, O)) := continuous_id.prodMk continuous_const
  exact hu.comp hmap.continuousOn (fun t ht => ⟨hslab ht, Set.mem_univ O⟩)

theorem hamilton_ivey_inequality_of_complete
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T : ℝ} (hT : 0 < T) (hslab : Icc 0 T ⊆ D.carrier)
    (hregular : Ioo 0 T ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc 0 T, RiemannianMetricComplete (I := I) (S.base.metric t))
    (hdim : Module.finrank ℝ E = 3) (O : M)
    (hneg : leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric T) O
      ⟨metricRm04At (S.family.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric T) O⟩ < 0) :
    let ν := 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric T) O
      ⟨metricRm04At (S.family.metric T) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric T) O⟩
    (-ν) * (Real.log (T * (-ν)) - 3) ≤ S.scalar T O := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let ν : ℝ → ℝ := fun t => 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric t) O
    ⟨metricRm04At (S.family.metric t) O,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) O⟩
  have hνcont : ContinuousOn ν (Icc 0 T) :=
    continuousOn_const.mul (continuousOn_least_curvature_eigenvalue_on_slab
      S hS hT hslab hregular hdim O)
  have hrcont := continuousOn_time_slice S.scalar hS.scalarCont hslab O
  change (-ν T) * (Real.log (T * (-ν T)) - 3) ≤ S.scalar T O
  apply endpoint_logarithmic_estimate (q := fun t => -ν t) (r := fun t => S.scalar t O)
    hT hνcont.neg hrcont (by dsimp only [ν]; linarith)
  intro t ht hq
  have hnt : leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric t) O
      ⟨metricRm04At (S.family.metric t) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) O⟩ < 0 := by
    dsimp only [ν] at hq
    linarith
  have hbound := hamilton_ivey_of_complete_regular_endpoint (I := I) (M := M) S hS ht.1
    (fun s hs => hslab ⟨hs.1, hs.2.trans ht.2.le⟩)
    (fun s hs => hregular ⟨hs.1, hs.2.trans_lt ht.2⟩)
    (fun s hs => hcomplete s ⟨hs.1, hs.2.trans ht.2.le⟩) hdim O hnt
  exact hbound

theorem hamilton_ivey_inequality_on_interval_of_complete
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    (hregular : Ioo a b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (S.base.metric t))
    (hdim : Module.finrank ℝ E = 3) (O : M)
    (hneg : leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric b) O
      ⟨metricRm04At (S.family.metric b) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric b) O⟩ < 0) :
    let ν := 2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric b) O
      ⟨metricRm04At (S.family.metric b) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric b) O⟩
    (-ν) * (Real.log ((b - a) * (-ν)) - 3) ≤ S.scalar b O := by
  have hslab' : Icc 0 (b - a) ⊆ (D.timeShift a).carrier := by
    intro t ht
    change t + a ∈ D.carrier
    apply hslab
    constructor <;> linarith [ht.1, ht.2]
  have hregular' : Ioo 0 (b - a) ⊆ (D.timeShift a).regular := by
    intro t ht
    change t + a ∈ D.regular
    apply hregular
    constructor <;> linarith [ht.1, ht.2]
  have hcomplete' : ∀ t ∈ Icc 0 (b - a),
      RiemannianMetricComplete (I := I) ((S.timeShift a).base.metric t) := by
    intro t ht
    change RiemannianMetricComplete (I := I) (S.base.metric (t + a))
    apply hcomplete
    constructor <;> linarith [ht.1, ht.2]
  have hneg' : leastCurvatureOperatorEigenvalueAt (I := I) ((S.timeShift a).family.metric (b - a)) O
      ⟨metricRm04At ((S.timeShift a).family.metric (b - a)) O,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule ((S.timeShift a).family.metric (b - a)) O⟩ < 0 := by
    simpa only [SolutionOn.timeShift_family_metric, sub_add_cancel] using hneg
  have h := hamilton_ivey_inequality_of_complete (I := I) (M := M)
    (S.timeShift a) (isSolutionOn_timeShift hS a) (sub_pos.mpr hab)
    hslab' hregular' hcomplete' hdim O hneg'
  simpa only [SolutionOn.timeShift_family_metric, SolutionOn.timeShift_scalar, sub_add_cancel] using h


theorem curvatureOperator_nonnegative_of_complete_ancient
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {t : ℝ}
    (hcarrier : Iic t ⊆ D.carrier) (hregular : Iio t ⊆ D.regular)
    (hcomplete : ∀ s ∈ Iic t,
      RiemannianMetricComplete (I := I) (S.base.metric s))
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    (⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t) x⟩ :
        algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
  let A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t) x⟩
  have hnonneg : 0 ≤ leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x A := by
    by_contra h
    have hneg := lt_of_not_ge h
    let q := -(2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x A)
    have hq : 0 < q := by dsimp [q]; linarith
    let a := t - Real.exp (S.scalar t x / q + 4) / q
    have ha : 0 < t - a := by
      dsimp [a]
      rw [sub_sub_cancel]
      exact div_pos (Real.exp_pos _) hq
    have hat : a < t := sub_pos.mp ha
    have hslab : Icc a t ⊆ D.carrier := by
      intro r hr
      exact hcarrier hr.2
    have hreg : Ioo a t ⊆ D.regular := by
      intro r hr
      exact hregular hr.2
    have hcomplete' : ∀ s ∈ Icc a t,
        RiemannianMetricComplete (I := I) (S.base.metric s) := by
      intro s hs
      exact hcomplete s hs.2
    have hpinch := hamilton_ivey_inequality_on_interval_of_complete
      (I := I) (M := M) S hS hat hslab hreg hcomplete' hdim x
      (by change leastCurvatureOperatorEigenvalueAt (I := I) (S.family.metric t) x A < 0
          exact hneg)
    change q * (Real.log ((t - a) * q) - 3) ≤ S.scalar t x at hpinch
    have harg : (t - a) * q = Real.exp (S.scalar t x / q + 4) := by
      dsimp [a]
      rw [sub_sub_cancel]
      exact div_mul_cancel₀ _ hq.ne'
    rw [harg, Real.log_exp] at hpinch
    have hcancel : q * (S.scalar t x / q) = S.scalar t x :=
      mul_div_cancel₀ _ hq.ne'
    nlinarith [hpinch]
  exact (zero_le_leastCurvatureOperatorEigenvalueAt_iff_mem_curvatureOperatorNonnegativeCone
    (I := I) (M := M) (S.base.metric t) hdim).mp hnonneg


end Intrinsic
end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/Complete.lean ======
