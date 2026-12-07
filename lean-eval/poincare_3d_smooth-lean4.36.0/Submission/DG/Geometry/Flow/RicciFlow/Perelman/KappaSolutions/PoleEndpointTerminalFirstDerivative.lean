-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Schauder/Holder/LocalDerivativeLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/HalfLineCoefficientBounds.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/ChartHessianBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointChartGradientBound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointTerminalFirstDerivative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.MetricSpace.Cauchy
import Submission.DG.Analysis.Schauder.Holder.Interpolation
import Mathlib.Analysis.Normed.Group.Bounded
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.Open.ClosedHalfLineSolution
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedRegularity
import Submission.DG.Geometry.Metric.Family.Regularity.JointDifferentialOperator
import Submission.DG.Geometry.Metric.Family.ChartCurvature.WithinSmoothness
import Submission.DG.Geometry.Connection.ChartBridge.Curvature.BasisIdentityOffCenter
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Submission.DG.Geometry.Metric.RicciSoliton.Defs
import Submission.DG.Geometry.Connection.ChartBridge.Scalar.Hessian
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointJointLipschitz
import Mathlib.Analysis.SpecificLimits.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Schauder/Holder/LocalDerivativeLimit.lean ======
section


noncomputable section

open Set Filter
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis.Schauder

private theorem derivative_uniform_cauchy_on_ball
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {f : ι → E → F} {u : E → F} {C α : ℝ≥0}
    {center : E} {r R : ℝ} (hrR : r < R)
    (hα : 0 < α)
    (hf : ∀ i, ∀ x ∈ Metric.ball center R, DifferentiableAt ℝ (f i) x)
    (hD : ∀ i, HolderOnWith C α (fderiv ℝ (f i)) (Metric.ball center R))
    (hu : TendstoUniformlyOn f u l (Metric.ball center R)) :
    UniformCauchySeqOn (fun i => fderiv ℝ (f i)) l (Metric.ball center r) := by
  intro s hs
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_uniformity_dist.mp hs
  have hlim : Tendsto (fun δ : ℝ => (C + C : ℝ≥0) * δ ^ (α : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, id_eq] using tendsto_const_nhds.mul
      ((tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero
        (show 0 < (α : ℝ) from hα))
  have hbuffer : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < R - r :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const (sub_pos.mpr hrR)
  obtain ⟨δ, hδ, hδsmall, hδbuffer⟩ :=
    (eventually_mem_nhdsWithin.and
      ((hlim.eventually (gt_mem_nhds (half_pos hε))).and hbuffer)).exists
  change 0 < δ at hδ
  have hsmall := (Metric.tendstoUniformlyOn_iff.mp hu) (ε * δ / 16) (by positivity)
  filter_upwards [hsmall.prod_mk hsmall] with p hp
  intro x hx
  apply hεs
  have hsub : ∀ z ∈ Metric.ball center R, ‖(f p.1 - f p.2) z‖ ≤ ε * δ / 8 := by
    intro z hz
    have hh := dist_triangle (f p.1 z) (u z) (f p.2 z)
    have h1 := hp.1 z hz
    have h2 := hp.2 z hz
    rw [dist_comm] at h1
    change ‖f p.1 z - f p.2 z‖ ≤ _
    rw [← dist_eq_norm]
    linarith
  have hhold : HolderOnWith (C + C) α (fderiv ℝ (f p.1 - f p.2))
      (Metric.ball center R) := by
    have hh := holderWith_sub (hD p.1).holderWith (hD p.2).holderWith
    intro z hz w hw
    rw [fderiv_sub (hf p.1 z hz) (hf p.2 z hz),
      fderiv_sub (hf p.1 w hw) (hf p.2 w hw)]
    exact hh ⟨z, hz⟩ ⟨w, hw⟩
  have hxR : x ∈ Metric.ball center R :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans hrR)
  have hstep : ∀ v : E, ‖v‖ = 1 → x + δ • v ∈ Metric.ball center R := by
    intro v hv
    rw [Metric.mem_ball]
    calc
      dist (x + δ • v) center ≤ dist (x + δ • v) x + dist x center :=
        dist_triangle _ _ _
      _ = δ + dist x center := by
        congr 1
        rw [dist_eq_norm]
        simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le,
          hv, mul_one]
      _ < δ + r := by linarith [Metric.mem_ball.mp hx]
      _ < R := by linarith
  have hest := norm_fderiv_le_at_scale_on
    (M := ⟨ε * δ / 8, by positivity⟩) (convex_ball center R)
    (fun z hz => (hf p.1 z hz).sub (hf p.2 z hz)) hhold hsub hδ hxR hstep
  rw [fderiv_sub (hf p.1 x hxR) (hf p.2 x hxR)] at hest
  rw [dist_eq_norm]
  have heq : 2 * (ε * δ / 8) / δ = ε / 4 := by
    field_simp [hδ.ne']
    ring
  change ‖fderiv ℝ (f p.1) x - fderiv ℝ (f p.2) x‖ ≤
    2 * (ε * δ / 8) / δ + (C + C : ℝ≥0) * δ ^ (α : ℝ) at hest
  rw [heq] at hest
  linarith

private theorem differentiable_and_derivative_convergence_on_ball
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {l : Filter ι} [NeBot l] {f : ι → E → F} {u : E → F} {C α : ℝ≥0}
    {center : E} {r R : ℝ} (hrR : r < R)
    (hα : 0 < α)
    (hf : ∀ i, ∀ x ∈ Metric.ball center R, DifferentiableAt ℝ (f i) x)
    (hD : ∀ i, HolderOnWith C α (fderiv ℝ (f i)) (Metric.ball center R))
    (hu : TendstoUniformlyOn f u l (Metric.ball center R)) :
    (∀ x ∈ Metric.ball center r, DifferentiableAt ℝ u x) ∧
      TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ u) l
        (Metric.ball center r) := by
  have hc := derivative_uniform_cauchy_on_ball hrR hα hf hD hu
  let q : E → E →L[ℝ] F := fun x => limUnder l (fun i => fderiv ℝ (f i) x)
  have hq (x : E) (hx : x ∈ Metric.ball center r) :
      Tendsto (fun i => fderiv ℝ (f i) x) l (𝓝 (q x)) :=
    (hc.cauchy_map hx).le_nhds_lim
  have hconv := hc.tendstoUniformlyOn_of_tendsto hq
  have hinner : Metric.ball center r ⊆ Metric.ball center R := by
    intro x hx
    exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans hrR)
  have hactual : ∀ x ∈ Metric.ball center r, HasFDerivAt u (q x) x := by
    intro x hx
    exact hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hconv
      (fun i y hy => (hf i y (hinner hy)).hasFDerivAt)
      (fun y hy => hu.tendsto_at (hinner hy)) hx
  exact ⟨fun x hx => (hactual x hx).differentiableAt,
    hconv.congr_right (fun x hx => (hactual x hx).fderiv.symm)⟩

theorem tendstoUniformlyOn_fderiv_ball_of_holderOnWith
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {l : Filter ι} [NeBot l] {f : ι → E → F} {u : E → F} {C α : ℝ≥0}
    {center : E} {r R : ℝ} (hrR : r < R)
    (hα : 0 < α)
    (hf : ∀ i, ∀ x ∈ Metric.ball center R, DifferentiableAt ℝ (f i) x)
    (hD : ∀ i, HolderOnWith C α (fderiv ℝ (f i)) (Metric.ball center R))
    (hu : TendstoUniformlyOn f u l (Metric.ball center R)) :
    TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ u) l
      (Metric.ball center r) :=
  (differentiable_and_derivative_convergence_on_ball hrR hα hf hD hu).2

theorem differentiableOn_ball_of_tendstoUniformlyOn_of_holder_fderiv
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {l : Filter ι} [NeBot l] {f : ι → E → F} {u : E → F} {C α : ℝ≥0}
    {center : E} {R : ℝ} (hα : 0 < α)
    (hf : ∀ i, ∀ x ∈ Metric.ball center R, DifferentiableAt ℝ (f i) x)
    (hD : ∀ i, HolderOnWith C α (fderiv ℝ (f i)) (Metric.ball center R))
    (hu : TendstoUniformlyOn f u l (Metric.ball center R)) :
    DifferentiableOn ℝ u (Metric.ball center R) := by
  intro x hx
  let r := (dist x center + R) / 2
  have hrR : r < R := by
    dsimp only [r]
    linarith [Metric.mem_ball.mp hx]
  have hxr : x ∈ Metric.ball center r := by
    rw [Metric.mem_ball]
    dsimp only [r]
    linarith [Metric.mem_ball.mp hx]
  exact ((differentiable_and_derivative_convergence_on_ball hrR hα hf hD hu).1
    x hxr).differentiableWithinAt

end DifferentialGeometry.Analysis.Schauder
end
end
-- ====== end DifferentialGeometry/Analysis/Schauder/Holder/LocalDerivativeLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/HalfLineCoefficientBounds.lean ======
section



noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem HalfLineMetricConvergenceData.exists_chart_coefficient_bound_on_closed_band
    (Phi : PointedCGHMaps X P subseq) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (hcarrier : X.D.carrier = Iic 0) (hregular : Iio 0 ⊆ X.D.regular)
    (α : P.M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I α).target) {T : ℝ} (hT : 1 < T) :
    ∃ B : ℝ≥0, ∀ θ ∈ Icc 1 T, ∀ y ∈ K,
      (∀ i j : Fin (Module.finrank ℝ E),
        |(co.gInf (1 - θ)).inner ((extChartAt I α).symm y)
          (chartBasisVecFiber (I := I) α i ((extChartAt I α).symm y))
          (chartBasisVecFiber (I := I) α j ((extChartAt I α).symm y))| ≤ B) ∧
      (∀ i j : Fin (Module.finrank ℝ E),
        |ricciTensor (co.gInf (1 - θ)) ((extChartAt I α).symm y)
          (chartBasisVecFiber (I := I) α i ((extChartAt I α).symm y))
          (chartBasisVecFiber (I := I) α j ((extChartAt I α).symm y))| ≤ B) ∧
      (∀ i j k : Fin (Module.finrank ℝ E),
        |chartChristoffel (co.gInf (1 - θ)) α i j k y| ≤ B) := by
  classical
  let S : SolutionOn (I := I) (M := P.M) X.D := { base := { metric := co.gInf } }
  have hS : IsSolutionOn S := co.isSolutionOn Phi hcarrier hregular
  have hab : (1 - T) - 1 < 1 - T := sub_lt_self _ zero_lt_one
  have hb : 1 - T < 0 := sub_neg.mpr hT
  have hslab : Icc ((1 - T) - 1) 0 ⊆ X.D.carrier := by
    rw [hcarrier]
    exact Icc_subset_Iic_self
  have hreg : Ioo ((1 - T) - 1) 0 ⊆ X.D.regular :=
    Ioo_subset_Iio_self.trans hregular
  have hmet := solution_metricCLMSection_contMDiffOn_closed S hS hab hb hslab hreg
  have hgram (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartGramOnE (co.gInf z.1) α i j z.2)
      (Icc (1 - T) 0 ×ˢ interior (extChartAt I α).target) :=
    chartGramOnE_contDiffOn_of_contMDiffOn co.gInf hmet α i j
  have hwithin : chartGramFamilySmoothWithinOn co.gInf α (Icc (1 - T) 0) := by
    intro i j t y ht hy
    exact hgram i j (t, y) ⟨ht, hy⟩
  let V : ℝ × E → (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
      Fin (Module.finrank ℝ E) → ℝ × ℝ × ℝ) := fun z ijk =>
    (chartGramOnE (co.gInf z.1) α ijk.1 ijk.2.1 z.2,
      chartRicciTensor (co.gInf z.1) α ijk.1 ijk.2.1 z.2,
      chartChristoffel (co.gInf z.1) α ijk.1 ijk.2.1 ijk.2.2 z.2)
  have hV : ContinuousOn V (Icc (1 - T) 0 ×ˢ interior (extChartAt I α).target) := by
    apply continuousOn_pi.mpr
    intro ijk
    apply (hgram ijk.1 ijk.2.1).continuousOn.prodMk
    apply ContinuousOn.prodMk
    · intro z hz
      exact (chartRicciTensor_contDiffWithinAt co.gInf α hwithin
        ijk.1 ijk.2.1 hz.1 hz.2).continuousWithinAt
    · intro z hz
      exact (chartChristoffel_contDiffWithinAt co.gInf α hwithin
        ijk.1 ijk.2.1 ijk.2.2 hz.1 hz.2).continuousWithinAt
  have hKi : K ⊆ interior (extChartAt I α).target := by
    rwa [(isOpen_extChartAt_target (I := I) α).interior_eq]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hV.mono (prod_mono Subset.rfl hKi))
  let B : ℝ≥0 := ⟨max 0 C, le_max_left _ _⟩
  refine ⟨B, ?_⟩
  intro θ hθ y hy
  have ht : 1 - θ ∈ Icc (1 - T) 0 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hnorm (i j k : Fin (Module.finrank ℝ E)) :
      ‖V (1 - θ, y) (i, j, k)‖ ≤ (B : ℝ) :=
    (norm_le_pi_norm _ _).trans ((hC (1 - θ, y) ⟨ht, hy⟩).trans (le_max_right _ _))
  have hgood : (extChartAt I α).symm y ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact (extChartAt I α).map_target (hKt hy)
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    change |chartGramOnE (co.gInf (1 - θ)) α i j y| ≤ B
    simpa only [V, Real.norm_eq_abs] using
      (norm_fst_le (V (1 - θ, y) (i, j, 0))).trans (hnorm i j 0)
  · intro i j
    rw [ricciTensor_chartBasisVec_alpha_eq (co.gInf (1 - θ)) α i j hgood,
      (extChartAt I α).right_inv (hKt hy)]
    simpa only [V, Real.norm_eq_abs] using
      (norm_fst_le ((V (1 - θ, y) (i, j, 0)).2)).trans
        ((norm_snd_le (V (1 - θ, y) (i, j, 0))).trans (hnorm i j 0))
  · intro i j k
    simpa only [V, Real.norm_eq_abs] using
      (norm_snd_le ((V (1 - θ, y) (i, j, k)).2)).trans
        ((norm_snd_le (V (1 - θ, y) (i, j, k))).trans (hnorm i j k))

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/HalfLineCoefficientBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/ChartHessianBounds.lean ======
section



noncomputable section

open Set
open scoped Manifold ContDiff Topology BigOperators NNReal

namespace DifferentialGeometry.Geometry

open Curvature Operator Connection
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem gradientRicciSoliton_chartIteratedPartialDeriv
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {σ : ℝ}
    (hsol : gradientRicciSoliton g f σ) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) (i j : Fin (Module.finrank ℝ E)) :
    chartIteratedPartialDeriv (I := I) α f i j (extChartAt I α x) =
      (σ / 2) * g.inner x (chartBasisVecFiber (I := I) α i x) (chartBasisVecFiber (I := I) α j x) -
        ricciTensor g x (chartBasisVecFiber (I := I) α i x) (chartBasisVecFiber (I := I) α j x) +
        ∑ k : Fin (Module.finrank ℝ E),
          chartChristoffel g α i j k (extChartAt I α x) *
            partialDeriv k (scalarOnE (I := I) α f) (extChartAt I α x) := by
  have h := hsol x (chartBasisVecFiber (I := I) α i x) (chartBasisVecFiber (I := I) α j x)
  rw [hessFun_eq_abstract g f.contMDiff x,
    chartAlphaMatrixIdentity_holds g α f.contMDiff hx i j,
    chartHessianTensor_def] at h
  linarith

theorem gradientRicciSoliton_abs_chartIteratedPartialDeriv_le
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {σ : ℝ}
    (hsol : gradientRicciSoliton g f σ) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) (G Q C L : ℝ≥0)
    (hG : ∀ i j : Fin (Module.finrank ℝ E),
      |g.inner x (chartBasisVecFiber (I := I) α i x) (chartBasisVecFiber (I := I) α j x)| ≤ G)
    (hQ : ∀ i j : Fin (Module.finrank ℝ E),
      |ricciTensor g x (chartBasisVecFiber (I := I) α i x) (chartBasisVecFiber (I := I) α j x)| ≤ Q)
    (hC : ∀ i j k : Fin (Module.finrank ℝ E),
      |chartChristoffel g α i j k (extChartAt I α x)| ≤ C)
    (hL : ∀ k : Fin (Module.finrank ℝ E),
      |partialDeriv k (scalarOnE (I := I) α f) (extChartAt I α x)| ≤ L)
    (i j : Fin (Module.finrank ℝ E)) :
    |chartIteratedPartialDeriv (I := I) α f i j (extChartAt I α x)| ≤
      |σ / 2| * G + Q + (Module.finrank ℝ E : ℝ) * C * L := by
  rw [gradientRicciSoliton_chartIteratedPartialDeriv hsol α hx i j]
  have hsum : |∑ k : Fin (Module.finrank ℝ E),
      chartChristoffel g α i j k (extChartAt I α x) *
        partialDeriv k (scalarOnE (I := I) α f) (extChartAt I α x)| ≤
      (Module.finrank ℝ E : ℝ) * C * L := by
    calc
      _ ≤ ∑ k : Fin (Module.finrank ℝ E),
          |chartChristoffel g α i j k (extChartAt I α x) *
            partialDeriv k (scalarOnE (I := I) α f) (extChartAt I α x)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (Module.finrank ℝ E), (C : ℝ) * L := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul (hC i j k) (hL k) (abs_nonneg _) C.coe_nonneg
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; ring
  calc
    _ ≤ |(σ / 2) * g.inner x (chartBasisVecFiber (I := I) α i x)
          (chartBasisVecFiber (I := I) α j x) -
          ricciTensor g x (chartBasisVecFiber (I := I) α i x) (chartBasisVecFiber (I := I) α j x)| +
        |∑ k : Fin (Module.finrank ℝ E),
          chartChristoffel g α i j k (extChartAt I α x) *
            partialDeriv k (scalarOnE (I := I) α f) (extChartAt I α x)| := abs_add_le _ _
    _ ≤ (|σ / 2| * G + Q) + (Module.finrank ℝ E : ℝ) * C * L := by
      apply add_le_add _ hsum
      exact (abs_sub _ _).trans (add_le_add
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hG i j) (abs_nonneg _))
        (hQ i j))
    _ = _ := rfl

theorem gradientRicciSoliton_norm_fderiv_fderiv_scalarOnE_le
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {σ : ℝ}
    (hsol : gradientRicciSoliton g f σ) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) (G Q C L : ℝ≥0)
    (hG : ∀ i j : Fin (Module.finrank ℝ E),
      |g.inner x (chartBasisVecFiber (I := I) α i x) (chartBasisVecFiber (I := I) α j x)| ≤ G)
    (hQ : ∀ i j : Fin (Module.finrank ℝ E),
      |ricciTensor g x (chartBasisVecFiber (I := I) α i x) (chartBasisVecFiber (I := I) α j x)| ≤ Q)
    (hC : ∀ i j k : Fin (Module.finrank ℝ E),
      |chartChristoffel g α i j k (extChartAt I α x)| ≤ C)
    (hL : ∀ k : Fin (Module.finrank ℝ E),
      |partialDeriv k (scalarOnE (I := I) α f) (extChartAt I α x)| ≤ L) :
    ‖fderiv ℝ (fderiv ℝ (scalarOnE (I := I) α f)) (extChartAt I α x)‖ ≤
      (|σ / 2| * G + Q + (Module.finrank ℝ E : ℝ) * C * L) *
        ((Module.finrank ℝ E : ℝ) *
          ‖(chartModelBasis E).equivFunL.toContinuousLinearMap‖) ^ 2 := by
  classical
  let B := chartModelBasis E
  let y := extChartAt I α x
  let D₂ := fderiv ℝ (fderiv ℝ (scalarOnE (I := I) α f)) y
  let T : ℝ := |σ / 2| * G + Q + (Module.finrank ℝ E : ℝ) * C * L
  let K : ℝ := (Module.finrank ℝ E : ℝ) * ‖B.equivFunL.toContinuousLinearMap‖
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hy : y ∈ (extChartAt I α).target := by
    exact (extChartAt I α).map_source (by simpa only [extChartAt_source] using hx)
  have hcd : ContDiffAt ℝ ∞ (scalarOnE (I := I) α f) y :=
    (scalarOnE_contDiffOn α f.contMDiff).contDiffAt
      ((isOpen_extChartAt_target (I := I) α).mem_nhds hy)
  have hfd : DifferentiableAt ℝ (fderiv ℝ (scalarOnE (I := I) α f)) y :=
    (hcd.fderiv_right (m := 1) (by decide)).differentiableAt_one
  have heval (i j : Fin (Module.finrank ℝ E)) :
      D₂ (B i) (B j) = chartIteratedPartialDeriv (I := I) α f i j y := by
    let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (B j)
    have hcomp : partialDeriv j (scalarOnE (I := I) α f) =
        ev ∘ fderiv ℝ (scalarOnE (I := I) α f) := rfl
    change D₂ (B i) (B j) = fderiv ℝ (partialDeriv j (scalarOnE (I := I) α f)) y (B i)
    rw [hcomp, fderiv_comp y ev.differentiableAt hfd, ev.fderiv]
    rfl
  have hcomponent (i j : Fin (Module.finrank ℝ E)) : ‖D₂ (B i) (B j)‖ ≤ T := by
    rw [Real.norm_eq_abs, heval i j]
    exact gradientRicciSoliton_abs_chartIteratedPartialDeriv_le hsol α hx G Q C L
      hG hQ hC hL i j
  have hinner (i : Fin (Module.finrank ℝ E)) : ‖D₂ (B i)‖ ≤ K * T := by
    simpa only [K, Fintype.card_fin, nsmul_eq_mul] using
      B.opNorm_le (u := D₂ (B i)) hT (hcomponent i)
  have htotal : ‖D₂‖ ≤ K * (K * T) := by
    simpa only [K, Fintype.card_fin, nsmul_eq_mul] using
      B.opNorm_le (u := D₂) (mul_nonneg hK hT) hinner
  change ‖D₂‖ ≤ T * K ^ 2
  nlinarith [htotal]

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/ChartHessianBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointChartGradientBound.lean ======
section



noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Bundle Filter _root_.Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal NNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem exists_poleEndpoint_redLength_limit_chart_fderiv_bound
    [ConnectedSpace P.M]
    (Phi : PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A a c : ℝ} (ha : 1 ≤ a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (ell : P.M × ℝ → ℝ)
    (hconv : ∀ y ∈ J, ∀ t ∈ Icc a c,
      Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) y) t) atTop (𝓝 (ell (y, t))))
    (x : P.M) (z : E) {r rOut : ℝ} (hr : r < rOut)
    (hWt : Metric.closedBall z rOut ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm (Metric.closedBall z rOut) J) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc a c, ∀ y ∈ Metric.closedBall z r,
      ‖fderiv ℝ (fun w : E => ell ((extChartAt I x).symm w, t)) y‖ ≤ K := by
  have hLL : LocallyLipschitzOn (Metric.closedBall z rOut ×ˢ Icc a c)
      (fun v : E × ℝ => ell ((extChartAt I x).symm v.1, v.2)) :=
    locallyLipschitzOn_poleEndpoint_redLength_limit_chart
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ ha hbase
      rho hrho ell hconv x hWt hWJ
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (s := Metric.closedBall z rOut ×ˢ Icc a c)
    ((isCompact_closedBall z rOut).prod isCompact_Icc) hLL
  refine ⟨K, ?_⟩
  intro t ht y hy
  have hslice : LipschitzOnWith K
      (fun w : E => ell ((extChartAt I x).symm w, t)) (Metric.closedBall z rOut) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro w hw w' hw'
    simpa only [dist_prod_same_right] using
      hK.dist_le_mul (w, t) ⟨hw, ht⟩ (w', t) ⟨hw', ht⟩
  have hyOut : y ∈ Metric.ball z rOut :=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt hr)
  exact norm_fderiv_le_of_lipschitzOn ℝ
    (Metric.closedBall_mem_nhds_of_mem hyOut) hslice

end HalfLineMetricConvergenceData

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointChartGradientBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointTerminalFirstDerivative.lean ======
section



noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Bundle Filter _root_.Manifold Set
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Analysis.Schauder
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal BigOperators NNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "θ" => (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1))

namespace HalfLineMetricConvergenceData

theorem poleEndpoint_redLength_limit_chart_terminal_fderiv
    [ConnectedSpace P.M]
    (Phi : PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A : ℝ}
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (ell : P.M × ℝ → ℝ)
    (hconv : ∀ y ∈ J, ∀ t ∈ Icc 1 2,
      Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) y) t) atTop (𝓝 (ell (y, t))))
    (hsmooth : ∀ n : ℕ, ContMDiff I 𝓘(ℝ) ∞ (fun x => ell (x, θ n)))
    (hsol : ∀ n : ℕ, gradientRicciSoliton (co.gInf (1 - θ n))
      (⟨fun x => ell (x, θ n), hsmooth n⟩ : C^∞⟮I, P.M; ℝ⟯) (1 / θ n))
    (α : P.M) (center : E) {r rMid rOut : ℝ}
    (hr : r < rMid) (hMid : rMid < rOut)
    (hWt : Metric.closedBall center rOut ⊆ (extChartAt I α).target)
    (hWJ : MapsTo (extChartAt I α).symm (Metric.closedBall center rOut) J) :
    (∀ y ∈ Metric.ball center rMid,
      DifferentiableAt ℝ (fun w : E => ell ((extChartAt I α).symm w, 1)) y) ∧
      TendstoUniformlyOn
        (fun n => fderiv ℝ (fun w : E => ell ((extChartAt I α).symm w, θ n)))
        (fderiv ℝ (fun w : E => ell ((extChartAt I α).symm w, 1)))
        atTop (Metric.ball center r) := by
  classical
  have hθpos (n : ℕ) : 1 < θ n := by
    change 1 < 1 + 1 / ((n : ℝ) + 1)
    have h : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hθband (n : ℕ) : θ n ∈ Icc (1 : ℝ) 2 := by
    refine ⟨(hθpos n).le, ?_⟩
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr hn
    change 1 + 1 / ((n : ℝ) + 1) ≤ 2
    linarith
  have hθlim : Tendsto θ atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let fn : ℕ → E → ℝ := fun n w => ell ((extChartAt I α).symm w, θ n)
  let f₁ : E → ℝ := fun w => ell ((extChartAt I α).symm w, 1)
  have hinner : Metric.ball center rMid ⊆ Metric.closedBall center rOut := by
    intro y hy
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hy).trans hMid).le
  have hLL : LocallyLipschitzOn (Metric.closedBall center rOut ×ˢ Icc (1 : ℝ) 2)
      (fun v : E × ℝ => ell ((extChartAt I α).symm v.1, v.2)) :=
    locallyLipschitzOn_poleEndpoint_redLength_limit_chart
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ le_rfl hbase
      rho hrho ell hconv α hWt hWJ
  obtain ⟨Ktime, hKtime⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (s := Metric.closedBall center rOut ×ˢ Icc (1 : ℝ) 2)
    ((isCompact_closedBall center rOut).prod isCompact_Icc) hLL
  have hvalue : TendstoUniformlyOn fn f₁ atTop (Metric.ball center rMid) := by
    have hzero : Tendsto (fun n => (Ktime : ℝ) * dist (1 : ℝ) (θ n)) atTop (𝓝 0) := by
      simpa only [dist_self, mul_zero] using
        (tendsto_const_nhds (x := (Ktime : ℝ))).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).dist hθlim)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hzero.eventually (gt_mem_nhds hε)] with n hn
    intro y hy
    have hv := hKtime.dist_le_mul (y, 1) ⟨hinner hy, by norm_num⟩
      (y, θ n) ⟨hinner hy, hθband n⟩
    have hval : dist (f₁ y) (fn n y) ≤ (Ktime : ℝ) * dist (1 : ℝ) (θ n) := by
      simpa only [fn, f₁, dist_prod_same_left] using hv
    exact hval.trans_lt hn
  obtain ⟨Kgrad, hKgrad⟩ := exists_poleEndpoint_redLength_limit_chart_fderiv_bound
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ le_rfl hbase
      rho hrho ell hconv α center hMid hWt hWJ
  obtain ⟨B, hB⟩ := co.exists_chart_coefficient_bound_on_closed_band Phi
    (by rfl : (Y).D.carrier = Iic 0) (by intro t ht; exact ht)
    α (isCompact_closedBall center rOut) hWt (by norm_num : (1 : ℝ) < 2)
  let L : ℝ≥0 := Kgrad * ∑ k : Fin (Module.finrank ℝ E), ‖chartModelBasis E k‖₊
  let Kbasis : ℝ≥0 := (Module.finrank ℝ E : ℝ≥0) *
    ‖(chartModelBasis E).equivFunL.toContinuousLinearMap‖₊
  let C : ℝ≥0 := (B + B + (Module.finrank ℝ E : ℝ≥0) * B * L) * Kbasis ^ 2
  have hfn (n : ℕ) (y : E) (hy : y ∈ Metric.ball center rMid) :
      ContDiffAt ℝ ∞ (fn n) y := by
    exact (scalarOnE_contDiffOn (I := I) α (hsmooth n)).contDiffAt
      ((isOpen_extChartAt_target (I := I) α).mem_nhds (hWt (hinner hy)))
  have hsecond (n : ℕ) (y : E) (hy : y ∈ Metric.ball center rMid) :
      ‖fderiv ℝ (fderiv ℝ (fn n)) y‖ ≤ (C : ℝ) := by
    let x := (extChartAt I α).symm y
    let f : C^∞⟮I, P.M; ℝ⟯ := ⟨fun x => ell (x, θ n), hsmooth n⟩
    have hyT : y ∈ (extChartAt I α).target := hWt (hinner hy)
    have hx : x ∈ (chartAt H α).source := by
      simpa only [extChartAt_source] using (extChartAt I α).map_target hyT
    have hxy : extChartAt I α x = y := (extChartAt I α).right_inv hyT
    obtain ⟨hG, hQ, hΓ⟩ := hB (θ n) (hθband n) y (hinner hy)
    have hL (k : Fin (Module.finrank ℝ E)) :
        |partialDeriv k (scalarOnE (I := I) α f) (extChartAt I α x)| ≤ (L : ℝ) := by
      rw [hxy]
      change ‖fderiv ℝ (fn n) y (chartModelBasis E k)‖ ≤ (L : ℝ)
      calc
        _ ≤ ‖fderiv ℝ (fn n) y‖ * ‖chartModelBasis E k‖ :=
          (fderiv ℝ (fn n) y).le_opNorm _
        _ ≤ (Kgrad : ℝ) * ‖chartModelBasis E k‖ :=
          mul_le_mul_of_nonneg_right
            (hKgrad (θ n) (hθband n) y (Metric.mem_closedBall.mpr
              (Metric.mem_ball.mp hy).le)) (norm_nonneg _)
        _ ≤ (L : ℝ) := by
          have hk : ‖chartModelBasis E k‖ ≤
              ∑ j : Fin (Module.finrank ℝ E), ‖chartModelBasis E j‖ :=
            Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ k)
          simpa only [L, NNReal.coe_mul, NNReal.coe_sum, coe_nnnorm] using
            mul_le_mul_of_nonneg_left hk Kgrad.coe_nonneg
    have hnorm := gradientRicciSoliton_norm_fderiv_fderiv_scalarOnE_le
      (hsol n) α hx B B B L hG hQ
      (by intro i j k; simpa only [hxy] using hΓ i j k) hL
    rw [hxy] at hnorm
    have hσ : |(1 / θ n) / 2| ≤ (1 : ℝ) := by
      have htn : 0 < θ n := zero_lt_one.trans (hθpos n)
      rw [abs_of_nonneg (by positivity)]
      have h1 : (1 : ℝ) / θ n ≤ 1 := (div_le_one (by linarith [hθpos n])).mpr
        (hθpos n).le
      linarith
    have hT : |(1 / θ n) / 2| * (B : ℝ) + B +
        (Module.finrank ℝ E : ℝ) * B * L ≤
        B + B + (Module.finrank ℝ E : ℝ) * B * L := by
      nlinarith [mul_le_mul_of_nonneg_right hσ B.coe_nonneg]
    refine hnorm.trans ?_
    change _ ≤ ((B : ℝ) + B + (Module.finrank ℝ E : ℝ) * B * L) *
      ((Module.finrank ℝ E : ℝ) *
        ‖(chartModelBasis E).equivFunL.toContinuousLinearMap‖) ^ 2
    exact mul_le_mul_of_nonneg_right hT (sq_nonneg _)
  have hholder (n : ℕ) : HolderOnWith C 1 (fderiv ℝ (fn n))
      (Metric.ball center rMid) := by
    apply LipschitzOnWith.holderOnWith
    apply (convex_ball center rMid).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · intro y hy
      exact ((hfn n y hy).fderiv_right (m := 1) (by decide)).differentiableAt_one
    · intro y hy
      exact_mod_cast hsecond n y hy
  have hdiff : ∀ n, ∀ y ∈ Metric.ball center rMid, DifferentiableAt ℝ (fn n) y :=
    fun n y hy => (hfn n y hy).differentiableAt (by simp)
  have hlimit := differentiableOn_ball_of_tendstoUniformlyOn_of_holder_fderiv
    (by norm_num : (0 : ℝ≥0) < 1) hdiff hholder hvalue
  refine ⟨fun y hy => (hlimit y hy).differentiableAt (Metric.isOpen_ball.mem_nhds hy), ?_⟩
  exact tendstoUniformlyOn_fderiv_ball_of_holderOnWith hr
    (by norm_num : (0 : ℝ≥0) < 1) hdiff hholder hvalue

end HalfLineMetricConvergenceData

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointTerminalFirstDerivative.lean ======
