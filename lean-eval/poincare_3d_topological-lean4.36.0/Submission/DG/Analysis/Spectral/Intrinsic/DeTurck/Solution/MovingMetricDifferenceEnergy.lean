-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricRealization/Positivity/UnitVectorBound.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricPerturbation/Family/SmallC0.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Solution/StrongUniqueness.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Solution/SmoothStrongPair.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Solution/StrongSpectral.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Solution/MovingMetricDifferenceEnergy.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.Positivity.PositiveDefinitePerturbation
import Submission.DG.Geometry.Curvature.Bounds.QuadraticForm
import Submission.DG.Tensor.Multilinear.Curry.FiniteNorm
import Submission.DG.Geometry.Metric.QuadraticBounds.Unit
import Submission.DG.Analysis.Spectral.Intrinsic.MetricPerturbation.Family.Difference
import Submission.DG.Geometry.Metric.Family.Continuity
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.Existence.Quasilinear
import Submission.DG.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.StrongBackwardIdentification
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Regularity.SmoothPaths
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.RHS.Realization.Section
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.SobolevNonlinearity.Basic
import Submission.DG.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothInjectivity
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.Basic
import Submission.DG.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.Decomposition
import Submission.DG.Analysis.ODE.Gronwall.ClosedEdge
import Submission.DG.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CometricSlotPairing
import Submission.DG.Geometry.Metric.Family.TensorNorm
import Submission.DG.Analysis.Integration.Measure.Family.Continuity
import Submission.DG.Analysis.Integration.Measure.Family.LocalVariation
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.DifferenceEnergy
import Submission.DG.Analysis.Spectral.Intrinsic.MetricPerturbation.Difference.TensorFields
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RemainderPolynomial
import Submission.DG.Geometry.Connection.ChartBridge.Metric.InverseGram
import Submission.DG.Geometry.Connection.ChartBridge.Metric.OrthonormalComponents
import Submission.DG.Analysis.Parabolic.DeTurckRicci.Regularity.JointChart
import Submission.DG.Analysis.Parabolic.DeTurckRicci.RHS.Symmetry
import Submission.DG.Tensor.RSTensor.Coordinates.BasisEvaluation
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricDeriv
import Submission.DG.Geometry.Metric.QuadraticBounds.FiniteArrayNorm
import Submission.DG.Geometry.Metric.Family.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricRealization/Positivity/UnitVectorBound.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral.MetricRealization

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Tensor.RSTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem metricCauchySchwarzBound_of_unit_self_bound
    (q : SmoothRiemannianMetric I M)
    (A : ∀ x : M, TangentSpace I x →L[ℝ]
      TangentSpace I x →L[ℝ] ℝ)
    (hsymm : ∀ (x : M) (v w : TangentSpace I x),
      A x v w = A x w v)
    {δ : ℝ}
    (hunit : ∀ (x : M) (u : TangentSpace I x),
      q.inner x u u = 1 → |A x u u| ≤ δ) :
    metricCauchySchwarzBound (I := I) (M := M) q A δ := by
  intro x v w
  let Q : Tensor02At (I := I) (M := M) x :=
    (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).symm
      (biForm₂ToModel (TangentSpace I x) (A x))
  have hQeval (z₁ z₂ : TangentSpace I x) :
      Q (vec2 (I := I) z₁ z₂) = A x z₁ z₂ := by
    change Tensor0SSpace.eval Q (vec2 (I := I) z₁ z₂) = A x z₁ z₂
    rw [Tensor0SSpace.eval_fiber_equiv_symm, biForm₂ToModel_apply]
    rfl
  have hdiag (z : TangentSpace I x) :
      |A x z z| ≤ δ * q.inner x z z := by
    rw [← hQeval z z]
    apply tensor02_quadForm_abs_le_of_unit_bound q Q
    intro u hu
    rw [hQeval u u]
    exact hunit x u hu
  have hpair (u z : TangentSpace I x)
      (hu : q.inner x u u = 1) (hz : q.inner x z z = 1) :
      |A x u z| ≤ δ := by
    have hpolar :
        (4 : ℝ) * A x u z =
          A x (u + z) (u + z) - A x (u - z) (u - z) := by
      simp only [map_add, map_sub, add_apply,
        sub_apply]
      rw [hsymm x z u]
      ring
    have habs :
        |(4 : ℝ) * A x u z| ≤
          |A x (u + z) (u + z)| + |A x (u - z) (u - z)| := by
      rw [hpolar]
      simpa only [sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (A x (u + z) (u + z)) 0
          (A x (u - z) (u - z)))
    have hsum := add_le_add (hdiag (u + z)) (hdiag (u - z))
    have hmetric :
        q.inner x (u + z) (u + z) + q.inner x (u - z) (u - z) = 4 := by
      simp only [map_add, map_sub, add_apply,
        sub_apply]
      rw [q.symm x z u, hu, hz]
      ring
    calc
      |A x u z| = (1 / 4 : ℝ) * |(4 : ℝ) * A x u z| := by
        rw [abs_mul]
        norm_num
        ring
      _ ≤ (1 / 4 : ℝ) *
          (|A x (u + z) (u + z)| + |A x (u - z) (u - z)|) :=
        mul_le_mul_of_nonneg_left habs (by norm_num)
      _ ≤ (1 / 4 : ℝ) *
          (δ * q.inner x (u + z) (u + z) +
            δ * q.inner x (u - z) (u - z)) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = δ := by rw [← mul_add, hmetric]; ring
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hvpos : 0 < q.inner x v v := q.pos x v hv
  have hwpos : 0 < q.inner x w w := q.pos x w hw
  let rv : ℝ := Real.sqrt (q.inner x v v)
  let sw : ℝ := Real.sqrt (q.inner x w w)
  have hrvpos : 0 < rv := by simpa [rv] using Real.sqrt_pos.mpr hvpos
  have hswpos : 0 < sw := by simpa [sw] using Real.sqrt_pos.mpr hwpos
  have hrv_sq : rv * rv = q.inner x v v := by
    simpa [rv, pow_two] using Real.sq_sqrt hvpos.le
  have hsw_sq : sw * sw = q.inner x w w := by
    simpa [sw, pow_two] using Real.sq_sqrt hwpos.le
  let u : TangentSpace I x := rv⁻¹ • v
  let z : TangentSpace I x := sw⁻¹ • w
  have hu : q.inner x u u = 1 := by
    rw [show u = rv⁻¹ • v from rfl, metric_smul2, ← hrv_sq]
    field_simp [hrvpos.ne']
  have hz : q.inner x z z = 1 := by
    rw [show z = sw⁻¹ • w from rfl, metric_smul2, ← hsw_sq]
    field_simp [hswpos.ne']
  have hvscale : rv • u = v := by simp [u, hrvpos.ne']
  have hwscale : sw • z = w := by simp [z, hswpos.ne']
  have hval : A x v w = rv * sw * A x u z := by
    rw [← hvscale, ← hwscale]
    simp [smul_eq_mul]
    ring
  have habsval : |A x v w| = rv * sw * |A x u z| := by
    rw [hval, abs_mul, abs_mul, abs_of_pos hrvpos, abs_of_pos hswpos]
  rw [habsval]
  calc
    rv * sw * |A x u z| ≤ rv * sw * δ :=
      mul_le_mul_of_nonneg_left (hpair u z hu hz)
        (mul_nonneg hrvpos.le hswpos.le)
    _ = δ * Real.sqrt (q.inner x v v) * Real.sqrt (q.inner x w w) := by
      simp only [rv, sw]
      ring

end DifferentialGeometry.Analysis.Spectral.MetricRealization
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricRealization/Positivity/UnitVectorBound.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricPerturbation/Family/SmallC0.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Bundle Filter Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem metricDifference_smallC0
    (g : Real → SmoothRiemannianMetric I M)
    (q : SmoothRiemannianMetric I M) {a b δ : Real}
    (hab : a < b)
    (hcont : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContinuousOn
        (fun p : Real × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ico a b ×ˢ
          (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hga : g a = q) (hδ : 0 < δ) :
    ∃ T : Real, 0 < T ∧ a + T < b ∧
      ∀ t ∈ Set.Icc a (a + T),
        metricCauchySchwarzBound (I := I) (M := M) q
          (ccTensorBilinSymm (I := I) q
            (metricDifferenceCcTensor (I := I) (M := M) q (g t))) δ := by
  let K : Set Real := Set.Ico a b
  have hG : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 K
      (fun t x => metricTensorField (I := I) (g t) x) := by
    apply metricTensorCont_of_chartGram (K := K) g
    intro x₀ i j
    have hincl : Continuous
        (fun p : {t : Real // t ∈ K} × M => ((p.1 : Real), p.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hc : ContinuousOn
        ((fun p : Real × M =>
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g p.1) x₀ p.2 i j) ∘
          (fun p : {t : Real // t ∈ K} × M => ((p.1 : Real), p.2)))
        {p : {t : Real // t ∈ K} × M |
          p.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet} :=
      (hcont x₀ i j).comp hincl.continuousOn
        (fun p hp => ⟨p.1.2, hp⟩)
    exact hc.congr fun _ _ => rfl
  let X := MetricUnitTangent (I := I) (M := M) q
  have hXcompact : IsCompact (Set.univ : Set X) :=
    metricUnit_compact (I := I) (M := M) q
  let : CompactSpace X := ⟨hXcompact⟩
  let bfun : ({t : Real // t ∈ K} × X) → M :=
    fun p => MetricUnitTangent.base (I := I) (M := M) p.2
  let vfun : Fin 2 → (p : {t : Real // t ∈ K} × X) →
      TangentSpace I (bfun p) :=
    fun _ p => MetricUnitTangent.vec (I := I) (M := M) p.2
  have hbfun : Continuous bfun := by
    dsimp [bfun, MetricUnitTangent.base]
    exact (FiberBundle.continuous_proj E (TangentSpace I)).comp
      (continuous_subtype_val.comp continuous_snd)
  have hvfun : ∀ i : Fin 2, Continuous
      (fun p : {t : Real // t ∈ K} × X =>
        TotalSpace.mk' E (E := fun x : M => TangentSpace I x)
          (bfun p) (vfun i p)) := by
    intro i
    exact (continuous_subtype_val.comp continuous_snd :
      Continuous (fun p : {t : Real // t ∈ K} × X =>
        (p.2.1 : TangentBundle I M))).congr fun _ => rfl
  have hEval : Continuous
      (fun p : {t : Real // t ∈ K} × X =>
        (g p.1.1).inner (bfun p) (vfun 0 p) (vfun 1 p)) := by
    have he := hG.eval_continuous
      (P := {t : Real // t ∈ K} × X)
      (τ := fun p => p.1.1) (b := bfun)
      (continuous_subtype_val.comp continuous_fst)
      (fun p => p.1.2) hbfun hvfun
    simpa [metricTensorField_apply, bfun, vfun] using he
  let f : {t : Real // t ∈ K} → X → Real :=
    fun t p =>
      |(g t.1).inner
          (MetricUnitTangent.base (I := I) (M := M) p)
          (MetricUnitTangent.vec (I := I) (M := M) p)
          (MetricUnitTangent.vec (I := I) (M := M) p) -
        q.inner
          (MetricUnitTangent.base (I := I) (M := M) p)
          (MetricUnitTangent.vec (I := I) (M := M) p)
          (MetricUnitTangent.vec (I := I) (M := M) p)|
  have hf : Continuous
      (fun p : {t : Real // t ∈ K} × X => f p.1 p.2) := by
    have hc : Continuous
        (fun p : {t : Real // t ∈ K} × X =>
          |(g p.1.1).inner (bfun p) (vfun 0 p) (vfun 1 p) - (1 : Real)|) :=
      (hEval.sub continuous_const).abs
    simpa [f, bfun, vfun, MetricUnitTangent.unit] using hc
  let ta : {t : Real // t ∈ K} := ⟨a, ⟨le_rfl, hab⟩⟩
  have hfzero : ∀ p : X, f ta p = 0 := by
    intro p
    simp [f, ta, hga]
  have hsmall : ∀ᶠ t in 𝓝 ta, ∀ p : X, f t p < δ := by
    have hsmall' : ∀ᶠ t in 𝓝 ta, ∀ p ∈ (Set.univ : Set X), f t p < δ := by
      apply (isCompact_univ : IsCompact (Set.univ : Set X)).eventually_forall_of_forall_eventually
      intro p _
      exact hf.continuousAt.eventually_lt_const (by simpa only [hfzero p] using hδ)
    simpa only [Set.mem_univ, forall_const] using hsmall'
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  let T : Real := min (b - a) r / 2
  have hmin : 0 < min (b - a) r := lt_min (sub_pos.mpr hab) hr
  have hT : 0 < T := by simp only [T]; positivity
  have hTb : a + T < b := by
    have hle := min_le_left (b - a) r
    dsimp [T]
    nlinarith
  have hTr : T < r := by
    have hle := min_le_right (b - a) r
    dsimp [T]
    nlinarith
  refine ⟨T, hT, hTb, ?_⟩
  intro t ht
  have htK : t ∈ K := ⟨ht.1, lt_of_le_of_lt ht.2 hTb⟩
  let ts : {s : Real // s ∈ K} := ⟨t, htK⟩
  have htsBall : ts ∈ Metric.ball ta r := by
    rw [Metric.mem_ball]
    change dist t a < r
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2, hTr]
  have hunit : ∀ (x : M) (u : TangentSpace I x),
      q.inner x u u = 1 →
        |ccTensorBilinSymm (I := I) q
          (metricDifferenceCcTensor (I := I) (M := M) q (g t)) x u u| ≤ δ := by
    intro x u hu
    let p : X := ⟨(⟨x, u⟩ : TangentBundle I M), hu⟩
    have hs := (hball htsBall) p
    rw [metricDifference_symVal]
    dsimp only [f, ts, p, MetricUnitTangent.base, MetricUnitTangent.vec] at hs
    exact @le_of_lt ℝ Real.partialOrder.toPreorder _ _ hs
  apply metricCauchySchwarzBound_of_unit_self_bound q
    (ccTensorBilinSymm (I := I) q
      (metricDifferenceCcTensor (I := I) (M := M) q (g t)))
    (ccTensorBilinSymm_symm (I := I) q
      (metricDifferenceCcTensor (I := I) (M := M) q (g t)))
    hunit

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem metricCauchySchwarzBound_between_of_reference_bounds
    (q g₀ g₁ : SmoothRiemannianMetric I M) {ε : Real}
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (h₀ : metricCauchySchwarzBound (I := I) (M := M) q
      (ccTensorBilinSymm (I := I) q
        (metricDifferenceCcTensor (I := I) (M := M) q g₀)) ε)
    (h₁ : metricCauchySchwarzBound (I := I) (M := M) q
      (ccTensorBilinSymm (I := I) q
        (metricDifferenceCcTensor (I := I) (M := M) q g₁)) ε) :
    metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀
        (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁))
      (2 * ε / (1 - ε)) := by
  have hden : 0 < 1 - ε := sub_pos.mpr hε₁
  apply metricCauchySchwarzBound_of_unit_self_bound g₀
    (ccTensorBilinSymm (I := I) g₀
      (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁))
    (ccTensorBilinSymm_symm (I := I) g₀
      (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁))
  intro x u hu
  let qu : Real := q.inner x u u
  have hqu : 0 ≤ qu := by
    dsimp only [qu]
    exact DifferentialGeometry.metric_inner_self_nonneg
      (I := I) (M := M) q x u
  have hsqrt : Real.sqrt qu * Real.sqrt qu = qu := by
    rw [← Real.sqrt_mul hqu, Real.sqrt_mul_self hqu]
  have h₀u := h₀ x u u
  have h₁u := h₁ x u u
  rw [metricDifference_symVal (I := I) (M := M)] at h₀u h₁u
  have h₀u' : |g₀.inner x u u - q.inner x u u| ≤ ε * qu := by
    calc
      |g₀.inner x u u - q.inner x u u| ≤
          ε * Real.sqrt qu * Real.sqrt qu := by simpa only [qu] using h₀u
      _ = ε * qu := by nlinarith [hsqrt]
  have h₁u' : |g₁.inner x u u - q.inner x u u| ≤ ε * qu := by
    calc
      |g₁.inner x u u - q.inner x u u| ≤
          ε * Real.sqrt qu * Real.sqrt qu := by simpa only [qu] using h₁u
      _ = ε * qu := by nlinarith [hsqrt]
  have hqcarrier : (1 - ε) * qu ≤ g₀.inner x u u := by
    have hneg := neg_le_of_abs_le h₀u'
    dsimp only [qu] at hneg ⊢
    linarith
  have hqone : qu ≤ 1 / (1 - ε) := by
    apply (le_div_iff₀ hden).2
    simpa only [hu, mul_comm] using hqcarrier
  have htri :
      |g₁.inner x u u - g₀.inner x u u| ≤
        |g₁.inner x u u - q.inner x u u| +
          |g₀.inner x u u - q.inner x u u| := by
    rw [show g₁.inner x u u - g₀.inner x u u =
      (g₁.inner x u u - q.inner x u u) -
        (g₀.inner x u u - q.inner x u u) by ring]
    exact abs_sub _ _
  rw [metricDifference_symVal (I := I) (M := M)]
  calc
    |g₁.inner x u u - g₀.inner x u u| ≤ 2 * ε * qu := by
      calc
        _ ≤ |g₁.inner x u u - q.inner x u u| +
            |g₀.inner x u u - q.inner x u u| := htri
        _ ≤ ε * qu + ε * qu := add_le_add h₁u' h₀u'
        _ = 2 * ε * qu := by ring
    _ ≤ 2 * ε * (1 / (1 - ε)) :=
      mul_le_mul_of_nonneg_left hqone (mul_nonneg (by norm_num) hε₀)
    _ = 2 * ε / (1 - ε) := by ring
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem metricDifference_pair_smallC0
    (g₀ g₁ : Real → SmoothRiemannianMetric I M)
    (q : SmoothRiemannianMetric I M) {a b δ : Real}
    (hab : a < b)
    (hcont₀ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContinuousOn
        (fun p : Real × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₀ p.1) x₀ p.2 i j)
        (Set.Ico a b ×ˢ
          (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hcont₁ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContinuousOn
        (fun p : Real × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (Set.Ico a b ×ˢ
          (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hg₀ : g₀ a = q) (hg₁ : g₁ a = q) (hδ : 0 < δ) :
    ∃ T : Real, 0 < T ∧ a + T < b ∧
      ∀ t ∈ Set.Icc a (a + T),
        metricCauchySchwarzBound (I := I) (M := M) (g₀ t)
          (ccTensorBilinSymm (I := I) (g₀ t)
            (metricDifferenceCcTensor (I := I) (M := M) (g₀ t) (g₁ t))) δ := by
  let ε : Real := δ / (2 + δ)
  have hden : 0 < 2 + δ := by linarith
  have hε : 0 < ε := div_pos hδ hden
  have hεlt : ε < 1 := by
    dsimp only [ε]
    exact (div_lt_one hden).2 (by linarith)
  obtain ⟨T₀, hT₀, hT₀b, hsmall₀⟩ :=
    metricDifference_smallC0 (I := I) (M := M) g₀ q hab hcont₀ hg₀ hε
  obtain ⟨T₁, hT₁, hT₁b, hsmall₁⟩ :=
    metricDifference_smallC0 (I := I) (M := M) g₁ q hab hcont₁ hg₁ hε
  let T : Real := min T₀ T₁
  have hT : 0 < T := by
    dsimp only [T]
    exact lt_min hT₀ hT₁
  have hTb : a + T < b := by
    have hTle : T ≤ T₀ := by exact min_le_left T₀ T₁
    nlinarith
  refine ⟨T, hT, hTb, ?_⟩
  intro t ht
  have ht₀ : t ∈ Set.Icc a (a + T₀) :=
    ⟨ht.1, by
      have hTle : T ≤ T₀ := by exact min_le_left T₀ T₁
      linarith [ht.2, hTle]⟩
  have ht₁ : t ∈ Set.Icc a (a + T₁) :=
    ⟨ht.1, by
      have hTle : T ≤ T₁ := by exact min_le_right T₀ T₁
      linarith [ht.2, hTle]⟩
  have hp := metricCauchySchwarzBound_between_of_reference_bounds (I := I) (M := M) q (g₀ t) (g₁ t)
    hε.le hεlt (hsmall₀ t ht₀) (hsmall₁ t ht₁)
  have hratio : 2 * ε / (1 - ε) = δ := by
    dsimp only [ε]
    field_simp
    ring
  simpa only [hratio] using hp

end DifferentialGeometry.Analysis.Spectral
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricPerturbation/Family/SmallC0.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Solution/StrongUniqueness.lean ======
section


noncomputable section

open Bundle MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [BoundarylessManifold I M] in
theorem mixForce_unique
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {L : ℝ≥0}
    {Nfun : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2) →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hLip : LipschitzWith L Nfun) {C₁ C₂ : ℝ≥0}
    (hsingle : ∀ (u u' : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)),
      ‖Nfun u - Nfun u'‖ ≤
        (C₁ : ℝ) * max
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) u‖
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) u'‖ * ‖u - u'‖ +
          (C₂ : ℝ) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u - u')‖)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsmall :
      (C₁ : ℝ) * Real.sqrt (1 + T) * ρ * (1 + T) +
          (C₂ : ℝ) * (2 * Real.sqrt T) < 1)
    {force₁ force₂ : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T}
    (hball₁ : ‖force₁‖ ≤ ρ) (hball₂ : ‖force₂‖ ≤ ρ)
    (hfix₁ : force₁ = nemytskii (I := I) (M := M) hLip
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
        (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) force₁))
    (hfix₂ : force₂ = nemytskii (I := I) (M := M) hLip
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
        (0 : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) force₂)) :
    force₁ = force₂ := by
  have hdist := nemytskiiMixedForcingMap_dist_le (I := I) (M := M)
    g₀ a hLip hsingle hT hT1 hρ force₁ force₂ hball₁ hball₂
  rw [nemytskiiMixedForcingMap_apply, nemytskiiMixedForcingMap_apply,
    ← hfix₁, ← hfix₂] at hdist
  by_contra hne
  have hnorm : 0 < ‖force₁ - force₂‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hgap : 0 <
      (1 - ((C₁ : ℝ) * Real.sqrt (1 + T) * ρ * (1 + T) +
        (C₂ : ℝ) * (2 * Real.sqrt T))) * ‖force₁ - force₂‖ :=
    mul_pos (sub_pos.mpr hsmall) hnorm
  nlinarith

omit [BoundarylessManifold I M] in
theorem deTurckStrong_unique
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {L : ℝ≥0}
    {Nfun : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2) →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hLip : LipschitzWith L Nfun) {C₁ C₂ : ℝ≥0}
    (hsingle : ∀ (u u' : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)),
      ‖Nfun u - Nfun u'‖ ≤
        (C₁ : ℝ) * max
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) u‖
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) u'‖ * ‖u - u'‖ +
          (C₂ : ℝ) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u - u')‖)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsmall :
      (C₁ : ℝ) * Real.sqrt (1 + T) * ρ * (1 + T) +
          (C₂ : ℝ) * (2 * Real.sqrt T) < 1)
    (force₁ force₂ : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (u₁ u₂ : timeH1 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (field₁ field₂ :
      timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) T)
    (htrace₁ : timeH1.trace0 _ T u₁ = 0)
    (htrace₂ : timeH1.trace0 _ T u₂ = 0)
    (hlink₁ :
      timeL2Inclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
          (show (a : ℝ) ≤ (a : ℝ) + 2 by linarith) field₁ =
        timeH1.toTimeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T u₁)
    (hlink₂ :
      timeL2Inclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
          (show (a : ℝ) ≤ (a : ℝ) + 2 by linarith) field₂ =
        timeH1.toTimeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T u₂)
    (heq₁ : timeH1.timeDeriv _ T u₁ =
      timeScaleLaplacian (I := I) (M := M) (a : ℝ) field₁ + force₁)
    (heq₂ : timeH1.timeDeriv _ T u₂ =
      timeScaleLaplacian (I := I) (M := M) (a : ℝ) field₂ + force₂)
    (hforce₁ : force₁ = nemytskii (I := I) (M := M) hLip field₁)
    (hforce₂ : force₂ = nemytskii (I := I) (M := M) hLip field₂)
    (hball₁ : ‖force₁‖ ≤ ρ) (hball₂ : ‖force₂‖ ≤ ρ) :
    force₁ = force₂ ∧ field₁ = field₂ ∧ u₁ = u₂ := by
  let u₀ : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2) := 0
  have hcompact := tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2
  have htrace₁' : timeH1.trace0 _ T u₁ =
      tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        (show (a : ℝ) ≤ (a : ℝ) + 2 by linarith) u₀ := by
    simpa only [u₀, map_zero] using htrace₁
  have htrace₂' : timeH1.trace0 _ T u₂ =
      tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        (show (a : ℝ) ≤ (a : ℝ) + 2 by linarith) u₀ := by
    simpa only [u₀, map_zero] using htrace₂
  have hfix₁ := strongNemy_fixed (I := I) (M := M) hT hcompact
    u₀ force₁ u₁ field₁ hLip htrace₁' hlink₁ heq₁ hforce₁
  have hfix₂ := strongNemy_fixed (I := I) (M := M) hT hcompact
    u₀ force₂ u₂ field₂ hLip htrace₂' hlink₂ heq₂ hforce₂
  have hforces : force₁ = force₂ :=
    mixForce_unique (I := I) (M := M) g₀ a hLip hsingle hT hT1 hρ hsmall
      hball₁ hball₂ hfix₁ hfix₂
  rcases strongPair_eq_duhamel (I := I) (M := M) hT hcompact
      u₀ force₁ u₁ field₁ htrace₁' hlink₁ heq₁ with ⟨hfield₁, hu₁⟩
  rcases strongPair_eq_duhamel (I := I) (M := M) hT hcompact
      u₀ force₂ u₂ field₂ htrace₂' hlink₂ heq₂ with ⟨hfield₂, hu₂⟩
  refine ⟨hforces, ?_, ?_⟩
  · calc
      field₁ = maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (a : ℝ) hT u₀ force₁ := hfield₁
      _ = maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (a : ℝ) hT u₀ force₂ := by rw [hforces]
      _ = field₂ := hfield₂.symm
  · calc
      u₁ = maximalRegularityDuhamelMap (I := I) (M := M)
          (a : ℝ) hT u₀ force₁ := hu₁
      _ = maximalRegularityDuhamelMap (I := I) (M := M)
          (a : ℝ) hT u₀ force₂ := by rw [hforces]
      _ = u₂ := hu₂.symm

end DifferentialGeometry.Analysis.Spectral

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Solution/StrongUniqueness.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Solution/SmoothStrongPair.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators NNReal

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
theorem smoothHs_zero (g : SmoothRiemannianMetric I M) (sigma : ℝ) :
    smoothCcToTensorHs (I := I) (M := M) g sigma
        (0 : SmoothCcTensor g 0 2) = 0 := by
  refine TensorHs.ext ?_
  funext i
  rw [smoothCcToTensorHs_coeff,
    show SmoothCcTensor.toL2 (0 : SmoothCcTensor g 0 2) = 0 from map_zero _,
    tensorL2Coeff_eq_inner, inner_zero_right, TensorHs.zero_coeff]

theorem exists_pathBall
    (g : SmoothRiemannianMetric I M) (n : ℕ)
    (Phi : ℝ → SmoothCcTensor g 0 2) {S : Set ℝ}
    (hS : IsOpen S) (h0S : (0 : ℝ) ∈ S)
    (hPhi : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun x : M => TensorRSSpace 0 2 I x) p.1
        ((Phi p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ S))
    (hPhi0 : Phi 0 = 0) {R : ℝ} (hR : 0 < R) :
    ∃ T : ℝ, 0 < T ∧ Icc (0 : ℝ) T ⊆ S ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        ‖smoothCcToTensorHs (I := I) (M := M) g (n : ℝ) (Phi t)‖ ≤ R := by
  let F : ℝ → TensorHs (I := I) (M := M) g 0 2 (n : ℝ) := fun t =>
    smoothCcToTensorHs (I := I) (M := M) g (n : ℝ) (Phi t)
  have hFcont : ContinuousAt F 0 :=
    (smoothHs_path_cd (I := I) (M := M) g n Phi hS hPhi).continuousOn.continuousAt
      (hS.mem_nhds h0S)
  have hF0 : F 0 = 0 := by
    simp only [F, hPhi0, smoothHs_zero]
  obtain ⟨rF, hrF, hclose⟩ := Metric.continuousAt_iff.mp hFcont R hR
  obtain ⟨rS, hrS, hballS⟩ := Metric.isOpen_iff.mp hS 0 h0S
  set T : ℝ := min rF rS / 2 with hTdef
  have hmin : 0 < min rF rS := lt_min hrF hrS
  have hT : 0 < T := by rw [hTdef]; positivity
  have hTF : T < rF := by
    rw [hTdef]
    have hle := min_le_left rF rS
    nlinarith
  have hTS : T < rS := by
    rw [hTdef]
    have hle := min_le_right rF rS
    nlinarith
  refine ⟨T, hT, ?_, ?_⟩
  · intro t ht
    apply hballS
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 hTS
  · intro t ht
    have hdist : dist t (0 : ℝ) < rF := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 hTF
    have h := hclose hdist
    rw [hF0, dist_zero_right] at h
    exact h.le

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem smoothPath_strong
    (g : SmoothRiemannianMetric I M) (a : ℝ) {L : ℝ≥0}
    {Nfun : TensorHs (I := I) (M := M) g 0 2 (a + 2) →
      TensorHs (I := I) (M := M) g 0 2 a}
    (hLip : LipschitzWith L Nfun) {T : ℝ}
    (Fhi : ℝ → TensorHs (I := I) (M := M) g 0 2 (a + 2))
    (Flow D : ℝ → TensorHs (I := I) (M := M) g 0 2 a)
    (hhi : ContinuousOn Fhi (Icc (0 : ℝ) T))
    (hD : ContinuousOn D (Icc (0 : ℝ) T))
    (hincl : ∀ t ∈ Icc (0 : ℝ) T,
      tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show a ≤ a + 2 by linarith) (Fhi t) = Flow t)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt Flow (D t) t)
    (hzero : Flow 0 = 0)
    (hpde : ∀ t ∈ Icc (0 : ℝ) T,
      D t = tensorScaleLaplacian (I := I) (M := M) a (Fhi t) + Nfun (Fhi t)) :
    ∃ force : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T,
      ∃ u : timeH1 (TensorHs (I := I) (M := M) g 0 2 a) T,
        ∃ field : timeL2 (TensorHs (I := I) (M := M) g 0 2 (a + 2)) T,
          timeH1.trace0 _ T u = 0 ∧
          timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              (show a ≤ a + 2 by linarith) field =
            timeH1.toTimeL2 (TensorHs (I := I) (M := M) g 0 2 a) T u ∧
          timeH1.timeDeriv _ T u =
            timeScaleLaplacian (I := I) (M := M) a field + force ∧
          force = nemytskii (I := I) (M := M) hLip field ∧
          (field : ℝ → TensorHs (I := I) (M := M) g 0 2 (a + 2))
            =ᵐ[timeMeasure T] Fhi ∧
          (force : ℝ → TensorHs (I := I) (M := M) g 0 2 a)
            =ᵐ[timeMeasure T] (fun t => Nfun (Fhi t)) ∧
          ∀ t ∈ Icc (0 : ℝ) T, u.toFun t = Flow t := by
  have hNcont : ContinuousOn (fun t => Nfun (Fhi t)) (Icc (0 : ℝ) T) :=
    hLip.continuous.comp_continuousOn hhi
  let field : timeL2 (TensorHs (I := I) (M := M) g 0 2 (a + 2)) T :=
    DifferentialGeometry.Analysis.Parabolic.TimeSobolev.ofContinuousOn hhi
  let force : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T :=
    DifferentialGeometry.Analysis.Parabolic.TimeSobolev.ofContinuousOn hNcont
  let derivL2 : timeL2 (TensorHs (I := I) (M := M) g 0 2 a) T :=
    DifferentialGeometry.Analysis.Parabolic.TimeSobolev.ofContinuousOn hD
  let u : timeH1 (TensorHs (I := I) (M := M) g 0 2 a) T :=
    timeH1.mk (Flow 0) derivL2
  have htoFun : ∀ t ∈ Icc (0 : ℝ) T, u.toFun t = Flow t := by
    intro t ht
    have hzeroMem : (0 : ℝ) ∈ Icc (0 : ℝ) T :=
      ⟨le_rfl, le_trans ht.1 ht.2⟩
    have hrep : (derivL2 : ℝ → TensorHs (I := I) (M := M) g 0 2 a)
        =ᵐ[timeMeasure T] D := by
      simpa only [derivL2] using
        DifferentialGeometry.Analysis.Parabolic.TimeSobolev.coeFn_ofContinuousOn hD
    have hrepVol : ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) T → derivL2 s = D s :=
      (ae_restrict_iff' measurableSet_Icc).1 hrep
    have hintEq : (∫ s in (0 : ℝ)..t, derivL2 s) = ∫ s in (0 : ℝ)..t, D s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hrepVol] with s hs hsI
      exact hs ((Set.uIoc_subset_uIcc).trans
        (uIcc_subset_Icc hzeroMem ht) hsI)
    have hDint : IntegrableOn D (Icc (0 : ℝ) T) volume :=
      (DifferentialGeometry.Analysis.Parabolic.TimeSobolev.memLp_of_continuousOn
        hD).integrable (by norm_num)
    have hint : IntervalIntegrable D volume 0 t :=
      MeasureTheory.IntegrableOn.intervalIntegrable
        (hDint.mono_set (uIcc_subset_Icc hzeroMem ht))
    have hFTC : (∫ s in (0 : ℝ)..t, D s) = Flow t - Flow 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hderiv s ((uIcc_subset_Icc hzeroMem ht) hs)) hint
    simp only [u, timeH1.toFun_apply, timeH1.initial_mk, timeH1.deriv_mk]
    rw [hintEq, hFTC]
    abel
  have hfieldRep : (field : ℝ → TensorHs (I := I) (M := M) g 0 2 (a + 2))
      =ᵐ[timeMeasure T] Fhi := by
    simpa only [field] using
      DifferentialGeometry.Analysis.Parabolic.TimeSobolev.coeFn_ofContinuousOn hhi
  have hforceRep : (force : ℝ → TensorHs (I := I) (M := M) g 0 2 a)
      =ᵐ[timeMeasure T] fun t => Nfun (Fhi t) := by
    simpa only [force] using
      DifferentialGeometry.Analysis.Parabolic.TimeSobolev.coeFn_ofContinuousOn hNcont
  refine ⟨force, u, field, ?_, ?_, ?_, ?_, hfieldRep, hforceRep, htoFun⟩
  · simpa only [u, timeH1.trace0_mk] using hzero
  · refine Lp.ext ?_
    have hinclAE :
        ⇑(timeL2Inclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show a ≤ a + 2 by linarith) field) =ᵐ[timeMeasure T]
          fun t => tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show a ≤ a + 2 by linarith) (field t) :=
      (tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        (show a ≤ a + 2 by linarith)).coeFn_compLpL
          (p := 2) (μ := timeMeasure T) field
    have huAE :
        ⇑(timeH1.toTimeL2 (TensorHs (I := I) (M := M) g 0 2 a) T u)
            =ᵐ[timeMeasure T] u.toFun := by
      rw [timeH1.toTimeL2_apply, timeH1.toFunL2]
      exact DifferentialGeometry.Analysis.Parabolic.TimeSobolev.coeFn_ofContinuousOn
        u.continuousOn_toFun
    have hmem : ∀ᵐ t ∂(timeMeasure T), t ∈ Icc (0 : ℝ) T :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hinclAE, hfieldRep, huAE, hmem] with t hit hft hut ht
    rw [hit, hft, hut, hincl t ht, htoFun t ht]
  · refine Lp.ext ?_
    have hderivAE :
        ⇑(timeH1.timeDeriv (TensorHs (I := I) (M := M) g 0 2 a) T u)
            =ᵐ[timeMeasure T] D := by
      simpa only [u, derivL2, timeH1.timeDeriv_mk] using
        DifferentialGeometry.Analysis.Parabolic.TimeSobolev.coeFn_ofContinuousOn hD
    have hLap := timeScaleLaplacian_coeFn (I := I) (M := M) (τ := a) field
    have hadd := Lp.coeFn_add
      (timeScaleLaplacian (I := I) (M := M) a field) force
    have hmem : ∀ᵐ t ∂(timeMeasure T), t ∈ Icc (0 : ℝ) T :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hderivAE, hfieldRep, hforceRep, hLap, hadd, hmem]
      with t hdt hft hnft hLapt haddt ht
    rw [hdt, haddt, Pi.add_apply, hLapt, hft, hnft, hpde t ht]
  · refine Lp.ext ?_
    have hNemy := nemytskii_coeFn (I := I) (M := M) hLip field
    filter_upwards [hforceRep, hfieldRep, hNemy] with t hft hhit hNt
    rw [hft, hNt, hhit]

def deTurckRHSBase (g₀ g_bg : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T) δ) : SmoothCcTensor g₀ 0 2 where
  toSection :=
    (deTurckRHSSection (I := I) g_bg
      (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ)).toSection
  hasCompactSupport :=
    (deTurckRHSSection (I := I) g_bg
      (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ)).hasCompactSupport

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem metricDifference_pde
    (q g_bg : SmoothRiemannianMetric I M)
    (G : ℝ → SmoothRiemannianMetric I M) {T δ : ℝ} (hδ_lt : δ < 1)
    (hsmall : ∀ t ∈ Icc (0 : ℝ) T,
      metricCauchySchwarzBound (I := I) (M := M) q
        (ccTensorBilinSymm (I := I) q
          (metricDifferenceCcTensor (I := I) (M := M) q (G t))) δ)
    (hPDE : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      ∀ v w : TangentSpace I x,
        HasDerivAt (fun tau => (G tau).inner x v w)
          (deTurckRicciRHS (I := I) g_bg (G t) x v w) t) :
    ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T), ∀ x : M, ∀ slots : Fin 2 → E,
      HasDerivAt
        (fun tau => unitModel (I := I) (M := M) q 2
          (metricDifferenceCcTensor (I := I) (M := M) q (G tau)) x slots)
        (unitModel (I := I) (M := M) q 2
          (deTurckRHSBase (I := I) (M := M) q g_bg
            (metricDifferenceCcTensor (I := I) (M := M) q (G t)) hδ_lt
            (hsmall t ht)) x slots) t := by
  intro t ht x slots
  have hder := (hPDE t ht x (slots 0) (slots 1)).sub_const
    (q.inner x (slots 0) (slots 1))
  have hrhs :
      unitModel (I := I) (M := M) q 2
          (deTurckRHSBase (I := I) (M := M) q g_bg
            (metricDifferenceCcTensor (I := I) (M := M) q (G t)) hδ_lt
            (hsmall t ht)) x slots =
        deTurckRicciRHS (I := I) g_bg (G t) x (slots 0) (slots 1) := by
    have hunit := unitModel_of_deTurckRHSSection_realize
      (I := I) (M := M) q g_bg
      (metricDifferenceCcTensor (I := I) (M := M) q (G t)) hδ_lt
      (hsmall t ht)
      (deTurckRHSBase (I := I) (M := M) q g_bg
        (metricDifferenceCcTensor (I := I) (M := M) q (G t)) hδ_lt
        (hsmall t ht)) rfl x slots
    rw [realize_metricDifference (I := I) (M := M) q (G t) hδ_lt
      (hsmall t ht)] at hunit
    exact hunit
  rw [hrhs]
  simpa only [metricDifference_unit] using hder

omit [SigmaCompactSpace M] in
theorem rhsBase_eq_lap_rem (g₀ g_bg : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T) δ) :
    deTurckRHSBase (I := I) (M := M) g₀ g_bg T hδ_lt hδ =
      rawTensorConnLapSmooth (I := I) g₀ 0 2 T +
        deTurckSmoothRemainder (I := I) g₀ g_bg T hδ_lt hδ := by
  unfold deTurckRHSBase deTurckSmoothRemainder
  abel

theorem smoothLap_coeff (g₀ : SmoothRiemannianMetric I M) (σ : ℝ)
    (T : SmoothCcTensor g₀ 0 2)
    (i : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
      (I := I) (M := M) g₀ 0 2) :
    (smoothCcToTensorHs (I := I) (M := M) g₀ σ
        (rawTensorConnLapSmooth (I := I) g₀ 0 2 T)).coeff i =
      -(DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx.lambda
        (I := I) (M := M) i) *
        (smoothCcToTensorHs (I := I) (M := M) g₀ σ T).coeff i := by
  classical
  have hdiag := tensorL2Coeff_ofCompact_oneMinusConnLapSmoothIter
    (I := I) (M := M) g₀
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2) T i 1
  have hiter1 : oneMinusConnLapSmoothIter (I := I) g₀ 0 2 1 T =
      oneMinusConnLapSmooth (I := I) g₀ 0 2 T := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, oneMinusConnLapSmoothIter_succ,
      oneMinusConnLapSmoothIter_zero]
  have hsub : SmoothCcTensor.toL2 (oneMinusConnLapSmooth (I := I) g₀ 0 2 T) =
      SmoothCcTensor.toL2 T -
        SmoothCcTensor.toL2 (rawTensorConnLapSmooth (I := I) g₀ 0 2 T) := by
    unfold oneMinusConnLapSmooth
    exact map_sub _ _ _
  rw [hiter1, hsub] at hdiag
  rw [tensorL2Coeff_eq_inner, inner_sub_right, ← tensorL2Coeff_eq_inner,
    ← tensorL2Coeff_eq_inner] at hdiag
  rw [smoothCcToTensorHs_coeff, smoothCcToTensorHs_coeff]
  rw [pow_one] at hdiag
  linear_combination -hdiag

theorem smoothLap_eq_scale (g₀ : SmoothRiemannianMetric I M) (σ : ℝ)
    (T : SmoothCcTensor g₀ 0 2) :
    tensorScaleLaplacian (I := I) (M := M) σ
        (smoothCcToTensorHs (I := I) (M := M) g₀ (σ + 2) T) =
      smoothCcToTensorHs (I := I) (M := M) g₀ σ
        (rawTensorConnLapSmooth (I := I) g₀ 0 2 T) := by
  refine TensorHs.ext ?_
  funext i
  rw [tensorScaleLaplacian_coeff, smoothLap_coeff]
  rfl

theorem smoothRem_eq_N (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T) δ) :
    smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ)
        (deTurckSmoothRemainder (I := I) g₀ g_bg T hδ_lt hδ) =
      deTurckSmoothRemainderTensorHs (I := I) (M := M) g₀ g_bg a T hδ_lt hδ := by
  refine TensorHs.ext ?_
  funext i
  rfl

theorem smoothGeom_strong
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {L : ℝ≥0}
    (hLip : LipschitzWith L
      (deTurckSobolevNonlinearitySymm (I := I) (M := M) g₀ g_bg a))
    {T : ℝ} (Phi : ℝ → SmoothCcTensor g₀ 0 2) {S : Set ℝ}
    (hS : IsOpen S) (hIcc : Icc (0 : ℝ) T ⊆ S)
    (hPhi : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun x : M => TensorRSSpace 0 2 I x) p.1
        ((Phi p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ S))
    (hPhi0 : Phi 0 = 0) {δ : ℝ} (hδ_lt : δ < 1)
    (hsmall : ∀ t ∈ Icc (0 : ℝ) T,
      metricCauchySchwarzBound (I := I) (M := M) g₀
        (ccTensorBilinSymm (I := I) g₀ (Phi t)) δ)
    (hsymm : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      ∀ v w : TangentSpace I x,
        smoothCcTensorBilinForm (I := I) g₀ (Phi t) x v w =
          smoothCcTensorBilinForm (I := I) g₀ (Phi t) x w v)
    (hball : ∀ t ∈ Icc (0 : ℝ) T,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) (Phi t)‖ ≤
        (Classical.choose
          (exists_deTurckSobolev_fiber_bound_on_ball_of_supercritical (I := I) (M := M) g₀ a ha_super)).1)
    (hPDE : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T), ∀ x : M,
      ∀ slots : Fin 2 → E,
        HasDerivAt
          (fun tau => unitModel (I := I) (M := M) g₀ 2 (Phi tau) x slots)
          (unitModel (I := I) (M := M) g₀ 2
            (deTurckRHSBase (I := I) (M := M) g₀ g_bg (Phi t) hδ_lt
              (hsmall t ht)) x slots) t) :
    ∃ force : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T,
      ∃ u : timeH1 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T,
        ∃ field : timeL2
            (TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) T,
          timeH1.trace0 _ T u = 0 ∧
          timeL2Inclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) ≤ (a : ℝ) + 2 by linarith) field =
            timeH1.toTimeL2
              (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T u ∧
          timeH1.timeDeriv _ T u =
            timeScaleLaplacian (I := I) (M := M) (a : ℝ) field + force ∧
          force = nemytskii (I := I) (M := M) hLip field ∧
          (field : ℝ → TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))
            =ᵐ[timeMeasure T] (fun t => smoothCcToTensorHs (I := I) (M := M)
              g₀ ((a : ℝ) + 2) (Phi t)) ∧
          (force : ℝ → TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ))
            =ᵐ[timeMeasure T] (fun t =>
              deTurckSobolevNonlinearitySymm (I := I) (M := M) g₀ g_bg a
                (smoothCcToTensorHs (I := I) (M := M) g₀
                  ((a : ℝ) + 2) (Phi t))) ∧
          ∀ t ∈ Icc (0 : ℝ) T,
            u.toFun t = smoothCcToTensorHs (I := I) (M := M)
              g₀ (a : ℝ) (Phi t) := by
  obtain ⟨dPhi, hdPhi, hcomp, hHs⟩ :=
    smoothHs_deriv (I := I) (M := M) g₀ Phi hS hPhi
  have hdPhi_eq : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      dPhi t = deTurckRHSBase (I := I) (M := M) g₀ g_bg (Phi t)
        hδ_lt (hsmall t ht) := by
    intro t ht
    refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀ (fun x => ?_)
    apply ContinuousMultilinearMap.ext
    intro slots
    change unitModel (I := I) (M := M) g₀ 2 (dPhi t) x slots =
      unitModel (I := I) (M := M) g₀ 2
        (deTurckRHSBase (I := I) (M := M) g₀ g_bg (Phi t) hδ_lt
          (hsmall t ht)) x slots
    exact (hcomp t (hIcc ht) x (unitTensor (I := I) (M := M) x) slots).unique
      (hPDE t ht x slots)
  have hhi : ContinuousOn
      (fun t => smoothCcToTensorHs (I := I) (M := M) g₀
        ((a : ℝ) + 2) (Phi t)) (Icc (0 : ℝ) T) := by
    have hcd := smoothHs_path_cd (I := I) (M := M) g₀ (a + 2) Phi hS hPhi
    have hcast : ((a + 2 : ℕ) : ℝ) = (a : ℝ) + 2 := by push_cast; ring
    rw [hcast] at hcd
    exact hcd.continuousOn.mono hIcc
  have hD : ContinuousOn
      (fun t => smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ) (dPhi t))
      (Icc (0 : ℝ) T) :=
    (smoothHs_path_cd (I := I) (M := M) g₀ a dPhi hS hdPhi).continuousOn.mono hIcc
  have hincl : ∀ t ∈ Icc (0 : ℝ) T,
      tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
          (show (a : ℝ) ≤ (a : ℝ) + 2 by linarith)
          (smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) (Phi t)) =
        smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ) (Phi t) := by
    intro t _
    exact tensorHsInclusion_smoothCcToTensorHs (I := I) (M := M) g₀
      (show (a : ℝ) ≤ (a : ℝ) + 2 by linarith) (Phi t)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt
        (fun tau => smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ) (Phi tau))
        (smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ) (dPhi t)) t := by
    intro t ht
    exact hHs a t (hIcc ht)
  have hzero : smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ) (Phi 0) = 0 := by
    rw [hPhi0]
    refine TensorHs.ext ?_
    funext i
    rw [smoothCcToTensorHs_coeff,
      show SmoothCcTensor.toL2 (0 : SmoothCcTensor g₀ 0 2) = 0 from map_zero _,
      tensorL2Coeff_eq_inner, inner_zero_right, TensorHs.zero_coeff]
  have hpde : ∀ t ∈ Icc (0 : ℝ) T,
      smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ) (dPhi t) =
        tensorScaleLaplacian (I := I) (M := M) (a : ℝ)
            (smoothCcToTensorHs (I := I) (M := M) g₀
              ((a : ℝ) + 2) (Phi t)) +
          deTurckSobolevNonlinearitySymm (I := I) (M := M) g₀ g_bg a
            (smoothCcToTensorHs (I := I) (M := M) g₀
              ((a : ℝ) + 2) (Phi t)) := by
    intro t ht
    have hN := deTurckSobolevNHa2Symm_eq_smoothN_of_symm
      (I := I) (M := M) g₀ g_bg a ha_super (Phi t) hδ_lt (hsmall t ht)
        (hsymm t ht) (hball t ht)
    calc
      smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ) (dPhi t) =
          smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ)
            (deTurckRHSBase (I := I) (M := M) g₀ g_bg (Phi t)
              hδ_lt (hsmall t ht)) := by rw [hdPhi_eq t ht]
      _ = smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ)
            (rawTensorConnLapSmooth (I := I) g₀ 0 2 (Phi t) +
              deTurckSmoothRemainder (I := I) g₀ g_bg (Phi t)
                hδ_lt (hsmall t ht)) := by rw [rhsBase_eq_lap_rem]
      _ = smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ)
            (rawTensorConnLapSmooth (I := I) g₀ 0 2 (Phi t)) +
          smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ)
            (deTurckSmoothRemainder (I := I) g₀ g_bg (Phi t)
              hδ_lt (hsmall t ht)) :=
        smoothCcToTensorHs_add (I := I) (M := M) g₀ (a : ℝ) _ _
      _ = tensorScaleLaplacian (I := I) (M := M) (a : ℝ)
            (smoothCcToTensorHs (I := I) (M := M) g₀
              ((a : ℝ) + 2) (Phi t)) +
          deTurckSmoothRemainderTensorHs (I := I) (M := M) g₀ g_bg a (Phi t)
            hδ_lt (hsmall t ht) := by
        rw [← smoothLap_eq_scale, smoothRem_eq_N]
      _ = tensorScaleLaplacian (I := I) (M := M) (a : ℝ)
            (smoothCcToTensorHs (I := I) (M := M) g₀
              ((a : ℝ) + 2) (Phi t)) +
          deTurckSobolevNonlinearitySymm (I := I) (M := M) g₀ g_bg a
            (smoothCcToTensorHs (I := I) (M := M) g₀
              ((a : ℝ) + 2) (Phi t)) := by rw [hN]
  exact smoothPath_strong (I := I) (M := M) g₀ (a : ℝ) hLip
    (fun t => smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) (Phi t))
    (fun t => smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ) (Phi t))
    (fun t => smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ) (dPhi t))
    hhi hD hincl hderiv hzero hpde

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
theorem exists_pathNBound
    (g : SmoothRiemannianMetric I M) (a : ℝ) {L : ℝ≥0}
    {Nfun : TensorHs (I := I) (M := M) g 0 2 (a + 2) →
      TensorHs (I := I) (M := M) g 0 2 a}
    (hLip : LipschitzWith L Nfun) {T : ℝ} (hT : 0 ≤ T)
    (Fhi : ℝ → TensorHs (I := I) (M := M) g 0 2 (a + 2))
    (hFhi : ContinuousOn Fhi (Icc (0 : ℝ) T)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) T, ‖Nfun (Fhi t)‖ ≤ B := by
  have hcont : ContinuousOn (fun t => ‖Nfun (Fhi t)‖) (Icc (0 : ℝ) T) :=
    (hLip.continuous.comp_continuousOn hFhi).norm
  obtain ⟨t₀, _ht₀, ht₀max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) hcont
  exact ⟨‖Nfun (Fhi t₀)‖, norm_nonneg _, fun t ht => ht₀max ht⟩

theorem exists_mixBudget (C₁ C₂ : ℝ≥0) {B : ℝ} (hB : 0 ≤ B) :
    ∃ ρ T₀ : ℝ, 0 < ρ ∧ 0 < T₀ ∧
      ∀ {T : ℝ}, 0 < T → T ≤ T₀ →
        T ≤ 1 ∧ Real.sqrt T * B ≤ ρ ∧
          (C₁ : ℝ) * Real.sqrt (1 + T) * ρ * (1 + T) +
              (C₂ : ℝ) * (2 * Real.sqrt T) < 1 := by
  set ρ : ℝ := 1 / (16 * ((C₁ : ℝ) + 1)) with hρdef
  have hρpos : 0 < ρ := by rw [hρdef]; positivity
  set T₀ : ℝ := min 1 (min (1 / (64 * ((C₂ : ℝ) + 1) ^ 2))
    ((ρ / (2 * (B + 1))) ^ 2)) with hT₀def
  have hT₀pos : 0 < T₀ := by
    refine lt_min one_pos (lt_min ?_ ?_)
    · positivity
    · have : 0 < ρ / (2 * (B + 1)) := by positivity
      positivity
  refine ⟨ρ, T₀, hρpos, hT₀pos, ?_⟩
  intro T hT hTT₀
  have hT1 : T ≤ 1 := le_trans hTT₀ (by rw [hT₀def]; exact min_le_left _ _)
  have hTlo : T ≤ 1 / (64 * ((C₂ : ℝ) + 1) ^ 2) :=
    le_trans hTT₀ (by
      rw [hT₀def]
      exact le_trans (min_le_right _ _) (min_le_left _ _))
  have hTstay : T ≤ (ρ / (2 * (B + 1))) ^ 2 :=
    le_trans hTT₀ (by
      rw [hT₀def]
      exact le_trans (min_le_right _ _) (min_le_right _ _))
  have hsqrtTstay : Real.sqrt T ≤ ρ / (2 * (B + 1)) := by
    rw [show ρ / (2 * (B + 1)) =
      Real.sqrt ((ρ / (2 * (B + 1))) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hTstay
  have hforce : Real.sqrt T * B ≤ ρ := by
    calc
      Real.sqrt T * B ≤ (ρ / (2 * (B + 1))) * B :=
        mul_le_mul_of_nonneg_right hsqrtTstay hB
      _ ≤ (ρ / (2 * (B + 1))) * (B + 1) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ρ / 2 := by
        have hne : B + 1 ≠ 0 := by positivity
        field_simp
      _ ≤ ρ := by linarith
  have h1T : (1 : ℝ) + T ≤ 2 := by linarith
  have hsqrt1T : Real.sqrt (1 + T) ≤ 1 + T := by
    have h1le : (1 : ℝ) ≤ 1 + T := by linarith
    calc
      Real.sqrt (1 + T) ≤ Real.sqrt ((1 + T) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1 + T)])
      _ = 1 + T := Real.sqrt_sq (by linarith)
  have harm1 :
      (C₁ : ℝ) * Real.sqrt (1 + T) * ρ * (1 + T) ≤ 1 / 4 := by
    have hle :
        (C₁ : ℝ) * Real.sqrt (1 + T) * ρ * (1 + T) ≤
          (C₁ : ℝ) * 2 * ρ * 2 := by
      have hsqrt2 : Real.sqrt (1 + T) ≤ 2 := le_trans hsqrt1T h1T
      have h0 : (0 : ℝ) ≤ 1 + T := by linarith
      have hC₁ : (0 : ℝ) ≤ (C₁ : ℝ) := C₁.coe_nonneg
      gcongr
    refine le_trans hle ?_
    rw [hρdef]
    rw [show (C₁ : ℝ) * 2 * (1 / (16 * ((C₁ : ℝ) + 1))) * 2 =
      (C₁ : ℝ) / ((C₁ : ℝ) + 1) * (4 / 16) by field_simp; ring]
    have hfrac : (C₁ : ℝ) / ((C₁ : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [C₁.coe_nonneg]
    nlinarith [hfrac,
      div_nonneg C₁.coe_nonneg (by positivity : (0 : ℝ) ≤ (C₁ : ℝ) + 1)]
  have hsqrtT : Real.sqrt T ≤ 1 / (8 * ((C₂ : ℝ) + 1)) := by
    rw [show (1 : ℝ) / (8 * ((C₂ : ℝ) + 1)) =
      Real.sqrt ((1 / (8 * ((C₂ : ℝ) + 1))) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt (le_trans hTlo ?_)
    rw [div_pow, one_pow, mul_pow]
    norm_num
  have harm2 : (C₂ : ℝ) * (2 * Real.sqrt T) ≤ 1 / 4 := by
    have hC₂ : (0 : ℝ) ≤ (C₂ : ℝ) := C₂.coe_nonneg
    calc
      (C₂ : ℝ) * (2 * Real.sqrt T) = 2 * (C₂ : ℝ) * Real.sqrt T := by ring
      _ ≤ 2 * (C₂ : ℝ) * (1 / (8 * ((C₂ : ℝ) + 1))) := by
        exact mul_le_mul_of_nonneg_left hsqrtT (by positivity)
      _ = (C₂ : ℝ) / ((C₂ : ℝ) + 1) * (1 / 4) := by
        have hne : (C₂ : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      _ ≤ 1 / 4 := by
        have hfrac : (C₂ : ℝ) / ((C₂ : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        nlinarith [hfrac,
          div_nonneg hC₂ (by positivity : (0 : ℝ) ≤ (C₂ : ℝ) + 1)]
  exact ⟨hT1, hforce, by linarith⟩

theorem smoothGeom_unique
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a)
    {L C₁ C₂ : ℝ≥0}
    (hLip : LipschitzWith L
      (deTurckSobolevNonlinearitySymm (I := I) (M := M) g₀ g_bg a))
    (hsingle : ∀ (v v' :
      TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)),
      ‖deTurckSobolevNonlinearitySymm (I := I) (M := M) g₀ g_bg a v -
          deTurckSobolevNonlinearitySymm (I := I) (M := M) g₀ g_bg a v'‖ ≤
        (C₁ : ℝ) * max
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) v‖
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) v'‖ * ‖v - v'‖ +
          (C₂ : ℝ) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (v - v')‖)
    {T ρ B : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hρ : 0 ≤ ρ)
    (hB : 0 ≤ B) (hforceBudget : Real.sqrt T * B ≤ ρ)
    (hcontract :
      (C₁ : ℝ) * Real.sqrt (1 + T) * ρ * (1 + T) +
          (C₂ : ℝ) * (2 * Real.sqrt T) < 1)
    (Phi₁ Phi₂ : ℝ → SmoothCcTensor g₀ 0 2) {S : Set ℝ}
    (hS : IsOpen S) (hIcc : Icc (0 : ℝ) T ⊆ S)
    (hPhi₁ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun x : M => TensorRSSpace 0 2 I x) p.1
        ((Phi₁ p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ S))
    (hPhi₂ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun x : M => TensorRSSpace 0 2 I x) p.1
        ((Phi₂ p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ S))
    (hPhi₁0 : Phi₁ 0 = 0) (hPhi₂0 : Phi₂ 0 = 0)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hsmall₁ : ∀ t ∈ Icc (0 : ℝ) T,
      metricCauchySchwarzBound (I := I) (M := M) g₀
        (ccTensorBilinSymm (I := I) g₀ (Phi₁ t)) δ)
    (hsmall₂ : ∀ t ∈ Icc (0 : ℝ) T,
      metricCauchySchwarzBound (I := I) (M := M) g₀
        (ccTensorBilinSymm (I := I) g₀ (Phi₂ t)) δ)
    (hsymm₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      ∀ v w : TangentSpace I x,
        smoothCcTensorBilinForm (I := I) g₀ (Phi₁ t) x v w =
          smoothCcTensorBilinForm (I := I) g₀ (Phi₁ t) x w v)
    (hsymm₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      ∀ v w : TangentSpace I x,
        smoothCcTensorBilinForm (I := I) g₀ (Phi₂ t) x v w =
          smoothCcTensorBilinForm (I := I) g₀ (Phi₂ t) x w v)
    (hball₁ : ∀ t ∈ Icc (0 : ℝ) T,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) (Phi₁ t)‖ ≤
        (Classical.choose
          (exists_deTurckSobolev_fiber_bound_on_ball_of_supercritical (I := I) (M := M) g₀ a ha_super)).1)
    (hball₂ : ∀ t ∈ Icc (0 : ℝ) T,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) (Phi₂ t)‖ ≤
        (Classical.choose
          (exists_deTurckSobolev_fiber_bound_on_ball_of_supercritical (I := I) (M := M) g₀ a ha_super)).1)
    (hPDE₁ : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T), ∀ x : M,
      ∀ slots : Fin 2 → E,
        HasDerivAt
          (fun tau => unitModel (I := I) (M := M) g₀ 2 (Phi₁ tau) x slots)
          (unitModel (I := I) (M := M) g₀ 2
            (deTurckRHSBase (I := I) (M := M) g₀ g_bg (Phi₁ t) hδ_lt
              (hsmall₁ t ht)) x slots) t)
    (hPDE₂ : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T), ∀ x : M,
      ∀ slots : Fin 2 → E,
        HasDerivAt
          (fun tau => unitModel (I := I) (M := M) g₀ 2 (Phi₂ tau) x slots)
          (unitModel (I := I) (M := M) g₀ 2
            (deTurckRHSBase (I := I) (M := M) g₀ g_bg (Phi₂ t) hδ_lt
              (hsmall₂ t ht)) x slots) t)
    (hNbound₁ : ∀ t ∈ Icc (0 : ℝ) T,
      ‖deTurckSobolevNonlinearitySymm (I := I) (M := M) g₀ g_bg a
        (smoothCcToTensorHs (I := I) (M := M) g₀
          ((a : ℝ) + 2) (Phi₁ t))‖ ≤ B)
    (hNbound₂ : ∀ t ∈ Icc (0 : ℝ) T,
      ‖deTurckSobolevNonlinearitySymm (I := I) (M := M) g₀ g_bg a
        (smoothCcToTensorHs (I := I) (M := M) g₀
          ((a : ℝ) + 2) (Phi₂ t))‖ ≤ B) :
    ∀ t ∈ Icc (0 : ℝ) T, Phi₁ t = Phi₂ t := by
  rcases smoothGeom_strong (I := I) (M := M) g₀ g_bg a ha_super hLip
      Phi₁ hS hIcc hPhi₁ hPhi₁0 hδ_lt hsmall₁ hsymm₁ hball₁ hPDE₁ with
    ⟨force₁, u₁, field₁, htrace₁, hlink₁, heq₁, hforce₁,
      _hfieldRep₁, hforceRep₁, hpath₁⟩
  rcases smoothGeom_strong (I := I) (M := M) g₀ g_bg a ha_super hLip
      Phi₂ hS hIcc hPhi₂ hPhi₂0 hδ_lt hsmall₂ hsymm₂ hball₂ hPDE₂ with
    ⟨force₂, u₂, field₂, htrace₂, hlink₂, heq₂, hforce₂,
      _hfieldRep₂, hforceRep₂, hpath₂⟩
  have hmem : ∀ᵐ t ∂(timeMeasure T), t ∈ Icc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Icc
  have hforceBall₁ : ‖force₁‖ ≤ ρ := by
    refine le_trans (timeL2_norm_le_of_ae_bound force₁ hB ?_) hforceBudget
    filter_upwards [hforceRep₁, hmem] with t hrep ht
    rw [hrep]
    exact hNbound₁ t ht
  have hforceBall₂ : ‖force₂‖ ≤ ρ := by
    refine le_trans (timeL2_norm_le_of_ae_bound force₂ hB ?_) hforceBudget
    filter_upwards [hforceRep₂, hmem] with t hrep ht
    rw [hrep]
    exact hNbound₂ t ht
  have huniq := deTurckStrong_unique (I := I) (M := M) g₀ a hLip hsingle
    hT hT1 hρ hcontract force₁ force₂ u₁ u₂ field₁ field₂
    htrace₁ htrace₂ hlink₁ hlink₂ heq₁ heq₂ hforce₁ hforce₂
    hforceBall₁ hforceBall₂
  intro t ht
  have hu := congrArg
    (fun v : timeH1 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T =>
      v.toFun t) huniq.2.2
  change u₁.toFun t = u₂.toFun t at hu
  rw [hpath₁ t ht, hpath₂ t ht] at hu
  apply ccToHs_injective (I := I) (M := M) g₀ 2 (a : ℝ)
  simpa only [ccHs_eq_smoothHs] using hu

theorem metricRD_unique
    {D : RealTimeInterval}
    (G₁ G₂ : ℝ → SmoothRiemannianMetric I M)
    (hG₁ : MetricFamilySmoothOn (I := I) (M := M) D G₁)
    (hG₂ : MetricFamilySmoothOn (I := I) (M := M) D G₂)
    (q g_bg : SmoothRiemannianMetric I M) (c : ℝ)
    (a : ℕ) (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a)
    {L C₁ C₂ : ℝ≥0}
    (hLip : LipschitzWith L
      (deTurckSobolevNonlinearitySymm (I := I) (M := M) q g_bg a))
    (hsingle : ∀ (v v' :
      TensorHs (I := I) (M := M) q 0 2 ((a : ℝ) + 2)),
      ‖deTurckSobolevNonlinearitySymm (I := I) (M := M) q g_bg a v -
          deTurckSobolevNonlinearitySymm (I := I) (M := M) q g_bg a v'‖ ≤
        (C₁ : ℝ) * max
            ‖tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) v‖
            ‖tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) v'‖ * ‖v - v'‖ +
          (C₂ : ℝ) *
            ‖tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (v - v')‖)
    {T ρ B : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hρ : 0 ≤ ρ)
    (hB : 0 ≤ B) (hforceBudget : Real.sqrt T * B ≤ ρ)
    (hcontract :
      (C₁ : ℝ) * Real.sqrt (1 + T) * ρ * (1 + T) +
          (C₂ : ℝ) * (2 * Real.sqrt T) < 1)
    {S : Set ℝ} (hS : IsOpen S) (hIcc : Icc (0 : ℝ) T ⊆ S)
    (hmap₁ : ∀ t ∈ S, c + t ∈ D.regular)
    (hmap₂ : ∀ t ∈ S, c + t ∈ D.regular)
    (hG₁0 : G₁ c = q) (hG₂0 : G₂ c = q)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hsmall₁ : ∀ t ∈ Icc (0 : ℝ) T,
      metricCauchySchwarzBound (I := I) (M := M) q
        (ccTensorBilinSymm (I := I) q
          (metricDifferenceCcTensor (I := I) (M := M) q
            (G₁ (c + t)))) δ)
    (hsmall₂ : ∀ t ∈ Icc (0 : ℝ) T,
      metricCauchySchwarzBound (I := I) (M := M) q
        (ccTensorBilinSymm (I := I) q
          (metricDifferenceCcTensor (I := I) (M := M) q
            (G₂ (c + t)))) δ)
    (hball₁ : ∀ t ∈ Icc (0 : ℝ) T,
      ‖smoothCcToTensorHs (I := I) (M := M) q ((a : ℝ) + 2)
        (metricDifferenceCcTensor (I := I) (M := M) q
          (G₁ (c + t)))‖ ≤
        (Classical.choose
          (exists_deTurckSobolev_fiber_bound_on_ball_of_supercritical (I := I) (M := M) q a ha_super)).1)
    (hball₂ : ∀ t ∈ Icc (0 : ℝ) T,
      ‖smoothCcToTensorHs (I := I) (M := M) q ((a : ℝ) + 2)
        (metricDifferenceCcTensor (I := I) (M := M) q
          (G₂ (c + t)))‖ ≤
        (Classical.choose
          (exists_deTurckSobolev_fiber_bound_on_ball_of_supercritical (I := I) (M := M) q a ha_super)).1)
    (hPDE₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      ∀ v w : TangentSpace I x,
        HasDerivAt (fun tau => (G₁ (c + tau)).inner x v w)
          (deTurckRicciRHS (I := I) g_bg (G₁ (c + t)) x v w) t)
    (hPDE₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      ∀ v w : TangentSpace I x,
        HasDerivAt (fun tau => (G₂ (c + tau)).inner x v w)
          (deTurckRicciRHS (I := I) g_bg (G₂ (c + t)) x v w) t)
    (hNbound₁ : ∀ t ∈ Icc (0 : ℝ) T,
      ‖deTurckSobolevNonlinearitySymm (I := I) (M := M) q g_bg a
        (smoothCcToTensorHs (I := I) (M := M) q ((a : ℝ) + 2)
          (metricDifferenceCcTensor (I := I) (M := M) q
            (G₁ (c + t))))‖ ≤ B)
    (hNbound₂ : ∀ t ∈ Icc (0 : ℝ) T,
      ‖deTurckSobolevNonlinearitySymm (I := I) (M := M) q g_bg a
        (smoothCcToTensorHs (I := I) (M := M) q ((a : ℝ) + 2)
          (metricDifferenceCcTensor (I := I) (M := M) q
            (G₂ (c + t))))‖ ≤ B) :
    ∀ t ∈ Icc (0 : ℝ) T, G₁ (c + t) = G₂ (c + t) := by
  let Phi₁ : ℝ → SmoothCcTensor q 0 2 := fun t =>
    metricDifferenceCcTensor (I := I) (M := M) q (G₁ (c + t))
  let Phi₂ : ℝ → SmoothCcTensor q 0 2 := fun t =>
    metricDifferenceCcTensor (I := I) (M := M) q (G₂ (c + t))
  have hPhi₁ := metricDifference_shift (I := I) (M := M) G₁ hG₁ q c hmap₁
  have hPhi₂ := metricDifference_shift (I := I) (M := M) G₂ hG₂ q c hmap₂
  have hPhi₁0 : Phi₁ 0 = 0 := by
    simp only [Phi₁, add_zero, hG₁0, metricDifferenceCcTensor_self]
  have hPhi₂0 : Phi₂ 0 = 0 := by
    simp only [Phi₂, add_zero, hG₂0, metricDifferenceCcTensor_self]
  have hsymm₁ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      ∀ v w : TangentSpace I x,
        smoothCcTensorBilinForm (I := I) q (Phi₁ t) x v w =
          smoothCcTensorBilinForm (I := I) q (Phi₁ t) x w v := by
    intro t _ x v w
    exact metricDifference_symm (I := I) (M := M) q (G₁ (c + t)) x v w
  have hsymm₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      ∀ v w : TangentSpace I x,
        smoothCcTensorBilinForm (I := I) q (Phi₂ t) x v w =
          smoothCcTensorBilinForm (I := I) q (Phi₂ t) x w v := by
    intro t _ x v w
    exact metricDifference_symm (I := I) (M := M) q (G₂ (c + t)) x v w
  have hunit₁ := metricDifference_pde (I := I) (M := M) q g_bg
    (fun t => G₁ (c + t)) hδ_lt hsmall₁ hPDE₁
  have hunit₂ := metricDifference_pde (I := I) (M := M) q g_bg
    (fun t => G₂ (c + t)) hδ_lt hsmall₂ hPDE₂
  have hPhiEq := smoothGeom_unique (I := I) (M := M) q g_bg a ha_super
    hLip hsingle hT hT1 hρ hB hforceBudget hcontract Phi₁ Phi₂ hS hIcc
    hPhi₁ hPhi₂ hPhi₁0 hPhi₂0 hδ_lt hsmall₁ hsmall₂ hsymm₁ hsymm₂
    hball₁ hball₂ hunit₁ hunit₂ hNbound₁ hNbound₂
  intro t ht
  apply metric_ext_inner
  intro x v w
  have h := congrArg
    (fun T : SmoothCcTensor q 0 2 =>
      smoothCcTensorBilinForm (I := I) q T x v w)
    (hPhiEq t ht)
  dsimp only [Phi₁, Phi₂] at h
  rw [smoothCcTensorBilinForm_metricDifferenceCcTensor, smoothCcTensorBilinForm_metricDifferenceCcTensor] at h
  linarith
theorem metricRD_local
    {D : RealTimeInterval}
    (G₁ G₂ : ℝ → SmoothRiemannianMetric I M)
    (hG₁ : MetricFamilySmoothOn (I := I) (M := M) D G₁)
    (hG₂ : MetricFamilySmoothOn (I := I) (M := M) D G₂)
    (q g_bg : SmoothRiemannianMetric I M) (c : ℝ)
    {S : Set ℝ} (hS : IsOpen S) (h0S : (0 : ℝ) ∈ S)
    (hmap : ∀ t ∈ S, c + t ∈ D.regular)
    (hG₁0 : G₁ c = q) (hG₂0 : G₂ c = q)
    (hPDE₁ : ∀ t ∈ S, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivAt (fun tau => (G₁ (c + tau)).inner x v w)
        (deTurckRicciRHS (I := I) g_bg (G₁ (c + t)) x v w) t)
    (hPDE₂ : ∀ t ∈ S, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivAt (fun tau => (G₂ (c + tau)).inner x v w)
        (deTurckRicciRHS (I := I) g_bg (G₂ (c + t)) x v w) t) :
    ∃ T : ℝ, 0 < T ∧
      ∀ t ∈ Icc (0 : ℝ) T, G₁ (c + t) = G₂ (c + t) := by
  classical
  let a : ℕ := 2 * Module.finrank ℝ E + 10
  have ha : 2 * Module.finrank ℝ E + 10 ≤ a := le_rfl
  let Phi₁ : ℝ → SmoothCcTensor q 0 2 := fun t =>
    metricDifferenceCcTensor (I := I) (M := M) q (G₁ (c + t))
  let Phi₂ : ℝ → SmoothCcTensor q 0 2 := fun t =>
    metricDifferenceCcTensor (I := I) (M := M) q (G₂ (c + t))
  have hPhi₁ := metricDifference_shift (I := I) (M := M) G₁ hG₁ q c hmap
  have hPhi₂ := metricDifference_shift (I := I) (M := M) G₂ hG₂ q c hmap
  have hPhi₁0 : Phi₁ 0 = 0 := by
    simp only [Phi₁, add_zero, hG₁0, metricDifferenceCcTensor_self]
  have hPhi₂0 : Phi₂ 0 = 0 := by
    simp only [Phi₂, add_zero, hG₂0, metricDifferenceCcTensor_self]
  let hex := exists_deTurckSobolev_fiber_bound_on_ball_of_supercritical
    (I := I) (M := M) q a ha
  let R₀ : ℝ := (Classical.choose hex).1
  let δ₀ : ℝ := (Classical.choose hex).2
  have hR₀ : 0 < R₀ := by
    simpa only [R₀, hex] using (Classical.choose_spec hex).1
  have hδ₀_lt : δ₀ < 1 := by
    exact lt_of_le_of_lt (Classical.choose_spec hex).2.1
      (de_turck_remainder_contraction_threshold_lt_one_of_ne_zero (Module.finrank ℝ E))
  obtain ⟨T₁, hT₁, hIcc₁, hball₁⟩ :=
    exists_pathBall (I := I) (M := M) q (a + 2) Phi₁ hS h0S hPhi₁ hPhi₁0 hR₀
  obtain ⟨T₂, hT₂, hIcc₂, hball₂⟩ :=
    exists_pathBall (I := I) (M := M) q (a + 2) Phi₂ hS h0S hPhi₂ hPhi₂0 hR₀
  set Tpre : ℝ := min T₁ T₂ with hTpre_def
  have hTpre : 0 < Tpre := by rw [hTpre_def]; exact lt_min hT₁ hT₂
  have hTpre₁ : Tpre ≤ T₁ := by rw [hTpre_def]; exact min_le_left _ _
  have hTpre₂ : Tpre ≤ T₂ := by rw [hTpre_def]; exact min_le_right _ _
  have hsub₁ : Icc (0 : ℝ) Tpre ⊆ Icc (0 : ℝ) T₁ :=
    Set.Icc_subset_Icc le_rfl hTpre₁
  have hsub₂ : Icc (0 : ℝ) Tpre ⊆ Icc (0 : ℝ) T₂ :=
    Set.Icc_subset_Icc le_rfl hTpre₂
  have hIccpre : Icc (0 : ℝ) Tpre ⊆ S := fun _ ht => hIcc₁ (hsub₁ ht)
  have hcast : ((a + 2 : ℕ) : ℝ) = (a : ℝ) + 2 := by push_cast; ring
  have hball₁pre : ∀ t ∈ Icc (0 : ℝ) Tpre,
      ‖smoothCcToTensorHs (I := I) (M := M) q ((a : ℝ) + 2) (Phi₁ t)‖ ≤
        (Classical.choose
          (exists_deTurckSobolev_fiber_bound_on_ball_of_supercritical (I := I) (M := M) q a ha)).1 := by
    intro t ht
    have h := hball₁ t (hsub₁ ht)
    rw [hcast] at h
    simpa only [R₀, hex] using h
  have hball₂pre : ∀ t ∈ Icc (0 : ℝ) Tpre,
      ‖smoothCcToTensorHs (I := I) (M := M) q ((a : ℝ) + 2) (Phi₂ t)‖ ≤
        (Classical.choose
          (exists_deTurckSobolev_fiber_bound_on_ball_of_supercritical (I := I) (M := M) q a ha)).1 := by
    intro t ht
    have h := hball₂ t (hsub₂ ht)
    rw [hcast] at h
    simpa only [R₀, hex] using h
  have hsmall₁pre : ∀ t ∈ Icc (0 : ℝ) Tpre,
      metricCauchySchwarzBound (I := I) (M := M) q
        (ccTensorBilinSymm (I := I) q (Phi₁ t)) δ₀ := by
    intro t ht
    exact (Classical.choose_spec hex).2.2 _ (hball₁pre t ht)
  have hsmall₂pre : ∀ t ∈ Icc (0 : ℝ) Tpre,
      metricCauchySchwarzBound (I := I) (M := M) q
        (ccTensorBilinSymm (I := I) q (Phi₂ t)) δ₀ := by
    intro t ht
    exact (Classical.choose_spec hex).2.2 _ (hball₂pre t ht)
  let L := deTurckLipConstSymm
    (I := I) (M := M) (g₀ := q) (g_bg := g_bg) a ha
  have hLip : LipschitzWith L
      (deTurckSobolevNonlinearitySymm (I := I) (M := M) q g_bg a) :=
    deTurckSobolevNHa2Symm_lipschitzWith_lipConst
      (I := I) (M := M) (g₀ := q) (g_bg := g_bg) a ha
  have hcont₁ : ContinuousOn
      (fun t => smoothCcToTensorHs (I := I) (M := M) q
        ((a : ℝ) + 2) (Phi₁ t)) (Icc (0 : ℝ) Tpre) := by
    have h := (smoothHs_path_cd (I := I) (M := M) q (a + 2)
      Phi₁ hS hPhi₁).continuousOn.mono hIccpre
    rwa [hcast] at h
  have hcont₂ : ContinuousOn
      (fun t => smoothCcToTensorHs (I := I) (M := M) q
        ((a : ℝ) + 2) (Phi₂ t)) (Icc (0 : ℝ) Tpre) := by
    have h := (smoothHs_path_cd (I := I) (M := M) q (a + 2)
      Phi₂ hS hPhi₂).continuousOn.mono hIccpre
    rwa [hcast] at h
  obtain ⟨B₁, hB₁, hN₁⟩ := exists_pathNBound
    (I := I) (M := M) q (a : ℝ) hLip hTpre.le _ hcont₁
  obtain ⟨B₂, hB₂, hN₂⟩ := exists_pathNBound
    (I := I) (M := M) q (a : ℝ) hLip hTpre.le _ hcont₂
  set B : ℝ := max B₁ B₂ with hBdef
  have hB : 0 ≤ B := le_trans hB₁ (by rw [hBdef]; exact le_max_left _ _)
  have hN₁B : ∀ t ∈ Icc (0 : ℝ) Tpre,
      ‖deTurckSobolevNonlinearitySymm (I := I) (M := M) q g_bg a
        (smoothCcToTensorHs (I := I) (M := M) q
          ((a : ℝ) + 2) (Phi₁ t))‖ ≤ B := by
    intro t ht
    exact le_trans (hN₁ t ht) (by rw [hBdef]; exact le_max_left _ _)
  have hN₂B : ∀ t ∈ Icc (0 : ℝ) Tpre,
      ‖deTurckSobolevNonlinearitySymm (I := I) (M := M) q g_bg a
        (smoothCcToTensorHs (I := I) (M := M) q
          ((a : ℝ) + 2) (Phi₂ t))‖ ≤ B := by
    intro t ht
    exact le_trans (hN₂ t ht) (by rw [hBdef]; exact le_max_right _ _)
  obtain ⟨C₁, C₂, hmix⟩ :=
    deTurckSobolevNHa2Symm_mixed_lipschitz_pointwise
      (I := I) (M := M) (g₀ := q) (g_bg := g_bg) a ha
  obtain ⟨rho, Tmix, hrho, hTmix, hbudget⟩ :=
    exists_mixBudget C₁ C₂ hB
  set T : ℝ := min Tpre Tmix with hTdef
  have hT : 0 < T := by rw [hTdef]; exact lt_min hTpre hTmix
  have hTpre' : T ≤ Tpre := by rw [hTdef]; exact min_le_left _ _
  have hTmix' : T ≤ Tmix := by rw [hTdef]; exact min_le_right _ _
  have hsub : Icc (0 : ℝ) T ⊆ Icc (0 : ℝ) Tpre :=
    Set.Icc_subset_Icc le_rfl hTpre'
  have hIcc : Icc (0 : ℝ) T ⊆ S := fun _ ht => hIccpre (hsub ht)
  obtain ⟨hT1, hforce, hcontract⟩ := hbudget hT hTmix'
  refine ⟨T, hT, ?_⟩
  exact metricRD_unique (I := I) (M := M) G₁ G₂ hG₁ hG₂ q g_bg c a ha
    hLip hmix hT hT1 hrho.le hB hforce hcontract hS hIcc hmap hmap
    hG₁0 hG₂0 hδ₀_lt
    (fun t ht => hsmall₁pre t (hsub ht))
    (fun t ht => hsmall₂pre t (hsub ht))
    (fun t ht => hball₁pre t (hsub ht))
    (fun t ht => hball₂pre t (hsub ht))
    (fun t ht => hPDE₁ t (hIcc ht))
    (fun t ht => hPDE₂ t (hIcc ht))
    (fun t ht => hN₁B t (hsub ht))
    (fun t ht => hN₂B t (hsub ht))

end DifferentialGeometry.Analysis.Spectral

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Solution/SmoothStrongPair.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Solution/StrongSpectral.lean ======
section

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators NNReal

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

structure StrongSpectralSolution
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {L : ℝ≥0}
    (Nfun : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2) →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ))
    (hLip : LipschitzWith L Nfun) {T : ℝ}
    (Phi : ℝ → SmoothCcTensor g₀ 0 2) where
  force : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T
  lowRegularity : timeH1 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T
  highRegularity : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) T
  trace_zero : timeH1.trace0 _ T lowRegularity = 0
  scale_link :
    timeL2Inclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        (show (a : ℝ) ≤ (a : ℝ) + 2 by linarith) highRegularity =
      timeH1.toTimeL2
        (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T lowRegularity
  heat_eq : timeH1.timeDeriv _ T lowRegularity =
    timeScaleLaplacian (I := I) (M := M) (a : ℝ) highRegularity + force
  force_eq : force = nemytskii (I := I) (M := M) hLip highRegularity
  highRegularity_ae_eq :
    (highRegularity : ℝ → TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))
      =ᵐ[timeMeasure T] fun t =>
        smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) (Phi t)
  path_rep : ∀ t ∈ Icc (0 : ℝ) T,
    lowRegularity.toFun t = smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ) (Phi t)

attribute [-simp] StrongSpectralSolution.mk.sizeOf_spec

noncomputable def strongSpectralSolutionOfSmoothPath
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {L : ℝ≥0}
    {Nfun : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2) →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hLip : LipschitzWith L Nfun) {T : ℝ} (hT : 0 < T)
    (Phi : ℝ → SmoothCcTensor g₀ 0 2)
    (D : ℝ → TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ))
    (hhi : MemLp
      (fun t => smoothCcToTensorHs (I := I) (M := M) g₀
        ((a : ℝ) + 2) (Phi t)) 2 (timeMeasure T))
    (hD : MemLp D 2 (timeMeasure T))
    (hlo : ContinuousOn
      (fun t => smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ) (Phi t))
      (Icc (0 : ℝ) T))
    (hzero : smoothCcToTensorHs (I := I) (M := M) g₀
      (a : ℝ) (Phi 0) = 0)
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt
        (fun s => smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ) (Phi s))
        (D t) t)
    (hpde : ∀ t ∈ Ioo (0 : ℝ) T,
      D t = tensorScaleLaplacian (I := I) (M := M) (a : ℝ)
          (smoothCcToTensorHs (I := I) (M := M) g₀
            ((a : ℝ) + 2) (Phi t)) +
        Nfun (smoothCcToTensorHs (I := I) (M := M) g₀
          ((a : ℝ) + 2) (Phi t))) :
    StrongSpectralSolution (I := I) (M := M) (T := T) g₀ a Nfun hLip Phi := by
  let Fhi : ℝ → TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2) := fun t =>
    smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) (Phi t)
  let Flow : ℝ → TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ) := fun t =>
    smoothCcToTensorHs (I := I) (M := M) g₀ (a : ℝ) (Phi t)
  let hi : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) T :=
    hhi.toLp Fhi
  let derivL2 : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T :=
    hD.toLp D
  let lo : timeH1 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T :=
    timeH1.mk 0 derivL2
  let force : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T :=
    nemytskii (I := I) (M := M) hLip hi
  have hhiRep :
      (hi : ℝ → TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2))
        =ᵐ[timeMeasure T] Fhi := by
    simpa only [hi, Fhi] using hhi.coeFn_toLp
  have hDRep :
      (derivL2 : ℝ → TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ))
        =ᵐ[timeMeasure T] D := by
    simpa only [derivL2] using hD.coeFn_toLp
  have hmem : ∀ᵐ t ∂(timeMeasure T), t ∈ Ioo (0 : ℝ) T := by
    have hrestrict : timeMeasure T = volume.restrict (Ioo (0 : ℝ) T) := by
      rw [timeMeasure,
        Measure.restrict_congr_set (MeasureTheory.Ioo_ae_eq_Icc).symm]
    rw [hrestrict]
    exact ae_restrict_mem measurableSet_Ioo
  have htoFun : ∀ t ∈ Icc (0 : ℝ) T, lo.toFun t = Flow t := by
    intro t ht
    have hzeroMem : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
    have hrepVol : ∀ᵐ s ∂volume,
        s ∈ Icc (0 : ℝ) T → derivL2 s = D s := by
      exact (ae_restrict_iff' measurableSet_Icc).1 hDRep
    have hintEq : (∫ s in (0 : ℝ)..t, derivL2 s) = ∫ s in (0 : ℝ)..t, D s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hrepVol] with s hs hsI
      exact hs ((Set.uIoc_subset_uIcc).trans
        (uIcc_subset_Icc hzeroMem ht) hsI)
    have hDint : IntegrableOn D (Icc (0 : ℝ) T) volume := by
      change Integrable D (volume.restrict (Icc (0 : ℝ) T))
      simpa only [timeMeasure] using hD.integrable (by norm_num)
    have hint : IntervalIntegrable D volume 0 t :=
      MeasureTheory.IntegrableOn.intervalIntegrable
        (hDint.mono_set (uIcc_subset_Icc hzeroMem ht))
    have hFTC : (∫ s in (0 : ℝ)..t, D s) = Flow t - Flow 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hlo.mono (Icc_subset_Icc le_rfl ht.2))
        (fun s hs => hderiv s
          ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩) hint
    simp only [lo, timeH1.toFun_apply, timeH1.initial_mk, timeH1.deriv_mk]
    rw [hintEq, hFTC, show Flow 0 = 0 by simpa only [Flow] using hzero]
    simp
  refine
    { force := force
      lowRegularity := lo
      highRegularity := hi
      trace_zero := ?_
      scale_link := ?_
      heat_eq := ?_
      force_eq := rfl
      highRegularity_ae_eq := by simpa only [Fhi] using hhiRep
      path_rep := by simpa only [Flow] using htoFun }
  · simp only [lo, timeH1.trace0_mk]
  · refine Lp.ext ?_
    have hinclAE :
        ⇑(timeL2Inclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
            (show (a : ℝ) ≤ (a : ℝ) + 2 by linarith) hi) =ᵐ[timeMeasure T]
          fun t => tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
            (show (a : ℝ) ≤ (a : ℝ) + 2 by linarith) (hi t) :=
      (tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
        (show (a : ℝ) ≤ (a : ℝ) + 2 by linarith)).coeFn_compLpL
          (p := 2) (μ := timeMeasure T) hi
    have hloAE :
        ⇑(timeH1.toTimeL2 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T lo)
            =ᵐ[timeMeasure T] lo.toFun := by
      rw [timeH1.toTimeL2_apply, timeH1.toFunL2]
      exact DifferentialGeometry.Analysis.Parabolic.TimeSobolev.coeFn_ofContinuousOn
        lo.continuousOn_toFun
    filter_upwards [hinclAE, hhiRep, hloAE, hmem] with t hit hhit hlot ht
    rw [hit, hhit, hlot, htoFun t (Set.mem_Icc_of_Ioo ht)]
    exact tensorHsInclusion_smoothCcToTensorHs (I := I) (M := M) g₀
      (show (a : ℝ) ≤ (a : ℝ) + 2 by linarith) (Phi t)
  · refine Lp.ext ?_
    have hderivAE :
        ⇑(timeH1.timeDeriv (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T lo)
            =ᵐ[timeMeasure T] D := by
      simpa only [lo, derivL2, timeH1.timeDeriv_mk] using hD.coeFn_toLp
    have hLap := timeScaleLaplacian_coeFn (I := I) (M := M) (τ := (a : ℝ)) hi
    have hforce := nemytskii_coeFn (I := I) (M := M) hLip hi
    have hadd := Lp.coeFn_add
      (timeScaleLaplacian (I := I) (M := M) (a : ℝ) hi) force
    filter_upwards [hderivAE, hhiRep, hLap, hforce, hadd, hmem]
      with t hdt hhit hLapt hft haddt ht
    have hforce_t : force t = Nfun (hi t) := by
      simpa only [force] using hft
    rw [hdt, haddt, Pi.add_apply, hLapt, hhit, hforce_t, hhit, hpde t ht]

theorem smooth_paths_eq_of_strong_spectral_solutions
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {L : ℝ≥0}
    {Nfun : TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2) →
      TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hLip : LipschitzWith L Nfun) {C₁ C₂ : ℝ≥0}
    (hsingle : ∀ (v v' :
      TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)),
      ‖Nfun v - Nfun v'‖ ≤
        (C₁ : ℝ) * max
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) v‖
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) v'‖ * ‖v - v'‖ +
          (C₂ : ℝ) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (v - v')‖)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsmall :
      (C₁ : ℝ) * Real.sqrt (1 + T) * ρ * (1 + T) +
          (C₂ : ℝ) * (2 * Real.sqrt T) < 1)
    (Phi₁ Phi₂ : ℝ → SmoothCcTensor g₀ 0 2)
    (d₁ : StrongSpectralSolution (I := I) (M := M) (T := T) g₀ a Nfun hLip Phi₁)
    (d₂ : StrongSpectralSolution (I := I) (M := M) (T := T) g₀ a Nfun hLip Phi₂)
    (hball₁ : ‖d₁.force‖ ≤ ρ) (hball₂ : ‖d₂.force‖ ≤ ρ) :
    ∀ t ∈ Icc (0 : ℝ) T, Phi₁ t = Phi₂ t := by
  have huniq := deTurckStrong_unique (I := I) (M := M) g₀ a hLip hsingle
    hT hT1 hρ hsmall d₁.force d₂.force d₁.lowRegularity d₂.lowRegularity
      d₁.highRegularity d₂.highRegularity
    d₁.trace_zero d₂.trace_zero d₁.scale_link d₂.scale_link
    d₁.heat_eq d₂.heat_eq d₁.force_eq d₂.force_eq hball₁ hball₂
  intro t ht
  have hu := congrArg
    (fun u : timeH1 (TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T =>
      u.toFun t) huniq.2.2
  change d₁.lowRegularity.toFun t = d₂.lowRegularity.toFun t at hu
  rw [d₁.path_rep t ht, d₂.path_rep t ht] at hu
  apply ccToHs_injective (I := I) (M := M) g₀ 2 (a : ℝ)
  simpa only [ccHs_eq_smoothHs] using hu

end DifferentialGeometry.Analysis.Spectral

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Solution/StrongSpectral.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Solution/MovingMetricDifferenceEnergy.lean ======
section

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates

set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E

def tensor02Bilin {x : M} (A : Tensor0SSpace 2 I x) :
    TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real :=
  by
    letI : IsManifold I 1 M :=
      IsManifold.of_le (I := I) (M := M) (n := ∞)
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    exact (DifferentialGeometry.Tensor.Multilinear.biForm₂ToModel (TangentSpace I x)).symm
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x A)

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  [T2Space M]
  [SigmaCompactSpace M] in
@[simp] theorem tensor02Bilin_apply {x : M} (A : Tensor0SSpace 2 I x)
    (v w : TangentSpace I x) :
    tensor02Bilin (I := I) (M := M) A v w =
      eval02 (I := I) (M := M) A v w := by
  rw [tensor02Bilin, DifferentialGeometry.Tensor.Multilinear.biForm₂ToModel_symm_apply]
  rw [tensor0SSpaceFiberContinuousLinearEquiv_apply_apply]
  unfold eval02
  congr 1
  funext i
  fin_cases i <;> simp

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
private theorem metricDifference02Field_eval_local
    (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (v : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.eval (metricDifference02Field (I := I) g₁ g₂ x) v =
      metricDifference02 (I := I) g₁ g₂ x (v 0) (v 1) := by
  with_unfolding_all rfl

def negativeHalfDeTurckRHSField (g_bg : SmoothRiemannianMetric I M)
    (g : Real → SmoothRiemannianMetric I M) (t : Real) (x : M) :
    Tensor0SSpace 2 I x :=
  (-1 / 2 : Real) • deTurckRHSField (I := I) g_bg (g t) x

def negativeHalfDeTurckRHS (g_bg : SmoothRiemannianMetric I M)
    (g : Real → SmoothRiemannianMetric I M) (t : Real) (x : M) :
    TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real :=
  tensor02Bilin (I := I) (M := M) (negativeHalfDeTurckRHSField (I := I) (M := M) g_bg g t x)

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [SigmaCompactSpace M] in
@[simp] theorem carrierQBilin_apply
    (g_bg : SmoothRiemannianMetric I M)
    (g : Real → SmoothRiemannianMetric I M) (t : Real) (x : M)
    (v w : TangentSpace I x) :
    negativeHalfDeTurckRHS (I := I) (M := M) g_bg g t x v w =
      (-1 / 2 : Real) * deTurckRicciRHS (I := I) g_bg (g t) x v w := by
  rw [negativeHalfDeTurckRHS, tensor02Bilin_apply]
  change Tensor0SSpace.eval
      ((-1 / 2 : Real) • deTurckRHSField (I := I) g_bg (g t) x)
      (fun i : Fin 2 => if i = 0 then v else w) = _
  rw [Tensor0SSpace.eval_smul, deTurckRHSField_eval]
  simp

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [SigmaCompactSpace M] in
theorem negativeHalfDeTurckRHS_symm
    (g_bg : SmoothRiemannianMetric I M)
    (g : Real → SmoothRiemannianMetric I M) (t : Real) (x : M)
    (v w : TangentSpace I x) :
    negativeHalfDeTurckRHS (I := I) (M := M) g_bg g t x v w =
      negativeHalfDeTurckRHS (I := I) (M := M) g_bg g t x w v := by
  rw [carrierQBilin_apply, carrierQBilin_apply,
    deTurckRicciRHS_symm (I := I) g_bg (g t) x v w]

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [SigmaCompactSpace M] in
theorem deTurckRHSField_continuousOn
    (g_bg : SmoothRiemannianMetric I M) {T : Real}
    (g : Real → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 (Set.Icc 0 T)
      (fun t x => deTurckRHSField (I := I) g_bg (g t) x) := by
  classical
  apply tensor0SFamilyContinuousOnSet_of_chartBasisComp
    (N := fun α => chartLeviCivitaGoodSet (I := I) α)
    (hN := fun α => (chartLeviCivitaGoodSet_isOpen (I := I) α).mem_nhds
      (self_mem_chartLeviCivitaGoodSet (I := I) α))
  intro α idx
  have hincl : Continuous
      (fun q : {t : Real // t ∈ Set.Icc 0 T} × M => ((q.1 : Real), q.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hchart : ContinuousOn
      (fun q : {t : Real // t ∈ Set.Icc 0 T} × M =>
        DeTurckCoefficients.chartDeTurckRicciRHS
          (I := I) (g q.1.1) g_bg α (idx 0) (idx 1) (extChartAt I α q.2))
      {q : {t : Real // t ∈ Set.Icc 0 T} × M |
        q.2 ∈ chartLeviCivitaGoodSet (I := I) α} := by
    have hraw := jointChartDeTurckRicciRHS_alongChart_contMDiffOn
      (I := I) g_bg T g hJ α (idx 0) (idx 1)
    have hcomp := hraw.continuousOn.comp
      (s := {q : {t : Real // t ∈ Set.Icc 0 T} × M |
        q.2 ∈ chartLeviCivitaGoodSet (I := I) α}) hincl.continuousOn
      (fun q hq => ⟨q.1.2, hq⟩)
    exact hcomp.congr fun _ _ => rfl
  refine hchart.congr ?_
  intro q hq
  change Tensor0SSpace.eval
      (deTurckRHSField (I := I) g_bg (g q.1.1) q.2)
      (fun k : Fin 2 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (idx k) q.2) = _
  rw [deTurckRHSField_eval]
  exact deTurckRicciRHS_chartBasisVecFiber_eq_chartDeTurckRicciRHS
    (I := I) (g q.1.1) g_bg α (idx 0) (idx 1) hq

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem exists_uniform_negativeHalfDeTurckRHS_bound
    (g_bg : SmoothRiemannianMetric I M) {T : Real}
    (g : Real → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g) :
    ∃ B : Real, 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 T,
      metricCauchySchwarzBound (I := I) (M := M) (g t)
        (negativeHalfDeTurckRHS (I := I) (M := M) g_bg g t) B := by
  classical
  have hgram : ∀ (α : M) (i j : Fin (Module.finrank Real E)),
      ContinuousOn
        (fun q : {t : Real // t ∈ Set.Icc 0 T} × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g q.1.1) α q.2 i j)
        {q : {t : Real // t ∈ Set.Icc 0 T} × M |
          q.2 ∈ (trivializationAt E (TangentSpace I) α).baseSet} := by
    intro α i j
    have hincl : Continuous
        (fun q : {t : Real // t ∈ Set.Icc 0 T} × M => ((q.1 : Real), q.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hcomp := (hJ α i j).continuousOn.comp
      (s := {q : {t : Real // t ∈ Set.Icc 0 T} × M |
        q.2 ∈ (trivializationAt E (TangentSpace I) α).baseSet}) hincl.continuousOn
      (fun q hq => ⟨q.1.2, hq⟩)
    exact hcomp.congr fun _ _ => rfl
  have hmetric : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2
      (Set.Icc 0 T)
      (fun t x => metricTensorField (I := I) (g t) x) :=
    metricTensorCont_of_chartGram (I := I) (M := M) g hgram
  have hquad : Continuous
      (metricTimeBundleQuad (I := I) (M := M) g (Set.Icc 0 T)) := by
    have hq := tensor0SFamily_quadCont (I := I) (M := M) hmetric
    change Continuous
      (fun q : {t : Real // t ∈ Set.Icc 0 T} × TangentBundle I M =>
        (g q.1.1).inner q.2.1 q.2.2 q.2.2)
    exact hq
  have hcompact := metricUnitTimeSlab_icc_compact_of_bundle
    (I := I) (M := M) g 0 T (g 0) hquad
  have hRHS := deTurckRHSField_continuousOn (I := I) (M := M) g_bg g hJ
  have hQ : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2
      (Set.Icc 0 T) (negativeHalfDeTurckRHSField (I := I) (M := M) g_bg g) := by
    change tensor0SFamilyContinuousOnSet (I := I) (M := M) 2
      (Set.Icc 0 T) (fun t x =>
        (-1 / 2 : Real) • deTurckRHSField (I := I) g_bg (g t) x)
    exact tensor0SFamilyContinuousOnSet.const_smul
      (I := I) (M := M) (-1 / 2 : Real) hRHS
  have htotal := tensor0SFamilyContinuousOnSet.tangentBundle
    (I := I) (M := M) hQ
  have habs := timeSlabAbsQuadCont (I := I) (M := M)
    (G := g) (A := negativeHalfDeTurckRHSField (I := I) (M := M) g_bg g)
    (Set.Icc 0 T) htotal
  obtain ⟨B, hB, hdiag⟩ := compactUnitTimeSlab_absBound
    (I := I) (M := M) g (negativeHalfDeTurckRHSField (I := I) (M := M) g_bg g)
    (Set.Icc 0 T) hcompact habs
  refine ⟨B, hB, ?_⟩
  intro t ht
  apply metricCauchySchwarzBound_of_unit_self_bound (g t)
    (negativeHalfDeTurckRHS (I := I) (M := M) g_bg g t)
    (negativeHalfDeTurckRHS_symm (I := I) (M := M) g_bg g t)
  intro x u hu
  rw [negativeHalfDeTurckRHS, tensor02Bilin_apply, eval02_self]
  simpa only [hu, mul_one] using hdiag t ht x u

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem normSq0S_family_continuousOn
    {s : Nat} {K : Set Real}
    (g : Real → SmoothRiemannianMetric I M)
    (A : (t : Real) → (x : M) → Tensor0SSpace s I x)
    (hg : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContinuousOn
        (fun q : {t : Real // t ∈ K} × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g q.1.1) x₀ q.2 i j)
        {q : {t : Real // t ∈ K} × M |
          q.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet})
    (hA : tensor0SFamilyContinuousOnSet (I := I) (M := M) s K A) :
    Continuous
      (fun q : {t : Real // t ∈ K} × M ↦
        normSq0S (I := I) (g q.1.1) q.2 s (A q.1.1 q.2)) := by
  exact Tensor0SBundle.continuous_normSq0S_family g A
    (metricTensorCont_of_chartGram g hg) hA

def movingMetricDifferenceNormSq
    (g₀ g₁ : Real → SmoothRiemannianMetric I M) (t : Real) (x : M) : Real :=
  normSq0S (I := I) (g₀ t) x 2
    (metricDifference02Field (I := I) (g₁ t) (g₀ t) x)

def ricciReactionContractInBasis {Idx : Type*} [Fintype Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (Q W : Tensor0SSpace 2 I x)
    (basis : Module.Basis Idx Real (TangentSpace I x)) : Real :=
  metricVariationContract
    (basisInvMetric (I := I) g x basis)
    (fun i j => Q (fun a : Fin 2 => if a = 0 then basis i else basis j))
    (fun I₀ => tensor0SComponent (I := I) W (fun i => basis i) I₀)
    (fun J₀ => tensor0SComponent (I := I) W (fun i => basis i) J₀)

def movingMetricReaction
    (g : SmoothRiemannianMetric I M) (x : M)
    (Q W : Tensor0SSpace 2 I x) : Real :=
  let basis : Module.Basis
      (Fin (Module.finrank Real (TangentSpace I x))) Real (TangentSpace I x) :=
    Module.finBasis Real (TangentSpace I x)
  ricciReactionContractInBasis (I := I) (M := M) g x Q W basis

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem ricciReactionContractInBasis_deriv
    {Idx : Type*} [Fintype Idx]
    {x : M} {t : Real}
    (g : Real → SmoothRiemannianMetric I M)
    (Q W : Tensor0SSpace 2 I x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real => (g r).inner x X Y)
        ((-2 : Real) * Q (fun a : Fin 2 => if a = 0 then X else Y)) t) :
    HasDerivAt
      (fun r : Real => normSq0S (I := I) (g r) x 2 W)
      (ricciReactionContractInBasis (I := I) (M := M) (g t) x Q W basis) t := by
  classical
  let gInv : Real → Idx → Idx → Real := fun r =>
    basisInvMetric (I := I) (g r) x basis
  let ric : Idx → Idx → Real := fun i j =>
    Q (fun a : Fin 2 => if a = 0 then basis i else basis j)
  let gInvDt : Idx → Idx → Real := fun i j =>
    -(∑ p, ∑ q, gInv t i p * ((-2 : Real) * ric p q) * gInv t q j)
  let Tdt : (Fin 2 → Idx) → Real := fun _ => 0
  have hinvAll (r : Real) :
      MetricInverseInBasis (I := I) (g r) x basis (gInv r) := by
    simpa only [gInv, MetricInverseInBasis, MetricInverseInBasis] using
      basisInvMetric_isInverse (I := I) (g r) x basis
  have hgInv (i j : Idx) :
      HasDerivWithinAt (fun r : Real => gInv r i j) (gInvDt i j) Set.univ t := by
    simpa [gInv, gInvDt, ric] using
      (hasDerivAt_basisInvMetric (I := I) g
        (fun p q => (-2 : Real) * ric p q) basis
        (fun p q => by simpa [ric] using hg (basis p) (basis q)) i j)
  have hT (I₀ : Fin 2 → Idx) :
      HasDerivWithinAt
        (fun _ : Real => tensor0SComponent (I := I) W (fun i => basis i) I₀)
        (Tdt I₀) Set.univ t := by
    dsimp only [Tdt]
    exact
      (hasDerivAt_const t
        (tensor0SComponent (I := I) W (fun i => basis i) I₀)).hasDerivWithinAt
  have hTdot (I₀ : Fin 2 → Idx) :
      tensor0SComponent (I := I) (0 : Tensor0SSpace 2 I x)
          (fun i => basis i) I₀ = Tdt I₀ := by
    simp [Tdt]
  have hflow (i j : Idx) :
      gInvDt i j =
        2 * (∑ p, ∑ q, gInv t i p * gInv t j q * ric p q) := by
    have hterm :
        (∑ p, ∑ q, gInv t i p * ((-2 : Real) * ric p q) * gInv t q j) =
          ∑ p, ∑ q, (-2 : Real) *
            (gInv t i p * gInv t j q * ric p q) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [gInv]
      rw [basisInvMetric_symm (I := I) (g t) x basis q j]
      ring
    have hfactor :
        (∑ p, ∑ q, (-2 : Real) *
            (gInv t i p * gInv t j q * ric p q)) =
          (-2 : Real) *
            (∑ p, ∑ q, gInv t i p * gInv t j q * ric p q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
    simp only [gInvDt]
    rw [hterm, hfactor]
    ring
  have hbase := hasDerivWithinAt_normSq0S_of_metric_variation
    (I := I) (s := 2) (u := Set.univ) (t := t)
    g gInv gInvDt ric (fun _ => W) Tdt (0 : Tensor0SSpace 2 I x)
    basis hinvAll hgInv hT hTdot hflow
  have hat := hbase.hasDerivAt (by simp)
  have hinnerZero :
      inner0S (I := I) (g t) x 2 (0 : Tensor0SSpace 2 I x) W = 0 := by
    simp [inner0S, MetricFiberData.inner]
  simpa [ricciReactionContractInBasis, gInv, ric, hinnerZero] using hat

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem ricciReactionContractInBasis_eq
    {Idx₁ Idx₂ : Type*}
    [Fintype Idx₁]
    [Fintype Idx₂]
    {x : M} {t : Real}
    (g : Real → SmoothRiemannianMetric I M)
    (Q W : Tensor0SSpace 2 I x)
    (basis₁ : Module.Basis Idx₁ Real (TangentSpace I x))
    (basis₂ : Module.Basis Idx₂ Real (TangentSpace I x))
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real => (g r).inner x X Y)
        ((-2 : Real) * Q (fun a : Fin 2 => if a = 0 then X else Y)) t) :
    ricciReactionContractInBasis (I := I) (M := M) (g t) x Q W basis₁ =
      ricciReactionContractInBasis (I := I) (M := M) (g t) x Q W basis₂ := by
  exact (ricciReactionContractInBasis_deriv (I := I) (M := M) g Q W basis₁ hg).unique
    (ricciReactionContractInBasis_deriv (I := I) (M := M) g Q W basis₂ hg)

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem movingMetricReaction_eq_in_basis
    {Idx : Type*} [Fintype Idx]
    {x : M} {t : Real}
    (g : Real → SmoothRiemannianMetric I M)
    (Q W : Tensor0SSpace 2 I x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real => (g r).inner x X Y)
        ((-2 : Real) * Q (fun a : Fin 2 => if a = 0 then X else Y)) t) :
    movingMetricReaction (I := I) (M := M) (g t) x Q W =
      ricciReactionContractInBasis (I := I) (M := M) (g t) x Q W basis := by
  classical
  unfold movingMetricReaction
  exact ricciReactionContractInBasis_eq (I := I) (M := M) g Q W
    (Module.finBasis Real (TangentSpace I x)) basis hg

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem metricInv_unique
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (A B : Idx → Idx → Real)
    (hA : MetricInverseInBasis (I := I) g x basis A)
    (hB : MetricInverseInBasis (I := I) g x basis B) :
    A = B := by
  classical
  funext i j
  calc
    A i j = ∑ k : Idx, A i k * (if k = j then (1 : Real) else 0) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [hkj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    _ = ∑ k : Idx, A i k *
          (∑ l : Idx, g.inner x (basis k) (basis l) * B l j) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hB k j).2]
    _ = ∑ l : Idx,
          (∑ k : Idx, A i k * g.inner x (basis k) (basis l)) * B l j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = ∑ l : Idx, (if i = l then (1 : Real) else 0) * B l j := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [(hA i l).1]
    _ = B i j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli
        simp [Ne.symm hli]
      · intro hi
        exact absurd (Finset.mem_univ i) hi

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] in
theorem movingMetricReaction_eq_in_orthonormal_basis
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} {t : Real}
    (g : Real → SmoothRiemannianMetric I M)
    (Q W : Tensor0SSpace 2 I x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx,
      (g t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real => (g r).inner x X Y)
        ((-2 : Real) * Q (fun a : Fin 2 => if a = 0 then X else Y)) t) :
    movingMetricReaction (I := I) (M := M) (g t) x Q W =
      2 * ∑ I₀ : Fin 2 → Idx,
        tensor0SComponent (I := I) W (fun i => basis i) I₀ *
          covariantEndomorphismActionArray
            (fun i j => Q
              (fun a : Fin 2 => if a = 0 then basis i else basis j))
            (fun J₀ => tensor0SComponent (I := I) W (fun i => basis i) J₀) I₀ := by
  classical
  rw [movingMetricReaction_eq_in_basis (I := I) (M := M) g Q W basis hg]
  unfold ricciReactionContractInBasis
  have hcanon := basisInvMetric_isInverse (I := I) (g t) x basis
  have hid := metricInverseInBasis_identity_of_orthonormal
    (I := I) (g t) basis horth
  have heq : basisInvMetric (I := I) (g t) x basis =
      identityInvMetric (Idx := Idx) :=
    metricInv_unique (I := I) (M := M) (g t) x basis _ _ hcanon hid
  rw [heq]
  exact metricVariationContract_identityInvMetric
    (Idx := Idx)
    (fun i j => Q (fun a : Fin 2 => if a = 0 then basis i else basis j))
    (fun I₀ => tensor0SComponent (I := I) W (fun i => basis i) I₀)
    (fun J₀ => tensor0SComponent (I := I) W (fun i => basis i) J₀)

theorem ricciReactionCoordinateArray_bound
    {Idx : Type*} [Fintype Idx]
    (q : Idx → Idx → Real) (Wc : (Fin 2 → Idx) → Real)
    {B : Real} (hB : 0 ≤ B) (hq : ∀ i j : Idx, |q i j| ≤ B) :
    |2 * ∑ I₀ : Fin 2 → Idx, Wc I₀ * covariantEndomorphismActionArray q Wc I₀| ≤
      2 * (Fintype.card (Fin 2 → Idx) : Real) *
        ((2 : Real) * (Fintype.card Idx : Real) * B) * compNormSqMulti Wc := by
  classical
  let N : Real := compNormSqMulti Wc
  have hN : 0 ≤ N := by
    simpa only [N] using compNormSqMulti_nonneg Wc
  have hsqrt : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hinner :
      |∑ I₀ : Fin 2 → Idx, Wc I₀ * covariantEndomorphismActionArray q Wc I₀| ≤
        ∑ _I₀ : Fin 2 → Idx,
          Real.sqrt N *
            ((2 : Real) * (Fintype.card Idx : Real) * B * Real.sqrt N) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun I₀ _ => ?_
    rw [abs_mul]
    have hW : |Wc I₀| ≤ Real.sqrt N := by
      simpa only [N] using abs_le_sqrt_compNormSqMulti Wc I₀
    have hstar : |covariantEndomorphismActionArray q Wc I₀| ≤
        (2 : Real) * (Fintype.card Idx : Real) * B * Real.sqrt N := by
      have hstar0 := abs_covariantEndomorphismActionArray_le q Wc B hB hq I₀
      norm_num at hstar0
      simpa only [N] using hstar0
    exact mul_le_mul hW hstar (abs_nonneg _) hsqrt
  have hconst :
      (∑ _I₀ : Fin 2 → Idx,
          Real.sqrt N *
            ((2 : Real) * (Fintype.card Idx : Real) * B * Real.sqrt N)) =
        (Fintype.card (Fin 2 → Idx) : Real) *
          (Real.sqrt N *
            ((2 : Real) * (Fintype.card Idx : Real) * B * Real.sqrt N)) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsqrt_sq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN
  rw [abs_mul, show |(2 : Real)| = 2 by norm_num]
  calc
    2 * |∑ I₀ : Fin 2 → Idx, Wc I₀ * covariantEndomorphismActionArray q Wc I₀| ≤
        2 * ((Fintype.card (Fin 2 → Idx) : Real) *
          (Real.sqrt N *
            ((2 : Real) * (Fintype.card Idx : Real) * B * Real.sqrt N))) := by
      exact mul_le_mul_of_nonneg_left (le_trans hinner (le_of_eq hconst)) (by norm_num)
    _ = 2 * (Fintype.card (Fin 2 → Idx) : Real) *
          ((2 : Real) * (Fintype.card Idx : Real) * B) * N := by
      rw [show Real.sqrt N *
          ((2 : Real) * (Fintype.card Idx : Real) * B * Real.sqrt N) =
            ((2 : Real) * (Fintype.card Idx : Real) * B) *
              (Real.sqrt N * Real.sqrt N) by ring, hsqrt_sq]
      ring
    _ = 2 * (Fintype.card (Fin 2 → Idx) : Real) *
          ((2 : Real) * (Fintype.card Idx : Real) * B) *
            compNormSqMulti Wc := by simp only [N]

omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] in
theorem movingMetricReaction_bound
    {x : M} {t B : Real}
    (g : Real → SmoothRiemannianMetric I M)
    (Q W : Tensor0SSpace 2 I x)
    (hB : 0 ≤ B)
    (hQ : ∀ v w : TangentSpace I x,
      |eval02 (I := I) (M := M) Q v w| ≤
        B * Real.sqrt ((g t).inner x v v) *
          Real.sqrt ((g t).inner x w w))
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real => (g r).inner x X Y)
        ((-2 : Real) * Q (fun a : Fin 2 => if a = 0 then X else Y)) t) :
    |movingMetricReaction (I := I) (M := M) (g t) x Q W| ≤
      (2 * (Fintype.card
          (Fin 2 → Fin (Module.finrank Real E)) : Real) *
        ((2 : Real) * (Module.finrank Real E : Real) * B)) *
          normSq0S (I := I) (g t) x 2 W := by
  classical
  obtain ⟨e, basis, hbasis, horth⟩ :=
    DifferentialGeometry.Analysis.Sobolev.TensorHilbert.exists_orthoFrame_basis_E
      (I := I) (M := M) (g t) x
  have horth' : ∀ i j : Fin (Module.finrank Real E),
      (g t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0 := by
    intro i j
    rw [hbasis i, hbasis j]
    exact horth i j
  let q : Fin (Module.finrank Real E) → Fin (Module.finrank Real E) → Real :=
    fun i j => Q (fun a : Fin 2 => if a = 0 then basis i else basis j)
  let Wc : (Fin 2 → Fin (Module.finrank Real E)) → Real :=
    fun I₀ => tensor0SComponent (I := I) W (fun i => basis i) I₀
  have hq : ∀ i j : Fin (Module.finrank Real E), |q i j| ≤ B := by
    intro i j
    have hunit_i : (g t).inner x (basis i) (basis i) = 1 := by
      simpa using horth' i i
    have hunit_j : (g t).inner x (basis j) (basis j) = 1 := by
      simpa using horth' j j
    simpa [q, eval02, hunit_i, hunit_j] using hQ (basis i) (basis j)
  have harray := ricciReactionCoordinateArray_bound q Wc hB hq
  have harray' :
      |2 * ∑ I₀ : Fin 2 → Fin (Module.finrank Real E),
          tensor0SComponent (I := I) W (fun i => basis i) I₀ *
            covariantEndomorphismActionArray
              (fun i j => Q
                (fun a : Fin 2 => if a = 0 then basis i else basis j))
              (fun J₀ => tensor0SComponent (I := I) W (fun i => basis i) J₀) I₀| ≤
        2 * (Fintype.card
            (Fin 2 → Fin (Module.finrank Real E)) : Real) *
          ((2 : Real) * (Fintype.card
            (Fin (Module.finrank Real E)) : Real) * B) * compNormSqMulti Wc := by
    simpa only [q, Wc] using harray
  have hreact := movingMetricReaction_eq_in_orthonormal_basis
    (I := I) (M := M) g Q W basis horth' hg
  rw [hreact]
  refine le_trans harray' ?_
  simp only [Wc, tensor0SComponent_apply]
  rw [compNormSqMulti_orthoBasis_eq_normSq0S
    (I := I) (g t) basis horth' W]
  simp only [Fintype.card_fin]
  exact le_rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem metricTrace_operator_norm_bound
    {x : M} (g : SmoothRiemannianMetric I M)
    (Q : Tensor0SSpace 2 I x) {B : Real}
    (hQ : ∀ v w : TangentSpace I x,
      |eval02 (I := I) (M := M) Q v w| ≤
        B * Real.sqrt (g.inner x v v) *
          Real.sqrt (g.inner x w w)) :
    |metricTracePair0SAt (I := I) g Q| ≤
      (Module.finrank Real E : Real) * B := by
  classical
  obtain ⟨e, basis, hbasis, horth⟩ :=
    DifferentialGeometry.Analysis.Sobolev.TensorHilbert.exists_orthoFrame_basis_E
      (I := I) (M := M) g x
  have horth' : ∀ i j : Fin (Module.finrank Real E),
      g.inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0 := by
    intro i j
    rw [hbasis i, hbasis j]
    exact horth i j
  have hinv := metricInverseInBasis_identity_of_orthonormal
    (I := I) g basis horth'
  have htrace : metricTracePair0SAt (I := I) g Q =
      ∑ i : Fin (Module.finrank Real E),
        Q (vec2 (I := I) (basis i) (basis i)) := by
    rw [metricTracePair0SAt_eq_sum_basis (I := I) g basis
      (identityInvMetric (Idx := Fin (Module.finrank Real E))) hinv Q]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp only [identityInvMetric_apply_self, one_mul]
    · intro j _ hji
      rw [identityInvMetric,
        diagonalInvMetric_eq_zero_of_ne (fun hij => hji hij.symm), zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [htrace]
  calc
    |∑ i : Fin (Module.finrank Real E),
        Q (vec2 (I := I) (basis i) (basis i))| ≤
        ∑ i : Fin (Module.finrank Real E),
          |Q (vec2 (I := I) (basis i) (basis i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank Real E), B := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hunit : g.inner x (basis i) (basis i) = 1 := by
        simpa using horth' i i
      have hvec :
          vec2 (I := I) (basis i) (basis i) = fun _ : Fin 2 => basis i := by
        funext a
        simp [vec2]
      rw [hvec]
      simpa [eval02, hunit] using hQ (basis i) (basis i)
    _ = (Module.finrank Real E : Real) * B := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem traceTimeDerivMetric_bound
    {x : M} {t : Real}
    (g : Real → SmoothRiemannianMetric I M)
    (Q : Tensor0SSpace 2 I x)
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real => (g r).inner x X Y)
        ((-2 : Real) * Q (vec2 (I := I) X Y)) t) :
    traceTimeDerivMetric (I := I) g t x =
      (-2 : Real) * metricTracePair0SAt (I := I) (g t) Q := by
  classical
  let Gmat : Matrix (Fin (Module.finrank Real E))
      (Fin (Module.finrank Real E)) Real :=
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g t) x x
  let dG : Matrix (Fin (Module.finrank Real E))
      (Fin (Module.finrank Real E)) Real :=
    Matrix.of fun i j =>
      deriv (fun r : Real => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g r) x x i j) t
  have htrace : traceTimeDerivMetric (I := I) g t x =
      Matrix.trace (Gmat⁻¹ * dG) := by
    simp only [traceTimeDerivMetric_eq, Gmat, dG]
  have hdG : dG =
      Matrix.of fun i j : Fin (Module.finrank Real E) =>
        (-2 : Real) * Q (vec2 (I := I)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x)) := by
    ext i j
    simpa only [dG, Matrix.of_apply, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply] using
      (hg (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x)).deriv
  have hInvSymm : ∀ i j : Fin (Module.finrank Real E),
      Gmat⁻¹ j i = Gmat⁻¹ i j := by
    intro i j
    have hHerm :
        ((DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g t) x x)⁻¹).IsHermitian :=
      (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_isHermitian (I := I) (g t) x x).inv
    simpa only [Gmat, star_trivial] using hHerm.apply i j
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x
  let basis := DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) x hx
  have hinv := chartInvGram_inverse (I := I) (g t) x hx
  have hscalar : metricTracePair0SAt (I := I) (g t) Q =
      ∑ i : Fin (Module.finrank Real E),
        ∑ j : Fin (Module.finrank Real E),
          Gmat⁻¹ i j * Q (vec2 (I := I)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x)) := by
    rw [metricTracePair0SAt_eq_sum_basis (I := I) (g t) basis
      (chartInvGramMatrix (I := I) (g t) x x) hinv Q]
    simp only [basis, Gmat, chartInvGramMatrix, DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
  rw [htrace, hdG]
  calc
    Matrix.trace
        (Gmat⁻¹ *
          Matrix.of fun i j : Fin (Module.finrank Real E) =>
            (-2 : Real) * Q (vec2 (I := I)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x))) =
        Matrix.trace
          ((Matrix.of fun i j : Fin (Module.finrank Real E) =>
            (-2 : Real) * Q (vec2 (I := I)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x))) * Gmat⁻¹) := by
      rw [Matrix.trace_mul_comm]
    _ = ∑ i : Fin (Module.finrank Real E),
          ∑ j : Fin (Module.finrank Real E),
            ((-2 : Real) * Q (vec2 (I := I)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x))) * Gmat⁻¹ j i := by
      simp [Matrix.trace, Matrix.mul_apply]
    _ = (-2 : Real) *
          (∑ i : Fin (Module.finrank Real E),
            ∑ j : Fin (Module.finrank Real E),
              Gmat⁻¹ i j * Q (vec2 (I := I)
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x)
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x))) := by
      simp_rw [hInvSymm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = (-2 : Real) * metricTracePair0SAt (I := I) (g t) Q := by
      rw [hscalar]

omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] in
theorem moving_metric_reaction_and_volume_bound
    {x : M} {t B : Real}
    (g : Real → SmoothRiemannianMetric I M)
    (Q W : Tensor0SSpace 2 I x)
    (hB : 0 ≤ B)
    (hQ : ∀ v w : TangentSpace I x,
      |eval02 (I := I) (M := M) Q v w| ≤
        B * Real.sqrt ((g t).inner x v v) *
          Real.sqrt ((g t).inner x w w))
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real => (g r).inner x X Y)
        ((-2 : Real) * Q (vec2 (I := I) X Y)) t) :
    |movingMetricReaction (I := I) (M := M) (g t) x Q W +
        (1 / 2 : Real) * traceTimeDerivMetric (I := I) g t x *
          normSq0S (I := I) (g t) x 2 W| ≤
      ((2 * (Fintype.card
          (Fin 2 → Fin (Module.finrank Real E)) : Real) *
        ((2 : Real) * (Module.finrank Real E : Real) * B)) +
        (Module.finrank Real E : Real) * B) *
          normSq0S (I := I) (g t) x 2 W := by
  have hg' : ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real => (g r).inner x X Y)
        ((-2 : Real) * Q
          (fun a : Fin 2 => if a = 0 then X else Y)) t := by
    intro X Y
    change HasDerivAt (fun r : Real => (g r).inner x X Y)
      ((-2 : Real) * Q (vec2 (I := I) X Y)) t
    exact hg X Y
  have hreact := movingMetricReaction_bound (I := I) (M := M)
    g Q W hB hQ hg'
  have htrace : |traceTimeDerivMetric (I := I) g t x| ≤
      2 * ((Module.finrank Real E : Real) * B) := by
    rw [traceTimeDerivMetric_bound (I := I) (M := M) g Q hg, abs_mul]
    rw [show |(-2 : Real)| = 2 by norm_num]
    exact
      mul_le_mul_of_nonneg_left
        (metricTrace_operator_norm_bound (I := I) (M := M) (g t) Q hQ)
        (show (0 : Real) ≤ 2 by norm_num)
  have hN : 0 ≤ normSq0S (I := I) (g t) x 2 W :=
    normSq0S_nonneg (I := I) (g t) x 2 W
  have hvol :
      |(1 / 2 : Real) * traceTimeDerivMetric (I := I) g t x *
          normSq0S (I := I) (g t) x 2 W| ≤
        ((Module.finrank Real E : Real) * B) *
          normSq0S (I := I) (g t) x 2 W := by
    calc
      |(1 / 2 : Real) * traceTimeDerivMetric (I := I) g t x *
          normSq0S (I := I) (g t) x 2 W| =
          (1 / 2 : Real) * |traceTimeDerivMetric (I := I) g t x| *
            normSq0S (I := I) (g t) x 2 W := by
        rw [abs_mul, abs_mul, abs_of_nonneg hN]
        norm_num
      _ ≤ (1 / 2 : Real) *
          (2 * ((Module.finrank Real E : Real) * B)) *
            normSq0S (I := I) (g t) x 2 W := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htrace (by norm_num)) hN
      _ = ((Module.finrank Real E : Real) * B) *
          normSq0S (I := I) (g t) x 2 W := by ring
  calc
    |movingMetricReaction (I := I) (M := M) (g t) x Q W +
        (1 / 2 : Real) * traceTimeDerivMetric (I := I) g t x *
          normSq0S (I := I) (g t) x 2 W| ≤
        |movingMetricReaction (I := I) (M := M) (g t) x Q W| +
          |(1 / 2 : Real) * traceTimeDerivMetric (I := I) g t x *
          normSq0S (I := I) (g t) x 2 W| := abs_add_le _ _
    _ ≤ (2 * (Fintype.card
          (Fin 2 → Fin (Module.finrank Real E)) : Real) *
        ((2 : Real) * (Module.finrank Real E : Real) * B)) *
          normSq0S (I := I) (g t) x 2 W +
        ((Module.finrank Real E : Real) * B) *
          normSq0S (I := I) (g t) x 2 W := add_le_add hreact hvol
    _ = ((2 * (Fintype.card
          (Fin 2 → Fin (Module.finrank Real E)) : Real) *
        ((2 : Real) * (Module.finrank Real E : Real) * B)) +
        (Module.finrank Real E : Real) * B) *
          normSq0S (I := I) (g t) x 2 W := by ring

def movingMetricDifferenceEnergy
    (g₀ g₁ : Real → SmoothRiemannianMetric I M) (t : Real) : Real :=
  ∫ x, movingMetricDifferenceNormSq (I := I) (M := M) g₀ g₁ t x
    ∂(riemannianMeasureFamily (I := I) (M := M) g₀ t)

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem movingMetricDifferenceEnergy_continuousOn
    (g₀ g₁ : Real → SmoothRiemannianMetric I M) {K : Set Real}
    (hK : IsCompact K)
    (h₀ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContinuousOn
        (fun p : Real × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₀ p.1) x₀ p.2 i j)
        (K ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (h₁ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContinuousOn
        (fun p : Real × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (K ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContinuousOn (movingMetricDifferenceEnergy (I := I) (M := M) g₀ g₁) K := by
  classical
  have h₀' : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContinuousOn
        (fun q : {t : Real // t ∈ K} × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₀ q.1.1) x₀ q.2 i j)
        {q : {t : Real // t ∈ K} × M |
          q.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet} := by
    intro x₀ i j
    have hincl : Continuous
        (fun q : {t : Real // t ∈ K} × M => ((q.1 : Real), q.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hcomp := (h₀ x₀ i j).comp
      (s := {q : {t : Real // t ∈ K} × M |
        q.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet}) hincl.continuousOn
      (fun q hq ↦ ⟨q.1.2, hq⟩)
    exact hcomp.congr fun _ _ => rfl
  have h₁' : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContinuousOn
        (fun q : {t : Real // t ∈ K} × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₁ q.1.1) x₀ q.2 i j)
        {q : {t : Real // t ∈ K} × M |
          q.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet} := by
    intro x₀ i j
    have hincl : Continuous
        (fun q : {t : Real // t ∈ K} × M => ((q.1 : Real), q.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hcomp := (h₁ x₀ i j).comp
      (s := {q : {t : Real // t ∈ K} × M |
        q.2 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet}) hincl.continuousOn
      (fun q hq ↦ ⟨q.1.2, hq⟩)
    exact hcomp.congr fun _ _ => rfl
  have hmetric₀ := metricTensorCont_of_chartGram (I := I) (M := M) g₀ h₀'
  have hmetric₁ := metricTensorCont_of_chartGram (I := I) (M := M) g₁ h₁'
  have hdiffRaw := hmetric₁.add
    (tensor0SFamilyContinuousOnSet.const_smul (I := I) (M := M) (-1) hmetric₀)
  have hdiff : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 K
      (fun t x ↦ metricDifference02Field (I := I) (g₁ t) (g₀ t) x) := by
    refine tensor0SFamilyContinuousOnSet.congr (I := I) (M := M) hdiffRaw ?_
    intro t ht x
    apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).injective
    refine ContinuousMultilinearMap.ext (fun v => ?_)
    rw [tensor0SSpaceFiberContinuousLinearEquiv_apply_apply,
      tensor0SSpaceFiberContinuousLinearEquiv_apply_apply]
    change Tensor0SSpace.eval
      ((metricTensorField (I := I) (g₁ t)) x +
        (-1 : Real) • (metricTensorField (I := I) (g₀ t)) x) v =
      Tensor0SSpace.eval
        (metricDifference02Field (I := I) (g₁ t) (g₀ t) x) v
    rw [Tensor0SSpace.eval_add, Tensor0SSpace.eval_smul,
      metricDifference02Field_eval_local, metricTensorField_eval,
      metricTensorField_eval, metricDifference02_apply]
    rw [sub_eq_add_neg, neg_smul, one_smul]
  have hnormSub := normSq0S_family_continuousOn (I := I) (M := M) g₀
    (fun t x ↦ metricDifference02Field (I := I) (g₁ t) (g₀ t) x) h₀' hdiff
  have hnorm : ContinuousOn
      (fun p : Real × M ↦ normSq0S (I := I) (g₀ p.1) p.2 2
        (metricDifference02Field (I := I) (g₁ p.1) (g₀ p.1) p.2))
      (K ×ˢ (Set.univ : Set M)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let pull : {p : Real × M // p ∈ K ×ˢ (Set.univ : Set M)} →
        {t : Real // t ∈ K} × M := fun p ↦ (⟨p.1.1, p.2.1⟩, p.1.2)
    have hpull : Continuous pull := by
      exact (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val))
    exact (hnormSub.comp hpull).congr fun _ => rfl
  change ContinuousOn
    (fun t : Real ↦
      ∫ x, normSq0S (I := I) (g₀ t) x 2
        (metricDifference02Field (I := I) (g₁ t) (g₀ t) x)
        ∂(riemannianMeasureFamily (I := I) (M := M) g₀ t)) K
  exact integral_family_cont (I := I) (M := M) hK h₀ hnorm

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
theorem movingMetricDifferenceNormSq_smooth
    (g₀ g₁ : Real → SmoothRiemannianMetric I M) {U : Set Real}
    (hU : IsOpen U)
    (h₀ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₀ p.1) x₀ p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (h₁ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M ↦
        movingMetricDifferenceNormSq (I := I) (M := M) g₀ g₁ p.1 p.2)
      (U ×ˢ (Set.univ : Set M)) := by
  classical
  intro p hp
  let x₀ : M := p.2
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  let b : Module.Basis (Fin (Module.finrank Real E)) Real E := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
  have hx : x₀ ∈ e.baseSet := by
    simpa only [e, x₀] using
      mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) p.2
  let G₀ : Real × M →
      Matrix (Fin (Module.finrank Real E)) (Fin (Module.finrank Real E)) Real :=
    fun q ↦ DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₀ q.1) x₀ q.2
  let G₁ : Real × M →
      Matrix (Fin (Module.finrank Real E)) (Fin (Module.finrank Real E)) Real :=
    fun q ↦ DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₁ q.1) x₀ q.2
  have hG₀ (i j : Fin (Module.finrank Real E)) :
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun q ↦ G₀ q i j) p := by
    simpa only [G₀] using
      (h₀ x₀ i j).contMDiffAt
        ((hU.prod e.open_baseSet).mem_nhds ⟨hp.1, hx⟩)
  have hG₁ (i j : Fin (Module.finrank Real E)) :
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun q ↦ G₁ q i j) p := by
    simpa only [G₁] using
      (h₁ x₀ i j).contMDiffAt
        ((hU.prod e.open_baseSet).mem_nhds ⟨hp.1, hx⟩)
  have det_smooth
      (G : Real × M →
        Matrix (Fin (Module.finrank Real E)) (Fin (Module.finrank Real E)) Real)
      (hG : ∀ i j : Fin (Module.finrank Real E),
        ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
          (fun q ↦ G q i j) p) :
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun q ↦ (G q).det) p := by
    have heq : (fun q ↦ (G q).det) = fun q ↦
        ∑ σ : Equiv.Perm (Fin (Module.finrank Real E)),
          ((Equiv.Perm.sign σ : Int) : Real) * ∏ i, G q (σ i) i := by
      funext q
      rw [Matrix.det_apply]
      simp [Units.smul_def]
    rw [heq]
    refine ContMDiffAt.sum fun σ _ ↦ ?_
    exact (contMDiffAt_const (c := ((Equiv.Perm.sign σ : ℤ) : Real))).mul
      (ContMDiffAt.prod fun i _ ↦ hG (σ i) i)
  have hdet := det_smooth G₀ hG₀
  have hadj (i j : Fin (Module.finrank Real E)) :
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun q ↦ (G₀ q).adjugate i j) p := by
    simp_rw [Matrix.adjugate_apply]
    apply det_smooth
    intro a c
    by_cases ha : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact contMDiffAt_const
    · simp only [Matrix.updateRow_ne ha]
      exact hG₀ a c
  have hdetne : (G₀ p).det ≠ 0 := by
    exact ne_of_gt
      (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos (I := I) (g₀ p.1) x₀ hx)
  have hInv (i j : Fin (Module.finrank Real E)) :
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun q ↦ (G₀ q)⁻¹ i j) p := by
    have heq : (fun q ↦ (G₀ q)⁻¹ i j) =
        fun q ↦ ((G₀ q).det)⁻¹ * (G₀ q).adjugate i j := by
      funext q
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    rw [heq]
    exact (hdet.inv₀ hdetne).mul (hadj i j)
  let W : (Real × M) →
      (Fin 2 → Fin (Module.finrank Real E)) → Real := fun q I₀ ↦
    G₁ q (I₀ 0) (I₀ 1) - G₀ q (I₀ 0) (I₀ 1)
  have hW (I₀ : Fin 2 → Fin (Module.finrank Real E)) :
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun q ↦ W q I₀) p := by
    exact (hG₁ (I₀ 0) (I₀ 1)).sub (hG₀ (I₀ 0) (I₀ 1))
  let rhs : Real × M → Real := fun q ↦
    ∑ I₀ : Fin 2 → Fin (Module.finrank Real E),
      ∑ J₀ : Fin 2 → Fin (Module.finrank Real E),
        (∏ a : Fin 2, (G₀ q)⁻¹ (I₀ a) (J₀ a)) * W q I₀ * W q J₀
  have hrhs : ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞ rhs p := by
    refine ContMDiffAt.sum fun I₀ _ ↦ ContMDiffAt.sum fun J₀ _ ↦ ?_
    have hpInv : ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun q ↦ ∏ a : Fin 2, (G₀ q)⁻¹ (I₀ a) (J₀ a)) p :=
      ContMDiffAt.prod fun a _ ↦ hInv (I₀ a) (J₀ a)
    exact (hpInv.mul (hW I₀)).mul (hW J₀)
  have heq :
      (fun q : Real × M ↦
        movingMetricDifferenceNormSq (I := I) (M := M) g₀ g₁ q.1 q.2) =ᶠ[nhds p] rhs := by
    filter_upwards [(hU.prod e.open_baseSet).mem_nhds ⟨hp.1, hx⟩] with q hq
    have hinv : MetricInverseInBasis (I := I) (g₀ q.1) q.2
        (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) p.2 hq.2)
        (fun i j ↦ (G₀ q)⁻¹ i j) := by
      simpa only [G₀, x₀, chartInvGramMatrix] using
        chartInvGram_inverse (I := I) (g₀ q.1) p.2 hq.2
    rw [movingMetricDifferenceNormSq,
      normSq0S_eq_coord (I := I) (g₀ q.1) q.2 2
        (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) p.2 hq.2)
        (fun i j ↦ (G₀ q)⁻¹ i j) hinv
        (metricDifference02Field (I := I) (g₁ q.1) (g₀ q.1) q.2)]
    unfold coordInner0S rhs
    refine Finset.sum_congr rfl fun I₀ _ ↦ Finset.sum_congr rfl fun J₀ _ ↦ ?_
    have hcomp (K₀ : Fin 2 → Fin (Module.finrank Real E)) :
        tensor0SComponent (I := I)
            (metricDifference02Field (I := I) (g₁ q.1) (g₀ q.1) q.2)
            (fun i ↦ DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) p.2 hq.2 i) K₀ = W q K₀ := by
      rw [tensor0SComponent_apply]
      change Tensor0SSpace.eval
          (metricDifference02Field (I := I) (g₁ q.1) (g₀ q.1) q.2)
          (fun a ↦ DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) p.2 hq.2 (K₀ a)) = _
      rw [metricDifference02Field_eval_local, metricDifference02_apply]
      simp only [G₀, G₁, W]
      have hslot (a : Fin 2) :
          DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) p.2 hq.2 (K₀ a) =
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) p.2 (K₀ a) q.2 := by
        exact DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply (I := I) p.2 hq.2 (K₀ a)
      rw [hslot 0, hslot 1, ← DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, ← DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
    rw [hcomp I₀, hcomp J₀]
  exact (hrhs.congr_of_eventuallyEq heq).contMDiffWithinAt

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [I.Boundaryless]
  [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
theorem movingMetricDifferenceNormSq_time_deriv {x : M} {t : Real}
    (g₀ g₁ : Real → SmoothRiemannianMetric I M)
    (Q Wdot : Tensor0SSpace 2 I x)
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real ↦ (g₀ r).inner x X Y)
        ((-2 : Real) * Q (fun a : Fin 2 => if a = 0 then X else Y)) t)
    (hW : ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real ↦ metricDifference02 (I := I) (g₁ r) (g₀ r) x X Y)
        (Tensor0SSpace.toModel Wdot
          (fun a : Fin 2 => if a = 0 then X else Y)) t) :
    HasDerivAt
      (fun r : Real ↦ movingMetricDifferenceNormSq (I := I) (M := M) g₀ g₁ r x)
      (movingMetricReaction (I := I) (M := M) (g₀ t) x Q
          (metricDifference02Field (I := I) (g₁ t) (g₀ t) x) +
        2 * inner0S (I := I) (g₀ t) x 2 Wdot
          (metricDifference02Field (I := I) (g₁ t) (g₀ t) x)) t := by
  classical
  let basis : Module.Basis
      (Fin (Module.finrank Real (TangentSpace I x))) Real (TangentSpace I x) :=
    Module.finBasis Real (TangentSpace I x)
  let gInv : Real →
      Fin (Module.finrank Real (TangentSpace I x)) →
      Fin (Module.finrank Real (TangentSpace I x)) → Real := fun r ↦
    basisInvMetric (I := I) (g₀ r) x basis
  let ric :
      Fin (Module.finrank Real (TangentSpace I x)) →
      Fin (Module.finrank Real (TangentSpace I x)) → Real := fun i j ↦
    Q (fun a : Fin 2 => if a = 0 then basis i else basis j)
  let gInvDt :
      Fin (Module.finrank Real (TangentSpace I x)) →
      Fin (Module.finrank Real (TangentSpace I x)) → Real := fun i j ↦
    -(∑ p, ∑ q, gInv t i p * ((-2 : Real) * ric p q) * gInv t q j)
  let T : Real → Tensor0SSpace 2 I x := fun r ↦
    metricDifference02Field (I := I) (g₁ r) (g₀ r) x
  let Tdt :
      (Fin 2 → Fin (Module.finrank Real (TangentSpace I x))) → Real := fun I₀ ↦
    tensor0SComponent (I := I) Wdot (fun i ↦ basis i) I₀
  have hinvAll (r : Real) :
      MetricInverseInBasis (I := I) (g₀ r) x basis (gInv r) := by
    simpa only [gInv, MetricInverseInBasis, MetricInverseInBasis] using
      basisInvMetric_isInverse (I := I) (g₀ r) x basis
  have hgInv (i j : Fin (Module.finrank Real (TangentSpace I x))) :
      HasDerivWithinAt (fun r : Real ↦ gInv r i j) (gInvDt i j) Set.univ t := by
    simpa [gInv, gInvDt, ric] using
      (hasDerivAt_basisInvMetric (I := I) g₀
        (fun p q ↦ (-2 : Real) * ric p q) basis
        (fun p q ↦ by simpa [ric] using hg (basis p) (basis q)) i j)
  have hT (I₀ : Fin 2 → Fin (Module.finrank Real (TangentSpace I x))) :
      HasDerivWithinAt
        (fun r : Real ↦ tensor0SComponent (I := I) (T r) (fun i ↦ basis i) I₀)
        (Tdt I₀) Set.univ t := by
    have hslots :
        (fun a : Fin 2 ↦ basis (I₀ a)) =
          fun a : Fin 2 ↦ if a = 0 then basis (I₀ 0) else basis (I₀ 1) := by
      funext a
      fin_cases a <;> simp
    change HasDerivWithinAt
      (fun r : Real ↦
        metricDifference02 (I := I) (g₁ r) (g₀ r) x (basis (I₀ 0)) (basis (I₀ 1)))
      (Tensor0SSpace.toModel Wdot (fun a : Fin 2 ↦ basis (I₀ a))) Set.univ t
    rw [hslots]
    exact (hW (basis (I₀ 0)) (basis (I₀ 1))).hasDerivWithinAt
  have hTdot (I₀ : Fin 2 → Fin (Module.finrank Real (TangentSpace I x))) :
      tensor0SComponent (I := I) Wdot (fun i ↦ basis i) I₀ = Tdt I₀ := by
    rfl
  have hflow (i j : Fin (Module.finrank Real (TangentSpace I x))) :
      gInvDt i j =
        2 * (∑ p, ∑ q, gInv t i p * gInv t j q * ric p q) := by
    have hterm :
        (∑ p, ∑ q, gInv t i p * ((-2 : Real) * ric p q) * gInv t q j) =
          ∑ p, ∑ q, (-2 : Real) *
            (gInv t i p * gInv t j q * ric p q) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [gInv]
      rw [basisInvMetric_symm (I := I) (g₀ t) x basis q j]
      ring
    have hfactor :
        (∑ p, ∑ q, (-2 : Real) *
            (gInv t i p * gInv t j q * ric p q)) =
          (-2 : Real) *
            (∑ p, ∑ q, gInv t i p * gInv t j q * ric p q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
    simp only [gInvDt]
    rw [hterm, hfactor]
    ring
  have hbase :=
    hasDerivWithinAt_normSq0S_of_metric_variation
      (I := I) (s := 2) (u := Set.univ) (t := t)
      g₀ gInv gInvDt ric T Tdt Wdot basis hinvAll hgInv hT hTdot hflow
  have hat := hbase.hasDerivAt (by simp)
  simpa only [movingMetricDifferenceNormSq, movingMetricReaction,
    ricciReactionContractInBasis, T, gInv, ric] using hat

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M]
  [SigmaCompactSpace M] in
theorem movingMetricDifferenceNormSq_ricciDeTurck_deriv {x : M} {t : Real}
    (g_bg : SmoothRiemannianMetric I M)
    (g₀ g₁ : Real → SmoothRiemannianMetric I M)
    (hPDE₀ : ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real ↦ (g₀ r).inner x X Y)
        (deTurckRicciRHS (I := I) g_bg (g₀ t) x X Y) t)
    (hPDE₁ : ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real ↦ (g₁ r).inner x X Y)
        (deTurckRicciRHS (I := I) g_bg (g₁ t) x X Y) t) :
    HasDerivAt
      (fun r : Real ↦ movingMetricDifferenceNormSq (I := I) (M := M) g₀ g₁ r x)
      (movingMetricReaction (I := I) (M := M) (g₀ t) x
          ((-1 / 2 : Real) • deTurckRHSField (I := I) g_bg (g₀ t) x)
          (metricDifference02Field (I := I) (g₁ t) (g₀ t) x) +
        2 * inner0S (I := I) (g₀ t) x 2
          (deTurckRHSField (I := I) g_bg (g₁ t) x -
            deTurckRHSField (I := I) g_bg (g₀ t) x)
          (metricDifference02Field (I := I) (g₁ t) (g₀ t) x)) t := by
  apply movingMetricDifferenceNormSq_time_deriv (I := I) (M := M) g₀ g₁
  · intro X Y
    convert hPDE₀ X Y using 1
    change (-2 : Real) *
        ((-1 / 2 : Real) * deTurckRicciRHS (I := I) g_bg (g₀ t) x X Y) =
      deTurckRicciRHS (I := I) g_bg (g₀ t) x X Y
    ring
  · intro X Y
    have hsub := (hPDE₁ X Y).sub (hPDE₀ X Y)
    change HasDerivAt
      (fun r : Real => (g₁ r).inner x X Y - (g₀ r).inner x X Y)
      (deTurckRicciRHS (I := I) g_bg (g₁ t) x X Y -
        deTurckRicciRHS (I := I) g_bg (g₀ t) x X Y) t
    exact hsub

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem movingMetricDifferenceEnergy_deriv
    (g₀ g₁ : Real → SmoothRiemannianMetric I M) {U : Set Real} {t : Real}
    (hU : IsOpen U) (ht : t ∈ U)
    (h₀ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₀ p.1) x₀ p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (h₁ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    HasDerivAt
      (movingMetricDifferenceEnergy (I := I) (M := M) g₀ g₁)
      (∫ x,
        deriv (fun r : Real ↦
            movingMetricDifferenceNormSq (I := I) (M := M) g₀ g₁ r x) t +
          (1 / 2 : Real) *
            traceTimeDerivMetric (I := I) g₀ t x *
              movingMetricDifferenceNormSq (I := I) (M := M) g₀ g₁ t x
        ∂(riemannianMeasureFamily (I := I) (M := M) g₀ t)) t := by
  have hsmooth := movingMetricDifferenceNormSq_smooth (I := I) (M := M) g₀ g₁ hU h₀ h₁
  change HasDerivAt
    (fun s : Real => ∫ x,
      movingMetricDifferenceNormSq (I := I) (M := M) g₀ g₁ s x
      ∂(riemannianMeasureFamily (I := I) (M := M) g₀ s)) _ t
  exact first_var_joint (I := I) (M := M) hU ht h₀ hsmooth

omit [NeZero (Module.finrank ℝ E)] in
theorem movingMetricDifferenceEnergy_ricciDeTurck_deriv
    (g_bg : SmoothRiemannianMetric I M)
    (g₀ g₁ : Real → SmoothRiemannianMetric I M) {U : Set Real} {t : Real}
    (hU : IsOpen U) (ht : t ∈ U)
    (h₀ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₀ p.1) x₀ p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (h₁ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hPDE₀ : ∀ x : M, ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real ↦ (g₀ r).inner x X Y)
        (deTurckRicciRHS (I := I) g_bg (g₀ t) x X Y) t)
    (hPDE₁ : ∀ x : M, ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real ↦ (g₁ r).inner x X Y)
        (deTurckRicciRHS (I := I) g_bg (g₁ t) x X Y) t) :
    HasDerivAt
      (movingMetricDifferenceEnergy (I := I) (M := M) g₀ g₁)
      (∫ x,
        movingMetricReaction (I := I) (M := M) (g₀ t) x
            ((-1 / 2 : Real) • deTurckRHSField (I := I) g_bg (g₀ t) x)
            (metricDifference02Field (I := I) (g₁ t) (g₀ t) x) +
          2 * inner0S (I := I) (g₀ t) x 2
            (deTurckRHSField (I := I) g_bg (g₁ t) x -
              deTurckRHSField (I := I) g_bg (g₀ t) x)
            (metricDifference02Field (I := I) (g₁ t) (g₀ t) x) +
          (1 / 2 : Real) * traceTimeDerivMetric (I := I) g₀ t x *
            movingMetricDifferenceNormSq (I := I) (M := M) g₀ g₁ t x
        ∂(riemannianMeasureFamily (I := I) (M := M) g₀ t)) t := by
  have hbase := movingMetricDifferenceEnergy_deriv (I := I) (M := M)
    g₀ g₁ hU ht h₀ h₁
  convert hbase using 1
  apply integral_congr_ae
  filter_upwards with x
  rw [(movingMetricDifferenceNormSq_ricciDeTurck_deriv (I := I) (M := M) g_bg g₀ g₁
    (hPDE₀ x) (hPDE₁ x)).deriv]

def movingMetricDifferenceEnergyRate
    (g_bg : SmoothRiemannianMetric I M)
    (g₀ g₁ : Real → SmoothRiemannianMetric I M) (t : Real) : Real :=
  ∫ x,
    movingMetricReaction (I := I) (M := M) (g₀ t) x
        ((-1 / 2 : Real) • deTurckRHSField (I := I) g_bg (g₀ t) x)
        (metricDifference02Field (I := I) (g₁ t) (g₀ t) x) +
      2 * inner0S (I := I) (g₀ t) x 2
        (deTurckRHSField (I := I) g_bg (g₁ t) x -
          deTurckRHSField (I := I) g_bg (g₀ t) x)
        (metricDifference02Field (I := I) (g₁ t) (g₀ t) x) +
      (1 / 2 : Real) * traceTimeDerivMetric (I := I) g₀ t x *
        movingMetricDifferenceNormSq (I := I) (M := M) g₀ g₁ t x
    ∂(riemannianMeasureFamily (I := I) (M := M) g₀ t)

omit [NeZero (Module.finrank ℝ E)] in
theorem movingMetricDifferenceEnergy_hasDerivAt
    (g_bg : SmoothRiemannianMetric I M)
    (g₀ g₁ : Real → SmoothRiemannianMetric I M) {U : Set Real} {t : Real}
    (hU : IsOpen U) (ht : t ∈ U)
    (h₀ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₀ p.1) x₀ p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (h₁ : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hPDE₀ : ∀ x : M, ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real ↦ (g₀ r).inner x X Y)
        (deTurckRicciRHS (I := I) g_bg (g₀ t) x X Y) t)
    (hPDE₁ : ∀ x : M, ∀ X Y : TangentSpace I x,
      HasDerivAt
        (fun r : Real ↦ (g₁ r).inner x X Y)
        (deTurckRicciRHS (I := I) g_bg (g₁ t) x X Y) t) :
    HasDerivAt
      (movingMetricDifferenceEnergy (I := I) (M := M) g₀ g₁)
      (movingMetricDifferenceEnergyRate (I := I) (M := M) g_bg g₀ g₁ t) t := by
  simpa only [movingMetricDifferenceEnergyRate] using
    movingMetricDifferenceEnergy_ricciDeTurck_deriv (I := I) (M := M) g_bg g₀ g₁
      hU ht h₀ h₁ hPDE₀ hPDE₁

omit [NeZero (Module.finrank ℝ E)] in
theorem movingMetricDifferenceEnergy_eq_zero
    (g_bg : SmoothRiemannianMetric I M)
    (g₀ g₁ : Real → SmoothRiemannianMetric I M) {T K : Real}
    (hT : 0 < T)
    (h₀s : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₀ p.1) x₀ p.2 i j)
        (Ioo (0 : Real) T ×ˢ
          (trivializationAt E (TangentSpace I) x₀).baseSet))
    (h₁s : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
        (fun p : Real × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (Ioo (0 : Real) T ×ˢ
          (trivializationAt E (TangentSpace I) x₀).baseSet))
    (h₀c : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContinuousOn
        (fun p : Real × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₀ p.1) x₀ p.2 i j)
        (Icc (0 : Real) T ×ˢ
          (trivializationAt E (TangentSpace I) x₀).baseSet))
    (h₁c : ∀ (x₀ : M) (i j : Fin (Module.finrank Real E)),
      ContinuousOn
        (fun p : Real × M ↦
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (Icc (0 : Real) T ×ˢ
          (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hPDE₀ : ∀ t ∈ Ioo (0 : Real) T, ∀ x : M,
      ∀ X Y : TangentSpace I x,
        HasDerivAt
          (fun r : Real ↦ (g₀ r).inner x X Y)
          (deTurckRicciRHS (I := I) g_bg (g₀ t) x X Y) t)
    (hPDE₁ : ∀ t ∈ Ioo (0 : Real) T, ∀ x : M,
      ∀ X Y : TangentSpace I x,
        HasDerivAt
          (fun r : Real ↦ (g₁ r).inner x X Y)
          (deTurckRicciRHS (I := I) g_bg (g₁ t) x X Y) t)
    (hinit : g₁ 0 = g₀ 0)
    (hbound : ∀ t ∈ Ioo (0 : Real) T,
      movingMetricDifferenceEnergyRate (I := I) (M := M) g_bg g₀ g₁ t ≤
        K * movingMetricDifferenceEnergy (I := I) (M := M) g₀ g₁ t) :
    ∀ t ∈ Icc (0 : Real) T,
      movingMetricDifferenceEnergy (I := I) (M := M) g₀ g₁ t = 0 := by
  have hcont : ContinuousOn
      (movingMetricDifferenceEnergy (I := I) (M := M) g₀ g₁) (Icc (0 : Real) T) :=
    movingMetricDifferenceEnergy_continuousOn (I := I) (M := M) g₀ g₁ isCompact_Icc h₀c h₁c
  have hzero : movingMetricDifferenceEnergy (I := I) (M := M) g₀ g₁ 0 = 0 := by
    have hfield : ∀ x : M,
        metricDifference02Field (I := I) (g₁ 0) (g₀ 0) x = 0 := by
      intro x
      rw [hinit]
      apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).injective
      refine ContinuousMultilinearMap.ext (fun v => ?_)
      rw [tensor0SSpaceFiberContinuousLinearEquiv_apply_apply,
        tensor0SSpaceFiberContinuousLinearEquiv_apply_apply]
      change Tensor0SSpace.eval
          (metricDifference02Field (I := I) (g₀ 0) (g₀ 0) x) v =
        Tensor0SSpace.eval (0 : Tensor0SSpace 2 I x) v
      rw [metricDifference02Field_eval_local, metricDifference02_apply,
        Tensor0SSpace.eval_zero]
      simp
    unfold movingMetricDifferenceEnergy movingMetricDifferenceNormSq
    simp [hfield, normSq0S, inner0S, MetricFiberData.inner]
  have hnonneg : ∀ t ∈ Icc (0 : Real) T,
      0 ≤ movingMetricDifferenceEnergy (I := I) (M := M) g₀ g₁ t := by
    intro t _
    exact integral_nonneg fun x ↦
      normSq0S_nonneg (I := I) (g₀ t) x 2
        (metricDifference02Field (I := I) (g₁ t) (g₀ t) x)
  have hderiv : ∀ t ∈ Ioo (0 : Real) T,
      HasDerivAt
        (movingMetricDifferenceEnergy (I := I) (M := M) g₀ g₁)
        (movingMetricDifferenceEnergyRate (I := I) (M := M) g_bg g₀ g₁ t) t := by
    intro t ht
    exact movingMetricDifferenceEnergy_hasDerivAt (I := I) (M := M) g_bg g₀ g₁
      isOpen_Ioo ht h₀s h₁s (hPDE₀ t ht) (hPDE₁ t ht)
  exact DifferentialGeometry.Analysis.ODE.gronwall_zero_on hT
    (movingMetricDifferenceEnergy (I := I) (M := M) g₀ g₁)
    (movingMetricDifferenceEnergyRate (I := I) (M := M) g_bg g₀ g₁)
    hcont hzero hnonneg hderiv hbound

end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurck/Solution/MovingMetricDifferenceEnergy.lean ======
