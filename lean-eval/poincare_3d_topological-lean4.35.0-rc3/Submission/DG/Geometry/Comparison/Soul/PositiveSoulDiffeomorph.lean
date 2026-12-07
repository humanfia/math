-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/SecondDerivative.lean, DifferentialGeometry/Geometry/Comparison/Variation/RadialCurvatureEstimate.lean, DifferentialGeometry/Geometry/Curvature/CompactPositive.lean, DifferentialGeometry/Geometry/Comparison/FarPoint.lean, DifferentialGeometry/Geometry/Comparison/CompactGeodesicCarrier.lean, DifferentialGeometry/Geometry/Comparison/Soul/GeodesicGerms.lean, DifferentialGeometry/Geometry/Comparison/Soul/PointNormalBundle.lean, DifferentialGeometry/Geometry/Comparison/Soul/SoulGeodesicCarrier.lean, DifferentialGeometry/Geometry/Comparison/Soul/PositiveSoulDiffeomorph.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Batteries.Tactic.Alias
import Mathlib.Analysis.Calculus.DerivativeTest
import Submission.DG.Geometry.Comparison.Variation.RadialEndpoint
import Submission.DG.Geometry.Exponential.Variation.Jacobi
import Submission.DG.Geometry.Comparison.Variation.PerpendicularFrame.Basic
import Mathlib.Topology.FiberBundle.Constructions
import Submission.DG.Geometry.Curvature.PositiveSectional
import Submission.DG.Geometry.Curvature.Bounds.RicciOperatorNorm
import Submission.DG.Geometry.Comparison.HopfRinow.Proper
import Submission.DG.Geometry.Metric.QuadraticBounds.Unit
import Submission.DG.Geometry.Metric.CurveEnergy
import Submission.DG.Geometry.Submanifold.IsometricImmersion
import Submission.DG.Geometry.Comparison.Variation.SecondVariation
import Submission.DG.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
import Mathlib.Topology.Order.Compact
import Submission.DG.Geometry.Submanifold.SecondFundamentalForm.Pointwise
import Submission.DG.Geometry.Comparison.Distance.Continuity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Submission.DG.Geometry.Exponential.Intrinsic.Geodesic.Continuity
import Mathlib.Geometry.Manifold.Diffeomorph
import Submission.DG.Geometry.Comparison.Soul.NormalBundle
import Submission.DG.Geometry.Comparison.Soul.SoulSubmanifold
import Submission.DG.Geometry.Comparison.Soul.SoulDiffeomorph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/SecondDerivative.lean ======
section


set_option autoImplicit false

open Filter Set SignType Topology

namespace DifferentialGeometry

theorem second_derivative_nonneg_of_isLocalMin
    {f : ℝ → ℝ} {x : ℝ} (hmin : IsLocalMin f x)
    (hdiff : Differentiable ℝ f) :
    0 ≤ deriv (deriv f) x := by
  by_contra hnonneg
  have hsecondNeg : deriv (deriv f) x < 0 := lt_of_not_ge hnonneg
  have hfirst : deriv f x = 0 := hmin.deriv_eq_zero
  have hsign :
      ∀ᶠ y in 𝓝 x, sign (deriv f y) = sign (x - y) :=
    eventually_nhdsWithin_sign_eq_of_deriv_neg hsecondNeg hfirst
  have hderivNeg : ∀ᶠ y in 𝓝[>] x, deriv f y < 0 :=
    deriv_neg_right_of_sign_deriv (nhdsWithin_le_nhds hsign)
  have hminRight : ∀ᶠ y in 𝓝[>] x, f x ≤ f y :=
    nhdsWithin_le_nhds hmin
  have hboth : {y : ℝ | deriv f y < 0 ∧ f x ≤ f y} ∈ 𝓝[>] x :=
    hderivNeg.and hminRight
  obtain ⟨u, hxu, hu⟩ :=
    (mem_nhdsGT_iff_exists_Ioc_subset.mp hboth)
  have hanti : StrictAntiOn f (Set.Icc x u) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x u)
      hdiff.continuous.continuousOn
    intro y hy
    rw [interior_Icc] at hy
    exact (hu ⟨hy.1, hy.2.le⟩).1
  have hdrop : f u < f x :=
    hanti (left_mem_Icc.mpr hxu.le) (right_mem_Icc.mpr hxu.le) hxu
  exact (not_le_of_gt hdrop) (hu ⟨hxu, le_rfl⟩).2

end DifferentialGeometry

namespace DifferentialGeometry.Analysis

alias second_derivative_nonneg_of_isLocalMin := DifferentialGeometry.second_derivative_nonneg_of_isLocalMin

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Calculus/SecondDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/RadialCurvatureEstimate.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set intervalIntegral
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem RadialEndpointVariation.secondVariation_half_energy_le_inv_sub_quarter
    {g : SmoothRiemannianMetric I M} {gamma beta : ℝ → M}
    {L kappa : ℝ} (D : RadialEndpointVariation (I := I) g gamma beta L)
    (hkappa : 0 < kappa) (hL : 2 < L)
    (hcurvNonneg : ∀ t ∈ Set.Icc (0 : ℝ) L,
      0 ≤ g.inner (D.variation 0 t)
        ((riemannOp (LeviCivita (I := I) g) (D.variation 0 t))
          (D.parallelField t)
          (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ D.variation 0 u) t (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ D.variation 0 u) t (1 : ℝ)))
        (D.parallelField t))
    (hcurvLower : ∀ t ∈ Set.Icc (L - 1) L,
      kappa ≤ g.inner (D.variation 0 t)
        ((riemannOp (LeviCivita (I := I) g) (D.variation 0 t))
          (D.parallelField t)
          (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ D.variation 0 u) t (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ D.variation 0 u) t (1 : ℝ)))
        (D.parallelField t)) :
    deriv
      (fun s : ℝ => deriv
        (fun r : ℝ => (1 / 2 : ℝ) *
          curveEnergy (I := I) g (fun t : ℝ => D.variation r t) 0 L) s) 0 ≤
      1 / L - kappa / 4 := by
  have hLpos : 0 < L := by linarith
  have hzeroLast : 0 ≤ L - 1 := by linarith
  have hlastL : L - 1 ≤ L := by linarith
  have hbaseEq : (fun t : ℝ ↦ D.variation 0 t) = D.baseCurve :=
    funext D.central
  have hfieldEq :
      (fun t : ℝ ↦ centralVariationField (I := I) D.variation t) =
        (fun t : ℝ ↦ D.radialField t) :=
    funext D.centralField
  let density : ℝ → ℝ := fun t ↦
    indexFormIntegrand (I := I) g (fun u : ℝ ↦ D.variation 0 u)
      (fun u : ℝ ↦ centralVariationField (I := I) D.variation u)
      (fun u : ℝ ↦ centralVariationField (I := I) D.variation u) t
  have hdensity (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) L) :
      density t = (1 / L) ^ 2 - (t / L) ^ 2 *
        g.inner (D.variation 0 t)
          ((riemannOp (LeviCivita (I := I) g) (D.variation 0 t))
            (D.parallelField t)
            (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ D.variation 0 u) t (1 : ℝ))
            (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ D.variation 0 u) t (1 : ℝ)))
          (D.parallelField t) := by
    dsimp only [density]
    apply indexFormIntegrand_eq_of_radial_data
      (I := I) g (fun u : ℝ ↦ D.variation 0 u)
        (fun u : ℝ ↦ centralVariationField (I := I) D.variation u)
        D.parallelField L t
    · exact (D.centralField t).trans (D.radialValue t ht)
    · rw [hfieldEq, hbaseEq]
      exact D.radialCovDeriv t ht
    · rw [D.central t]
      exact D.parallelUnit t ht
  have hdensityContinuous : ContinuousOn density (Set.Icc (0 : ℝ) L) := by
    dsimp only [density]
    exact centralVariation_indexFormIntegrand_continuousOn
      (I := I) (M := M) g D.variation D.smooth L
  have hdensityFirst : IntervalIntegrable density MeasureTheory.volume 0 (L - 1) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hzeroLast]
    exact hdensityContinuous.mono (by
      intro t ht
      exact ⟨ht.1, ht.2.trans hlastL⟩)
  have hdensityLast : IntervalIntegrable density MeasureTheory.volume (L - 1) L := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hlastL]
    exact hdensityContinuous.mono (by
      intro t ht
      exact ⟨hzeroLast.trans ht.1, ht.2⟩)
  have hfirst :
      (∫ t in (0 : ℝ)..(L - 1), density t) ≤
        ∫ _t in (0 : ℝ)..(L - 1), (1 / L) ^ 2 := by
    apply intervalIntegral.integral_mono_on hzeroLast hdensityFirst
      intervalIntegrable_const
    intro t ht
    have htFull : t ∈ Set.Icc (0 : ℝ) L := ⟨ht.1, ht.2.trans hlastL⟩
    rw [hdensity t htFull]
    have hnonneg := mul_nonneg (sq_nonneg (t / L)) (hcurvNonneg t htFull)
    linarith
  have hlast :
      (∫ t in (L - 1)..L, density t) ≤
        ∫ _t in (L - 1)..L, (1 / L) ^ 2 - kappa / 4 := by
    apply intervalIntegral.integral_mono_on hlastL hdensityLast
      intervalIntegrable_const
    intro t ht
    have htFull : t ∈ Set.Icc (0 : ℝ) L := ⟨hzeroLast.trans ht.1, ht.2⟩
    rw [hdensity t htFull]
    have htHalf : (1 / 2 : ℝ) ≤ t / L := by
      rw [le_div_iff₀ hLpos]
      exact (lt_of_lt_of_le (by nlinarith) ht.1).le
    have hweight : (1 / 4 : ℝ) ≤ (t / L) ^ 2 := by
      nlinarith [sq_nonneg (t / L - 1 / 2)]
    have hweighted : kappa / 4 ≤ (t / L) ^ 2 *
        g.inner (D.variation 0 t)
          ((riemannOp (LeviCivita (I := I) g) (D.variation 0 t))
            (D.parallelField t)
            (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ D.variation 0 u) t (1 : ℝ))
            (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ D.variation 0 u) t (1 : ℝ)))
          (D.parallelField t) := by
      calc
        kappa / 4 = (1 / 4 : ℝ) * kappa := by ring
        _ ≤ (t / L) ^ 2 * kappa :=
          mul_le_mul_of_nonneg_right hweight hkappa.le
        _ ≤ (t / L) ^ 2 *
            g.inner (D.variation 0 t)
              ((riemannOp (LeviCivita (I := I) g) (D.variation 0 t))
                (D.parallelField t)
                (mfderiv 𝓘(ℝ, ℝ) I
                  (fun u : ℝ ↦ D.variation 0 u) t (1 : ℝ))
                (mfderiv 𝓘(ℝ, ℝ) I
                  (fun u : ℝ ↦ D.variation 0 u) t (1 : ℝ)))
              (D.parallelField t) :=
          mul_le_mul_of_nonneg_left (hcurvLower t ht) (sq_nonneg (t / L))
    linarith
  have hindex :
      indexForm (I := I) g (fun u : ℝ ↦ D.variation 0 u) 0 L
          (fun u : ℝ ↦ centralVariationField (I := I) D.variation u)
          (fun u : ℝ ↦ centralVariationField (I := I) D.variation u) ≤
        1 / L - kappa / 4 := by
    rw [indexForm_eq_intervalIntegral]
    change (∫ t in (0 : ℝ)..L, density t) ≤ 1 / L - kappa / 4
    rw [← intervalIntegral.integral_add_adjacent_intervals
      hdensityFirst hdensityLast]
    calc
      (∫ t in (0 : ℝ)..(L - 1), density t) +
          ∫ t in (L - 1)..L, density t ≤
        (∫ _t in (0 : ℝ)..(L - 1), (1 / L) ^ 2) +
          ∫ _t in (L - 1)..L, (1 / L) ^ 2 - kappa / 4 :=
        add_le_add hfirst hlast
      _ = 1 / L - kappa / 4 := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        field_simp
        ring
  have hsecond :=
    secondVariation_half_curveEnergy_geodesic_fixedInitial_geodesicTerminal
      (I := I) (M := M) g D.variation L D.smooth hLpos
        D.centralGeodesic D.fixedInitial D.terminalGeodesic
  rw [hsecond.deriv]
  exact hindex

omit [T2Space M] in
theorem RadialEndpointVariation.parallel_inner_velocity_eq_terminal
    {g : SmoothRiemannianMetric I M} {gamma beta : ℝ → M}
    {L : ℝ} (D : RadialEndpointVariation (I := I) g gamma beta L)
    (hgammaSmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma)
    (hgammaGeo : IsGeodesic (I := I) g gamma) :
    ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (gamma t) (D.parallelField t)
          (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ)) =
        g.inner (gamma L) (D.parallelField L)
          (mfderiv 𝓘(ℝ, ℝ) I gamma L (1 : ℝ)) := by
  classical
  let V : ∀ t, TangentSpace I (gamma t) := fun t ↦ D.parallelField t
  let T : ∀ t, TangentSpace I (gamma t) := fun t ↦
    mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ)
  have hVdiff : ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ (chartRepAt (I := I) gamma V t) t := by
    intro t ht
    have hrep := chartRep_congr_curve (I := I)
      D.parallelField V (D.agreesGerm t ht)
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact hrep.differentiableAt_iff.mp (D.parallelDifferentiable t ht)
  have hVpar : ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g gamma V t = 0 := by
    intro t ht
    have hcongr := covDerivAlong_congr_curve (I := I) g
      D.parallelField V (D.agreesGerm t ht)
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hzero := D.parallelCovDeriv t ht
    exact_mod_cast hcongr.symm.trans hzero
  have hTdiff : ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ (chartRepAt (I := I) gamma T t) t := by
    intro t _ht
    exact velocity_chartRepAt_differentiableAt (I := I) gamma hgammaSmooth t
  have hTpar : ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g gamma T t = 0 := by
    intro t ht
    exact (covDerivAlong_velocity_eq_zero_iff_hasGeodesicEquationAt
      (I := I) g gamma t hgammaSmooth).mpr
        (hgammaGeo.hasGeodesicEquationAt t)
  have hconst := parallel_transport_preserves_inner_product
    (I := I) g gamma (N := 2) le_rfl
      (hgammaSmooth.of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞))))
      V T hVdiff hTdiff hVpar hTpar
  intro t ht
  have ht0 := hconst t ht
  have hL0 := hconst L ⟨ht.1.trans ht.2, le_rfl⟩
  exact ht0.trans hL0.symm

end Variation
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/RadialCurvatureEstimate.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/CompactPositive.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M]

abbrev TangentPairBundle (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] :=
  TotalSpace (E × E) ((TangentSpace I : M → Type _) ×ᵇ (TangentSpace I : M → Type _))

private def tangentPairMetricPairing
    (g : SmoothRiemannianMetric I M) (p : TangentPairBundle I M) : ℝ :=
  g.inner p.proj p.2.1 p.2.2

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private theorem continuous_tangentPair_slots :
    ∀ i : Fin 2, Continuous (fun p : TangentPairBundle I M ↦
      TotalSpace.mk' E (E := fun x : M ↦ TangentSpace I x) p.proj (![p.2.1, p.2.2] i)) := by
  intro i
  have hdiag : Continuous (fun p : TangentPairBundle I M ↦
      ((⟨p.1, p.2.1⟩ : TangentBundle I M), (⟨p.1, p.2.2⟩ : TangentBundle I M))) :=
    (FiberBundle.Prod.isInducing_diag E (TangentSpace I) E (TangentSpace I)).continuous
  fin_cases i
  · exact (continuous_fst.comp hdiag).congr (fun _ ↦ rfl)
  · exact (continuous_snd.comp hdiag).congr (fun _ ↦ rfl)

omit [CompleteSpace E] [I.Boundaryless] [SigmaCompactSpace M]
    [T2Space M] [BoundarylessManifold I M] in
private theorem continuous_tangentPairMetricPairing
    (g : SmoothRiemannianMetric I M) :
    Continuous (tangentPairMetricPairing (I := I) g) := by
  let b : TangentPairBundle I M → M := fun p ↦ p.proj
  let v : Fin 2 → (p : TangentPairBundle I M) → TangentSpace I (b p) :=
    fun i p ↦ ![p.2.1, p.2.2] i
  have hb : Continuous b := FiberBundle.continuous_proj (E × E)
    ((TangentSpace I : M → Type _) ×ᵇ (TangentSpace I : M → Type _))
  have hv : ∀ i : Fin 2, Continuous (fun p : TangentPairBundle I M ↦
      TotalSpace.mk' E (E := fun x : M ↦ TangentSpace I x) (b p) (v i p)) :=
    continuous_tangentPair_slots (I := I) (M := M)
  have hmetric : Continuous (fun p : TangentPairBundle I M ↦
      TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun x : M ↦ Tensor0SSpace 2 I x) (b p)
        (Tensor0SBundle.metricTensorField (I := I) g (b p))) :=
    (Tensor0SBundle.metricTensorField (I := I) g).contMDiff.continuous.comp hb
  have hEval := TensorMultilinear.continuous_section_apply_base
    (𝕜 := ℝ) (I := I) (M := M) (P := TangentPairBundle I M)
    (n := 2) b hb (fun p ↦ Tensor0SBundle.metricTensorField (I := I) g (b p))
    hmetric v hv
  exact hEval.congr fun p ↦ by
    change g.inner p.proj p.2.1 p.2.2 = _
    rfl

def MetricOrthonormalTwoFrameOn
    (g : SmoothRiemannianMetric I M) (K : Set M) : Type _ :=
  {p : TangentPairBundle I M //
    p.proj ∈ K ∧
      g.inner p.proj p.2.1 p.2.1 = 1 ∧
      g.inner p.proj p.2.2 p.2.2 = 1 ∧
      g.inner p.proj p.2.1 p.2.2 = 0}

instance metricOrthonormalTwoFrameOnTop
    (g : SmoothRiemannianMetric I M) (K : Set M) :
    TopologicalSpace (MetricOrthonormalTwoFrameOn (I := I) g K) :=
  inferInstanceAs (TopologicalSpace
    {p : TangentPairBundle I M //
      p.proj ∈ K ∧
        g.inner p.proj p.2.1 p.2.1 = 1 ∧
        g.inner p.proj p.2.2 p.2.2 = 1 ∧
        g.inner p.proj p.2.1 p.2.2 = 0})

namespace MetricOrthonormalTwoFrameOn

def base {g : SmoothRiemannianMetric I M} {K : Set M}
    (p : MetricOrthonormalTwoFrameOn (I := I) g K) : M := p.1.proj

def first {g : SmoothRiemannianMetric I M} {K : Set M}
    (p : MetricOrthonormalTwoFrameOn (I := I) g K) : TangentSpace I (base p) := p.1.2.1

def second {g : SmoothRiemannianMetric I M} {K : Set M}
    (p : MetricOrthonormalTwoFrameOn (I := I) g K) : TangentSpace I (base p) := p.1.2.2

omit [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M]
    [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] in
@[simp] theorem base_mem {g : SmoothRiemannianMetric I M} {K : Set M}
    (p : MetricOrthonormalTwoFrameOn (I := I) g K) : base p ∈ K := p.2.1

omit [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M]
    [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] in
@[simp] theorem first_unit {g : SmoothRiemannianMetric I M} {K : Set M}
    (p : MetricOrthonormalTwoFrameOn (I := I) g K) :
    g.inner (base p) (first p) (first p) = 1 := p.2.2.1

omit [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M]
    [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] in
@[simp] theorem second_unit {g : SmoothRiemannianMetric I M} {K : Set M}
    (p : MetricOrthonormalTwoFrameOn (I := I) g K) :
    g.inner (base p) (second p) (second p) = 1 := p.2.2.2.1

omit [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M]
    [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] in
@[simp] theorem orthogonal {g : SmoothRiemannianMetric I M} {K : Set M}
    (p : MetricOrthonormalTwoFrameOn (I := I) g K) :
    g.inner (base p) (first p) (second p) = 0 := p.2.2.2.2

omit [CompleteSpace E] [I.Boundaryless] [SigmaCompactSpace M]
    [BoundarylessManifold I M] in
theorem isCompact_univ
    {g : SmoothRiemannianMetric I M} {K : Set M} (hK : IsCompact K) :
    IsCompact (Set.univ : Set (MetricOrthonormalTwoFrameOn (I := I) g K)) := by
  let U : Set (MetricUnitTangent (I := I) (M := M) g) :=
    {p | MetricUnitTangent.base (I := I) (M := M) p ∈ K}
  let Uraw : Set (TangentBundle I M) :=
    (fun p : MetricUnitTangent (I := I) (M := M) g ↦ p.1) '' U
  have hU : IsCompact U := metricUnitOn_compact (I := I) (M := M) g hK
  have hUraw : IsCompact Uraw := hU.image continuous_subtype_val
  have hUraw_iff (p : TangentBundle I M) :
      p ∈ Uraw ↔ p.proj ∈ K ∧ g.inner p.proj p.2 p.2 = 1 := by
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq, q.2⟩
    · rintro ⟨hpK, hpunit⟩
      exact ⟨⟨p, hpunit⟩, hpK, rfl⟩
  let diag : TangentPairBundle I M → TangentBundle I M × TangentBundle I M :=
    fun p ↦ ((⟨p.1, p.2.1⟩ : TangentBundle I M),
      (⟨p.1, p.2.2⟩ : TangentBundle I M))
  have hdiag : Topology.IsInducing diag :=
    FiberBundle.Prod.isInducing_diag E (TangentSpace I) E (TangentSpace I)
  let Q : Set (TangentBundle I M × TangentBundle I M) :=
    (Uraw ×ˢ Uraw) ∩ {p | p.1.proj = p.2.proj}
  have hbase : Continuous (fun p : TangentBundle I M ↦ p.proj) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hQ : IsCompact Q :=
    (hUraw.prod hUraw).inter_right
      (isClosed_eq (hbase.comp continuous_fst) (hbase.comp continuous_snd))
  have hQrange : Q ⊆ Set.range diag := by
    rintro ⟨⟨x, v⟩, ⟨y, w⟩⟩ ⟨_hunit, hxy⟩
    change x = y at hxy
    subst y
    exact ⟨⟨x, (v, w)⟩, rfl⟩
  have hunitPairs : IsCompact (diag ⁻¹' Q) :=
    hdiag.isCompact_preimage' hQ hQrange
  have horth : IsClosed {p : TangentPairBundle I M |
      tangentPairMetricPairing (I := I) g p = 0} :=
    isClosed_eq (continuous_tangentPairMetricPairing (I := I) g) continuous_const
  have hframes : IsCompact {p : TangentPairBundle I M |
      p.proj ∈ K ∧
        g.inner p.proj p.2.1 p.2.1 = 1 ∧
        g.inner p.proj p.2.2 p.2.2 = 1 ∧
        g.inner p.proj p.2.1 p.2.2 = 0} := by
    have h := hunitPairs.inter_right horth
    convert h using 1
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    rw [show diag p ∈ Q ↔
        p.proj ∈ K ∧ g.inner p.proj p.2.1 p.2.1 = 1 ∧
          g.inner p.proj p.2.2 p.2.2 = 1 by
      simp only [Q, mem_inter_iff, mem_prod, mem_ofPred_eq]
      rw [hUraw_iff, hUraw_iff]
      simp [diag, and_assoc, and_left_comm, and_comm]]
    simp [tangentPairMetricPairing, and_assoc]
  change IsCompact (Set.univ : Set {p : TangentPairBundle I M //
    p.proj ∈ K ∧
      g.inner p.proj p.2.1 p.2.1 = 1 ∧
      g.inner p.proj p.2.2 p.2.2 = 1 ∧
      g.inner p.proj p.2.1 p.2.2 = 0})
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Set.image_univ]
  simpa only [Subtype.range_val_subtype] using hframes

omit [CompleteSpace E] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem nonempty
    {g : SmoothRiemannianMetric I M} {K : Set M}
    (hdim : 2 ≤ Module.finrank ℝ E) (hK : K.Nonempty) :
    Nonempty (MetricOrthonormalTwoFrameOn (I := I) g K) := by
  classical
  obtain ⟨x, hx⟩ := hK
  obtain ⟨basis, hbasis⟩ := exists_orthonormal_basis (I := I) (M := M) g x
  have hdim' : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by
    rw [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl]
    exact hdim
  let i0 : Fin (Module.finrank ℝ (TangentSpace I x)) :=
    ⟨0, zero_lt_two.trans_le hdim'⟩
  let i1 : Fin (Module.finrank ℝ (TangentSpace I x)) :=
    ⟨1, one_lt_two.trans_le hdim'⟩
  have hi : i0 ≠ i1 := by
    intro he
    have := congrArg Fin.val he
    simp [i0, i1] at this
  have h0 : g.inner x (basis i0) (basis i0) = 1 := by simpa using hbasis i0 i0
  have h1 : g.inner x (basis i1) (basis i1) = 1 := by simpa using hbasis i1 i1
  have h01 : g.inner x (basis i0) (basis i1) = 0 := by simpa [hi] using hbasis i0 i1
  exact ⟨⟨⟨x, (basis i0, basis i1)⟩, hx, h0, h1, h01⟩⟩

omit [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M]
    [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] in
theorem linearIndependent
    {g : SmoothRiemannianMetric I M} {K : Set M}
    (p : MetricOrthonormalTwoFrameOn (I := I) g K) :
    LinearIndependent ℝ ![first p, second p] := by
  have hfirst : first p ≠ 0 := by
    intro h
    have hu := first_unit p
    rw [h] at hu
    simp at hu
  rw [LinearIndependent.pair_iff' hfirst]
  intro a ha
  have hinner := congrArg (fun v ↦ g.inner (base p) (first p) v) ha
  have hmap := (g.inner (base p) (first p)).map_smul a
  rw [hmap, first_unit p, orthogonal p] at hinner
  simp at hinner
  subst a
  have hsecond : second p = 0 := by simpa using ha.symm
  have hu := second_unit p
  rw [hsecond] at hu
  simp at hu

def curvature {g : SmoothRiemannianMetric I M} {K : Set M}
    (p : MetricOrthonormalTwoFrameOn (I := I) g K) : ℝ :=
  metricRm04StandardAt (I := I) (M := M) g (base p)
    (first p) (second p) (second p) (first p)

omit [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem continuous_curvature {g : SmoothRiemannianMetric I M} {K : Set M} :
    Continuous (curvature (I := I) :
      MetricOrthonormalTwoFrameOn (I := I) g K → ℝ) := by
  let b : MetricOrthonormalTwoFrameOn (I := I) g K → M := base
  let v : Fin 4 → (p : MetricOrthonormalTwoFrameOn (I := I) g K) →
      TangentSpace I (b p) :=
    fun i p ↦ ![first p, second p, second p, first p] i
  have hb : Continuous b :=
    (FiberBundle.continuous_proj (E × E)
      ((TangentSpace I : M → Type _) ×ᵇ (TangentSpace I : M → Type _))).comp
        continuous_subtype_val
  have hv : ∀ i : Fin 4, Continuous (fun p : MetricOrthonormalTwoFrameOn (I := I) g K ↦
      TotalSpace.mk' E (E := fun x : M ↦ TangentSpace I x) (b p) (v i p)) := by
    intro i
    fin_cases i
    · exact (continuous_tangentPair_slots (I := I) (M := M) 0).comp continuous_subtype_val
    · exact (continuous_tangentPair_slots (I := I) (M := M) 1).comp continuous_subtype_val
    · exact (continuous_tangentPair_slots (I := I) (M := M) 1).comp continuous_subtype_val
    · exact (continuous_tangentPair_slots (I := I) (M := M) 0).comp continuous_subtype_val
  have hRm : Continuous (fun p : MetricOrthonormalTwoFrameOn (I := I) g K ↦
      TotalSpace.mk' (Tensor0SModel 4 ℝ E)
        (E := fun x : M ↦ Tensor0SSpace 4 I x) (b p)
        (metricRm04At (I := I) (M := M) g (b p))) :=
    (metricRm04 (I := I) (M := M) g).contMDiff.continuous.comp hb
  have hEval := TensorMultilinear.continuous_section_apply_base
    (𝕜 := ℝ) (I := I) (M := M) (P := MetricOrthonormalTwoFrameOn (I := I) g K)
    (n := 4) b hb (fun p ↦ metricRm04At (I := I) (M := M) g (b p)) hRm v hv
  exact hEval.congr fun p ↦ by
    change metricRm04At (I := I) (M := M) g (base p)
      (fun i ↦ ![first p, second p, second p, first p] i) = _
    congr 1
    funext i
    fin_cases i <;> rfl

end MetricOrthonormalTwoFrameOn

omit [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem exists_positive_curvature_lowerBound_on_compact
    {g : SmoothRiemannianMetric I M}
    (hsec : hasPositiveSectionalCurvature (I := I) g)
    (hdim : 2 ≤ Module.finrank ℝ E)
    {K : Set M} (hKcompact : IsCompact K) (hKne : K.Nonempty) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ x : M, x ∈ K → ∀ W T : TangentSpace I x,
        g.inner x W W = 1 → g.inner x T T = 1 → g.inner x W T = 0 →
          κ ≤ metricRm04StandardAt (I := I) (M := M) g x W T T W := by
  classical
  let F := MetricOrthonormalTwoFrameOn (I := I) g K
  have hFcompact : IsCompact (Set.univ : Set F) :=
    MetricOrthonormalTwoFrameOn.isCompact_univ (I := I) hKcompact
  have hFne : (Set.univ : Set F).Nonempty := by
    obtain ⟨p⟩ := MetricOrthonormalTwoFrameOn.nonempty (I := I) (g := g) hdim hKne
    exact ⟨p, Set.mem_univ p⟩
  obtain ⟨p0, _hp0, hp0min⟩ := hFcompact.exists_isMinOn hFne
    MetricOrthonormalTwoFrameOn.continuous_curvature.continuousOn
  let κ : ℝ := MetricOrthonormalTwoFrameOn.curvature (I := I) p0
  have hκ : 0 < κ :=
    hsec (MetricOrthonormalTwoFrameOn.base p0)
      (MetricOrthonormalTwoFrameOn.first p0)
      (MetricOrthonormalTwoFrameOn.second p0)
      (MetricOrthonormalTwoFrameOn.linearIndependent p0)
  refine ⟨κ, hκ, ?_⟩
  intro x hx W T hW hT hWT
  let p : F := ⟨⟨x, (W, T)⟩, hx, hW, hT, hWT⟩
  have hmin := (isMinOn_iff.mp hp0min) p (Set.mem_univ p)
  simpa [κ, p, MetricOrthonormalTwoFrameOn.curvature,
    MetricOrthonormalTwoFrameOn.base, MetricOrthonormalTwoFrameOn.first,
    MetricOrthonormalTwoFrameOn.second] using hmin

omit [BoundarylessManifold I M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem compact_curvature_margin
    [ConnectedSpace M] [T2Space (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsec : hasPositiveSectionalCurvature (I := I) g)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (C : Set M) (hCcompact : IsCompact C) (hCne : C.Nonempty) :
    letI : IsManifold I 1 M :=
      IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : T3Space M := inferInstance
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    letI : PseudoEMetricSpace M :=
      (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
    letI : CompleteSpace M := hcomplete.complete
    letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
    IsCompact (Metric.cthickening 1 C) ∧
      ∃ κ : ℝ, 0 < κ ∧
        ∀ x : M, x ∈ Metric.cthickening 1 C → ∀ W T : TangentSpace I x,
          g.inner x W W = 1 → g.inner x T T = 1 → g.inner x W T = 0 →
            κ ≤ metricRm04StandardAt (I := I) (M := M) g x W T T W := by
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M :=
    (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hcomplete.complete
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hpositive : 0 < Module.finrank ℝ E :=
    lt_of_lt_of_le (by norm_num) hdim
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hpositive⟩
  let : ProperSpace M :=
    HopfRinow.properSpace_riemMetric_of_complete_metric
      (I := I) (M := M) g hcomplete
  have hKcompact : IsCompact (Metric.cthickening 1 C) := hCcompact.cthickening
  have hKne : (Metric.cthickening 1 C).Nonempty :=
    hCne.mono (Metric.self_subset_cthickening C)
  exact ⟨hKcompact,
    exists_positive_curvature_lowerBound_on_compact hsec hdim hKcompact hKne⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CompactPositive.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/FarPoint.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M] [T2Space (TangentBundle I M)]

private def variationHalfEnergy
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (L s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * curveEnergy (I := I) g (fun t : ℝ ↦ f s t) 0 L

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [T2Space (TangentBundle I M)] in
private lemma variationHalfEnergy_differentiable
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (L : ℝ)
    (hf : IsSmoothVariation (I := I) f) :
    Differentiable ℝ (variationHalfEnergy (I := I) g f L) := by
  intro s
  exact ((curveEnergy_hasDerivAt (I := I) (M := M) g f hf 0 L s).const_mul
    (1 / 2 : ℝ)).differentiableAt

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [T2Space (TangentBundle I M)] in
private lemma riemannianEDistOf_sq_le_variation_energy
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (L s : ℝ)
    (hf : IsSmoothVariation (I := I) f) (hL : 0 ≤ L) :
    (riemannianEDistOf (I := I) g (f s 0) (f s L)).toReal ^ 2 ≤
      L * curveEnergy (I := I) g (fun t : ℝ ↦ f s t) 0 L := by
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) (fun t : ℝ ↦ f s t) := by
      have hincl : ContMDiff 𝓘(ℝ, ℝ)
          (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ)
          (fun t : ℝ ↦ (s, t)) := contMDiff_const.prodMk contMDiff_id
      exact (hf : ContMDiff _ _ _ _).comp hincl
  have hcontinuous : Continuous (fun t : ℝ ↦ speedSq (I := I) g f s t) := by
      exact (speedSq_contDiff (I := I) (M := M) g f hf).continuous.comp
        (continuous_const.prodMk continuous_id)
  simpa only [sub_zero] using
    riemannianEDistOf_toReal_sq_le_curveEnergy (I := I) g hL
      (hsmooth.of_le (by norm_num)).contMDiffOn
      hcontinuous.continuousOn.integrableOn_Icc

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [T2Space (TangentBundle I M)] in
private lemma variationHalfEnergy_zero_eq
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (L : ℝ)
    (hL : 0 ≤ L)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (f 0 t)
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ f 0 u) t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ f 0 u) t (1 : ℝ)) = 1) :
    variationHalfEnergy (I := I) g f L 0 = L / 2 := by
  have henergy : curveEnergy (I := I) g (fun t : ℝ ↦ f 0 t) 0 L = L := by
    change (∫ t in (0 : ℝ)..L,
      g.inner (f 0 t)
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ f 0 u) t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ f 0 u) t (1 : ℝ))) = L
    calc
      _ = ∫ _t in (0 : ℝ)..L, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact hunit t (by simpa only [Set.uIcc_of_le hL] using ht)
      _ = L := by simp
  rw [variationHalfEnergy, henergy]
  ring

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem farPoint_noLocalMin_of_geodesicAt
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsec : hasPositiveSectionalCurvature (I := I) g)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (C : Set M) (hCne : C.Nonempty) (hCcompact : IsCompact C) :
    ∃ D : Set M,
      IsCompact D ∧ C ⊆ D ∧
      ∀ q : M, q ∉ D → ∀ alpha : ℝ → M,
        IsGeodesicAt (I := I) g alpha 0 →
        alpha 0 ∈ C →
        g.inner (alpha 0)
          (mfderiv 𝓘(ℝ, ℝ) I alpha 0 (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I alpha 0 (1 : ℝ)) = 1 →
        ¬ IsLocalMin
          (fun s : ℝ ↦
            (riemannianEDistOf (I := I) g q (alpha s)).toReal) 0 := by
  classical
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M :=
    (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hcomplete.complete
  let : MetricSpace M := riemMetricSpace (I := I) (M := M)
  have hpositive : 0 < Module.finrank ℝ E :=
    lt_of_lt_of_le (by norm_num) hdim
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hpositive⟩
  let : ProperSpace M :=
    properSpace_riemMetric_of_complete_metric (I := I) (M := M) g hcomplete
  let hEnorm : IsMetricNorm (I := I) (M := M) g :=
    fun x v ↦ tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  obtain ⟨_hKcompact, kappa, hkappa, hmargin⟩ :=
    compact_curvature_margin (I := I) g hcomplete hsec hdim C hCcompact hCne
  let R : ℝ := max 2 (4 / kappa) + 1
  let D : Set M := Metric.cthickening R C
  have hRtwo : 2 < R := by
    dsimp only [R]
    linarith [le_max_left (2 : ℝ) (4 / kappa)]
  have hRkappa : 4 / kappa < R := by
    dsimp only [R]
    linarith [le_max_right (2 : ℝ) (4 / kappa)]
  refine ⟨D, hCcompact.cthickening, Metric.self_subset_cthickening C, ?_⟩
  intro q hq alpha halphaGeodesic halphaC halphaUnit halphaMin
  let x : M := alpha 0
  have hxC : x ∈ C := halphaC
  have hqFar : R < dist q x := by
    apply lt_of_not_ge
    intro hdist
    apply hq
    exact Metric.mem_cthickening_of_dist_le q x R C hxC hdist
  let L : ℝ := (riemannianEDistOf (I := I) g q x).toReal
  have hdistL : dist q x = L := by
    rw [riemMetric_dist_eq (I := I) (M := M) q x]
    dsimp only [L]
    rw [riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
  have hRL : R < L := by rwa [← hdistL]
  have hLtwo : 2 < L := hRtwo.trans hRL
  have hLpos : 0 < L := lt_trans (by norm_num) hLtwo
  have hkappaL : 4 / kappa < L := hRkappa.trans hRL
  have hfin : riemannianEDistOf (I := I) g q x ≠ (⊤ : ENNReal) := by
    rw [riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
    exact riemannianEDist_ne_top (I := I) q x
  obtain ⟨v, hvExp, hvNorm⟩ :=
    minExp_of_complete_metric (I := I) (M := M) g hcomplete q x hfin
  have hvNormL : Real.sqrt (g.inner q v v) = L := by
    exact hvNorm.trans (by
      dsimp only [L]
      rw [riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm])
  have hvInner : g.inner q v v = L ^ 2 := by
    rw [← Real.sq_sqrt (gInner_self_nonneg (I := I) g q v), hvNormL]
  let w : TangentSpace I q := L⁻¹ • v
  have hwUnit : g.inner q w w = 1 := by
    dsimp only [w]
    rw [gInner_smul_self (I := I) g q L⁻¹ v, hvInner]
    rw [← mul_pow, inv_mul_cancel₀ hLpos.ne', one_pow]
  have hLw : L • w = v := by
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ hLpos.ne', one_smul]
  let gamma : ℝ → M := intrinsicGeodesic (I := I) g hEnorm q w
  have hgammaSmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma := by
    exact intrinsicGeodesic_contMDiff (I := I) g hEnorm q w
  have hgammaGeodesic : IsGeodesic (I := I) g gamma :=
    intrinsicGeodesic_isGeodesic (I := I) g hEnorm q w
  have hgammaZero : gamma 0 = q :=
    intrinsicGeodesic_zero (I := I) g hEnorm q w
  have hgammaL : gamma L = x := by
    change intrinsicGeodesic (I := I) g hEnorm q w L = x
    calc
      intrinsicGeodesic (I := I) g hEnorm q w L =
          expMapIntrinsic (I := I) g hEnorm q (L • w) := by
        rw [expMapIntrinsic_def]
        exact (intrinsicGeodesic_smul (I := I) g hEnorm q w L).symm
      _ = expMapIntrinsic (I := I) g hEnorm q v := by rw [hLw]
      _ = x := hvExp
  have hgammaUnit : ∀ t : ℝ,
      g.inner (gamma t)
        (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ)) = 1 := by
    intro t
    exact (intrinsicGeodesic_speedSq_eq (I := I) g hEnorm q w t).trans hwUnit
  let vL : TangentSpace I (gamma L) :=
    (mfderiv 𝓘(ℝ, ℝ) I alpha 0 (1 : ℝ) : E)
  have hvLUnit : g.inner (gamma L) vL vL = 1 := by
    rw [hgammaL]
    exact halphaUnit
  have halphaZero : alpha 0 = gamma L := by
    rw [hgammaL]
  have halphaVelocity :
      (mfderiv 𝓘(ℝ, ℝ) I alpha 0 (1 : ℝ) : E) = vL := rfl
  obtain ⟨V⟩ := exists_radialEndpointVariation
    (I := I) g gamma alpha L hLpos hgammaSmooth
      (hgammaGeodesic.isGeodesicOn (Set.Icc 0 L))
      (fun t _ht ↦ hgammaUnit t) vL hvLUnit halphaGeodesic
      halphaZero halphaVelocity
  let energy : ℝ → ℝ := variationHalfEnergy (I := I) g V.variation L
  have henergyZero : energy 0 = L / 2 := by
    exact variationHalfEnergy_zero_eq (I := I) g V.variation L hLpos.le
      V.centralUnitSpeed
  have hvariationInitial (s : ℝ) : V.variation s 0 = q := by
    calc
      V.variation s 0 = V.variation 0 0 := V.fixedInitial s
      _ = V.baseCurve 0 := V.central 0
      _ = gamma 0 := V.agrees 0 ⟨le_rfl, hLpos.le⟩
      _ = q := hgammaZero
  have henergyMin : IsLocalMin energy 0 := by
    filter_upwards [halphaMin, V.terminalGerm] with s hdistance hterminal
    have hdistanceLower : L ≤
        (riemannianEDistOf (I := I) g q (alpha s)).toReal := by
      simpa only [x, L] using hdistance
    have hbound := riemannianEDistOf_sq_le_variation_energy
      (I := I) g V.variation L s V.smooth hLpos.le
    rw [hvariationInitial s, hterminal] at hbound
    have hdistanceNonneg :
        0 ≤ (riemannianEDistOf (I := I) g q (alpha s)).toReal :=
      ENNReal.toReal_nonneg
    have hcurveEnergy : L ≤
        curveEnergy (I := I) g (fun t : ℝ ↦ V.variation s t) 0 L := by
      nlinarith
    rw [henergyZero]
    dsimp only [energy, variationHalfEnergy]
    nlinarith
  have henergyDifferentiable : Differentiable ℝ energy :=
    variationHalfEnergy_differentiable (I := I) g V.variation L V.smooth
  have hsecondNonneg : 0 ≤ deriv (deriv energy) 0 :=
    second_derivative_nonneg_of_isLocalMin henergyMin henergyDifferentiable
  have hfirst := firstVariation_curveEnergy_geodesic_fixedInitial
    (I := I) (M := M) g (fun t : ℝ ↦ V.variation 0 t)
      V.variation L V.smooth hLpos V.centralGeodesic
      (fun _t ↦ rfl) V.fixedInitial V.centralUnitSpeed
  have hfirstHalf : HasDerivAt energy
      (g.inner (V.variation 0 L)
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ V.variation u L) 0 (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ V.variation 0 u) L (1 : ℝ))) 0 := by
    change HasDerivAt
      (fun s : ℝ ↦ (1 / 2 : ℝ) *
        curveEnergy (I := I) g (fun t : ℝ ↦ V.variation s t) 0 L) _ 0
    convert hfirst.const_mul (1 / 2 : ℝ) using 1
    all_goals first | rfl | ring
  have hpairZero : g.inner (V.variation 0 L)
      (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ V.variation u L) 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ V.variation 0 u) L (1 : ℝ)) = 0 := by
    rw [← hfirstHalf.deriv]
    exact henergyMin.deriv_eq_zero
  have hcentralEq : (fun t : ℝ ↦ V.variation 0 t) = V.baseCurve :=
    funext V.central
  have hterminalVelocity :
      (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ V.variation u L) 0 (1 : ℝ) : E) =
        (V.parallelField L : E) := by
    rw [V.terminalGerm.mfderiv_eq]
    exact V.parallelTerminalVelocity.symm
  have hcentralVelocity :
      (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ V.variation 0 u) L (1 : ℝ) : E) =
        (mfderiv 𝓘(ℝ, ℝ) I gamma L (1 : ℝ) : E) := by
    rw [hcentralEq, (V.agreesGerm L ⟨hLpos.le, le_rfl⟩).mfderiv_eq]
    rfl
  have hperpTerminal : g.inner (gamma L) (V.parallelField L)
      (mfderiv 𝓘(ℝ, ℝ) I gamma L (1 : ℝ)) = 0 := by
    change g.inner (V.variation 0 L)
      (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ V.variation u L) 0 (1 : ℝ) : E)
      (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ ↦ V.variation 0 u) L (1 : ℝ) : E) = 0 at hpairZero
    rw [hterminalVelocity, hcentralVelocity] at hpairZero
    rw [V.central L, V.agrees L ⟨hLpos.le, le_rfl⟩] at hpairZero
    exact hpairZero
  have hperp : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (gamma t) (V.parallelField t)
        (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ)) = 0 := by
    intro t ht
    exact (V.parallel_inner_velocity_eq_terminal
      hgammaSmooth hgammaGeodesic t ht).trans hperpTerminal
  have hnonnegative := hsec.toNonnegative (I := I)
  have hcurvNonneg : ∀ t ∈ Set.Icc (0 : ℝ) L,
      0 ≤ g.inner (V.variation 0 t)
        ((riemannOp (LeviCivita (I := I) g) (V.variation 0 t))
          (V.parallelField t)
          (mfderiv 𝓘(ℝ, ℝ) I
            (fun u : ℝ ↦ V.variation 0 u) t (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I
            (fun u : ℝ ↦ V.variation 0 u) t (1 : ℝ)))
        (V.parallelField t) := by
    intro t _ht
    have hnonneg : 0 ≤ g.inner (V.variation 0 t) (V.parallelField t : E)
        ((riemannOp (LeviCivita (I := I) g) (V.variation 0 t))
          (V.parallelField t : E)
          (mfderiv 𝓘(ℝ, ℝ) I
            (fun u : ℝ ↦ V.variation 0 u) t (1 : ℝ) : E)
          (mfderiv 𝓘(ℝ, ℝ) I
            (fun u : ℝ ↦ V.variation 0 u) t (1 : ℝ) : E)) :=
      riemann_contraction_nonneg hnonnegative _ _ _
    exact hnonneg.trans_eq (g.symm (V.variation 0 t) _ _)
  have hcurvLower : ∀ t ∈ Set.Icc (L - 1) L,
      kappa ≤ g.inner (V.variation 0 t)
        ((riemannOp (LeviCivita (I := I) g) (V.variation 0 t))
          (V.parallelField t)
          (mfderiv 𝓘(ℝ, ℝ) I
            (fun u : ℝ ↦ V.variation 0 u) t (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I
            (fun u : ℝ ↦ V.variation 0 u) t (1 : ℝ)))
        (V.parallelField t) := by
    intro t ht
    have htFull : t ∈ Set.Icc (0 : ℝ) L := ⟨by linarith [ht.1, hLtwo], ht.2⟩
    have hsegment := intrinsicGeodesic_riemannianEDist_le
      (I := I) g hEnorm q w (s := t) (t := L) ht.2
    have hsegmentReal : dist (gamma t) (gamma L) ≤ L - t := by
      have hleftFinite : riemannianEDist I (gamma t) (gamma L) ≠ ⊤ :=
        riemannianEDist_ne_top (I := I) (gamma t) (gamma L)
      have hrightFinite : ENNReal.ofReal
          (Real.sqrt (g.inner q w w) * (L - t)) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hreal := (ENNReal.toReal_le_toReal hleftFinite hrightFinite).2 hsegment
      rw [riemMetric_dist_eq (I := I) (M := M) (gamma t) (gamma L)]
      simpa only [hwUnit, Real.sqrt_one, one_mul,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)] using hreal
    have hpointC : gamma t ∈ Metric.cthickening 1 C := by
      apply Metric.mem_cthickening_of_dist_le (gamma t) x 1 C hxC
      rw [← hgammaL]
      exact hsegmentReal.trans (by linarith [ht.1])
    have hPunit : g.inner (V.variation 0 t)
        (V.parallelField t) (V.parallelField t) = 1 := by
      rw [V.central t]
      exact V.parallelUnit t htFull
    have hTunit : g.inner (V.variation 0 t)
        (mfderiv 𝓘(ℝ, ℝ) I
          (fun u : ℝ ↦ V.variation 0 u) t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I
          (fun u : ℝ ↦ V.variation 0 u) t (1 : ℝ)) = 1 :=
      V.centralUnitSpeed t htFull
    have hcentralVelocityAt :
        (mfderiv 𝓘(ℝ, ℝ) I
          (fun u : ℝ ↦ V.variation 0 u) t (1 : ℝ) : E) =
          (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ) : E) := by
      rw [hcentralEq, (V.agreesGerm t htFull).mfderiv_eq]
      rfl
    have hPT : g.inner (V.variation 0 t) (V.parallelField t)
        (mfderiv 𝓘(ℝ, ℝ) I
          (fun u : ℝ ↦ V.variation 0 u) t (1 : ℝ)) = 0 := by
      rw [hcentralVelocityAt]
      rw [V.central t, V.agrees t htFull]
      exact hperp t htFull
    have hbase : V.variation 0 t ∈ Metric.cthickening 1 C := by
      rw [V.central t, V.agrees t htFull]
      exact hpointC
    have hbound := hmargin (V.variation 0 t) hbase
      (V.parallelField t)
      (mfderiv 𝓘(ℝ, ℝ) I
        (fun u : ℝ ↦ V.variation 0 u) t (1 : ℝ))
      hPunit hTunit hPT
    rw [rm04_eq_inner_riem (I := I) (M := M) g (V.variation 0 t)
      (V.parallelField t)
      (mfderiv 𝓘(ℝ, ℝ) I
        (fun u : ℝ ↦ V.variation 0 u) t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I
        (fun u : ℝ ↦ V.variation 0 u) t (1 : ℝ))
      (V.parallelField t)] at hbound
    exact hbound.trans_eq (g.symm (V.variation 0 t) _ _)
  have hsecondUpper : deriv (deriv energy) 0 ≤ 1 / L - kappa / 4 := by
    change deriv
      (fun s : ℝ ↦ deriv
        (fun r : ℝ ↦ (1 / 2 : ℝ) *
          curveEnergy (I := I) g (fun t : ℝ ↦ V.variation r t) 0 L) s) 0 ≤
      1 / L - kappa / 4
    exact V.secondVariation_half_energy_le_inv_sub_quarter
      hkappa hLtwo hcurvNonneg hcurvLower
  have hstrict : 1 / L - kappa / 4 < 0 := by
    have hcross : 4 < kappa * L := by
      have := (div_lt_iff₀ hkappa).mp hkappaL
      nlinarith
    have hinv : 1 / L < kappa / 4 := by
      exact (div_lt_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 4)).2 (by
        nlinarith)
    linarith
  have : deriv (deriv energy) 0 < 0 :=
    lt_of_le_of_lt hsecondUpper hstrict
  exact (not_lt_of_ge hsecondNonneg) this

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem farPoint_noLocalMin_distance
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsec : hasPositiveSectionalCurvature (I := I) g)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (C : Set M) (hCne : C.Nonempty) (hCcompact : IsCompact C) :
    letI : IsManifold I 1 M :=
      IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : T3Space M := inferInstance
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun x : M ↦ TangentSpace I x) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    letI : PseudoEMetricSpace M :=
      (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
    letI : CompleteSpace M := hcomplete.complete
    letI : MetricSpace M := riemMetricSpace (I := I) (M := M)
    ∃ D : Set M,
      IsCompact D ∧ C ⊆ D ∧
      ∀ q : M, q ∉ D → ∀ alpha : ℝ → M,
        isUnitSpeedGeodesicGermIn (I := I) g C alpha →
        ¬ IsLocalMin (fun s : ℝ ↦ dist q (alpha s)) 0 := by
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M :=
    (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hcomplete.complete
  let : MetricSpace M := riemMetricSpace (I := I) (M := M)
  obtain ⟨D, hDcompact, hCD, hD⟩ :=
    farPoint_noLocalMin_of_geodesicAt (I := I) g hcomplete hsec hdim
      C hCne hCcompact
  refine ⟨D, hDcompact, hCD, ?_⟩
  intro q hq alpha halpha
  obtain ⟨epsilon, hepsilon, hgeodesicAtZero, _hsmooth, _hgeodesicOn,
    hunit, hmaps⟩ := halpha
  have hzero : (0 : ℝ) ∈ Set.Ioo (-epsilon) epsilon := by
    exact ⟨by linarith, hepsilon⟩
  have hcanonical : ∀ s : ℝ,
      dist q (alpha s) =
        (riemannianEDistOf (I := I) g q (alpha s)).toReal := by
    intro s
    rw [riemMetric_dist_eq (I := I) (M := M) q (alpha s)]
    rw [← riemannianEDistOf_eq_riemannianEDist (I := I) g]
    exact fun x v ↦
      tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  intro hlocal
  apply hD q hq alpha hgeodesicAtZero (hmaps hzero) (hunit 0 hzero)
  simpa only [hcanonical] using hlocal

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/FarPoint.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/CompactGeodesicCarrier.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Function Manifold Set
open scoped Bundle ContDiff ENNReal Manifold Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry

section Carrier

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
  [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
    Tensor0SBundle.tangentSpaceNormedSpace in
theorem no_compact_geodesic_carrier
    [ConnectedSpace M] [NoncompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hsec : hasPositiveSectionalCurvature (I := I) g)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (C : Set M) (hCne : C.Nonempty) (hCcompact : IsCompact C)
    (hgerms : ∀ x ∈ C, ∃ alpha : ℝ → M,
      alpha 0 = x ∧ isUnitSpeedGeodesicGermIn g C alpha) :
    False := by
  classical
  obtain ⟨D, hDcompact, _hCD, hfar⟩ :=
    farPoint_noLocalMin_of_geodesicAt
      (I := I) g hcomplete hsec hdim C hCne hCcompact
  obtain ⟨q, hqD⟩ : ∃ q : M, q ∉ D := by
    by_contra hq
    push Not at hq
    exact hDcompact.ne_univ (Set.eq_univ_of_forall hq)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun x : M ↦ TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  have hdistanceContinuous : ContinuousOn
      (fun z : M ↦ (riemannianEDistOf (I := I) g q z).toReal) C := by
    have hfinite : C ⊆
        {z : M | riemannianEDist I q z ≠ (⊤ : ℝ≥0∞)} := by
      intro z _hz
      exact riemannianEDist_ne_top (I := I) q z
    have hcontinuous :=
      continuousOn_riemannianEDist_toReal_on_finite (I := I) g q
    simpa only [riemannianEDistOf] using hcontinuous.mono hfinite
  obtain ⟨x, hxC, hxmin⟩ :=
    hCcompact.exists_isMinOn hCne hdistanceContinuous
  obtain ⟨alpha, halpha0, halphaGerm⟩ := hgerms x hxC
  obtain ⟨epsilon, hepsilon, halphaGeodesicAt, _halphaSmooth,
      _halphaGeodesic, halphaUnit, halphaMapsTo⟩ := halphaGerm
  have hzero : (0 : ℝ) ∈ Set.Ioo (-epsilon) epsilon :=
    ⟨neg_lt_zero.mpr hepsilon, hepsilon⟩
  have hlocalMin : IsLocalMin
      (fun s : ℝ ↦
        (riemannianEDistOf (I := I) g q (alpha s)).toReal) 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hzero] with s hs
    rw [halpha0]
    exact hxmin (halphaMapsTo hs)
  exact (hfar q hqD alpha halphaGeodesicAt
    (halphaMapsTo hzero) (halphaUnit 0 hzero)) hlocalMin

end Carrier

section Immersion

variable {EN HN N E H M : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
  [T2Space (TangentBundle I M)]

theorem no_compact_positive_dimensional_geodesic_preserving_isometric_immersion
    [Nonempty N] [CompactSpace N]
    [ConnectedSpace M] [NoncompactSpace M]
    (gN : SmoothRiemannianMetric IN N)
    (gM : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) gM)
    (hsec : hasPositiveSectionalCurvature (I := I) gM)
    (hdimM : 2 ≤ Module.finrank ℝ E)
    (iota : N → M)
    (hisom : IsRiemannianIsometricImmersion gN gM iota)
    (hgeodesic : preservesGeodesics gN gM iota)
    (hdimN : 0 < Module.finrank ℝ EN) :
    False := by
  let C : Set M := Set.range iota
  have hCne : C.Nonempty := Set.range_nonempty iota
  have hCcompact : IsCompact C := by
    simpa only [C, Set.image_univ] using
      (isCompact_univ.image hisom.continuous)
  apply no_compact_geodesic_carrier
    (I := I) gM hcomplete hsec hdimM C hCne hCcompact
  intro x hx
  obtain ⟨y, rfl⟩ := hx
  exact exists_unit_speed_geodesic_germ_in_range
    gN gM iota hisom hgeodesic hdimN y

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
    Tensor0SBundle.tangentSpaceNormedSpace in
theorem no_compact_positive_dimensional_vanishingSecondFundamentalFormAlongCurves_isometric_immersion
    [Nonempty N] [CompactSpace N] [T2Space N]
    [ConnectedSpace M] [NoncompactSpace M]
    (gN : SmoothRiemannianMetric IN N)
    (gM : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) gM)
    (hsec : hasPositiveSectionalCurvature (I := I) gM)
    (hdimM : 2 ≤ Module.finrank ℝ E)
    (iota : N → M)
    (hisom : IsRiemannianIsometricImmersion gN gM iota)
    (hII : hasVanishingSecondFundamentalFormAlongCurves gN gM iota)
    (hdimN : 0 < Module.finrank ℝ EN) :
    False := by
  let C : Set M := Set.range iota
  have hCne : C.Nonempty := Set.range_nonempty iota
  have hCcompact : IsCompact C := by
    simpa only [C, Set.image_univ] using
      (isCompact_univ.image hisom.continuous)
  apply no_compact_geodesic_carrier
    (I := I) gM hcomplete hsec hdimM C hCne hCcompact
  intro x hx
  obtain ⟨y, rfl⟩ := hx
  exact
    exists_unit_speed_geodesic_germ_in_range_of_vanishingSecondFundamentalForm
      gN gM iota hisom hII hdimN y

theorem no_compact_positive_dimensional_vanishingSecondFundamentalForm_isometric_immersion
    [Nonempty N] [CompactSpace N] [T2Space N]
    [ConnectedSpace M] [NoncompactSpace M]
    (gN : SmoothRiemannianMetric IN N)
    (gM : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) gM)
    (hsec : hasPositiveSectionalCurvature (I := I) gM)
    (hdimM : 2 ≤ Module.finrank ℝ E)
    (iota : N → M)
    (hisom : IsRiemannianIsometricImmersion gN gM iota)
    (hII : hisom.hasVanishingSecondFundamentalForm)
    (hdimN : 0 < Module.finrank ℝ EN) :
    False :=
  no_compact_positive_dimensional_vanishingSecondFundamentalFormAlongCurves_isometric_immersion
    gN gM hcomplete hsec hdimM iota hisom hII.along_curves hdimN

end Immersion

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/CompactGeodesicCarrier.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/GeodesicGerms.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Function Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Integral.Measure

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem exists_lift_of_eventually_geodesic_equation
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} (t : ℝ)
    (hγ : ∀ᶠ s in 𝓝 t, HasGeodesicEquationAt (I := I) g γ s)
    (hγ_cont : ∀ᶠ s in 𝓝 t, ContinuousAt γ s) :
    ∃ f : ℝ → TangentBundle I M,
      (f t).proj = γ t ∧
      IsMIntegralCurveAt f (geodesicVectorFieldChart (I := I) g (γ t)) t ∧
      γ =ᶠ[𝓝 t] (fun s => (f s).proj) := by
  classical
  set y : M := γ t with hy_def
  set v : E := deriv
    (DifferentialGeometry.Geometry.Riemannian.AlongCurve.chartCurve (I := I) y γ) t
    with hv_def
  obtain ⟨f₁, hf₁_init, hf₁⟩ := exists_chartCenteredLift_at (I := I) g y v t
  have hf₁_proj_t : (f₁ t).proj = y := by rw [hf₁_init]
  refine ⟨f₁, by rw [hf₁_proj_t], by rw [hy_def] at hf₁ ⊢; exact hf₁, ?_⟩
  set w : ℝ → E :=
    DifferentialGeometry.Geometry.Riemannian.AlongCurve.chartCurve (I := I) y γ with hw_def
  set c₁ : ℝ → E × E := fun s => (w s, deriv w s) with hc₁_def
  have hy_src : y ∈ (chartAt H y).source := mem_chart_source H y
  have hγ_src_ev : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt H y).source := by
    apply hγ_cont.self_of_nhds.preimage_mem_nhds
    exact (chartAt H y).open_source.mem_nhds (by rw [hy_def]; exact hy_src)
  have hev_first : ∀ᶠ s in 𝓝 t, HasDerivAt w (deriv w s) s :=
    hasGeodesicEquationAt_fixedChart_eventually_hasDerivAt (I := I) g y
      hγ_cont.self_of_nhds (by rw [hy_def]; exact hy_src) hγ.self_of_nhds
  have hev_second : ∀ᶠ s in 𝓝 t,
      HasDerivAt (deriv w)
        (- chartChristoffelContraction (I := I) g y (deriv w s) (deriv w s) (w s)) s := by
    filter_upwards [hγ_src_ev, hγ_cont, hγ] with s hs hsc hsg
    exact hasGeodesicEquationAt_fixedChart_hasDerivAt_velocity (I := I) g y
      hsc hs hsg
  have hc₁_phase : ∀ᶠ s in 𝓝 t,
      HasDerivAt c₁ (chartPhaseVF (I := I) g y (c₁ s)) s ∧
        c₁ s ∈ (interior (extChartAt I y).target) ×ˢ (Set.univ : Set E) := by
    filter_upwards [hev_first, hev_second, hγ_src_ev] with s hf hsd hsrc
    refine ⟨?_, ?_⟩
    · have hpair : HasDerivAt c₁
          ((deriv w s,
            - chartChristoffelContraction (I := I) g y (deriv w s) (deriv w s) (w s))) s :=
        hf.prodMk hsd
      have hrhs : chartPhaseVF (I := I) g y (c₁ s) =
          (deriv w s,
            - chartChristoffelContraction (I := I) g y (deriv w s) (deriv w s) (w s)) := by
        simp only [hc₁_def, chartPhaseVF_apply]
      rw [hrhs]; exact hpair
    · refine ⟨?_, Set.mem_univ _⟩
      have hp_ext_src : γ s ∈ (extChartAt I y).source := by
        rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hsrc
      have hp_target : extChartAt I y (γ s) ∈ (extChartAt I y).target :=
        (extChartAt I y).map_source hp_ext_src
      have : (c₁ s).1 = extChartAt I y (γ s) := by simp [hc₁_def, hw_def]
      rw [this]
      exact
        Integral.DivergenceTheorem.extChartAt_target_subset_interior_of_boundaryless
        (I := I) y hp_target
  set c₂ : ℝ → E × E := chartPushLift (I := I) f₁ t with hc₂_def
  have hπ_cont : Continuous (Bundle.TotalSpace.proj : TangentBundle I M → M) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hproj_contAt : ContinuousAt (fun s => (f₁ s).proj) t :=
    hπ_cont.continuousAt.comp hf₁.continuousAt
  have hf_src_ev : ∀ᶠ s in 𝓝 t, (f₁ s).proj ∈ (chartAt H y).source := by
    apply hproj_contAt.preimage_mem_nhds
    rw [hf₁_proj_t]; exact (chartAt H y).open_source.mem_nhds hy_src
  have hc₂_deriv : ∀ᶠ s in 𝓝 t, HasDerivAt (chartPushLift (I := I) f₁ t)
      (chartPushVF (I := I) g y f₁ t s) s := by
    have hf₁' : IsMIntegralCurveAt f₁ (geodesicVectorFieldChart (I := I) g y) t := hf₁
    exact chartPushLift_eventually_hasDerivAt (I := I) (g := g) (α := y)
      (t₀ := t) (f := f₁) hf₁'
  have hc₂_phase : ∀ᶠ s in 𝓝 t,
      HasDerivAt c₂ (chartPhaseVF (I := I) g y (c₂ s)) s ∧
        c₂ s ∈ (interior (extChartAt I y).target) ×ˢ (Set.univ : Set E) := by
    filter_upwards [hc₂_deriv, hf_src_ev] with s hd hs
    refine ⟨?_, ?_⟩
    · have heq := chartPushVF_eq_chartPhaseVF_at (I := I) g y (f := f₁) (t₀ := t)
        hf₁_proj_t s hs
      rw [heq] at hd; exact hd
    · rw [hc₂_def, chartPushLift_eq_pair (I := I) t s (by rw [hf₁_proj_t]; exact hs)]
      refine ⟨?_, Set.mem_univ _⟩
      rw [hf₁_proj_t]
      have hp_ext_src : (f₁ s).proj ∈ (extChartAt I y).source := by
        rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hs
      have hp_target : extChartAt I y (f₁ s).proj ∈ (extChartAt I y).target :=
        (extChartAt I y).map_source hp_ext_src
      exact
        Integral.DivergenceTheorem.extChartAt_target_subset_interior_of_boundaryless
        (I := I) y hp_target
  have hc₁_t : c₁ t = (extChartAt I y y, v) := by
    have hwt : w t = extChartAt I y y := by simp [hw_def, hy_def]
    have hvt : deriv w t = v := by rw [hv_def, hw_def]
    simp only [hc₁_def, hwt, hvt]
  have hc₂_t : c₂ t = (extChartAt I y y, v) := by
    rw [hc₂_def, chartPushLift_self_pair (I := I) f₁ t, hf₁_proj_t]
    have hfib : TangentBundle.chartFiberCoord (I := I) y (f₁ t) = v := by
      rw [show f₁ t = (⟨y, v⟩ : TangentBundle I M) from hf₁_init]
      exact chartFiberCoord_mk_self (I := I) y v
    rw [hfib]
  have hz₀_int : (extChartAt I y y, v) ∈
      (interior (extChartAt I y).target) ×ˢ (Set.univ : Set E) := by
    refine ⟨?_, Set.mem_univ _⟩
    have hp_ext_src : y ∈ (extChartAt I y).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hy_src
    have hp_target : extChartAt I y y ∈ (extChartAt I y).target :=
      (extChartAt I y).map_source hp_ext_src
    exact
      Integral.DivergenceTheorem.extChartAt_target_subset_interior_of_boundaryless
      (I := I) y hp_target
  have hceq : c₁ =ᶠ[𝓝 t] c₂ :=
    chartPhaseVF_orbit_uniqueness_at (I := I) (g := g) (q := y)
      hz₀_int hc₁_t hc₂_t hc₁_phase hc₂_phase
  have hfst : ∀ᶠ s in 𝓝 t, extChartAt I y (γ s) = extChartAt I y (f₁ s).proj := by
    filter_upwards [hceq, hf_src_ev] with s hs hsrc
    have h1 : (c₁ s).1 = extChartAt I y (γ s) := by simp [hc₁_def, hw_def]
    have h2 : (c₂ s).1 = extChartAt I y (f₁ s).proj := by
      rw [hc₂_def, chartPushLift_eq_pair (I := I) t s (by rw [hf₁_proj_t]; exact hsrc)]
      rw [hf₁_proj_t]
    rw [← h1, ← h2, hs]
  filter_upwards [hγ_src_ev, hf_src_ev, hfst] with s hγs hfs heq
  have hγ_es : γ s ∈ (extChartAt I y).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hγs
  have hf_es : (f₁ s).proj ∈ (extChartAt I y).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hfs
  exact (extChartAt I y).injOn hγ_es hf_es heq

theorem isGeodesicAt_of_eventually_hasGeodesicEquationAt
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {t : ℝ}
    (hγ : ∀ᶠ s in 𝓝 t, HasGeodesicEquationAt (I := I) g γ s)
    (hcont : ∀ᶠ s in 𝓝 t, ContinuousAt γ s) :
    IsGeodesicAt (I := I) g γ t := by
  classical
  obtain ⟨f, _, hf, hproj⟩ :=
    exists_lift_of_eventually_geodesic_equation g t hγ hcont
  let F : ℝ → TangentBundle I M := fun s =>
    if (f s).proj = γ s then f s else ⟨γ s, 0⟩
  have hFproj (s : ℝ) : (F s).proj = γ s := by
    dsimp only [F]
    split_ifs with hs
    · exact hs
    · rfl
  have hF : F =ᶠ[𝓝 t] f := by
    filter_upwards [hproj] with s hs
    exact ite_eq_left hs.symm
  refine ⟨γ t, F, hFproj, ?_, ?_⟩
  · rw [hFproj]
    exact mem_chart_source H (γ t)
  · change ∀ᶠ s in 𝓝 t, HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent F s
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (geodesicVectorFieldChart (I := I) g (γ t) (F s)))
    filter_upwards [hf, hF, hF.eventually_nhds] with s hs hFs hFn
    rw [hFs]
    exact hs.congr_of_eventuallyEq hFn

omit [I.Boundaryless] in
private theorem eventually_geodesicAt
    {g : SmoothRiemannianMetric I M} {γ : ℝ → M} {t : ℝ}
    (hγ : IsGeodesicAt (I := I) g γ t) :
    ∀ᶠ s in 𝓝 t, IsGeodesicAt (I := I) g γ s := by
  obtain ⟨α, f, hproj, hsrc, hf⟩ := hγ
  have hnear : ∀ᶠ s in 𝓝 t, (f s).proj ∈ (chartAt H α).source :=
    ((FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp hf.continuousAt)
      ((chartAt H α).open_source.mem_nhds hsrc)
  filter_upwards [hnear, hf.eventually_nhds] with s hs hfs
  exact ⟨α, f, hproj, hs, hfs⟩

theorem isGeodesicAt_iff_exists_isGeodesicOn
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (t : ℝ) :
    IsGeodesicAt (I := I) g γ t ↔
      ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ ContinuousOn γ U ∧
        IsGeodesicOn (I := I) g γ U := by
  constructor
  · intro hγ
    obtain ⟨U, hUsub, hU, htU⟩ := mem_nhds_iff.mp (eventually_geodesicAt hγ)
    refine ⟨U, hU, htU, ?_, ?_⟩
    · intro s hs
      exact (hUsub hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hUsub hs).hasGeodesicEquationAt g
  · rintro ⟨U, hU, htU, hcont, hgeo⟩
    apply isGeodesicAt_of_eventually_hasGeodesicEquationAt g
    · filter_upwards [hU.mem_nhds htU] with s hs
      exact hgeo s hs
    · filter_upwards [hU.mem_nhds htU] with s hs
      exact hcont.continuousAt (hU.mem_nhds hs)

theorem exists_smooth_geodesic_neighbourhood_of_isGeodesicAt
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {t : ℝ}
    (hγ : IsGeodesicAt (I := I) g γ t) :
    ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ U ∧ IsGeodesicOn (I := I) g γ U := by
  obtain ⟨U, hU, htU, hcont, hgeo⟩ :=
    (isGeodesicAt_iff_exists_isGeodesicOn g γ t).mp hγ
  exact ⟨U, hU, htU, isGeodesicOn_contMDiffOn_infty g hU hgeo hcont, hgeo⟩

theorem isGeodesicAt_congr_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) {γ η : ℝ → M} {t : ℝ}
    (hγ : IsGeodesicAt (I := I) g γ t) (heq : η =ᶠ[𝓝 t] γ) :
    IsGeodesicAt (I := I) g η t := by
  have hnear := eventually_geodesicAt hγ
  apply isGeodesicAt_of_eventually_hasGeodesicEquationAt g
  · filter_upwards [hnear, heq.eventually_nhds] with s hs heqs
    exact HasGeodesicEquationAt.congr_of_eventuallyEq_at heqs.self_of_nhds heqs
      (hs.hasGeodesicEquationAt g)
  · filter_upwards [hnear, heq.eventually_nhds] with s hs heqs
    exact hs.continuousAt.congr_of_eventuallyEq heqs

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
theorem exists_contMDiff_curve_eventuallyEq_of_contMDiffOn
    {γ : ℝ → M} {U : Set ℝ} {t : ℝ}
    (hU : IsOpen U) (ht : t ∈ U) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ U) :
    ∃ η : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ η ∧ η =ᶠ[𝓝 t] γ := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ht)
  let χ : ContDiffBump t := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f : ℝ → ℝ := fun s => t + χ s * (s - t)
  have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f :=
    contMDiff_const.add (χ.contDiff.contMDiff.mul (contMDiff_id.sub contMDiff_const))
  have hfU (s : ℝ) : f s ∈ U := by
    by_cases hs : dist s t < r
    · apply hrU
      change dist (t + χ s * (s - t)) t < r
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg χ.nonneg]
      have hbound : χ s * |s - t| ≤ |s - t| :=
        (mul_le_mul_of_nonneg_right χ.le_one (abs_nonneg _)).trans_eq (one_mul _)
      exact hbound.trans_lt (by simpa only [Real.dist_eq] using hs)
    · have hχ : χ s = 0 := χ.zero_of_le_dist (not_lt.mp hs)
      simpa only [f, hχ, zero_mul, add_zero] using ht
  refine ⟨γ ∘ f, hγ.comp_contMDiff hf hfU, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with s hs
  change γ (t + χ s * (s - t)) = γ s
  rw [show χ s = 1 from hs, one_mul]
  congr 1
  ring

theorem exists_contMDiff_representative_of_isGeodesicAt
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {t : ℝ}
    (hγ : IsGeodesicAt (I := I) g γ t) :
    ∃ η : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ η ∧
      IsGeodesicAt (I := I) g η t ∧ η =ᶠ[𝓝 t] γ := by
  obtain ⟨U, hU, ht, hsmooth, _⟩ :=
    exists_smooth_geodesic_neighbourhood_of_isGeodesicAt g hγ
  obtain ⟨η, hη, heq⟩ := exists_contMDiff_curve_eventuallyEq_of_contMDiffOn hU ht hsmooth
  exact ⟨η, hη, isGeodesicAt_congr_of_eventuallyEq g hγ heq, heq⟩

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/GeodesicGerms.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/PointNormalBundle.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem normalSpace_eq_top_of_maxSliceDim_eq_zero
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {S : Set M} (hconv : IsTotallyConvex (I := I) g S)
    (hB : relBoundary I S = ∅) (hdim : maxSliceDim I S = 0)
    {x : M} (hx : x ∈ S) : normalSpace (I := I) g S x = ⊤ := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  have ht : sliceTangent I S x = ⊥ :=
    Submodule.finrank_eq_zero.mp (by
      rw [finrank_sliceTangent
        (isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB) hx, hdim])
  apply top_unique
  intro v _
  rw [mem_normalSpace_iff]
  intro w hw
  have hw0 : w = 0 := by simpa only [ht, Submodule.mem_bot] using hw
  simp only [hw0, map_zero]

theorem exists_point_normalBundle_diffeomorph
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {S : Set M} (hne : S.Nonempty) (hconv : IsTotallyConvex (I := I) g S)
    (hB : relBoundary I S = ∅) (hdim : maxSliceDim I S = 0) :
    let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
    let _ := embeddedSliceChartedSpace hS
    let a := normalBundlePrebundle g hEnorm hconv hB
    let _ := a.totalSpaceTopology
    let _ := a.toFiberBundle
    let _ := a.toVectorBundle
    ∃ Ψ : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
        (normalBundleFiber (I := I) g S) ≃ₘ⟮
          (𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
            𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ), 𝓘(ℝ, E)⟯ E,
      ∀ q : S, Ψ ⟨q, 0⟩ = 0 := by
  classical
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ := embeddedSliceChartedSpace hS
  let _ := embeddedSlice_isManifold hS
  let a := normalBundlePrebundle g hEnorm hconv hB
  let _ := a.totalSpaceTopology
  let _ := a.toFiberBundle
  let _ := a.toVectorBundle
  let _ := normalBundle_isContMDiff g hEnorm hconv hB
  let FN := Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ
  let IB := 𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)
  let IN := IB.prod 𝓘(ℝ, FN)
  let ν := TotalSpace FN (normalBundleFiber (I := I) g S)
  change ∃ Ψ : ν ≃ₘ⟮IN, 𝓘(ℝ, E)⟯ E, ∀ q : S, Ψ ⟨q, 0⟩ = 0
  obtain ⟨x, hSx⟩ := eq_singleton_of_maxSliceDim_eq_zero g hEnorm hconv hne hB hdim
  have hsub : S.Subsingleton := by
    rw [hSx]
    exact subsingleton_singleton
  let _ : Subsingleton S := hsub.coe_sort
  let p : S := ⟨hne.choose, hne.choose_spec⟩
  let e := trivializationAt FN (normalBundleFiber (I := I) g S) p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt FN (normalBundleFiber g S) p
  have hb (q : S) : q ∈ e.baseSet := by
    have hq : q = p := Subsingleton.elim q p
    rwa [hq]
  have hsource (z : ν) : z ∈ e.source := e.mem_source.mpr (hb z.proj)
  have hforward : ContMDiff IN 𝓘(ℝ, FN) ∞ (fun z : ν => (e z).2) :=
    ((e.contMDiff_iff (IB := IB) (IM := IN) (n := ∞) hsource).mp contMDiff_id).2
  have hinverse : ContMDiff 𝓘(ℝ, FN) IN ∞
      (fun v : FN => (⟨p, e.symm p v⟩ : ν)) := by
    apply (e.contMDiff_iff (IB := IB) (IM := 𝓘(ℝ, FN))
      (fun v => hsource ⟨p, e.symm p v⟩)).mpr
    refine ⟨contMDiff_const, ?_⟩
    exact contMDiff_id.congr (fun v => congrArg Prod.snd (e.apply_mk_symm hp v))
  let d : ν ≃ₘ⟮IN, 𝓘(ℝ, FN)⟯ FN :=
    { toEquiv :=
        { toFun := fun z => (e z).2
          invFun := fun v => ⟨p, e.symm p v⟩
          left_inv := by
            rintro ⟨q, v⟩
            have hq : q = p := Subsingleton.elim q p
            subst q
            exact congrArg (TotalSpace.mk p) (e.symm_apply_apply_mk hp v)
          right_inv := fun v => congrArg Prod.snd (e.apply_mk_symm hp v) }
      contMDiff_toFun := hforward
      contMDiff_invFun := hinverse }
  let L : FN ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by
    change Module.finrank ℝ (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ) =
      Module.finrank ℝ E
    simp only [Module.finrank_fin_fun, hdim, Nat.sub_zero])
  refine ⟨d.trans L.toDiffeomorph, ?_⟩
  intro q
  have hzero : d ⟨q, 0⟩ = 0 := by
    change (e (⟨q, 0⟩ : ν)).2 = 0
    exact congrArg Prod.snd (e.zeroSection ℝ (hb q))
  change L (d ⟨q, 0⟩) = 0
  rw [hzero, map_zero]

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/PointNormalBundle.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/SoulGeodesicCarrier.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem exists_unit_geodesic_in_soul_of_pos_dim
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {S : Set M} (hconv : IsTotallyConvex (I := I) g S) (hclosed : IsClosed S)
    (hB : relBoundary I S = ∅) (hdim : 0 < maxSliceDim I S)
    {x : M} (hx : x ∈ S) :
    ∃ γ : ℝ → M, γ 0 = x ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧
      IsGeodesic (I := I) g γ ∧ (∀ t : ℝ, IsGeodesicAt (I := I) g γ t) ∧
      (∀ t : ℝ, g.inner (γ t)
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 1) ∧
      ∀ t : ℝ, γ t ∈ S := by
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  have hdimT : 0 < Module.finrank ℝ (sliceTangent I S x) := by
    rw [finrank_sliceTangent hS hx]
    exact hdim
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hdimT
  have hv0 : (v : TangentSpace I x) ≠ 0 := by
    intro hvzero
    exact hv (Subtype.ext hvzero)
  let L := Real.sqrt (g.inner x v.1 v.1)
  have hL : 0 < L := Real.sqrt_pos.mpr (g.pos x v.1 hv0)
  let u : sliceTangent I S x := L⁻¹ • v
  have hu : g.inner x u.1 u.1 = 1 := by
    change g.inner x (L⁻¹ • v.1) (L⁻¹ • v.1) = 1
    rw [gInner_smul_self]
    have hsq : g.inner x v.1 v.1 = L ^ 2 :=
      (Real.sq_sqrt (gInner_self_nonneg g x v.1)).symm
    rw [hsq, ← mul_pow, inv_mul_cancel₀ hL.ne', one_pow]
  let γ := intrinsicGeodesic g hEnorm x u.1
  have hγsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    intrinsicGeodesic_contMDiff g hEnorm x u.1
  have hγgeo : IsGeodesic (I := I) g γ :=
    intrinsicGeodesic_isGeodesic g hEnorm x u.1
  refine ⟨γ, intrinsicGeodesic_zero g hEnorm x u.1, hγsmooth, hγgeo, ?_, ?_, ?_⟩
  · intro t
    exact isGeodesicAt_of_eventually_hasGeodesicEquationAt g
      (Filter.Eventually.of_forall hγgeo)
      (Filter.Eventually.of_forall (fun _ => hγsmooth.continuous.continuousAt))
  · intro t
    exact (intrinsicGeodesic_speedSq_eq g hEnorm x u.1 t).trans hu
  · intro t
    exact intrinsicGeodesic_mem_of_relBoundary_eq_empty g hEnorm hconv hclosed hB hx u.2 t

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/SoulGeodesicCarrier.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Soul/PositiveSoulDiffeomorph.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Completeness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem riemannianMetricComplete_of_isMetricNorm
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) :
    RiemannianMetricComplete (I := I) g := by
  let m : PseudoEMetricSpace M := inferInstance
  have hmcomplete : @CompleteSpace M m.toUniformSpace := inferInstance
  have hdist (x y : M) :
      riemannianEDistOf (I := I) g x y = @edist M m.toEDist x y :=
    (riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm x y).trans
      (IsRiemannianManifold.out (I := I) x y).symm
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  refine ⟨?_⟩
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let hEM : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : EMetricSpace M := hEM
  change @CompleteSpace M hEM.toPseudoEMetricSpace.toUniformSpace
  have heq : hEM.toPseudoEMetricSpace = m := by
    apply PseudoEMetricSpace.ext
    ext x y
    change riemannianEDistOf (I := I) g x y = @edist M m.toEDist x y
    exact hdist x y
  rw [heq]
  exact hmcomplete

end Completeness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M] [NoncompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem maxSliceDim_eq_zero_of_positiveSectionalCurvature
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) g)
    (hdim : 2 ≤ Module.finrank ℝ E)
    {S : Set M} (hne : S.Nonempty) (hcompact : IsCompact S)
    (hconv : IsTotallyConvex (I := I) g S) (hB : relBoundary I S = ∅) :
    maxSliceDim I S = 0 := by
  by_contra hzero
  have hpos : 0 < maxSliceDim I S := Nat.pos_of_ne_zero hzero
  apply DifferentialGeometry.Geometry.no_compact_geodesic_carrier (I := I) g
    (riemannianMetricComplete_of_isMetricNorm g hEnorm) hsec hdim S hne hcompact
  intro x hx
  obtain ⟨γ, hγzero, hγsmooth, hγgeo, hγgerm, hγunit, hγmem⟩ :=
    exists_unit_geodesic_in_soul_of_pos_dim g hEnorm hconv hcompact.isClosed hB hpos hx
  refine ⟨γ, hγzero, 1, zero_lt_one, hγgerm 0, hγsmooth.contMDiffOn, ?_, ?_, ?_⟩
  · intro t _ht
    exact hγgeo t
  · intro t _ht
    exact hγunit t
  · intro t _ht
    exact hγmem t

theorem exists_point_soul_diffeomorph
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) g) (p : M) :
    ∃ (S : Set M) (s : M), S = {s} ∧ S.Nonempty ∧ IsCompact S ∧
      IsTotallyConvex (I := I) g S ∧ relBoundary I S = ∅ ∧ maxSliceDim I S = 0 ∧
      ∃ e : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E, e s = 0 := by
  classical
  obtain ⟨S, hconv, hB, hne, hcompact, _hconnected, hcodim, _hgeodesic, hbundle⟩ :=
    exists_soul_normal_diffeomorph g hEnorm hsec.toNonnegative p
  have hzero : maxSliceDim I S = 0 := by
    by_cases hdim : 2 ≤ Module.finrank ℝ E
    · exact maxSliceDim_eq_zero_of_positiveSectionalCurvature g hEnorm hsec hdim
        hne hcompact hconv hB
    · omega
  obtain ⟨s, hsingleton⟩ :=
    eq_singleton_of_maxSliceDim_eq_zero g hEnorm hconv hne hB hzero
  refine ⟨S, s, hsingleton, hne, hcompact, hconv, hB, hzero, ?_⟩
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ := embeddedSliceChartedSpace hS
  let _ := embeddedSlice_isManifold hS
  let a := normalBundlePrebundle g hEnorm hconv hB
  let _ := a.totalSpaceTopology
  let _ := a.toFiberBundle
  let _ := a.toVectorBundle
  let _ := normalBundle_isContMDiff g hEnorm hconv hB
  obtain ⟨_hembedding, Φ, hΦzero⟩ := hbundle
  obtain ⟨Ψ, hΨzero⟩ :=
    exists_point_normalBundle_diffeomorph g hEnorm hne hconv hB hzero
  let q : S := ⟨s, by rw [hsingleton]; exact mem_singleton s⟩
  refine ⟨Φ.symm.trans Ψ, ?_⟩
  change Ψ (Φ.symm s) = 0
  have hΦq : Φ ⟨q, 0⟩ = s := hΦzero q
  rw [← hΦq, Φ.symm_apply_apply]
  exact hΨzero q

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Soul/PositiveSoulDiffeomorph.lean ======
