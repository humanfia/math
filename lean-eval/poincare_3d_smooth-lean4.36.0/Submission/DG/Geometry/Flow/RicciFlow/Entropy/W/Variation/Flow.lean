-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Variation/First.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Potential/Evolution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Variation/Flow.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.W.Functional
import Submission.DG.Analysis.Integration.Measure.Family.VolumeVariation
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak
import Submission.DG.Geometry.Coordinates.Calculus.FixedBaseDerivative
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.W.Potential.GradientIdentities
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.W.Potential.Smoothness
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Equation
import Submission.DG.Geometry.Connection.ChartBridge.Metric.InverseGram
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Volume
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Regularity
import Submission.DG.Geometry.Operator.Gradient.NormSquaredTime

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Variation/First.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

noncomputable section

open Filter MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

variable {M : Type*}

theorem perelmanDensityPrefactor_hasDerivAt {n : Nat}
    {tauPath : Real -> Real} {s0 tau tauVariation : Real}
    (htau : tauPath s0 = tau) (htau_pos : 0 < tau)
    (htau_deriv : HasDerivAt tauPath tauVariation s0) :
    HasDerivAt
      (fun s : Real => perelmanDensityPrefactor n (tauPath s))
      (-((n : Real) / (2 * tau)) * tauVariation *
        perelmanDensityPrefactor n tau)
      s0 := by
  have hbase :
      HasDerivAt (fun s : Real => 4 * Real.pi * tauPath s)
        ((4 * Real.pi) * tauVariation) s0 := by
    simpa [mul_assoc] using htau_deriv.const_mul (4 * Real.pi)
  have hbase_ne :
      4 * Real.pi * tauPath s0 ≠ 0 := by
    rw [htau]
    positivity
  have hderiv :
      HasDerivAt
        (fun s : Real => (4 * Real.pi * tauPath s) ^ (-(n : Real) / 2))
        (((4 * Real.pi) * tauVariation) * (-(n : Real) / 2) *
          (4 * Real.pi * tauPath s0) ^ (-(n : Real) / 2 - 1))
        s0 :=
    hbase.rpow_const (Or.inl hbase_ne)
  refine (hderiv.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with s
    exact (Real.rpow_eq_pow _ _)
  · unfold perelmanDensityPrefactor
    rw [Real.rpow_eq_pow, htau]
    have hbase_tau_ne : 4 * Real.pi * tau ≠ 0 := by positivity
    rw [Real.rpow_sub_one hbase_tau_ne]
    field_simp [htau_pos.ne', hbase_tau_ne]

theorem perelmanDensity_hasDerivAt {n : Nat}
    {tauPath : Real -> Real} {potentialPath : Real -> M -> Real}
    {s0 tau tauVariation : Real}
    {potentialVariation : M -> Real}
    (htau : tauPath s0 = tau) (htau_pos : 0 < tau)
    (htau_deriv : HasDerivAt tauPath tauVariation s0)
    (hpotential_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => potentialPath s x)
          (potentialVariation x) s0)
    (x : M) :
    HasDerivAt
      (fun s : Real => perelmanDensity n (tauPath s) (potentialPath s) x)
      ((-((n : Real) / (2 * tau)) * tauVariation -
          potentialVariation x) *
        perelmanDensity n tau (potentialPath s0) x)
      s0 := by
  have hpref :=
    perelmanDensityPrefactor_hasDerivAt
      (n := n) (tauPath := tauPath) (s0 := s0) (tau := tau)
      (tauVariation := tauVariation) htau htau_pos htau_deriv
  have hexp :
      HasDerivAt
        (fun s : Real => Real.exp (-(potentialPath s x)))
        (Real.exp (-(potentialPath s0 x)) * (-(potentialVariation x)))
        s0 := by
    simpa using (hpotential_deriv x).neg.exp
  have hmul := hpref.mul hexp
  refine (hmul.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with s
    rfl
  · unfold perelmanDensity
    rw [htau]
    ring_nf

def wEntropyBracketVariation (tau tauVariation : Real)
    (scalarCurvature scalarCurvatureVariation gradPotentialNormSq
      gradPotentialNormSqVariation potentialVariation : M -> Real) :
    M -> Real :=
  fun x =>
    tauVariation * (scalarCurvature x + gradPotentialNormSq x) +
      tau * (scalarCurvatureVariation x + gradPotentialNormSqVariation x) +
        potentialVariation x

theorem wEntropyBracket_hasDerivAt {n : Nat}
    {tauPath : Real -> Real}
    {scalarCurvaturePath gradPotentialNormSqPath potentialPath :
      Real -> M -> Real}
    {s0 tau tauVariation : Real}
    {scalarCurvatureVariation gradPotentialNormSqVariation potentialVariation :
      M -> Real}
    (htau : tauPath s0 = tau)
    (htau_deriv : HasDerivAt tauPath tauVariation s0)
    (hscalar_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => scalarCurvaturePath s x)
          (scalarCurvatureVariation x) s0)
    (hgrad_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => gradPotentialNormSqPath s x)
          (gradPotentialNormSqVariation x) s0)
    (hpotential_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => potentialPath s x)
          (potentialVariation x) s0)
    (x : M) :
    HasDerivAt
      (fun s : Real =>
        wEntropyBracket n (tauPath s) (scalarCurvaturePath s)
          (gradPotentialNormSqPath s) (potentialPath s) x)
      (wEntropyBracketVariation tau tauVariation (scalarCurvaturePath s0)
        scalarCurvatureVariation (gradPotentialNormSqPath s0)
        gradPotentialNormSqVariation potentialVariation x)
      s0 := by
  have hsum := (hscalar_deriv x).add (hgrad_deriv x)
  have hprod := htau_deriv.mul hsum
  have hmain := (hprod.add (hpotential_deriv x)).sub_const (n : Real)
  refine (hmain.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with s
    rfl
  · unfold wEntropyBracketVariation
    rw [htau]
    simp only [Pi.add_apply]

def wEntropyWeightedMeasureVariationFactor (n : Nat) (tau tauVariation : Real)
    (potentialVariation metricVariationTrace : M -> Real) : M -> Real :=
  fun x =>
    -((n : Real) / (2 * tau)) * tauVariation - potentialVariation x +
      metricVariationTrace x / 2

def wEntropyWeightedIntegralVariationIntegrand (n : Nat)
    (tau tauVariation : Real)
    (potential potentialVariation metricVariationTrace phi phiVariation :
      M -> Real) :
    M -> Real :=
  fun x =>
    perelmanDensity n tau potential x *
      (phiVariation x +
        phi x *
          wEntropyWeightedMeasureVariationFactor n tau tauVariation
            potentialVariation metricVariationTrace x)

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem weightedMeasureIntegral_hasDerivAt_at
    [T2Space M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily
      (I := I) (M := M) Real)
    {n : Nat} {tauPath : Real -> Real}
    {potentialPath : Real -> M -> Real}
    {phiPath : Real -> M -> Real}
    {s0 tau tauVariation : Real}
    {potentialVariation metricVariationTrace phiVariation : M -> Real}
    (htau : tauPath s0 = tau) (htau_pos : 0 < tau)
    (htau_deriv : HasDerivAt tauPath tauVariation s0)
    (hpotential_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => potentialPath s x)
          (potentialVariation x) s0)
    (hphi_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => phiPath s x)
          (phiVariation x) s0)
    (htrace :
      ∀ x : M,
        traceTimeDerivMetricAt (I := I) G s0 x = metricVariationTrace x)
    (hmetric_regularity :
      MetricFamilyRegularAt (I := I)
        (metricFamilyForMeasure (I := I) (M := M) G) s0)
    (hintegrand_regularity :
      FunctionRegularAt
        (fun s : Real => fun x : M =>
          perelmanDensity n (tauPath s) (potentialPath s) x * phiPath s x)
        s0) :
    HasDerivAt
      (fun s : Real =>
        ∫ x,
          perelmanDensity n (tauPath s) (potentialPath s) x * phiPath s x
          ∂(volumeMeasureFamily (I := I) (M := M) G s))
      (∫ x,
        wEntropyWeightedIntegralVariationIntegrand n tau tauVariation
          (potentialPath s0) potentialVariation metricVariationTrace
          (phiPath s0) phiVariation x
        ∂(volumeMeasureFamily (I := I) (M := M) G s0))
      s0 := by
  have hvol :=
    volume_variation_formula_at
      (I := I) (M := M) G
      (f := fun s : Real => fun x : M =>
        perelmanDensity n (tauPath s) (potentialPath s) x * phiPath s x)
      (t₀ := s0) hmetric_regularity hintegrand_regularity
  refine hvol.congr_deriv ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  intro x
  have hdens :=
    perelmanDensity_hasDerivAt
      (M := M) (n := n) (tauPath := tauPath)
      (potentialPath := potentialPath) (s0 := s0) (tau := tau)
      (tauVariation := tauVariation) htau htau_pos htau_deriv
      hpotential_deriv x
  have hprod :
      HasDerivAt
        (fun s : Real =>
          perelmanDensity n (tauPath s) (potentialPath s) x * phiPath s x)
        (((-((n : Real) / (2 * tau)) * tauVariation -
            potentialVariation x) *
          perelmanDensity n tau (potentialPath s0) x) * phiPath s0 x +
          perelmanDensity n (tauPath s0) (potentialPath s0) x *
            phiVariation x)
        s0 :=
    hdens.mul (hphi_deriv x)
  have hderiv := hprod.deriv
  change
    deriv
        (fun s : Real =>
          perelmanDensity n (tauPath s) (potentialPath s) x * phiPath s x)
        s0 +
      1 / 2 * traceTimeDerivMetricAt (I := I) G s0 x *
        (perelmanDensity n (tauPath s0) (potentialPath s0) x * phiPath s0 x) =
    wEntropyWeightedIntegralVariationIntegrand n tau tauVariation
      (potentialPath s0) potentialVariation metricVariationTrace
      (phiPath s0) phiVariation x
  rw [hderiv, htrace x, htau]
  unfold wEntropyWeightedIntegralVariationIntegrand
    wEntropyWeightedMeasureVariationFactor
  ring

theorem wEntropyBaseIntegral_hasDerivAt_at
    [T2Space M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily
      (I := I) (M := M) Real)
    {n : Nat} {tauPath : Real -> Real}
    {scalarCurvaturePath gradPotentialNormSqPath potentialPath :
      Real -> M -> Real}
    {s0 tau tauVariation : Real}
    {scalarCurvatureVariation gradPotentialNormSqVariation potentialVariation
      metricVariationTrace : M -> Real}
    (htau : tauPath s0 = tau) (htau_pos : 0 < tau)
    (htau_deriv : HasDerivAt tauPath tauVariation s0)
    (hscalar_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => scalarCurvaturePath s x)
          (scalarCurvatureVariation x) s0)
    (hgrad_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => gradPotentialNormSqPath s x)
          (gradPotentialNormSqVariation x) s0)
    (hpotential_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => potentialPath s x)
          (potentialVariation x) s0)
    (htrace :
      ∀ x : M,
        traceTimeDerivMetricAt (I := I) G s0 x = metricVariationTrace x)
    (hmetric_regularity :
      MetricFamilyRegularAt (I := I)
        (metricFamilyForMeasure (I := I) (M := M) G) s0)
    (hintegrand_regularity :
      FunctionRegularAt
        (fun s : Real => fun x : M =>
          perelmanDensity n (tauPath s) (potentialPath s) x *
            wEntropyBracket n (tauPath s) (scalarCurvaturePath s)
              (gradPotentialNormSqPath s) (potentialPath s) x)
        s0) :
    HasDerivAt
      (fun s : Real =>
        ∫ x,
          perelmanDensity n (tauPath s) (potentialPath s) x *
            wEntropyBracket n (tauPath s) (scalarCurvaturePath s)
              (gradPotentialNormSqPath s) (potentialPath s) x
          ∂(volumeMeasureFamily (I := I) (M := M) G s))
      (∫ x,
        wEntropyWeightedIntegralVariationIntegrand n tau tauVariation
          (potentialPath s0) potentialVariation metricVariationTrace
          (wEntropyBracket n tau (scalarCurvaturePath s0)
            (gradPotentialNormSqPath s0) (potentialPath s0))
          (wEntropyBracketVariation tau tauVariation (scalarCurvaturePath s0)
            scalarCurvatureVariation (gradPotentialNormSqPath s0)
            gradPotentialNormSqVariation potentialVariation) x
        ∂(volumeMeasureFamily (I := I) (M := M) G s0))
      s0 := by
  simpa [htau] using
    (weightedMeasureIntegral_hasDerivAt_at
      (I := I) (M := M) G
      (n := n) (tauPath := tauPath) (potentialPath := potentialPath)
      (phiPath := fun s : Real => fun x : M =>
        wEntropyBracket n (tauPath s) (scalarCurvaturePath s)
          (gradPotentialNormSqPath s) (potentialPath s) x)
      (s0 := s0) (tau := tau) (tauVariation := tauVariation)
      (potentialVariation := potentialVariation)
      (metricVariationTrace := metricVariationTrace)
      (phiVariation :=
        wEntropyBracketVariation tau tauVariation (scalarCurvaturePath s0)
          scalarCurvatureVariation (gradPotentialNormSqPath s0)
          gradPotentialNormSqVariation potentialVariation)
      htau htau_pos htau_deriv hpotential_deriv
      (wEntropyBracket_hasDerivAt
        (M := M) (n := n) (tauPath := tauPath)
        (scalarCurvaturePath := scalarCurvaturePath)
        (gradPotentialNormSqPath := gradPotentialNormSqPath)
        (potentialPath := potentialPath) (s0 := s0) (tau := tau)
        (tauVariation := tauVariation)
        (scalarCurvatureVariation := scalarCurvatureVariation)
        (gradPotentialNormSqVariation := gradPotentialNormSqVariation)
        (potentialVariation := potentialVariation)
        htau htau_deriv hscalar_deriv hgrad_deriv hpotential_deriv)
      htrace hmetric_regularity hintegrand_regularity)

omit [TopologicalSpace M] in
theorem WEntropyHasFirstVariationAt_of_baseIntegral_hasDerivAt
    [MeasurableSpace M]
    {muPath : Real -> Measure M} {n : Nat} {tauPath : Real -> Real}
    {scalarCurvaturePath gradPotentialNormSqPath potentialPath :
      Real -> M -> Real}
    {s0 firstVariation : Real}
    (hbase_eq :
      (fun s : Real =>
        wFunctional (muPath s) n (tauPath s) (scalarCurvaturePath s)
          (gradPotentialNormSqPath s) (potentialPath s))
        =ᶠ[nhds s0]
      fun s : Real =>
        ∫ x,
          perelmanDensity n (tauPath s) (potentialPath s) x *
            wEntropyBracket n (tauPath s) (scalarCurvaturePath s)
              (gradPotentialNormSqPath s) (potentialPath s) x
          ∂(muPath s))
    (hbase :
      HasDerivAt
        (fun s : Real =>
          ∫ x,
            perelmanDensity n (tauPath s) (potentialPath s) x *
              wEntropyBracket n (tauPath s) (scalarCurvaturePath s)
                (gradPotentialNormSqPath s) (potentialPath s) x
            ∂(muPath s))
        firstVariation s0) :
    WEntropyHasFirstVariationAt muPath n tauPath scalarCurvaturePath
      gradPotentialNormSqPath potentialPath s0 firstVariation := by
  unfold WEntropyHasFirstVariationAt wFunctionalAlong
  exact hbase.congr_of_eventuallyEq hbase_eq

theorem WEntropyHasFirstVariationAt_of_volumeVariation
    [T2Space M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily
      (I := I) (M := M) Real)
    {n : Nat} {tauPath : Real -> Real}
    {scalarCurvaturePath gradPotentialNormSqPath potentialPath :
      Real -> M -> Real}
    {s0 tau tauVariation : Real}
    {scalarCurvatureVariation gradPotentialNormSqVariation potentialVariation
      metricVariationTrace : M -> Real}
    (hbase_eq :
      (fun s : Real =>
        wFunctional (volumeMeasureFamily (I := I) (M := M) G s) n
          (tauPath s) (scalarCurvaturePath s)
          (gradPotentialNormSqPath s) (potentialPath s))
        =ᶠ[nhds s0]
      fun s : Real =>
        ∫ x,
          perelmanDensity n (tauPath s) (potentialPath s) x *
            wEntropyBracket n (tauPath s) (scalarCurvaturePath s)
              (gradPotentialNormSqPath s) (potentialPath s) x
          ∂(volumeMeasureFamily (I := I) (M := M) G s))
    (htau : tauPath s0 = tau) (htau_pos : 0 < tau)
    (htau_deriv : HasDerivAt tauPath tauVariation s0)
    (hscalar_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => scalarCurvaturePath s x)
          (scalarCurvatureVariation x) s0)
    (hgrad_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => gradPotentialNormSqPath s x)
          (gradPotentialNormSqVariation x) s0)
    (hpotential_deriv :
      ∀ x : M,
        HasDerivAt (fun s : Real => potentialPath s x)
          (potentialVariation x) s0)
    (htrace :
      ∀ x : M,
        traceTimeDerivMetricAt (I := I) G s0 x = metricVariationTrace x)
    (hmetric_regularity :
      MetricFamilyRegularAt (I := I)
        (metricFamilyForMeasure (I := I) (M := M) G) s0)
    (hintegrand_regularity :
      FunctionRegularAt
        (fun s : Real => fun x : M =>
          perelmanDensity n (tauPath s) (potentialPath s) x *
            wEntropyBracket n (tauPath s) (scalarCurvaturePath s)
              (gradPotentialNormSqPath s) (potentialPath s) x)
        s0) :
    WEntropyHasFirstVariationAt
      (volumeMeasureFamily (I := I) (M := M) G)
      n tauPath scalarCurvaturePath gradPotentialNormSqPath potentialPath s0
      (∫ x,
        wEntropyWeightedIntegralVariationIntegrand n tau tauVariation
          (potentialPath s0) potentialVariation metricVariationTrace
          (wEntropyBracket n tau (scalarCurvaturePath s0)
            (gradPotentialNormSqPath s0) (potentialPath s0))
          (wEntropyBracketVariation tau tauVariation (scalarCurvaturePath s0)
            scalarCurvatureVariation (gradPotentialNormSqPath s0)
            gradPotentialNormSqVariation potentialVariation) x
        ∂(volumeMeasureFamily (I := I) (M := M) G s0)) := by
  exact WEntropyHasFirstVariationAt_of_baseIntegral_hasDerivAt
    (M := M)
    (muPath := volumeMeasureFamily (I := I) (M := M) G)
    hbase_eq
    (wEntropyBaseIntegral_hasDerivAt_at
      (I := I) (M := M) G
      htau htau_pos htau_deriv hscalar_deriv hgrad_deriv
      hpotential_deriv htrace hmetric_regularity hintegrand_regularity)

end Geometry

end

end DifferentialGeometry.PDE.RicciFlow.Entropy
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Variation/First.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Potential/Evolution.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

noncomputable section


open scoped Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

theorem potential_slice
    (D : RealTimeInterval)
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (V u : Real -> M -> Real) (n : Nat)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn D G V u)
    {s : Real} (hs : s ∈ D.regular) (hspos : 0 < s)
    (hpos : ∀ y : M, 0 < u s y) :
    ContMDiff I 𝓘(Real, Real) ∞ (perelmanPotential n s (u s)) := by
  have husmooth : ContMDiff I 𝓘(Real, Real) ∞ (u s) :=
    hu.sliceSmooth s (D.regular_subset hs)
  have hpref_pos : 0 < perelmanDensityPrefactor n s := by
    unfold perelmanDensityPrefactor
    exact Real.rpow_pos_of_pos
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) hspos) _
  intro y
  have hquot :
      ContMDiffAt I 𝓘(Real, Real) ∞
        (fun z : M => u s z / perelmanDensityPrefactor n s) y :=
    husmooth.contMDiffAt.div₀ contMDiffAt_const hpref_pos.ne'
  have hlog :
      ContDiffAt Real ∞ Real.log
        (u s y / perelmanDensityPrefactor n s) :=
    Real.contDiffAt_log.2 (div_ne_zero (hpos y).ne' hpref_pos.ne')
  have h := (hlog.comp_contMDiffAt
    (I := I)
    (f := fun z : M => u s z / perelmanDensityPrefactor n s)
    (x := y) hquot).neg
  change ContMDiffAt I 𝓘(Real, Real) ∞
    (fun z : M => -Real.log (u s z / perelmanDensityPrefactor n s)) y at h
  exact h

theorem potential_pde
    (D : RealTimeInterval)
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (V u : Real -> M -> Real) (n : Nat)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn D G V u)
    {s : Real} (hs : s ∈ D.regular) (hspos : 0 < s)
    (hpos : ∀ y : M, 0 < u s y) (x : M) :
    HasDerivAt (fun r : Real => perelmanPotential n r (u r) x)
      (laplacianAt (I := I) G s (perelmanPotential n s (u s)) x -
        (G.metric s).inner x
          (gradientFun (I := I) (G.metric s)
            (perelmanPotential n s (u s)) x)
          (gradientFun (I := I) (G.metric s)
            (perelmanPotential n s (u s)) x) -
        V s x - (n : Real) / (2 * s)) s := by
  let pref : Real := perelmanDensityPrefactor n s
  let logu : M -> Real := fun y => Real.log (u s y)
  have hpref_pos : 0 < pref := by
    dsimp only [pref, perelmanDensityPrefactor]
    exact Real.rpow_pos_of_pos
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) hspos) _
  have hpref_ne : perelmanDensityPrefactor n s ≠ 0 := by
    simpa only [pref] using hpref_pos.ne'
  have husmooth : ContMDiff I 𝓘(Real, Real) ∞ (u s) :=
    hu.sliceSmooth s (D.regular_subset hs)
  have hudiff : ∀ y : M, MDifferentiableAt I 𝓘(Real, Real) (u s) y := by
    intro y
    exact husmooth.mdifferentiable (by simp) y
  have hugrad :
      MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric s) (u s) y) x :=
    gradientFun_mdiffAt (I := I) (G.metric s) husmooth x
  have hlog_smooth : ContMDiff I 𝓘(Real, Real) ∞ logu := by
    intro y
    exact (Real.contDiffAt_log.2 (hpos y).ne').comp_contMDiffAt
      husmooth.contMDiffAt
  have hlogdiff :
      ∀ y : M, MDifferentiableAt I 𝓘(Real, Real) logu y := by
    intro y
    exact hlog_smooth.mdifferentiable (by simp) y
  have hloggrad :
      MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric s) logu y) x :=
    gradientFun_mdiffAt (I := I) (G.metric s) hlog_smooth x
  have hpot_eq :
      perelmanPotential n s (u s) =
        fun y : M => ((-1 : Real) • logu) y - (-Real.log pref) := by
    funext y
    simp only [perelmanPotential, logu, Pi.smul_apply, smul_eq_mul]
    rw [Real.log_div (hpos y).ne' hpref_pos.ne']
    dsimp only [pref]
    ring
  have hlap_log :
      laplacianAt (I := I) G s logu x =
        (u s x)⁻¹ * laplacianAt (I := I) G s (u s) x -
          (u s x ^ 2)⁻¹ *
            (G.metric s).inner x
              (gradientFun (I := I) (G.metric s) (u s) x)
              (gradientFun (I := I) (G.metric s) (u s) x) := by
    unfold laplacianAt
    simpa only [logu] using
      laplacian_log (I := I) (G.connection s) (G.metric s)
        hudiff hpos hugrad
  have hlap_pot :
      laplacianAt (I := I) G s (perelmanPotential n s (u s)) x =
        -laplacianAt (I := I) G s logu x := by
    rw [hpot_eq]
    unfold laplacianAt
    rw [laplacian_sub_const (I := I) (G.connection s) (G.metric s)
      (-Real.log pref) (fun y => (hlogdiff y).const_smul (-1)) x]
    rw [laplacian_const_smul (I := I) (G.connection s) (G.metric s)
      (-1) hlogdiff hloggrad]
    ring
  have hnorm_pot :
      (G.metric s).inner x
          (gradientFun (I := I) (G.metric s)
            (perelmanPotential n s (u s)) x)
          (gradientFun (I := I) (G.metric s)
            (perelmanPotential n s (u s)) x) =
        (u s x ^ 2)⁻¹ *
          (G.metric s).inner x
            (gradientFun (I := I) (G.metric s) (u s) x)
            (gradientFun (I := I) (G.metric s) (u s) x) := by
    exact potential_grad_sq (I := I) (G.metric s) n husmooth hpos hspos x
  have hspace :
      laplacianAt (I := I) G s (perelmanPotential n s (u s)) x -
          (G.metric s).inner x
            (gradientFun (I := I) (G.metric s)
              (perelmanPotential n s (u s)) x)
            (gradientFun (I := I) (G.metric s)
              (perelmanPotential n s (u s)) x) =
        -(u s x)⁻¹ * laplacianAt (I := I) G s (u s) x := by
    rw [hlap_pot, hlap_log, hnorm_pot]
    ring
  have hpref_deriv :
      HasDerivAt (fun r : Real => perelmanDensityPrefactor n r)
        (-((n : Real) / (2 * s)) * 1 * perelmanDensityPrefactor n s) s := by
    exact perelmanDensityPrefactor_hasDerivAt
      (n := n) (tauPath := fun r : Real => r) (s0 := s) (tau := s)
      (tauVariation := 1) rfl hspos (hasDerivAt_id (x := s))
  have hu_deriv := hu.equation s hs x
  have hquot := hu_deriv.div hpref_deriv hpref_ne
  have hraw :=
    (hquot.log (div_ne_zero (hpos x).ne' hpref_ne)).neg
  change HasDerivAt (fun r : Real => perelmanPotential n r (u r) x) _ s at hraw
  have htime :
      HasDerivAt (fun r : Real => perelmanPotential n r (u r) x)
        (-(u s x)⁻¹ * laplacianAt (I := I) G s (u s) x -
          V s x - (n : Real) / (2 * s)) s := by
    convert hraw using 1
    simp only [Pi.div_apply]
    field_simp [hpref_ne, (hpos x).ne', hspos.ne']
    ring
  convert htime using 1
  rw [hspace]

theorem potential_joint
    (D : RealTimeInterval)
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (V u : Real -> M -> Real) (n : Nat)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn D G V u)
    (hpos : ∀ t : Real, t ∈ D.regular ∩ Set.Ioi (0 : Real) →
      ∀ y : M, 0 < u t y) :
    ContMDiffOn
      ((modelWithCornersSelf Real Real).prod I)
      (modelWithCornersSelf Real Real) ∞
      (fun p : Real × M => perelmanPotential n p.1 (u p.1) p.2)
      ((D.regular ∩ Set.Ioi (0 : Real)) ×ˢ Set.univ) :=
  contMDiffOn_perelmanPotential n
    (hu.jointSmooth.mono (fun _ hp => ⟨hp.1.1, hp.2⟩))
    (fun _ hp => hp.1.2) (fun p hp => hpos p.1 hp.1 p.2)

theorem potential_df_time
    [I.Boundaryless]
    (D : RealTimeInterval)
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (V u : Real -> M -> Real) (n : Nat)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn D G V u)
    (hpos : ∀ t : Real, t ∈ D.regular ∩ Set.Ioi (0 : Real) →
      ∀ y : M, 0 < u t y)
    {s : Real} (hs : s ∈ D.regular) (hspos : 0 < s)
    (x : M) (X : TangentSpace I x) :
    HasDerivAt
      (fun r : Real =>
        mvfderiv (I := I) (perelmanPotential n r (u r)) x X)
      (mvfderiv (I := I)
        (fun y : M =>
          laplacianAt (I := I) G s (perelmanPotential n s (u s)) y -
            (G.metric s).inner y
              (gradientFun (I := I) (G.metric s)
                (perelmanPotential n s (u s)) y)
              (gradientFun (I := I) (G.metric s)
                (perelmanPotential n s (u s)) y) -
            V s y - (n : Real) / (2 * s)) x X) s := by
  let velocity : Real -> M -> Real := fun t y =>
    laplacianAt (I := I) G t (perelmanPotential n t (u t)) y -
      (G.metric t).inner y
        (gradientFun (I := I) (G.metric t)
          (perelmanPotential n t (u t)) y)
        (gradientFun (I := I) (G.metric t)
          (perelmanPotential n t (u t)) y) -
      V t y - (n : Real) / (2 * t)
  have hswap :
      FixedBaseExtDerivTimeDerivativeOnRegular (I := I)
        D.carrier (D.regular ∩ Set.Ioi (0 : Real)) Set.univ
        (fun t : Real => perelmanPotential n t (u t)) velocity := by
    apply fixedBaseOnRegularitySmooth (I := I) isOpen_univ
      (D.regular_isOpen.inter isOpen_Ioi)
    · intro t ht
      exact D.regular_mem_nhds ht.1
    · intro t ht x _
      have huAt :
          ContMDiffAt
            ((modelWithCornersSelf Real Real).prod I)
            (modelWithCornersSelf Real Real) 2
            (fun p : Real × M => u p.1 p.2) (t, x) := by
        exact
          ((hu.jointSmooth (t, x) ⟨ht.1, Set.mem_univ x⟩).contMDiffAt
            ((D.regular_isOpen.prod isOpen_univ).mem_nhds
              ⟨ht.1, Set.mem_univ x⟩)).of_le
                (by norm_cast : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
      have hbase :
          ContMDiffAt
            ((modelWithCornersSelf Real Real).prod I)
            (modelWithCornersSelf Real Real) 2
            (fun p : Real × M => 4 * Real.pi * p.1) (t, x) := by
        exact (contMDiffAt_const.mul contMDiffAt_fst)
      have hbase_pos : 0 < 4 * Real.pi * t :=
        mul_pos (mul_pos (by norm_num) Real.pi_pos) ht.2
      have hprefAt :
          ContMDiffAt
            ((modelWithCornersSelf Real Real).prod I)
            (modelWithCornersSelf Real Real) 2
            (fun p : Real × M => perelmanDensityPrefactor n p.1) (t, x) := by
        unfold perelmanDensityPrefactor
        have hpow :
            ContDiffAt Real 2 (fun z : Real => z ^ (-(n : Real) / 2))
              (4 * Real.pi * t) :=
          Real.contDiffAt_rpow_const_of_ne hbase_pos.ne'
        have h := hpow.comp_contMDiffAt
          (I := (modelWithCornersSelf Real Real).prod I)
          (f := fun p : Real × M => 4 * Real.pi * p.1)
          (x := (t, x)) hbase
        change ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
          (modelWithCornersSelf Real Real) 2
          (fun p : Real × M => (4 * Real.pi * p.1) ^ (-(n : Real) / 2))
          (t, x) at h
        exact h
      have hpref_pos : 0 < perelmanDensityPrefactor n t := by
        unfold perelmanDensityPrefactor
        exact Real.rpow_pos_of_pos hbase_pos _
      have hquot :
          ContMDiffAt
            ((modelWithCornersSelf Real Real).prod I)
            (modelWithCornersSelf Real Real) 2
            (fun p : Real × M =>
              u p.1 p.2 / perelmanDensityPrefactor n p.1) (t, x) :=
        huAt.div₀ hprefAt hpref_pos.ne'
      have hlog :
          ContMDiffAt
            ((modelWithCornersSelf Real Real).prod I)
            (modelWithCornersSelf Real Real) 2
            (fun p : Real × M =>
              Real.log (u p.1 p.2 / perelmanDensityPrefactor n p.1))
            (t, x) :=
        by
          have hlogAt :
              ContDiffAt Real 2 Real.log
                (u t x / perelmanDensityPrefactor n t) :=
            Real.contDiffAt_log.2
              (div_ne_zero (hpos t ht x).ne' hpref_pos.ne')
          have h := hlogAt.comp_contMDiffAt
            (I := (modelWithCornersSelf Real Real).prod I)
            (f := fun p : Real × M =>
              u p.1 p.2 / perelmanDensityPrefactor n p.1)
            (x := (t, x)) hquot
          change ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
            (modelWithCornersSelf Real Real) 2
            (fun p : Real × M =>
              Real.log (u p.1 p.2 / perelmanDensityPrefactor n p.1)) (t, x) at h
          exact h
      have h := hlog.neg
      change ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) 2
        (fun p : Real × M =>
          -Real.log (u p.1 p.2 / perelmanDensityPrefactor n p.1)) (t, x) at h
      exact h
    · intro t ht x _
      exact
        (potential_pde D G V u n hu ht.1 ht.2 (hpos t ht) x).hasDerivWithinAt
  have hwithin := hswap s ⟨hs, hspos⟩ x (Set.mem_univ x) X
  simpa only [velocity] using
    hwithin.hasDerivAt (D.regular_mem_nhds hs)

end

end DifferentialGeometry.PDE.RicciFlow.Entropy
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Potential/Evolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Variation/Flow.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow.Entropy

noncomputable section

open Bundle DifferentialGeometry.Tensor0SBundle

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Evolution.Volume
open scoped Manifold ContDiff BigOperators

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
variable {H : Type uH} [TopologicalSpace H]

section Normed

variable [NormedSpace Real E] [FiniteDimensional Real E]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E

omit [SigmaCompactSpace M] in
theorem revGram_smooth
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn (I := I) S) (T : Real) {U : Set Real}
    (hU : Set.MapsTo (fun r : Real => T - r) U D.regular)
    (x₀ : M) (i j : Fin (Module.finrank Real E)) :
    ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
          ((reverseFamily (I := I) (M := M) (flowG (I := I) S) T).metric p.1)
          x₀ p.2 i j)
      (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  let e := trivializationAt E (TangentSpace I) x₀
  change ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
    (fun p : Real × M =>
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
        ((reverseFamily (I := I) (M := M) (flowG (I := I) S) T).metric p.1)
        x₀ p.2 i j) (U ×ˢ e.baseSet)
  have hframe :
      IsLocalFrameOn I E ∞ (e.localFrame (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)) e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet I ∞ (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)
  have hrev : ContMDiff (𝓘(Real, Real).prod I) (𝓘(Real, Real).prod I) ∞
      (fun p : Real × M => (T - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hmap : Set.MapsTo (fun p : Real × M => (T - p.1, p.2))
      (U ×ˢ e.baseSet) (D.regular ×ˢ e.baseSet) := by
    intro p hp
    exact ⟨hU hp.1, hp.2⟩
  have hcomp : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      ((fun q : Real × M =>
        (S.family.metric q.1).inner q.2
          (e.localFrame (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i q.2)
          (e.localFrame (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j q.2)) ∘
        fun p : Real × M => (T - p.1, p.2)) (U ×ˢ e.baseSet) :=
    (hS.smoothMetric.frameCompSmooth
      (e.localFrame (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)) hframe i j).comp hrev.contMDiffOn hmap
  refine hcomp.congr ?_
  intro p hp
  have hx : p.2 ∈ e.baseSet := hp.2
  simp only [Function.comp_apply, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, reverse_metric]
  rw [e.localFrame_apply_of_mem_baseSet (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) hx,
    e.localFrame_apply_of_mem_baseSet (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) hx]
  have hbasis (k : Fin (Module.finrank Real E)) :
      e.basisAt (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) hx k = DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ k p.2 := by
    unfold Bundle.Trivialization.basisAt DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber
    rw [Module.Basis.map_apply]
    exact congrFun (e.symm_continuousLinearEquivAt_eq hx) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)
  rw [hbasis i, hbasis j]
  have hmetric : (flowG (I := I) S).metric (T - p.1) =
      S.family.metric (T - p.1) := by
    rfl
  rw [hmetric]

end Normed

section TraceVariation

variable [NormedSpace Real E] [FiniteDimensional Real E]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E

omit [SigmaCompactSpace M] in
theorem revTrace_eq
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn (I := I) S) (T s : Real)
    (hs : T - s ∈ D.regular) (x : M) :
    traceTimeDerivMetricAt (I := I)
      (reverseFamily (I := I) (M := M) (flowG (I := I) S) T) s x =
        (2 : Real) * S.scalar (T - s) x := by
  classical
  let G := reverseFamily (I := I) (M := M) (flowG (I := I) S) T
  let Ric : RicciTensorField (I := I) (M := M) Real := fun r y X Y =>
    -S.ricciAt (T - r) y (vec2 (I := I) X Y)
  let scalar : Real → M → Real := fun r y => -S.scalar (T - r) y
  have hsub : HasDerivAt (fun r : Real => T - r) (-1) s := by
    have h := (hasDerivAt_const (x := s) (c := T)).sub (hasDerivAt_id (x := s))
    have hfun : (fun _ : Real => T) - id = fun r : Real => T - r := by
      funext r
      rfl
    rw [hfun] at h
    simpa only [zero_sub] using h
  have hEq : MetricVariationEquationDerivAt (I := I) G Ric s := by
    intro y X Y
    have hcomp := (metricDerivAt (I := I) S hS ⟨T - s, hs⟩ y X Y).comp s hsub
    have hfun : ((fun r : Real => (S.family.metric r).inner y X Y) ∘
        fun r : Real => T - r) = fun r : Real => (G.metric r).inner y X Y := by
      funext r
      rfl
    rw [hfun] at hcomp
    simpa [Ric] using hcomp
  have hScalar : scalarRealizesRicciTraceInFrame (I := I)
      (scalar s) (Ric s)
      (volumeTraceInvMetricComponents (I := I) (M := M) (G.metric s))
      (volumeTraceFrame (I := I) (M := M)) := by
    intro y
    have hy : y ∈ (trivializationAt E (TangentSpace I) y).baseSet :=
      mem_baseSet_trivializationAt E (TangentSpace I) y
    have hinv : MetricInverseInBasis (I := I) (G.metric s) y
        (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) y hy)
        (fun i j => chartInvGramMatrix (I := I) (G.metric s) y y i j) := by
      exact chartInvGram_inverse (I := I) (G.metric s) y hy
    have htrace := metricTracePair0SAt_eq_sum_basis
      (I := I) (G.metric s) (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) y hy)
      (fun i j => chartInvGramMatrix (I := I) (G.metric s) y y i j)
      hinv (S.ricciAt (T - s) y)
    change -S.scalar (T - s) y =
      ∑ i : Fin (Module.finrank Real E),
        ∑ j : Fin (Module.finrank Real E),
          ((DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (G.metric s) y y)⁻¹) i j *
            (-S.ricciAt (T - s) y
              (vec2 (I := I) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) y i y)
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) y j y)))
    rw [S.scalar_eq_metricTrace]
    change -metricTracePair0SAt (I := I) (G.metric s)
      (S.ricciAt (T - s) y) = _
    rw [htrace]
    simp only [DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [chartInvGramMatrix]
    ring
  have htrace :=
    traceTimeDerivMetricAt_eq_neg_two_scalar_of_metricDeriv
      (I := I) (M := M) G Ric scalar hEq hScalar x
  change traceTimeDerivMetricAt (I := I) G s x = _
  rw [htrace]
  dsimp only [scalar]
  ring

end TraceVariation

section Normed

variable [NormedSpace Real E] [FiniteDimensional Real E]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E

omit [SigmaCompactSpace M] in
theorem revScalar_time
    [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T s : Real) (hs : T - s ∈ D.regular) (x : M) :
    HasDerivAt
      (fun r : Real => S.scalar (T - r) x)
      (-(laplacianAt (I := I)
            (reverseFamily (I := I) (M := M) (flowG (I := I) S) T) s
            (S.scalar (T - s)) x +
          2 * normSq0S (I := I)
            ((reverseFamily (I := I) (M := M)
              (flowG (I := I) S) T).metric s)
            x 2 (S.ricci (T - s) x))) s := by
  let G := flowG (I := I) S
  have hbase :=
    (scalarEvolution_of_isSolution (I := I) S hS G
      (fun _ => rfl) (fun _ => rfl) ⟨T - s, hs⟩ x).hasDerivAt
      (D.regular_mem_nhds hs)
  have hsub : HasDerivAt (fun r : Real => T - r) (-1) s := by
    have h := (hasDerivAt_const (x := s) (c := T)).sub (hasDerivAt_id (x := s))
    have hfun : (fun _ : Real => T) - id = fun r : Real => T - r := by
      funext r
      rfl
    rw [hfun] at h
    simpa only [zero_sub] using h
  have hcomp := hbase.comp s hsub
  have hderiv :
      (laplacianAt (I := I) G (T - s) (S.scalar (T - s)) x +
          2 * normSq0S (I := I) (S.family.metric (T - s)) x 2
            (S.ricci (T - s) x)) * (-1) =
        -(laplacianAt (I := I)
              (reverseFamily (I := I) (M := M) G T) s
              (S.scalar (T - s)) x +
            2 * normSq0S (I := I)
              ((reverseFamily (I := I) (M := M) G T).metric s)
              x 2 (S.ricci (T - s) x)) := by
    simp only [laplacianAt, reverseFamily, G, flowG, SolutionOn.family]
    ring
  have h := hcomp.congr_deriv hderiv
  have hfun : ((fun r : Real => S.scalar r x) ∘ fun r : Real => T - r) =
      fun r : Real => S.scalar (T - r) x := by
    funext r
    rfl
  rw [hfun] at h
  exact h

omit [SigmaCompactSpace M] in
theorem revGradSq_time
    [I.Boundaryless]
    {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (V u : Real -> M -> Real) (n : Nat)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (I := I) (M := M) (flowG (I := I) S) T) V u)
    (hpos : ∀ t : Real, t ∈ Dr.regular ∩ Set.Ioi (0 : Real) ->
      ∀ y : M, 0 < u t y)
    {s : Real} (hs : s ∈ Dr.regular) (hspos : 0 < s)
    (hTs : T - s ∈ D.regular) (x : M) :
    HasDerivAt
      (fun r : Real =>
        ((reverseFamily (I := I) (M := M)
          (flowG (I := I) S) T).metric r).inner x
          (gradientFun (I := I)
            ((reverseFamily (I := I) (M := M)
              (flowG (I := I) S) T).metric r)
            (perelmanPotential n r (u r)) x)
          (gradientFun (I := I)
            ((reverseFamily (I := I) (M := M)
              (flowG (I := I) S) T).metric r)
            (perelmanPotential n r (u r)) x))
      ((-2 : Real) * S.ricciAt (T - s) x
          (vec2
            (gradientFun (I := I)
              ((reverseFamily (I := I) (M := M)
                (flowG (I := I) S) T).metric s)
              (perelmanPotential n s (u s)) x)
            (gradientFun (I := I)
              ((reverseFamily (I := I) (M := M)
                (flowG (I := I) S) T).metric s)
              (perelmanPotential n s (u s)) x)) +
        2 * ((reverseFamily (I := I) (M := M)
          (flowG (I := I) S) T).metric s).inner x
          (gradientFun (I := I)
            ((reverseFamily (I := I) (M := M)
              (flowG (I := I) S) T).metric s)
            (fun y : M =>
              laplacianAt (I := I)
                  (reverseFamily (I := I) (M := M)
                    (flowG (I := I) S) T) s
                  (perelmanPotential n s (u s)) y -
                ((reverseFamily (I := I) (M := M)
                  (flowG (I := I) S) T).metric s).inner y
                  (gradientFun (I := I)
                    ((reverseFamily (I := I) (M := M)
                      (flowG (I := I) S) T).metric s)
                    (perelmanPotential n s (u s)) y)
                  (gradientFun (I := I)
                    ((reverseFamily (I := I) (M := M)
                      (flowG (I := I) S) T).metric s)
                    (perelmanPotential n s (u s)) y) -
                V s y - (n : Real) / (2 * s)) x)
          (gradientFun (I := I)
            ((reverseFamily (I := I) (M := M)
              (flowG (I := I) S) T).metric s)
            (perelmanPotential n s (u s)) x)) s := by
  let G := reverseFamily (I := I) (M := M) (flowG (I := I) S) T
  let f : Real -> M -> Real := fun r => perelmanPotential n r (u r)
  let ft : M -> Real := fun y =>
    laplacianAt (I := I) G s (f s) y -
      (G.metric s).inner y
        (gradientFun (I := I) (G.metric s) (f s) y)
        (gradientFun (I := I) (G.metric s) (f s) y) -
      V s y - (n : Real) / (2 * s)
  let Q : Tensor0SSpace 2 I x := -S.ricciAt (T - s) x
  have hsub : HasDerivAt (fun r : Real => T - r) (-1) s := by
    have h := (hasDerivAt_const (x := s) (c := T)).sub (hasDerivAt_id (x := s))
    have hfun : (fun _ : Real => T) - id = fun r : Real => T - r := by
      funext r
      rfl
    rw [hfun] at h
    simpa only [zero_sub] using h
  have hg (X Y : TangentSpace I x) :
      HasDerivAt
        (fun r : Real => (G.metric r).inner x X Y)
        ((-2 : Real) * Q (fun a : Fin 2 => if a = 0 then X else Y)) s := by
    have hcomp :=
      (metricDerivAt (I := I) S hS ⟨T - s, hTs⟩ x X Y).comp s hsub
    have hderiv :
        ((-2 : Real) * S.ricciAt (T - s) x (vec2 X Y)) * (-1) =
          (-2 : Real) * Q (fun a : Fin 2 => if a = 0 then X else Y) := by
      dsimp only [Q]
      rw [show (fun a : Fin 2 => if a = 0 then X else Y) = vec2 X Y by rfl]
      rw [Tensor0SSpace.neg_apply]
      ring
    have h := hcomp.congr_deriv hderiv
    have hfun : ((fun r : Real => (S.family.metric r).inner x X Y) ∘
        fun r : Real => T - r) = fun r : Real => (G.metric r).inner x X Y := by
      funext r
      rfl
    rw [hfun] at h
    exact h
  have hdf (X : TangentSpace I x) :
      HasDerivAt
        (fun r : Real => mvfderiv (I := I) (f r) x X)
        (mvfderiv (I := I) ft x X) s := by
    simpa only [G, f, ft] using
      potential_df_time (I := I) Dr G V u n hu hpos hs hspos x X
  have hmain := normGradSq_time (I := I) G.metric f ft Q hg hdf
  have hderiv :
      2 * Q (fun a : Fin 2 =>
          if a = 0 then gradientFun (I := I) (G.metric s) (f s) x
          else gradientFun (I := I) (G.metric s) (f s) x) +
          2 * (G.metric s).inner x
            (gradientFun (I := I) (G.metric s) ft x)
            (gradientFun (I := I) (G.metric s) (f s) x) =
        (-2 : Real) * S.ricciAt (T - s) x
          (vec2
            (gradientFun (I := I) (G.metric s) (f s) x)
            (gradientFun (I := I) (G.metric s) (f s) x)) +
          2 * (G.metric s).inner x
            (gradientFun (I := I) (G.metric s) ft x)
            (gradientFun (I := I) (G.metric s) (f s) x) := by
    dsimp only [Q]
    rw [show
      (fun a : Fin 2 =>
        if a = 0 then gradientFun (I := I) (G.metric s) (f s) x
        else gradientFun (I := I) (G.metric s) (f s) x) =
      vec2
        (gradientFun (I := I) (G.metric s) (f s) x)
        (gradientFun (I := I) (G.metric s) (f s) x) by rfl]
    rw [Tensor0SSpace.neg_apply]
    ring
  simpa only [G, f, ft] using hmain.congr_deriv hderiv

end Normed

end

end DifferentialGeometry.PDE.RicciFlow.Entropy
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/W/Variation/Flow.lean ======
