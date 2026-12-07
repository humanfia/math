-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/MixedCurvatureScaling.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniversalDerivativeEstimates.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Metric.ParabolicScaling
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Metric.TimeJetConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CurvatureNormalization
import Submission.DG.Geometry.Flow.RicciFlow.Scaling.DerivativeNorm
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalPrecompactness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BufferedMixedCurvature

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/MixedCurvatureScaling.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance mixedScalingC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
private local instance mixedScalingC2 : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)


theorem mixedCurvatureTensor_curvatureNormalizedSolution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (t₀ Q : ℝ) (hQ : 0 < Q) (ht₀ : t₀ ∈ D.carrier)
    (p q : ℕ) {s : ℝ} (hs : s ≤ 0) (x : M) :
    mixedCurvatureTensor (curvatureNormalizedSolution S t₀ Q hQ ht₀) p q s x =
      (Q * Q⁻¹ ^ q) • mixedCurvatureTensor S p q (parabolicTime t₀ Q s) x := by
  have ht₀b : t₀ ≤ b := by simpa only [hcarrier, mem_Iic] using ht₀
  have htime (u : ℝ) (hu : u ≤ 0) : parabolicTime t₀ Q u ≤ b :=
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hu hQ.le)).trans ht₀b
  obtain ⟨A, hA⟩ := exists_ancient_mixed_curvature_fields S hS hcarrier hregular p
  have hdiff (j : ℕ) (u : ℝ) (hu : u ≤ b) :
      DifferentiableWithinAt ℝ (fun v => mixedCurvatureTensor S p j v x) (Iic b) u := by
    exact ((hA j u hu x).2.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
        fun v hv => (hA j v hv x).1.symm) (hA j u hu x).1.symm).differentiableWithinAt
  induction q generalizing s with
  | zero =>
      simp only [mixedCurvatureTensor_zero, pow_zero, mul_one]
      have hrestrict : nablaKRm04Field (curvatureNormalizedSolution S t₀ Q hQ ht₀) s p =
          nablaKRm04Field (parabolicSolution S t₀ Q hQ ht₀) s p := by
        rw [nablaKRm_eq_iterCov, nablaKRm_eq_iterCov]
        rfl
      rw [hrestrict]
      rw [parabolicNablaKRm04Field]
      rfl
  | succ q ih =>
      let T := curvatureNormalizedSolution S t₀ Q hQ ht₀
      have heq : (fun u => mixedCurvatureTensor T p q u x) =ᶠ[𝓝[Iic 0] s]
          (fun u => (Q * Q⁻¹ ^ q) • mixedCurvatureTensor S p q (parabolicTime t₀ Q u) x) :=
        Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun u hu => ih hu
      have hpoint := ih hs
      have hderiv := heq.derivWithin_eq hpoint
      change metricTimeDerivWithin T.base.metric (Iic 0)
          (fun u => mixedCurvatureTensor T p q u x) s = _
      rw [metricTimeDerivWithin]
      erw [hderiv]
      rw [hpoint]
      change metricTimeDerivWithin
          (fun u => scaleMetric Q hQ (S.base.metric (t₀ + u / Q))) (Iic 0)
          (fun u => (Q * Q⁻¹ ^ q) • mixedCurvatureTensor S p q (t₀ + u / Q) x) s = _
      rw [metricTimeDerivWithin_parabolic S.base.metric
        (fun u => mixedCurvatureTensor S p q u x) hQ ht₀b hs
        (Q * Q⁻¹ ^ q) (hdiff q (parabolicTime t₀ Q s) (htime s hs))]
      have hc : (Q * Q⁻¹ ^ q) * Q⁻¹ = Q * Q⁻¹ ^ (q + 1) := by
        rw [pow_succ, mul_assoc]
      rw [hc]
      simp only [mixedCurvatureTensor, iteratedMetricTimeDerivWithin_succ,
        metricTimeDerivWithin, hcarrier, parabolicTime]


theorem mixedCurvatureNormSq_curvatureNormalizedSolution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (t₀ Q : ℝ) (hQ : 0 < Q) (ht₀ : t₀ ∈ D.carrier)
    (p q : ℕ) {s : ℝ} (hs : s ≤ 0) (x : M) :
    normSq0S (I := I) ((curvatureNormalizedSolution S t₀ Q hQ ht₀).base.metric s)
        x (4 + p) (mixedCurvatureTensor (curvatureNormalizedSolution S t₀ Q hQ ht₀) p q s x) =
      Q⁻¹ ^ (2 + p + 2 * q) * normSq0S (I := I) (S.base.metric (parabolicTime t₀ Q s))
        x (4 + p) (mixedCurvatureTensor S p q (parabolicTime t₀ Q s) x) := by
  rw [mixedCurvatureTensor_curvatureNormalizedSolution S hS hcarrier hregular
    t₀ Q hQ ht₀ p q hs x]
  change normSq0S (scaleMetric Q hQ (S.base.metric (parabolicTime t₀ Q s))) x (4 + p)
    ((Q * Q⁻¹ ^ q) • mixedCurvatureTensor S p q (parabolicTime t₀ Q s) x) = _
  rw [normSq0S_scale, normSq0S_smul, ← mul_assoc]
  congr 1
  have hexp : 4 + p = 2 + (2 + p) := by omega
  calc
    Q⁻¹ ^ (4 + p) * (Q * Q⁻¹ ^ q) ^ 2 =
        (Q⁻¹ ^ 2 * Q ^ 2) * (Q⁻¹ ^ (2 + p) * Q⁻¹ ^ (q * 2)) := by
      rw [hexp, pow_add, mul_pow, pow_mul]
      ring
    _ = Q⁻¹ ^ (2 + p + 2 * q) := by
      rw [← mul_pow, inv_mul_cancel₀ hQ.ne', one_pow, one_mul, ← pow_add]
      congr 1
      omega


theorem mixedCurvatureNorm_curvatureNormalizedSolution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (t₀ Q : ℝ) (hQ : 0 < Q) (ht₀ : t₀ ∈ D.carrier)
    (p q : ℕ) {s : ℝ} (hs : s ≤ 0) (x : M) :
    mixedCurvatureNorm (curvatureNormalizedSolution S t₀ Q hQ ht₀) p q s x =
      Q ^ (-(1 : ℝ) - (p : ℝ) / 2 - (q : ℝ)) *
        mixedCurvatureNorm S p q (parabolicTime t₀ Q s) x := by
  unfold mixedCurvatureNorm
  rw [mixedCurvatureNormSq_curvatureNormalizedSolution S hS hcarrier hregular
    t₀ Q hQ ht₀ p q hs x, Real.sqrt_mul (pow_nonneg (inv_nonneg.mpr hQ.le) _)]
  congr 1
  rw [← Real.rpow_natCast, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (inv_nonneg.mpr hQ.le), ← Real.rpow_neg_eq_inv_rpow]
  congr 1
  push_cast
  ring

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/MixedCurvatureScaling.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniversalDerivativeEstimates.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.DifferentialGeometry.Manifold ContDiff

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

private theorem threeSpace_finrank : Module.finrank ℝ ThreeSpace = 3 := by
  simp [ThreeSpace]

private local instance threeSpace_finrank_neZero : NeZero (Module.finrank ℝ ThreeSpace) :=
  ⟨by rw [threeSpace_finrank]; norm_num⟩


def mixedCurvatureWeight (a b : ℕ) : ℝ := 1 + (a : ℝ) / 2 + b


def UniversalMixedJetBound (a b : ℕ) (C : ℝ) : Prop :=
  ∀ (kappa : ℝ) (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval),
    IsAncientKappaSolution (I := I3) kappa F → ∀ t ≤ 0, ∀ x : F.M,
      mixedCurvatureNorm F.S a b t x ≤ C * F.S.scalar t x ^ mixedCurvatureWeight a b


def RoundMixedJetBound (a b : ℕ) (C : ℝ) : Prop :=
  ∀ (kappa : ℝ) (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval),
    IsAncientKappaSolution (I := I3) kappa F →
    IsShrinkingSphericalSpaceFormFlow (I := I3) F → ∀ t ≤ 0, ∀ x : F.M,
      mixedCurvatureNorm F.S a b t x ≤ C * F.S.scalar t x ^ mixedCurvatureWeight a b


theorem exists_universal_mixed_jet_bound_of_not_round (a b : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (kappa : ℝ) (F : PointedFlowData.{u, 0, 0} (I := I3) ancientTimeInterval),
        IsAncientKappaSolution (I := I3) kappa F →
        ¬ IsShrinkingSphericalSpaceFormFlow (I := I3) F → ∀ t ≤ 0, ∀ x : F.M,
          mixedCurvatureNorm F.S a b t x ≤ C * F.S.scalar t x ^ mixedCurvatureWeight a b := by
  obtain ⟨C, hC, hbound⟩ := exists_normalized_klim_mixed_jet_bound (I := I3)
    threeSpace_finrank universalKappaConstant 0 le_rfl a b
  refine ⟨C, hC, ?_⟩
  intro kappa F hF hnotround t ht x
  set Q : ℝ := F.S.scalar t x with hQdef
  have hQ : 0 < Q := ancientKappa_scalar_pos F hF ht x
  have hG : KLim universalKappaConstant (universalNormalizedFlow F hF ht x) :=
    ancientKappaThree_toKLim (universalNormalizedFlow F hF ht x)
      (universalNormalizedFlow_isAncientKappaSolution_universal F hF hnotround ht x)
      threeSpace_finrank
  have hbase : (universalNormalizedFlow F hF ht x).S.scalar 0
      (universalNormalizedFlow F hF ht x).basepoint = 1 :=
    universalNormalizedFlow_scalarAtBase F hF ht x
  have hnorm := (hbound ancientTimeInterval (universalNormalizedFlow F hF ht x) hG hbase
    0 le_rfl (universalNormalizedFlow F hF ht x).basepoint
    (by simp [riemannianEDistOf_self])).2
  have hnorm' : mixedCurvatureNorm (curvatureNormalizedSolution F.S t Q hQ ht) a b 0 x ≤ C :=
    hnorm
  have hscale := mixedCurvatureNorm_curvatureNormalizedSolution (I := I3) F.S F.isSolution
    hF.carrier_eq hF.regular_eq t Q hQ ht a b (le_refl (0 : ℝ)) x
  have hpt : parabolicTime t Q 0 = t := by simp [parabolicTime]
  rw [hpt] at hscale
  have hexp : (-(1 : ℝ) - (a : ℝ) / 2 - (b : ℝ)) = -(mixedCurvatureWeight a b) := by
    simp only [mixedCurvatureWeight]; ring
  rw [hexp, Real.rpow_neg hQ.le] at hscale
  rw [hscale] at hnorm'
  have hw : 0 < Q ^ mixedCurvatureWeight a b := Real.rpow_pos_of_pos hQ _
  have hfinal := (inv_mul_le_iff₀ hw).1 hnorm'
  linarith [hfinal]


theorem exists_universal_mixed_jet_bound (a b : ℕ) {C₁ : ℝ}
    (hround : RoundMixedJetBound.{u} a b C₁) :
    ∃ C : ℝ, 0 < C ∧ UniversalMixedJetBound.{u} a b C := by
  obtain ⟨C₀, hC₀, hmain⟩ := exists_universal_mixed_jet_bound_of_not_round.{u} a b
  refine ⟨max C₀ C₁, lt_max_of_lt_left hC₀, ?_⟩
  intro kappa F hF t ht x
  have hR : 0 ≤ F.S.scalar t x ^ mixedCurvatureWeight a b :=
    Real.rpow_nonneg (ancientKappa_scalar_pos F hF ht x).le _
  by_cases hsph : IsShrinkingSphericalSpaceFormFlow (I := I3) F
  · exact (hround kappa F hF hsph t ht x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hR)
  · exact (hmain kappa F hF hsph t ht x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hR)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniversalDerivativeEstimates.lean ======
