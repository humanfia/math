-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Nirenberg/ChartBilinearDischarge/SubstitutionChartBilinear.lean, DifferentialGeometry/Analysis/Sobolev/Nirenberg/SubstitutionIdentity/ChartBilinearTrivialCases.lean, DifferentialGeometry/Analysis/Sobolev/Nirenberg/ChartBilinearDischarge/SubstitutionGradTendsto.lean, DifferentialGeometry/Analysis/Sobolev/Nirenberg/ChartBilinearDischarge/SubstitutionIBP.lean, DifferentialGeometry/Analysis/Sobolev/Nirenberg/SubstitutionIdentity/ChartBilinearVariationalIdentity.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/UniformDiffQuotBoundFromDomain/TestFunction.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/UniformDiffQuotBoundFromDomain/SolutionDifferenceQuotient.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/UniformDiffQuotBoundFromDomain/Cutoff.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/UniformDiffQuotBoundFromDomain/Coercivity.lean, DifferentialGeometry/Analysis/Sobolev/Nirenberg/H2Regularity/UniformDifferenceQuotient.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/UniformDiffQuotBoundFromDomain/DataBounds.lean, DifferentialGeometry/Analysis/Elliptic/MetricExtension/DensityBounds.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/UniformDiffQuotBoundFromDomain/WeakPartialDerivativeBound.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Nirenberg.ChartBilinearDischarge.SubstitutionIBPExpand
import Submission.DG.Analysis.Sobolev.Tools.Mollification.Basic
import Submission.DG.Analysis.Sobolev.Approximation.WeakSolution.H1
import Submission.DG.Analysis.Calculus.Cutoff.Compact
import Submission.DG.Analysis.Sobolev.Nirenberg.SubstitutionIdentity.SubstitutionNonSmooth
import Submission.DG.Analysis.Sobolev.Tools.DifferenceQuotient.WeakDerivativeBound
import Submission.DG.Analysis.Sobolev.Nirenberg.TestFunction.WeakRegularity
import Submission.DG.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
import Submission.DG.Analysis.Elliptic.MetricExtension

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/ChartBilinearDischarge/SubstitutionChartBilinear.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal Pointwise

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace SubstitutionDischargeChartBilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Analysis.Sobolev.NirenbergTranslatedCutoffDiffQuot
open DifferentialGeometry.Analysis.Sobolev.NirenbergSubstitution
open DifferentialGeometry.Analysis.Sobolev.SubstitutionNonSmoothChartBilinear

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma diffQuot_mul_apply
    (k : Fin (Module.finrank ℝ E)) (h : ℝ) (f g : EuclN → ℝ) (x : EuclN) :
    DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (fun y => f y * g y) x =
      DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h f x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h g x +
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h f x * g x :=
  DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean.diffQuot_coeff_apply
    (d := Module.finrank ℝ E) k h f g x

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma integral_mul_diffQuot_neg_eq_neg_integral_diffQuot_mul
    {F G : EuclN → ℝ} (k : Fin (Module.finrank ℝ E)) {h : ℝ} (hh : h ≠ 0)
    (hF_cont : Continuous F) (hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G)
    (hG_support : HasCompactSupport G) :
    ∫ x, F x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h) G x ∂(volume : Measure EuclN) =
      -∫ x, DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h F x * G x
        ∂(volume : Measure EuclN) := by
  have h_ibp :=
    integral_diffQuot_mul_eq_neg_integral_mul_diffQuot_locally_supported
      (d := Module.finrank ℝ E) (k := k) (f := F) (g := G) hh hF_cont
      hG_smooth hG_support
  linarith [h_ibp]

end SubstitutionDischargeChartBilinear
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/ChartBilinearDischarge/SubstitutionChartBilinear.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/SubstitutionIdentity/ChartBilinearTrivialCases.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal Pointwise

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace SubstitutionChartBilinearTrivialCases

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.NirenbergTranslatedCutoffDiffQuot
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeSmoothApprox
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeIBPExpand
open DifferentialGeometry.Analysis.Sobolev.SubstitutionNonSmoothChartBilinear

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] in
private lemma principalTerm_chartBilinear_zero_h
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    principalTermChartBilinear (I := I) (M := M) D K_0 η k 0 = 0 := by
  unfold principalTermChartBilinear
  have h_eq : (fun x : EuclN =>
    (∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Sobolev.translate
          (d := Module.finrank ℝ E) k 0
          (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x *
        (η x) ^ 2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k 0 (D.weakPartial i) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k 0 (D.weakPartial j) x)) =
      (fun _ => (0 : ℝ)) := by
    funext x
    refine Finset.sum_eq_zero (fun i _ => ?_)
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have h_dq : DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k 0 (D.weakPartial i) x = 0 := by
      simp [DifferentialGeometry.Analysis.Sobolev.diffQuot]
    rw [h_dq]; ring
  rw [h_eq]
  simp

omit [NeZero (Module.finrank ℝ E)] in
private lemma cross_1_term_chartBilinear_zero_h
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    cross1TermChartBilinear (I := I) (M := M) D K_0 η k 0 = 0 := by
  unfold cross1TermChartBilinear
  refine Finset.sum_eq_zero (fun i _ => ?_)
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have h_eq : (fun x : EuclN =>
      2 *
        DifferentialGeometry.Analysis.Sobolev.translate
          (d := Module.finrank ℝ E) k 0
          (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x *
        (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k 0 (D.weakPartial i) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k 0 D.uChart x) = (fun _ => (0 : ℝ)) := by
    funext x
    have h_dq : DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k 0 (D.weakPartial i) x = 0 := by
      simp [DifferentialGeometry.Analysis.Sobolev.diffQuot]
    rw [h_dq]; ring
  rw [h_eq]
  simp

omit [NeZero (Module.finrank ℝ E)] in
private lemma cross_2_term_chartBilinear_zero_h
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    cross2TermChartBilinear (I := I) (M := M) D K_0 η k 0 = 0 := by
  unfold cross2TermChartBilinear
  refine Finset.sum_eq_zero (fun i _ => ?_)
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have h_eq : (fun x : EuclN =>
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k 0
        (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x *
      (η x) ^ 2 *
      D.weakPartial i x *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k 0 (D.weakPartial j) x) =
      (fun _ => (0 : ℝ)) := by
    funext x
    have h_dq : DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k 0
        (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x = 0 := by
      simp [DifferentialGeometry.Analysis.Sobolev.diffQuot]
    rw [h_dq]; ring
  rw [h_eq]
  simp

omit [NeZero (Module.finrank ℝ E)] in
private lemma cross_3_term_chartBilinear_zero_h
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    cross3TermChartBilinear (I := I) (M := M) D K_0 η k 0 = 0 := by
  unfold cross3TermChartBilinear
  refine Finset.sum_eq_zero (fun i _ => ?_)
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have h_eq : (fun x : EuclN =>
      2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k 0
          (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x *
        (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        D.weakPartial i x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k 0 D.uChart x) = (fun _ => (0 : ℝ)) := by
    funext x
    have h_dq : DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k 0 D.uChart x = 0 := by
      simp [DifferentialGeometry.Analysis.Sobolev.diffQuot]
    rw [h_dq]; ring
  rw [h_eq]
  simp

omit [NeZero (Module.finrank ℝ E)] in
private lemma c_term_chartBilinear_zero_h
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    cTermChartBilinear (I := I) (M := M) D K_0 η k 0 = 0 := by
  unfold cTermChartBilinear
  have h_eq : (fun x : EuclN =>
      densityOnEuclid (I := I) g α x * D.uChart x *
        nirenbergTestFunction
          (d := Module.finrank ℝ E) k 0 η D.uChart x) = (fun _ => (0 : ℝ)) := by
    funext x
    have h_test : nirenbergTestFunction
        (d := Module.finrank ℝ E) k 0 η D.uChart x = 0 := by
      have := nirenbergTestFunction_zero_h
        (d := Module.finrank ℝ E) k η D.uChart
      exact congrArg (fun f : EuclN → ℝ => f x) this
    rw [h_test]; ring
  rw [h_eq]
  simp

omit [NeZero (Module.finrank ℝ E)] in
private lemma f_term_chartBilinear_zero_h
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    fTermChartBilinear (I := I) (M := M) D K_0 η k 0 = 0 := by
  unfold fTermChartBilinear
  have h_eq : (fun x : EuclN =>
      densityOnEuclid (I := I) g α x * D.fChart x *
        nirenbergTestFunction
          (d := Module.finrank ℝ E) k 0 η D.uChart x) = (fun _ => (0 : ℝ)) := by
    funext x
    have h_test : nirenbergTestFunction
        (d := Module.finrank ℝ E) k 0 η D.uChart x = 0 := by
      have := nirenbergTestFunction_zero_h
        (d := Module.finrank ℝ E) k η D.uChart
      exact congrArg (fun f : EuclN → ℝ => f x) this
    rw [h_test]; ring
  rw [h_eq]
  simp

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartBilinear_substitution_identity_zero_h
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (K_0 : Set EuclN) (η : EuclN → ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    chartBilinearLHS (I := I) (M := M) D K_0 η k 0 =
    chartBilinearRHS (I := I) (M := M) D K_0 η k 0 := by
  unfold chartBilinearLHS chartBilinearRHS
  rw [principalTerm_chartBilinear_zero_h, cross_1_term_chartBilinear_zero_h,
    cross_2_term_chartBilinear_zero_h, cross_3_term_chartBilinear_zero_h,
    f_term_chartBilinear_zero_h, c_term_chartBilinear_zero_h]
  ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartBilinear_substitution_identity_K_0_empty
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_empty : K_0 = ∅)
    (η : EuclN → ℝ)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ) :
    chartBilinearLHS (I := I) (M := M) D K_0 η k h =
    chartBilinearRHS (I := I) (M := M) D K_0 η k h := by
  classical
  have hη_zero : η = 0 := by
    have h_support_empty : tsupport η = ∅ := by
      rw [hK_0_empty] at hη_support_in_K_0
      exact Set.subset_empty_iff.mp hη_support_in_K_0
    funext x
    by_contra hηx
    have hx_in_support : x ∈ tsupport η := subset_tsupport η hηx
    rw [h_support_empty] at hx_in_support
    exact hx_in_support
  have h_test_zero : nirenbergTestFunction
      (d := Module.finrank ℝ E) k h η D.uChart = 0 := by
    rw [hη_zero]
    funext x
    change DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k (-h)
        (fun y : EuclN => (0 : ℝ) ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart y) x = 0
    have h_inner :
        (fun y : EuclN => (0 : ℝ) ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart y) = 0 := by
      funext y
      simp
    rw [h_inner, DifferentialGeometry.Analysis.Sobolev.diffQuot_zero]
    rfl
  unfold chartBilinearLHS chartBilinearRHS
  unfold principalTermChartBilinear cross1TermChartBilinear
    cross2TermChartBilinear cross3TermChartBilinear
    cTermChartBilinear fTermChartBilinear
  rw [hK_0_empty]
  simp only [Measure.restrict_empty, integral_zero_measure, Finset.sum_const,
    Finset.card_univ, smul_zero, zero_add]
  have h_cthick_empty : Metric.cthickening |h| (∅ : Set EuclN) = ∅ :=
    Metric.cthickening_empty |h|
  rw [h_cthick_empty]
  simp [Measure.restrict_empty, integral_zero_measure]


omit [NeZero (Module.finrank ℝ E)] in
theorem chart_bilinear_substitution_identity_of_nonzero_nonempty
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN}
    {η : EuclN → ℝ}
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E)) {h : ℝ}
    (h_substitution_identity_holds :
      h ≠ 0 → K_0 ≠ ∅ →
      chartBilinearLHS (I := I) (M := M) D K_0 η k h =
      chartBilinearRHS (I := I) (M := M) D K_0 η k h) :
    chartBilinearLHS (I := I) (M := M) D K_0 η k h =
    chartBilinearRHS (I := I) (M := M) D K_0 η k h := by
  classical
  by_cases hh : h = 0
  · rw [hh]
    exact chartBilinear_substitution_identity_zero_h (I := I) (M := M)
      D K_0 η k
  · by_cases hK_0_empty : K_0 = ∅
    · exact chartBilinear_substitution_identity_K_0_empty (I := I) (M := M)
        D hK_0_empty η hη_support_in_K_0 k h
    · exact h_substitution_identity_holds hh hK_0_empty



end SubstitutionChartBilinearTrivialCases
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/SubstitutionIdentity/ChartBilinearTrivialCases.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/ChartBilinearDischarge/SubstitutionGradTendsto.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal Pointwise

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace SubstitutionDischargeGradTendsto

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.NirenbergTranslatedCutoffDiffQuot
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma fderiv_nirenbergTestFunction_apply
    {η u : EuclN → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (k j : Fin (Module.finrank ℝ E)) {h : ℝ} (hh : h ≠ 0) (x : EuclN) :
    (fderiv ℝ (nirenbergTestFunction (d := Module.finrank ℝ E) k h η u) x)
        (EuclideanSpace.single j 1) =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h)
        (fun y : EuclN =>
          2 * η y * ((fderiv ℝ η y) (EuclideanSpace.single j 1)) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h u y +
          (η y)^2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h
              (fun z : EuclN =>
                (fderiv ℝ u z) (EuclideanSpace.single j 1)) y) x := by
  exact NirenbergTestFunction.fderiv_nirenbergTestFunction_apply
    (d := Module.finrank ℝ E) hη hu k j hh x

omit [NeZero (Module.finrank ℝ E)] in
private lemma diffQuot_chi_sub_one_uChart_vanishes
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {χ : EuclN → ℝ}
    {η : EuclN → ℝ}
    (k j : Fin (Module.finrank ℝ E))
    (h : ℝ)
    {K_0 : Set EuclN}
    (hχ_one : ∀ x ∈ Metric.cthickening |h| K_0, χ x = 1)
    (hη_support_in_K_0 : tsupport η ⊆ K_0) :
    (fun z =>
      2 * η z * ((fderiv ℝ η z) (EuclideanSpace.single j 1)) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y => (χ y - 1) * D.uChart y) z) =
    fun _ => (0 : ℝ) := by
  funext z
  by_cases hη_factor : 2 * η z * ((fderiv ℝ η z) (EuclideanSpace.single j 1)) = 0
  · rw [hη_factor, zero_mul]
  have hη_z_ne : η z ≠ 0 := by
    intro hz
    apply hη_factor
    rw [hz]; ring
  have hz_in_support : z ∈ tsupport η := subset_tsupport η hη_z_ne
  have hz_in_K0 : z ∈ K_0 := hη_support_in_K_0 hz_in_support
  have hz_in_cthick : z ∈ Metric.cthickening |h| K_0 :=
    Metric.self_subset_cthickening _ hz_in_K0
  have hz_shift_in_cthick : z + h • EuclideanSpace.single k 1 ∈
      Metric.cthickening |h| K_0 := by
    refine Metric.mem_cthickening_of_dist_le _ z |h| K_0 hz_in_K0 ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    simp [Real.norm_eq_abs]
  have hχz : χ z = 1 := hχ_one z hz_in_cthick
  have hχz_shift : χ (z + h • EuclideanSpace.single k 1) = 1 :=
    hχ_one _ hz_shift_in_cthick
  by_cases hh : h = 0
  · subst hh
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_zero_h]
    exact mul_zero _
  · rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
      (d := Module.finrank ℝ E) k hh _ z]
    have h1 : (χ z - 1) * D.uChart z = 0 := by rw [hχz]; ring
    have h2 : (χ (z + h • EuclideanSpace.single k 1) - 1) *
        D.uChart (z + h • EuclideanSpace.single k 1) = 0 := by
      rw [hχz_shift]; ring
    change 2 * η z * ((fderiv ℝ η z) (EuclideanSpace.single j 1)) *
        (((χ (z + h • EuclideanSpace.single k 1) - 1) *
          D.uChart (z + h • EuclideanSpace.single k 1) -
          (χ z - 1) * D.uChart z) / h) = 0
    rw [h1, h2, sub_zero, zero_div, mul_zero]

omit [NeZero (Module.finrank ℝ E)] in
private lemma diffQuot_dx_chi_uChart_vanishes
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {χ : EuclN → ℝ}
    {η : EuclN → ℝ}
    (k j : Fin (Module.finrank ℝ E))
    (h : ℝ)
    {K_0 : Set EuclN}
    (hχ_one : ∀ x ∈ Metric.cthickening |h| K_0, χ x = 1)
    (hχ_dx_zero : ∀ x ∈ Metric.cthickening |h| K_0, ∀ i,
      (fderiv ℝ χ x) (EuclideanSpace.single i 1) = 0)
    (hη_support_in_K_0 : tsupport η ⊆ K_0) :
    (fun z =>
      (η z)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y =>
            (fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
            (χ y - 1) * D.weakPartial j y) z) =
    fun _ => (0 : ℝ) := by
  funext z
  by_cases hη_sq_zero : (η z)^2 = 0
  · rw [hη_sq_zero, zero_mul]
  have hη_z_ne : η z ≠ 0 := by
    intro hz
    apply hη_sq_zero
    rw [hz]; ring
  have hz_in_support : z ∈ tsupport η := subset_tsupport η hη_z_ne
  have hz_in_K0 : z ∈ K_0 := hη_support_in_K_0 hz_in_support
  have hz_in_cthick : z ∈ Metric.cthickening |h| K_0 :=
    Metric.self_subset_cthickening _ hz_in_K0
  have hz_shift_in_cthick : z + h • EuclideanSpace.single k 1 ∈
      Metric.cthickening |h| K_0 := by
    refine Metric.mem_cthickening_of_dist_le _ z |h| K_0 hz_in_K0 ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    simp [Real.norm_eq_abs]
  have hχz : χ z = 1 := hχ_one z hz_in_cthick
  have hχz_shift : χ (z + h • EuclideanSpace.single k 1) = 1 :=
    hχ_one _ hz_shift_in_cthick
  have hdχz : (fderiv ℝ χ z) (EuclideanSpace.single j 1) = 0 :=
    hχ_dx_zero z hz_in_cthick j
  have hdχz_shift :
      (fderiv ℝ χ (z + h • EuclideanSpace.single k 1))
        (EuclideanSpace.single j 1) = 0 :=
    hχ_dx_zero _ hz_shift_in_cthick j
  by_cases hh : h = 0
  · subst hh
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_zero_h]
    exact mul_zero _
  · rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
      (d := Module.finrank ℝ E) k hh _ z]
    have h1 :
        (fderiv ℝ χ z) (EuclideanSpace.single j 1) * D.uChart z +
          (χ z - 1) * D.weakPartial j z = 0 := by
      rw [hdχz, hχz]; ring
    have h2 :
        (fderiv ℝ χ (z + h • EuclideanSpace.single k 1))
            (EuclideanSpace.single j 1) *
          D.uChart (z + h • EuclideanSpace.single k 1) +
          (χ (z + h • EuclideanSpace.single k 1) - 1) *
            D.weakPartial j (z + h • EuclideanSpace.single k 1) = 0 := by
      rw [hdχz_shift, hχz_shift]; ring
    change (η z)^2 *
        ((((fderiv ℝ χ (z + h • EuclideanSpace.single k 1))
              (EuclideanSpace.single j 1) *
            D.uChart (z + h • EuclideanSpace.single k 1) +
            (χ (z + h • EuclideanSpace.single k 1) - 1) *
              D.weakPartial j (z + h • EuclideanSpace.single k 1)) -
          ((fderiv ℝ χ z) (EuclideanSpace.single j 1) * D.uChart z +
            (χ z - 1) * D.weakPartial j z)) / h) = 0
    rw [h1, h2, sub_zero, zero_div, mul_zero]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma eLpNorm_translate_eq_local
    (k : Fin (Module.finrank ℝ E)) (h : ℝ) (F : EuclN → ℝ) :
    eLpNorm (DifferentialGeometry.Analysis.Sobolev.translate
      (d := Module.finrank ℝ E) k h F) 2 (volume : Measure EuclN) =
      eLpNorm F 2 (volume : Measure EuclN) := by
  set τ : EuclN ≃ₜ EuclN :=
    Homeomorph.addRight (h • EuclideanSpace.single k 1) with hτ_def
  have hMP : MeasurePreserving τ volume volume := by
    rw [show (τ : EuclN → EuclN) = fun x => x + h • EuclideanSpace.single k 1
      from rfl]
    exact measurePreserving_add_right volume _
  have hτ_emb : MeasurableEmbedding τ := τ.measurableEmbedding
  have h_eq :
      DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h F = F ∘ (τ : EuclN → EuclN) := rfl
  rw [h_eq]
  rw [show eLpNorm F 2 (volume : Measure EuclN) =
      eLpNorm F 2 (Measure.map τ volume) from by rw [hMP.map_eq]]
  exact (hτ_emb.eLpNorm_map_measure (g := F) (p := 2)).symm

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma eLpNorm_diffQuot_le_local
    (k : Fin (Module.finrank ℝ E)) {h : ℝ} (hh : h ≠ 0) {F : EuclN → ℝ} :
    eLpNorm (DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h F) 2 (volume : Measure EuclN) ≤
      (2 / ENNReal.ofReal |h|) * eLpNorm F 2 (volume : Measure EuclN) := by
  have h_dq_eq : DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h F =
      fun x => h⁻¹ * (DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h F x - F x) := by
    funext x
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
      (d := Module.finrank ℝ E) k hh F x]
    change (F (x + h • EuclideanSpace.single k 1) - F x) / h =
      h⁻¹ * (F (x + h • EuclideanSpace.single k 1) - F x)
    field_simp
  rw [h_dq_eq]
  have h_eq_pi : (fun x => h⁻¹ * (DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h F x - F x)) =
      h⁻¹ • (DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h F - F) := by
    funext x
    simp [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [h_eq_pi]
  rw [eLpNorm_const_smul h⁻¹]
  have h_minkowski :
      eLpNorm (DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h F - F) 2 (volume : Measure EuclN) ≤
        eLpNorm (DifferentialGeometry.Analysis.Sobolev.translate
          (d := Module.finrank ℝ E) k h F) 2 (volume : Measure EuclN) +
          eLpNorm F 2 (volume : Measure EuclN) :=
    eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [eLpNorm_translate_eq_local k h F] at h_minkowski
  have h_step : eLpNorm (DifferentialGeometry.Analysis.Sobolev.translate
      (d := Module.finrank ℝ E) k h F - F) 2 (volume : Measure EuclN) ≤
      2 * eLpNorm F 2 (volume : Measure EuclN) := by
    rw [two_mul]; exact h_minkowski
  have h_inv_abs : |h⁻¹| = |h|⁻¹ := abs_inv _
  have habs_h_pos : 0 < |h| := abs_pos.mpr hh
  have h_ofReal_inv :
      ENNReal.ofReal |h⁻¹| = (ENNReal.ofReal |h|)⁻¹ := by
    rw [h_inv_abs]
    exact ENNReal.ofReal_inv_of_pos habs_h_pos
  have h_enorm_abs : (‖(h⁻¹ : ℝ)‖ₑ : ℝ≥0∞) = ENNReal.ofReal |h⁻¹| := by
    rw [Real.enorm_eq_ofReal_abs]
  rw [h_enorm_abs, h_ofReal_inv]
  calc (ENNReal.ofReal |h|)⁻¹ *
        eLpNorm (DifferentialGeometry.Analysis.Sobolev.translate
          (d := Module.finrank ℝ E) k h F - F) 2 (volume : Measure EuclN)
      ≤ (ENNReal.ofReal |h|)⁻¹ *
          (2 * eLpNorm F 2 (volume : Measure EuclN)) := by gcongr
    _ = 2 / ENNReal.ofReal |h| * eLpNorm F 2 (volume : Measure EuclN) := by
        rw [← mul_assoc]
        congr 1
        rw [ENNReal.div_eq_inv_mul]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma eLpNorm_mul_bounded
    (M : ℝ) (hM_nn : 0 ≤ M) {f g : EuclN → ℝ}
    (hf_bound : ∀ x, |f x| ≤ M)
    (hfg : AEStronglyMeasurable (fun x => f x * g x) (volume : Measure EuclN)) :
    eLpNorm (fun x => f x * g x) 2 (volume : Measure EuclN) ≤
      ENNReal.ofReal M * eLpNorm g 2 (volume : Measure EuclN) := by
  calc
    _ ≤ eLpNorm (M • g) 2 (volume : Measure EuclN) := by
      apply eLpNorm_mono hfg
      intro x
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg hM_nn]
      exact mul_le_mul_of_nonneg_right (hf_bound x) (abs_nonneg _)
    _ = _ := by
      rw [eLpNorm_const_smul, Real.enorm_of_nonneg hM_nn]

omit [NeZero (Module.finrank ℝ E)] in
theorem nirenbergTestFunction_seq_grad_tendsto_eLpNorm
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {χ : EuclN → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_cs : HasCompactSupport χ)
    (hχ_support_in : tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {h : ℝ}
    (hχ_one : ∀ x ∈ Metric.cthickening |h| K_0, χ x = 1)
    (hχ_dx_zero : ∀ x ∈ Metric.cthickening |h| K_0, ∀ i,
      (fderiv ℝ χ x) (EuclideanSpace.single i 1) = 0)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E))
    (hh : h ≠ 0)
    {uSeq : ℕ → EuclN → ℝ}
    (hu_seq_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (uSeq n))
    (hu_seq_cs : ∀ n, HasCompactSupport (uSeq n))
    (hu_seq_l2 : Tendsto (fun n =>
      eLpNorm (fun x => uSeq n x - χ x * D.uChart x) 2
        (volume : Measure EuclN)) atTop (𝓝 0))
    (hu_seq_grad_l2 : ∀ i,
      Tendsto (fun n => eLpNorm
        (fun x => (fderiv ℝ (uSeq n) x) (EuclideanSpace.single i 1) -
          ((fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
           χ x * D.weakPartial i x)) 2 (volume : Measure EuclN))
        atTop (𝓝 0))
    (j : Fin (Module.finrank ℝ E)) :
    Tendsto (fun n => eLpNorm
      (fun y =>
        (fderiv ℝ (nirenbergTestFunction (d := Module.finrank ℝ E)
          k h η (uSeq n)) y) (EuclideanSpace.single j 1) -
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h)
          (fun z =>
            (η z)^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
            2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart z) y) 2
      ((volume : Measure EuclN).restrict
        (Metric.cthickening |h| K_0))) atTop (𝓝 0) := by
  classical
  let _ := hu_seq_cs
  let _ := hK_0_compact
  set F_n : ℕ → EuclN → ℝ := fun n z =>
    2 * η z * ((fderiv ℝ η z) (EuclideanSpace.single j 1)) *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (uSeq n) z +
    (η z)^2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun z' => (fderiv ℝ (uSeq n) z') (EuclideanSpace.single j 1)) z
    with hF_n_def
  have h_fderiv_expansion : ∀ n y,
      (fderiv ℝ (nirenbergTestFunction (d := Module.finrank ℝ E)
        k h η (uSeq n)) y) (EuclideanSpace.single j 1) =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h) (F_n n) y := by
    intro n y
    exact fderiv_nirenbergTestFunction_apply (j := j) hη (hu_seq_smooth n)
      k hh y
  set B : EuclN → ℝ := fun z =>
    (η z)^2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
    2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart z
    with hB_def
  have h_diff_eq : ∀ n y,
      ((fderiv ℝ (nirenbergTestFunction (d := Module.finrank ℝ E)
        k h η (uSeq n)) y) (EuclideanSpace.single j 1) -
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h) B y) =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h) (F_n n - B) y := by
    intro n y
    rw [h_fderiv_expansion n y]
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_sub
      (d := Module.finrank ℝ E) k (-h)]
    rfl
  set TERM_A_n : ℕ → EuclN → ℝ := fun n z =>
    2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun y => uSeq n y - χ y * D.uChart y) z
    with hTerm_A_def
  set TERM_B_n : ℕ → EuclN → ℝ := fun n z =>
    (η z)^2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun y =>
          (fderiv ℝ (uSeq n) y) (EuclideanSpace.single j 1) -
            ((fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
              χ y * D.weakPartial j y)) z
    with hTerm_B_def
  have h_F_minus_B_eq : ∀ n,
      F_n n - B = TERM_A_n n + TERM_B_n n := by
    intro n
    funext z
    have hTerm_C_eq :=
      diffQuot_chi_sub_one_uChart_vanishes (I := I) (M := M) D
        (k := k) (j := j) (h := h)
        (K_0 := K_0) (η := η) (χ := χ) hχ_one hη_support_in_K_0
    have hTerm_D_eq :=
      diffQuot_dx_chi_uChart_vanishes (I := I) (M := M) D
        (k := k) (j := j) (h := h)
        (K_0 := K_0) (η := η) (χ := χ) hχ_one hχ_dx_zero hη_support_in_K_0
    have hTerm_C_z := congrFun hTerm_C_eq z
    have hTerm_D_z := congrFun hTerm_D_eq z
    have hsub_uchart :
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y => uSeq n y - χ y * D.uChart y) z =
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (uSeq n) z -
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y => χ y * D.uChart y) z := by
      have h_eq : (fun y => uSeq n y - χ y * D.uChart y) =
        (uSeq n) - (fun y => χ y * D.uChart y) := by
        funext y; rfl
      rw [h_eq, DifferentialGeometry.Analysis.Sobolev.diffQuot_sub]
      rfl
    have hsub_grad :
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y =>
            (fderiv ℝ (uSeq n) y) (EuclideanSpace.single j 1) -
              ((fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
                χ y * D.weakPartial j y)) z =
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun z' => (fderiv ℝ (uSeq n) z') (EuclideanSpace.single j 1)) z -
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y =>
            (fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
              χ y * D.weakPartial j y) z := by
      have h_eq : (fun y =>
          (fderiv ℝ (uSeq n) y) (EuclideanSpace.single j 1) -
            ((fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
              χ y * D.weakPartial j y)) =
          (fun z' => (fderiv ℝ (uSeq n) z') (EuclideanSpace.single j 1)) -
          (fun y =>
            (fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
              χ y * D.weakPartial j y) := by
        funext y; rfl
      rw [h_eq, DifferentialGeometry.Analysis.Sobolev.diffQuot_sub]
      rfl
    have hsub_chi_uchart :
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y => (χ y - 1) * D.uChart y) z =
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y => χ y * D.uChart y) z -
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h D.uChart z := by
      have h_eq : (fun y => (χ y - 1) * D.uChart y) =
          (fun y => χ y * D.uChart y) - D.uChart := by
        funext y
        change (χ y - 1) * D.uChart y =
          (fun y => χ y * D.uChart y) y - D.uChart y
        ring
      rw [h_eq, DifferentialGeometry.Analysis.Sobolev.diffQuot_sub]
      rfl
    have hsub_g_weak :
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y =>
            (fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
              (χ y - 1) * D.weakPartial j y) z =
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y =>
            (fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
              χ y * D.weakPartial j y) z -
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial j) z := by
      have h_eq : (fun y =>
          (fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
            (χ y - 1) * D.weakPartial j y) =
          (fun y =>
            (fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
              χ y * D.weakPartial j y) - D.weakPartial j := by
        funext y
        change (fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
            (χ y - 1) * D.weakPartial j y =
          ((fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
            χ y * D.weakPartial j y) - D.weakPartial j y
        ring
      rw [h_eq, DifferentialGeometry.Analysis.Sobolev.diffQuot_sub]
      rfl
    set α_z : ℝ := 2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1)
    set β_z : ℝ := (η z)^2
    set Du : ℝ := DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (uSeq n) z
    set Dχu : ℝ := DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun y => χ y * D.uChart y) z
    set Du0 : ℝ := DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart z
    set DDu : ℝ := DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun z' => (fderiv ℝ (uSeq n) z') (EuclideanSpace.single j 1)) z
    set Dg : ℝ := DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun y =>
          (fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
            χ y * D.weakPartial j y) z
    set Dwp : ℝ := DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial j) z
    have hDsub_uchart : DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun y => uSeq n y - χ y * D.uChart y) z = Du - Dχu := hsub_uchart
    have hDsub_grad : DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun y =>
          (fderiv ℝ (uSeq n) y) (EuclideanSpace.single j 1) -
            ((fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
              χ y * D.weakPartial j y)) z = DDu - Dg := hsub_grad
    have hDsub_chi : DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun y => (χ y - 1) * D.uChart y) z = Dχu - Du0 := hsub_chi_uchart
    have hDsub_gw : DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun y =>
          (fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
            (χ y - 1) * D.weakPartial j y) z = Dg - Dwp := hsub_g_weak
    have hC_simplified : α_z * (Dχu - Du0) = 0 := by
      have := hTerm_C_z
      rw [hDsub_chi] at this
      exact this
    have hD_simplified : β_z * (Dg - Dwp) = 0 := by
      have := hTerm_D_z
      rw [hDsub_gw] at this
      exact this
    change F_n n z - B z = TERM_A_n n z + TERM_B_n n z
    change (2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (uSeq n) z +
          (η z)^2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h
              (fun z' => (fderiv ℝ (uSeq n) z') (EuclideanSpace.single j 1)) z) -
        ((η z)^2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
          2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h D.uChart z) =
      2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y => uSeq n y - χ y * D.uChart y) z +
      (η z)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y =>
            (fderiv ℝ (uSeq n) y) (EuclideanSpace.single j 1) -
              ((fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
                χ y * D.weakPartial j y)) z
    rw [hDsub_uchart, hDsub_grad]
    linarith
  have hη_cont : Continuous η := hη.continuous
  have hη_partial_cont : Continuous
      (fun y : EuclN => (fderiv ℝ η y) (EuclideanSpace.single j 1)) :=
    (hη.continuous_fderiv (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply
      continuous_const
  obtain ⟨M_η, hM_η_nn, hM_η_bd⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |η x| ≤ M := by
    by_cases hSupport_empty : (tsupport η).Nonempty
    · obtain ⟨xMax, _hxMax_in, hxMax_max⟩ :=
        hη_support.exists_isMaxOn hSupport_empty hη_cont.abs.continuousOn
      refine ⟨|η xMax|, abs_nonneg _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport η
      · exact hxMax_max hx
      · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hηx, abs_zero]; exact abs_nonneg _
    · refine ⟨0, le_refl _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport η
      · exact absurd ⟨x, hx⟩ hSupport_empty
      · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hηx, abs_zero]
  have h_partial_η_support : HasCompactSupport
      (fun y : EuclN => (fderiv ℝ η y) (EuclideanSpace.single j 1)) :=
    hη_support.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
  obtain ⟨M_dη, hM_dη_nn, hM_dη_bd⟩ : ∃ M : ℝ, 0 ≤ M ∧
      ∀ x, |(fderiv ℝ η x) (EuclideanSpace.single j 1)| ≤ M := by
    by_cases hSupport_empty :
        (tsupport (fun y : EuclN => (fderiv ℝ η y) (EuclideanSpace.single j 1))).Nonempty
    · obtain ⟨xMax, _hxMax_in, hxMax_max⟩ :=
        h_partial_η_support.exists_isMaxOn hSupport_empty
          (hη_partial_cont.abs.continuousOn)
      refine ⟨|(fderiv ℝ η xMax) (EuclideanSpace.single j 1)|,
        abs_nonneg _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport
          (fun y : EuclN => (fderiv ℝ η y) (EuclideanSpace.single j 1))
      · exact hxMax_max hx
      · have hdηx :
            (fun y : EuclN => (fderiv ℝ η y) (EuclideanSpace.single j 1)) x = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun y : EuclN => (fderiv ℝ η y) (EuclideanSpace.single j 1)) hx
        rw [show (fderiv ℝ η x) (EuclideanSpace.single j 1) = 0 from hdηx,
          abs_zero]
        exact abs_nonneg _
    · refine ⟨0, le_refl _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport
          (fun y : EuclN => (fderiv ℝ η y) (EuclideanSpace.single j 1))
      · exact absurd ⟨x, hx⟩ hSupport_empty
      · have hdηx :
            (fun y : EuclN => (fderiv ℝ η y) (EuclideanSpace.single j 1)) x = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun y : EuclN => (fderiv ℝ η y) (EuclideanSpace.single j 1)) hx
        rw [show (fderiv ℝ η x) (EuclideanSpace.single j 1) = 0 from hdηx,
          abs_zero]
  have hM_2ηdη_nn : 0 ≤ 2 * M_η * M_dη := by positivity
  have hM_2ηdη_bd : ∀ x, |2 * η x * (fderiv ℝ η x) (EuclideanSpace.single j 1)|
      ≤ 2 * M_η * M_dη := by
    intro x
    rw [show 2 * η x * (fderiv ℝ η x) (EuclideanSpace.single j 1) =
      2 * (η x * (fderiv ℝ η x) (EuclideanSpace.single j 1)) from by ring]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [show 2 * M_η * M_dη = 2 * (M_η * M_dη) from by ring]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    rw [abs_mul]
    exact mul_le_mul (hM_η_bd x) (hM_dη_bd x) (abs_nonneg _) hM_η_nn
  have hM_η_sq_nn : 0 ≤ M_η^2 := sq_nonneg _
  have hM_η_sq_bd : ∀ x, |(η x)^2| ≤ M_η^2 := by
    intro x
    rw [show (η x)^2 = |η x|^2 from by rw [sq_abs], abs_pow]
    have h_abs_abs : |(|η x|)| = |η x| := abs_of_nonneg (abs_nonneg _)
    rw [h_abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM_η_bd x) 2
  have h_χu_lp : MemLp (fun x => χ x * D.uChart x) 2
      (volume : Measure EuclN) :=
    SubstitutionDischargeSmoothApprox.cutoff_uChart_memLp_two_univ
      (I := I) (M := M) D hχ hχ_cs hχ_support_in
  have h_g_χu_lp : ∀ i,
      MemLp (fun x =>
        (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
        χ x * D.weakPartial i x) 2 (volume : Measure EuclN) := fun i =>
    SubstitutionDischargeSmoothApprox.cutoff_uChart_partial_memLp_two_univ
      (I := I) (M := M) D hχ hχ_cs hχ_support_in i
  have h_diff_uchart_aesm : ∀ n,
      AEStronglyMeasurable
        (fun y => uSeq n y - χ y * D.uChart y)
        (volume : Measure EuclN) := by
    intro n
    have h_useq_aesm : AEStronglyMeasurable (uSeq n)
        (volume : Measure EuclN) :=
      (hu_seq_smooth n).continuous.aestronglyMeasurable
    have h_χu_aesm : AEStronglyMeasurable
        (fun x => χ x * D.uChart x) (volume : Measure EuclN) :=
      h_χu_lp.aestronglyMeasurable
    exact h_useq_aesm.sub h_χu_aesm
  have h_diff_grad_aesm : ∀ n,
      AEStronglyMeasurable
        (fun y =>
          (fderiv ℝ (uSeq n) y) (EuclideanSpace.single j 1) -
            ((fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
              χ y * D.weakPartial j y))
        (volume : Measure EuclN) := by
    intro n
    have h_partial_useq_cont : Continuous
        (fun y : EuclN => (fderiv ℝ (uSeq n) y) (EuclideanSpace.single j 1)) :=
      ((hu_seq_smooth n).continuous_fderiv
        (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const
    exact h_partial_useq_cont.aestronglyMeasurable.sub
      (h_g_χu_lp j).aestronglyMeasurable
  have h_A_aesm : ∀ n,
      AEStronglyMeasurable (TERM_A_n n) (volume : Measure EuclN) := by
    intro n
    rw [hTerm_A_def]
    have h_2ηdη_cont : Continuous
        (fun z : EuclN =>
          2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1)) :=
      (continuous_const.mul hη_cont).mul hη_partial_cont
    have h_dq_aesm := DifferentialGeometry.Analysis.Sobolev.aestronglyMeasurable_diffQuot
      (d := Module.finrank ℝ E) k h (h_diff_uchart_aesm n)
    exact h_2ηdη_cont.aestronglyMeasurable.mul h_dq_aesm
  have h_B_aesm : ∀ n,
      AEStronglyMeasurable (TERM_B_n n) (volume : Measure EuclN) := by
    intro n
    rw [hTerm_B_def]
    have h_η_sq_cont : Continuous (fun z : EuclN => (η z)^2) := hη_cont.pow 2
    have h_dq_aesm :=
      DifferentialGeometry.Analysis.Sobolev.aestronglyMeasurable_diffQuot
        (d := Module.finrank ℝ E) k h (h_diff_grad_aesm n)
    exact h_η_sq_cont.aestronglyMeasurable.mul h_dq_aesm
  have h_A_bound : ∀ n,
      eLpNorm (TERM_A_n n) 2 (volume : Measure EuclN) ≤
        ENNReal.ofReal (2 * M_η * M_dη) *
          ((2 / ENNReal.ofReal |h|) *
            eLpNorm (fun y => uSeq n y - χ y * D.uChart y) 2
              (volume : Measure EuclN)) := by
    intro n
    rw [hTerm_A_def]
    have h_step1 :
        eLpNorm (fun z =>
          2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h
            (fun y => uSeq n y - χ y * D.uChart y) z) 2
            (volume : Measure EuclN) ≤
        ENNReal.ofReal (2 * M_η * M_dη) *
          eLpNorm (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h
            (fun y => uSeq n y - χ y * D.uChart y)) 2
            (volume : Measure EuclN) :=
      eLpNorm_mul_bounded (2 * M_η * M_dη) hM_2ηdη_nn hM_2ηdη_bd (h_A_aesm n)
    have h_step2 :
        eLpNorm (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y => uSeq n y - χ y * D.uChart y)) 2
          (volume : Measure EuclN) ≤
        (2 / ENNReal.ofReal |h|) *
          eLpNorm (fun y => uSeq n y - χ y * D.uChart y) 2
            (volume : Measure EuclN) :=
      eLpNorm_diffQuot_le_local k hh
    calc eLpNorm (fun z =>
        2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y => uSeq n y - χ y * D.uChart y) z) 2
            (volume : Measure EuclN)
        ≤ ENNReal.ofReal (2 * M_η * M_dη) *
          eLpNorm (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h
            (fun y => uSeq n y - χ y * D.uChart y)) 2
            (volume : Measure EuclN) := h_step1
      _ ≤ ENNReal.ofReal (2 * M_η * M_dη) *
            ((2 / ENNReal.ofReal |h|) *
              eLpNorm (fun y => uSeq n y - χ y * D.uChart y) 2
                (volume : Measure EuclN)) := by gcongr
  have h_B_bound : ∀ n,
      eLpNorm (TERM_B_n n) 2 (volume : Measure EuclN) ≤
        ENNReal.ofReal (M_η^2) *
          ((2 / ENNReal.ofReal |h|) *
            eLpNorm (fun y =>
              (fderiv ℝ (uSeq n) y) (EuclideanSpace.single j 1) -
                ((fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
                  χ y * D.weakPartial j y)) 2
              (volume : Measure EuclN)) := by
    intro n
    rw [hTerm_B_def]
    have h_step1 :
        eLpNorm (fun z =>
          (η z)^2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h
              (fun y =>
                (fderiv ℝ (uSeq n) y) (EuclideanSpace.single j 1) -
                  ((fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
                    χ y * D.weakPartial j y)) z) 2 (volume : Measure EuclN) ≤
        ENNReal.ofReal (M_η^2) *
          eLpNorm (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h
            (fun y =>
              (fderiv ℝ (uSeq n) y) (EuclideanSpace.single j 1) -
                ((fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
                  χ y * D.weakPartial j y))) 2 (volume : Measure EuclN) :=
      eLpNorm_mul_bounded (M_η^2) hM_η_sq_nn hM_η_sq_bd (h_B_aesm n)
    have h_step2 :
        eLpNorm (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y =>
            (fderiv ℝ (uSeq n) y) (EuclideanSpace.single j 1) -
              ((fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
                χ y * D.weakPartial j y))) 2 (volume : Measure EuclN) ≤
        (2 / ENNReal.ofReal |h|) *
          eLpNorm (fun y =>
            (fderiv ℝ (uSeq n) y) (EuclideanSpace.single j 1) -
              ((fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
                χ y * D.weakPartial j y)) 2 (volume : Measure EuclN) :=
      eLpNorm_diffQuot_le_local k hh
    calc eLpNorm (fun z =>
        (η z)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h
            (fun y =>
              (fderiv ℝ (uSeq n) y) (EuclideanSpace.single j 1) -
                ((fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
                  χ y * D.weakPartial j y)) z) 2 (volume : Measure EuclN)
        ≤ ENNReal.ofReal (M_η^2) *
          eLpNorm (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h
            (fun y =>
              (fderiv ℝ (uSeq n) y) (EuclideanSpace.single j 1) -
                ((fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
                  χ y * D.weakPartial j y))) 2 (volume : Measure EuclN) :=
            h_step1
      _ ≤ ENNReal.ofReal (M_η^2) *
            ((2 / ENNReal.ofReal |h|) *
              eLpNorm (fun y =>
                (fderiv ℝ (uSeq n) y) (EuclideanSpace.single j 1) -
                  ((fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
                    χ y * D.weakPartial j y)) 2
                (volume : Measure EuclN)) := by gcongr
  have h_outer_bound : ∀ n,
      eLpNorm (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h) (F_n n - B)) 2
        (volume : Measure EuclN) ≤
      (2 / ENNReal.ofReal |h|) *
        eLpNorm (F_n n - B) 2 (volume : Measure EuclN) := by
    intro n
    have h_neg_h_ne : -h ≠ 0 := neg_ne_zero.mpr hh
    have habs_neg_h : |(-h)| = |h| := by rw [abs_neg]
    have := eLpNorm_diffQuot_le_local k h_neg_h_ne (F := F_n n - B)
    rw [habs_neg_h] at this
    exact this
  have h_FB_bound : ∀ n,
      eLpNorm (F_n n - B) 2 (volume : Measure EuclN) ≤
      eLpNorm (TERM_A_n n) 2 (volume : Measure EuclN) +
      eLpNorm (TERM_B_n n) 2 (volume : Measure EuclN) := by
    intro n
    rw [h_F_minus_B_eq n]
    exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have habs_h_pos : 0 < |h| := abs_pos.mpr hh
  have h_const_2η_ne_top : ENNReal.ofReal (2 * M_η * M_dη) *
      (2 / ENNReal.ofReal |h|) ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ ?_
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.div_ne_top ENNReal.ofNat_ne_top
        (ENNReal.ofReal_pos.mpr habs_h_pos).ne'
  have h_const_η_sq_ne_top : ENNReal.ofReal (M_η^2) *
      (2 / ENNReal.ofReal |h|) ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ ?_
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.div_ne_top ENNReal.ofNat_ne_top
        (ENNReal.ofReal_pos.mpr habs_h_pos).ne'
  have h_A_tendsto :
      Tendsto (fun n => eLpNorm (TERM_A_n n) 2 (volume : Measure EuclN))
        atTop (𝓝 0) := by
    have h_seq_tendsto :
        Tendsto (fun n =>
          ENNReal.ofReal (2 * M_η * M_dη) *
            ((2 / ENNReal.ofReal |h|) *
              eLpNorm (fun y => uSeq n y - χ y * D.uChart y) 2
                (volume : Measure EuclN))) atTop (𝓝 0) := by
      have h_eq_assoc : ∀ n,
          ENNReal.ofReal (2 * M_η * M_dη) *
            ((2 / ENNReal.ofReal |h|) *
              eLpNorm (fun y => uSeq n y - χ y * D.uChart y) 2
                (volume : Measure EuclN)) =
          (ENNReal.ofReal (2 * M_η * M_dη) * (2 / ENNReal.ofReal |h|)) *
            eLpNorm (fun y => uSeq n y - χ y * D.uChart y) 2
              (volume : Measure EuclN) := by
        intro n; ring
      simp only [h_eq_assoc]
      have h := ENNReal.Tendsto.const_mul (a :=
          ENNReal.ofReal (2 * M_η * M_dη) * (2 / ENNReal.ofReal |h|))
          hu_seq_l2 (Or.inr h_const_2η_ne_top)
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      h_seq_tendsto ?_ ?_
    · refine Filter.Eventually.of_forall (fun n => ?_)
      exact zero_le
    · refine Filter.Eventually.of_forall h_A_bound
  have h_B_tendsto :
      Tendsto (fun n => eLpNorm (TERM_B_n n) 2 (volume : Measure EuclN))
        atTop (𝓝 0) := by
    have h_seq_tendsto :
        Tendsto (fun n =>
          ENNReal.ofReal (M_η^2) *
            ((2 / ENNReal.ofReal |h|) *
              eLpNorm (fun y =>
                (fderiv ℝ (uSeq n) y) (EuclideanSpace.single j 1) -
                  ((fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
                    χ y * D.weakPartial j y)) 2 (volume : Measure EuclN))) atTop
          (𝓝 0) := by
      have h_eq_assoc : ∀ n,
          ENNReal.ofReal (M_η^2) *
            ((2 / ENNReal.ofReal |h|) *
              eLpNorm (fun y =>
                (fderiv ℝ (uSeq n) y) (EuclideanSpace.single j 1) -
                  ((fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
                    χ y * D.weakPartial j y)) 2 (volume : Measure EuclN)) =
          (ENNReal.ofReal (M_η^2) * (2 / ENNReal.ofReal |h|)) *
            eLpNorm (fun y =>
              (fderiv ℝ (uSeq n) y) (EuclideanSpace.single j 1) -
                ((fderiv ℝ χ y) (EuclideanSpace.single j 1) * D.uChart y +
                  χ y * D.weakPartial j y)) 2 (volume : Measure EuclN) := by
        intro n; ring
      simp only [h_eq_assoc]
      have h := ENNReal.Tendsto.const_mul (a :=
          ENNReal.ofReal (M_η^2) * (2 / ENNReal.ofReal |h|))
          (hu_seq_grad_l2 j) (Or.inr h_const_η_sq_ne_top)
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      h_seq_tendsto ?_ ?_
    · refine Filter.Eventually.of_forall (fun n => ?_)
      exact zero_le
    · refine Filter.Eventually.of_forall h_B_bound
  have h_AB_tendsto :
      Tendsto (fun n => eLpNorm (TERM_A_n n) 2 (volume : Measure EuclN) +
        eLpNorm (TERM_B_n n) 2 (volume : Measure EuclN)) atTop (𝓝 0) := by
    have := h_A_tendsto.add h_B_tendsto
    simpa using this
  have h_const_outer_ne_top : (2 / ENNReal.ofReal |h|) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.mpr habs_h_pos).ne'
  have h_FB_seq_tendsto :
      Tendsto (fun n => (2 / ENNReal.ofReal |h|) *
        (eLpNorm (TERM_A_n n) 2 (volume : Measure EuclN) +
          eLpNorm (TERM_B_n n) 2 (volume : Measure EuclN))) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := (2 / ENNReal.ofReal |h|))
      h_AB_tendsto (Or.inr h_const_outer_ne_top)
    simpa using h
  have h_outer_tendsto :
      Tendsto (fun n => eLpNorm (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h) (F_n n - B)) 2
        (volume : Measure EuclN)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      h_FB_seq_tendsto ?_ ?_
    · refine Filter.Eventually.of_forall (fun n => ?_)
      exact zero_le
    · refine Filter.Eventually.of_forall (fun n => ?_)
      calc eLpNorm (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k (-h) (F_n n - B)) 2
            (volume : Measure EuclN)
          ≤ (2 / ENNReal.ofReal |h|) *
              eLpNorm (F_n n - B) 2 (volume : Measure EuclN) :=
            h_outer_bound n
        _ ≤ (2 / ENNReal.ofReal |h|) *
              (eLpNorm (TERM_A_n n) 2 (volume : Measure EuclN) +
                eLpNorm (TERM_B_n n) 2 (volume : Measure EuclN)) := by
              gcongr
              exact h_FB_bound n
  have h_restrict_tendsto :
      Tendsto (fun n => eLpNorm (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h) (F_n n - B)) 2
        ((volume : Measure EuclN).restrict
          (Metric.cthickening |h| K_0))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      h_outer_tendsto ?_ ?_
    · refine Filter.Eventually.of_forall (fun n => ?_)
      exact zero_le
    · refine Filter.Eventually.of_forall (fun n => ?_)
      exact MeasureTheory.eLpNorm_mono_measure
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h) (F_n n - B))
        Measure.restrict_le_self
  have h_goal_eq : ∀ n,
      (fun y =>
        (fderiv ℝ (nirenbergTestFunction (d := Module.finrank ℝ E)
          k h η (uSeq n)) y) (EuclideanSpace.single j 1) -
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h)
          (fun z =>
            (η z)^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
            2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart z) y) =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h) (F_n n - B) := by
    intro n
    funext y
    exact h_diff_eq n y
  rw [show (fun n => eLpNorm
        (fun y =>
          (fderiv ℝ (nirenbergTestFunction (d := Module.finrank ℝ E)
            k h η (uSeq n)) y) (EuclideanSpace.single j 1) -
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k (-h)
            (fun z =>
              (η z)^2 *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
              2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h D.uChart z) y) 2
        ((volume : Measure EuclN).restrict
          (Metric.cthickening |h| K_0))) =
      (fun n => eLpNorm
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h) (F_n n - B)) 2
        ((volume : Measure EuclN).restrict
          (Metric.cthickening |h| K_0))) from by
    funext n
    congr 1
    exact h_goal_eq n]
  exact h_restrict_tendsto

end SubstitutionDischargeGradTendsto
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/ChartBilinearDischarge/SubstitutionGradTendsto.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/ChartBilinearDischarge/SubstitutionIBP.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal Pointwise

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace SubstitutionDischargeIBP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.NirenbergTranslatedCutoffDiffQuot
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeSmoothApprox
open DifferentialGeometry.Analysis.Sobolev.SubstitutionNonSmoothChartBilinear
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeIBPExpand

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma exists_bound_of_contDiff_compactSupport
    {η : EuclN → ℝ} (hη_cont : Continuous η) (hη_cs : HasCompactSupport η) :
    ∃ M_η : ℝ, 0 ≤ M_η ∧ ∀ x, |η x| ≤ M_η := by
  classical
  by_cases hSupport_empty : (tsupport η).Nonempty
  · obtain ⟨xMax, _hxMax_in, hxMax_max⟩ :=
      hη_cs.exists_isMaxOn hSupport_empty hη_cont.abs.continuousOn
    refine ⟨|η xMax|, abs_nonneg _, ?_⟩
    intro x
    by_cases hx : x ∈ tsupport η
    · exact hxMax_max hx
    · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hηx, abs_zero]; exact abs_nonneg _
  · refine ⟨0, le_refl _, ?_⟩
    intro x
    by_cases hx : x ∈ tsupport η
    · exact absurd ⟨x, hx⟩ hSupport_empty
    · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hηx, abs_zero]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma exists_bound_partial_eta
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_cs : HasCompactSupport η)
    (j : Fin (Module.finrank ℝ E)) :
    ∃ M_dη : ℝ, 0 ≤ M_dη ∧
      ∀ x, |(fderiv ℝ η x) (EuclideanSpace.single j 1)| ≤ M_dη := by
  classical
  have h_top_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by decide
  have h_partial_eta_cont : Continuous
      (fun z : EuclN => (fderiv ℝ η z) (EuclideanSpace.single j 1)) :=
    (hη.continuous_fderiv h_top_ne_zero).clm_apply continuous_const
  have h_partial_eta_cs : HasCompactSupport
      (fun z : EuclN => (fderiv ℝ η z) (EuclideanSpace.single j 1)) :=
    hη_cs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
  exact exists_bound_of_contDiff_compactSupport h_partial_eta_cont
    h_partial_eta_cs

omit [NeZero (Module.finrank ℝ E)] in
private lemma exists_bound_weightedInvGram
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E))
    {K : Set EuclN} (hK : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, |weightedInvGramOnEuclid (I := I) g α i j y| ≤ C :=
  weightedInvGramOnEuclid_bounded_on_compact (I := I) (M := M) g α i j hK hK_in

omit [NeZero (Module.finrank ℝ E)] in
private lemma F_ij_memLp_restrict
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {h : ℝ}
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α)
    (i : Fin (Module.finrank ℝ E)) (j : Fin (Module.finrank ℝ E)) :
    MemLp (fun y => weightedInvGramOnEuclid (I := I) g α i j y *
        D.weakPartial i y) 2
      ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)) := by
  classical
  have h_thick_compact : IsCompact (Metric.cthickening |h| K_0) :=
    cthickening_K_0_isCompact (E := E) hK_0_compact
  have h_thick_meas : MeasurableSet (Metric.cthickening |h| K_0) :=
    h_thick_compact.measurableSet
  obtain ⟨C, hC_nn, hC_bd⟩ :=
    exists_bound_weightedInvGram (I := I) (M := M) g α i j h_thick_compact h_thick
  have hwp_lp : MemLp (D.weakPartial i) 2
      ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)) :=
    D.weak_partial_locally_memLp i (Metric.cthickening |h| K_0) h_thick_compact
      h_thick
  have h_weight_cont : ContinuousOn (weightedInvGramOnEuclid (I := I) g α i j)
      (chartTargetEuclid (I := I) (M := M) α) :=
    (weightedInvGramOnEuclid_contDiffOn (I := I) g α i j).continuousOn
  have h_weight_cont_thick : ContinuousOn
      (weightedInvGramOnEuclid (I := I) g α i j)
      (Metric.cthickening |h| K_0) :=
    h_weight_cont.mono h_thick
  have h_weight_aesm : AEStronglyMeasurable
      (weightedInvGramOnEuclid (I := I) g α i j)
      ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)) :=
    h_weight_cont_thick.aestronglyMeasurable_of_isCompact h_thick_compact
      h_thick_meas
  have h_pt_bound : ∀ᵐ y
      ∂((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)),
      ‖weightedInvGramOnEuclid (I := I) g α i j y * D.weakPartial i y‖ ≤
        ‖C * D.weakPartial i y‖ := by
    rw [ae_restrict_iff' h_thick_meas]
    refine Filter.Eventually.of_forall ?_
    intro y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC_nn]
    exact mul_le_mul_of_nonneg_right (hC_bd y hy) (abs_nonneg _)
  have h_prod_aesm : AEStronglyMeasurable
      (fun y => weightedInvGramOnEuclid (I := I) g α i j y * D.weakPartial i y)
      ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)) :=
    h_weight_aesm.mul hwp_lp.aestronglyMeasurable
  exact MemLp.mono (hwp_lp.const_mul C) h_prod_aesm h_pt_bound

private noncomputable def F_ij_extended
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {h : ℝ} (K_0 : Set EuclN)
    (i j : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  (Metric.cthickening |h| K_0).indicator
    (fun y => weightedInvGramOnEuclid (I := I) g α i j y *
      D.weakPartial i y)

omit [NeZero (Module.finrank ℝ E)] in
private lemma F_ij_extended_memLp
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {h : ℝ}
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α)
    (i j : Fin (Module.finrank ℝ E)) :
    MemLp (F_ij_extended (I := I) (M := M) D (h := h) K_0 i j) 2
      (volume : Measure EuclN) := by
  classical
  unfold F_ij_extended
  have h_thick_compact : IsCompact (Metric.cthickening |h| K_0) :=
    cthickening_K_0_isCompact (E := E) hK_0_compact
  have h_thick_meas : MeasurableSet (Metric.cthickening |h| K_0) :=
    h_thick_compact.measurableSet
  exact (MeasureTheory.memLp_indicator_iff_restrict h_thick_meas.nullMeasurableSet).mpr
    (F_ij_memLp_restrict (I := I) (M := M) D hK_0_compact h_thick i j)

omit [NeZero (Module.finrank ℝ E)] in
private lemma u_chart_indicator_memLp
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {h : ℝ}
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α) :
    MemLp ((Metric.cthickening |h| K_0).indicator D.uChart) 2
      (volume : Measure EuclN) := by
  classical
  have h_thick_compact : IsCompact (Metric.cthickening |h| K_0) :=
    cthickening_K_0_isCompact (E := E) hK_0_compact
  have h_thick_meas : MeasurableSet (Metric.cthickening |h| K_0) :=
    h_thick_compact.measurableSet
  refine (MeasureTheory.memLp_indicator_iff_restrict h_thick_meas.nullMeasurableSet).mpr ?_
  exact memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
    D.u_chart_memLp_weighted h_thick_compact h_thick_meas h_thick

omit [NeZero (Module.finrank ℝ E)] in
private lemma weak_partial_indicator_memLp
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {h : ℝ}
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α)
    (j : Fin (Module.finrank ℝ E)) :
    MemLp ((Metric.cthickening |h| K_0).indicator (D.weakPartial j)) 2
      (volume : Measure EuclN) := by
  classical
  have h_thick_compact : IsCompact (Metric.cthickening |h| K_0) :=
    cthickening_K_0_isCompact (E := E) hK_0_compact
  have h_thick_meas : MeasurableSet (Metric.cthickening |h| K_0) :=
    h_thick_compact.measurableSet
  refine (MeasureTheory.memLp_indicator_iff_restrict h_thick_meas.nullMeasurableSet).mpr ?_
  exact D.weak_partial_locally_memLp j (Metric.cthickening |h| K_0)
    h_thick_compact h_thick

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma memLp_diffQuot_of_memLp
    {F : EuclN → ℝ} (hF_lp : MemLp F 2 (volume : Measure EuclN))
    (k : Fin (Module.finrank ℝ E)) {h : ℝ} (hh : h ≠ 0) :
    MemLp (DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h F) 2 (volume : Measure EuclN) := by
  classical
  rw [memLp_iff]
  have h_dq_eq : DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h F =
      h⁻¹ • (DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h F - F) := by
    funext x
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
      (d := Module.finrank ℝ E) k hh F x]
    show (F (x + h • EuclideanSpace.single k 1) - F x) / h =
      (h⁻¹ • (DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h F - F)) x
    simp [Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      DifferentialGeometry.Analysis.Sobolev.translate]
    field_simp
  rw [h_dq_eq]
  have hτF_lp : MemLp (DifferentialGeometry.Analysis.Sobolev.translate
      (d := Module.finrank ℝ E) k h F) 2 (volume : Measure EuclN) :=
    DifferentialGeometry.Analysis.Sobolev.memLp_translate
      (d := Module.finrank ℝ E) (p := 2) k h hF_lp
  have h_diff_lp : MemLp ((DifferentialGeometry.Analysis.Sobolev.translate
      (d := Module.finrank ℝ E) k h F) - F) 2 (volume : Measure EuclN) :=
    hτF_lp.sub hF_lp
  exact (h_diff_lp.const_smul h⁻¹).eLpNorm_lt_top

private noncomputable def testFactor
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (η : EuclN → ℝ) (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (j : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  fun z => (η z)^2 *
    DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
    2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart z

private noncomputable def testFactorExtended
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (η : EuclN → ℝ) (k : Fin (Module.finrank ℝ E)) (h : ℝ) (K_0 : Set EuclN)
    (j : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  fun z => (η z)^2 *
    DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h
      ((Metric.cthickening |h| K_0).indicator (D.weakPartial j)) z +
    2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator D.uChart) z

omit [NeZero (Module.finrank ℝ E)] in
private lemma testFactorExtended_memLp_two
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ} (hh : h ≠ 0)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α)
    (j : Fin (Module.finrank ℝ E)) :
    MemLp (testFactorExtended (I := I) (M := M) D η k h K_0 j) 2
      (volume : Measure EuclN) := by
  classical
  have hη_cont : Continuous η := hη.continuous
  obtain ⟨M_η, hM_η_nn, hM_η_bd⟩ :=
    exists_bound_of_contDiff_compactSupport hη_cont hη_support
  obtain ⟨M_dη, hM_dη_nn, hM_dη_bd⟩ :=
    exists_bound_partial_eta hη hη_support j
  have h_top_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by decide
  have h_partial_eta_cont : Continuous
      (fun z : EuclN => (fderiv ℝ η z) (EuclideanSpace.single j 1)) :=
    (hη.continuous_fderiv h_top_ne_zero).clm_apply continuous_const
  have hu_ext_lp := u_chart_indicator_memLp (I := I) (M := M) D
    hK_0_compact h_thick
  have hwp_ext_lp := weak_partial_indicator_memLp (I := I) (M := M) D
    hK_0_compact h_thick j
  have hdq_u_ext_lp : MemLp
      (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator D.uChart)) 2
      (volume : Measure EuclN) :=
    memLp_diffQuot_of_memLp hu_ext_lp k hh
  have hdq_wp_ext_lp : MemLp
      (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator (D.weakPartial j))) 2
      (volume : Measure EuclN) :=
    memLp_diffQuot_of_memLp hwp_ext_lp k hh
  unfold testFactorExtended
  have ht1'_pt_bd : ∀ z, ‖(η z)^2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator (D.weakPartial j)) z‖ ≤
      ‖M_η^2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator (D.weakPartial j)) z‖ := by
    intro z
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ M_η^2)]
    have h_eta_sq : |(η z)^2| ≤ M_η^2 := by
      have h_abs : |η z| ≤ M_η := hM_η_bd z
      have h_nn : 0 ≤ |η z| := abs_nonneg _
      have h_eq : |(η z)^2| = (η z)^2 := abs_of_nonneg (sq_nonneg _)
      rw [h_eq]
      calc (η z)^2 = (|η z|)^2 := (sq_abs _).symm
        _ ≤ M_η^2 := by
          exact pow_le_pow_left₀ h_nn h_abs 2
    exact mul_le_mul_of_nonneg_right h_eta_sq (abs_nonneg _)
  have ht1'_aesm : AEStronglyMeasurable (fun z => (η z)^2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator (D.weakPartial j)) z)
      (volume : Measure EuclN) :=
    (hη_cont.pow 2).aestronglyMeasurable.mul hdq_wp_ext_lp.aestronglyMeasurable
  have ht1'_lp : MemLp (fun z => (η z)^2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator (D.weakPartial j)) z) 2
      (volume : Measure EuclN) :=
    MemLp.mono (hdq_wp_ext_lp.const_mul (M_η^2)) ht1'_aesm
      (Filter.Eventually.of_forall ht1'_pt_bd)
  have ht2'_pt_bd : ∀ z, ‖2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator D.uChart) z‖ ≤
      ‖(2 * M_η * M_dη) *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator D.uChart) z‖ := by
    intro z
    have h_step : |2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1)| ≤
        2 * M_η * M_dη := by
      have h_factor : |2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1)| =
          2 * |η z| * |(fderiv ℝ η z) (EuclideanSpace.single j 1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      rw [h_factor]
      have h1 : 2 * |η z| ≤ 2 * M_η := by
        have : |η z| ≤ M_η := hM_η_bd z
        linarith
      have h2 : (2 * |η z|) * |(fderiv ℝ η z) (EuclideanSpace.single j 1)| ≤
          (2 * M_η) * M_dη := by
        apply mul_le_mul h1 (hM_dη_bd z) (abs_nonneg _)
        linarith
      have h3 : 2 * M_η * M_dη = (2 * M_η) * M_dη := by ring
      rw [h3]
      exact h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rw [show |2 * M_η * M_dη *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          ((Metric.cthickening |h| K_0).indicator D.uChart) z| =
      (2 * M_η * M_dη) *
        |DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          ((Metric.cthickening |h| K_0).indicator D.uChart) z| from by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * M_η * M_dη)]]
    rw [show |2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          ((Metric.cthickening |h| K_0).indicator D.uChart) z| =
      |2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1)| *
        |DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          ((Metric.cthickening |h| K_0).indicator D.uChart) z| from by
      rw [abs_mul]]
    exact mul_le_mul_of_nonneg_right h_step (abs_nonneg _)
  have ht2'_aesm : AEStronglyMeasurable
      (fun z => 2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          ((Metric.cthickening |h| K_0).indicator D.uChart) z)
      (volume : Measure EuclN) := by
    have h1 : AEStronglyMeasurable
        (fun z : EuclN => 2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1))
        (volume : Measure EuclN) :=
      ((continuous_const.mul hη_cont).mul h_partial_eta_cont).aestronglyMeasurable
    exact h1.mul hdq_u_ext_lp.aestronglyMeasurable
  have ht2'_lp : MemLp
      (fun z => 2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          ((Metric.cthickening |h| K_0).indicator D.uChart) z) 2
      (volume : Measure EuclN) :=
    MemLp.mono (hdq_u_ext_lp.const_mul (2 * M_η * M_dη)) ht2'_aesm
      (Filter.Eventually.of_forall ht2'_pt_bd)
  exact ht1'_lp.add ht2'_lp

omit [NeZero (Module.finrank ℝ E)] in
private lemma testFactor_eq_testFactorExtended_on_tsupport
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN}
    {η : EuclN → ℝ} {h : ℝ}
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E))
    (j : Fin (Module.finrank ℝ E))
    {z : EuclN} (hz : z ∈ tsupport η) :
    testFactor (I := I) (M := M) D η k h j z =
      testFactorExtended (I := I) (M := M) D η k h K_0 j z := by
  classical
  have h_K_0_thick : K_0 ⊆ Metric.cthickening |h| K_0 :=
    Metric.self_subset_cthickening _
  have hz_K_0 : z ∈ K_0 := hη_support_in_K_0 hz
  have hz_thick : z ∈ Metric.cthickening |h| K_0 := h_K_0_thick hz_K_0
  have hz_shift : z + h • EuclideanSpace.single k 1 ∈ Metric.cthickening |h| K_0 := by
    refine Metric.mem_cthickening_of_dist_le _ _ |h| K_0 hz_K_0 ?_
    rw [dist_eq_norm]
    have hcalc : (z + h • EuclideanSpace.single k 1) - z =
        h • EuclideanSpace.single k 1 := by
      rw [add_sub_cancel_left]
    rw [hcalc, norm_smul]
    simp [Real.norm_eq_abs]
  have h_dq_wp : DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h (D.weakPartial j) z =
    DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h
      ((Metric.cthickening |h| K_0).indicator (D.weakPartial j)) z := by
    by_cases hh_eq : h = 0
    · rw [hh_eq]; simp [DifferentialGeometry.Analysis.Sobolev.diffQuot]
    · rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
            (d := Module.finrank ℝ E) k hh_eq,
          DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
            (d := Module.finrank ℝ E) k hh_eq]
      congr 1
      rw [Set.indicator_of_mem hz_shift, Set.indicator_of_mem hz_thick]
  have h_dq_u : DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h D.uChart z =
    DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h
      ((Metric.cthickening |h| K_0).indicator D.uChart) z := by
    by_cases hh_eq : h = 0
    · rw [hh_eq]; simp [DifferentialGeometry.Analysis.Sobolev.diffQuot]
    · rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
            (d := Module.finrank ℝ E) k hh_eq,
          DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
            (d := Module.finrank ℝ E) k hh_eq]
      congr 1
      rw [Set.indicator_of_mem hz_shift, Set.indicator_of_mem hz_thick]
  unfold testFactor testFactorExtended
  rw [h_dq_wp, h_dq_u]

omit [NeZero (Module.finrank ℝ E)] in
private lemma testFactor_eq_zero_outside_tsupport
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {η : EuclN → ℝ} (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (j : Fin (Module.finrank ℝ E))
    {z : EuclN} (hz : z ∉ tsupport η) :
    testFactor (I := I) (M := M) D η k h j z = 0 := by
  unfold testFactor
  have hηz : η z = 0 := image_eq_zero_of_notMem_tsupport hz
  rw [show (η z)^2 = 0 from by rw [hηz]; ring, zero_mul]
  rw [show 2 * η z = 0 from by rw [hηz]; ring]
  ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma testFactorExtended_eq_zero_outside_tsupport
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {η : EuclN → ℝ} {h : ℝ} (k : Fin (Module.finrank ℝ E)) (K_0 : Set EuclN)
    (j : Fin (Module.finrank ℝ E))
    {z : EuclN} (hz : z ∉ tsupport η) :
    testFactorExtended (I := I) (M := M) D η k h K_0 j z = 0 := by
  unfold testFactorExtended
  have hηz : η z = 0 := image_eq_zero_of_notMem_tsupport hz
  rw [show (η z)^2 = 0 from by rw [hηz]; ring, zero_mul]
  rw [show 2 * η z = 0 from by rw [hηz]; ring]
  ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma testFactor_eq_testFactorExtended
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN}
    {η : EuclN → ℝ}
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E)) {h : ℝ}
    (j : Fin (Module.finrank ℝ E)) :
    testFactor (I := I) (M := M) D η k h j =
      testFactorExtended (I := I) (M := M) D η k h K_0 j := by
  funext z
  by_cases hz : z ∈ tsupport η
  · exact testFactor_eq_testFactorExtended_on_tsupport (I := I) (M := M) D
      hη_support_in_K_0 k j hz
  · rw [testFactor_eq_zero_outside_tsupport (I := I) (M := M) D k h j hz,
      testFactorExtended_eq_zero_outside_tsupport (I := I) (M := M) D k K_0 j hz]

omit [NeZero (Module.finrank ℝ E)] in
private lemma testFactor_memLp_two
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ} (hh : h ≠ 0)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α)
    (j : Fin (Module.finrank ℝ E)) :
    MemLp (testFactor (I := I) (M := M) D η k h j) 2
      (volume : Measure EuclN) := by
  rw [testFactor_eq_testFactorExtended (I := I) (M := M) D
    hη_support_in_K_0 k (h := h) j]
  exact testFactorExtended_memLp_two (I := I) (M := M) D hK_0_compact hη hη_support
    k hh h_thick j

omit [NeZero (Module.finrank ℝ E)] in
theorem chartBilinear_factor_integrable
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ} (hh : h ≠ 0)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α)
    (i j : Fin (Module.finrank ℝ E)) :
    Integrable (fun y =>
      weightedInvGramOnEuclid (I := I) g α i j y *
        D.weakPartial i y *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h)
          (fun z => (η z) ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
            2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart z) y)
      ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)) := by
  classical
  have hF_lp : MemLp (fun y =>
      weightedInvGramOnEuclid (I := I) g α i j y * D.weakPartial i y) 2
      ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)) :=
    F_ij_memLp_restrict (I := I) (M := M) D hK_0_compact h_thick i j
  have h_test_lp_global :
      MemLp (testFactor (I := I) (M := M) D η k h j) 2
        (volume : Measure EuclN) :=
    testFactor_memLp_two (I := I) (M := M) D hK_0_compact hη hη_support
      hη_support_in_K_0 k hh h_thick j
  have hnh : (-h) ≠ 0 := neg_ne_zero.mpr hh
  have h_dq_test_lp_global :
      MemLp (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h)
        (testFactor (I := I) (M := M) D η k h j)) 2
        (volume : Measure EuclN) :=
    memLp_diffQuot_of_memLp h_test_lp_global k hnh
  have h_dq_test_lp_restrict :
      MemLp (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h)
        (testFactor (I := I) (M := M) D η k h j)) 2
        ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)) :=
    h_dq_test_lp_global.restrict _
  have h_int_prod : Integrable (fun y =>
      (fun y => weightedInvGramOnEuclid (I := I) g α i j y *
        D.weakPartial i y) y *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h)
        (testFactor (I := I) (M := M) D η k h j) y)
      ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)) := by
    let _ : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := by
      constructor
      rw [show (1 : ℝ≥0∞)⁻¹ = 1 from inv_one]
      rw [ENNReal.inv_two_add_inv_two]
    have h := MemLp.integrable_mul (μ :=
      (volume : Measure EuclN).restrict (Metric.cthickening |h| K_0))
      (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) hF_lp h_dq_test_lp_restrict
    exact h.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h_assoc : (fun y =>
      weightedInvGramOnEuclid (I := I) g α i j y *
        D.weakPartial i y *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h)
          (fun z => (η z) ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
            2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart z) y) =
      fun y =>
      (weightedInvGramOnEuclid (I := I) g α i j y * D.weakPartial i y) *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h)
        (testFactor (I := I) (M := M) D η k h j) y := by
    funext y
    rfl
  rw [h_assoc]
  exact h_int_prod

omit [NeZero (Module.finrank ℝ E)] in
theorem chartBilinear_factor_integrable_after
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ} (hh : h ≠ 0)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α)
    (i j : Fin (Module.finrank ℝ E)) :
    Integrable (fun y =>
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
          D.weakPartial i z) y *
      ((η y) ^ 2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
        2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart y))
      ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)) := by
  classical
  have hF_ext_lp : MemLp (F_ij_extended (I := I) (M := M) D (h := h) K_0 i j) 2
      (volume : Measure EuclN) :=
    F_ij_extended_memLp (I := I) (M := M) D hK_0_compact h_thick i j
  have h_dq_F_ext_lp : MemLp
      (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (F_ij_extended (I := I) (M := M) D (h := h) K_0 i j)) 2
      (volume : Measure EuclN) :=
    memLp_diffQuot_of_memLp hF_ext_lp k hh
  have h_test_lp : MemLp (testFactor (I := I) (M := M) D η k h j) 2
      (volume : Measure EuclN) :=
    testFactor_memLp_two (I := I) (M := M) D hK_0_compact hη hη_support
      hη_support_in_K_0 k hh h_thick j
  have h_int_prod_global : Integrable (fun y =>
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (F_ij_extended (I := I) (M := M) D (h := h) K_0 i j) y *
      testFactor (I := I) (M := M) D η k h j y)
      (volume : Measure EuclN) :=
    DifferentialGeometry.Analysis.Sobolev.integrable_mul_of_memLp_two
      (d := Module.finrank ℝ E) h_dq_F_ext_lp h_test_lp
  have h_int_prod_restrict : Integrable (fun y =>
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (F_ij_extended (I := I) (M := M) D (h := h) K_0 i j) y *
      testFactor (I := I) (M := M) D η k h j y)
      ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)) :=
    h_int_prod_global.restrict
  have h_pointwise_eq :
      ∀ᵐ y ∂((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)),
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (F_ij_extended (I := I) (M := M) D (h := h) K_0 i j) y *
      testFactor (I := I) (M := M) D η k h j y =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
          D.weakPartial i z) y *
      ((η y) ^ 2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
        2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart y) := by
    refine Filter.Eventually.of_forall ?_
    intro y
    have h_test_eq : testFactor (I := I) (M := M) D η k h j y =
        (η y) ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
          2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h D.uChart y := rfl
    by_cases hy : y ∈ tsupport η
    · have h_K_0_thick : K_0 ⊆ Metric.cthickening |h| K_0 :=
        Metric.self_subset_cthickening _
      have hy_K_0 : y ∈ K_0 := hη_support_in_K_0 hy
      have hy_thick : y ∈ Metric.cthickening |h| K_0 := h_K_0_thick hy_K_0
      have hy_shift : y + h • EuclideanSpace.single k 1 ∈ Metric.cthickening |h| K_0 := by
        refine Metric.mem_cthickening_of_dist_le _ _ |h| K_0 hy_K_0 ?_
        rw [dist_eq_norm]
        have hcalc : (y + h • EuclideanSpace.single k 1) - y =
            h • EuclideanSpace.single k 1 := by
          rw [add_sub_cancel_left]
        rw [hcalc, norm_smul]
        simp [Real.norm_eq_abs]
      have h_F_ext_eq : DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (F_ij_extended (I := I) (M := M) D (h := h) K_0 i j) y =
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h
            (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
              D.weakPartial i z) y := by
        unfold F_ij_extended
        rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
              (d := Module.finrank ℝ E) k hh,
            DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
              (d := Module.finrank ℝ E) k hh]
        congr 1
        congr 1
        · rw [Set.indicator_of_mem hy_shift]
        · rw [Set.indicator_of_mem hy_thick]
      rw [h_F_ext_eq, h_test_eq]
    · have h_test_zero : testFactor (I := I) (M := M) D η k h j y = 0 :=
        testFactor_eq_zero_outside_tsupport (I := I) (M := M) D k h j hy
      rw [h_test_zero]
      have hηy : η y = 0 := image_eq_zero_of_notMem_tsupport hy
      have h_rhs_test : (η y) ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
            2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart y = 0 := by
        rw [show (η y)^2 = 0 from by rw [hηy]; ring, zero_mul]
        rw [show 2 * η y = 0 from by rw [hηy]; ring]
        ring
      rw [h_rhs_test, mul_zero, mul_zero]
  exact h_int_prod_restrict.congr h_pointwise_eq

omit [NeZero (Module.finrank ℝ E)] in
private lemma diffQuot_testFactor_support_subset
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN}
    {η : EuclN → ℝ} (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ}
    (j : Fin (Module.finrank ℝ E)) :
    Function.support (DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k (-h)
      (testFactor (I := I) (M := M) D η k h j)) ⊆
        Metric.cthickening |h| K_0 := by
  intro y hy
  rw [Function.mem_support] at hy
  by_cases hh_eq : h = 0
  · subst hh_eq
    have : DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-(0:ℝ))
        (testFactor (I := I) (M := M) D η k (0:ℝ) j) y = 0 := by
      simp [DifferentialGeometry.Analysis.Sobolev.diffQuot]
    exact absurd this hy
  · rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k (neg_ne_zero.mpr hh_eq)] at hy
    have h_num_ne : testFactor (I := I) (M := M) D η k h j
        (y + (-h) • EuclideanSpace.single k 1) -
        testFactor (I := I) (M := M) D η k h j y ≠ 0 := by
      intro hnum
      apply hy
      rw [hnum, zero_div]
    have h_or :
        testFactor (I := I) (M := M) D η k h j
          (y + (-h) • EuclideanSpace.single k 1) ≠ 0 ∨
        testFactor (I := I) (M := M) D η k h j y ≠ 0 := by
      by_contra h_neither
      have h1 : testFactor (I := I) (M := M) D η k h j
          (y + (-h) • EuclideanSpace.single k 1) = 0 := by
        by_contra hne
        exact h_neither (Or.inl hne)
      have h2 : testFactor (I := I) (M := M) D η k h j y = 0 := by
        by_contra hne
        exact h_neither (Or.inr hne)
      apply h_num_ne
      rw [h1, h2, sub_self]
    rcases h_or with h_shift | h_at
    · have h_in_support : y + (-h) • EuclideanSpace.single k 1 ∈ tsupport η := by
        by_contra hnot
        exact h_shift
          (testFactor_eq_zero_outside_tsupport (I := I) (M := M) D k h j hnot)
      have h_in_K_0 : y + (-h) • EuclideanSpace.single k 1 ∈ K_0 :=
        hη_support_in_K_0 h_in_support
      refine Metric.mem_cthickening_of_dist_le _ _ |h| K_0 h_in_K_0 ?_
      rw [dist_eq_norm]
      have hcalc : y - (y + (-h) • EuclideanSpace.single k 1) =
          h • EuclideanSpace.single k 1 := by
        rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← neg_smul, neg_neg]
      rw [hcalc, norm_smul]
      simp [Real.norm_eq_abs]
    · have h_in_support : y ∈ tsupport η := by
        by_contra hnot
        exact h_at (testFactor_eq_zero_outside_tsupport (I := I) (M := M) D k h j hnot)
      exact Metric.self_subset_cthickening _ (hη_support_in_K_0 h_in_support)

omit [NeZero (Module.finrank ℝ E)] in
private lemma diffQuot_testFactor_eq_zero_outside_cthickening
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN}
    {η : EuclN → ℝ} (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ}
    (j : Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∉ Metric.cthickening |h| K_0) :
    DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k (-h)
      (testFactor (I := I) (M := M) D η k h j) y = 0 := by
  by_contra hne
  exact hy (diffQuot_testFactor_support_subset (I := I) (M := M) D
    hη_support_in_K_0 k j hne)

omit [NeZero (Module.finrank ℝ E)] in
theorem chartBilinear_diffQuot_ibp_per_ij
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ} (hh : h ≠ 0)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α)
    (i j : Fin (Module.finrank ℝ E)) :
    ∫ y in Metric.cthickening |h| K_0,
      weightedInvGramOnEuclid (I := I) g α i j y *
        D.weakPartial i y *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h)
          (fun z => (η z) ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
            2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart z) y
      ∂(volume : Measure EuclN) =
    - ∫ y in Metric.cthickening |h| K_0,
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
            D.weakPartial i z) y *
        ((η y) ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
          2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h D.uChart y)
      ∂(volume : Measure EuclN) := by
  classical
  have h_thick_compact : IsCompact (Metric.cthickening |h| K_0) :=
    cthickening_K_0_isCompact (E := E) hK_0_compact
  have h_thick_meas : MeasurableSet (Metric.cthickening |h| K_0) :=
    h_thick_compact.measurableSet
  have hF_ext_lp : MemLp (F_ij_extended (I := I) (M := M) D (h := h) K_0 i j) 2
      (volume : Measure EuclN) :=
    F_ij_extended_memLp (I := I) (M := M) D hK_0_compact h_thick i j
  have h_test_lp : MemLp (testFactor (I := I) (M := M) D η k h j) 2
      (volume : Measure EuclN) :=
    testFactor_memLp_two (I := I) (M := M) D hK_0_compact hη hη_support
      hη_support_in_K_0 k hh h_thick j
  have h_global_ibp :
      ∫ y, DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (F_ij_extended (I := I) (M := M) D (h := h) K_0 i j) y *
      testFactor (I := I) (M := M) D η k h j y ∂(volume : Measure EuclN) =
      - ∫ y, F_ij_extended (I := I) (M := M) D (h := h) K_0 i j y *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h)
          (testFactor (I := I) (M := M) D η k h j) y ∂(volume : Measure EuclN) :=
    DifferentialGeometry.Analysis.Sobolev.integral_diffQuot_mul_eq_neg_integral_mul_diffQuot
      (d := Module.finrank ℝ E) k hh hF_ext_lp h_test_lp
  have h_lhs_eq :
      ∫ y, DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (F_ij_extended (I := I) (M := M) D (h := h) K_0 i j) y *
      testFactor (I := I) (M := M) D η k h j y ∂(volume : Measure EuclN) =
      ∫ y in Metric.cthickening |h| K_0,
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
            D.weakPartial i z) y *
        ((η y) ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
          2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h D.uChart y)
      ∂(volume : Measure EuclN) := by
    have h_global_to_restricted :
        ∫ y, DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (F_ij_extended (I := I) (M := M) D (h := h) K_0 i j) y *
        testFactor (I := I) (M := M) D η k h j y ∂(volume : Measure EuclN) =
        ∫ y in Metric.cthickening |h| K_0,
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h
            (F_ij_extended (I := I) (M := M) D (h := h) K_0 i j) y *
          testFactor (I := I) (M := M) D η k h j y
        ∂(volume : Measure EuclN) := by
      symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero ?_
      intro y hy_compl
      have hy_not_K_0 : y ∉ K_0 := fun h_in =>
        hy_compl (Metric.self_subset_cthickening _ h_in)
      have hy_not_tsupp : y ∉ tsupport η := fun h_in =>
        hy_not_K_0 (hη_support_in_K_0 h_in)
      have h_test_zero : testFactor (I := I) (M := M) D η k h j y = 0 :=
        testFactor_eq_zero_outside_tsupport (I := I) (M := M) D k h j hy_not_tsupp
      rw [h_test_zero, mul_zero]
    rw [h_global_to_restricted]
    refine integral_congr_ae ?_
    refine (ae_restrict_iff' h_thick_meas).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro y hy
    by_cases hy_tsupp : y ∈ tsupport η
    · have hy_K_0 : y ∈ K_0 := hη_support_in_K_0 hy_tsupp
      have hy_thick : y ∈ Metric.cthickening |h| K_0 :=
        Metric.self_subset_cthickening _ hy_K_0
      have hy_shift : y + h • EuclideanSpace.single k 1 ∈ Metric.cthickening |h| K_0 := by
        refine Metric.mem_cthickening_of_dist_le _ _ |h| K_0 hy_K_0 ?_
        rw [dist_eq_norm]
        have hcalc : (y + h • EuclideanSpace.single k 1) - y =
            h • EuclideanSpace.single k 1 := by
          rw [add_sub_cancel_left]
        rw [hcalc, norm_smul]
        simp [Real.norm_eq_abs]
      have h_F_ext_eq : DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (F_ij_extended (I := I) (M := M) D (h := h) K_0 i j) y =
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h
            (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
              D.weakPartial i z) y := by
        unfold F_ij_extended
        rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
              (d := Module.finrank ℝ E) k hh,
            DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
              (d := Module.finrank ℝ E) k hh]
        congr 1
        congr 1
        · rw [Set.indicator_of_mem hy_shift]
        · rw [Set.indicator_of_mem hy_thick]
      change DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (F_ij_extended (I := I) (M := M) D (h := h) K_0 i j) y *
        ((η y) ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
          2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h D.uChart y) =
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
            D.weakPartial i z) y *
        ((η y) ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
          2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h D.uChart y)
      rw [h_F_ext_eq]
    · have hηy : η y = 0 := image_eq_zero_of_notMem_tsupport hy_tsupp
      have h_test_explicit_zero : (η y) ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
            2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart y = 0 := by
        rw [show (η y)^2 = 0 from by rw [hηy]; ring, zero_mul]
        rw [show 2 * η y = 0 from by rw [hηy]; ring]
        ring
      change DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (F_ij_extended (I := I) (M := M) D (h := h) K_0 i j) y *
        ((η y) ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
          2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h D.uChart y) =
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
            D.weakPartial i z) y *
        ((η y) ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
          2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h D.uChart y)
      rw [h_test_explicit_zero, mul_zero, mul_zero]
  have h_rhs_eq :
      ∫ y, F_ij_extended (I := I) (M := M) D (h := h) K_0 i j y *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h)
          (testFactor (I := I) (M := M) D η k h j) y ∂(volume : Measure EuclN) =
      ∫ y in Metric.cthickening |h| K_0,
        weightedInvGramOnEuclid (I := I) g α i j y *
          D.weakPartial i y *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k (-h)
            (fun z => (η z) ^ 2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
              2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h D.uChart z) y
      ∂(volume : Measure EuclN) := by
    have h_global_to_restricted :
        ∫ y, F_ij_extended (I := I) (M := M) D (h := h) K_0 i j y *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h)
          (testFactor (I := I) (M := M) D η k h j) y ∂(volume : Measure EuclN) =
        ∫ y in Metric.cthickening |h| K_0,
          F_ij_extended (I := I) (M := M) D (h := h) K_0 i j y *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k (-h)
            (testFactor (I := I) (M := M) D η k h j) y
        ∂(volume : Measure EuclN) := by
      symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero ?_
      intro y hy_compl
      unfold F_ij_extended
      rw [Set.indicator_of_notMem hy_compl, zero_mul]
    rw [h_global_to_restricted]
    refine integral_congr_ae ?_
    refine (ae_restrict_iff' h_thick_meas).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro y hy_thick
    change F_ij_extended (I := I) (M := M) D (h := h) K_0 i j y *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h)
          (fun z => (η z) ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
            2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart z) y =
      weightedInvGramOnEuclid (I := I) g α i j y * D.weakPartial i y *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h)
          (fun z => (η z) ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
            2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart z) y
    unfold F_ij_extended
    rw [Set.indicator_of_mem hy_thick]
  rw [← h_rhs_eq, ← h_lhs_eq]
  linarith


omit [NeZero (Module.finrank ℝ E)] in
theorem variational_identity_after_ibp_of_compact_support
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ} (hh : h ≠ 0)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α)
    (h_expanded :
      (∫ y in Metric.cthickening |h| K_0,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k (-h)
                  (fun z => (η z) ^ 2 *
                    DifferentialGeometry.Analysis.Sobolev.diffQuot
                      (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
                    2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
                      DifferentialGeometry.Analysis.Sobolev.diffQuot
                        (d := Module.finrank ℝ E) k h D.uChart z) y)
          ∂(volume : Measure EuclN)) +
        (∫ y in Metric.cthickening |h| K_0,
          densityOnEuclid (I := I) g α y * D.uChart y *
            nirenbergTestFunction (d := Module.finrank ℝ E) k h η
              D.uChart y
          ∂(volume : Measure EuclN)) =
        ∫ y in Metric.cthickening |h| K_0,
          densityOnEuclid (I := I) g α y * D.fChart y *
            nirenbergTestFunction (d := Module.finrank ℝ E) k h η
              D.uChart y
          ∂(volume : Measure EuclN)) :
    -(∫ y in Metric.cthickening |h| K_0,
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h
              (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
                D.weakPartial i z) y *
            ((η y) ^ 2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
              2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h D.uChart y))
        ∂(volume : Measure EuclN)) +
      (∫ y in Metric.cthickening |h| K_0,
        densityOnEuclid (I := I) g α y * D.uChart y *
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart y
        ∂(volume : Measure EuclN)) =
      ∫ y in Metric.cthickening |h| K_0,
        densityOnEuclid (I := I) g α y * D.fChart y *
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart y
        ∂(volume : Measure EuclN) := by
  have h_ibp_per_ij : ∀ i j : Fin (Module.finrank ℝ E),
      ∫ y in Metric.cthickening |h| K_0,
        weightedInvGramOnEuclid (I := I) g α i j y *
          D.weakPartial i y *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k (-h)
            (fun z => (η z) ^ 2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
              2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h D.uChart z) y
        ∂(volume : Measure EuclN) =
      - ∫ y in Metric.cthickening |h| K_0,
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h
            (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
              D.weakPartial i z) y *
          ((η y) ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
            2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart y)
        ∂(volume : Measure EuclN) := by
    intro i j
    exact chartBilinear_diffQuot_ibp_per_ij (I := I) (M := M) D
      hK_0_compact hη hη_support hη_support_in_K_0 k hh h_thick i j
  have h_principal_integrable : ∀ i j : Fin (Module.finrank ℝ E),
      Integrable (fun y =>
        weightedInvGramOnEuclid (I := I) g α i j y *
          D.weakPartial i y *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k (-h)
            (fun z => (η z) ^ 2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
              2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h D.uChart z) y)
        ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)) := by
    intro i j
    exact chartBilinear_factor_integrable (I := I) (M := M) D
      hK_0_compact hη hη_support hη_support_in_K_0 k hh h_thick i j
  have h_principal_integrable_after : ∀ i j : Fin (Module.finrank ℝ E),
      Integrable (fun y =>
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
            D.weakPartial i z) y *
        ((η y) ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
          2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h D.uChart y))
        ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)) := by
    intro i j
    exact chartBilinear_factor_integrable_after (I := I) (M := M) D
      hK_0_compact hη hη_support hη_support_in_K_0 k hh h_thick i j
  exact variational_identity_after_ibp (I := I) (M := M) D
    k h_expanded h_ibp_per_ij h_principal_integrable h_principal_integrable_after

end SubstitutionDischargeIBP
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/ChartBilinearDischarge/SubstitutionIBP.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/SubstitutionIdentity/ChartBilinearVariationalIdentity.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal Pointwise

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace SubstitutionDischargeAssembly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.NirenbergTranslatedCutoffDiffQuot
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeSmoothApprox
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeGradTendsto
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeIBPExpand
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeIBP
open DifferentialGeometry.Analysis.Sobolev.SubstitutionChartBilinearTrivialCases
open DifferentialGeometry.Analysis.Sobolev.SubstitutionNonSmoothChartBilinear

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))


omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
private theorem exists_chart_target_cutoff_strong
    [I.Boundaryless]
    {α : M}
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {R₀ : ℝ} {h : ℝ} (_hh_le : |h| ≤ R₀)
    (h_thick :
      Metric.cthickening |h| K_0 ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ (δ : ℝ) (χ : EuclN → ℝ),
      0 < δ ∧
      ContDiff ℝ (⊤ : ℕ∞) χ ∧
      HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
      (∀ x ∈ Metric.cthickening δ (Metric.cthickening |h| K_0), χ x = 1) ∧
      tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α := by
  classical
  have h_cthick_compact : IsCompact (Metric.cthickening |h| K_0) := by
    have h_bdd : Bornology.IsBounded (Metric.cthickening |h| K_0) :=
      hK_0_compact.isBounded.cthickening
    have h_closed : IsClosed (Metric.cthickening |h| K_0) :=
      Metric.isClosed_cthickening
    exact (Metric.isCompact_iff_isClosed_bounded).mpr ⟨h_closed, h_bdd⟩
  have h_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  obtain ⟨δ, χ, hδ_pos, _hδΩ, hχ_smooth, hχ_compact, hχ_range, hχ_one,
    hχ_support⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      (d := Module.finrank ℝ E) h_cthick_compact h_open h_thick
  refine ⟨δ, χ, hδ_pos, hχ_smooth, hχ_compact, ?_, ?_, hχ_one, hχ_support⟩
  · intro x
    have hx_range : χ x ∈ Set.range χ := Set.mem_range_self x
    exact (hχ_range hx_range).1
  · intro x
    have hx_range : χ x ∈ Set.range χ := Set.mem_range_self x
    exact (hχ_range hx_range).2

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma fderiv_chi_zero_on_cthickening
    {δ : ℝ} (hδ : 0 < δ) {χ : EuclN → ℝ} {h : ℝ} {K_0 : Set EuclN}
    (hχ_one : ∀ x ∈ Metric.cthickening δ (Metric.cthickening |h| K_0), χ x = 1)
    {x : EuclN} (hx : x ∈ Metric.cthickening |h| K_0)
    (i : Fin (Module.finrank ℝ E)) :
    (fderiv ℝ χ x) (EuclideanSpace.single i 1) = 0 :=
  DifferentialGeometry.Analysis.Sobolev.Euclidean.fderiv_cutoff_apply_zero_on_cthickening
    (d := Module.finrank ℝ E) hδ hχ_one hx i


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma chi_eq_one_on_cthickening
    {δ : ℝ} (_hδ : 0 < δ) {χ : EuclN → ℝ} {h : ℝ} {K_0 : Set EuclN}
    (hχ_one : ∀ x ∈ Metric.cthickening δ (Metric.cthickening |h| K_0), χ x = 1)
    {x : EuclN} (hx : x ∈ Metric.cthickening |h| K_0) : χ x = 1 := by
  have hx_inner : x ∈ Metric.cthickening δ (Metric.cthickening |h| K_0) :=
    Metric.self_subset_cthickening _ hx
  exact hχ_one x hx_inner

private noncomputable def vTestPartialSummand
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (η : EuclN → ℝ) (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (j : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  fun z => (η z)^2 *
    DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
    2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart z

private noncomputable def vTestPartialSummandIndicator
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (η : EuclN → ℝ) (k : Fin (Module.finrank ℝ E)) (h : ℝ) (K_0 : Set EuclN)
    (j : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  fun z => (η z)^2 *
    DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h
      ((Metric.cthickening |h| K_0).indicator (D.weakPartial j)) z +
    2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator D.uChart) z

omit [NeZero (Module.finrank ℝ E)] in
private lemma tF_eq_tFE_on_tsupport
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN}
    {η : EuclN → ℝ}
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E)) {h : ℝ}
    (j : Fin (Module.finrank ℝ E))
    {z : EuclN} (hz : z ∈ tsupport η) :
    vTestPartialSummand (I := I) (M := M) D η k h j z =
      vTestPartialSummandIndicator (I := I) (M := M) D η k h K_0 j z := by
  classical
  have hz_K_0 : z ∈ K_0 := hη_support_in_K_0 hz
  have hz_thick : z ∈ Metric.cthickening |h| K_0 :=
    Metric.self_subset_cthickening _ hz_K_0
  have hz_shift : z + h • EuclideanSpace.single k 1 ∈ Metric.cthickening |h| K_0 := by
    refine Metric.mem_cthickening_of_dist_le _ z |h| K_0 hz_K_0 ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    simp [Real.norm_eq_abs]
  have h_dq_wp : DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h (D.weakPartial j) z =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator (D.weakPartial j)) z := by
    by_cases hh : h = 0
    · subst hh
      simp [DifferentialGeometry.Analysis.Sobolev.diffQuot]
    · rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hh]
      rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hh]
      rw [Set.indicator_of_mem hz_shift, Set.indicator_of_mem hz_thick]
  have h_dq_u : DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h D.uChart z =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator D.uChart) z := by
    by_cases hh : h = 0
    · subst hh
      simp [DifferentialGeometry.Analysis.Sobolev.diffQuot]
    · rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hh]
      rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hh]
      rw [Set.indicator_of_mem hz_shift, Set.indicator_of_mem hz_thick]
  unfold vTestPartialSummand vTestPartialSummandIndicator
  rw [h_dq_wp, h_dq_u]

omit [NeZero (Module.finrank ℝ E)] in
private lemma tF_eq_zero_outside_tsupport
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {η : EuclN → ℝ} (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (j : Fin (Module.finrank ℝ E))
    {z : EuclN} (hz : z ∉ tsupport η) :
    vTestPartialSummand (I := I) (M := M) D η k h j z = 0 := by
  unfold vTestPartialSummand
  have hηz : η z = 0 := image_eq_zero_of_notMem_tsupport hz
  rw [show (η z)^2 = 0 from by rw [hηz]; ring, zero_mul]
  rw [show 2 * η z = 0 from by rw [hηz]; ring]
  ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma tFE_eq_zero_outside_tsupport
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {η : EuclN → ℝ} {h : ℝ} (k : Fin (Module.finrank ℝ E)) (K_0 : Set EuclN)
    (j : Fin (Module.finrank ℝ E))
    {z : EuclN} (hz : z ∉ tsupport η) :
    vTestPartialSummandIndicator (I := I) (M := M) D η k h K_0 j z = 0 := by
  unfold vTestPartialSummandIndicator
  have hηz : η z = 0 := image_eq_zero_of_notMem_tsupport hz
  rw [show (η z)^2 = 0 from by rw [hηz]; ring, zero_mul]
  rw [show 2 * η z = 0 from by rw [hηz]; ring]
  ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma tF_eq_tFE
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN}
    {η : EuclN → ℝ}
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E)) {h : ℝ}
    (j : Fin (Module.finrank ℝ E)) :
    vTestPartialSummand (I := I) (M := M) D η k h j =
      vTestPartialSummandIndicator (I := I) (M := M) D η k h K_0 j := by
  funext z
  by_cases hz : z ∈ tsupport η
  · exact tF_eq_tFE_on_tsupport (I := I) (M := M) D
      hη_support_in_K_0 k j hz
  · rw [tF_eq_zero_outside_tsupport (I := I) (M := M) D k h j hz,
      tFE_eq_zero_outside_tsupport (I := I) (M := M) D k K_0 j hz]

omit [NeZero (Module.finrank ℝ E)] in
private lemma uChart_indicator_memLp
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {h : ℝ}
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α) :
    MemLp ((Metric.cthickening |h| K_0).indicator D.uChart) 2
      (volume : Measure EuclN) := by
  classical
  have h_thick_compact : IsCompact (Metric.cthickening |h| K_0) :=
    cthickening_K_0_isCompact (E := E) hK_0_compact
  have h_thick_meas : MeasurableSet (Metric.cthickening |h| K_0) :=
    h_thick_compact.measurableSet
  refine (MeasureTheory.memLp_indicator_iff_restrict h_thick_meas.nullMeasurableSet).mpr ?_
  exact memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
    D.u_chart_memLp_weighted h_thick_compact h_thick_meas h_thick

omit [NeZero (Module.finrank ℝ E)] in
private lemma weakPartial_indicator_memLp
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {h : ℝ}
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α)
    (j : Fin (Module.finrank ℝ E)) :
    MemLp ((Metric.cthickening |h| K_0).indicator (D.weakPartial j)) 2
      (volume : Measure EuclN) := by
  classical
  have h_thick_compact : IsCompact (Metric.cthickening |h| K_0) :=
    cthickening_K_0_isCompact (E := E) hK_0_compact
  have h_thick_meas : MeasurableSet (Metric.cthickening |h| K_0) :=
    h_thick_compact.measurableSet
  refine (MeasureTheory.memLp_indicator_iff_restrict h_thick_meas.nullMeasurableSet).mpr ?_
  exact D.weak_partial_locally_memLp j (Metric.cthickening |h| K_0)
    h_thick_compact h_thick

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma memLp_diffQuot_of_memLp_local
    {F : EuclN → ℝ} (hF_lp : MemLp F 2 (volume : Measure EuclN))
    (k : Fin (Module.finrank ℝ E)) {h : ℝ} (hh : h ≠ 0) :
    MemLp (DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h F) 2 (volume : Measure EuclN) := by
  classical
  have h_dq_eq : DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h F =
      h⁻¹ • (DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h F - F) := by
    funext x
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
      (d := Module.finrank ℝ E) k hh F x]
    simp [Pi.smul_apply, Pi.sub_apply,
      DifferentialGeometry.Analysis.Sobolev.translate, smul_eq_mul]
    field_simp
  rw [h_dq_eq]
  have hτF_lp : MemLp (DifferentialGeometry.Analysis.Sobolev.translate
      (d := Module.finrank ℝ E) k h F) 2 (volume : Measure EuclN) :=
    DifferentialGeometry.Analysis.Sobolev.memLp_translate
      (d := Module.finrank ℝ E) k h hF_lp
  have h_diff_lp : MemLp ((DifferentialGeometry.Analysis.Sobolev.translate
      (d := Module.finrank ℝ E) k h F) - F) 2
      (volume : Measure EuclN) := hτF_lp.sub hF_lp
  have h_smul_lp : MemLp (h⁻¹ • ((DifferentialGeometry.Analysis.Sobolev.translate
      (d := Module.finrank ℝ E) k h F) - F)) 2
      (volume : Measure EuclN) := h_diff_lp.const_smul h⁻¹
  exact h_smul_lp.eLpNorm_lt_top

omit [NeZero (Module.finrank ℝ E)] in
private lemma tFE_memLp_two
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ} (hh : h ≠ 0)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α)
    (j : Fin (Module.finrank ℝ E)) :
    MemLp (vTestPartialSummandIndicator (I := I) (M := M) D η k h K_0 j) 2
      (volume : Measure EuclN) := by
  classical
  have hη_cont : Continuous η := hη.continuous
  have h_top_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by decide
  obtain ⟨M_η, hM_η_nn, hM_η_bd⟩ : ∃ M_η : ℝ, 0 ≤ M_η ∧ ∀ x, |η x| ≤ M_η := by
    by_cases hSupport_empty : (tsupport η).Nonempty
    · obtain ⟨xMax, _hxMax_in, hxMax_max⟩ :=
        hη_support.exists_isMaxOn hSupport_empty hη_cont.abs.continuousOn
      refine ⟨|η xMax|, abs_nonneg _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport η
      · exact hxMax_max hx
      · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hηx, abs_zero]; exact abs_nonneg _
    · refine ⟨0, le_refl _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport η
      · exact absurd ⟨x, hx⟩ hSupport_empty
      · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hηx, abs_zero]
  have h_partial_eta_cont : Continuous
      (fun z : EuclN => (fderiv ℝ η z) (EuclideanSpace.single j 1)) :=
    (hη.continuous_fderiv h_top_ne_zero).clm_apply continuous_const
  have h_partial_eta_cs : HasCompactSupport
      (fun z : EuclN => (fderiv ℝ η z) (EuclideanSpace.single j 1)) :=
    hη_support.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single j 1)
  obtain ⟨M_dη, hM_dη_nn, hM_dη_bd⟩ :
      ∃ M_dη : ℝ, 0 ≤ M_dη ∧
        ∀ x, |(fderiv ℝ η x) (EuclideanSpace.single j 1)| ≤ M_dη := by
    by_cases hSupport_empty : (tsupport (fun z : EuclN => (fderiv ℝ η z)
        (EuclideanSpace.single j 1))).Nonempty
    · obtain ⟨xMax, _hxMax_in, hxMax_max⟩ :=
        h_partial_eta_cs.exists_isMaxOn hSupport_empty
          h_partial_eta_cont.abs.continuousOn
      refine ⟨|(fderiv ℝ η xMax) (EuclideanSpace.single j 1)|, abs_nonneg _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport (fun z : EuclN => (fderiv ℝ η z)
          (EuclideanSpace.single j 1))
      · exact hxMax_max hx
      · have hpartialx :
            (fun z : EuclN => (fderiv ℝ η z) (EuclideanSpace.single j 1)) x = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun z : EuclN => (fderiv ℝ η z) (EuclideanSpace.single j 1)) hx
        rw [show (fderiv ℝ η x) (EuclideanSpace.single j 1) = 0 from hpartialx,
          abs_zero]
        exact abs_nonneg _
    · refine ⟨0, le_refl _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport (fun z : EuclN => (fderiv ℝ η z)
          (EuclideanSpace.single j 1))
      · exact absurd ⟨x, hx⟩ hSupport_empty
      · have hpartialx :
            (fun z : EuclN => (fderiv ℝ η z) (EuclideanSpace.single j 1)) x = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun z : EuclN => (fderiv ℝ η z) (EuclideanSpace.single j 1)) hx
        rw [show (fderiv ℝ η x) (EuclideanSpace.single j 1) = 0 from hpartialx,
          abs_zero]
  have hu_ext_lp := uChart_indicator_memLp (I := I) (M := M) D
    hK_0_compact h_thick
  have hwp_ext_lp := weakPartial_indicator_memLp (I := I) (M := M) D
    hK_0_compact h_thick j
  have hdq_u_ext_lp : MemLp
      (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator D.uChart)) 2
      (volume : Measure EuclN) :=
    memLp_diffQuot_of_memLp_local hu_ext_lp k hh
  have hdq_wp_ext_lp : MemLp
      (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator (D.weakPartial j))) 2
      (volume : Measure EuclN) :=
    memLp_diffQuot_of_memLp_local hwp_ext_lp k hh
  unfold vTestPartialSummandIndicator
  have ht1_pt_bd : ∀ z, ‖(η z)^2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator (D.weakPartial j)) z‖ ≤
      ‖M_η^2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator (D.weakPartial j)) z‖ := by
    intro z
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ M_η^2)]
    have h_eta_sq : |(η z)^2| ≤ M_η^2 := by
      have h_abs : |η z| ≤ M_η := hM_η_bd z
      have h_eq : |(η z)^2| = (η z)^2 := abs_of_nonneg (sq_nonneg _)
      rw [h_eq]
      calc (η z)^2 = (|η z|)^2 := (sq_abs _).symm
        _ ≤ M_η^2 := pow_le_pow_left₀ (abs_nonneg _) h_abs 2
    exact mul_le_mul_of_nonneg_right h_eta_sq (abs_nonneg _)
  have ht1_aesm : AEStronglyMeasurable (fun z => (η z)^2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator (D.weakPartial j)) z)
      (volume : Measure EuclN) :=
    (hη_cont.pow 2).aestronglyMeasurable.mul hdq_wp_ext_lp.aestronglyMeasurable
  have ht1_lp : MemLp (fun z => (η z)^2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator (D.weakPartial j)) z) 2
      (volume : Measure EuclN) :=
    MemLp.mono (hdq_wp_ext_lp.const_mul (M_η^2)) ht1_aesm
      (Filter.Eventually.of_forall ht1_pt_bd)
  have ht2_pt_bd : ∀ z, ‖2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator D.uChart) z‖ ≤
      ‖(2 * M_η * M_dη) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          ((Metric.cthickening |h| K_0).indicator D.uChart) z‖ := by
    intro z
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h_lhs_abs : |(2 : ℝ) * η z *
        (fderiv ℝ η z) (EuclideanSpace.single j 1) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          ((Metric.cthickening |h| K_0).indicator D.uChart) z| =
        (2 * |η z| * |(fderiv ℝ η z) (EuclideanSpace.single j 1)|) *
        |DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          ((Metric.cthickening |h| K_0).indicator D.uChart) z| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h_rhs_abs : |(2 * M_η * M_dη) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          ((Metric.cthickening |h| K_0).indicator D.uChart) z| =
        (2 * M_η * M_dη) *
        |DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          ((Metric.cthickening |h| K_0).indicator D.uChart) z| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * M_η * M_dη)]
    rw [h_lhs_abs, h_rhs_abs]
    have h_factor : 2 * |η z| * |(fderiv ℝ η z) (EuclideanSpace.single j 1)| ≤
        2 * M_η * M_dη := by
      have h1 : |η z| * |(fderiv ℝ η z) (EuclideanSpace.single j 1)| ≤
          M_η * M_dη :=
        mul_le_mul (hM_η_bd z) (hM_dη_bd z) (abs_nonneg _) hM_η_nn
      calc 2 * |η z| * |(fderiv ℝ η z) (EuclideanSpace.single j 1)|
          = 2 * (|η z| * |(fderiv ℝ η z) (EuclideanSpace.single j 1)|) := by ring
        _ ≤ 2 * (M_η * M_dη) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
        _ = 2 * M_η * M_dη := by ring
    exact mul_le_mul_of_nonneg_right h_factor (abs_nonneg _)
  have ht2_aesm : AEStronglyMeasurable (fun z =>
      2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          ((Metric.cthickening |h| K_0).indicator D.uChart) z)
      (volume : Measure EuclN) :=
    (((continuous_const.mul hη_cont).mul h_partial_eta_cont).aestronglyMeasurable).mul
      hdq_u_ext_lp.aestronglyMeasurable
  have ht2_lp : MemLp (fun z =>
      2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          ((Metric.cthickening |h| K_0).indicator D.uChart) z) 2
      (volume : Measure EuclN) :=
    MemLp.mono (hdq_u_ext_lp.const_mul (2 * M_η * M_dη)) ht2_aesm
      (Filter.Eventually.of_forall ht2_pt_bd)
  exact ht1_lp.add ht2_lp

private noncomputable def weakPartial_v_h
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (η : EuclN → ℝ) (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (j : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  DifferentialGeometry.Analysis.Sobolev.diffQuot
    (d := Module.finrank ℝ E) k (-h)
    (vTestPartialSummand (I := I) (M := M) D η k h j)

omit [NeZero (Module.finrank ℝ E)] in
private lemma weakPartial_v_h_memLp
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ} (hh : h ≠ 0)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α)
    (j : Fin (Module.finrank ℝ E)) :
    MemLp (weakPartial_v_h (I := I) (M := M) D η k h j) 2
      (volume : Measure EuclN) := by
  classical
  unfold weakPartial_v_h
  rw [tF_eq_tFE (I := I) (M := M) D hη_support_in_K_0 k j]
  have hnh : (-h) ≠ 0 := neg_ne_zero.mpr hh
  exact memLp_diffQuot_of_memLp_local
    (tFE_memLp_two (I := I) (M := M) D hK_0_compact hη hη_support k hh h_thick j)
    k hnh

omit [NeZero (Module.finrank ℝ E)] in
private lemma nirenbergTestFunction_uChart_memLp_cthickening
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E))
    {R₀ : ℝ} {h : ℝ} (hh : h ≠ 0) (hh_le : |h| ≤ R₀)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α) :
    MemLp (nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart) 2
      ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)) := by
  classical
  set F : EuclN → ℝ := fun z =>
    (η z)^2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart z with hF_def
  set F_ext : EuclN → ℝ := fun z =>
    (η z)^2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator D.uChart) z with hF_ext_def
  have hF_eq : F = F_ext := by
    funext z
    by_cases hz : z ∈ tsupport η
    · have hz_K_0 : z ∈ K_0 := hη_support_in_K_0 hz
      have hz_thick : z ∈ Metric.cthickening |h| K_0 :=
        Metric.self_subset_cthickening _ hz_K_0
      have hz_shift : z + h • EuclideanSpace.single k 1 ∈ Metric.cthickening |h| K_0 := by
        refine Metric.mem_cthickening_of_dist_le _ z |h| K_0 hz_K_0 ?_
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
        simp [Real.norm_eq_abs]
      have h_dq_u : DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h D.uChart z =
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h
            ((Metric.cthickening |h| K_0).indicator D.uChart) z := by
        by_cases hh_eq : h = 0
        · subst hh_eq
          simp [DifferentialGeometry.Analysis.Sobolev.diffQuot]
        · rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
            (d := Module.finrank ℝ E) k hh_eq]
          rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
            (d := Module.finrank ℝ E) k hh_eq]
          rw [Set.indicator_of_mem hz_shift, Set.indicator_of_mem hz_thick]
      change (η z)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h D.uChart z =
        (η z)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          ((Metric.cthickening |h| K_0).indicator D.uChart) z
      rw [h_dq_u]
    · have hηz : η z = 0 := image_eq_zero_of_notMem_tsupport hz
      change (η z)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h D.uChart z =
        (η z)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          ((Metric.cthickening |h| K_0).indicator D.uChart) z
      rw [show (η z)^2 = 0 from by rw [hηz]; ring]
      ring
  have hη_cont : Continuous η := hη.continuous
  obtain ⟨M_η, hM_η_nn, hM_η_bd⟩ : ∃ M_η : ℝ, 0 ≤ M_η ∧ ∀ x, |η x| ≤ M_η := by
    by_cases hSupport_empty : (tsupport η).Nonempty
    · obtain ⟨xMax, _hxMax_in, hxMax_max⟩ :=
        hη_support.exists_isMaxOn hSupport_empty hη_cont.abs.continuousOn
      refine ⟨|η xMax|, abs_nonneg _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport η
      · exact hxMax_max hx
      · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hηx, abs_zero]; exact abs_nonneg _
    · refine ⟨0, le_refl _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport η
      · exact absurd ⟨x, hx⟩ hSupport_empty
      · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hηx, abs_zero]
  have hu_ext_lp := uChart_indicator_memLp (I := I) (M := M) D
    hK_0_compact h_thick
  have hdq_u_ext_lp : MemLp
      (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        ((Metric.cthickening |h| K_0).indicator D.uChart)) 2
      (volume : Measure EuclN) :=
    memLp_diffQuot_of_memLp_local hu_ext_lp k hh
  have hF_ext_pt_bd : ∀ z, ‖F_ext z‖ ≤
      ‖M_η^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          ((Metric.cthickening |h| K_0).indicator D.uChart) z‖ := by
    intro z
    change ‖(η z)^2 * _‖ ≤ ‖M_η^2 * _‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ M_η^2)]
    have h_eta_sq : |(η z)^2| ≤ M_η^2 := by
      have h_abs : |η z| ≤ M_η := hM_η_bd z
      have h_eq : |(η z)^2| = (η z)^2 := abs_of_nonneg (sq_nonneg _)
      rw [h_eq]
      calc (η z)^2 = (|η z|)^2 := (sq_abs _).symm
        _ ≤ M_η^2 := pow_le_pow_left₀ (abs_nonneg _) h_abs 2
    exact mul_le_mul_of_nonneg_right h_eta_sq (abs_nonneg _)
  have hF_ext_aesm : AEStronglyMeasurable F_ext (volume : Measure EuclN) :=
    (hη_cont.pow 2).aestronglyMeasurable.mul hdq_u_ext_lp.aestronglyMeasurable
  have hF_ext_lp : MemLp F_ext 2 (volume : Measure EuclN) :=
    MemLp.mono (hdq_u_ext_lp.const_mul (M_η^2)) hF_ext_aesm
      (Filter.Eventually.of_forall hF_ext_pt_bd)
  have hF_lp : MemLp F 2 (volume : Measure EuclN) := by
    rw [hF_eq]; exact hF_ext_lp
  have hnh : (-h) ≠ 0 := neg_ne_zero.mpr hh
  have h_dq_F_lp : MemLp
      (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h) F) 2
      (volume : Measure EuclN) :=
    memLp_diffQuot_of_memLp_local hF_lp k hnh
  have h_restrict_lp : MemLp
      (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h) F) 2
      ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)) :=
    h_dq_F_lp.restrict _
  have h_test_eq : nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h) F := rfl
  rw [h_test_eq]
  exact h_restrict_lp


omit [NeZero (Module.finrank ℝ E)] in
theorem variational_identity_at_v_h_of_compact_support
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E))
    {R₀ : ℝ} {h : ℝ} (hh : h ≠ 0) (hh_le : |h| ≤ R₀)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in Metric.cthickening |h| K_0,
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              D.weakPartial i y *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k (-h)
                (fun z => (η z) ^ 2 *
                  DifferentialGeometry.Analysis.Sobolev.diffQuot
                    (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
                  2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
                    DifferentialGeometry.Analysis.Sobolev.diffQuot
                      (d := Module.finrank ℝ E) k h D.uChart z) y)
        ∂(volume : Measure EuclN)) +
      (∫ y in Metric.cthickening |h| K_0,
        densityOnEuclid (I := I) g α y * D.uChart y *
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart y
        ∂(volume : Measure EuclN)) =
      ∫ y in Metric.cthickening |h| K_0,
        densityOnEuclid (I := I) g α y * D.fChart y *
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart y
        ∂(volume : Measure EuclN) := by
  classical
  let _ : NeZero (Module.finrank ℝ E) :=
    ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt)⟩
  obtain ⟨δ, χ, hδ_pos, hχ_smooth, hχ_cs, hχ_nn, hχ_le_one,
    hχ_one_strong, hχ_support⟩ :=
    exists_chart_target_cutoff_strong (I := I) (M := M) (α := α)
      hK_0_compact hh_le h_thick
  have hχ_one : ∀ x ∈ Metric.cthickening |h| K_0, χ x = 1 := fun x hx =>
    chi_eq_one_on_cthickening hδ_pos hχ_one_strong hx
  have hχ_dx_zero : ∀ x ∈ Metric.cthickening |h| K_0, ∀ i,
      (fderiv ℝ χ x) (EuclideanSpace.single i 1) = 0 := fun x hx i =>
    fderiv_chi_zero_on_cthickening hδ_pos hχ_one_strong hx i
  obtain ⟨uSeq, hu_seq_smooth, hu_seq_cs, hu_seq_l2, hu_seq_grad_l2⟩ :=
    exists_smooth_uChart_approx (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_support
  have h_v_seq_l2 :
      Tendsto (fun n => eLpNorm (fun x =>
        nirenbergTestFunction (d := Module.finrank ℝ E) k h η (uSeq n) x -
        nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart x) 2
        ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)))
        atTop (𝓝 0) :=
    nirenbergTestFunction_seq_tendsto_eLpNorm (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_support hη hη_support k hh
      hχ_one hη_support_in_K_0 hu_seq_smooth hu_seq_cs hu_seq_l2
  have h_v_seq_grad_l2 : ∀ j : Fin (Module.finrank ℝ E),
      Tendsto (fun n => eLpNorm
        (fun y => (fderiv ℝ
          (nirenbergTestFunction (d := Module.finrank ℝ E) k h η
            (uSeq n)) y) (EuclideanSpace.single j 1) -
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k (-h)
            (fun z => (η z)^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
              2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h D.uChart z) y) 2
        ((volume : Measure EuclN).restrict
          (Metric.cthickening |h| K_0))) atTop (𝓝 0) := by
    intro j
    exact nirenbergTestFunction_seq_grad_tendsto_eLpNorm (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_support hη hη_support hK_0_compact hχ_one hχ_dx_zero
      hη_support_in_K_0 k hh hu_seq_smooth hu_seq_cs hu_seq_l2
      hu_seq_grad_l2 j
  set wpv : Fin (Module.finrank ℝ E) → EuclN → ℝ := fun j y =>
    DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k (-h)
      (fun z => (η z)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
        2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart z) y with hwpv_def
  have hv_h_lp : MemLp (nirenbergTestFunction (d := Module.finrank ℝ E)
      k h η D.uChart) 2
      ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)) :=
    nirenbergTestFunction_uChart_memLp_cthickening (I := I) (M := M) D
      hK_0_compact hη hη_support hη_support_in_K_0 k hh hh_le h_thick
  have h_wpv_eq_def : ∀ j : Fin (Module.finrank ℝ E),
      wpv j = weakPartial_v_h (I := I) (M := M) D η k h j := by
    intro j
    rfl
  have hv_h_grad_lp : ∀ j : Fin (Module.finrank ℝ E),
      MemLp (wpv j) 2
        ((volume : Measure EuclN).restrict (Metric.cthickening |h| K_0)) := by
    intro j
    rw [h_wpv_eq_def j]
    exact (weakPartial_v_h_memLp (I := I) (M := M) D
      hK_0_compact hη hη_support hη_support_in_K_0 k hh h_thick j).restrict _
  have h_v_seq_support : ∀ n : ℕ,
      tsupport (nirenbergTestFunction (d := Module.finrank ℝ E)
        k h η (uSeq n)) ⊆ Metric.cthickening |h| K_0 := fun n =>
    nirenbergTestFunction_tsupport_in_thickening (E := E) k h
      hη_support_in_K_0 (uSeq n)
  exact variational_identity_at_v_h (I := I) (M := M) D
    hK_0_compact hη hη_support k hh h_thick
    wpv hv_h_lp hv_h_grad_lp uSeq hu_seq_smooth h_v_seq_support
    h_v_seq_l2 h_v_seq_grad_l2


omit [NeZero (Module.finrank ℝ E)] in
theorem variational_identity_v_h_expanded_of_compact_support
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E))
    {R₀ : ℝ} {h : ℝ} (hh : h ≠ 0) (hh_le : |h| ≤ R₀)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in Metric.cthickening |h| K_0,
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              D.weakPartial i y *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k (-h)
                (fun z => (η z) ^ 2 *
                  DifferentialGeometry.Analysis.Sobolev.diffQuot
                    (d := Module.finrank ℝ E) k h (D.weakPartial j) z +
                  2 * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) *
                    DifferentialGeometry.Analysis.Sobolev.diffQuot
                      (d := Module.finrank ℝ E) k h D.uChart z) y)
        ∂(volume : Measure EuclN)) +
      (∫ y in Metric.cthickening |h| K_0,
        densityOnEuclid (I := I) g α y * D.uChart y *
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart y
        ∂(volume : Measure EuclN)) =
      ∫ y in Metric.cthickening |h| K_0,
        densityOnEuclid (I := I) g α y * D.fChart y *
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart y
        ∂(volume : Measure EuclN) :=
  variational_identity_at_v_h_of_compact_support (I := I) (M := M) D
    hK_0_compact hη hη_support hη_support_in_K_0 k hh hh_le h_thick

omit [NeZero (Module.finrank ℝ E)] in
private lemma diffQuot_weightedInvGram_weak_partial_expand
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} (α : M)
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (i : Fin (Module.finrank ℝ E)) (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (j : Fin (Module.finrank ℝ E)) (y : EuclN) :
    DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
          D.weakPartial i z) y =
      DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial i) y +
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
        D.weakPartial i y :=
  DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean.diffQuot_coeff_apply
    (d := Module.finrank ℝ E) k h
    (fun z => weightedInvGramOnEuclid (I := I) g α i j z) (D.weakPartial i) y

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma eta_sq_factor_zero_outside_tsupport
    {η : EuclN → ℝ} (A : EuclN → ℝ) {z : EuclN} (hz : z ∉ tsupport η) :
    (η z)^2 * A z = 0 := by
  have hηz : η z = 0 := image_eq_zero_of_notMem_tsupport hz
  rw [show (η z)^2 = 0 from by rw [hηz]; ring, zero_mul]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma two_eta_partial_factor_zero_outside_tsupport
    {η : EuclN → ℝ} (j : Fin (Module.finrank ℝ E))
    (B A : EuclN → ℝ) {z : EuclN} (hz : z ∉ tsupport η) :
    2 * B z * η z * (fderiv ℝ η z) (EuclideanSpace.single j 1) * A z = 0 := by
  have hηz : η z = 0 := image_eq_zero_of_notMem_tsupport hz
  rw [show (η z) = 0 from hηz]
  ring

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma integral_cthickening_eq_integral_K_0
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {h : ℝ}
    {η : EuclN → ℝ} (hη_support_in_K_0 : tsupport η ⊆ K_0)
    {f : EuclN → ℝ}
    (hf_zero_outside_tsupport : ∀ y, y ∉ tsupport η → f y = 0) :
    ∫ y in Metric.cthickening |h| K_0, f y ∂(volume : Measure EuclN) =
      ∫ y in K_0, f y ∂(volume : Measure EuclN) := by
  classical
  have h_thick_compact : IsCompact (Metric.cthickening |h| K_0) :=
    cthickening_K_0_isCompact (E := E) hK_0_compact
  have h_thick_meas : MeasurableSet (Metric.cthickening |h| K_0) :=
    h_thick_compact.measurableSet
  have hK_0_meas : MeasurableSet K_0 :=
    hK_0_compact.isClosed.measurableSet
  have hK_0_in_thick : K_0 ⊆ Metric.cthickening |h| K_0 :=
    Metric.self_subset_cthickening _
  have h_zero_outside_K_0 : ∀ y, y ∉ K_0 → f y = 0 := by
    intro y hy_not_K_0
    apply hf_zero_outside_tsupport
    intro hy_in_tsupp
    exact hy_not_K_0 (hη_support_in_K_0 hy_in_tsupp)
  have h_indicator_eq : (Metric.cthickening |h| K_0).indicator f =
      K_0.indicator f := by
    funext y
    by_cases hy_K_0 : y ∈ K_0
    · have hy_thick : y ∈ Metric.cthickening |h| K_0 := hK_0_in_thick hy_K_0
      rw [Set.indicator_of_mem hy_thick, Set.indicator_of_mem hy_K_0]
    · rw [Set.indicator_of_notMem hy_K_0]
      have hfy : f y = 0 := h_zero_outside_K_0 y hy_K_0
      by_cases hy_thick : y ∈ Metric.cthickening |h| K_0
      · rw [Set.indicator_of_mem hy_thick, hfy]
      · rw [Set.indicator_of_notMem hy_thick]
  have h_lhs_eq : ∫ y in Metric.cthickening |h| K_0, f y ∂(volume : Measure EuclN) =
      ∫ y, (Metric.cthickening |h| K_0).indicator f y ∂(volume : Measure EuclN) :=
    (MeasureTheory.integral_indicator h_thick_meas).symm
  have h_rhs_eq : ∫ y in K_0, f y ∂(volume : Measure EuclN) =
      ∫ y, K_0.indicator f y ∂(volume : Measure EuclN) :=
    (MeasureTheory.integral_indicator hK_0_meas).symm
  rw [h_lhs_eq, h_rhs_eq, h_indicator_eq]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma exists_uniform_bound_continuous_compactSupport
    {f : EuclN → ℝ} (hf_cont : Continuous f) (hf_cs : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  classical
  by_cases hSupport_empty : (tsupport f).Nonempty
  · obtain ⟨xMax, _hxMax_in, hxMax_max⟩ :=
      hf_cs.exists_isMaxOn hSupport_empty hf_cont.abs.continuousOn
    refine ⟨|f xMax|, abs_nonneg _, ?_⟩
    intro x
    by_cases hx : x ∈ tsupport f
    · exact hxMax_max hx
    · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hfx, abs_zero]; exact abs_nonneg _
  · refine ⟨0, le_refl _, ?_⟩
    intro x
    by_cases hx : x ∈ tsupport f
    · exact absurd ⟨x, hx⟩ hSupport_empty
    · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hfx, abs_zero]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma exists_uniform_bound_on_compact
    {f : EuclN → ℝ} {K : Set EuclN} (hf_cont : ContinuousOn f K)
    (hK_compact : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, |f x| ≤ M := by
  classical
  by_cases hK_empty : K = ∅
  · refine ⟨0, le_refl _, ?_⟩
    intro x hx
    rw [hK_empty] at hx
    exact absurd hx (Set.notMem_empty x)
  have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
  have h_abs_cont : ContinuousOn (fun x => |f x|) K := hf_cont.abs
  obtain ⟨xMax, _hxMax_in, h_max_eq⟩ := hK_compact.exists_isMaxOn hKne h_abs_cont
  refine ⟨|f xMax|, abs_nonneg _, fun x hx => h_max_eq hx⟩

omit [NeZero (Module.finrank ℝ E)] in
private lemma weakPartial_memLp_K_0
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (i : Fin (Module.finrank ℝ E))
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    (hK_0_in : K_0 ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp (D.weakPartial i) 2 ((volume : Measure EuclN).restrict K_0) :=
  D.weak_partial_locally_memLp i K_0 hK_0_compact hK_0_in

omit [NeZero (Module.finrank ℝ E)] in
private lemma diffQuot_weakPartial_memLp_K_0
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (i : Fin (Module.finrank ℝ E))
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ} (hh : h ≠ 0)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α) :
    MemLp (DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h (D.weakPartial i)) 2
      ((volume : Measure EuclN).restrict K_0) := by
  classical
  set wp_i_ext : EuclN → ℝ :=
    (Metric.cthickening |h| K_0).indicator (D.weakPartial i) with hwp_i_ext_def
  have hwp_i_ext_lp : MemLp wp_i_ext 2 (volume : Measure EuclN) :=
    weakPartial_indicator_memLp (I := I) (M := M) D hK_0_compact h_thick i
  have hdq_wp_i_ext_lp : MemLp
      (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h wp_i_ext) 2
      (volume : Measure EuclN) :=
    memLp_diffQuot_of_memLp_local hwp_i_ext_lp k hh
  have hdq_wp_i_ext_lp_restrict : MemLp
      (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h wp_i_ext) 2
      ((volume : Measure EuclN).restrict K_0) :=
    hdq_wp_i_ext_lp.restrict K_0
  have h_pt_eq : ∀ y ∈ K_0,
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial i) y =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h wp_i_ext y := by
    intro y hy_K_0
    have hy_thick : y ∈ Metric.cthickening |h| K_0 :=
      Metric.self_subset_cthickening _ hy_K_0
    have hy_shift : y + h • EuclideanSpace.single k 1 ∈ Metric.cthickening |h| K_0 := by
      refine Metric.mem_cthickening_of_dist_le _ y |h| K_0 hy_K_0 ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      simp [Real.norm_eq_abs]
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
      (d := Module.finrank ℝ E) k hh]
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
      (d := Module.finrank ℝ E) k hh]
    change (D.weakPartial i (y + h • EuclideanSpace.single k 1) -
        D.weakPartial i y) / h =
      (wp_i_ext (y + h • EuclideanSpace.single k 1) - wp_i_ext y) / h
    rw [show wp_i_ext (y + h • EuclideanSpace.single k 1) =
        D.weakPartial i (y + h • EuclideanSpace.single k 1) from
        Set.indicator_of_mem hy_shift _,
      show wp_i_ext y = D.weakPartial i y from
        Set.indicator_of_mem hy_thick _]
  have hK_0_meas : MeasurableSet K_0 := hK_0_compact.isClosed.measurableSet
  have h_ae_eq :
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h wp_i_ext =ᵐ[
        (volume : Measure EuclN).restrict K_0]
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial i) := by
    refine (MeasureTheory.ae_restrict_iff' hK_0_meas).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro y hy
    exact (h_pt_eq y hy).symm
  exact MemLp.ae_eq h_ae_eq hdq_wp_i_ext_lp_restrict

omit [NeZero (Module.finrank ℝ E)] in
private lemma diffQuot_uChart_memLp_K_0
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    (k : Fin (Module.finrank ℝ E))
    {h : ℝ} (hh : h ≠ 0)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α) :
    MemLp (DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h D.uChart) 2
      ((volume : Measure EuclN).restrict K_0) := by
  classical
  set u_ext : EuclN → ℝ :=
    (Metric.cthickening |h| K_0).indicator D.uChart with hu_ext_def
  have hu_ext_lp : MemLp u_ext 2 (volume : Measure EuclN) :=
    uChart_indicator_memLp (I := I) (M := M) D hK_0_compact h_thick
  have hdq_u_ext_lp : MemLp
      (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h u_ext) 2
      (volume : Measure EuclN) :=
    memLp_diffQuot_of_memLp_local hu_ext_lp k hh
  have hdq_u_ext_lp_restrict : MemLp
      (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h u_ext) 2
      ((volume : Measure EuclN).restrict K_0) :=
    hdq_u_ext_lp.restrict K_0
  have h_pt_eq : ∀ y ∈ K_0,
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart y =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h u_ext y := by
    intro y hy_K_0
    have hy_thick : y ∈ Metric.cthickening |h| K_0 :=
      Metric.self_subset_cthickening _ hy_K_0
    have hy_shift : y + h • EuclideanSpace.single k 1 ∈ Metric.cthickening |h| K_0 := by
      refine Metric.mem_cthickening_of_dist_le _ y |h| K_0 hy_K_0 ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      simp [Real.norm_eq_abs]
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
      (d := Module.finrank ℝ E) k hh]
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
      (d := Module.finrank ℝ E) k hh]
    change (D.uChart (y + h • EuclideanSpace.single k 1) - D.uChart y) / h =
      (u_ext (y + h • EuclideanSpace.single k 1) - u_ext y) / h
    rw [show u_ext (y + h • EuclideanSpace.single k 1) =
        D.uChart (y + h • EuclideanSpace.single k 1) from
        Set.indicator_of_mem hy_shift _,
      show u_ext y = D.uChart y from
        Set.indicator_of_mem hy_thick _]
  have hK_0_meas : MeasurableSet K_0 := hK_0_compact.isClosed.measurableSet
  have h_ae_eq :
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h u_ext =ᵐ[
        (volume : Measure EuclN).restrict K_0]
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart := by
    refine (MeasureTheory.ae_restrict_iff' hK_0_meas).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro y hy
    exact (h_pt_eq y hy).symm
  exact MemLp.ae_eq h_ae_eq hdq_u_ext_lp_restrict


omit [NeZero (Module.finrank ℝ E)] in
private lemma translate_weightedInvGramOnEuclid_continuousOn_K_0
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E))
    {K_0 : Set EuclN} (k : Fin (Module.finrank ℝ E))
    {R₀ : ℝ} {h : ℝ} (_hh_le : |h| ≤ R₀)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α) :
    ContinuousOn (DifferentialGeometry.Analysis.Sobolev.translate
      (d := Module.finrank ℝ E) k h
      (fun y => weightedInvGramOnEuclid (I := I) g α i j y)) K_0 := by
  classical
  have h_w_cont : ContinuousOn (weightedInvGramOnEuclid (I := I) g α i j)
      (chartTargetEuclid (I := I) (M := M) α) :=
    (weightedInvGramOnEuclid_contDiffOn (I := I) g α i j).continuousOn
  have h_translate_cont : Continuous
      (fun y : EuclN => y + h • EuclideanSpace.single k 1) :=
    continuous_id.add continuous_const
  have h_maps : MapsTo (fun y : EuclN => y + h • EuclideanSpace.single k 1) K_0
      (chartTargetEuclid (I := I) (M := M) α) := by
    intro y hy_K_0
    have h_in_thick : y + h • EuclideanSpace.single k 1 ∈
        Metric.cthickening |h| K_0 := by
      refine Metric.mem_cthickening_of_dist_le _ y |h| K_0 hy_K_0 ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      simp [Real.norm_eq_abs]
    exact h_thick h_in_thick
  exact h_w_cont.comp h_translate_cont.continuousOn h_maps

omit [NeZero (Module.finrank ℝ E)] in
private lemma diffQuot_weightedInvGramOnEuclid_continuousOn_K_0
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E))
    {K_0 : Set EuclN} (k : Fin (Module.finrank ℝ E))
    {R₀ : ℝ} {h : ℝ} (hh_le : |h| ≤ R₀)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α) :
    ContinuousOn (DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h
      (fun y => weightedInvGramOnEuclid (I := I) g α i j y)) K_0 := by
  classical
  by_cases hh : h = 0
  · subst hh
    have h_dq_zero : DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k 0
        (fun y => weightedInvGramOnEuclid (I := I) g α i j y) =
        (fun _ : EuclN => (0 : ℝ)) := by
      funext x
      simp [DifferentialGeometry.Analysis.Sobolev.diffQuot]
    rw [h_dq_zero]
    exact continuousOn_const
  have h_dq_eq : DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h
      (fun y => weightedInvGramOnEuclid (I := I) g α i j y) =
      fun y => (weightedInvGramOnEuclid (I := I) g α i j
        (y + h • EuclideanSpace.single k 1) -
        weightedInvGramOnEuclid (I := I) g α i j y) / h := by
    funext y
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
      (d := Module.finrank ℝ E) k hh]
  rw [h_dq_eq]
  have h_translate_cont :=
    translate_weightedInvGramOnEuclid_continuousOn_K_0 (I := I) (M := M)
      g α i j (k := k) (h := h) hh_le h_thick
  have h_w_cont : ContinuousOn (weightedInvGramOnEuclid (I := I) g α i j)
      (chartTargetEuclid (I := I) (M := M) α) :=
    (weightedInvGramOnEuclid_contDiffOn (I := I) g α i j).continuousOn
  have hK_0_in : K_0 ⊆ chartTargetEuclid (I := I) (M := M) α := by
    intro y hy
    exact h_thick (Metric.self_subset_cthickening _ hy)
  have h_w_cont_K_0 : ContinuousOn (weightedInvGramOnEuclid (I := I) g α i j) K_0 :=
    h_w_cont.mono hK_0_in
  exact (h_translate_cont.sub h_w_cont_K_0).div_const h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma integrable_bdd_bdd_L2_L2
    {c bdd_factor F1 F2 : EuclN → ℝ}
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    (h_c_cont : ContinuousOn c K_0)
    (h_bdd_cont : Continuous bdd_factor)
    (hF1_lp : MemLp F1 2 ((volume : Measure EuclN).restrict K_0))
    (hF2_lp : MemLp F2 2 ((volume : Measure EuclN).restrict K_0)) :
    Integrable (fun y => c y * bdd_factor y * F1 y * F2 y)
      ((volume : Measure EuclN).restrict K_0) := by
  classical
  let _ : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := by
    constructor
    rw [show (1 : ℝ≥0∞)⁻¹ = 1 from inv_one]
    rw [ENNReal.inv_two_add_inv_two]
  have hK_0_meas : MeasurableSet K_0 := hK_0_compact.isClosed.measurableSet
  obtain ⟨M_c, _hM_c_nn, hM_c_bd⟩ :=
    exists_uniform_bound_on_compact h_c_cont hK_0_compact
  obtain ⟨M_b, _hM_b_nn, hM_b_bd⟩ :=
    exists_uniform_bound_on_compact h_bdd_cont.continuousOn hK_0_compact
  have h_F1F2_int : Integrable (fun y => F1 y * F2 y)
      ((volume : Measure EuclN).restrict K_0) := by
    have h := MemLp.integrable_mul (μ :=
      (volume : Measure EuclN).restrict K_0)
      (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) hF1_lp hF2_lp
    exact h.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h_bdd_aesm : AEStronglyMeasurable bdd_factor
      ((volume : Measure EuclN).restrict K_0) :=
    h_bdd_cont.aestronglyMeasurable.mono_measure
      (MeasureTheory.Measure.restrict_le_self)
  have h_c_aesm : AEStronglyMeasurable c
      ((volume : Measure EuclN).restrict K_0) :=
    h_c_cont.aestronglyMeasurable_of_isCompact hK_0_compact hK_0_meas
  have h_c_b_aesm : AEStronglyMeasurable (fun y => c y * bdd_factor y)
      ((volume : Measure EuclN).restrict K_0) :=
    h_c_aesm.mul h_bdd_aesm
  have h_c_b_bound : ∀ᵐ y ∂((volume : Measure EuclN).restrict K_0),
      ‖c y * bdd_factor y‖ ≤ M_c * M_b := by
    rw [ae_restrict_iff' hK_0_meas]
    refine Filter.Eventually.of_forall ?_
    intro y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM_c_bd y hy) (hM_b_bd y (by trivial))
      (abs_nonneg _) (le_trans (abs_nonneg _) (hM_c_bd y hy))
  have h_combine : Integrable (fun y =>
      c y * bdd_factor y * (F1 y * F2 y))
      ((volume : Measure EuclN).restrict K_0) :=
    h_F1F2_int.bdd_mul h_c_b_aesm h_c_b_bound
  have h_eq : (fun y => c y * bdd_factor y * F1 y * F2 y) =
      (fun y => c y * bdd_factor y * (F1 y * F2 y)) := by
    funext y; ring
  rw [h_eq]
  exact h_combine

omit [NeZero (Module.finrank ℝ E)] in
private lemma translatedCoeff_cutoffSq_diffQuotPartial_diffQuotPartial_integrable_K_0
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (k : Fin (Module.finrank ℝ E))
    {R₀ : ℝ} {h : ℝ} (hh : h ≠ 0) (hh_le : |h| ≤ R₀)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α)
    (i j : Fin (Module.finrank ℝ E)) :
    Integrable (fun y =>
      DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
      (η y) ^ 2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial i) y *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial j) y)
      ((volume : Measure EuclN).restrict K_0) := by
  have h_τw_cont := translate_weightedInvGramOnEuclid_continuousOn_K_0
    (I := I) (M := M) g α i j (k := k) (h := h) hh_le h_thick
  have hη_sq_cont : Continuous (fun y : EuclN => (η y) ^ 2) :=
    hη.continuous.pow 2
  have hdq_wp_i_lp := diffQuot_weakPartial_memLp_K_0 (I := I) (M := M) D i
    hK_0_compact k hh h_thick
  have hdq_wp_j_lp := diffQuot_weakPartial_memLp_K_0 (I := I) (M := M) D j
    hK_0_compact k hh h_thick
  exact integrable_bdd_bdd_L2_L2 hK_0_compact h_τw_cont hη_sq_cont
    hdq_wp_i_lp hdq_wp_j_lp

omit [NeZero (Module.finrank ℝ E)] in
private lemma translatedCoeff_cutoffDeriv_diffQuotPartial_diffQuotUChart_integrable_K_0
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (k : Fin (Module.finrank ℝ E))
    {R₀ : ℝ} {h : ℝ} (hh : h ≠ 0) (hh_le : |h| ≤ R₀)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α)
    (i j : Fin (Module.finrank ℝ E)) :
    Integrable (fun y =>
      2 *
      DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
      η y * ((fderiv ℝ η y) (EuclideanSpace.single j 1)) *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial i) y *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart y)
      ((volume : Measure EuclN).restrict K_0) := by
  classical
  have h_τw_cont := translate_weightedInvGramOnEuclid_continuousOn_K_0
    (I := I) (M := M) g α i j (k := k) (h := h) hh_le h_thick
  have h_top_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by decide
  have hη_factor_cont : Continuous (fun y : EuclN =>
      (2 : ℝ) * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1)) :=
    (continuous_const.mul hη.continuous).mul
      ((hη.continuous_fderiv h_top_ne_zero).clm_apply continuous_const)
  have hdq_wp_i_lp := diffQuot_weakPartial_memLp_K_0 (I := I) (M := M) D i
    hK_0_compact k hh h_thick
  have hdq_u_lp := diffQuot_uChart_memLp_K_0 (I := I) (M := M) D
    hK_0_compact k hh h_thick
  have h_int := integrable_bdd_bdd_L2_L2 hK_0_compact h_τw_cont hη_factor_cont
    hdq_wp_i_lp hdq_u_lp
  have h_eq : (fun y =>
      DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
      ((2 : ℝ) * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1)) *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial i) y *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart y) =
    (fun y =>
      2 *
      DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
      η y * ((fderiv ℝ η y) (EuclideanSpace.single j 1)) *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial i) y *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart y) := by
    funext y; ring
  rw [← h_eq]
  exact h_int

omit [NeZero (Module.finrank ℝ E)] in
private lemma diffQuotCoeff_cutoffSq_partial_diffQuotPartial_integrable_K_0
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    (hK_0_in : K_0 ⊆ chartTargetEuclid (I := I) (M := M) α)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (k : Fin (Module.finrank ℝ E))
    {R₀ : ℝ} {h : ℝ} (hh : h ≠ 0) (hh_le : |h| ≤ R₀)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α)
    (i j : Fin (Module.finrank ℝ E)) :
    Integrable (fun y =>
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
      (η y) ^ 2 *
      D.weakPartial i y *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial j) y)
      ((volume : Measure EuclN).restrict K_0) := by
  have h_dqw_cont := diffQuot_weightedInvGramOnEuclid_continuousOn_K_0
    (I := I) (M := M) g α i j (k := k) (h := h) hh_le h_thick
  have hη_sq_cont : Continuous (fun y : EuclN => (η y) ^ 2) :=
    hη.continuous.pow 2
  have hwp_i_lp := weakPartial_memLp_K_0 (I := I) (M := M) D i
    hK_0_compact hK_0_in
  have hdq_wp_j_lp := diffQuot_weakPartial_memLp_K_0 (I := I) (M := M) D j
    hK_0_compact k hh h_thick
  exact integrable_bdd_bdd_L2_L2 hK_0_compact h_dqw_cont hη_sq_cont
    hwp_i_lp hdq_wp_j_lp

omit [NeZero (Module.finrank ℝ E)] in
private lemma diffQuotCoeff_cutoffDeriv_partial_diffQuotUChart_integrable_K_0
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    (hK_0_in : K_0 ⊆ chartTargetEuclid (I := I) (M := M) α)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (k : Fin (Module.finrank ℝ E))
    {R₀ : ℝ} {h : ℝ} (hh : h ≠ 0) (hh_le : |h| ≤ R₀)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α)
    (i j : Fin (Module.finrank ℝ E)) :
    Integrable (fun y =>
      2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
      η y * ((fderiv ℝ η y) (EuclideanSpace.single j 1)) *
      D.weakPartial i y *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart y)
      ((volume : Measure EuclN).restrict K_0) := by
  classical
  have h_dqw_cont := diffQuot_weightedInvGramOnEuclid_continuousOn_K_0
    (I := I) (M := M) g α i j (k := k) (h := h) hh_le h_thick
  have h_top_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by decide
  have hη_factor_cont : Continuous (fun y : EuclN =>
      (2 : ℝ) * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1)) :=
    (continuous_const.mul hη.continuous).mul
      ((hη.continuous_fderiv h_top_ne_zero).clm_apply continuous_const)
  have hwp_i_lp := weakPartial_memLp_K_0 (I := I) (M := M) D i
    hK_0_compact hK_0_in
  have hdq_u_lp := diffQuot_uChart_memLp_K_0 (I := I) (M := M) D
    hK_0_compact k hh h_thick
  have h_int := integrable_bdd_bdd_L2_L2 hK_0_compact h_dqw_cont hη_factor_cont
    hwp_i_lp hdq_u_lp
  have h_eq : (fun y =>
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
      ((2 : ℝ) * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1)) *
      D.weakPartial i y *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart y) =
    (fun y =>
      2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
      η y * ((fderiv ℝ η y) (EuclideanSpace.single j 1)) *
      D.weakPartial i y *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart y) := by
    funext y; ring
  rw [← h_eq]
  exact h_int


omit [NeZero (Module.finrank ℝ E)] in
private lemma principal_post_ibp_integral_eq_symbolic
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    (hK_0_in : K_0 ⊆ chartTargetEuclid (I := I) (M := M) α)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (_hη_support : HasCompactSupport η)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E))
    {R₀ : ℝ} {h : ℝ} (hh : h ≠ 0) (hh_le : |h| ≤ R₀)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α) :
    ∫ y in Metric.cthickening |h| K_0,
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h
              (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
                D.weakPartial i z) y *
            ((η y) ^ 2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
              2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h D.uChart y))
        ∂(volume : Measure EuclN) =
      principalTermChartBilinear (I := I) (M := M) D K_0 η k h
        + cross1TermChartBilinear (I := I) (M := M) D K_0 η k h
        + cross2TermChartBilinear (I := I) (M := M) D K_0 η k h
        + cross3TermChartBilinear (I := I) (M := M) D K_0 η k h := by
  classical
  set T1 : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → EuclN → ℝ :=
    fun i j y => DifferentialGeometry.Analysis.Sobolev.translate
      (d := Module.finrank ℝ E) k h
      (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
      (η y) ^ 2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial i) y *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial j) y with hT1_def
  set T2 : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → EuclN → ℝ :=
    fun i j y => 2 *
      DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
      η y * ((fderiv ℝ η y) (EuclideanSpace.single j 1)) *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial i) y *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart y with hT2_def
  set T3 : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → EuclN → ℝ :=
    fun i j y => DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h
      (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
      (η y) ^ 2 *
      D.weakPartial i y *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial j) y with hT3_def
  set T4 : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → EuclN → ℝ :=
    fun i j y => 2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
      η y * ((fderiv ℝ η y) (EuclideanSpace.single j 1)) *
      D.weakPartial i y *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart y with hT4_def
  set LHS_ij : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → EuclN → ℝ :=
    fun i j y => DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
          D.weakPartial i z) y *
      ((η y) ^ 2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
        2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart y) with hLHS_def
  have h_pointwise_expand : ∀ i j y,
      LHS_ij i j y = T1 i j y + T2 i j y + T3 i j y + T4 i j y := by
    intro i j y
    change DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
          D.weakPartial i z) y *
      ((η y) ^ 2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
        2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart y) =
      T1 i j y + T2 i j y + T3 i j y + T4 i j y
    rw [diffQuot_weightedInvGram_weak_partial_expand (I := I) (M := M)
      α D i k h j y]
    change (DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial i) y +
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
        D.weakPartial i y) *
      ((η y) ^ 2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
        2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart y) =
      (DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
      (η y) ^ 2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial i) y *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial j) y) +
      (2 *
      DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
      η y * ((fderiv ℝ η y) (EuclideanSpace.single j 1)) *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial i) y *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart y) +
      (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
      (η y) ^ 2 *
      D.weakPartial i y *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial j) y) +
      (2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
      η y * ((fderiv ℝ η y) (EuclideanSpace.single j 1)) *
      D.weakPartial i y *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart y)
    ring
  have h_sum_expand : ∀ y, (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E), LHS_ij i j y) =
      (∑ i, ∑ j, T1 i j y) + (∑ i, ∑ j, T2 i j y) +
      (∑ i, ∑ j, T3 i j y) + (∑ i, ∑ j, T4 i j y) := by
    intro y
    have h_per_ij : ∀ i, (∑ j : Fin (Module.finrank ℝ E), LHS_ij i j y) =
        (∑ j, T1 i j y) + (∑ j, T2 i j y) + (∑ j, T3 i j y) + (∑ j, T4 i j y) := by
      intro i
      rw [show (fun (j : Fin (Module.finrank ℝ E)) => LHS_ij i j y) =
          (fun j => T1 i j y + T2 i j y + T3 i j y + T4 i j y) from
          funext (fun j => h_pointwise_expand i j y)]
      simp [Finset.sum_add_distrib]
    rw [show (fun (i : Fin (Module.finrank ℝ E)) =>
        ∑ j : Fin (Module.finrank ℝ E), LHS_ij i j y) =
        (fun i => (∑ j, T1 i j y) + (∑ j, T2 i j y) +
          (∑ j, T3 i j y) + (∑ j, T4 i j y)) from
        funext h_per_ij]
    simp [Finset.sum_add_distrib]
  have h_int_expand :
      ∫ y in Metric.cthickening |h| K_0,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E), LHS_ij i j y)
          ∂(volume : Measure EuclN) =
      ∫ y in Metric.cthickening |h| K_0,
          ((∑ i, ∑ j, T1 i j y) + (∑ i, ∑ j, T2 i j y) +
          (∑ i, ∑ j, T3 i j y) + (∑ i, ∑ j, T4 i j y))
          ∂(volume : Measure EuclN) := by
    refine integral_congr_ae ?_
    refine Filter.Eventually.of_forall ?_
    intro y
    exact h_sum_expand y
  have h_T_zero : ∀ y ∉ tsupport η,
      ((∑ i, ∑ j, T1 i j y) + (∑ i, ∑ j, T2 i j y) +
      (∑ i, ∑ j, T3 i j y) + (∑ i, ∑ j, T4 i j y)) = 0 := by
    intro y hy
    have hηy : η y = 0 := image_eq_zero_of_notMem_tsupport hy
    have h1 : ∀ i j, T1 i j y = 0 := by
      intro i j
      change DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
      (η y) ^ 2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial i) y *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial j) y = 0
      rw [show (η y) ^ 2 = 0 from by rw [hηy]; ring]
      ring
    have h2 : ∀ i j, T2 i j y = 0 := by
      intro i j
      change 2 *
        DifferentialGeometry.Analysis.Sobolev.translate
          (d := Module.finrank ℝ E) k h
          (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
        η y * ((fderiv ℝ η y) (EuclideanSpace.single j 1)) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial i) y *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h D.uChart y = 0
      rw [show η y = 0 from hηy]
      ring
    have h3 : ∀ i j, T3 i j y = 0 := by
      intro i j
      change DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
      (η y) ^ 2 *
      D.weakPartial i y *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial j) y = 0
      rw [show (η y) ^ 2 = 0 from by rw [hηy]; ring]
      ring
    have h4 : ∀ i j, T4 i j y = 0 := by
      intro i j
      change 2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun z => weightedInvGramOnEuclid (I := I) g α i j z) y *
        η y * ((fderiv ℝ η y) (EuclideanSpace.single j 1)) *
        D.weakPartial i y *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h D.uChart y = 0
      rw [show η y = 0 from hηy]
      ring
    rw [show (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), T1 i j y) = 0 from by
        apply Finset.sum_eq_zero; intros i _
        apply Finset.sum_eq_zero; intros j _
        exact h1 i j]
    rw [show (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), T2 i j y) = 0 from by
        apply Finset.sum_eq_zero; intros i _
        apply Finset.sum_eq_zero; intros j _
        exact h2 i j]
    rw [show (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), T3 i j y) = 0 from by
        apply Finset.sum_eq_zero; intros i _
        apply Finset.sum_eq_zero; intros j _
        exact h3 i j]
    rw [show (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), T4 i j y) = 0 from by
        apply Finset.sum_eq_zero; intros i _
        apply Finset.sum_eq_zero; intros j _
        exact h4 i j]
    ring
  have h_thick_to_K_0 :
      ∫ y in Metric.cthickening |h| K_0,
          ((∑ i, ∑ j, T1 i j y) + (∑ i, ∑ j, T2 i j y) +
          (∑ i, ∑ j, T3 i j y) + (∑ i, ∑ j, T4 i j y))
          ∂(volume : Measure EuclN) =
      ∫ y in K_0,
          ((∑ i, ∑ j, T1 i j y) + (∑ i, ∑ j, T2 i j y) +
          (∑ i, ∑ j, T3 i j y) + (∑ i, ∑ j, T4 i j y))
          ∂(volume : Measure EuclN) :=
    integral_cthickening_eq_integral_K_0 (E := E) hK_0_compact
      hη_support_in_K_0 h_T_zero
  have hT1_ij_int : ∀ i j, Integrable (T1 i j)
      ((volume : Measure EuclN).restrict K_0) := fun i j =>
    translatedCoeff_cutoffSq_diffQuotPartial_diffQuotPartial_integrable_K_0 (I := I) (M := M) D
      hK_0_compact hη k hh hh_le
      h_thick i j
  have hT2_ij_int : ∀ i j, Integrable (T2 i j)
      ((volume : Measure EuclN).restrict K_0) := fun i j =>
    translatedCoeff_cutoffDeriv_diffQuotPartial_diffQuotUChart_integrable_K_0 (I := I) (M := M) D
      hK_0_compact hη k hh hh_le
      h_thick i j
  have hT3_ij_int : ∀ i j, Integrable (T3 i j)
      ((volume : Measure EuclN).restrict K_0) := fun i j =>
    diffQuotCoeff_cutoffSq_partial_diffQuotPartial_integrable_K_0 (I := I) (M := M) D hK_0_compact
      hK_0_in hη k hh hh_le
      h_thick i j
  have hT4_ij_int : ∀ i j, Integrable (T4 i j)
      ((volume : Measure EuclN).restrict K_0) := fun i j =>
    diffQuotCoeff_cutoffDeriv_partial_diffQuotUChart_integrable_K_0 (I := I) (M := M) D hK_0_compact
      hK_0_in hη k hh hh_le
      h_thick i j
  have hT1_sum_int : Integrable (fun y => ∑ i, ∑ j, T1 i j y)
      ((volume : Measure EuclN).restrict K_0) := by
    refine integrable_finsetSum _ ?_
    intro i _
    exact integrable_finsetSum _ (fun j _ => hT1_ij_int i j)
  have hT2_sum_int : Integrable (fun y => ∑ i, ∑ j, T2 i j y)
      ((volume : Measure EuclN).restrict K_0) := by
    refine integrable_finsetSum _ ?_
    intro i _
    exact integrable_finsetSum _ (fun j _ => hT2_ij_int i j)
  have hT3_sum_int : Integrable (fun y => ∑ i, ∑ j, T3 i j y)
      ((volume : Measure EuclN).restrict K_0) := by
    refine integrable_finsetSum _ ?_
    intro i _
    exact integrable_finsetSum _ (fun j _ => hT3_ij_int i j)
  have hT4_sum_int : Integrable (fun y => ∑ i, ∑ j, T4 i j y)
      ((volume : Measure EuclN).restrict K_0) := by
    refine integrable_finsetSum _ ?_
    intro i _
    exact integrable_finsetSum _ (fun j _ => hT4_ij_int i j)
  have h_split :
      ∫ y in K_0,
          ((∑ i, ∑ j, T1 i j y) + (∑ i, ∑ j, T2 i j y) +
          (∑ i, ∑ j, T3 i j y) + (∑ i, ∑ j, T4 i j y))
          ∂(volume : Measure EuclN) =
      ∫ y in K_0, (∑ i, ∑ j, T1 i j y) ∂(volume : Measure EuclN) +
      ∫ y in K_0, (∑ i, ∑ j, T2 i j y) ∂(volume : Measure EuclN) +
      ∫ y in K_0, (∑ i, ∑ j, T3 i j y) ∂(volume : Measure EuclN) +
      ∫ y in K_0, (∑ i, ∑ j, T4 i j y) ∂(volume : Measure EuclN) := by
    have hT12_int : Integrable (fun y => (∑ i, ∑ j, T1 i j y) +
        (∑ i, ∑ j, T2 i j y)) ((volume : Measure EuclN).restrict K_0) :=
      hT1_sum_int.add hT2_sum_int
    have hT123_int : Integrable (fun y => (∑ i, ∑ j, T1 i j y) +
        (∑ i, ∑ j, T2 i j y) + (∑ i, ∑ j, T3 i j y))
        ((volume : Measure EuclN).restrict K_0) :=
      hT12_int.add hT3_sum_int
    rw [integral_add hT123_int hT4_sum_int]
    rw [integral_add hT12_int hT3_sum_int]
    rw [integral_add hT1_sum_int hT2_sum_int]
  have h_principalTerm : ∫ y in K_0, (∑ i, ∑ j, T1 i j y)
      ∂(volume : Measure EuclN) =
      principalTermChartBilinear (I := I) (M := M) D K_0 η k h := by
    rfl
  have h_cross1 : ∫ y in K_0, (∑ i, ∑ j, T2 i j y)
      ∂(volume : Measure EuclN) =
      cross1TermChartBilinear (I := I) (M := M) D K_0 η k h := by
    rw [show (fun y : EuclN => ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E), T2 i j y) =
        (fun y => ∑ i : Fin (Module.finrank ℝ E),
          (fun y' => ∑ j : Fin (Module.finrank ℝ E), T2 i j y') y) from rfl]
    rw [integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hT2_ij_int i j))]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [show (fun y' : EuclN => ∑ j : Fin (Module.finrank ℝ E), T2 i j y') =
        (fun y' => ∑ j : Fin (Module.finrank ℝ E), (fun y'' => T2 i j y'') y')
        from rfl]
    rw [integral_finsetSum _ (fun j _ => hT2_ij_int i j)]
  have h_cross2 : ∫ y in K_0, (∑ i, ∑ j, T3 i j y)
      ∂(volume : Measure EuclN) =
      cross2TermChartBilinear (I := I) (M := M) D K_0 η k h := by
    rw [show (fun y : EuclN => ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E), T3 i j y) =
        (fun y => ∑ i : Fin (Module.finrank ℝ E),
          (fun y' => ∑ j : Fin (Module.finrank ℝ E), T3 i j y') y) from rfl]
    rw [integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hT3_ij_int i j))]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [show (fun y' : EuclN => ∑ j : Fin (Module.finrank ℝ E), T3 i j y') =
        (fun y' => ∑ j : Fin (Module.finrank ℝ E), (fun y'' => T3 i j y'') y')
        from rfl]
    rw [integral_finsetSum _ (fun j _ => hT3_ij_int i j)]
  have h_cross3 : ∫ y in K_0, (∑ i, ∑ j, T4 i j y)
      ∂(volume : Measure EuclN) =
      cross3TermChartBilinear (I := I) (M := M) D K_0 η k h := by
    rw [show (fun y : EuclN => ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E), T4 i j y) =
        (fun y => ∑ i : Fin (Module.finrank ℝ E),
          (fun y' => ∑ j : Fin (Module.finrank ℝ E), T4 i j y') y) from rfl]
    rw [integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hT4_ij_int i j))]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [show (fun y' : EuclN => ∑ j : Fin (Module.finrank ℝ E), T4 i j y') =
        (fun y' => ∑ j : Fin (Module.finrank ℝ E), (fun y'' => T4 i j y'') y')
        from rfl]
    rw [integral_finsetSum _ (fun j _ => hT4_ij_int i j)]
  rw [h_int_expand, h_thick_to_K_0, h_split, h_principalTerm, h_cross1,
    h_cross2, h_cross3]


omit [NeZero (Module.finrank ℝ E)] in
theorem variational_identity_after_product_rule_of_compact_support
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    (hK_0_in : K_0 ⊆ chartTargetEuclid (I := I) (M := M) α)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E))
    {R₀ : ℝ} {h : ℝ} (hh : h ≠ 0) (hh_le : |h| ≤ R₀)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α) :
    principalTermChartBilinear (I := I) (M := M) D K_0 η k h
      + cross1TermChartBilinear (I := I) (M := M) D K_0 η k h
      + cross2TermChartBilinear (I := I) (M := M) D K_0 η k h
      + cross3TermChartBilinear (I := I) (M := M) D K_0 η k h
      + fTermChartBilinear (I := I) (M := M) D K_0 η k h
      = cTermChartBilinear (I := I) (M := M) D K_0 η k h := by
  classical
  have h_after_ibp_eq :=
    variational_identity_after_ibp_of_compact_support (I := I) (M := M) D
      hK_0_compact hη hη_support hη_support_in_K_0 k hh h_thick
      (variational_identity_v_h_expanded_of_compact_support (I := I) (M := M) D
        hK_0_compact hη hη_support hη_support_in_K_0 k hh hh_le h_thick)
  have h_principal_in_K_0_eq :
      ∫ y in Metric.cthickening |h| K_0,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h
                (fun z => weightedInvGramOnEuclid (I := I) g α i j z *
                  D.weakPartial i z) y *
              ((η y) ^ 2 *
                DifferentialGeometry.Analysis.Sobolev.diffQuot
                  (d := Module.finrank ℝ E) k h (D.weakPartial j) y +
                2 * η y * (fderiv ℝ η y) (EuclideanSpace.single j 1) *
                  DifferentialGeometry.Analysis.Sobolev.diffQuot
                    (d := Module.finrank ℝ E) k h D.uChart y))
          ∂(volume : Measure EuclN) =
      principalTermChartBilinear (I := I) (M := M) D K_0 η k h
        + cross1TermChartBilinear (I := I) (M := M) D K_0 η k h
        + cross2TermChartBilinear (I := I) (M := M) D K_0 η k h
        + cross3TermChartBilinear (I := I) (M := M) D K_0 η k h :=
    principal_post_ibp_integral_eq_symbolic (I := I) (M := M) D
      hK_0_compact hK_0_in hη hη_support hη_support_in_K_0 k hh hh_le h_thick
  have h_c_term_eq :
      ∫ y in Metric.cthickening |h| K_0,
        densityOnEuclid (I := I) g α y * D.uChart y *
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart y
      ∂(volume : Measure EuclN) =
      cTermChartBilinear (I := I) (M := M) D K_0 η k h := rfl
  have h_f_term_eq :
      ∫ y in Metric.cthickening |h| K_0,
        densityOnEuclid (I := I) g α y * D.fChart y *
          nirenbergTestFunction (d := Module.finrank ℝ E) k h η D.uChart y
      ∂(volume : Measure EuclN) =
      fTermChartBilinear (I := I) (M := M) D K_0 η k h := rfl
  exact variational_identity_after_product_rule (I := I) (M := M) D
    k h_after_ibp_eq h_principal_in_K_0_eq h_c_term_eq h_f_term_eq

omit [NeZero (Module.finrank ℝ E)] in
theorem chartBilinear_substitution_identity_holds
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    (hK_0_in : K_0 ⊆ chartTargetEuclid (I := I) (M := M) α)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E))
    {R₀ : ℝ} {h : ℝ} (hh : h ≠ 0) (hh_le : |h| ≤ R₀)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α) :
    chartBilinearLHS (I := I) (M := M) D K_0 η k h =
    chartBilinearRHS (I := I) (M := M) D K_0 η k h := by
  unfold chartBilinearLHS chartBilinearRHS
  exact variational_identity_after_product_rule_of_compact_support (I := I) (M := M) D
    hK_0_compact hK_0_in hη hη_support hη_support_in_K_0 k hh hh_le h_thick

omit [NeZero (Module.finrank ℝ E)] in
theorem nirenberg_substitution_identity_chartBilinear
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {K_0 : Set EuclN} (hK_0_compact : IsCompact K_0)
    (hK_0_in : K_0 ⊆ chartTargetEuclid (I := I) (M := M) α)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_support : HasCompactSupport η)
    (hη_support_in_K_0 : tsupport η ⊆ K_0)
    (k : Fin (Module.finrank ℝ E))
    {R₀ : ℝ} {h : ℝ} (hh : h ≠ 0) (hh_le : |h| ≤ R₀)
    (h_thick : Metric.cthickening |h| K_0 ⊆
      chartTargetEuclid (I := I) (M := M) α) :
    (∫ x in K_0,
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Sobolev.translate
              (d := Module.finrank ℝ E) k h
              (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x *
            (η x) ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial i) x *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial j) x
        ∂(volume : Measure EuclN))
    + (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∫ x in K_0,
            2 *
              DifferentialGeometry.Analysis.Sobolev.translate
                (d := Module.finrank ℝ E) k h
                (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x *
              (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h (D.weakPartial i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart x
            ∂(volume : Measure EuclN))
    + (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∫ x in K_0,
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h
              (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x *
            (η x) ^ 2 *
            D.weakPartial i x *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial j) x
          ∂(volume : Measure EuclN))
    + (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∫ x in K_0,
            2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h
                (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x *
              (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              D.weakPartial i x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart x
            ∂(volume : Measure EuclN))
    + (∫ x in Metric.cthickening |h| K_0,
          densityOnEuclid (I := I) g α x * D.fChart x *
            nirenbergTestFunction
              (d := Module.finrank ℝ E) k h η D.uChart x
        ∂(volume : Measure EuclN))
    = ∫ x in Metric.cthickening |h| K_0,
          densityOnEuclid (I := I) g α x * D.uChart x *
            nirenbergTestFunction
              (d := Module.finrank ℝ E) k h η D.uChart x
        ∂(volume : Measure EuclN) := by
  have h := chartBilinear_substitution_identity_holds (I := I) (M := M) D
    hK_0_compact hK_0_in hη hη_support hη_support_in_K_0 k hh hh_le h_thick
  unfold chartBilinearLHS chartBilinearRHS at h
  unfold principalTermChartBilinear cross1TermChartBilinear
    cross2TermChartBilinear cross3TermChartBilinear
    fTermChartBilinear cTermChartBilinear at h
  exact h

end SubstitutionDischargeAssembly
end Sobolev
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/SubstitutionIdentity/ChartBilinearVariationalIdentity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/UniformDiffQuotBoundFromDomain/TestFunction.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartBilinearH1Compl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergTranslatedCutoffDiffQuot
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeSmoothApprox
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeAssembly
open DifferentialGeometry.Analysis.Sobolev.SubstitutionNonSmoothChartBilinear
open DifferentialGeometry.Analysis.Sobolev.NirenbergSubstitutionNonSmooth
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma nirenberg_product_rule_square_bound
    {η u g G_F : EuclN → ℝ} (N : ℝ) (hN : 0 ≤ N)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (hG_F_def : G_F = fun y =>
      (η y) ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h g y +
        ((fderiv ℝ (fun z => (η z) ^ 2) y) (EuclideanSpace.single k 1)) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h u y)
    (hη_sq_le_one : ∀ x, (η x) ^ 2 ≤ 1)
    (h_eta_sq_fderiv_bound : ∀ y,
      |(fderiv ℝ (fun z => (η z) ^ 2) y) (EuclideanSpace.single k 1)| ≤ 2 * N) :
    ∀ x : EuclN,
      (G_F x)^2 ≤
        8 * N^2 *
          (Set.indicator (tsupport η) (fun _ : EuclN => (1 : ℝ)) x) *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h u x)^2 +
        2 * (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h g x)^2 := by
  intro x
  set T1 : ℝ := (η x)^2 *
    DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h g x with hT1_def
  set T2 : ℝ := ((fderiv ℝ (fun z => (η z)^2) x) (EuclideanSpace.single k 1)) *
    DifferentialGeometry.Analysis.Sobolev.diffQuot
      (d := Module.finrank ℝ E) k h u x with hT2_def
  have hG_F_x : G_F x = T1 + T2 := by
    rw [hG_F_def]
  rw [hG_F_x]
  have h_sq_sum_le : (T1 + T2)^2 ≤ 2 * T1^2 + 2 * T2^2 := by
    have h_nn_diff : 0 ≤ (T1 - T2)^2 := sq_nonneg _
    nlinarith
  refine h_sq_sum_le.trans ?_
  have h_T1_sq_bound : 2 * T1^2 ≤ 2 * (η x)^2 *
      (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h g x)^2 := by
    rw [hT1_def]
    have h_sq : ((η x)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h g x)^2 =
        (η x)^4 *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h g x)^2 := by ring
    rw [h_sq]
    have h_eta_4_le_2 : (η x)^4 ≤ (η x)^2 := by
      have h1 : (η x)^4 = (η x)^2 * (η x)^2 := by ring
      rw [h1]
      have h_eta_sq_nn : 0 ≤ (η x)^2 := sq_nonneg _
      have h_eta_sq_le_one : (η x)^2 ≤ 1 := hη_sq_le_one x
      nlinarith
    have h_dq_sq_nn : 0 ≤ (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h g x)^2 := sq_nonneg _
    calc
      2 * ((η x)^4 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h g x)^2) ≤
          2 * ((η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h g x)^2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h_eta_4_le_2 h_dq_sq_nn) (by norm_num)
      _ = 2 * (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h g x)^2 := by ring
  have h_T2_sq_bound : 2 * T2^2 ≤ 8 * N^2 *
      (Set.indicator (tsupport η) (fun _ : EuclN => (1 : ℝ)) x) *
      (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h u x)^2 := by
    rw [hT2_def]
    by_cases hx_in : x ∈ tsupport η
    · rw [Set.indicator_of_mem hx_in]
      have h_bound := h_eta_sq_fderiv_bound x
      have h_sq_eq : (((fderiv ℝ (fun z => (η z)^2) x) (EuclideanSpace.single k 1)) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h u x)^2 =
          ((fderiv ℝ (fun z => (η z)^2) x) (EuclideanSpace.single k 1))^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h u x)^2 := by ring
      rw [h_sq_eq]
      have h_partial_sq_le_4N2 :
          ((fderiv ℝ (fun z => (η z)^2) x) (EuclideanSpace.single k 1))^2 ≤
            4 * N^2 := by
        have h_abs_le : |(fderiv ℝ (fun z => (η z)^2) x) (EuclideanSpace.single k 1)|
            ≤ 2 * N := h_bound
        have h_2N_nn : 0 ≤ 2 * N := by linarith
        have h_sq_le : |(fderiv ℝ (fun z => (η z)^2) x) (EuclideanSpace.single k 1)|^2 ≤
            (2 * N)^2 :=
          sq_le_sq'
            ((neg_nonpos.mpr h_2N_nn).trans (abs_nonneg _)) h_abs_le
        have h_sq_abs : |(fderiv ℝ (fun z => (η z)^2) x)
            (EuclideanSpace.single k 1)|^2 =
            ((fderiv ℝ (fun z => (η z)^2) x) (EuclideanSpace.single k 1))^2 := by
          rw [sq_abs]
        rw [← h_sq_abs]
        have h_two_sq : (2 * N)^2 = 4 * N^2 := by ring
        rw [h_two_sq] at h_sq_le
        exact h_sq_le
      have h_dq_sq_nn : 0 ≤ (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h u x)^2 := sq_nonneg _
      calc
        2 * (((fderiv ℝ (fun z => (η z)^2) x) (EuclideanSpace.single k 1))^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h u x)^2) ≤
            2 * ((4 * N^2) *
              (DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h u x)^2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h_partial_sq_le_4N2 h_dq_sq_nn) (by norm_num)
        _ = 8 * N^2 * 1 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h u x)^2 := by ring
    · rw [Set.indicator_of_notMem hx_in]
      have h_tsupp_compl_open : IsOpen (tsupport η)ᶜ :=
        (isClosed_tsupport η).isOpen_compl
      have h_eta_sq_eq_zero_nhds :
          (fun y : EuclN => (η y)^2) =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
        refine Filter.eventually_of_mem (h_tsupp_compl_open.mem_nhds hx_in) ?_
        intro y hy
        have hη_y_zero : η y = 0 := image_eq_zero_of_notMem_tsupport hy
        change (η y)^2 = 0
        rw [hη_y_zero]
        ring
      have h_fderiv_eq : fderiv ℝ (fun y : EuclN => (η y)^2) x =
          fderiv ℝ (fun _ : EuclN => (0 : ℝ)) x :=
        Filter.EventuallyEq.fderiv_eq h_eta_sq_eq_zero_nhds
      have h_partial_zero :
          (fderiv ℝ (fun y : EuclN => (η y)^2) x)
            (EuclideanSpace.single k 1) = 0 := by
        rw [h_fderiv_eq]
        simp
      rw [h_partial_zero, zero_mul]
      norm_num
  calc
    2 * T1^2 + 2 * T2^2 ≤
        2 * (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h g x)^2 +
          8 * N^2 *
            (Set.indicator (tsupport η) (fun _ : EuclN => (1 : ℝ)) x) *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h u x)^2 :=
      add_le_add h_T1_sq_bound h_T2_sq_bound
    _ = 8 * N^2 *
            (Set.indicator (tsupport η) (fun _ : EuclN => (1 : ℝ)) x) *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h u x)^2 +
          2 * (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h g x)^2 := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem integral_sq_nirenbergTestFunction_le
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : EuclN, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set EuclN}
    (hΩ'_chart : closure Ω' ⊆ chartTargetEuclid (I := I) (M := M) α)
    {R₀ : ℝ} (hR₀_pos : 0 < R₀)
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω') :
    ∀ (k : Fin (Module.finrank ℝ E)), ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x,
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart x)^2
        ∂(volume : Measure EuclN) ≤
        8 * N^2 *
          ∫ x in tsupport η,
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h D.uChart x)^2
          ∂(volume : Measure EuclN) +
        2 * ∫ x, (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial k) x)^2
          ∂(volume : Measure EuclN) := by
  classical
  have hη_tsupp_compact : IsCompact (tsupport η) := hη_support
  have h_cthickR0_compact : IsCompact (Metric.cthickening R₀ (tsupport η)) :=
    hη_tsupp_compact.cthickening
  have h_cthickR0_in_Ω' : Metric.cthickening R₀ (tsupport η) ⊆ Ω' := by
    have h := hh_support_in_Ω' (h := R₀) (by rw [abs_of_pos hR₀_pos])
    rw [abs_of_pos hR₀_pos] at h
    exact h
  have h_cthickR0_in_chart :
      Metric.cthickening R₀ (tsupport η) ⊆
        chartTargetEuclid (I := I) (M := M) α :=
    h_cthickR0_in_Ω'.trans (subset_closure.trans hΩ'_chart)
  have h_chart_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  obtain ⟨δ, hδ_pos, hδ_in_chart⟩ :=
    h_cthickR0_compact.exists_cthickening_subset_open h_chart_open
      h_cthickR0_in_chart
  set r : ℝ := R₀ + δ / 2 with hr_def
  have hr_pos : 0 < r := by rw [hr_def]; linarith
  have hr_gt_R0 : R₀ < r := by rw [hr_def]; linarith
  have hr_ge_R0 : R₀ ≤ r := hr_gt_R0.le
  have hr_le : r ≤ R₀ + δ := by rw [hr_def]; linarith
  have h_cthick_r_compact : IsCompact (Metric.cthickening r (tsupport η)) :=
    hη_tsupp_compact.cthickening
  have h_cthick_r_in_chart :
      Metric.cthickening r (tsupport η) ⊆
        chartTargetEuclid (I := I) (M := M) α := by
    intro x hx
    have hx' : x ∈ Metric.cthickening (R₀ + δ) (tsupport η) :=
      Metric.cthickening_mono hr_le _ hx
    have h_eq : Metric.cthickening (R₀ + δ) (tsupport η) =
        Metric.cthickening δ (Metric.cthickening R₀ (tsupport η)) := by
      have hδ_le : (0 : ℝ) ≤ δ := hδ_pos.le
      have hR0_le : (0 : ℝ) ≤ R₀ := hR₀_pos.le
      rw [show (R₀ + δ) = (δ + R₀) from by ring,
        ← cthickening_cthickening hδ_le hR0_le]
    rw [h_eq] at hx'
    exact hδ_in_chart hx'
  obtain ⟨χ, hχ_smooth, hχ_cs, hχ_one_nhds, hχ_tsupp, hχ_range⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact
      (K := Metric.cthickening r (tsupport η))
      (U := chartTargetEuclid (I := I) (M := M) α)
      h_cthick_r_compact h_chart_open h_cthick_r_in_chart
  have hχ_one : ∀ x ∈ Metric.cthickening r (tsupport η), χ x = 1 := fun _ hx =>
    hχ_one_nhds.self_of_nhdsSet hx
  have hχ_nn : ∀ x : EuclN, 0 ≤ χ x ∧ χ x ≤ 1 := by
    intro x
    have hx_range : χ x ∈ Set.range χ := Set.mem_range_self x
    exact ⟨(hχ_range hx_range).1, (hχ_range hx_range).2⟩
  set u_g : EuclN → ℝ := fun x => χ x * D.uChart x with hu_g_def
  set G : Fin (Module.finrank ℝ E) → EuclN → ℝ := fun i x =>
    (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
    χ x * D.weakPartial i x with hG_def
  have hu_g_l2 : MemLp u_g 2 (volume : Measure EuclN) :=
    cutoff_uChart_memLp_two_univ (I := I) (M := M) D hχ_smooth hχ_cs hχ_tsupp
  have hG_l2 : ∀ i, MemLp (G i) 2 (volume : Measure EuclN) := fun i =>
    cutoff_uChart_partial_memLp_two_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_tsupp i
  have hG_isWP : ∀ i, DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
      (G i) u_g Set.univ := fun i =>
    cutoff_uChart_hasWeakPartialDeriv_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_tsupp i
  have hu_g_localInt :
      LocallyIntegrable u_g ((volume : Measure EuclN).restrict Set.univ) := by
    have : LocallyIntegrable u_g (volume : Measure EuclN) :=
      hu_g_l2.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [Measure.restrict_univ]; exact this
  have hG_localInt : ∀ i,
      LocallyIntegrable (G i) ((volume : Measure EuclN).restrict Set.univ) :=
    fun i => by
      have : LocallyIntegrable (G i) (volume : Measure EuclN) :=
        (hG_l2 i).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      rw [Measure.restrict_univ]; exact this
  intro k h hh hh_le
  have hh_abs_pos : 0 < |h| := abs_pos.mpr hh
  have hh_abs_le : |h| ≤ R₀ := hh_le
  have hh_abs_lt_r : |h| < r := lt_of_le_of_lt hh_abs_le hr_gt_R0
  have hnh : (-h) ≠ 0 := neg_ne_zero.mpr hh
  have h_abs_nh : |-h| = |h| := abs_neg h
  have h_inner_wp :
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) k
        (fun y => (η y)^2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h (G k) y +
          ((fderiv ℝ (fun z => (η z)^2) y) (EuclideanSpace.single k 1)) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g y)
        (fun y => (η y)^2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g y)
        Set.univ :=
    hasWeakPartialDeriv_cutoff_sq_mul_diffQuot
      (d := Module.finrank ℝ E) k k h hη hu_g_localInt (hG_localInt k) (hG_isWP k)
  have h_self_subset_cthick :
      tsupport η ⊆ Metric.cthickening |h| (tsupport η) :=
    Metric.self_subset_cthickening _
  have h_cthick_h_subset_R0 :
      Metric.cthickening |h| (tsupport η) ⊆
        Metric.cthickening R₀ (tsupport η) :=
    Metric.cthickening_mono hh_abs_le _
  have h_cthick_R0_subset_r :
      Metric.cthickening R₀ (tsupport η) ⊆ Metric.cthickening r (tsupport η) :=
    Metric.cthickening_mono hr_ge_R0 _
  have h_cthick_h_subset_r :
      Metric.cthickening |h| (tsupport η) ⊆ Metric.cthickening r (tsupport η) :=
    h_cthick_h_subset_R0.trans h_cthick_R0_subset_r
  have h_cthick_h_subset_thick_r :
      Metric.cthickening |h| (tsupport η) ⊆ Metric.thickening r (tsupport η) := by
    intro x hx
    have h_inf : Metric.infEDist x (tsupport η) ≤ ENNReal.ofReal |h| :=
      (Metric.mem_cthickening_iff).mp hx
    have h_ofReal_lt : ENNReal.ofReal |h| < ENNReal.ofReal r :=
      ENNReal.ofReal_lt_ofReal_iff hr_pos |>.mpr hh_abs_lt_r
    have h_inf_lt : Metric.infEDist x (tsupport η) < ENNReal.ofReal r :=
      lt_of_le_of_lt h_inf h_ofReal_lt
    exact (Metric.mem_thickening_iff_infEDist_lt).mpr h_inf_lt
  have h_tsupp_subset_thick_r : tsupport η ⊆ Metric.thickening r (tsupport η) :=
    Metric.self_subset_thickening hr_pos _
  have h_thick_r_open : IsOpen (Metric.thickening r (tsupport η)) :=
    Metric.isOpen_thickening
  have h_thick_r_subset_cthick_r :
      Metric.thickening r (tsupport η) ⊆ Metric.cthickening r (tsupport η) :=
    Metric.thickening_subset_cthickening _ _
  have hχ_one_on_r : ∀ x ∈ Metric.cthickening r (tsupport η), χ x = 1 :=
    fun x hx => hχ_one x hx
  have h_fderiv_zero_on_thick_r : ∀ x ∈ Metric.thickening r (tsupport η),
      (fderiv ℝ χ x) (EuclideanSpace.single k 1) = 0 := by
    intro x hx
    have hχ_eq_one_nhds : (fun y => χ y) =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
      refine Filter.eventually_of_mem (h_thick_r_open.mem_nhds hx) ?_
      intro y hy
      exact hχ_one y (h_thick_r_subset_cthick_r hy)
    have h_fderiv_eq : fderiv ℝ χ x = fderiv ℝ (fun _ : EuclN => (1 : ℝ)) x :=
      Filter.EventuallyEq.fderiv_eq hχ_eq_one_nhds
    rw [h_fderiv_eq]
    simp
  have h_u_g_eq_on_cthick_R0 : ∀ x ∈ Metric.cthickening R₀ (tsupport η),
      u_g x = D.uChart x := by
    intro x hx
    have hx_in_r : x ∈ Metric.cthickening r (tsupport η) :=
      h_cthick_R0_subset_r hx
    have hχx : χ x = 1 := hχ_one_on_r x hx_in_r
    change χ x * D.uChart x = D.uChart x
    rw [hχx, one_mul]
  have h_G_eq_on_thick_r : ∀ x ∈ Metric.thickening r (tsupport η),
      G k x = D.weakPartial k x := by
    intro x hx
    have hx_in_cthick_r : x ∈ Metric.cthickening r (tsupport η) :=
      h_thick_r_subset_cthick_r hx
    have hχx : χ x = 1 := hχ_one_on_r x hx_in_cthick_r
    have hdχx : (fderiv ℝ χ x) (EuclideanSpace.single k 1) = 0 :=
      h_fderiv_zero_on_thick_r x hx
    change (fderiv ℝ χ x) (EuclideanSpace.single k 1) * D.uChart x +
      χ x * D.weakPartial k x = D.weakPartial k x
    rw [hdχx, hχx, zero_mul, one_mul, zero_add]
  have h_diffQuot_u_eq_on_tsupport : ∀ x ∈ tsupport η,
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h u_g x =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart x := by
    intro x hx
    have hx_in_cthick_h : x ∈ Metric.cthickening |h| (tsupport η) :=
      h_self_subset_cthick hx
    have hx_in_cthick_R0 : x ∈ Metric.cthickening R₀ (tsupport η) :=
      h_cthick_h_subset_R0 hx_in_cthick_h
    have h_shift_in_cthick_h :
        x + h • EuclideanSpace.single k 1 ∈ Metric.cthickening |h| (tsupport η) := by
      refine Metric.mem_cthickening_of_dist_le _ _ |h| (tsupport η) hx ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      have hsing : ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
      rw [hsing, mul_one, Real.norm_eq_abs]
    have h_shift_in_cthick_R0 :
        x + h • EuclideanSpace.single k 1 ∈ Metric.cthickening R₀ (tsupport η) :=
      h_cthick_h_subset_R0 h_shift_in_cthick_h
    have hux : u_g x = D.uChart x :=
      h_u_g_eq_on_cthick_R0 x hx_in_cthick_R0
    have hux_shift : u_g (x + h • EuclideanSpace.single k 1) =
        D.uChart (x + h • EuclideanSpace.single k 1) :=
      h_u_g_eq_on_cthick_R0 _ h_shift_in_cthick_R0
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hh,
      DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hh,
      hux, hux_shift]
  have h_diffQuot_G_eq_on_tsupport : ∀ x ∈ tsupport η,
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (G k) x =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial k) x := by
    intro x hx
    have hx_in_thick_r : x ∈ Metric.thickening r (tsupport η) :=
      h_tsupp_subset_thick_r hx
    have hx_in_cthick_h : x ∈ Metric.cthickening |h| (tsupport η) :=
      h_self_subset_cthick hx
    have h_shift_in_cthick_h :
        x + h • EuclideanSpace.single k 1 ∈ Metric.cthickening |h| (tsupport η) := by
      refine Metric.mem_cthickening_of_dist_le _ _ |h| (tsupport η) hx ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      have hsing : ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
      rw [hsing, mul_one, Real.norm_eq_abs]
    have h_shift_in_thick_r :
        x + h • EuclideanSpace.single k 1 ∈ Metric.thickening r (tsupport η) :=
      h_cthick_h_subset_thick_r h_shift_in_cthick_h
    have hGx : G k x = D.weakPartial k x := h_G_eq_on_thick_r x hx_in_thick_r
    have hGx_shift : G k (x + h • EuclideanSpace.single k 1) =
        D.weakPartial k (x + h • EuclideanSpace.single k 1) :=
      h_G_eq_on_thick_r _ h_shift_in_thick_r
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hh,
      DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hh,
      hGx, hGx_shift]
  set F : EuclN → ℝ := fun y => (η y)^2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h u_g y with hF_def
  set G_F : EuclN → ℝ := fun y => (η y)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (G k) y +
      ((fderiv ℝ (fun z => (η z)^2) y) (EuclideanSpace.single k 1)) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h u_g y with hG_F_def
  have hF_wp : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) k G_F F
      Set.univ := h_inner_wp
  have hη_sq_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclN => (η y)^2) :=
    hη.pow 2
  have hη_sq_cont : Continuous (fun y : EuclN => (η y)^2) :=
    hη_sq_smooth.continuous
  have hη_pt : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    hη_range (Set.mem_range_self x)
  have hη_nn : ∀ x, 0 ≤ η x := fun x => (hη_pt x).1
  have hη_le_one : ∀ x, η x ≤ 1 := fun x => (hη_pt x).2
  have hη_sq_nn : ∀ x, 0 ≤ (η x)^2 := fun x => sq_nonneg _
  have hη_sq_le_one : ∀ x, (η x)^2 ≤ 1 := fun x => by
    have h := hη_pt x
    nlinarith [h.1, h.2]
  have h_abs_eta_le_one : ∀ x, |η x| ≤ 1 := fun x =>
    abs_le.mpr ⟨by linarith [hη_nn x], hη_le_one x⟩
  have hη_sq_support : HasCompactSupport (fun y : EuclN => (η y)^2) := by
    have heq : (fun y : EuclN => (η y)^2) = (fun y : EuclN => η y * η y) := by
      funext y; ring
    rw [heq]; exact hη_support.mul_right
  have hF_cs : HasCompactSupport F := by
    rw [hF_def]; exact hη_sq_support.mul_right
  have hF_support_subset : tsupport F ⊆ tsupport η := by
    have h_support_subset : Function.support F ⊆ Function.support η := by
      intro x hx
      change (η x)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h u_g x ≠ 0 at hx
      have hη_x_ne : η x ≠ 0 := by
        intro hη_zero
        have hη_sq_zero : (η x)^2 = 0 := by rw [hη_zero]; ring
        apply hx; rw [hη_sq_zero, zero_mul]
      exact hη_x_ne
    exact (closure_mono h_support_subset)
  have h_translate_u_g_l2 :
      MemLp
        (DifferentialGeometry.Analysis.Sobolev.translate
          (d := Module.finrank ℝ E) k h u_g) 2 (volume : Measure EuclN) :=
    DifferentialGeometry.Analysis.Sobolev.memLp_translate
      (d := Module.finrank ℝ E) k h hu_g_l2
  have h_diffQuot_u_g_l2 :
      MemLp
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h u_g) 2 (volume : Measure EuclN) := by
    have h_eq :
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h u_g =
        fun x : EuclN =>
          h⁻¹ * (DifferentialGeometry.Analysis.Sobolev.translate
              (d := Module.finrank ℝ E) k h u_g x) + (-h⁻¹) * u_g x := by
      funext x
      rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hh]
      change (u_g (x + h • EuclideanSpace.single k 1) - u_g x) / h =
        h⁻¹ * u_g (x + h • EuclideanSpace.single k 1) + (-h⁻¹) * u_g x
      field_simp; ring
    rw [h_eq]
    have h1 : MemLp
        (fun x : EuclN => h⁻¹ *
          DifferentialGeometry.Analysis.Sobolev.translate
            (d := Module.finrank ℝ E) k h u_g x) 2 (volume : Measure EuclN) := by
      have h_eq_smul : (fun x : EuclN => h⁻¹ *
          DifferentialGeometry.Analysis.Sobolev.translate
            (d := Module.finrank ℝ E) k h u_g x) =
          h⁻¹ • (DifferentialGeometry.Analysis.Sobolev.translate
            (d := Module.finrank ℝ E) k h u_g) := by
        funext x; rw [Pi.smul_apply, smul_eq_mul]
      rw [h_eq_smul]
      exact h_translate_u_g_l2.const_smul h⁻¹
    have h2 : MemLp (fun x : EuclN => (-h⁻¹) * u_g x) 2
        (volume : Measure EuclN) := by
      have h_eq_smul : (fun x : EuclN => (-h⁻¹) * u_g x) = (-h⁻¹) • u_g := by
        funext x; rw [Pi.smul_apply, smul_eq_mul]
      rw [h_eq_smul]
      exact hu_g_l2.const_smul (-h⁻¹)
    exact h1.add h2
  have h_translate_G_l2 :
      MemLp
        (DifferentialGeometry.Analysis.Sobolev.translate
          (d := Module.finrank ℝ E) k h (G k)) 2 (volume : Measure EuclN) :=
    DifferentialGeometry.Analysis.Sobolev.memLp_translate
      (d := Module.finrank ℝ E) k h (hG_l2 k)
  have h_diffQuot_G_l2 :
      MemLp
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (G k)) 2 (volume : Measure EuclN) := by
    have h_eq :
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (G k) =
        fun x : EuclN =>
          h⁻¹ * (DifferentialGeometry.Analysis.Sobolev.translate
              (d := Module.finrank ℝ E) k h (G k) x) + (-h⁻¹) * (G k) x := by
      funext x
      rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hh]
      change ((G k) (x + h • EuclideanSpace.single k 1) - (G k) x) / h =
        h⁻¹ * (G k) (x + h • EuclideanSpace.single k 1) + (-h⁻¹) * (G k) x
      field_simp; ring
    rw [h_eq]
    have h1 : MemLp
        (fun x : EuclN => h⁻¹ *
          DifferentialGeometry.Analysis.Sobolev.translate
            (d := Module.finrank ℝ E) k h (G k) x) 2
        (volume : Measure EuclN) := by
      have h_eq_smul : (fun x : EuclN => h⁻¹ *
          DifferentialGeometry.Analysis.Sobolev.translate
            (d := Module.finrank ℝ E) k h (G k) x) =
          h⁻¹ • (DifferentialGeometry.Analysis.Sobolev.translate
            (d := Module.finrank ℝ E) k h (G k)) := by
        funext x; rw [Pi.smul_apply, smul_eq_mul]
      rw [h_eq_smul]
      exact h_translate_G_l2.const_smul h⁻¹
    have h2 : MemLp (fun x : EuclN => (-h⁻¹) * (G k) x) 2
        (volume : Measure EuclN) := by
      have h_eq_smul : (fun x : EuclN => (-h⁻¹) * (G k) x) = (-h⁻¹) • (G k) := by
        funext x; rw [Pi.smul_apply, smul_eq_mul]
      rw [h_eq_smul]
      exact (hG_l2 k).const_smul (-h⁻¹)
    exact h1.add h2
  have hF_l2 : MemLp F 2 (volume : Measure EuclN) := by
    have h_aesm_F : AEStronglyMeasurable F (volume : Measure EuclN) := by
      have h_eta_sq_aesm :
          AEStronglyMeasurable (fun y : EuclN => (η y)^2)
            (volume : Measure EuclN) := hη_sq_cont.aestronglyMeasurable
      have h_diffQuot_aesm :
          AEStronglyMeasurable
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h u_g) (volume : Measure EuclN) :=
        h_diffQuot_u_g_l2.aestronglyMeasurable
      exact h_eta_sq_aesm.mul h_diffQuot_aesm
    have h_pt_le : ∀ᵐ x ∂(volume : Measure EuclN),
        ‖F x‖ ≤ ‖DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h u_g x‖ := by
      refine Filter.Eventually.of_forall ?_
      intro x
      change ‖(η x)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h u_g x‖ ≤ _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (hη_sq_nn x)]
      have h_le1 : (η x)^2 ≤ 1 := hη_sq_le_one x
      nlinarith [abs_nonneg
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h u_g x), hη_sq_nn x]
    exact MemLp.mono h_diffQuot_u_g_l2 h_aesm_F h_pt_le
  have h_eta_sq_fderiv_cont :
      Continuous (fun y : EuclN =>
        (fderiv ℝ (fun z => (η z)^2) y) (EuclideanSpace.single k 1)) := by
    have h_top_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by decide
    exact (hη_sq_smooth.continuous_fderiv h_top_ne_zero).clm_apply continuous_const
  have h_eta_sq_fderiv_cs : HasCompactSupport
      (fun y : EuclN =>
        (fderiv ℝ (fun z => (η z)^2) y) (EuclideanSpace.single k 1)) :=
    hη_sq_support.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single k 1)
  have h_eta_sq_fderiv_bound : ∀ y : EuclN,
      |(fderiv ℝ (fun z => (η z)^2) y) (EuclideanSpace.single k 1)| ≤ 2 * N := by
    intro y
    have h_eq : (fderiv ℝ (fun z => (η z)^2) y) (EuclideanSpace.single k 1) =
        2 * η y * (fderiv ℝ η y) (EuclideanSpace.single k 1) := by
      have hη_diff : Differentiable ℝ η := hη.differentiable (by simp)
      rw [fderiv_fun_pow 2 (hη_diff y)]
      rw [smul_apply]
      have h1 : (η y) ^ ((2 : ℕ) - 1) = η y := by norm_num
      rw [h1]
      have h_two : ((2 : ℕ) • η y) = 2 * η y := by rw [two_smul]; ring
      rw [h_two, smul_eq_mul]
    rw [h_eq, abs_mul, abs_mul]
    have h_eta_abs : |η y| ≤ 1 := h_abs_eta_le_one y
    have h_eta_partial_abs :
        |(fderiv ℝ η y) (EuclideanSpace.single k 1)| ≤ N := by
      have h_apply_le :
          ‖(fderiv ℝ η y) (EuclideanSpace.single k 1)‖ ≤
            ‖fderiv ℝ η y‖ * ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ :=
        (fderiv ℝ η y).le_opNorm (EuclideanSpace.single k 1)
      have hsing : ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
      rw [hsing, mul_one, Real.norm_eq_abs] at h_apply_le
      exact h_apply_le.trans (h_fderiv_eta y)
    have h_2 : |(2 : ℝ)| = 2 := by norm_num
    rw [h_2]
    have h_step1 : 2 * |η y| ≤ 2 := by linarith
    have h_step2 : 0 ≤ |(fderiv ℝ η y) (EuclideanSpace.single k 1)| :=
      abs_nonneg _
    nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (η y))]
  have hG_F_l2 : MemLp G_F 2 (volume : Measure EuclN) := by
    have h_T1_l2 : MemLp (fun y : EuclN => (η y)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (G k) y) 2 (volume : Measure EuclN) := by
      have h_aesm : AEStronglyMeasurable (fun y : EuclN => (η y)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G k) y)
          (volume : Measure EuclN) :=
        hη_sq_cont.aestronglyMeasurable.mul
          h_diffQuot_G_l2.aestronglyMeasurable
      have h_pt_le : ∀ᵐ x ∂(volume : Measure EuclN),
          ‖(η x)^2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (G k) x‖ ≤
            ‖DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (G k) x‖ := by
        refine Filter.Eventually.of_forall ?_
        intro x
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hη_sq_nn x)]
        have h_le1 : (η x)^2 ≤ 1 := hη_sq_le_one x
        nlinarith [abs_nonneg
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G k) x), hη_sq_nn x]
      exact MemLp.mono h_diffQuot_G_l2 h_aesm h_pt_le
    have h_T2_l2 : MemLp (fun y : EuclN =>
        ((fderiv ℝ (fun z => (η z)^2) y) (EuclideanSpace.single k 1)) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h u_g y) 2 (volume : Measure EuclN) := by
      have h_aesm : AEStronglyMeasurable (fun y : EuclN =>
          ((fderiv ℝ (fun z => (η z)^2) y) (EuclideanSpace.single k 1)) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h u_g y)
          (volume : Measure EuclN) :=
        h_eta_sq_fderiv_cont.aestronglyMeasurable.mul
          h_diffQuot_u_g_l2.aestronglyMeasurable
      have h_pt_le : ∀ᵐ x ∂(volume : Measure EuclN),
          ‖((fderiv ℝ (fun z => (η z)^2) x) (EuclideanSpace.single k 1)) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h u_g x‖ ≤
            ‖(2 * N) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h u_g x‖ := by
        refine Filter.Eventually.of_forall ?_
        intro x
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
        have h_2N_nn : 0 ≤ 2 * N := by linarith
        rw [abs_of_nonneg h_2N_nn]
        exact mul_le_mul_of_nonneg_right (h_eta_sq_fderiv_bound x) (abs_nonneg _)
      exact MemLp.mono (h_diffQuot_u_g_l2.const_mul (2 * N)) h_aesm h_pt_le
    exact h_T1_l2.add h_T2_l2
  set Ω''_fk : Set EuclN := Metric.thickening (R₀ + 1) (tsupport η) with hΩ''_fk_def
  have hΩ''_fk_open : IsOpen Ω''_fk := Metric.isOpen_thickening
  have hΩ''_fk_meas : MeasurableSet Ω''_fk := hΩ''_fk_open.measurableSet
  have h_closure_Ω''_fk_compact : IsCompact (closure Ω''_fk) := by
    have h_le : closure Ω''_fk ⊆ Metric.cthickening (R₀ + 1) (tsupport η) := by
      rw [hΩ''_fk_def]
      exact Metric.closure_thickening_subset_cthickening _ _
    exact (hη_tsupp_compact.cthickening).of_isClosed_subset
      isClosed_closure h_le
  have hR0_plus_one_pos : 0 < R₀ + 1 := by linarith
  have hh_abs_le_R0_plus_one : |-h| ≤ R₀ + 1 := by
    rw [h_abs_nh]; linarith
  have hh_abs_pos_nh : 0 < |-h| := by rw [h_abs_nh]; exact hh_abs_pos
  have h_thick_outer :
      Metric.cthickening |-h| (closure Ω''_fk) ⊆ (Set.univ : Set EuclN) :=
    fun _ _ => trivial
  have h_FK_F : ∫ x in Ω''_fk,
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h) F x)^2
        ∂(volume : Measure EuclN) ≤
      ∫ x in (Set.univ : Set EuclN), (G_F x)^2 ∂(volume : Measure EuclN) :=
    DifferentialGeometry.Analysis.Sobolev.integral_sq_diffQuot_le_integral_sq_weakPartial_meas
      (d := Module.finrank ℝ E)
      hF_l2 hG_F_l2 k hF_wp MeasurableSet.univ hΩ''_fk_meas
      h_closure_Ω''_fk_compact hh_abs_pos_nh h_thick_outer hnh (le_refl _)
  have h_v_eq_diffQuot : ∀ x,
      DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
        (d := Module.finrank ℝ E) k h η u_g x =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h) F x := by
    intro x
    rfl
  have h_support_diffQuot_F_subset_Ω''_fk : ∀ x,
      x ∉ Ω''_fk →
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h) F x = 0 := by
    intro x hx_notin
    have hx_far : Metric.infEDist x (tsupport η) ≥ ENNReal.ofReal (R₀ + 1) := by
      have : ¬ Metric.infEDist x (tsupport η) < ENNReal.ofReal (R₀ + 1) := by
        intro h_lt
        apply hx_notin
        rw [hΩ''_fk_def]
        exact (Metric.mem_thickening_iff_infEDist_lt).mpr h_lt
      exact not_lt.mp this
    have hx_notin_tsupp : x ∉ tsupport η := by
      intro hx_in
      have h_zero : Metric.infEDist x (tsupport η) = 0 :=
        Metric.infEDist_zero_of_mem hx_in
      rw [h_zero] at hx_far
      have h_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (R₀ + 1) :=
        ENNReal.ofReal_pos.mpr hR0_plus_one_pos
      exact absurd hx_far (not_le.mpr h_pos)
    have hF_x_zero : F x = 0 := by
      have hη_x_zero : η x = 0 := image_eq_zero_of_notMem_tsupport hx_notin_tsupp
      change (η x)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h u_g x = 0
      rw [hη_x_zero]; ring
    have h_shift_notin_tsupp :
        x + (-h) • EuclideanSpace.single k 1 ∉ tsupport η := by
      intro h_in
      have h_dist_shift_x :
          dist (x + (-h) • EuclideanSpace.single k 1) x = |h| := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
        have hsing : ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
        rw [hsing, mul_one, Real.norm_eq_abs, abs_neg]
      have h_inf_le : Metric.infEDist x (tsupport η) ≤
          edist x (x + (-h) • EuclideanSpace.single k 1) :=
        Metric.infEDist_le_edist_of_mem h_in
      have h_edist_eq : edist x (x + (-h) • EuclideanSpace.single k 1) =
          ENNReal.ofReal |h| := by
        rw [edist_dist]
        have : dist x (x + (-h) • EuclideanSpace.single k 1) = |h| := by
          rw [dist_comm]; exact h_dist_shift_x
        rw [this]
      rw [h_edist_eq] at h_inf_le
      have h_h_lt_R0_plus_one : ENNReal.ofReal |h| < ENNReal.ofReal (R₀ + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff hR0_plus_one_pos).mpr (by linarith)
      have h_inf_lt : Metric.infEDist x (tsupport η) < ENNReal.ofReal (R₀ + 1) :=
        lt_of_le_of_lt h_inf_le h_h_lt_R0_plus_one
      have h_inf_not_lt : ¬ Metric.infEDist x (tsupport η) < ENNReal.ofReal (R₀ + 1) :=
        not_lt.mpr hx_far
      exact absurd h_inf_lt h_inf_not_lt
    have hF_shift_zero : F (x + (-h) • EuclideanSpace.single k 1) = 0 := by
      have hη_shift_zero : η (x + (-h) • EuclideanSpace.single k 1) = 0 :=
        image_eq_zero_of_notMem_tsupport h_shift_notin_tsupp
      change (η (x + (-h) • EuclideanSpace.single k 1))^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h u_g
            (x + (-h) • EuclideanSpace.single k 1) = 0
      rw [hη_shift_zero]; ring
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
      (d := Module.finrank ℝ E) k hnh,
      hF_shift_zero, hF_x_zero, sub_zero, zero_div]
  have h_int_univ_F :
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k (-h) F x)^2
          ∂(volume : Measure EuclN) =
      ∫ x in Ω''_fk,
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h) F x)^2
        ∂(volume : Measure EuclN) := by
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ω''_fk) (μ := (volume : Measure EuclN)) ?_).symm
    intro x hx_notin
    have h_zero := h_support_diffQuot_F_subset_Ω''_fk x hx_notin
    rw [h_zero]; ring
  have h_F_eq_D : F = fun y => (η y)^2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart y := by
    funext y
    by_cases hη_y : η y = 0
    · change (η y)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h u_g y =
        (η y)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart y
      rw [hη_y]; ring
    · have hy_in : y ∈ tsupport η := subset_tsupport η hη_y
      rw [hF_def]
      change (η y)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h u_g y =
        (η y)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart y
      rw [h_diffQuot_u_eq_on_tsupport y hy_in]
  have h_nb_test_eq : ∀ x,
      DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
        (d := Module.finrank ℝ E) k h η D.uChart x =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h) F x := by
    intro x
    change DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h) (fun y => (η y)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart y) x = _
    rw [← h_F_eq_D]
  have h_LHS_eq_FK :
      ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart x)^2
          ∂(volume : Measure EuclN) =
      ∫ x in Ω''_fk,
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h) F x)^2
        ∂(volume : Measure EuclN) := by
    have h_eq :
        (fun x => (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              (d := Module.finrank ℝ E) k h η D.uChart x)^2) =
        (fun x =>
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k (-h) F x)^2) := by
      funext x; rw [h_nb_test_eq x]
    rw [h_eq, h_int_univ_F]
  have h_pointwise_G_F_sq : ∀ x : EuclN,
      (G_F x)^2 ≤
        8 * N^2 *
          (Set.indicator (tsupport η) (fun _ : EuclN => (1 : ℝ)) x) *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h u_g x)^2 +
        2 * (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G k) x)^2 :=
    nirenberg_product_rule_square_bound (E := E)
      (η := η) (u := u_g) (g := G k) (G_F := G_F) N hN k h
      hG_F_def hη_sq_le_one h_eta_sq_fderiv_bound
  have h_eta_sq_dq_G_sq_integrable :
      Integrable (fun x : EuclN => (η x)^2 *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (G k) x)^2)
        (volume : Measure EuclN) := by
    have hbase := integrable_const_eta_sq_diffQuot_g_sq
      (d := Module.finrank ℝ E) hG_l2 hη hη_support k k h 1
    simpa only [one_mul] using hbase
  have h_indicator_dq_u_g_sq_int : Integrable (fun x : EuclN =>
      8 * N^2 *
      (Set.indicator (tsupport η) (fun _ : EuclN => (1 : ℝ)) x) *
      (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h u_g x)^2)
      (volume : Measure EuclN) :=
    integrable_const_indicator_diffQuot_u_sq
      (d := Module.finrank ℝ E) hu_g_l2 hη_support k h (8 * N^2)
  have hG_F_sq_int : Integrable (fun x : EuclN => (G_F x)^2)
      (volume : Measure EuclN) := hG_F_l2.integrable_sq
  have h_two_eta_sq_dq_int : Integrable (fun x : EuclN =>
      2 * (η x)^2 *
      (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (G k) x)^2) (volume : Measure EuclN) := by
    have h_const_mul := h_eta_sq_dq_G_sq_integrable.const_mul 2
    have heq : (fun x : EuclN => 2 *
        ((η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G k) x)^2)) =
        (fun x : EuclN => 2 * (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G k) x)^2) := by
      funext x; ring
    rw [heq] at h_const_mul
    exact h_const_mul
  have h_RHS_int : Integrable (fun x : EuclN =>
      8 * N^2 *
        (Set.indicator (tsupport η) (fun _ : EuclN => (1 : ℝ)) x) *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h u_g x)^2 +
      2 * (η x)^2 *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (G k) x)^2) (volume : Measure EuclN) :=
    h_indicator_dq_u_g_sq_int.add h_two_eta_sq_dq_int
  have h_integral_G_F_le :
      ∫ x, (G_F x)^2 ∂(volume : Measure EuclN) ≤
        ∫ x, 8 * N^2 *
            (Set.indicator (tsupport η) (fun _ : EuclN => (1 : ℝ)) x) *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h u_g x)^2 +
          2 * (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (G k) x)^2
          ∂(volume : Measure EuclN) := by
    exact integral_mono hG_F_sq_int h_RHS_int h_pointwise_G_F_sq
  have h_integral_split :
      ∫ x, 8 * N^2 *
          (Set.indicator (tsupport η) (fun _ : EuclN => (1 : ℝ)) x) *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h u_g x)^2 +
        2 * (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G k) x)^2
        ∂(volume : Measure EuclN) =
      (∫ x, 8 * N^2 *
          (Set.indicator (tsupport η) (fun _ : EuclN => (1 : ℝ)) x) *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h u_g x)^2
        ∂(volume : Measure EuclN)) +
      (∫ x, 2 * (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G k) x)^2
        ∂(volume : Measure EuclN)) :=
    integral_add h_indicator_dq_u_g_sq_int h_two_eta_sq_dq_int
  have h_t1_eq : ∫ x, 8 * N^2 *
        (Set.indicator (tsupport η) (fun _ : EuclN => (1 : ℝ)) x) *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h u_g x)^2
      ∂(volume : Measure EuclN) =
      8 * N^2 *
        ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h u_g x)^2
        ∂(volume : Measure EuclN) := by
    have h_eq : (fun x : EuclN => 8 * N^2 *
        (Set.indicator (tsupport η) (fun _ : EuclN => (1 : ℝ)) x) *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h u_g x)^2) =
        (fun x : EuclN => (8 * N^2) *
          (Set.indicator (tsupport η)
            (fun y => (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h u_g y)^2) x)) := by
      funext x
      by_cases hx : x ∈ tsupport η
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; ring
    rw [h_eq, integral_const_mul]
    congr 1
    exact (MeasureTheory.integral_indicator (isClosed_tsupport η).measurableSet)
  have h_t2_eq : ∫ x, 2 * (η x)^2 *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (G k) x)^2
      ∂(volume : Measure EuclN) =
      2 * ∫ x, (η x)^2 *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (G k) x)^2
      ∂(volume : Measure EuclN) := by
    have heq : (fun x : EuclN => 2 * (η x)^2 *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (G k) x)^2) =
        (fun x : EuclN => 2 * ((η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G k) x)^2)) := by
      funext x; ring
    rw [heq, integral_const_mul]
  have h_FK_combined :
      ∫ x in Ω''_fk,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k (-h) F x)^2
        ∂(volume : Measure EuclN) ≤
        ∫ x in (Set.univ : Set EuclN), (G_F x)^2 ∂(volume : Measure EuclN) :=
    h_FK_F
  have h_int_univ_G_F :
      ∫ x in (Set.univ : Set EuclN), (G_F x)^2 ∂(volume : Measure EuclN) =
      ∫ x, (G_F x)^2 ∂(volume : Measure EuclN) :=
    MeasureTheory.setIntegral_univ
  have h_int_dq_u_g_eq : ∫ x in tsupport η,
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h u_g x)^2
      ∂(volume : Measure EuclN) =
      ∫ x in tsupport η,
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h D.uChart x)^2
      ∂(volume : Measure EuclN) := by
    refine setIntegral_congr_fun (isClosed_tsupport η).measurableSet ?_
    intro x hx
    have h_eq := h_diffQuot_u_eq_on_tsupport x hx
    change (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h u_g x)^2 =
      (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart x)^2
    rw [h_eq]
  have h_int_eta_sq_dq_G_eq :
      ∫ x, (η x)^2 *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (G k) x)^2
      ∂(volume : Measure EuclN) =
      ∫ x, (η x)^2 *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial k) x)^2
      ∂(volume : Measure EuclN) := by
    refine integral_congr_ae ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    change (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (G k) x)^2 =
      (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial k) x)^2
    by_cases hx : x ∈ tsupport η
    · have h_eq := h_diffQuot_G_eq_on_tsupport x hx
      rw [h_eq]
    · have hη_x_zero : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hη_x_zero]; ring
  calc ∫ x,
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart x)^2
        ∂(volume : Measure EuclN)
      = ∫ x in Ω''_fk,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k (-h) F x)^2
        ∂(volume : Measure EuclN) := h_LHS_eq_FK
    _ ≤ ∫ x in (Set.univ : Set EuclN), (G_F x)^2 ∂(volume : Measure EuclN) :=
        h_FK_combined
    _ = ∫ x, (G_F x)^2 ∂(volume : Measure EuclN) := h_int_univ_G_F
    _ ≤ ∫ x, 8 * N^2 *
            (Set.indicator (tsupport η) (fun _ : EuclN => (1 : ℝ)) x) *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h u_g x)^2 +
          2 * (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (G k) x)^2
          ∂(volume : Measure EuclN) := h_integral_G_F_le
    _ = (∫ x, 8 * N^2 *
            (Set.indicator (tsupport η) (fun _ : EuclN => (1 : ℝ)) x) *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h u_g x)^2
          ∂(volume : Measure EuclN)) +
        (∫ x, 2 * (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (G k) x)^2
          ∂(volume : Measure EuclN)) := h_integral_split
    _ = 8 * N^2 *
          (∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h u_g x)^2
            ∂(volume : Measure EuclN)) +
        2 * (∫ x, (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (G k) x)^2
          ∂(volume : Measure EuclN)) := by rw [h_t1_eq, h_t2_eq]
    _ = 8 * N^2 *
          (∫ x in tsupport η,
              (DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart x)^2
            ∂(volume : Measure EuclN)) +
        2 * (∫ x, (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial k) x)^2
          ∂(volume : Measure EuclN)) := by
          rw [h_int_dq_u_g_eq, h_int_eta_sq_dq_G_eq]

end ChartBilinearH1Compl

end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/UniformDiffQuotBoundFromDomain/TestFunction.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/UniformDiffQuotBoundFromDomain/SolutionDifferenceQuotient.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartBilinearH1Compl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergTranslatedCutoffDiffQuot
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeSmoothApprox
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeAssembly
open DifferentialGeometry.Analysis.Sobolev.SubstitutionNonSmoothChartBilinear
open DifferentialGeometry.Analysis.Sobolev.NirenbergSubstitutionNonSmooth
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] in
theorem integral_sq_diffQuot_uChart_le
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {η : EuclN → ℝ} (hη_support : HasCompactSupport η)
    {Ω' : Set EuclN}
    (hΩ'_chart : closure Ω' ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hΩ'_compact_closure : IsCompact (closure Ω'))
    {R₀ : ℝ} (hR₀_pos : 0 < R₀)
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω') :
    ∀ (k : Fin (Module.finrank ℝ E)),
    ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart x)^2
        ∂(volume : Measure EuclN) ≤
        ∫ x in Ω', ∑ l : Fin (Module.finrank ℝ E),
          ((D.weakPartial l) x) ^ 2
        ∂(volume : Measure EuclN) := by
  classical
  have hη_tsupp_compact : IsCompact (tsupport η) := hη_support
  have h_cthickR0_compact : IsCompact (Metric.cthickening R₀ (tsupport η)) :=
    hη_tsupp_compact.cthickening
  have h_cthickR0_in_Ω' : Metric.cthickening R₀ (tsupport η) ⊆ Ω' := by
    have h := hh_support_in_Ω' (h := R₀) (by rw [abs_of_pos hR₀_pos])
    rw [abs_of_pos hR₀_pos] at h
    exact h
  have h_cthickR0_in_chart :
      Metric.cthickening R₀ (tsupport η) ⊆
        chartTargetEuclid (I := I) (M := M) α :=
    h_cthickR0_in_Ω'.trans (subset_closure.trans hΩ'_chart)
  have h_chart_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  obtain ⟨δ, hδ_pos, hδ_in_chart⟩ :=
    h_cthickR0_compact.exists_cthickening_subset_open h_chart_open
      h_cthickR0_in_chart
  set r : ℝ := R₀ + δ / 2 with hr_def
  have hr_pos : 0 < r := by rw [hr_def]; linarith
  have hr_le : r ≤ R₀ + δ := by rw [hr_def]; linarith
  have h_cthick_r_compact : IsCompact (Metric.cthickening r (tsupport η)) :=
    hη_tsupp_compact.cthickening
  have h_cthick_r_in_chart :
      Metric.cthickening r (tsupport η) ⊆
        chartTargetEuclid (I := I) (M := M) α := by
    intro x hx
    have hx' : x ∈ Metric.cthickening (R₀ + δ) (tsupport η) :=
      Metric.cthickening_mono hr_le _ hx
    have h_eq : Metric.cthickening (R₀ + δ) (tsupport η) =
        Metric.cthickening δ (Metric.cthickening R₀ (tsupport η)) := by
      have hδ_le : (0 : ℝ) ≤ δ := hδ_pos.le
      have hR0_le : (0 : ℝ) ≤ R₀ := hR₀_pos.le
      rw [show (R₀ + δ) = (δ + R₀) from by ring,
        ← cthickening_cthickening hδ_le hR0_le]
    rw [h_eq] at hx'
    exact hδ_in_chart hx'
  obtain ⟨χ, hχ_smooth, hχ_cs, hχ_one_nhds, hχ_tsupp, hχ_range⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact
      (K := Metric.cthickening r (tsupport η))
      (U := chartTargetEuclid (I := I) (M := M) α)
      h_cthick_r_compact h_chart_open h_cthick_r_in_chart
  have hχ_one : ∀ x ∈ Metric.cthickening r (tsupport η), χ x = 1 := fun _ hx =>
    hχ_one_nhds.self_of_nhdsSet hx
  have hχ_nn : ∀ x : EuclN, 0 ≤ χ x ∧ χ x ≤ 1 := by
    intro x
    have hx_range : χ x ∈ Set.range χ := Set.mem_range_self x
    exact ⟨(hχ_range hx_range).1, (hχ_range hx_range).2⟩
  set u_g : EuclN → ℝ := fun x => χ x * D.uChart x with hu_g_def
  set G : Fin (Module.finrank ℝ E) → EuclN → ℝ := fun i x =>
    (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
    χ x * D.weakPartial i x with hG_def
  have hu_g_l2 : MemLp u_g 2 (volume : Measure EuclN) :=
    cutoff_uChart_memLp_two_univ (I := I) (M := M) D hχ_smooth hχ_cs hχ_tsupp
  have hG_l2 : ∀ i, MemLp (G i) 2 (volume : Measure EuclN) := fun i =>
    cutoff_uChart_partial_memLp_two_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_tsupp i
  have hG_isWP : ∀ i, DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
      (G i) u_g Set.univ := fun i =>
    cutoff_uChart_hasWeakPartialDeriv_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_tsupp i
  intro k h hh hh_le
  have hh_abs_pos : 0 < |h| := abs_pos.mpr hh
  have hh_abs_le : |h| ≤ R₀ := hh_le
  set Ω'_fk : Set EuclN := Metric.cthickening |h| (tsupport η) with hΩ'_fk_def
  set Ω''_fk : Set EuclN := tsupport η with hΩ''_fk_def
  have hΩ'_fk_meas : MeasurableSet Ω'_fk := by
    rw [hΩ'_fk_def]; exact (Metric.isClosed_cthickening).measurableSet
  have hΩ''_fk_meas : MeasurableSet Ω''_fk := by
    rw [hΩ''_fk_def]; exact (isClosed_tsupport η).measurableSet
  have h_closure_eq : closure Ω''_fk = tsupport η := by
    rw [hΩ''_fk_def]; exact (isClosed_tsupport η).closure_eq
  have hΩ''_compact_closure : IsCompact (closure Ω''_fk) := by
    rw [h_closure_eq]; exact hη_tsupp_compact
  have h_thick : Metric.cthickening |h| (closure Ω''_fk) ⊆ Ω'_fk := by
    rw [h_closure_eq, hΩ'_fk_def]
  have h_FK : ∫ x in Ω''_fk,
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h u_g x)^2
        ∂(volume : Measure EuclN) ≤
      ∫ x in Ω'_fk, (G k x)^2 ∂(volume : Measure EuclN) := by
    exact
      DifferentialGeometry.Analysis.Sobolev.integral_sq_diffQuot_le_integral_sq_weakPartial_meas
        (d := Module.finrank ℝ E)
        hu_g_l2 (hG_l2 k) k (hG_isWP k)
        hΩ'_fk_meas hΩ''_fk_meas
        hΩ''_compact_closure hh_abs_pos h_thick hh (le_refl |h|)
  have hr_ge_R0 : R₀ ≤ r := by rw [hr_def]; linarith
  have h_cthick_h_subset_r :
      Metric.cthickening |h| (tsupport η) ⊆ Metric.cthickening r (tsupport η) :=
    Metric.cthickening_mono (hh_abs_le.trans hr_ge_R0) _
  have h_self_subset_cthick_h :
      tsupport η ⊆ Metric.cthickening |h| (tsupport η) :=
    Metric.self_subset_cthickening _
  have h_diffQuot_eq_on_tsupport : ∀ x ∈ tsupport η,
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h u_g x =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart x := by
    intro x hx
    have hx_in_r : x ∈ Metric.cthickening r (tsupport η) := by
      exact h_cthick_h_subset_r (h_self_subset_cthick_h hx)
    have hχx : χ x = 1 := hχ_one x hx_in_r
    have h_shift_in_cthick_h :
        x + h • EuclideanSpace.single k 1 ∈ Metric.cthickening |h| (tsupport η) := by
      refine Metric.mem_cthickening_of_dist_le _ _ |h| (tsupport η) hx ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      have hsing : ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
      rw [hsing, mul_one, Real.norm_eq_abs]
    have h_shift_in_r : x + h • EuclideanSpace.single k 1 ∈
        Metric.cthickening r (tsupport η) := h_cthick_h_subset_r h_shift_in_cthick_h
    have hχ_shift : χ (x + h • EuclideanSpace.single k 1) = 1 :=
      hχ_one _ h_shift_in_r
    change
      (if h = 0 then 0 else
        (u_g (x + h • EuclideanSpace.single k 1) - u_g x) / h) =
      (if h = 0 then 0 else
        (D.uChart (x + h • EuclideanSpace.single k 1) - D.uChart x) / h)
    rw [ite_eq_right hh, ite_eq_right hh, hu_g_def]
    simp only [hχ_shift, hχx, one_mul]
  have h_LHS_eq :
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart x)^2
        ∂(volume : Measure EuclN) =
      ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h u_g x)^2
        ∂(volume : Measure EuclN) := by
    refine setIntegral_congr_fun (isClosed_tsupport η).measurableSet ?_
    intro x hx
    have h_eq := h_diffQuot_eq_on_tsupport x hx
    exact congrArg (· ^ 2) h_eq.symm
  have hh_abs_lt_r : |h| < r := by rw [hr_def]; linarith
  have h_cthick_h_subset_thick_r :
      Metric.cthickening |h| (tsupport η) ⊆ Metric.thickening r (tsupport η) := by
    intro x hx
    have h_inf : Metric.infEDist x (tsupport η) ≤ ENNReal.ofReal |h| :=
      (Metric.mem_cthickening_iff).mp hx
    have h_ofReal_lt : ENNReal.ofReal |h| < ENNReal.ofReal r :=
      ENNReal.ofReal_lt_ofReal_iff hr_pos |>.mpr hh_abs_lt_r
    have h_inf_lt : Metric.infEDist x (tsupport η) < ENNReal.ofReal r :=
      lt_of_le_of_lt h_inf h_ofReal_lt
    exact (Metric.mem_thickening_iff_infEDist_lt).mpr h_inf_lt
  have h_thick_r_open : IsOpen (Metric.thickening r (tsupport η)) :=
    Metric.isOpen_thickening
  have h_thick_r_subset_cthick_r :
      Metric.thickening r (tsupport η) ⊆ Metric.cthickening r (tsupport η) :=
    Metric.thickening_subset_cthickening _ _
  have h_fderiv_zero_on_thick_r : ∀ x ∈ Metric.thickening r (tsupport η),
      (fderiv ℝ χ x) (EuclideanSpace.single k 1) = 0 := by
    intro x hx
    have hχ_eq_one_nhds : (fun y => χ y) =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
      refine Filter.eventually_of_mem (h_thick_r_open.mem_nhds hx) ?_
      intro y hy
      exact hχ_one y (h_thick_r_subset_cthick_r hy)
    have h_fderiv_eq : fderiv ℝ χ x = fderiv ℝ (fun _ : EuclN => (1 : ℝ)) x :=
      Filter.EventuallyEq.fderiv_eq hχ_eq_one_nhds
    rw [h_fderiv_eq]
    simp
  have hG_eq_on_cthick_h : ∀ x ∈ Metric.cthickening |h| (tsupport η),
      G k x = D.weakPartial k x := by
    intro x hx
    have hx_in_r : x ∈ Metric.cthickening r (tsupport η) := h_cthick_h_subset_r hx
    have hx_in_thick_r : x ∈ Metric.thickening r (tsupport η) :=
      h_cthick_h_subset_thick_r hx
    have hχx : χ x = 1 := hχ_one x hx_in_r
    have hdχx : (fderiv ℝ χ x) (EuclideanSpace.single k 1) = 0 :=
      h_fderiv_zero_on_thick_r x hx_in_thick_r
    change (fderiv ℝ χ x) (EuclideanSpace.single k 1) * D.uChart x +
      χ x * D.weakPartial k x = D.weakPartial k x
    rw [hdχx, hχx, zero_mul, one_mul, zero_add]
  have h_FK_RHS_eq :
      ∫ x in Ω'_fk, (G k x)^2 ∂(volume : Measure EuclN) =
      ∫ x in Ω'_fk, (D.weakPartial k x)^2 ∂(volume : Measure EuclN) := by
    refine setIntegral_congr_fun hΩ'_fk_meas ?_
    intro x hx
    have h_eq := hG_eq_on_cthick_h x (by rw [hΩ'_fk_def] at hx; exact hx)
    exact congrArg (· ^ 2) h_eq
  have h_cthick_h_subset_Ω' : Metric.cthickening |h| (tsupport η) ⊆ Ω' :=
    hh_support_in_Ω' hh_le
  have h_closure_Ω'_meas : MeasurableSet (closure Ω') :=
    isClosed_closure.measurableSet
  have h_wp_k_l2_closure_Ω' : MemLp (D.weakPartial k) 2
      ((volume : Measure EuclN).restrict (closure Ω')) :=
    D.weak_partial_locally_memLp k (closure Ω') hΩ'_compact_closure hΩ'_chart
  have h_wp_k_l2_Ω' : MemLp (D.weakPartial k) 2
      ((volume : Measure EuclN).restrict Ω') :=
    h_wp_k_l2_closure_Ω'.mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have h_wp_k_intOn_Ω' : IntegrableOn (fun x => (D.weakPartial k x) ^ 2)
      Ω' (volume : Measure EuclN) :=
    h_wp_k_l2_Ω'.integrable_sq
  have h_set_mono :
      ∫ x in Ω'_fk, (D.weakPartial k x)^2 ∂(volume : Measure EuclN) ≤
      ∫ x in Ω', (D.weakPartial k x)^2 ∂(volume : Measure EuclN) := by
    refine setIntegral_mono_set h_wp_k_intOn_Ω' ?_ ?_
    · exact Filter.Eventually.of_forall fun x => sq_nonneg _
    · refine Filter.Eventually.of_forall ?_
      intro x hx
      rw [hΩ'_fk_def] at hx
      exact h_cthick_h_subset_Ω' hx
  have h_per_l_intOn : ∀ l, IntegrableOn (fun x => (D.weakPartial l x) ^ 2)
      Ω' (volume : Measure EuclN) := by
    intro l
    have h_wp_l_l2_closure_Ω' : MemLp (D.weakPartial l) 2
        ((volume : Measure EuclN).restrict (closure Ω')) :=
      D.weak_partial_locally_memLp l (closure Ω') hΩ'_compact_closure hΩ'_chart
    have h_wp_l_l2_Ω' : MemLp (D.weakPartial l) 2
        ((volume : Measure EuclN).restrict Ω') :=
      h_wp_l_l2_closure_Ω'.mono_measure
        (Measure.restrict_mono subset_closure le_rfl)
    exact h_wp_l_l2_Ω'.integrable_sq
  have h_sum_intOn : IntegrableOn
      (fun x => ∑ l : Fin (Module.finrank ℝ E), (D.weakPartial l x) ^ 2)
      Ω' (volume : Measure EuclN) :=
    integrable_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
      (μ := (volume : Measure EuclN).restrict Ω')
      (f := fun l x => (D.weakPartial l x) ^ 2)
      (fun l _ => h_per_l_intOn l)
  have h_k_le_sum :
      ∫ x in Ω', (D.weakPartial k x)^2 ∂(volume : Measure EuclN) ≤
      ∫ x in Ω', ∑ l : Fin (Module.finrank ℝ E), ((D.weakPartial l) x)^2
        ∂(volume : Measure EuclN) := by
    refine integral_mono_ae (h_per_l_intOn k) h_sum_intOn ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    exact Finset.single_le_sum (f := fun l => (D.weakPartial l x) ^ 2)
      (fun l _ => sq_nonneg _) (Finset.mem_univ k)
  calc ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart x)^2
        ∂(volume : Measure EuclN)
      = ∫ x in tsupport η,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h u_g x)^2
        ∂(volume : Measure EuclN) := h_LHS_eq
    _ ≤ ∫ x in Ω'_fk, (G k x)^2 ∂(volume : Measure EuclN) := h_FK
    _ = ∫ x in Ω'_fk, (D.weakPartial k x)^2 ∂(volume : Measure EuclN) := h_FK_RHS_eq
    _ ≤ ∫ x in Ω', (D.weakPartial k x)^2 ∂(volume : Measure EuclN) := h_set_mono
    _ ≤ ∫ x in Ω', ∑ l : Fin (Module.finrank ℝ E), ((D.weakPartial l) x)^2
        ∂(volume : Measure EuclN) := h_k_le_sum

end ChartBilinearH1Compl

end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/UniformDiffQuotBoundFromDomain/SolutionDifferenceQuotient.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/UniformDiffQuotBoundFromDomain/Cutoff.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartBilinearH1Compl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergTranslatedCutoffDiffQuot
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeSmoothApprox
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeAssembly
open DifferentialGeometry.Analysis.Sobolev.SubstitutionNonSmoothChartBilinear
open DifferentialGeometry.Analysis.Sobolev.NirenbergSubstitutionNonSmooth
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
theorem exists_cutoff_eq_one_on_cthickening_tsupport
    [I.Boundaryless]
    {α : M} {η : EuclN → ℝ} (hη_support : HasCompactSupport η)
    (h_cthick_1_in_chart : Metric.cthickening 1 (tsupport η) ⊆
      chartTargetEuclid (I := I) (M := M) α) :
    ∃ χ : EuclN → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧
      HasCompactSupport χ ∧
      (∀ x : EuclN, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ Metric.cthickening 1 (tsupport η), χ x = 1) ∧
      tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α := by
  classical
  have hη_tsupp_compact : IsCompact (tsupport η) := hη_support
  have h_chart_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_cthick_1_compact : IsCompact (Metric.cthickening 1 (tsupport η)) :=
    hη_tsupp_compact.cthickening
  obtain ⟨δ, hδ_pos, hδ_in_chart⟩ :=
    h_cthick_1_compact.exists_cthickening_subset_open h_chart_open
      h_cthick_1_in_chart
  obtain ⟨χ, hχ_smooth, hχ_cs, hχ_one_nhds, hχ_tsupp, hχ_range⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact
      h_cthick_1_compact
      (Metric.isOpen_thickening (δ := δ)
        (E := Metric.cthickening 1 (tsupport η)))
      (Metric.self_subset_thickening hδ_pos _)
  have hχ_one : ∀ x ∈ Metric.cthickening 1 (tsupport η), χ x = 1 := fun _ hx =>
    hχ_one_nhds.self_of_nhdsSet hx
  have hχ_tsupp_in_chart : tsupport χ ⊆
      chartTargetEuclid (I := I) (M := M) α := by
    intro x hx
    have h1 : x ∈ Metric.thickening δ (Metric.cthickening 1 (tsupport η)) :=
      hχ_tsupp hx
    have h2 : x ∈ Metric.cthickening δ (Metric.cthickening 1 (tsupport η)) :=
      Metric.thickening_subset_cthickening δ _ h1
    exact hδ_in_chart h2
  have hχ_nn : ∀ x : EuclN, 0 ≤ χ x ∧ χ x ≤ 1 := by
    intro x
    have hx_range : χ x ∈ Set.range χ := Set.mem_range_self x
    have hx_mem := hχ_range hx_range
    exact ⟨hx_mem.1, hx_mem.2⟩
  exact ⟨χ, hχ_smooth, hχ_cs, hχ_nn, hχ_one, hχ_tsupp_in_chart⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoff_mul_fChart_memLp_two
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {χ : EuclN → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_cs : HasCompactSupport χ)
    (hχ_support_in : tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp (fun x => χ x * D.fChart x) 2 (volume : Measure EuclN) := by
  classical
  have hχ_cont : Continuous χ := hχ_smooth.continuous
  obtain ⟨M_χ, hM_χ_nn, hM_χ_bd⟩ : ∃ M_χ : ℝ, 0 ≤ M_χ ∧ ∀ x, |χ x| ≤ M_χ := by
    by_cases hSupport_empty : (tsupport χ).Nonempty
    · obtain ⟨xMax, _hxMax_in, hxMax_max⟩ :=
        hχ_cs.exists_isMaxOn hSupport_empty hχ_cont.abs.continuousOn
      refine ⟨|χ xMax|, abs_nonneg _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport χ
      · exact hxMax_max hx
      · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hχx, abs_zero]; exact abs_nonneg _
    · refine ⟨0, le_refl _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport χ
      · exact absurd ⟨x, hx⟩ hSupport_empty
      · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hχx, abs_zero]
  have h_support_compact : IsCompact (tsupport χ) := hχ_cs
  have h_support_meas : MeasurableSet (tsupport χ) :=
    (isClosed_tsupport χ).measurableSet
  have hf_l2_support : MemLp D.fChart 2
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
      D.f_chart_memLp_weighted h_support_compact h_support_meas hχ_support_in
  have h_f_aesm_restrict : AEStronglyMeasurable D.fChart
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    hf_l2_support.aestronglyMeasurable
  have h_pt_le : ∀ᵐ x ∂((volume : Measure EuclN).restrict (tsupport χ)),
      ‖χ x * D.fChart x‖ ≤ ‖M_χ * D.fChart x‖ := by
    refine Filter.Eventually.of_forall ?_
    intro x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hM_χ_nn]
    exact mul_le_mul_of_nonneg_right (hM_χ_bd x) (abs_nonneg _)
  have h_prod_aesm_restrict :
      AEStronglyMeasurable (fun x => χ x * D.fChart x)
        ((volume : Measure EuclN).restrict (tsupport χ)) :=
    hχ_cont.aestronglyMeasurable.restrict.mul h_f_aesm_restrict
  have h_restrict_lp : MemLp (fun x => χ x * D.fChart x) 2
      ((volume : Measure EuclN).restrict (tsupport χ)) :=
    MemLp.mono (hf_l2_support.const_mul M_χ) h_prod_aesm_restrict h_pt_le
  have h_indicator_eq : (tsupport χ).indicator (fun x => χ x * D.fChart x) =
      (fun x => χ x * D.fChart x) := by
    funext x
    by_cases hx : x ∈ tsupport χ
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hχx, zero_mul]
  have h_indicator_lp :
      MemLp ((tsupport χ).indicator (fun x => χ x * D.fChart x)) 2
        (volume : Measure EuclN) :=
    (MeasureTheory.memLp_indicator_iff_restrict h_support_meas.nullMeasurableSet).mpr h_restrict_lp
  rw [h_indicator_eq] at h_indicator_lp
  exact h_indicator_lp

end ChartBilinearH1Compl

end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/UniformDiffQuotBoundFromDomain/Cutoff.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/UniformDiffQuotBoundFromDomain/Coercivity.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartBilinearH1Compl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergTranslatedCutoffDiffQuot
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeSmoothApprox
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeAssembly
open DifferentialGeometry.Analysis.Sobolev.SubstitutionNonSmoothChartBilinear
open DifferentialGeometry.Analysis.Sobolev.NirenbergSubstitutionNonSmooth
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))


theorem weighted_diffQuot_weakPartial_energy_le
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    (B : SmoothEllipticBilinearForm
      (Module.finrank ℝ E) (Set.univ : Set EuclN))
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_support : HasCompactSupport η)
    {Ω' : Set EuclN}
    (hΩ'_chart : closure Ω' ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hη_in_Ω' : tsupport η ⊆ Ω')
    {R₀ : ℝ} (hR₀_pos : 0 < R₀)
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (h_B_a_match : ∀ y ∈ Metric.cthickening R₀ (tsupport η),
      ∀ i j : Fin (Module.finrank ℝ E),
        B.a y i j = weightedInvGramOnEuclid (I := I) g α i j y)
    (h_B_c_match : ∀ y ∈ Metric.cthickening R₀ (tsupport η),
      B.c y = densityOnEuclid (I := I) g α y) :
    ∀ (k : Fin (Module.finrank ℝ E)),
    ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial l) x ^ 2
        ∂(volume : Measure EuclN) ≤
        |∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate
                (d := Module.finrank ℝ E) k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h (D.weakPartial i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart x
            ∂(volume : Measure EuclN)| +
        |∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h
                (fun y : EuclN => B.a y i j) x * (η x)^2 *
              ((D.weakPartial i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h (D.weakPartial j) x
            ∂(volume : Measure EuclN)| +
        |∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((D.weakPartial i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart x
            ∂(volume : Measure EuclN)| +
        |∫ x in (Set.univ : Set EuclN),
            (densityOnEuclid (I := I) g α x * D.fChart x) *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              (d := Module.finrank ℝ E) k h η D.uChart x| +
        |∫ x in (Set.univ : Set EuclN), B.c x * D.uChart x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              (d := Module.finrank ℝ E) k h η D.uChart x
              ∂(volume : Measure EuclN)| := by
  classical
  intro k h hh hh_le
  have hh_abs_pos : 0 < |h| := abs_pos.mpr hh
  have hη_tsupp_compact : IsCompact (tsupport η) := hη_support
  have h_cthickR0_compact : IsCompact (Metric.cthickening R₀ (tsupport η)) :=
    hη_tsupp_compact.cthickening
  have h_cthickR0_in_Ω' : Metric.cthickening R₀ (tsupport η) ⊆ Ω' := by
    have h := hh_support_in_Ω' (h := R₀) (by rw [abs_of_pos hR₀_pos])
    rw [abs_of_pos hR₀_pos] at h
    exact h
  have h_cthickR0_in_chart :
      Metric.cthickening R₀ (tsupport η) ⊆
        chartTargetEuclid (I := I) (M := M) α :=
    h_cthickR0_in_Ω'.trans (subset_closure.trans hΩ'_chart)
  have h_chart_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  obtain ⟨δ, hδ_pos, hδ_in_chart⟩ :=
    h_cthickR0_compact.exists_cthickening_subset_open h_chart_open
      h_cthickR0_in_chart
  set r : ℝ := R₀ + δ / 2 with hr_def
  have hr_pos : 0 < r := by rw [hr_def]; linarith
  have hr_gt_R0 : R₀ < r := by rw [hr_def]; linarith
  have hr_ge_R0 : R₀ ≤ r := hr_gt_R0.le
  have hr_le : r ≤ R₀ + δ := by rw [hr_def]; linarith
  have h_cthick_r_compact : IsCompact (Metric.cthickening r (tsupport η)) :=
    hη_tsupp_compact.cthickening
  have h_cthick_r_in_chart :
      Metric.cthickening r (tsupport η) ⊆
        chartTargetEuclid (I := I) (M := M) α := by
    intro x hx
    have hx' : x ∈ Metric.cthickening (R₀ + δ) (tsupport η) :=
      Metric.cthickening_mono hr_le _ hx
    have h_eq : Metric.cthickening (R₀ + δ) (tsupport η) =
        Metric.cthickening δ (Metric.cthickening R₀ (tsupport η)) := by
      have hδ_le : (0 : ℝ) ≤ δ := hδ_pos.le
      have hR0_le : (0 : ℝ) ≤ R₀ := hR₀_pos.le
      rw [show (R₀ + δ) = (δ + R₀) from by ring,
        ← cthickening_cthickening hδ_le hR0_le]
    rw [h_eq] at hx'
    exact hδ_in_chart hx'
  obtain ⟨χ, hχ_smooth, hχ_cs, hχ_one_nhds, hχ_tsupp, hχ_range⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact
      (K := Metric.cthickening r (tsupport η))
      (U := chartTargetEuclid (I := I) (M := M) α)
      h_cthick_r_compact h_chart_open h_cthick_r_in_chart
  have hχ_one : ∀ x ∈ Metric.cthickening r (tsupport η), χ x = 1 := fun _ hx =>
    hχ_one_nhds.self_of_nhdsSet hx
  have hχ_nn : ∀ x : EuclN, 0 ≤ χ x ∧ χ x ≤ 1 := by
    intro x
    have hx_range : χ x ∈ Set.range χ := Set.mem_range_self x
    exact ⟨(hχ_range hx_range).1, (hχ_range hx_range).2⟩
  set u_g : EuclN → ℝ := fun x => χ x * D.uChart x with hu_g_def
  set G : Fin (Module.finrank ℝ E) → EuclN → ℝ := fun i x =>
    (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
    χ x * D.weakPartial i x with hG_def
  have hu_g_l2 : MemLp u_g 2 (volume : Measure EuclN) :=
    cutoff_uChart_memLp_two_univ (I := I) (M := M) D hχ_smooth hχ_cs hχ_tsupp
  have hG_l2 : ∀ i, MemLp (G i) 2 (volume : Measure EuclN) := fun i =>
    cutoff_uChart_partial_memLp_two_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_tsupp i
  have hG_isWP : ∀ i, DeGiorgi.HasWeakPartialDeriv
      (d := Module.finrank ℝ E) i (G i) u_g Set.univ := fun i =>
    cutoff_uChart_hasWeakPartialDeriv_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_tsupp i
  set Ω_principal : Set EuclN := Metric.thickening δ
    (Metric.cthickening R₀ (tsupport η)) with hΩ_principal_def
  have hΩ_principal_open : IsOpen Ω_principal := Metric.isOpen_thickening
  have hΩ_principal_compact_closure :
      IsCompact (closure Ω_principal) := by
    have h_subset : closure Ω_principal ⊆
        Metric.cthickening δ (Metric.cthickening R₀ (tsupport η)) :=
      Metric.closure_thickening_subset_cthickening _ _
    refine (h_cthickR0_compact.cthickening (r := δ)).of_isClosed_subset
      isClosed_closure h_subset
  have hΩ_principal_in_univ : closure Ω_principal ⊆ (Set.univ : Set EuclN) := by
    intro x _; exact Set.mem_univ _
  have hh_support_in_Ω_principal :
      ∀ {h' : ℝ}, |h'| ≤ R₀ →
        Metric.cthickening |h'| (tsupport η) ⊆ Ω_principal := by
    intro h' hh'_le x hx
    have h_subset_cthickR0 :
        Metric.cthickening |h'| (tsupport η) ⊆
          Metric.cthickening R₀ (tsupport η) :=
      Metric.cthickening_mono hh'_le _
    have hx_in_cthickR0 :
        x ∈ Metric.cthickening R₀ (tsupport η) := h_subset_cthickR0 hx
    have h_self : Metric.cthickening R₀ (tsupport η) ⊆ Ω_principal := by
      rw [hΩ_principal_def]
      exact Metric.self_subset_thickening hδ_pos _
    exact h_self hx_in_cthickR0
  have h_principal_le :
      B.lam *
        ∫ x, (η x)^2 *
          ∑ l : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (G l) x)^2
          ∂(volume : Measure EuclN) ≤
      ∫ x, ∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Sobolev.translate
          (d := Module.finrank ℝ E) k h
          (fun y : EuclN => B.a y i j)) x *
        (η x)^2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (G i) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (G j) x
        ∂(volume : Measure EuclN) := by
    exact principal_term_ge_lambda_norm_sq_nonsmooth
      (d := Module.finrank ℝ E) B hG_l2
      hη hη_support hΩ_principal_in_univ
      hh_support_in_Ω_principal k hh_le
  have h_cthick_h_subset_r :
      Metric.cthickening |h| (tsupport η) ⊆ Metric.cthickening r (tsupport η) :=
    Metric.cthickening_mono (hh_le.trans hr_ge_R0) _
  have h_cthick_h_subset_cthickR0 :
      Metric.cthickening |h| (tsupport η) ⊆
        Metric.cthickening R₀ (tsupport η) :=
    Metric.cthickening_mono hh_le _
  have h_cthickR0_subset_r :
      Metric.cthickening R₀ (tsupport η) ⊆ Metric.cthickening r (tsupport η) :=
    Metric.cthickening_mono hr_ge_R0 _
  have h_self_subset_cthick_h :
      tsupport η ⊆ Metric.cthickening |h| (tsupport η) :=
    Metric.self_subset_cthickening _
  have hh_abs_lt_r : |h| < r := by rw [hr_def]; linarith
  have h_cthick_h_subset_thick_r :
      Metric.cthickening |h| (tsupport η) ⊆ Metric.thickening r (tsupport η) := by
    intro x hx
    have h_inf : Metric.infEDist x (tsupport η) ≤ ENNReal.ofReal |h| :=
      (Metric.mem_cthickening_iff).mp hx
    have h_ofReal_lt : ENNReal.ofReal |h| < ENNReal.ofReal r :=
      ENNReal.ofReal_lt_ofReal_iff hr_pos |>.mpr hh_abs_lt_r
    have h_inf_lt : Metric.infEDist x (tsupport η) < ENNReal.ofReal r :=
      lt_of_le_of_lt h_inf h_ofReal_lt
    exact (Metric.mem_thickening_iff_infEDist_lt).mpr h_inf_lt
  have h_thick_r_open : IsOpen (Metric.thickening r (tsupport η)) :=
    Metric.isOpen_thickening
  have h_thick_r_subset_cthick_r :
      Metric.thickening r (tsupport η) ⊆ Metric.cthickening r (tsupport η) :=
    Metric.thickening_subset_cthickening _ _
  have h_fderiv_zero_on_thick_r : ∀ x ∈ Metric.thickening r (tsupport η),
      ∀ l : Fin (Module.finrank ℝ E),
      (fderiv ℝ χ x) (EuclideanSpace.single l 1) = 0 := by
    intro x hx l
    have hχ_eq_one_nhds : (fun y => χ y) =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
      refine Filter.eventually_of_mem (h_thick_r_open.mem_nhds hx) ?_
      intro y hy
      exact hχ_one y (h_thick_r_subset_cthick_r hy)
    have h_fderiv_eq : fderiv ℝ χ x = fderiv ℝ (fun _ : EuclN => (1 : ℝ)) x :=
      Filter.EventuallyEq.fderiv_eq hχ_eq_one_nhds
    rw [h_fderiv_eq]
    simp
  have hG_eq_on_cthick_h : ∀ l : Fin (Module.finrank ℝ E),
      ∀ x ∈ Metric.cthickening |h| (tsupport η),
        G l x = D.weakPartial l x := by
    intro l x hx
    have hx_in_r : x ∈ Metric.cthickening r (tsupport η) :=
      h_cthick_h_subset_r hx
    have hx_in_thick_r : x ∈ Metric.thickening r (tsupport η) :=
      h_cthick_h_subset_thick_r hx
    have hχx : χ x = 1 := hχ_one x hx_in_r
    have hdχx : (fderiv ℝ χ x) (EuclideanSpace.single l 1) = 0 :=
      h_fderiv_zero_on_thick_r x hx_in_thick_r l
    change (fderiv ℝ χ x) (EuclideanSpace.single l 1) * D.uChart x +
      χ x * D.weakPartial l x = D.weakPartial l x
    rw [hdχx, hχx, zero_mul, one_mul, zero_add]
  have hu_g_eq_on_cthick_h : ∀ x ∈ Metric.cthickening |h| (tsupport η),
      u_g x = D.uChart x := by
    intro x hx
    have hx_in_r : x ∈ Metric.cthickening r (tsupport η) :=
      h_cthick_h_subset_r hx
    have hχx : χ x = 1 := hχ_one x hx_in_r
    change χ x * D.uChart x = D.uChart x
    rw [hχx, one_mul]
  have h_diffQuot_G_eq_on_tsupport : ∀ l : Fin (Module.finrank ℝ E),
      ∀ x ∈ tsupport η,
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (G l) x =
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial l) x := by
    intro l x hx
    have hx_in_cthick_h : x ∈ Metric.cthickening |h| (tsupport η) :=
      h_self_subset_cthick_h hx
    have h_shift_in_cthick_h :
        x + h • EuclideanSpace.single k 1 ∈
          Metric.cthickening |h| (tsupport η) := by
      refine Metric.mem_cthickening_of_dist_le _ _ |h| (tsupport η) hx ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      have hsing : ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
      rw [hsing, mul_one, Real.norm_eq_abs]
    have hG_at : G l x = D.weakPartial l x :=
      hG_eq_on_cthick_h l x hx_in_cthick_h
    have hG_shift : G l (x + h • EuclideanSpace.single k 1) =
        D.weakPartial l (x + h • EuclideanSpace.single k 1) :=
      hG_eq_on_cthick_h l _ h_shift_in_cthick_h
    change
      (if h = 0 then 0 else
        (G l (x + h • EuclideanSpace.single k 1) - G l x) / h) =
      (if h = 0 then 0 else
        (D.weakPartial l (x + h • EuclideanSpace.single k 1) -
          D.weakPartial l x) / h)
    rw [ite_eq_right hh, ite_eq_right hh, hG_at, hG_shift]
  have h_diffQuot_u_g_eq_on_tsupport : ∀ x ∈ tsupport η,
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h u_g x =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h D.uChart x := by
    intro x hx
    have hx_in_cthick_h : x ∈ Metric.cthickening |h| (tsupport η) :=
      h_self_subset_cthick_h hx
    have h_shift_in_cthick_h :
        x + h • EuclideanSpace.single k 1 ∈
          Metric.cthickening |h| (tsupport η) := by
      refine Metric.mem_cthickening_of_dist_le _ _ |h| (tsupport η) hx ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      have hsing : ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
      rw [hsing, mul_one, Real.norm_eq_abs]
    have hu_at : u_g x = D.uChart x :=
      hu_g_eq_on_cthick_h x hx_in_cthick_h
    have hu_shift : u_g (x + h • EuclideanSpace.single k 1) =
        D.uChart (x + h • EuclideanSpace.single k 1) :=
      hu_g_eq_on_cthick_h _ h_shift_in_cthick_h
    change
      (if h = 0 then 0 else
        (u_g (x + h • EuclideanSpace.single k 1) - u_g x) / h) =
      (if h = 0 then 0 else
        (D.uChart (x + h • EuclideanSpace.single k 1) - D.uChart x) / h)
    rw [ite_eq_right hh, ite_eq_right hh, hu_at, hu_shift]
  have h_LHS_pointwise :
      (fun x => (η x)^2 *
        ∑ l : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G l) x)^2) =
      (fun x => (η x)^2 *
        ∑ l : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial l) x)^2) := by
    funext x
    by_cases hx : x ∈ tsupport η
    · refine congrArg _ ?_
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [h_diffQuot_G_eq_on_tsupport l x hx]
    · have hη_zero : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hη_zero]; ring
  set K_0 : Set EuclN := tsupport η with hK_0_def
  have hK_0_compact : IsCompact K_0 := hη_tsupp_compact
  have hK_0_in_chart : K_0 ⊆ chartTargetEuclid (I := I) (M := M) α := by
    rw [hK_0_def]
    exact hη_in_Ω'.trans (subset_closure.trans hΩ'_chart)
  have h_thick_K_0_in_chart :
      Metric.cthickening |h| K_0 ⊆
        chartTargetEuclid (I := I) (M := M) α := by
    rw [hK_0_def]
    exact h_cthick_h_subset_cthickR0.trans h_cthickR0_in_chart
  have h_translate_Ba_eq_on_tsupport : ∀ i j : Fin (Module.finrank ℝ E),
      ∀ x ∈ tsupport η,
      DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h
        (fun y : EuclN => B.a y i j) x =
      DifferentialGeometry.Analysis.Sobolev.translate
        (d := Module.finrank ℝ E) k h
        (fun y : EuclN => weightedInvGramOnEuclid (I := I) g α i j y) x := by
    intro i j x hx
    have h_shift_in_cthick_h :
        x + h • EuclideanSpace.single k 1 ∈
          Metric.cthickening |h| (tsupport η) := by
      refine Metric.mem_cthickening_of_dist_le _ _ |h| (tsupport η) hx ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      have hsing : ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
      rw [hsing, mul_one, Real.norm_eq_abs]
    have h_shift_in_cthickR0 :
        x + h • EuclideanSpace.single k 1 ∈
          Metric.cthickening R₀ (tsupport η) :=
      h_cthick_h_subset_cthickR0 h_shift_in_cthick_h
    change B.a (x + h • EuclideanSpace.single k 1) i j =
      weightedInvGramOnEuclid (I := I) g α i j
        (x + h • EuclideanSpace.single k 1)
    exact h_B_a_match _ h_shift_in_cthickR0 i j
  have h_diffQuot_Ba_eq_on_tsupport : ∀ i j : Fin (Module.finrank ℝ E),
      ∀ x ∈ tsupport η,
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun y : EuclN => B.a y i j) x =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h
        (fun y : EuclN => weightedInvGramOnEuclid (I := I) g α i j y) x := by
    intro i j x hx
    have h_shift_in_cthick_h :
        x + h • EuclideanSpace.single k 1 ∈
          Metric.cthickening |h| (tsupport η) := by
      refine Metric.mem_cthickening_of_dist_le _ _ |h| (tsupport η) hx ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      have hsing : ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
      rw [hsing, mul_one, Real.norm_eq_abs]
    have h_shift_in_cthickR0 :
        x + h • EuclideanSpace.single k 1 ∈
          Metric.cthickening R₀ (tsupport η) :=
      h_cthick_h_subset_cthickR0 h_shift_in_cthick_h
    have hx_in_cthickR0 : x ∈ Metric.cthickening R₀ (tsupport η) :=
      h_cthick_h_subset_cthickR0 (h_self_subset_cthick_h hx)
    have hBa_x : B.a x i j = weightedInvGramOnEuclid (I := I) g α i j x :=
      h_B_a_match x hx_in_cthickR0 i j
    have hBa_shift :
        B.a (x + h • EuclideanSpace.single k 1) i j =
          weightedInvGramOnEuclid (I := I) g α i j
            (x + h • EuclideanSpace.single k 1) :=
      h_B_a_match _ h_shift_in_cthickR0 i j
    change
      (if h = 0 then 0 else
        (B.a (x + h • EuclideanSpace.single k 1) i j - B.a x i j) / h) =
      (if h = 0 then 0 else
        (weightedInvGramOnEuclid (I := I) g α i j
            (x + h • EuclideanSpace.single k 1) -
          weightedInvGramOnEuclid (I := I) g α i j x) / h)
    rw [ite_eq_right hh, ite_eq_right hh, hBa_x, hBa_shift]
  have h_RHS_principal_eq :
      ∫ x, ∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Sobolev.translate
            (d := Module.finrank ℝ E) k h
            (fun y : EuclN => B.a y i j)) x *
          (η x)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G i) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G j) x
          ∂(volume : Measure EuclN) =
      principalTermChartBilinear (I := I) (M := M) D K_0 η k h := by
    unfold principalTermChartBilinear
    have h_eq_on_tsupport : ∀ x ∈ tsupport η,
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Sobolev.translate
            (d := Module.finrank ℝ E) k h
            (fun y : EuclN => B.a y i j)) x *
          (η x)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G i) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G j) x) =
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Analysis.Sobolev.translate
            (d := Module.finrank ℝ E) k h
            (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x *
          (η x) ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial i) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial j) x) := by
      intro x hx
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [h_translate_Ba_eq_on_tsupport i j x hx,
          h_diffQuot_G_eq_on_tsupport i x hx,
          h_diffQuot_G_eq_on_tsupport j x hx]
    have h_eq_zero_off : ∀ x ∉ tsupport η,
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Sobolev.translate
            (d := Module.finrank ℝ E) k h
            (fun y : EuclN => B.a y i j)) x *
          (η x)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G i) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G j) x) = 0 := by
      intro x hx
      have hη_zero : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      refine Finset.sum_eq_zero ?_
      intro i _
      refine Finset.sum_eq_zero ?_
      intro j _
      rw [hη_zero]; ring
    have h_eq_zero_off_chartBilinear : ∀ x ∉ tsupport η,
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Analysis.Sobolev.translate
            (d := Module.finrank ℝ E) k h
            (fun y => weightedInvGramOnEuclid (I := I) g α i j y) x *
          (η x) ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial i) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial j) x) = 0 := by
      intro x hx
      have hη_zero : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      refine Finset.sum_eq_zero ?_
      intro i _
      refine Finset.sum_eq_zero ?_
      intro j _
      rw [hη_zero]; ring
    have h_compl_zero_LHS : ∀ x ∉ K_0,
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Analysis.Sobolev.translate
            (d := Module.finrank ℝ E) k h
            (fun y : EuclN => B.a y i j)) x *
          (η x)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G i) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (G j) x) = 0 := by
      intro x hx
      rw [hK_0_def] at hx
      exact h_eq_zero_off x hx
    have hK_0_meas : MeasurableSet K_0 := by
      rw [hK_0_def]
      exact (isClosed_tsupport η).measurableSet
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_compl_zero_LHS]
    refine setIntegral_congr_fun hK_0_meas ?_
    intro x hx
    rw [hK_0_def] at hx
    exact h_eq_on_tsupport x hx
  have h_LHS_principal_eq :
      B.lam *
        ∫ x, (η x)^2 *
          ∑ l : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (G l) x)^2
          ∂(volume : Measure EuclN) =
      B.lam *
        ∫ x, (η x)^2 *
          ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial l) x ^ 2
          ∂(volume : Measure EuclN) := by
    have h_inner_eq :
        (fun x => (η x)^2 *
          ∑ l : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (G l) x)^2) =
        (fun x => (η x)^2 *
          ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial l) x ^ 2) :=
      h_LHS_pointwise
    rw [h_inner_eq]
  have h_subst : chartBilinearLHS (I := I) (M := M) D K_0 η k h =
      chartBilinearRHS (I := I) (M := M) D K_0 η k h :=
    chartBilinear_substitution_identity_holds (I := I) (M := M) D
      hK_0_compact hK_0_in_chart hη hη_support (le_refl _) k hh hh_le
      h_thick_K_0_in_chart
  unfold chartBilinearLHS chartBilinearRHS at h_subst
  have h_principal_eq :
      principalTermChartBilinear (I := I) (M := M) D K_0 η k h =
        cTermChartBilinear (I := I) (M := M) D K_0 η k h
          - cross1TermChartBilinear (I := I) (M := M) D K_0 η k h
          - cross2TermChartBilinear (I := I) (M := M) D K_0 η k h
          - cross3TermChartBilinear (I := I) (M := M) D K_0 η k h
          - fTermChartBilinear (I := I) (M := M) D K_0 η k h := by
    linarith
  have h_test_support_in_cthick_h :
      Function.support
        (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          (d := Module.finrank ℝ E) k h η D.uChart) ⊆
      Metric.cthickening |h| (tsupport η) := by
    intro x hx
    rw [Function.mem_support] at hx
    have h_unfold :
        DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          (d := Module.finrank ℝ E) k h η D.uChart x =
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k (-h)
          (fun y : EuclN => η y ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h D.uChart y) x := rfl
    rw [h_unfold] at hx
    have hh_neg : (-h) ≠ 0 := neg_ne_zero.mpr hh
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hh_neg
        (fun y : EuclN => η y ^ 2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart y) x] at hx
    have h_num_ne : (η (x + (-h) • EuclideanSpace.single k 1))^2 *
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h D.uChart
            (x + (-h) • EuclideanSpace.single k 1)) -
        (η x)^2 * (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h D.uChart x) ≠ 0 := by
      intro h_zero
      apply hx
      rw [h_zero, zero_div]
    by_cases hηx : η x = 0
    · have hFx_zero : (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart x) = 0 := by
        rw [show (η x)^2 = 0 from by rw [hηx]; ring, zero_mul]
      rw [hFx_zero, sub_zero] at h_num_ne
      have hηy_ne : η (x + (-h) • EuclideanSpace.single k 1) ≠ 0 := by
        intro h_zero
        apply h_num_ne
        rw [show (η (x + (-h) • EuclideanSpace.single k 1))^2 = 0 from by
          rw [h_zero]; ring, zero_mul]
      have hy_in_support :
          x + (-h) • EuclideanSpace.single k 1 ∈ tsupport η :=
        subset_tsupport η (Function.mem_support.mpr hηy_ne)
      refine Metric.mem_cthickening_of_dist_le _
        (x + (-h) • EuclideanSpace.single k 1) |h| (tsupport η) hy_in_support ?_
      rw [dist_eq_norm]
      have h_diff_eq : x - (x + (-h) • EuclideanSpace.single k 1) =
          h • EuclideanSpace.single k 1 := by
        rw [sub_add_eq_sub_sub]
        rw [sub_self, zero_sub, neg_smul, neg_neg]
      rw [h_diff_eq]
      rw [norm_smul]
      have hsing : ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
      rw [hsing, mul_one, Real.norm_eq_abs]
    · have hx_in_support : x ∈ tsupport η :=
        subset_tsupport η (Function.mem_support.mpr hηx)
      exact h_self_subset_cthick_h hx_in_support
  have h_c_term_eq :
      cTermChartBilinear (I := I) (M := M) D K_0 η k h =
      ∫ x in (Set.univ : Set EuclN), B.c x * D.uChart x *
        DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          (d := Module.finrank ℝ E) k h η D.uChart x
        ∂(volume : Measure EuclN) := by
    unfold cTermChartBilinear
    have h_support_in_cthick_h_K_0 :
        Function.support
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart) ⊆
        Metric.cthickening |h| K_0 := by
      rw [hK_0_def]; exact h_test_support_in_cthick_h
    have h_cthick_h_K_0_subset_cthick1 :
        Metric.cthickening |h| K_0 ⊆ Metric.cthickening R₀ (tsupport η) := by
      rw [hK_0_def]; exact h_cthick_h_subset_cthickR0
    have h_Bc_match_on_support : ∀ x ∈ Metric.cthickening |h| K_0,
        B.c x = densityOnEuclid (I := I) g α x := fun x hx =>
      h_B_c_match x (h_cthick_h_K_0_subset_cthick1 hx)
    have h_cthick_h_K_0_meas : MeasurableSet (Metric.cthickening |h| K_0) :=
      Metric.isClosed_cthickening.measurableSet
    have h_F_zero_off : ∀ x ∉ Metric.cthickening |h| K_0,
        B.c x * D.uChart x *
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart x) = 0 := by
      intro x hx
      have h_test_zero :
          DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart x = 0 := by
        by_contra h_ne
        exact hx (h_support_in_cthick_h_K_0 h_ne)
      rw [h_test_zero, mul_zero]
    have h_step_a :
        (∫ x in Metric.cthickening |h| K_0,
          densityOnEuclid (I := I) g α x * D.uChart x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              (d := Module.finrank ℝ E) k h η D.uChart x
            ∂(volume : Measure EuclN)) =
        (∫ x in Metric.cthickening |h| K_0,
          B.c x * D.uChart x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              (d := Module.finrank ℝ E) k h η D.uChart x
          ∂(volume : Measure EuclN)) := by
      refine setIntegral_congr_fun h_cthick_h_K_0_meas ?_
      intro x hx
      simp only
      rw [← h_Bc_match_on_support x hx]
    rw [h_step_a]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h_F_zero_off,
        ← MeasureTheory.setIntegral_univ]
  have h_f_term_eq :
      fTermChartBilinear (I := I) (M := M) D K_0 η k h =
      ∫ x in (Set.univ : Set EuclN),
        (densityOnEuclid (I := I) g α x * D.fChart x) *
        DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
          (d := Module.finrank ℝ E) k h η D.uChart x
        ∂(volume : Measure EuclN) := by
    unfold fTermChartBilinear
    have h_support_in_cthick_h_K_0 :
        Function.support
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart) ⊆
        Metric.cthickening |h| K_0 := by
      rw [hK_0_def]; exact h_test_support_in_cthick_h
    have h_cthick_h_K_0_meas : MeasurableSet (Metric.cthickening |h| K_0) :=
      Metric.isClosed_cthickening.measurableSet
    have h_F_zero_off : ∀ x ∉ Metric.cthickening |h| K_0,
        (densityOnEuclid (I := I) g α x * D.fChart x) *
          (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart x) = 0 := by
      intro x hx
      have h_test_zero :
          DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart x = 0 := by
        by_contra h_ne
        exact hx (h_support_in_cthick_h_K_0 h_ne)
      rw [h_test_zero, mul_zero]
    have h_step_a :
        (∫ x in Metric.cthickening |h| K_0,
          densityOnEuclid (I := I) g α x * D.fChart x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              (d := Module.finrank ℝ E) k h η D.uChart x
          ∂(volume : Measure EuclN)) =
        (∫ x in Metric.cthickening |h| K_0,
          (densityOnEuclid (I := I) g α x * D.fChart x) *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              (d := Module.finrank ℝ E) k h η D.uChart x
          ∂(volume : Measure EuclN)) := by
      rfl
    rw [h_step_a]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h_F_zero_off,
        ← MeasureTheory.setIntegral_univ]
  have h_cross_1_eq :
      cross1TermChartBilinear (I := I) (M := M) D K_0 η k h =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E), ∫ x,
            2 * DifferentialGeometry.Analysis.Sobolev.translate
              (d := Module.finrank ℝ E) k h
              (fun y : EuclN => B.a y i j) x * (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial i) x *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h D.uChart x
          ∂(volume : Measure EuclN) := by
    unfold cross1TermChartBilinear
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    have h_compl_zero : ∀ x ∉ K_0,
        2 * DifferentialGeometry.Analysis.Sobolev.translate
          (d := Module.finrank ℝ E) k h
          (fun y : EuclN => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial i) x *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h D.uChart x = 0 := by
      intro x hx
      rw [hK_0_def] at hx
      have hη_zero : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hη_zero]; ring
    have hK_0_meas : MeasurableSet K_0 := by
      rw [hK_0_def]; exact (isClosed_tsupport η).measurableSet
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_compl_zero]
    refine setIntegral_congr_fun hK_0_meas ?_
    intro x hx
    rw [hK_0_def] at hx
    simp only
    rw [h_translate_Ba_eq_on_tsupport i j x hx]
  have h_cross_2_eq :
      cross2TermChartBilinear (I := I) (M := M) D K_0 η k h =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E), ∫ x,
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h
              (fun y : EuclN => B.a y i j) x * (η x)^2 *
            ((D.weakPartial i) x) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial j) x
          ∂(volume : Measure EuclN) := by
    unfold cross2TermChartBilinear
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    have h_compl_zero : ∀ x ∉ K_0,
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y : EuclN => B.a y i j) x * (η x)^2 *
        (D.weakPartial i x) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial j) x = 0 := by
      intro x hx
      rw [hK_0_def] at hx
      have hη_zero : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hη_zero]; ring
    have hK_0_meas : MeasurableSet K_0 := by
      rw [hK_0_def]; exact (isClosed_tsupport η).measurableSet
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_compl_zero]
    refine setIntegral_congr_fun hK_0_meas ?_
    intro x hx
    rw [hK_0_def] at hx
    simp only
    rw [h_diffQuot_Ba_eq_on_tsupport i j x hx]
  have h_cross_3_eq :
      cross3TermChartBilinear (I := I) (M := M) D K_0 η k h =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E), ∫ x,
            2 * DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h
              (fun y : EuclN => B.a y i j) x * (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            ((D.weakPartial i) x) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h D.uChart x
          ∂(volume : Measure EuclN) := by
    unfold cross3TermChartBilinear
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    have h_compl_zero : ∀ x ∉ K_0,
        2 * DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h
          (fun y : EuclN => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        (D.weakPartial i x) *
        DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h D.uChart x = 0 := by
      intro x hx
      rw [hK_0_def] at hx
      have hη_zero : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hη_zero]; ring
    have hK_0_meas : MeasurableSet K_0 := by
      rw [hK_0_def]; exact (isClosed_tsupport η).measurableSet
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_compl_zero]
    refine setIntegral_congr_fun hK_0_meas ?_
    intro x hx
    rw [hK_0_def] at hx
    simp only
    rw [h_diffQuot_Ba_eq_on_tsupport i j x hx]
  set A_1 : ℝ :=
    ∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E), ∫ x,
          2 * DifferentialGeometry.Analysis.Sobolev.translate
            (d := Module.finrank ℝ E) k h
            (fun y : EuclN => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial i) x *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart x
        ∂(volume : Measure EuclN) with hA_1_def
  set A_2 : ℝ :=
    ∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E), ∫ x,
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h
            (fun y : EuclN => B.a y i j) x * (η x)^2 *
          ((D.weakPartial i) x) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial j) x
        ∂(volume : Measure EuclN) with hA_2_def
  set A_3 : ℝ :=
    ∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E), ∫ x,
          2 * DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h
            (fun y : EuclN => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          ((D.weakPartial i) x) *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart x
        ∂(volume : Measure EuclN) with hA_3_def
  set A_f : ℝ :=
    ∫ x in (Set.univ : Set EuclN),
      (densityOnEuclid (I := I) g α x * D.fChart x) *
      DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
        (d := Module.finrank ℝ E) k h η D.uChart x
      ∂(volume : Measure EuclN) with hA_f_def
  set A_c : ℝ :=
    ∫ x in (Set.univ : Set EuclN), B.c x * D.uChart x *
      DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
        (d := Module.finrank ℝ E) k h η D.uChart x
      ∂(volume : Measure EuclN) with hA_c_def
  have h_principal_in_A :
      principalTermChartBilinear (I := I) (M := M) D K_0 η k h =
        A_c - A_1 - A_2 - A_3 - A_f := by
    rw [h_principal_eq, h_c_term_eq, h_cross_1_eq, h_cross_2_eq, h_cross_3_eq,
        h_f_term_eq]
  have h_LHS_le_principal_A :
      B.lam *
        ∫ x, (η x)^2 *
          ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial l) x ^ 2
          ∂(volume : Measure EuclN) ≤
      A_c - A_1 - A_2 - A_3 - A_f := by
    rw [← h_LHS_principal_eq, ← h_principal_in_A, ← h_RHS_principal_eq]
    exact h_principal_le
  have h_triangle :
      A_c - A_1 - A_2 - A_3 - A_f ≤
        |A_1| + |A_2| + |A_3| + |A_f| + |A_c| := by
    calc A_c - A_1 - A_2 - A_3 - A_f
        ≤ |A_c - A_1 - A_2 - A_3 - A_f| := le_abs_self _
      _ = |(- A_1) + (-A_2) + (-A_3) + (-A_f) + A_c| := by ring_nf
      _ ≤ |-A_1| + |-A_2| + |-A_3| + |-A_f| + |A_c| := by
          have h1 := abs_add_le ((- A_1) + (-A_2) + (-A_3) + (-A_f)) A_c
          have h2 := abs_add_le ((- A_1) + (-A_2) + (-A_3)) (-A_f)
          have h3 := abs_add_le ((- A_1) + (-A_2)) (-A_3)
          have h4 := abs_add_le (-A_1) (-A_2)
          linarith
      _ = |A_1| + |A_2| + |A_3| + |A_f| + |A_c| := by
          rw [abs_neg, abs_neg, abs_neg, abs_neg]
  exact h_LHS_le_principal_A.trans h_triangle

end ChartBilinearH1Compl

end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/UniformDiffQuotBoundFromDomain/Coercivity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/H2Regularity/UniformDifferenceQuotient.lean ======
section


noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {d : ℕ} [NeZero d]

local notation "Eucl" => EuclideanSpace ℝ (Fin d)

private lemma sq_le_finset_sum_sq
    {n : ℕ} {α : Type*} (f : Fin n → α → ℝ) (i : Fin n) (x : α) :
    (f i x)^2 ≤ ∑ l : Fin n, (f l x)^2 :=
  Finset.single_le_sum (f := fun l => (f l x)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private lemma sq_eLpNorm_two_eq_lintegral_enorm_sq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f 2 μ) ^ 2 = ∫⁻ x, (‖f x‖ₑ : ℝ≥0∞) ^ 2 ∂μ := by
  classical
  have h2_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_ne_top : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := μ) h2_ne_zero h2_ne_top hf]
  have h2_toReal : ((2 : ℝ≥0∞)).toReal = 2 := by show ENNReal.toReal 2 = 2; rfl
  rw [h2_toReal]
  have h_inner_eq : ∫⁻ x, (‖f x‖ₑ : ℝ≥0∞) ^ (2 : ℝ) ∂μ =
      ∫⁻ x, (‖f x‖ₑ : ℝ≥0∞) ^ 2 ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards with x
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast]
  rw [h_inner_eq]
  rw [← ENNReal.rpow_natCast _ 2]
  rw [← ENNReal.rpow_mul]
  norm_num

private lemma lintegral_ofReal_eq_ofReal_integral
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg_int : Integrable g μ) (hg_nn : 0 ≤ᵐ[μ] g) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂μ = ENNReal.ofReal (∫ x, g x ∂μ) := by
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]

private lemma sq_eLpNorm_two_le_of_integral_sum_sq_le
    {n : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Fin n → α → ℝ)
    (h_sum_int : Integrable (fun x => ∑ l : Fin n, (f l x) ^ 2) μ)
    (i : Fin n) {S : ℝ}
    (hfi : AEStronglyMeasurable (f i) μ)
    (h_sum_le : ∫ x, ∑ l : Fin n, (f l x) ^ 2 ∂μ ≤ S) :
    (eLpNorm (f i) 2 μ)^ 2 ≤ ENNReal.ofReal S := by
  classical
  have h_sum_nn : 0 ≤ᵐ[μ] (fun x => ∑ l : Fin n, (f l x)^2) := by
    refine Filter.Eventually.of_forall ?_
    intro x
    exact Finset.sum_nonneg (fun l _ => sq_nonneg _)
  have h_pt : ∀ x : α,
      (‖f i x‖ₑ : ℝ≥0∞)^ 2 ≤
        ENNReal.ofReal (∑ l : Fin n, (f l x)^2) := by
    intro x
    have h_lhs_eq :
        (‖f i x‖ₑ : ℝ≥0∞)^ 2 = ENNReal.ofReal ((f i x)^2) := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
        sq_abs]
    rw [h_lhs_eq]
    exact ENNReal.ofReal_le_ofReal (sq_le_finset_sum_sq f i x)
  have h_lint_le :
      ∫⁻ x, (‖f i x‖ₑ : ℝ≥0∞)^ 2 ∂μ ≤
        ∫⁻ x, ENNReal.ofReal (∑ l : Fin n, (f l x)^2) ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards with x using h_pt x
  have h_sum_int_eq :
      ∫⁻ x, ENNReal.ofReal (∑ l : Fin n, (f l x)^2) ∂μ =
        ENNReal.ofReal (∫ x, ∑ l : Fin n, (f l x)^2 ∂μ) :=
    lintegral_ofReal_eq_ofReal_integral h_sum_int h_sum_nn
  rw [sq_eLpNorm_two_eq_lintegral_enorm_sq μ (f i) hfi]
  refine h_lint_le.trans ?_
  rw [h_sum_int_eq]
  exact ENNReal.ofReal_le_ofReal h_sum_le

private lemma le_sqrt_of_sq_le {x y : ℝ≥0∞} (h : x ^ 2 ≤ y) :
    x ≤ y ^ ((1 : ℝ) / 2) := by
  have h_xpow : x = (x^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← ENNReal.rpow_natCast x 2]
    rw [← ENNReal.rpow_mul]
    norm_num
  conv_lhs => rw [h_xpow]
  exact ENNReal.rpow_le_rpow h (by norm_num)

private lemma sqrt_ofReal_eq_ofReal_sqrt {S : ℝ} (hS : 0 ≤ S) :
    (ENNReal.ofReal S) ^ ((1 : ℝ) / 2) = ENNReal.ofReal (Real.sqrt S) := by
  rw [show S = Real.sqrt S * Real.sqrt S from (Real.mul_self_sqrt hS).symm]
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  rw [show (ENNReal.ofReal (Real.sqrt S)) * (ENNReal.ofReal (Real.sqrt S)) =
    (ENNReal.ofReal (Real.sqrt S))^ 2 from by ring]
  rw [← ENNReal.rpow_natCast _ 2]
  rw [← ENNReal.rpow_mul]
  norm_num

private lemma eLpNorm_two_le_ofReal_sqrt
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {S : ℝ} (hS : 0 ≤ S)
    (h_sq : (eLpNorm f 2 μ) ^ 2 ≤ ENNReal.ofReal S) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt S) := by
  have h_pow := le_sqrt_of_sq_le h_sq
  rw [sqrt_ofReal_eq_ofReal_sqrt hS] at h_pow
  exact h_pow

theorem uniform_diffQuot_bound
    (B : SmoothEllipticBilinearForm
      d (Set.univ : Set Eucl))
    {u_g f_g : Eucl → ℝ}
    (hu_g_l2 : MemLp u_g 2 (volume : Measure Eucl))
    (hf_g_l2_local : ∀ {Ω' : Set Eucl}, IsCompact (closure Ω') →
      MemLp f_g 2 ((volume : Measure Eucl).restrict Ω'))
    {g_g : Fin d → Eucl → ℝ}
    (hg_g_l2 : ∀ i, MemLp (g_g i) 2 (volume : Measure Eucl))
    {η : Eucl → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : Eucl, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' Ω'' : Set Eucl} (hΩ' : IsOpen Ω')
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (hη_one_on_Ω'' : ∀ x ∈ Ω'', η x = 1)
    (hΩ''_meas : MeasurableSet Ω'')
    (h_diffQuot_u_bound :
      ∀ (k : Fin d),
      ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
        ∫ x in tsupport η,
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g x)^2
          ∂(volume : Measure Eucl) ≤
          ∫ x in Ω', ∑ l : Fin d, ((g_g l) x) ^ 2
            ∂(volume : Measure Eucl))
    (h_testFunction_sq_bound :
      ∀ (k : Fin d),
      ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
        ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u_g x)^2 ∂(volume : Measure Eucl) ≤
          8 * N^2 *
            ∫ x in tsupport η,
                (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g x)^2
              ∂(volume : Measure Eucl) +
          2 * ∫ x, (η x)^2 *
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g k) x)^2
            ∂(volume : Measure Eucl))
    (h_coercivity :
      ∀ (k : Fin d),
      ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ l : Fin d,
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g l) x ^ 2
        ∂(volume : Measure Eucl) ≤
        |∑ i : Fin d,
          ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : Eucl => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g x
            ∂(volume : Measure Eucl)| +
        |∑ i : Fin d,
          ∑ j : Fin d, ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : Eucl => B.a y i j) x * (η x)^2 *
              ((g_g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g j) x
            ∂(volume : Measure Eucl)| +
        |∑ i : Fin d,
          ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : Eucl => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g_g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g x
            ∂(volume : Measure Eucl)| +
        |∫ x in (Set.univ : Set Eucl), f_g x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u_g x| +
        |∫ x in (Set.univ : Set Eucl), B.c x * u_g x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u_g x ∂(volume : Measure Eucl)|) :
    ∃ MBound : Fin d → Fin d → ℝ,
      (∀ i k, 0 ≤ MBound i k) ∧
      (∀ (i k : Fin d) (h : ℝ),
        0 < |h| → |h| ≤ R₀ →
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := d) k h (g_g i)) 2
            ((volume : Measure Eucl).restrict Ω'')
          ≤ ENNReal.ofReal (MBound i k)) := by
  classical
  have h_per_k :
      ∀ (k : Fin d),
      ∃ C_k : ℝ, 0 ≤ C_k ∧ ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
        (B.lam / 2) * ∫ x in Ω'',
            ∑ l : Fin d,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g l) x ^ 2
          ∂(volume : Measure Eucl) ≤
          C_k * (∫ x in Ω', ∑ l : Fin d, ((g_g l) x) ^ 2
                  ∂(volume : Measure Eucl) +
              ∫ x in Ω', (u_g x)^2 ∂(volume : Measure Eucl) +
              ∫ x in Ω', (f_g x)^2 ∂(volume : Measure Eucl)) := by
    intro k
    exact nirenberg_diffQuot_g_localL2_bound (d := d)
      B hu_g_l2 hf_g_l2_local hg_g_l2
      hη hη_support hη_range hN h_fderiv_eta hΩ' (Set.subset_univ _) hΩ'_compact
      hh_support_in_Ω' hη_one_on_Ω'' hΩ''_meas k
      (h_diffQuot_u_bound k)
      (h_testFunction_sq_bound k)
      (h_coercivity k)
  set G_total : ℝ :=
    (∫ x in Ω', ∑ l : Fin d, ((g_g l) x) ^ 2
      ∂(volume : Measure Eucl) +
      ∫ x in Ω', (u_g x)^2 ∂(volume : Measure Eucl) +
      ∫ x in Ω', (f_g x)^2 ∂(volume : Measure Eucl)) with hG_total_def
  have hG_total_nn : 0 ≤ G_total := by
    rw [hG_total_def]
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · refine integral_nonneg ?_
      intro x
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    · refine integral_nonneg ?_
      intro x; exact sq_nonneg _
    · refine integral_nonneg ?_
      intro x; exact sq_nonneg _
  have ellipticity_pos : 0 < B.lam := B.ellipticity_pos
  have hlam_half_pos : 0 < B.lam / 2 := by linarith
  let CkChoice : Fin d → ℝ := fun k => Classical.choose (h_per_k k)
  have CkChoice_spec : ∀ k, 0 ≤ CkChoice k ∧
      ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
        (B.lam / 2) * ∫ x in Ω'',
            ∑ l : Fin d,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g l) x ^ 2
          ∂(volume : Measure Eucl) ≤
          CkChoice k * G_total := fun k => Classical.choose_spec (h_per_k k)
  set MBound : Fin d → Fin d → ℝ :=
    fun _ k => Real.sqrt ((2 / B.lam) * CkChoice k * G_total) with hM_bound_def
  refine ⟨MBound, ?_, ?_⟩
  · intro i k
    rw [hM_bound_def]
    exact Real.sqrt_nonneg _
  · intro i k h hh hh_le
    have habs_pos : 0 < |h| := hh
    have hh_ne : h ≠ 0 := abs_ne_zero.mp (ne_of_gt habs_pos)
    have hk_spec := (CkChoice_spec k).2 hh_ne hh_le
    set sumInt : ℝ :=
      ∫ x in Ω'',
        ∑ l : Fin d,
          DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g l) x ^ 2
        ∂(volume : Measure Eucl) with hsumInt_def
    set S : ℝ := (2 / B.lam) * CkChoice k * G_total with hS_def
    have hS_nn : 0 ≤ S := by
      rw [hS_def]
      refine mul_nonneg (mul_nonneg ?_ (CkChoice_spec k).1) hG_total_nn
      have : (0 : ℝ) ≤ 2 := by norm_num
      exact div_nonneg this ellipticity_pos.le
    have h_sumInt_le_S : sumInt ≤ S := by
      have h_factor : (2 / B.lam) > 0 := by positivity
      have h_step2 : sumInt = (2 / B.lam) * ((B.lam / 2) * sumInt) := by
        rw [← mul_assoc]
        rw [show (2 / B.lam) * (B.lam / 2) = 1 from by field_simp]
        rw [one_mul]
      rw [h_step2, hS_def]
      have h_rhs_eq : (2 / B.lam) * CkChoice k * G_total =
          (2 / B.lam) * (CkChoice k * G_total) := by ring
      rw [h_rhs_eq]
      exact mul_le_mul_of_nonneg_left hk_spec h_factor.le
    have h_per_l_int :
        ∀ l : Fin d,
          Integrable
            (fun x => (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := d) k h (g_g l) x)^2)
            ((volume : Measure Eucl).restrict Ω'') := by
      intro l
      have h_dq_l2_global :
          MemLp
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := d) k h (g_g l)) 2
            (volume : Measure Eucl) :=
        memLp_diffQuot_two (d := d) k h (hg_g_l2 l)
      have h_dq_l2_restrict :
          MemLp
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := d) k h (g_g l)) 2
            ((volume : Measure Eucl).restrict Ω'') :=
        h_dq_l2_global.restrict _
      exact h_dq_l2_restrict.integrable_sq
    have h_sum_int :
        Integrable
          (fun x => ∑ l : Fin d,
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := d) k h (g_g l) x)^2)
          ((volume : Measure Eucl).restrict Ω'') := by
      have h_aux := integrable_finsetSum
        (Finset.univ : Finset (Fin d))
        (fun l _ => h_per_l_int l)
      have h_eq :
          (fun x : Eucl => ∑ l : Fin d,
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := d) k h (g_g l) x)^2) =
          (fun x : Eucl => ∑ l ∈ (Finset.univ : Finset (Fin d)),
            (fun y => (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := d) k h (g_g l) y)^2) x) := by
        funext x; rfl
      rw [h_eq]; exact h_aux
    have h_per_i_sq :
        (eLpNorm (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := d) k h (g_g i)) 2
          ((volume : Measure Eucl).restrict Ω''))^ 2 ≤
          ENNReal.ofReal S := by
      refine sq_eLpNorm_two_le_of_integral_sum_sq_le
        (n := d)
        (μ := (volume : Measure Eucl).restrict Ω'')
        (fun l => DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := d) k h (g_g l)) h_sum_int i
        ((memLp_diffQuot_two (d := d) k h (hg_g_l2 i)).restrict Ω'').aestronglyMeasurable ?_
      exact h_sumInt_le_S
    have h_concl :
        eLpNorm (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := d) k h (g_g i)) 2
          ((volume : Measure Eucl).restrict Ω'') ≤
          ENNReal.ofReal (Real.sqrt S) :=
      eLpNorm_two_le_ofReal_sqrt hS_nn h_per_i_sq
    have hM_eq : MBound i k = Real.sqrt S := by rw [hM_bound_def, hS_def]
    rw [hM_eq]
    exact h_concl

theorem uniform_diffQuot_bound_quantitative
    (B : SmoothEllipticBilinearForm
      d (Set.univ : Set Eucl))
    {u_g f_g : Eucl → ℝ}
    (hu_g_l2 : MemLp u_g 2 (volume : Measure Eucl))
    (hf_g_l2_local : ∀ {Ω' : Set Eucl}, IsCompact (closure Ω') →
      MemLp f_g 2 ((volume : Measure Eucl).restrict Ω'))
    {g_g : Fin d → Eucl → ℝ}
    (hg_g_l2 : ∀ i, MemLp (g_g i) 2 (volume : Measure Eucl))
    {η : Eucl → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : Eucl, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' Ω'' : Set Eucl} (hΩ' : IsOpen Ω')
    (hΩ'_compact : IsCompact (closure Ω'))
    {R₀ : ℝ}
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (hη_one_on_Ω'' : ∀ x ∈ Ω'', η x = 1)
    (hΩ''_meas : MeasurableSet Ω'')
    (h_diffQuot_u_bound :
      ∀ (k : Fin d),
      ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
        ∫ x in tsupport η,
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g x)^2
          ∂(volume : Measure Eucl) ≤
          ∫ x in Ω', ∑ l : Fin d, ((g_g l) x) ^ 2
            ∂(volume : Measure Eucl))
    (h_testFunction_sq_bound :
      ∀ (k : Fin d),
      ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
        ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u_g x)^2 ∂(volume : Measure Eucl) ≤
          8 * N^2 *
            ∫ x in tsupport η,
                (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g x)^2
              ∂(volume : Measure Eucl) +
          2 * ∫ x, (η x)^2 *
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g k) x)^2
            ∂(volume : Measure Eucl))
    (h_coercivity :
      ∀ (k : Fin d),
      ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ l : Fin d,
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g l) x ^ 2
        ∂(volume : Measure Eucl) ≤
        |∑ i : Fin d,
          ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : Eucl => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g x
            ∂(volume : Measure Eucl)| +
        |∑ i : Fin d,
          ∑ j : Fin d, ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : Eucl => B.a y i j) x * (η x)^2 *
              ((g_g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g j) x
            ∂(volume : Measure Eucl)| +
        |∑ i : Fin d,
          ∑ j : Fin d, ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : Eucl => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g_g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g x
            ∂(volume : Measure Eucl)| +
        |∫ x in (Set.univ : Set Eucl), f_g x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u_g x| +
        |∫ x in (Set.univ : Set Eucl), B.c x * u_g x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u_g x ∂(volume : Measure Eucl)|) :
    ∀ ⦃i k : Fin d⦄ ⦃h : ℝ⦄,
      0 < |h| → |h| ≤ R₀ →
        eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := d) k h (g_g i)) 2
          ((volume : Measure Eucl).restrict Ω'')
        ≤ ENNReal.ofReal (Real.sqrt ((2 / B.lam) *
            nirenbergMasterYoungConstant B N hΩ'_compact k *
            (∫ x in Ω', ∑ l : Fin d, ((g_g l) x) ^ 2
                ∂(volume : Measure Eucl) +
              ∫ x in Ω', (u_g x)^2 ∂(volume : Measure Eucl) +
              ∫ x in Ω', (f_g x)^2 ∂(volume : Measure Eucl)))) := by
  classical
  intro i k h hh hh_le
  have habs_pos : 0 < |h| := hh
  have hh_ne : h ≠ 0 := abs_ne_zero.mp (ne_of_gt habs_pos)
  have hk_spec :
      (B.lam / 2) * ∫ x in Ω'',
          ∑ l : Fin d,
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g l) x ^ 2
        ∂(volume : Measure Eucl) ≤
        nirenbergMasterYoungConstant B N hΩ'_compact k *
          (∫ x in Ω', ∑ l : Fin d, ((g_g l) x) ^ 2
                  ∂(volume : Measure Eucl) +
              ∫ x in Ω', (u_g x)^2 ∂(volume : Measure Eucl) +
              ∫ x in Ω', (f_g x)^2 ∂(volume : Measure Eucl)) :=
    nirenberg_diffQuot_g_localL2_bound_quantitative (d := d)
      B hu_g_l2 hf_g_l2_local hg_g_l2
      hη hη_support hη_range hN h_fderiv_eta hΩ' (Set.subset_univ _) hΩ'_compact
      hh_support_in_Ω' hη_one_on_Ω'' hΩ''_meas k
      (h_diffQuot_u_bound k)
      (h_testFunction_sq_bound k)
      (h_coercivity k) hh_ne hh_le
  set G_total : ℝ :=
    (∫ x in Ω', ∑ l : Fin d, ((g_g l) x) ^ 2
      ∂(volume : Measure Eucl) +
      ∫ x in Ω', (u_g x)^2 ∂(volume : Measure Eucl) +
      ∫ x in Ω', (f_g x)^2 ∂(volume : Measure Eucl)) with hG_total_def
  have hG_total_nn : 0 ≤ G_total := by
    rw [hG_total_def]
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · refine integral_nonneg ?_
      intro x
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    · refine integral_nonneg ?_
      intro x; exact sq_nonneg _
    · refine integral_nonneg ?_
      intro x; exact sq_nonneg _
  have ellipticity_pos : 0 < B.lam := B.ellipticity_pos
  have hlam_half_pos : 0 < B.lam / 2 := by linarith
  have hC_nn : 0 ≤ nirenbergMasterYoungConstant B N hΩ'_compact k :=
    nirenbergMasterYoungConstant_nonneg B hN hΩ'_compact k
  set sumInt : ℝ :=
    ∫ x in Ω'',
      ∑ l : Fin d,
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g l) x ^ 2
      ∂(volume : Measure Eucl) with hsumInt_def
  set S : ℝ :=
    (2 / B.lam) * nirenbergMasterYoungConstant B N hΩ'_compact k * G_total
    with hS_def
  have hS_nn : 0 ≤ S := by
    rw [hS_def]
    refine mul_nonneg (mul_nonneg ?_ hC_nn) hG_total_nn
    have : (0 : ℝ) ≤ 2 := by norm_num
    exact div_nonneg this ellipticity_pos.le
  have h_sumInt_le_S : sumInt ≤ S := by
    have h_factor : (2 / B.lam) > 0 := by positivity
    have h_step2 : sumInt = (2 / B.lam) * ((B.lam / 2) * sumInt) := by
      rw [← mul_assoc]
      rw [show (2 / B.lam) * (B.lam / 2) = 1 from by field_simp]
      rw [one_mul]
    rw [h_step2, hS_def]
    have h_rhs_eq :
        (2 / B.lam) * nirenbergMasterYoungConstant B N hΩ'_compact k * G_total =
          (2 / B.lam) *
            (nirenbergMasterYoungConstant B N hΩ'_compact k * G_total) := by
      ring
    rw [h_rhs_eq]
    exact mul_le_mul_of_nonneg_left hk_spec h_factor.le
  have h_per_l_int :
      ∀ l : Fin d,
        Integrable
          (fun x => (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := d) k h (g_g l) x)^2)
          ((volume : Measure Eucl).restrict Ω'') := by
    intro l
    have h_dq_l2_global :
        MemLp
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := d) k h (g_g l)) 2
          (volume : Measure Eucl) :=
      memLp_diffQuot_two (d := d) k h (hg_g_l2 l)
    have h_dq_l2_restrict :
        MemLp
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := d) k h (g_g l)) 2
          ((volume : Measure Eucl).restrict Ω'') :=
      h_dq_l2_global.restrict _
    exact h_dq_l2_restrict.integrable_sq
  have h_sum_int :
      Integrable
        (fun x => ∑ l : Fin d,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := d) k h (g_g l) x)^2)
        ((volume : Measure Eucl).restrict Ω'') := by
    have h_aux := integrable_finsetSum
      (Finset.univ : Finset (Fin d))
      (fun l _ => h_per_l_int l)
    have h_eq :
        (fun x : Eucl => ∑ l : Fin d,
          (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := d) k h (g_g l) x)^2) =
        (fun x : Eucl => ∑ l ∈ (Finset.univ : Finset (Fin d)),
          (fun y => (DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := d) k h (g_g l) y)^2) x) := by
      funext x; rfl
    rw [h_eq]; exact h_aux
  have h_per_i_sq :
      (eLpNorm (DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := d) k h (g_g i)) 2
        ((volume : Measure Eucl).restrict Ω''))^ 2 ≤
        ENNReal.ofReal S := by
    refine sq_eLpNorm_two_le_of_integral_sum_sq_le
      (n := d)
      (μ := (volume : Measure Eucl).restrict Ω'')
      (fun l => DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := d) k h (g_g l)) h_sum_int i
      ((memLp_diffQuot_two (d := d) k h (hg_g_l2 i)).restrict Ω'').aestronglyMeasurable ?_
    exact h_sumInt_le_S
  exact eLpNorm_two_le_ofReal_sqrt hS_nn h_per_i_sq

end DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/H2Regularity/UniformDifferenceQuotient.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/UniformDiffQuotBoundFromDomain/DataBounds.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartBilinearH1Compl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma sq_eLpNorm_two_eq_ofReal_integral_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {v : α → ℝ}
    (hv : MemLp v 2 μ) :
    (eLpNorm v 2 μ) ^ 2 = ENNReal.ofReal (∫ x, v x ^ 2 ∂μ) := by
  classical
  have h_sq_lintegral :
      (eLpNorm v 2 μ) ^ 2 = ∫⁻ x, (‖v x‖ₑ : ℝ≥0∞) ^ 2 ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))
      hv.aestronglyMeasurable]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by show ENNReal.toReal 2 = 2; rfl
    rw [h2]
    have h_inner_eq : ∫⁻ x, (‖v x‖ₑ : ℝ≥0∞) ^ (2 : ℝ) ∂μ =
        ∫⁻ x, (‖v x‖ₑ : ℝ≥0∞) ^ 2 ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards with x
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast]
    rw [h_inner_eq, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
    norm_num
  rw [h_sq_lintegral]
  have h_pt : ∀ x : α, (‖v x‖ₑ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (v x ^ 2) := by
    intro x
    rw [← Real.enorm_eq_ofReal (sq_nonneg _)]
    rw [show v x ^ 2 = v x * v x from by ring, enorm_mul]
    rw [show (‖v x‖ₑ : ℝ≥0∞) ^ 2 = ‖v x‖ₑ * ‖v x‖ₑ from by ring]
  rw [lintegral_congr (fun x => h_pt x)]
  have h_sq_int : Integrable (fun x => v x ^ 2) μ := by
    have := hv.integrable_sq
    simpa [pow_two] using this
  have h_sq_nn : 0 ≤ᵐ[μ] fun x => v x ^ 2 :=
    Filter.Eventually.of_forall (fun x => sq_nonneg _)
  exact (ofReal_integral_eq_lintegral_ofReal h_sq_int h_sq_nn).symm

private lemma integral_sq_eq_eLpNorm_two_toReal_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {v : α → ℝ}
    (hv : MemLp v 2 μ) :
    ∫ x, v x ^ 2 ∂μ = (eLpNorm v 2 μ).toReal ^ 2 := by
  have h_sq := sq_eLpNorm_two_eq_ofReal_integral_sq (μ := μ) hv
  have h_int_nn : 0 ≤ ∫ x, v x ^ 2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg _)
  have h_toReal :
      ((eLpNorm v 2 μ) ^ 2).toReal = (eLpNorm v 2 μ).toReal ^ 2 :=
    ENNReal.toReal_pow _ 2
  rw [h_sq] at h_toReal
  rw [ENNReal.toReal_ofReal h_int_nn] at h_toReal
  exact h_toReal

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma sq_cutoffPartial_le
    {χ : EuclN → ℝ} {u w : EuclN → ℝ}
    {M_χ M_dχ : ℝ} {l : Fin (Module.finrank ℝ E)}
    (hM_χ_bd : ∀ x : EuclN, |χ x| ≤ M_χ)
    (hM_dχ_bd : ∀ x : EuclN,
      |(fderiv ℝ χ x) (EuclideanSpace.single l 1)| ≤ M_dχ)
    (x : EuclN) :
    ((fderiv ℝ χ x) (EuclideanSpace.single l 1) * u x + χ x * w x) ^ 2 ≤
      2 * M_dχ ^ 2 * (u x) ^ 2 + 2 * M_χ ^ 2 * (w x) ^ 2 := by
  set a : ℝ := (fderiv ℝ χ x) (EuclideanSpace.single l 1) * u x with ha_def
  set b : ℝ := χ x * w x with hb_def
  have h_ab : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    calc
      (a + b) ^ 2 ≤ (a + b) ^ 2 + (a - b) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = 2 * a ^ 2 + 2 * b ^ 2 := by ring
  have h_a_sq : a ^ 2 ≤ M_dχ ^ 2 * (u x) ^ 2 := by
    rw [ha_def, mul_pow]
    have h_dχ_sq :
        ((fderiv ℝ χ x) (EuclideanSpace.single l 1)) ^ 2 ≤ M_dχ ^ 2 := by
      calc
        ((fderiv ℝ χ x) (EuclideanSpace.single l 1)) ^ 2 =
            |(fderiv ℝ χ x) (EuclideanSpace.single l 1)| ^ 2 := (sq_abs _).symm
        _ ≤ M_dχ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hM_dχ_bd x) 2
    exact mul_le_mul_of_nonneg_right h_dχ_sq (sq_nonneg _)
  have h_b_sq : b ^ 2 ≤ M_χ ^ 2 * (w x) ^ 2 := by
    rw [hb_def, mul_pow]
    have h_χ_sq : (χ x) ^ 2 ≤ M_χ ^ 2 := by
      calc
        (χ x) ^ 2 = |χ x| ^ 2 := (sq_abs _).symm
        _ ≤ M_χ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hM_χ_bd x) 2
    exact mul_le_mul_of_nonneg_right h_χ_sq (sq_nonneg _)
  calc (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := h_ab
    _ ≤ 2 * (M_dχ ^ 2 * (u x) ^ 2) + 2 * (M_χ ^ 2 * (w x) ^ 2) := by gcongr
    _ = 2 * M_dχ ^ 2 * (u x) ^ 2 + 2 * M_χ ^ 2 * (w x) ^ 2 := by ring

private lemma memLp_cutoff_mul
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {χ v : α → ℝ} {M_χ : ℝ} (hM_χ_nn : 0 ≤ M_χ)
    (hM_χ_bd : ∀ x : α, |χ x| ≤ M_χ)
    (hχ_aesm : AEStronglyMeasurable χ μ)
    (hv : MemLp v 2 μ) :
    MemLp (fun x => χ x * v x) 2 μ := by
  have h_pt_le : ∀ᵐ x ∂μ, ‖χ x * v x‖ ≤ ‖M_χ * v x‖ := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hM_χ_nn]
    exact mul_le_mul_of_nonneg_right (hM_χ_bd x) (abs_nonneg _)
  exact MemLp.mono (hv.const_mul M_χ) (hχ_aesm.mul hv.aestronglyMeasurable) h_pt_le

theorem cutoff_energy_le_data_eLpNorm_sq
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    {χ : EuclN → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    {M_χ M_dχ : ℝ}
    (hM_χ_bd : ∀ x : EuclN, |χ x| ≤ M_χ)
    (hM_dχ_bd : ∀ (l : Fin (Module.finrank ℝ E)) (x : EuclN),
      |(fderiv ℝ χ x) (EuclideanSpace.single l 1)| ≤ M_dχ)
    {Ω' : Set EuclN}
    (hΩ'_closure_compact : IsCompact (closure Ω'))
    (hΩ'_closure_in : closure Ω' ⊆ chartTargetEuclid (I := I) (M := M) α)
    {fSource : EuclN → ℝ}
    (hfSource : MemLp fSource 2 ((volume : Measure EuclN).restrict (closure Ω')))
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α) :
    (∫ x in Ω', ∑ l : Fin (Module.finrank ℝ E),
        ((fderiv ℝ χ x) (EuclideanSpace.single l 1) * D.uChart x +
          χ x * D.weakPartial l x) ^ 2
      ∂(volume : Measure EuclN)) +
    (∫ x in Ω', (χ x * D.uChart x) ^ 2 ∂(volume : Measure EuclN)) +
    (∫ x in Ω', (χ x * fSource x) ^ 2 ∂(volume : Measure EuclN)) ≤
      (2 * ((Module.finrank ℝ E : ℝ) + 1) * (M_χ ^ 2 + M_dχ ^ 2 + 1)) *
        ((∑ l : Fin (Module.finrank ℝ E),
            (eLpNorm (D.weakPartial l) 2
              ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2) +
          (eLpNorm D.uChart 2
            ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2 +
          (eLpNorm fSource 2
            ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2) := by
  classical
  have hχ_cont : Continuous χ := hχ_smooth.continuous
  have hχ_fderiv_cont : Continuous (fderiv ℝ χ) :=
    hχ_smooth.continuous_fderiv (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
  have hχ_partial_cont : ∀ l : Fin (Module.finrank ℝ E), Continuous
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single l 1)) := fun l =>
    hχ_fderiv_cont.clm_apply continuous_const
  have hχ_aesm : AEStronglyMeasurable χ
      ((volume : Measure EuclN).restrict (closure Ω')) :=
    hχ_cont.aestronglyMeasurable
  have hχ_partial_aesm : ∀ l : Fin (Module.finrank ℝ E), AEStronglyMeasurable
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single l 1))
      ((volume : Measure EuclN).restrict (closure Ω')) := fun l =>
    (hχ_partial_cont l).aestronglyMeasurable
  have hΩ'_closure_meas : MeasurableSet (closure Ω') := isClosed_closure.measurableSet
  have hu_l2 : MemLp D.uChart 2
      ((volume : Measure EuclN).restrict (closure Ω')) :=
    memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
      D.u_chart_memLp_weighted hΩ'_closure_compact hΩ'_closure_meas hΩ'_closure_in
  have hf_l2 : MemLp fSource 2
      ((volume : Measure EuclN).restrict (closure Ω')) := hfSource
  have hwp_l2 : ∀ l : Fin (Module.finrank ℝ E), MemLp (D.weakPartial l) 2
      ((volume : Measure EuclN).restrict (closure Ω')) := fun l =>
    D.weak_partial_locally_memLp l (closure Ω') hΩ'_closure_compact hΩ'_closure_in
  have hM_χ_nn : 0 ≤ M_χ := le_trans (abs_nonneg _) (hM_χ_bd 0)
  have hM_dχ_nn : 0 ≤ M_dχ := by
    obtain ⟨l⟩ : Nonempty (Fin (Module.finrank ℝ E)) :=
      ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
    exact le_trans (abs_nonneg _) (hM_dχ_bd l 0)
  set Sw : ℝ := ∑ l : Fin (Module.finrank ℝ E),
      (eLpNorm (D.weakPartial l) 2
        ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2 with hSw_def
  set Su : ℝ := (eLpNorm D.uChart 2
      ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2 with hSu_def
  set Sf : ℝ := (eLpNorm fSource 2
      ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2 with hSf_def
  have hSw_nn : 0 ≤ Sw := by
    rw [hSw_def]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSu_nn : 0 ≤ Su := by rw [hSu_def]; exact sq_nonneg _
  have hSf_nn : 0 ≤ Sf := by rw [hSf_def]; exact sq_nonneg _
  have hu_int_closure :
      ∫ x in closure Ω', (D.uChart x) ^ 2 ∂(volume : Measure EuclN) = Su := by
    rw [hSu_def]
    exact integral_sq_eq_eLpNorm_two_toReal_sq hu_l2
  have hf_int_closure :
      ∫ x in closure Ω', (fSource x) ^ 2 ∂(volume : Measure EuclN) = Sf := by
    rw [hSf_def]
    exact integral_sq_eq_eLpNorm_two_toReal_sq hf_l2
  have hwp_int_closure : ∀ l : Fin (Module.finrank ℝ E),
      ∫ x in closure Ω', (D.weakPartial l x) ^ 2 ∂(volume : Measure EuclN) =
        (eLpNorm (D.weakPartial l) 2
          ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2 := fun l =>
    integral_sq_eq_eLpNorm_two_toReal_sq (hwp_l2 l)
  have hug_l2 : MemLp (fun x => χ x * D.uChart x) 2
      ((volume : Measure EuclN).restrict (closure Ω')) :=
    memLp_cutoff_mul hM_χ_nn hM_χ_bd hχ_aesm hu_l2
  have hfg_l2 : MemLp (fun x => χ x * fSource x) 2
      ((volume : Measure EuclN).restrict (closure Ω')) :=
    memLp_cutoff_mul hM_χ_nn hM_χ_bd hχ_aesm hf_l2
  have hgg_l2 : ∀ l : Fin (Module.finrank ℝ E), MemLp (fun x =>
      (fderiv ℝ χ x) (EuclideanSpace.single l 1) * D.uChart x +
        χ x * D.weakPartial l x) 2
      ((volume : Measure EuclN).restrict (closure Ω')) := by
    intro l
    have h_term1 : MemLp (fun x =>
        (fderiv ℝ χ x) (EuclideanSpace.single l 1) * D.uChart x) 2
        ((volume : Measure EuclN).restrict (closure Ω')) :=
      memLp_cutoff_mul hM_dχ_nn (hM_dχ_bd l) (hχ_partial_aesm l) hu_l2
    have h_term2 : MemLp (fun x => χ x * D.weakPartial l x) 2
        ((volume : Measure EuclN).restrict (closure Ω')) :=
      memLp_cutoff_mul hM_χ_nn hM_χ_bd hχ_aesm (hwp_l2 l)
    exact h_term1.add h_term2
  have h_each_gg_int : ∀ l : Fin (Module.finrank ℝ E), IntegrableOn (fun x =>
      ((fderiv ℝ χ x) (EuclideanSpace.single l 1) * D.uChart x +
        χ x * D.weakPartial l x) ^ 2) (closure Ω') (volume : Measure EuclN) := by
    intro l
    have := (hgg_l2 l).integrable_sq
    simpa [IntegrableOn, pow_two] using this
  have h_principal_int : IntegrableOn (fun x =>
      ∑ l : Fin (Module.finrank ℝ E),
        ((fderiv ℝ χ x) (EuclideanSpace.single l 1) * D.uChart x +
          χ x * D.weakPartial l x) ^ 2) (closure Ω') (volume : Measure EuclN) := by
    have h_sum := integrable_finsetSum
      (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
      (fun l _ => (h_each_gg_int l).integrable)
    have h_eq : (fun x : EuclN => ∑ l : Fin (Module.finrank ℝ E),
        ((fderiv ℝ χ x) (EuclideanSpace.single l 1) * D.uChart x +
          χ x * D.weakPartial l x) ^ 2) =
        (fun x : EuclN => ∑ l ∈
          (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
          (fun y => ((fderiv ℝ χ y) (EuclideanSpace.single l 1) * D.uChart y +
            χ y * D.weakPartial l y) ^ 2) x) := by
      funext x; rfl
    rw [IntegrableOn, h_eq]; exact h_sum
  have h_ug_sq_int : IntegrableOn (fun x => (χ x * D.uChart x) ^ 2)
      (closure Ω') (volume : Measure EuclN) := by
    have := hug_l2.integrable_sq
    simpa [IntegrableOn, pow_two] using this
  have h_fg_sq_int : IntegrableOn (fun x => (χ x * fSource x) ^ 2)
      (closure Ω') (volume : Measure EuclN) := by
    have := hfg_l2.integrable_sq
    simpa [IntegrableOn, pow_two] using this
  have h_principal_mono :
      (∫ x in Ω', ∑ l : Fin (Module.finrank ℝ E),
        ((fderiv ℝ χ x) (EuclideanSpace.single l 1) * D.uChart x +
          χ x * D.weakPartial l x) ^ 2 ∂(volume : Measure EuclN)) ≤
      ∫ x in closure Ω', ∑ l : Fin (Module.finrank ℝ E),
        ((fderiv ℝ χ x) (EuclideanSpace.single l 1) * D.uChart x +
          χ x * D.weakPartial l x) ^ 2 ∂(volume : Measure EuclN) :=
    setIntegral_mono_set h_principal_int
      (Filter.Eventually.of_forall
        (fun x => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      (Filter.Eventually.of_forall subset_closure)
  have h_ug_mono :
      (∫ x in Ω', (χ x * D.uChart x) ^ 2 ∂(volume : Measure EuclN)) ≤
      ∫ x in closure Ω', (χ x * D.uChart x) ^ 2 ∂(volume : Measure EuclN) :=
    setIntegral_mono_set h_ug_sq_int
      (Filter.Eventually.of_forall (fun x => sq_nonneg _))
      (Filter.Eventually.of_forall subset_closure)
  have h_fg_mono :
      (∫ x in Ω', (χ x * fSource x) ^ 2 ∂(volume : Measure EuclN)) ≤
      ∫ x in closure Ω', (χ x * fSource x) ^ 2 ∂(volume : Measure EuclN) :=
    setIntegral_mono_set h_fg_sq_int
      (Filter.Eventually.of_forall (fun x => sq_nonneg _))
      (Filter.Eventually.of_forall subset_closure)
  have h_pt_sum : ∀ x : EuclN,
      (∑ l : Fin (Module.finrank ℝ E),
        ((fderiv ℝ χ x) (EuclideanSpace.single l 1) * D.uChart x +
          χ x * D.weakPartial l x) ^ 2) ≤
      2 * (Module.finrank ℝ E : ℝ) * M_dχ ^ 2 * (D.uChart x) ^ 2 +
        2 * M_χ ^ 2 * (∑ l : Fin (Module.finrank ℝ E),
          (D.weakPartial l x) ^ 2) := by
    intro x
    calc (∑ l : Fin (Module.finrank ℝ E),
          ((fderiv ℝ χ x) (EuclideanSpace.single l 1) * D.uChart x +
            χ x * D.weakPartial l x) ^ 2)
        ≤ ∑ l : Fin (Module.finrank ℝ E),
            (2 * M_dχ ^ 2 * (D.uChart x) ^ 2 +
              2 * M_χ ^ 2 * (D.weakPartial l x) ^ 2) :=
          Finset.sum_le_sum (fun l _ =>
            sq_cutoffPartial_le hM_χ_bd (hM_dχ_bd l) x)
      _ = (∑ _l : Fin (Module.finrank ℝ E),
              2 * M_dχ ^ 2 * (D.uChart x) ^ 2) +
            ∑ l : Fin (Module.finrank ℝ E),
              2 * M_χ ^ 2 * (D.weakPartial l x) ^ 2 :=
          Finset.sum_add_distrib
      _ = (Module.finrank ℝ E : ℝ) * (2 * M_dχ ^ 2 * (D.uChart x) ^ 2) +
            2 * M_χ ^ 2 * (∑ l : Fin (Module.finrank ℝ E),
              (D.weakPartial l x) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
      _ = 2 * (Module.finrank ℝ E : ℝ) * M_dχ ^ 2 * (D.uChart x) ^ 2 +
            2 * M_χ ^ 2 * (∑ l : Fin (Module.finrank ℝ E),
              (D.weakPartial l x) ^ 2) := by ring
  have h_u_sq_int : IntegrableOn (fun x => (D.uChart x) ^ 2)
      (closure Ω') (volume : Measure EuclN) := by
    have := hu_l2.integrable_sq
    simpa [IntegrableOn, pow_two] using this
  have h_f_sq_int : IntegrableOn (fun x => (fSource x) ^ 2)
      (closure Ω') (volume : Measure EuclN) := by
    have := hf_l2.integrable_sq
    simpa [IntegrableOn, pow_two] using this
  have h_wp_sq_int : ∀ l : Fin (Module.finrank ℝ E),
      IntegrableOn (fun x => (D.weakPartial l x) ^ 2)
        (closure Ω') (volume : Measure EuclN) := by
    intro l
    have := (hwp_l2 l).integrable_sq
    simpa [IntegrableOn, pow_two] using this
  have h_wp_sum_sq_int : IntegrableOn
      (fun x => ∑ l : Fin (Module.finrank ℝ E), (D.weakPartial l x) ^ 2)
      (closure Ω') (volume : Measure EuclN) := by
    have h_sum := integrable_finsetSum
      (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
      (fun l _ => (h_wp_sq_int l).integrable)
    have h_eq : (fun x : EuclN => ∑ l : Fin (Module.finrank ℝ E),
        (D.weakPartial l x) ^ 2) =
        (fun x : EuclN => ∑ l ∈
          (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
          (fun y => (D.weakPartial l y) ^ 2) x) := by
      funext x; rfl
    rw [IntegrableOn, h_eq]; exact h_sum
  have h_rhs_int : IntegrableOn (fun x =>
      2 * (Module.finrank ℝ E : ℝ) * M_dχ ^ 2 * (D.uChart x) ^ 2 +
        2 * M_χ ^ 2 * (∑ l : Fin (Module.finrank ℝ E),
          (D.weakPartial l x) ^ 2))
      (closure Ω') (volume : Measure EuclN) :=
    Integrable.add
      (h_u_sq_int.integrable.const_mul (2 * (Module.finrank ℝ E : ℝ) * M_dχ ^ 2))
      (h_wp_sum_sq_int.integrable.const_mul (2 * M_χ ^ 2))
  have h_principal_closure_le :
      (∫ x in closure Ω', ∑ l : Fin (Module.finrank ℝ E),
        ((fderiv ℝ χ x) (EuclideanSpace.single l 1) * D.uChart x +
          χ x * D.weakPartial l x) ^ 2 ∂(volume : Measure EuclN)) ≤
      ∫ x in closure Ω',
        (2 * (Module.finrank ℝ E : ℝ) * M_dχ ^ 2 * (D.uChart x) ^ 2 +
          2 * M_χ ^ 2 * (∑ l : Fin (Module.finrank ℝ E),
            (D.weakPartial l x) ^ 2))
        ∂(volume : Measure EuclN) :=
    integral_mono_of_nonneg
      (Filter.Eventually.of_forall
        (fun x => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      h_rhs_int.integrable
      (Filter.Eventually.of_forall h_pt_sum)
  have h_rhs_eval :
      (∫ x in closure Ω',
        (2 * (Module.finrank ℝ E : ℝ) * M_dχ ^ 2 * (D.uChart x) ^ 2 +
          2 * M_χ ^ 2 * (∑ l : Fin (Module.finrank ℝ E),
            (D.weakPartial l x) ^ 2))
        ∂(volume : Measure EuclN)) =
      2 * (Module.finrank ℝ E : ℝ) * M_dχ ^ 2 * Su + 2 * M_χ ^ 2 * Sw := by
    rw [integral_add (h_u_sq_int.integrable.const_mul _)
      (h_wp_sum_sq_int.integrable.const_mul _)]
    rw [integral_const_mul, integral_const_mul, hu_int_closure]
    have h_sum_swap :
        (∫ x in closure Ω', ∑ l : Fin (Module.finrank ℝ E),
          (D.weakPartial l x) ^ 2 ∂(volume : Measure EuclN)) =
        ∑ l : Fin (Module.finrank ℝ E), ∫ x in closure Ω',
          (D.weakPartial l x) ^ 2 ∂(volume : Measure EuclN) :=
      integral_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
        (fun l _ => (h_wp_sq_int l).integrable)
    rw [h_sum_swap]
    have h_sum_eq : (∑ l : Fin (Module.finrank ℝ E), ∫ x in closure Ω',
        (D.weakPartial l x) ^ 2 ∂(volume : Measure EuclN)) = Sw := by
      rw [hSw_def]
      exact Finset.sum_congr rfl (fun l _ => hwp_int_closure l)
    rw [h_sum_eq]
  have h_principal_final :
      (∫ x in Ω', ∑ l : Fin (Module.finrank ℝ E),
        ((fderiv ℝ χ x) (EuclideanSpace.single l 1) * D.uChart x +
          χ x * D.weakPartial l x) ^ 2 ∂(volume : Measure EuclN)) ≤
      2 * (Module.finrank ℝ E : ℝ) * M_dχ ^ 2 * Su + 2 * M_χ ^ 2 * Sw :=
    le_trans h_principal_mono (le_trans h_principal_closure_le (le_of_eq h_rhs_eval))
  have h_χmul_pt : ∀ (v : EuclN → ℝ) (x : EuclN),
      (χ x * v x) ^ 2 ≤ M_χ ^ 2 * (v x) ^ 2 := by
    intro v x
    rw [mul_pow]
    have h_χ_sq : (χ x) ^ 2 ≤ M_χ ^ 2 := by
      calc
        (χ x) ^ 2 = |χ x| ^ 2 := (sq_abs _).symm
        _ ≤ M_χ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hM_χ_bd x) 2
    exact mul_le_mul_of_nonneg_right h_χ_sq (sq_nonneg _)
  have h_ug_closure_le :
      (∫ x in closure Ω', (χ x * D.uChart x) ^ 2 ∂(volume : Measure EuclN)) ≤
      M_χ ^ 2 * Su := by
    have h_int_le :
        (∫ x in closure Ω', (χ x * D.uChart x) ^ 2 ∂(volume : Measure EuclN)) ≤
        ∫ x in closure Ω', M_χ ^ 2 * (D.uChart x) ^ 2
          ∂(volume : Measure EuclN) :=
      integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun x => sq_nonneg _))
        (h_u_sq_int.integrable.const_mul (M_χ ^ 2))
        (Filter.Eventually.of_forall (fun x => h_χmul_pt D.uChart x))
    rwa [integral_const_mul, hu_int_closure] at h_int_le
  have h_fg_closure_le :
      (∫ x in closure Ω', (χ x * fSource x) ^ 2 ∂(volume : Measure EuclN)) ≤
      M_χ ^ 2 * Sf := by
    have h_int_le :
        (∫ x in closure Ω', (χ x * fSource x) ^ 2 ∂(volume : Measure EuclN)) ≤
        ∫ x in closure Ω', M_χ ^ 2 * (fSource x) ^ 2
          ∂(volume : Measure EuclN) :=
      integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun x => sq_nonneg _))
        (h_f_sq_int.integrable.const_mul (M_χ ^ 2))
        (Filter.Eventually.of_forall (fun x => h_χmul_pt fSource x))
    rwa [integral_const_mul, hf_int_closure] at h_int_le
  have h_ug_final :
      (∫ x in Ω', (χ x * D.uChart x) ^ 2 ∂(volume : Measure EuclN)) ≤
      M_χ ^ 2 * Su := le_trans h_ug_mono h_ug_closure_le
  have h_fg_final :
      (∫ x in Ω', (χ x * fSource x) ^ 2 ∂(volume : Measure EuclN)) ≤
      M_χ ^ 2 * Sf := le_trans h_fg_mono h_fg_closure_le
  have h_sum_bound :
      (∫ x in Ω', ∑ l : Fin (Module.finrank ℝ E),
          ((fderiv ℝ χ x) (EuclideanSpace.single l 1) * D.uChart x +
            χ x * D.weakPartial l x) ^ 2 ∂(volume : Measure EuclN)) +
      (∫ x in Ω', (χ x * D.uChart x) ^ 2 ∂(volume : Measure EuclN)) +
      (∫ x in Ω', (χ x * fSource x) ^ 2 ∂(volume : Measure EuclN)) ≤
      (2 * (Module.finrank ℝ E : ℝ) * M_dχ ^ 2 * Su + 2 * M_χ ^ 2 * Sw) +
        M_χ ^ 2 * Su + M_χ ^ 2 * Sf := by
    have := add_le_add (add_le_add h_principal_final h_ug_final) h_fg_final
    linarith [this]
  refine le_trans h_sum_bound ?_
  set Cχ : ℝ :=
    2 * ((Module.finrank ℝ E : ℝ) + 1) * (M_χ ^ 2 + M_dχ ^ 2 + 1) with hCχ_def
  have hn_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  have h_coeff_w : 2 * M_χ ^ 2 ≤ Cχ := by
    rw [hCχ_def]
    have hrest : 0 ≤
        2 * (Module.finrank ℝ E : ℝ) * M_χ ^ 2 +
          2 * ((Module.finrank ℝ E : ℝ) + 1) * (M_dχ ^ 2 + 1) :=
      add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hn_nn) (sq_nonneg _))
        (mul_nonneg
          (mul_nonneg (by norm_num) (add_nonneg hn_nn zero_le_one))
          (add_nonneg (sq_nonneg _) zero_le_one))
    calc
      2 * M_χ ^ 2 ≤ 2 * M_χ ^ 2 +
          (2 * (Module.finrank ℝ E : ℝ) * M_χ ^ 2 +
            2 * ((Module.finrank ℝ E : ℝ) + 1) * (M_dχ ^ 2 + 1)) :=
        le_add_of_nonneg_right hrest
      _ = 2 * ((Module.finrank ℝ E : ℝ) + 1) * (M_χ ^ 2 + M_dχ ^ 2 + 1) := by
        ring
  have h_coeff_u :
      2 * (Module.finrank ℝ E : ℝ) * M_dχ ^ 2 + M_χ ^ 2 ≤ Cχ := by
    rw [hCχ_def]
    have hrest : 0 ≤
        (2 * (Module.finrank ℝ E : ℝ) + 1) * M_χ ^ 2 +
          2 * M_dχ ^ 2 + 2 * (Module.finrank ℝ E : ℝ) + 2 :=
      add_nonneg
        (add_nonneg
          (add_nonneg
            (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hn_nn) zero_le_one)
              (sq_nonneg _))
            (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_nonneg (by norm_num) hn_nn))
        (by norm_num)
    calc
      2 * (Module.finrank ℝ E : ℝ) * M_dχ ^ 2 + M_χ ^ 2 ≤
          2 * (Module.finrank ℝ E : ℝ) * M_dχ ^ 2 + M_χ ^ 2 +
            ((2 * (Module.finrank ℝ E : ℝ) + 1) * M_χ ^ 2 +
              2 * M_dχ ^ 2 + 2 * (Module.finrank ℝ E : ℝ) + 2) :=
        le_add_of_nonneg_right hrest
      _ = 2 * ((Module.finrank ℝ E : ℝ) + 1) * (M_χ ^ 2 + M_dχ ^ 2 + 1) := by
        ring
  have h_coeff_f : M_χ ^ 2 ≤ Cχ := by
    rw [hCχ_def]
    have hrest : 0 ≤
        (2 * (Module.finrank ℝ E : ℝ) + 1) * M_χ ^ 2 +
          2 * ((Module.finrank ℝ E : ℝ) + 1) * (M_dχ ^ 2 + 1) :=
      add_nonneg
        (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hn_nn) zero_le_one)
          (sq_nonneg _))
        (mul_nonneg
          (mul_nonneg (by norm_num) (add_nonneg hn_nn zero_le_one))
          (add_nonneg (sq_nonneg _) zero_le_one))
    calc
      M_χ ^ 2 ≤ M_χ ^ 2 +
          ((2 * (Module.finrank ℝ E : ℝ) + 1) * M_χ ^ 2 +
            2 * ((Module.finrank ℝ E : ℝ) + 1) * (M_dχ ^ 2 + 1)) :=
        le_add_of_nonneg_right hrest
      _ = 2 * ((Module.finrank ℝ E : ℝ) + 1) * (M_χ ^ 2 + M_dχ ^ 2 + 1) := by
        ring
  have h_final :
      (2 * (Module.finrank ℝ E : ℝ) * M_dχ ^ 2 * Su + 2 * M_χ ^ 2 * Sw) +
        M_χ ^ 2 * Su + M_χ ^ 2 * Sf ≤ Cχ * (Sw + Su + Sf) := by
    have h_w_term : 2 * M_χ ^ 2 * Sw ≤ Cχ * Sw :=
      mul_le_mul_of_nonneg_right h_coeff_w hSw_nn
    have h_u_term :
        2 * (Module.finrank ℝ E : ℝ) * M_dχ ^ 2 * Su + M_χ ^ 2 * Su ≤
          Cχ * Su := by
      have h_factored :
          2 * (Module.finrank ℝ E : ℝ) * M_dχ ^ 2 * Su + M_χ ^ 2 * Su =
            (2 * (Module.finrank ℝ E : ℝ) * M_dχ ^ 2 + M_χ ^ 2) * Su := by ring
      rw [h_factored]
      exact mul_le_mul_of_nonneg_right h_coeff_u hSu_nn
    have h_f_term : M_χ ^ 2 * Sf ≤ Cχ * Sf :=
      mul_le_mul_of_nonneg_right h_coeff_f hSf_nn
    have h_expand : Cχ * (Sw + Su + Sf) = Cχ * Sw + Cχ * Su + Cχ * Sf := by ring
    linarith [h_w_term, h_u_term, h_f_term, h_expand]
  calc (2 * (Module.finrank ℝ E : ℝ) * M_dχ ^ 2 * Su + 2 * M_χ ^ 2 * Sw) +
        M_χ ^ 2 * Su + M_χ ^ 2 * Sf
      ≤ Cχ * (Sw + Su + Sf) := h_final
    _ = (2 * ((Module.finrank ℝ E : ℝ) + 1) * (M_χ ^ 2 + M_dχ ^ 2 + 1)) *
          (Sw + Su + Sf) := by rw [hCχ_def]

end ChartBilinearH1Compl

end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/UniformDiffQuotBoundFromDomain/DataBounds.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/MetricExtension/DensityBounds.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace MetricExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

noncomputable def densityOnEuclidClosureSup
    (g : SmoothRiemannianMetric I M) (α : M) (Ω' : Set EuclN) : ℝ :=
  sSup ((fun x => |densityOnEuclid (I := I) g α x|) '' closure Ω')

omit [NeZero (Module.finrank ℝ E)] in
lemma densityOnEuclidClosureSup_nonneg
    (g : SmoothRiemannianMetric I M) (α : M) (Ω' : Set EuclN) :
    0 ≤ densityOnEuclidClosureSup (I := I) (M := M) g α Ω' := by
  unfold densityOnEuclidClosureSup
  refine Real.sSup_nonneg ?_
  rintro y ⟨x, _, rfl⟩
  exact abs_nonneg _

omit [NeZero (Module.finrank ℝ E)] in
lemma abs_densityOnEuclid_le_closureSup
    {g : SmoothRiemannianMetric I M} {α : M} {Ω' : Set EuclN}
    (hΩ'_closure_compact : IsCompact (closure Ω'))
    (hΩ'_closure_in : closure Ω' ⊆ chartTargetEuclid (I := I) (M := M) α)
    {x : EuclN} (hx : x ∈ closure Ω') :
    |densityOnEuclid (I := I) g α x| ≤
      densityOnEuclidClosureSup (I := I) (M := M) g α Ω' := by
  have h_dens_contOn : ContinuousOn (densityOnEuclid (I := I) g α)
      (closure Ω') :=
    ((densityOnEuclid_contDiffOn (I := I) g α).continuousOn).mono hΩ'_closure_in
  have h_abs_contOn : ContinuousOn
      (fun x => |densityOnEuclid (I := I) g α x|) (closure Ω') :=
    h_dens_contOn.abs
  have h_bddAbove : BddAbove
      ((fun x => |densityOnEuclid (I := I) g α x|) '' closure Ω') :=
    hΩ'_closure_compact.bddAbove_image h_abs_contOn
  exact le_csSup h_bddAbove (Set.mem_image_of_mem _ hx)

omit [NeZero (Module.finrank ℝ E)] in
lemma densityOnEuclid_mul_memLp
    {g : SmoothRiemannianMetric I M} {α : M} {Ω' : Set EuclN}
    (hΩ'_closure_compact : IsCompact (closure Ω'))
    (hΩ'_closure_in : closure Ω' ⊆ chartTargetEuclid (I := I) (M := M) α)
    {f : EuclN → ℝ}
    (hf : MemLp f 2 ((volume : Measure EuclN).restrict (closure Ω'))) :
    MemLp (fun x => densityOnEuclid (I := I) g α x * f x) 2
      ((volume : Measure EuclN).restrict (closure Ω')) := by
  classical
  have hΩ'_closure_meas : MeasurableSet (closure Ω') :=
    isClosed_closure.measurableSet
  have h_dens_contOn : ContinuousOn (densityOnEuclid (I := I) g α)
      (closure Ω') :=
    ((densityOnEuclid_contDiffOn (I := I) g α).continuousOn).mono hΩ'_closure_in
  have h_dens_aesm : AEStronglyMeasurable (densityOnEuclid (I := I) g α)
      ((volume : Measure EuclN).restrict (closure Ω')) :=
    h_dens_contOn.aestronglyMeasurable hΩ'_closure_meas
  set Mden : ℝ := densityOnEuclidClosureSup (I := I) (M := M) g α Ω' with hMden_def
  have hMden_nn : 0 ≤ Mden :=
    densityOnEuclidClosureSup_nonneg (I := I) (M := M) g α Ω'
  have h_pt_le : ∀ᵐ x ∂((volume : Measure EuclN).restrict (closure Ω')),
      ‖densityOnEuclid (I := I) g α x * f x‖ ≤ ‖Mden * f x‖ := by
    refine ae_restrict_of_forall_mem hΩ'_closure_meas ?_
    intro x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hMden_nn]
    have h_dens_bd : |densityOnEuclid (I := I) g α x| ≤ Mden :=
      abs_densityOnEuclid_le_closureSup
        hΩ'_closure_compact hΩ'_closure_in hx
    exact mul_le_mul_of_nonneg_right h_dens_bd (abs_nonneg _)
  exact MemLp.mono (hf.const_mul Mden)
    (h_dens_aesm.mul hf.aestronglyMeasurable) h_pt_le

omit [NeZero (Module.finrank ℝ E)] in
lemma eLpNorm_densityOnEuclid_mul_sq_le
    {g : SmoothRiemannianMetric I M} {α : M} {Ω' : Set EuclN}
    (hΩ'_closure_compact : IsCompact (closure Ω'))
    (hΩ'_closure_in : closure Ω' ⊆ chartTargetEuclid (I := I) (M := M) α)
    {f : EuclN → ℝ}
    (hf : MemLp f 2 ((volume : Measure EuclN).restrict (closure Ω'))) :
    (eLpNorm (fun x => densityOnEuclid (I := I) g α x * f x) 2
        ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2 ≤
      (densityOnEuclidClosureSup (I := I) (M := M) g α Ω') ^ 2 *
        (eLpNorm f 2
          ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2 := by
  classical
  have hΩ'_closure_meas : MeasurableSet (closure Ω') :=
    isClosed_closure.measurableSet
  set μ : Measure EuclN := (volume : Measure EuclN).restrict (closure Ω')
    with hμ_def
  set Mden : ℝ := densityOnEuclidClosureSup (I := I) (M := M) g α Ω' with hMden_def
  have hMden_nn : 0 ≤ Mden :=
    densityOnEuclidClosureSup_nonneg (I := I) (M := M) g α Ω'
  have h_pt_le : ∀ᵐ x ∂μ,
      ‖densityOnEuclid (I := I) g α x * f x‖ ≤ ‖(Mden • f) x‖ := by
    rw [hμ_def]
    refine ae_restrict_of_forall_mem hΩ'_closure_meas ?_
    intro x hx
    change ‖densityOnEuclid (I := I) g α x * f x‖ ≤ ‖Mden • f x‖
    rw [Real.norm_eq_abs, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hMden_nn]
    have h_dens_bd : |densityOnEuclid (I := I) g α x| ≤ Mden :=
      abs_densityOnEuclid_le_closureSup
        hΩ'_closure_compact hΩ'_closure_in hx
    exact mul_le_mul_of_nonneg_right h_dens_bd (abs_nonneg _)
  have h_eLp_le :
      eLpNorm (fun x => densityOnEuclid (I := I) g α x * f x) 2 μ ≤
        (‖Mden‖ₑ : ℝ≥0∞) * eLpNorm f 2 μ := by
    calc eLpNorm (fun x => densityOnEuclid (I := I) g α x * f x) 2 μ
        ≤ eLpNorm (Mden • f) 2 μ := eLpNorm_mono_ae
          (densityOnEuclid_mul_memLp hΩ'_closure_compact hΩ'_closure_in hf).aestronglyMeasurable
          h_pt_le
      _ = (‖Mden‖ₑ : ℝ≥0∞) * eLpNorm f 2 μ := eLpNorm_const_smul Mden f 2 μ
  have h_eLpf_ne_top : eLpNorm f 2 μ ≠ (⊤ : ℝ≥0∞) := by
    rw [hμ_def]; exact hf.ne
  have h_toReal_le :
      (eLpNorm (fun x => densityOnEuclid (I := I) g α x * f x) 2 μ).toReal ≤
        Mden * (eLpNorm f 2 μ).toReal := by
    have h_mono := ENNReal.toReal_mono
      (by
        rw [hμ_def]
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top hf.ne) h_eLp_le
    rwa [ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs,
      abs_of_nonneg hMden_nn] at h_mono
  have h_lhs_nn : 0 ≤
      (eLpNorm (fun x => densityOnEuclid (I := I) g α x * f x) 2 μ).toReal :=
    ENNReal.toReal_nonneg
  have h_rhs_nn : 0 ≤ Mden * (eLpNorm f 2 μ).toReal :=
    mul_nonneg hMden_nn ENNReal.toReal_nonneg
  calc (eLpNorm (fun x => densityOnEuclid (I := I) g α x * f x) 2 μ).toReal ^ 2
      ≤ (Mden * (eLpNorm f 2 μ).toReal) ^ 2 := by
        exact pow_le_pow_left₀ h_lhs_nn h_toReal_le 2
    _ = Mden ^ 2 * (eLpNorm f 2 μ).toReal ^ 2 := by ring

end MetricExtension

end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/MetricExtension/DensityBounds.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/UniformDiffQuotBoundFromDomain/WeakPartialDerivativeBound.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartBilinearH1Compl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergTranslatedCutoffDiffQuot
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeSmoothApprox
open DifferentialGeometry.Analysis.Sobolev.SubstitutionDischargeAssembly
open DifferentialGeometry.Analysis.Sobolev.SubstitutionNonSmoothChartBilinear
open DifferentialGeometry.Analysis.Sobolev.NirenbergSubstitutionNonSmooth
open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private def extendedDensity
    (g : SmoothRiemannianMetric I M) (α : M) (χ : EuclN → ℝ) (y : EuclN) : ℝ :=
  χ y * densityOnEuclid (I := I) g α y + (1 - χ y) * 1

omit [NeZero (Module.finrank ℝ E)] in
private lemma extendedDensity_contDiff
    (g : SmoothRiemannianMetric I M) (α : M) [I.Boundaryless]
    {χ : EuclN → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ_support : tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ContDiff ℝ (⊤ : ℕ∞) (extendedDensity (I := I) g α χ) := by
  set f : EuclN → ℝ := extendedDensity (I := I) g α χ with hf_def
  set s : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hs_def
  set t : Set EuclN := (tsupport χ)ᶜ with ht_def
  have hs_open : IsOpen s := chartTargetEuclid_isOpen (I := I) (M := M) α
  have ht_open : IsOpen t := isClosed_tsupport _ |>.isOpen_compl
  have hcov : s ∪ t = Set.univ := by
    refine Set.eq_univ_of_forall ?_
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact Or.inl (hχ_support hy)
    · exact Or.inr hy
  have hf_on_s : ContDiffOn ℝ (⊤ : ℕ∞) f s := by
    change ContDiffOn ℝ (⊤ : ℕ∞) (fun y =>
      χ y * densityOnEuclid (I := I) g α y + (1 - χ y) * 1) s
    refine ContDiffOn.add ?_ ?_
    · exact hχ_smooth.contDiffOn.mul (densityOnEuclid_contDiffOn (I := I) g α)
    · exact (contDiffOn_const.sub hχ_smooth.contDiffOn).mul contDiffOn_const
  have hf_on_t : ContDiffOn ℝ (⊤ : ℕ∞) f t := by
    have hf_eq_const : ∀ y ∈ t, f y = 1 := by
      intro y hy
      have hχ_zero : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
      change extendedDensity (I := I) g α χ y = 1
      unfold extendedDensity
      rw [hχ_zero]; ring
    exact contDiffOn_const.congr (fun y hy => hf_eq_const y hy)
  exact contDiff_of_contDiffOn_union_of_isOpen hf_on_s hf_on_t hcov hs_open ht_open

omit [NeZero (Module.finrank ℝ E)] in
private lemma extendedDensity_eq_density_of_chi_one
    (g : SmoothRiemannianMetric I M) (α : M) {χ : EuclN → ℝ} {y : EuclN}
    (hχ_one : χ y = 1) :
    extendedDensity (I := I) g α χ y = densityOnEuclid (I := I) g α y := by
  unfold extendedDensity
  rw [hχ_one]; ring

private theorem exists_smooth_metric_extension_with_density
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN}
    (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ B : SmoothEllipticBilinearForm (Module.finrank ℝ E) (Set.univ : Set EuclN),
      (∀ y ∈ K, ∀ i j : Fin (Module.finrank ℝ E),
        B.a y i j = weightedInvGramOnEuclid (I := I) g α i j y) ∧
      (∀ y ∈ K, B.c y = densityOnEuclid (I := I) g α y) := by
  classical
  have hO : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  obtain ⟨δ, δ_pos, hδ_subset⟩ := hK.exists_cthickening_subset_open hO hK_target
  set Ω' : Set EuclN := Metric.thickening δ K with hΩ'_def
  set K' : Set EuclN := Metric.cthickening δ K with hK'_def
  have hΩ'_open : IsOpen Ω' := Metric.isOpen_thickening
  have hK'_compact : IsCompact K' := hK.cthickening (r := δ)
  have h_K_in_Ω' : K ⊆ Ω' := Metric.self_subset_thickening δ_pos K
  have h_Ω'_in_K' : Ω' ⊆ K' := Metric.thickening_subset_cthickening δ K
  have h_K'_in_chart : K' ⊆ chartTargetEuclid (I := I) (M := M) α := hδ_subset
  obtain ⟨χ, hχ_smooth, hχ_support, hχ_one_nhds, hχ_tsupp, hχ_range⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact
      (K := K) (U := Ω') hK hΩ'_open h_K_in_Ω'
  have hχ_one : ∀ x ∈ K, χ x = 1 := fun _ hx =>
    hχ_one_nhds.self_of_nhdsSet hx
  have hχ_tsupp_chart : tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α := by
    intro y hy
    have h1 : y ∈ Ω' := hχ_tsupp hy
    exact (h_Ω'_in_K'.trans h_K'_in_chart) h1
  have hχ_tsupp_compact : IsCompact (tsupport χ) := hχ_support
  obtain ⟨lamK0, hlamK0_pos, hlamK0_bound⟩ :=
    exists_uniform_lower_bound_on_compact (I := I) g α hχ_tsupp_compact hχ_tsupp_chart
  set lamK : ℝ := min 1 lamK0 with hlamK_def
  have hlamK_pos : 0 < lamK := lt_min one_pos hlamK0_pos
  have hlamK_le_one : lamK ≤ 1 := min_le_left _ _
  have hlamK_le_lamK0 : lamK ≤ lamK0 := min_le_right _ _
  have hlamK0_bound_for_lamK : ∀ y ∈ tsupport χ, ∀ ξ : EuclN,
      lamK * ‖ξ‖ ^ 2 ≤
        ⟪ξ, DeGiorgi.matMulE
          (Matrix.of (fun i j : Fin (Module.finrank ℝ E) =>
            weightedInvGramOnEuclid (I := I) g α i j y)) ξ⟫_ℝ := by
    intro y hy ξ
    have h0 := hlamK0_bound y hy ξ
    have h_norm_sq_nn : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg _
    have h_le : lamK * ‖ξ‖ ^ 2 ≤ lamK0 * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hlamK_le_lamK0 h_norm_sq_nn
    linarith
  let aFun : EuclN → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun y => Matrix.of (fun i j : Fin (Module.finrank ℝ E) =>
      extendedMatrix (I := I) g α χ i j y)
  have h_a_smooth : ∀ i j : Fin (Module.finrank ℝ E),
      ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclN => aFun y i j) := by
    intro i j
    change ContDiff ℝ (⊤ : ℕ∞) (extendedMatrix (I := I) g α χ i j)
    exact extendedMatrix_contDiff (I := I) g α
      (χ := χ) hχ_smooth hχ_tsupp_chart i j
  have h_a_symm : ∀ y i j, aFun y i j = aFun y j i := by
    intro y i j
    change extendedMatrix (I := I) g α χ i j y =
      extendedMatrix (I := I) g α χ j i y
    exact extendedMatrix_symm (I := I) g α
      (χ := χ) hχ_tsupp_chart i j y
  have h_a_coercive : ∀ y ∈ (Set.univ : Set EuclN), ∀ ξ : EuclN,
      lamK * ‖ξ‖ ^ 2 ≤ ⟪ξ, DeGiorgi.matMulE (aFun y) ξ⟫_ℝ := by
    intro y _ ξ
    change lamK * ‖ξ‖ ^ 2 ≤
      ⟪ξ, DeGiorgi.matMulE
        (Matrix.of (fun i j : Fin (Module.finrank ℝ E) =>
          extendedMatrix (I := I) g α χ i j y)) ξ⟫_ℝ
    exact extendedMatrix_coercive (I := I) g α
      (χ := χ) hχ_range hχ_tsupp_chart hlamK_le_one
      hlamK0_bound_for_lamK y ξ
  let cFun : EuclN → ℝ := extendedDensity (I := I) g α χ
  have h_c_smooth : ContDiff ℝ (⊤ : ℕ∞) cFun :=
    extendedDensity_contDiff (I := I) g α hχ_smooth hχ_tsupp_chart
  let B : SmoothEllipticBilinearForm (Module.finrank ℝ E) (Set.univ : Set EuclN) :=
    { a := aFun
      c := cFun
      symm := h_a_symm
      smooth_a := h_a_smooth
      smooth_c := h_c_smooth
      lam := lamK
      capLam := max lamK 1
      ellipticity_pos := hlamK_pos
      ellipticity_le_upper := le_max_left _ _
      coercive := h_a_coercive }
  have h_agree_a : ∀ y ∈ K, ∀ i j : Fin (Module.finrank ℝ E),
      B.a y i j = weightedInvGramOnEuclid (I := I) g α i j y := by
    intro y hy i j
    change extendedMatrix (I := I) g α χ i j y =
      weightedInvGramOnEuclid (I := I) g α i j y
    have hχ_y : χ y = 1 := hχ_one y hy
    unfold extendedMatrix
    rw [hχ_y]; ring
  have h_agree_c : ∀ y ∈ K, B.c y = densityOnEuclid (I := I) g α y := by
    intro y hy
    change extendedDensity (I := I) g α χ y = densityOnEuclid (I := I) g α y
    exact extendedDensity_eq_density_of_chi_one (I := I) g α (hχ_one y hy)
  exact ⟨B, h_agree_a, h_agree_c⟩


theorem uniform_diffQuot_weakPartial_bound_quantitative
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : EuclN, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' Ω'' : Set EuclN} (hΩ' : IsOpen Ω')
    (hΩ'_chart : closure Ω' ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hΩ'_compact : IsCompact (closure Ω'))
    (hη_in_Ω' : tsupport η ⊆ Ω')
    {R₀ : ℝ} (hR₀_pos : 0 < R₀)
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (hη_one_on_Ω'' : ∀ x ∈ Ω'', η x = 1)
    (hΩ''_meas : MeasurableSet Ω'') :
    ∃ C_geom : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ,
      (∀ i k, 0 ≤ C_geom i k) ∧
      ∀ (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
        ⦃i k : Fin (Module.finrank ℝ E)⦄ ⦃h : ℝ⦄,
        0 < |h| → |h| ≤ R₀ →
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial i)) 2
            ((volume : Measure EuclN).restrict Ω'')
          ≤ ENNReal.ofReal (C_geom i k * Real.sqrt (
              (∑ l : Fin (Module.finrank ℝ E),
                (eLpNorm (D.weakPartial l) 2
                  ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2)
              + (eLpNorm D.uChart 2
                  ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2
              + (eLpNorm D.fChart 2
                  ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2)) := by
  classical
  have hη_tsupp_compact : IsCompact (tsupport η) := hη_support
  have h_cthickR0_compact : IsCompact (Metric.cthickening R₀ (tsupport η)) :=
    hη_tsupp_compact.cthickening
  have h_cthickR0_in_Ω' : Metric.cthickening R₀ (tsupport η) ⊆ Ω' := by
    have h := hh_support_in_Ω' (h := R₀) (by rw [abs_of_pos hR₀_pos])
    rw [abs_of_pos hR₀_pos] at h
    exact h
  have h_cthickR0_in_chart :
      Metric.cthickening R₀ (tsupport η) ⊆
        chartTargetEuclid (I := I) (M := M) α :=
    h_cthickR0_in_Ω'.trans (subset_closure.trans hΩ'_chart)
  obtain ⟨B, hB_a_match, hB_c_match⟩ :=
    exists_smooth_metric_extension_with_density (I := I) (M := M) g α
      h_cthickR0_compact h_cthickR0_in_chart
  have h_chart_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  obtain ⟨δ, hδ_pos, hδ_in_chart⟩ :=
    hΩ'_compact.exists_cthickening_subset_open h_chart_open hΩ'_chart
  set K_χ : Set EuclN := Metric.cthickening (δ / 2) (closure Ω') with hK_χ_def
  have hδ_half_pos : 0 < δ / 2 := by linarith
  have hδ_half_lt_δ : δ / 2 < δ := by linarith
  have hK_χ_compact : IsCompact K_χ := hΩ'_compact.cthickening
  have hK_χ_in_thick_δ : K_χ ⊆ Metric.thickening δ (closure Ω') := by
    intro x hx
    rw [hK_χ_def] at hx
    have h_inf : Metric.infEDist x (closure Ω') ≤ ENNReal.ofReal (δ / 2) :=
      Metric.mem_cthickening_iff.mp hx
    have h_ofReal_lt : ENNReal.ofReal (δ / 2) < ENNReal.ofReal δ :=
      ENNReal.ofReal_lt_ofReal_iff hδ_pos |>.mpr hδ_half_lt_δ
    have h_inf_lt : Metric.infEDist x (closure Ω') < ENNReal.ofReal δ :=
      lt_of_le_of_lt h_inf h_ofReal_lt
    exact Metric.mem_thickening_iff_infEDist_lt.mpr h_inf_lt
  have h_thick_δ_in_chart :
      Metric.thickening δ (closure Ω') ⊆ chartTargetEuclid (I := I) (M := M) α := by
    intro x hx
    exact hδ_in_chart (Metric.thickening_subset_cthickening _ _ hx)
  obtain ⟨χ, hχ_smooth, hχ_cs, hχ_one_nhds, hχ_tsupp, hχ_range⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact
      (K := K_χ)
      (U := Metric.thickening δ (closure Ω'))
      hK_χ_compact Metric.isOpen_thickening hK_χ_in_thick_δ
  have hχ_one : ∀ x ∈ K_χ, χ x = 1 := fun _ hx =>
    hχ_one_nhds.self_of_nhdsSet hx
  have hχ_tsupp_in_chart :
      tsupport χ ⊆ chartTargetEuclid (I := I) (M := M) α := by
    intro x hx
    exact h_thick_δ_in_chart (hχ_tsupp hx)
  have hχ_nn : ∀ x : EuclN, 0 ≤ χ x ∧ χ x ≤ 1 := by
    intro x
    have hx_range : χ x ∈ Set.range χ := Set.mem_range_self x
    exact ⟨(hχ_range hx_range).1, (hχ_range hx_range).2⟩
  have hχ_cont : Continuous χ := hχ_smooth.continuous
  obtain ⟨M_χ, hM_χ_nn, hM_χ_bd⟩ : ∃ M_χ : ℝ, 0 ≤ M_χ ∧ ∀ x, |χ x| ≤ M_χ := by
    by_cases hSupport_empty : (tsupport χ).Nonempty
    · obtain ⟨xMax, _, hxMax_max⟩ :=
        hχ_cs.exists_isMaxOn hSupport_empty hχ_cont.abs.continuousOn
      refine ⟨|χ xMax|, abs_nonneg _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport χ
      · exact hxMax_max hx
      · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hχx, abs_zero]; exact abs_nonneg _
    · refine ⟨0, le_refl _, ?_⟩
      intro x
      by_cases hx : x ∈ tsupport χ
      · exact absurd ⟨x, hx⟩ hSupport_empty
      · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hχx, abs_zero]
  have hχ_fderiv_cont : Continuous (fderiv ℝ χ) :=
    hχ_smooth.continuous_fderiv (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
  have hχ_partial_cont : ∀ l : Fin (Module.finrank ℝ E), Continuous
      (fun x => (fderiv ℝ χ x) (EuclideanSpace.single l 1)) := fun l =>
    hχ_fderiv_cont.clm_apply continuous_const
  obtain ⟨M_dχ, hM_dχ_nn, hM_dχ_bd⟩ :
      ∃ M_dχ : ℝ, 0 ≤ M_dχ ∧ ∀ (l : Fin (Module.finrank ℝ E)) (x : EuclN),
        |(fderiv ℝ χ x) (EuclideanSpace.single l 1)| ≤ M_dχ := by
    have h_per_l : ∀ l : Fin (Module.finrank ℝ E),
        ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclN,
          |(fderiv ℝ χ x) (EuclideanSpace.single l 1)| ≤ M := by
      intro l
      have h_cs_l : HasCompactSupport
          (fun x => (fderiv ℝ χ x) (EuclideanSpace.single l 1)) :=
        hχ_cs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single l 1)
      have h_cont_abs : Continuous
          (fun x => |(fderiv ℝ χ x) (EuclideanSpace.single l 1)|) :=
        (hχ_partial_cont l).abs
      by_cases hSupport_empty :
          (tsupport (fun x => (fderiv ℝ χ x) (EuclideanSpace.single l 1))).Nonempty
      · obtain ⟨xMax, _, hxMax_max⟩ :=
          h_cs_l.exists_isMaxOn hSupport_empty h_cont_abs.continuousOn
        refine ⟨|(fderiv ℝ χ xMax) (EuclideanSpace.single l 1)|,
          abs_nonneg _, fun x => ?_⟩
        by_cases hx : x ∈ tsupport
            (fun x => (fderiv ℝ χ x) (EuclideanSpace.single l 1))
        · exact hxMax_max hx
        · have hχx : (fderiv ℝ χ x) (EuclideanSpace.single l 1) = 0 :=
            image_eq_zero_of_notMem_tsupport
              (f := fun x => (fderiv ℝ χ x) (EuclideanSpace.single l 1)) hx
          rw [hχx, abs_zero]; exact abs_nonneg _
      · refine ⟨0, le_refl _, fun x => ?_⟩
        by_cases hx : x ∈ tsupport
            (fun x => (fderiv ℝ χ x) (EuclideanSpace.single l 1))
        · exact absurd ⟨x, hx⟩ hSupport_empty
        · have hχx : (fderiv ℝ χ x) (EuclideanSpace.single l 1) = 0 :=
            image_eq_zero_of_notMem_tsupport
              (f := fun x => (fderiv ℝ χ x) (EuclideanSpace.single l 1)) hx
          rw [hχx, abs_zero]
    choose Mfun hMfun_nn hMfun_bd using h_per_l
    set M_dχ : ℝ :=
      (Finset.univ : Finset (Fin (Module.finrank ℝ E))).sup' Finset.univ_nonempty
        Mfun with hM_dχ_def
    have hM_dχ_nn : 0 ≤ M_dχ := by
      obtain ⟨l₀⟩ : Nonempty (Fin (Module.finrank ℝ E)) :=
        ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
      exact le_trans (hMfun_nn l₀)
        (Finset.le_sup' Mfun (Finset.mem_univ l₀))
    refine ⟨M_dχ, hM_dχ_nn, ?_⟩
    intro l x
    exact le_trans (hMfun_bd l x)
      (Finset.le_sup' Mfun (Finset.mem_univ l))
  set C_geom : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i k => Real.sqrt ((2 / B.lam) *
      nirenbergMasterYoungConstant B N hΩ'_compact k *
      (2 * ((Module.finrank ℝ E : ℝ) + 1) * (M_χ ^ 2 + M_dχ ^ 2 + 1)) *
      max 1 ((densityOnEuclidClosureSup (I := I) (M := M) g α Ω') ^ 2))
    with hC_geom_def
  refine ⟨C_geom, fun i k => Real.sqrt_nonneg _, ?_⟩
  intro D i k h hh_pos hh_le
  have h_diffQuot_u_bound :=
    integral_sq_diffQuot_uChart_le (I := I) (M := M) D hη_support
      hΩ'_chart hΩ'_compact hR₀_pos hh_support_in_Ω'
  have h_testFunction_sq_bound :=
    integral_sq_nirenbergTestFunction_le (I := I) (M := M) D hη hη_support hη_range
      hN h_fderiv_eta hΩ'_chart hR₀_pos hh_support_in_Ω'
  have h_coercivity :=
    weighted_diffQuot_weakPartial_energy_le (I := I) (M := M) D B hη hη_support
      hΩ'_chart hη_in_Ω' hR₀_pos hh_support_in_Ω'
      hB_a_match hB_c_match
  set u_g : EuclN → ℝ := fun x => χ x * D.uChart x with hu_g_def
  set g_g : Fin (Module.finrank ℝ E) → EuclN → ℝ := fun i x =>
    (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
    χ x * D.weakPartial i x with hg_g_def
  set f_g : EuclN → ℝ :=
    fun x => χ x * (densityOnEuclid (I := I) g α x * D.fChart x) with hf_g_def
  have hu_g_l2 : MemLp u_g 2 (volume : Measure EuclN) :=
    cutoff_uChart_memLp_two_univ (I := I) (M := M) D hχ_smooth hχ_cs hχ_tsupp_in_chart
  have hg_g_l2 : ∀ i, MemLp (g_g i) 2 (volume : Measure EuclN) := fun i =>
    cutoff_uChart_partial_memLp_two_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_tsupp_in_chart i
  have hg_g_isWP : ∀ i, DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
      (g_g i) u_g Set.univ := fun i =>
    cutoff_uChart_hasWeakPartialDeriv_univ (I := I) (M := M) D
      hχ_smooth hχ_cs hχ_tsupp_in_chart i
  have hf_g_l2_global : MemLp f_g 2 (volume : Measure EuclN) := by
    classical
    have hχ_cont : Continuous χ := hχ_smooth.continuous
    obtain ⟨M_χ, hM_χ_nn, hM_χ_bd⟩ : ∃ M_χ : ℝ, 0 ≤ M_χ ∧ ∀ x, |χ x| ≤ M_χ := by
      by_cases hSupport_empty : (tsupport χ).Nonempty
      · obtain ⟨xMax, _, hxMax_max⟩ :=
          hχ_cs.exists_isMaxOn hSupport_empty hχ_cont.abs.continuousOn
        refine ⟨|χ xMax|, abs_nonneg _, ?_⟩
        intro x
        by_cases hx : x ∈ tsupport χ
        · exact hxMax_max hx
        · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
          rw [hχx, abs_zero]; exact abs_nonneg _
      · refine ⟨0, le_refl _, ?_⟩
        intro x
        by_cases hx : x ∈ tsupport χ
        · exact absurd ⟨x, hx⟩ hSupport_empty
        · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
          rw [hχx, abs_zero]
    have h_support_compact : IsCompact (tsupport χ) := hχ_cs
    have h_support_meas : MeasurableSet (tsupport χ) :=
      (isClosed_tsupport χ).measurableSet
    have h_density_contOn : ContinuousOn (densityOnEuclid (I := I) g α)
        (tsupport χ) :=
      ((densityOnEuclid_contDiffOn (I := I) g α).continuousOn).mono
        hχ_tsupp_in_chart
    obtain ⟨M_d, hM_d_nn, hM_d_bd⟩ :
        ∃ M_d : ℝ, 0 ≤ M_d ∧ ∀ x ∈ tsupport χ,
          |densityOnEuclid (I := I) g α x| ≤ M_d := by
      by_cases hSupport_empty : (tsupport χ).Nonempty
      · obtain ⟨xMax, _, hxMax_max⟩ :=
          h_support_compact.exists_isMaxOn hSupport_empty h_density_contOn.abs
        refine ⟨|densityOnEuclid (I := I) g α xMax|, abs_nonneg _, ?_⟩
        intro x hx; exact hxMax_max hx
      · refine ⟨0, le_refl _, ?_⟩
        intro x hx; exact absurd ⟨x, hx⟩ hSupport_empty
    have hf_l2_support : MemLp D.fChart 2
        ((volume : Measure EuclN).restrict (tsupport χ)) :=
      memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
        D.f_chart_memLp_weighted h_support_compact h_support_meas hχ_tsupp_in_chart
    have h_f_aesm : AEStronglyMeasurable D.fChart
        ((volume : Measure EuclN).restrict (tsupport χ)) :=
      hf_l2_support.aestronglyMeasurable
    have h_density_aesm_support : AEStronglyMeasurable
        (densityOnEuclid (I := I) g α)
        ((volume : Measure EuclN).restrict (tsupport χ)) :=
      h_density_contOn.aestronglyMeasurable h_support_meas
    have h_prod_aesm : AEStronglyMeasurable f_g
        ((volume : Measure EuclN).restrict (tsupport χ)) := by
      refine (hχ_cont.aestronglyMeasurable.restrict).mul ?_
      exact h_density_aesm_support.mul h_f_aesm
    have h_pt_le : ∀ᵐ x ∂((volume : Measure EuclN).restrict (tsupport χ)),
        ‖f_g x‖ ≤ ‖(M_χ * M_d) * D.fChart x‖ := by
      refine ae_restrict_of_forall_mem h_support_meas ?_
      intro x hx
      change ‖χ x * (densityOnEuclid (I := I) g α x * D.fChart x)‖ ≤ _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      rw [show |M_χ * M_d| = M_χ * M_d from abs_of_nonneg (mul_nonneg hM_χ_nn hM_d_nn)]
      have h1 : |χ x| ≤ M_χ := hM_χ_bd x
      have h2 : |densityOnEuclid (I := I) g α x| ≤ M_d := hM_d_bd x hx
      have h3 : 0 ≤ |D.fChart x| := abs_nonneg _
      nlinarith [abs_nonneg (χ x), abs_nonneg (densityOnEuclid (I := I) g α x),
        mul_le_mul h1 h2 (abs_nonneg _) hM_χ_nn]
    have h_const_lp : MemLp (fun x => (M_χ * M_d) * D.fChart x) 2
        ((volume : Measure EuclN).restrict (tsupport χ)) :=
      hf_l2_support.const_mul (M_χ * M_d)
    have h_restrict_lp : MemLp f_g 2
        ((volume : Measure EuclN).restrict (tsupport χ)) :=
      MemLp.mono h_const_lp h_prod_aesm h_pt_le
    have h_indicator_eq : (tsupport χ).indicator f_g = f_g := by
      funext x
      by_cases hx : x ∈ tsupport χ
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        have : f_g x = χ x * (densityOnEuclid (I := I) g α x * D.fChart x) := rfl
        rw [this, hχx, zero_mul]
    have h_indicator_lp :
        MemLp ((tsupport χ).indicator f_g) 2 (volume : Measure EuclN) :=
      (MeasureTheory.memLp_indicator_iff_restrict h_support_meas.nullMeasurableSet).mpr h_restrict_lp
    rw [h_indicator_eq] at h_indicator_lp
    exact h_indicator_lp
  have hf_g_l2_local : ∀ {Ω'_in : Set EuclN}, IsCompact (closure Ω'_in) →
      MemLp f_g 2 ((volume : Measure EuclN).restrict Ω'_in) := fun _ =>
    hf_g_l2_global.restrict _
  have h_closure_subset_thick_half_δ :
      closure Ω' ⊆ Metric.thickening (δ / 2) (closure Ω') :=
    Metric.self_subset_thickening hδ_half_pos _
  have h_thick_half_subset_K_χ :
      Metric.thickening (δ / 2) (closure Ω') ⊆ K_χ := by
    rw [hK_χ_def]
    exact Metric.thickening_subset_cthickening _ _
  have h_closure_subset_K_χ : closure Ω' ⊆ K_χ :=
    h_closure_subset_thick_half_δ.trans h_thick_half_subset_K_χ
  have hχ_one_on_closure : ∀ x ∈ closure Ω', χ x = 1 := fun x hx =>
    hχ_one x (h_closure_subset_K_χ hx)
  have h_thick_half_open : IsOpen (Metric.thickening (δ / 2) (closure Ω')) :=
    Metric.isOpen_thickening
  have h_fderiv_χ_zero_on_thick :
      ∀ x ∈ Metric.thickening (δ / 2) (closure Ω'),
        ∀ k : Fin (Module.finrank ℝ E),
          (fderiv ℝ χ x) (EuclideanSpace.single k 1) = 0 := by
    intro x hx k
    have hχ_eq_one_nhds : (fun y => χ y) =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
      refine Filter.eventually_of_mem (h_thick_half_open.mem_nhds hx) ?_
      intro y hy
      exact hχ_one y (h_thick_half_subset_K_χ hy)
    have h_fderiv_eq : fderiv ℝ χ x = fderiv ℝ (fun _ : EuclN => (1 : ℝ)) x :=
      Filter.EventuallyEq.fderiv_eq hχ_eq_one_nhds
    rw [h_fderiv_eq]; simp
  have hu_g_eq_on_closure : ∀ x ∈ closure Ω', u_g x = D.uChart x := by
    intro x hx
    have hχx : χ x = 1 := hχ_one_on_closure x hx
    change χ x * D.uChart x = D.uChart x
    rw [hχx, one_mul]
  have hg_g_eq_on_closure : ∀ x ∈ closure Ω',
      ∀ i : Fin (Module.finrank ℝ E), g_g i x = D.weakPartial i x := by
    intro x hx i
    have hχx : χ x = 1 := hχ_one_on_closure x hx
    have hx_in_thick : x ∈ Metric.thickening (δ / 2) (closure Ω') :=
      h_closure_subset_thick_half_δ hx
    have hdχx : (fderiv ℝ χ x) (EuclideanSpace.single i 1) = 0 :=
      h_fderiv_χ_zero_on_thick x hx_in_thick i
    change (fderiv ℝ χ x) (EuclideanSpace.single i 1) * D.uChart x +
      χ x * D.weakPartial i x = D.weakPartial i x
    rw [hdχx, hχx, zero_mul, one_mul, zero_add]
  have h_cthick_h_subset_closure : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ closure Ω' := fun {h} hh_le =>
    (hh_support_in_Ω' hh_le).trans subset_closure
  have h_tsupp_subset_closure : tsupport η ⊆ closure Ω' :=
    hη_in_Ω'.trans subset_closure
  have h_diffQuot_u_g_eq_on_tsupport :
      ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∀ (k : Fin (Module.finrank ℝ E)),
        ∀ x ∈ tsupport η,
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h u_g x =
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart x := by
    intro h hh hh_le k x hx
    have hx_in_closure : x ∈ closure Ω' := h_tsupp_subset_closure hx
    have h_shift_in_cthick : x + h • EuclideanSpace.single k 1 ∈
        Metric.cthickening |h| (tsupport η) := by
      refine Metric.mem_cthickening_of_dist_le _ _ |h| (tsupport η) hx ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      have hsing : ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
      rw [hsing, mul_one, Real.norm_eq_abs]
    have h_shift_in_closure :
        x + h • EuclideanSpace.single k 1 ∈ closure Ω' :=
      h_cthick_h_subset_closure hh_le h_shift_in_cthick
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hh,
      DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hh,
      hu_g_eq_on_closure x hx_in_closure,
      hu_g_eq_on_closure _ h_shift_in_closure]
  have h_diffQuot_g_g_eq_on_tsupport :
      ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∀ (k : Fin (Module.finrank ℝ E)) (i : Fin (Module.finrank ℝ E)),
        ∀ x ∈ tsupport η,
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (g_g i) x =
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h (D.weakPartial i) x := by
    intro h hh hh_le k i x hx
    have hx_in_closure : x ∈ closure Ω' := h_tsupp_subset_closure hx
    have h_shift_in_cthick : x + h • EuclideanSpace.single k 1 ∈
        Metric.cthickening |h| (tsupport η) := by
      refine Metric.mem_cthickening_of_dist_le _ _ |h| (tsupport η) hx ?_
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
      have hsing : ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
      rw [hsing, mul_one, Real.norm_eq_abs]
    have h_shift_in_closure :
        x + h • EuclideanSpace.single k 1 ∈ closure Ω' :=
      h_cthick_h_subset_closure hh_le h_shift_in_cthick
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hh,
      DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hh,
      hg_g_eq_on_closure x hx_in_closure i,
      hg_g_eq_on_closure _ h_shift_in_closure i]
  have hΩ'_meas : MeasurableSet Ω' := hΩ'.measurableSet
  have h_tsupp_meas : MeasurableSet (tsupport η) :=
    (isClosed_tsupport η).measurableSet
  have h_FK :
      ∀ (k : Fin (Module.finrank ℝ E)),
      ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
        ∫ x in tsupport η,
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h u_g x)^2
          ∂(volume : Measure EuclN) ≤
          ∫ x in Ω', ∑ l : Fin (Module.finrank ℝ E), ((g_g l) x) ^ 2
            ∂(volume : Measure EuclN) := by
    intro k h hh hh_le
    have h_LHS_eq :
        ∫ x in tsupport η,
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h u_g x)^2
          ∂(volume : Measure EuclN) =
        ∫ x in tsupport η,
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h D.uChart x)^2
          ∂(volume : Measure EuclN) := by
      refine setIntegral_congr_fun h_tsupp_meas ?_
      intro x hx
      have h_eq := h_diffQuot_u_g_eq_on_tsupport hh hh_le k x hx
      exact congrArg (· ^ 2) h_eq
    have hΩ'_subset_closure : Ω' ⊆ closure Ω' := subset_closure
    have h_RHS_eq :
        ∫ x in Ω', ∑ l : Fin (Module.finrank ℝ E), ((g_g l) x) ^ 2
          ∂(volume : Measure EuclN) =
        ∫ x in Ω', ∑ l : Fin (Module.finrank ℝ E), ((D.weakPartial l) x) ^ 2
          ∂(volume : Measure EuclN) := by
      refine setIntegral_congr_fun hΩ'_meas ?_
      intro x hx
      have hx_in_closure : x ∈ closure Ω' := hΩ'_subset_closure hx
      refine congrArg (fun s => s) ?_
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [hg_g_eq_on_closure x hx_in_closure l]
    rw [h_LHS_eq, h_RHS_eq]
    exact h_diffQuot_u_bound k hh hh_le
  have h_nirenberg_eq :
      ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∀ (k : Fin (Module.finrank ℝ E)),
        ∀ x : EuclN,
          DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η u_g x =
          DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
            (d := Module.finrank ℝ E) k h η D.uChart x := by
    intro h hh hh_le k x
    have hnh : (-h) ≠ 0 := neg_ne_zero.mpr hh
    have h_pt_inner : ∀ y : EuclN,
        (η y)^2 * DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h u_g y =
        (η y)^2 * DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h D.uChart y := by
      intro y
      by_cases hη_y : η y = 0
      · rw [hη_y]; ring
      · have hy_in_support : y ∈ tsupport η :=
          subset_tsupport η (Function.mem_support.mpr hη_y)
        rw [h_diffQuot_u_g_eq_on_tsupport hh hh_le k y hy_in_support]
    change DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h)
        (fun y => (η y)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h u_g y) x =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k (-h)
        (fun y => (η y)^2 *
          DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k h D.uChart y) x
    rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hnh,
      DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
        (d := Module.finrank ℝ E) k hnh]
    rw [h_pt_inner (x + (-h) • EuclideanSpace.single k 1), h_pt_inner x]
  have h_v_test_sq :
      ∀ (k : Fin (Module.finrank ℝ E)),
      ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
        ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u_g x)^2 ∂(volume : Measure EuclN) ≤
          8 * N^2 *
            ∫ x in tsupport η,
                (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g x)^2
              ∂(volume : Measure EuclN) +
          2 * ∫ x, (η x)^2 *
              (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g k) x)^2
            ∂(volume : Measure EuclN) := by
    intro k h hh hh_le
    have h_LHS_eq :
        ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u_g x)^2 ∂(volume : Measure EuclN) =
        ∫ x, (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η D.uChart x)^2 ∂(volume : Measure EuclN) := by
      refine integral_congr_ae ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      change (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u_g x)^2 =
        (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η D.uChart x)^2
      rw [h_nirenberg_eq hh hh_le k x]
    have h_RHS_1_eq :
        ∫ x in tsupport η,
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g x)^2
          ∂(volume : Measure EuclN) =
        ∫ x in tsupport η,
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h D.uChart x)^2
          ∂(volume : Measure EuclN) := by
      refine setIntegral_congr_fun h_tsupp_meas ?_
      intro x hx
      exact congrArg (· ^ 2) (h_diffQuot_u_g_eq_on_tsupport hh hh_le k x hx)
    have h_RHS_2_eq :
        ∫ x, (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g k) x)^2
          ∂(volume : Measure EuclN) =
        ∫ x, (η x)^2 *
            (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (D.weakPartial k) x)^2
          ∂(volume : Measure EuclN) := by
      refine integral_congr_ae ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      change (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g k) x)^2 =
        (η x)^2 *
          (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (D.weakPartial k) x)^2
      by_cases hη_x : η x = 0
      · rw [hη_x]; ring
      · have hx_in_support : x ∈ tsupport η :=
          subset_tsupport η (Function.mem_support.mpr hη_x)
        rw [h_diffQuot_g_g_eq_on_tsupport hh hh_le k k x hx_in_support]
    rw [h_LHS_eq, h_RHS_1_eq, h_RHS_2_eq]
    exact h_testFunction_sq_bound k hh hh_le
  have h_master :
      ∀ (k : Fin (Module.finrank ℝ E)),
      ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      B.lam * ∫ x, (η x)^2 *
          ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g l) x ^ 2
        ∂(volume : Measure EuclN) ≤
        |∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g x
            ∂(volume : Measure EuclN)| +
        |∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : EuclN => B.a y i j) x * (η x)^2 *
              ((g_g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g j) x
            ∂(volume : Measure EuclN)| +
        |∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g_g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g x
            ∂(volume : Measure EuclN)| +
        |∫ x in (Set.univ : Set EuclN), f_g x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u_g x| +
        |∫ x in (Set.univ : Set EuclN), B.c x * u_g x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u_g x ∂(volume : Measure EuclN)| := by
    intro k h hh hh_le
    have h_LHS_eq :
        ∫ x, (η x)^2 *
            ∑ l : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g l) x ^ 2
          ∂(volume : Measure EuclN) =
        ∫ x, (η x)^2 *
            ∑ l : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (D.weakPartial l) x ^ 2
          ∂(volume : Measure EuclN) := by
      refine integral_congr_ae ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      change (η x)^2 *
            ∑ l : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g l) x ^ 2 =
        (η x)^2 *
            ∑ l : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (D.weakPartial l) x ^ 2
      by_cases hη_x : η x = 0
      · rw [hη_x]; ring
      · have hx_in_support : x ∈ tsupport η :=
          subset_tsupport η (Function.mem_support.mpr hη_x)
        congr 1
        refine Finset.sum_congr rfl ?_
        intro l _
        rw [h_diffQuot_g_g_eq_on_tsupport hh hh_le k l x hx_in_support]
    have h_A1_eq :
        ∀ i j : Fin (Module.finrank ℝ E),
        ∫ x, 2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g x
            ∂(volume : Measure EuclN) =
        ∫ x, 2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (D.weakPartial i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h D.uChart x
            ∂(volume : Measure EuclN) := by
      intro i j
      refine integral_congr_ae ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      change 2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g x =
        2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (D.weakPartial i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h D.uChart x
      by_cases hη_x : η x = 0
      · rw [hη_x]; ring
      · have hx_in_support : x ∈ tsupport η :=
          subset_tsupport η (Function.mem_support.mpr hη_x)
        rw [h_diffQuot_g_g_eq_on_tsupport hh hh_le k i x hx_in_support,
            h_diffQuot_u_g_eq_on_tsupport hh hh_le k x hx_in_support]
    have h_A2_eq :
        ∀ i j : Fin (Module.finrank ℝ E),
        ∫ x, DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : EuclN => B.a y i j) x * (η x)^2 *
              ((g_g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g j) x
            ∂(volume : Measure EuclN) =
        ∫ x, DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : EuclN => B.a y i j) x * (η x)^2 *
              ((D.weakPartial i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (D.weakPartial j) x
            ∂(volume : Measure EuclN) := by
      intro i j
      refine integral_congr_ae ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      change DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun y : EuclN => B.a y i j) x * (η x)^2 *
            ((g_g i) x) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g j) x =
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun y : EuclN => B.a y i j) x * (η x)^2 *
            ((D.weakPartial i) x) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h (D.weakPartial j) x
      by_cases hη_x : η x = 0
      · rw [hη_x]; ring
      · have hx_in_support : x ∈ tsupport η :=
          subset_tsupport η (Function.mem_support.mpr hη_x)
        have hx_in_closure : x ∈ closure Ω' := h_tsupp_subset_closure hx_in_support
        rw [hg_g_eq_on_closure x hx_in_closure i,
            h_diffQuot_g_g_eq_on_tsupport hh hh_le k j x hx_in_support]
    have h_A3_eq :
        ∀ i j : Fin (Module.finrank ℝ E),
        ∫ x, 2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g_g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g x
            ∂(volume : Measure EuclN) =
        ∫ x, 2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((D.weakPartial i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h D.uChart x
            ∂(volume : Measure EuclN) := by
      intro i j
      refine integral_congr_ae ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      change 2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun y : EuclN => B.a y i j) x * (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            ((g_g i) x) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g x =
        2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun y : EuclN => B.a y i j) x * (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            ((D.weakPartial i) x) *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h D.uChart x
      by_cases hη_x : η x = 0
      · rw [hη_x]; ring
      · have hx_in_support : x ∈ tsupport η :=
          subset_tsupport η (Function.mem_support.mpr hη_x)
        have hx_in_closure : x ∈ closure Ω' := h_tsupp_subset_closure hx_in_support
        rw [hg_g_eq_on_closure x hx_in_closure i,
            h_diffQuot_u_g_eq_on_tsupport hh hh_le k x hx_in_support]
    have h_f_term_eq :
        ∫ x in (Set.univ : Set EuclN), f_g x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u_g x =
        ∫ x in (Set.univ : Set EuclN),
            (densityOnEuclid (I := I) g α x * D.fChart x) *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η D.uChart x := by
      refine setIntegral_congr_ae MeasurableSet.univ ?_
      refine Filter.Eventually.of_forall ?_
      intro x _
      have h_support_subset :
          Function.support
            (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η D.uChart) ⊆
            Metric.cthickening |h| (tsupport η) := by
        intro y hy
        rw [Function.mem_support] at hy
        have hnh : (-h) ≠ 0 := neg_ne_zero.mpr hh
        change DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k (-h)
            (fun y₁ => (η y₁)^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart y₁) y ≠ 0 at hy
        rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
            (d := Module.finrank ℝ E) k hnh] at hy
        have h_num_ne :
            (η (y + (-h) • EuclideanSpace.single k 1))^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart
                  (y + (-h) • EuclideanSpace.single k 1) -
            (η y)^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart y ≠ 0 := by
          intro h_zero
          apply hy
          rw [h_zero, zero_div]
        by_cases hη_y : η y = 0
        · have h_first_zero : (η y)^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart y = 0 := by
            rw [hη_y]; ring
          rw [h_first_zero, sub_zero] at h_num_ne
          have h_eta_shift_ne : η (y + (-h) • EuclideanSpace.single k 1) ≠ 0 := by
            intro h_zero
            apply h_num_ne
            rw [show (η (y + (-h) • EuclideanSpace.single k 1))^2 = 0 from by
              rw [h_zero]; ring, zero_mul]
          have h_shift_in_support :
              y + (-h) • EuclideanSpace.single k 1 ∈ tsupport η :=
            subset_tsupport η (Function.mem_support.mpr h_eta_shift_ne)
          refine Metric.mem_cthickening_of_dist_le _ _ |h| (tsupport η)
            h_shift_in_support ?_
          rw [dist_eq_norm]
          have h_diff_eq : y - (y + (-h) • EuclideanSpace.single k 1) =
              h • EuclideanSpace.single k 1 := by
            rw [sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul, neg_neg]
          rw [h_diff_eq, norm_smul]
          have hsing : ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
          rw [hsing, mul_one, Real.norm_eq_abs]
        · exact Metric.self_subset_cthickening _
            (subset_tsupport η (Function.mem_support.mpr hη_y))
      have h_support_subset_u_g :
          Function.support
            (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u_g) ⊆
            Metric.cthickening |h| (tsupport η) := by
        intro y hy
        rw [Function.mem_support] at hy
        have hnh : (-h) ≠ 0 := neg_ne_zero.mpr hh
        change DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k (-h)
            (fun y₁ => (η y₁)^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h u_g y₁) y ≠ 0 at hy
        rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
            (d := Module.finrank ℝ E) k hnh] at hy
        have h_num_ne :
            (η (y + (-h) • EuclideanSpace.single k 1))^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h u_g
                  (y + (-h) • EuclideanSpace.single k 1) -
            (η y)^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h u_g y ≠ 0 := by
          intro h_zero
          apply hy
          rw [h_zero, zero_div]
        by_cases hη_y : η y = 0
        · have h_first_zero : (η y)^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h u_g y = 0 := by
            rw [hη_y]; ring
          rw [h_first_zero, sub_zero] at h_num_ne
          have h_eta_shift_ne : η (y + (-h) • EuclideanSpace.single k 1) ≠ 0 := by
            intro h_zero
            apply h_num_ne
            rw [show (η (y + (-h) • EuclideanSpace.single k 1))^2 = 0 from by
              rw [h_zero]; ring, zero_mul]
          have h_shift_in_support :
              y + (-h) • EuclideanSpace.single k 1 ∈ tsupport η :=
            subset_tsupport η (Function.mem_support.mpr h_eta_shift_ne)
          refine Metric.mem_cthickening_of_dist_le _ _ |h| (tsupport η)
            h_shift_in_support ?_
          rw [dist_eq_norm]
          have h_diff_eq : y - (y + (-h) • EuclideanSpace.single k 1) =
              h • EuclideanSpace.single k 1 := by
            rw [sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul, neg_neg]
          rw [h_diff_eq, norm_smul]
          have hsing : ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
          rw [hsing, mul_one, Real.norm_eq_abs]
        · exact Metric.self_subset_cthickening _
            (subset_tsupport η (Function.mem_support.mpr hη_y))
      by_cases hx_in : x ∈ Metric.cthickening |h| (tsupport η)
      · have hx_in_closure : x ∈ closure Ω' :=
          h_cthick_h_subset_closure hh_le hx_in
        have hχx : χ x = 1 := hχ_one_on_closure x hx_in_closure
        have hf_g_eq : f_g x = densityOnEuclid (I := I) g α x * D.fChart x := by
          change χ x * (densityOnEuclid (I := I) g α x * D.fChart x) =
            densityOnEuclid (I := I) g α x * D.fChart x
          rw [hχx, one_mul]
        rw [hf_g_eq, h_nirenberg_eq hh hh_le k x]
      · have h_test_u_g_zero :
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u_g x = 0 := by
          by_contra h_ne
          exact hx_in (h_support_subset_u_g (Function.mem_support.mpr h_ne))
        have h_test_D_zero :
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η D.uChart x = 0 := by
          by_contra h_ne
          exact hx_in (h_support_subset (Function.mem_support.mpr h_ne))
        rw [h_test_u_g_zero, h_test_D_zero, mul_zero, mul_zero]
    have h_c_term_eq :
        ∫ x in (Set.univ : Set EuclN), B.c x * u_g x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u_g x ∂(volume : Measure EuclN) =
        ∫ x in (Set.univ : Set EuclN), B.c x * D.uChart x *
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η D.uChart x ∂(volume : Measure EuclN) := by
      refine setIntegral_congr_ae MeasurableSet.univ ?_
      refine Filter.Eventually.of_forall ?_
      intro x _
      have h_support_subset_D :
          Function.support
            (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η D.uChart) ⊆
            Metric.cthickening |h| (tsupport η) := by
        intro y hy
        rw [Function.mem_support] at hy
        have hnh : (-h) ≠ 0 := neg_ne_zero.mpr hh
        change DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k (-h)
            (fun y₁ => (η y₁)^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart y₁) y ≠ 0 at hy
        rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
            (d := Module.finrank ℝ E) k hnh] at hy
        have h_num_ne :
            (η (y + (-h) • EuclideanSpace.single k 1))^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart
                  (y + (-h) • EuclideanSpace.single k 1) -
            (η y)^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart y ≠ 0 := by
          intro h_zero; apply hy; rw [h_zero, zero_div]
        by_cases hη_y : η y = 0
        · have h_first_zero : (η y)^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h D.uChart y = 0 := by
            rw [hη_y]; ring
          rw [h_first_zero, sub_zero] at h_num_ne
          have h_eta_shift_ne : η (y + (-h) • EuclideanSpace.single k 1) ≠ 0 := by
            intro h_zero
            apply h_num_ne
            rw [show (η (y + (-h) • EuclideanSpace.single k 1))^2 = 0 from by
              rw [h_zero]; ring, zero_mul]
          have h_shift_in_support :
              y + (-h) • EuclideanSpace.single k 1 ∈ tsupport η :=
            subset_tsupport η (Function.mem_support.mpr h_eta_shift_ne)
          refine Metric.mem_cthickening_of_dist_le _ _ |h| (tsupport η)
            h_shift_in_support ?_
          rw [dist_eq_norm]
          have h_diff_eq : y - (y + (-h) • EuclideanSpace.single k 1) =
              h • EuclideanSpace.single k 1 := by
            rw [sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul, neg_neg]
          rw [h_diff_eq, norm_smul]
          have hsing : ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
          rw [hsing, mul_one, Real.norm_eq_abs]
        · exact Metric.self_subset_cthickening _
            (subset_tsupport η (Function.mem_support.mpr hη_y))
      have h_support_subset_u :
          Function.support
            (DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u_g) ⊆
            Metric.cthickening |h| (tsupport η) := by
        intro y hy
        rw [Function.mem_support] at hy
        have hnh : (-h) ≠ 0 := neg_ne_zero.mpr hh
        change DifferentialGeometry.Analysis.Sobolev.diffQuot
            (d := Module.finrank ℝ E) k (-h)
            (fun y₁ => (η y₁)^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h u_g y₁) y ≠ 0 at hy
        rw [DifferentialGeometry.Analysis.Sobolev.diffQuot_apply_of_ne
            (d := Module.finrank ℝ E) k hnh] at hy
        have h_num_ne :
            (η (y + (-h) • EuclideanSpace.single k 1))^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h u_g
                  (y + (-h) • EuclideanSpace.single k 1) -
            (η y)^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h u_g y ≠ 0 := by
          intro h_zero; apply hy; rw [h_zero, zero_div]
        by_cases hη_y : η y = 0
        · have h_first_zero : (η y)^2 *
              DifferentialGeometry.Analysis.Sobolev.diffQuot
                (d := Module.finrank ℝ E) k h u_g y = 0 := by
            rw [hη_y]; ring
          rw [h_first_zero, sub_zero] at h_num_ne
          have h_eta_shift_ne : η (y + (-h) • EuclideanSpace.single k 1) ≠ 0 := by
            intro h_zero
            apply h_num_ne
            rw [show (η (y + (-h) • EuclideanSpace.single k 1))^2 = 0 from by
              rw [h_zero]; ring, zero_mul]
          have h_shift_in_support :
              y + (-h) • EuclideanSpace.single k 1 ∈ tsupport η :=
            subset_tsupport η (Function.mem_support.mpr h_eta_shift_ne)
          refine Metric.mem_cthickening_of_dist_le _ _ |h| (tsupport η)
            h_shift_in_support ?_
          rw [dist_eq_norm]
          have h_diff_eq : y - (y + (-h) • EuclideanSpace.single k 1) =
              h • EuclideanSpace.single k 1 := by
            rw [sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul, neg_neg]
          rw [h_diff_eq, norm_smul]
          have hsing : ‖(EuclideanSpace.single k (1 : ℝ) : EuclN)‖ = 1 := by simp
          rw [hsing, mul_one, Real.norm_eq_abs]
        · exact Metric.self_subset_cthickening _
            (subset_tsupport η (Function.mem_support.mpr hη_y))
      by_cases hx_in : x ∈ Metric.cthickening |h| (tsupport η)
      · have hx_in_closure : x ∈ closure Ω' :=
          h_cthick_h_subset_closure hh_le hx_in
        have hu_eq : u_g x = D.uChart x := hu_g_eq_on_closure x hx_in_closure
        rw [hu_eq, h_nirenberg_eq hh hh_le k x]
      · have h_test_u_g_zero :
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η u_g x = 0 := by
          by_contra h_ne
          exact hx_in (h_support_subset_u (Function.mem_support.mpr h_ne))
        have h_test_D_zero :
            DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction.nirenbergTestFunction
              k h η D.uChart x = 0 := by
          by_contra h_ne
          exact hx_in (h_support_subset_D (Function.mem_support.mpr h_ne))
        rw [h_test_u_g_zero, h_test_D_zero, mul_zero, mul_zero]
    rw [h_LHS_eq]
    have h_A1_sum_eq :
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g x
            ∂(volume : Measure EuclN) =
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.translate k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (D.weakPartial i) x *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h D.uChart x
            ∂(volume : Measure EuclN) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      exact h_A1_eq i j
    have h_A2_sum_eq :
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : EuclN => B.a y i j) x * (η x)^2 *
              ((g_g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (g_g j) x
            ∂(volume : Measure EuclN) =
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), ∫ x,
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : EuclN => B.a y i j) x * (η x)^2 *
              ((D.weakPartial i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h (D.weakPartial j) x
            ∂(volume : Measure EuclN) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      exact h_A2_eq i j
    have h_A3_sum_eq :
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((g_g i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h u_g x
            ∂(volume : Measure EuclN) =
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), ∫ x,
              2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
                (fun y : EuclN => B.a y i j) x * (η x) *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              ((D.weakPartial i) x) *
              DifferentialGeometry.Analysis.Sobolev.diffQuot k h D.uChart x
            ∂(volume : Measure EuclN) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      exact h_A3_eq i j
    rw [h_A1_sum_eq, h_A2_sum_eq, h_A3_sum_eq, h_f_term_eq, h_c_term_eq]
    exact h_coercivity k hh hh_le
  have h_g_g_quant :
      eLpNorm
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (g_g i)) 2
        ((volume : Measure EuclN).restrict Ω'')
      ≤ ENNReal.ofReal (Real.sqrt ((2 / B.lam) *
          nirenbergMasterYoungConstant B N hΩ'_compact k *
          (∫ x in Ω', ∑ l : Fin (Module.finrank ℝ E), ((g_g l) x) ^ 2
              ∂(volume : Measure EuclN) +
            ∫ x in Ω', (u_g x)^2 ∂(volume : Measure EuclN) +
            ∫ x in Ω', (f_g x)^2 ∂(volume : Measure EuclN)))) :=
    uniform_diffQuot_bound_quantitative
      (d := Module.finrank ℝ E)
      B hu_g_l2 hf_g_l2_local hg_g_l2 hη hη_support hη_range hN
      h_fderiv_eta hΩ' hΩ'_compact
      hh_support_in_Ω' hη_one_on_Ω'' hΩ''_meas
      h_FK h_v_test_sq h_master hh_pos hh_le
  have hΩ'_closure_meas : MeasurableSet (closure Ω') :=
    isClosed_closure.measurableSet
  have hf_chart_l2_closure : MemLp D.fChart 2
      ((volume : Measure EuclN).restrict (closure Ω')) :=
    memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
      D.f_chart_memLp_weighted hΩ'_compact hΩ'_closure_meas hΩ'_chart
  set fSource : EuclN → ℝ := fun x => densityOnEuclid (I := I) g α x * D.fChart x
    with hfSource_def
  have hfSource_l2_closure : MemLp fSource 2
      ((volume : Measure EuclN).restrict (closure Ω')) :=
    densityOnEuclid_mul_memLp (I := I) (M := M) (g := g) (α := α)
      hΩ'_compact hΩ'_chart hf_chart_l2_closure
  set Sw : ℝ := ∑ l : Fin (Module.finrank ℝ E),
      (eLpNorm (D.weakPartial l) 2
        ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2 with hSw_def
  set Su : ℝ := (eLpNorm D.uChart 2
      ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2 with hSu_def
  set Sf : ℝ := (eLpNorm D.fChart 2
      ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2 with hSf_def
  have hSw_nn : 0 ≤ Sw := by
    rw [hSw_def]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSu_nn : 0 ≤ Su := by rw [hSu_def]; exact sq_nonneg _
  have hSf_nn : 0 ≤ Sf := by rw [hSf_def]; exact sq_nonneg _
  set G_total : ℝ :=
    (∫ x in Ω', ∑ l : Fin (Module.finrank ℝ E), ((g_g l) x) ^ 2
        ∂(volume : Measure EuclN) +
      ∫ x in Ω', (u_g x)^2 ∂(volume : Measure EuclN) +
      ∫ x in Ω', (f_g x)^2 ∂(volume : Measure EuclN)) with hG_total_def
  have hG_total_nn : 0 ≤ G_total := by
    rw [hG_total_def]
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact integral_nonneg (fun x => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    · exact integral_nonneg (fun x => sq_nonneg _)
    · exact integral_nonneg (fun x => sq_nonneg _)
  set Cχ : ℝ :=
    2 * ((Module.finrank ℝ E : ℝ) + 1) * (M_χ ^ 2 + M_dχ ^ 2 + 1) with hCχ_def
  have hCχ_nn : 0 ≤ Cχ := by
    rw [hCχ_def]
    have hn_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
    positivity
  have h_Sf'_le :
      (eLpNorm fSource 2
        ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2 ≤
        (densityOnEuclidClosureSup (I := I) (M := M) g α Ω') ^ 2 * Sf := by
    have h := eLpNorm_densityOnEuclid_mul_sq_le (I := I) (M := M)
      (g := g) (α := α) hΩ'_compact hΩ'_chart hf_chart_l2_closure
    rw [hfSource_def, hSf_def]
    exact h
  have h_gTotal_data : G_total ≤
      Cχ * (Sw + Su +
        (eLpNorm fSource 2
          ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2) := by
    have h := cutoff_energy_le_data_eLpNorm_sq (I := I) (M := M) (g := g) (α := α)
      hχ_smooth hM_χ_bd hM_dχ_bd hΩ'_compact hΩ'_chart hfSource_l2_closure D
    rw [hG_total_def, hCχ_def, hSw_def, hSu_def]
    simp only [hg_g_def, hu_g_def, hf_g_def, hfSource_def] at h ⊢
    convert h using 2
  set Mden2 : ℝ := max 1 ((densityOnEuclidClosureSup (I := I) (M := M) g α Ω') ^ 2)
    with hMden2_def
  have hMden2_one_le : (1 : ℝ) ≤ Mden2 := le_max_left _ _
  have hMden2_dens_le :
      (densityOnEuclidClosureSup (I := I) (M := M) g α Ω') ^ 2 ≤ Mden2 :=
    le_max_right _ _
  have hMden2_nn : 0 ≤ Mden2 := le_trans zero_le_one hMden2_one_le
  have h_gTotal_max : G_total ≤ Cχ * Mden2 * (Sw + Su + Sf) := by
    refine le_trans h_gTotal_data ?_
    have h_inner :
        Sw + Su +
          (eLpNorm fSource 2
            ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2 ≤
          Mden2 * (Sw + Su + Sf) := by
      have h_w : Sw ≤ Mden2 * Sw :=
        le_mul_of_one_le_left hSw_nn hMden2_one_le
      have h_u : Su ≤ Mden2 * Su :=
        le_mul_of_one_le_left hSu_nn hMden2_one_le
      have h_f :
          (eLpNorm fSource 2
            ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2 ≤
            Mden2 * Sf := by
        refine le_trans h_Sf'_le ?_
        exact mul_le_mul_of_nonneg_right hMden2_dens_le hSf_nn
      have h_expand : Mden2 * (Sw + Su + Sf) =
          Mden2 * Sw + Mden2 * Su + Mden2 * Sf := by ring
      linarith [h_w, h_u, h_f, h_expand]
    calc Cχ * (Sw + Su +
            (eLpNorm fSource 2
              ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2)
        ≤ Cχ * (Mden2 * (Sw + Su + Sf)) :=
          mul_le_mul_of_nonneg_left h_inner hCχ_nn
      _ = Cχ * Mden2 * (Sw + Su + Sf) := by ring
  have ellipticity_pos : 0 < B.lam := B.ellipticity_pos
  have h_two_lam_nn : (0 : ℝ) ≤ 2 / B.lam := by positivity
  have hC_young_nn : 0 ≤ nirenbergMasterYoungConstant B N hΩ'_compact k :=
    nirenbergMasterYoungConstant_nonneg B hN hΩ'_compact k
  have h_coeff_nn : 0 ≤ (2 / B.lam) *
      nirenbergMasterYoungConstant B N hΩ'_compact k * Cχ * Mden2 :=
    mul_nonneg (mul_nonneg (mul_nonneg h_two_lam_nn hC_young_nn) hCχ_nn) hMden2_nn
  have h_sqrt_arg_le :
      (2 / B.lam) * nirenbergMasterYoungConstant B N hΩ'_compact k * G_total ≤
        ((2 / B.lam) * nirenbergMasterYoungConstant B N hΩ'_compact k *
          Cχ * Mden2) * (Sw + Su + Sf) := by
    have h_pre_nn : 0 ≤ (2 / B.lam) *
        nirenbergMasterYoungConstant B N hΩ'_compact k :=
      mul_nonneg h_two_lam_nn hC_young_nn
    calc (2 / B.lam) * nirenbergMasterYoungConstant B N hΩ'_compact k * G_total
        ≤ (2 / B.lam) * nirenbergMasterYoungConstant B N hΩ'_compact k *
            (Cχ * Mden2 * (Sw + Su + Sf)) :=
          mul_le_mul_of_nonneg_left h_gTotal_max h_pre_nn
      _ = ((2 / B.lam) * nirenbergMasterYoungConstant B N hΩ'_compact k *
            Cχ * Mden2) * (Sw + Su + Sf) := by ring
  have hC_geom_eq : C_geom i k =
      Real.sqrt ((2 / B.lam) *
        nirenbergMasterYoungConstant B N hΩ'_compact k * Cχ * Mden2) := by
    simp only [hC_geom_def, hCχ_def, hMden2_def]
  have h_sqrt_le :
      Real.sqrt ((2 / B.lam) *
        nirenbergMasterYoungConstant B N hΩ'_compact k * G_total) ≤
        C_geom i k * Real.sqrt (Sw + Su + Sf) := by
    have h_mono := Real.sqrt_le_sqrt h_sqrt_arg_le
    have h_split :
        Real.sqrt (((2 / B.lam) *
          nirenbergMasterYoungConstant B N hΩ'_compact k * Cχ * Mden2) *
            (Sw + Su + Sf)) =
          C_geom i k * Real.sqrt (Sw + Su + Sf) := by
      rw [Real.sqrt_mul h_coeff_nn, hC_geom_eq]
    calc Real.sqrt ((2 / B.lam) *
            nirenbergMasterYoungConstant B N hΩ'_compact k * G_total)
        ≤ Real.sqrt (((2 / B.lam) *
            nirenbergMasterYoungConstant B N hΩ'_compact k * Cχ * Mden2) *
              (Sw + Su + Sf)) := h_mono
      _ = C_geom i k * Real.sqrt (Sw + Su + Sf) := h_split
  have h_g_g_bd :
      eLpNorm
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (g_g i)) 2
        ((volume : Measure EuclN).restrict Ω'')
      ≤ ENNReal.ofReal (C_geom i k * Real.sqrt (Sw + Su + Sf)) := by
    refine le_trans h_g_g_quant ?_
    exact ENNReal.ofReal_le_ofReal h_sqrt_le
  have hh_ne : h ≠ 0 := abs_ne_zero.mp (ne_of_gt hh_pos)
  have hΩ''_subset_tsupp : Ω'' ⊆ tsupport η := by
    intro x hx
    have hη_x_eq_one : η x = 1 := hη_one_on_Ω'' x hx
    have hη_x_ne : η x ≠ 0 := by rw [hη_x_eq_one]; norm_num
    exact subset_tsupport η (Function.mem_support.mpr hη_x_ne)
  have h_eq_on_Ω'' : ∀ x ∈ Ω'',
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (g_g i) x =
      DifferentialGeometry.Analysis.Sobolev.diffQuot
        (d := Module.finrank ℝ E) k h (D.weakPartial i) x := by
    intro x hx
    exact h_diffQuot_g_g_eq_on_tsupport hh_ne hh_le k i x (hΩ''_subset_tsupp hx)
  have h_eLp_eq :
      eLpNorm
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (D.weakPartial i)) 2
        ((volume : Measure EuclN).restrict Ω'') =
      eLpNorm
        (DifferentialGeometry.Analysis.Sobolev.diffQuot
          (d := Module.finrank ℝ E) k h (g_g i)) 2
        ((volume : Measure EuclN).restrict Ω'') := by
    refine eLpNorm_congr_ae ?_
    refine (ae_restrict_iff' hΩ''_meas).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro x hx
    exact (h_eq_on_Ω'' x hx).symm
  rw [h_eLp_eq]
  rw [show (∑ l : Fin (Module.finrank ℝ E),
        (eLpNorm (D.weakPartial l) 2
          ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2)
      + (eLpNorm D.uChart 2
          ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2
      + (eLpNorm D.fChart 2
          ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2
      = Sw + Su + Sf from by rw [hSw_def, hSu_def, hSf_def]]
  exact h_g_g_bd


theorem uniform_diffQuot_weakPartial_bound
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
    {η : EuclN → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_support : HasCompactSupport η)
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 ≤ N) (h_fderiv_eta : ∀ x : EuclN, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' Ω'' : Set EuclN} (hΩ' : IsOpen Ω')
    (hΩ'_chart : closure Ω' ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hΩ'_compact : IsCompact (closure Ω'))
    (hη_in_Ω' : tsupport η ⊆ Ω')
    {R₀ : ℝ} (hR₀_pos : 0 < R₀)
    (hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (hη_one_on_Ω'' : ∀ x ∈ Ω'', η x = 1)
    (hΩ''_meas : MeasurableSet Ω'') :
    ∃ MBound : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ,
      (∀ i k, 0 ≤ MBound i k) ∧
      (∀ (i k : Fin (Module.finrank ℝ E)) (h : ℝ),
        0 < |h| → |h| ≤ R₀ →
          eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.diffQuot
              (d := Module.finrank ℝ E) k h (D.weakPartial i)) 2
            ((volume : Measure EuclN).restrict Ω'')
          ≤ ENNReal.ofReal (MBound i k)) := by
  classical
  obtain ⟨C_geom, hC_geom_nn, hC_geom⟩ :=
    uniform_diffQuot_weakPartial_bound_quantitative
      (I := I) (M := M) (E := E) (H := H) (g := g) (α := α)
      hη hη_support hη_range hN h_fderiv_eta hΩ' hΩ'_chart hΩ'_compact
      hη_in_Ω' hR₀_pos hh_support_in_Ω' hη_one_on_Ω'' hΩ''_meas
  refine ⟨fun i k => C_geom i k * Real.sqrt (
      (∑ l : Fin (Module.finrank ℝ E),
        (eLpNorm (D.weakPartial l) 2
          ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2)
      + (eLpNorm D.uChart 2
          ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2
      + (eLpNorm D.fChart 2
          ((volume : Measure EuclN).restrict (closure Ω'))).toReal ^ 2),
    fun i k => mul_nonneg (hC_geom_nn i k) (Real.sqrt_nonneg _),
    fun i k h hpos hle => hC_geom D hpos hle⟩

end ChartBilinearH1Compl

end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/ChartBilinear/UniformDiffQuotBoundFromDomain/WeakPartialDerivativeBound.lean ======
