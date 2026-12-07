-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Convex/Bundle.lean, DifferentialGeometry/Geometry/Curvature/DimensionThree/CurvatureOperatorBounds.lean, DifferentialGeometry/Geometry/Connection/ParallelTransport/Radial/Basic.lean, DifferentialGeometry/Geometry/Connection/ParallelTransport/Radial/TensorExtension.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/FixedFrameEvolution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/TensorInnerLaplacian.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/Pinching.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/RegionTransfer.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/MaximumPrinciple.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/PinchingDatum.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.Convex.Semilinear
import Submission.DG.Geometry.Operator.Family.Basic
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureOperator.LeastEigenvalue
import Submission.DG.Geometry.Curvature.Bounds.RicciOperatorNorm
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.BumpFunction
import Submission.DG.Geometry.Exponential.GaussLemma.Pullback
import Submission.DG.Analysis.ODE.Flow.GlobalSliceSmoothness
import Submission.DG.Geometry.Exponential.NormalCoordinates.Framed
import Submission.DG.Geometry.Connection.ParallelTransport.Construction.Endpoint
import Submission.DG.Geometry.Comparison.Variation.Covariant.ChainRule
import Submission.DG.Geometry.Connection.ParallelTransport.Construction.Existence
import Submission.DG.Geometry.Connection.ParallelTransport.Derivative.MFDerivAlongCurve
import Submission.DG.Geometry.Connection.LeviCivita.Defs
import Submission.DG.Geometry.Connection.LeviCivita.Chart.Local
import Submission.DG.Geometry.Connection.LeviCivita.Christoffel.CorrectionContraction
import Submission.DG.Geometry.Connection.ChartFrame.ChartSection
import Submission.DG.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
import Submission.DG.Geometry.Connection.LeviCivita.Extension.LinearTangent
import Submission.DG.Geometry.Connection.MetricCompatibility.Tensor.Lowering
import Submission.DG.Geometry.Curvature.Algebraic.TensorMetric
import Submission.DG.Geometry.Curvature.DimensionThree.Reconstruction.RicciControlsRiemann
import Submission.DG.Geometry.Operator.Hessian.Basic
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureEvolution
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.FrameExistence
import Submission.DG.Tensor.RSTensor.Coordinates.Expansion
import Submission.DG.Geometry.Curvature.Components.RicciIdentity
import Submission.DG.Geometry.Operator.Laplacian.TensorInner
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Submission.DG.Geometry.Curvature.DimensionThree.HamiltonIvey.Region
import Submission.DG.Geometry.Flow.RicciFlow.Preservation.PositiveRicci
import Submission.DG.Geometry.Flow.RicciFlow.Preservation.ScalarLowerBound
import Submission.DG.Geometry.Curvature.DimensionThree.HamiltonIvey.FiberRegion
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.Continuity
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.CurvatureEvolution
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Restriction
import Submission.DG.Analysis.Calculus.Inverse.MatrixSmoothness
import Submission.DG.Bundle.FiberBundleHausdorff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Submission.DG.Geometry.Curvature.HamiltonIveyRegion
import Submission.DG.Geometry.Flow.RicciFlow.Scaling.Parabolic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Convex/Bundle.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

open Bundle Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology RealInnerProductSpace

universe u uE uH uF

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]
variable {F : Type uF} [NormedAddCommGroup F] [InnerProductSpace Real F] [CompleteSpace F]
variable {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
variable [∀ x, CompleteSpace (V x)]
variable [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

def bundleInnerScalarization
    (u : Real → (x : M) → V x) (ν : (x : M) → V x) : Real → M → Real :=
  fun t x => inner ℝ (u t x) (ν x)

omit F [NormedAddCommGroup F] [InnerProductSpace Real F] [CompleteSpace F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] in
structure IsBundleHeatReactionWithDriftOn
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [∀ x, CompleteSpace (V x)]
    (Flat : Real → (x : M) → ((x : M) → V x) → Prop)
    (D : RealTimeInterval) (G : MetricConnectionFamily (I := I) (M := M) Real)
    (X : Real → (x : M) → TangentSpace I x)
    (source : Real → (x : M) → V x → V x → Real)
    (u : Real → (x : M) → V x) : Prop where
  scalarTimeContinuousWithinAt :
    ∀ ν : (x : M) → V x, ∀ t : Real, t ∈ D.carrier → ∀ x : M, Flat t x ν →
      ContinuousWithinAt (fun s : Real => bundleInnerScalarization u ν s x) D.carrier t
  scalarSliceSmooth :
    ∀ ν : (x : M) → V x, ∀ t : Real, t ∈ D.regular → ∀ x : M, Flat t x ν →
      ContMDiffAt I 𝓘(Real, Real) ∞ (bundleInnerScalarization u ν t) x
  equation :
    ∀ ν : (x : M) → V x, ∀ t : Real, t ∈ D.regular → ∀ x : M, Flat t x ν →
      HasDerivAt (fun s : Real => bundleInnerScalarization u ν s x)
        (laplacianAt (I := I) G t (bundleInnerScalarization u ν t) x +
          driftTerm (I := I) G t (X t) (bundleInnerScalarization u ν t) x +
          source t x (u t x) (ν x)) t

omit F [NormedAddCommGroup F] [InnerProductSpace Real F] [CompleteSpace F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] in
structure IsBundleHeatReactionOn [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [∀ x, CompleteSpace (V x)]
    (Flat : Real → (x : M) → ((x : M) → V x) → Prop)
    (D : RealTimeInterval) (G : MetricConnectionFamily (I := I) (M := M) Real)
    (source : Real → (x : M) → V x → V x → Real)
    (u : Real → (x : M) → V x) : Prop where
  scalarTimeContinuousWithinAt :
    ∀ ν : (x : M) → V x, ∀ t : Real, t ∈ D.carrier → ∀ x : M, Flat t x ν →
      ContinuousWithinAt (fun s : Real => bundleInnerScalarization u ν s x) D.carrier t
  scalarSliceSmooth :
    ∀ ν : (x : M) → V x, ∀ t : Real, t ∈ D.carrier → ∀ x : M, Flat t x ν →
      ContMDiffAt I 𝓘(Real, Real) ∞ (bundleInnerScalarization u ν t) x
  equation :
    ∀ ν : (x : M) → V x, ∀ t : Real, t ∈ D.regular → ∀ x : M, Flat t x ν →
      HasDerivAt (fun s : Real => bundleInnerScalarization u ν s x)
        (laplacianAt (I := I) G t (bundleInnerScalarization u ν t) x +
          source t x (u t x) (ν x)) t

omit F [NormedAddCommGroup F] [InnerProductSpace Real F] [CompleteSpace F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] in
structure HasFlatSupportSectionsOn (I : ModelWithCorners Real E H)
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [∀ x, CompleteSpace (V x)]
    (timeSet : Set Real)
    (Flat : Real → (x : M) → ((x : M) → V x) → Prop)
    (N : (x : M) → Set (V x)) (support : Real → (x : M) → V x → Real) : Prop where
  exists_flat : ∀ t : Real, t ∈ timeSet → ∀ x₀ : M, ∀ ν' : V x₀, ν' ∈ N x₀ →
    ∃ ν : (x : M) → V x,
      Flat t x₀ ν ∧
      ν x₀ = ν' ∧
      (∀ x : M, ν x ∈ N x) ∧
      (∀ x : M, ‖ν x‖ ≤ ‖ν'‖) ∧
      ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∀ y : M, y ∈ U →
        support t y (ν y) = support t x₀ ν'

omit [FiniteDimensional Real E] [CompleteSpace E] in
private lemma contMDiffAt_mdifferentiableAt_nhds {f : M → Real} {x : M}
    (hf : ContMDiffAt I 𝓘(Real, Real) ∞ f x) :
    ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real) f y := by
  have hf1 : ContMDiffAt I 𝓘(Real, Real) 1 f x := hf.of_le (by simp)
  rcases (contMDiffAt_iff_contMDiffOn_nhds (by simp : (1 : WithTop ℕ∞) ≠ ∞)).mp hf1 with
    ⟨u, hu, hu'⟩
  have hxint : x ∈ interior u := mem_interior_iff_mem_nhds.mpr hu
  have hv : ContMDiffOn I 𝓘(Real, Real) 1 f (interior u) := hu'.mono interior_subset
  filter_upwards [isOpen_interior.mem_nhds hxint] with y hy
  exact (hv y hy).mdifferentiableWithinAt (by simp : (1 : WithTop ℕ∞) ≠ 0) |>.mdifferentiableAt
    (isOpen_interior.mem_nhds hy)

omit [CompleteSpace E] F [NormedAddCommGroup F] [InnerProductSpace Real F]
  [CompleteSpace F] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] in
theorem bundle_closed_convex_time_dependent_heat_reaction_with_drift_mem_of_support_tangent
    [I.Boundaryless] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (X : Real → (x : M) → TangentSpace I x)
    {T : Real} (hT : 0 < T)
    (Flat : Real → (x : M) → ((x : M) → V x) → Prop)
    (C : Real → (x : M) → Set (V x)) (N : (x : M) → Set (V x))
    (support support' : Real → (x : M) → V x → Real)
    (hCclosed : ∀ t x, IsClosed (C t x))
    (hCconvex : ∀ t x, Convex ℝ (C t x))
    (hCne : ∀ t x, (C t x).Nonempty)
    (hsupp : ∀ t x p, p ∈ C t x ↔ ∀ ν : V x, ν ∈ N x → inner ℝ ν p ≤ support t x ν)
    (hsupport_sup : ∀ t x ν, ν ∈ N x →
      support t x ν = sSup {r : ℝ | ∃ q : V x, q ∈ C t x ∧ r = inner ℝ q ν})
    (hNnormal : ∀ t x, ∀ p : V x, p ∈ C t x → ∀ ν : V x,
      (∀ q : V x, q ∈ C t x → inner ℝ ν (q - p) ≤ 0) → ν ∈ N x)
    (source : Real → (x : M) → V x → V x → Real)
    (u : Real → (x : M) → V x)
    (hsol : IsBundleHeatReactionWithDriftOn Flat (RealTimeInterval.closed 0 T hT.le) G X source u)
    (R : ℝ)
    (hbound : ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M, ‖u t x‖ ≤ R)
    (R₀ : ℝ)
    (hCdist_bound : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      Metric.infDist (0 : V x) (C t x) ≤ R₀)
    (L : NNReal)
    (hL : ∀ t : Real, t ∈ Set.Ioo 0 T → ∀ x : M, ∀ ν : V x,
      LipschitzOnWith (L * ‖ν‖₊) (fun p : V x => source t x p ν) (Metric.closedBall 0 (2 * R + R₀)))
    (hCdist_cont : ContinuousOn
      (fun q : Real × M => Metric.infDist (u q.1 q.2) (C q.1 q.2))
      (Set.Icc 0 T ×ˢ (Set.univ : Set M)))
    (hflat : HasFlatSupportSectionsOn (I := I) (Set.Icc 0 T) Flat N support)
    (hsupport_cont : ∀ ν : (x : M) → V x, ∀ x : M,
      ContinuousOn (fun t : Real => support t x (ν x)) (Set.Icc 0 T))
    (hsupport_time : ∀ ν : (x : M) → V x, ∀ t : Real, t ∈ Set.Icc 0 T → 0 < t → ∀ x : M,
      HasDerivAt (fun s : Real => support s x (ν x)) (support' t x (ν x)) t)
    (htangent : ∀ t : Real, t ∈ Set.Icc 0 T → 0 < t → ∀ x : M, ∀ p : V x,
      p ∈ C t x → ∀ ν : V x, ν ∈ N x → support t x ν = inner ℝ ν p →
        source t x p ν ≤ support' t x ν)
    (hinit : ∀ x : M, u 0 x ∈ C 0 x) :
    ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M, u t x ∈ C t x := by
  have hIco : ∀ t : Real, t ∈ Set.Ico 0 T → ∀ x : M, u t x ∈ C t x := by
    intro t ht x
    by_contra hout
    have houtC : u t x ∉ C t x := hout
    let KK : Real := (L : Real) + 1
    let d : Real × M → Real := fun q ↦
      Real.exp (-KK * q.1) * Metric.infDist (u q.1 q.2) (C q.1 q.2)
    let Q : Set (Real × M) := Set.Icc 0 t ×ˢ (Set.univ : Set M)
    have hQcompact : IsCompact Q :=
      (isCompact_Icc (a := (0 : Real)) (b := t)).prod CompactSpace.isCompact_univ
    have hQne : Q.Nonempty :=
      ⟨(0, x), Set.mk_mem_prod ⟨le_rfl, ht.1⟩ (Set.mem_univ x)⟩
    have hQsub : Q ⊆ (RealTimeInterval.closed 0 T hT.le).carrier ×ˢ univ := by
      intro q hq
      exact ⟨⟨hq.1.1, hq.1.2.trans ht.2.le⟩, hq.2⟩
    have hdcont : ContinuousOn d Q := by
      have hexp : Continuous (fun q : Real × M ↦ Real.exp (-KK * q.1)) := by
        fun_prop
      have hinf : ContinuousOn (fun q : Real × M => Metric.infDist (u q.1 q.2) (C q.1 q.2)) Q :=
        hCdist_cont.mono hQsub
      exact hexp.continuousOn.mul hinf
    obtain ⟨q₀, hq₀Q, hq₀max⟩ := hQcompact.exists_isMaxOn hQne hdcont
    have hdtxpos : 0 < d (t, x) := by
      apply mul_pos (Real.exp_pos _)
      exact (hCclosed t x).notMem_iff_infDist_pos (hCne t x) |>.mp houtC
    have hdq₀pos : 0 < d q₀ := lt_of_lt_of_le hdtxpos (hq₀max ⟨⟨ht.1, le_rfl⟩, mem_univ x⟩)
    have hq₀tpos : 0 < q₀.1 := by
      by_contra hnonpos
      have hzero : q₀.1 = 0 := le_antisymm (not_lt.mp hnonpos) hq₀Q.1.1
      have : d q₀ = 0 := by
        have hinit' : u 0 q₀.2 ∈ C 0 q₀.2 := hinit q₀.2
        have hinitC : u q₀.1 q₀.2 ∈ C q₀.1 q₀.2 := by
          simpa [hzero] using hinit'
        have hz : Metric.infDist (u q₀.1 q₀.2) (C q₀.1 q₀.2) = 0 :=
          Metric.infDist_zero_of_mem hinitC
        dsimp [d]
        rw [hzero]
        have hz0 : Metric.infDist (u 0 q₀.2) (C 0 q₀.2) = 0 :=
          Metric.infDist_zero_of_mem (hinit q₀.2)
        simp [hz0]
      linarith
    have hq₀regularity : q₀.1 ∈ (RealTimeInterval.closed 0 T hT.le).regular := by
      change q₀.1 ∈ Set.Ioo 0 T
      exact ⟨hq₀tpos, lt_of_le_of_lt hq₀Q.1.2 ht.2⟩
    have hq₀carrier : q₀.1 ∈ (RealTimeInterval.closed 0 T hT.le).carrier :=
      (RealTimeInterval.closed 0 T hT.le).regular_subset hq₀regularity
    obtain ⟨p, hpC, hpmin⟩ :=
      exists_norm_eq_iInf_of_complete_convex (hCne q₀.1 q₀.2) (hCclosed q₀.1 q₀.2).isComplete
        (hCconvex q₀.1 q₀.2) (u q₀.1 q₀.2)
    let ν' : V q₀.2 := u q₀.1 q₀.2 - p
    have hdist₀ : Metric.infDist (u q₀.1 q₀.2) (C q₀.1 q₀.2) = ‖ν'‖ := by
      rw [Metric.infDist_eq_iInf]
      rw [show ν' = u q₀.1 q₀.2 - p from rfl]
      rw [show (fun z : C q₀.1 q₀.2 => dist (u q₀.1 q₀.2) ↑z) =
          fun z : C q₀.1 q₀.2 => ‖u q₀.1 q₀.2 - ↑z‖ by
        funext z
        exact dist_eq_norm _ _]
      rw [hpmin]
    have hνpos : 0 < ‖ν'‖ := by
      have : 0 < Metric.infDist (u q₀.1 q₀.2) (C q₀.1 q₀.2) := by
        exact (mul_pos_iff_of_pos_left (Real.exp_pos (-KK * q₀.1))).mp
          (by simpa [d] using hdq₀pos)
      simpa [hdist₀] using this
    have hnormal : ∀ q ∈ C q₀.1 q₀.2, inner ℝ ν' (q - p) ≤ 0 := by
      exact (norm_eq_iInf_iff_real_inner_le_zero (hCconvex q₀.1 q₀.2) hpC).mp hpmin
    have hν'N : ν' ∈ N q₀.2 := hNnormal q₀.1 q₀.2 p hpC ν' hnormal
    rcases hflat.exists_flat q₀.1 hq₀carrier q₀.2 ν' hν'N with
      ⟨ν₀, hν₀flat, hν₀at, hν₀N, hν₀norm, U, hUopen, hx₀U, hflatU⟩
    have hsupp_eq : support q₀.1 q₀.2 ν' = inner ℝ ν' p := by
      apply le_antisymm
      · rw [hsupport_sup q₀.1 q₀.2 ν' hν'N]
        refine csSup_le ?_ ?_
        · rcases hCne q₀.1 q₀.2 with ⟨w, hw⟩
          refine ⟨inner ℝ ν' w, ?_⟩
          exact ⟨w, hw, (real_inner_comm ν' w).symm⟩
        · rintro r ⟨q, hq, hr⟩
          subst r
          have hqle := hnormal q hq
          have hqle' : inner ℝ q ν' - inner ℝ ν' p ≤ 0 := by
            rw [real_inner_comm]
            rw [← inner_sub_right]
            exact hqle
          linarith
      · exact (hsupp q₀.1 q₀.2 p).mp hpC ν' hν'N
    have hmain : inner ℝ (u q₀.1 q₀.2) ν' - support q₀.1 q₀.2 ν' = ‖ν'‖ ^ 2 := by
      rw [hsupp_eq]
      calc
        inner ℝ (u q₀.1 q₀.2) ν' - inner ℝ ν' p
            = inner ℝ ν' (u q₀.1 q₀.2) - inner ℝ ν' p := by
              rw [real_inner_comm]
        _ = inner ℝ ν' (u q₀.1 q₀.2 - p) := by
              rw [← inner_sub_right]
        _ = inner ℝ ν' ν' := by
              simp [ν']
        _ = ‖ν'‖ ^ 2 := by
              rw [real_inner_self_eq_norm_sq]
    have hsupport : ∀ s : Real, ∀ y : M,
        inner ℝ (u s y) (ν₀ y) - support s y (ν₀ y) ≤ Metric.infDist (u s y) (C s y) * ‖ν₀ y‖ := by
      intro s y
      obtain ⟨q, hqC, hqmin⟩ :=
        exists_norm_eq_iInf_of_complete_convex (hCne s y) (hCclosed s y).isComplete
          (hCconvex s y) (u s y)
      have hqdist : ‖u s y - q‖ = Metric.infDist (u s y) (C s y) := by
        rw [Metric.infDist_eq_iInf]
        rw [show (fun z : C s y => dist (u s y) ↑z) = fun z : C s y => ‖u s y - ↑z‖ by
          funext z
          exact dist_eq_norm _ _]
        rw [← hqmin]
      have hqle : inner ℝ q (ν₀ y) ≤ support s y (ν₀ y) := by
        simpa [real_inner_comm] using ((hsupp s y q).mp hqC (ν₀ y) (hν₀N y))
      have huq : inner ℝ (u s y - q) (ν₀ y) ≤ ‖u s y - q‖ * ‖ν₀ y‖ := real_inner_le_norm _ _
      calc
        inner ℝ (u s y) (ν₀ y) - support s y (ν₀ y)
            = inner ℝ (u s y - q) (ν₀ y) + (inner ℝ q (ν₀ y) - support s y (ν₀ y)) := by
              conv_lhs =>
                rw [show u s y = (u s y - q) + q by abel]
              rw [inner_add_left]
              ring_nf
        _ ≤ ‖u s y - q‖ * ‖ν₀ y‖ + 0 := by
              have hqle' : inner ℝ q (ν₀ y) ≤ support s y (ν₀ y) := hqle
              exact add_le_add huq (sub_nonpos.mpr hqle')
        _ = Metric.infDist (u s y) (C s y) * ‖ν₀ y‖ := by
              rw [hqdist]
              ring
    let z : Real → M → Real := fun s y ↦
      Real.exp (-KK * s) * (inner ℝ (u s y) (ν₀ y) - support s y (ν₀ y))
    have hzmax : ∀ r ∈ Q, z r.1 r.2 ≤ z q₀.1 q₀.2 := by
      intro r hr
      have hleft := mul_le_mul_of_nonneg_left (hsupport r.1 r.2)
        (Real.exp_pos (-KK * r.1)).le
      have hright := mul_le_mul_of_nonneg_right (hq₀max hr) (norm_nonneg ν')
      have hmid : Real.exp (-KK * r.1) *
          (Metric.infDist (u r.1 r.2) (C r.1 r.2) * ‖ν₀ r.2‖) ≤
          Real.exp (-KK * r.1) *
            (Metric.infDist (u r.1 r.2) (C r.1 r.2) * ‖ν'‖) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hν₀norm r.2) Metric.infDist_nonneg)
          (Real.exp_pos (-KK * r.1)).le
      have hz₀ : z q₀.1 q₀.2 = d q₀ * ‖ν'‖ := by
        simp only [z, d, hν₀at, hdist₀, hmain]
        ring
      calc
        z r.1 r.2 ≤ Real.exp (-KK * r.1) *
            (Metric.infDist (u r.1 r.2) (C r.1 r.2) * ‖ν₀ r.2‖) := hleft
        _ ≤ Real.exp (-KK * r.1) *
            (Metric.infDist (u r.1 r.2) (C r.1 r.2) * ‖ν'‖) := hmid
        _ = d r * ‖ν'‖ := by simp only [d]; ring
        _ ≤ d q₀ * ‖ν'‖ := hright
        _ = z q₀.1 q₀.2 := hz₀.symm
    have hzspatial : IsLocalMax (z q₀.1) q₀.2 :=
      Filter.Eventually.of_forall (fun y ↦
        hzmax (q₀.1, y) ⟨hq₀Q.1, mem_univ y⟩)
    let c : Real := support q₀.1 q₀.2 ν'
    let z' : M → Real := fun y =>
      Real.exp (-KK * q₀.1) * (bundleInnerScalarization u ν₀ q₀.1 y - c)
    have hUmem : U ∈ 𝓝 q₀.2 := hUopen.mem_nhds hx₀U
    have heq_z : (z q₀.1) =ᶠ[nhds q₀.2] z' := by
      filter_upwards [hUmem] with y hy
      simp [z, z', c, bundleInnerScalarization, hflatU y hy]
    have hz'ContMDiffAt : ContMDiffAt I 𝓘(Real, Real) ∞ z' q₀.2 := by
      have hg := hsol.scalarSliceSmooth ν₀ q₀.1 hq₀regularity q₀.2 hν₀flat
      dsimp [z']
      exact contMDiffAt_const.mul (hg.sub contMDiffAt_const)
    have hzContMDiffAt : ContMDiffAt I 𝓘(Real, Real) ∞ (z q₀.1) q₀.2 :=
      hz'ContMDiffAt.congr_of_eventuallyEq heq_z
    have hf : MDifferentiableAt I 𝓘(Real, Real) (z q₀.1) q₀.2 :=
      hzContMDiffAt.mdifferentiableAt (by simp)
    have hf_near : ∀ᶠ y in nhds q₀.2, MDifferentiableAt I 𝓘(Real, Real) (z q₀.1) y := by
      filter_upwards [heq_z.eventuallyEq_nhds,
        contMDiffAt_mdifferentiableAt_nhds hz'ContMDiffAt] with y hy hz'y
      exact hz'y.congr_of_eventuallyEq hy
    have hgrad :
        MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric q₀.1) (z q₀.1) y) q₀.2 := by
      have hgrad' : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric q₀.1) z' y) q₀.2 :=
        (gradientFun_contMDiffAt (I := I) (G.metric q₀.1) hz'ContMDiffAt).mdifferentiableAt
          (by simp)
      have hgrad_eq : (fun y : M => gradientFun (I := I) (G.metric q₀.1) (z q₀.1) y) =ᶠ[nhds q₀.2]
          (fun y : M => gradientFun (I := I) (G.metric q₀.1) z' y) := by
        filter_upwards [heq_z.eventuallyEq_nhds] with y hy
        unfold gradientFun metricSharp
        congr 1
        apply LinearMap.ext
        intro v
        change (mfderiv I 𝓘(Real, Real) (z q₀.1) y) v =
          (mfderiv I 𝓘(Real, Real) z' y) v
        exact DFunLike.congr_fun hy.mfderiv_eq v
      have htotal :
          (T% fun y : M => gradientFun (I := I) (G.metric q₀.1) (z q₀.1) y) =ᶠ[nhds q₀.2]
            (T% fun y : M => gradientFun (I := I) (G.metric q₀.1) z' y) := by
        filter_upwards [hgrad_eq] with y hy
        change TotalSpace.mk' E y (gradientFun (I := I) (G.metric q₀.1) (z q₀.1) y) =
          TotalSpace.mk' E y (gradientFun (I := I) (G.metric q₀.1) z' y)
        rw [hy]
      exact hgrad'.congr_of_eventuallyEq htotal
    have hzlap : laplacianAt (I := I) G q₀.1 (z q₀.1) q₀.2 ≤ 0 :=
      laplacianAt_nonpos_at_spatial_max_of_isInteriorPoint (I := I) G q₀.1 hzspatial
        BoundarylessManifold.isInteriorPoint hf hf_near hgrad
    have hztimeMax : IsMaxOn (fun s ↦ z s q₀.2) (Set.Icc 0 q₀.1) q₀.1 := by
      intro s hs
      exact hzmax (s, q₀.2) ⟨⟨hs.1, hs.2.trans hq₀Q.1.2⟩, mem_univ q₀.2⟩
    have hz'spatial : IsLocalMax z' q₀.2 := hzspatial.congr heq_z
    have hscalarMDiff : MDifferentiableAt I (modelWithCornersSelf Real Real)
        (bundleInnerScalarization u ν₀ q₀.1) q₀.2 :=
      (hsol.scalarSliceSmooth ν₀ q₀.1 hq₀regularity q₀.2 hν₀flat).mdifferentiableAt
        (by simp)
    have hz'drift : driftTerm (I := I) G q₀.1 (X q₀.1) z' q₀.2 = 0 := by
      have hneg := driftTerm_eq_zero_at_spatial_min_of_isInteriorPoint
        (I := I) G q₀.1 (X q₀.1) hz'spatial.neg
          BoundarylessManifold.isInteriorPoint
          (hz'ContMDiffAt.mdifferentiableAt (by simp)).neg
      have hneg_eq : (fun y : M => -z' y) = (-1 : Real) • z' := by
        funext y
        simp
      rw [hneg_eq, driftTerm_const_smul (I := I) G q₀.1 (X q₀.1) (-1)
        (hz'ContMDiffAt.mdifferentiableAt (by simp))] at hneg
      linarith
    have hdriftScalar : driftTerm (I := I) G q₀.1 (X q₀.1)
        (bundleInnerScalarization u ν₀ q₀.1) q₀.2 = 0 := by
      let fsub : M → Real :=
        fun y ↦ bundleInnerScalarization u ν₀ q₀.1 y - c
      have hfsub : MDifferentiableAt I (modelWithCornersSelf Real Real) fsub q₀.2 :=
        hscalarMDiff.sub mdifferentiableAt_const
      have hscale : z' = Real.exp (-KK * q₀.1) • fsub := by
        funext y
        simp [z', fsub, smul_eq_mul]
      rw [hscale, driftTerm_const_smul (I := I) G q₀.1 (X q₀.1)
        (Real.exp (-KK * q₀.1)) hfsub] at hz'drift
      have hfsubDrift : driftTerm (I := I) G q₀.1 (X q₀.1) fsub q₀.2 =
          driftTerm (I := I) G q₀.1 (X q₀.1)
            (bundleInnerScalarization u ν₀ q₀.1) q₀.2 := by
        exact driftTerm_sub_const (I := I) G q₀.1 (X q₀.1) c hscalarMDiff
      rw [hfsubDrift] at hz'drift
      exact (mul_eq_zero.mp hz'drift).resolve_left (Real.exp_ne_zero _)
    have hscalarEq := hsol.equation ν₀ q₀.1 hq₀regularity q₀.2 hν₀flat
    rw [hdriftScalar, add_zero] at hscalarEq
    have hsupport_time_s : HasDerivAt (fun r : Real => support r q₀.2 (ν₀ q₀.2))
        (support' q₀.1 q₀.2 (ν₀ q₀.2)) q₀.1 :=
      hsupport_time ν₀ q₀.1 hq₀carrier hq₀tpos q₀.2
    have hexpDeriv : HasDerivAt (fun s : Real ↦ Real.exp (-KK * s))
        (Real.exp (-KK * q₀.1) * (-KK)) q₀.1 := by
      have hinner : HasDerivAt (fun s : Real ↦ -KK * s) (-KK) q₀.1 := by
        simpa using (hasDerivAt_id q₀.1).const_mul (-KK)
      exact ((Real.hasDerivAt_exp (-KK * q₀.1)).comp q₀.1 hinner).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    have hinnerDiff : HasDerivAt
        (fun s : Real => inner ℝ (u s q₀.2) (ν₀ q₀.2) - support s q₀.2 (ν₀ q₀.2))
        (laplacianAt (I := I) G q₀.1 (bundleInnerScalarization u ν₀ q₀.1) q₀.2 +
          source q₀.1 q₀.2 (u q₀.1 q₀.2) (ν₀ q₀.2) -
          support' q₀.1 q₀.2 (ν₀ q₀.2)) q₀.1 := by
      exact (hscalarEq.sub hsupport_time_s).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    have hzderiv : HasDerivAt (fun s ↦ z s q₀.2)
        (Real.exp (-KK * q₀.1) *
            (laplacianAt (I := I) G q₀.1 (bundleInnerScalarization u ν₀ q₀.1) q₀.2 +
              source q₀.1 q₀.2 (u q₀.1 q₀.2) (ν₀ q₀.2) -
              support' q₀.1 q₀.2 (ν₀ q₀.2)) -
          KK * Real.exp (-KK * q₀.1) *
            (inner ℝ (u q₀.1 q₀.2) (ν₀ q₀.2) - support q₀.1 q₀.2 (ν₀ q₀.2))) q₀.1 := by
      refine ((hexpDeriv.mul hinnerDiff).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      ring
    have hztime : 0 ≤
        Real.exp (-KK * q₀.1) *
            (laplacianAt (I := I) G q₀.1 (bundleInnerScalarization u ν₀ q₀.1) q₀.2 +
              source q₀.1 q₀.2 (u q₀.1 q₀.2) (ν₀ q₀.2) -
              support' q₀.1 q₀.2 (ν₀ q₀.2)) -
          KK * Real.exp (-KK * q₀.1) *
            (inner ℝ (u q₀.1 q₀.2) (ν₀ q₀.2) - support q₀.1 q₀.2 (ν₀ q₀.2)) :=
      deriv_nonneg_at_right_endpoint_of_isMaxOn_Icc hq₀tpos hztimeMax hzderiv
    have hz'f_near : ∀ᶠ y in nhds q₀.2, MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => bundleInnerScalarization u ν₀ q₀.1 y - c) y := by
      have hg := hsol.scalarSliceSmooth ν₀ q₀.1 hq₀regularity q₀.2 hν₀flat
      exact contMDiffAt_mdifferentiableAt_nhds (hg.sub contMDiffAt_const)
    have hz'grad : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric q₀.1)
        (fun y : M => bundleInnerScalarization u ν₀ q₀.1 y - c) y) q₀.2 := by
      have hg := hsol.scalarSliceSmooth ν₀ q₀.1 hq₀regularity q₀.2 hν₀flat
      exact
        (gradientFun_contMDiffAt (I := I) (G.metric q₀.1)
          (hg.sub contMDiffAt_const)).mdifferentiableAt (by simp)
    have hzlapEq : laplacianAt (I := I) G q₀.1 (z q₀.1) q₀.2 =
        Real.exp (-KK * q₀.1) *
          laplacianAt (I := I) G q₀.1 (bundleInnerScalarization u ν₀ q₀.1) q₀.2 := by
      have hcongr := laplacian_congr_of_eventuallyEq (I := I) (G.connection q₀.1) (G.metric q₀.1)
        hzContMDiffAt hz'ContMDiffAt heq_z
      have hsmul : laplacian (I := I) (G.connection q₀.1) (G.metric q₀.1) z' q₀.2 =
          Real.exp (-KK * q₀.1) * laplacian (I := I) (G.connection q₀.1) (G.metric q₀.1)
            (fun y : M => bundleInnerScalarization u ν₀ q₀.1 y - c) q₀.2 := by
        have hsm := laplacian_smul_at (I := I) (G.connection q₀.1) (G.metric q₀.1)
          (Real.exp (-KK * q₀.1)) hz'f_near hz'grad
        simpa [z', Pi.smul_def, smul_eq_mul] using hsm
      have haddc : laplacian (I := I) (G.connection q₀.1) (G.metric q₀.1)
          (fun y : M => bundleInnerScalarization u ν₀ q₀.1 y - c) q₀.2 =
          laplacianAt (I := I) G q₀.1 (bundleInnerScalarization u ν₀ q₀.1) q₀.2 := by
        have hg_near : ∀ᶠ y in nhds q₀.2, MDifferentiableAt I 𝓘(Real, Real)
            (bundleInnerScalarization u ν₀ q₀.1) y := by
          have hg := hsol.scalarSliceSmooth ν₀ q₀.1 hq₀regularity q₀.2 hν₀flat
          exact contMDiffAt_mdifferentiableAt_nhds hg
        have hgradg : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric q₀.1)
            (bundleInnerScalarization u ν₀ q₀.1) y) q₀.2 := by
          have hg := hsol.scalarSliceSmooth ν₀ q₀.1 hq₀regularity q₀.2 hν₀flat
          exact (gradientFun_contMDiffAt (I := I) (G.metric q₀.1) hg).mdifferentiableAt (by simp)
        have hadd := laplacian_add_const (I := I) (G.connection q₀.1) (G.metric q₀.1) (-c)
          hg_near hgradg
        simpa [laplacianAt, sub_eq_add_neg, add_comm] using hadd
      calc
        laplacianAt (I := I) G q₀.1 (z q₀.1) q₀.2
            = laplacian (I := I) (G.connection q₀.1) (G.metric q₀.1) (z q₀.1) q₀.2 := by rfl
        _ = laplacian (I := I) (G.connection q₀.1) (G.metric q₀.1) z' q₀.2 := hcongr
        _ = Real.exp (-KK * q₀.1) * laplacian (I := I) (G.connection q₀.1) (G.metric q₀.1)
              (fun y : M => bundleInnerScalarization u ν₀ q₀.1 y - c) q₀.2 := hsmul
        _ = Real.exp (-KK * q₀.1) *
              laplacianAt (I := I) G q₀.1 (bundleInnerScalarization u ν₀ q₀.1) q₀.2 := by
                rw [haddc]
    have hparabolicNonneg : 0 ≤
        Real.exp (-KK * q₀.1) *
          (source q₀.1 q₀.2 (u q₀.1 q₀.2) ν' - support' q₀.1 q₀.2 ν' - KK * ‖ν'‖ ^ 2) := by
      rw [hzlapEq] at hzlap
      rw [hν₀at, hmain] at hztime
      have hL' : laplacianAt (I := I) G q₀.1 (bundleInnerScalarization u ν₀ q₀.1) q₀.2 ≤ 0 := by
        have hpos : 0 < Real.exp (-KK * q₀.1) := Real.exp_pos _
        nlinarith
      nlinarith [hL', hztime, Real.exp_pos (-KK * q₀.1)]
    have hsupp_eq' : support q₀.1 q₀.2 (ν₀ q₀.2) = inner ℝ (ν₀ q₀.2) p := by
      rw [hν₀at]
      exact hsupp_eq
    have hreactionp : source q₀.1 q₀.2 p (ν₀ q₀.2) ≤ support' q₀.1 q₀.2 (ν₀ q₀.2) :=
      htangent q₀.1 hq₀carrier hq₀tpos q₀.2 p hpC (ν₀ q₀.2) (hν₀N q₀.2) hsupp_eq'
    have hRge : 0 ≤ R := by
      have hb := hbound 0 ⟨le_rfl, le_of_lt hT⟩ q₀.2
      exact le_trans (norm_nonneg _) hb
    have hR₀ge : 0 ≤ R₀ :=
      (Metric.infDist_nonneg : 0 ≤ Metric.infDist (0 : V q₀.2) (C q₀.1 q₀.2)).trans
        (hCdist_bound q₀.1 hq₀carrier q₀.2)
    have hu_ball : u q₀.1 q₀.2 ∈ Metric.closedBall (0 : V q₀.2) (2 * R + R₀) := by
      have hb : ‖u q₀.1 q₀.2‖ ≤ 2 * R + R₀ := by
        have hb0 := hbound q₀.1 hq₀carrier q₀.2
        nlinarith
      rw [Metric.mem_closedBall]
      simpa [dist_eq_norm, sub_zero] using hb
    have hp_ball : p ∈ Metric.closedBall (0 : V q₀.2) (2 * R + R₀) := by
      have hdist : ‖p‖ ≤ ‖u q₀.1 q₀.2‖ + ‖u q₀.1 q₀.2 - p‖ :=
        norm_le_norm_add_norm_sub (u q₀.1 q₀.2) p
      have hinf : Metric.infDist (u q₀.1 q₀.2) (C q₀.1 q₀.2) ≤ R₀ + ‖u q₀.1 q₀.2‖ := by
        have h := Metric.infDist_le_infDist_add_dist
          (x := u q₀.1 q₀.2) (y := (0 : V q₀.2)) (s := C q₀.1 q₀.2)
        calc
          Metric.infDist (u q₀.1 q₀.2) (C q₀.1 q₀.2) ≤
              Metric.infDist (0 : V q₀.2) (C q₀.1 q₀.2) + ‖u q₀.1 q₀.2‖ := by
            simpa only [dist_zero_right] using h
          _ ≤ R₀ + ‖u q₀.1 q₀.2‖ :=
            add_le_add (hCdist_bound q₀.1 hq₀carrier q₀.2) le_rfl
      have hdistp : ‖u q₀.1 q₀.2 - p‖ = Metric.infDist (u q₀.1 q₀.2) (C q₀.1 q₀.2) := by
        simpa [ν'] using hdist₀.symm
      have hb : ‖p‖ ≤ 2 * R + R₀ := by
        have hb0 := hbound q₀.1 hq₀carrier q₀.2
        nlinarith
      rw [Metric.mem_closedBall]
      simpa [dist_eq_norm, sub_zero] using hb
    have hLip := (hL q₀.1 hq₀regularity q₀.2 (ν₀ q₀.2)).norm_sub_le hu_ball hp_ball
    have hinnerLip : source q₀.1 q₀.2 (u q₀.1 q₀.2) (ν₀ q₀.2) -
        source q₀.1 q₀.2 p (ν₀ q₀.2) ≤ (L : Real) * ‖ν'‖ ^ 2 := by
      have hle' : source q₀.1 q₀.2 (u q₀.1 q₀.2) (ν₀ q₀.2) -
          source q₀.1 q₀.2 p (ν₀ q₀.2) ≤ (L : Real) * ‖ν'‖ * ‖u q₀.1 q₀.2 - p‖ := by
        have habs : |source q₀.1 q₀.2 (u q₀.1 q₀.2) (ν₀ q₀.2) -
            source q₀.1 q₀.2 p (ν₀ q₀.2)| ≤ (L : Real) * ‖ν'‖ * ‖u q₀.1 q₀.2 - p‖ := by
          simpa [hν₀at, mul_assoc, mul_left_comm, mul_comm] using hLip
        exact (abs_le.mp habs).2
      calc
        source q₀.1 q₀.2 (u q₀.1 q₀.2) (ν₀ q₀.2) - source q₀.1 q₀.2 p (ν₀ q₀.2)
            ≤ (L : Real) * ‖ν'‖ * ‖u q₀.1 q₀.2 - p‖ := hle'
        _ = (L : Real) * ‖ν'‖ ^ 2 := by
              rw [show u q₀.1 q₀.2 - p = ν' from rfl]
              ring
    have hreaction : source q₀.1 q₀.2 (u q₀.1 q₀.2) ν' - support' q₀.1 q₀.2 ν' ≤
        (L : Real) * ‖ν'‖ ^ 2 := by
      rw [hν₀at] at hinnerLip hreactionp
      linarith
    have hstrict :
        Real.exp (-KK * q₀.1) *
          (source q₀.1 q₀.2 (u q₀.1 q₀.2) ν' - support' q₀.1 q₀.2 ν' -
            KK * ‖ν'‖ ^ 2) < 0 := by
      apply mul_neg_of_pos_of_neg (Real.exp_pos _)
      dsimp [KK]
      nlinarith [sq_pos_of_pos hνpos]
    linarith
  intro t ht x
  rcases eq_or_lt_of_le ht.2 with htEq | htlt
  · by_cases hTzero : T = 0
    · have htzero : t = 0 := by rw [htEq, hTzero]
      simpa [htzero] using hinit x
    · have hTpos : 0 < T := hT
      rw [htEq]
      have hmemC : u T x ∈ C T x := by
        rw [hsupp T x (u T x)]
        intro ν hν
        rcases hflat.exists_flat T ⟨hT.le, le_rfl⟩ x ν hν with
          ⟨ν₀, hν₀flat, hν₀at, hν₀N, _hν₀norm, _U, _hUopen, _hx₀U, _hflatU⟩
        have hfilterT : 𝓝[Set.Iio T] T ≤ 𝓝[Set.Icc 0 T] T := by
          have hmem : Set.Icc 0 T ∈ 𝓝[Set.Iio T] T := by
            rw [mem_nhdsWithin]
            refine ⟨Set.Ioi (T / 2), isOpen_Ioi, (by linarith : T / 2 < T), ?_⟩
            rintro s ⟨hsgt, hslt⟩
            have hsgt' : T / 2 < s := hsgt
            have hslt' : s < T := hslt
            have hT2 : (0 : Real) < T / 2 := by positivity
            exact ⟨le_of_lt (lt_trans hT2 hsgt'), le_of_lt hslt'⟩
          have heq : 𝓝[Set.Iio T] T = 𝓝[Set.Iio T ∩ Set.Icc 0 T] T := by
            exact (nhdsWithin_inter_of_mem' hmem).symm
          rw [heq]
          exact nhdsWithin_mono T (by intro s hs; exact hs.2)
        have h1 : Filter.Tendsto (fun s : Real => support s x (ν₀ x)) (𝓝[<] T)
            (𝓝 (support T x (ν₀ x))) := by
          have hwithin : Filter.Tendsto (fun s : Real => support s x (ν₀ x))
              (𝓝[Set.Icc 0 T] T) (𝓝 (support T x (ν₀ x))) :=
            (hsupport_cont ν₀ x).continuousWithinAt
              (show T ∈ Set.Icc 0 T from ⟨le_of_lt hTpos, le_rfl⟩)
          exact hwithin.mono_left hfilterT
        have h2 : Filter.Tendsto (fun s : Real => inner ℝ (u s x) (ν₀ x))
            (𝓝[<] T) (𝓝 (inner ℝ (u T x) (ν₀ x))) := by
          have hcont : ContinuousWithinAt (fun s : Real => bundleInnerScalarization u ν₀ s x)
              (Set.Icc 0 T) T :=
            hsol.scalarTimeContinuousWithinAt ν₀ T ⟨le_of_lt hTpos, le_rfl⟩ x hν₀flat
          have hcont' : Tendsto (fun s : Real => bundleInnerScalarization u ν₀ s x)
              (𝓝[Set.Icc 0 T] T) (𝓝 (bundleInnerScalarization u ν₀ T x)) :=
            hcont.tendsto
          have hfilter' : Filter.Tendsto (fun s : Real => bundleInnerScalarization u ν₀ s x)
              (𝓝[<] T) (𝓝 (bundleInnerScalarization u ν₀ T x)) :=
            hcont'.mono_left hfilterT
          simpa [bundleInnerScalarization, real_inner_comm] using hfilter'
        have htend' : Filter.Tendsto
            (fun s : Real => inner ℝ (u s x) (ν₀ x) - support s x (ν₀ x))
            (𝓝[<] T) (𝓝 (inner ℝ (u T x) (ν₀ x) - support T x (ν₀ x))) :=
          h2.sub h1
        have hevent' : ∀ᶠ s in 𝓝[<] T, inner ℝ (u s x) (ν₀ x) - support s x (ν₀ x) ≤ 0 := by
          have hpos : Set.Ioi (0 : Real) ∈ 𝓝 T := Ioi_mem_nhds hTpos
          have hpos' : Set.Ioi (0 : Real) ∈ 𝓝[<] T := nhdsWithin_le_nhds hpos
          filter_upwards [hpos', self_mem_nhdsWithin] with s hs hslt
          have huC : u s x ∈ C s x := hIco s ⟨le_of_lt hs, hslt⟩ x
          have hle := (hsupp s x (u s x)).mp huC (ν₀ x) (hν₀N x)
          have hle' : inner ℝ (u s x) (ν₀ x) ≤ support s x (ν₀ x) := by
            simpa [real_inner_comm] using hle
          linarith
        have hnonpos : inner ℝ (u T x) (ν₀ x) - support T x (ν₀ x) ≤ 0 :=
          le_of_tendsto htend' hevent'
        have hle' : inner ℝ (u T x) (ν₀ x) ≤ support T x (ν₀ x) := by linarith
        simpa [hν₀at, real_inner_comm] using hle'
      exact hmemC
  · exact hIco t ⟨ht.1, htlt⟩ x

omit [CompleteSpace E] F [NormedAddCommGroup F] [InnerProductSpace Real F]
  [CompleteSpace F] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] in
theorem bundle_closed_convex_time_dependent_heat_reaction_mem_of_support_tangent
    [I.Boundaryless] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (Flat : Real → (x : M) → ((x : M) → V x) → Prop)
    (C : Real → (x : M) → Set (V x)) (N : (x : M) → Set (V x))
    (support support' : Real → (x : M) → V x → Real)
    (hCclosed : ∀ t x, IsClosed (C t x))
    (hCconvex : ∀ t x, Convex ℝ (C t x))
    (hCne : ∀ t x, (C t x).Nonempty)
    (hsupp : ∀ t x p, p ∈ C t x ↔ ∀ ν : V x, ν ∈ N x → inner ℝ ν p ≤ support t x ν)
    (hsupport_sup : ∀ t x ν, ν ∈ N x →
      support t x ν = sSup {r : ℝ | ∃ q : V x, q ∈ C t x ∧ r = inner ℝ q ν})
    (hNnormal : ∀ t x, ∀ p : V x, p ∈ C t x → ∀ ν : V x,
      (∀ q : V x, q ∈ C t x → inner ℝ ν (q - p) ≤ 0) → ν ∈ N x)
    (source : Real → (x : M) → V x → V x → Real)
    (u : Real → (x : M) → V x)
    (hsol : IsBundleHeatReactionOn Flat (RealTimeInterval.closed 0 T hT.le) G source u)
    (R : ℝ)
    (hbound : ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M, ‖u t x‖ ≤ R)
    (R₀ : ℝ)
    (hCdist_bound : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      Metric.infDist (0 : V x) (C t x) ≤ R₀)
    (L : NNReal)
    (hL : ∀ t : Real, t ∈ Set.Ioo 0 T → ∀ x : M, ∀ ν : V x,
      LipschitzOnWith (L * ‖ν‖₊) (fun p : V x => source t x p ν) (Metric.closedBall 0 (2 * R + R₀)))
    (hCdist_cont : ContinuousOn
      (fun q : Real × M => Metric.infDist (u q.1 q.2) (C q.1 q.2))
      (Set.Icc 0 T ×ˢ (Set.univ : Set M)))
    (hflat : HasFlatSupportSectionsOn (I := I) (Set.Icc 0 T) Flat N support)
    (hsupport_cont : ∀ ν : (x : M) → V x, ∀ x : M,
      ContinuousOn (fun t : Real => support t x (ν x)) (Set.Icc 0 T))
    (hsupport_time : ∀ ν : (x : M) → V x, ∀ t : Real, t ∈ Set.Icc 0 T → 0 < t → ∀ x : M,
      HasDerivAt (fun s : Real => support s x (ν x)) (support' t x (ν x)) t)
    (htangent : ∀ t : Real, t ∈ Set.Icc 0 T → 0 < t → ∀ x : M, ∀ p : V x,
      p ∈ C t x → ∀ ν : V x, ν ∈ N x → support t x ν = inner ℝ ν p →
        source t x p ν ≤ support' t x ν)
    (hinit : ∀ x : M, u 0 x ∈ C 0 x) :
    ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M, u t x ∈ C t x := by
  have hsol' : IsBundleHeatReactionWithDriftOn Flat (RealTimeInterval.closed 0 T hT.le)
      G (fun _ _ => 0) source u := by
    refine ⟨hsol.scalarTimeContinuousWithinAt, ?_, ?_⟩
    · intro ν t ht x hflat
      exact hsol.scalarSliceSmooth ν t ⟨ht.1.le, ht.2.le⟩ x hflat
    · intro ν t ht x hflat
      simpa only [driftTerm_zero_drift, add_zero] using hsol.equation ν t ht x hflat
  exact bundle_closed_convex_time_dependent_heat_reaction_with_drift_mem_of_support_tangent
    G (fun _ _ => 0) hT Flat C N support support' hCclosed hCconvex hCne hsupp
    hsupport_sup hNnormal source u hsol' R hbound R₀ hCdist_bound L hL
    hCdist_cont hflat hsupport_cont hsupport_time htangent hinit

omit [CompleteSpace E] F [NormedAddCommGroup F] [InnerProductSpace Real F]
  [CompleteSpace F] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] in
theorem bundle_closed_convex_heat_reaction_with_drift_mem_of_support_tangent
    [I.Boundaryless] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (X : Real → (x : M) → TangentSpace I x)
    {T : Real} (hT : 0 < T)
    (Flat : Real → (x : M) → ((x : M) → V x) → Prop)
    (C : (x : M) → Set (V x)) (N : (x : M) → Set (V x))
    (support : (x : M) → V x → Real)
    (hCclosed : ∀ x, IsClosed (C x))
    (hCconvex : ∀ x, Convex ℝ (C x))
    (hsupp : ∀ x p, p ∈ C x ↔ ∀ ν : V x, ν ∈ N x → inner ℝ ν p ≤ support x ν)
    (hsupport_sup : ∀ x ν, ν ∈ N x →
      support x ν = sSup {r : ℝ | ∃ q : V x, q ∈ C x ∧ r = inner ℝ q ν})
    (hNnormal : ∀ x, ∀ p : V x, p ∈ C x → ∀ ν : V x,
      (∀ q : V x, q ∈ C x → inner ℝ ν (q - p) ≤ 0) → ν ∈ N x)
    (source : Real → (x : M) → V x → V x → Real)
    (u : Real → (x : M) → V x)
    (hsol : IsBundleHeatReactionWithDriftOn Flat (RealTimeInterval.closed 0 T hT.le) G X source u)
    (R : ℝ)
    (hbound : ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M, ‖u t x‖ ≤ R)
    (L : NNReal)
    (hL : ∀ t : Real, t ∈ Set.Ioo 0 T → ∀ x : M, ∀ ν : V x,
      LipschitzOnWith (L * ‖ν‖₊) (fun p : V x => source t x p ν) (Metric.closedBall 0 (3 * R)))
    (hCdist_cont : ContinuousOn
      (fun q : Real × M => Metric.infDist (u q.1 q.2) (C q.2))
      (Set.Icc 0 T ×ˢ (Set.univ : Set M)))
    (hflat : HasFlatSupportSectionsOn (I := I) (Set.Icc 0 T) Flat N (fun _ => support))
    (htangent : ∀ t : Real, t ∈ Set.Icc 0 T → 0 < t → ∀ x : M, ∀ p : V x,
      p ∈ C x → ∀ ν : V x, ν ∈ N x → support x ν = inner ℝ ν p →
        source t x p ν ≤ 0)
    (hinit : ∀ x : M, u 0 x ∈ C x) :
    ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M, u t x ∈ C x := by
  have hCdist_bound : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      Metric.infDist (0 : V x) (C x) ≤ R := by
    intro t ht x
    have hz : Metric.infDist (0 : V x) (C x) ≤ ‖u 0 x‖ := by
      simpa only [dist_zero_left] using
        (Metric.infDist_le_dist_of_mem (x := (0 : V x)) (hinit x))
    exact hz.trans (hbound 0 ⟨le_rfl, hT.le⟩ x)
  exact bundle_closed_convex_time_dependent_heat_reaction_with_drift_mem_of_support_tangent
    G X hT Flat (fun _ => C) N (fun _ => support) (fun _ _ _ => 0)
    (fun _ => hCclosed) (fun _ => hCconvex) (fun _ x => ⟨u 0 x, hinit x⟩)
    (fun _ => hsupp) (fun _ => hsupport_sup) (fun _ => hNnormal)
    source u hsol R hbound R hCdist_bound L
    (fun t ht x ν => by
      simpa only [show 2 * R + R = 3 * R by ring] using hL t ht x ν)
    hCdist_cont hflat (fun _ _ => continuousOn_const)
    (fun ν t _ _ x => hasDerivAt_const t (support x (ν x))) htangent hinit

omit [CompleteSpace E] F [NormedAddCommGroup F] [InnerProductSpace Real F]
  [CompleteSpace F] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] in
theorem bundle_closed_convex_heat_reaction_mem_of_support_tangent
    [I.Boundaryless] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {T : Real} (hT : 0 < T)
    (Flat : Real → (x : M) → ((x : M) → V x) → Prop)
    (C : (x : M) → Set (V x)) (N : (x : M) → Set (V x))
    (support : (x : M) → V x → Real)
    (hCclosed : ∀ x, IsClosed (C x))
    (hCconvex : ∀ x, Convex ℝ (C x))
    (hsupp : ∀ x p, p ∈ C x ↔ ∀ ν : V x, ν ∈ N x → inner ℝ ν p ≤ support x ν)
    (hsupport_sup : ∀ x ν, ν ∈ N x →
      support x ν = sSup {r : ℝ | ∃ q : V x, q ∈ C x ∧ r = inner ℝ q ν})
    (hNnormal : ∀ x, ∀ p : V x, p ∈ C x → ∀ ν : V x,
      (∀ q : V x, q ∈ C x → inner ℝ ν (q - p) ≤ 0) → ν ∈ N x)
    (source : Real → (x : M) → V x → V x → Real)
    (u : Real → (x : M) → V x)
    (hsol : IsBundleHeatReactionOn Flat (RealTimeInterval.closed 0 T hT.le) G source u)
    (R : ℝ)
    (hbound : ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M, ‖u t x‖ ≤ R)
    (L : NNReal)
    (hL : ∀ t : Real, t ∈ Set.Ioo 0 T → ∀ x : M, ∀ ν : V x,
      LipschitzOnWith (L * ‖ν‖₊) (fun p : V x => source t x p ν) (Metric.closedBall 0 (3 * R)))
    (hCdist_cont : ContinuousOn
      (fun q : Real × M => Metric.infDist (u q.1 q.2) (C q.2))
      (Set.Icc 0 T ×ˢ (Set.univ : Set M)))
    (hflat : HasFlatSupportSectionsOn (I := I) (Set.Icc 0 T) Flat N (fun _ => support))
    (htangent : ∀ t : Real, t ∈ Set.Icc 0 T → 0 < t → ∀ x : M, ∀ p : V x,
      p ∈ C x → ∀ ν : V x, ν ∈ N x → support x ν = inner ℝ ν p →
        source t x p ν ≤ 0)
    (hinit : ∀ x : M, u 0 x ∈ C x) :
    ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M, u t x ∈ C x := by
  have hCdist_bound : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      Metric.infDist (0 : V x) (C x) ≤ R := by
    intro t ht x
    have hz : Metric.infDist (0 : V x) (C x) ≤ ‖u 0 x‖ := by
      simpa only [dist_zero_left] using
        (Metric.infDist_le_dist_of_mem (x := (0 : V x)) (hinit x))
    exact hz.trans (hbound 0 ⟨le_rfl, hT.le⟩ x)
  exact bundle_closed_convex_time_dependent_heat_reaction_mem_of_support_tangent
    G hT Flat (fun _ => C) N (fun _ => support) (fun _ _ _ => 0)
    (fun _ => hCclosed) (fun _ => hCconvex) (fun _ x => ⟨u 0 x, hinit x⟩)
    (fun _ => hsupp) (fun _ => hsupport_sup) (fun _ => hNnormal)
    source u hsol R hbound R hCdist_bound L
    (fun t ht x ν => by
      simpa only [show 2 * R + R = 3 * R by ring] using hL t ht x ν)
    hCdist_cont hflat (fun _ _ => continuousOn_const)
    (fun ν t _ _ x => hasDerivAt_const t (support x (ν x))) htangent hinit

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Convex/Bundle.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/DimensionThree/CurvatureOperatorBounds.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open Tensor0SBundle
open scoped Manifold ContDiff BigOperators

private theorem matrix_quad_abs_le_of_component_bound
    {n : Type*} [Fintype n] (A : Matrix n n Real) {R : Real} (hR : 0 ≤ R)
    (hA : ∀ i j, |A i j| ≤ R) (c : n → Real) :
    |∑ i, ∑ j, c i * c j * A i j| ≤
      (Fintype.card n : Real) * R * ∑ i, c i ^ 2 := by
  calc
    |∑ i, ∑ j, c i * c j * A i j|
        ≤ ∑ i, ∑ j, |c i * c j * A i j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |c i| * |c j| * R := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hA i j)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = R * (∑ i, |c i|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ R * ((Fintype.card n : Real) * ∑ i, c i ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hR
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
            (fun i => |c i|) (fun _ => (1 : Real))
          simpa only [mul_one, one_pow, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, sq_abs, mul_comm] using hcs
    _ = (Fintype.card n : Real) * R * ∑ i, c i ^ 2 := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem curvatureOperatorLowerBoundAt_iff_le_leastCurvatureOperatorEigenvalueAt
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) (K : Real) :
    curvatureOperatorLowerBoundAt (I := I) g x A K ↔
      -K ≤ leastCurvatureOperatorEigenvalueAt (I := I) g x A := by
  rw [curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le basis horth]
  constructor <;> intro h <;> linarith

theorem curvatureOperatorLowerBoundAt_sqrt_normSq0S
    [FiniteDimensional Real E]
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    curvatureOperatorLowerBoundAt (I := I) g x A
      (3 * Real.sqrt (normSq0S (I := I) g x 4 A.1)) := by
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) g x hdim
  have hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Fin 3)) :=
    metricInverseInBasis_of_orthonormal (I := I) g basis horth
  have hcomp : ∀ i j, |curvatureOperatorMatrixAt (I := I) x basis A i j| ≤
      Real.sqrt (normSq0S (I := I) g x 4 A.1) := by
    intro i j
    have h := abs_component0S_le_sqrt_normSq0S (I := I) g basis hinv A.1
      (slots4 (bivectorIndex3 i).1 (bivectorIndex3 i).2
        (bivectorIndex3 j).2 (bivectorIndex3 j).1)
    change |rm04CompAt (I := I) basis A.1
      (bivectorIndex3 i).1 (bivectorIndex3 i).2
      (bivectorIndex3 j).2 (bivectorIndex3 j).1| ≤ _ at h
    simpa only [rm04CompAt_apply, curvatureOperatorMatrixAt, tensor04StandardAt_apply] using h
  intro n c v w
  rw [algebraicCurvatureOperatorQuadraticEval_eq_bivectorQuad (I := I) x basis A c v w,
    algebraicCurvatureIdentityQuadraticEval_eq_bivectorNormSq (I := I) g x c v w basis horth]
  let b : Fin 3 → Real := fun i => ∑ k : Fin n, c k *
    (basis.repr (v k) (bivectorIndex3 i).1 * basis.repr (w k) (bivectorIndex3 i).2 -
      basis.repr (v k) (bivectorIndex3 i).2 * basis.repr (w k) (bivectorIndex3 i).1)
  have hbound := matrix_quad_abs_le_of_component_bound
    (curvatureOperatorMatrixAt (I := I) x basis A) (Real.sqrt_nonneg _) hcomp b
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hbound
  have hlower := (abs_le.mp hbound).1
  change 0 ≤ (∑ i, ∑ j, b i * b j * curvatureOperatorMatrixAt (I := I) x basis A i j) +
    3 * Real.sqrt (normSq0S (I := I) g x 4 A.1) * ∑ i, b i ^ 2
  linarith

theorem exists_curvatureOperatorLowerBoundAt_metricRm04
    [FiniteDimensional Real E] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank Real E = 3) :
    ∃ K : Real, 0 < K ∧ ∀ x : M,
      curvatureOperatorLowerBoundAt (I := I) g x
        ⟨metricRm04 (I := I) g x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩ K := by
  obtain ⟨K, _, hK⟩ := exists_rm04_bound (I := I) g
  refine ⟨3 * Real.sqrt K + 1, by positivity, fun x => ?_⟩
  have hdimx : Module.finrank Real (TangentSpace I x) = 3 := hdim
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) g x hdimx
  rw [curvatureOperatorLowerBoundAt_iff_le_leastCurvatureOperatorEigenvalueAt
    (I := I) g x basis horth]
  have h := curvatureOperatorLowerBoundAt_sqrt_normSq0S (I := I) g x hdimx
    ⟨metricRm04 (I := I) g x,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩
  rw [curvatureOperatorLowerBoundAt_iff_le_leastCurvatureOperatorEigenvalueAt
    (I := I) g x basis horth] at h
  have hsqrt := Real.sqrt_le_sqrt (hK x)
  dsimp only at h
  linarith

end DifferentialGeometry.Geometry.Curvature.DimensionThree
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DimensionThree/CurvatureOperatorBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelTransport/Radial/Basic.lean ======
section



noncomputable section

open Set Function Filter Metric Bundle Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator

section RadialCurve

omit [NeZero (Module.finrank ℝ E)] in
theorem radialCurve_contMDiffOn_two (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 2
      (fun s : ℝ => (expMap (I := I) g p (s • v) : M))
      {s : ℝ | ‖s • (v : E)‖ < expMapC2Radius (I := I) g p} := by
  rw [ContMDiffOn]
  intro t₀ ht₀
  exact (radialCurve_contMDiffAt2 (I := I) g p (v : E) t₀ ht₀).contMDiffWithinAt

omit [NeZero (Module.finrank ℝ E)] in
theorem radialCurve_contMDiffOn_two_Icc (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) (hv : ‖(v : E)‖ < expMapC2Radius (I := I) g p) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 2
      (fun s : ℝ => (expMap (I := I) g p (s • v) : M)) (Set.Icc (0 : ℝ) 1) := by
  refine (radialCurve_contMDiffOn_two (I := I) g p v).mono ?_
  intro s hs
  have hs_norm : ‖s • (v : E)‖ ≤ ‖(v : E)‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
    exact (mul_le_mul_of_nonneg_right habs (norm_nonneg (v : E))).trans_eq (one_mul _)
  exact lt_of_le_of_lt hs_norm hv

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
theorem radialCurve_zero (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    expMap (I := I) g p ((0 : ℝ) • v) = p := by
  simpa using expMap_zero (I := I) g p

omit [NeZero (Module.finrank ℝ E)] in
theorem radialCurve_velocity (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => (expMap (I := I) g p (s • v) : M)) 0 (1 : ℝ) = v := by
  change mfderiv 𝓘(ℝ, ℝ) I
      (fun u : ℝ => expMap (I := I) g p
        (show TangentSpace I p from u • (v : E))) 0 (1 : ℝ) =
    (show TangentSpace I p from (v : E))
  exact radialCurve_launch_velocity (I := I) g p (v : E)

omit [NeZero (Module.finrank ℝ E)] in
theorem radial_curve_hasGeodesicEquationAt (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) (hv : ‖(v : E)‖ < expMapC2Radius (I := I) g p)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasGeodesicEquationAt (I := I) g (fun s : ℝ => (expMap (I := I) g p (s • v) : M)) t := by
  change HasGeodesicEquationAt (I := I) g
    (fun u : ℝ => expMap (I := I) g p
      (show TangentSpace I p from u • (v : E))) t
  exact radial_geo_at (I := I) g p (v : E) hv t ht

def radialRadius (g : SmoothRiemannianMetric I M) (p : M) : ℝ :=
  expMapC2Radius (I := I) g p / 2

omit [NeZero (Module.finrank ℝ E)] in
lemma radialRadius_pos (g : SmoothRiemannianMetric I M) (p : M) :
    0 < radialRadius (I := I) g p := by
  rw [radialRadius]
  exact div_pos (expMapC2Radius_pos (I := I) g p) (by norm_num)

omit [NeZero (Module.finrank ℝ E)] in
lemma norm_smul_lt_expMapC2Radius_of_lt_radialRadius (g : SmoothRiemannianMetric I M)
    (p : M) {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 2) :
    ‖s • (v : E)‖ < expMapC2Radius (I := I) g p := by
  have hnorm : ‖s • (v : E)‖ ≤ 2 * ‖(v : E)‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |s| ≤ 2 := by
      rw [abs_le]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact mul_le_mul_of_nonneg_right habs (norm_nonneg (v : E))
  have hlt : 2 * ‖(v : E)‖ < expMapC2Radius (I := I) g p := by
    rw [radialRadius] at hv
    linarith
  exact lt_of_le_of_lt hnorm hlt

omit [NeZero (Module.finrank ℝ E)] in
lemma radialCurve_mem_chartAt_source_of_lt_radialRadius (g : SmoothRiemannianMetric I M)
    (p : M) {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 2) :
    expMap (I := I) g p (s • v) ∈ (chartAt H p).source := by
  have hsv : ‖s • (v : E)‖ < expMapC2Radius (I := I) g p :=
    norm_smul_lt_expMapC2Radius_of_lt_radialRadius (I := I) g p hv hs
  have hsrcE : s • (v : E) ∈ (expMapDiffeo (I := I) g p).source :=
    mem_expMapDiffeo_source_of_norm_lt_radius (I := I) g p hsv
  have hmap : expMapDiffeo (I := I) g p (s • (v : E)) ∈ (expMapDiffeo (I := I) g p).target :=
    (expMapDiffeo (I := I) g p).map_source hsrcE
  have hmem : expMap (I := I) g p (s • v) ∈ (expMapDiffeo (I := I) g p).target := by
    rwa [expMapDiffeo_apply_eq (I := I) g p hsrcE] at hmap
  exact exp_target_sub_chart (I := I) g p hmem

omit [NeZero (Module.finrank ℝ E)] in
lemma radialCurve_mem_chartAt_source_of_norm_lt (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} {s : ℝ}
    (hs : ‖s • (v : E)‖ < expMapC2Radius (I := I) g p) :
    expMap (I := I) g p (s • v) ∈ (chartAt H p).source := by
  have hsrcE : s • (v : E) ∈ (expMapDiffeo (I := I) g p).source :=
    mem_expMapDiffeo_source_of_norm_lt_radius (I := I) g p hs
  have hmap : expMapDiffeo (I := I) g p (s • (v : E)) ∈ (expMapDiffeo (I := I) g p).target :=
    (expMapDiffeo (I := I) g p).map_source hsrcE
  have hmem : expMap (I := I) g p (s • v) ∈ (expMapDiffeo (I := I) g p).target := by
    rwa [expMapDiffeo_apply_eq (I := I) g p hsrcE] at hmap
  exact exp_target_sub_chart (I := I) g p hmem

omit [NeZero (Module.finrank ℝ E)] in
lemma radialCurve_chartCurve_contDiffOn (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} :
    ContDiffOn ℝ 2 (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • v)))
      {s : ℝ | ‖s • (v : E)‖ < expMapC2Radius (I := I) g p} := by
  have h_comp_mdiff : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2
      ((extChartAt I p) ∘ (fun s : ℝ => expMap (I := I) g p (s • v)))
      {s : ℝ | ‖s • (v : E)‖ < expMapC2Radius (I := I) g p} := by
    have hφ : ContMDiffOn I 𝓘(ℝ, E) 2 (extChartAt I p) (chartAt H p).source :=
      (contMDiffOn_extChartAt (I := I) (n := ∞) (x := p)).of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
    have hmaps : MapsTo (fun s : ℝ => expMap (I := I) g p (s • v))
        {s : ℝ | ‖s • (v : E)‖ < expMapC2Radius (I := I) g p} (chartAt H p).source :=
      fun s hs => radialCurve_mem_chartAt_source_of_norm_lt (I := I) g p hs
    exact hφ.comp (radialCurve_contMDiffOn_two (I := I) g p v) hmaps
  have hfun : (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • v))) =
      ((extChartAt I p) ∘ (fun s : ℝ => expMap (I := I) g p (s • v))) := rfl
  rw [hfun]
  exact contMDiffOn_iff_contDiffOn.mp h_comp_mdiff

end RadialCurve

section ParallelTransportOnCurve

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem parallel_chart_overlap_consistency_contMDiffOn [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M) (γ : ℝ → M)
    {s : Set ℝ} (hs_open : IsOpen s)
    (hγ : ContinuousOn γ s)
    (uPrimeα Yα : ℝ → E)
    (hαβ : ∀ t ∈ s, γ t ∈ (chartAt H α).source ∩ (chartAt H β).source)
    (hpar : IsParallelChart (I := I) g α γ uPrimeα Yα s) :
    IsParallelChart (I := I) g β γ
      (fun t => Geodesic.chartTransitionAt (I := I) α β
                  (chartCurve (I := I) α γ t) (uPrimeα t))
      (fun t => Geodesic.chartTransitionAt (I := I) α β
                  (chartCurve (I := I) α γ t) (Yα t))
      s := by
  classical
  set uPrimeβ : ℝ → E := fun t =>
    chartTransitionAt (I := I) α β (chartCurve (I := I) α γ t) (uPrimeα t) with huPrimeβ
  set Yβ : ℝ → E := fun t =>
    chartTransitionAt (I := I) α β (chartCurve (I := I) α γ t) (Yα t) with hYβ
  refine ⟨?_, ?_⟩
  · intro t ht
    set U : Set ℝ := γ ⁻¹' ((chartAt H α).source ∩ (chartAt H β).source) with hU_def
    have hU_open : IsOpen (s ∩ U) :=
      hγ.isOpen_inter_preimage hs_open
        ((chartAt H α).open_source.inter (chartAt H β).open_source)
    have htU : t ∈ s ∩ U := ⟨ht, hαβ t ht⟩
    have hU_nhds : s ∩ U ∈ 𝓝 t := hU_open.mem_nhds htU
    have hcurve_eq : (chartCurve (I := I) β γ) =ᶠ[𝓝 t]
        (fun s => chartTransitionMap (I := I) α β (chartCurve (I := I) α γ s)) := by
      filter_upwards [hU_nhds] with σ hσ
      rw [hU_def] at hσ
      obtain ⟨hσα, _hσβ⟩ := hσ.2
      rw [chartCurve_def, chartCurve_def]
      exact (chartTransitionMap_apply_extChartAt (I := I) α β hσα).symm
    have huα : HasDerivAt (chartCurve (I := I) α γ) (uPrimeα t) t :=
      IsParallelChart.chartCurve_hasDerivAt hpar ht
    have hsrc_t : chartCurve (I := I) α γ t ∈ chartTransitionSource (I := I) α β :=
      extChartAt_mem_chartTransitionSource (I := I) α β (hαβ t ht).1 (hαβ t ht).2
    have hTdiff : DifferentiableAt ℝ (chartTransitionMap (I := I) α β)
        (chartCurve (I := I) α γ t) :=
      chartTransitionMap_differentiableAt (I := I) α β hsrc_t
    have hcomp : HasDerivAt
        (fun s => chartTransitionMap (I := I) α β (chartCurve (I := I) α γ s))
        (chartTransitionAt (I := I) α β (chartCurve (I := I) α γ t) (uPrimeα t)) t := by
      have := hTdiff.hasFDerivAt.comp_hasDerivAt t huα
      convert! this using 1
    exact (hcomp.congr_of_eventuallyEq hcurve_eq)
  · intro t ht
    obtain ⟨htα, htβ⟩ := hαβ t ht
    set x : E := chartCurve (I := I) α γ t with hx_def
    have hsrc_t : x ∈ chartTransitionSource (I := I) α β :=
      extChartAt_mem_chartTransitionSource (I := I) α β htα htβ
    have huα : HasDerivAt (chartCurve (I := I) α γ) (uPrimeα t) t :=
      IsParallelChart.chartCurve_hasDerivAt hpar ht
    have hYαd : HasDerivAt Yα
        (- chartChristoffelContraction (I := I) g α (uPrimeα t) (Yα t) x) t :=
      IsParallelChart.hasDerivAt hpar ht
    have hAdiff : DifferentiableAt ℝ
        (fun z => (chartTransitionAt (I := I) α β z : E →L[ℝ] E)) x := by
      have h_open : IsOpen (chartTransitionSource (I := I) α β) :=
        chartTransitionSource_isOpen (I := I) α β
      exact ((chartTransitionAt_smooth (I := I) α β).contDiffAt
        (h_open.mem_nhds hsrc_t)).differentiableAt (by simp)
    have hcA : HasDerivAt
        (fun s => (chartTransitionAt (I := I) α β (chartCurve (I := I) α γ s) : E →L[ℝ] E))
        ((fderiv ℝ (fun z => chartTransitionAt (I := I) α β z) x) (uPrimeα t)) t :=
      hAdiff.hasFDerivAt.comp_hasDerivAt t huα
    have hYβd : HasDerivAt Yβ
        (((fderiv ℝ (fun z => chartTransitionAt (I := I) α β z) x) (uPrimeα t)) (Yα t)
          + chartTransitionAt (I := I) α β x
              (- chartChristoffelContraction (I := I) g α (uPrimeα t) (Yα t) x)) t := by
      have := hcA.clm_apply hYαd
      simpa [hYβ, hx_def] using this
    have hfoot :
        ((fderiv ℝ (fun z => chartTransitionAt (I := I) α β z) x) (uPrimeα t)) (Yα t) =
          chartTransitionAt (I := I) α β x
            (chartTransitionSecondDerivCorrection (I := I) α β (uPrimeα t) (Yα t) x) :=
      fderiv_chartTransitionAt_apply_eq_pushCorrection (I := I) α β hsrc_t
        (uPrimeα t) (Yα t)
    have hxeq : x = extChartAt I α (γ t) := by rw [hx_def, chartCurve_def]
    have htransform :
        chartChristoffelContraction (I := I) g α (uPrimeα t) (Yα t) x =
          chartTransitionAt (I := I) β α (chartTransitionMap (I := I) α β x)
              (chartChristoffelContraction (I := I) g β
                (chartTransitionAt (I := I) α β x (uPrimeα t))
                (chartTransitionAt (I := I) α β x (Yα t))
                (chartTransitionMap (I := I) α β x))
            + chartTransitionSecondDerivCorrection (I := I) α β (uPrimeα t) (Yα t) x := by
      rw [hxeq]
      exact chartChristoffelContraction_transform (I := I) g α β htα htβ
        (uPrimeα t) (Yα t)
    have huβ_eq : chartCurve (I := I) β γ t = chartTransitionMap (I := I) α β x := by
      rw [hx_def, chartCurve_def, chartCurve_def,
        chartTransitionMap_apply_extChartAt (I := I) α β htα]
    have hDcollapse :
        ((fderiv ℝ (fun z => chartTransitionAt (I := I) α β z) x) (uPrimeα t)) (Yα t)
          + chartTransitionAt (I := I) α β x
              (- chartChristoffelContraction (I := I) g α (uPrimeα t) (Yα t) x)
          = - chartChristoffelContraction (I := I) g β
              (uPrimeβ t) (Yβ t) (chartCurve (I := I) β γ t) := by
      rw [hfoot, map_neg, ← sub_eq_add_neg, ← map_sub]
      have hsub :
          chartTransitionSecondDerivCorrection (I := I) α β (uPrimeα t) (Yα t) x -
              chartChristoffelContraction (I := I) g α (uPrimeα t) (Yα t) x =
            - chartTransitionAt (I := I) β α (chartTransitionMap (I := I) α β x)
                (chartChristoffelContraction (I := I) g β
                  (chartTransitionAt (I := I) α β x (uPrimeα t))
                  (chartTransitionAt (I := I) α β x (Yα t))
                  (chartTransitionMap (I := I) α β x)) := by
        rw [htransform]; abel
      rw [hsub, map_neg]
      have hinv := chartTransitionAt_reverse_comp (I := I) α β hsrc_t
      have hid := congrArg (fun L : E →L[ℝ] E => L
          (chartChristoffelContraction (I := I) g β
            (chartTransitionAt (I := I) α β x (uPrimeα t))
            (chartTransitionAt (I := I) α β x (Yα t))
            (chartTransitionMap (I := I) α β x))) hinv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
      rw [hid, huβ_eq]
    have hgoal : HasDerivAt Yβ
        ((fun _ : ℝ => (0 : E)) t -
          chartChristoffelContraction (I := I) g β (uPrimeβ t) (Yβ t)
            (chartCurve (I := I) β γ t)) t := by
      rw [hDcollapse] at hYβd
      simpa using hYβd
    exact hgoal

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem exists_parallel_transport_on_Ioo_contMDiffOn [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    {N : ℕ} (hN : 2 ≤ N) {U : Set ℝ} (hU_open : IsOpen U)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I (N : ℕ∞) γ U)
    {a b t₀ : ℝ} (hab : a < b)
    (ht₀ : t₀ ∈ Set.Icc a b)
    (hIcc_sub_U : Set.Icc a b ⊆ U)
    (hsrc : ∀ t ∈ Set.Icc a b, γ t ∈ (chartAt H α).source)
    (hα₀ : α = γ t₀)
    (v₀ : TangentSpace I (γ t₀)) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      V t₀ = v₀ ∧
      (∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t) ∧
      (∀ t ∈ Set.Ioo a b, covDerivAlong (I := I) g γ V t = 0) ∧
      (∀ t ∈ Set.Icc a b,
        HasDerivWithinAt (chartRepAt (I := I) γ V t₀)
          (- chartChristoffelContraction (I := I) g α
              (deriv (chartCurve (I := I) α γ) t) (chartRepAt (I := I) γ V t₀ t)
              (chartCurve (I := I) α γ t)) (Set.Icc a b) t) := by
  classical
  set uPrime : ℝ → E := fun t => deriv (AlongCurve.chartCurve (I := I) α γ) t with huPrime_def
  have hγ_contOn : ContinuousOn γ (Set.Icc a b) :=
    hγ.continuousOn.mono hIcc_sub_U
  have hcurveCont : ContinuousOn (AlongCurve.chartCurve (I := I) α γ) (Set.Icc a b) := by
    have hφ : ContinuousOn (extChartAt I α) (extChartAt I α).source :=
      continuousOn_extChartAt (I := I) α
    have hmaps : Set.MapsTo γ (Set.Icc a b) (extChartAt I α).source := by
      intro t ht
      rw [extChartAt_source (I := I) α]
      exact hsrc t ht
    exact hφ.comp hγ_contOn hmaps
  set W : Set ℝ := U ∩ γ ⁻¹' (chartAt H α).source with hW_def
  have hW_open : IsOpen W :=
    hγ.continuousOn.isOpen_inter_preimage hU_open (chartAt H α).open_source
  have hIcc_sub_W : Set.Icc a b ⊆ W := fun t ht => ⟨hIcc_sub_U ht, hsrc t ht⟩
  have hUcd : ContDiffOn ℝ (N : ℕ∞) (AlongCurve.chartCurve (I := I) α γ) W := by
    have h_comp_mdiff : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (N : ℕ∞) ((extChartAt I α) ∘ γ) W := by
      have hφ : ContMDiffOn I 𝓘(ℝ, E) (N : ℕ∞) (extChartAt I α) (chartAt H α).source :=
        (contMDiffOn_extChartAt (I := I) (n := ∞) (x := α)).of_le (by exact_mod_cast le_top)
      have hγW : ContMDiffOn 𝓘(ℝ, ℝ) I (N : ℕ∞) γ W := hγ.mono (fun s hs => hs.1)
      have hmaps : MapsTo γ W (chartAt H α).source := fun s hs => hs.2
      exact hφ.comp hγW hmaps
    have hfun : (AlongCurve.chartCurve (I := I) α γ) = ((extChartAt I α) ∘ γ) := rfl
    rw [hfun]; exact contMDiffOn_iff_contDiffOn.mp h_comp_mdiff
  have huPrimeCont : ContinuousOn uPrime (Set.Icc a b) := by
    have hderiv_cd : ContDiffOn ℝ (0 : ℕ∞) (deriv (AlongCurve.chartCurve (I := I) α γ)) W :=
      hUcd.deriv_of_isOpen hW_open (by
        have : (1 : ℕ) ≤ N := le_trans one_le_two hN
        exact_mod_cast this)
    exact (hderiv_cd.continuousOn).mono hIcc_sub_W
  have hγa_source : γ t₀ ∈ (chartAt H α).source := hsrc t₀ ht₀
  set y₀ : E := (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ (γ t₀) v₀ with
    hy₀_def
  obtain ⟨Y, hY_deriv, hY_initial⟩ :=
    parallel_local_existence_on_Icc (I := I) g α γ uPrime hab.le ht₀
      huPrimeCont hcurveCont hsrc y₀
  set V : ∀ t, TangentSpace I (γ t) := fun s =>
    (trivializationAt E (TangentSpace I) α).symmL ℝ (γ s) (Y s) with hV_def
  have hIccNhds : ∀ t ∈ Set.Ioo a b, Set.Icc a b ∈ 𝓝 t := fun t ht =>
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Set.Ioo_subset_Icc_self
  have hcurveDeriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (AlongCurve.chartCurve (I := I) α γ) (uPrime t) t := by
    intro t ht
    have ht_W : t ∈ W := hIcc_sub_W (Set.mem_Icc_of_Ioo ht)
    have : DifferentiableAt ℝ (AlongCurve.chartCurve (I := I) α γ) t :=
      (hUcd.differentiableOn (by exact_mod_cast (show N ≠ 0 by omega)) t ht_W).differentiableAt
        (hW_open.mem_nhds ht_W)
    exact this.hasDerivAt
  have hY_par_Ioo : IsParallelChart (I := I) g α γ uPrime Y (Set.Ioo a b) := by
    refine ⟨fun t ht => hcurveDeriv t ht, ?_⟩
    intro t ht
    have hd := (hY_deriv t (Set.mem_Icc_of_Ioo ht)).hasDerivAt (hIccNhds t ht)
    simpa using hd
  have hrep_eq : ∀ t ∈ Set.Ioo a b,
      chartRepAt (I := I) γ V t =ᶠ[𝓝 t]
        (fun s => Geodesic.chartTransitionAt (I := I) α (γ t)
          (AlongCurve.chartCurve (I := I) α γ s) (Y s)) := by
    intro t ht
    set W' : Set ℝ := U ∩ γ ⁻¹' ((chartAt H α).source ∩ (chartAt H (γ t)).source) with hW'_def
    have hW'_open : IsOpen W' :=
      hγ.continuousOn.isOpen_inter_preimage hU_open
        ((chartAt H α).open_source.inter (chartAt H (γ t)).open_source)
    have htW' : t ∈ W' := ⟨hIcc_sub_U (Set.mem_Icc_of_Ioo ht),
      ⟨hsrc t (Set.mem_Icc_of_Ioo ht), mem_chart_source H (γ t)⟩⟩
    filter_upwards [hW'_open.mem_nhds htW'] with s hs
    obtain ⟨hsα, hsβ⟩ := hs.2
    rw [chartRepAt_apply, hV_def]
    simp only
    rw [trivialization_coordinateChange_eq_chartTransitionAt (I := I) α (γ t) hsα hsβ (Y s)]
    rw [AlongCurve.chartCurve_def]
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · rw [hV_def]
    simp only
    rw [hY_initial, hy₀_def]
    have hbase : γ t₀ ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]; exact hγa_source
    exact (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt (R := ℝ) hbase v₀
  · intro t ht
    refine (DifferentiableAt.congr_of_eventuallyEq ?_ (hrep_eq t ht))
    set Tαβ : E → (E →L[ℝ] E) := fun x => Geodesic.chartTransitionAt (I := I) α (γ t) x
      with hTαβ_def
    have hsrc_t : AlongCurve.chartCurve (I := I) α γ t ∈
        Geodesic.chartTransitionSource (I := I) α (γ t) :=
      Geodesic.extChartAt_mem_chartTransitionSource (I := I) α (γ t)
        (hsrc t (Set.mem_Icc_of_Ioo ht)) (mem_chart_source H (γ t))
    have hTopen : IsOpen (Geodesic.chartTransitionSource (I := I) α (γ t)) :=
      Geodesic.chartTransitionSource_isOpen (I := I) α (γ t)
    have hTdiff : DifferentiableAt ℝ Tαβ (AlongCurve.chartCurve (I := I) α γ t) :=
      ((Geodesic.chartTransitionAt_smooth (I := I) α (γ t)).contDiffAt
        (hTopen.mem_nhds hsrc_t)).differentiableAt (by simp)
    have hcurve_diff : DifferentiableAt ℝ (AlongCurve.chartCurve (I := I) α γ) t :=
      (hcurveDeriv t ht).differentiableAt
    have hY_diff : DifferentiableAt ℝ Y t :=
      ((hY_deriv t (Set.mem_Icc_of_Ioo ht)).hasDerivAt (hIccNhds t ht)).differentiableAt
    have hTcomp_diff : DifferentiableAt ℝ
        (fun s => (Tαβ (AlongCurve.chartCurve (I := I) α γ s) : E →L[ℝ] E)) t :=
      hTdiff.comp t hcurve_diff
    exact hTcomp_diff.clm_apply hY_diff
  · intro t ht
    rw [covDerivAlong_eq_zero_iff (I := I) g γ V t]
    set o : Set ℝ := Set.Ioo a b ∩ γ ⁻¹' (chartAt H (γ t)).source with ho_def
    have ho_open : IsOpen o := by
      have hUpre : IsOpen (U ∩ γ ⁻¹' (chartAt H (γ t)).source) :=
        hγ.continuousOn.isOpen_inter_preimage hU_open (chartAt H (γ t)).open_source
      have heq : o = (U ∩ γ ⁻¹' (chartAt H (γ t)).source) ∩ Set.Ioo a b := by
        ext s
        simp only [ho_def, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
        constructor <;> intro hs
        · exact ⟨⟨hIcc_sub_U ⟨le_of_lt hs.1.1, le_of_lt hs.1.2⟩, hs.2⟩, hs.1.1, hs.1.2⟩
        · exact ⟨⟨hs.2.1, hs.2.2⟩, hs.1.2⟩
      rw [heq]
      exact hUpre.inter isOpen_Ioo
    have hto : t ∈ o := ⟨ht, mem_chart_source H (γ t)⟩
    have ho_sub : o ⊆ Set.Ioo a b := fun s hs => hs.1
    have hoverlap : ∀ s ∈ o, γ s ∈ (chartAt H α).source ∩ (chartAt H (γ t)).source :=
      fun s hs => ⟨hsrc s (Set.mem_Icc_of_Ioo (ho_sub hs)), hs.2⟩
    have hY_par_o : IsParallelChart (I := I) g α γ uPrime Y o :=
      ⟨fun s hs => hY_par_Ioo.1 s (ho_sub hs), fun s hs => hY_par_Ioo.2 s (ho_sub hs)⟩
    have hpush_par := parallel_chart_overlap_consistency_contMDiffOn
      (I := I) g α (γ t) γ ho_open
      (hγ.continuousOn.mono (fun s hs => hIcc_sub_U (Set.mem_Icc_of_Ioo (ho_sub hs))))
      uPrime Y hoverlap hY_par_o
    set Yβ : ℝ → E := fun s => Geodesic.chartTransitionAt (I := I) α (γ t)
      (AlongCurve.chartCurve (I := I) α γ s) (Y s) with hYβ_def
    have hvel_eq : ∀ s ∈ o,
        deriv (AlongCurve.chartCurve (I := I) (γ t) γ) s =
          Geodesic.chartTransitionAt (I := I) α (γ t)
            (AlongCurve.chartCurve (I := I) α γ s) (uPrime s) := by
      intro s hs
      exact (hpush_par.1 s hs).deriv
    have hpush_par' : IsParallelChart (I := I) g (γ t) γ
        (fun s => deriv (AlongCurve.chartCurve (I := I) (γ t) γ) s) Yβ o := by
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · have h1 := hpush_par.1 s hs
        simp only []
        rw [hvel_eq s hs]; exact h1
      · have h2 := hpush_par.2 s hs
        simp only [hvel_eq s hs]
        exact h2
    have hYβ_zero : chartCovDerivAlong (I := I) g (γ t) γ Yβ t = 0 := by
      have hd := hpush_par'.hasDerivAt hto
      rw [chartCovDerivAlong_def, hd.deriv]
      abel
    have hrep_eqβ : chartRepAt (I := I) γ V t =ᶠ[𝓝 t] Yβ := hrep_eq t ht
    have hgoal : chartCovDerivAlong (I := I) g (γ t) γ (chartRepAt (I := I) γ V t) t =
        chartCovDerivAlong (I := I) g (γ t) γ Yβ t := by
      rw [chartCovDerivAlong_def, chartCovDerivAlong_def]
      rw [hrep_eqβ.deriv_eq, hrep_eqβ.eq_of_nhds]
    rw [hgoal, hYβ_zero]
  · intro t ht
    have hEqOn : Set.EqOn (chartRepAt (I := I) γ V t₀) Y (Set.Icc a b) := by
      intro s hs
      rw [chartRepAt_apply, ← hα₀, hV_def]
      have hmem : γ s ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
        rw [TangentBundle.trivializationAt_baseSet]; exact hsrc s hs
      exact (trivializationAt E (TangentSpace I) α).continuousLinearMapAt_symmL
        (R := ℝ) hmem (Y s)
    have hYd := hY_deriv t ht
    have hYd' : HasDerivWithinAt Y
        (- chartChristoffelContraction (I := I) g α (uPrime t)
            (chartRepAt (I := I) γ V t₀ t) (chartCurve (I := I) α γ t))
        (Set.Icc a b) t := by
      rw [← hEqOn ht] at hYd
      exact hYd
    exact hYd'.congr hEqOn (hEqOn ht)

end ParallelTransportOnCurve

section RadialParallelTransport

omit [NeZero (Module.finrank ℝ E)] in
omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem parallelTransport_radial {g : SmoothRiemannianMetric I M} {p : M}
    {v : TangentSpace I p}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) (fun s : ℝ => expMap (I := I) g p (s • v)))
    {L : ℝ} (hL : 0 < L) (η₀ : TangentSpace I p) :
    ∃ η : ∀ s, TangentSpace I (expMap (I := I) g p (s • v)),
      η 0 = η₀ ∧
      (∀ s ∈ Set.Icc (0 : ℝ) L, DifferentiableAt ℝ
        (chartRepAt (I := I) (fun s => expMap (I := I) g p (s • v)) η s) s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) L,
        covDerivAlong (I := I) g (fun s => expMap (I := I) g p (s • v)) η s = 0) := by
  obtain ⟨V, hV0, hVdiff, hVpar⟩ :=
    exists_parallel_transport_on_Icc (I := I) g (fun s => expMap (I := I) g p (s • v))
      (N := 2) le_rfl hγ hL η₀
  exact ⟨V, hV0, hVdiff, hVpar⟩

omit [NeZero (Module.finrank ℝ E)] in
private lemma rescaleNormLt (g : SmoothRiemannianMetric I M) (p : M) {v : TangentSpace I p}
    (hv : ‖(v : E)‖ < radialRadius (I := I) g p) {c : ℝ} (hc : c ∈ Set.Ioo (-1 : ℝ) 1) :
    ‖(c • v : E)‖ < radialRadius (I := I) g p := by
  have hnorm : ‖(c • v : E)‖ ≤ ‖(v : E)‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |c| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    exact (mul_le_mul_of_nonneg_right habs (norm_nonneg (v : E))).trans_eq (one_mul _)
  exact lt_of_le_of_lt hnorm hv

omit [NeZero (Module.finrank ℝ E)] in
lemma radialCurve_domain_isOpen (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    IsOpen {s : ℝ | ‖s • (v : E)‖ < expMapC2Radius (I := I) g p} :=
  ((isOpen_Iio (a := expMapC2Radius (I := I) g p)).preimage
    ((continuous_id.fun_smul (continuous_const (y := (v : E)))).norm))

omit [NeZero (Module.finrank ℝ E)] in
private theorem radialParallelTransportData (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    (η₀ : TangentSpace I p) :
    ∃ V : ∀ t, TangentSpace I (expMap (I := I) g p (t • v)),
      V 0 = η₀ ∧
      (∀ t ∈ Set.Ioo (-1 : ℝ) 2, DifferentiableAt ℝ
        (chartRepAt (I := I) (fun s : ℝ => expMap (I := I) g p (s • v)) V t) t) ∧
      (∀ t ∈ Set.Ioo (-1 : ℝ) 2,
        covDerivAlong (I := I) g (fun s : ℝ => expMap (I := I) g p (s • v)) V t = 0) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 2,
        HasDerivWithinAt (chartRepAt (I := I) (fun s : ℝ => expMap (I := I) g p (s • v)) V 0)
          (- chartChristoffelContraction (I := I) g p
              (deriv (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • v))) t)
              (chartRepAt (I := I) (fun s : ℝ => expMap (I := I) g p (s • v)) V 0 t)
              (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • v)) t))
          (Set.Icc (-1 : ℝ) 2) t) :=
  exists_parallel_transport_on_Ioo_contMDiffOn (I := I) g p
    (fun s : ℝ => expMap (I := I) g p (s • v)) (N := 2) le_rfl
    (radialCurve_domain_isOpen (I := I) g p v)
    (radialCurve_contMDiffOn_two (I := I) g p v)
    (by norm_num : (-1 : ℝ) < 2) (t₀ := 0) ⟨by norm_num, by norm_num⟩
    (fun t ht => norm_smul_lt_expMapC2Radius_of_lt_radialRadius (I := I) g p hv ht)
    (fun t ht => radialCurve_mem_chartAt_source_of_lt_radialRadius (I := I) g p hv ht)
    (by simpa using (radialCurve_zero (I := I) g p v).symm) η₀

noncomputable def radialParallelTransportSection (g : SmoothRiemannianMetric I M)
    (p : M) {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    (η₀ : TangentSpace I p) : ∀ t : ℝ, TangentSpace I (expMap (I := I) g p (t • v)) :=
  Classical.choose (radialParallelTransportData (I := I) g p hv η₀)

omit [NeZero (Module.finrank ℝ E)] in
theorem radialParallelTransportSection_initial (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    (η₀ : TangentSpace I p) :
    radialParallelTransportSection (I := I) g p hv η₀ 0 = η₀ :=
  (Classical.choose_spec (radialParallelTransportData (I := I) g p hv η₀)).1

omit [NeZero (Module.finrank ℝ E)] in
theorem radialParallelTransportSection_differentiableAt (g : SmoothRiemannianMetric I M)
    (p : M) {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    (η₀ : TangentSpace I p) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 2) :
    DifferentiableAt ℝ
      (chartRepAt (I := I) (fun s : ℝ => expMap (I := I) g p (s • v))
        (radialParallelTransportSection (I := I) g p hv η₀) t) t :=
  (Classical.choose_spec (radialParallelTransportData (I := I) g p hv η₀)).2.1 t ht

omit [NeZero (Module.finrank ℝ E)] in
theorem radialParallelTransportSection_covDerivAlong (g : SmoothRiemannianMetric I M)
    (p : M) {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    (η₀ : TangentSpace I p) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 2) :
    covDerivAlong (I := I) g (fun s : ℝ => expMap (I := I) g p (s • v))
      (radialParallelTransportSection (I := I) g p hv η₀) t = 0 :=
  (Classical.choose_spec (radialParallelTransportData (I := I) g p hv η₀)).2.2.1 t ht

omit [NeZero (Module.finrank ℝ E)] in
theorem radialParallelTransportSection_ode (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    (η₀ : TangentSpace I p) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 2) :
    HasDerivWithinAt
      (chartRepAt (I := I) (fun s : ℝ => expMap (I := I) g p (s • v))
        (radialParallelTransportSection (I := I) g p hv η₀) 0)
      (- chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • v))) t)
          (chartRepAt (I := I) (fun s : ℝ => expMap (I := I) g p (s • v))
            (radialParallelTransportSection (I := I) g p hv η₀) 0 t)
          (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • v)) t))
      (Set.Icc (-1 : ℝ) 2) t :=
  (Classical.choose_spec (radialParallelTransportData (I := I) g p hv η₀)).2.2.2 t ht

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)] in
private lemma radial_curve_eq_rescale (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) (c t : ℝ) :
    expMap (I := I) g p (t • (c • v)) = expMap (I := I) g p ((c • t) • v) := by
  congr 1
  rw [smul_smul, smul_eq_mul]
  congr 1
  ring

private lemma smul_mem_Ioo_neg_one_two {c t : ℝ} (hc : c ∈ Set.Ioo (-1 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    c • t ∈ Set.Ioo (-1 : ℝ) 2 := by
  constructor
  · by_cases hc0 : 0 ≤ c
    · have hnn : 0 ≤ c • t := mul_nonneg hc0 ht.1
      linarith
    · have hcneg : c ≤ 0 := le_of_not_ge hc0
      calc (-1 : ℝ) < c := hc.1
        _ = c • 1 := by simp
        _ ≤ c • t := by exact mul_le_mul_of_nonpos_left ht.2 hcneg
  · by_cases hc0 : 0 ≤ c
    · have hle : c • t ≤ c • 1 := smul_le_smul_of_nonneg_left ht.2 hc0
      calc c • t ≤ c • 1 := hle
        _ = c := by simp
        _ < 1 := hc.2
        _ < 2 := by norm_num
    · have hneg : c • t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc0) ht.1
      linarith

omit [NeZero (Module.finrank ℝ E)] in
theorem radialParallelTransportSection_rescale (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    (η₀ : TangentSpace I p) {c : ℝ} (hc : c ∈ Set.Ioo (-1 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    radialParallelTransportSection (I := I) g p (rescaleNormLt (I := I) g p hv hc) η₀ t =
      radialParallelTransportSection (I := I) g p hv η₀ (c • t) := by
  classical
  let γv : ℝ → M := fun s => expMap (I := I) g p (s • v)
  let γcv : ℝ → M := fun s => expMap (I := I) g p (s • (c • v))
  let Pv : ∀ s, TangentSpace I (γv s) := radialParallelTransportSection (I := I) g p hv η₀
  let Pcv : ∀ s, TangentSpace I (γcv s) :=
    radialParallelTransportSection (I := I) g p (rescaleNormLt (I := I) g p hv hc) η₀
  have hγ_eq : ∀ s : ℝ, γcv s = γv (c • s) := by
    intro s
    exact radial_curve_eq_rescale (I := I) g p v c s
  let Yv : ℝ → E := chartRepAt (I := I) γv Pv 0
  let Ycv : ℝ → E := chartRepAt (I := I) γcv Pcv 0
  have hIcc01_sub : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 2 := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hYcv_ode : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Ycv
      (- chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p γcv) τ) (Ycv τ)
          (chartCurve (I := I) p γcv τ)) (Set.Icc (0 : ℝ) 1) τ := by
    intro τ hτ
    have hd := radialParallelTransportSection_ode (I := I) g p
      (rescaleNormLt (I := I) g p hv hc) η₀ (hIcc01_sub hτ)
    exact hd.mono (by intro s hs; exact hIcc01_sub hs)
  have hchart_eq : ∀ s : ℝ, chartCurve (I := I) p γcv s = chartCurve (I := I) p γv (c • s) := by
    intro s
    rw [chartCurve_def, chartCurve_def]
    exact congrArg (extChartAt I p) (hγ_eq s)
  have hfcv_eq : chartCurve (I := I) p γcv = fun s => chartCurve (I := I) p γv (c • s) := by
    funext s
    exact hchart_eq s
  let hUcv : Set ℝ :=
    {s : ℝ | ‖s • ((c • v) : E)‖ < expMapC2Radius (I := I) g p}
  have hUcv_open : IsOpen hUcv := by
    exact radialCurve_domain_isOpen (I := I) g p (c • v)
  have h01_sub_Ucv : Set.Icc (0 : ℝ) 1 ⊆ hUcv := by
    intro s hs
    exact norm_smul_lt_expMapC2Radius_of_lt_radialRadius (I := I) g p
      (rescaleNormLt (I := I) g p hv hc) (hIcc01_sub hs)
  have hcd : ContDiffOn ℝ 1 (chartCurve (I := I) p γcv) hUcv := by
    have h2 := radialCurve_chartCurve_contDiffOn (I := I) g p (v := c • v)
    exact h2.of_le (WithTop.coe_le_coe.2 (by norm_num : (1 : ℕ∞) ≤ (2 : ℕ∞)))
  have hu : ContinuousOn (fun τ : ℝ => deriv (chartCurve (I := I) p γcv) τ) (Set.Icc 0 1) := by
    have hd : ContDiffOn ℝ 0 (deriv (chartCurve (I := I) p γcv)) hUcv :=
      hcd.deriv_of_isOpen hUcv_open (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ (1 : WithTop ℕ∞))
    exact (hd.continuousOn).mono h01_sub_Ucv
  have hγcv_cont : ContinuousOn γcv hUcv :=
    (radialCurve_contMDiffOn_two (I := I) g p (c • v)).continuousOn
  have hγc : ContinuousOn (chartCurve (I := I) p γcv) (Set.Icc 0 1) := by
    have hφ : ContinuousOn (extChartAt I p) (extChartAt I p).source :=
      continuousOn_extChartAt (I := I) p
    have hmaps : Set.MapsTo γcv (Set.Icc 0 1) (extChartAt I p).source := by
      intro s hs
      rw [extChartAt_source]
      exact radialCurve_mem_chartAt_source_of_lt_radialRadius (I := I) g p
        (rescaleNormLt (I := I) g p hv hc) (hIcc01_sub hs)
    exact hφ.comp (hγcv_cont.mono h01_sub_Ucv) hmaps
  have hsrc01 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γcv τ ∈ (chartAt H p).source := by
    intro τ hτ
    exact radialCurve_mem_chartAt_source_of_lt_radialRadius (I := I) g p
      (rescaleNormLt (I := I) g p hv hc) (hIcc01_sub hτ)
  have hY2_ode : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => Yv (c • s))
      (- chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p γcv) τ) (Yv (c • τ))
          (chartCurve (I := I) p γcv τ)) (Set.Icc (0 : ℝ) 1) τ := by
    intro τ hτ
    have hcτ_gt : (-1 : ℝ) < c • τ := (smul_mem_Ioo_neg_one_two hc hτ).1
    have hcτ_lt : c • τ < 2 := (smul_mem_Ioo_neg_one_two hc hτ).2
    have hcτ_mem : c • τ ∈ Set.Icc (-1 : ℝ) 2 := ⟨hcτ_gt.le, hcτ_lt.le⟩
    let d : E := - chartChristoffelContraction (I := I) g p
        (deriv (chartCurve (I := I) p γv) (c • τ)) (Yv (c • τ))
        (chartCurve (I := I) p γv (c • τ))
    have hd_eq : d = - chartChristoffelContraction (I := I) g p
        (deriv (chartCurve (I := I) p γv) (c • τ)) (Yv (c • τ))
        (chartCurve (I := I) p γv (c • τ)) := rfl
    have hYv_at : HasDerivAt Yv d (c • τ) := by
      have hd2 := radialParallelTransportSection_ode (I := I) g p hv η₀ hcτ_mem
      have hd3 : HasDerivWithinAt Yv d (Set.Icc (-1 : ℝ) 2) (c • τ) := by
        exact hd2
      exact hd3.hasDerivAt (Icc_mem_nhds hcτ_gt hcτ_lt)
    have hinner : HasDerivAt (fun s : ℝ => c • s) c τ := by
      have h := (hasDerivAt_id τ).const_mul c
      simpa [smul_eq_mul] using h
    have hcomp : HasDerivAt (fun s => Yv (c • s)) (c • d) τ := by
      convert! hYv_at.scomp τ hinner using 1
    have hderiv_γ : deriv (chartCurve (I := I) p γcv) τ =
        c • deriv (chartCurve (I := I) p γv) (c • τ) := by
      rw [hfcv_eq]
      simpa using deriv_comp_mul_left c (chartCurve (I := I) p γv) τ
    have hlin : chartChristoffelContraction (I := I) g p
          (c • deriv (chartCurve (I := I) p γv) (c • τ)) (Yv (c • τ))
          (chartCurve (I := I) p γv (c • τ)) =
        c • chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p γv) (c • τ)) (Yv (c • τ))
          (chartCurve (I := I) p γv (c • τ)) :=
      ChartChristoffel.contraction_smul_left c
        (deriv (chartCurve (I := I) p γv) (c • τ)) (Yv (c • τ))
    have hval : - chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p γcv) τ) (Yv (c • τ))
          (chartCurve (I := I) p γcv τ) = c • d := by
      rw [hderiv_γ, hchart_eq τ, hlin]
      rw [hd_eq]
      simp [smul_neg]
    have h2 : HasDerivAt (fun s => Yv (c • s))
        (- chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p γcv) τ) (Yv (c • τ))
          (chartCurve (I := I) p γcv τ)) τ := by
      rw [hval]
      exact hcomp
    exact (h2.hasDerivWithinAt).mono (fun s hs => Set.mem_univ s)
  have hYcv0 : Ycv 0 = (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p η₀ := by
    change (trivializationAt E (TangentSpace I) (γcv 0)).continuousLinearMapAt ℝ (γcv 0)
        (radialParallelTransportSection (I := I) g p (rescaleNormLt (I := I) g p hv hc) η₀ 0) =
      (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p η₀
    rw [radialParallelTransportSection_initial (I := I) g p (rescaleNormLt (I := I) g p hv hc) η₀]
    change (trivializationAt E (TangentSpace I) (expMap (I := I) g p ((0 : ℝ) • (c • v)))).continuousLinearMapAt ℝ
        (expMap (I := I) g p ((0 : ℝ) • (c • v))) η₀ =
      (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p η₀
    rw [radialCurve_zero (I := I) g p (c • v)]
  have hY2_0 : (fun s => Yv (c • s)) 0 = (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p η₀ := by
    change (trivializationAt E (TangentSpace I) (γv 0)).continuousLinearMapAt ℝ (γv (c • 0))
        (radialParallelTransportSection (I := I) g p hv η₀ (c • 0)) =
      (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p η₀
    rw [smul_zero]
    rw [radialParallelTransportSection_initial (I := I) g p hv η₀]
    change (trivializationAt E (TangentSpace I) (expMap (I := I) g p ((0 : ℝ) • v))).continuousLinearMapAt ℝ
        (expMap (I := I) g p ((0 : ℝ) • v)) η₀ =
      (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p η₀
    rw [radialCurve_zero (I := I) g p v]
  have hEq01 : Set.EqOn Ycv (fun s => Yv (c • s)) (Set.Icc (0 : ℝ) 1) :=
    parallel_local_uniqueness_on_Icc (I := I) g p γcv
      (fun τ => deriv (chartCurve (I := I) p γcv) τ) (by norm_num) ⟨le_rfl, by norm_num⟩
      hu hγc hsrc01 hYcv_ode hY2_ode (hYcv0.trans hY2_0.symm)
  have hEq_t : Ycv t = Yv (c • t) := hEq01 ht
  have hchart : chartRepAt (I := I) γcv Pcv 0 t = chartRepAt (I := I) γv Pv 0 (c • t) := by
    change chartRepAt (I := I) γcv Pcv 0 t =
      chartRepAt (I := I) γv Pv 0 (c • t) at hEq_t
    exact hEq_t
  have hmem : γv (c • t) ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    have hct_mem : c • t ∈ Set.Ioo (-1 : ℝ) 2 := smul_mem_Ioo_neg_one_two hc ht
    exact radialCurve_mem_chartAt_source_of_lt_radialRadius (I := I) g p hv
      ⟨hct_mem.1.le, hct_mem.2.le⟩
  have hsec : Pcv t = Pv (c • t) := by
    change (trivializationAt E (TangentSpace I) (γcv 0)).continuousLinearMapAt ℝ (γcv t) (Pcv t) =
      (trivializationAt E (TangentSpace I) (γv 0)).continuousLinearMapAt ℝ (γv (c • t)) (Pv (c • t)) at hchart
    rw [show γcv 0 = p from (radialCurve_zero (I := I) g p (c • v))] at hchart
    rw [show γv 0 = p from (radialCurve_zero (I := I) g p v)] at hchart
    rw [hγ_eq t] at hchart
    have hround_l : (trivializationAt E (TangentSpace I) p).symmL ℝ (γv (c • t))
        ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γv (c • t)) (Pcv t)) =
        Pcv t :=
      (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hmem (Pcv t)
    have hround_r : (trivializationAt E (TangentSpace I) p).symmL ℝ (γv (c • t))
        ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γv (c • t)) (Pv (c • t))) =
        Pv (c • t) :=
      (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hmem (Pv (c • t))
    exact hround_l.symm.trans
      ((congrArg ((trivializationAt E (TangentSpace I) p).symmL ℝ (γv (c • t))) hchart).trans
        hround_r)
  change Pcv t = Pv (c • t)
  exact hsec

end RadialParallelTransport


section RadialTransportSection

variable [T2Space M]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [CompleteSpace E] [T2Space M] [T2Space (TangentBundle I M)] in
private lemma tangentModelSymm_coe_norm (p : M) (v : E) :
    ‖(((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm v : TangentSpace I p) : E)‖ =
      ‖v‖ := by
  rw [tangentSpaceModelContinuousLinearEquiv_symm_apply]
  rfl

noncomputable def radialTransportSection (g : SmoothRiemannianMetric I M) (p : M)
    (η₀ : TangentSpace I p) : ∀ y : M, TangentSpace I y := by
  classical
  exact fun y =>
    if h : y ∈ (normalChartAt (I := I) g p).source ∧
        ‖normalChartAt (I := I) g p y‖ < radialRadius (I := I) g p then
      let v : TangentSpace I p := (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm
        (normalChartAt (I := I) g p y)
      let hv : ‖(v : E)‖ < radialRadius (I := I) g p := by
        rw [tangentModelSymm_coe_norm (I := I)]
        exact h.2
      (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
        (tangentSpaceModelContinuousLinearEquiv (I := I)
          (expMap (I := I) g p ((1 : ℝ) • v))
          (radialParallelTransportSection g p hv η₀ 1))
    else 0

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
lemma expMap_mem_normalChartAt_source_of_norm_lt_radialRadius (g : SmoothRiemannianMetric I M)
    (p : M) {X : TangentSpace I p} {s : ℝ}
    (hs : ‖s • (X : E)‖ < expMapC2Radius (I := I) g p) :
    expMap (I := I) g p (s • X) ∈ (normalChartAt (I := I) g p).source := by
  have hsrcE : s • (X : E) ∈ (expMapDiffeo (I := I) g p).source :=
    mem_expMapDiffeo_source_of_norm_lt_radius (I := I) g p hs
  have hmap : expMapDiffeo (I := I) g p (s • (X : E)) ∈ (expMapDiffeo (I := I) g p).target :=
    (expMapDiffeo (I := I) g p).map_source hsrcE
  have hmem : expMap (I := I) g p (s • X) ∈ (expMapDiffeo (I := I) g p).target := by
    rwa [expMapDiffeo_apply_eq (I := I) g p hsrcE] at hmap
  rwa [normalChartAt_source_eq (I := I) g p]

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
private lemma radialParallelTransportSection_congr_initial_vector (g : SmoothRiemannianMetric I M)
    (p : M) (η₀ : TangentSpace I p) {a b : TangentSpace I p}
    (ha : ‖(a : E)‖ < radialRadius (I := I) g p) (hb : ‖(b : E)‖ < radialRadius (I := I) g p)
    (hab : a = b) (t : ℝ) :
    radialParallelTransportSection g p ha η₀ t = radialParallelTransportSection g p hb η₀ t := by
  subst b
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
theorem radialTransportSection_pullback_eq (g : SmoothRiemannianMetric I M) (p : M)
    (η₀ : TangentSpace I p) {X : TangentSpace I p} (hX : ‖(X : E)‖ < radialRadius (I := I) g p)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    radialTransportSection g p η₀ (expMap (I := I) g p (s • X)) =
      radialParallelTransportSection g p hX η₀ s := by
  classical
  have hs_norm : ‖s • (X : E)‖ < expMapC2Radius (I := I) g p :=
    norm_smul_lt_expMapC2Radius_of_lt_radialRadius (I := I) g p hX
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hs_norm_radius : ‖s • (X : E)‖ < radialRadius (I := I) g p := by
    have hnorm : ‖s • (X : E)‖ ≤ ‖(X : E)‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have habs : |s| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (mul_le_mul_of_nonneg_right habs (norm_nonneg (X : E))).trans_eq (one_mul _)
    exact lt_of_le_of_lt hnorm hX
  have hv : normalChartAt (I := I) g p (expMap (I := I) g p (s • X)) = (s • X : E) :=
    normalChartAt_expMap_smul (I := I) g p (X : E) s (ball_subset_normalChartAt_target
      (I := I) g p hs_norm)
  have hcond : expMap (I := I) g p (s • X) ∈ (normalChartAt (I := I) g p).source ∧
      ‖normalChartAt (I := I) g p (expMap (I := I) g p (s • X))‖ < radialRadius (I := I) g p := by
    constructor
    · exact expMap_mem_normalChartAt_source_of_norm_lt_radialRadius (I := I) g p hs_norm
    · rw [hv]
      exact hs_norm_radius
  have hcond_model :
      ‖(((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm
        (normalChartAt (I := I) g p (expMap (I := I) g p (s • X))) :
          TangentSpace I p) : E)‖ < radialRadius (I := I) g p := by
    rw [tangentModelSymm_coe_norm (I := I)]
    exact hcond.2
  apply (tangentSpaceModelContinuousLinearEquiv (I := I)
    (expMap (I := I) g p (s • X))).injective
  rw [radialTransportSection, dite_eq_left hcond]
  dsimp only
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have hEq : radialParallelTransportSection (I := I) g p
      (v := (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm
        (normalChartAt (I := I) g p (expMap (I := I) g p (s • X))))
      hcond_model η₀ 1 =
    radialParallelTransportSection (I := I) g p (v := s • X) hs_norm_radius η₀ 1 := by
    exact radialParallelTransportSection_congr_initial_vector (I := I) g p η₀
      hcond_model
      hs_norm_radius
      (by
        apply (tangentSpaceModelContinuousLinearEquiv (I := I) p).injective
        rw [ContinuousLinearEquiv.apply_symm_apply]
        simpa only [tangentSpaceModelContinuousLinearEquiv_apply] using hv)
      1
  have hscale := radialParallelTransportSection_rescale (I := I) g p hX η₀
    (hc := hs) (t := 1) ⟨by norm_num, le_rfl⟩
  rw [smul_eq_mul, mul_one] at hscale
  simpa only [tangentSpaceModelContinuousLinearEquiv_apply] using
    congrArg (fun z => (z : E)) (hEq.trans hscale)

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
theorem radialTransportSection_center (g : SmoothRiemannianMetric I M) (p : M)
    (η₀ : TangentSpace I p) (X : TangentSpace I p) (hX : ‖(X : E)‖ < radialRadius (I := I) g p) :
    radialTransportSection g p η₀ p = η₀ := by
  have h := radialTransportSection_pullback_eq (I := I) g p η₀ hX (s := 0) ⟨by norm_num, by norm_num⟩
  rw [radialCurve_zero (I := I) g p X] at h
  rw [radialParallelTransportSection_initial (I := I) g p hX η₀] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
private theorem radialTransportSection_nabla_center_zero_of_norm_lt
    (g : SmoothRiemannianMetric I M) (p : M)
    (η₀ : TangentSpace I p) {X : TangentSpace I p} (hX : ‖(X : E)‖ < radialRadius (I := I) g p)
    (hη : MDiffAt (T% (radialTransportSection g p η₀)) p) :
    (LeviCivita (I := I) g).toFun (radialTransportSection g p η₀) p X = 0 := by
  classical
  set σ : Π x : M, TangentSpace I x := radialTransportSection (I := I) g p η₀ with hσ
  set γ : ℝ → M := fun s => expMap (I := I) g p (s • X) with hγ
  have hγ0 : γ 0 = p := by
    rw [hγ]
    exact radialCurve_zero (I := I) g p X
  have hvel : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = X := by
    rw [hγ]
    exact radialCurve_velocity (I := I) g p X
  have hγ2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0 := by
    rw [hγ]
    have h0 : ‖(0 : ℝ) • (X : E)‖ < expMapC2Radius (I := I) g p := by
      rw [zero_smul, norm_zero]
      exact expMapC2Radius_pos (I := I) g p
    exact radialCurve_contMDiffAt2 (I := I) g p (X : E) 0 h0
  have hσ_at : MDiffAt (T% σ) (γ 0) := by
    rw [hγ0]
    simpa [hσ] using hη
  have hagree : (fun s => σ (γ s)) =ᶠ[𝓝 (0 : ℝ)] (fun s => σ (γ s)) := by rfl
  have hpar : covDerivAlong (I := I) g γ (fun s => σ (γ s)) 0 = 0 := by
    have heq : (fun s => σ (γ s)) =ᶠ[𝓝 (0 : ℝ)]
        (radialParallelTransportSection (I := I) g p hX η₀) := by
      have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      filter_upwards [isOpen_Ioo.mem_nhds h0] with s hs
      have hp := radialTransportSection_pullback_eq (I := I) g p η₀ hX hs
      rw [hσ, hγ]
      exact hp
    rw [covDerivAlong_congr_of_eventuallyEq (I := I) g γ heq]
    exact radialParallelTransportSection_covDerivAlong (I := I) g p hX η₀ ⟨by norm_num, by norm_num⟩
  have hbridge := covDerivAlong_eq_leviCivita_of_eventuallyEq (I := I) g γ 0
    (hγ2.of_le (by norm_num)) hσ_at hagree
  have hmain : (LeviCivita (I := I) g).toFun σ (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) = 0 := by
    rw [← hbridge]
    exact hpar
  have hfinal : (LeviCivita (I := I) g).toFun σ p X = 0 := by
    rw [hvel] at hmain
    rw [hγ0] at hmain
    exact hmain
  exact hfinal

omit [NeZero (Module.finrank ℝ E)] in
theorem radialTransportSection_nabla_center_zero (g : SmoothRiemannianMetric I M) (p : M)
    (η₀ X : TangentSpace I p)
    (hη : MDiffAt (T% (radialTransportSection g p η₀)) p) :
    (LeviCivita (I := I) g).toFun (radialTransportSection g p η₀) p X = 0 := by
  let d : ℝ := radialRadius (I := I) g p / (2 * (‖(X : E)‖ + 1))
  have hd_pos : 0 < d := by
    dsimp [d]
    exact div_pos (radialRadius_pos (I := I) g p) (by positivity)
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hsmall : ‖(d • X : E)‖ < radialRadius (I := I) g p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos]
    have hden : (‖(X : E)‖ + 1 : ℝ) ≠ 0 := by positivity
    have hd1 : d * (‖(X : E)‖ + 1) = radialRadius (I := I) g p / 2 := by
      dsimp [d]
      field_simp [hden]
    have hlt : d * ‖(X : E)‖ < radialRadius (I := I) g p / 2 := by
      rw [← hd1]
      exact mul_lt_mul_of_pos_left (by linarith) hd_pos
    linarith [radialRadius_pos (I := I) g p]
  have hzero := radialTransportSection_nabla_center_zero_of_norm_lt
    (I := I) g p η₀ hsmall hη
  have hlin : (LeviCivita (I := I) g).toFun
      (radialTransportSection g p η₀) p (d • X) =
      d • (LeviCivita (I := I) g).toFun
        (radialTransportSection g p η₀) p X := by
    exact map_smul _ d X
  have hd_zero : d • (LeviCivita (I := I) g).toFun
      (radialTransportSection g p η₀) p X = 0 := by
    rw [← hlin]
    exact hzero
  exact (smul_eq_zero.mp hd_zero).resolve_left hd_ne

end RadialTransportSection

section SecondOrderFlatness

variable [T2Space M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [CompleteSpace E] [T2Space M] [T2Space (TangentBundle I M)] in
private lemma trivToE_self_eq (x : M) (v : TangentSpace I x) :
    trivToE (I := I) x x v = (v : E) := by
  rw [trivToE]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
    (𝕜 := ℝ) (I := I) (b₀ := x) (b := x) (mem_chart_source H x)]
  exact (tangentBundleCore I M).coordChange_self (achart H x) x (mem_chart_source H x) v

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space M] [T2Space (TangentBundle I M)] in
private lemma chartBasisVecFiber_trivToE (p : M) (a : Fin (Module.finrank ℝ E)) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    trivToE (I := I) p y (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) p a y) = DifferentialGeometry.Tensor.Coordinates.chartModelBasis E a := by
  classical
  rw [trivToE]
  change ((trivializationAt E (TangentSpace I) p).linearMapAt ℝ y)
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) p a y) = DifferentialGeometry.Tensor.Coordinates.chartModelBasis E a
  rw [Trivialization.coe_linearMapAt_of_mem
    (e := trivializationAt E (TangentSpace I) p) (R := ℝ) (b := y) hy]
  exact DifferentialGeometry.Tensor.Coordinates.trivializationAt_chartBasisVec_snd (I := I) p a hy

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space M] [T2Space (TangentBundle I M)] in
private lemma chartBasisVecFiber_self_coe (p : M) (a : Fin (Module.finrank ℝ E)) :
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) p a p : E) = DifferentialGeometry.Tensor.Coordinates.chartModelBasis E a := by
  rw [← trivToE_self_eq p (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) p a p)]
  exact chartBasisVecFiber_trivToE (I := I) p a
    (by rw [TangentBundle.trivializationAt_baseSet]; exact mem_chart_source H p)

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
theorem radialTransportSection_covDerivAlong_center_zero (g : SmoothRiemannianMetric I M)
    (p : M) {X : TangentSpace I p} (hX : ‖(X : E)‖ < radialRadius (I := I) g p)
    (η₀ : TangentSpace I p) :
    ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      covDerivAlong (I := I) g (fun s : ℝ => expMap (I := I) g p (s • X))
        (fun s : ℝ => radialTransportSection (I := I) g p η₀
          (expMap (I := I) g p (s • X))) t = 0 := by
  intro t ht
  have heq : (fun s : ℝ => radialTransportSection (I := I) g p η₀
        (expMap (I := I) g p (s • X))) =ᶠ[𝓝 t]
      radialParallelTransportSection (I := I) g p hX η₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact radialTransportSection_pullback_eq (I := I) g p η₀ hX hs
  rw [covDerivAlong_congr_of_eventuallyEq (I := I) g
    (fun s : ℝ => expMap (I := I) g p (s • X)) heq]
  exact radialParallelTransportSection_covDerivAlong (I := I) g p hX η₀
    ⟨by linarith [ht.1], by linarith [ht.2]⟩

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
private theorem radialTransportSection_hasDerivAt_chartCurve
    (g : SmoothRiemannianMetric I M) (p : M) {X : TangentSpace I p}
    (hX : ‖(X : E)‖ < radialRadius (I := I) g p) (η₀ : TangentSpace I p)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt
      (fun s : ℝ => trivToE (I := I) p (expMap (I := I) g p (s • X))
        (radialTransportSection (I := I) g p η₀ (expMap (I := I) g p (s • X))))
      (- chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • X))) t)
          (trivToE (I := I) p (expMap (I := I) g p (t • X))
            (radialTransportSection (I := I) g p η₀ (expMap (I := I) g p (t • X))))
          (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • X)) t))
      t := by
  classical
  set γ : ℝ → M := fun s => expMap (I := I) g p (s • X) with hγ
  set σ : Π y : M, TangentSpace I y := radialTransportSection (I := I) g p η₀ with hσ
  set P : ∀ s, TangentSpace I (γ s) := radialParallelTransportSection (I := I) g p hX η₀ with hP
  have htIcc : t ∈ Set.Icc (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hODE := radialParallelTransportSection_ode (I := I) g p hX η₀ htIcc
  have hODE_at : HasDerivAt (chartRepAt (I := I) γ P 0)
      (- chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p γ) t)
          (chartRepAt (I := I) γ P 0 t)
          (chartCurve (I := I) p γ t)) t :=
    hODE.hasDerivAt (Icc_mem_nhds ht.1 (by linarith [ht.2]))
  have hfun_eq : (fun s : ℝ => trivToE (I := I) p (γ s) (σ (γ s))) =ᶠ[𝓝 t]
      chartRepAt (I := I) γ P 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [chartRepAt_apply]
    rw [show γ 0 = p from by simpa [hγ] using (radialCurve_zero (I := I) g p X)]
    rw [hσ, hP]
    refine congrArg (trivToE (I := I) p (γ s)) ?_
    exact radialTransportSection_pullback_eq (I := I) g p η₀ hX hs
  have hval_eq :
      trivToE (I := I) p (γ t) (σ (γ t)) = chartRepAt (I := I) γ P 0 t := by
    exact hfun_eq.eq_of_nhds
  have hres : HasDerivAt (fun s : ℝ => trivToE (I := I) p (γ s) (σ (γ s)))
      (- chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p γ) t)
          (chartRepAt (I := I) γ P 0 t)
          (chartCurve (I := I) p γ t)) t :=
    hODE_at.congr_of_eventuallyEq hfun_eq
  rw [← hval_eq] at hres
  convert! hres using 1

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
private lemma radialCurve_chartCurve_deriv_zero (g : SmoothRiemannianMetric I M) (p : M)
    (X : TangentSpace I p) :
    deriv (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • X))) 0 = (X : E) := by
  classical
  set γ : ℝ → M := fun s => expMap (I := I) g p (s • X) with hγ
  have hγ0 : γ 0 = p := by simpa [hγ] using (radialCurve_zero (I := I) g p X)
  have hvel : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = X := by
    rw [hγ]
    exact radialCurve_velocity (I := I) g p X
  have hγ2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0 := by
    rw [hγ]
    have h0 : ‖(0 : ℝ) • (X : E)‖ < expMapC2Radius (I := I) g p := by
      rw [zero_smul, norm_zero]
      exact expMapC2Radius_pos (I := I) g p
    exact radialCurve_contMDiffAt2 (I := I) g p (X : E) 0 h0
  have hsrc : γ 0 ∈ (chartAt H p).source := by
    rw [hγ0]
    exact mem_chart_source H p
  have hbridge := chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
    (I := I) (M := M) (hγ2.mdifferentiableAt (by decide)) p hsrc
  have hchart : trivToE (I := I) p (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) =
      deriv (chartCurve (I := I) p γ) 0 := by
    change trivToE (I := I) p (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) =
      deriv (chartCurve (I := I) p γ) 0 at hbridge
    exact hbridge
  rw [hγ]
  rw [← hchart]
  rw [hvel]
  rw [hγ0]
  exact trivToE_self_eq (I := I) p X

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
private theorem radialTransportSection_chartRep_hasDerivAt
    (g : SmoothRiemannianMetric I M) (p : M) {X : TangentSpace I p}
    (hX : ‖(X : E)‖ < radialRadius (I := I) g p) (η₀ : TangentSpace I p)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt
      (fun s : ℝ => chartESectionRepr (I := I) p (radialTransportSection (I := I) g p η₀)
        (expMap (I := I) g p (s • X)))
      (- chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • X))) t)
          (chartESectionRepr (I := I) p (radialTransportSection (I := I) g p η₀)
            (expMap (I := I) g p (t • X)))
          (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • X)) t))
      t := by
  classical
  set γ : ℝ → M := fun s => expMap (I := I) g p (s • X) with hγ
  set σ : Π y : M, TangentSpace I y := radialTransportSection (I := I) g p η₀ with hσ
  have hB1 := radialTransportSection_hasDerivAt_chartCurve (I := I) g p hX η₀ ht
  simpa only [hγ, hσ, chartE_section_repr_eq_trivToE] using hB1

omit [NeZero (Module.finrank ℝ E)] in
private lemma radialTransportSection_chartE_firstOrder
    (g : SmoothRiemannianMetric I M) (p : M) (η₀ : TangentSpace I p)
    (hη : MDiffAt (T% (radialTransportSection (I := I) g p η₀)) p)
    {v : E} :
    fderiv ℝ (chartESectionRepr (I := I) p (radialTransportSection (I := I) g p η₀) ∘
        (extChartAt I p).symm) (extChartAt I p p) v +
      chartChristoffelContraction (I := I) g p v
        (chartESectionRepr (I := I) p (radialTransportSection (I := I) g p η₀) p)
        (extChartAt I p p) = 0 := by
  classical
  set σ : Π y : M, TangentSpace I y := radialTransportSection (I := I) g p η₀ with hσ
  have hmd : MDiffAt (T% σ) p := by simpa [hσ] using hη
  have hconn : (LeviCivita (I := I) g).toFun σ p (trivFromE (I := I) p p v) = 0 := by
    simpa [hσ] using radialTransportSection_nabla_center_zero
      (I := I) g p η₀ (trivFromE (I := I) p p v) hmd
  have hgood : p ∈ chartLeviCivitaGoodSet (I := I) p :=
    self_mem_chartLeviCivitaGoodSet (I := I) p
  have hchart := LeviCivita_chart_apply (I := I) g p hgood hmd (trivFromE (I := I) p p v)
  have hchart2 := chartLeviCivita_apply (I := I) g p σ hgood (trivFromE (I := I) p p v)
  have hbase : p ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_chart_source H p
  have htriv : trivToE (I := I) p p (trivFromE (I := I) p p v) = v :=
    trivToE_trivFromE (I := I) p hbase v
  have hcorr := correction_eq_contr (I := I) g p p
    (chartESectionRepr (I := I) p σ p) (trivFromE (I := I) p p v)
  have h0 : trivFromE (I := I) p p
      (fderiv ℝ (chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm) (extChartAt I p p) v +
        chartChristoffelContraction (I := I) g p v
          (chartESectionRepr (I := I) p σ p) (extChartAt I p p)) = 0 := by
    rw [← htriv]
    rw [← hcorr]
    rw [← hchart2, ← hchart]
    exact hconn
  have h0' : fderiv ℝ (chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm)
        (extChartAt I p p) v +
      chartChristoffelContraction (I := I) g p v
        (chartESectionRepr (I := I) p σ p) (extChartAt I p p) = 0 := by
    have := congrArg (trivToE (I := I) p p) h0
    rw [trivToE_trivFromE (I := I) p hbase
      (fderiv ℝ (chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm) (extChartAt I p p) v +
        chartChristoffelContraction (I := I) g p v
          (chartESectionRepr (I := I) p σ p) (extChartAt I p p))] at this
    simpa using this
  simpa [hσ] using h0'

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space M] [T2Space (TangentBundle I M)] in
private lemma chartChristoffelContraction_constArg_contDiffOn (g : SmoothRiemannianMetric I M)
    (α : M) (a : E) :
    ContDiffOn ℝ 1
      (fun z : E × E => chartChristoffelContraction (I := I) g α a z.2 z.1)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) := by
  classical
  unfold chartChristoffelContraction
  refine ContDiffOn.sum (fun k _ => ?_)
  have hscalar : ContDiffOn ℝ 1
      (fun z : E × E =>
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g α i j k z.1 *
            chartCoord (E := E) i a * chartCoord (E := E) j z.2)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) := by
    refine ContDiffOn.sum (fun i _ => ?_)
    refine ContDiffOn.sum (fun j _ => ?_)
    have hΓ : ContDiffOn ℝ 1
        (fun z : E × E => chartChristoffel (I := I) g α i j k z.1)
        ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) := by
      have hbase : ContDiffOn ℝ ∞ (chartChristoffel (I := I) g α i j k)
          (interior (extChartAt I α).target) :=
        chartChristoffel_contDiffOn_interior (I := I) g α i j k
      have hfst : ContDiff ℝ 1 (Prod.fst : E × E → E) :=
        contDiff_fst.of_le (WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ (⊤ : ℕ∞)))
      have hmapsto : MapsTo (Prod.fst : E × E → E)
          ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E))
          (interior (extChartAt I α).target) := fun _ hp => hp.1
      exact (hbase.of_le (WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ (⊤ : ℕ∞)))).comp hfst.contDiffOn hmapsto
    have hconst : ContDiffOn ℝ 1
        (fun _ : E × E => chartCoord (E := E) i a)
        ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) :=
      contDiffOn_const
    have hCLM_j : ContDiff ℝ 1 (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap) :=
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap.contDiff.of_le
        (WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ (⊤ : ℕ∞)))
    have hsnd : ContDiff ℝ 1 (Prod.snd : E × E → E) :=
      contDiff_snd.of_le (WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ (⊤ : ℕ∞)))
    have hcj : ContDiffOn ℝ 1
        (fun z : E × E => chartCoord (E := E) j z.2)
        ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) :=
      (hCLM_j.comp hsnd).contDiffOn
    exact (hΓ.mul hconst).mul hcj
  have hconstk : ContDiffOn ℝ 1
      (fun _ : E × E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) :=
    contDiffOn_const
  exact hscalar.smul hconstk

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space M] [T2Space (TangentBundle I M)] in
private lemma deriv_chartContraction_constArg_along (g : SmoothRiemannianMetric I M) (p : M)
    {x s : ℝ → E} {e xu su : E} {x₀ : E}
    (hx₀ : x₀ ∈ interior (extChartAt I p).target)
    (hx₀eq : x 0 = x₀) (hx : HasDerivAt x xu 0) (hs : HasDerivAt s su 0) :
    deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p e (s t) (x t)) 0 =
      (fderiv ℝ (fun y : E => chartChristoffelContraction (I := I) g p e (s 0) y) x₀) xu +
      chartChristoffelContraction (I := I) g p e su x₀ := by
  classical
  set H : E × E → E := fun z => chartChristoffelContraction (I := I) g p e z.2 z.1 with hH
  have hcd : ContDiffOn ℝ 1 H ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) := by
    simpa [hH] using chartChristoffelContraction_constArg_contDiffOn (I := I) g p e
  have hmem : (x₀, s 0) ∈ (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) :=
    ⟨hx₀, Set.mem_univ _⟩
  have hopen : IsOpen ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :=
    isOpen_interior.prod isOpen_univ
  have hdOn : DifferentiableOn ℝ H
      ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :=
    hcd.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hHd : HasFDerivAt H (fderiv ℝ H (x₀, s 0)) (x₀, s 0) :=
    ((hdOn (x₀, s 0) hmem).differentiableAt (hopen.mem_nhds hmem)).hasFDerivAt
  let f : ℝ → E × E := fun t => (x t, s t)
  have hxys : HasDerivAt f (xu, su) 0 := by
    simpa [f] using (hx.prodMk hs)
  have hHd' : HasFDerivAt H (fderiv ℝ H (x₀, s 0)) (f 0) := by
    simpa [f, hx₀eq] using hHd
  have hcompF : HasFDerivAt (fun t : ℝ => H (f t))
      ((fderiv ℝ H (x₀, s 0)).comp (ContinuousLinearMap.toSpanSingleton ℝ (xu, su))) 0 :=
    hHd'.comp 0 hxys.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => H (f t))
      ((fderiv ℝ H (x₀, s 0)) (xu, su)) 0 := by
    simpa using hcompF.hasDerivAt
  have hfun : (fun t : ℝ => chartChristoffelContraction (I := I) g p e (s t) (x t)) =
      fun t : ℝ => H (f t) := by
    funext t
    rfl
  rw [hfun]
  rw [hcomp.deriv]
  have hu : (fderiv ℝ H (x₀, s 0)) (xu, 0) =
      (fderiv ℝ (fun y : E => H (y, s 0)) x₀) xu := by
    have hι : HasFDerivAt (fun y : E => (y, s 0))
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E)) x₀ := by
      have h1 : HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℝ E) x₀ :=
        (ContinuousLinearMap.id ℝ E).hasFDerivAt
      have h2 : HasFDerivAt (fun _ : E => s 0) (0 : E →L[ℝ] E) x₀ :=
        hasFDerivAt_const (c := s 0) (x := x₀)
      exact h1.prodMk h2
    have hfc : fderiv ℝ (fun y : E => H (y, s 0)) x₀ =
        (fderiv ℝ H (x₀, s 0)).comp (fderiv ℝ (fun y : E => (y, s 0)) x₀) := by
      have h1 : DifferentiableAt ℝ H (x₀, s 0) := hHd.differentiableAt
      have h2 : DifferentiableAt ℝ (fun y : E => (y, s 0)) x₀ := hι.differentiableAt
      rw [← fderiv_comp (x := x₀) h1 h2]
      rfl
    rw [hfc]
    rw [ContinuousLinearMap.comp_apply]
    have hιd : fderiv ℝ (fun y : E => (y, s 0)) x₀ xu = (xu, 0) := by
      simpa using congrArg (fun L : E →L[ℝ] E × E => L xu) hι.fderiv
    rw [hιd]
  have hslice : (fderiv ℝ H (x₀, s 0)) (0, su) =
      fderiv ℝ (fun w : E => H (x₀, w)) (s 0) su := by
    have hι : HasFDerivAt (fun w : E => (x₀, w)) ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)) (s 0) := by
      have h1 : HasFDerivAt (fun _ : E => x₀) (0 : E →L[ℝ] E) (s 0) :=
        hasFDerivAt_const (c := x₀) (x := s 0)
      have h2 : HasFDerivAt (fun w : E => w) (ContinuousLinearMap.id ℝ E) (s 0) :=
        (ContinuousLinearMap.id ℝ E).hasFDerivAt
      exact h1.prodMk h2
    have hfc : fderiv ℝ (fun w : E => H (x₀, w)) (s 0) =
        (fderiv ℝ H (x₀, s 0)).comp (fderiv ℝ (fun w : E => (x₀, w)) (s 0)) := by
      have h1 : DifferentiableAt ℝ H (x₀, s 0) := hHd.differentiableAt
      have h2 : DifferentiableAt ℝ (fun w : E => (x₀, w)) (s 0) := hι.differentiableAt
      rw [← fderiv_comp (x := s 0) h1 h2]
      rfl
    rw [hfc]
    rw [ContinuousLinearMap.comp_apply]
    have hιd : fderiv ℝ (fun w : E => (x₀, w)) (s 0) su = (0, su) := by
      simpa using congrArg (fun L : E →L[ℝ] E × E => L su) hι.fderiv
    rw [hιd]
  have hv : (fderiv ℝ H (x₀, s 0)) (0, su) =
      chartChristoffelContraction (I := I) g p e su x₀ := by
    rw [hslice]
    have hlin : (fun w : E => H (x₀, w)) = chartChristoffelContractionRightCLM (I := I) g p e x₀ := by
      funext w
      rfl
    rw [hlin]
    have hld : fderiv ℝ (chartChristoffelContractionRightCLM (I := I) g p e x₀) (s 0) =
        chartChristoffelContractionRightCLM (I := I) g p e x₀ :=
      (chartChristoffelContractionRightCLM (I := I) g p e x₀).hasFDerivAt.fderiv
    rw [hld]
    exact chartChristoffelContractionRightCLM_apply (I := I) g p e x₀ su
  have hsplit : (fderiv ℝ H (x₀, s 0)) (xu, su) =
      (fderiv ℝ H (x₀, s 0)) (xu, 0) + (fderiv ℝ H (x₀, s 0)) (0, su) := by
    have hlin1 : (xu, su) = (xu, 0) + (0, su) := by ext <;> simp
    rw [hlin1]
    exact map_add (fderiv ℝ H (x₀, s 0)) (xu, 0) (0, su)
  rw [hsplit, hu, hv]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space M] [T2Space (TangentBundle I M)] in
private lemma chartChristoffelContraction_joint_contDiffOn (g : SmoothRiemannianMetric I M)
    (α : M) :
    ContDiffOn ℝ 1
      (fun z : E × E × E => chartChristoffelContraction (I := I) g α z.2.1 z.2.2 z.1)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) := by
  classical
  have hle : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ (⊤ : ℕ∞))
  have hfst : ContDiff ℝ 1 (fun z : E × E × E => z.1) :=
    (contDiff_fst (𝕜 := ℝ) (E := E) (F := E × E)).of_le hle
  have hproj21 : ContDiff ℝ 1 (fun z : E × E × E => z.2.1) := by
    have h1 : ContDiff ℝ ∞ (Prod.snd : E × (E × E) → E × E) :=
      contDiff_snd (𝕜 := ℝ) (E := E) (F := E × E)
    have h2 : ContDiff ℝ ∞ (Prod.fst : E × E → E) :=
      contDiff_fst (𝕜 := ℝ) (E := E) (F := E)
    exact (h2.comp h1).of_le hle
  have hproj22 : ContDiff ℝ 1 (fun z : E × E × E => z.2.2) := by
    have h1 : ContDiff ℝ ∞ (Prod.snd : E × (E × E) → E × E) :=
      contDiff_snd (𝕜 := ℝ) (E := E) (F := E × E)
    have h2 : ContDiff ℝ ∞ (Prod.snd : E × E → E) :=
      contDiff_snd (𝕜 := ℝ) (E := E) (F := E)
    exact (h2.comp h1).of_le hle
  unfold chartChristoffelContraction
  refine ContDiffOn.sum (fun k _ => ?_)
  have hscalar : ContDiffOn ℝ 1
      (fun z : E × E × E =>
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g α i j k z.1 *
            chartCoord (E := E) i z.2.1 * chartCoord (E := E) j z.2.2)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) := by
    refine ContDiffOn.sum (fun i _ => ?_)
    refine ContDiffOn.sum (fun j _ => ?_)
    have hΓ : ContDiffOn ℝ 1
        (fun z : E × E × E => chartChristoffel (I := I) g α i j k z.1)
        ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) := by
      have hbase : ContDiffOn ℝ ∞ (chartChristoffel (I := I) g α i j k)
          (interior (extChartAt I α).target) :=
        chartChristoffel_contDiffOn_interior (I := I) g α i j k
      have hmapsto : MapsTo (fun z : E × E × E => z.1)
          ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E))
          (interior (extChartAt I α).target) := fun _ hp => hp.1
      exact (hbase.of_le hle).comp hfst.contDiffOn hmapsto
    have hCLM_i : ContDiff ℝ 1 (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap) :=
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap.contDiff.of_le hle
    have hCLM_j : ContDiff ℝ 1 (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap) :=
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap.contDiff.of_le hle
    have hvi : ContDiffOn ℝ 1
        (fun z : E × E × E => chartCoord (E := E) i z.2.1)
        ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
      (hCLM_i.comp hproj21).contDiffOn
    have hwj : ContDiffOn ℝ 1
        (fun z : E × E × E => chartCoord (E := E) j z.2.2)
        ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
      (hCLM_j.comp hproj22).contDiffOn
    exact (hΓ.mul hvi).mul hwj
  have hconstk : ContDiffOn ℝ 1
      (fun _ : E × E × E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
    contDiffOn_const
  exact hscalar.smul hconstk

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space M] [T2Space (TangentBundle I M)] in
private lemma deriv_chartChristoffelContraction_along (g : SmoothRiemannianMetric I M) (p : M)
    {x u s : ℝ → E} {u0 xu xuu su : E} {x₀ : E}
    (hx₀ : x₀ ∈ interior (extChartAt I p).target)
    (hx₀eq : x 0 = x₀) (hu0 : u 0 = u0)
    (hx : HasDerivAt x xu 0) (hu : HasDerivAt u xuu 0) (hs : HasDerivAt s su 0) :
    deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p (u t) (s t) (x t)) 0 =
      (fderiv ℝ (fun y : E => chartChristoffelContraction (I := I) g p u0 (s 0) y) x₀) xu +
      chartChristoffelContraction (I := I) g p xuu (s 0) x₀ +
      chartChristoffelContraction (I := I) g p u0 su x₀ := by
  classical
  set H : E × E × E → E := fun z => chartChristoffelContraction (I := I) g p z.2.1 z.2.2 z.1 with hH
  set P : E × E × E := (x₀, (u0, s 0)) with hP
  have hcd : ContDiffOn ℝ 1 H
      ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) := by
    simpa [hH] using chartChristoffelContraction_joint_contDiffOn (I := I) g p
  have hmem : P ∈ (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E) := by
    rw [hP]
    exact ⟨hx₀, Set.mem_univ _, Set.mem_univ _⟩
  have hopen : IsOpen ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
    isOpen_interior.prod (isOpen_univ.prod isOpen_univ)
  have hdOn : DifferentiableOn ℝ H
      ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
    hcd.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hHd : HasFDerivAt H (fderiv ℝ H P) P :=
    ((hdOn P hmem).differentiableAt (hopen.mem_nhds hmem)).hasFDerivAt
  let f : ℝ → E × E × E := fun t => (x t, (u t, s t))
  have hf : HasDerivAt f (xu, (xuu, su)) 0 := by
    simpa [f] using (hx.prodMk (hu.prodMk hs))
  have hHd' : HasFDerivAt H (fderiv ℝ H P) (f 0) := by
    simpa [f, hP, hx₀eq, hu0] using hHd
  have hcompF : HasFDerivAt (fun t : ℝ => H (f t))
      ((fderiv ℝ H P).comp (ContinuousLinearMap.toSpanSingleton ℝ (xu, (xuu, su)))) 0 :=
    hHd'.comp 0 hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => H (f t))
      ((fderiv ℝ H P) (xu, (xuu, su))) 0 := by
    simpa using hcompF.hasDerivAt
  have hfun : (fun t : ℝ => chartChristoffelContraction (I := I) g p (u t) (s t) (x t)) =
      fun t : ℝ => H (f t) := by
    funext t
    rfl
  rw [hfun]
  rw [hcomp.deriv]
  have hs1 : (fderiv ℝ H P) (xu, 0, 0) =
      (fderiv ℝ (fun y : E => H (y, (u0, s 0))) x₀) xu := by
    have hι : HasFDerivAt (fun y : E => (y, (u0, s 0)))
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E × E)) x₀ := by
      have h1 : HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℝ E) x₀ :=
        (ContinuousLinearMap.id ℝ E).hasFDerivAt
      have h2 : HasFDerivAt (fun _ : E => (u0, s 0)) (0 : E →L[ℝ] E × E) x₀ :=
        hasFDerivAt_const (c := (u0, s 0)) (x := x₀)
      exact h1.prodMk h2
    have hfc : fderiv ℝ (fun y : E => H (y, (u0, s 0))) x₀ =
        (fderiv ℝ H P).comp (fderiv ℝ (fun y : E => (y, (u0, s 0))) x₀) := by
      have h1 : DifferentiableAt ℝ H P := hHd.differentiableAt
      have h2 : DifferentiableAt ℝ (fun y : E => (y, (u0, s 0))) x₀ := hι.differentiableAt
      rw [← fderiv_comp (x := x₀) h1 h2]
      rfl
    rw [hfc]
    rw [ContinuousLinearMap.comp_apply]
    have hιd : fderiv ℝ (fun y : E => (y, (u0, s 0))) x₀ xu = (xu, (0, 0)) := by
      have h := congrArg (fun L : E →L[ℝ] E × (E × E) => L xu) hι.fderiv
      change fderiv ℝ (fun y : E => (y, (u0, s 0))) x₀ xu = (xu, (0, 0)) at h
      exact h
    rw [hιd]
  have hs2slice : (fderiv ℝ H P) (0, xuu, 0) =
      fderiv ℝ (fun v : E => H (x₀, (v, s 0))) u0 xuu := by
    have hι : HasFDerivAt (fun v : E => (x₀, (v, s 0)))
        ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E))) u0 := by
      have h1 : HasFDerivAt (fun _ : E => x₀) (0 : E →L[ℝ] E) u0 :=
        hasFDerivAt_const (c := x₀) (x := u0)
      have h2 : HasFDerivAt (fun v : E => (v, s 0)) ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E)) u0 := by
        have h2a : HasFDerivAt (fun v : E => v) (ContinuousLinearMap.id ℝ E) u0 :=
          (ContinuousLinearMap.id ℝ E).hasFDerivAt
        have h2b : HasFDerivAt (fun _ : E => s 0) (0 : E →L[ℝ] E) u0 :=
          hasFDerivAt_const (c := s 0) (x := u0)
        exact h2a.prodMk h2b
      exact h1.prodMk h2
    have hfc : fderiv ℝ (fun v : E => H (x₀, (v, s 0))) u0 =
        (fderiv ℝ H P).comp (fderiv ℝ (fun v : E => (x₀, (v, s 0))) u0) := by
      have h1 : DifferentiableAt ℝ H P := hHd.differentiableAt
      have h2 : DifferentiableAt ℝ (fun v : E => (x₀, (v, s 0))) u0 := hι.differentiableAt
      rw [← fderiv_comp (x := u0) h1 h2]
      rfl
    rw [hfc]
    rw [ContinuousLinearMap.comp_apply]
    have hιd : fderiv ℝ (fun v : E => (x₀, (v, s 0))) u0 xuu = (0, (xuu, 0)) := by
      simpa using congrArg (fun L : E →L[ℝ] E × (E × E) => L xuu) hι.fderiv
    rw [hιd]
  have hs2 : (fderiv ℝ H P) (0, xuu, 0) =
      chartChristoffelContraction (I := I) g p xuu (s 0) x₀ := by
    rw [hs2slice]
    have hlin : (fun v : E => H (x₀, (v, s 0))) =
        chartChristoffelContractionRightCLM (I := I) g p (s 0) x₀ := by
      funext v
      rw [hH]
      change chartChristoffelContraction (I := I) g p v (s 0) x₀ = _
      rw [chartChristoffelContractionRightCLM_apply]
      exact (chartChristoffelContraction_symm (I := I) g p v (s 0) x₀)
    rw [hlin]
    have hld : fderiv ℝ (chartChristoffelContractionRightCLM (I := I) g p (s 0) x₀) u0 =
        chartChristoffelContractionRightCLM (I := I) g p (s 0) x₀ :=
      (chartChristoffelContractionRightCLM (I := I) g p (s 0) x₀).hasFDerivAt.fderiv
    rw [hld]
    rw [chartChristoffelContractionRightCLM_apply]
    exact (chartChristoffelContraction_symm (I := I) g p xuu (s 0) x₀).symm
  have hs3slice : (fderiv ℝ H P) (0, 0, su) =
      fderiv ℝ (fun w : E => H (x₀, (u0, w))) (s 0) su := by
    have hι : HasFDerivAt (fun w : E => (x₀, (u0, w)))
        ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))) (s 0) := by
      have h1 : HasFDerivAt (fun _ : E => x₀) (0 : E →L[ℝ] E) (s 0) :=
        hasFDerivAt_const (c := x₀) (x := s 0)
      have h2 : HasFDerivAt (fun w : E => (u0, w)) ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)) (s 0) := by
        have h2a : HasFDerivAt (fun _ : E => u0) (0 : E →L[ℝ] E) (s 0) :=
          hasFDerivAt_const (c := u0) (x := s 0)
        have h2b : HasFDerivAt (fun w : E => w) (ContinuousLinearMap.id ℝ E) (s 0) :=
          (ContinuousLinearMap.id ℝ E).hasFDerivAt
        exact h2a.prodMk h2b
      exact h1.prodMk h2
    have hfc : fderiv ℝ (fun w : E => H (x₀, (u0, w))) (s 0) =
        (fderiv ℝ H P).comp (fderiv ℝ (fun w : E => (x₀, (u0, w))) (s 0)) := by
      have h1 : DifferentiableAt ℝ H P := hHd.differentiableAt
      have h2 : DifferentiableAt ℝ (fun w : E => (x₀, (u0, w))) (s 0) := hι.differentiableAt
      rw [← fderiv_comp (x := s 0) h1 h2]
      rfl
    rw [hfc]
    rw [ContinuousLinearMap.comp_apply]
    have hιd : fderiv ℝ (fun w : E => (x₀, (u0, w))) (s 0) su = (0, (0, su)) := by
      simpa using congrArg (fun L : E →L[ℝ] E × (E × E) => L su) hι.fderiv
    rw [hιd]
  have hs3 : (fderiv ℝ H P) (0, 0, su) =
      chartChristoffelContraction (I := I) g p u0 su x₀ := by
    rw [hs3slice]
    have hlin : (fun w : E => H (x₀, (u0, w))) = chartChristoffelContractionRightCLM (I := I) g p u0 x₀ := by
      funext w
      rfl
    rw [hlin]
    have hld : fderiv ℝ (chartChristoffelContractionRightCLM (I := I) g p u0 x₀) (s 0) =
        chartChristoffelContractionRightCLM (I := I) g p u0 x₀ :=
      (chartChristoffelContractionRightCLM (I := I) g p u0 x₀).hasFDerivAt.fderiv
    rw [hld]
    rw [chartChristoffelContractionRightCLM_apply]
  have hsplit : (fderiv ℝ H P) (xu, (xuu, su)) =
      (fderiv ℝ H P) (xu, 0, 0) + (fderiv ℝ H P) (0, xuu, 0) +
        (fderiv ℝ H P) (0, 0, su) := by
    have hsum : (xu, (xuu, su)) = (xu, (0, 0)) + (0, (xuu, 0)) + (0, (0, su)) := by
      simp
    rw [hsum]
    rw [map_add, map_add]
  rw [hsplit, hs1, hs2, hs3]

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
private lemma radialTransportSection_chartE_contDiffOn2 (g : SmoothRiemannianMetric I M) (p : M)
    (η₀ : TangentSpace I p)
    (hη : ContMDiffAt I I.tangent (∞ : WithTop ℕ∞)
      (T% (radialTransportSection (I := I) g p η₀)) p) :
    ∃ U : Set E, U ∈ 𝓝 (extChartAt I p p) ∧
      ContDiffOn ℝ 2
        (chartESectionRepr (I := I) p (radialTransportSection (I := I) g p η₀) ∘
          (extChartAt I p).symm) U := by
  classical
  set σ : Π y : M, TangentSpace I y := radialTransportSection (I := I) g p η₀ with hσ
  have hη2 : ContMDiffAt I I.tangent 2 (T% σ) p := by
    simpa [hσ] using (hη.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞))))
  have hsrc : p ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_chart_source H p
  have hchart2 : ContMDiffAt I 𝓘(ℝ, E) 2 (chartESectionRepr (I := I) p σ) p :=
    (contMDiffAt_section_iff_chartE I p σ hsrc).mp hη2
  have hsymmAt : ContMDiffAt 𝓘(ℝ, E) I 2 (extChartAt I p).symm (extChartAt I p p) := by
    have hsrc' : (extChartAt I p p) ∈ (extChartAt I p).target :=
      (extChartAt I p).map_source (by rw [extChartAt_source]; exact mem_chart_source H p)
    have htarget_nhd : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) :=
      (OpenPartialHomeomorph.isOpen_extend_target (I := I) (f := chartAt H p)).mem_nhds hsrc'
    exact (contMDiffOn_extChartAt_symm (I := I) (n := 2) (x := p)).contMDiffAt htarget_nhd
  have hchart2' : ContMDiffAt I 𝓘(ℝ, E) 2 (chartESectionRepr (I := I) p σ)
      ((extChartAt I p).symm ((extChartAt I p) p)) := by
    simpa [extChartAt_to_inv] using hchart2
  have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2
      (chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm) (extChartAt I p p) :=
    hchart2'.comp (extChartAt I p p) hsymmAt
  have hcdAt : ContDiffAt ℝ 2
      (chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm) (extChartAt I p p) :=
    (contMDiffAt_iff_contDiffAt.mp hcomp)
  obtain ⟨U, hU, hcdOn⟩ := hcdAt.contDiffOn le_rfl (by simp)
  exact ⟨U, hU, hcdOn⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  [T2Space M] in
private lemma deriv_clm_apply_u_zero {L : ℝ → E →L[ℝ] E} {u : ℝ → E} {u' : E}
    (hL : DifferentiableAt ℝ L 0) (hu : HasDerivAt u u' 0) (hu0 : u 0 = 0) :
    deriv (fun t : ℝ => (L t) (u t)) 0 = (L 0) u' := by
  have hLF : HasFDerivAt L (fderiv ℝ L 0) 0 := hL.hasFDerivAt
  have hcompF : HasFDerivAt (fun t : ℝ => (L t) (u t))
      ((L 0).comp (ContinuousLinearMap.toSpanSingleton ℝ u') + (fderiv ℝ L 0).flip (u 0)) 0 :=
    hLF.clm_apply hu.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => (L t) (u t))
      (((L 0).comp (ContinuousLinearMap.toSpanSingleton ℝ u') + (fderiv ℝ L 0).flip (u 0)) 1) 0 :=
    hcompF.hasDerivAt
  rw [hcomp.deriv]
  rw [hu0]
  simp

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  [T2Space M] in
private lemma deriv_fderiv_apply_along {f : E → E} {x : ℝ → E} {e xu : E} {x₀ : E}
    (hx₀ : x 0 = x₀) (hx : HasDerivAt x xu 0)
    (hf : DifferentiableAt ℝ (fun y : E => fderiv ℝ f y) x₀) :
    deriv (fun t : ℝ => fderiv ℝ f (x t) e) 0 =
      (fderiv ℝ (fun y : E => fderiv ℝ f y) x₀) xu e := by
  have hg : HasFDerivAt (fun y : E => fderiv ℝ f y e)
      ((fderiv ℝ (fun y : E => fderiv ℝ f y) x₀).flip e) x₀ := by
    have hc := hf.hasFDerivAt
    have hu : HasFDerivAt (fun _ : E => e) (0 : E →L[ℝ] E) x₀ :=
      hasFDerivAt_const (c := e) (x := x₀)
    simpa using hc.clm_apply hu
  have hg' : HasFDerivAt (fun y : E => fderiv ℝ f y e)
      ((fderiv ℝ (fun y : E => fderiv ℝ f y) x₀).flip e) (x 0) := by
    simpa [hx₀] using hg
  have hd := (hg'.comp 0 hx.hasFDerivAt).hasDerivAt
  have hfun : (fun t : ℝ => fderiv ℝ f (x t) e) =
      (fun y : E => fderiv ℝ f y e) ∘ x := by
    funext t
    rfl
  rw [hfun, hd.deriv]
  simp

omit [NeZero (Module.finrank ℝ E)] in
private lemma radialTransportSection_chartDirSecondDerivAlongRadial_zero
    (g : SmoothRiemannianMetric I M) (p : M) (η₀ : TangentSpace I p)
    {X : TangentSpace I p} (hX : ‖(X : E)‖ < radialRadius (I := I) g p)
    (hη : ContMDiffAt I I.tangent (∞ : WithTop ℕ∞)
      (T% (radialTransportSection (I := I) g p η₀)) p) :
    deriv (fun t : ℝ =>
      (fderiv ℝ (chartESectionRepr (I := I) p (radialTransportSection (I := I) g p η₀) ∘
          (extChartAt I p).symm) (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • X)) t))
        (X : E) +
      chartChristoffelContraction (I := I) g p (X : E)
        (chartESectionRepr (I := I) p (radialTransportSection (I := I) g p η₀)
          (expMap (I := I) g p (t • X)))
        (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • X)) t)) 0 = 0 := by
  classical
  set σ : Π y : M, TangentSpace I y := radialTransportSection (I := I) g p η₀ with hσ
  set γ : ℝ → M := fun s => expMap (I := I) g p (s • X) with hγ
  set f : E → E := chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm with hf
  set xcrv : ℝ → E := fun t => chartCurve (I := I) p γ t with hxcrv_def
  set sec : ℝ → E := fun t => f (xcrv t) with hsec_def
  set x₀ : E := xcrv 0 with hx₀_def
  set v : E := (X : E) with hv_def
  have hxcrv0 : xcrv 0 = x₀ := rfl
  have hγ0 : γ 0 = p := by
    rw [hγ]
    exact radialCurve_zero (I := I) g p X
  have hx₀_eq : x₀ = extChartAt I p p := by
    rw [hx₀_def, hxcrv_def]
    change chartCurve (I := I) p γ 0 = extChartAt I p p
    rw [chartCurve_def, hγ0]
  have hx₀_int : x₀ ∈ interior (extChartAt I p).target := by
    rw [hx₀_eq]
    exact extChartAt_target_subset_interior_of_boundaryless (I := I) p
      ((extChartAt I p).map_source (by rw [extChartAt_source]; exact mem_chart_source H p))
  have hxcd : ContDiffOn ℝ 2 xcrv {s : ℝ | ‖s • (X : E)‖ < expMapC2Radius (I := I) g p} := by
    rw [hxcrv_def, hγ]
    exact radialCurve_chartCurve_contDiffOn (I := I) g p (v := X)
  have hdom_nhd : {s : ℝ | ‖s • (X : E)‖ < expMapC2Radius (I := I) g p} ∈ 𝓝 0 := by
    have h0 : ‖(0 : ℝ) • (X : E)‖ < expMapC2Radius (I := I) g p := by
      rw [zero_smul, norm_zero]
      exact expMapC2Radius_pos (I := I) g p
    exact (radialCurve_domain_isOpen (I := I) g p X).mem_nhds h0
  have hxcdAt : ContDiffAt ℝ 2 xcrv 0 := hxcd.contDiffAt hdom_nhd
  have hx' : HasDerivAt xcrv v 0 := by
    have hd : deriv xcrv 0 = v := by
      rw [hxcrv_def, hγ, hv_def]
      exact radialCurve_chartCurve_deriv_zero (I := I) g p X
    have hdx : HasDerivAt xcrv (deriv xcrv 0) 0 :=
      (hxcdAt.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasDerivAt
    simpa [hd] using hdx
  have hησ : ContMDiffAt I I.tangent (∞ : WithTop ℕ∞) (T% σ) p := by
    simpa [hσ] using hη
  obtain ⟨U, hU, hfcd⟩ := radialTransportSection_chartE_contDiffOn2 (I := I) g p η₀ hη
  obtain ⟨V, hVU, hV_open, hx₀V⟩ := _root_.mem_nhds_iff.mp hU
  have hfcdV : ContDiffOn ℝ 2 f V := hfcd.mono hVU
  have hfdV : ContDiffOn ℝ 1 (fderiv ℝ f) V :=
    ContDiffOn.fderiv_of_isOpen hfcdV hV_open (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ (2 : WithTop ℕ∞))
  have hx₀V' : x₀ ∈ V := by simpa [hx₀_eq] using hx₀V
  have hfdAt : DifferentiableAt ℝ (fun y : E => fderiv ℝ f y) x₀ :=
    (hfdV.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0) x₀ hx₀V').differentiableAt
      (hV_open.mem_nhds hx₀V')
  have hx'' : HasDerivAt (deriv xcrv) (deriv (deriv xcrv) 0) 0 := by
    obtain ⟨xd, ⟨u, hu, hfd⟩, hxd_cd⟩ :=
      (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := 1)).mp hxcdAt
    have hxd_cd1 : ContDiffAt ℝ 1 (fun t : ℝ => (xd t) (1 : ℝ)) 0 :=
      hxd_cd.clm_apply (contDiffAt_const (c := (1 : ℝ)) (x := 0))
    have hderiv_eq : (deriv xcrv) =ᶠ[𝓝 0] (fun t : ℝ => (xd t) (1 : ℝ)) := by
      filter_upwards [hu] with t ht
      have hfdAt_t := hfd t ht
      have hfdr : fderiv ℝ xcrv t = xd t := hfdAt_t.fderiv
      rw [show deriv xcrv t = (fderiv ℝ xcrv t) (1 : ℝ) from rfl]
      rw [hfdr]
    have hderiv_cd : ContDiffAt ℝ 1 (deriv xcrv) 0 :=
      hxd_cd1.congr_of_eventuallyEq hderiv_eq
    exact (hderiv_cd.differentiableAt_one).hasDerivAt
  have hsrc_γ : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, γ t ∈ (extChartAt I p).source := by
    intro t ht
    rw [hγ, extChartAt_source]
    simpa using (radialCurve_mem_chartAt_source_of_lt_radialRadius (I := I) g p hX
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hODE : ∀ᶠ t in 𝓝 0,
      HasDerivAt sec (- chartChristoffelContraction (I := I) g p (deriv xcrv t) (sec t) (xcrv t)) t := by
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    have hODE_t := radialTransportSection_chartRep_hasDerivAt (I := I) g p hX η₀ ht
    have hfun : (fun u : ℝ => chartESectionRepr (I := I) p σ (expMap (I := I) g p (u • X))) =ᶠ[𝓝 t]
        sec := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      rw [hsec_def]
      rw [hf]
      congr 1
      rw [hxcrv_def]
      change expMap (I := I) g p (u • X) = (extChartAt I p).symm (chartCurve (I := I) p γ u)
      rw [chartCurve_def]
      rw [(extChartAt I p).left_inv (hsrc_γ u hu)]
    have hval : chartESectionRepr (I := I) p σ (expMap (I := I) g p (t • X)) = sec t :=
      hfun.eq_of_nhds
    have hODE_t' : HasDerivAt sec
        (- chartChristoffelContraction (I := I) g p (deriv (chartCurve (I := I) p γ) t)
          (sec t) (chartCurve (I := I) p γ t)) t := by
      have h1 : HasDerivAt sec
          (- chartChristoffelContraction (I := I) g p (deriv (chartCurve (I := I) p γ) t)
            (chartESectionRepr (I := I) p σ (expMap (I := I) g p (t • X)))
            (chartCurve (I := I) p γ t)) t :=
        hODE_t.congr_of_eventuallyEq hfun.symm
      rw [hval] at h1
      exact h1
    rw [hxcrv_def]
    exact hODE_t'
  have hODE_at0 : HasDerivAt sec (- chartChristoffelContraction (I := I) g p v (sec 0) x₀) 0 := by
    have h' := hODE.self_of_nhds
    rw [hx'.deriv] at h'
    simpa [hx₀_def] using h'
  have hs' : deriv sec 0 = - chartChristoffelContraction (I := I) g p v (sec 0) x₀ := hODE_at0.deriv
  have hODE_at0' : HasDerivAt sec (deriv sec 0) 0 := by
    rw [hs']
    exact hODE_at0
  have hL : DifferentiableAt ℝ (fun t : ℝ => fderiv ℝ f (xcrv t)) 0 := by
    have h1 : DifferentiableAt ℝ (fun y : E => fderiv ℝ f y) x₀ := hfdAt
    have h2 : DifferentiableAt ℝ xcrv 0 := hx'.differentiableAt
    have h := h1.comp (f := xcrv) 0 h2
    change DifferentiableAt ℝ (fun t : ℝ => fderiv ℝ f (xcrv t)) 0 at h
    exact h
  have hAv : DifferentiableAt ℝ (fun t : ℝ => fderiv ℝ f (xcrv t) v) 0 :=
    (hL.clm_apply (differentiableAt_const (x := 0) (c := v)))
  have hA' : deriv (fun t : ℝ => fderiv ℝ f (xcrv t) v) 0 =
      (fderiv ℝ (fun y : E => fderiv ℝ f y) x₀) v v := by
    exact deriv_fderiv_apply_along (f := f) (x := xcrv) (e := v) (xu := v)
      (by rfl) hx' hfdAt
  have hB' : deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) 0 =
      (fderiv ℝ (fun y : E => chartChristoffelContraction (I := I) g p v (sec 0) y) x₀) v +
        chartChristoffelContraction (I := I) g p v (deriv sec 0) x₀ := by
    exact deriv_chartContraction_constArg_along (I := I) g p (x := xcrv) (s := sec) (e := v)
      (xu := v) (su := deriv sec 0) hx₀_int (by rfl) hx' hODE_at0'
  let u : ℝ → E := fun t => deriv xcrv t - v
  have hu0 : u 0 = 0 := by
    unfold u
    rw [hx'.deriv]
    simp
  have hu' : HasDerivAt u (deriv (deriv xcrv) 0) 0 := by
    have hsub : HasDerivAt (deriv xcrv - fun _ : ℝ => v) (deriv (deriv xcrv) 0) 0 := by
      simpa [sub_zero] using (hx''.sub (hasDerivAt_const (x := 0) (c := v)))
    exact hsub
  have hM' : deriv (fun t : ℝ => fderiv ℝ f (xcrv t) (u t)) 0 =
      (fderiv ℝ f x₀) (deriv (deriv xcrv) 0) := by
    simpa [u] using deriv_clm_apply_u_zero (L := fun t : ℝ => fderiv ℝ f (xcrv t))
      (u := u) (u' := deriv (deriv xcrv) 0) hL hu' hu0
  have hL' : deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p (u t) (sec t) (xcrv t)) 0 =
      chartChristoffelContraction (I := I) g p (deriv (deriv xcrv) 0) (sec 0) x₀ := by
    have hC := deriv_chartChristoffelContraction_along (I := I) g p (x := xcrv) (u := u) (s := sec)
      (u0 := 0) (xu := v) (xuu := deriv (deriv xcrv) 0) (su := deriv sec 0)
      hx₀_int (by rfl) hu0 hx' hu' hODE_at0'
    have h1 : (fderiv ℝ (fun y : E => chartChristoffelContraction (I := I) g p 0 (sec 0) y) x₀) 0 = 0 := by
      have hfun : (fun y : E => chartChristoffelContraction (I := I) g p 0 (sec 0) y) =
          fun _ : E => (0 : E) := by
        funext y
        rw [chartChristoffelContraction_zero_left]
      rw [hfun]
      simp
    have h3 : chartChristoffelContraction (I := I) g p 0 (deriv sec 0) x₀ = 0 :=
      chartChristoffelContraction_zero_left (I := I) g p (deriv sec 0) x₀
    simpa [h1, h3] using hC
  have hBd : DifferentiableAt ℝ (fun t : ℝ => chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) 0 := by
    have hcd : ContDiffOn ℝ 1 (fun z : E × E => chartChristoffelContraction (I := I) g p v z.2 z.1)
        ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :=
      chartChristoffelContraction_constArg_contDiffOn (I := I) g p v
    have hmem : (x₀, sec 0) ∈ (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) :=
      ⟨hx₀_int, Set.mem_univ _⟩
    have hopen : IsOpen ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :=
      isOpen_interior.prod isOpen_univ
    have hdOn : DifferentiableOn ℝ (fun z : E × E => chartChristoffelContraction (I := I) g p v z.2 z.1)
        ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :=
      hcd.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    have hHd : DifferentiableAt ℝ (fun z : E × E => chartChristoffelContraction (I := I) g p v z.2 z.1)
        (xcrv 0, sec 0) := by
      rw [hxcrv0]
      exact (hdOn (x₀, sec 0) hmem).differentiableAt (hopen.mem_nhds hmem)
    have hxy : DifferentiableAt ℝ (fun t : ℝ => (xcrv t, sec t)) 0 :=
      (hx'.differentiableAt.prodMk (hODE_at0.differentiableAt))
    have hc := hHd.comp (f := fun t : ℝ => (xcrv t, sec t)) 0 hxy
    change DifferentiableAt ℝ
      (fun t : ℝ => chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) 0 at hc
    exact hc
  have hLd : DifferentiableAt ℝ (fun t : ℝ => chartChristoffelContraction (I := I) g p (u t) (sec t) (xcrv t)) 0 := by
    have hcd : ContDiffOn ℝ 1
        (fun z : E × E × E => chartChristoffelContraction (I := I) g p z.2.1 z.2.2 z.1)
        ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
      chartChristoffelContraction_joint_contDiffOn (I := I) g p
    have hmem : (x₀, (0, sec 0)) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E) :=
      ⟨hx₀_int, Set.mem_univ _, Set.mem_univ _⟩
    have hopen : IsOpen
        ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
      isOpen_interior.prod (isOpen_univ.prod isOpen_univ)
    have hdOn : DifferentiableOn ℝ
        (fun z : E × E × E => chartChristoffelContraction (I := I) g p z.2.1 z.2.2 z.1)
        ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
      hcd.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    have hHd : DifferentiableAt ℝ
        (fun z : E × E × E => chartChristoffelContraction (I := I) g p z.2.1 z.2.2 z.1)
        (xcrv 0, (u 0, sec 0)) := by
      rw [hxcrv0, hu0]
      exact (hdOn (x₀, (0, sec 0)) hmem).differentiableAt (hopen.mem_nhds hmem)
    have hxyu : DifferentiableAt ℝ (fun t : ℝ => (xcrv t, (u t, sec t))) 0 :=
      (hx'.differentiableAt.prodMk (hu'.differentiableAt.prodMk (hODE_at0.differentiableAt)))
    have hc := hHd.comp (f := fun t : ℝ => (xcrv t, (u t, sec t))) 0 hxyu
    change DifferentiableAt ℝ
      (fun t : ℝ => chartChristoffelContraction (I := I) g p (u t) (sec t) (xcrv t)) 0 at hc
    exact hc
  have hCsplit : deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p (deriv xcrv t) (sec t) (xcrv t)) 0 =
      deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) 0 +
        deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p (u t) (sec t) (xcrv t)) 0 := by
    have hfun : (fun t : ℝ => chartChristoffelContraction (I := I) g p (deriv xcrv t) (sec t) (xcrv t)) =
        (fun t : ℝ => chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) +
          (fun t : ℝ => chartChristoffelContraction (I := I) g p (u t) (sec t) (xcrv t)) := by
      funext t
      unfold u
      change chartChristoffelContraction (I := I) g p (deriv xcrv t) (sec t) (xcrv t) =
        chartChristoffelContraction (I := I) g p v (sec t) (xcrv t) +
          chartChristoffelContraction (I := I) g p (deriv xcrv t - v) (sec t) (xcrv t)
      rw [show chartChristoffelContraction (I := I) g p (deriv xcrv t) (sec t) (xcrv t) =
        chartChristoffelContraction (I := I) g p (v + (deriv xcrv t - v)) (sec t) (xcrv t) from by
          congr 1
          abel]
      rw [ChartChristoffel.contraction_add_left (I := I) (v₁ := v) (v₂ := deriv xcrv t - v) (w := sec t)]
    rw [hfun]
    exact deriv_add hBd hLd
  have hDsplit : deriv (fun t : ℝ => fderiv ℝ f (xcrv t) (deriv xcrv t)) 0 =
      deriv (fun t : ℝ => fderiv ℝ f (xcrv t) v) 0 +
        deriv (fun t : ℝ => fderiv ℝ f (xcrv t) (u t)) 0 := by
    have hfun : (fun t : ℝ => fderiv ℝ f (xcrv t) (deriv xcrv t)) =
        (fun t : ℝ => fderiv ℝ f (xcrv t) v) + (fun t : ℝ => fderiv ℝ f (xcrv t) (u t)) := by
      funext t
      unfold u
      change (fderiv ℝ f (xcrv t)) (deriv xcrv t) =
        (fderiv ℝ f (xcrv t)) v + (fderiv ℝ f (xcrv t)) (deriv xcrv t - v)
      rw [map_sub]
      abel
    rw [hfun]
    exact deriv_add hAv (hL.clm_apply hu'.differentiableAt)
  have hD : deriv (deriv sec) 0 = deriv (fun t : ℝ => fderiv ℝ f (xcrv t) (deriv xcrv t)) 0 := by
    have hx_in_V_nhd : {t : ℝ | xcrv t ∈ V} ∈ 𝓝 0 := by
      have hcont : ContinuousAt xcrv 0 := hx'.continuousAt
      exact hcont.preimage_mem_nhds (hV_open.mem_nhds hx₀V')
    have h1 : (fun t : ℝ => deriv sec t) =ᶠ[𝓝 0] (fun t : ℝ => fderiv ℝ f (xcrv t) (deriv xcrv t)) := by
      have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      filter_upwards [isOpen_Ioo.mem_nhds h0, hx_in_V_nhd] with t ht hxtV
      have hderiv_comp : deriv (f ∘ xcrv) t = fderiv ℝ f (xcrv t) (deriv xcrv t) := by
        have hxd : DifferentiableAt ℝ xcrv t := by
          have hs : ‖t • (X : E)‖ < expMapC2Radius (I := I) g p :=
            norm_smul_lt_expMapC2Radius_of_lt_radialRadius (I := I) g p hX
              ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hdom_t : {s : ℝ | ‖s • (X : E)‖ < expMapC2Radius (I := I) g p} ∈ 𝓝 t :=
            (radialCurve_domain_isOpen (I := I) g p X).mem_nhds hs
          have hx2 : ContDiffAt ℝ 2 xcrv t := hxcd.contDiffAt hdom_t
          exact (hx2.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0))
        have hfd_t : DifferentiableAt ℝ f (xcrv t) :=
          (hfcdV.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0) (xcrv t) hxtV).differentiableAt
            (hV_open.mem_nhds hxtV)
        have hfdF : HasFDerivAt f (fderiv ℝ f (xcrv t)) (xcrv t) := hfd_t.hasFDerivAt
        have hcomp : HasDerivAt (f ∘ xcrv) ((fderiv ℝ f (xcrv t)) (deriv xcrv t)) t := by
          simpa using (hfdF.comp_hasDerivAt t hxd.hasDerivAt)
        exact hcomp.deriv
      have hs_eq : deriv sec t = deriv (f ∘ xcrv) t := by
        rw [hsec_def]
        congr 1
      rw [hs_eq, hderiv_comp]
    exact (h1.deriv_eq)
  have hDneg : deriv (deriv sec) 0 = - deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p (deriv xcrv t) (sec t) (xcrv t)) 0 := by
    have h1 : (fun t : ℝ => deriv sec t) =ᶠ[𝓝 0]
        (fun t : ℝ => - chartChristoffelContraction (I := I) g p (deriv xcrv t) (sec t) (xcrv t)) := by
      filter_upwards [hODE] with t ht
      exact ht.deriv
    have h2 : deriv (deriv sec) 0 = deriv (fun t : ℝ =>
        - chartChristoffelContraction (I := I) g p (deriv xcrv t) (sec t) (xcrv t)) 0 := h1.deriv_eq
    rw [h2]
    rw [show (fun t : ℝ => - chartChristoffelContraction (I := I) g p (deriv xcrv t) (sec t) (xcrv t)) =
        (- fun t : ℝ => chartChristoffelContraction (I := I) g p (deriv xcrv t) (sec t) (xcrv t)) from rfl]
    exact deriv.neg
  have hT : deriv (fun t : ℝ =>
      fderiv ℝ f (xcrv t) v +
        chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) 0 =
      deriv (fun t : ℝ => fderiv ℝ f (xcrv t) v) 0 +
        deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) 0 := by
    have hfun : (fun t : ℝ => fderiv ℝ f (xcrv t) v +
          chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) =
        (fun t : ℝ => fderiv ℝ f (xcrv t) v) + (fun t : ℝ => chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) := by
      funext t
      rfl
    rw [hfun]
    exact deriv_add hAv hBd
  have hfirst : fderiv ℝ f x₀ (deriv (deriv xcrv) 0) +
      chartChristoffelContraction (I := I) g p (deriv (deriv xcrv) 0) (sec 0) x₀ = 0 := by
    have hfo := radialTransportSection_chartE_firstOrder (I := I) g p η₀ (hησ.mdifferentiableAt (by decide))
      (v := deriv (deriv xcrv) 0)
    have hs0_eq : sec 0 = chartESectionRepr (I := I) p σ p := by
      rw [hsec_def]
      change f (xcrv 0) = chartESectionRepr (I := I) p σ p
      rw [hf]
      rw [hxcrv0, hx₀_eq]
      change chartESectionRepr (I := I) p σ ((extChartAt I p).symm ((extChartAt I p) p)) =
        chartESectionRepr (I := I) p σ p
      rw [(extChartAt I p).left_inv (by rw [extChartAt_source]; exact mem_chart_source H p)]
    rw [hf]
    simpa [hx₀_eq, hs0_eq, hσ] using hfo
  have hML : deriv (fun t : ℝ => fderiv ℝ f (xcrv t) (u t)) 0 +
      deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p (u t) (sec t) (xcrv t)) 0 = 0 := by
    rw [hM', hL']
    exact hfirst
  have hfinal : deriv (fun t : ℝ =>
      fderiv ℝ f (xcrv t) v +
        chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) 0 = 0 := by
    have hA : deriv (fun t : ℝ => fderiv ℝ f (xcrv t) v) 0 +
        deriv (fun t : ℝ => fderiv ℝ f (xcrv t) (u t)) 0 = - (deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) 0 +
          deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p (u t) (sec t) (xcrv t)) 0) := by
      rw [← hDsplit]
      rw [← hD]
      rw [hDneg]
      rw [hCsplit]
    have hML' : deriv (fun t : ℝ => fderiv ℝ f (xcrv t) (u t)) 0 +
        deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p (u t) (sec t) (xcrv t)) 0 = 0 := hML
    have hsum0 : deriv (fun t : ℝ => fderiv ℝ f (xcrv t) v) 0 +
        deriv (fun t : ℝ => fderiv ℝ f (xcrv t) (u t)) 0 +
        deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) 0 +
        deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p (u t) (sec t) (xcrv t)) 0 = 0 := by
      rw [hA]
      abel
    have h1 : (deriv (fun t : ℝ => fderiv ℝ f (xcrv t) v) 0 +
        deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) 0) +
        (deriv (fun t : ℝ => fderiv ℝ f (xcrv t) (u t)) 0 +
          deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p (u t) (sec t) (xcrv t)) 0) = 0 := by
      rw [← hsum0]
      ac_rfl
    have h2 : (deriv (fun t : ℝ => fderiv ℝ f (xcrv t) v) 0 +
        deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) 0) + 0 = 0 := by
      rwa [hML'] at h1
    have hA'B' : deriv (fun t : ℝ => fderiv ℝ f (xcrv t) v) 0 +
        deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) 0 = 0 := by
      exact (add_zero _).symm.trans h2
    rwa [hT]
  have hfun_eq : (fun t : ℝ =>
      (fderiv ℝ (chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm) (chartCurve (I := I) p γ t))
        (X : E) +
      chartChristoffelContraction (I := I) g p (X : E)
        (chartESectionRepr (I := I) p σ (expMap (I := I) g p (t • X)))
        (chartCurve (I := I) p γ t)) =ᶠ[𝓝 0]
      (fun t : ℝ => fderiv ℝ f (xcrv t) v + chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) := by
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    have hsec_eq : chartESectionRepr (I := I) p σ (expMap (I := I) g p (t • X)) = sec t := by
      rw [hsec_def]
      rw [hf]
      congr 1
      rw [hxcrv_def]
      change expMap (I := I) g p (t • X) = (extChartAt I p).symm (chartCurve (I := I) p γ t)
      rw [chartCurve_def]
      rw [(extChartAt I p).left_inv (hsrc_γ t ht)]
    rw [← hf, ← hv_def, hsec_eq]
  have hderiv_eq : deriv (fun t : ℝ =>
      (fderiv ℝ (chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm) (chartCurve (I := I) p γ t))
        (X : E) +
      chartChristoffelContraction (I := I) g p (X : E)
        (chartESectionRepr (I := I) p σ (expMap (I := I) g p (t • X)))
        (chartCurve (I := I) p γ t)) 0 =
      deriv (fun t : ℝ => fderiv ℝ f (xcrv t) v + chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) 0 :=
    hfun_eq.deriv_eq
  rw [hderiv_eq]
  exact hfinal

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
private lemma chartE_covDerivAt (g : SmoothRiemannianMetric I M) (p : M)
    {σ : Π x : M, TangentSpace I x} {y : M}
    (hy : y ∈ chartLeviCivitaGoodSet (I := I) p)
    (hσ : MDiffAt (T% σ) y) (v : TangentSpace I y) :
    trivToE (I := I) p y ((LeviCivita (I := I) g).toFun σ y v) =
      fderiv ℝ (chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm)
          (extChartAt I p y) (trivToE (I := I) p y v) +
        chartChristoffelContraction (I := I) g p (trivToE (I := I) p y v)
          (chartESectionRepr (I := I) p σ y) (extChartAt I p y) := by
  classical
  have h1 := LeviCivita_chart_apply (I := I) g p hy hσ v
  have h2 := chartLeviCivita_apply (I := I) g p σ hy v
  have hc := correction_eq_contr (I := I) g p y (chartESectionRepr (I := I) p σ y) v
  rw [h1, h2]
  rw [hc]
  rw [trivToE_trivFromE (I := I) p (chartLeviCivitaGoodSet_mem_baseSet (I := I) hy)]

omit [NeZero (Module.finrank ℝ E)] in
theorem radialTransportSection_nabla2_center_zero
    (g : SmoothRiemannianMetric I M) (p : M) (η₀ w : TangentSpace I p)
    (hη : ContMDiffAt I I.tangent (∞ : WithTop ℕ∞)
      (T% (radialTransportSection (I := I) g p η₀)) p) :
    (LeviCivita (I := I) g).toFun
      (fun y : M => (LeviCivita (I := I) g).toFun (radialTransportSection (I := I) g p η₀) y
        (coordExtensionTangent (I := I) p w y)) p w = 0 := by
  classical
  set σ : Π y : M, TangentSpace I y := radialTransportSection (I := I) g p η₀ with hσ
  set W' : Π y : M, TangentSpace I y := fun y =>
    (LeviCivita (I := I) g).toFun σ y (coordExtensionTangent (I := I) p w y) with hW'
  set v₀ : E := tangentCoord (I := I) p w with hv₀
  set c : ℝ := radialRadius (I := I) g p / (2 * (‖(w : E)‖ + 1)) with hc_def
  set X : TangentSpace I p := c • w with hX_def
  set γ : ℝ → M := fun s => expMap (I := I) g p (s • X) with hγ
  set f : E → E := chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm with hf
  set N : ℝ → E := fun t =>
    (fderiv ℝ f (chartCurve (I := I) p γ t)) v₀ +
      chartChristoffelContraction (I := I) g p v₀ (f (chartCurve (I := I) p γ t))
        (chartCurve (I := I) p γ t) with hN_def
  have hwE : (w : E) = v₀ := by
    rw [hv₀, tangentCoord]
    exact (trivToE_self_eq (I := I) p w).symm
  have hc_pos : 0 < c := by
    unfold c
    exact div_pos (radialRadius_pos (I := I) g p) (by positivity)
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hXE : (X : E) = c • v₀ := by
    rw [← trivToE_self_eq (I := I) p X]
    rw [hX_def]
    rw [map_smul]
    rw [trivToE_self_eq (I := I) p w]
    rw [hwE]
  have hX_norm : ‖(X : E)‖ < radialRadius (I := I) g p := by
    rw [hX_def]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    have hden : (‖(w : E)‖ + 1 : ℝ) ≠ 0 := by positivity
    have hc1 : c * (‖(w : E)‖ + 1) = radialRadius (I := I) g p / 2 := by
      unfold c
      field_simp [hden]
    have hlt : c * ‖(w : E)‖ < radialRadius (I := I) g p / 2 := by
      rw [← hc1]
      exact mul_lt_mul_of_pos_left (by linarith) hc_pos
    have hrad_pos : 0 < radialRadius (I := I) g p := radialRadius_pos (I := I) g p
    linarith
  have hγ0 : γ 0 = p := by simpa [hγ] using (radialCurve_zero (I := I) g p X)
  have hγvelocity : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = X := by
    rw [hγ]
    exact radialCurve_velocity (I := I) g p X
  have hγ2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0 := by
    rw [hγ]
    have h0 : ‖(0 : ℝ) • (X : E)‖ < expMapC2Radius (I := I) g p := by
      rw [zero_smul, norm_zero]
      exact expMapC2Radius_pos (I := I) g p
    exact radialCurve_contMDiffAt2 (I := I) g p (X : E) 0 h0
  have hvelE : deriv (chartCurve (I := I) p γ) 0 = (X : E) :=
    radialCurve_chartCurve_deriv_zero (I := I) g p X
  have hvelE' : deriv (chartCurve (I := I) p γ) 0 = c • v₀ := by
    rw [hvelE, hXE]
  have hx₀ : chartCurve (I := I) p γ 0 = extChartAt I p p := by
    rw [chartCurve_def, hγ0]
  have hσmd : MDiffAt (T% σ) p := by
    simpa [hσ] using (hη.mdifferentiableAt (by decide))
  have hησ : ContMDiffAt I I.tangent (∞ : WithTop ℕ∞) (T% σ) p := by
    simpa [hσ] using hη
  have hσ_at2 : ContMDiffAt I I.tangent (2 : WithTop ℕ∞) (T% σ) p :=
    hησ.of_le (by exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  obtain ⟨u, hu, hσu2⟩ :=
    (contMDiffAt_iff_contMDiffOn_nhds (by norm_num : (2 : WithTop ℕ∞) ≠ ∞)).mp hσ_at2
  obtain ⟨u₀, hu₀u, hu₀_open, hp₀⟩ := _root_.mem_nhds_iff.mp hu
  let e := trivializationAt E (TangentSpace I) p
  have hpe : p ∈ e.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_chart_source H p
  let V : Set M := u₀ ∩ e.baseSet
  have hV_open : IsOpen V := hu₀_open.inter e.open_baseSet
  have hpV : p ∈ V := ⟨hp₀, hpe⟩
  have hσV : ContMDiffOn I I.tangent (2 : WithTop ℕ∞) (T% σ) V :=
    hσu2.mono (fun y hy => hu₀u hy.1)
  have hmdW' : MDiffAt (T% W') p := by
    have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (leviCivitaConnectionOfMetric (I := I) g) (1 : WithTop ℕ∞) :=
      leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally_one (I := I) (M := M) g
    have hcovσ : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, (leviCivitaConnectionOfMetric (I := I) g).toFun σ y⟩ :
          TotalSpace (E →L[ℝ] E) (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y))) V := by
      exact (hcov hV_open).contMDiff hσV
    have hDaV : ContMDiffOn I (I.prod 𝓘(ℝ, E)) (1 : WithTop ℕ∞)
        (T% (coordExtensionTangent (I := I) p w)) V := by
      have hbase : ContMDiffOn I (I.prod 𝓘(ℝ, E)) (1 : WithTop ℕ∞)
          (T% (coordExtensionTangent (I := I) p w)) e.baseSet :=
        (coordExtensionTangent_contMDiffOn (I := I) p w).of_le
          (by exact WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ (⊤ : ℕ∞)))
      exact hbase.mono (fun y hy => hy.2)
    have hW'V : ContMDiffOn I (I.prod 𝓘(ℝ, E)) (1 : WithTop ℕ∞) (T% W') V := by
      simpa [W', hW', LeviCivita] using (hcovσ.clm_bundle_apply hDaV)
    have hW'at : ContMDiffAt I (I.prod 𝓘(ℝ, E)) (1 : WithTop ℕ∞) (T% W') p := by
      exact (hW'V p hpV).contMDiffAt (hV_open.mem_nhds hpV)
    exact hW'at.mdifferentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hsrcγ_nhd : γ ⁻¹' (extChartAt I p).source ∈ 𝓝 (0 : ℝ) := by
    have hcont : ContinuousAt γ 0 := hγ2.continuousAt
    have hmem : p ∈ (extChartAt I p).source := by
      rw [extChartAt_source]
      exact mem_chart_source H p
    have hsrc_open : IsOpen (extChartAt I p).source := by
      rw [extChartAt_source]
      exact (chartAt H p).open_source
    exact hcont.preimage_mem_nhds (by simpa [hγ0] using (hsrc_open.mem_nhds hmem))
  have hγu₀_nhd : γ ⁻¹' u₀ ∈ 𝓝 (0 : ℝ) := by
    have hcont : ContinuousAt γ 0 := hγ2.continuousAt
    exact hcont.preimage_mem_nhds (by simpa [hγ0] using (hu₀_open.mem_nhds hp₀))
  have hgood_nhd : γ ⁻¹' (chartLeviCivitaGoodSet (I := I) p) ∈ 𝓝 (0 : ℝ) := by
    have hcont : ContinuousAt γ 0 := hγ2.continuousAt
    exact hcont.preimage_mem_nhds
      (by simpa [hγ0] using
        ((chartLeviCivitaGoodSet_isOpen (I := I) p).mem_nhds (self_mem_chartLeviCivitaGoodSet (I := I) p)))
  have hsec_id : ∀ t : ℝ, t ∈ γ ⁻¹' (extChartAt I p).source →
      chartESectionRepr (I := I) p σ (γ t) = f (chartCurve (I := I) p γ t) := by
    intro t ht
    rw [hf]
    congr 1
    rw [chartCurve_def]
    exact ((extChartAt I p).left_inv ht).symm
  have hcore := radialTransportSection_chartDirSecondDerivAlongRadial_zero (I := I) g p η₀ hX_norm hη
  have hlinN : (fun t : ℝ =>
      (fderiv ℝ (chartESectionRepr (I := I) p (radialTransportSection (I := I) g p η₀) ∘
          (extChartAt I p).symm) (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • X)) t))
        (X : E) +
      chartChristoffelContraction (I := I) g p (X : E)
        (chartESectionRepr (I := I) p (radialTransportSection (I := I) g p η₀)
          (expMap (I := I) g p (t • X)))
        (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • X)) t)) =ᶠ[𝓝 (0 : ℝ)]
    (fun t : ℝ => c • N t) := by
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    filter_upwards [isOpen_Ioo.mem_nhds h0, hsrcγ_nhd] with t ht ht_source
    rw [← hσ, ← hγ, ← hf]
    change (fderiv ℝ f (chartCurve (I := I) p γ t)) (X : E) +
        chartChristoffelContraction (I := I) g p (X : E)
          (chartESectionRepr (I := I) p σ (γ t)) (chartCurve (I := I) p γ t) =
      c • N t
    rw [hsec_id t ht_source]
    rw [hXE]
    rw [map_smul]
    rw [ChartChristoffel.contraction_smul_left c v₀ (f (chartCurve (I := I) p γ t))]
    rw [smul_add]
  have hNderiv0 : deriv N 0 = 0 := by
    have hcs : deriv (fun t : ℝ => c • N t) 0 = c • deriv N 0 := by
      change (fderiv ℝ (c • N) 0) (1 : ℝ) = c • (fderiv ℝ N 0) (1 : ℝ)
      rw [fderiv_const_smul_field (𝕜 := ℝ) (c := c) (f := N)]
      rfl
    have hc0 : c • deriv N 0 = 0 := by
      rw [← hcs]
      rw [hlinN.symm.deriv_eq]
      exact hcore
    exact (smul_eq_zero.mp hc0).resolve_left hc_ne
  have hrep_eq : chartRepAt (I := I) γ (fun s => W' (γ s)) 0 =ᶠ[𝓝 (0 : ℝ)] N := by
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    filter_upwards [isOpen_Ioo.mem_nhds h0, hsrcγ_nhd, hγu₀_nhd, hgood_nhd] with s hs hs_source hs_u₀ hs_good
    rw [chartRepAt_apply]
    rw [hγ0]
    rw [hW']
    have hσy : MDiffAt (T% σ) (γ s) := by
      have hγsV : γ s ∈ V := ⟨hs_u₀,
        chartLeviCivitaGoodSet_mem_baseSet (I := I) hs_good⟩
      exact (hσV.contMDiffAt (hV_open.mem_nhds hγsV)).mdifferentiableAt (by norm_num)
    have hchart := chartE_covDerivAt (I := I) g p hs_good hσy
      (coordExtensionTangent (I := I) p w (γ s))
    rw [hchart]
    have hdir : trivToE (I := I) p (γ s)
        (coordExtensionTangent (I := I) p w (γ s)) = v₀ := by
      simpa [hv₀] using chartE_section_repr_coordExtensionTangent_eq
        (I := I) p w (chartLeviCivitaGoodSet_mem_baseSet (I := I) hs_good)
    rw [hdir]
    rw [hsec_id s hs_source]
    rfl
  have hrep_deriv0 : deriv (chartRepAt (I := I) γ (fun s => W' (γ s)) 0) 0 = 0 := by
    rw [hrep_eq.deriv_eq]
    exact hNderiv0
  have hWp : trivToE (I := I) p p (W' p) = 0 := by
    rw [hW']
    have hchartp := chartE_covDerivAt (I := I) g p (self_mem_chartLeviCivitaGoodSet (I := I) p) hσmd
      (coordExtensionTangent (I := I) p w p)
    rw [hchartp]
    have hdir : trivToE (I := I) p p (coordExtensionTangent (I := I) p w p) = v₀ := by
      simpa [hv₀] using chartE_section_repr_coordExtensionTangent_eq
        (I := I) p w (chartLeviCivitaGoodSet_mem_baseSet (I := I)
          (self_mem_chartLeviCivitaGoodSet (I := I) p))
    rw [hdir]
    have hfo := radialTransportSection_chartE_firstOrder (I := I) g p η₀ hσmd (v := v₀)
    rw [← hσ, ← hf] at hfo
    exact hfo
  have hrep0 : chartRepAt (I := I) γ (fun s => W' (γ s)) 0 0 = 0 := by
    rw [chartRepAt_apply]
    rw [hγ0]
    exact hWp
  have hpar : covDerivAlong (I := I) g γ (fun s => W' (γ s)) 0 = 0 := by
    rw [covDerivAlong_def]
    rw [hγ0]
    have hz : chartCovDerivAlong (I := I) g p γ (chartRepAt (I := I) γ (fun s => W' (γ s)) 0) 0 = 0 := by
      rw [chartCovDerivAlong_def]
      rw [hrep_deriv0]
      rw [hrep0]
      rw [hvelE']
      rw [hx₀]
      simp
    change trivFromE (I := I) p p
      (chartCovDerivAlong (I := I) g p γ (chartRepAt (I := I) γ (fun s => W' (γ s)) 0) 0) = 0
    rw [hz]
    exact map_zero (trivFromE (I := I) p p)
  have hbridge := covDerivAlong_eq_leviCivita_of_eventuallyEq (I := I) g γ 0
    (hγ2.of_le (by norm_num)) (by simpa [hγ0] using hmdW') (hV := by rfl)
  have hb : covDerivAlong (I := I) g γ (fun s => W' (γ s)) 0 =
      (LeviCivita (I := I) g).toFun W' p (c • w) := by
    rw [hbridge]
    rw [hγ0]
    have hvel : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = c • w := by
      rw [hγvelocity, hX_def]
    change (LeviCivita (I := I) g).toFun W' p (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) =
      (LeviCivita (I := I) g).toFun W' p (c • w)
    rw [hvel]
  have hmain : (LeviCivita (I := I) g).toFun W' p (c • w) = 0 := by
    rw [← hb]
    exact hpar
  have hlin : (LeviCivita (I := I) g).toFun W' p (c • w) =
      c • (LeviCivita (I := I) g).toFun W' p w := by
    exact map_smul _ c w
  have hc0 : c • (LeviCivita (I := I) g).toFun W' p w = 0 := by
    rw [← hlin]
    exact hmain
  have hW'0 : (LeviCivita (I := I) g).toFun W' p w = 0 :=
    (smul_eq_zero.mp hc0).resolve_left hc_ne
  simpa [hW', hσ, coordExtensionTangent_self] using hW'0


end SecondOrderFlatness

section RadialTransportSectionSmooth

variable [T2Space M]

open DifferentialGeometry.Analysis.ODE.Flow

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space M] [T2Space (TangentBundle I M)] in
private lemma chartChristoffelContraction_joint_contDiffOn_infty (g : SmoothRiemannianMetric I M)
    (α : M) :
    ContDiffOn ℝ ∞
      (fun z : E × E × E => chartChristoffelContraction (I := I) g α z.2.1 z.2.2 z.1)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) := by
  classical
  have hfst : ContDiff ℝ ∞ (fun z : E × E × E => z.1) :=
    contDiff_fst (𝕜 := ℝ) (E := E) (F := E × E)
  have hproj21 : ContDiff ℝ ∞ (fun z : E × E × E => z.2.1) := by
    have h1 : ContDiff ℝ ∞ (Prod.snd : E × (E × E) → E × E) :=
      contDiff_snd (𝕜 := ℝ) (E := E) (F := E × E)
    have h2 : ContDiff ℝ ∞ (Prod.fst : E × E → E) :=
      contDiff_fst (𝕜 := ℝ) (E := E) (F := E)
    exact h2.comp h1
  have hproj22 : ContDiff ℝ ∞ (fun z : E × E × E => z.2.2) := by
    have h1 : ContDiff ℝ ∞ (Prod.snd : E × (E × E) → E × E) :=
      contDiff_snd (𝕜 := ℝ) (E := E) (F := E × E)
    have h2 : ContDiff ℝ ∞ (Prod.snd : E × E → E) :=
      contDiff_snd (𝕜 := ℝ) (E := E) (F := E)
    exact h2.comp h1
  unfold chartChristoffelContraction
  refine ContDiffOn.sum (fun k _ => ?_)
  have hscalar : ContDiffOn ℝ ∞
      (fun z : E × E × E =>
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g α i j k z.1 *
            chartCoord (E := E) i z.2.1 * chartCoord (E := E) j z.2.2)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) := by
    refine ContDiffOn.sum (fun i _ => ?_)
    refine ContDiffOn.sum (fun j _ => ?_)
    have hΓ : ContDiffOn ℝ ∞
        (fun z : E × E × E => chartChristoffel (I := I) g α i j k z.1)
        ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) := by
      have hbase : ContDiffOn ℝ ∞ (chartChristoffel (I := I) g α i j k)
          (interior (extChartAt I α).target) :=
        chartChristoffel_contDiffOn_interior (I := I) g α i j k
      have hmapsto : MapsTo (fun z : E × E × E => z.1)
          ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E))
          (interior (extChartAt I α).target) := fun _ hp => hp.1
      exact hbase.comp hfst.contDiffOn hmapsto
    have hCLM_i : ContDiff ℝ ∞ (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap) :=
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap.contDiff
    have hCLM_j : ContDiff ℝ ∞ (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap) :=
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap.contDiff
    have hvi : ContDiffOn ℝ ∞
        (fun z : E × E × E => chartCoord (E := E) i z.2.1)
        ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
      (hCLM_i.comp hproj21).contDiffOn
    have hwj : ContDiffOn ℝ ∞
        (fun z : E × E × E => chartCoord (E := E) j z.2.2)
        ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
      (hCLM_j.comp hproj22).contDiffOn
    exact (hΓ.mul hvi).mul hwj
  have hconstk : ContDiffOn ℝ ∞
      (fun _ : E × E × E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
    contDiffOn_const
  exact hscalar.smul hconstk

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
private lemma chartCurveDir_contDiffOn (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ expMapC2Radius (I := I) g p / 2 ∧
      ContDiffOn ℝ ∞
        (fun q : ℝ × E =>
          chartCurve (I := I) p
            (fun t : ℝ => expMap (I := I) g p (show TangentSpace I p from t • q.2)) q.1)
        ((Ioo (-1 : ℝ) 1) ×ˢ (ball (0 : E) ρ)) := by
  classical
  obtain ⟨δ, hδ_pos, hδ⟩ := expMap_contMDiffAt_infty_of_norm_lt (I := I) g p
  let ρ : ℝ := min (δ / 2) (expMapC2Radius (I := I) g p / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hδ_pos) (half_pos (expMapC2Radius_pos (I := I) g p))
  have hρ_le : ρ ≤ expMapC2Radius (I := I) g p / 2 := min_le_right _ _
  refine ⟨ρ, hρ_pos, hρ_le, ?_⟩
  rw [IsOpen.contDiffOn_iff (isOpen_Ioo.prod isOpen_ball)]
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have hw : ‖t • x‖ < δ := by
    have hnorm : ‖t • x‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have habs : |t| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (mul_le_mul_of_nonneg_right habs (norm_nonneg x)).trans_eq (one_mul _)
    have hxρ : ‖x‖ < ρ := by simpa [dist_eq_norm] using (mem_ball.mp hx)
    have hlt : ‖x‖ < δ := lt_of_le_of_lt (le_of_lt hxρ) (by
      have hρ_le : ρ ≤ δ / 2 := min_le_left _ _
      linarith)
    exact lt_of_le_of_lt hnorm hlt
  have hexpAt : ContMDiffAt 𝓘(ℝ, E) I ∞
      (fun u : E => (expMap (I := I) g p (show TangentSpace I p from u) : M)) (t • x) :=
    hδ (t • x) hw
  have hsmul : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (fun q : ℝ × E => q.1 • q.2) (t, x) := by
    have hcd : ContDiff ℝ ∞ (fun q : ℝ × E => q.1 • q.2) := by fun_prop
    exact (contMDiffAt_iff_contDiffAt.mpr hcd.contDiffAt)
  have hcomp1 : ContMDiffAt 𝓘(ℝ, ℝ × E) I ∞
      (fun q : ℝ × E => (expMap (I := I) g p (show TangentSpace I p from q.1 • q.2) : M)) (t, x) :=
    hexpAt.comp (t, x) hsmul
  have hw2 : ‖t • x‖ < expMapC2Radius (I := I) g p := by
    have hnorm : ‖t • x‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have habs : |t| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (mul_le_mul_of_nonneg_right habs (norm_nonneg x)).trans_eq (one_mul _)
    have hxρ : ‖x‖ < ρ := by simpa [dist_eq_norm] using (mem_ball.mp hx)
    have hlt : ‖x‖ < expMapC2Radius (I := I) g p := lt_of_le_of_lt (le_of_lt hxρ) (by
      have hρ_le : ρ ≤ expMapC2Radius (I := I) g p / 2 := min_le_right _ _
      linarith)
    exact lt_of_le_of_lt hnorm hlt
  have hsrc : expMap (I := I) g p (show TangentSpace I p from t • x) ∈ (chartAt H p).source := by
    exact radialCurve_mem_chartAt_source_of_norm_lt (I := I) g p hw2
  have hext : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I p)
      (expMap (I := I) g p (show TangentSpace I p from t • x)) :=
    contMDiffAt_extChartAt' (I := I) (n := ∞) (x := p) (x' := expMap (I := I) g p (show TangentSpace I p from t • x)) hsrc
  have hfull : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞
      (fun q : ℝ × E =>
        extChartAt I p (expMap (I := I) g p (show TangentSpace I p from q.1 • q.2))) (t, x) :=
    hext.comp (t, x) hcomp1
  have hfun : (fun q : ℝ × E =>
        chartCurve (I := I) p
          (fun t : ℝ => expMap (I := I) g p (show TangentSpace I p from t • q.2)) q.1) =
      fun q : ℝ × E =>
        extChartAt I p (expMap (I := I) g p (show TangentSpace I p from q.1 • q.2)) := by
    funext q
    rfl
  rw [hfun]
  exact contMDiffAt_iff_contDiffAt.mp hfull

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
private lemma chartCurveDirDeriv_contDiffOn (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ expMapC2Radius (I := I) g p / 2 ∧
      ContDiffOn ℝ ∞
        (fun q : ℝ × E =>
          deriv (chartCurve (I := I) p
            (fun t : ℝ => expMap (I := I) g p (show TangentSpace I p from t • q.2))) q.1)
        ((Ioo (-1 : ℝ) 1) ×ˢ (ball (0 : E) ρ)) := by
  classical
  obtain ⟨ρ, hρ_pos, hρ_le, hF⟩ := chartCurveDir_contDiffOn (I := I) g p
  set U : Set (ℝ × E) := (Ioo (-1 : ℝ) 1) ×ˢ (ball (0 : E) ρ) with hU_def
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_ball
  set F : ℝ × E → E := fun q =>
    chartCurve (I := I) p
      (fun t : ℝ => expMap (I := I) g p (show TangentSpace I p from t • q.2)) q.1 with hF_def
  have hF' : ContDiffOn ℝ ∞ F U := by simpa [hF_def] using hF
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ F) U :=
    hF'.fderiv_of_isOpen hU_open (by simp)
  have happ : ContDiffOn ℝ ∞ (fun q : ℝ × E => (fderiv ℝ F q) (1, 0)) U := by
    have hconst : ContDiffOn ℝ ∞ (fun _ : ℝ × E => ((1 : ℝ), (0 : E))) U :=
      contDiffOn_const
    exact hfd.clm_apply hconst
  have hdeq : ∀ q : ℝ × E, q ∈ U →
      deriv (fun s : ℝ => chartCurve (I := I) p
        (fun t : ℝ => expMap (I := I) g p (show TangentSpace I p from t • q.2)) s) q.1 =
      (fderiv ℝ F (q.1, q.2)) (1, 0) := by
    intro q hq
    have hFdiff : DifferentiableAt ℝ F (q.1, q.2) :=
      ((hF' (q.1, q.2) hq).differentiableWithinAt (by decide)).differentiableAt
        (hU_open.mem_nhds hq)
    have hι : DifferentiableAt ℝ (fun s : ℝ => (s, q.2)) q.1 := by
      have h1 : HasFDerivAt (fun s : ℝ => s) (ContinuousLinearMap.id ℝ ℝ) q.1 :=
        (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt
      have h2 : HasFDerivAt (fun _ : ℝ => q.2) (0 : ℝ →L[ℝ] E) q.1 :=
        hasFDerivAt_const (c := q.2) (x := q.1)
      exact (h1.prodMk h2).differentiableAt
    have hchain : fderiv ℝ (fun s : ℝ => F (s, q.2)) q.1 =
        (fderiv ℝ F (q.1, q.2)).comp (fderiv ℝ (fun s : ℝ => (s, q.2)) q.1) := by
      have hfun : (fun s : ℝ => F (s, q.2)) = F ∘ fun s : ℝ => (s, q.2) := rfl
      rw [hfun]
      exact fderiv_comp (x := q.1) hFdiff hι
    have hιd : fderiv ℝ (fun s : ℝ => (s, q.2)) q.1 = ContinuousLinearMap.inl ℝ ℝ E := by
      have h1 : HasFDerivAt (fun s : ℝ => s) (ContinuousLinearMap.id ℝ ℝ) q.1 :=
        (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt
      have h2 : HasFDerivAt (fun _ : ℝ => q.2) (0 : ℝ →L[ℝ] E) q.1 :=
        hasFDerivAt_const (c := q.2) (x := q.1)
      have hιF : HasFDerivAt (fun s : ℝ => (s, q.2))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) q.1 := h1.prodMk h2
      have hval : fderiv ℝ (fun s : ℝ => (s, q.2)) q.1 =
          (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E) := hιF.fderiv
      rw [hval]
      rfl
    have hderiv_eq : deriv (fun s : ℝ => F (s, q.2)) q.1 =
        (fderiv ℝ (fun s : ℝ => F (s, q.2)) q.1) (1 : ℝ) := rfl
    rw [hderiv_eq, hchain, hιd]
    simp
  have htarget : ContDiffOn ℝ ∞
      (fun q : ℝ × E =>
        deriv (chartCurve (I := I) p
          (fun t : ℝ => expMap (I := I) g p (show TangentSpace I p from t • q.2))) q.1) U := by
    refine happ.congr ?_
    intro q hq
    exact hdeq q hq
  refine ⟨ρ, hρ_pos, hρ_le, ?_⟩
  simpa [hU_def] using htarget

omit [T2Space M] in
private def radialContractionFun (g : SmoothRiemannianMetric I M) (p : M) : E × E × E → E :=
  fun z => chartChristoffelContraction (I := I) g p z.2.1 z.2.2 z.1

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
private lemma radialTransportODE_contDiffOn (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ expMapC2Radius (I := I) g p / 2 ∧
      ContDiffOn ℝ ∞
        (fun q : ℝ × E × E =>
          - chartChristoffelContraction (I := I) g p
            (deriv (chartCurve (I := I) p
              (fun t : ℝ => expMap (I := I) g p (t • q.2.1))) q.1)
            q.2.2
            (chartCurve (I := I) p
              (fun t : ℝ => expMap (I := I) g p (t • q.2.1)) q.1))
        ((Ioo (-1 : ℝ) 1) ×ˢ (ball (0 : E) ρ) ×ˢ (Set.univ : Set E)) := by
  classical
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_le_c2, h1⟩ := chartCurveDir_contDiffOn (I := I) g p
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_le_c2, h2⟩ := chartCurveDirDeriv_contDiffOn (I := I) g p
  let ρ : ℝ := min ρ₁ ρ₂
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos hρ₂_pos
  have hρ_le_c2 : ρ ≤ expMapC2Radius (I := I) g p / 2 := by
    exact le_trans (min_le_left _ _) hρ₁_le_c2
  have hρ₁_le : ρ ≤ ρ₁ := min_le_left _ _
  have hρ₂_le : ρ ≤ ρ₂ := min_le_right _ _
  set U : Set (ℝ × E × E) := (Ioo (-1 : ℝ) 1) ×ˢ (ball (0 : E) ρ) ×ˢ (Set.univ : Set E) with hU_def
  have hU_open : IsOpen U := isOpen_Ioo.prod (isOpen_ball.prod isOpen_univ)
  have hΓ : ContDiffOn ℝ ∞ (radialContractionFun g p)
      ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) := by
    change ContDiffOn ℝ ∞
        (fun z : E × E × E => chartChristoffelContraction (I := I) g p z.2.1 z.2.2 z.1)
        ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E))
    exact chartChristoffelContraction_joint_contDiffOn_infty (I := I) g p
  set ccrv : (ℝ × E × E) → E := fun q =>
    chartCurve (I := I) p
      (fun t : ℝ => expMap (I := I) g p (t • q.2.1)) q.1 with hccrv_def
  set cdrv : (ℝ × E × E) → E := fun q =>
    deriv (chartCurve (I := I) p
      (fun t : ℝ => expMap (I := I) g p (t • q.2.1))) q.1 with hcdrv_def
  have hπ : ContDiff ℝ ∞ (fun q : ℝ × E × E => (q.1, q.2.1)) := by
    have hfst1 : ContDiff ℝ ∞ (fun q : ℝ × (E × E) => q.1) :=
      contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := E × E)
    have hsnd : ContDiff ℝ ∞ (Prod.snd : ℝ × (E × E) → E × E) :=
      contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := E × E)
    have hfst2 : ContDiff ℝ ∞ (Prod.fst : E × E → E) :=
      contDiff_fst (𝕜 := ℝ) (E := E) (F := E)
    exact hfst1.prodMk (hfst2.comp hsnd)
  have hccrv_on : ContDiffOn ℝ ∞ ccrv U := by
    have h1' : ContDiffOn ℝ ∞
        (fun q : ℝ × E =>
          chartCurve (I := I) p
            (fun t : ℝ => expMap (I := I) g p (show TangentSpace I p from t • q.2)) q.1)
        ((Ioo (-1 : ℝ) 1) ×ˢ (ball (0 : E) ρ)) :=
      h1.mono (Set.prod_mono (le_refl _) (Metric.ball_subset_ball hρ₁_le))
    have hmap : MapsTo (fun q : ℝ × E × E => (q.1, q.2.1)) U
        ((Ioo (-1 : ℝ) 1) ×ˢ (ball (0 : E) ρ)) := by
      intro q hq
      rcases hq with ⟨ht, hx, _⟩
      exact ⟨ht, hx⟩
    exact h1'.comp (hπ.contDiffOn) hmap
  have hcdrv_on : ContDiffOn ℝ ∞ cdrv U := by
    have h2' : ContDiffOn ℝ ∞
        (fun q : ℝ × E =>
          deriv (chartCurve (I := I) p
            (fun t : ℝ => expMap (I := I) g p (show TangentSpace I p from t • q.2))) q.1)
        ((Ioo (-1 : ℝ) 1) ×ˢ (ball (0 : E) ρ)) :=
      h2.mono (Set.prod_mono (le_refl _) (Metric.ball_subset_ball hρ₂_le))
    have hmap : MapsTo (fun q : ℝ × E × E => (q.1, q.2.1)) U
        ((Ioo (-1 : ℝ) 1) ×ˢ (ball (0 : E) ρ)) := by
      intro q hq
      rcases hq with ⟨ht, hx, _⟩
      exact ⟨ht, hx⟩
    exact h2'.comp (f := fun q : ℝ × E × E => (q.1, q.2.1)) (hπ.contDiffOn) hmap
  have hw_proj : ContDiffOn ℝ ∞ (fun q : ℝ × E × E => q.2.2) U := by
    have hsnd : ContDiff ℝ ∞ (Prod.snd : ℝ × (E × E) → E × E) :=
      contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := E × E)
    have hsnd2 : ContDiff ℝ ∞ (Prod.snd : E × E → E) :=
      contDiff_snd (𝕜 := ℝ) (E := E) (F := E)
    exact (hsnd2.comp hsnd).contDiffOn
  have hinner : ContDiffOn ℝ ∞ (fun q : ℝ × E × E => (ccrv q, (cdrv q, q.2.2))) U :=
    hccrv_on.prodMk (hcdrv_on.prodMk hw_proj)
  have hsrc_mem : ∀ q : ℝ × E × E, q ∈ U →
      expMap (I := I) g p (q.1 • q.2.1) ∈ (chartAt H p).source := by
    intro q hq
    rcases hq with ⟨ht, hx, _⟩
    have hnorm : ‖q.1 • q.2.1‖ ≤ ‖q.2.1‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have habs : |q.1| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (mul_le_mul_of_nonneg_right habs (norm_nonneg (q.2.1))).trans_eq (one_mul _)
    have hxρ : ‖q.2.1‖ < ρ := by simpa [dist_eq_norm] using (mem_ball.mp hx)
    have hlt : ‖q.1 • q.2.1‖ < expMapC2Radius (I := I) g p := by
      have : ‖q.2.1‖ < expMapC2Radius (I := I) g p := lt_of_le_of_lt (le_of_lt hxρ) (by linarith)
      exact lt_of_le_of_lt hnorm this
    have hlt_one : ‖(1 : ℝ) • (q.1 • q.2.1)‖ < expMapC2Radius (I := I) g p := by
      rw [one_smul]
      exact hlt
    have hsrc_one := radialCurve_mem_chartAt_source_of_norm_lt (I := I) g p
      (s := 1) (v := (q.1 • q.2.1 : TangentSpace I p)) hlt_one
    have harg : (1 : ℝ) • (q.1 • q.2.1 : TangentSpace I p) = q.1 • q.2.1 :=
      one_smul ℝ (q.1 • q.2.1 : TangentSpace I p)
    exact (congrArg (fun z : M => z ∈ (chartAt H p).source)
      (congrArg (expMap (I := I) g p) harg)).mp hsrc_one
  have hmapsto : MapsTo (fun q : ℝ × E × E => (ccrv q, (cdrv q, q.2.2))) U
      ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) := by
    intro q hq
    refine ⟨?_, ?_, ?_⟩
    · have hsrc : expMap (I := I) g p (q.1 • q.2.1) ∈ (chartAt H p).source :=
        hsrc_mem q hq
      have hsrc' : expMap (I := I) g p (q.1 • q.2.1) ∈ (extChartAt I p).source := by
        simpa [extChartAt_source] using hsrc
      have htgt : extChartAt I p (expMap (I := I) g p (q.1 • q.2.1)) ∈
          (extChartAt I p).target :=
        (extChartAt I p).map_source hsrc'
      simpa [hccrv_def] using
        (extChartAt_target_subset_interior_of_boundaryless (I := I) p htgt)
    · exact Set.mem_univ _
    · exact Set.mem_univ _
  have hΓc : ContDiffOn ℝ ∞
      (fun q : ℝ × E × E => radialContractionFun g p (ccrv q, (cdrv q, q.2.2))) U := by
    exact hΓ.comp (s := U) (f := fun q : ℝ × E × E => (ccrv q, (cdrv q, q.2.2))) hinner hmapsto
  have hneg : ContDiffOn ℝ ∞
      (fun q : ℝ × E × E => - radialContractionFun g p (ccrv q, (cdrv q, q.2.2))) U :=
    hΓc.neg
  refine ⟨ρ, hρ_pos, hρ_le_c2, ?_⟩
  simpa [hU_def, hccrv_def, hcdrv_def, radialContractionFun] using hneg

omit [T2Space M] in
private noncomputable def radialTransportODEValue (g : SmoothRiemannianMetric I M) (p : M)
    (t : ℝ) (x w : E) : E :=
  - chartChristoffelContraction (I := I) g p
    (deriv (chartCurve (I := I) p
      (fun s : ℝ => expMap (I := I) g p (show TangentSpace I p from s • x))) t) w
    (chartCurve (I := I) p
      (fun s : ℝ => expMap (I := I) g p (show TangentSpace I p from s • x)) t)

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
private lemma radialTransportODEValue_contDiffOn (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ expMapC2Radius (I := I) g p / 2 ∧
      ContDiffOn ℝ ∞
        (fun q : ℝ × E × E => radialTransportODEValue g p q.1 q.2.1 q.2.2)
        ((Ioo (-1 : ℝ) 1) ×ˢ (ball (0 : E) ρ) ×ˢ (Set.univ : Set E)) := by
  obtain ⟨ρ, hρ_pos, hρ_le, hcd⟩ := radialTransportODE_contDiffOn (I := I) g p
  refine ⟨ρ, hρ_pos, hρ_le, ?_⟩
  exact hcd

omit [T2Space M] in
private noncomputable def radialTransportChartRep (g : SmoothRiemannianMetric I M) (p : M)
    (η₀ : TangentSpace I p) (x : E) (t : ℝ) : E :=
  chartESectionRepr (I := I) p (radialTransportSection (I := I) g p η₀)
    (expMap (I := I) g p (show TangentSpace I p from t • x))

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
private theorem radialTransportSection_chartE_value_contDiffOn (g : SmoothRiemannianMetric I M)
    (p : M) (η₀ : TangentSpace I p) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ContDiffOn ℝ ∞ (fun x : E => radialTransportChartRep g p η₀ x 1) (ball (0 : E) ρ) := by
  classical
  set σ : Π y : M, TangentSpace I y := radialTransportSection (I := I) g p η₀ with hσ
  obtain ⟨ρ, hρ_pos, hρ_le_c2, hODE_cd⟩ := radialTransportODE_contDiffOn (I := I) g p
  set J : Set ℝ := Ioo (-1 : ℝ) 1 with hJ_def
  set V : Set (E × E) := ball (0 : E) ρ ×ˢ (Set.univ : Set E) with hV_def
  set v : ℝ → (E × E) → (E × E) := fun t q => (0, radialTransportODEValue g p t q.1 q.2) with hv_def
  have hODE_cd' : ContDiffOn ℝ ∞
      (fun q : ℝ × (E × E) => radialTransportODEValue g p q.1 q.2.1 q.2.2) (J ×ˢ V) := by
    change ContDiffOn ℝ ∞
        (fun q : ℝ × E × E => radialTransportODEValue g p q.1 q.2.1 q.2.2)
        ((Ioo (-1 : ℝ) 1) ×ˢ (ball (0 : E) ρ) ×ˢ (Set.univ : Set E))
    exact hODE_cd
  have hv : ContDiffOn ℝ ∞ (uncurry v) (J ×ˢ V) := by
    have h₁ : ContDiffOn ℝ ∞ (fun q : ℝ × (E × E) => (0 : E)) (J ×ˢ V) :=
      contDiffOn_const
    have h₂ : ContDiffOn ℝ ∞ (fun q : ℝ × (E × E) => radialTransportODEValue g p q.1 q.2.1 q.2.2) (J ×ˢ V) :=
      hODE_cd'
    have hfun : uncurry v =
        fun q : ℝ × (E × E) => (0, radialTransportODEValue g p q.1 q.2.1 q.2.2) := by
      funext q
      rfl
    rw [hfun]
    exact h₁.prodMk h₂
  set a₀ : E → E × E := fun x => (x, chartESectionRepr (I := I) p σ p) with ha₀_def
  have ha₀ : ContDiffOn ℝ ∞ a₀ (ball (0 : E) ρ) := by
    have h₁ : ContDiff ℝ ∞ (fun x : E => x) := contDiff_id
    have h₂ : ContDiff ℝ ∞ (fun _ : E => chartESectionRepr (I := I) p σ p) := contDiff_const
    simpa [a₀] using (h₁.prodMk h₂).contDiffOn
  set γ : E → ℝ → E × E := fun x t => (x, radialTransportChartRep g p η₀ x t) with hγ_def
  have hY_ode : ∀ x ∈ ball (0 : E) ρ, ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ => radialTransportChartRep g p η₀ x s)
        (radialTransportODEValue g p t x (radialTransportChartRep g p η₀ x t)) t := by
    intro x hx t ht
    have hX : ‖(show TangentSpace I p from x : E)‖ < radialRadius (I := I) g p := by
      have hxρ : ‖x‖ < ρ := by simpa [dist_eq_norm] using (mem_ball.mp hx)
      have hlt : ‖x‖ < expMapC2Radius (I := I) g p / 2 := lt_of_lt_of_le hxρ hρ_le_c2
      rw [radialRadius]
      exact hlt
    have hraw := radialTransportSection_chartRep_hasDerivAt (I := I) g p hX η₀ ht
    have hcurve :
        (fun s : ℝ => expMap (I := I) g p
          (show TangentSpace I p from s • x)) =
        (fun s : ℝ => expMap (I := I) g p
          (s • (show TangentSpace I p from x))) := by
      funext s
      congr 1
    have hcurve_apply (s : ℝ) := congrFun hcurve s
    unfold radialTransportChartRep radialTransportODEValue
    simpa only [hcurve_apply] using hraw
  have hγ_ode : ∀ x ∈ ball (0 : E) ρ,
      γ x 0 = a₀ x ∧ IsIntegralCurveOn (γ x) v (Set.Icc (0 : ℝ) (1 / 2)) := by
    intro x hx
    constructor
    · have hY0 : radialTransportChartRep g p η₀ x 0 = chartESectionRepr (I := I) p σ p := by
        change chartESectionRepr (I := I) p σ
            (expMap (I := I) g p ((0 : ℝ) • (show TangentSpace I p from x))) =
          chartESectionRepr (I := I) p σ p
        rw [radialCurve_zero (I := I) g p (show TangentSpace I p from x)]
      simp [γ, a₀, hY0]
    · intro t ht
      have htIoo : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hODE_t := hY_ode x hx t htIoo
      have hfst : HasDerivWithinAt (fun s : ℝ => x) (0 : E) (Set.Icc (0 : ℝ) (1 / 2)) t := by
        simpa using (hasDerivAt_const t (c := x)).hasDerivWithinAt
      have hsnd : HasDerivWithinAt (fun s : ℝ => radialTransportChartRep g p η₀ x s)
          (radialTransportODEValue g p t x (radialTransportChartRep g p η₀ x t))
          (Set.Icc (0 : ℝ) (1 / 2)) t :=
        hODE_t.hasDerivWithinAt
      have hprod : HasDerivWithinAt (fun s : ℝ => (x, radialTransportChartRep g p η₀ x s))
          ((0 : E), radialTransportODEValue g p t x (radialTransportChartRep g p η₀ x t))
          (Set.Icc (0 : ℝ) (1 / 2)) t :=
        hfst.prodMk hsnd
      simpa [γ, v, hv_def] using hprod
  have hstay : ∀ x ∈ ball (0 : E) ρ, MapsTo (γ x) (Set.Icc (0 : ℝ) (1 / 2)) V := by
    intro x hx t ht
    exact ⟨hx, Set.mem_univ _⟩
  have hres := ode_slice_right_on (E := E × E) (P := E) (J := J) (V := V) (v := v)
    (hJ := isOpen_Ioo) (hV := isOpen_ball.prod isOpen_univ) (hv := hv)
    (A := ball (0 : E) ρ) (hA := isOpen_ball)
    (a := 0) (b := 1 / 2) (hI := by intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (a₀ := a₀) (ha₀ := ha₀) (γ := γ) (hγ := hγ_ode) (hstay := hstay)
  have hhalf : ContDiffOn ℝ ∞
      (fun x : E => radialTransportChartRep g p η₀ x (1 / 2)) (ball (0 : E) ρ) := by
    have hslice : ContDiffOn ℝ ∞ (fun x : E => γ x (1 / 2)) (ball (0 : E) ρ) :=
      hres (1 / 2) ⟨by norm_num, by norm_num⟩
    have hsnd' : ContDiffOn ℝ ∞ (fun x : E => (γ x (1 / 2)).2) (ball (0 : E) ρ) := hslice.snd
    simpa [hγ_def] using hsnd'
  have hdouble : ContDiff ℝ ∞ (fun x : E => (2 : ℝ) • x) := by fun_prop
  have hdoubleOn : ContDiffOn ℝ ∞ (fun x : E => radialTransportChartRep g p η₀ ((2 : ℝ) • x) (1 / 2))
      (ball (0 : E) (ρ / 2)) := by
    have hmaps : MapsTo (fun x : E => (2 : ℝ) • x) (ball (0 : E) (ρ / 2)) (ball (0 : E) ρ) := by
      intro x hx
      have hxρ : ‖x‖ < ρ / 2 := by simpa [dist_eq_norm] using (mem_ball.mp hx)
      rw [mem_ball, dist_zero_right]
      rw [norm_smul, Real.norm_eq_abs]
      have h2 : |(2 : ℝ)| = 2 := by norm_num
      rw [h2]
      have hnorm : 2 * ‖x‖ < ρ := by linarith
      exact hnorm
    exact hhalf.comp hdouble.contDiffOn hmaps
  have hid : ∀ x : E,
      radialTransportChartRep g p η₀ x 1 = radialTransportChartRep g p η₀ ((2 : ℝ) • x) (1 / 2) := by
    intro x
    set v : TangentSpace I p := show TangentSpace I p from x with hv'
    have hsmul : (1 / 2 : ℝ) • ((2 : ℝ) • v) = (1 : ℝ) • v := by
      rw [smul_smul]
      congr 1
      norm_num
    have hval : expMap (I := I) g p ((1 : ℝ) • v) =
        expMap (I := I) g p ((1 / 2 : ℝ) • ((2 : ℝ) • v)) := by
      rw [hsmul]
    change chartESectionRepr (I := I) p σ (expMap (I := I) g p ((1 : ℝ) • v)) =
      chartESectionRepr (I := I) p σ (expMap (I := I) g p ((1 / 2 : ℝ) • ((2 : ℝ) • v)))
    rw [hval]
  refine ⟨ρ / 2, by positivity, ?_⟩
  have hgoal : ContDiffOn ℝ ∞
      (fun x : E => radialTransportChartRep g p η₀ x 1) (ball (0 : E) (ρ / 2)) := by
    refine hdoubleOn.congr ?_
    intro x hx
    exact hid x
  exact hgoal

omit [T2Space M] in
private noncomputable def expMapE (g : SmoothRiemannianMetric I M) (p : M) (x : E) : M :=
  expMap (I := I) g p x

omit [T2Space M] [NeZero (Module.finrank ℝ E)] in
private lemma chartExpCoord_contDiffAt (g : SmoothRiemannianMetric I M) (p : M) :
    ContDiffAt ℝ ∞
      (fun x : E => extChartAt I p (expMapE g p x)) 0 := by
  classical
  obtain ⟨δ, hδ_pos, hδ⟩ := expMap_contMDiffAt_infty_of_norm_lt (I := I) g p
  have hδ0 : ‖(0 : E)‖ < δ := by simpa using hδ_pos
  have hexp : ContMDiffAt 𝓘(ℝ, E) I ∞ (fun x : E => (expMapE g p x : M)) 0 := by
    simpa [expMapE] using hδ (0 : E) hδ0
  have hsrc : p ∈ (chartAt H p).source := mem_chart_source H p
  have hφ : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I p) p :=
    contMDiffAt_extChartAt' (I := I) (n := ∞) (x := p) (x' := p) hsrc
  have hφAt : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I p) (expMapE g p 0) := by
    convert hφ using 1
    change expMap (I := I) g p (0 : TangentSpace I p) = p
    exact expMap_zero (I := I) g p
  have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      ((extChartAt I p) ∘ fun x : E => expMapE g p x) 0 :=
    hφAt.comp 0 hexp
  exact contMDiffAt_iff_contDiffAt.mp hcomp

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
private lemma chartExpCoord_fderiv_zero (g : SmoothRiemannianMetric I M) (p : M) :
    fderiv ℝ (fun x : E => extChartAt I p (expMapE g p x)) 0 =
      ContinuousLinearMap.id ℝ E := by
  classical
  set z : E → E := fun x => extChartAt I p (expMapE g p x) with hz
  have hz1 : ContDiffAt ℝ 1 z 0 :=
    (chartExpCoord_contDiffAt (I := I) g p).of_le (by norm_num)
  have hzdiff : DifferentiableAt ℝ z 0 := hz1.differentiableAt_one
  apply ContinuousLinearMap.ext
  intro v
  have hιd : DifferentiableAt ℝ (fun t : ℝ => t • v) 0 := by
    have hL : (fun t : ℝ => t • v) = ContinuousLinearMap.toSpanSingleton ℝ v := by
      funext t
      rfl
    rw [hL]
    exact (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt.differentiableAt
  have hι1 : (fderiv ℝ (fun t : ℝ => t • v) 0) (1 : ℝ) = v := by
    have hL : (fun t : ℝ => t • v) = ContinuousLinearMap.toSpanSingleton ℝ v := by
      funext t
      rfl
    rw [hL]
    have hfd : fderiv ℝ (ContinuousLinearMap.toSpanSingleton ℝ v) 0 =
        ContinuousLinearMap.toSpanSingleton ℝ v :=
      (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt.fderiv
    rw [hfd]
    simp
  have hdir : (fderiv ℝ z 0) v = deriv (fun t : ℝ => z (t • v)) 0 := by
    have hdrv : deriv (fun t : ℝ => z (t • v)) 0 =
        (fderiv ℝ (fun t : ℝ => z (t • v)) 0) (1 : ℝ) := rfl
    rw [hdrv]
    have hfun : (fun t : ℝ => z (t • v)) = z ∘ (fun t : ℝ => t • v) := rfl
    rw [hfun]
    have hzAt : DifferentiableAt ℝ z ((fun t : ℝ => t • v) 0) := by simpa using hzdiff
    have hchain := fderiv_comp (x := 0) hzAt hιd
    rw [hchain]
    rw [ContinuousLinearMap.comp_apply]
    rw [hι1]
    rw [zero_smul]
  have hderiv : deriv (fun t : ℝ => z (t • v)) 0 = v := by
    have hzv : (fun t : ℝ => z (t • v)) = chartCurve (I := I) p
        (fun s : ℝ => expMap (I := I) g p (show TangentSpace I p from s • v)) := by
      funext t
      simp [z, expMapE]
    rw [hzv]
    exact radialCurve_chartCurve_deriv_zero (I := I) g p
      (show TangentSpace I p from v)
  rw [hdir]
  exact hderiv

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
private lemma chartExpCoord_hasFDerivAt_zero (g : SmoothRiemannianMetric I M) (p : M) :
    HasFDerivAt (fun x : E => extChartAt I p (expMapE g p x))
      (ContinuousLinearMap.id ℝ E) 0 := by
  classical
  have hz1 : ContDiffAt ℝ 1 (fun x : E => extChartAt I p (expMapE g p x)) 0 :=
    (chartExpCoord_contDiffAt (I := I) g p).of_le (by norm_num)
  have hfd : HasFDerivAt (fun x : E => extChartAt I p (expMapE g p x))
      (fderiv ℝ (fun x : E => extChartAt I p (expMapE g p x)) 0) 0 :=
    hz1.differentiableAt_one.hasFDerivAt
  convert hfd using 1
  exact (chartExpCoord_fderiv_zero (I := I) g p).symm

omit [T2Space M] in
noncomputable def radialTransportSectionDomain (g : SmoothRiemannianMetric I M) (p : M) : Set M :=
  {y : M | y ∈ (normalChartAt (I := I) g p).source ∧
    ‖normalChartAt (I := I) g p y‖ < radialRadius (I := I) g p}

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
lemma radialTransportSectionDomain_isOpen (g : SmoothRiemannianMetric I M) (p : M) :
    IsOpen (radialTransportSectionDomain (I := I) g p) := by
  classical
  unfold radialTransportSectionDomain
  have hcont : ContinuousOn (normalChartAt (I := I) g p) (normalChartAt (I := I) g p).source :=
    (normalChartAt_contMDiffOn (I := I) g p).continuousOn
  have hopen1 : IsOpen ((normalChartAt (I := I) g p).source ∩
      (normalChartAt (I := I) g p) ⁻¹' (ball (0 : E) (radialRadius (I := I) g p))) :=
    hcont.isOpen_inter_preimage (normalChartAt (I := I) g p).open_source isOpen_ball
  convert hopen1 using 1
  ext y
  simp [mem_ball, dist_zero_right]

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
lemma mem_radialTransportSectionDomain_self (g : SmoothRiemannianMetric I M) (p : M) :
    p ∈ radialTransportSectionDomain (I := I) g p := by
  classical
  unfold radialTransportSectionDomain
  refine ⟨normalChartAt_source (I := I) g p, ?_⟩
  rw [normalChartAt_centre (I := I) g p]
  simpa using (radialRadius_pos (I := I) g p)

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
private lemma chartExpCoord_localInverse (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ W : Set E, IsOpen W ∧ extChartAt I p p ∈ W ∧
      ∃ ψ : E → E, ψ (extChartAt I p p) = 0 ∧
        ContDiffOn ℝ ∞ ψ W ∧
        (∀ᶠ x in 𝓝 (0 : E), ψ (extChartAt I p (expMapE g p x)) = x) := by
  classical
  set Φ : E → E := fun x => extChartAt I p (expMapE g p x) with hΦ
  have hΦ0 : Φ 0 = extChartAt I p p := by
    change extChartAt I p (expMap (I := I) g p (0 : TangentSpace I p)) = extChartAt I p p
    rw [expMap_zero]
  have hcd : ContDiffAt ℝ ∞ Φ 0 := by
    simpa [hΦ] using (chartExpCoord_contDiffAt (I := I) g p)
  have hfd : HasFDerivAt Φ (ContinuousLinearMap.id ℝ E) 0 := by
    simpa [hΦ] using (chartExpCoord_hasFDerivAt_zero (I := I) g p)
  let f' : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  have hfd' : HasFDerivAt Φ (f' : E →L[ℝ] E) 0 := by
    simpa [f'] using hfd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e : OpenPartialHomeomorph E E := hcd.toOpenPartialHomeomorph Φ hfd' hn
  have he_target : Φ 0 ∈ e.target := hcd.image_mem_toOpenPartialHomeomorph_target hfd' hn
  let ψ : E → E := hcd.localInverse hfd' hn
  have hψ0 : ψ (Φ 0) = 0 := hcd.localInverse_apply_image hfd' hn
  have hleft : ∀ᶠ x in 𝓝 (0 : E), ψ (Φ x) = x := by
    have h := (hcd.hasStrictFDerivAt' hfd' hn).eventually_left_inverse
    change ∀ᶠ x in 𝓝 (0 : E), ψ (Φ x) = x at h
    exact h
  have hψ_cont0 : ContinuousAt ψ (Φ 0) := by
    simpa [ψ] using (hcd.to_localInverse hfd' hn).continuousAt
  have hcd1 : ContDiffAt ℝ 1 Φ 0 := hcd.of_le (by simp)
  obtain ⟨A, ⟨u₀, hu₀, hA_deriv⟩, hA_cd0⟩ :=
    (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := 0)).mp hcd1
  have hA0 : A 0 = ContinuousLinearMap.id ℝ E := by
    have h₁ : HasFDerivAt Φ (A 0) 0 := hA_deriv 0 (mem_of_mem_nhds hu₀)
    have h₂ : HasFDerivAt Φ (ContinuousLinearMap.id ℝ E) 0 := by
      simpa [hΦ] using (chartExpCoord_hasFDerivAt_zero (I := I) g p)
    exact h₁.unique h₂
  have hunit0 : IsUnit (A 0) := by
    rw [hA0]
    exact isUnit_one
  have hA_unit_nhd : {y : E | IsUnit (A y)} ∈ 𝓝 (0 : E) :=
    hA_cd0.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hunit0)
  obtain ⟨δ, hδ_pos, hδ⟩ := expMap_contMDiffAt_infty_of_norm_lt (I := I) g p
  obtain ⟨δ_u, hδu_pos, hδu_ball⟩ := Metric.mem_nhds_iff.mp hu₀
  obtain ⟨δ_A, hδA_pos, hδA_ball⟩ := Metric.mem_nhds_iff.mp hA_unit_nhd
  let ε : ℝ := min δ (min δ_u (min δ_A (expMapC2Radius (I := I) g p)))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact lt_min hδ_pos (lt_min hδu_pos (lt_min hδA_pos (expMapC2Radius_pos (I := I) g p)))
  have hε_le_δ : ε ≤ δ := min_le_left _ _
  have hε_le_δu : ε ≤ δ_u := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le_δA : ε ≤ δ_A := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_le_c2 : ε ≤ expMapC2Radius (I := I) g p :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hψ_small_nhd : {ξ : E | ‖ψ ξ‖ < ε} ∈ 𝓝 (Φ 0) := by
    have hb : (0 : E) ∈ ball (0 : E) ε := by simpa using hε_pos
    have hpre : ψ ⁻¹' (ball (0 : E) ε) ∈ 𝓝 (Φ 0) :=
      hψ_cont0.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa [hψ0] using hb))
    convert hpre using 1
    ext ξ
    simp [mem_ball, dist_zero_right]
  have hW_nhd : e.target ∩ {ξ : E | ‖ψ ξ‖ < ε} ∈ 𝓝 (Φ 0) :=
    Filter.inter_mem (e.open_target.mem_nhds he_target) hψ_small_nhd
  obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := _root_.mem_nhds_iff.mp hW_nhd
  have hW_target : W ⊆ e.target := fun ξ hξ => (hW_sub hξ).1
  have hW_small : W ⊆ {ξ : E | ‖ψ ξ‖ < ε} := fun ξ hξ => (hW_sub hξ).2
  have hψ_cdAt : ∀ ξ ∈ W, ContDiffAt ℝ ∞ ψ ξ := by
    intro ξ hξ
    have hξ_target : ξ ∈ e.target := hW_target hξ
    have hξ_small : ‖ψ ξ‖ < ε := hW_small hξ
    set x : E := ψ ξ with hx
    have hx_ε : ‖x‖ < ε := by simpa [hx] using hξ_small
    have hx_δ : ‖x‖ < δ := lt_of_lt_of_le hx_ε hε_le_δ
    have hx_δu : ‖x‖ < δ_u := lt_of_lt_of_le hx_ε hε_le_δu
    have hx_δA : ‖x‖ < δ_A := lt_of_lt_of_le hx_ε hε_le_δA
    have hx_c2 : ‖x‖ < expMapC2Radius (I := I) g p := lt_of_lt_of_le hx_ε hε_le_c2
    have hx_ball_u : x ∈ ball (0 : E) δ_u := by
      rw [mem_ball, dist_zero_right]
      exact hx_δu
    have hx_u₀ : x ∈ u₀ := hδu_ball hx_ball_u
    have hx_ball_A : x ∈ ball (0 : E) δ_A := by
      rw [mem_ball, dist_zero_right]
      exact hx_δA
    have hunit_x : IsUnit (A x) := hδA_ball hx_ball_A
    have hsrc_exp : expMap (I := I) g p (show TangentSpace I p from x) ∈ (chartAt H p).source := by
      have hnorm : ‖(1 : ℝ) • (show TangentSpace I p from x : E)‖ < expMapC2Radius (I := I) g p := by
        change ‖(1 : ℝ) • x‖ < expMapC2Radius (I := I) g p
        rw [one_smul]
        exact hx_c2
      have hsrc_one := radialCurve_mem_chartAt_source_of_norm_lt (I := I) g p
        (v := show TangentSpace I p from x) (s := 1) hnorm
      have harg : (1 : ℝ) • (show TangentSpace I p from x) =
          (show TangentSpace I p from x) := one_smul ℝ _
      exact (congrArg (fun z : M => z ∈ (chartAt H p).source)
        (congrArg (expMap (I := I) g p) harg)).mp hsrc_one
    have hmd_exp : ContMDiffAt 𝓘(ℝ, E) I ∞
        (fun u : E => (expMap (I := I) g p (show TangentSpace I p from u) : M)) x :=
      hδ x hx_δ
    have hφ_exp : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I p)
        (expMap (I := I) g p (show TangentSpace I p from x)) :=
      contMDiffAt_extChartAt' (I := I) (n := ∞) (x := p)
        (x' := expMap (I := I) g p (show TangentSpace I p from x)) hsrc_exp
    have hmd_Φ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
        (fun u : E => extChartAt I p (expMap (I := I) g p (show TangentSpace I p from u))) x :=
      hφ_exp.comp x hmd_exp
    have hcdΦx : ContDiffAt ℝ ∞ Φ x := by
      have hfun : (fun u : E => extChartAt I p (expMap (I := I) g p (show TangentSpace I p from u))) = Φ := by
        funext u
        rw [hΦ]
        rfl
      rw [hfun] at hmd_Φ
      exact contMDiffAt_iff_contDiffAt.mp hmd_Φ
    have hf' : HasFDerivAt Φ (A x) x := hA_deriv x hx_u₀
    obtain ⟨u, hu⟩ := hunit_x
    let L : E ≃L[ℝ] E := ContinuousLinearEquiv.unitsEquiv ℝ E u
    have hL : (L : E →L[ℝ] E) = A x := by
      ext x'
      change ContinuousLinearEquiv.unitsEquiv ℝ E u x' = A x x'
      rw [ContinuousLinearEquiv.unitsEquiv_apply, hu]
    have hf'' : HasFDerivAt Φ (L : E →L[ℝ] E) x := by
      simpa [hL] using hf'
    have hψ_cdξ : ContDiffAt ℝ ∞ ψ ξ := by
      have h := e.contDiffAt_symm (a := ξ) (f₀' := L) hξ_target hf'' hcdΦx
      change ContDiffAt ℝ ∞ ψ ξ at h
      exact h
    exact hψ_cdξ
  have hψ_cdOn : ContDiffOn ℝ ∞ ψ W := (IsOpen.contDiffOn_iff hW_open).2 hψ_cdAt
  refine ⟨W, hW_open, ?_, ψ, ?_, hψ_cdOn, ?_⟩
  · rw [← hΦ0]
    exact hW_mem
  · rw [← hΦ0]
    exact hψ0
  · simpa [hΦ] using hleft

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
private lemma radialTransportSection_chartE_repr_eq (g : SmoothRiemannianMetric I M)
    (p : M) (η₀ : TangentSpace I p) {ψ : E → E} {y : M}
    (hy : y ∈ (normalChartAt (I := I) g p).source)
    (hx : ψ (extChartAt I p y) = normalChartAt (I := I) g p y) :
    chartESectionRepr (I := I) p (radialTransportSection (I := I) g p η₀) y =
      radialTransportChartRep g p η₀ (ψ (extChartAt I p y)) 1 := by
  classical
  set σ : Π y : M, TangentSpace I y := radialTransportSection (I := I) g p η₀ with hσ
  set x : E := normalChartAt (I := I) g p y with hx_def
  have hy_exp : y = expMap (I := I) g p (show TangentSpace I p from (1 : ℝ) • x) := by
    have hsymm : (normalChartAt (I := I) g p).symm x = y := by
      rw [hx_def]
      exact normalChartAt_left_inv (I := I) g p hy
    have htgt : x ∈ (normalChartAt (I := I) g p).symm.source := by
      rw [hx_def]
      have hmap : (normalChartAt (I := I) g p) y ∈ (normalChartAt (I := I) g p).target :=
        (normalChartAt (I := I) g p).map_source hy
      simpa using hmap
    have hexp : (normalChartAt (I := I) g p).symm x =
        expMap (I := I) g p (show TangentSpace I p from x) :=
      normalChartAt_symm_apply (I := I) g p htgt
    rw [← hsymm, hexp]
    simp [one_smul]
  calc
    chartESectionRepr (I := I) p σ y
        = chartESectionRepr (I := I) p σ (expMap (I := I) g p
            (show TangentSpace I p from (1 : ℝ) • x)) := by
      rw [← hy_exp]
    _ = radialTransportChartRep g p η₀ x 1 := rfl
    _ = radialTransportChartRep g p η₀ (ψ (extChartAt I p y)) 1 := by
      rw [← hx]

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
theorem radialTransportSection_contMDiffOn (g : SmoothRiemannianMetric I M) (p : M)
    (η₀ : TangentSpace I p) :
    ∃ U : Set M, U ∈ 𝓝 p ∧ U ⊆ radialTransportSectionDomain (I := I) g p ∧
      ContMDiffOn I I.tangent ∞ (T% (radialTransportSection (I := I) g p η₀)) U := by
  classical
  set σ : Π y : M, TangentSpace I y := radialTransportSection (I := I) g p η₀ with hσ
  set φ : M → E := (extChartAt I p : M → E) with hφ
  set Φ : E → E := fun x => φ (expMapE g p x) with hΦ
  obtain ⟨ρ, hρ_pos, hρ_cd⟩ := radialTransportSection_chartE_value_contDiffOn (I := I) g p η₀
  obtain ⟨W, hW_open, hW_φp, ψ, hψ_φp, hψ_cd, hψ_left⟩ :=
    chartExpCoord_localInverse (I := I) g p
  obtain ⟨A, hA_nhd, hA⟩ := hψ_left.exists_mem
  have hNC_cont : ContinuousAt (normalChartAt (I := I) g p) p := by
    have hsrc_nhd : (normalChartAt (I := I) g p).source ∈ 𝓝 p :=
      (normalChartAt_open_source (I := I) g p).mem_nhds (normalChartAt_source (I := I) g p)
    have hNC_at : ContMDiffAt I 𝓘(ℝ, E) 1 (normalChartAt (I := I) g p) p :=
      (normalChartAt_contMDiffOn (I := I) g p p (normalChartAt_source (I := I) g p)).contMDiffAt
        hsrc_nhd
    exact hNC_at.continuousAt
  have hBρ_p : {y : M | ‖normalChartAt (I := I) g p y‖ < ρ} ∈ 𝓝 p := by
    have hρ_nhd : ball (0 : E) ρ ∈ 𝓝 (normalChartAt (I := I) g p p) := by
      rw [normalChartAt_centre (I := I) g p]
      exact isOpen_ball.mem_nhds (by rw [mem_ball, dist_zero_right]; simpa using hρ_pos)
    have hpre : (normalChartAt (I := I) g p) ⁻¹' (ball (0 : E) ρ) ∈ 𝓝 p :=
      hNC_cont.preimage_mem_nhds hρ_nhd
    convert hpre using 1
    ext y
    simp [mem_ball, dist_zero_right]
  let V : Set M := (chartAt H p).source ∩ φ ⁻¹' W ∩ (normalChartAt (I := I) g p).source ∩
    (normalChartAt (I := I) g p) ⁻¹' A ∩ {y : M | ‖normalChartAt (I := I) g p y‖ < ρ}
  have hpV : p ∈ V := by
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact mem_chart_source H p
    · simpa [hφ] using hW_φp
    · exact normalChartAt_source (I := I) g p
    · change normalChartAt (I := I) g p p ∈ A
      rw [normalChartAt_centre (I := I) g p]
      exact mem_of_mem_nhds hA_nhd
    · change ‖normalChartAt (I := I) g p p‖ < ρ
      rw [normalChartAt_centre (I := I) g p]
      simpa using hρ_pos
  have hV_nhd : V ∈ 𝓝 p := by
    have h1 : (chartAt H p).source ∈ 𝓝 p :=
      (chartAt H p).open_source.mem_nhds (mem_chart_source H p)
    have h2 : φ ⁻¹' W ∈ 𝓝 p :=
      (contMDiffAt_extChartAt (I := I) (n := ∞) (x := p)).continuousAt.preimage_mem_nhds
        (hW_open.mem_nhds (by simpa [hφ] using hW_φp))
    have h3 : (normalChartAt (I := I) g p).source ∈ 𝓝 p :=
      (normalChartAt_open_source (I := I) g p).mem_nhds (normalChartAt_source (I := I) g p)
    have h4 : (normalChartAt (I := I) g p) ⁻¹' A ∈ 𝓝 p := by
      have hA_p : A ∈ 𝓝 (normalChartAt (I := I) g p p) := by
        rw [normalChartAt_centre (I := I) g p]
        exact hA_nhd
      exact hNC_cont.preimage_mem_nhds hA_p
    have h5 : {y : M | ‖normalChartAt (I := I) g p y‖ < ρ} ∈ 𝓝 p := hBρ_p
    exact Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem h1 h2) h3) h4) h5
  obtain ⟨U₀, hU₀_sub, hU₀_open, hU₀_mem⟩ := _root_.mem_nhds_iff.mp hV_nhd
  have hident : ∀ y ∈ V,
      ψ (φ y) = normalChartAt (I := I) g p y ∧
        chartESectionRepr (I := I) p σ y = radialTransportChartRep g p η₀ (ψ (φ y)) 1 := by
    intro y hyV
    have hy_nc : y ∈ (normalChartAt (I := I) g p).source := hyV.1.1.2
    have hyA : normalChartAt (I := I) g p y ∈ A := hyV.1.2
    set x : E := normalChartAt (I := I) g p y with hx
    have hxA : x ∈ A := by simpa [hx] using hyA
    have hψΦx : ψ (extChartAt I p (expMapE g p x)) = x := hA x hxA
    have hy_exp : y = expMap (I := I) g p (show TangentSpace I p from (1 : ℝ) • x) := by
      have hsymm : (normalChartAt (I := I) g p).symm x = y := by
        rw [hx]
        exact normalChartAt_left_inv (I := I) g p hy_nc
      have htgt : x ∈ (normalChartAt (I := I) g p).symm.source := by
        rw [hx]
        have hmap : (normalChartAt (I := I) g p) y ∈ (normalChartAt (I := I) g p).target :=
          (normalChartAt (I := I) g p).map_source hy_nc
        simpa using hmap
      have hexp : (normalChartAt (I := I) g p).symm x =
          expMap (I := I) g p (show TangentSpace I p from x) :=
        normalChartAt_symm_apply (I := I) g p htgt
      rw [← hsymm, hexp]
      simp [one_smul]
    have hΦx : Φ x = φ y := by
      have hE : expMapE g p x = expMap (I := I) g p (show TangentSpace I p from (1 : ℝ) • x) := by
        simp [expMapE, one_smul]
      calc
        Φ x = φ (expMapE g p x) := by rw [hΦ]
        _ = φ (expMap (I := I) g p (show TangentSpace I p from (1 : ℝ) • x)) := by rw [hE]
        _ = φ y := by rw [← hy_exp]
    have hx_eq : ψ (φ y) = x := by
      rw [← hΦx]
      change ψ (Φ x) = x at hψΦx
      exact hψΦx
    refine ⟨?_, ?_⟩
    · simpa [hx] using hx_eq
    · exact radialTransportSection_chartE_repr_eq (I := I) g p η₀ hy_nc hx_eq
  let D : Set M := radialTransportSectionDomain (I := I) g p
  let U : Set M := U₀ ∩ D
  refine ⟨U, ?_, ?_, ?_⟩
  · exact Filter.inter_mem (hU₀_open.mem_nhds hU₀_mem)
      ((radialTransportSectionDomain_isOpen (I := I) g p).mem_nhds
        (mem_radialTransportSectionDomain_self (I := I) g p))
  · intro y hy
    exact hy.2
  · intro y hy
    have hy₀ : y ∈ U₀ := hy.1
    have hyV : y ∈ V := hU₀_sub hy₀
    have hy_source : y ∈ (chartAt H p).source := hyV.1.1.1.1
    have hyφW : φ y ∈ W := hyV.1.1.1.2
    have hyBρ : ‖normalChartAt (I := I) g p y‖ < ρ := hyV.2
    set x : E := normalChartAt (I := I) g p y with hx
    have hxρ : ‖x‖ < ρ := by simpa [hx] using hyBρ
    have hx_eq : ψ (φ y) = x := by
      have := (hident y hyV).1
      simpa [hx] using this
    have hR : ContDiffAt ℝ ∞ (fun x' : E => radialTransportChartRep g p η₀ x' 1) (ψ (φ y)) := by
      rw [hx_eq]
      have hx_ball : x ∈ ball (0 : E) ρ := by
        rw [mem_ball, dist_zero_right]
        exact hxρ
      exact hρ_cd.contDiffAt (isOpen_ball.mem_nhds hx_ball)
    have hFφ : ContMDiffAt I 𝓘(ℝ, E) ∞
        (fun y' : M => radialTransportChartRep g p η₀ (ψ (φ y')) 1) y := by
      have hψy : ContDiffAt ℝ ∞ ψ (φ y) :=
        hψ_cd.contDiffAt (hW_open.mem_nhds hyφW)
      have hF : ContDiffAt ℝ ∞ (fun ξ : E => radialTransportChartRep g p η₀ (ψ ξ) 1) (φ y) :=
        hR.comp (φ y) hψy
      have hF_md : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
          (fun ξ : E => radialTransportChartRep g p η₀ (ψ ξ) 1) (φ y) :=
        hF.contMDiffAt
      have hφy : ContMDiffAt I 𝓘(ℝ, E) ∞ φ y :=
        contMDiffAt_extChartAt' (I := I) (n := ∞) (x := p) (x' := y) hy_source
      exact hF_md.comp y hφy
    have hchart_y : ContMDiffAt I 𝓘(ℝ, E) ∞ (chartESectionRepr (I := I) p σ) y := by
      refine hFφ.congr_of_eventuallyEq ?_
      filter_upwards [hU₀_open.mem_nhds hy₀] with y' hy'
      exact (hident y' (hU₀_sub hy')).2
    have hy_base : y ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hy_source
    have hsec : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (T% σ) y :=
      (contMDiffAt_section_iff_chartE I p σ hy_base).mpr hchart_y
    exact hsec.contMDiffWithinAt

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_localized_radial_transport_sections
    {ι : Type*} [Finite ι]
    (g : SmoothRiemannianMetric I M) (p : M) (v : ι → TangentSpace I p) :
    ∃ (χ : SmoothBumpFunction I p)
      (W : ι → ContMDiffSection I E ∞ (TangentSpace I : M → Type _)),
      tsupport (χ : M → ℝ) ⊆ radialTransportSectionDomain (I := I) g p ∧
      (∀ i y, W i y = χ y • radialTransportSection (I := I) g p (v i) y) ∧
      (∀ᶠ y in 𝓝 p, ∀ i, W i y = radialTransportSection (I := I) g p (v i) y) := by
  classical
  choose U hU_nhds _ hU_smooth using
    fun i : ι => radialTransportSection_contMDiffOn (I := I) g p (v i)
  let D : Set M := radialTransportSectionDomain (I := I) g p
  let V : Set M := interior (D ∩ ⋂ i : ι, U i)
  have hD_nhds : D ∈ 𝓝 p :=
    (radialTransportSectionDomain_isOpen (I := I) g p).mem_nhds
      (mem_radialTransportSectionDomain_self (I := I) g p)
  have hInter_nhds : (⋂ i : ι, U i) ∈ 𝓝 p := Filter.iInter_mem.mpr hU_nhds
  have hpV : p ∈ V :=
    mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hD_nhds hInter_nhds)
  have hV_open : IsOpen V := isOpen_interior
  have hV_nhds : V ∈ 𝓝 p := hV_open.mem_nhds hpV
  obtain ⟨χ, hχ_tsupport⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (c := p) hV_nhds).ex_mem
  let W : ι → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) := fun i =>
    ⟨fun y => χ y • radialTransportSection (I := I) g p (v i) y,
      ContMDiffOn.smul_section_of_tsupport
        χ.contMDiff.contMDiffOn hV_open hχ_tsupport
          ((hU_smooth i).mono (interior_subset.trans
            (inter_subset_right.trans (iInter_subset U i))))⟩
  refine ⟨χ, W, ?_, ?_, ?_⟩
  · exact hχ_tsupport.trans (interior_subset.trans inter_subset_left)
  · intro i y
    rfl
  · filter_upwards [χ.eventuallyEq_one] with y hy i
    change χ y • radialTransportSection (I := I) g p (v i) y = _
    have hy' : χ y = 1 := by simpa using hy
    rw [hy', one_smul]

end RadialTransportSectionSmooth

end Variation
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelTransport/Radial/Basic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelTransport/Radial/TensorExtension.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open Bundle Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [manifoldOne : IsManifold I 1 M]
variable [IsManifold I 2 M] [IsManifold I 3 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [NeZero (Module.finrank ℝ E)]
variable [T2Space (TangentBundle I M)]
variable [boundaryless : I.Boundaryless]

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
  [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] in
private theorem inner0S_four_orthonormalBasis_sq
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A B : Tensor04At (I := I) (M := M) x) :
    inner0S (I := I) g x 4 A B =
      ∑ I0 : Fin 4 → Fin 3,
        A (fun a => basis (I0 a)) * B (fun a => basis (I0 a)) := by
  classical
  let gInv : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 1 else 0
  have hinv : MetricInverseInBasis (I := I) g x basis gInv := by
    intro i j
    constructor
    · calc
        (∑ k : Fin 3, gInv i k * g.inner x (basis k) (basis j))
            = g.inner x (basis i) (basis j) := by
              rw [Finset.sum_eq_single i]
              · simp [gInv]
              · intro k _ hk
                have hik : i ≠ k := Ne.symm hk
                simp [gInv, hik]
              · intro hi
                exact False.elim (hi (Finset.mem_univ i))
        _ = if i = j then 1 else 0 := by
              simpa [delta3] using horth i j
    · calc
        (∑ k : Fin 3, g.inner x (basis i) (basis k) * gInv k j)
            = g.inner x (basis i) (basis j) := by
              rw [Finset.sum_eq_single j]
              · simp [gInv]
              · intro k _ hk
                have hkj : k ≠ j := Ne.symm (Ne.symm hk)
                simp [gInv, hkj]
              · intro hj
                exact False.elim (hj (Finset.mem_univ j))
        _ = if i = j then 1 else 0 := by
              simpa [delta3] using horth i j
  have hdelta : ∀ I0 J0 : Fin 4 → Fin 3,
      (∏ a : Fin 4, gInv (I0 a) (J0 a)) = if I0 = J0 then 1 else 0 := by
    intro I0 J0
    by_cases hIJ : I0 = J0
    · subst J0
      simp [gInv]
    · have hne : ∃ a : Fin 4, I0 a ≠ J0 a := by
        by_contra h
        apply hIJ
        funext a
        by_contra hne'
        exact h ⟨a, hne'⟩
      rcases hne with ⟨a, hne⟩
      have hzero : gInv (I0 a) (J0 a) = 0 := by
        simp [gInv, hne]
      rw [Finset.prod_eq_zero (Finset.mem_univ a) hzero]
      rw [ite_eq_right hIJ]
  calc
    inner0S (I := I) g x 4 A B
        = coordInner0S (I := I) (x := x) 4 gInv A B basis := by
            exact inner0S_eq_coord (I := I) g x 4 basis gInv hinv A B
    _ = ∑ I0 : Fin 4 → Fin 3, ∑ J0 : Fin 4 → Fin 3,
          (∏ a : Fin 4, gInv (I0 a) (J0 a)) * A (fun a => basis (I0 a)) *
            B (fun a => basis (J0 a)) := by
          unfold coordInner0S
          apply Finset.sum_congr rfl
          intro I0 _
          apply Finset.sum_congr rfl
          intro J0 _
          simp
    _ = ∑ I0 : Fin 4 → Fin 3, A (fun a => basis (I0 a)) * B (fun a => basis (I0 a)) := by
          apply Finset.sum_congr rfl
          intro I0 _
          simp_rw [hdelta I0]
          rw [Finset.sum_eq_single I0]
          · simp
          · intro J0 _ hJ0
            rw [ite_eq_right (Ne.symm hJ0)]
            ring
          · intro hJ0
            exact False.elim (hJ0 (Finset.mem_univ I0))

section RadialTransportLinear

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M]
    [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem radialParallelTransportSection_add [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M)
    {X : TangentSpace I p} (hX : ‖(X : E)‖ < radialRadius (I := I) g p)
    (u w : TangentSpace I p) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    radialParallelTransportSection (I := I) g p hX (u + w) t =
      radialParallelTransportSection (I := I) g p hX u t +
        radialParallelTransportSection (I := I) g p hX w t := by
  classical
  let γ : ℝ → M := fun s => expMap (I := I) g p (s • X)
  let Puv : ∀ s, TangentSpace I (γ s) := radialParallelTransportSection (I := I) g p hX (u + w)
  let Pu : ∀ s, TangentSpace I (γ s) := radialParallelTransportSection (I := I) g p hX u
  let Pw : ∀ s, TangentSpace I (γ s) := radialParallelTransportSection (I := I) g p hX w
  let Y₁ : ℝ → E := chartRepAt (I := I) γ Puv 0
  let Y₂ : ℝ → E := chartRepAt (I := I) γ Pu 0 + chartRepAt (I := I) γ Pw 0
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 2 := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let U : Set ℝ := {s : ℝ | ‖s • (X : E)‖ < expMapC2Radius (I := I) g p}
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ U := by
    intro s hs
    exact norm_smul_lt_expMapC2Radius_of_lt_radialRadius (I := I) g p hX (hIcc_sub hs)
  have hcd : ContDiffOn ℝ 2 (chartCurve (I := I) p γ) U := by
    simpa [γ, U] using (radialCurve_chartCurve_contDiffOn (I := I) g p (v := X))
  have hcd1 : ContDiffOn ℝ 1 (chartCurve (I := I) p γ) U :=
    hcd.of_le (WithTop.coe_le_coe.2 (by norm_num : (1 : ℕ∞) ≤ (2 : ℕ∞)))
  have hu : ContinuousOn (fun τ : ℝ => deriv (chartCurve (I := I) p γ) τ) (Set.Icc 0 1) := by
    have hd : ContDiffOn ℝ 0 (deriv (chartCurve (I := I) p γ)) U :=
      hcd1.deriv_of_isOpen (radialCurve_domain_isOpen (I := I) g p X)
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ (1 : WithTop ℕ∞))
    exact (hd.continuousOn).mono hsub
  have hγ : ContinuousOn (chartCurve (I := I) p γ) (Set.Icc 0 1) := by
    have hφ : ContinuousOn (extChartAt I p) (extChartAt I p).source :=
      continuousOn_extChartAt (I := I) p
    have hmaps : Set.MapsTo γ (Set.Icc 0 1) (extChartAt I p).source := by
      intro s hs
      rw [extChartAt_source]
      exact radialCurve_mem_chartAt_source_of_lt_radialRadius (I := I) g p hX (hIcc_sub hs)
    have hγcont : ContinuousOn γ U :=
      (radialCurve_contMDiffOn_two (I := I) g p (v := X)).continuousOn
    exact hφ.comp (hγcont.mono hsub) hmaps
  have hsrc : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ (chartAt H p).source := by
    intro τ hτ
    exact radialCurve_mem_chartAt_source_of_lt_radialRadius (I := I) g p hX (hIcc_sub hτ)
  have hODE : ∀ (η₀ : TangentSpace I p), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX η₀) 0)
        (- chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p γ) τ)
          (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX η₀) 0 τ)
          (chartCurve (I := I) p γ τ))
        (Set.Icc (0 : ℝ) 1) τ := by
    intro η₀ τ hτ
    have hd := radialParallelTransportSection_ode (I := I) g p hX η₀ (hIcc_sub hτ)
    exact hd.mono (by intro s hs; exact hIcc_sub hs)
  have hY₁ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Y₁
      (- chartChristoffelContraction (I := I) g p
        (deriv (chartCurve (I := I) p γ) τ) (Y₁ τ) (chartCurve (I := I) p γ τ))
      (Set.Icc (0 : ℝ) 1) τ := by
    intro τ hτ
    have hd := hODE (u + w) τ hτ
    simpa [Y₁, Puv] using hd
  have hY₂ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Y₂
      (- chartChristoffelContraction (I := I) g p
        (deriv (chartCurve (I := I) p γ) τ) (Y₂ τ) (chartCurve (I := I) p γ τ))
      (Set.Icc (0 : ℝ) 1) τ := by
    intro τ hτ
    have hdu := hODE u τ hτ
    have hdw := hODE w τ hτ
    have hsum := hdu.add hdw
    have hfun : (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX u) 0 +
          chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX w) 0) = Y₂ := by
      rfl
    have hderiv : - chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p γ) τ)
          (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX u) 0 τ)
          (chartCurve (I := I) p γ τ) +
        - chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p γ) τ)
          (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX w) 0 τ)
          (chartCurve (I := I) p γ τ) =
        - chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p γ) τ) (Y₂ τ) (chartCurve (I := I) p γ τ) := by
        rw [show Y₂ τ = chartRepAt (I := I) γ Pu 0 τ + chartRepAt (I := I) γ Pw 0 τ by rfl]
        rw [show chartRepAt (I := I) γ Pu 0 τ = chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX u) 0 τ by rfl]
        rw [show chartRepAt (I := I) γ Pw 0 τ = chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX w) 0 τ by rfl]
        rw [ChartChristoffel.contraction_add_right]
        abel
    convert hsum using 1
    · exact hderiv.symm
  have h0eq : Y₁ 0 = Y₂ 0 := by
    dsimp [Y₁, Y₂]
    have h1 : (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0)
        (radialParallelTransportSection (I := I) g p hX (u + w) 0) =
      (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0) u +
        (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0) w := by
      rw [radialParallelTransportSection_initial (I := I) g p hX (u + w)]
      exact map_add ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0)) u w
    simpa [Puv, Pu, Pw, radialParallelTransportSection_initial] using h1
  have hEq01 : Set.EqOn Y₁ Y₂ (Set.Icc (0 : ℝ) 1) :=
    parallel_local_uniqueness_on_Icc (I := I) g p γ
      (fun τ => deriv (chartCurve (I := I) p γ) τ) (by norm_num) ⟨le_rfl, by norm_num⟩
      hu hγ hsrc hY₁ hY₂ h0eq
  have hEq_t : Y₁ t = Y₂ t := hEq01 ht
  have hchart : chartRepAt (I := I) γ Puv 0 t = chartRepAt (I := I) γ Pu 0 t + chartRepAt (I := I) γ Pw 0 t := by
    simpa [Y₁, Y₂] using hEq_t
  have hmem : γ t ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hsrc t ht
  have hsec : Puv t = Pu t + Pw t := by
    change (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ t) (Puv t) =
      (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ t) (Pu t) +
        (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ t) (Pw t) at hchart
    rw [show γ 0 = p from (radialCurve_zero (I := I) g p X)] at hchart
    have hround_l : (trivializationAt E (TangentSpace I) p).symmL ℝ (γ t)
        ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γ t) (Puv t)) = Puv t :=
      (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hmem (Puv t)
    have hround_r : (trivializationAt E (TangentSpace I) p).symmL ℝ (γ t)
        ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γ t) (Pu t) +
          (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γ t) (Pw t)) = Pu t + Pw t := by
      rw [map_add]
      rw [(trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hmem (Pu t)]
      rw [(trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hmem (Pw t)]
    exact hround_l.symm.trans ((congrArg ((trivializationAt E (TangentSpace I) p).symmL ℝ (γ t)) hchart).trans hround_r)
  simpa [Puv, Pu, Pw, γ] using hsec

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem radialParallelTransportSection_smul [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M)
    {X : TangentSpace I p} (hX : ‖(X : E)‖ < radialRadius (I := I) g p)
    (c : ℝ) (u : TangentSpace I p) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    radialParallelTransportSection (I := I) g p hX (c • u) t =
      c • radialParallelTransportSection (I := I) g p hX u t := by
  classical
  by_cases hc : c = 0
  · subst c
    have hz : radialParallelTransportSection (I := I) g p hX 0 t = 0 := by
      have hadd : radialParallelTransportSection (I := I) g p hX (0 + 0) t =
          radialParallelTransportSection (I := I) g p hX 0 t + radialParallelTransportSection (I := I) g p hX 0 t :=
        radialParallelTransportSection_add (I := I) g p hX 0 0 ht
      have hleft : radialParallelTransportSection (I := I) g p hX (0 + 0) t =
          radialParallelTransportSection (I := I) g p hX 0 t := by
        congr 1
        abel
      exact add_left_cancel (a := radialParallelTransportSection (I := I) g p hX 0 t)
        (b := radialParallelTransportSection (I := I) g p hX 0 t)
        (c := (0 : TangentSpace I (expMap (I := I) g p (t • X)))) (by
          rw [add_zero]
          exact (hadd.symm.trans hleft))
    rw [show (0 : ℝ) • u = 0 by exact zero_smul ℝ u]
    rw [show (0 : ℝ) • radialParallelTransportSection (I := I) g p hX u t = 0 by
      exact zero_smul ℝ (radialParallelTransportSection (I := I) g p hX u t)]
    exact hz
  · let γ : ℝ → M := fun s => expMap (I := I) g p (s • X)
    let Pcu : ∀ s, TangentSpace I (γ s) := radialParallelTransportSection (I := I) g p hX (c • u)
    let Pu : ∀ s, TangentSpace I (γ s) := radialParallelTransportSection (I := I) g p hX u
    let Y₁ : ℝ → E := chartRepAt (I := I) γ Pcu 0
    let Y₂ : ℝ → E := c • chartRepAt (I := I) γ Pu 0
    have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 2 := by
      intro s hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    let U : Set ℝ := {s : ℝ | ‖s • (X : E)‖ < expMapC2Radius (I := I) g p}
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ U := by
      intro s hs
      exact norm_smul_lt_expMapC2Radius_of_lt_radialRadius (I := I) g p hX (hIcc_sub hs)
    have hcd : ContDiffOn ℝ 2 (chartCurve (I := I) p γ) U := by
      simpa [γ, U] using (radialCurve_chartCurve_contDiffOn (I := I) g p (v := X))
    have hcd1 : ContDiffOn ℝ 1 (chartCurve (I := I) p γ) U :=
      hcd.of_le (WithTop.coe_le_coe.2 (by norm_num : (1 : ℕ∞) ≤ (2 : ℕ∞)))
    have hu : ContinuousOn (fun τ : ℝ => deriv (chartCurve (I := I) p γ) τ) (Set.Icc 0 1) := by
      have hd : ContDiffOn ℝ 0 (deriv (chartCurve (I := I) p γ)) U :=
        hcd1.deriv_of_isOpen (radialCurve_domain_isOpen (I := I) g p X)
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ (1 : WithTop ℕ∞))
      exact (hd.continuousOn).mono hsub
    have hγ : ContinuousOn (chartCurve (I := I) p γ) (Set.Icc 0 1) := by
      have hφ : ContinuousOn (extChartAt I p) (extChartAt I p).source :=
        continuousOn_extChartAt (I := I) p
      have hmaps : Set.MapsTo γ (Set.Icc 0 1) (extChartAt I p).source := by
        intro s hs
        rw [extChartAt_source]
        exact radialCurve_mem_chartAt_source_of_lt_radialRadius (I := I) g p hX (hIcc_sub hs)
      have hγcont : ContinuousOn γ U :=
        (radialCurve_contMDiffOn_two (I := I) g p (v := X)).continuousOn
      exact hφ.comp (hγcont.mono hsub) hmaps
    have hsrc : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ (chartAt H p).source := by
      intro τ hτ
      exact radialCurve_mem_chartAt_source_of_lt_radialRadius (I := I) g p hX (hIcc_sub hτ)
    have hODE : ∀ (η₀ : TangentSpace I p), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX η₀) 0)
          (- chartChristoffelContraction (I := I) g p
            (deriv (chartCurve (I := I) p γ) τ)
            (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX η₀) 0 τ)
            (chartCurve (I := I) p γ τ))
          (Set.Icc (0 : ℝ) 1) τ := by
      intro η₀ τ hτ
      have hd := radialParallelTransportSection_ode (I := I) g p hX η₀ (hIcc_sub hτ)
      exact hd.mono (by intro s hs; exact hIcc_sub hs)
    have hY₁ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Y₁
        (- chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p γ) τ) (Y₁ τ) (chartCurve (I := I) p γ τ))
        (Set.Icc (0 : ℝ) 1) τ := by
      intro τ hτ
      have hd := hODE (c • u) τ hτ
      simpa [Y₁, Pcu] using hd
    have hY₂ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Y₂
        (- chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p γ) τ) (Y₂ τ) (chartCurve (I := I) p γ τ))
        (Set.Icc (0 : ℝ) 1) τ := by
      intro τ hτ
      have hdu := hODE u τ hτ
      have hsmul := hdu.const_smul c
      have hfun : (c • chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX u) 0) = Y₂ := by
        rfl
      have hderiv : c • (- chartChristoffelContraction (I := I) g p
            (deriv (chartCurve (I := I) p γ) τ)
            (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX u) 0 τ)
            (chartCurve (I := I) p γ τ)) =
          - chartChristoffelContraction (I := I) g p
            (deriv (chartCurve (I := I) p γ) τ) (Y₂ τ) (chartCurve (I := I) p γ τ) := by
        rw [show Y₂ τ = c • chartRepAt (I := I) γ Pu 0 τ by rfl]
        rw [show chartRepAt (I := I) γ Pu 0 τ = chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX u) 0 τ by rfl]
        rw [ChartChristoffel.contraction_smul_right]
        rw [smul_neg]
      convert hsmul using 1
      · exact hderiv.symm
    have h0eq : Y₁ 0 = Y₂ 0 := by
      dsimp [Y₁, Y₂]
      have h1 : (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0)
          (radialParallelTransportSection (I := I) g p hX (c • u) 0) =
          c • (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0)
            (radialParallelTransportSection (I := I) g p hX u 0) := by
        rw [radialParallelTransportSection_initial (I := I) g p hX (c • u)]
        rw [radialParallelTransportSection_initial (I := I) g p hX u]
        exact map_smul ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0)) c u
      simpa [Pcu, Pu, radialParallelTransportSection_initial] using h1
    have hEq01 : Set.EqOn Y₁ Y₂ (Set.Icc (0 : ℝ) 1) :=
      parallel_local_uniqueness_on_Icc (I := I) g p γ
        (fun τ => deriv (chartCurve (I := I) p γ) τ) (by norm_num) ⟨le_rfl, by norm_num⟩
        hu hγ hsrc hY₁ hY₂ h0eq
    have hEq_t : Y₁ t = Y₂ t := hEq01 ht
    have hchart : chartRepAt (I := I) γ Pcu 0 t = c • chartRepAt (I := I) γ Pu 0 t := by
      simpa [Y₁, Y₂] using hEq_t
    have hmem : γ t ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hsrc t ht
    have hsec : Pcu t = c • Pu t := by
      change (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ t) (Pcu t) =
        c • (trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ t) (Pu t) at hchart
      rw [show γ 0 = p from (radialCurve_zero (I := I) g p X)] at hchart
      have hround_l : (trivializationAt E (TangentSpace I) p).symmL ℝ (γ t)
          ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γ t) (Pcu t)) = Pcu t :=
        (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hmem (Pcu t)
      have hround_r : (trivializationAt E (TangentSpace I) p).symmL ℝ (γ t)
          (c • (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ (γ t) (Pu t)) = c • Pu t := by
        rw [map_smul]
        rw [(trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hmem (Pu t)]
      exact hround_l.symm.trans ((congrArg ((trivializationAt E (TangentSpace I) p).symmL ℝ (γ t)) hchart).trans hround_r)
    simpa [Pcu, Pu, γ] using hsec

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem radialTransportSection_linear_add [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M)
    (u w : TangentSpace I p) (y : M) :
    radialTransportSection g p (u + w) y =
      radialTransportSection g p u y + radialTransportSection g p w y := by
  classical
  by_cases hy : y ∈ radialTransportSectionDomain (I := I) g p
  · rw [radialTransportSection]
    have hcond : y ∈ (normalChartAt (I := I) g p).source ∧
        ‖normalChartAt (I := I) g p y‖ < radialRadius (I := I) g p := by
      simpa [radialTransportSectionDomain] using hy
    simp_rw [radialTransportSection, dite_eq_left hcond]
    exact radialParallelTransportSection_add (I := I) g p hcond.2 u w (t := 1)
      ⟨by norm_num, by norm_num⟩
  · have hnot : ¬(y ∈ (normalChartAt (I := I) g p).source ∧
        ‖normalChartAt (I := I) g p y‖ < radialRadius (I := I) g p) := by
      simpa [radialTransportSectionDomain] using hy
    simp_rw [radialTransportSection, dite_eq_right hnot]
    simp

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem radialTransportSection_linear_smul [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M)
    (c : ℝ) (u : TangentSpace I p) (y : M) :
    radialTransportSection g p (c • u) y = c • radialTransportSection g p u y := by
  classical
  by_cases hy : y ∈ radialTransportSectionDomain (I := I) g p
  · rw [radialTransportSection]
    have hcond : y ∈ (normalChartAt (I := I) g p).source ∧
        ‖normalChartAt (I := I) g p y‖ < radialRadius (I := I) g p := by
      simpa [radialTransportSectionDomain] using hy
    simp_rw [radialTransportSection, dite_eq_left hcond]
    exact radialParallelTransportSection_smul (I := I) g p hcond.2 c u (t := 1)
      ⟨by norm_num, by norm_num⟩
  · have hnot : ¬(y ∈ (normalChartAt (I := I) g p).source ∧
        ‖normalChartAt (I := I) g p y‖ < radialRadius (I := I) g p) := by
      simpa [radialTransportSectionDomain] using hy
    simp_rw [radialTransportSection, dite_eq_right hnot]
    simp

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private lemma radialParallelTransportSection_chartGram_hasDerivAt_zero
    (g : SmoothRiemannianMetric I M) (p : M)
    {X : TangentSpace I p} (hX : ‖(X : E)‖ < radialRadius (I := I) g p)
    (u w : TangentSpace I p) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 2) :
    let _ := manifoldOne
    let _ := boundaryless
    HasDerivAt (fun τ : ℝ =>
      chartGramAlongCurve (I := I) g p (fun τ0 : ℝ => expMap (I := I) g p (τ0 • X))
        (chartRepAt (I := I) (fun τ0 : ℝ => expMap (I := I) g p (τ0 • X))
          (radialParallelTransportSection (I := I) g p hX u) 0)
        (chartRepAt (I := I) (fun τ0 : ℝ => expMap (I := I) g p (τ0 • X))
          (radialParallelTransportSection (I := I) g p hX w) 0) τ) 0 t := by
  dsimp only
  classical
  let γ : ℝ → M := fun t0 => expMap (I := I) g p (t0 • X)
  let Pu : ∀ t0, TangentSpace I (γ t0) := radialParallelTransportSection (I := I) g p hX u
  let Pw : ∀ t0, TangentSpace I (γ t0) := radialParallelTransportSection (I := I) g p hX w
  let V : ℝ → E := chartRepAt (I := I) γ Pu 0
  let W : ℝ → E := chartRepAt (I := I) γ Pw 0
  let uPrime : ℝ → E := fun t0 => deriv (chartCurve (I := I) p γ) t0
  let o : Set ℝ := Set.Ioo (-1 : ℝ) 2
  have hdom : ∀ t0 : ℝ, t0 ∈ o → ‖t0 • (X : E)‖ < expMapC2Radius (I := I) g p := by
    intro t0 ht0
    exact norm_smul_lt_expMapC2Radius_of_lt_radialRadius (I := I) g p hX ⟨ht0.1.le, ht0.2.le⟩
  have hIcc : ∀ t0 : ℝ, t0 ∈ o → t0 ∈ Set.Icc (-1 : ℝ) 2 := by
    intro t0 ht0
    exact ⟨ht0.1.le, ht0.2.le⟩
  have hγdiff : ∀ t0 : ℝ, t0 ∈ o → DifferentiableAt ℝ (chartCurve (I := I) p γ) t0 := by
    intro t0 ht0
    let U : Set ℝ := {u0 : ℝ | ‖u0 • (X : E)‖ < expMapC2Radius (I := I) g p}
    have hcd : ContDiffOn ℝ 2 (chartCurve (I := I) p γ) U := by
      simpa [γ, U] using (radialCurve_chartCurve_contDiffOn (I := I) g p (v := X))
    have hUnhd : U ∈ 𝓝 t0 := (radialCurve_domain_isOpen (I := I) g p X).mem_nhds (hdom t0 ht0)
    exact (hcd.contDiffAt hUnhd).differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hsrc_o : ∀ t0 ∈ o, γ t0 ∈ (chartAt H p).source := by
    intro t0 ht0
    exact radialCurve_mem_chartAt_source_of_lt_radialRadius (I := I) g p hX (hIcc t0 ht0)
  have hmem : ∀ t0 ∈ o, chartCurve (I := I) p γ t0 ∈ interior (extChartAt I p).target := by
    intro t0 ht0
    have hxsrc : γ t0 ∈ (extChartAt I p).source := by
      rw [extChartAt_source]
      exact hsrc_o t0 ht0
    have hxtarget : chartCurve (I := I) p γ t0 ∈ (extChartAt I p).target :=
      (extChartAt I p).map_source hxsrc
    exact extChartAt_target_subset_interior_of_boundaryless (I := I) p hxtarget
  have hVpar : IsParallelChart (I := I) g p γ uPrime V o := by
    constructor
    · intro t0 ht0
      exact (hγdiff t0 ht0).hasDerivAt
    · intro t0 ht0
      have hd := radialParallelTransportSection_ode (I := I) g p hX u (hIcc t0 ht0)
      have hd' : HasDerivAt (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX u) 0)
          (- chartChristoffelContraction (I := I) g p (uPrime t0)
            (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX u) 0 t0)
            (chartCurve (I := I) p γ t0)) t0 :=
        hd.hasDerivAt (Icc_mem_nhds ht0.1 ht0.2)
      simpa [V, Pu] using hd'
  have hWpar : IsParallelChart (I := I) g p γ uPrime W o := by
    constructor
    · intro t0 ht0
      exact (hγdiff t0 ht0).hasDerivAt
    · intro t0 ht0
      have hd := radialParallelTransportSection_ode (I := I) g p hX w (hIcc t0 ht0)
      have hd' : HasDerivAt (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX w) 0)
          (- chartChristoffelContraction (I := I) g p (uPrime t0)
            (chartRepAt (I := I) γ (radialParallelTransportSection (I := I) g p hX w) 0 t0)
            (chartCurve (I := I) p γ t0)) t0 :=
        hd.hasDerivAt (Icc_mem_nhds ht0.1 ht0.2)
      simpa [W, Pw] using hd'
  have hderiv : ∀ t0 ∈ o, HasDerivAt
      (fun τ : ℝ => chartGramAlongCurve (I := I) g p γ V W τ) 0 t0 := by
    intro t0 ht0
    let Vprime : ℝ → E := fun _ => - chartChristoffelContraction (I := I) g p (uPrime t0) (V t0)
      (chartCurve (I := I) p γ t0)
    let Wprime : ℝ → E := fun _ => - chartChristoffelContraction (I := I) g p (uPrime t0) (W t0)
      (chartCurve (I := I) p γ t0)
    have hV : HasDerivAt V (Vprime t0) t0 := by
      simpa [Vprime] using (hVpar.hasDerivAt ht0)
    have hW : HasDerivAt W (Wprime t0) t0 := by
      simpa [Wprime] using (hWpar.hasDerivAt ht0)
    have hmain := chartGramAlongCurve_hasDerivAt_covariant (I := I) g p γ V W
      (uPrime := uPrime) (Vprime := Vprime) (Wprime := Wprime) (t := t0)
      ((hγdiff t0 ht0).hasDerivAt) (hmem t0 ht0) hV hW
    have hVzero : Vprime t0 + chartChristoffelContraction (I := I) g p (uPrime t0) (V t0)
        (chartCurve (I := I) p γ t0) = 0 := by
      simp [Vprime]
    have hWzero : Wprime t0 + chartChristoffelContraction (I := I) g p (uPrime t0) (W t0)
        (chartCurve (I := I) p γ t0) = 0 := by
      simp [Wprime]
    rw [hVzero, hWzero] at hmain
    simpa [hVzero, hWzero] using hmain
  have hgoal : HasDerivAt (fun τ : ℝ =>
      chartGramAlongCurve (I := I) g p γ V W τ) 0 t := hderiv t ht
  simpa [γ, Pu, Pw, V, W] using hgoal

omit [CompleteSpace E] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M]
  [T2Space M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)] in
private lemma chartGramAlongCurve_eq_inner
    (g : SmoothRiemannianMetric I M) (p : M)
    (γ : ℝ → M) (V W : ℝ → E) (t : ℝ)
    (hsrc : γ t ∈ (chartAt H p).source) :
    chartGramAlongCurve (I := I) g p γ V W t =
      g.inner (γ t) ((trivializationAt E (TangentSpace I) p).symmL ℝ (γ t) (V t))
        ((trivializationAt E (TangentSpace I) p).symmL ℝ (γ t) (W t)) := by
  rw [chartGramAlongCurve_def]
  have hgram : ∀ i j : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g p i j (chartCurve (I := I) p γ t) =
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g p (γ t) i j := by
    intro i j
    rw [chartGramOnE_def]
    rw [chartCurve_def]
    rw [(extChartAt I p).left_inv (by rw [extChartAt_source]; exact hsrc)]
  simp_rw [hgram]
  have hmain := inner_eq_chartGramOnE_bilinear_on_baseSet (I := I) g p (x := γ t) (V t) (W t)
  exact hmain.symm


omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialParallelTransportSection_inner_eq
    (g : SmoothRiemannianMetric I M) (p : M)
    {X : TangentSpace I p} (hX : ‖(X : E)‖ < radialRadius (I := I) g p)
    (u w : TangentSpace I p) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 2) :
    let _ := manifoldOne
    let _ := boundaryless
    g.inner (expMap (I := I) g p (s • X))
      (radialParallelTransportSection (I := I) g p hX u s)
      (radialParallelTransportSection (I := I) g p hX w s) = g.inner p u w := by
  dsimp only
  classical
  let γ : ℝ → M := fun t => expMap (I := I) g p (t • X)
  let Pu : ∀ t, TangentSpace I (γ t) := radialParallelTransportSection (I := I) g p hX u
  let Pw : ∀ t, TangentSpace I (γ t) := radialParallelTransportSection (I := I) g p hX w
  let V : ℝ → E := chartRepAt (I := I) γ Pu 0
  let W : ℝ → E := chartRepAt (I := I) γ Pw 0
  let f : ℝ → ℝ := fun t => chartGramAlongCurve (I := I) g p γ V W t
  let o : Set ℝ := Set.Ioo (-1 : ℝ) 2
  have hγ0 : γ 0 = p := by
    dsimp [γ]
    exact radialCurve_zero (I := I) g p X
  have hsrc_o : ∀ t ∈ o, γ t ∈ (chartAt H p).source := by
    intro t ht
    exact radialCurve_mem_chartAt_source_of_lt_radialRadius (I := I) g p hX ⟨ht.1.le, ht.2.le⟩
  have hderiv : ∀ t ∈ o, HasDerivAt f 0 t := by
    intro t ht
    have h := radialParallelTransportSection_chartGram_hasDerivAt_zero (I := I) g p hX u w ht
    simpa [f, γ, Pu, Pw, V, W] using h
  have hconst : f s = f 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hderiv t ht).deriv) hs ⟨by norm_num, by norm_num⟩
  have hfs : f s = g.inner (expMap (I := I) g p (s • X))
      (radialParallelTransportSection (I := I) g p hX u s)
      (radialParallelTransportSection (I := I) g p hX w s) := by
    have hb : (γ s) ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hsrc_o s hs
    have hV₀ : (trivializationAt E (TangentSpace I) p).symmL ℝ (γ s) (V s) = radialParallelTransportSection (I := I) g p hX u s := by
      change (trivializationAt E (TangentSpace I) p).symmL ℝ (γ s)
          ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ s)
            (radialParallelTransportSection (I := I) g p hX u s)) =
        radialParallelTransportSection (I := I) g p hX u s
      rw [hγ0]
      exact (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hb
        (radialParallelTransportSection (I := I) g p hX u s)
    have hW₀ : (trivializationAt E (TangentSpace I) p).symmL ℝ (γ s) (W s) = radialParallelTransportSection (I := I) g p hX w s := by
      change (trivializationAt E (TangentSpace I) p).symmL ℝ (γ s)
          ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ s)
            (radialParallelTransportSection (I := I) g p hX w s)) =
        radialParallelTransportSection (I := I) g p hX w s
      rw [hγ0]
      exact (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hb
        (radialParallelTransportSection (I := I) g p hX w s)
    unfold f
    rw [← hV₀, ← hW₀]
    exact chartGramAlongCurve_eq_inner (I := I) g p γ V W s (hsrc_o s hs)
  have hf0 : f 0 = g.inner p u w := by
    have hb : p ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact mem_chart_source H p
    have hV₀ : (trivializationAt E (TangentSpace I) p).symmL ℝ p (V 0) = u := by
      change (trivializationAt E (TangentSpace I) p).symmL ℝ p
          ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0)
            (radialParallelTransportSection (I := I) g p hX u 0)) = u
      rw [hγ0]
      rw [radialParallelTransportSection_initial (I := I) g p hX u]
      exact (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hb u
    have hW₀ : (trivializationAt E (TangentSpace I) p).symmL ℝ p (W 0) = w := by
      change (trivializationAt E (TangentSpace I) p).symmL ℝ p
          ((trivializationAt E (TangentSpace I) (γ 0)).continuousLinearMapAt ℝ (γ 0)
            (radialParallelTransportSection (I := I) g p hX w 0)) = w
      rw [hγ0]
      rw [radialParallelTransportSection_initial (I := I) g p hX w]
      exact (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (R := ℝ) hb w
    unfold f
    rw [← hV₀, ← hW₀]
    have h := chartGramAlongCurve_eq_inner (I := I) g p γ V W 0 (hsrc_o 0 ⟨by norm_num, by norm_num⟩)
    rw [hγ0] at h
    exact h
  rw [← hfs, ← hf0]
  exact hconst

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportSection_inner_eq
    (g : SmoothRiemannianMetric I M) (p : M) (u w : TangentSpace I p) (y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    let _ := manifoldOne
    let _ := boundaryless
    g.inner y (radialTransportSection g p u y) (radialTransportSection g p w y) = g.inner p u w := by
  dsimp only
  classical
  have hcond : y ∈ (normalChartAt (I := I) g p).source ∧
      ‖normalChartAt (I := I) g p y‖ < radialRadius (I := I) g p := by
    simpa [radialTransportSectionDomain] using hy
  let x : E := normalChartAt (I := I) g p y
  have hEq : y = expMap (I := I) g p ((1 : ℝ) • x) := by
    have hsymm : (normalChartAt (I := I) g p).symm x = y := by
      rw [show x = normalChartAt (I := I) g p y by rfl]
      exact normalChartAt_left_inv (I := I) g p hcond.1
    have htgt : x ∈ (normalChartAt (I := I) g p).symm.source := by
      rw [show x = normalChartAt (I := I) g p y by rfl]
      have hmap : normalChartAt (I := I) g p y ∈ (normalChartAt (I := I) g p).target :=
        (normalChartAt (I := I) g p).map_source hcond.1
      simpa using hmap
    have hexp : (normalChartAt (I := I) g p).symm x = expMap (I := I) g p x :=
      normalChartAt_symm_apply (I := I) g p htgt
    rw [← hsymm, hexp]
    simp
  have hval_u : radialTransportSection g p u y = radialParallelTransportSection (I := I) g p hcond.2 u 1 := by
    simp_rw [radialTransportSection, dite_eq_left hcond]
    with_unfolding_all rfl
  have hval_w : radialTransportSection g p w y = radialParallelTransportSection (I := I) g p hcond.2 w 1 := by
    simp_rw [radialTransportSection, dite_eq_left hcond]
    with_unfolding_all rfl
  have hmain := radialParallelTransportSection_inner_eq (I := I) g p hcond.2 u w (s := 1)
    ⟨by norm_num, by norm_num⟩
  rw [hval_u, hval_w]
  have hbase : g.inner y (radialParallelTransportSection (I := I) g p hcond.2 u 1)
        (radialParallelTransportSection (I := I) g p hcond.2 w 1) =
      g.inner (expMap (I := I) g p ((1 : ℝ) • x))
        (radialParallelTransportSection (I := I) g p hcond.2 u 1)
        (radialParallelTransportSection (I := I) g p hcond.2 w 1) := by
    exact congrArg (fun z : M => g.inner z (radialParallelTransportSection (I := I) g p hcond.2 u 1)
      (radialParallelTransportSection (I := I) g p hcond.2 w 1)) hEq
  rw [hbase]
  with_unfolding_all exact hmain

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem radialTransportSection_injective [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M) (y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    Function.Injective (fun v : TangentSpace I p => radialTransportSection g p v y) := by
  intro v w hvw
  have hmain := radialTransportSection_inner_eq (I := I) g p (v - w) (v - w) y hy
  have hv : radialTransportSection g p (v - w) y = 0 := by
    have hlin : radialTransportSection g p (v - w) y = radialTransportSection g p v y - radialTransportSection g p w y := by
      have h1 := radialTransportSection_linear_add (I := I) g p v (-w) y
      have h2 := radialTransportSection_linear_smul (I := I) g p (-1) w y
      rw [show -w = (-1 : ℝ) • w by simp] at h1
      rw [h2] at h1
      simpa [sub_eq_add_neg] using h1
    simpa [sub_eq_add_neg, hvw] using hlin
  have hzero : g.inner p (v - w) (v - w) = 0 := by
    rw [← hmain]
    rw [hv]
    simp
  exact sub_eq_zero.mp (by
    by_contra hne
    have hpos' : 0 < g.inner p (v - w) (v - w) := g.pos p (v - w) hne
    linarith)


section TensorTransport

local instance tangentSpaceFiniteDimensional (x : M) :
    FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)

noncomputable def radialTransportLinearMapAt (g : SmoothRiemannianMetric I M) (p y : M) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I y :=
  { toFun := fun v => radialTransportSection g p v y
    map_add' := by
      intro a b
      exact radialTransportSection_linear_add (I := I) g p a b y
    map_smul' := by
      intro a b
      exact radialTransportSection_linear_smul (I := I) g p a b y }

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportLinearMapAt_surjective
    (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    Function.Surjective (radialTransportLinearMapAt g p y) := by
  have hT := radialTransportSection_injective (I := I) g p y hy
  with_unfolding_all
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := ℝ) (V := E) (V₂ := E) rfl).mp hT

noncomputable def radialTransportInverseAt
    (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    TangentSpace I y →L[ℝ] TangentSpace I p :=
  let T : TangentSpace I p →ₗ[ℝ] TangentSpace I y := radialTransportLinearMapAt g p y
  let hT : Function.Injective T := by
    intro a b hab
    change radialTransportSection (I := I) g p a y =
      radialTransportSection (I := I) g p b y at hab
    exact radialTransportSection_injective (I := I) g p y hy hab
  let hsurj : Function.Surjective T :=
    radialTransportLinearMapAt_surjective (I := I) g p y hy
  let e : TangentSpace I p ≃ₗ[ℝ] TangentSpace I y := LinearEquiv.ofBijective T ⟨hT, hsurj⟩
  (e.symm.toContinuousLinearEquiv).toContinuousLinearMap

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem radialTransportInverseAt_apply
    (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) (v : TangentSpace I y) :
    let _ := manifoldOne
    let _ := boundaryless
    radialTransportInverseAt g p y hy v =
      (LinearEquiv.ofBijective (radialTransportLinearMapAt g p y)
        (by
          have hT : Function.Injective (radialTransportLinearMapAt g p y) := by
            intro a b hab
            exact radialTransportSection_injective (I := I) g p y hy hab
          have hsurj : Function.Surjective (radialTransportLinearMapAt g p y) :=
            radialTransportLinearMapAt_surjective (I := I) g p y hy
          exact ⟨hT, hsurj⟩)).symm v := by
  dsimp only
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportInverseAt_left_inverse
    (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) (v : TangentSpace I p) :
    radialTransportInverseAt g p y hy (radialTransportLinearMapAt g p y v) = v := by
  rw [radialTransportInverseAt_apply]
  exact (LinearEquiv.ofBijective (radialTransportLinearMapAt g p y) (by
    have hT : Function.Injective (radialTransportLinearMapAt g p y) := by
      intro a b hab
      exact radialTransportSection_injective (I := I) g p y hy hab
    have hsurj : Function.Surjective (radialTransportLinearMapAt g p y) :=
      radialTransportLinearMapAt_surjective (I := I) g p y hy
    exact ⟨hT, hsurj⟩)).symm_apply_apply v

noncomputable def radialTransportSectionTensor
    (g : SmoothRiemannianMetric I M) (p : M)
    (η₀ : Tensor04At (I := I) (M := M) p) : ∀ y : M, Tensor04At (I := I) (M := M) y := by
  classical
  exact fun y =>
    if h : y ∈ radialTransportSectionDomain (I := I) g p then
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 y).symm
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 p η₀).compContinuousLinearMap
          (fun _ : Fin 4 => radialTransportInverseAt g p y h))
    else 0


omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
lemma mem_radialTransportSectionDomain_expMap
    (g : SmoothRiemannianMetric I M) (p : M)
    {X : TangentSpace I p} (hX : ‖(X : E)‖ < radialRadius (I := I) g p)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    let _ := manifoldOne
    let _ := boundaryless
    expMap (I := I) g p (s • X) ∈ radialTransportSectionDomain (I := I) g p := by
  dsimp only
  classical
  have hs_norm : ‖s • (X : E)‖ < expMapC2Radius (I := I) g p :=
    norm_smul_lt_expMapC2Radius_of_lt_radialRadius (I := I) g p hX ⟨hs.1.le, by linarith [hs.2]⟩
  have hs_rad : ‖s • (X : E)‖ < radialRadius (I := I) g p := by
    have hnorm : ‖s • (X : E)‖ ≤ ‖(X : E)‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have habs : |s| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (mul_le_mul_of_nonneg_right habs (norm_nonneg (X : E))).trans_eq (one_mul _)
    exact lt_of_le_of_lt hnorm hX
  unfold radialTransportSectionDomain
  constructor
  · exact expMap_mem_normalChartAt_source_of_norm_lt_radialRadius (I := I) g p hs_norm
  · have hv : normalChartAt (I := I) g p (expMap (I := I) g p (s • X)) = s • (X : E) :=
      normalChartAt_expMap_smul (I := I) g p (X : E) s (ball_subset_normalChartAt_target
        (I := I) g p hs_norm)
    rw [hv]
    exact hs_rad

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportInverseAt_transport_eq
    (g : SmoothRiemannianMetric I M) (p : M)
    {X : TangentSpace I p} (hX : ‖(X : E)‖ < radialRadius (I := I) g p)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1)
    (v : TangentSpace I p) :
    radialTransportInverseAt g p (expMap (I := I) g p (s • X))
      (mem_radialTransportSectionDomain_expMap (I := I) g p hX hs)
      (radialParallelTransportSection (I := I) g p hX v s) = v := by
  classical
  let y : M := expMap (I := I) g p (s • X)
  have hmem : y ∈ radialTransportSectionDomain (I := I) g p :=
    mem_radialTransportSectionDomain_expMap (I := I) g p hX hs
  have h := radialTransportInverseAt_left_inverse (I := I) g p y hmem v
  have hval : radialTransportLinearMapAt g p y v = radialParallelTransportSection (I := I) g p hX v s := by
    dsimp [radialTransportLinearMapAt, y]
    exact radialTransportSection_pullback_eq (I := I) g p v hX hs
  rw [hval] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportSectionTensor_initial
    (g : SmoothRiemannianMetric I M) (p : M)
    (η₀ : Tensor04At (I := I) (M := M) p) :
    radialTransportSectionTensor g p η₀ p = η₀ := by
  classical
  have hmem : p ∈ radialTransportSectionDomain (I := I) g p :=
    mem_radialTransportSectionDomain_self (I := I) g p
  rw [radialTransportSectionTensor]
  rw [dite_eq_left hmem]
  have hid : radialTransportInverseAt g p p hmem =
      ContinuousLinearMap.id ℝ (TangentSpace I p) := by
    ext v
    have hc : radialTransportSection g p v p = v :=
      radialTransportSection_center (I := I) g p v 0 (by
        rw [norm_zero]
        exact radialRadius_pos (I := I) g p)
    have hlin : radialTransportLinearMapAt g p p v = v := by
      simpa [radialTransportLinearMapAt] using hc
    have h := radialTransportInverseAt_left_inverse (I := I) g p p hmem v
    simpa [hlin] using h
  rw [hid]
  apply tensor0SSpace_ext 4 p
  intro v
  change ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 p η₀).compContinuousLinearMap
      (fun _ : Fin 4 => ContinuousLinearMap.id ℝ (TangentSpace I p))) v =
    tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 p η₀ v
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rfl

omit [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)] in
private theorem tensor04Field_sum_apply
    {ι : Type*} [Fintype ι]
    (A : ι → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := ∞) 4)
    (y : M) :
    (∑ i, A i) y = ∑ i, A i y := by
  let L :
      Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) 4 →+
        ((z : M) → Tensor0SSpace 4 I z) :=
    { toFun := fun B z => B z
      map_zero' := by rfl
      map_add' := by intro B C; rfl }
  have h := congrFun (map_sum L A Finset.univ) y
  change (∑ i, A i) y = (∑ i, fun z => A i z) y at h
  rw [Finset.sum_apply] at h
  exact h

noncomputable def radialTransportTensorExtension
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (η₀ : Tensor04At (I := I) (M := M) p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) 4 :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
    η₀ (fun a => basis (slots4 i j k l a)) •
      metricFormSection (I := I) (M := M) g 4 (fun a => W (slots4 i j k l a))

omit [CompleteSpace E] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M]
  [T2Space M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)] in
theorem radialTransportTensorExtension_apply
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (η₀ : Tensor04At (I := I) (M := M) p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (y : M) (v : Fin 4 → TangentSpace I y) :
    radialTransportTensorExtension g p basis η₀ W y v =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        η₀ (fun a => basis (slots4 i j k l a)) *
          ∏ a : Fin 4, g.inner y (W (slots4 i j k l a) y) (v a) := by
  rw [radialTransportTensorExtension, tensor04Field_sum_apply, tensor0SSpace_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [tensor04Field_sum_apply, tensor0SSpace_sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [tensor04Field_sum_apply, tensor0SSpace_sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [tensor04Field_sum_apply, tensor0SSpace_sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  change (η₀ (fun a => basis (slots4 i j k l a)) •
    metricFormSection (I := I) (M := M) g 4
      (fun a => W (slots4 i j k l a)) y) v = _
  rw [Tensor0SSpace.smul_apply]
  change η₀ (fun a => basis (slots4 i j k l a)) * Tensor0SSpace.toModel
    (metricFormSection (I := I) (M := M) g 4
      (fun a => W (slots4 i j k l a)) y)
      (fun a => tangentSpaceModelContinuousLinearEquiv (I := I) y (v a)) = _
  rw [toModel_metricFormSection,
    DifferentialGeometry.TensorMetric.separableFormAt_apply]
  simp only [DifferentialGeometry.TensorMetric.modelInnerAt_apply,
    ContinuousLinearEquiv.symm_apply_apply]

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem radialTransportSectionTensor_apply_eq_sum
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p) (y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p)
    (v : Fin 4 → TangentSpace I y) :
    radialTransportSectionTensor g p η₀ y v =
      ∑ J : Fin 4 → Fin 3,
        η₀ (fun a => basis (J a)) *
          ∏ a : Fin 4, g.inner y
            (radialTransportSection (I := I) g p (basis (J a)) y) (v a) := by
  classical
  let T : TangentSpace I p ≃ₗ[ℝ] TangentSpace I y :=
    LinearEquiv.ofBijective (radialTransportLinearMapAt g p y) (by
    have hT : Function.Injective (radialTransportLinearMapAt g p y) := by
      intro a b hab
      exact radialTransportSection_injective (I := I) g p y hy hab
    have hsurj : Function.Surjective (radialTransportLinearMapAt g p y) :=
      radialTransportLinearMapAt_surjective (I := I) g p y hy
    exact ⟨hT, hsurj⟩)
  let basisY : Module.Basis (Fin 3) ℝ (TangentSpace I y) := basis.map T
  have horthY : OrthonormalBasisAt (I := I) g y basisY := by
    intro a b
    have hinner := radialTransportSection_inner_eq (I := I) g p (basis a) (basis b) y hy
    have hTa : (basisY a : TangentSpace I y) =
        radialTransportSection (I := I) g p (basis a) y := by
      dsimp [basisY]
      change (T (basis a) : TangentSpace I y) = _
      rfl
    have hTb : (basisY b : TangentSpace I y) =
        radialTransportSection (I := I) g p (basis b) y := by
      dsimp [basisY]
      change (T (basis b) : TangentSpace I y) = _
      rfl
    rw [hTa, hTb]
    simpa [horth a b] using hinner
  rw [tensor0S_apply_eq_sum (I := I) basisY (radialTransportSectionTensor g p η₀ y) v]
  apply Finset.sum_congr rfl
  intro J _
  have hcoeff : radialTransportSectionTensor g p η₀ y (fun a => basisY (J a)) =
      η₀ (fun a => basis (J a)) := by
    rw [radialTransportSectionTensor, dite_eq_left hy]
    change η₀ (fun a => radialTransportInverseAt g p y hy (basisY (J a))) = _
    congr 1
    funext a
    change radialTransportInverseAt g p y hy
        (radialTransportLinearMapAt g p y (basis (J a))) = basis (J a)
    exact radialTransportInverseAt_left_inverse (I := I) g p y hy (basis (J a))
  rw [component0S_apply, hcoeff]
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  have hinv : MetricInverseInBasis (I := I) g y basisY
      (identityInvMetric (Idx := Fin 3)) :=
    Tensor0SBundle.metricInverseInBasis_identity_of_orthonormal (I := I) g basisY
      (by simpa [OrthonormalBasisAt, delta3] using horthY)
  rw [DifferentialGeometry.Geometry.Curvature.basis_coord_eq_sum_inv_inner
    (I := I) g basisY (identityInvMetric (Idx := Fin 3)) hinv]
  rw [Finset.sum_eq_single (J a)]
  · rw [identityInvMetric_apply_self, one_mul]
    rfl
  · intro b _ hba
    rw [identityInvMetric, diagonalInvMetric_eq_zero_of_ne hba.symm, zero_mul]
  · intro ha
    exact absurd (Finset.mem_univ (J a)) ha

private def fin4SlotsEquiv : (Fin 4 → Fin 3) ≃ (((Fin 3 × Fin 3) × Fin 3) × Fin 3) where
  toFun f := (((f 0, f 1), f 2), f 3)
  invFun p := slots4 p.1.1.1 p.1.1.2 p.1.2 p.2
  left_inv f := by
    funext a
    fin_cases a <;> simp [slots4]
  right_inv p := by
    rcases p with ⟨⟨⟨i, j⟩, k⟩, l⟩
    simp [slots4]

private lemma sum_fin_four_fun {α : Type*} [AddCommMonoid α]
    (F : (Fin 4 → Fin 3) → α) :
    (∑ I0 : Fin 4 → Fin 3, F I0) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        F (slots4 i j k l) := by
  classical
  rw [Fintype.sum_equiv fin4SlotsEquiv F
    (fun p : (((Fin 3 × Fin 3) × Fin 3) × Fin 3) =>
      F (slots4 p.1.1.1 p.1.1.2 p.1.2 p.2))]
  · repeat rw [Fintype.sum_prod_type]
  · intro I0
    congr
    funext a
    fin_cases a <;> simp [fin4SlotsEquiv, slots4]

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportTensorExtension_eq_smul
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p)
    (χ : SmoothBumpFunction I p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hsupport : tsupport (χ : M → ℝ) ⊆ radialTransportSectionDomain (I := I) g p)
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y)
    (y : M) :
    radialTransportTensorExtension g p basis η₀ W y =
      (χ y) ^ 4 • radialTransportSectionTensor g p η₀ y := by
  classical
  apply tensor0SSpace_ext
  intro v
  rw [radialTransportTensorExtension_apply, Tensor0SSpace.smul_apply]
  by_cases hχ : χ y = 0
  · simp_rw [hW]
    simp [hχ]
  · have hySupport : y ∈ Function.support (χ : M → ℝ) := hχ
    have hyTsupport : y ∈ tsupport (χ : M → ℝ) := subset_closure hySupport
    have hy : y ∈ radialTransportSectionDomain (I := I) g p := hsupport hyTsupport
    rw [radialTransportSectionTensor_apply_eq_sum g p basis horth η₀ y hy v]
    rw [sum_fin_four_fun]
    simp_rw [hW, map_smul (g.inner y), smul_apply, smul_eq_mul,
      Fin.prod_univ_four]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportTensorExtension_eventually_eq
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p)
    (χ : SmoothBumpFunction I p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hsupport : tsupport (χ : M → ℝ) ⊆ radialTransportSectionDomain (I := I) g p)
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y) :
    ∀ᶠ y in 𝓝 p,
      radialTransportTensorExtension g p basis η₀ W y =
        radialTransportSectionTensor g p η₀ y := by
  filter_upwards [χ.eventuallyEq_one] with y hy
  rw [radialTransportTensorExtension_eq_smul g p basis horth η₀ χ W hsupport hW y]
  simp [hy]

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportTensorExtension_initial
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p)
    (χ : SmoothBumpFunction I p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hsupport : tsupport (χ : M → ℝ) ⊆ radialTransportSectionDomain (I := I) g p)
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y) :
    radialTransportTensorExtension g p basis η₀ W p = η₀ := by
  rw [radialTransportTensorExtension_eq_smul g p basis horth η₀ χ W hsupport hW p,
    χ.eq_one, one_pow, one_smul, radialTransportSectionTensor_initial]

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportSectionTensor_inner_eq
    (g : SmoothRiemannianMetric I M) (p : M)
    (hdim : Module.finrank Real (TangentSpace I p) = 3)
    (A B : Tensor04At (I := I) (M := M) p) (y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    inner0S (I := I) g y 4 (radialTransportSectionTensor g p A y)
        (radialTransportSectionTensor g p B y) =
      inner0S (I := I) g p 4 A B := by
  classical
  let basis₀ : Module.Basis (Fin 3) Real (TangentSpace I p) :=
    Classical.choose (exists_orthonormalBasisAt (I := I) g p hdim)
  have horth₀ : OrthonormalBasisAt (I := I) g p basis₀ :=
    Classical.choose_spec (exists_orthonormalBasisAt (I := I) g p hdim)
  let T : TangentSpace I p ≃ₗ[ℝ] TangentSpace I y :=
    LinearEquiv.ofBijective (radialTransportLinearMapAt g p y) (by
    have hT : Function.Injective (radialTransportLinearMapAt g p y) := by
      intro a b hab
      exact radialTransportSection_injective (I := I) g p y hy hab
    have hsurj : Function.Surjective (radialTransportLinearMapAt g p y) :=
      radialTransportLinearMapAt_surjective (I := I) g p y hy
    exact ⟨hT, hsurj⟩)
  let basisY : Module.Basis (Fin 3) Real (TangentSpace I y) := basis₀.map T
  have horthY : OrthonormalBasisAt (I := I) g y basisY := by
    intro a b
    have hinner := radialTransportSection_inner_eq (I := I) g p (basis₀ a) (basis₀ b) y hy
    have hTa : (basisY a : TangentSpace I y) = radialTransportSection g p (basis₀ a) y := by
      dsimp [basisY]
      change (T (basis₀ a) : TangentSpace I y) = radialTransportSection g p (basis₀ a) y
      dsimp [T]
      rfl
    have hTb : (basisY b : TangentSpace I y) = radialTransportSection g p (basis₀ b) y := by
      dsimp [basisY]
      change (T (basis₀ b) : TangentSpace I y) = radialTransportSection g p (basis₀ b) y
      dsimp [T]
      rfl
    rw [hTa, hTb]
    simpa [horth₀ a b] using hinner
  have hcomponent : ∀ C : Tensor04At (I := I) (M := M) p, ∀ J : Fin 4 → Fin 3,
      (radialTransportSectionTensor g p C y) (fun a => basisY (J a)) =
        C (fun a => basis₀ (J a)) := by
    intro C J
    rw [radialTransportSectionTensor]
    rw [dite_eq_left hy]
    have hTval : ∀ a : Fin 4,
        (basisY (J a) : TangentSpace I y) =
          radialTransportLinearMapAt g p y (basis₀ (J a)) := by
      intro a
      dsimp [basisY]
      change T (basis₀ (J a)) = radialTransportLinearMapAt g p y (basis₀ (J a))
      dsimp [T]
      with_unfolding_all rfl
    change C (fun a => radialTransportInverseAt g p y hy (basisY (J a))) =
      C (fun a => basis₀ (J a))
    congr 1
    funext a
    rw [hTval a]
    exact radialTransportInverseAt_left_inverse (I := I) g p y hy (basis₀ (J a))
  rw [inner0S_four_orthonormalBasis_sq (I := I) g y basisY horthY
    (radialTransportSectionTensor g p A y) (radialTransportSectionTensor g p B y)]
  rw [inner0S_four_orthonormalBasis_sq (I := I) g p basis₀ horth₀ A B]
  apply Finset.sum_congr rfl
  intro J _
  rw [hcomponent A J, hcomponent B J]

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportSectionTensor_isometry
    (g : SmoothRiemannianMetric I M) (p : M)
    (hdim : Module.finrank Real (TangentSpace I p) = 3)
    (η₀ : Tensor04At (I := I) (M := M) p) (y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    inner0S (I := I) g y 4 (radialTransportSectionTensor g p η₀ y)
        (radialTransportSectionTensor g p η₀ y) =
      inner0S (I := I) g p 4 η₀ η₀ :=
  radialTransportSectionTensor_inner_eq (I := I) g p hdim η₀ η₀ y hy

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M]
  [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem algebraicCurvatureTensorProjection_radialTransport_commute
    (g : SmoothRiemannianMetric I M) (p : M)
    [hboundaryless : I.Boundaryless]
    (hdim : Module.finrank Real (TangentSpace I p) = 3)
    (A : Tensor04At (I := I) (M := M) p) (y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    (algebraicCurvatureTensorProjection (I := I) g y (radialTransportSectionTensor g p A y) :
        Tensor04At (I := I) (M := M) y) =
      radialTransportSectionTensor g p
        (algebraicCurvatureTensorProjection (I := I) g p A : Tensor04At (I := I) (M := M) p) y := by
  classical
  let Tlin : TangentSpace I p →ₗ[ℝ] TangentSpace I y := radialTransportLinearMapAt g p y
  have hTbij : Function.Bijective Tlin := by
    have hTinj : Function.Injective Tlin := by
      intro a b hab
      exact radialTransportSection_injective (I := I) g p y hy hab
    have hTsurj : Function.Surjective Tlin :=
      radialTransportLinearMapAt_surjective (I := I) g p y hy
    exact ⟨hTinj, hTsurj⟩
  let e : TangentSpace I p ≃ₗ[ℝ] TangentSpace I y := LinearEquiv.ofBijective Tlin hTbij
  let T : TangentSpace I p →L[ℝ] TangentSpace I y :=
    e.toContinuousLinearEquiv.toContinuousLinearMap
  let Tinv : TangentSpace I y →L[ℝ] TangentSpace I p := radialTransportInverseAt g p y hy
  have hTinvT : ∀ v : TangentSpace I p, Tinv (T v) = v := by
    intro v
    change radialTransportInverseAt g p y hy (radialTransportLinearMapAt g p y v) = v
    exact radialTransportInverseAt_left_inverse (I := I) g p y hy v
  have hTTinv : ∀ v : TangentSpace I y, T (Tinv v) = v := by
    intro v
    obtain ⟨w, rfl⟩ := hTbij.2 v
    change T (Tinv (T w)) = T w
    rw [hTinvT]
  let pY : algebraicCurvatureTensorSubmodule (I := I) (M := M) y :=
    algebraicCurvatureTensorProjection (I := I) g y (radialTransportSectionTensor g p A y)
  let p0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) p :=
    algebraicCurvatureTensorProjection (I := I) g p A
  have hp0transport : radialTransportSectionTensor g p
        (p0 : Tensor04At (I := I) (M := M) p) y ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) y := by
    rw [radialTransportSectionTensor, dite_eq_left hy]
    exact compContinuousLinearMap_mem_algebraicCurvatureTensorSubmodule (I := I) Tinv p0
  let uY : algebraicCurvatureTensorSubmodule (I := I) (M := M) y :=
    ⟨radialTransportSectionTensor g p
      (p0 : Tensor04At (I := I) (M := M) p) y, hp0transport⟩
  have hchar : ∀ q : algebraicCurvatureTensorSubmodule (I := I) (M := M) y,
      inner0S (I := I) g y 4 (pY : Tensor04At (I := I) (M := M) y) q =
        inner0S (I := I) g y 4 (uY : Tensor04At (I := I) (M := M) y) q := by
    intro q
    let q0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) p := ⟨
      (q : Tensor04At (I := I) (M := M) y).compContinuousLinearMap
        (fun _ : Fin 4 => T),
      compContinuousLinearMap_mem_algebraicCurvatureTensorSubmodule (I := I) T q⟩
    have hqtransport : radialTransportSectionTensor g p
        (q0 : Tensor04At (I := I) (M := M) p) y =
        (q : Tensor04At (I := I) (M := M) y) := by
      rw [radialTransportSectionTensor, dite_eq_left hy]
      apply tensor0SSpace_ext 4 y
      intro v
      change (q : Tensor04At (I := I) (M := M) y)
        (fun i => T (Tinv (v i))) = (q : Tensor04At (I := I) (M := M) y) v
      congr 1
      funext i
      exact hTTinv (v i)
    calc
      inner0S (I := I) g y 4 (pY : Tensor04At (I := I) (M := M) y) q
          = inner0S (I := I) g y 4 (radialTransportSectionTensor g p A y)
              (q : Tensor04At (I := I) (M := M) y) := by
                exact algebraicCurvatureTensorProjection_inner (I := I) g y
                  (radialTransportSectionTensor g p A y) q
      _ = inner0S (I := I) g y 4 (radialTransportSectionTensor g p A y)
              (radialTransportSectionTensor g p
                (q0 : Tensor04At (I := I) (M := M) p) y) := by rw [hqtransport]
      _ = inner0S (I := I) g p 4 A (q0 : Tensor04At (I := I) (M := M) p) :=
            radialTransportSectionTensor_inner_eq (I := I) g p hdim A q0 y hy
      _ = inner0S (I := I) g p 4 (p0 : Tensor04At (I := I) (M := M) p) q0 := by
            exact (algebraicCurvatureTensorProjection_inner (I := I) g p A q0).symm
      _ = inner0S (I := I) g y 4
              (radialTransportSectionTensor g p
                (p0 : Tensor04At (I := I) (M := M) p) y)
              (radialTransportSectionTensor g p
                (q0 : Tensor04At (I := I) (M := M) p) y) :=
            (radialTransportSectionTensor_inner_eq (I := I) g p hdim p0 q0 y hy).symm
      _ = inner0S (I := I) g y 4 (uY : Tensor04At (I := I) (M := M) y) q := by
            rw [hqtransport]
  have hdiff : ∀ q : algebraicCurvatureTensorSubmodule (I := I) (M := M) y,
      inner0S (I := I) g y 4
        ((pY - uY : algebraicCurvatureTensorSubmodule (I := I) (M := M) y) :
          Tensor04At (I := I) (M := M) y) q = 0 := by
    intro q
    rw [show ((pY - uY : algebraicCurvatureTensorSubmodule (I := I) (M := M) y) :
        Tensor04At (I := I) (M := M) y) =
      (pY : Tensor04At (I := I) (M := M) y) -
        (uY : Tensor04At (I := I) (M := M) y) by rfl]
    rw [inner0S_sub_left (I := I) g y 4]
    exact sub_eq_zero.mpr (hchar q)
  have hself := hdiff (pY - uY)
  have hzero : ((pY - uY : algebraicCurvatureTensorSubmodule (I := I) (M := M) y) :
      Tensor04At (I := I) (M := M) y) = 0 := by
    exact ((tensor0SMetricData (I := I) g y 4).inner_self_eq_zero_iff
      (((pY - uY : algebraicCurvatureTensorSubmodule (I := I) (M := M) y) :
        Tensor04At (I := I) (M := M) y))).mp hself
  have hpu : pY = uY := by
    apply Subtype.ext
    exact sub_eq_zero.mp hzero
  exact congrArg Subtype.val hpu

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem radialTransportTensorExtension_inner_self_le
    (g : SmoothRiemannianMetric I M) (p : M)
    (hdim : Module.finrank ℝ (TangentSpace I p) = 3)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p)
    (χ : SmoothBumpFunction I p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hsupport : tsupport (χ : M → ℝ) ⊆ radialTransportSectionDomain (I := I) g p)
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y)
    (y : M) :
    inner0S (I := I) g y 4 (radialTransportTensorExtension g p basis η₀ W y)
        (radialTransportTensorExtension g p basis η₀ W y) ≤
      inner0S (I := I) g p 4 η₀ η₀ := by
  classical
  rw [radialTransportTensorExtension_eq_smul g p basis horth η₀ χ W hsupport hW y]
  by_cases hχ : χ y = 0
  · have hinner : 0 ≤ inner0S (I := I) g p 4 η₀ η₀ :=
      MetricFiberData.inner_nonneg (tensor0SMetricData (I := I) g p 4) η₀
    simpa [hχ, inner0S, MetricFiberData.inner] using hinner
  · have hySupport : y ∈ Function.support (χ : M → ℝ) := hχ
    have hyTsupport : y ∈ tsupport (χ : M → ℝ) := subset_closure hySupport
    have hy : y ∈ radialTransportSectionDomain (I := I) g p := hsupport hyTsupport
    let c : ℝ := (χ y) ^ 4
    have hscale : inner0S (I := I) g y 4
          (c • radialTransportSectionTensor g p η₀ y)
          (c • radialTransportSectionTensor g p η₀ y) =
        c * c * inner0S (I := I) g y 4
          (radialTransportSectionTensor g p η₀ y)
          (radialTransportSectionTensor g p η₀ y) := by
      unfold inner0S MetricFiberData.inner
      simp [map_smul, smul_eq_mul]
      ring
    rw [show (χ y) ^ 4 = c by rfl, hscale,
      radialTransportSectionTensor_isometry (I := I) g p hdim η₀ y hy]
    have hc0 : 0 ≤ c := pow_nonneg (χ.nonneg : 0 ≤ χ y) 4
    have hc1 : c ≤ 1 := by
      dsimp [c]
      exact pow_le_one₀ (χ.nonneg : 0 ≤ χ y) (χ.le_one : χ y ≤ 1)
    have hcc : c * c ≤ 1 := by nlinarith
    have hinner : 0 ≤ inner0S (I := I) g p 4 η₀ η₀ :=
      MetricFiberData.inner_nonneg (tensor0SMetricData (I := I) g p 4) η₀
    calc
      c * c * inner0S (I := I) g p 4 η₀ η₀ ≤
          1 * inner0S (I := I) g p 4 η₀ η₀ :=
        mul_le_mul_of_nonneg_right hcc hinner
      _ = inner0S (I := I) g p 4 η₀ η₀ := one_mul _

omit [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem localizedRadialTransportSection_nabla_center_zero
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    (W : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hW : (fun y => W y) =ᶠ[𝓝 p] radialTransportSection (I := I) g p v)
    (X : TangentSpace I p) :
    (LeviCivita (I := I) g).toFun (fun y => W y) p X = 0 := by
  have hWtotal : (T% fun y => W y) =ᶠ[𝓝 p]
      (T% fun y => radialTransportSection (I := I) g p v y) := by
    filter_upwards [hW] with y hy
    rw [hy]
  have hRsm : ContMDiffAt I I.tangent ∞
      (T% fun y => radialTransportSection (I := I) g p v y) p :=
    W.contMDiff.contMDiffAt.congr_of_eventuallyEq hWtotal.symm
  have hWmd : MDiffAt (T% fun y => W y) p :=
    W.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hRmd : MDiffAt (T% fun y => radialTransportSection (I := I) g p v y) p :=
    hRsm.mdifferentiableAt (by simp)
  have heq := (LeviCivita (I := I) g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hWmd hRmd Filter.univ_mem hW
  rw [heq]
  exact radialTransportSection_nabla_center_zero (I := I) g p v X hRmd

omit [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem localizedRadialTransportSection_nabla2_center_zero
    (g : SmoothRiemannianMetric I M) (p : M) (v w : TangentSpace I p)
    (W : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hW : (fun y => W y) =ᶠ[𝓝 p] radialTransportSection (I := I) g p v) :
    (LeviCivita (I := I) g).toFun
      (covApply (LeviCivita (I := I) g) (linearExtensionTangent (I := I) p w)
        (fun y => W y)) p w = 0 := by
  let X := linearExtensionTangent (I := I) p w
  let R := radialTransportSection (I := I) g p v
  let D := covApply (LeviCivita (I := I) g) X (fun y => W y)
  let D0 := fun y => (LeviCivita (I := I) g).toFun R y
    (coordExtensionTangent (I := I) p w y)
  have hWtotal : (T% fun y => W y) =ᶠ[𝓝 p] (T% fun y => R y) := by
    filter_upwards [hW] with y hy
    rw [hy]
  have hRsm : ContMDiffAt I I.tangent ∞ (T% fun y => R y) p :=
    W.contMDiff.contMDiffAt.congr_of_eventuallyEq hWtotal.symm
  have hXsm : ContMDiff I I.tangent ∞ (T% X) :=
    linearExtensionTangent_smooth (I := I) p w
  have hDsm : ContMDiff I I.tangent ∞ (T% D) := by
    rw [← contMDiffOn_univ]
    apply covApply_contMDiffOn (cov := LeviCivita (I := I) g) hXsm
    rw [show ((∞ : WithTop ℕ∞) + 1) = ∞ by rw [ENat.coe_top_add_one]]
    exact W.contMDiff
  have hXeq : X =ᶠ[𝓝 p] coordExtensionTangent (I := I) p w := by
    filter_upwards [(linExtBump (I := I) p).eventuallyEq_one] with y hy
    simp only [Pi.one_apply] at hy
    change linearExtensionTangent (I := I) p w y = coordExtensionTangent (I := I) p w y
    rw [linearExtensionTangent_apply, hy, one_smul]
  have hEqSet : {y : M | W y = R y} ∈ 𝓝 p := by
    change ∀ᶠ y in 𝓝 p, W y = R y
    exact hW
  obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_nhds_iff.mp hEqSet
  have hUnhds : U ∈ 𝓝 p := hUopen.mem_nhds hpU
  have hD : D =ᶠ[𝓝 p] D0 := by
    filter_upwards [hUnhds, hXeq] with y hyU hXy
    have hWRy : (fun z => W z) =ᶠ[𝓝 y] R := by
      filter_upwards [hUopen.mem_nhds hyU] with z hz
      exact hUsub hz
    have hWRtotal_y : (T% fun z => W z) =ᶠ[𝓝 y] (T% fun z => R z) := by
      filter_upwards [hWRy] with z hz
      rw [hz]
    have hWmd_y : MDiffAt (T% fun z => W z) y :=
      W.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hRsm_y : ContMDiffAt I I.tangent ∞ (T% fun z => R z) y :=
      W.contMDiff.contMDiffAt.congr_of_eventuallyEq hWRtotal_y.symm
    have hRmd_y : MDiffAt (T% fun z => R z) y :=
      hRsm_y.mdifferentiableAt (by simp)
    have hcov_y := (LeviCivita (I := I) g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hWmd_y hRmd_y Filter.univ_mem hWRy
    simp only [D, D0, covApply_apply]
    rw [hcov_y, hXy]
  have hDtotal : (T% D) =ᶠ[𝓝 p] (T% D0) := by
    filter_upwards [hD] with y hy
    rw [hy]
  have hD0sm : ContMDiffAt I I.tangent ∞ (T% D0) p :=
    hDsm.contMDiffAt.congr_of_eventuallyEq hDtotal.symm
  have hDmd : MDiffAt (T% D) p :=
    hDsm.contMDiffAt.mdifferentiableAt (by simp)
  have hD0md : MDiffAt (T% D0) p := hD0sm.mdifferentiableAt (by simp)
  have heq := (LeviCivita (I := I) g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hDmd hD0md Filter.univ_mem hD
  change (LeviCivita (I := I) g).toFun D p w = 0
  rw [heq]
  exact radialTransportSection_nabla2_center_zero (I := I) g p v w hRsm

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem radialTransportTensorExtension_eval_eventually_eq
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p)
    (χ : SmoothBumpFunction I p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hsupport : tsupport (χ : M → ℝ) ⊆ radialTransportSectionDomain (I := I) g p)
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y)
    (J : Fin 4 → Fin 3) :
    (fun y => radialTransportTensorExtension g p basis η₀ W y
      (fun a => W (J a) y)) =ᶠ[𝓝 p]
      fun _ => η₀ (fun a => basis (J a)) := by
  have hA := radialTransportTensorExtension_eventually_eq
    (I := I) g p basis horth η₀ χ W hsupport hW
  have hD : radialTransportSectionDomain (I := I) g p ∈ 𝓝 p :=
    (radialTransportSectionDomain_isOpen (I := I) g p).mem_nhds
      (mem_radialTransportSectionDomain_self (I := I) g p)
  filter_upwards [hA, χ.eventuallyEq_one, hD] with y hAy hχy hy
  simp only [Pi.one_apply] at hχy
  rw [hAy, radialTransportSectionTensor, dite_eq_left hy]
  change η₀ (fun a => radialTransportInverseAt g p y hy (W (J a) y)) = _
  congr 1
  funext a
  rw [hW, hχy, one_smul]
  change radialTransportInverseAt g p y hy
      (radialTransportLinearMapAt g p y (basis (J a))) = basis (J a)
  exact radialTransportInverseAt_left_inverse (I := I) g p y hy (basis (J a))

omit [IsManifold I 3 M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
theorem radialTransportTensorExtension_nabla_center_zero
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p)
    (χ : SmoothBumpFunction I p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hsupport : tsupport (χ : M → ℝ) ⊆ radialTransportSectionDomain (I := I) g p)
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y)
    (d : CanonicalSpatialDerivs0S (I := I) (M := M) (LeviCivita (I := I) g)
      (radialTransportTensorExtension g p basis η₀ W)) :
    d.nablaA p = 0 := by
  apply ext0S_basis (I := I) basis
  intro idx
  change d.nablaA p (fun a => basis (idx a)) = 0
  let X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) := W (idx 0)
  let V : Fin 4 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    fun a => W (idx a.succ)
  have hWp : ∀ i : Fin 3, W i p = basis i := by
    intro i
    rw [hW, χ.eq_one, one_smul]
    exact radialTransportSection_center (I := I) g p (basis i) 0 (by
      rw [norm_zero]
      exact radialRadius_pos (I := I) g p)
  have hslots : (fun a : Fin 5 => basis (idx a)) =
      Fin.cons (X p) (fun a : Fin 4 => V a p) := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [X, hWp]
    · simp [V, hWp]
  have hfirst := d.first.eval_smooth_slots (I := I) X V p
  have hscalar := radialTransportTensorExtension_eval_eventually_eq
    (I := I) g p basis horth η₀ χ W hsupport hW (fun a => idx a.succ)
  have hderiv : mvfderiv (I := I)
      (fun y : M => radialTransportTensorExtension g p basis η₀ W y
        (fun a : Fin 4 => V a y)) p (X p) = 0 := by
    rw [DifferentialGeometry.Tensor.Coordinates.mvfderiv_congr_eventually
      (I := I) (v := X p) (by simpa [V] using hscalar)]
    simp [mvfderiv]
  have hconn : ∀ a : Fin 4,
      (LeviCivita (I := I) g).toFun (fun y => V a y) p (X p) = 0 := by
    intro a
    have hVi : (fun y => V a y) =ᶠ[𝓝 p]
        radialTransportSection (I := I) g p (basis (idx a.succ)) := by
      filter_upwards [χ.eventuallyEq_one] with y hy
      simp only [Pi.one_apply] at hy
      simp [V, hW, hy]
      rfl
    exact localizedRadialTransportSection_nabla_center_zero
      (I := I) g p (basis (idx a.succ)) (V a) hVi (X p)
  rw [hslots, hfirst, hderiv]
  have hsum : (∑ a : Fin 4,
      radialTransportTensorExtension g p basis η₀ W p
        (Function.update (fun b : Fin 4 => V b p) a
          ((LeviCivita (I := I) g).toFun (fun y => V a y) p (X p)))) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    rw [hconn a]
    exact (radialTransportTensorExtension g p basis η₀ W p).toMultilinearMap.map_update_zero
      (fun b => V b p) a
  rw [hsum, sub_zero]

omit [IsManifold I 3 M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
private theorem radialTransportTensorExtension_nabla2_diagonal_center_zero
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p)
    (χ : SmoothBumpFunction I p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hsupport : tsupport (χ : M → ℝ) ⊆ radialTransportSectionDomain (I := I) g p)
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y)
    (d : CanonicalSpatialDerivs0S (I := I) (M := M) (LeviCivita (I := I) g)
      (radialTransportTensorExtension g p basis η₀ W))
    (a : Fin 3) (J : Fin 4 → Fin 3) :
    d.nabla2A p (Fin.cons (basis a) (Fin.cons (basis a) (fun j => basis (J j)))) = 0 := by
  let A := radialTransportTensorExtension g p basis η₀ W
  let X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    ⟨linearExtensionTangent (I := I) p (basis a),
      linearExtensionTangent_smooth (I := I) p (basis a)⟩
  let V : Fin 4 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    fun j => W (J j)
  have hXp : X p = basis a := by
    exact linearExtensionTangent_eq (I := I) p (basis a)
  have hWp : ∀ i : Fin 3, W i p = basis i := by
    intro i
    rw [hW, χ.eq_one, one_smul]
    exact radialTransportSection_center (I := I) g p (basis i) 0 (by
      rw [norm_zero]
      exact radialRadius_pos (I := I) g p)
  have hVp : ∀ j : Fin 4, V j p = basis (J j) := by
    intro j
    exact hWp (J j)
  have hVi : ∀ j : Fin 4, (fun y => V j y) =ᶠ[𝓝 p]
      radialTransportSection (I := I) g p (basis (J j)) := by
    intro j
    filter_upwards [χ.eventuallyEq_one] with y hy
    simp only [Pi.one_apply] at hy
    simp [V, hW, hy]
    rfl
  let D : Fin 4 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) := fun j =>
    ⟨covApply (LeviCivita (I := I) g) (fun y => X y) (fun y => V j y), by
      rw [← contMDiffOn_univ]
      apply covApply_contMDiffOn (cov := LeviCivita (I := I) g) X.contMDiff
      rw [show ((∞ : WithTop ℕ∞) + 1) = ∞ by rw [ENat.coe_top_add_one]]
      exact (V j).contMDiff⟩
  have hD0 : ∀ j : Fin 4, D j p = 0 := by
    intro j
    change (LeviCivita (I := I) g).toFun (fun y => V j y) p (X p) = 0
    exact localizedRadialTransportSection_nabla_center_zero
      (I := I) g p (basis (J j)) (V j) (hVi j) (X p)
  have hD2 : ∀ j : Fin 4,
      (LeviCivita (I := I) g).toFun (fun y => D j y) p (X p) = 0 := by
    intro j
    have hmain := localizedRadialTransportSection_nabla2_center_zero
      (I := I) g p (basis (J j)) (basis a) (V j) (hVi j)
    change (LeviCivita (I := I) g).toFun
      (covApply (LeviCivita (I := I) g)
        (linearExtensionTangent (I := I) p (basis a)) (fun y => V j y)) p (X p) = 0
    rw [hXp]
    exact hmain
  have hnabla : d.nablaA p = 0 :=
    radialTransportTensorExtension_nabla_center_zero
      (I := I) g p basis horth η₀ χ W hsupport hW d
  let q : Fin 4 → M → ℝ := fun j y =>
    A y (fun b => (Function.update V j (D j)) b y)
  have hqsm : ∀ j : Fin 4, ContMDiff I 𝓘(ℝ, ℝ) ∞ (q j) := by
    intro j
    let Vj : Fin 4 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
      Function.update V j (D j)
    have hsm := DifferentialGeometry.TensorMultilinear.contMDiff_tensor0SField_apply
      (I := I) (M := M) A Vj
    simpa only [q, Vj] using hsm
  have hqderiv : ∀ j : Fin 4, mvfderiv (I := I) (q j) p (X p) = 0 := by
    intro j
    let Vj : Fin 4 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
      Function.update V j (D j)
    have hfirst := d.first.eval_smooth_slots (I := I) X Vj p
    have hsum : (∑ k : Fin 4, A p
        (Function.update (fun b : Fin 4 => Vj b p) k
          ((LeviCivita (I := I) g).toFun (fun y => Vj k y) p (X p)))) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      by_cases hkj : k = j
      · subst k
        have hcov : (LeviCivita (I := I) g).toFun (fun y => Vj j y) p (X p) = 0 := by
          simpa [Vj] using hD2 j
        rw [hcov]
        exact (A p).map_update_zero (fun b => Vj b p) j
      · apply (A p).map_coord_zero j
        rw [Function.update_of_ne (Ne.symm hkj)]
        simp [Vj, hD0]
    rw [hnabla] at hfirst
    simp only [Tensor0SSpace.zero_apply] at hfirst
    rw [hsum, sub_zero] at hfirst
    simpa [q, Vj] using hfirst.symm
  let f : M → ℝ := fun y => A y (fun j => V j y)
  have hfconst : f =ᶠ[𝓝 p] fun _ => η₀ (fun j => basis (J j)) := by
    simpa [f, A, V] using radialTransportTensorExtension_eval_eventually_eq
      (I := I) g p basis horth η₀ χ W hsupport hW J
  have hEqSet : {y : M | f y = η₀ (fun j => basis (J j))} ∈ 𝓝 p := by
    change ∀ᶠ y in 𝓝 p, f y = η₀ (fun j => basis (J j))
    exact hfconst
  obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_nhds_iff.mp hEqSet
  have hzeroFirst : (fun y => mvfderiv (I := I) f y (X y)) =ᶠ[𝓝 p] 0 := by
    filter_upwards [hUopen.mem_nhds hpU] with y hy
    have hfy : f =ᶠ[𝓝 y] fun _ => η₀ (fun j => basis (J j)) := by
      filter_upwards [hUopen.mem_nhds hy] with z hz
      exact hUsub hz
    rw [DifferentialGeometry.Tensor.Coordinates.mvfderiv_congr_eventually
      (I := I) (v := X y) hfy]
    simp [mvfderiv]
  let V5 : Fin 5 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) := Fin.cons X V
  let G : M → ℝ := fun y => d.nablaA y (fun j => V5 j y)
  have hG : G =ᶠ[𝓝 p] fun y => -(∑ j : Fin 4, q j y) := by
    filter_upwards [hzeroFirst] with y hy
    simp only [Pi.zero_apply] at hy
    have hfirst := d.first.eval_smooth_slots (I := I) X V y
    have hXV : (fun j : Fin 5 => V5 j y) =
        Fin.cons (X y) (fun j => V j y) := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> rfl
    change d.nablaA y (fun j : Fin 5 => V5 j y) = _
    rw [hXV]
    rw [hfirst, hy, zero_sub]
    simp only [q, A]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    funext b
    by_cases hbj : b = j
    · subst b
      simp [D, covApply_apply]
    · simp [Function.update_of_ne hbj]
  have hsumqmd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => ∑ j : Fin 4, q j y) p := by
    rw [← Finset.sum_fn]
    apply DifferentialGeometry.mdiffAt_finset_sum
    intro j _
    exact (hqsm j).contMDiffAt.mdifferentiableAt (by simp)
  have hGderiv : mvfderiv (I := I) G p (X p) = 0 := by
    rw [DifferentialGeometry.Tensor.Coordinates.mvfderiv_congr_eventually
      (I := I) (v := X p) hG]
    rw [DifferentialGeometry.Tensor.RicciIdentity.mvfderiv_neg_at
      (I := I) (x := p) (X p) hsumqmd]
    change -mvfderiv (I := I) (Finset.univ.sum q) p (X p) = 0
    rw [DifferentialGeometry.mvfderiv_finset_sum_at
      (I := I) Finset.univ q (X p) (fun j _ =>
        (hqsm j).contMDiffAt.mdifferentiableAt (by simp))]
    simp [hqderiv]
  have hV5p : ∀ j : Fin 5,
      V5 j p = Fin.cases (basis a) (fun k => basis (J k)) j := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [V5] using hXp
    · simpa [V5] using hVp k
  have hslots :
      (Fin.cons (basis a) (Fin.cons (basis a) (fun j => basis (J j))) :
        Fin 6 → TangentSpace I p) =
      (Fin.cons (X p) (fun j : Fin 5 => V5 j p) : Fin 6 → TangentSpace I p) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa using hXp.symm
    · rw [Fin.cons_succ, Fin.cons_succ, hV5p k]
      fin_cases k <;> rfl
  have hsecond := d.second.eval_smooth_slots (I := I) X V5 p
  have hsum2 : (∑ k : Fin 5, d.nablaA p
      (Function.update (fun b : Fin 5 => V5 b p) k
        ((LeviCivita (I := I) g).toFun (fun y => V5 k y) p (X p)))) = 0 := by
    rw [hnabla]
    simp
  rw [hslots, hsecond]
  change mvfderiv (I := I) G p (X p) - _ = 0
  rw [hGderiv, hsum2, sub_zero]

omit [IsManifold I 3 M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem radialTransportTensorExtension_metricTrace_center_zero
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p)
    (χ : SmoothBumpFunction I p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hsupport : tsupport (χ : M → ℝ) ⊆ radialTransportSectionDomain (I := I) g p)
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y)
    (d : CanonicalSpatialDerivs0S (I := I) (M := M) (LeviCivita (I := I) g)
      (radialTransportTensorExtension g p basis η₀ W)) :
    metricTrace0S2TensorInBasis (I := I) basis
      (identityInvMetric (Idx := Fin 3)) (d.nabla2A p) = 0 := by
  apply ext0S_basis (I := I) basis
  intro J
  change metricTrace0S2TensorInBasis (I := I) basis
    (identityInvMetric (Idx := Fin 3)) (d.nabla2A p)
      (fun a => basis (J a)) = 0
  rw [metricTrace0S2TensorInBasis_apply]
  unfold metricTrace0S2InBasis
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [identityInvMetric_apply_self, one_mul]
    exact radialTransportTensorExtension_nabla2_diagonal_center_zero
      (I := I) g p basis horth η₀ χ W hsupport hW d i J
  · intro j _ hji
    rw [identityInvMetric, diagonalInvMetric_eq_zero_of_ne hji.symm, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end TensorTransport
end RadialTransportLinear

end DifferentialGeometry.Geometry.Riemannian.Variation

end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelTransport/Radial/TensorExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/FixedFrameEvolution.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section FixedFrame

open DifferentialGeometry.Dim3Reaction

open scoped Matrix

variable {x : M}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] [SigmaCompactSpace M]
  [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] in
private lemma fixedFrame_sum_repr
    (f : Module.Basis (Fin 3) Real (TangentSpace I x))
    (e : Fin 3 → TangentSpace I x)
    (P : Fin 3 → Fin 3 → ℝ)
    (hP : ∀ i j : Fin 3, P j i = f.repr (e i) j)
    (i : Fin 3) :
    e i = ∑ j : Fin 3, P j i • f j := by
  rw [← f.sum_repr (e i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hP i j]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] [SigmaCompactSpace M]
  [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] in
private lemma fixedFrame_coord_eq
    (f : Module.Basis (Fin 3) Real (TangentSpace I x))
    (e : Fin 3 → TangentSpace I x)
    (P : Fin 3 → Fin 3 → ℝ)
    (hP : ∀ i j : Fin 3, P j i = f.repr (e i) j)
    (i j : Fin 3) :
    f.coord j (e i) = P j i := by
  simp [← hP i j]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] [SigmaCompactSpace M]
  [T2Space M] [FiniteDimensional ℝ E] [IsManifold I 1 M] in
private lemma fixedFrame_metricComp_eq_sum
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real)
    (e : Fin 3 → TangentSpace I x)
    (f : Module.Basis (Fin 3) Real (TangentSpace I x))
    (P : Fin 3 → Fin 3 → ℝ)
    (hP : ∀ i j : Fin 3, P j i = f.repr (e i) j)
    (horth : ∀ i j : Fin 3, (S.base.metric t).inner x (f i) (f j) = kd i j)
    (i j : Fin 3) :
    (S.base.metric t).inner x (e i) (e j) =
      ∑ a : Fin 3, P a i * P a j := by
  classical
  rw [fixedFrame_sum_repr f e P hP i, fixedFrame_sum_repr f e P hP j]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    (∑ b : Fin 3, P b j * (P a i * (S.base.metric t).inner x (f a) (f b)))
        = ∑ b : Fin 3, P a i * (P b j * (S.base.metric t).inner x (f a) (f b)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
    _ = P a i * (∑ b : Fin 3, P b j * (S.base.metric t).inner x (f a) (f b)) := by
          rw [Finset.mul_sum]
    _ = P a i * P a j := by
          have hsum : (∑ b : Fin 3, P b j * (S.base.metric t).inner x (f a) (f b)) = P a j := by
            rw [Finset.sum_eq_single a]
            · rw [horth a a]
              simp [kd]
            · intro b _hb hba
              rw [horth a b]
              simp [kd, Ne.symm hba]
            · intro ha
              exact absurd (Finset.mem_univ a) ha
          rw [hsum]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] [SigmaCompactSpace M]
  [T2Space M] [FiniteDimensional ℝ E] [IsManifold I 1 M] in
private lemma fixedFrame_ginvP_eq_kd
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real)
    (e : Fin 3 → TangentSpace I x)
    (f : Module.Basis (Fin 3) Real (TangentSpace I x))
    (P : Fin 3 → Fin 3 → ℝ)
    (gInvAt : Fin 3 → Fin 3 → ℝ)
    (hP : ∀ i j : Fin 3, P j i = f.repr (e i) j)
    (horth : ∀ i j : Fin 3, (S.base.metric t).inner x (f i) (f j) = kd i j)
    (hginv : ∀ i j : Fin 3, (∑ k : Fin 3, gInvAt i k * (S.base.metric t).inner x (e k) (e j)) = kd i j)
    (E G : Fin 3) :
    (∑ e0 : Fin 3, ∑ g0 : Fin 3, P E e0 * gInvAt e0 g0 * P G g0) = kd E G := by
  classical
  let Pm : Matrix (Fin 3) (Fin 3) ℝ := fun a i => P a i
  let Gm : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (S.base.metric t).inner x (e i) (e j)
  let Gi : Matrix (Fin 3) (Fin 3) ℝ := gInvAt
  have hg : Gm = Matrix.transpose Pm * Pm := by
    ext i j
    simp only [Gm, Pm]
    exact fixedFrame_metricComp_eq_sum (I := I) (M := M) S t e f P hP horth i j
  have hgi : Gi * Gm = 1 := by
    ext i j
    change (∑ k : Fin 3, gInvAt i k * (S.base.metric t).inner x (e k) (e j)) =
      if i = j then 1 else 0
    simpa only [kd] using hginv i j
  have h1 : (Gi * Matrix.transpose Pm) * Pm = 1 := by
    calc
      (Gi * Matrix.transpose Pm) * Pm = Gi * (Matrix.transpose Pm * Pm) := by rw [Matrix.mul_assoc]
      _ = Gi * Gm := by rw [hg]
      _ = 1 := hgi
  have h2 : Pm * (Gi * Matrix.transpose Pm) = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq (R := ℝ) (m := Fin 3) (n := Fin 3) rfl).mp h1
  calc
    (∑ e0 : Fin 3, ∑ g0 : Fin 3, P E e0 * gInvAt e0 g0 * P G g0)
        = ∑ e0 : Fin 3, P E e0 * (∑ g0 : Fin 3, gInvAt e0 g0 * P G g0) := by
          refine Finset.sum_congr rfl fun e0 _ => ?_
          calc
            (∑ g0 : Fin 3, P E e0 * gInvAt e0 g0 * P G g0)
                = ∑ g0 : Fin 3, P E e0 * (gInvAt e0 g0 * P G g0) := by
                  refine Finset.sum_congr rfl fun g0 _ => ?_
                  ring
            _ = P E e0 * (∑ g0 : Fin 3, gInvAt e0 g0 * P G g0) := by
                  rw [Finset.mul_sum]
    _ = (Pm * (Gi * Matrix.transpose Pm)) E G := by
          change
            (∑ e0 : Fin 3, P E e0 * (∑ g0 : Fin 3, gInvAt e0 g0 * P G g0)) =
              ∑ e0 : Fin 3, P E e0 * (∑ g0 : Fin 3, gInvAt e0 g0 * P G g0)
          rfl
    _ = (1 : Matrix (Fin 3) (Fin 3) ℝ) E G := congrFun (congrFun h2 E) G
    _ = kd E G := by
          rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
lemma rm04Comp_ortho_eq_rm
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real)
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (f : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : ∀ i j : Fin 3, (S.base.metric t).inner x (f i) (f j) = kd i j)
    (I0 : Fin 4 → Fin 3) :
    S.base.rm04 t x (fun p : Fin 4 => f (I0 p)) =
      rm (fun i j : Fin 3 => S.ricciAt t x (vec2 (I := I) (f i) (f j)))
        (I0 0) (I0 1) (I0 2) (I0 3) := by
  classical
  have horth' : OrthonormalBasisAt (I := I) (S.base.metric t) x f := by
    intro i j
    simpa [OrthonormalBasisAt, delta3, kd] using horth i j
  have hvec : (fun p : Fin 4 => f (I0 p)) =
      vec4 (I := I) (f (I0 0)) (f (I0 1)) (f (I0 2)) (f (I0 3)) := by
    funext p
    fin_cases p <;> rfl
  rw [hvec]
  have hkn := solution_rm04_kn_field (I := I) S t x hdim (f (I0 0)) (f (I0 1))
    (f (I0 2)) (f (I0 3))
  have hsc : S.scalar t x =
      sc (fun i j : Fin 3 => S.ricciAt t x (vec2 (I := I) (f i) (f j))) := by
    have h := scalar_eq_trace_ortho (I := I) S t x horth'
    unfold sc
    rw [h]
  rw [hkn]
  unfold rm
  simp only [horth, hsc, kd]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma rm04Comp_expand
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real)
    (e : Fin 3 → TangentSpace I x)
    (f : Module.Basis (Fin 3) Real (TangentSpace I x))
    (P : Fin 3 → Fin 3 → ℝ)
    (hP : ∀ i j : Fin 3, P j i = f.repr (e i) j)
    (a e0 b f0 : Fin 3) :
    S.base.rm04 t x (vec4 (I := I) (e a) (e e0) (e b) (e f0)) =
      ∑ J : Fin 4 → Fin 3,
        S.base.rm04 t x (fun p : Fin 4 => f (J p)) *
          (∏ p : Fin 4, P (J p) (slots4 a e0 b f0 p)) := by
  classical
  have hsum := tensor0S_apply_eq_sum (𝕜 := ℝ) (I := I) f (S.base.rm04 t x)
    (vec4 (I := I) (e a) (e e0) (e b) (e f0))
  rw [hsum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [show component0S (I := I) f (S.base.rm04 t x) J =
      S.base.rm04 t x (fun p : Fin 4 => f (J p)) by rfl]
  congr 1
  have hvec : (vec4 (I := I) (e a) (e e0) (e b) (e f0)) =
      fun p : Fin 4 => e (slots4 a e0 b f0 p) := by
    funext p
    fin_cases p <;> rfl
  rw [hvec]
  apply Finset.prod_congr rfl
  intro p _
  exact fixedFrame_coord_eq f e P hP (slots4 a e0 b f0 p) (J p)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma rm04Comp_expand_gen
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real)
    (e : Fin 3 → TangentSpace I x)
    (f : Module.Basis (Fin 3) Real (TangentSpace I x))
    (P : Fin 3 → Fin 3 → ℝ)
    (hP : ∀ i j : Fin 3, P j i = f.repr (e i) j)
    (H : Fin 4 → Fin 3) :
    S.base.rm04 t x (fun p : Fin 4 => e (H p)) =
      ∑ J : Fin 4 → Fin 3,
        S.base.rm04 t x (fun p : Fin 4 => f (J p)) *
          (∏ p : Fin 4, P (J p) (H p)) := by
  classical
  have hsum := tensor0S_apply_eq_sum (𝕜 := ℝ) (I := I) f (S.base.rm04 t x)
    (fun p : Fin 4 => e (H p))
  rw [hsum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [show component0S (I := I) f (S.base.rm04 t x) J =
      S.base.rm04 t x (fun p : Fin 4 => f (J p)) by rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro p _
  exact fixedFrame_coord_eq f e P hP (H p) (J p)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] [SigmaCompactSpace M]
  [T2Space M] in
private def fin4SlotsEquiv : (Fin 4 → Fin 3) ≃ (((Fin 3 × Fin 3) × Fin 3) × Fin 3) where
  toFun f := (((f 0, f 1), f 2), f 3)
  invFun p := slots4 p.1.1.1 p.1.1.2 p.1.2 p.2
  left_inv f := by
    funext a
    fin_cases a <;> simp [slots4]
  right_inv p := by
    rcases p with ⟨⟨⟨i, j⟩, k⟩, l⟩
    simp [slots4]

private lemma sum_fin_four_fun {α : Type*} [AddCommMonoid α]
    (F : (Fin 4 → Fin 3) → α) :
    (∑ I0 : Fin 4 → Fin 3, F I0) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        F (slots4 i j k l) := by
  classical
  rw [Fintype.sum_equiv fin4SlotsEquiv F
    (fun p : (((Fin 3 × Fin 3) × Fin 3) × Fin 3) =>
      F (slots4 p.1.1.1 p.1.1.2 p.1.2 p.2))]
  · repeat rw [Fintype.sum_prod_type]
  · intro I0
    congr
    funext a
    fin_cases a <;> simp [fin4SlotsEquiv, slots4]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] [SigmaCompactSpace M]
  [T2Space M] in
private lemma sum3_kd_collapse (a : Fin 3) (X : Fin 3 → ℝ) :
    (∑ j : Fin 3, X j * kd a j) = X a := by
  rw [Finset.sum_eq_single a]
  · simp [kd]
  · intro j _hj hja
    simp [kd, Ne.symm hja]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private lemma sum4_fix_two
    (J : Fin 4 → Fin 3) (F : (Fin 4 → Fin 3) → ℝ) :
    (∑ K : Fin 4 → Fin 3, F K * kd (J 1) (K 1) * kd (J 3) (K 3)) =
      ∑ E : Fin 3, ∑ F0 : Fin 3, F (slots4 E (J 1) F0 (J 3)) := by
  classical
  rw [sum_fin_four_fun (fun K : Fin 4 → Fin 3 =>
    F K * kd (J 1) (K 1) * kd (J 3) (K 3))]
  simp only [slots4, Fin.isValue, Fin.reduceEq, reduceIte]
  have hre : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        F (slots4 i j k l) * kd (J 1) j * kd (J 3) l) =
      ∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, ∑ l : Fin 3,
        F (slots4 i j k l) * kd (J 3) l) * kd (J 1) j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hre]
  have hcol1 : (∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, ∑ l : Fin 3,
        F (slots4 i j k l) * kd (J 3) l) * kd (J 1) j) =
      ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, F (slots4 i (J 1) k l) * kd (J 3) l := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact sum3_kd_collapse (J 1) (fun j : Fin 3 => ∑ k : Fin 3, ∑ l : Fin 3,
      F (slots4 i j k l) * kd (J 3) l)
  rw [hcol1]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  exact sum3_kd_collapse (J 3) (fun l : Fin 3 => F (slots4 i (J 1) k l))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma roughLapRm04_fixedFrame_pullback
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real)
    (e : Fin 3 → TangentSpace I x)
    (f : Module.Basis (Fin 3) Real (TangentSpace I x))
    (P : Fin 3 → Fin 3 → ℝ)
    (hP : ∀ i j : Fin 3, P j i = f.repr (e i) j)
    (horth : ∀ i j : Fin 3, (S.base.metric t).inner x (f i) (f j) = kd i j)
    (a b c d : Fin 3) :
    metricTraceFirstTwo0SAt (I := I) (S.base.metric t) (nablaKRm04Field (I := I) S t 2 x)
        (vec4 (I := I) (e a) (e b) (e c) (e d)) =
      ∑ I0 : Fin 4 → Fin 3,
        (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
          tensor0SComponent (metricTrace0S2TensorInBasis (I := I) f
            (identityInvMetric (Idx := Fin 3)) (nablaKRm04Field (I := I) S t 2 x))
            (fun i => f i) I0 := by
  classical
  let Tt : Tensor0SSpace 4 I x :=
    metricTrace0S2TensorInBasis (I := I) f (identityInvMetric (Idx := Fin 3))
      (nablaKRm04Field (I := I) S t 2 x)
  have hinv : MetricInverseInBasis (I := I) (S.base.metric t) x f
      (identityInvMetric (Idx := Fin 3)) := by
    exact DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) (S.base.metric t) f horth
  have hconv : metricTraceFirstTwo0SAt (I := I) (S.base.metric t)
      (nablaKRm04Field (I := I) S t 2 x) (vec4 (I := I) (e a) (e b) (e c) (e d)) =
      Tt (vec4 (I := I) (e a) (e b) (e c) (e d)) := by
    rw [metricTrace0S2TensorInBasis_apply (I := I) f (identityInvMetric (Idx := Fin 3))
      (nablaKRm04Field (I := I) S t 2 x) (vec4 (I := I) (e a) (e b) (e c) (e d))]
    exact (metricTrace0S2InBasis_eq_metricTrace (I := I) (S.base.metric t) f
      (identityInvMetric (Idx := Fin 3)) hinv (nablaKRm04Field (I := I) S t 2 x)
      (vec4 (I := I) (e a) (e b) (e c) (e d))).symm
  have hsum := tensor0S_apply_eq_sum (𝕜 := ℝ) (I := I) f Tt
    (vec4 (I := I) (e a) (e b) (e c) (e d))
  rw [hconv, hsum]
  refine Finset.sum_congr rfl fun I0 _ => ?_
  rw [show component0S (I := I) f Tt I0 = Tt (fun p : Fin 4 => f (I0 p)) by rfl]
  rw [mul_comm (∏ p : Fin 4, P (I0 p) (slots4 a b c d p))]
  congr 1
  have hvec : (vec4 (I := I) (e a) (e b) (e c) (e d)) =
      fun p : Fin 4 => e (slots4 a b c d p) := by
    funext p
    fin_cases p <;> rfl
  rw [hvec]
  apply Finset.prod_congr rfl
  intro p _
  exact fixedFrame_coord_eq f e P hP (slots4 a b c d p) (I0 p)

private lemma sum6_reorder
    (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 4 → Fin 3) → (Fin 4 → Fin 3) → ℝ) :
    (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
        ∑ J : Fin 4 → Fin 3, ∑ K : Fin 4 → Fin 3, F e0 g0 f0 r0 J K) =
      (∑ J : Fin 4 → Fin 3, ∑ K : Fin 4 → Fin 3,
        ∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3, F e0 g0 f0 r0 J K) := by
  classical
  conv_lhs =>
    enter [2]; intro e0; enter [2]; intro g0; enter [2]; intro f0; enter [2]; intro r0
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro e0; enter [2]; intro g0; enter [2]; intro f0
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro e0; enter [2]; intro g0
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro e0
    rw [Finset.sum_comm]
  conv_lhs =>
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro K; enter [2]; intro e0; enter [2]; intro g0; enter [2]; intro f0
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro K; enter [2]; intro e0; enter [2]; intro g0
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro K; enter [2]; intro e0
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro K
    rw [Finset.sum_comm]
  conv_lhs =>
    rw [Finset.sum_comm]

private lemma sum5_reorder
    (F : Fin 3 → Fin 3 → (Fin 4 → Fin 3) → Fin 3 → Fin 3 → ℝ) :
    (∑ p : Fin 3, ∑ q : Fin 3, ∑ J : Fin 4 → Fin 3, ∑ A : Fin 3, ∑ J' : Fin 3,
        F p q J A J') =
      (∑ A : Fin 3, ∑ J' : Fin 3, ∑ J : Fin 4 → Fin 3,
        ∑ p : Fin 3, ∑ q : Fin 3, F p q J A J') := by
  classical
  conv_lhs =>
    enter [2]; intro p
    rw [Finset.sum_comm]
  conv_lhs =>
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro J; enter [2]; intro p
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro J
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro J; enter [2]; intro A; enter [2]; intro p
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro J; enter [2]; intro A
    rw [Finset.sum_comm]
  conv_lhs =>
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro A
    rw [Finset.sum_comm]

private lemma sum_relabel_slot
    (F : (Fin 4 → Fin 3) → Fin 3 → ℝ) (s : Fin 4) :
    (∑ I0 : Fin 4 → Fin 3, ∑ p0 : Fin 3, F (fun a => if a = s then p0 else I0 a) (I0 s)) =
      ∑ J : Fin 4 → Fin 3, ∑ A : Fin 3, F J A := by
  classical
  calc
    (∑ I0 : Fin 4 → Fin 3, ∑ p0 : Fin 3, F (fun a => if a = s then p0 else I0 a) (I0 s))
        = ∑ p : (Fin 4 → Fin 3) × Fin 3, F (fun a => if a = s then p.2 else p.1 a) (p.1 s) := by
          rw [Fintype.sum_prod_type]
    _ = ∑ p : (Fin 4 → Fin 3) × Fin 3, F p.1 p.2 := by
          let e : ((Fin 4 → Fin 3) × Fin 3) ≃ ((Fin 4 → Fin 3) × Fin 3) := {
            toFun := fun p : (Fin 4 → Fin 3) × Fin 3 =>
              (fun a : Fin 4 => if a = s then p.2 else p.1 a, p.1 s)
            invFun := fun p : (Fin 4 → Fin 3) × Fin 3 =>
              (fun a : Fin 4 => if a = s then p.2 else p.1 a, p.1 s)
            left_inv := by
              intro p
              rcases p with ⟨J, A⟩
              apply Prod.ext
              · funext a
                by_cases h : a = s <;> simp [h]
              · simp
            right_inv := by
              intro p
              rcases p with ⟨J, A⟩
              apply Prod.ext
              · funext a
                by_cases h : a = s <;> simp [h]
              · simp
          }
          exact Fintype.sum_equiv e
            (fun p => F (fun a => if a = s then p.2 else p.1 a) (p.1 s))
            (fun p => F p.1 p.2)
            (by intro p; rfl)
    _ = ∑ J : Fin 4 → Fin 3, ∑ A : Fin 3, F J A := by
          rw [Fintype.sum_prod_type]

private lemma sum_comp_perm
    (σ : Equiv.Perm (Fin 4)) (F : (Fin 4 → Fin 3) → ℝ) :
    (∑ J : Fin 4 → Fin 3, F (fun p : Fin 4 => J (σ p))) = ∑ J : Fin 4 → Fin 3, F J := by
  classical
  let e : (Fin 4 → Fin 3) ≃ (Fin 4 → Fin 3) := {
    toFun := fun J : Fin 4 → Fin 3 => fun p : Fin 4 => J (σ p)
    invFun := fun J : Fin 4 → Fin 3 => fun p : Fin 4 => J (σ.symm p)
    left_inv := by
      intro J
      funext p
      simp
    right_inv := by
      intro J
      funext p
      simp
  }
  exact Fintype.sum_equiv e (fun J => F (fun p : Fin 4 => J (σ p))) (fun J => F J)
    (by intro J; rfl)

private lemma sum6_relabel
    (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ j0 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3, ∑ j3 : Fin 3,
        ∑ E : Fin 3, ∑ F0 : Fin 3, F j0 j1 j2 j3 E F0) =
      (∑ A : Fin 3, ∑ B : Fin 3, ∑ C : Fin 3, ∑ D : Fin 3,
        ∑ E : Fin 3, ∑ F0 : Fin 3, F A E B F0 C D) := by
  classical
  conv_lhs =>
    enter [2]; intro j0
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2; enter [2]; intro j1
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2; enter [2]; intro E; enter [2]; intro j1
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2; enter [2]; intro E
    rw [Finset.sum_comm]

private lemma sum22_const_mul (H : Fin 3 → Fin 3 → ℝ) (c : ℝ) :
    (∑ f0 : Fin 3, ∑ r0 : Fin 3, H f0 r0 * c) =
      (∑ f0 : Fin 3, ∑ r0 : Fin 3, H f0 r0) * c := by
  classical
  calc
    (∑ f0 : Fin 3, ∑ r0 : Fin 3, H f0 r0 * c)
        = ∑ f0 : Fin 3, ∑ r0 : Fin 3, c * H f0 r0 := by
          refine Finset.sum_congr rfl fun f0 _ => Finset.sum_congr rfl fun r0 _ => ?_
          ring
    _ = ∑ f0 : Fin 3, c * (∑ r0 : Fin 3, H f0 r0) := by
          refine Finset.sum_congr rfl fun f0 _ => ?_
          rw [← Finset.mul_sum]
    _ = c * (∑ f0 : Fin 3, ∑ r0 : Fin 3, H f0 r0) := by
          rw [← Finset.mul_sum]
    _ = (∑ f0 : Fin 3, ∑ r0 : Fin 3, H f0 r0) * c := by
          rw [mul_comm]

private lemma sum22_mul (G : Fin 3 → Fin 3 → ℝ) (H : Fin 3 → Fin 3 → ℝ) :
    (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3, G e0 g0 * H f0 r0) =
      (∑ e0 : Fin 3, ∑ g0 : Fin 3, G e0 g0) *
        (∑ f0 : Fin 3, ∑ r0 : Fin 3, H f0 r0) := by
  classical
  calc
    (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3, G e0 g0 * H f0 r0)
        = ∑ e0 : Fin 3, ∑ g0 : Fin 3, G e0 g0 * (∑ f0 : Fin 3, ∑ r0 : Fin 3, H f0 r0) := by
          refine Finset.sum_congr rfl fun e0 _ => Finset.sum_congr rfl fun g0 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f0 _ => ?_
          rw [Finset.mul_sum]
    _ = (∑ e0 : Fin 3, ∑ g0 : Fin 3, G e0 g0) *
          (∑ f0 : Fin 3, ∑ r0 : Fin 3, H f0 r0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e0 _ => ?_
          rw [Finset.sum_mul]

private lemma sum6_relabel2
    (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ j0 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3, ∑ j3 : Fin 3,
        ∑ E : Fin 3, ∑ F0 : Fin 3, F j0 j1 j2 j3 E F0) =
      (∑ A : Fin 3, ∑ B : Fin 3, ∑ C : Fin 3, ∑ D : Fin 3,
        ∑ E : Fin 3, ∑ F1 : Fin 3, F A E B F1 C D) := by
  classical
  conv_lhs =>
    enter [2]; intro j0
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2; enter [2]; intro j1
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2; enter [2]; intro E; enter [2]; intro j1
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2]; intro j0; enter [2]; intro j2; enter [2]; intro E
    rw [Finset.sum_comm]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma uhlenbeckPair_ginv
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real)
    (e : Fin 3 → TangentSpace I x)
    (f : Module.Basis (Fin 3) Real (TangentSpace I x))
    (P : Fin 3 → Fin 3 → ℝ)
    (gInvAt : Fin 3 → Fin 3 → ℝ)
    (hP : ∀ i j : Fin 3, P j i = f.repr (e i) j)
    (horth : ∀ i j : Fin 3, (S.base.metric t).inner x (f i) (f j) = kd i j)
    (hginv : ∀ i j : Fin 3, (∑ k : Fin 3, gInvAt i k * (S.base.metric t).inner x (e k) (e j)) = kd i j)
    (a b c d : Fin 3) :
    (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
        gInvAt e0 g0 * gInvAt f0 r0 *
          S.base.rm04 t x (vec4 (I := I) (e a) (e e0) (e b) (e f0)) *
          S.base.rm04 t x (vec4 (I := I) (e c) (e g0) (e d) (e r0))) =
      ∑ A : Fin 3, ∑ B : Fin 3, ∑ C : Fin 3, ∑ D : Fin 3,
        ∑ E : Fin 3, ∑ F : Fin 3,
          P A a * P B b * P C c * P D d *
            S.base.rm04 t x (vec4 (I := I) (f A) (f E) (f B) (f F)) *
            S.base.rm04 t x (vec4 (I := I) (f C) (f E) (f D) (f F)) := by
  classical
  let X : (Fin 4 → Fin 3) → Fin 3 → Fin 3 → ℝ := fun J e0 f0 =>
    S.base.rm04 t x (fun p : Fin 4 => f (J p)) *
      (∏ p : Fin 4, P (J p) (slots4 a e0 b f0 p))
  let Y : (Fin 4 → Fin 3) → Fin 3 → Fin 3 → ℝ := fun K g0 r0 =>
    S.base.rm04 t x (fun p : Fin 4 => f (K p)) *
      (∏ p : Fin 4, P (K p) (slots4 c g0 d r0 p))
  have hX : ∀ e0 f0 : Fin 3,
      S.base.rm04 t x (vec4 (I := I) (e a) (e e0) (e b) (e f0)) =
        ∑ J : Fin 4 → Fin 3, X J e0 f0 := by
    intro e0 f0
    exact rm04Comp_expand (I := I) S t e f P hP a e0 b f0
  have hY : ∀ g0 r0 : Fin 3,
      S.base.rm04 t x (vec4 (I := I) (e c) (e g0) (e d) (e r0)) =
        ∑ K : Fin 4 → Fin 3, Y K g0 r0 := by
    intro g0 r0
    exact rm04Comp_expand (I := I) S t e f P hP c g0 d r0
  rw [show (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
        gInvAt e0 g0 * gInvAt f0 r0 *
          S.base.rm04 t x (vec4 (I := I) (e a) (e e0) (e b) (e f0)) *
          S.base.rm04 t x (vec4 (I := I) (e c) (e g0) (e d) (e r0))) =
      (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
        gInvAt e0 g0 * gInvAt f0 r0 *
          (∑ J : Fin 4 → Fin 3, X J e0 f0) * (∑ K : Fin 4 → Fin 3, Y K g0 r0)) from by
    refine Finset.sum_congr rfl fun e0 _ => Finset.sum_congr rfl fun g0 _ =>
      Finset.sum_congr rfl fun f0 _ => Finset.sum_congr rfl fun r0 _ => ?_
    rw [hX e0 f0, hY g0 r0]]
  have hdist : (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
        gInvAt e0 g0 * gInvAt f0 r0 *
          (∑ J : Fin 4 → Fin 3, X J e0 f0) * (∑ K : Fin 4 → Fin 3, Y K g0 r0)) =
      (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
        ∑ J : Fin 4 → Fin 3, ∑ K : Fin 4 → Fin 3,
          gInvAt e0 g0 * gInvAt f0 r0 * X J e0 f0 * Y K g0 r0) := by
    refine Finset.sum_congr rfl fun e0 _ => Finset.sum_congr rfl fun g0 _ =>
      Finset.sum_congr rfl fun f0 _ => Finset.sum_congr rfl fun r0 _ => ?_
    conv_lhs =>
      enter [1]
      rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    conv_lhs =>
      enter [2]
      intro J
      rw [Finset.mul_sum]
  rw [hdist]
  rw [sum6_reorder (fun e0 g0 f0 r0 J K =>
    gInvAt e0 g0 * gInvAt f0 r0 * X J e0 f0 * Y K g0 r0)]
  have hXprod : ∀ (J : Fin 4 → Fin 3) (e0 f0 : Fin 3),
      (∏ p : Fin 4, P (J p) (slots4 a e0 b f0 p)) =
        P (J 0) a * P (J 1) e0 * P (J 2) b * P (J 3) f0 := by
    intro J e0 f0
    simp [Fin.prod_univ_four, slots4]
  have hYprod : ∀ (K : Fin 4 → Fin 3) (g0 r0 : Fin 3),
      (∏ p : Fin 4, P (K p) (slots4 c g0 d r0 p)) =
        P (K 0) c * P (K 1) g0 * P (K 2) d * P (K 3) r0 := by
    intro K g0 r0
    simp [Fin.prod_univ_four, slots4]
  have hcontr : (∑ J : Fin 4 → Fin 3, ∑ K : Fin 4 → Fin 3,
        ∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
          gInvAt e0 g0 * gInvAt f0 r0 * X J e0 f0 * Y K g0 r0) =
      (∑ J : Fin 4 → Fin 3, ∑ K : Fin 4 → Fin 3,
        kd (J 1) (K 1) * kd (J 3) (K 3) *
          S.base.rm04 t x (fun p : Fin 4 => f (J p)) *
          S.base.rm04 t x (fun p : Fin 4 => f (K p)) *
          P (J 0) a * P (J 2) b * P (K 0) c * P (K 2) d) := by
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K _ => ?_
    let A : ℝ := S.base.rm04 t x (fun p : Fin 4 => f (J p)) * P (J 0) a * P (J 2) b
    let B : ℝ := S.base.rm04 t x (fun p : Fin 4 => f (K p)) * P (K 0) c * P (K 2) d
    calc
      (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
          gInvAt e0 g0 * gInvAt f0 r0 * X J e0 f0 * Y K g0 r0)
          = ∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
              (gInvAt e0 g0 * P (J 1) e0 * P (K 1) g0) *
                (gInvAt f0 r0 * P (J 3) f0 * P (K 3) r0) * A * B := by
            simp only [X, Y, A, B]
            refine Finset.sum_congr rfl fun e0 _ => Finset.sum_congr rfl fun g0 _ =>
              Finset.sum_congr rfl fun f0 _ => Finset.sum_congr rfl fun r0 _ => ?_
            rw [hXprod J e0 f0, hYprod K g0 r0]
            ring
      _ = (∑ e0 : Fin 3, ∑ g0 : Fin 3, gInvAt e0 g0 * P (J 1) e0 * P (K 1) g0) *
            (∑ f0 : Fin 3, ∑ r0 : Fin 3, gInvAt f0 r0 * P (J 3) f0 * P (K 3) r0) * A * B := by
            have hsum : (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
                (gInvAt e0 g0 * P (J 1) e0 * P (K 1) g0) *
                  (gInvAt f0 r0 * P (J 3) f0 * P (K 3) r0) * A * B) =
                (∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
                  (gInvAt e0 g0 * P (J 1) e0 * P (K 1) g0) *
                    (gInvAt f0 r0 * P (J 3) f0 * P (K 3) r0 * A * B)) := by
              refine Finset.sum_congr rfl fun e0 _ => Finset.sum_congr rfl fun g0 _ =>
                Finset.sum_congr rfl fun f0 _ => Finset.sum_congr rfl fun r0 _ => ?_
              ring
            rw [hsum]
            rw [sum22_mul (fun e0 g0 => gInvAt e0 g0 * P (J 1) e0 * P (K 1) g0)
              (fun f0 r0 => gInvAt f0 r0 * P (J 3) f0 * P (K 3) r0 * A * B)]
            have hsum2 : (∑ f0 : Fin 3, ∑ r0 : Fin 3,
                gInvAt f0 r0 * P (J 3) f0 * P (K 3) r0 * A * B) =
                (∑ f0 : Fin 3, ∑ r0 : Fin 3,
                  gInvAt f0 r0 * P (J 3) f0 * P (K 3) r0 * (A * B)) := by
              refine Finset.sum_congr rfl fun f0 _ => Finset.sum_congr rfl fun r0 _ => ?_
              ring
            rw [hsum2]
            rw [sum22_const_mul (fun f0 r0 => gInvAt f0 r0 * P (J 3) f0 * P (K 3) r0) (A * B)]
            ring
      _ = kd (J 1) (K 1) * kd (J 3) (K 3) * A * B := by
            have h1 : (∑ e0 : Fin 3, ∑ g0 : Fin 3,
                gInvAt e0 g0 * P (J 1) e0 * P (K 1) g0) = kd (J 1) (K 1) := by
              simpa [mul_comm, mul_left_comm, mul_assoc] using
                (fixedFrame_ginvP_eq_kd (I := I) (M := M) S t e f P gInvAt hP horth hginv
                  (J 1) (K 1))
            have h2 : (∑ f0 : Fin 3, ∑ r0 : Fin 3,
                gInvAt f0 r0 * P (J 3) f0 * P (K 3) r0) = kd (J 3) (K 3) := by
              simpa [mul_comm, mul_left_comm, mul_assoc] using
                (fixedFrame_ginvP_eq_kd (I := I) (M := M) S t e f P gInvAt hP horth hginv
                  (J 3) (K 3))
            rw [h1, h2]
    simp only [A, B]
    ring
  rw [hcontr]
  have hvec2 : ∀ (w x y z : Fin 3),
      (fun p : Fin 4 => f (slots4 w x y z p)) = vec4 (I := I) (f w) (f x) (f y) (f z) := by
    intro w x y z
    funext p
    fin_cases p <;> simp [slots4, vec4]
  have hvecJ : ∀ J : Fin 4 → Fin 3,
      S.base.rm04 t x (fun p : Fin 4 => f (J p)) =
        S.base.rm04 t x (vec4 (I := I) (f (J 0)) (f (J 1)) (f (J 2)) (f (J 3))) := by
    intro J
    refine congrArg (S.base.rm04 t x) ?_
    funext p
    fin_cases p <;> simp [vec4]
  have hcollK : ∀ J : Fin 4 → Fin 3,
      (∑ K : Fin 4 → Fin 3,
        kd (J 1) (K 1) * kd (J 3) (K 3) *
          S.base.rm04 t x (fun p : Fin 4 => f (K p)) * P (K 0) c * P (K 2) d) =
        ∑ E : Fin 3, ∑ F0 : Fin 3,
          S.base.rm04 t x (vec4 (I := I) (f E) (f (J 1)) (f F0) (f (J 3))) *
            P E c * P F0 d := by
    intro J
    have h := sum4_fix_two (J := J) (F := fun K : Fin 4 → Fin 3 =>
      S.base.rm04 t x (fun p : Fin 4 => f (K p)) * P (K 0) c * P (K 2) d)
    calc
      (∑ K : Fin 4 → Fin 3,
        kd (J 1) (K 1) * kd (J 3) (K 3) *
          S.base.rm04 t x (fun p : Fin 4 => f (K p)) * P (K 0) c * P (K 2) d)
          = ∑ K : Fin 4 → Fin 3,
              (S.base.rm04 t x (fun p : Fin 4 => f (K p)) * P (K 0) c * P (K 2) d) *
                kd (J 1) (K 1) * kd (J 3) (K 3) := by
            refine Finset.sum_congr rfl fun K _ => ?_
            ring
      _ = ∑ E : Fin 3, ∑ F0 : Fin 3,
            (S.base.rm04 t x (fun p : Fin 4 => f (slots4 E (J 1) F0 (J 3) p)) *
              P (slots4 E (J 1) F0 (J 3) 0) c * P (slots4 E (J 1) F0 (J 3) 2) d) := h
      _ = ∑ E : Fin 3, ∑ F0 : Fin 3,
            S.base.rm04 t x (fun p : Fin 4 => f (slots4 E (J 1) F0 (J 3) p)) *
              P E c * P F0 d := by
            refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F0 _ => ?_
            simp only [slots4, Fin.isValue, Fin.reduceEq, reduceIte]
      _ = ∑ E : Fin 3, ∑ F0 : Fin 3,
            S.base.rm04 t x (vec4 (I := I) (f E) (f (J 1)) (f F0) (f (J 3))) *
              P E c * P F0 d := by
            refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F0 _ => ?_
            rw [hvec2 E (J 1) F0 (J 3)]
  have hcoll : (∑ J : Fin 4 → Fin 3, ∑ K : Fin 4 → Fin 3,
        kd (J 1) (K 1) * kd (J 3) (K 3) *
          S.base.rm04 t x (fun p : Fin 4 => f (J p)) *
          S.base.rm04 t x (fun p : Fin 4 => f (K p)) *
          P (J 0) a * P (J 2) b * P (K 0) c * P (K 2) d) =
      (∑ J : Fin 4 → Fin 3,
        S.base.rm04 t x (vec4 (I := I) (f (J 0)) (f (J 1)) (f (J 2)) (f (J 3))) *
          P (J 0) a * P (J 2) b *
          (∑ E : Fin 3, ∑ F0 : Fin 3,
            S.base.rm04 t x (vec4 (I := I) (f E) (f (J 1)) (f F0) (f (J 3))) *
            P E c * P F0 d)) := by
    refine Finset.sum_congr rfl fun J _ => ?_
    calc
      (∑ K : Fin 4 → Fin 3,
        kd (J 1) (K 1) * kd (J 3) (K 3) *
          S.base.rm04 t x (fun p : Fin 4 => f (J p)) *
          S.base.rm04 t x (fun p : Fin 4 => f (K p)) *
          P (J 0) a * P (J 2) b * P (K 0) c * P (K 2) d)
          = ∑ K : Fin 4 → Fin 3,
              (S.base.rm04 t x (fun p : Fin 4 => f (J p)) * P (J 0) a * P (J 2) b) *
                (kd (J 1) (K 1) * kd (J 3) (K 3) *
                  S.base.rm04 t x (fun p : Fin 4 => f (K p)) * P (K 0) c * P (K 2) d) := by
            refine Finset.sum_congr rfl fun K _ => ?_
            ring
      _ = (S.base.rm04 t x (fun p : Fin 4 => f (J p)) * P (J 0) a * P (J 2) b) *
            (∑ K : Fin 4 → Fin 3,
              kd (J 1) (K 1) * kd (J 3) (K 3) *
                S.base.rm04 t x (fun p : Fin 4 => f (K p)) * P (K 0) c * P (K 2) d) := by
            rw [Finset.mul_sum]
      _ = S.base.rm04 t x (fun p : Fin 4 => f (J p)) * P (J 0) a * P (J 2) b *
            (∑ E : Fin 3, ∑ F0 : Fin 3,
              S.base.rm04 t x (vec4 (I := I) (f E) (f (J 1)) (f F0) (f (J 3))) *
              P E c * P F0 d) := by
            rw [hcollK J]
      _ = S.base.rm04 t x (vec4 (I := I) (f (J 0)) (f (J 1)) (f (J 2)) (f (J 3))) *
            P (J 0) a * P (J 2) b *
            (∑ E : Fin 3, ∑ F0 : Fin 3,
              S.base.rm04 t x (vec4 (I := I) (f E) (f (J 1)) (f F0) (f (J 3))) *
              P E c * P F0 d) := by
            rw [hvecJ J]
  rw [hcoll]
  have hc : (∑ J : Fin 4 → Fin 3,
        S.base.rm04 t x (vec4 (I := I) (f (J 0)) (f (J 1)) (f (J 2)) (f (J 3))) *
          P (J 0) a * P (J 2) b *
          (∑ E : Fin 3, ∑ F0 : Fin 3,
            S.base.rm04 t x (vec4 (I := I) (f E) (f (J 1)) (f F0) (f (J 3))) *
            P E c * P F0 d)) =
      (∑ A : Fin 3, ∑ B : Fin 3, ∑ C : Fin 3, ∑ D : Fin 3,
        ∑ E : Fin 3, ∑ F : Fin 3,
          P A a * P B b * P C c * P D d *
            S.base.rm04 t x (vec4 (I := I) (f A) (f E) (f B) (f F)) *
            S.base.rm04 t x (vec4 (I := I) (f C) (f E) (f D) (f F))) := by
    rw [sum_fin_four_fun (fun J : Fin 4 → Fin 3 =>
      S.base.rm04 t x (vec4 (I := I) (f (J 0)) (f (J 1)) (f (J 2)) (f (J 3))) *
        P (J 0) a * P (J 2) b *
        (∑ E : Fin 3, ∑ F0 : Fin 3,
          S.base.rm04 t x (vec4 (I := I) (f E) (f (J 1)) (f F0) (f (J 3))) * P E c * P F0 d))]
    calc
      (∑ j0 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3, ∑ j3 : Fin 3,
          S.base.rm04 t x (vec4 (I := I) (f (slots4 j0 j1 j2 j3 0)) (f (slots4 j0 j1 j2 j3 1))
            (f (slots4 j0 j1 j2 j3 2)) (f (slots4 j0 j1 j2 j3 3))) *
          P (slots4 j0 j1 j2 j3 0) a * P (slots4 j0 j1 j2 j3 2) b *
          (∑ E : Fin 3, ∑ F0 : Fin 3,
            S.base.rm04 t x (vec4 (I := I) (f E) (f (slots4 j0 j1 j2 j3 1)) (f F0)
              (f (slots4 j0 j1 j2 j3 3))) * P E c * P F0 d))
          = ∑ j0 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3, ∑ j3 : Fin 3,
              S.base.rm04 t x (vec4 (I := I) (f j0) (f j1) (f j2) (f j3)) *
                P j0 a * P j2 b *
                (∑ E : Fin 3, ∑ F0 : Fin 3,
                  S.base.rm04 t x (vec4 (I := I) (f E) (f j1) (f F0) (f j3)) * P E c * P F0 d) := by
            simp only [slots4, Fin.isValue, Fin.reduceEq, reduceIte]
      _ = ∑ j0 : Fin 3, ∑ j1 : Fin 3, ∑ j2 : Fin 3, ∑ j3 : Fin 3,
            ∑ E : Fin 3, ∑ F0 : Fin 3,
              S.base.rm04 t x (vec4 (I := I) (f j0) (f j1) (f j2) (f j3)) *
                P j0 a * P j2 b *
                S.base.rm04 t x (vec4 (I := I) (f E) (f j1) (f F0) (f j3)) * P E c * P F0 d := by
            refine Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun j1 _ =>
              Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ => ?_
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F0 _ => ?_
            ring
      _ = ∑ j0 : Fin 3, ∑ j2 : Fin 3, ∑ E : Fin 3, ∑ F0 : Fin 3,
            ∑ j1 : Fin 3, ∑ j3 : Fin 3,
              S.base.rm04 t x (vec4 (I := I) (f j0) (f j1) (f j2) (f j3)) *
                P j0 a * P j2 b *
                S.base.rm04 t x (vec4 (I := I) (f E) (f j1) (f F0) (f j3)) * P E c * P F0 d := by
            rw [sum6_relabel2 (fun j0 j1 j2 j3 E F0 =>
              S.base.rm04 t x (vec4 (I := I) (f j0) (f j1) (f j2) (f j3)) *
                P j0 a * P j2 b *
                S.base.rm04 t x (vec4 (I := I) (f E) (f j1) (f F0) (f j3)) * P E c * P F0 d)]
      _ = ∑ A : Fin 3, ∑ B : Fin 3, ∑ C : Fin 3, ∑ D : Fin 3,
            ∑ E : Fin 3, ∑ F : Fin 3,
              P A a * P B b * P C c * P D d *
                S.base.rm04 t x (vec4 (I := I) (f A) (f E) (f B) (f F)) *
                S.base.rm04 t x (vec4 (I := I) (f C) (f E) (f D) (f F)) := by
            refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
              Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ =>
                Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F _ => ?_
            ring
  rw [hc]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
lemma uhlenbeckBTensorInFrame_fixedFrame_pullback
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real)
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (e : Fin 3 → TangentSpace I x)
    (f : Module.Basis (Fin 3) Real (TangentSpace I x))
    (P : Fin 3 → Fin 3 → ℝ)
    (gInv : MatrixComp M (Fin 3))
    (hP : ∀ i j : Fin 3, P j i = f.repr (e i) j)
    (horth : ∀ i j : Fin 3, (S.base.metric t).inner x (f i) (f j) = kd i j)
    (hginv : ∀ i j : Fin 3, (∑ k : Fin 3, gInv (t : Real) x i k * (S.base.metric t).inner x (e k) (e j)) = kd i j)
    (a b c d : Fin 3) :
    uhlenbeckBTensorInFrame gInv
        (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a _ => e a)) t x a b c d =
      ∑ I0 : Fin 4 → Fin 3,
        (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
          Bt (fun i j : Fin 3 => S.ricciAt t x (vec2 (I := I) (f i) (f j)))
            (I0 0) (I0 1) (I0 2) (I0 3) := by
  classical
  let Rf : Fin 3 → Fin 3 → ℝ := fun i j => S.ricciAt t x (vec2 (I := I) (f i) (f j))
  have hrm : ∀ (u v w z : Fin 3),
      S.base.rm04 t x (vec4 (I := I) (f u) (f v) (f w) (f z)) = rm Rf u v w z := by
    intro u v w z
    have h := rm04Comp_ortho_eq_rm (I := I) S t hdim f horth (slots4 u v w z)
    calc
      S.base.rm04 t x (vec4 (I := I) (f u) (f v) (f w) (f z))
          = S.base.rm04 t x (fun p : Fin 4 => f (slots4 u v w z p)) := by
            congr 1
            funext p
            fin_cases p <;> simp [slots4, vec4]
      _ = rm Rf u v w z := by
            simpa [Rf, slots4, Fin.isValue, Fin.reduceEq, reduceIte] using h
  have hB : ∀ I0 : Fin 4 → Fin 3,
      Bt Rf (I0 0) (I0 1) (I0 2) (I0 3) =
        ∑ E : Fin 3, ∑ F : Fin 3,
          S.base.rm04 t x (vec4 (I := I) (f (I0 0)) (f E) (f (I0 1)) (f F)) *
          S.base.rm04 t x (vec4 (I := I) (f (I0 2)) (f E) (f (I0 3)) (f F)) := by
    intro I0
    unfold Bt
    refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F _ => ?_
    rw [hrm (I0 0) E (I0 1) F, hrm (I0 2) E (I0 3) F]
  calc
    uhlenbeckBTensorInFrame gInv
        (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => e a)) t x a b c d
        = ∑ e0 : Fin 3, ∑ g0 : Fin 3, ∑ f0 : Fin 3, ∑ r0 : Fin 3,
            gInv (t : Real) x e0 g0 * gInv (t : Real) x f0 r0 *
              S.base.rm04 t x (vec4 (I := I) (e a) (e e0) (e b) (e f0)) *
              S.base.rm04 t x (vec4 (I := I) (e c) (e g0) (e d) (e r0)) := by
          simp only [uhlenbeckBTensorInFrame, solutionRm04CompInFrame, rm04Comp]
    _ = ∑ A : Fin 3, ∑ B : Fin 3, ∑ C : Fin 3, ∑ D : Fin 3,
          ∑ E : Fin 3, ∑ F : Fin 3,
            P A a * P B b * P C c * P D d *
              S.base.rm04 t x (vec4 (I := I) (f A) (f E) (f B) (f F)) *
              S.base.rm04 t x (vec4 (I := I) (f C) (f E) (f D) (f F)) :=
          uhlenbeckPair_ginv (I := I) S t e f P (fun i j => gInv (t : Real) x i j) hP horth hginv a b c d
    _ = ∑ I0 : Fin 4 → Fin 3,
          (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
            Bt Rf (I0 0) (I0 1) (I0 2) (I0 3) := by
          rw [sum_fin_four_fun (fun I0 : Fin 4 → Fin 3 =>
            (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) * Bt Rf (I0 0) (I0 1) (I0 2) (I0 3))]
          refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
            Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
          rw [hB (slots4 A B C D)]
          simp only [slots4, Fin.isValue, Fin.reduceEq, reduceIte, Fin.prod_univ_four]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun F _ => ?_
          ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma riemann04RicciDriftInFrame_fixedFrame_pullback
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real)
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (e : Fin 3 → TangentSpace I x)
    (f : Module.Basis (Fin 3) Real (TangentSpace I x))
    (P : Fin 3 → Fin 3 → ℝ)
    (gInv : MatrixComp M (Fin 3))
    (hP : ∀ i j : Fin 3, P j i = f.repr (e i) j)
    (horth : ∀ i j : Fin 3, (S.base.metric t).inner x (f i) (f j) = kd i j)
    (hginv : ∀ i j : Fin 3, (∑ k : Fin 3, gInv (t : Real) x i k * (S.base.metric t).inner x (e k) (e j)) = kd i j)
    (a b c d : Fin 3) :
    riemann04RicciDriftInFrame
        (solutionRicciOneUpInFrame (I := I) S gInv (fun a _ => e a))
        (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a _ => e a)) t x a b c d =
      ∑ I0 : Fin 4 → Fin 3,
        (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
          drift (fun i j : Fin 3 => S.ricciAt t x (vec2 (I := I) (f i) (f j)))
            (I0 0) (I0 1) (I0 2) (I0 3) := by
  classical
  let Rf : Fin 3 → Fin 3 → ℝ := fun i j => S.ricciAt t x (vec2 (I := I) (f i) (f j))
  have hrm : ∀ (u v w z : Fin 3),
      S.base.rm04 t x (vec4 (I := I) (f u) (f v) (f w) (f z)) = rm Rf u v w z := by
    intro u v w z
    have h := rm04Comp_ortho_eq_rm (I := I) S t hdim f horth (slots4 u v w z)
    calc
      S.base.rm04 t x (vec4 (I := I) (f u) (f v) (f w) (f z))
          = S.base.rm04 t x (fun p : Fin 4 => f (slots4 u v w z p)) := by
            congr 1
            funext p
            fin_cases p <;> simp [slots4, vec4]
      _ = rm Rf u v w z := by
            simpa [Rf, slots4, Fin.isValue, Fin.reduceEq, reduceIte] using h
  have hRexp : ∀ (i j : Fin 3),
      S.ricciAt t x (vec2 (I := I) (e i) (e j)) =
        ∑ A : Fin 3, ∑ J : Fin 3, P A i * P J j * Rf A J := by
    intro i j
    have hsum := tensor0S_apply_eq_sum (𝕜 := ℝ) (I := I) f (S.ricciAt t x)
      (vec2 (I := I) (e i) (e j))
    rw [hsum]
    rw [sum_fin_two_fun (fun slots : Fin 2 → Fin 3 =>
      component0S (I := I) f (S.ricciAt t x) slots *
        ∏ a : Fin 2, f.coord (slots a) ((vec2 (I := I) (e i) (e j)) a))]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun J _ => ?_
    simp only [component0S]
    have hc : (fun a : Fin 2 => f (if a = 0 then A else J)) =
        vec2 (I := I) (f A) (f J) := by
      funext a
      fin_cases a <;> simp [vec2]
    rw [hc]
    have hc2 : (vec2 (I := I) (e i) (e j)) = fun a : Fin 2 => e (if a = 0 then i else j) := by
      funext a
      fin_cases a <;> simp [vec2]
    rw [hc2]
    rw [Fin.prod_univ_two]
    simp only [Fin.isValue, Fin.reduceEq, reduceIte]
    rw [fixedFrame_coord_eq f e P hP i A]
    rw [fixedFrame_coord_eq f e P hP j J]
    ring
  have hRexp1 : ∀ (i : Fin 3) (E : Fin 3),
      S.ricciAt t x (vec2 (I := I) (e i) (f E)) = ∑ A : Fin 3, P A i * Rf A E := by
    intro i E
    have hsum := tensor0S_apply_eq_sum (𝕜 := ℝ) (I := I) f (S.ricciAt t x)
      (vec2 (I := I) (e i) (f E))
    rw [hsum]
    rw [sum_fin_two_fun (fun slots : Fin 2 → Fin 3 =>
      component0S (I := I) f (S.ricciAt t x) slots *
        ∏ a : Fin 2, f.coord (slots a) ((vec2 (I := I) (e i) (f E)) a))]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_eq_single E]
    · simp only [component0S]
      rw [show (fun a : Fin 2 => f (if a = 0 then A else E)) =
          vec2 (I := I) (f A) (f E) by
        funext a
        fin_cases a <;> simp [vec2]]
      rw [show (vec2 (I := I) (e i) (f E)) = fun a : Fin 2 => if a = 0 then e i else f E by
          funext a
          fin_cases a <;> simp [vec2]]
      rw [Fin.prod_univ_two]
      simp only [Fin.isValue, Fin.reduceEq, reduceIte]
      rw [fixedFrame_coord_eq f e P hP i A]
      have hcoord : f.coord E (f E) = (1 : ℝ) := by
        simp [f.coord_apply]
      rw [hcoord]
      ring
    · intro J _hJ hJE
      simp only [component0S]
      rw [show (fun a : Fin 2 => f (if a = 0 then A else J)) =
          vec2 (I := I) (f A) (f J) by
        funext a
        fin_cases a <;> simp [vec2]]
      rw [show (vec2 (I := I) (e i) (f E)) = fun a : Fin 2 => if a = 0 then e i else f E by
          funext a
          fin_cases a <;> simp [vec2]]
      rw [Fin.prod_univ_two]
      simp only [Fin.isValue, Fin.reduceEq, reduceIte]
      rw [fixedFrame_coord_eq f e P hP i A]
      have hcoord2 : f.coord J (f E) = 0 := by
        simp [f.coord_apply, Ne.symm hJE]
      rw [hcoord2]
      ring
    · intro hE
      exact absurd (Finset.mem_univ E) hE
  have hRm3 : ∀ (E v w z : Fin 3),
      S.base.rm04 t x (vec4 (I := I) (f E) (e v) (e w) (e z)) =
        ∑ B : Fin 3, ∑ C : Fin 3, ∑ D : Fin 3, P B v * P C w * P D z *
          S.base.rm04 t x (vec4 (I := I) (f E) (f B) (f C) (f D)) := by
    intro E v w z
    have hsum := tensor0S_apply_eq_sum (𝕜 := ℝ) (I := I) f (S.base.rm04 t x)
      (vec4 (I := I) (f E) (e v) (e w) (e z))
    rw [hsum]
    rw [sum_fin_four_fun (fun I0 : Fin 4 → Fin 3 =>
      component0S (I := I) f (S.base.rm04 t x) I0 *
        ∏ a : Fin 4, f.coord (I0 a) ((vec4 (I := I) (f E) (e v) (e w) (e z)) a))]
    have hcol : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          component0S (I := I) f (S.base.rm04 t x) (slots4 i j k l) *
            ∏ a : Fin 4, f.coord (slots4 i j k l a) ((vec4 (I := I) (f E) (e v) (e w) (e z)) a)) =
        ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          component0S (I := I) f (S.base.rm04 t x) (slots4 E j k l) *
            ∏ a : Fin 4, f.coord (slots4 E j k l a) ((vec4 (I := I) (f E) (e v) (e w) (e z)) a) := by
      rw [Finset.sum_eq_single E]
      · intro J _hJ hJE
        simp only [Fin.prod_univ_four]
        simp only [slots4, vec4, Fin.isValue, Fin.reduceEq, reduceIte]
        have hcoord2 : f.coord J (f E) = 0 := by
          simp [f.coord_apply, Ne.symm hJE]
        rw [hcoord2]
        simp
      · intro hE
        exact absurd (Finset.mem_univ E) hE
    rw [hcol]
    refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun C _ =>
      Finset.sum_congr rfl fun D _ => ?_
    simp only [component0S]
    rw [show (fun a : Fin 4 => f (slots4 E B C D a)) =
        vec4 (I := I) (f E) (f B) (f C) (f D) by
      funext a
      fin_cases a <;> simp [slots4, vec4]]
    rw [Fin.prod_univ_four]
    simp only [slots4, vec4, Fin.isValue, Fin.reduceEq, reduceIte]
    have hcoord : f.coord E (f E) = (1 : ℝ) := by
      simp [f.coord_apply]
    rw [hcoord]
    rw [fixedFrame_coord_eq f e P hP v B]
    rw [fixedFrame_coord_eq f e P hP w C]
    rw [fixedFrame_coord_eq f e P hP z D]
    ring
  have hpairS : ∀ (u : Fin 3) (G : Fin 4 → Fin 3) (s : Fin 4),
      (∑ p : Fin 3, ∑ q : Fin 3,
          gInv (t : Real) x p q * S.ricciAt t x (vec2 (I := I) (e u) (e q)) *
            S.base.rm04 t x (fun a : Fin 4 => e (if a = s then p else G a))) =
        ∑ A : Fin 3, ∑ J : Fin 4 → Fin 3,
          P A u * Rf A (J s) * S.base.rm04 t x (fun a : Fin 4 => f (J a)) *
            (∏ a : Fin 4, if a = s then 1 else P (J a) (G a)) := by
    intro u G s
    classical
    let Rm_f : (Fin 4 → Fin 3) → ℝ := fun J =>
      S.base.rm04 t x (fun a : Fin 4 => f (J a))
    have hgen : ∀ p : Fin 3,
        S.base.rm04 t x (fun a : Fin 4 => e (if a = s then p else G a)) =
          ∑ J : Fin 4 → Fin 3, Rm_f J * (∏ a : Fin 4, P (J a) (if a = s then p else G a)) := by
      intro p
      simpa [Rm_f] using rm04Comp_expand_gen (I := I) S t e f P hP (fun a : Fin 4 => if a = s then p else G a)
    have hprod : ∀ p : Fin 3, ∀ J : Fin 4 → Fin 3,
        (∏ a : Fin 4, P (J a) (if a = s then p else G a)) =
          P (J s) p * (∏ a : Fin 4, if a = s then 1 else P (J a) (G a)) := by
      intro p J
      fin_cases s <;> simp [Fin.prod_univ_four] <;> ring
    have hcontr : ∀ (J' : Fin 3) (J : Fin 4 → Fin 3),
        (∑ p : Fin 3, ∑ q : Fin 3, gInv (t : Real) x p q * P J' q * P (J s) p) =
          kd (J s) J' := by
      intro J' J
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (fixedFrame_ginvP_eq_kd (I := I) (M := M) S t e f P (fun i j => gInv (t : Real) x i j) hP horth hginv
          (J s) J')
    calc
      (∑ p : Fin 3, ∑ q : Fin 3,
          gInv (t : Real) x p q * S.ricciAt t x (vec2 (I := I) (e u) (e q)) *
            S.base.rm04 t x (fun a : Fin 4 => e (if a = s then p else G a)))
          = ∑ p : Fin 3, ∑ q : Fin 3,
              gInv (t : Real) x p q * (∑ A : Fin 3, ∑ J' : Fin 3, P A u * P J' q * Rf A J') *
                (∑ J : Fin 4 → Fin 3, Rm_f J * (∏ a : Fin 4, P (J a) (if a = s then p else G a))) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            rw [hRexp u q, hgen p]
      _ = ∑ A : Fin 3, ∑ J' : Fin 3, ∑ J : Fin 4 → Fin 3,
            P A u * Rf A J' * Rm_f J *
              (∑ p : Fin 3, ∑ q : Fin 3, gInv (t : Real) x p q * P J' q * P (J s) p) *
                (∏ a : Fin 4, if a = s then 1 else P (J a) (G a)) := by
            conv_lhs =>
              simp only [Finset.mul_sum, Finset.sum_mul]
            rw [show (∑ p : Fin 3, ∑ q : Fin 3, ∑ J : Fin 4 → Fin 3,
                  ∑ A : Fin 3, ∑ J' : Fin 3,
                    gInv (t : Real) x p q * (P A u * P J' q * Rf A J') *
                      (Rm_f J * (∏ a : Fin 4, P (J a) (if a = s then p else G a)))) =
                (∑ p : Fin 3, ∑ q : Fin 3, ∑ J : Fin 4 → Fin 3,
                  ∑ A : Fin 3, ∑ J' : Fin 3,
                    gInv (t : Real) x p q * (P A u * P J' q * Rf A J') *
                      (Rm_f J * (P (J s) p * (∏ a : Fin 4, if a = s then 1 else P (J a) (G a))))) from by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
                Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun A _ =>
                  Finset.sum_congr rfl fun J' _ => ?_
              rw [hprod p J]]
            rw [sum5_reorder (fun p q J A J' =>
              gInv (t : Real) x p q * (P A u * P J' q * Rf A J') * (Rm_f J * (P (J s) p *
                (∏ a : Fin 4, if a = s then 1 else P (J a) (G a)))))]
            refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun J' _ =>
              Finset.sum_congr rfl fun J _ => ?_
            rw [show (∑ p : Fin 3, ∑ q : Fin 3,
                  gInv (t : Real) x p q * (P A u * P J' q * Rf A J') *
                    (Rm_f J * (P (J s) p * (∏ a : Fin 4, if a = s then 1 else P (J a) (G a))))) =
                (∑ p : Fin 3, ∑ q : Fin 3,
                  (gInv (t : Real) x p q * P J' q * P (J s) p) *
                    (P A u * Rf A J' * Rm_f J * (∏ a : Fin 4, if a = s then 1 else P (J a) (G a)))) by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              ring]
            rw [show (∑ p : Fin 3, ∑ q : Fin 3,
                  (gInv (t : Real) x p q * P J' q * P (J s) p) *
                    (P A u * Rf A J' * Rm_f J * (∏ a : Fin 4, if a = s then 1 else P (J a) (G a)))) =
                (∑ p : Fin 3, ∑ q : Fin 3, gInv (t : Real) x p q * P J' q * P (J s) p) *
                  (P A u * Rf A J' * Rm_f J * (∏ a : Fin 4, if a = s then 1 else P (J a) (G a))) by
              simp only [Finset.sum_mul]]
            ring
      _ = ∑ A : Fin 3, ∑ J' : Fin 3, ∑ J : Fin 4 → Fin 3,
            P A u * Rf A J' * Rm_f J * kd (J s) J' *
              (∏ a : Fin 4, if a = s then 1 else P (J a) (G a)) := by
            refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun J' _ =>
              Finset.sum_congr rfl fun J _ => ?_
            rw [hcontr J' J]
      _ = ∑ A : Fin 3, ∑ J : Fin 4 → Fin 3,
            P A u * Rf A (J s) * Rm_f J *
              (∏ a : Fin 4, if a = s then 1 else P (J a) (G a)) := by
            rw [show (∑ A : Fin 3, ∑ J' : Fin 3, ∑ J : Fin 4 → Fin 3,
                  P A u * Rf A J' * Rm_f J * kd (J s) J' *
                    (∏ a : Fin 4, if a = s then 1 else P (J a) (G a))) =
                (∑ A : Fin 3, ∑ J : Fin 4 → Fin 3,
                  ∑ J' : Fin 3, P A u * Rf A J' * Rm_f J * kd (J s) J' *
                    (∏ a : Fin 4, if a = s then 1 else P (J a) (G a))) from by
              conv_lhs =>
                enter [2]; intro A
                rw [Finset.sum_comm]]
            refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun J _ => ?_
            rw [show (∑ J' : Fin 3, P A u * Rf A J' * Rm_f J * kd (J s) J' *
                  (∏ a : Fin 4, if a = s then 1 else P (J a) (G a))) =
                (∑ J' : Fin 3, (P A u * Rf A J' * Rm_f J *
                  (∏ a : Fin 4, if a = s then 1 else P (J a) (G a))) * kd (J s) J') by
              refine Finset.sum_congr rfl fun J' _ => ?_
              ring]
            rw [sum3_kd_collapse (J s) (fun J' : Fin 3 => P A u * Rf A J' * Rm_f J *
              (∏ a : Fin 4, if a = s then 1 else P (J a) (G a)))]
      _ = ∑ A : Fin 3, ∑ J : Fin 4 → Fin 3,
            P A u * Rf A (J s) * S.base.rm04 t x (fun a : Fin 4 => f (J a)) *
              (∏ a : Fin 4, if a = s then 1 else P (J a) (G a)) := by
            simp only [Rm_f]
  calc
    riemann04RicciDriftInFrame
        (solutionRicciOneUpInFrame (I := I) S gInv (fun a _ => e a))
        (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a _ => e a)) t x a b c d
        = (∑ p : Fin 3, ∑ q : Fin 3,
            gInv (t : Real) x p q * S.ricciAt t x (vec2 (I := I) (e a) (e q)) *
              S.base.rm04 t x (vec4 (I := I) (e p) (e b) (e c) (e d))) +
          (∑ p : Fin 3, ∑ q : Fin 3,
            gInv (t : Real) x p q * S.ricciAt t x (vec2 (I := I) (e b) (e q)) *
              S.base.rm04 t x (vec4 (I := I) (e a) (e p) (e c) (e d))) +
          (∑ p : Fin 3, ∑ q : Fin 3,
            gInv (t : Real) x p q * S.ricciAt t x (vec2 (I := I) (e c) (e q)) *
              S.base.rm04 t x (vec4 (I := I) (e a) (e b) (e p) (e d))) +
          (∑ p : Fin 3, ∑ q : Fin 3,
            gInv (t : Real) x p q * S.ricciAt t x (vec2 (I := I) (e d) (e q)) *
              S.base.rm04 t x (vec4 (I := I) (e a) (e b) (e c) (e p))) := by
            simp only [riemann04RicciDriftInFrame, solutionRicciOneUpInFrame, ricciOneUpCompInFrame,
              ricciCompInFrame, solutionRm04CompInFrame, rm04Comp]
            conv_lhs =>
              simp only [Finset.sum_mul]
    _ = (∑ A : Fin 3, ∑ J : Fin 4 → Fin 3,
          P A a * Rf A (J 0) * S.base.rm04 t x (fun a0 : Fin 4 => f (J a0)) *
            (∏ a0 : Fin 4, if a0 = 0 then 1 else P (J a0) (slots4 a b c d a0))) +
        (∑ A : Fin 3, ∑ J : Fin 4 → Fin 3,
          P A b * Rf A (J 1) * S.base.rm04 t x (fun a0 : Fin 4 => f (J a0)) *
            (∏ a0 : Fin 4, if a0 = 1 then 1 else P (J a0) (slots4 a b c d a0))) +
        (∑ A : Fin 3, ∑ J : Fin 4 → Fin 3,
          P A c * Rf A (J 2) * S.base.rm04 t x (fun a0 : Fin 4 => f (J a0)) *
            (∏ a0 : Fin 4, if a0 = 2 then 1 else P (J a0) (slots4 a b c d a0))) +
        (∑ A : Fin 3, ∑ J : Fin 4 → Fin 3,
          P A d * Rf A (J 3) * S.base.rm04 t x (fun a0 : Fin 4 => f (J a0)) *
            (∏ a0 : Fin 4, if a0 = 3 then 1 else P (J a0) (slots4 a b c d a0))) := by
            have hvec0 : ∀ p : Fin 3,
                vec4 (I := I) (e p) (e b) (e c) (e d) =
                  (fun a0 : Fin 4 => e (if a0 = 0 then p else slots4 a b c d a0)) := by
              intro p
              funext a0
              fin_cases a0 <;> simp [slots4, vec4]
            have hvec1 : ∀ p : Fin 3,
                vec4 (I := I) (e a) (e p) (e c) (e d) =
                  (fun a0 : Fin 4 => e (if a0 = 1 then p else slots4 a b c d a0)) := by
              intro p
              funext a0
              fin_cases a0 <;> simp [slots4, vec4]
            have hvec2 : ∀ p : Fin 3,
                vec4 (I := I) (e a) (e b) (e p) (e d) =
                  (fun a0 : Fin 4 => e (if a0 = 2 then p else slots4 a b c d a0)) := by
              intro p
              funext a0
              fin_cases a0 <;> simp [slots4, vec4]
            have hvec3 : ∀ p : Fin 3,
                vec4 (I := I) (e a) (e b) (e c) (e p) =
                  (fun a0 : Fin 4 => e (if a0 = 3 then p else slots4 a b c d a0)) := by
              intro p
              funext a0
              fin_cases a0 <;> simp [slots4, vec4]
            conv_lhs =>
              simp only [hvec0, hvec1, hvec2, hvec3]
            rw [hpairS a (fun a0 => slots4 a b c d a0) 0,
              hpairS b (fun a0 => slots4 a b c d a0) 1,
              hpairS c (fun a0 => slots4 a b c d a0) 2,
              hpairS d (fun a0 => slots4 a b c d a0) 3]
    _ = ∑ I0 : Fin 4 → Fin 3,
          (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
            drift (fun i j : Fin 3 => S.ricciAt t x (vec2 (I := I) (f i) (f j)))
              (I0 0) (I0 1) (I0 2) (I0 3) := by
            have hrmf : ∀ J : Fin 4 → Fin 3,
                S.base.rm04 t x (fun a0 : Fin 4 => f (J a0)) =
                  rm Rf (J 0) (J 1) (J 2) (J 3) := by
              intro J
              calc
                S.base.rm04 t x (fun a0 : Fin 4 => f (J a0))
                    = S.base.rm04 t x (vec4 (I := I) (f (J 0)) (f (J 1)) (f (J 2)) (f (J 3))) := by
                      congr 1
                      funext a0
                      fin_cases a0 <;> simp [vec4]
                _ = rm Rf (J 0) (J 1) (J 2) (J 3) := hrm (J 0) (J 1) (J 2) (J 3)
            have hd0 : (∑ I0 : Fin 4 → Fin 3, ∑ p0 : Fin 3,
                  (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
                    Rf (I0 0) p0 * rm Rf p0 (I0 1) (I0 2) (I0 3)) =
                ∑ A : Fin 3, ∑ J : Fin 4 → Fin 3,
                  P A a * Rf A (J 0) * S.base.rm04 t x (fun a0 : Fin 4 => f (J a0)) *
                    (∏ a0 : Fin 4, if a0 = 0 then 1 else P (J a0) (slots4 a b c d a0)) := by
              calc
                (∑ I0 : Fin 4 → Fin 3, ∑ p0 : Fin 3,
                    (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
                      Rf (I0 0) p0 * rm Rf p0 (I0 1) (I0 2) (I0 3))
                    = ∑ I0 : Fin 4 → Fin 3, ∑ p0 : Fin 3,
                        P (I0 0) a * P (I0 1) b * P (I0 2) c * P (I0 3) d *
                          Rf (I0 0) p0 * rm Rf p0 (I0 1) (I0 2) (I0 3) := by
                      refine Finset.sum_congr rfl fun I0 _ => Finset.sum_congr rfl fun p0 _ => ?_
                      simp only [Fin.prod_univ_four, slots4, Fin.isValue, Fin.reduceEq, reduceIte]
                _ = ∑ J : Fin 4 → Fin 3, ∑ A : Fin 3,
                      P A a * P (J 1) b * P (J 2) c * P (J 3) d *
                        Rf A (J 0) * rm Rf (J 0) (J 1) (J 2) (J 3) := by
                      rw [← sum_relabel_slot (fun J A =>
                        P A a * P (J 1) b * P (J 2) c * P (J 3) d *
                          Rf A (J 0) * rm Rf (J 0) (J 1) (J 2) (J 3)) 0]
                      refine Finset.sum_congr rfl fun I0 _ => Finset.sum_congr rfl fun p0 _ => ?_
                      simp only [Fin.isValue, Fin.reduceEq, reduceIte]
                _ = ∑ A : Fin 3, ∑ J : Fin 4 → Fin 3,
                      P A a * Rf A (J 0) * S.base.rm04 t x (fun a0 : Fin 4 => f (J a0)) *
                        (∏ a0 : Fin 4, if a0 = 0 then 1 else P (J a0) (slots4 a b c d a0)) := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun J _ => ?_
                      rw [hrmf J]
                      simp only [Fin.prod_univ_four, slots4, Fin.isValue, Fin.reduceEq, reduceIte]
                      ring
            have hd1 : (∑ I0 : Fin 4 → Fin 3, ∑ p0 : Fin 3,
                  (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
                    Rf (I0 1) p0 * rm Rf (I0 0) p0 (I0 2) (I0 3)) =
                ∑ A : Fin 3, ∑ J : Fin 4 → Fin 3,
                  P A b * Rf A (J 1) * S.base.rm04 t x (fun a0 : Fin 4 => f (J a0)) *
                    (∏ a0 : Fin 4, if a0 = 1 then 1 else P (J a0) (slots4 a b c d a0)) := by
              calc
                (∑ I0 : Fin 4 → Fin 3, ∑ p0 : Fin 3,
                    (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
                      Rf (I0 1) p0 * rm Rf (I0 0) p0 (I0 2) (I0 3))
                    = ∑ I0 : Fin 4 → Fin 3, ∑ p0 : Fin 3,
                        P (I0 0) a * P (I0 1) b * P (I0 2) c * P (I0 3) d *
                          Rf (I0 1) p0 * rm Rf (I0 0) p0 (I0 2) (I0 3) := by
                      refine Finset.sum_congr rfl fun I0 _ => Finset.sum_congr rfl fun p0 _ => ?_
                      simp only [Fin.prod_univ_four, slots4, Fin.isValue, Fin.reduceEq, reduceIte]
                _ = ∑ J : Fin 4 → Fin 3, ∑ A : Fin 3,
                      P A b * P (J 0) a * P (J 2) c * P (J 3) d *
                        Rf A (J 1) * rm Rf (J 0) (J 1) (J 2) (J 3) := by
                      rw [← sum_relabel_slot (fun J A =>
                        P A b * P (J 0) a * P (J 2) c * P (J 3) d *
                          Rf A (J 1) * rm Rf (J 0) (J 1) (J 2) (J 3)) 1]
                      refine Finset.sum_congr rfl fun I0 _ => Finset.sum_congr rfl fun p0 _ => ?_
                      simp only [Fin.isValue, Fin.reduceEq, reduceIte]
                      ring
                _ = ∑ A : Fin 3, ∑ J : Fin 4 → Fin 3,
                      P A b * Rf A (J 1) * S.base.rm04 t x (fun a0 : Fin 4 => f (J a0)) *
                        (∏ a0 : Fin 4, if a0 = 1 then 1 else P (J a0) (slots4 a b c d a0)) := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun J _ => ?_
                      rw [hrmf J]
                      simp only [Fin.prod_univ_four, slots4, Fin.isValue, Fin.reduceEq, reduceIte]
                      ring
            have hd2 : (∑ I0 : Fin 4 → Fin 3, ∑ p0 : Fin 3,
                  (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
                    Rf (I0 2) p0 * rm Rf (I0 0) (I0 1) p0 (I0 3)) =
                ∑ A : Fin 3, ∑ J : Fin 4 → Fin 3,
                  P A c * Rf A (J 2) * S.base.rm04 t x (fun a0 : Fin 4 => f (J a0)) *
                    (∏ a0 : Fin 4, if a0 = 2 then 1 else P (J a0) (slots4 a b c d a0)) := by
              calc
                (∑ I0 : Fin 4 → Fin 3, ∑ p0 : Fin 3,
                    (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
                      Rf (I0 2) p0 * rm Rf (I0 0) (I0 1) p0 (I0 3))
                    = ∑ I0 : Fin 4 → Fin 3, ∑ p0 : Fin 3,
                        P (I0 0) a * P (I0 1) b * P (I0 2) c * P (I0 3) d *
                          Rf (I0 2) p0 * rm Rf (I0 0) (I0 1) p0 (I0 3) := by
                      refine Finset.sum_congr rfl fun I0 _ => Finset.sum_congr rfl fun p0 _ => ?_
                      simp only [Fin.prod_univ_four, slots4, Fin.isValue, Fin.reduceEq, reduceIte]
                _ = ∑ J : Fin 4 → Fin 3, ∑ A : Fin 3,
                      P A c * P (J 0) a * P (J 1) b * P (J 3) d *
                        Rf A (J 2) * rm Rf (J 0) (J 1) (J 2) (J 3) := by
                      rw [← sum_relabel_slot (fun J A =>
                        P A c * P (J 0) a * P (J 1) b * P (J 3) d *
                          Rf A (J 2) * rm Rf (J 0) (J 1) (J 2) (J 3)) 2]
                      refine Finset.sum_congr rfl fun I0 _ => Finset.sum_congr rfl fun p0 _ => ?_
                      simp only [Fin.isValue, Fin.reduceEq, reduceIte]
                      ring
                _ = ∑ A : Fin 3, ∑ J : Fin 4 → Fin 3,
                      P A c * Rf A (J 2) * S.base.rm04 t x (fun a0 : Fin 4 => f (J a0)) *
                        (∏ a0 : Fin 4, if a0 = 2 then 1 else P (J a0) (slots4 a b c d a0)) := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun J _ => ?_
                      rw [hrmf J]
                      simp only [Fin.prod_univ_four, slots4, Fin.isValue, Fin.reduceEq, reduceIte]
                      ring
            have hd3 : (∑ I0 : Fin 4 → Fin 3, ∑ p0 : Fin 3,
                  (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
                    Rf (I0 3) p0 * rm Rf (I0 0) (I0 1) (I0 2) p0) =
                ∑ A : Fin 3, ∑ J : Fin 4 → Fin 3,
                  P A d * Rf A (J 3) * S.base.rm04 t x (fun a0 : Fin 4 => f (J a0)) *
                    (∏ a0 : Fin 4, if a0 = 3 then 1 else P (J a0) (slots4 a b c d a0)) := by
              calc
                (∑ I0 : Fin 4 → Fin 3, ∑ p0 : Fin 3,
                    (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
                      Rf (I0 3) p0 * rm Rf (I0 0) (I0 1) (I0 2) p0)
                    = ∑ I0 : Fin 4 → Fin 3, ∑ p0 : Fin 3,
                        P (I0 0) a * P (I0 1) b * P (I0 2) c * P (I0 3) d *
                          Rf (I0 3) p0 * rm Rf (I0 0) (I0 1) (I0 2) p0 := by
                      refine Finset.sum_congr rfl fun I0 _ => Finset.sum_congr rfl fun p0 _ => ?_
                      simp only [Fin.prod_univ_four, slots4, Fin.isValue, Fin.reduceEq, reduceIte]
                _ = ∑ J : Fin 4 → Fin 3, ∑ A : Fin 3,
                      P A d * P (J 0) a * P (J 1) b * P (J 2) c *
                        Rf A (J 3) * rm Rf (J 0) (J 1) (J 2) (J 3) := by
                      rw [← sum_relabel_slot (fun J A =>
                        P A d * P (J 0) a * P (J 1) b * P (J 2) c *
                          Rf A (J 3) * rm Rf (J 0) (J 1) (J 2) (J 3)) 3]
                      refine Finset.sum_congr rfl fun I0 _ => Finset.sum_congr rfl fun p0 _ => ?_
                      simp only [Fin.isValue, Fin.reduceEq, reduceIte]
                      ring
                _ = ∑ A : Fin 3, ∑ J : Fin 4 → Fin 3,
                      P A d * Rf A (J 3) * S.base.rm04 t x (fun a0 : Fin 4 => f (J a0)) *
                        (∏ a0 : Fin 4, if a0 = 3 then 1 else P (J a0) (slots4 a b c d a0)) := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun J _ => ?_
                      rw [hrmf J]
                      simp only [Fin.prod_univ_four, slots4, Fin.isValue, Fin.reduceEq, reduceIte]
                      ring
            conv_rhs =>
              simp only [drift]
              simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, Finset.sum_add_distrib]
              simp only [← mul_assoc]
            rw [hd0, hd1, hd2, hd3]

end FixedFrame

open DifferentialGeometry.Dim3Reaction

private lemma sum_lin_comb (w A B1 B2 B3 B4 D : (Fin 4 → Fin 3) → ℝ) :
    (∑ J : Fin 4 → Fin 3, w J * A J)
        - 2 * ((∑ J : Fin 4 → Fin 3, w J * B1 J) - (∑ J : Fin 4 → Fin 3, w J * B2 J)
            + (∑ J : Fin 4 → Fin 3, w J * B3 J) - (∑ J : Fin 4 → Fin 3, w J * B4 J))
        - (∑ J : Fin 4 → Fin 3, w J * D J)
      = (∑ J : Fin 4 → Fin 3,
          w J * (A J + (-2 * (B1 J - B2 J + B3 J - B4 J) - D J))) := by
  rw [show (∑ J : Fin 4 → Fin 3,
        w J * (A J + (-2 * (B1 J - B2 J + B3 J - B4 J) - D J))) =
      (∑ J : Fin 4 → Fin 3,
        (w J * A J + w J * (-2 * (B1 J - B2 J + B3 J - B4 J)) - w J * D J)) by
    refine Finset.sum_congr rfl fun J _ => ?_
    ring]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [show (∑ J : Fin 4 → Fin 3, w J * (-2 * (B1 J - B2 J + B3 J - B4 J))) =
      (∑ J : Fin 4 → Fin 3, -2 * (w J * (B1 J - B2 J + B3 J - B4 J))) by
    refine Finset.sum_congr rfl fun J _ => ?_
    ring]
  rw [← Finset.mul_sum]
  rw [show (∑ J : Fin 4 → Fin 3, w J * (B1 J - B2 J + B3 J - B4 J)) =
      (∑ J : Fin 4 → Fin 3, w J * B1 J) - (∑ J : Fin 4 → Fin 3, w J * B2 J)
        + (∑ J : Fin 4 → Fin 3, w J * B3 J) - (∑ J : Fin 4 → Fin 3, w J * B4 J) by
    rw [show (∑ J : Fin 4 → Fin 3,
          w J * (B1 J - B2 J + B3 J - B4 J)) =
        (∑ J : Fin 4 → Fin 3,
          (w J * B1 J - w J * B2 J + w J * B3 J - w J * B4 J)) by
      refine Finset.sum_congr rfl fun J _ => ?_
      ring]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem solutionRm04CompInFrame_fixed_frame_evolution
    (T : ℝ) (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x)) :
    Riemann04BTensorWithRicciDriftEvolutionInFrameOn
      (D := RealTimeInterval.closed 0 T hT.le)
      (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
      (fun t x a b c d =>
        metricTraceFirstTwo0SAt (I := I) (S.base.metric t) (nablaKRm04Field (I := I) S t 2 x)
          (vec4 (I := I) (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d)))
      (uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
        (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)))
      (solutionRicciOneUpInFrame (I := I) S (solutionInverseMetricComponents S basisAt)
        (fun a x => basisAt x a)) := by
  classical
  intro t x a b c d
  let D : RealTimeInterval := RealTimeInterval.closed 0 T hT.le
  rcases exists_orthonormalBasisAt (I := I) (S.base.metric (t : ℝ)) x (hdim x) with ⟨f, hf⟩
  let e : Fin 3 → TangentSpace I x := fun i => basisAt x i
  let P : Fin 3 → Fin 3 → ℝ := fun j i => f.repr (e i) j
  have hP : ∀ i j : Fin 3, P j i = f.repr (e i) j := by
    intro i j
    rfl
  have horth : ∀ i j : Fin 3, (S.base.metric (t : ℝ)).inner x (f i) (f j) = kd i j := by
    intro i j
    simpa [kd, delta3] using hf i j
  let gInvAt : Fin 3 → Fin 3 → ℝ := fun i j =>
    solutionInverseMetricComponents S basisAt (t : ℝ) x i j
  have hginv : ∀ i j : Fin 3,
      (∑ k : Fin 3, gInvAt i k * (S.base.metric (t : ℝ)).inner x (e k) (e j)) = kd i j := by
    intro i j
    have h := solutionInverseMetricComponents_mul_metric (I := I) (M := M) S basisAt (t : ℝ) x i j
    simpa [gInvAt, e, metricCompInFrame, kd] using h
  have hbase : ∀ I0 : Fin 4 → Fin 3,
      HasDerivWithinAt
        (fun r : ℝ => S.base.rm04 r x (fun p : Fin 4 => f (I0 p)))
        (tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) f (identityInvMetric (Idx := Fin 3))
              (nablaKRm04Field (I := I) S (t : ℝ) 2 x))
            (fun i => f i) I0 +
          (-2 * (Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                  (I0 0) (I0 1) (I0 2) (I0 3) -
                Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                  (I0 0) (I0 1) (I0 3) (I0 2) +
                Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                  (I0 0) (I0 2) (I0 1) (I0 3) -
                Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                  (I0 0) (I0 3) (I0 1) (I0 2)) -
            drift (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
              (I0 0) (I0 1) (I0 2) (I0 3)))
        (RealTimeInterval.closed 0 T hT.le).carrier (t : ℝ) := by
    intro I0
    have h := riemann_component_evolution_in_orthonormal_frame_of_solution
      (I := I) (M := M) S hS t hdim x f horth I0
    simpa [kd] using h
  have hfun : (fun r : ℝ => S.base.rm04 r x (vec4 (I := I) (e a) (e b) (e c) (e d))) =
      fun r : ℝ => ∑ J : Fin 4 → Fin 3,
        (∏ p : Fin 4, P (J p) (slots4 a b c d p)) * S.base.rm04 r x (fun p : Fin 4 => f (J p)) := by
    funext r
    have hgen := rm04Comp_expand_gen (I := I) S r e f P hP (slots4 a b c d)
    calc
      S.base.rm04 r x (vec4 (I := I) (e a) (e b) (e c) (e d))
          = S.base.rm04 r x (fun p : Fin 4 => e (slots4 a b c d p)) := by
            congr 1
            funext p
            fin_cases p <;> simp [slots4, vec4]
      _ = ∑ J : Fin 4 → Fin 3,
            (∏ p : Fin 4, P (J p) (slots4 a b c d p)) * S.base.rm04 r x (fun p : Fin 4 => f (J p)) := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using hgen
  have hmain : HasDerivWithinAt
      (fun r : ℝ => ∑ J : Fin 4 → Fin 3,
        (∏ p : Fin 4, P (J p) (slots4 a b c d p)) * S.base.rm04 r x (fun p : Fin 4 => f (J p)))
      (∑ J : Fin 4 → Fin 3, (∏ p : Fin 4, P (J p) (slots4 a b c d p)) *
        (tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) f (identityInvMetric (Idx := Fin 3))
              (nablaKRm04Field (I := I) S (t : ℝ) 2 x))
            (fun i => f i) J +
          (-2 * (Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                  (J 0) (J 1) (J 2) (J 3) -
                Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                  (J 0) (J 1) (J 3) (J 2) +
                Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                  (J 0) (J 2) (J 1) (J 3) -
                Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                  (J 0) (J 3) (J 1) (J 2)) -
            drift (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
              (J 0) (J 1) (J 2) (J 3))))
      (RealTimeInterval.closed 0 T hT.le).carrier (t : ℝ) := by
    refine HasDerivWithinAt.fun_sum ?_
    intro J _hJ
    exact (hbase J).const_mul (∏ p : Fin 4, P (J p) (slots4 a b c d p))
  have hfin : HasDerivWithinAt
      (fun r : ℝ => solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)
        r x a b c d)
      (metricTraceFirstTwo0SAt (I := I) (S.base.metric (t : ℝ)) (nablaKRm04Field (I := I) S (t : ℝ) 2 x)
          (vec4 (I := I) (e a) (e b) (e c) (e d)) -
        2 * (uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
              (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
              (t : ℝ) x a b c d -
            uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
              (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
              (t : ℝ) x a b d c +
            uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
              (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
              (t : ℝ) x a c b d -
            uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
              (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
              (t : ℝ) x a d b c) -
        riemann04RicciDriftInFrame
          (solutionRicciOneUpInFrame (I := I) S (solutionInverseMetricComponents S basisAt)
            (fun a x => basisAt x a))
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
          (t : ℝ) x a b c d)
      (RealTimeInterval.closed 0 T hT.le).carrier (t : ℝ) := by
    have hT1 := roughLapRm04_fixedFrame_pullback (I := I) (M := M) S (t : ℝ) e f P hP horth a b c d
    have hT2 := uhlenbeckBTensorInFrame_fixedFrame_pullback (I := I) (M := M) S (t : ℝ) (hdim x) e f P
      (solutionInverseMetricComponents S basisAt) hP horth hginv a b c d
    have hT3 := riemann04RicciDriftInFrame_fixedFrame_pullback (I := I) (M := M) S (t : ℝ) (hdim x) e f P
      (solutionInverseMetricComponents S basisAt) hP horth hginv a b c d
    let σ23 : Equiv.Perm (Fin 4) := {
      toFun := fun p => if p = 2 then 3 else if p = 3 then 2 else p
      invFun := fun p => if p = 2 then 3 else if p = 3 then 2 else p
      left_inv := by intro p; fin_cases p <;> simp
      right_inv := by intro p; fin_cases p <;> simp
    }
    have hσ23_0 : σ23 0 = 0 := by decide
    have hσ23_1 : σ23 1 = 1 := by decide
    have hσ23_2 : σ23 2 = 3 := by decide
    have hσ23_3 : σ23 3 = 2 := by decide
    have hB0 : uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)) (t : ℝ) x a b c d =
        ∑ I0 : Fin 4 → Fin 3,
          (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
            Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
              (I0 0) (I0 1) (I0 2) (I0 3) := by
      have hA : uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
            (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)) (t : ℝ) x a b c d =
          uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
            (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a _ => e a)) (t : ℝ) x a b c d := by
        simp [uhlenbeckBTensorInFrame, solutionRm04CompInFrame, rm04Comp, e]
      exact hA.trans hT2
    have hdrift : riemann04RicciDriftInFrame
          (solutionRicciOneUpInFrame (I := I) S (solutionInverseMetricComponents S basisAt)
            (fun a x => basisAt x a))
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
          (t : ℝ) x a b c d =
        ∑ I0 : Fin 4 → Fin 3,
          (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
            drift (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
              (I0 0) (I0 1) (I0 2) (I0 3) := by
      have hA : riemann04RicciDriftInFrame
            (solutionRicciOneUpInFrame (I := I) S (solutionInverseMetricComponents S basisAt)
              (fun a x => basisAt x a))
            (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
            (t : ℝ) x a b c d =
          riemann04RicciDriftInFrame
            (solutionRicciOneUpInFrame (I := I) S (solutionInverseMetricComponents S basisAt)
              (fun a _ => e a))
            (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a _ => e a))
            (t : ℝ) x a b c d := by
        unfold riemann04RicciDriftInFrame
        congr 1
      exact hA.trans hT3
    have hlap : metricTraceFirstTwo0SAt (I := I) (S.base.metric (t : ℝ)) (nablaKRm04Field (I := I) S (t : ℝ) 2 x)
          (vec4 (I := I) (e a) (e b) (e c) (e d)) =
        ∑ I0 : Fin 4 → Fin 3,
          (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
            tensor0SComponent (metricTrace0S2TensorInBasis (I := I) f (identityInvMetric (Idx := Fin 3))
              (nablaKRm04Field (I := I) S (t : ℝ) 2 x)) (fun i => f i) I0 := by
      exact hT1.trans rfl
    have hT2b := uhlenbeckBTensorInFrame_fixedFrame_pullback (I := I) (M := M) S (t : ℝ) (hdim x) e f P
      (solutionInverseMetricComponents S basisAt) hP horth hginv a b d c
    have hA1 : uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)) (t : ℝ) x a b d c =
        uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a _ => e a)) (t : ℝ) x a b d c := by
      simp [uhlenbeckBTensorInFrame, solutionRm04CompInFrame, rm04Comp, e]
    have hB1 : uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)) (t : ℝ) x a b d c =
        ∑ J : Fin 4 → Fin 3,
          (∏ p : Fin 4, P (J p) (slots4 a b c d p)) *
            Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
              (J 0) (J 1) (J 3) (J 2) := by
      calc
        uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
            (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)) (t : ℝ) x a b d c
            = uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
              (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a _ => e a)) (t : ℝ) x a b d c := hA1
        _ = ∑ I0 : Fin 4 → Fin 3,
                (∏ p : Fin 4, P (I0 p) (slots4 a b d c p)) *
                  Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (I0 0) (I0 1) (I0 2) (I0 3) := hT2b
        _ = ∑ J : Fin 4 → Fin 3,
                (∏ p : Fin 4, P (J (σ23 p)) (slots4 a b d c p)) *
                  Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (J (σ23 0)) (J (σ23 1)) (J (σ23 2)) (J (σ23 3)) := by
              rw [← sum_comp_perm σ23 (fun J =>
                (∏ p : Fin 4, P (J p) (slots4 a b d c p)) *
                  Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (J 0) (J 1) (J 2) (J 3))]
        _ = ∑ J : Fin 4 → Fin 3,
                (∏ p : Fin 4, P (J p) (slots4 a b c d p)) *
                  Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (J 0) (J 1) (J 3) (J 2) := by
              refine Finset.sum_congr rfl fun J _ => ?_
              simp only [Fin.prod_univ_four, slots4, Fin.isValue, Fin.reduceEq, reduceIte]
              rw [hσ23_0, hσ23_1, hσ23_2, hσ23_3]
              ring
    let σ12 : Equiv.Perm (Fin 4) := {
      toFun := fun p => if p = 1 then 2 else if p = 2 then 1 else p
      invFun := fun p => if p = 1 then 2 else if p = 2 then 1 else p
      left_inv := by intro p; fin_cases p <;> simp
      right_inv := by intro p; fin_cases p <;> simp
    }
    have hσ12_0 : σ12 0 = 0 := by decide
    have hσ12_1 : σ12 1 = 2 := by decide
    have hσ12_2 : σ12 2 = 1 := by decide
    have hσ12_3 : σ12 3 = 3 := by decide
    let σ13 : Equiv.Perm (Fin 4) := {
      toFun := fun p => if p = 1 then 3 else if p = 2 then 1 else if p = 3 then 2 else p
      invFun := fun p => if p = 2 then 3 else if p = 3 then 1 else if p = 1 then 2 else p
      left_inv := by intro p; fin_cases p <;> simp
      right_inv := by intro p; fin_cases p <;> simp
    }
    have hσ13_0 : σ13 0 = 0 := by decide
    have hσ13_1 : σ13 1 = 3 := by decide
    have hσ13_2 : σ13 2 = 1 := by decide
    have hσ13_3 : σ13 3 = 2 := by decide
    have hT2c := uhlenbeckBTensorInFrame_fixedFrame_pullback (I := I) (M := M) S (t : ℝ) (hdim x) e f P
      (solutionInverseMetricComponents S basisAt) hP horth hginv a c b d
    have hA2 : uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)) (t : ℝ) x a c b d =
        uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a _ => e a)) (t : ℝ) x a c b d := by
      simp [uhlenbeckBTensorInFrame, solutionRm04CompInFrame, rm04Comp, e]
    have hB2 : uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)) (t : ℝ) x a c b d =
        ∑ J : Fin 4 → Fin 3,
          (∏ p : Fin 4, P (J p) (slots4 a b c d p)) *
            Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
              (J 0) (J 2) (J 1) (J 3) := by
      calc
        uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
            (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)) (t : ℝ) x a c b d
            = uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
              (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a _ => e a)) (t : ℝ) x a c b d := hA2
        _ = ∑ I0 : Fin 4 → Fin 3,
                (∏ p : Fin 4, P (I0 p) (slots4 a c b d p)) *
                  Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (I0 0) (I0 1) (I0 2) (I0 3) := hT2c
        _ = ∑ J : Fin 4 → Fin 3,
                (∏ p : Fin 4, P (J (σ12 p)) (slots4 a c b d p)) *
                  Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (J (σ12 0)) (J (σ12 1)) (J (σ12 2)) (J (σ12 3)) := by
              rw [← sum_comp_perm σ12 (fun J =>
                (∏ p : Fin 4, P (J p) (slots4 a c b d p)) *
                  Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (J 0) (J 1) (J 2) (J 3))]
        _ = ∑ J : Fin 4 → Fin 3,
                (∏ p : Fin 4, P (J p) (slots4 a b c d p)) *
                  Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (J 0) (J 2) (J 1) (J 3) := by
              refine Finset.sum_congr rfl fun J _ => ?_
              simp only [Fin.prod_univ_four, slots4, Fin.isValue, Fin.reduceEq, reduceIte]
              rw [hσ12_0, hσ12_1, hσ12_2, hσ12_3]
              ring
    have hT2d := uhlenbeckBTensorInFrame_fixedFrame_pullback (I := I) (M := M) S (t : ℝ) (hdim x) e f P
      (solutionInverseMetricComponents S basisAt) hP horth hginv a d b c
    have hA3 : uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)) (t : ℝ) x a d b c =
        uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a _ => e a)) (t : ℝ) x a d b c := by
      simp [uhlenbeckBTensorInFrame, solutionRm04CompInFrame, rm04Comp, e]
    have hB3 : uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)) (t : ℝ) x a d b c =
        ∑ J : Fin 4 → Fin 3,
          (∏ p : Fin 4, P (J p) (slots4 a b c d p)) *
            Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
              (J 0) (J 3) (J 1) (J 2) := by
      calc
        uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
            (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)) (t : ℝ) x a d b c
            = uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
              (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a _ => e a)) (t : ℝ) x a d b c := hA3
        _ = ∑ I0 : Fin 4 → Fin 3,
                (∏ p : Fin 4, P (I0 p) (slots4 a d b c p)) *
                  Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (I0 0) (I0 1) (I0 2) (I0 3) := hT2d
        _ = ∑ J : Fin 4 → Fin 3,
                (∏ p : Fin 4, P (J (σ13 p)) (slots4 a d b c p)) *
                  Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (J (σ13 0)) (J (σ13 1)) (J (σ13 2)) (J (σ13 3)) := by
              rw [← sum_comp_perm σ13 (fun J =>
                (∏ p : Fin 4, P (J p) (slots4 a d b c p)) *
                  Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (J 0) (J 1) (J 2) (J 3))]
        _ = ∑ J : Fin 4 → Fin 3,
                (∏ p : Fin 4, P (J p) (slots4 a b c d p)) *
                  Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (J 0) (J 3) (J 1) (J 2) := by
              refine Finset.sum_congr rfl fun J _ => ?_
              simp only [Fin.prod_univ_four, slots4, Fin.isValue, Fin.reduceEq, reduceIte]
              rw [hσ13_0, hσ13_1, hσ13_2, hσ13_3]
              ring
    have hRHS : metricTraceFirstTwo0SAt (I := I) (S.base.metric (t : ℝ)) (nablaKRm04Field (I := I) S (t : ℝ) 2 x)
          (vec4 (I := I) (e a) (e b) (e c) (e d)) -
        2 * (uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
              (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
              (t : ℝ) x a b c d -
            uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
              (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
              (t : ℝ) x a b d c +
            uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
              (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
              (t : ℝ) x a c b d -
            uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
              (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
              (t : ℝ) x a d b c) -
        riemann04RicciDriftInFrame
          (solutionRicciOneUpInFrame (I := I) S (solutionInverseMetricComponents S basisAt)
            (fun a x => basisAt x a))
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
          (t : ℝ) x a b c d
        = (∑ I0 : Fin 4 → Fin 3,
            (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
              tensor0SComponent (metricTrace0S2TensorInBasis (I := I) f (identityInvMetric (Idx := Fin 3))
                (nablaKRm04Field (I := I) S (t : ℝ) 2 x)) (fun i => f i) I0)
          - 2 * ((∑ I0 : Fin 4 → Fin 3,
                (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
                  Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (I0 0) (I0 1) (I0 2) (I0 3))
              - (∑ I0 : Fin 4 → Fin 3,
                (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
                  Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (I0 0) (I0 1) (I0 3) (I0 2))
              + (∑ I0 : Fin 4 → Fin 3,
                (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
                  Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (I0 0) (I0 2) (I0 1) (I0 3))
              - (∑ I0 : Fin 4 → Fin 3,
                (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
                  Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (I0 0) (I0 3) (I0 1) (I0 2)))
          - (∑ I0 : Fin 4 → Fin 3,
              (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
                drift (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                  (I0 0) (I0 1) (I0 2) (I0 3)) := by
      rw [hlap, hB0, hB1, hB2, hB3, hdrift]
    have hEq : metricTraceFirstTwo0SAt (I := I) (S.base.metric (t : ℝ)) (nablaKRm04Field (I := I) S (t : ℝ) 2 x)
          (vec4 (I := I) (e a) (e b) (e c) (e d)) -
        2 * (uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
              (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
              (t : ℝ) x a b c d -
            uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
              (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
              (t : ℝ) x a b d c +
            uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
              (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
              (t : ℝ) x a c b d -
            uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
              (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
              (t : ℝ) x a d b c) -
        riemann04RicciDriftInFrame
          (solutionRicciOneUpInFrame (I := I) S (solutionInverseMetricComponents S basisAt)
            (fun a x => basisAt x a))
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
          (t : ℝ) x a b c d
        = ∑ I0 : Fin 4 → Fin 3, (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
            (tensor0SComponent (I := I)
                (metricTrace0S2TensorInBasis (I := I) f (identityInvMetric (Idx := Fin 3))
                  (nablaKRm04Field (I := I) S (t : ℝ) 2 x))
                (fun i => f i) I0 +
              (-2 * (Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                      (I0 0) (I0 1) (I0 2) (I0 3) -
                    Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                      (I0 0) (I0 1) (I0 3) (I0 2) +
                    Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                      (I0 0) (I0 2) (I0 1) (I0 3) -
                    Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                      (I0 0) (I0 3) (I0 1) (I0 2)) -
                drift (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                  (I0 0) (I0 1) (I0 2) (I0 3))) := by
      rw [hRHS]
      rw [sum_lin_comb (fun I0 : Fin 4 → Fin 3 => ∏ p : Fin 4, P (I0 p) (slots4 a b c d p))
          (fun I0 => tensor0SComponent (metricTrace0S2TensorInBasis (I := I) f (identityInvMetric (Idx := Fin 3))
            (nablaKRm04Field (I := I) S (t : ℝ) 2 x)) (fun i => f i) I0)
          (fun I0 => Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j))) (I0 0) (I0 1) (I0 2) (I0 3))
          (fun I0 => Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j))) (I0 0) (I0 1) (I0 3) (I0 2))
          (fun I0 => Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j))) (I0 0) (I0 2) (I0 1) (I0 3))
          (fun I0 => Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j))) (I0 0) (I0 3) (I0 1) (I0 2))
          (fun I0 => drift (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j))) (I0 0) (I0 1) (I0 2) (I0 3))]
    have hdev : HasDerivWithinAt
        (fun r : ℝ => S.base.rm04 r x (vec4 (I := I) (e a) (e b) (e c) (e d)))
        (∑ I0 : Fin 4 → Fin 3, (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
          (tensor0SComponent (I := I)
              (metricTrace0S2TensorInBasis (I := I) f (identityInvMetric (Idx := Fin 3))
                (nablaKRm04Field (I := I) S (t : ℝ) 2 x))
              (fun i => f i) I0 +
            (-2 * (Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (I0 0) (I0 1) (I0 2) (I0 3) -
                  Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (I0 0) (I0 1) (I0 3) (I0 2) +
                  Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (I0 0) (I0 2) (I0 1) (I0 3) -
                  Bt (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                    (I0 0) (I0 3) (I0 1) (I0 2)) -
              drift (fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j)))
                (I0 0) (I0 1) (I0 2) (I0 3)))) D.carrier (t : ℝ) := by
      rw [hfun]
      exact hmain
    simpa [hEq, e, solutionRm04CompInFrame, rm04Comp] using hdev
  exact hfin

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/FixedFrameEvolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/TensorInnerLaplacian.lean ======
section


set_option autoImplicit false

namespace DifferentialGeometry.PDE.RicciFlow

noncomputable section

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem laplacianAt_inner0S_eq_inner_roughLap_flowG_of_flat
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {s : ℕ} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {t : Real} {x : M}
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaA : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaB : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (hA : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s (S.base.connection t) A nablaA)
    (h2A : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) (S.base.connection t) nablaA nabla2A)
    (hB : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s (S.base.connection t) B nablaB)
    (h2B : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) (S.base.connection t) nablaB nabla2B)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (S.base.metric t) x basis gInv)
    (hBflat1 : nablaB x = 0)
    (hBflat2 : metricTrace0S2TensorInBasis (I := I) basis gInv (nabla2B x) = 0) :
    laplacianAt (I := I) (flowG (I := I) S) t
        (fun y : M => inner0S (I := I) (S.base.metric t) y s (A y) (B y)) x =
      inner0S (I := I) (S.base.metric t) x s
        (metricTrace0S2TensorInBasis (I := I) basis gInv (nabla2A x)) (B x) := by
  classical
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      ((flowG (I := I) S).connection t) (∞ : WithTop ℕ∞) := by
    simpa [flowG, SolutionFamily.connection] using
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
        (I := I) (S.base.metric t))
  simpa [flowG] using
    laplacianAt_inner0S_eq_inner_roughLap_of_flat (I := I)
      (G := flowG (I := I) S) (t := t) (x := x)
      A nablaA nabla2A B nablaB nabla2B
      (by simpa [flowG] using hA) (by simpa [flowG] using h2A)
      (by simpa [flowG] using hB) (by simpa [flowG] using h2B)
      hcov basis gInv (by simpa [flowG] using hinv)
      hBflat1 (by simpa [flowG] using hBflat2)

end

end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/TensorInnerLaplacian.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/Pinching.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Operator
open Bundle Tensor0SBundle
open Set
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
private theorem scalar_eq_neg_two_mul_sum_sectional
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t : Real} {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) (S.base.metric t) x basis) :
    metricTracePair0SAt (I := I) (S.base.metric t) (S.ricci t x) =
      2 * ∑ i : Fin 3,
        tensor04StandardAt (I := I) (M := M) (S.base.rm04 t x)
          (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
          (basis (bivectorIndex3 i).2) (basis (bivectorIndex3 i).1) := by
  have htrace := traceData_metricTrace (I := I) (M := M) S horth
  have hscalar := htrace.scalar_trace
  have hscalar' : metricTracePair0SAt (I := I) (S.base.metric t) (S.ricci t x) =
      -standardScalar3 (standardRmCompAt (I := I) basis (S.base.rm04 t x)) := by
    linarith
  rw [hscalar']
  have hcurv := htrace.curvature_symmetries
  have h01 : (S.base.rm04 t x) (fun a : Fin 4 => basis (slots4 0 1 0 1 a)) =
      -tensor04StandardAt (I := I) (M := M) (S.base.rm04 t x)
        (basis 0) (basis 1) (basis 1) (basis 0) := by
    have h' : -(S.base.rm04 t x) (vec4 (basis 0) (basis 1) (basis 0) (basis 1)) =
        (S.base.rm04 t x) (vec4 (basis 0) (basis 1) (basis 1) (basis 0)) := by
      simpa using (hcurv.anti_last 0 1 0 1).symm
    rw [show (fun a : Fin 4 => basis (slots4 0 1 0 1 a)) =
      vec4 (basis 0) (basis 1) (basis 0) (basis 1) by
        funext a
        fin_cases a <;> simp [slots4, vec4]]
    simpa only [tensor04StandardAt, neg_neg] using congrArg Neg.neg h'
  have h02 : (S.base.rm04 t x) (fun a : Fin 4 => basis (slots4 0 2 0 2 a)) =
      -tensor04StandardAt (I := I) (M := M) (S.base.rm04 t x)
        (basis 0) (basis 2) (basis 2) (basis 0) := by
    have h' : -(S.base.rm04 t x) (vec4 (basis 0) (basis 2) (basis 0) (basis 2)) =
        (S.base.rm04 t x) (vec4 (basis 0) (basis 2) (basis 2) (basis 0)) := by
      simpa using (hcurv.anti_last 0 2 0 2).symm
    rw [show (fun a : Fin 4 => basis (slots4 0 2 0 2 a)) =
      vec4 (basis 0) (basis 2) (basis 0) (basis 2) by
        funext a
        fin_cases a <;> simp [slots4, vec4]]
    simpa only [tensor04StandardAt, neg_neg] using congrArg Neg.neg h'
  have h12 : (S.base.rm04 t x) (fun a : Fin 4 => basis (slots4 1 2 1 2 a)) =
      -tensor04StandardAt (I := I) (M := M) (S.base.rm04 t x)
        (basis 1) (basis 2) (basis 2) (basis 1) := by
    have h' : -(S.base.rm04 t x) (vec4 (basis 1) (basis 2) (basis 1) (basis 2)) =
        (S.base.rm04 t x) (vec4 (basis 1) (basis 2) (basis 2) (basis 1)) := by
      simpa using (hcurv.anti_last 1 2 1 2).symm
    rw [show (fun a : Fin 4 => basis (slots4 1 2 1 2 a)) =
      vec4 (basis 1) (basis 2) (basis 1) (basis 2) by
        funext a
        fin_cases a <;> simp [slots4, vec4]]
    simpa only [tensor04StandardAt, neg_neg] using congrArg Neg.neg h'
  have h10' : (S.base.rm04 t x) (fun a : Fin 4 => basis (slots4 1 0 1 0 a)) =
      -tensor04StandardAt (I := I) (M := M) (S.base.rm04 t x)
        (basis 0) (basis 1) (basis 1) (basis 0) := by
    have hlast : -(S.base.rm04 t x) (vec4 (basis 1) (basis 0) (basis 1) (basis 0)) =
        (S.base.rm04 t x) (vec4 (basis 1) (basis 0) (basis 0) (basis 1)) := by
      simpa using (hcurv.anti_last 1 0 1 0).symm
    have hswap : (S.base.rm04 t x) (vec4 (basis 1) (basis 0) (basis 0) (basis 1)) =
        (S.base.rm04 t x) (vec4 (basis 0) (basis 1) (basis 1) (basis 0)) := by
      simpa using (hcurv.block_symm 1 0 0 1).symm
    rw [show (fun a : Fin 4 => basis (slots4 1 0 1 0 a)) =
      vec4 (basis 1) (basis 0) (basis 1) (basis 0) by
        funext a
        fin_cases a <;> simp [slots4, vec4]]
    simpa only [tensor04StandardAt, neg_neg] using congrArg Neg.neg (hlast.trans hswap)
  have h20' : (S.base.rm04 t x) (fun a : Fin 4 => basis (slots4 2 0 2 0 a)) =
      -tensor04StandardAt (I := I) (M := M) (S.base.rm04 t x)
        (basis 0) (basis 2) (basis 2) (basis 0) := by
    have hlast : -(S.base.rm04 t x) (vec4 (basis 2) (basis 0) (basis 2) (basis 0)) =
        (S.base.rm04 t x) (vec4 (basis 2) (basis 0) (basis 0) (basis 2)) := by
      simpa using (hcurv.anti_last 2 0 2 0).symm
    have hswap : (S.base.rm04 t x) (vec4 (basis 2) (basis 0) (basis 0) (basis 2)) =
        (S.base.rm04 t x) (vec4 (basis 0) (basis 2) (basis 2) (basis 0)) := by
      simpa using (hcurv.block_symm 2 0 0 2).symm
    rw [show (fun a : Fin 4 => basis (slots4 2 0 2 0 a)) =
      vec4 (basis 2) (basis 0) (basis 2) (basis 0) by
        funext a
        fin_cases a <;> simp [slots4, vec4]]
    simpa only [tensor04StandardAt, neg_neg] using congrArg Neg.neg (hlast.trans hswap)
  have h21' : (S.base.rm04 t x) (fun a : Fin 4 => basis (slots4 2 1 2 1 a)) =
      -tensor04StandardAt (I := I) (M := M) (S.base.rm04 t x)
        (basis 1) (basis 2) (basis 2) (basis 1) := by
    have hlast : -(S.base.rm04 t x) (vec4 (basis 2) (basis 1) (basis 2) (basis 1)) =
        (S.base.rm04 t x) (vec4 (basis 2) (basis 1) (basis 1) (basis 2)) := by
      simpa using (hcurv.anti_last 2 1 2 1).symm
    have hswap : (S.base.rm04 t x) (vec4 (basis 2) (basis 1) (basis 1) (basis 2)) =
        (S.base.rm04 t x) (vec4 (basis 1) (basis 2) (basis 2) (basis 1)) := by
      simpa using (hcurv.block_symm 2 1 1 2).symm
    rw [show (fun a : Fin 4 => basis (slots4 2 1 2 1 a)) =
      vec4 (basis 2) (basis 1) (basis 2) (basis 1) by
        funext a
        fin_cases a <;> simp [slots4, vec4]]
    simpa only [tensor04StandardAt, neg_neg] using congrArg Neg.neg (hlast.trans hswap)
  have hdiag0 : (S.base.rm04 t x) (fun a : Fin 4 => basis (slots4 0 0 0 0 a)) = 0 := by
    have h : standardRmCompAt (I := I) basis (S.base.rm04 t x) 0 0 0 0 =
        -standardRmCompAt (I := I) basis (S.base.rm04 t x) 0 0 0 0 :=
      hcurv.anti_first 0 0 0 0
    unfold standardRmCompAt rm04CompAt component0S at h
    nlinarith
  have hdiag1 : (S.base.rm04 t x) (fun a : Fin 4 => basis (slots4 1 1 1 1 a)) = 0 := by
    have h : standardRmCompAt (I := I) basis (S.base.rm04 t x) 1 1 1 1 =
        -standardRmCompAt (I := I) basis (S.base.rm04 t x) 1 1 1 1 :=
      hcurv.anti_first 1 1 1 1
    unfold standardRmCompAt rm04CompAt component0S at h
    nlinarith
  have hdiag2 : (S.base.rm04 t x) (fun a : Fin 4 => basis (slots4 2 2 2 2 a)) = 0 := by
    have h : standardRmCompAt (I := I) basis (S.base.rm04 t x) 2 2 2 2 =
        -standardRmCompAt (I := I) basis (S.base.rm04 t x) 2 2 2 2 :=
      hcurv.anti_first 2 2 2 2
    unfold standardRmCompAt rm04CompAt component0S at h
    nlinarith
  unfold standardScalar3 standardRicci3
  simp only [Fin.sum_univ_three, standardRmCompAt, rm04CompAt, component0S,
    bivectorIndex3, Fin.reduceEq, ↓reduceIte]
  rw [h01, h02, h12, h10', h20', h21', hdiag0, hdiag1, hdiag2]
  ring_nf

omit [SigmaCompactSpace M] in
theorem scalar_eq_two_mul_sum_orderedSectionalCurvaturesAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t : Real} {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) (S.base.metric t) x basis) :
    S.scalar t x =
      2 * ∑ i : Fin 3,
        orderedSectionalCurvaturesAt (I := I) x basis
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ i := by
  let A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t) x⟩
  have hscalar : metricTracePair0SAt (I := I) (S.base.metric t) (S.ricci t x) =
      2 * ∑ i : Fin 3,
        tensor04StandardAt (I := I) (M := M) (S.base.rm04 t x)
          (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
          (basis (bivectorIndex3 i).2) (basis (bivectorIndex3 i).1) :=
    scalar_eq_neg_two_mul_sum_sectional (I := I) (M := M) S basis horth
  have htrace :
      ∑ i : Fin 3, orderedSectionalCurvaturesAt (I := I) x basis A i =
        ∑ i : Fin 3,
          tensor04StandardAt (I := I) (M := M) (S.base.rm04 t x)
            (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
            (basis (bivectorIndex3 i).2) (basis (bivectorIndex3 i).1) := by
    have hperm :
        ∑ i : Fin 3, orderedSectionalCurvaturesAt (I := I) x basis A i =
          ∑ i : Fin 3,
            (curvatureOperatorMatrixAt_isHermitian (I := I) x basis A).eigenvalues i := by
      unfold orderedSectionalCurvaturesAt Matrix.IsHermitian.eigenvalues
      let e : Fin 3 ≃ Fin 3 := Fintype.equivOfCardEq (Fintype.card_fin 3)
      exact (e.symm.sum_comp
        (curvatureOperatorMatrixAt_isHermitian (I := I) x basis A).eigenvalues₀).symm
    rw [hperm]
    simpa [A, orderedSectionalCurvaturesAt] using
      (curvatureOperatorMatrixAt_eigenvalues_trace_eq_sectionalSum
        (I := I) x basis A)
  calc
    S.scalar t x =
        metricTracePair0SAt (I := I) (S.base.metric t) (S.ricci t x) := by
          simp [SolutionOn.scalar_eq_metricTrace]
    _ = 2 * ∑ i : Fin 3,
        tensor04StandardAt (I := I) (M := M) (S.base.rm04 t x)
          (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
          (basis (bivectorIndex3 i).2) (basis (bivectorIndex3 i).1) := hscalar
    _ = 2 * ∑ i : Fin 3, orderedSectionalCurvaturesAt (I := I) x basis A i := by
          rw [htrace]

omit [SigmaCompactSpace M] in
theorem sum_orderedSectionalCurvaturesAt_basis_independent
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t : Real} {x : M}
    (basis₁ basis₂ : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth₁ : OrthonormalBasisAt (I := I) (S.base.metric t) x basis₁)
    (horth₂ : OrthonormalBasisAt (I := I) (S.base.metric t) x basis₂) :
    (∑ i : Fin 3, orderedSectionalCurvaturesAt (I := I) x basis₁
        ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t) x⟩ i) =
      ∑ i : Fin 3, orderedSectionalCurvaturesAt (I := I) x basis₂
        ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t) x⟩ i := by
  have h₁ := scalar_eq_two_mul_sum_orderedSectionalCurvaturesAt
    (I := I) (M := M) S basis₁ horth₁
  have h₂ := scalar_eq_two_mul_sum_orderedSectionalCurvaturesAt
    (I := I) (M := M) S basis₂ horth₂
  nlinarith

omit [SigmaCompactSpace M] in
theorem curvatureOperatorMatrixAt_initial_mem_hamiltonIveyConvexMatrixRegion
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t0 K : Real} (hK : 0 < K)
    {x : M} (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) (S.base.metric t0) x basis)
    (hinit : curvatureOperatorLowerBoundAt (I := I) (S.base.metric t0) x
      ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t0) x⟩ K) :
    curvatureOperatorMatrixAt (I := I) x basis
        ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t0) x⟩ ∈
      hamiltonIveyConvexMatrixRegion K 0 := by
  let A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t0) x⟩
  let M : Matrix (Fin 3) (Fin 3) Real := curvatureOperatorMatrixAt (I := I) x basis A
  have hM : M.IsHermitian := by
    dsimp [M]
    exact curvatureOperatorMatrixAt_isHermitian (I := I) x basis A
  have hM_canonical :
      hM = (show M.IsHermitian from
        curvatureOperatorMatrixAt_isHermitian (I := I) x basis A) :=
    Subsingleton.elim _ _
  have hmin : -K ≤ orderedSectionalCurvaturesAt (I := I) x basis A 2 := by
    have hiff := (curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le
      (I := I) (S.base.metric t0) basis horth).mp hinit
    linarith
  have h21 := orderedSectionalCurvaturesAt_one_le_zero (I := I) x basis A
  have h32 := orderedSectionalCurvaturesAt_two_le_one (I := I) x basis A
  have hbar := hamiltonIveyConvexBarrier_initial_le_sectionalSum_of_ordered
    (l1 := orderedSectionalCurvaturesAt (I := I) x basis A 0)
    (l2 := orderedSectionalCurvaturesAt (I := I) x basis A 1)
    (l3 := orderedSectionalCurvaturesAt (I := I) x basis A 2)
    h21 h32 hmin hK
  have htrace := curvatureOperatorMatrixAt_trace_eq_sum_orderedSectionalCurvaturesAt
    (I := I) x basis A
  refine ⟨hM, ?_⟩
  · rw [DifferentialGeometry.Analysis.Convex.minimumRayleighQuotient3_eq_min_eigenvalue hM]
    rw [hM_canonical]
    dsimp [M]
    rw [htrace]
    rw [Fin.sum_univ_three]
    change hamiltonIveyConvexBarrier K 0
        (pinchHeight3 (orderedSectionalCurvaturesAt (I := I) x basis A 2)) ≤
      sectionalSum3
        (orderedSectionalCurvaturesAt (I := I) x basis A 0)
        (orderedSectionalCurvaturesAt (I := I) x basis A 1)
        (orderedSectionalCurvaturesAt (I := I) x basis A 2)
    exact hbar

omit [SigmaCompactSpace M] in
theorem scalar_ge_two_mul_negative_sectional_barrier
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t t0 K : Real} {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) (S.base.metric t) x basis)
    (hν : orderedSectionalCurvaturesAt (I := I) x basis
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩ 2 < 0)
    (hbarrier : hamiltonIveyBarrier K (t - t0)
        (pinchHeight3 (orderedSectionalCurvaturesAt (I := I) x basis
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ 2)) ≤ S.scalar t x / 2) :
    S.scalar t x ≥
      2 * (-orderedSectionalCurvaturesAt (I := I) x basis
        ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t) x⟩ 2) *
        (Real.log ((-orderedSectionalCurvaturesAt (I := I) x basis
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ 2) / K) +
          Real.log (1 + 2 * K * (t - t0)) - 3) := by
  let A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t) x⟩
  have hνA : orderedSectionalCurvaturesAt (I := I) x basis A 2 < 0 := by
    simpa [A] using hν
  have hpinch : pinchHeight3 (orderedSectionalCurvaturesAt (I := I) x basis A 2) =
      -orderedSectionalCurvaturesAt (I := I) x basis A 2 := by
    unfold pinchHeight3
    rw [max_eq_left (neg_nonneg.mpr hνA.le)]
  have hbar : hamiltonIveyBarrier K (t - t0)
      (-orderedSectionalCurvaturesAt (I := I) x basis A 2) ≤ S.scalar t x / 2 := by
    simpa [A, hpinch] using hbarrier
  have hscalar := scalar_eq_two_mul_sum_orderedSectionalCurvaturesAt
    (I := I) (M := M) S basis horth
  unfold hamiltonIveyBarrier at hbar
  nlinarith

omit [SigmaCompactSpace M] in
theorem scalar_ge_two_mul_negative_sectional_of_convex_barrier
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t t0 K : Real} {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) (S.base.metric t) x basis)
    (hν : orderedSectionalCurvaturesAt (I := I) x basis
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩ 2 < 0)
    (hconv : hamiltonIveyConvexBarrier K (t - t0)
        (pinchHeight3 (orderedSectionalCurvaturesAt (I := I) x basis
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ 2)) ≤ S.scalar t x / 2) :
    S.scalar t x ≥
      2 * (-orderedSectionalCurvaturesAt (I := I) x basis
        ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t) x⟩ 2) *
        (Real.log ((-orderedSectionalCurvaturesAt (I := I) x basis
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ 2) / K) +
          Real.log (1 + 2 * K * (t - t0)) - 3) := by
  exact scalar_ge_two_mul_negative_sectional_barrier (I := I) (M := M) S
    basis horth hν (by
      have hle := hamiltonIveyBarrier_le_hamiltonIveyConvexBarrier K (t - t0)
        (pinchHeight3 (orderedSectionalCurvaturesAt (I := I) x basis
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ 2))
      exact hle.trans hconv)

omit [SigmaCompactSpace M] [T2Space M] in
theorem sectional_curvature_asymptotic_pinching_of_barrier
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t t0 K δ : Real} {ν : Real} {x : M}
    (hK : 0 < K) (hδ : 0 < δ) (hτ : 0 ≤ t - t0)
    (hbarrier : hamiltonIveyBarrier K (t - t0) (pinchHeight3 ν) ≤ S.scalar t x / 2) :
    pinchHeight3 ν ≤
      δ * S.scalar t x +
        2 * δ * K * Real.exp (2 + (2 * δ)⁻¹) / (1 + 2 * K * (t - t0)) := by
  have hmain := pinchHeight_le_linear_sectionalSum_of_barrier
    (K := K) (τ := t - t0) (X := pinchHeight3 ν) (S := S.scalar t x / 2)
    (δ := δ) hK hδ hτ (le_max_right _ _) hbarrier
  nlinarith

omit [SigmaCompactSpace M] in
private theorem scalar_ge_two_mul_three_mul_min
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t : Real} {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) (S.base.metric t) x basis) :
    2 * 3 * orderedSectionalCurvaturesAt (I := I) x basis
        ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t) x⟩ 2 ≤
      metricTracePair0SAt (I := I) (S.base.metric t) (S.ricci t x) := by
  let A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t) x⟩
  have hscalar := scalar_eq_neg_two_mul_sum_sectional (I := I) (M := M) S basis horth
  rw [hscalar]
  have hray : ∀ i : Fin 3, orderedSectionalCurvaturesAt (I := I) x basis A 2 ≤
      tensor04StandardAt (I := I) (M := M) (S.base.rm04 t x)
        (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
        (basis (bivectorIndex3 i).2) (basis (bivectorIndex3 i).1) := by
    intro i
    have h := algebraicCurvatureOperatorQuadraticEval_rayleighLower
      (I := I) (S.base.metric t) x basis horth A
      (c := fun _ : Fin 1 => (1 : Real))
      (v := fun _ : Fin 1 => basis (bivectorIndex3 i).1)
      (w := fun _ : Fin 1 => basis (bivectorIndex3 i).2)
    have hid : algebraicCurvatureIdentityQuadraticEval (I := I) (S.base.metric t)
        (fun _ : Fin 1 => (1 : Real))
        (fun _ : Fin 1 => basis (bivectorIndex3 i).1)
        (fun _ : Fin 1 => basis (bivectorIndex3 i).2) = 1 := by
      unfold algebraicCurvatureIdentityQuadraticEval
      simp only [Fin.sum_univ_one]
      have hpair := bivectorBasisPairing_eq_delta (I := I) (S.base.metric t) x basis horth i i
      simp [hpair]
    have hquad : algebraicCurvatureOperatorQuadraticEval (I := I) (M := M) A
        (fun _ : Fin 1 => (1 : Real))
        (fun _ : Fin 1 => basis (bivectorIndex3 i).1)
        (fun _ : Fin 1 => basis (bivectorIndex3 i).2) =
        tensor04StandardAt (I := I) (M := M) (S.base.rm04 t x)
          (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
          (basis (bivectorIndex3 i).2) (basis (bivectorIndex3 i).1) := by
      dsimp [A]
      unfold algebraicCurvatureOperatorQuadraticEval
      simp only [Fin.sum_univ_one, tensor04StandardAt, one_mul]
    rw [hquad, hid, mul_one] at h
    exact h
  have hsum : 3 * orderedSectionalCurvaturesAt (I := I) x basis A 2 ≤
      ∑ i : Fin 3, tensor04StandardAt (I := I) (M := M) (S.base.rm04 t x)
        (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
        (basis (bivectorIndex3 i).2) (basis (bivectorIndex3 i).1) := by
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hray i)
    simpa [Fin.sum_univ_three, mul_comm, mul_left_comm, mul_assoc] using hle
  nlinarith

omit [SigmaCompactSpace M] in
private theorem scalar_initial_lower
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t : Real} {x : M} {K : Real}
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (hA : curvatureOperatorLowerBoundAt (I := I) (S.base.metric t) x
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩ K) :
    -6 * K ≤ metricTracePair0SAt (I := I) (S.base.metric t) (S.ricci t x) := by
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) (S.base.metric t) x hdim
  let A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t) x⟩
  have hmin :
      -orderedSectionalCurvaturesAt (I := I) x basis A 2 ≤ K :=
    (curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le
      (I := I) (S.base.metric t) basis horth).mp hA
  have hmin' : -K ≤ orderedSectionalCurvaturesAt (I := I) x basis A 2 := by
    linarith
  have hscalar := scalar_ge_two_mul_three_mul_min (I := I) (M := M) S basis horth
  have hmin'' : -K ≤ orderedSectionalCurvaturesAt (I := I) x basis
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩ 2 := by
    simpa [A] using hmin'
  nlinarith [hmin'', hscalar]

omit [SigmaCompactSpace M] [T2Space M] in
private theorem canonicalScalarRegularOn_timeShift
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hreg : CanonicalScalarRegularOn (I := I) (M := M) S) (t0 : Real) :
    CanonicalScalarRegularOn (I := I) (M := M) (S.timeShift t0) where
  scalar_continuousOn := by
    have hmaps : MapsTo (fun q : Real × M => (q.1 + t0, q.2))
        ((D.timeShift t0).carrier ×ˢ (Set.univ : Set M))
        (D.carrier ×ˢ (Set.univ : Set M)) := by
      intro q hq
      exact ⟨by simpa [RealTimeInterval.timeShift_carrier] using hq.1, trivial⟩
    have hcont : ContinuousOn (fun q : Real × M => (q.1 + t0, q.2))
        ((D.timeShift t0).carrier ×ˢ (Set.univ : Set M)) := by
      fun_prop
    have hcomp := hreg.scalar_continuousOn.comp hcont hmaps
    have hfun :
        ((fun q : Real × M => S.scalar q.1 q.2) ∘ fun q => (q.1 + t0, q.2)) =
          fun q : Real × M => (S.timeShift t0).scalar q.1 q.2 := by
      funext q
      exact congrFun (SolutionOn.timeShift_scalar S t0 q.1).symm q.2
    rw [hfun] at hcomp
    exact hcomp
  scalar_time_within := by
    intro K t ht hsub x
    have htcar : t + t0 ∈ D.carrier := by
      have ht' : t ∈ (D.timeShift t0).carrier := hsub ht
      simpa [RealTimeInterval.timeShift_carrier] using ht'
    have hf : HasDerivWithinAt (fun r : Real => S.scalar r x)
        (derivWithin (fun r : Real => S.scalar r x) D.carrier (t + t0)) D.carrier (t + t0) := by
      exact (hreg.scalar_time_within (K := D.carrier) (t := t + t0) htcar
        (by intro r hr; exact hr) x).hasDerivWithinAt
    have hg : HasDerivWithinAt (fun s : Real => s + t0) 1 K t := by
      exact ((hasDerivAt_id (t : Real)).add_const t0).hasDerivWithinAt
    have hmaps : MapsTo (fun s : Real => s + t0) K D.carrier := by
      intro s hs
      have hs' : s ∈ (D.timeShift t0).carrier := hsub hs
      simpa [RealTimeInterval.timeShift_carrier] using hs'
    have hcomp := HasDerivWithinAt.comp (h₂ := fun r : Real => S.scalar r x)
      (h := fun s : Real => s + t0) (x := t) hf hg hmaps
    have hfun :
        ((fun r : Real => S.scalar r x) ∘ fun s => s + t0) =
          fun s => (S.timeShift t0).scalar s x := by
      funext s
      exact congrFun (SolutionOn.timeShift_scalar S t0 s).symm x
    rw [hfun] at hcomp
    exact hcomp.differentiableWithinAt
  scalar_space := by
    intro t ht x
    have ht' : t + t0 ∈ D.carrier := by
      simpa [RealTimeInterval.timeShift_carrier] using ht
    simpa [SolutionOn.timeShift_scalar] using hreg.scalar_space (t + t0) ht' x
  scalar_grad := by
    intro t ht x
    have ht' : t + t0 ∈ D.carrier := by
      simpa [RealTimeInterval.timeShift_carrier] using ht
    simpa [SolutionOn.timeShift_family_metric, SolutionOn.timeShift_scalar] using
      hreg.scalar_grad (t + t0) ht' x
  scalar_mul_grad := by
    intro t ht x
    have ht' : t + t0 ∈ D.carrier := by
      simpa [RealTimeInterval.timeShift_carrier] using ht
    simpa [SolutionOn.timeShift_family_metric, SolutionOn.timeShift_scalar] using
      hreg.scalar_mul_grad (t + t0) ht' x
  scalar_sq_space := by
    intro t ht x
    have ht' : t + t0 ∈ D.carrier := by
      simpa [RealTimeInterval.timeShift_carrier] using ht
    simpa [SolutionOn.timeShift_scalar] using hreg.scalar_sq_space (t + t0) ht' x
  scalar_sq_grad := by
    intro t ht x
    have ht' : t + t0 ∈ D.carrier := by
      simpa [RealTimeInterval.timeShift_carrier] using ht
    simpa [SolutionOn.timeShift_family_metric, SolutionOn.timeShift_scalar] using
      hreg.scalar_sq_grad (t + t0) ht' x
  scalar_sq_div_space := by
    intro t ht x
    have ht' : t + t0 ∈ D.carrier := by
      simpa [RealTimeInterval.timeShift_carrier] using ht
    simpa [SolutionOn.timeShift_scalar] using hreg.scalar_sq_div_space (t + t0) ht' x
  scalar_sq_div_grad := by
    intro t ht x
    have ht' : t + t0 ∈ D.carrier := by
      simpa [RealTimeInterval.timeShift_carrier] using ht
    simpa [SolutionOn.timeShift_family_metric, SolutionOn.timeShift_scalar] using
      hreg.scalar_sq_div_grad (t + t0) ht' x
  scalar_grad_sub_const := by
    intro t ht c x
    have ht' : t + t0 ∈ D.carrier := by
      simpa [RealTimeInterval.timeShift_carrier] using ht
    simpa [SolutionOn.timeShift_family_metric, SolutionOn.timeShift_scalar] using
      hreg.scalar_grad_sub_const (t + t0) ht' c x
  scalar_grad_const_mul_sub_const := by
    intro t ht a c x
    have ht' : t + t0 ∈ D.carrier := by
      simpa [RealTimeInterval.timeShift_carrier] using ht
    simpa [SolutionOn.timeShift_family_metric, SolutionOn.timeShift_scalar] using
      hreg.scalar_grad_const_mul_sub_const (t + t0) ht' a c x

omit [SigmaCompactSpace M] in
private theorem scalarEvolutionEquationOn_timeShift
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S) (t0 : Real) :
    ScalarEvolutionEquationOn (D := D.timeShift t0)
      (S.timeShift t0).scalar
      (fun t x => DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I)
        (flowG (I := I) (S.timeShift t0)) t ((S.timeShift t0).scalar t) x)
      (fun t x => normSq0S (I := I) ((S.timeShift t0).family.metric t) x 2
        ((S.timeShift t0).ricci t x)) := by
  intro t x
  have htreg : (t : Real) + t0 ∈ D.regular := by
    have ht' : (t : Real) ∈ (D.timeShift t0).regular := t.property
    simpa only [RealTimeInterval.timeShift_regular, Set.mem_ofPred_eq] using ht'
  have hevol := hS.scalarEvolution (flowG (I := I) S) (by intro u; rfl) (by intro u; rfl)
    ⟨(t : Real) + t0, htreg⟩ x
  have hg : HasDerivWithinAt (fun s : Real => s + t0) 1 (D.timeShift t0).carrier (t : Real) := by
    exact ((hasDerivAt_id (t : Real)).add_const t0).hasDerivWithinAt
  have hmaps : MapsTo (fun s : Real => s + t0) (D.timeShift t0).carrier D.carrier := by
    intro s hs
    simpa [RealTimeInterval.timeShift_carrier] using hs
  have hcomp := HasDerivWithinAt.comp (h₂ := fun r : Real => S.scalar r x)
    (h := fun s : Real => s + t0) (x := (t : Real)) hevol hg hmaps
  simp only [mul_one] at hcomp
  have hlap_eq :
      DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) (flowG (I := I) S)
          ((t : Real) + t0) (S.scalar ((t : Real) + t0)) x =
        DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I)
          (flowG (I := I) (S.timeShift t0)) (t : Real) ((S.timeShift t0).scalar (t : Real)) x := by
    unfold DifferentialGeometry.Geometry.Curvature.laplacianAt flowG
      SolutionOn.timeShift SolutionFamily.timeShift SolutionOn.scalar SolutionFamily.scalar
      SolutionFamily.connection
    rfl
  have hnorm_eq :
      normSq0S (I := I) (S.family.metric ((t : Real) + t0)) x 2 (S.ricci ((t : Real) + t0) x) =
        normSq0S (I := I) ((S.timeShift t0).family.metric (t : Real)) x 2
          ((S.timeShift t0).ricci (t : Real) x) := by
    unfold SolutionOn.timeShift SolutionFamily.timeShift SolutionOn.ricci SolutionFamily.ricci
      SolutionOn.family
    rfl
  rw [hlap_eq, hnorm_eq] at hcomp
  have hfun :
      ((fun r : Real => S.scalar r x) ∘ fun s => s + t0) =
        fun s => (S.timeShift t0).scalar s x := by
    funext s
    exact congrFun (SolutionOn.timeShift_scalar S t0 s).symm x
  rw [hfun] at hcomp
  exact hcomp

omit [SigmaCompactSpace M] in
private theorem scalarLowerBoundWeakMaximumPrincipleRegularity_timeShift
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    (t0 T n c0 : Real) (K : NNReal)
    (hsubset : ∀ t : Real, t ∈ Set.Icc 0 T -> t ∈ (D.timeShift t0).carrier)
    (hden : ∀ t : Real, t ∈ Set.Icc 0 T ->
      1 - (2 / n) * c0 * t ≠ 0) :
    ScalarLowerBoundWeakMaximumPrincipleRegularity (I := I)
      (flowG (I := I) (S.timeShift t0)) T n c0 (S.timeShift t0).scalar K := by
  classical
  let hreg := canonicalScalarRegularOn_timeShift (I := I) (M := M) S hS.scalarRegular t0
  have hmetric : ∀ t : Real, t ∈ Set.Icc 0 T ->
      (flowG (I := I) (S.timeShift t0)).metric t = (S.timeShift t0).family.metric t := by
    intro t _ht
    rfl
  have hscalar_cont : ContinuousOn
      (fun p : Real × M => (S.timeShift t0).scalar p.1 p.2)
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T) := by
    refine hreg.scalar_continuousOn.mono ?_
    intro p hp
    exact ⟨hsubset p.1 hp.1, trivial⟩
  have hbar_cont : ContinuousOn
      (fun p : Real × M => scalarLowerBarrier n c0 p.1)
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T) := by
    have hden_ne : ∀ p : Real × M, p ∈ DifferentialGeometry.Analysis.Parabolic.spacetimeSlab
      (M := M) T ->
        1 - (2 / n) * c0 * p.1 ≠ 0 := by
      intro p hp
      exact hden p.1 hp.1
    have hden_cont : ContinuousOn
        (fun p : Real × M => 1 - (2 / n) * c0 * p.1)
        (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T) := by
      have hlin : Continuous
          (fun p : Real × M => ((2 / n) * c0) * p.1) :=
        continuous_const.mul continuous_fst
      have hcont : Continuous
          (fun p : Real × M => 1 - ((2 / n) * c0) * p.1) :=
        continuous_const.sub hlin
      simpa [mul_assoc] using hcont.continuousOn
    have hconst : ContinuousOn
        (fun _p : Real × M => c0)
        (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T) := by
      exact continuous_const.continuousOn
    have hdiv := hconst.div hden_cont hden_ne
    have hfun :
        (fun p : Real × M => scalarLowerBarrier n c0 p.1) =
          (fun _p : Real × M => c0) / fun p => 1 - (2 / n) * c0 * p.1 := by
      funext p
      rfl
    rw [hfun]
    exact hdiv
  refine
    { weighted_cont := ?_
      weighted_mdiff := ?_
      weighted_grad := ?_
      scalar_time := ?_
      scalar_space := ?_
      diff_space := ?_
      diff_grad := ?_ }
  · have hexp_cont : ContinuousOn
        (fun p : Real × M => Real.exp (-(K : Real) * p.1))
        (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T) := by
      have hlin : Continuous
          (fun p : Real × M => -((K : Real) * p.1)) :=
        (continuous_const.mul continuous_fst).neg
      have hcomp : ContinuousOn
          (Real.exp ∘ fun p : Real × M => -((K : Real) * p.1))
          (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T) :=
        (Real.continuous_exp.comp hlin).continuousOn
      have hfun :
          (Real.exp ∘ fun p : Real × M => -((K : Real) * p.1)) =
            fun p => Real.exp (-(K : Real) * p.1) := by
        funext p
        rw [Function.comp_apply]
        congr 1
        ring
      rw [← hfun]
      exact hcomp
    exact hexp_cont.mul (hscalar_cont.sub hbar_cont)
  · intro t ht x
    have hdiff :
        MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M => (S.timeShift t0).scalar t y - scalarLowerBarrier n c0 t) x :=
      (hreg.scalar_space t (hsubset t ht) x).sub mdifferentiableAt_const
    have hsmul := hdiff.const_smul (Real.exp (-(K : Real) * t))
    have hfun :
        (Real.exp (-(K : Real) * t) •
            fun y : M => (S.timeShift t0).scalar t y - scalarLowerBarrier n c0 t) =
          fun y => Real.exp (-(K : Real) * t) *
            ((S.timeShift t0).scalar t y - scalarLowerBarrier n c0 t) := by
      funext y
      rfl
    rw [hfun] at hsmul
    exact hsmul
  · intro t ht x
    rw [hmetric t ht]
    exact hreg.scalar_grad_const_mul_sub_const t (hsubset t ht)
      (Real.exp (-(K : Real) * t)) (scalarLowerBarrier n c0 t) x
  · intro t ht x
    exact hreg.scalar_time_within ht hsubset x
  · intro t ht y
    exact hreg.scalar_space t (hsubset t ht) y
  · intro t ht y
    exact (hreg.scalar_space t (hsubset t ht) y).sub mdifferentiableAt_const
  · intro t ht x
    rw [hmetric t ht]
    exact hreg.scalar_grad_sub_const t (hsubset t ht)
      (scalarLowerBarrier n c0 t) x

omit [SigmaCompactSpace M] in
private theorem initialScalarLowerBound_shifted
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t0 K : Real} (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M, curvatureOperatorLowerBoundAt (I := I) (S.family.metric t0) x
      ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.family.metric t0) x⟩ K) :
    InitialScalarLowerBound (M := M) (fun t x => S.scalar (t + t0) x) (-6 * K) := by
  intro x
  have hdimT : Module.finrank Real (TangentSpace I x) = 3 :=
    calc
      Module.finrank Real (TangentSpace I x) = Module.finrank Real E := rfl
      _ = 3 := hdim
  have h := scalar_initial_lower (I := I) (M := M) S hdimT
    (by simpa [SolutionOn.family_metric] using hinit x)
  have hsc : -6 * K ≤ S.scalar t0 x := by
    simpa using h
  simpa [InitialScalarLowerBound] using hsc

omit [SigmaCompactSpace M] in
private theorem scalarLowerBarrier_le_shifted_scalar
    [CompactSpace M] [I.Boundaryless]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    {t0 T K : Real} (hK : 0 < K) (hT : 0 < T)
    (hdim : Module.finrank Real E = 3)
    (hslab : ∀ t : Real, t ∈ Set.Icc t0 (t0 + T) -> t ∈ D.carrier)
    (hregular : ∀ t : Real, t ∈ Set.Icc t0 (t0 + T) -> t0 < t -> t ∈ D.regular)
    (hinit : ∀ x : M, curvatureOperatorLowerBoundAt (I := I) (S.family.metric t0) x
      ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.family.metric t0) x⟩ K) :
    ∀ s : Real, s ∈ Set.Icc 0 T -> ∀ x : M,
      scalarLowerBarrier 3 (-6 * K) s <= (S.timeShift t0).scalar s x := by
  let S' : SolutionOn (I := I) (M := M) (D.timeShift t0) := S.timeShift t0
  let G' : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real :=
    flowG (I := I) S'
  let scalar' : Real -> M -> Real := S'.scalar
  let scalarLap' : Real -> M -> Real :=
    fun t x => DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G' t (scalar' t) x
  let ricciNormSq' : Real -> M -> Real :=
    fun t x => normSq0S (I := I) (S'.family.metric t) x 2 (S'.ricci t x)
  have hslab_fn' : ∀ s : Real, s ∈ Set.Icc 0 T -> s ∈ (D.timeShift t0).carrier := by
    intro s hs
    have hmem := hslab (s + t0) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa [RealTimeInterval.timeShift_carrier] using hmem
  have hslab' : Set.Icc 0 T ⊆ (D.timeShift t0).carrier := by
    intro s hs
    exact hslab_fn' s hs
  have hregular' : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> t ∈ (D.timeShift t0).regular := by
    intro s hs hspos
    have hmem := hregular (s + t0) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      (by linarith [hspos])
    simpa [RealTimeInterval.timeShift_regular] using hmem
  have hden' : ∀ t : Real, t ∈ Set.Icc 0 T ->
      0 < 1 - (2 / 3 : Real) * (-6 * K) * t := by
    intro t ht
    have hpos : 0 ≤ K * t := mul_nonneg (le_of_lt hK) ht.1
    nlinarith
  have hden_ne' : ∀ t : Real, t ∈ Set.Icc 0 T ->
      1 - (2 / 3 : Real) * (-6 * K) * t ≠ 0 := by
    intro t ht
    exact ne_of_gt (hden' t ht)
  have hscalar_cont : ContinuousOn
      (fun p : Real × M => scalar' p.1 p.2)
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T) := by
    have hcont :=
      (canonicalScalarRegularOn_timeShift (I := I) (M := M) S hS.scalarRegular t0).scalar_continuousOn
    refine hcont.mono ?_
    intro p hp
    exact ⟨hslab_fn' p.1 hp.1, trivial⟩
  have hbar_cont : ContinuousOn (scalarLowerBarrier 3 (-6 * K)) (Set.Icc 0 T) := by
    unfold scalarLowerBarrier
    have hden_cont : ContinuousOn (fun t : Real => 1 - (2 / 3 : Real) * (-6 * K) * t)
        (Set.Icc 0 T) := by
      fun_prop
    exact continuousOn_const.div hden_cont (fun t ht => ne_of_gt (hden' t ht))
  have hcompact :
      IsCompact (DifferentialGeometry.Analysis.Parabolic.scalarWeakMaximumPrincipleValueSet
        (M := M) T scalar' (scalarLowerBarrier 3 (-6 * K))) :=
    DifferentialGeometry.Analysis.Parabolic.scalarWeakMaximumPrincipleValueSet_isCompact
      (M := M) T scalar' (scalarLowerBarrier 3 (-6 * K)) hscalar_cont hbar_cont
  obtain ⟨K', hK'⟩ :=
    exists_scalarLowerReaction_lipschitzOn_valueSet (M := M) 3 T scalar'
      (scalarLowerBarrier 3 (-6 * K)) hcompact
  have hreg' :
      ScalarLowerBoundWeakMaximumPrincipleRegularity (I := I) G' T 3 (-6 * K) scalar' K' := by
    simpa [G', scalar', S'] using
      (scalarLowerBoundWeakMaximumPrincipleRegularity_timeShift (I := I) (M := M) S hS t0 T 3 (-6 * K) K'
        hslab' hden_ne')
  have hevol' : ScalarEvolutionEquationOn (D := D.timeShift t0) scalar' scalarLap' ricciNormSq' := by
    change ScalarEvolutionEquationOn (D := D.timeShift t0)
      (S.timeShift t0).scalar
      (fun t x => DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I)
        (flowG (I := I) (S.timeShift t0)) t ((S.timeShift t0).scalar t) x)
      (fun t x => normSq0S (I := I) ((S.timeShift t0).family.metric t) x 2
        ((S.timeShift t0).ricci t x))
    exact scalarEvolutionEquationOn_timeShift (I := I) (M := M) S hS t0
  have hlap' : ScalarLaplacianRealizesHeatOperatorOn (I := I) G' T scalar' scalarLap' :=
    ScalarLaplacianRealizesHeatOperatorOn.of_laplacianAt
      (I := I) (G := G') (T := T) (scalar := scalar') (scalarLap := scalarLap')
      (by
        intro t _ht x
        rfl)
  have hricci' : ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M,
      (1 / 3 : Real) * (scalar' t x) ^ 2 <= ricciNormSq' t x := by
    intro t _ht x
    classical
    let _ : Nonempty (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E) :=
      ⟨⟨0, by simp [hdim]⟩⟩
    let basis : Module.Basis (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E)
      Real
        (TangentSpace I x) :=
      DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x
    let gInv :
        DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E ->
          DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real :=
      fun k l =>
        DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent
          (I := I) (S'.family.metric t) x k l (extChartAt I x x)
    have hinv :
        Tensor0SBundle.MetricInverseInBasis (I := I) (S'.family.metric t) x
          basis gInv := by
      simpa [basis, gInv] using
        Tensor.Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center
          (I := I) (S'.family.metric t) x
    have h :=
      DifferentialGeometry.Geometry.Operator.metricTracePair0SAt_sq_div_rank_le_normSq0S
        (I := I) (g := S'.family.metric t) (basis := basis)
        (gInv := gInv) hinv (S'.ricciAt t x)
    have hcard :
        (1 / (Fintype.card (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E) :
          Real)) =
          (1 / 3 : Real) := by
      simp [DifferentialGeometry.Tensor.Coordinates.CoordinateIdx, hdim]
    have hcoef : ((Module.finrank Real E : Real)⁻¹) = (3⁻¹ : Real) := by
      simp [hdim]
    have hricci : S'.ricci t x = S'.ricciAt t x := rfl
    simpa only [scalar', ricciNormSq', SolutionOn.scalar_eq_metricTrace,
      hricci,
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx, hcard, hcoef]
      using h
  have hinit' : InitialScalarLowerBound (M := M) scalar' (-6 * K) := by
    have hscalar' : scalar' = fun t x => S.scalar (t + t0) x := by
      funext t x
      exact congrFun (SolutionOn.timeShift_scalar S t0 t) x
    rw [hscalar']
    exact initialScalarLowerBound_shifted (I := I) (M := M) S hdim hinit
  have hmain : ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M,
      scalarLowerBarrier 3 (-6 * K) t <= scalar' t x :=
    scalar_curvature_lower_bound_of_scalarEvolution_of_regularity
      (I := I) (M := M) (D := D.timeShift t0)
      G' T 3 (-6 * K) hT (by norm_num : (3 : Real) ≠ 0)
      scalar' scalarLap' ricciNormSq' K'
      hslab' hregular' hden'
      hreg' hevol' hlap' hricci' hinit' hK'
  change ∀ s : Real, s ∈ Set.Icc 0 T → ∀ x : M,
    scalarLowerBarrier 3 (-6 * K) s ≤ scalar' s x
  exact hmain

omit [SigmaCompactSpace M] in
theorem scalar_curvature_lower_bound_of_curvature_operator_lower_bound
    [CompactSpace M] [I.Boundaryless]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    {t0 T K : Real} (hK : 0 < K) (hT : 0 < T)
    (hdim : Module.finrank Real E = 3)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hregular : ∀ t : Real, t ∈ Set.Icc t0 (t0 + T) -> t0 < t -> t ∈ D.regular)
    (hinit : ∀ x : M, curvatureOperatorLowerBoundAt (I := I) (S.family.metric t0) x
      ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.family.metric t0) x⟩ K) :
    ∀ t : Real, t ∈ Set.Icc t0 (t0 + T) -> ∀ x : M,
      -6 * K / (1 + 4 * K * (t - t0)) ≤ S.scalar t x := by
  have hslab_fn : ∀ t : Real, t ∈ Set.Icc t0 (t0 + T) -> t ∈ D.carrier := by
    intro t ht
    exact hslab ht
  intro t ht x
  have hs : t - t0 ∈ Set.Icc 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb : scalarLowerBarrier 3 (-6 * K) (t - t0) ≤ (S.timeShift t0).scalar (t - t0) x :=
    scalarLowerBarrier_le_shifted_scalar (I := I) (M := M) S hS hK hT hdim
      hslab_fn hregular hinit (t - t0) hs x
  have hbar_eq : scalarLowerBarrier 3 (-6 * K) (t - t0) = -6 * K / (1 + 4 * K * (t - t0)) := by
    unfold scalarLowerBarrier
    have hden' : 1 - (2 / 3 : Real) * (-6 * K) * (t - t0) = 1 + 4 * K * (t - t0) := by
      ring
    rw [hden']
  have hscalar : (S.timeShift t0).scalar (t - t0) x = S.scalar t x := by
    have harg : (t - t0) + t0 = t := by ring
    rw [SolutionOn.timeShift_scalar, harg]
  rw [← hbar_eq, ← hscalar]
  exact hb

omit [SigmaCompactSpace M] in
theorem scalar_curvature_initial_lower_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t0 K : Real} (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M, curvatureOperatorLowerBoundAt (I := I) (S.family.metric t0) x
      ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.family.metric t0) x⟩ K) :
    ∀ x : M, -6 * K ≤ S.scalar t0 x := by
  intro x
  have hdimT : Module.finrank Real (TangentSpace I x) = 3 :=
    calc
      Module.finrank Real (TangentSpace I x) = Module.finrank Real E := rfl
      _ = 3 := hdim
  have h := scalar_initial_lower (I := I) (M := M) S hdimT
    (by simpa [SolutionOn.family_metric] using hinit x)
  simpa using h

omit [SigmaCompactSpace M] in
theorem scalar_curvature_lower_bound
    [CompactSpace M] [I.Boundaryless]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    {t0 T K : Real} (hK : 0 < K) (hT : 0 < T)
    (hdim : Module.finrank Real E = 3)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hregular : ∀ t : Real, t ∈ Set.Icc t0 (t0 + T) -> t0 < t -> t ∈ D.regular)
    (hinit : ∀ x : M, curvatureOperatorLowerBoundAt (I := I) (S.family.metric t0) x
      ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.family.metric t0) x⟩ K) :
    ∀ t : Real, t ∈ Set.Icc t0 (t0 + T) -> ∀ x : M,
      -6 * K / (1 + 4 * K * (t - t0)) ≤ S.scalar t x :=
  scalar_curvature_lower_bound_of_curvature_operator_lower_bound
    (I := I) (M := M) S hS hK hT hdim hslab hregular hinit

omit [SigmaCompactSpace M] in
theorem scalar_curvature_lower_bound_compact_flow
    [CompactSpace M] [I.Boundaryless]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    {t0 T K : Real} (hK : 0 < K) (hT : 0 ≤ T)
    (hdim : Module.finrank Real E = 3)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hregular : ∀ t : Real, t ∈ Set.Icc t0 (t0 + T) -> t0 < t -> t ∈ D.regular)
    (hinit : ∀ x : M, curvatureOperatorLowerBoundAt (I := I) (S.family.metric t0) x
      ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.family.metric t0) x⟩ K) :
    ∀ t : Real, t ∈ Set.Icc t0 (t0 + T) -> ∀ x : M,
      -6 * K / (1 + 4 * K * (t - t0)) ≤ S.scalar t x := by
  intro t ht x
  by_cases hT0 : T = 0
  · subst hT0
    have ht_eq : t = t0 := by
      nlinarith [ht.1, ht.2]
    rw [ht_eq]
    have hinit_bound := scalar_curvature_initial_lower_bound
      (I := I) (M := M) S hdim hinit x
    have hden : 1 + 4 * K * (t0 - t0) = 1 := by
      rw [sub_self, mul_zero, add_zero]
    rw [hden, div_one]
    exact hinit_bound
  · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
    exact scalar_curvature_lower_bound (I := I) (M := M) S hS hK hTpos
      hdim hslab hregular hinit t ht x

omit [SigmaCompactSpace M] in
theorem scalar_curvature_lower_bound_k_one
    [CompactSpace M] [I.Boundaryless]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    {t0 T : Real} (hT : 0 < T)
    (hdim : Module.finrank Real E = 3)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hregular : ∀ t : Real, t ∈ Set.Icc t0 (t0 + T) -> t0 < t -> t ∈ D.regular)
    (hinit : ∀ x : M, curvatureOperatorLowerBoundAt (I := I) (S.family.metric t0) x
      ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.family.metric t0) x⟩ 1) :
    ∀ t : Real, t ∈ Set.Icc t0 (t0 + T) -> ∀ x : M,
      -6 / (1 + 4 * (t - t0)) ≤ S.scalar t x := by
  intro t ht x
  have hmain := scalar_curvature_lower_bound (I := I) (M := M) S hS
    (by norm_num : 0 < (1 : Real)) hT hdim hslab hregular hinit t ht x
  norm_num at hmain ⊢
  simpa [one_mul] using hmain

omit [SigmaCompactSpace M] in
theorem scalar_curvature_lower_bound_k_one_compact_flow
    [CompactSpace M] [I.Boundaryless]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    {t0 T : Real} (hT : 0 ≤ T)
    (hdim : Module.finrank Real E = 3)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hregular : ∀ t : Real, t ∈ Set.Icc t0 (t0 + T) -> t0 < t -> t ∈ D.regular)
    (hinit : ∀ x : M, curvatureOperatorLowerBoundAt (I := I) (S.family.metric t0) x
      ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.family.metric t0) x⟩ 1) :
    ∀ t : Real, t ∈ Set.Icc t0 (t0 + T) -> ∀ x : M,
      -6 / (1 + 4 * (t - t0)) ≤ S.scalar t x := by
  intro t ht x
  have hmain := scalar_curvature_lower_bound_compact_flow
    (I := I) (M := M) S hS (by norm_num : 0 < (1 : Real)) hT
    hdim hslab hregular hinit t ht x
  norm_num at hmain ⊢
  simpa [one_mul] using hmain

def curvatureOperatorRegionPropagationOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (K t0 T : Real) : Prop :=
  ∀ t : Real, t ∈ Set.Icc t0 (t0 + T) → ∀ x : M,
    ∃ basis : Module.Basis (Fin 3) Real (TangentSpace I x),
      ∃ _horth : OrthonormalBasisAt (I := I) (S.base.metric t) x basis,
        curvatureOperatorMatrixAt (I := I) x basis
            ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (S.base.metric t) x⟩ ∈
          hamiltonIveyConvexMatrixRegion K (t - t0)

omit [SigmaCompactSpace M] in
theorem curvatureOperatorRegionPropagationOn_initial
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t0 K : Real} (hK : 0 < K)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M, curvatureOperatorLowerBoundAt (I := I) (S.base.metric t0) x
      ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t0) x⟩ K) :
    curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 0 := by
  intro t ht x
  have ht_eq : t = t0 := by
    rw [Set.mem_Icc] at ht
    nlinarith [ht.1, ht.2]
  subst t
  have hdimT : Module.finrank Real (TangentSpace I x) = 3 := by
    calc
      Module.finrank Real (TangentSpace I x) = Module.finrank Real E := rfl
      _ = 3 := hdim
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) (S.base.metric t0) x hdimT
  refine ⟨basis, horth, ?_⟩
  simpa using curvatureOperatorMatrixAt_initial_mem_hamiltonIveyConvexMatrixRegion
    (I := I) (M := M) S hK basis horth (hinit x)

omit [SigmaCompactSpace M] in
theorem scalar_curvature_lower_and_negative_barrier_of_curvatureOperatorRegionPropagationOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t0 T K : Real}
    (hprop : curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 T) :
    (∀ t : Real, t ∈ Set.Icc t0 (t0 + T) → ∀ x : M,
      -6 * K / (1 + 4 * K * (t - t0)) ≤ S.scalar t x) ∧
    (∀ t : Real, t ∈ Set.Icc t0 (t0 + T) → ∀ x : M,
      leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ < 0 →
        S.scalar t x ≥
          2 * (-leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
            ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (S.base.metric t) x⟩) *
            (Real.log ((-leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
              ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (S.base.metric t) x⟩) / K) +
              Real.log (1 + 2 * K * (t - t0)) - 3)) := by
  constructor
  · intro t ht x
    rcases hprop t ht x with ⟨basis, horth, hmem⟩
    let A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩
    rcases hmem with ⟨hM, hbar⟩
    rw [DifferentialGeometry.Analysis.Convex.minimumRayleighQuotient3_eq_min_eigenvalue hM] at hbar
    have htrace := curvatureOperatorMatrixAt_trace_eq_sum_orderedSectionalCurvaturesAt
      (I := I) x basis A
    have hscalar := scalar_eq_two_mul_sum_orderedSectionalCurvaturesAt
      (I := I) (M := M) S basis horth
    have hsum : S.scalar t x / 2 = ∑ i : Fin 3, orderedSectionalCurvaturesAt (I := I) x basis A i := by
      nlinarith
    have hscalar_min :
        scalarSectionalLowerBarrier3 K (t - t0) ≤ S.scalar t x / 2 := by
      have hbar_trace : hamiltonIveyConvexBarrier K (t - t0)
          (pinchHeight3 (orderedSectionalCurvaturesAt (I := I) x basis A 2)) ≤
          (curvatureOperatorMatrixAt (I := I) x basis A).trace := by
        have heigen : hM.eigenvalues₀ 2 =
            orderedSectionalCurvaturesAt (I := I) x basis A 2 := by
          unfold orderedSectionalCurvaturesAt A
          rfl
        rw [heigen] at hbar
        simpa only [A, pinchHeight3] using hbar
      have hbar_sum : hamiltonIveyConvexBarrier K (t - t0)
          (pinchHeight3 (orderedSectionalCurvaturesAt (I := I) x basis A 2)) ≤
          ∑ i : Fin 3, orderedSectionalCurvaturesAt (I := I) x basis A i := by
        simpa [htrace] using hbar_trace
      have hbar' : hamiltonIveyConvexBarrier K (t - t0)
          (pinchHeight3 (orderedSectionalCurvaturesAt (I := I) x basis A 2)) ≤
          S.scalar t x / 2 := by
        nlinarith [hbar_sum, hsum]
      exact (scalarSectionalLowerBarrier3_le_hamiltonIveyConvexBarrier K (t - t0)
        (pinchHeight3 (orderedSectionalCurvaturesAt (I := I) x basis A 2))).trans hbar'
    unfold scalarSectionalLowerBarrier3 at hscalar_min
    have hmul := mul_le_mul_of_nonneg_left hscalar_min (by norm_num : 0 ≤ (2 : Real))
    have hcalc : 2 * (S.scalar t x / 2) = S.scalar t x := by ring
    have hcalc₂ : 2 * (-3 * K / (1 + 4 * K * (t - t0))) =
        -6 * K / (1 + 4 * K * (t - t0)) := by ring
    nlinarith [hmul, hcalc, hcalc₂]
  · intro t ht x hneg
    rcases hprop t ht x with ⟨basis, horth, hmem⟩
    let A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩
    rcases hmem with ⟨hM, hbar⟩
    rw [DifferentialGeometry.Analysis.Convex.minimumRayleighQuotient3_eq_min_eigenvalue hM] at hbar
    have htrace := curvatureOperatorMatrixAt_trace_eq_sum_orderedSectionalCurvaturesAt
      (I := I) x basis A
    have hscalar := scalar_eq_two_mul_sum_orderedSectionalCurvaturesAt
      (I := I) (M := M) S basis horth
    have hbar' : hamiltonIveyConvexBarrier K (t - t0)
        (pinchHeight3 (orderedSectionalCurvaturesAt (I := I) x basis A 2)) ≤
        S.scalar t x / 2 := by
      have hbar_ordered : hamiltonIveyConvexBarrier K (t - t0)
          (pinchHeight3 (orderedSectionalCurvaturesAt (I := I) x basis A 2)) ≤
          (curvatureOperatorMatrixAt (I := I) x basis A).trace := by
        have heigen : hM.eigenvalues₀ 2 =
            orderedSectionalCurvaturesAt (I := I) x basis A 2 := by
          unfold orderedSectionalCurvaturesAt A
          rfl
        rw [heigen] at hbar
        simpa only [A, pinchHeight3] using hbar
      have hbar_trace : hamiltonIveyConvexBarrier K (t - t0)
          (pinchHeight3 (orderedSectionalCurvaturesAt (I := I) x basis A 2)) ≤
          ∑ i : Fin 3, orderedSectionalCurvaturesAt (I := I) x basis A i := by
        simpa [htrace] using hbar_ordered
      nlinarith [hbar_trace, hscalar]
    have hνeq :
        leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x A =
          orderedSectionalCurvaturesAt (I := I) x basis A 2 :=
      leastCurvatureOperatorEigenvalueAt_eq_sectionalMin
        (I := I) (S.base.metric t) x basis horth A
    have hsectionalNeg : orderedSectionalCurvaturesAt (I := I) x basis A 2 < 0 := by
      rw [← hνeq]
      simpa [A] using hneg
    have hmain := scalar_ge_two_mul_negative_sectional_of_convex_barrier
      (I := I) (M := M) S basis horth hsectionalNeg hbar'
    simpa [A, hνeq] using hmain

omit [SigmaCompactSpace M] in
theorem hamilton_ivey_pinching_of_curvatureOperatorRegionPropagationOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t0 T K : Real}
    (hprop : curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 T) :
    (∀ t : Real, t ∈ Set.Icc t0 (t0 + T) → ∀ x : M,
      -6 * K / (1 + 4 * K * (t - t0)) ≤ S.scalar t x) ∧
    (∀ t : Real, t ∈ Set.Icc t0 (t0 + T) → ∀ x : M,
      leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ < 0 →
        S.scalar t x ≥
          2 * (-leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
            ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (S.base.metric t) x⟩) *
            (Real.log ((-leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
              ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (S.base.metric t) x⟩) / K) +
              Real.log (1 + 2 * K * (t - t0)) - 3)) :=
  scalar_curvature_lower_and_negative_barrier_of_curvatureOperatorRegionPropagationOn
    (I := I) (M := M) S hprop

omit [SigmaCompactSpace M] in
theorem hamilton_ivey_asymptotic_pinching_of_curvatureOperatorRegionPropagationOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t0 T K δ : Real} (hK : 0 < K) (hδ : 0 < δ)
    (hprop : curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 T) :
    ∀ t : Real, t ∈ Set.Icc t0 (t0 + T) → ∀ x : M,
      pinchHeight3 (leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩) ≤
        δ * S.scalar t x +
          2 * δ * K * Real.exp (2 + (2 * δ)⁻¹) / (1 + 2 * K * (t - t0)) := by
  intro t ht x
  rcases hprop t ht x with ⟨basis, horth, hmem⟩
  let A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t) x⟩
  rcases hmem with ⟨hM, hbar⟩
  rw [DifferentialGeometry.Analysis.Convex.minimumRayleighQuotient3_eq_min_eigenvalue hM] at hbar
  have htrace := curvatureOperatorMatrixAt_trace_eq_sum_orderedSectionalCurvaturesAt
    (I := I) x basis A
  have hscalar := scalar_eq_two_mul_sum_orderedSectionalCurvaturesAt
    (I := I) (M := M) S basis horth
  have hbar_ordered : hamiltonIveyConvexBarrier K (t - t0)
      (pinchHeight3 (orderedSectionalCurvaturesAt (I := I) x basis A 2)) ≤
      (curvatureOperatorMatrixAt (I := I) x basis A).trace := by
    have heigen : hM.eigenvalues₀ 2 =
        orderedSectionalCurvaturesAt (I := I) x basis A 2 := by
      unfold orderedSectionalCurvaturesAt A
      rfl
    rw [heigen] at hbar
    simpa only [A, pinchHeight3] using hbar
  have hbar_trace : hamiltonIveyConvexBarrier K (t - t0)
      (pinchHeight3 (orderedSectionalCurvaturesAt (I := I) x basis A 2)) ≤
      ∑ i : Fin 3, orderedSectionalCurvaturesAt (I := I) x basis A i := by
    simpa [htrace] using hbar_ordered
  have hconv : hamiltonIveyConvexBarrier K (t - t0)
      (pinchHeight3 (orderedSectionalCurvaturesAt (I := I) x basis A 2)) ≤
      S.scalar t x / 2 := by
    nlinarith [hbar_trace, hscalar]
  have hνeq :
      leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x A =
        orderedSectionalCurvaturesAt (I := I) x basis A 2 :=
    leastCurvatureOperatorEigenvalueAt_eq_sectionalMin
      (I := I) (S.base.metric t) x basis horth A
  have hbarrier : hamiltonIveyBarrier K (t - t0)
      (pinchHeight3 (leastCurvatureOperatorEigenvalueAt (I := I)
        (S.base.metric t) x A)) ≤
      S.scalar t x / 2 := by
    have hle := hamiltonIveyBarrier_le_hamiltonIveyConvexBarrier K (t - t0)
      (pinchHeight3 (leastCurvatureOperatorEigenvalueAt (I := I)
        (S.base.metric t) x A))
    have hle' : hamiltonIveyBarrier K (t - t0)
        (pinchHeight3 (orderedSectionalCurvaturesAt (I := I) x basis A 2)) ≤
        hamiltonIveyConvexBarrier K (t - t0)
          (pinchHeight3 (orderedSectionalCurvaturesAt (I := I) x basis A 2)) := by
      simpa [hνeq] using hle
    simpa [hνeq] using hle'.trans hconv
  have hτ : 0 ≤ t - t0 := by linarith [ht.1]
  simpa [A] using sectional_curvature_asymptotic_pinching_of_barrier
    (I := I) (M := M) S (K := K) (δ := δ) (ν :=
      leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x A)
      hK hδ hτ hbarrier

omit [SigmaCompactSpace M] in
theorem hamilton_ivey_pinching_k_one_of_curvatureOperatorRegionPropagationOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t0 T : Real}
    (hprop : curvatureOperatorRegionPropagationOn (I := I) (M := M) S 1 t0 T) :
    (∀ t : Real, t ∈ Set.Icc t0 (t0 + T) → ∀ x : M,
      -6 / (1 + 4 * (t - t0)) ≤ S.scalar t x) ∧
    (∀ t : Real, t ∈ Set.Icc t0 (t0 + T) → ∀ x : M,
      leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ < 0 →
        S.scalar t x ≥
          2 * (-leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
            ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (S.base.metric t) x⟩) *
            (Real.log (-leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
              ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (S.base.metric t) x⟩) +
              Real.log (1 + 2 * (t - t0)) - 3)) := by
  have hmain := hamilton_ivey_pinching_of_curvatureOperatorRegionPropagationOn
    (I := I) (M := M) S (K := 1) hprop
  constructor
  · intro t ht x
    have h := hmain.1 t ht x
    norm_num at h ⊢
    simpa [one_mul] using h
  · intro t ht x hneg
    have h := hmain.2 t ht x hneg
    norm_num at h ⊢
    simpa [one_mul] using h

omit [SigmaCompactSpace M] in
theorem hamilton_ivey_pinching_initial
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t0 K : Real} (hK : 0 < K)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M, curvatureOperatorLowerBoundAt (I := I) (S.base.metric t0) x
      ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t0) x⟩ K) :
    (∀ x : M, -6 * K ≤ S.scalar t0 x) ∧
    (∀ x : M,
      leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t0) x
          ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t0) x⟩ < 0 →
        S.scalar t0 x ≥
          2 * (-leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t0) x
            ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (S.base.metric t0) x⟩) *
            (Real.log ((-leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t0) x
              ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (S.base.metric t0) x⟩) / K) -
              3)) := by
  have hprop := curvatureOperatorRegionPropagationOn_initial
    (I := I) (M := M) S hK hdim hinit
  have hmain := hamilton_ivey_pinching_of_curvatureOperatorRegionPropagationOn
    (I := I) (M := M) S hprop
  constructor
  · intro x
    have h := hmain.1 t0 (by rw [Set.mem_Icc]; constructor <;> linarith) x
    have hτ : t0 - t0 = 0 := by ring
    rw [hτ] at h
    norm_num at h
    simpa [one_div] using h
  · intro x hneg
    have h := hmain.2 t0 (by rw [Set.mem_Icc]; constructor <;> linarith) x hneg
    have hτ : t0 - t0 = 0 := by ring
    rw [hτ] at h
    norm_num at h
    simpa [one_div] using h


omit [SigmaCompactSpace M] in
theorem hamilton_ivey_pinching_initial_k_one
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t0 : Real}
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M, curvatureOperatorLowerBoundAt (I := I) (S.base.metric t0) x
      ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t0) x⟩ 1) :
    (∀ x : M, -6 ≤ S.scalar t0 x) ∧
    (∀ x : M,
      leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t0) x
          ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t0) x⟩ < 0 →
        S.scalar t0 x ≥
          2 * (-leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t0) x
            ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (S.base.metric t0) x⟩) *
            (Real.log (-leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t0) x
              ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (S.base.metric t0) x⟩) - 3)) := by
  have hmain := hamilton_ivey_pinching_initial
    (I := I) (M := M) S (by norm_num : 0 < (1 : Real)) hdim hinit
  constructor
  · intro x
    have h := hmain.1 x
    norm_num at h ⊢
    simpa [one_mul] using h
  · intro x hneg
    have h := hmain.2 x hneg
    norm_num at h ⊢
    simpa [one_mul] using h


omit [SigmaCompactSpace M] in
theorem hamilton_ivey_asymptotic_pinching_initial
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t0 K δ : Real} (hK : 0 < K) (hδ : 0 < δ)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M, curvatureOperatorLowerBoundAt (I := I) (S.base.metric t0) x
      ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t0) x⟩ K) :
    ∀ x : M,
      pinchHeight3 (leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t0) x
        ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t0) x⟩) ≤
        δ * S.scalar t0 x + 2 * δ * K * Real.exp (2 + (2 * δ)⁻¹) := by
  have hprop := curvatureOperatorRegionPropagationOn_initial
    (I := I) (M := M) S hK hdim hinit
  have hmain := hamilton_ivey_asymptotic_pinching_of_curvatureOperatorRegionPropagationOn
    (I := I) (M := M) S hK hδ hprop
  intro x
  simpa using hmain t0 (by rw [Set.mem_Icc]; constructor <;> linarith) x


end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/Pinching.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/RegionTransfer.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
variable [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem curvatureOperatorRegionPropagationOn_of_fiberRegion_mem
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
        movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    {K : ℝ}
    (hC : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M,
      uhlenbeckPulledRm04At S basisAt iota t x ∈
        fiberHamiltonIveyRegion basisAt K t x) :
    ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M,
      ∃ basis : Module.Basis (Fin 3) Real (TangentSpace I x),
        ∃ _horth : OrthonormalBasisAt (I := I) (S.base.metric t) x basis,
          curvatureOperatorMatrixAt (I := I) x basis
              ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (S.base.metric t) x⟩ ∈
            hamiltonIveyConvexMatrixRegion K t := by
  intro t ht x
  let moving : Module.Basis (Fin 3) Real (TangentSpace I x) :=
    uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x
  have hmovingOrth : OrthonormalBasisAt (I := I) (S.base.metric t) x moving :=
    uhlenbeckMovingBasis_orthonormalBasisAt (I := I) (M := M) hT S basisAt iota hiota0 hgram x
      (horth0 x) ht
  have hA : uhlenbeckPulledRm04At S basisAt iota t x ∈
      fiberHamiltonIveyRegion basisAt K t x := hC t ht x
  rcases hA with ⟨hAlg, hmat⟩
  have hwitness : ∀ (h h' : uhlenbeckPulledRm04At S basisAt iota t x ∈
        algebraicCurvatureTensorSubmodule (I := I) (M := M) x),
      curvatureOperatorMatrixAt (I := I) x (basisAt x)
          ⟨uhlenbeckPulledRm04At S basisAt iota t x, h⟩ =
        curvatureOperatorMatrixAt (I := I) x (basisAt x)
          ⟨uhlenbeckPulledRm04At S basisAt iota t x, h'⟩ := by
    intro h h'
    ext i j
    rfl
  have hmat' : curvatureOperatorMatrixAt (I := I) x (basisAt x)
        ⟨uhlenbeckPulledRm04At S basisAt iota t x,
          uhlenbeckPulledRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (M := M) S basisAt iota t x⟩ ∈
      hamiltonIveyConvexMatrixRegion K t := by
    rwa [hwitness hAlg (uhlenbeckPulledRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (M := M) S basisAt iota t x)] at hmat
  have htransfer := curvatureOperatorMatrixAt_pulledTensor_eq_original_moving
    (I := I) (M := M) hT S basisAt iota hiota0 hgram ht x
  have hmat'' : curvatureOperatorMatrixAt (I := I) x moving
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩ ∈
      hamiltonIveyConvexMatrixRegion K t := by
    rw [← htransfer]
    exact hmat'
  exact ⟨moving, hmovingOrth, hmat''⟩


omit [SigmaCompactSpace M] in
theorem uhlenbeckPulledRm04At_initial_mem_fiberHamiltonIveyRegion
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    {K : ℝ} (hK : 0 < K) (x : M)
    (hinit : curvatureOperatorLowerBoundAt (I := I) (S.base.metric 0) x
      ⟨S.base.rm04 0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric 0) x⟩ K) :
    uhlenbeckPulledRm04At S basisAt iota 0 x ∈
      fiberHamiltonIveyRegion basisAt K 0 x := by
  have hzero : uhlenbeckPulledRm04At S basisAt iota 0 x = S.base.rm04 0 x :=
    uhlenbeckPulledRm04At_zero_eq_rm04 S basisAt iota hiota0 x
  rw [hzero]
  refine ⟨metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (S.base.metric 0) x, ?_⟩
  exact curvatureOperatorMatrixAt_initial_mem_hamiltonIveyConvexMatrixRegion
    (I := I) (M := M) S hK (basisAt x) (horth0 x) hinit


omit [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma curvatureOperatorMatrixAt_independent_of_membership
    (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (A : Tensor04At (I := I) (M := M) x)
    (h h' : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    curvatureOperatorMatrixAt (I := I) x basis ⟨A, h⟩ =
      curvatureOperatorMatrixAt (I := I) x basis ⟨A, h'⟩ := by
  ext i j
  rfl

omit [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] in
theorem curvatureOperatorRegionPropagationOn_timeShift
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {K t0 T : ℝ} :
    curvatureOperatorRegionPropagationOn (I := I) (M := M) (S.timeShift t0) K 0 T →
      curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 T := by
  intro hprop t ht x
  rcases hprop (t - t0) (by
    rw [Set.mem_Icc] at ht ⊢
    constructor <;> linarith) x with ⟨basis, horth, hmem⟩
  refine ⟨basis, ?_, ?_⟩
  · simpa [SolutionOn.timeShift, SolutionFamily.timeShift] using horth
  · have hrm_shift : (S.timeShift t0).base.rm04 (t - t0) x = S.base.rm04 t x := by
      simp [SolutionOn.timeShift, SolutionFamily.timeShift, SolutionFamily.rm04,
        show (t - t0) + t0 = t by ring]
    have hmem' : curvatureOperatorMatrixAt (I := I) x basis
        ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t) x⟩ ∈
        hamiltonIveyConvexMatrixRegion K (t - t0) := by
      have hsub : (⟨(S.timeShift t0).base.rm04 (t - t0) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I)
              ((S.timeShift t0).base.metric (t - t0)) x⟩ :
            algebraicCurvatureTensorSubmodule (I := I) (M := M) x) =
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ := by
        apply Subtype.ext
        exact hrm_shift
      have hmatEq : curvatureOperatorMatrixAt (I := I) x basis
            ⟨(S.timeShift t0).base.rm04 (t - t0) x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I)
                ((S.timeShift t0).base.metric (t - t0)) x⟩ =
          curvatureOperatorMatrixAt (I := I) x basis
            ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (S.base.metric t) x⟩ := by
        rw [hsub]
      have hmemAt : curvatureOperatorMatrixAt (I := I) x basis
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ ∈
          hamiltonIveyConvexMatrixRegion K ((t - t0) - 0) := by
        rw [hmatEq] at hmem
        exact hmem
      rwa [show (t - t0) - 0 = t - t0 by ring] at hmemAt
    exact hmem'

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/RegionTransfer.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/MaximumPrinciple.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Set Filter
open DifferentialGeometry.Analysis.Convex
open DifferentialGeometry.Analysis.InnerProductSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators
open scoped Matrix.Norms.Frobenius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
variable [SigmaCompactSpace M] [T2Space M]

section IntrinsicRegionData

variable {T : ℝ} (hT : 0 < T)

private noncomputable def regionProjMatrix
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (ν : Tensor04At (I := I) (M := M) x) : Matrix (Fin 3) (Fin 3) Real :=
  curvatureOperatorMatrixAt (I := I) x basis (algebraicCurvatureTensorProjection (I := I) g x ν)

private noncomputable def regionSupport
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K τ : ℝ) (x : M) (ν : Tensor04At (I := I) (M := M) x) : ℝ :=
  4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ
    (matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x) ν))

private noncomputable def regionSupportDeriv
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {K : ℝ} (hK : 0 < K) (τ : ℝ) (x : M)
    (ν : Tensor04At (I := I) (M := M) x) : ℝ :=
  4 * hamiltonIveyConvexMatrixRegionSupportDeriv K hK τ
    (matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x) ν))

private noncomputable def regionSource
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (x : M) (p ν : Tensor04At (I := I) (M := M) x) : ℝ :=
  4 * inner ℝ
    (hamiltonIveyMatrixReactionEuclidean (matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x) p)))
    (matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x) ν))

private def regionNormalDirections
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (x : M) : Set (Tensor04At (I := I) (M := M) x) :=
  {ν | (euclideanMatrixSymmetrization_isHermitian (matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x) ν))).eigenvalues₀ 0 < 0 ∨
    euclideanMatrixSymmetrization (matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x) ν)) = 0}

end IntrinsicRegionData

section RegionMatrixLemmas

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem regionProjMatrix_eq_curvatureOperatorMatrixAt
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    {A : Tensor04At (I := I) (M := M) x}
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    regionProjMatrix (I := I) g basis A =
      curvatureOperatorMatrixAt (I := I) x basis ⟨A, hA⟩ := by
  unfold regionProjMatrix
  have heq : algebraicCurvatureTensorProjection (I := I) g x A = ⟨A, hA⟩ := by
    apply Subtype.ext
    exact algebraicCurvatureTensorProjection_eq_self (I := I) g x hA
  rw [heq]

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem inner0S_eq_four_mul_inner_regionProjMatrix
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    {q : Tensor04At (I := I) (M := M) x}
    (hq : q ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (ν : Tensor04At (I := I) (M := M) x) :
    inner0S (I := I) g x 4 q ν =
      4 * inner ℝ (matrixToEuclidean (regionProjMatrix (I := I) g basis ν))
        (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x basis ⟨q, hq⟩)) := by
  have hpq := algebraicCurvatureTensorProjection_inner (I := I) g x ν ⟨q, hq⟩
  let pν : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    algebraicCurvatureTensorProjection (I := I) g x ν
  have h4 : inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) q =
      4 * inner ℝ (matrixToEuclidean (regionProjMatrix (I := I) g basis ν))
        (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x basis ⟨q, hq⟩)) := by
    have hmain := inner0S_algebraic_eq_four_mul_matrixInner (I := I) g x basis horth pν ⟨q, hq⟩
    rw [tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt,
      tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt] at hmain
    have hreg : regionProjMatrix (I := I) g basis ν =
        curvatureOperatorMatrixAt (I := I) x basis pν := by
      rfl
    rw [hreg]
    exact hmain
  calc
    inner0S (I := I) g x 4 q ν
        = inner0S (I := I) g x 4 q (pν : Tensor04At (I := I) (M := M) x) := by
          rw [inner0S, inner0S]
          rw [MetricFiberData.inner_comm (tensor0SMetricData (I := I) g x 4) q ν]
          rw [MetricFiberData.inner_comm (tensor0SMetricData (I := I) g x 4) q (pν : Tensor04At (I := I) (M := M) x)]
          simpa [pν, inner0S] using hpq.symm
    _ = inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) q := by
          rw [inner0S, inner0S]
          exact MetricFiberData.inner_comm (tensor0SMetricData (I := I) g x 4) q (pν : Tensor04At (I := I) (M := M) x)
    _ = 4 * inner ℝ (matrixToEuclidean (regionProjMatrix (I := I) g basis ν))
        (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x basis ⟨q, hq⟩)) := by
          simpa [pν, regionProjMatrix] using h4

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem regionSupport_eq_of_mem_algebraic
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K τ : ℝ) (x : M) {ν : Tensor04At (I := I) (M := M) x}
    (hν : ν ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    regionSupport (I := I) g basisAt K τ x ν =
      4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ
        (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, hν⟩)) := by
  unfold regionSupport
  refine congrArg (fun y : ℝ => 4 * y) ?_
  refine congrArg (hamiltonIveyConvexMatrixRegionSupportEuclidean K τ) ?_
  rw [regionProjMatrix_eq_curvatureOperatorMatrixAt (I := I) g (basisAt x) hν]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem fiberHamiltonIveySupport_eq_of_mem_algebraic
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K τ : ℝ) (x : M) {ν : Tensor04At (I := I) (M := M) x}
    (hν : ν ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    fiberHamiltonIveySupport basisAt K τ x ν =
      4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ
        (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, hν⟩)) := by
  unfold fiberHamiltonIveySupport
  rw [dite_eq_left hν]

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem regionSupport_eq_fiberHamiltonIveySupport_of_mem_algebraic
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K τ : ℝ) (x : M) {ν : Tensor04At (I := I) (M := M) x}
    (hν : ν ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    regionSupport (I := I) g basisAt K τ x ν =
      fiberHamiltonIveySupport basisAt K τ x ν := by
  rw [regionSupport_eq_of_mem_algebraic (I := I) g basisAt K τ x hν,
    fiberHamiltonIveySupport_eq_of_mem_algebraic (I := I) basisAt K τ x hν]

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem mem_regionNormalDirections_iff_mem_fiberNormalDirections
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (x : M) {ν : Tensor04At (I := I) (M := M) x}
    (hν : ν ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    ν ∈ regionNormalDirections (I := I) g basisAt x ↔
      ν ∈ fiberHamiltonIveyNormalDirections basisAt x := by
  constructor
  · intro h
    rw [fiberHamiltonIveyNormalDirections]
    simp only [Set.mem_ofPred_eq]
    refine ⟨hν, ?_⟩
    rcases h with hlt | hz
    · left
      simpa [regionProjMatrix_eq_curvatureOperatorMatrixAt (I := I) g (basisAt x) hν] using hlt
    · right
      simpa [regionProjMatrix_eq_curvatureOperatorMatrixAt (I := I) g (basisAt x) hν] using hz
  · intro h
    rw [fiberHamiltonIveyNormalDirections] at h
    simp only [Set.mem_ofPred_eq] at h
    rcases h with ⟨hν', hlt⟩
    rw [regionNormalDirections]
    simp only [Set.mem_ofPred_eq]
    rcases hlt with hlt | hz
    · left
      have hw : curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, hν'⟩ =
          curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, hν⟩ := by
        apply curvatureOperatorMatrixAt_independent_of_membership
      simpa [hw, regionProjMatrix_eq_curvatureOperatorMatrixAt (I := I) g (basisAt x) hν] using hlt
    · right
      have hw : curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, hν'⟩ =
          curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, hν⟩ := by
        apply curvatureOperatorMatrixAt_independent_of_membership
      simpa [hw, regionProjMatrix_eq_curvatureOperatorMatrixAt (I := I) g (basisAt x) hν] using hz

end RegionMatrixLemmas

section RegionCharacterization

omit [CompleteSpace E] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem fiberRegion_mem_iff_forall_normalDirections_of_mem_algebraicCurvatureTensorSubmodule
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) g x (basisAt x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M)
    (p : Tensor04At (I := I) (M := M) x)
    (hp : p ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    p ∈ fiberHamiltonIveyRegion basisAt K τ x ↔
      ∀ ν : Tensor04At (I := I) (M := M) x,
        ν ∈ regionNormalDirections (I := I) g basisAt x →
          inner0S (I := I) g x 4 ν p ≤ regionSupport (I := I) g basisAt K τ x ν := by
  constructor
  · intro hpC ν hν
    let w : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
      matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x) ν)
    have hinner : inner0S (I := I) g x 4 ν p =
        4 * inner ℝ w (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨p, hp⟩)) := by
      calc
        inner0S (I := I) g x 4 ν p = inner0S (I := I) g x 4 p ν := by
          exact inner0S_symm (I := I) (s := 4) g x ν p
        _ = 4 * inner ℝ w (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨p, hp⟩)) := by
          simpa [w] using (inner0S_eq_four_mul_inner_regionProjMatrix (I := I) g x (basisAt x) (horth0 x) hp ν)
    have hsupport : regionSupport (I := I) g basisAt K τ x ν =
        4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ w := by
      rfl
    have hwfs : w ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
      rw [mem_finiteSupportDirections_hamiltonIvey_region_iff hK hτ w]
      exact hν
    rcases hpC with ⟨hAlg, hmat⟩
    have hpmat : matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨p, hp⟩) ∈
        hamiltonIveyConvexMatrixRegionEuclidean K τ := by
      rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff]
      have hw : curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨p, hAlg⟩ =
          curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨p, hp⟩ := by
        apply curvatureOperatorMatrixAt_independent_of_membership
      rwa [hw]
    have hmain := (hamiltonIveyConvexMatrixRegionEuclidean_mem_iff_forall_support_le hK hτ
      (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨p, hp⟩))).mp
      hpmat w hwfs
    calc
      inner0S (I := I) g x 4 ν p
          = 4 * inner ℝ w (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨p, hp⟩)) := hinner
      _ ≤ 4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ w := by
            nlinarith [hmain]
      _ = regionSupport (I := I) g basisAt K τ x ν := hsupport.symm
  · intro hle
    have hback := (fiberHamiltonIveyRegion_mem_iff_forall_support_le (I := I) g basisAt horth0 hK hτ x p hp).mpr
    apply hback
    intro ν hν
    rcases hν with ⟨hνalg, hc⟩
    have hνN : ν ∈ regionNormalDirections (I := I) g basisAt x := by
      exact (mem_regionNormalDirections_iff_mem_fiberNormalDirections (I := I) g basisAt x hνalg).mpr ⟨hνalg, hc⟩
    have hle' := hle ν hνN
    have hsup : regionSupport (I := I) g basisAt K τ x ν =
        fiberHamiltonIveySupport basisAt K τ x ν := by
      exact regionSupport_eq_fiberHamiltonIveySupport_of_mem_algebraic (I := I) g basisAt K τ x hνalg
    rw [inner0S_symm (I := I) (s := 4) g x ν p] at hle'
    rw [← hsup]
    exact hle'

omit [CompleteSpace E] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem regionSupport_eq_sSup
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) g x (basisAt x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M)
    {ν : Tensor04At (I := I) (M := M) x}
    (hν : ν ∈ regionNormalDirections (I := I) g basisAt x) :
    regionSupport (I := I) g basisAt K τ x ν =
      sSup {r : ℝ | ∃ q : Tensor04At (I := I) (M := M) x,
        q ∈ fiberHamiltonIveyRegion basisAt K τ x ∧ r = inner0S (I := I) g x 4 q ν} := by
  have hν₀alg : (algebraicCurvatureTensorProjection (I := I) g x ν : Tensor04At (I := I) (M := M) x) ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    (algebraicCurvatureTensorProjection (I := I) g x ν).2
  have hreg : regionProjMatrix (I := I) g (basisAt x)
        (algebraicCurvatureTensorProjection (I := I) g x ν : Tensor04At (I := I) (M := M) x) =
      regionProjMatrix (I := I) g (basisAt x) ν := by
    unfold regionProjMatrix
    have hself : algebraicCurvatureTensorProjection (I := I) g x
          (algebraicCurvatureTensorProjection (I := I) g x ν : Tensor04At (I := I) (M := M) x) =
        algebraicCurvatureTensorProjection (I := I) g x ν := by
      apply Subtype.ext
      exact algebraicCurvatureTensorProjection_eq_self (I := I) g x (algebraicCurvatureTensorProjection (I := I) g x ν).2
    rw [hself]
  have hν₀N : (algebraicCurvatureTensorProjection (I := I) g x ν : Tensor04At (I := I) (M := M) x) ∈
      fiberHamiltonIveyNormalDirections basisAt x := by
    exact (mem_regionNormalDirections_iff_mem_fiberNormalDirections (I := I) g basisAt x hν₀alg).mp
      (by
        change
          (euclideanMatrixSymmetrization_isHermitian
            (matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x)
              (algebraicCurvatureTensorProjection (I := I) g x ν)))).eigenvalues₀ 0 < 0 ∨
            euclideanMatrixSymmetrization
              (matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x)
                (algebraicCurvatureTensorProjection (I := I) g x ν))) = 0
        change
          (euclideanMatrixSymmetrization_isHermitian
            (matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x) ν))).eigenvalues₀ 0 < 0 ∨
            euclideanMatrixSymmetrization
              (matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x) ν)) = 0 at hν
        rw [hreg]
        exact hν)
  have hmain := fiberHamiltonIveySupport_eq_sSup (I := I) g basisAt horth0 hK hτ x hν₀N
  have hsup : fiberHamiltonIveySupport basisAt K τ x
        (algebraicCurvatureTensorProjection (I := I) g x ν : Tensor04At (I := I) (M := M) x) =
      regionSupport (I := I) g basisAt K τ x ν := by
    unfold regionSupport fiberHamiltonIveySupport
    rw [dite_eq_left hν₀alg]
    rw [← hreg]
    rw [regionProjMatrix_eq_curvatureOperatorMatrixAt (I := I) g (basisAt x) hν₀alg]
  calc
    regionSupport (I := I) g basisAt K τ x ν
        = fiberHamiltonIveySupport basisAt K τ x
            (algebraicCurvatureTensorProjection (I := I) g x ν : Tensor04At (I := I) (M := M) x) := hsup.symm
    _ = sSup {r : ℝ | ∃ q : Tensor04At (I := I) (M := M) x,
          q ∈ fiberHamiltonIveyRegion basisAt K τ x ∧
            r = inner0S (I := I) g x 4 q (algebraicCurvatureTensorProjection (I := I) g x ν : Tensor04At (I := I) (M := M) x)} := hmain
    _ = sSup {r : ℝ | ∃ q : Tensor04At (I := I) (M := M) x,
          q ∈ fiberHamiltonIveyRegion basisAt K τ x ∧ r = inner0S (I := I) g x 4 q ν} := by
          congr 1
          ext r
          constructor <;> rintro ⟨q, hq, rfl⟩ <;> refine ⟨q, hq, ?_⟩
          · rw [inner0S_symm (I := I) (s := 4) g x q ν]
            rw [inner0S_symm (I := I) (s := 4) g x q
              (algebraicCurvatureTensorProjection (I := I) g x ν : Tensor04At (I := I) (M := M) x)]
            rcases hq with ⟨hqalg, hqmat⟩
            exact algebraicCurvatureTensorProjection_inner (I := I) g x ν ⟨q, hqalg⟩
          · rw [inner0S_symm (I := I) (s := 4) g x q
              (algebraicCurvatureTensorProjection (I := I) g x ν : Tensor04At (I := I) (M := M) x)]
            rw [inner0S_symm (I := I) (s := 4) g x q ν]
            rcases hq with ⟨hqalg, hqmat⟩
            exact (algebraicCurvatureTensorProjection_inner (I := I) g x ν ⟨q, hqalg⟩).symm

omit [CompleteSpace E] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem regionNormalDirections_of_normal
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) g x (basisAt x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M)
    {p : Tensor04At (I := I) (M := M) x}
    (hp : p ∈ fiberHamiltonIveyRegion basisAt K τ x)
    {ν : Tensor04At (I := I) (M := M) x}
    (hnormal : ∀ q : Tensor04At (I := I) (M := M) x,
      q ∈ fiberHamiltonIveyRegion basisAt K τ x → inner0S (I := I) g x 4 ν (q - p) ≤ 0) :
    ν ∈ regionNormalDirections (I := I) g basisAt x := by
  let pν : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    algebraicCurvatureTensorProjection (I := I) g x ν
  have hν₀alg : (pν : Tensor04At (I := I) (M := M) x) ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    pν.2
  have hnormal' : ∀ q : Tensor04At (I := I) (M := M) x,
      q ∈ fiberHamiltonIveyRegion basisAt K τ x → inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (q - p) ≤ 0 := by
    intro q hq
    have h1 := hnormal q hq
    rcases hq with ⟨hqalg, hqmat⟩
    rcases hp with ⟨hpalg, hpmat⟩
    have h2 : inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (q - p) =
        inner0S (I := I) g x 4 ν (q - p) := by
      exact algebraicCurvatureTensorProjection_inner (I := I) g x ν
        ⟨(q - p), Submodule.sub_mem (algebraicCurvatureTensorSubmodule (I := I) (M := M) x) hqalg hpalg⟩
    rwa [h2]
  have hν₀N : (pν : Tensor04At (I := I) (M := M) x) ∈ fiberHamiltonIveyNormalDirections basisAt x :=
    fiberHamiltonIveyRegion_normal (I := I) g basisAt horth0 hK hτ x hν₀alg hnormal'
  have hν₀R : (pν : Tensor04At (I := I) (M := M) x) ∈ regionNormalDirections (I := I) g basisAt x :=
    (mem_regionNormalDirections_iff_mem_fiberNormalDirections (I := I) g basisAt x hν₀alg).mpr hν₀N
  rw [regionNormalDirections] at hν₀R ⊢
  simp only [Set.mem_ofPred_eq] at hν₀R ⊢
  have hreg : regionProjMatrix (I := I) g (basisAt x) (pν : Tensor04At (I := I) (M := M) x) =
      regionProjMatrix (I := I) g (basisAt x) ν := by
    unfold regionProjMatrix
    have hself : algebraicCurvatureTensorProjection (I := I) g x (pν : Tensor04At (I := I) (M := M) x) = pν := by
      apply Subtype.ext
      exact algebraicCurvatureTensorProjection_eq_self (I := I) g x pν.2
    rw [hself]
  simpa [hreg] using hν₀R

end RegionCharacterization

section RegionSupportTime

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem regionSupport_continuousOn_time
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {K T : ℝ} (hK : 0 < K) (x : M) (ν : Tensor04At (I := I) (M := M) x) :
    ContinuousOn (fun τ : ℝ => regionSupport (I := I) g basisAt K τ x ν) (Set.Icc 0 T) := by
  let w : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x) ν)
  by_cases hlt : (euclideanMatrixSymmetrization_isHermitian w).eigenvalues₀ 0 < 0
  · have hmain := hamiltonIveyConvexMatrixRegionSupportEuclidean_continuousOn (K := K) (T := T) hK w hlt
    have hmain4 : ContinuousOn (fun τ : ℝ => 4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ w)
        (Set.Icc 0 T) := hmain.const_mul 4
    have hfun : (fun τ : ℝ => regionSupport (I := I) g basisAt K τ x ν) =
        fun τ : ℝ => 4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ w := by
      funext τ
      simp [regionSupport, w]
    simpa [hfun] using hmain4
  · have hconst : ∀ τ : ℝ, regionSupport (I := I) g basisAt K τ x ν = 0 := by
      intro τ
      unfold regionSupport hamiltonIveyConvexMatrixRegionSupportEuclidean
      rw [ite_eq_right hlt]
      simp
    have hconst0 : (fun τ : ℝ => regionSupport (I := I) g basisAt K τ x ν) =
        fun _ : ℝ => 0 := by
      funext τ
      exact hconst τ
    simpa [hconst0] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Icc 0 T))

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem regionSupport_hasDerivAt_time
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {K : ℝ} (hK : 0 < K) {t : ℝ} (ht : 0 < t) (x : M) (ν : Tensor04At (I := I) (M := M) x) :
    HasDerivAt (fun τ : ℝ => regionSupport (I := I) g basisAt K τ x ν)
      (regionSupportDeriv (I := I) g basisAt hK t x ν) t := by
  let w : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x) ν)
  by_cases hlt : (euclideanMatrixSymmetrization_isHermitian w).eigenvalues₀ 0 < 0
  · have hmain := hamiltonIveyConvexMatrixRegionSupportEuclidean_hasDerivAt hK ht w
    have hmain4 : HasDerivAt (fun τ : ℝ => 4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ w)
        (4 * hamiltonIveyConvexMatrixRegionSupportDeriv K hK t w) t := hmain.const_mul 4
    have hfun : (fun τ : ℝ => regionSupport (I := I) g basisAt K τ x ν) =
        fun τ : ℝ => 4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ w := by
      funext τ
      simp [regionSupport, w]
    have hmain4' : HasDerivAt (fun τ : ℝ => regionSupport (I := I) g basisAt K τ x ν)
        (4 * hamiltonIveyConvexMatrixRegionSupportDeriv K hK t w) t := by
      simpa [hfun] using hmain4
    simpa [regionSupportDeriv, w] using hmain4'
  · have hnot : ¬ (euclideanMatrixSymmetrization_isHermitian w).eigenvalues₀ 0 < 0 := hlt
    have hconst : ∀ τ : ℝ, regionSupport (I := I) g basisAt K τ x ν = 0 := by
      intro τ
      unfold regionSupport hamiltonIveyConvexMatrixRegionSupportEuclidean
      rw [ite_eq_right hlt]
      simp
    have hmain : HasDerivAt (fun τ : ℝ => regionSupport (I := I) g basisAt K τ x ν) 0 t := by
      simpa [hconst] using (hasDerivAt_const (x := t) (c := (0 : ℝ)))
    have hz : regionSupportDeriv (I := I) g basisAt hK t x ν = 0 := by
      unfold regionSupportDeriv hamiltonIveyConvexMatrixRegionSupportDeriv
      rw [ite_eq_right hnot]
      simp
    simpa [hz] using hmain

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem regionSource_le_regionSupportDeriv_of_tangent
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) g x (basisAt x))
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (x : M)
    {p ν : Tensor04At (I := I) (M := M) x}
    (hp : p ∈ fiberHamiltonIveyRegion basisAt K t x)
    (hν : ν ∈ regionNormalDirections (I := I) g basisAt x)
    (htangent : regionSupport (I := I) g basisAt K t x ν = inner0S (I := I) g x 4 ν p) :
    regionSource (I := I) g basisAt x p ν ≤
      regionSupportDeriv (I := I) g basisAt hK t x ν := by
  rcases hp with ⟨hpalg, hpmat⟩
  let w : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x) ν)
  let A : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨p, hpalg⟩)
  have hA : A ∈ hamiltonIveyConvexMatrixRegionEuclidean K t := by
    rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff]
    simpa [A, euclideanToMatrix_matrixToEuclidean] using hpmat
  have hinner : inner0S (I := I) g x 4 ν p = 4 * inner ℝ w A := by
    calc
      inner0S (I := I) g x 4 ν p = inner0S (I := I) g x 4 p ν := by
        exact inner0S_symm (I := I) (s := 4) g x ν p
      _ = 4 * inner ℝ (matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x) ν))
          (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨p, hpalg⟩)) := by
        exact inner0S_eq_four_mul_inner_regionProjMatrix (I := I) g x (basisAt x) (horth0 x) hpalg ν
  have hsupport : regionSupport (I := I) g basisAt K t x ν = 4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K t w := by
    rfl
  have htouching : hamiltonIveyConvexMatrixRegionSupportEuclidean K t w = inner ℝ w A := by
    have h4 : 4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K t w = 4 * inner ℝ w A := by
      rw [← hsupport, ← hinner]
      exact htangent
    nlinarith
  rcases hν with hlt | hz
  · have hmain := hamiltonIveyConvexMatrixRegionSupportEuclidean_reaction_le_deriv hK (le_of_lt ht) w hlt A hA htouching
      (hamiltonIveyConvexMatrixRegionSupportDeriv K hK t w)
      (hamiltonIveyConvexMatrixRegionSupportEuclidean_hasDerivAt hK ht w)
    have hsource : regionSource (I := I) g basisAt x p ν =
        4 * inner ℝ (hamiltonIveyMatrixReactionEuclidean A) w := by
      unfold regionSource
      rw [regionProjMatrix_eq_curvatureOperatorMatrixAt (I := I) g (basisAt x) hpalg]
    have hderiv : regionSupportDeriv (I := I) g basisAt hK t x ν =
        4 * hamiltonIveyConvexMatrixRegionSupportDeriv K hK t w := by
      rfl
    rw [hsource, hderiv]
    exact mul_le_mul_of_nonneg_left hmain (by norm_num)
  · have hsymm0 : euclideanMatrixSymmetrization w = 0 := by
      change euclideanMatrixSymmetrization (matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x) ν)) = 0
      exact hz
    have hw0 : w = 0 := by
      have hwreg : euclideanToMatrix w = regionProjMatrix (I := I) g (basisAt x) ν := by
        rw [euclideanToMatrix_matrixToEuclidean]
      have hM : (euclideanToMatrix w).IsSymm := by
        rw [hwreg]
        have hherm : (curvatureOperatorMatrixAt (I := I) x (basisAt x)
            (algebraicCurvatureTensorProjection (I := I) g x ν)).IsHermitian := by
          exact curvatureOperatorMatrixAt_isHermitian x (basisAt x) (algebraicCurvatureTensorProjection (I := I) g x ν)
        exact Matrix.IsSymm.ext (fun i j => by
          have hh := congrFun (congrFun hherm i) j
          change curvatureOperatorMatrixAt (I := I) x (basisAt x)
              (algebraicCurvatureTensorProjection (I := I) g x ν) j i =
            curvatureOperatorMatrixAt (I := I) x (basisAt x)
              (algebraicCurvatureTensorProjection (I := I) g x ν) i j
          exact hh)
      have hzeroM : euclideanToMatrix w = 0 := by
        have h := euclideanMatrixSymmetrization_matrixToEuclidean_symm (M := euclideanToMatrix w) hM
        rw [matrixToEuclidean_euclideanToMatrix] at h
        rw [hsymm0] at h
        exact h.symm
      rw [← matrixToEuclidean_euclideanToMatrix w, hzeroM]
      ext ij
      simp [matrixToEuclidean]
    have hsource0 : regionSource (I := I) g basisAt x p ν = 0 := by
      rw [regionSource]
      rw [show matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x) ν) = w from rfl, hw0]
      simp
    have hderiv0 : regionSupportDeriv (I := I) g basisAt hK t x ν = 0 := by
      rw [regionSupportDeriv]
      rw [show matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x) ν) = w from rfl]
      rw [hamiltonIveyConvexMatrixRegionSupportDeriv_eq_zero_of_symm_zero hK t w hsymm0]
      simp
    rw [hsource0, hderiv0]

end RegionSupportTime

section PulledScalarization

private noncomputable def regionSupportVector
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (x : M) (ν : Tensor04At (I := I) (M := M) x) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x) ν)

private noncomputable def pulledRmComp
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3)) : FourComp M (Fin 3) :=
  fun t x a b c d => tensor04StandardAt (uhlenbeckPulledRm04At S basisAt iota t x)
    (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d)

private noncomputable def uhlenbeckPullbackTensorAt
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3)) (t : ℝ) (x : M)
    (A : Tensor04At (I := I) (M := M) x) : Tensor04At (I := I) (M := M) x :=
  A.compContinuousLinearMap (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t)

omit [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] in
private theorem pulledMatrix_eq_curvatureOperatorMatrixAt
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3)) (t : ℝ) (x : M)
    (hAlg : uhlenbeckPulledRm04At S basisAt iota t x ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    uhlenbeckCurvatureOperatorMatrix (pulledRmComp S basisAt iota) t x =
      matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x)
        ⟨uhlenbeckPulledRm04At S basisAt iota t x, hAlg⟩) := by
  have hmain := uhlenbeckCurvatureOperatorMatrixAsMatrix_eq_curvatureOperatorMatrixAt
    (I := I) (M := M) (x := x) (basis := basisAt x)
    (A := ⟨uhlenbeckPulledRm04At S basisAt iota t x, hAlg⟩)
    (pulledRm := pulledRmComp S basisAt iota) (t := t)
    (by intro a b c d; rfl)
  rw [← hmain]
  unfold matrixToEuclidean uhlenbeckCurvatureOperatorMatrixAsMatrix
    uhlenbeckCurvatureOperatorMatrix pulledRmComp
  rfl

omit [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] in
private theorem pulledScalarization_eq
    (g : SmoothRiemannianMetric I M)
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3)) (t : ℝ) (x : M)
    (horth : OrthonormalBasisAt (I := I) g x (basisAt x))
    (hAlg : uhlenbeckPulledRm04At S basisAt iota t x ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (ν : Tensor04At (I := I) (M := M) x) :
    inner0S (I := I) g x 4 (uhlenbeckPulledRm04At S basisAt iota t x) ν =
      4 * inner ℝ (uhlenbeckCurvatureOperatorMatrix (pulledRmComp S basisAt iota) t x)
        (regionSupportVector g basisAt x ν) := by
  have hmain := inner0S_eq_four_mul_inner_regionProjMatrix (I := I) g x (basisAt x) horth hAlg ν
  rw [← pulledMatrix_eq_curvatureOperatorMatrixAt (I := I) (M := M) S basisAt iota t x hAlg] at hmain
  rw [real_inner_comm] at hmain
  simpa [regionSupportVector] using hmain

omit [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] in
private theorem regionSource_at_pulled_eq
    (g : SmoothRiemannianMetric I M)
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3)) (t : ℝ) (x : M)
    (hAlg : uhlenbeckPulledRm04At S basisAt iota t x ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (ν : Tensor04At (I := I) (M := M) x) :
    regionSource g basisAt x (uhlenbeckPulledRm04At S basisAt iota t x) ν =
      4 * inner ℝ (hamiltonIveyMatrixReactionEuclidean
        (uhlenbeckCurvatureOperatorMatrix (pulledRmComp S basisAt iota) t x))
        (regionSupportVector g basisAt x ν) := by
  have hreg : regionProjMatrix (I := I) g (basisAt x) (uhlenbeckPulledRm04At S basisAt iota t x) =
      curvatureOperatorMatrixAt (I := I) x (basisAt x)
        ⟨uhlenbeckPulledRm04At S basisAt iota t x, hAlg⟩ :=
    regionProjMatrix_eq_curvatureOperatorMatrixAt (I := I) g (basisAt x) hAlg
  unfold regionSource
  rw [hreg]
  rw [← pulledMatrix_eq_curvatureOperatorMatrixAt (I := I) (M := M) S basisAt iota t x hAlg]
  simp [regionSupportVector]

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem regionSupportVector_norm_le
    (g : SmoothRiemannianMetric I M) (x : M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x (basisAt x))
    (ν : Tensor04At (I := I) (M := M) x) :
    ‖regionSupportVector g basisAt x ν‖ ≤ tensor04FiberNorm (I := I) g x ν / 2 := by
  let pν : algebraicCurvatureTensorSubmodule (I := I) (M := M) x := algebraicCurvatureTensorProjection (I := I) g x ν
  have hmain := inner0S_eq_four_mul_inner_regionProjMatrix (I := I) g x (basisAt x) horth pν.2
    (pν : Tensor04At (I := I) (M := M) x)
  have hid : algebraicCurvatureTensorProjection (I := I) g x (pν : Tensor04At (I := I) (M := M) x) = pν :=
    algebraicCurvatureTensorProjection_coe (I := I) g x pν
  have hreg : matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x) (pν : Tensor04At (I := I) (M := M) x)) =
      matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) pν) := by
    unfold regionProjMatrix
    rw [hid]
  have hw : matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) pν) =
      regionSupportVector g basisAt x ν := by
    unfold regionSupportVector
    rw [regionProjMatrix]
  have h4 : inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (pν : Tensor04At (I := I) (M := M) x) =
      4 * ‖regionSupportVector g basisAt x ν‖ ^ 2 := by
    have hA : matrixToEuclidean (regionProjMatrix (I := I) g (basisAt x) (pν : Tensor04At (I := I) (M := M) x)) =
        regionSupportVector g basisAt x ν := hreg.trans hw
    rw [hA, hw] at hmain
    simpa [norm_sq_eq_re_inner] using hmain
  have hsqrt : ‖regionSupportVector g basisAt x ν‖ =
      Real.sqrt (inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (pν : Tensor04At (I := I) (M := M) x)) / 2 := by
    have hnn : 0 ≤ inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (pν : Tensor04At (I := I) (M := M) x) :=
      MetricFiberData.inner_nonneg (tensor0SMetricData (I := I) g x 4) (pν : Tensor04At (I := I) (M := M) x)
    have hsq : ‖regionSupportVector g basisAt x ν‖ ^ 2 =
        inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (pν : Tensor04At (I := I) (M := M) x) / 4 := by
      linarith [h4]
    have hsqrt' : Real.sqrt (‖regionSupportVector g basisAt x ν‖ ^ 2) = ‖regionSupportVector g basisAt x ν‖ :=
      Real.sqrt_sq (norm_nonneg (regionSupportVector g basisAt x ν))
    calc
      ‖regionSupportVector g basisAt x ν‖ = Real.sqrt (‖regionSupportVector g basisAt x ν‖ ^ 2) := hsqrt'.symm
      _ = Real.sqrt (inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (pν : Tensor04At (I := I) (M := M) x) / 4) := by rw [hsq]
      _ = Real.sqrt (inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (pν : Tensor04At (I := I) (M := M) x)) / Real.sqrt 4 := by
            rw [Real.sqrt_div hnn (4 : ℝ)]
      _ = Real.sqrt (inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (pν : Tensor04At (I := I) (M := M) x)) / 2 := by norm_num
  calc
    ‖regionSupportVector g basisAt x ν‖
        = Real.sqrt (inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (pν : Tensor04At (I := I) (M := M) x)) / 2 := hsqrt
    _ ≤ tensor04FiberNorm (I := I) g x ν / 2 := by
      have hle : tensor04FiberNorm (I := I) g x (pν : Tensor04At (I := I) (M := M) x) ≤
          tensor04FiberNorm (I := I) g x ν := algebraicCurvatureTensorProjection_norm_le (I := I) g x ν
      have hle' : Real.sqrt (inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) (pν : Tensor04At (I := I) (M := M) x)) ≤
          tensor04FiberNorm (I := I) g x ν := by
        unfold tensor04FiberNorm at hle ⊢
        exact hle
      exact div_le_div_of_nonneg_right hle' (by norm_num)

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem regionSupportVector_sub
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (x : M) (ν₁ ν₂ : Tensor04At (I := I) (M := M) x) :
    regionSupportVector g basisAt x (ν₁ - ν₂) =
      regionSupportVector g basisAt x ν₁ - regionSupportVector g basisAt x ν₂ := by
  unfold regionSupportVector regionProjMatrix
  have hsub' : algebraicCurvatureTensorProjection (I := I) g x (ν₁ - ν₂) =
      algebraicCurvatureTensorProjection (I := I) g x ν₁ - algebraicCurvatureTensorProjection (I := I) g x ν₂ :=
    (algebraicCurvatureTensorProjection (I := I) g x).map_sub ν₁ ν₂
  rw [hsub']
  ext ij
  simp only [matrixToEuclidean, curvatureOperatorMatrixAt]
  exact Tensor0SSpace.sub_apply 4 x (algebraicCurvatureTensorProjection (I := I) g x ν₁ : Tensor04At (I := I) (M := M) x)
    (algebraicCurvatureTensorProjection (I := I) g x ν₂ : Tensor04At (I := I) (M := M) x)
    (vec4 (basisAt x (bivectorIndex3 ij.1).1) (basisAt x (bivectorIndex3 ij.1).2)
      (basisAt x (bivectorIndex3 ij.2).2) (basisAt x (bivectorIndex3 ij.2).1))

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem regionSource_lipschitzOn_closedBall_uniform
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : ∀ x : M, OrthonormalBasisAt (I := I) g x (basisAt x))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : NNReal, ∀ x : M, ∀ ν : Tensor04At (I := I) (M := M) x,
      letI : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
        (tensor0SMetricData (I := I) g x 4).toCore
      letI : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
        @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore
      letI : InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
        @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore.toCore
      LipschitzOnWith (L * ‖ν‖₊)
        (fun p : Tensor04At (I := I) (M := M) x => regionSource g basisAt x p ν)
        (Metric.closedBall 0 (2 * R)) := by
  classical
  rcases hamiltonIveyMatrixReactionEuclidean_lipschitzOn_closedBall R hR with ⟨Lst, hLst⟩
  refine ⟨Lst, ?_⟩
  intro x ν
  let : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
    (tensor0SMetricData (I := I) g x 4).toCore
  let : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore
  let : InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore.toCore
  have hnorm_eq : ∀ A : Tensor04At (I := I) (M := M) x,
      tensor04FiberNorm (I := I) g x A = ‖A‖ := tensor0SFiberNorm_eq_norm (I := I) g x
  have hw : ∀ A : Tensor04At (I := I) (M := M) x,
      ‖regionSupportVector g basisAt x A‖ ≤ ‖A‖ / 2 := by
    intro A
    have h := regionSupportVector_norm_le (I := I) g x basisAt (horth x) A
    rwa [hnorm_eq A] at h
  have hAball : ∀ A : Tensor04At (I := I) (M := M) x,
      A ∈ Metric.closedBall 0 (2 * R) →
        regionSupportVector g basisAt x A ∈ Metric.closedBall 0 R := by
    intro A hA
    have hA' : ‖A‖ ≤ 2 * R := by
      simpa [dist_eq_norm, sub_zero] using (Metric.mem_closedBall.mp hA)
    have hle := hw A
    rw [Metric.mem_closedBall]
    rw [dist_eq_norm, sub_zero]
    nlinarith
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro p hp q hq
  rw [dist_eq_norm, dist_eq_norm]
  let Ap : EuclideanSpace ℝ (Fin 3 × Fin 3) := regionSupportVector g basisAt x p
  let Aq : EuclideanSpace ℝ (Fin 3 × Fin 3) := regionSupportVector g basisAt x q
  let wν : EuclideanSpace ℝ (Fin 3 × Fin 3) := regionSupportVector g basisAt x ν
  have hsrc : regionSource g basisAt x p ν - regionSource g basisAt x q ν =
      4 * inner ℝ (hamiltonIveyMatrixReactionEuclidean Ap -
        hamiltonIveyMatrixReactionEuclidean Aq) wν := by
    dsimp [Ap, Aq, wν]
    unfold regionSource
    simp only [regionSupportVector]
    rw [← mul_sub]
    congr 1
    rw [← inner_sub_left]
  have h1 : |inner ℝ (hamiltonIveyMatrixReactionEuclidean Ap -
      hamiltonIveyMatrixReactionEuclidean Aq) wν| ≤
      ‖hamiltonIveyMatrixReactionEuclidean Ap - hamiltonIveyMatrixReactionEuclidean Aq‖ * ‖wν‖ := by
    have h := norm_inner_le_norm (𝕜 := ℝ) (hamiltonIveyMatrixReactionEuclidean Ap -
      hamiltonIveyMatrixReactionEuclidean Aq) wν
    simpa [Real.norm_eq_abs] using h
  have h2 : ‖hamiltonIveyMatrixReactionEuclidean Ap - hamiltonIveyMatrixReactionEuclidean Aq‖ ≤
      (Lst : ℝ) * ‖Ap - Aq‖ := by
    have hLip := hLst.dist_le_mul Ap (hAball p hp) Aq (hAball q hq)
    simpa [dist_eq_norm, Ap, Aq] using hLip
  have h3 : ‖wν‖ ≤ ‖ν‖ / 2 := by
    dsimp [wν]
    exact hw ν
  have h4 : ‖Ap - Aq‖ ≤ ‖p - q‖ / 2 := by
    have hsub : regionSupportVector g basisAt x (p - q) =
        regionSupportVector g basisAt x p - regionSupportVector g basisAt x q :=
      regionSupportVector_sub (I := I) g basisAt x p q
    have h := hw (p - q)
    rwa [hsub] at h
  have habs : |regionSource g basisAt x p ν - regionSource g basisAt x q ν| ≤ (Lst : ℝ) * ‖ν‖ * ‖p - q‖ := by
    rw [hsrc]
    calc
      |4 * inner ℝ (hamiltonIveyMatrixReactionEuclidean Ap -
          hamiltonIveyMatrixReactionEuclidean Aq) wν|
          = 4 * |inner ℝ (hamiltonIveyMatrixReactionEuclidean Ap -
              hamiltonIveyMatrixReactionEuclidean Aq) wν| := by
            rw [abs_mul]
            norm_num
      _ ≤ 4 * (‖hamiltonIveyMatrixReactionEuclidean Ap -
          hamiltonIveyMatrixReactionEuclidean Aq‖ * ‖wν‖) := by
            exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 4 * (((Lst : ℝ) * ‖Ap - Aq‖) * (‖ν‖ / 2)) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (norm_nonneg _)
              (mul_nonneg (NNReal.coe_nonneg Lst) (norm_nonneg _))) (by norm_num)
      _ ≤ 4 * (((Lst : ℝ) * (‖p - q‖ / 2)) * (‖ν‖ / 2)) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h4 (NNReal.coe_nonneg Lst))
              le_rfl (by positivity) (by positivity)) (by norm_num)
      _ = (Lst : ℝ) * ‖ν‖ * ‖p - q‖ := by ring
  have hcoef : (Lst : ℝ) * ‖ν‖ = ((Lst * ‖ν‖₊ : NNReal) : ℝ) := by
    rw [NNReal.coe_mul]
    simp
  rw [Real.norm_eq_abs]
  calc
    |regionSource g basisAt x p ν - regionSource g basisAt x q ν| ≤ (Lst : ℝ) * ‖ν‖ * ‖p - q‖ := habs
    _ = ((Lst * ‖ν‖₊ : NNReal) : ℝ) * ‖p - q‖ := by rw [hcoef]

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem fiberRegion_mem_iff_forall_normalDirections
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) g x (basisAt x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M)
    (p : Tensor04At (I := I) (M := M) x) :
    p ∈ fiberHamiltonIveyRegion basisAt K τ x ↔
      ∀ ν : Tensor04At (I := I) (M := M) x,
        ν ∈ regionNormalDirections (I := I) g basisAt x →
          inner0S (I := I) g x 4 ν p ≤ regionSupport (I := I) g basisAt K τ x ν := by
  constructor
  · intro hpC ν hν
    exact (fiberRegion_mem_iff_forall_normalDirections_of_mem_algebraicCurvatureTensorSubmodule (I := I) g basisAt horth0 hK hτ x p hpC.1).mp hpC ν hν
  · intro hle
    let pν : algebraicCurvatureTensorSubmodule (I := I) (M := M) x := algebraicCurvatureTensorProjection (I := I) g x p
    let q : Tensor04At (I := I) (M := M) x := p - (pν : Tensor04At (I := I) (M := M) x)
    have hqW : ∀ r : Tensor04At (I := I) (M := M) x,
        r ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x →
          inner0S (I := I) g x 4 q r = 0 := by
      intro r hr
      have h1 := algebraicCurvatureTensorProjection_inner (I := I) g x p ⟨r, hr⟩
      have hsub : inner0S (I := I) g x 4 q r =
          inner0S (I := I) g x 4 p r - inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) r := by
        dsimp [q]
        rw [inner0S_sub_left]
      rw [hsub]
      have h1' : inner0S (I := I) g x 4 (pν : Tensor04At (I := I) (M := M) x) r =
          inner0S (I := I) g x 4 p r := by
        simpa using h1
      rw [h1']
      ring
    have hqproj : (algebraicCurvatureTensorProjection (I := I) g x q : Tensor04At (I := I) (M := M) x) = 0 := by
      have hself : inner0S (I := I) g x 4
          (algebraicCurvatureTensorProjection (I := I) g x q : Tensor04At (I := I) (M := M) x)
          (algebraicCurvatureTensorProjection (I := I) g x q : Tensor04At (I := I) (M := M) x) = 0 := by
        have h := algebraicCurvatureTensorProjection_inner (I := I) g x q (algebraicCurvatureTensorProjection (I := I) g x q)
        have h' : inner0S (I := I) g x 4
            (algebraicCurvatureTensorProjection (I := I) g x q : Tensor04At (I := I) (M := M) x)
            (algebraicCurvatureTensorProjection (I := I) g x q : Tensor04At (I := I) (M := M) x) =
            inner0S (I := I) g x 4 q
              (algebraicCurvatureTensorProjection (I := I) g x q : Tensor04At (I := I) (M := M) x) := by
          simpa using h
        rw [h']
        exact hqW (algebraicCurvatureTensorProjection (I := I) g x q : Tensor04At (I := I) (M := M) x) (algebraicCurvatureTensorProjection (I := I) g x q).2
      change (tensor0SMetricData (I := I) g x 4).inner
          (algebraicCurvatureTensorProjection (I := I) g x q : Tensor04At (I := I) (M := M) x)
          (algebraicCurvatureTensorProjection (I := I) g x q : Tensor04At (I := I) (M := M) x) = 0 at hself
      exact ((tensor0SMetricData (I := I) g x 4).inner_self_eq_zero_iff
        (algebraicCurvatureTensorProjection (I := I) g x q : Tensor04At (I := I) (M := M) x)).mp hself
    have hqproj0 : algebraicCurvatureTensorProjection (I := I) g x q = 0 := by
      apply Subtype.ext
      simpa using hqproj
    have hregq : regionProjMatrix (I := I) g (basisAt x) q = 0 := by
      unfold regionProjMatrix
      rw [hqproj0]
      ext i j
      change tensor04StandardAt (I := I) (M := M)
        ((0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) : Tensor04At (I := I) (M := M) x)
        (basisAt x (bivectorIndex3 i).1) (basisAt x (bivectorIndex3 i).2)
        (basisAt x (bivectorIndex3 j).2) (basisAt x (bivectorIndex3 j).1) = 0
      have hz : ((0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) : Tensor04At (I := I) (M := M) x) = 0 := by
        rfl
      rw [hz]
      simp
    have hqN : q ∈ regionNormalDirections (I := I) g basisAt x := by
      rw [regionNormalDirections]
      right
      rw [hregq]
      unfold euclideanMatrixSymmetrization
      ext i j
      simp [euclideanToMatrix, matrixToEuclidean, smul_eq_mul]
    have hsupp : regionSupport (I := I) g basisAt K τ x q = 0 := by
      have hz : hamiltonIveyConvexMatrixRegionSupportEuclidean K τ
          (0 : EuclideanSpace ℝ (Fin 3 × Fin 3)) = 0 :=
        hamiltonIveyConvexMatrixRegionSupportEuclidean_eq_zero_of_symm_zero (K := K) (τ := τ)
          (0 : EuclideanSpace ℝ (Fin 3 × Fin 3)) (by
            unfold euclideanMatrixSymmetrization
            ext i j
            simp [euclideanToMatrix, smul_eq_mul])
      unfold regionSupport
      rw [hregq]
      have hme : matrixToEuclidean (0 : Matrix (Fin 3) (Fin 3) ℝ) =
          (0 : EuclideanSpace ℝ (Fin 3 × Fin 3)) := by
        ext ij
        simp [matrixToEuclidean]
      rw [hme]
      simp [hz]
    have hle' := hle q hqN
    have hqp : inner0S (I := I) g x 4 q p = inner0S (I := I) g x 4 q q := by
      have h1 : inner0S (I := I) g x 4 q (pν : Tensor04At (I := I) (M := M) x) = 0 :=
        hqW (pν : Tensor04At (I := I) (M := M) x) pν.2
      calc
        inner0S (I := I) g x 4 q p
            = inner0S (I := I) g x 4 q ((pν : Tensor04At (I := I) (M := M) x) + q) := by
              congr 2
              dsimp [q]
              abel
        _ = inner0S (I := I) g x 4 q (pν : Tensor04At (I := I) (M := M) x) + inner0S (I := I) g x 4 q q := by
              exact inner0S_add_right (I := I) g x 4 q (pν : Tensor04At (I := I) (M := M) x) q
        _ = inner0S (I := I) g x 4 q q := by
              rw [h1]
              simp
    have hqq : inner0S (I := I) g x 4 q q ≤ 0 := by
      rw [hsupp] at hle'
      rwa [hqp] at hle'
    have hqzero : q = 0 := by
      have hnonneg : 0 ≤ inner0S (I := I) g x 4 q q :=
        MetricFiberData.inner_nonneg (tensor0SMetricData (I := I) g x 4) q
      have hz : inner0S (I := I) g x 4 q q = 0 := le_antisymm hqq hnonneg
      exact ((tensor0SMetricData (I := I) g x 4).inner_self_eq_zero_iff q).mp hz
    have hpW : p ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x := by
      have hpeq : p = (pν : Tensor04At (I := I) (M := M) x) := by
        have hz : p - (pν : Tensor04At (I := I) (M := M) x) = 0 := by
          simpa [q] using hqzero
        exact sub_eq_zero.mp hz
      rw [hpeq]
      exact pν.2
    exact (fiberRegion_mem_iff_forall_normalDirections_of_mem_algebraicCurvatureTensorSubmodule (I := I) g basisAt horth0 hK hτ x p hpW).mpr hle

end PulledScalarization

section FiberRegionFlatPredicate

private noncomputable def fiberRegionFlat
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3))
    (t : ℝ) (x₀ : M) (ν : (x : M) → Tensor04At (I := I) (M := M) x) : Prop :=
  ∃ (η : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (nablaη : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 5)
    (nabla2η : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 6)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x₀)),
    OrthonormalBasisAt (I := I) (S.base.metric t) x₀ basis ∧
    (∀ᶠ y in 𝓝 x₀, ν y = uhlenbeckPullbackTensorAt (I := I) basisAt iota t y (η y)) ∧
    TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4
      (S.base.connection t) η nablaη ∧
    TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5
      (S.base.connection t) nablaη nabla2η ∧
    nablaη x₀ = 0 ∧
    metricTrace0S2TensorInBasis (I := I) (basis := basis)
      (identityInvMetric (Idx := Fin 3)) (nabla2η x₀) = 0

end FiberRegionFlatPredicate

section FiberMaximumPrinciple

open DifferentialGeometry.Analysis.Parabolic

variable {T : ℝ} (hT : 0 < T) [I.Boundaryless]
variable (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
variable (hS : IsSolutionOn (I := I) S)
variable (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
variable (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
variable (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
variable (iota : MatrixComp M (Fin 3))
variable (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
variable (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
  movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
  movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)

private noncomputable def intrinsicUhlenbeckIota
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x)) :
    MatrixComp M (Fin 3) :=
  Classical.choose (uhlenbeckIotaOfSolution (I := I) (M := M) hT S
    (solutionInverseMetricComponents (I := I) (M := M) S basisAt)
    (fun x i j => solutionInverseMetricComponents_entry_continuousOn
      (I := I) (M := M) hT S hS basisAt x i j)
    (fun x v w => ricciAt_continuousOn_time (I := I) (M := M) hT S hS x v w)
    (fun a x => basisAt x a)
    (fun a k : Fin 3 => if a = k then 1 else 0))

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] in
private theorem intrinsicUhlenbeckIota_spec :
    (∀ x : M, ∀ a k : Fin 3,
      intrinsicUhlenbeckIota hT S hS basisAt 0 x a k = if a = k then 1 else 0) ∧
    (∀ x : M, ContinuousOn (fun t : ℝ => intrinsicUhlenbeckIota hT S hS basisAt t x)
      (Set.Icc 0 T)) ∧
    FrameRicciODEInFrameOn (D := RealTimeInterval.closed 0 T hT.le)
      (intrinsicUhlenbeckIota hT S hS basisAt)
      (uhlenbeckRupOfSolution (I := I) S (solutionInverseMetricComponents S basisAt)
        (fun a x => basisAt x a)) ∧
    (∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a))
        (intrinsicUhlenbeckIota hT S hS basisAt) t x a b =
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a))
        (intrinsicUhlenbeckIota hT S hS basisAt) 0 x a b) := by
  classical
  let iota : MatrixComp M (Fin 3) := intrinsicUhlenbeckIota hT S hS basisAt
  have hraw := Classical.choose_spec (uhlenbeckIotaOfSolution (I := I) (M := M) hT S
    (solutionInverseMetricComponents (I := I) (M := M) S basisAt)
    (fun x i j => solutionInverseMetricComponents_entry_continuousOn
      (I := I) (M := M) hT S hS basisAt x i j)
    (fun x v w => ricciAt_continuousOn_time (I := I) (M := M) hT S hS x v w)
    (fun a x => basisAt x a)
    (fun a k : Fin 3 => if a = k then 1 else 0))
  have hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0 := hraw.1
  have hiota_cont : ∀ x : M, ContinuousOn (fun t : ℝ => iota t x) (Set.Icc 0 T) := hraw.2.1
  have hiota_deriv : ∀ t : ℝ, t ∈ Set.Ico 0 T → ∀ x : M, ∀ a k : Fin 3,
      HasDerivWithinAt (fun s : ℝ => iota s x a k)
        (∑ l : Fin 3, uhlenbeckRupOfSolution (I := I) S
          (solutionInverseMetricComponents S basisAt) (fun a x => basisAt x a) t x l k *
            iota t x a l)
        (Set.Ici 0) t := hraw.2.2
  have hframeODE : FrameRicciODEInFrameOn (D := RealTimeInterval.closed 0 T hT.le) iota
      (uhlenbeckRupOfSolution (I := I) S (solutionInverseMetricComponents S basisAt)
        (fun a x => basisAt x a)) := by
    intro t x a k
    have hderiv := hiota_deriv (t : ℝ) ⟨le_of_lt t.2.1, t.2.2⟩ x a k
    have hnhds : Set.Ici 0 ∈ 𝓝 (t : ℝ) := by
      have hpos : Set.Ioi (0 : ℝ) ∈ 𝓝 (t : ℝ) := Ioi_mem_nhds t.2.1
      exact Filter.mem_of_superset hpos (by intro s hs; exact le_of_lt (show (0 : ℝ) < s from hs))
    exact (hderiv.hasDerivAt hnhds).hasDerivWithinAt
  have hgram' : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b := by
    let gInv : Real → DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M (Fin 3) :=
      solutionInverseMetricComponents (I := I) (M := M) S basisAt
    have hcompat : RicciEndomorphismCompatibleInFrame
        (metricCompInFrame (I := I) S (fun a x => basisAt x a))
        (ricciCompInFrame (I := I) S (fun a x => basisAt x a))
        (uhlenbeckRupOfSolution (I := I) S gInv (fun a x => basisAt x a)) := by
      exact ricciOneUpCompatible_of_inverseMetric (I := I) (M := M) S gInv (fun a x => basisAt x a)
        (by intro t x i j; exact solutionInverseMetricComponents_mul_metric (I := I) (M := M) S basisAt t x i j)
        (by intro t x i j; exact solutionInverseMetricComponents_symm (I := I) (M := M) S basisAt t x i j)
    have hmetric : MetricCompRicciFlowInFrameOn (D := RealTimeInterval.closed 0 T hT.le)
        (metricCompInFrame (I := I) S (fun a x => basisAt x a))
        (ricciCompInFrame (I := I) S (fun a x => basisAt x a)) := by
      intro τ x i j
      exact metricCompInFrame_timeDeriv (I := I) S hS (fun a x => basisAt x a) τ x i j
    have hgram_cont : ∀ x : M, ∀ a b : Fin 3,
        ContinuousOn (fun s : ℝ =>
          movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota s x a b)
          (Set.Icc 0 T) := by
      intro x a b
      exact movingFrameGram_continuousOn_of_metricFamily (I := I) (M := M) hT S hS
        iota hiota_cont (fun a x => basisAt x a) a b
    intro t ht x a b
    exact movingFrameGramInFrame_eq_initial_of_ricci_flow
      (D := RealTimeInterval.closed 0 T hT.le) (T := T)
      (metricCompInFrame (I := I) S (fun a x => basisAt x a))
      (ricciCompInFrame (I := I) S (fun a x => basisAt x a))
      iota (uhlenbeckRupOfSolution (I := I) S gInv (fun a x => basisAt x a))
      hmetric hframeODE hcompat (by
        intro s hs
        change s ∈ Set.Ioo 0 T
        exact hs)
      hgram_cont ht x a b
  constructor
  · intro x a k
    simpa [iota] using hiota0 x a k
  · constructor
    · simpa [iota] using hiota_cont
    · constructor
      · simpa [iota] using hframeODE
      · intro t ht x a b
        simpa [iota] using hgram' t ht x a b

private def fiberRegionSet
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K t : ℝ) (x : M) : Set (Tensor04At (I := I) (M := M) x) :=
  fiberHamiltonIveyRegion basisAt K (max t 0) x

private def fiberRegionSupport
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K t : ℝ) (x : M) (ν : Tensor04At (I := I) (M := M) x) : ℝ :=
  regionSupport (I := I) (S.base.metric 0) basisAt K (max t 0) x ν

private def fiberRegionSupportDeriv
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {K : ℝ} (hK : 0 < K) (t : ℝ) (x : M)
    (ν : Tensor04At (I := I) (M := M) x) : ℝ :=
  regionSupportDeriv (I := I) (S.base.metric 0) basisAt hK t x ν

private def fiberRegionSource
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (x : M) (p ν : Tensor04At (I := I) (M := M) x) : ℝ :=
  regionSource (I := I) (S.base.metric 0) basisAt x p ν

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem fiberRegionPropagationOn_of_flatSupport
    {T : ℝ} (hT : 0 < T) [I.Boundaryless] [CompactSpace M] [NeZero (Module.finrank ℝ E)]
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)
    {K : ℝ} (hK : 0 < K)
    (hinit : ∀ x : M,
      uhlenbeckPulledRm04At S basisAt iota 0 x ∈ fiberHamiltonIveyRegion basisAt K 0 x)
    (hsol : by
      letI : ∀ x : M, NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
        fun x => @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore
      letI : ∀ x : M, InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
        fun x => @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore.toCore
      letI : ∀ x : M, CompleteSpace (Tensor04At (I := I) (M := M) x) :=
        fun x => inferInstance
      exact IsBundleHeatReactionOn
        (V := fun x : M => Tensor04At (I := I) (M := M) x)
        (fiberRegionFlat (I := I) (M := M) S basisAt iota)
        (RealTimeInterval.closed 0 T hT.le) (flowG (I := I) S)
        (fun _ => fiberRegionSource hT (I := I) (M := M) S basisAt)
        (uhlenbeckPulledRm04At S basisAt iota))
    (hflat : by
      letI : ∀ x : M, NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
        fun x => @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore
      letI : ∀ x : M, InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
        fun x => @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore.toCore
      letI : ∀ x : M, CompleteSpace (Tensor04At (I := I) (M := M) x) :=
        fun x => inferInstance
      exact HasFlatSupportSectionsOn (I := I) (Set.Icc 0 T)
        (V := fun x : M => Tensor04At (I := I) (M := M) x)
        (fiberRegionFlat (I := I) (M := M) S basisAt iota)
        (regionNormalDirections (I := I) (S.base.metric 0) basisAt)
        (fiberRegionSupport hT (I := I) (M := M) S basisAt K)) :
    ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M,
      uhlenbeckPulledRm04At S basisAt iota t x ∈ fiberHamiltonIveyRegion basisAt K t x := by
  classical
  let : ∀ x : M, NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    fun x => @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore
  let : ∀ x : M, InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
    fun x => @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore.toCore
  let : ∀ x : M, CompleteSpace (Tensor04At (I := I) (M := M) x) :=
    fun x => inferInstance
  rcases exists_pulledRm_norm_bound (I := I) (M := M) hT S hS hdim basisAt iota hiota0 hgram horth0 with
    ⟨R, hRge, hbound⟩
  rcases regionSource_lipschitzOn_closedBall_uniform (I := I) (S.base.metric 0) basisAt horth0 hRge with
    ⟨L, hL⟩
  let hCclosed : ∀ t x, @IsClosed (Tensor04At (I := I) (M := M) x)
      (@InnerProductSpace.Core.toNormedAddCommGroup ℝ
        (Tensor04At (I := I) (M := M) x) _ _ _
          (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (fiberRegionSet (I := I) (M := M) basisAt K t x) := by
    intro t x
    exact isClosed_fiberHamiltonIveyRegion (I := I) (S.base.metric 0)
      basisAt (τ := max t 0) hK x
  let hCconvex : ∀ t x, Convex ℝ (fiberRegionSet (I := I) (M := M) basisAt K t x) := by
    intro t x
    exact convex_fiberHamiltonIveyRegion (I := I) basisAt hK (le_max_right t 0) x
  let hCne : ∀ t x, (fiberRegionSet (I := I) (M := M) basisAt K t x).Nonempty := by
    intro t x
    exact nonempty_fiberHamiltonIveyRegion (I := I) basisAt hK (le_max_right t 0) x
  let hCzero : ∀ t x, (0 : Tensor04At (I := I) (M := M) x) ∈ fiberRegionSet (I := I) (M := M) basisAt K t x := by
    intro t x
    exact zero_mem_fiberHamiltonIveyRegion (I := I) basisAt hK (le_max_right t 0) x
  let hsupp : ∀ t x p, p ∈ fiberRegionSet (I := I) (M := M) basisAt K t x ↔
      ∀ ν : Tensor04At (I := I) (M := M) x,
        ν ∈ regionNormalDirections (I := I) (S.base.metric 0) basisAt x →
          inner ℝ ν p ≤ fiberRegionSupport hT (I := I) (M := M) S basisAt K t x ν := by
    intro t x p
    have hτ : 0 ≤ max t 0 := le_max_right t 0
    have hmain := fiberRegion_mem_iff_forall_normalDirections (I := I) (S.base.metric 0)
      basisAt horth0 hK hτ x p
    constructor
    · intro hp ν hν
      have hle := (hmain.mp hp) ν hν
      have hin : inner ℝ ν p = inner0S (I := I) (S.base.metric 0) x 4 ν p :=
        tensor0S_inner_eq_inner0S (I := I) (S.base.metric 0) x ν p
      rw [fiberRegionSupport, hin]
      exact hle
    · intro hle
      apply hmain.mpr
      intro ν hν
      have hle' := hle ν hν
      have hin : inner0S (I := I) (S.base.metric 0) x 4 ν p = inner ℝ ν p :=
        (tensor0S_inner_eq_inner0S (I := I) (S.base.metric 0) x ν p).symm
      dsimp [fiberRegionSupport] at hle'
      rwa [← hin] at hle'
  let hsupport_sup : ∀ t x ν,
      ν ∈ regionNormalDirections (I := I) (S.base.metric 0) basisAt x →
      fiberRegionSupport hT (I := I) (M := M) S basisAt K t x ν =
        sSup {r : ℝ | ∃ q : Tensor04At (I := I) (M := M) x,
          q ∈ fiberRegionSet (I := I) (M := M) basisAt K t x ∧ r = inner ℝ q ν} := by
    intro t x ν hν
    have hτ : 0 ≤ max t 0 := le_max_right t 0
    have hmain := regionSupport_eq_sSup (I := I) (S.base.metric 0) basisAt horth0 hK hτ x hν
    rw [fiberRegionSupport]
    calc
      regionSupport (I := I) (S.base.metric 0) basisAt K (max t 0) x ν
          = sSup {r : ℝ | ∃ q : Tensor04At (I := I) (M := M) x,
              q ∈ fiberHamiltonIveyRegion basisAt K (max t 0) x ∧
                r = inner0S (I := I) (S.base.metric 0) x 4 q ν} := hmain
      _ = sSup {r : ℝ | ∃ q : Tensor04At (I := I) (M := M) x,
              q ∈ fiberRegionSet (I := I) (M := M) basisAt K t x ∧ r = inner ℝ q ν} := by
            apply congrArg sSup
            ext r
            constructor
            · rintro ⟨q, hq, rfl⟩
              refine ⟨q, by simpa [fiberRegionSet] using hq, ?_⟩
              exact tensor0S_inner_eq_inner0S (I := I) (S.base.metric 0) x q ν
            · rintro ⟨q, hq, rfl⟩
              refine ⟨q, by simpa [fiberRegionSet] using hq, ?_⟩
              exact (tensor0S_inner_eq_inner0S (I := I) (S.base.metric 0) x q ν).symm
  let hNnormal : ∀ t x, ∀ p : Tensor04At (I := I) (M := M) x,
      p ∈ fiberRegionSet (I := I) (M := M) basisAt K t x → ∀ ν : Tensor04At (I := I) (M := M) x,
      (∀ q : Tensor04At (I := I) (M := M) x, q ∈ fiberRegionSet (I := I) (M := M) basisAt K t x →
        inner ℝ ν (q - p) ≤ 0) → ν ∈ regionNormalDirections (I := I) (S.base.metric 0) basisAt x := by
    intro t x p hp ν hnormal
    have hτ : 0 ≤ max t 0 := le_max_right t 0
    have hp' : p ∈ fiberHamiltonIveyRegion basisAt K (max t 0) x := by
      simpa [fiberRegionSet] using hp
    have hnormal' : ∀ q : Tensor04At (I := I) (M := M) x,
        q ∈ fiberHamiltonIveyRegion basisAt K (max t 0) x →
          inner0S (I := I) (S.base.metric 0) x 4 ν (q - p) ≤ 0 := by
      intro q hq
      have hq' : q ∈ fiberRegionSet (I := I) (M := M) basisAt K t x := by
        simpa [fiberRegionSet] using hq
      have hle := hnormal q hq'
      have hin : inner0S (I := I) (S.base.metric 0) x 4 ν (q - p) = inner ℝ ν (q - p) :=
        (tensor0S_inner_eq_inner0S (I := I) (S.base.metric 0) x ν (q - p)).symm
      rwa [← hin] at hle
    exact regionNormalDirections_of_normal (I := I) (S.base.metric 0) basisAt horth0 hK hτ x hp' hnormal'
  let hCdist_cont : ContinuousOn
      (fun q : ℝ × M => Metric.infDist (uhlenbeckPulledRm04At S basisAt iota q.1 q.2)
        (fiberRegionSet (I := I) (M := M) basisAt K q.1 q.2))
      (Set.Icc 0 T ×ˢ (Set.univ : Set M)) := by
    have h := continuousOn_infDist_uhlenbeckPulledRm04At_fiberHamiltonIveyRegion
      (I := I) (M := M) hT S hS hdim basisAt horth0 iota
      hiota0 hgram hK
    refine h.congr ?_
    intro q hq
    exact congrArg (Metric.infDist (uhlenbeckPulledRm04At S basisAt iota q.1 q.2)) (by
      dsimp [fiberRegionSet]
      rw [max_eq_left (show (0 : ℝ) ≤ q.1 from hq.1.1)])
  let hsupport_cont : ∀ ν : (x : M) → Tensor04At (I := I) (M := M) x, ∀ x : M,
      ContinuousOn (fun t : ℝ => fiberRegionSupport hT (I := I) (M := M) S basisAt K t x (ν x))
        (Set.Icc 0 T) := by
    intro ν x
    have h := regionSupport_continuousOn_time (I := I) (S.base.metric 0) basisAt (T := T) hK x (ν x)
    refine h.congr ?_
    intro t ht
    dsimp [fiberRegionSupport]
    rw [max_eq_left ht.1]
  let hsupport_time : ∀ ν : (x : M) → Tensor04At (I := I) (M := M) x,
      ∀ t : ℝ, t ∈ Set.Icc 0 T → 0 < t → ∀ x : M,
      HasDerivAt (fun s : ℝ => fiberRegionSupport hT (I := I) (M := M) S basisAt K s x (ν x))
        (fiberRegionSupportDeriv hT (I := I) (M := M) S basisAt hK t x (ν x)) t := by
    intro ν t ht htpos x
    have hmain := regionSupport_hasDerivAt_time (I := I) (S.base.metric 0) basisAt hK htpos x (ν x)
    have heq : (fun s : ℝ => fiberRegionSupport hT (I := I) (M := M) S basisAt K s x (ν x)) =ᶠ[𝓝 t]
        fun τ : ℝ => regionSupport (I := I) (S.base.metric 0) basisAt K τ x (ν x) := by
      have hpos : Set.Ioi (t / 2) ∈ 𝓝 t := Ioi_mem_nhds (half_lt_self htpos)
      filter_upwards [hpos] with s hs
      dsimp [fiberRegionSupport]
      have hmax : max s 0 = s := max_eq_left (le_of_lt (lt_trans (by positivity : (0 : ℝ) < t / 2) hs))
      rw [hmax]
    have hmain' : HasDerivAt (fun s : ℝ => fiberRegionSupport hT (I := I) (M := M) S basisAt K s x (ν x))
        (regionSupportDeriv (I := I) (S.base.metric 0) basisAt hK t x (ν x)) t :=
      hmain.congr_of_eventuallyEq heq
    simpa [fiberRegionSupportDeriv] using hmain'
  let htangent : ∀ t : ℝ, t ∈ Set.Icc 0 T → 0 < t → ∀ x : M, ∀ p : Tensor04At (I := I) (M := M) x,
      p ∈ fiberRegionSet (I := I) (M := M) basisAt K t x →
      ∀ ν : Tensor04At (I := I) (M := M) x,
        ν ∈ regionNormalDirections (I := I) (S.base.metric 0) basisAt x →
        fiberRegionSupport hT (I := I) (M := M) S basisAt K t x ν = inner ℝ ν p →
        fiberRegionSource hT (I := I) (M := M) S basisAt x p ν ≤
          fiberRegionSupportDeriv hT (I := I) (M := M) S basisAt hK t x ν := by
    intro t ht htpos x p hp ν hν htangent
    have hmax : max t 0 = t := max_eq_left ht.1
    have hp' : p ∈ fiberHamiltonIveyRegion basisAt K t x := by
      dsimp [fiberRegionSet] at hp
      rwa [hmax] at hp
    have hin : inner ℝ ν p = inner0S (I := I) (S.base.metric 0) x 4 ν p :=
      tensor0S_inner_eq_inner0S (I := I) (S.base.metric 0) x ν p
    have hsup' : regionSupport (I := I) (S.base.metric 0) basisAt K t x ν =
        inner0S (I := I) (S.base.metric 0) x 4 ν p := by
      dsimp [fiberRegionSupport] at htangent
      rw [hmax] at htangent
      rw [hin] at htangent
      exact htangent
    exact regionSource_le_regionSupportDeriv_of_tangent (I := I) (S.base.metric 0) basisAt horth0 hK
      htpos x hp' hν hsup'
  have hres : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M,
      uhlenbeckPulledRm04At S basisAt iota t x ∈ fiberRegionSet (I := I) (M := M) basisAt K t x :=
    bundle_closed_convex_time_dependent_heat_reaction_mem_of_support_tangent
      (V := fun x : M => Tensor04At (I := I) (M := M) x)
      (flowG (I := I) S) hT
      (fiberRegionFlat (I := I) (M := M) S basisAt iota)
      (fun t x => fiberRegionSet (I := I) (M := M) basisAt K t x)
      (regionNormalDirections (I := I) (S.base.metric 0) basisAt)
      (fiberRegionSupport hT (I := I) (M := M) S basisAt K)
      (fiberRegionSupportDeriv hT (I := I) (M := M) S basisAt hK)
      hCclosed hCconvex hCne hsupp hsupport_sup hNnormal
      (fun _ => fiberRegionSource hT (I := I) (M := M) S basisAt)
      (uhlenbeckPulledRm04At S basisAt iota)
      hsol R hbound 0 (fun t _ x => by
        rw [Metric.infDist_zero_of_mem (hCzero t x)]) L
      (fun t ht x ν => by simpa [fiberRegionSource] using hL x ν)
      hCdist_cont hflat hsupport_cont hsupport_time htangent (fun x => by simpa [fiberRegionSet] using hinit x)
  intro t ht x
  have hmem := hres t ht x
  have hmax : max t 0 = t := max_eq_left ht.1
  rwa [fiberRegionSet, hmax] at hmem

end FiberMaximumPrinciple

section FiberHeatReactionSolution

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Dim3Reaction

omit [CompleteSpace E] [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem basis_repr_uhlenbeckEndomorphism_apply_basis
    {x : M} (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3)) (t : ℝ) (a j : Fin 3) :
    basis.repr (uhlenbeckEndomorphismAt basis iota t (basis a)) j =
      iota t x a j := by
  rw [uhlenbeckEndomorphism_apply_basis]
  rw [Module.Basis.repr_sum_self basis (fun k : Fin 3 => iota t x a k)]

omit [CompleteSpace E] [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem sum_fin4_eq_sum_i_j_k_l (F : (Fin 4 → Fin 3) → ℝ) :
    (∑ J : Fin 4 → Fin 3, F J) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        F (slots4 i j k l) := by
  classical
  let e : (Fin 4 → Fin 3) ≃ (((Fin 3 × Fin 3) × Fin 3) × Fin 3) :=
    { toFun := fun f => (((f 0, f 1), f 2), f 3)
      invFun := fun p => slots4 p.1.1.1 p.1.1.2 p.1.2 p.2
      left_inv := by
        intro f
        funext a
        fin_cases a <;> simp [slots4]
      right_inv := by
        intro p
        rcases p with ⟨⟨⟨i, j⟩, k⟩, l⟩
        simp [slots4] }
  rw [Fintype.sum_equiv e F (fun p => F (e.symm p))
    (fun x => congrArg F (e.left_inv x).symm)]
  · repeat rw [Fintype.sum_prod_type]
    rfl

variable {T : ℝ} (hT : 0 < T) [I.Boundaryless]
variable (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
variable (hS : IsSolutionOn (I := I) S)
variable (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
variable (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
variable (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))

omit [CompleteSpace E] [FiniteDimensional Real E] [IsManifold I 1 M] [IsManifold I 2 M]
  [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
omit [I.Boundaryless] in
private theorem compUhlenbeck_mem_algebraicCurvatureTensorSubmodule
    {x : M}
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3)) (t : Real)
    (X : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    (X : Tensor04At (I := I) (M := M) x).compContinuousLinearMap
        (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t) ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x := by
  have hform : IsAlgCurvForm (tensor04StandardAt (I := I) (M := M) (X : Tensor04At (I := I) (M := M) x)) :=
    (mem_algebraicCurvatureTensorSubmodule (I := I) (M := M)).mp X.2
  rw [show (X : Tensor04At (I := I) (M := M) x).compContinuousLinearMap
        (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t) ∈
        algebraicCurvatureTensorSubmodule (I := I) (M := M) x ↔
      IsAlgCurvForm (tensor04StandardAt (I := I) (M := M)
        ((X : Tensor04At (I := I) (M := M) x).compContinuousLinearMap
          (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t))) from
    mem_algebraicCurvatureTensorSubmodule (I := I) (M := M)]
  change IsAlgCurvForm (fun v y z w =>
    tensor04StandardAt (I := I) (M := M)
      ((X : Tensor04At (I := I) (M := M) x).compContinuousLinearMap
        (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t)) v y z w)
  simp_rw [tensor04StandardAt_compContinuousLinearMap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ y z w
    rw [map_add (uhlenbeckEndomorphismAt (basisAt x) iota t)]
    exact hform.add_left _ _ _ _ _
  · intro a u y z w
    rw [map_smul (uhlenbeckEndomorphismAt (basisAt x) iota t)]
    exact hform.smul_left _ _ _ _ _
  · intro u v y z
    exact hform.anti_first _ _ _ _
  · intro u v y z
    exact hform.anti_last _ _ _ _
  · intro u v y z
    exact hform.bianchi _ _ _ _

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M]
  [I.Boundaryless] in
private theorem curvatureOperatorMatrixAt_compU_eq_moving
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
        movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    curvatureOperatorMatrixAt (I := I) x (basisAt x)
        ⟨(A : Tensor04At (I := I) (M := M) x).compContinuousLinearMap
          (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t),
          compUhlenbeck_mem_algebraicCurvatureTensorSubmodule basisAt iota t A⟩ =
      curvatureOperatorMatrixAt (I := I) x
        (uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x) A := by
  classical
  let moving : Module.Basis (Fin 3) Real (TangentSpace I x) :=
    uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x
  ext p q
  unfold curvatureOperatorMatrixAt
  rw [tensor04StandardAt_compContinuousLinearMap (A : Tensor04At (I := I) (M := M) x)
    (uhlenbeckEndomorphismAt (basisAt x) iota t)]
  simp [uhlenbeckMovingBasis_apply]

omit [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem tangentSection_cont_constBase_of_fiber_cont
    {x : M} {P : Type*} [TopologicalSpace P] {w : P → TangentSpace I x}
    (hw : Continuous w) :
    Continuous (fun p : P =>
      TotalSpace.mk' E (E := fun y : M => TangentSpace I y) x (w p)) := by
  classical
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hlin : Continuous (fun p : P => e.linearMapAt ℝ x (w p)) := by
    have h1 : e.linearMapAt ℝ x = e.linearEquivAt ℝ x hx := e.linearMapAt_def_of_mem hx
    rw [h1]
    exact (e.linearEquivAt ℝ x hx).toLinearMap.continuous_of_finiteDimensional.comp hw
  have hpair : ContinuousOn (fun p : P => (x, e.linearMapAt ℝ x (w p))) univ := by
    exact ContinuousOn.prodMk continuousOn_const hlin.continuousOn
  have hsec : ContinuousOn (fun p : P =>
      TotalSpace.mk' E (E := fun y : M => TangentSpace I y) x (e.symm x (e.linearMapAt ℝ x (w p)))) univ := by
    have hc := e.continuousOn_symm.comp hpair (by intro p _; exact ⟨hx, trivial⟩)
    exact hc
  have hcont : Continuous (fun p : P =>
      TotalSpace.mk' E (E := fun y : M => TangentSpace I y) x (e.symm x (e.linearMapAt ℝ x (w p)))) :=
    continuousOn_univ.mp hsec
  refine hcont.congr ?_
  intro p
  congr 1
  rw [e.linearMapAt_apply, ite_eq_left hx]
  rw [e.symm_apply_apply_mk hx (w p)]

end FiberHeatReactionSolution

section FiberHeatReactionSolutionProof

open DifferentialGeometry.Tensor.Coordinates

omit [CompleteSpace E] [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private def succPerm {s : ℕ} (e : Equiv.Perm (Fin s)) : Equiv.Perm (Fin (s + 1)) where
  toFun := fun i => Fin.cases (0 : Fin (s + 1)) (fun i' : Fin s => Fin.succ (e i')) i
  invFun := fun i => Fin.cases (0 : Fin (s + 1)) (fun i' : Fin s => Fin.succ (e.symm i')) i
  left_inv := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i' => simp
  right_inv := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i' => simp

omit [CompleteSpace E] [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem fin_cons_comp_succPerm {s : ℕ} {V : Type*} (u : V) (f : Fin s → V)
    (e : Equiv.Perm (Fin s)) :
    (Fin.cons u f) ∘ succPerm e = Fin.cons u (f ∘ e) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [succPerm]
  | succ i' => simp [succPerm, Function.comp_def]

omit [CompleteSpace E] [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem fin_cons_tail {s : ℕ} {V : Type*} (f : Fin (s + 1) → V) :
    Fin.cons (f 0) (fun i : Fin s => f (i.succ)) = f := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i' => simp

omit [CompleteSpace E] [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem update_comp_perm {s : ℕ} {V : Type*} (e : Equiv.Perm (Fin s))
    (slots : Fin s → V) (a : Fin s) (w : V) :
    Function.update (fun b : Fin s => slots (e b)) a w =
      (Function.update slots (e a) w) ∘ e := by
  funext b
  by_cases hb : b = a
  · subst hb
    simp [Function.update]
  · have hne : e b ≠ e a := fun h => hb (e.injective h)
    simp [Function.update, hb, hne]

omit [CompleteSpace E] [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private def finCycle012 : Equiv.Perm (Fin 4) where
  toFun := fun i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 0 else 3
  invFun := fun i => if i = 0 then 2 else if i = 1 then 0 else if i = 2 then 1 else 3
  left_inv := by intro i; fin_cases i <;> simp
  right_inv := by intro i; fin_cases i <;> simp

omit [CompleteSpace E] [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem vec4_comp_swap01 {x : M} (slots : Fin 4 → TangentSpace I x) :
    (fun a : Fin 4 => slots (Equiv.swap (0 : Fin 4) (1 : Fin 4) a)) =
      vec4 (slots 1) (slots 0) (slots 2) (slots 3) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [vec4]
  | succ a0 =>
      cases a0 using Fin.cases with
      | zero => simp [vec4]
      | succ a1 =>
          cases a1 using Fin.cases with
          | zero => simp [vec4, Equiv.swap_apply_def]
          | succ a2 =>
              cases a2 using Fin.cases with
              | zero => simp [vec4, Equiv.swap_apply_def]
              | succ a3 => exact Fin.elim0 a3

omit [CompleteSpace E] [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem vec4_comp_swap23 {x : M} (slots : Fin 4 → TangentSpace I x) :
    (fun a : Fin 4 => slots (Equiv.swap (2 : Fin 4) (3 : Fin 4) a)) =
      vec4 (slots 0) (slots 1) (slots 3) (slots 2) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [vec4, Equiv.swap_apply_def]
  | succ a0 =>
      cases a0 using Fin.cases with
      | zero => simp [vec4, Equiv.swap_apply_def]
      | succ a1 =>
          cases a1 using Fin.cases with
          | zero => simp [vec4]
          | succ a2 =>
              cases a2 using Fin.cases with
              | zero => simp [vec4]
              | succ a3 => exact Fin.elim0 a3

omit [CompleteSpace E] [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem vec4_comp_cycle012 {x : M} (slots : Fin 4 → TangentSpace I x) :
    (fun a : Fin 4 => slots (finCycle012 a)) =
      vec4 (slots 1) (slots 2) (slots 0) (slots 3) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [vec4, finCycle012]
  | succ a0 =>
      cases a0 using Fin.cases with
      | zero => simp [vec4, finCycle012]
      | succ a1 =>
          cases a1 using Fin.cases with
          | zero => simp [vec4, finCycle012]
          | succ a2 =>
              cases a2 using Fin.cases with
              | zero => simp [vec4, finCycle012]
              | succ a3 => exact Fin.elim0 a3

omit [CompleteSpace E] [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem vec4_comp_cycle012_sq {x : M} (slots : Fin 4 → TangentSpace I x) :
    (fun a : Fin 4 => slots ((finCycle012.trans finCycle012) a)) =
      vec4 (slots 2) (slots 0) (slots 1) (slots 3) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [vec4, finCycle012]
  | succ a0 =>
      cases a0 using Fin.cases with
      | zero => simp [vec4, finCycle012]
      | succ a1 =>
          cases a1 using Fin.cases with
          | zero => simp [vec4, finCycle012]
          | succ a2 =>
              cases a2 using Fin.cases with
              | zero => simp [vec4, finCycle012]
              | succ a3 => exact Fin.elim0 a3

omit [CompleteSpace E] [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem metricTraceInput_eq_cons_cons {x : M} {s : ℕ}
    (X Y : TangentSpace I x) (tail : Fin s → TangentSpace I x) :
    metricTraceInput (I := I) X Y tail = Fin.cons X (Fin.cons Y tail) := by
  rfl

omit [CompleteSpace E] [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem mvfderiv_zero_at {x : M} (v : TangentSpace I x) :
    mvfderiv (I := I) (fun _ : M => (0 : Real)) x v = 0 := by
  rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv (I := I) (fun _ : M => (0 : Real)) x v]
  simp

omit [CompleteSpace E] [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem mdiffAt_const_mul {f : M → ℝ} {x : M} (c : ℝ)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x) :
    MDifferentiableAt I 𝓘(Real, Real) (fun p : M => c * f p) x := by
  have hfun : (fun p : M => c * f p) = f * (fun _ : M => c) := by
    funext p
    simp [Pi.mul_apply, mul_comm]
  rw [hfun]
  exact hf.mul (mdifferentiableAt_const (I := I) (I' := 𝓘(Real, Real)) (c := c) (x := x))

omit [CompleteSpace E] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem TotalNabla0SRealizes.deriv_linear_combination {s : ℕ}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {α : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s}
    {nablaAlpha : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1)}
    (h : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov α nablaAlpha)
    {ι : Type*} [Fintype ι]
    (perms : ι → Equiv.Perm (Fin s)) (c : ι → ℝ)
    (hid : ∀ p : M, ∀ slots : Fin s → TangentSpace I p,
      (∑ k : ι, c k * α p (fun a : Fin s => slots (perms k a))) = 0)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (V : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (x : M) :
    (∑ k : ι, c k * nablaAlpha x (Fin.cons (X x) (fun a : Fin s => V (perms k a) x))) = 0 := by
  classical
  have hEV : ∀ k : ι,
      nablaAlpha x (Fin.cons (X x) (fun a : Fin s => V (perms k a) x)) =
        mvfderiv (I := I) (fun p : M => α p (fun a : Fin s => V (perms k a) p)) x (X x) -
          ∑ a : Fin s, α x (Function.update (fun b : Fin s => V (perms k b) x) a
            ((cov (fun p : M => V (perms k a) p) x) (X x))) := by
    intro k
    exact TotalNabla0SRealizes.eval_smooth_slots (I := I) h X (fun a : Fin s => V (perms k a)) x
  have hgdiff : ∀ k : ι, MDifferentiableAt I 𝓘(Real, Real)
      (fun p : M => α p (fun a : Fin s => V (perms k a) p)) x := by
    intro k
    exact (tensor0SField_eval_smooth_slots_contMDiffAt (I := I) α
      (fun a : Fin s => V (perms k a)) x).mdifferentiableAt (by simp)
  have hgzero : (fun p : M => ∑ k : ι, c k * α p (fun a : Fin s => V (perms k a) p)) =ᶠ[𝓝 x]
      fun _ : M => (0 : Real) := by
    filter_upwards with p
    exact hid p (fun a : Fin s => V a p)
  have hExt : (∑ k : ι, c k * mvfderiv (I := I)
      (fun p : M => α p (fun a : Fin s => V (perms k a) p)) x (X x)) = 0 := by
    calc
      (∑ k : ι, c k * mvfderiv (I := I)
          (fun p : M => α p (fun a : Fin s => V (perms k a) p)) x (X x))
          = ∑ k : ι, mvfderiv (I := I)
              (fun p : M => c k * α p (fun a : Fin s => V (perms k a) p)) x (X x) := by
            refine Finset.sum_congr rfl ?_
            intro k _
            rw [mvfderiv_const_mul_apply (I := I) (c k) (X x) (hgdiff k)]
      _ = mvfderiv (I := I)
            (fun p : M => ∑ k : ι, c k * α p (fun a : Fin s => V (perms k a) p)) x (X x) := by
          have hfun : (fun p : M => ∑ k : ι, c k * α p (fun a : Fin s => V (perms k a) p)) =
              Finset.univ.sum (fun k : ι => fun p : M => c k * α p (fun a : Fin s => V (perms k a) p)) := by
            funext p
            simp [Finset.sum_apply]
          rw [hfun]
          rw [mvfderiv_finset_sum (I := I) (t := Finset.univ)
            (f := fun k : ι => fun p : M => c k * α p (fun a : Fin s => V (perms k a) p))
            (x := x) (v := X x) (by
              intro k _
              exact mdiffAt_const_mul (c k) (hgdiff k))]
      _ = 0 := by
          rw [mvfderiv_congr_eventually (I := I) (v := X x) hgzero]
          exact mvfderiv_zero_at (I := I) (X x)
  have hreindex : ∀ k : ι,
      (∑ a : Fin s, α x (Function.update (fun b : Fin s => V (perms k b) x) a
          ((cov (fun p : M => V (perms k a) p) x) (X x)))) =
        ∑ a' : Fin s, α x ((Function.update (fun b : Fin s => V b x) a'
          ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k)) := by
    intro k
    calc
      (∑ a : Fin s, α x (Function.update (fun b : Fin s => V (perms k b) x) a
          ((cov (fun p : M => V (perms k a) p) x) (X x))))
          = ∑ a' : Fin s, α x (Function.update (fun b : Fin s => V (perms k b) x) ((perms k).symm a')
              ((cov (fun p : M => V a' p) x (X x)))) := by
            rw [← Equiv.sum_comp (perms k).symm (fun a : Fin s =>
              α x (Function.update (fun b : Fin s => V (perms k b) x) a
                ((cov (fun p : M => V (perms k a) p) x (X x)))))]
            refine Finset.sum_congr rfl ?_
            intro a' _
            congr 1
            simp [Equiv.apply_symm_apply]
      _ = ∑ a' : Fin s, α x ((Function.update (fun b : Fin s => V b x) a'
              ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k)) := by
            refine Finset.sum_congr rfl ?_
            intro a' _
            rw [update_comp_perm (perms k) (fun b : Fin s => V b x) ((perms k).symm a')
              (cov (fun p : M => V a' p) x (X x))]
            simp [Equiv.apply_symm_apply, Function.comp_def]
  have hCorrection : (∑ k : ι, c k * (∑ a : Fin s, α x
      (Function.update (fun b : Fin s => V (perms k b) x) a
        ((cov (fun p : M => V (perms k a) p) x) (X x))))) = 0 := by
    calc
      (∑ k : ι, c k * (∑ a : Fin s, α x
          (Function.update (fun b : Fin s => V (perms k b) x) a
            ((cov (fun p : M => V (perms k a) p) x) (X x)))))
          = ∑ k : ι, c k * (∑ a' : Fin s, α x ((Function.update (fun b : Fin s => V b x) a'
              ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k))) := by
            refine Finset.sum_congr rfl ?_
            intro k _
            rw [hreindex k]
      _ = ∑ a' : Fin s, ∑ k : ι, c k * α x ((Function.update (fun b : Fin s => V b x) a'
              ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k)) := by
            have hmul : (∑ k : ι, c k * (∑ a' : Fin s, α x ((Function.update (fun b : Fin s => V b x) a'
                  ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k)))) =
                ∑ k : ι, ∑ a' : Fin s, c k * α x ((Function.update (fun b : Fin s => V b x) a'
                  ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k)) := by
              refine Finset.sum_congr rfl ?_
              intro k _
              calc
                c k * (∑ a' : Fin s, α x ((Function.update (fun b : Fin s => V b x) a'
                      ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k)))
                    = (∑ a' : Fin s, α x ((Function.update (fun b : Fin s => V b x) a'
                          ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k))) * c k := by
                        rw [mul_comm]
                _ = ∑ a' : Fin s, (α x ((Function.update (fun b : Fin s => V b x) a'
                          ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k))) * c k := by
                        rw [Finset.sum_mul]
                _ = ∑ a' : Fin s, c k * α x ((Function.update (fun b : Fin s => V b x) a'
                          ((cov (fun p : M => V a' p) x) (X x))) ∘ (perms k)) := by
                        refine Finset.sum_congr rfl ?_
                        intro a' _
                        rw [mul_comm]
            rw [hmul]
            rw [Finset.sum_comm]
      _ = 0 := by
            refine Finset.sum_eq_zero ?_
            intro a' _
            simpa [Function.comp_def] using
              (hid x (Function.update (fun b : Fin s => V b x) a'
                ((cov (fun p : M => V a' p) x) (X x))))
  calc
    (∑ k : ι, c k * nablaAlpha x (Fin.cons (X x) (fun a : Fin s => V (perms k a) x)))
        = ∑ k : ι, c k * (mvfderiv (I := I)
            (fun p : M => α p (fun a : Fin s => V (perms k a) p)) x (X x) -
          ∑ a : Fin s, α x (Function.update (fun b : Fin s => V (perms k b) x) a
            ((cov (fun p : M => V (perms k a) p) x) (X x)))) := by
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [hEV k]
    _ = (∑ k : ι, c k * mvfderiv (I := I)
          (fun p : M => α p (fun a : Fin s => V (perms k a) p)) x (X x)) -
        (∑ k : ι, c k * (∑ a : Fin s, α x
          (Function.update (fun b : Fin s => V (perms k b) x) a
            ((cov (fun p : M => V (perms k a) p) x) (X x))))) := by
          simp [Finset.sum_sub_distrib, mul_sub]
    _ = 0 := by
          rw [hExt, hCorrection]
          ring

end FiberHeatReactionSolutionProof

omit [CompleteSpace E] [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem vec4_self {x : M} (slots : Fin 4 → TangentSpace I x) :
    (fun a : Fin 4 => slots a) = vec4 (slots 0) (slots 1) (slots 2) (slots 3) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [vec4]
  | succ a0 =>
      cases a0 using Fin.cases with
      | zero => simp [vec4]
      | succ a1 =>
          cases a1 using Fin.cases with
          | zero => simp [vec4]
          | succ a2 =>
              cases a2 using Fin.cases with
              | zero => simp [vec4]
              | succ a3 => exact Fin.elim0 a3

section RoughLapAlgebraic

variable {D : RealTimeInterval}

omit [SigmaCompactSpace M] in
private theorem nablaKRm04Field_one_anti12_cond
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (u : TangentSpace I x) (slots : Fin 4 → TangentSpace I x) :
    (nablaKRm04Field (I := I) S t 1 x)
        (Fin.cons u (slots ∘ Equiv.swap (0 : Fin 4) (1 : Fin 4))) +
      (nablaKRm04Field (I := I) S t 1 x) (Fin.cons u slots) = 0 := by
  classical
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x u).choose
  have hX : X x = u :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x u).choose_spec
  let V : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    fun a => (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x (slots a)).choose
  have hV : ∀ a : Fin 4, V a x = slots a := fun a =>
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x (slots a)).choose_spec
  let perms : Bool → Equiv.Perm (Fin 4) :=
    fun k => if k then Equiv.swap (0 : Fin 4) (1 : Fin 4) else 1
  let c : Bool → ℝ := fun _ => 1
  have hhid : ∀ p : M, ∀ s : Fin 4 → TangentSpace I p,
      (∑ k : Bool, c k * (S.base.rm04 t p) (fun a : Fin 4 => s (perms k a))) = 0 := by
    intro p s
    have hA : (S.base.rm04 t p) = metricRm04At (I := I) (M := M) (S.base.metric t) p := by
      rfl
    have hform := (mem_algebraicCurvatureTensorSubmodule_iff_symmetries (I := I) (M := M)).1
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (S.base.metric t) p)
    have h1 := hform.1 (s 0) (s 1) (s 2) (s 3)
    rw [Fintype.sum_bool]
    change (1 : ℝ) * (S.base.rm04 t p)
          (fun a : Fin 4 => s (Equiv.swap (0 : Fin 4) (1 : Fin 4) a)) +
      (1 : ℝ) * (S.base.rm04 t p) (fun a : Fin 4 => s a) = 0
    simp only [one_mul]
    rw [vec4_comp_swap01 s, vec4_self s, hA]
    change tensor04StandardAt (I := I) (M := M) (metricRm04At (I := I) (M := M) (S.base.metric t) p)
        (s 1) (s 0) (s 2) (s 3) +
      tensor04StandardAt (I := I) (M := M) (metricRm04At (I := I) (M := M) (S.base.metric t) p)
        (s 0) (s 1) (s 2) (s 3) = 0
    rw [h1]
    ring
  have hmain := TotalNabla0SRealizes.deriv_linear_combination
    (I := I) (s := 4) (cov := S.family.connection t)
    (α := S.base.rm04 t) (nablaAlpha := nablaKRm04Field (I := I) S t 1)
    (h := nablaKRm04Field_realizes (I := I) S t 0)
    (perms := perms) (c := c)
    (hid := hhid) X V x
  have hsum' : (nablaKRm04Field (I := I) S t 1 x)
        (Fin.cons u (fun a : Fin 4 => V (Equiv.swap (0 : Fin 4) (1 : Fin 4) a) x)) +
      (nablaKRm04Field (I := I) S t 1 x) (Fin.cons u (fun a : Fin 4 => V a x)) = 0 := by
    rw [Fintype.sum_bool] at hmain
    rw [hX] at hmain
    change (1 : ℝ) * (nablaKRm04Field (I := I) S t 1 x)
        (Fin.cons u (fun a : Fin 4 => V (Equiv.swap (0 : Fin 4) (1 : Fin 4) a) x)) +
      (1 : ℝ) * (nablaKRm04Field (I := I) S t 1 x) (Fin.cons u (fun a : Fin 4 => V a x)) = 0 at hmain
    simpa using hmain
  have hVat : (fun a : Fin 4 => V a x) = slots := by
    funext a
    exact hV a
  have hswapV : (fun a : Fin 4 => V (Equiv.swap (0 : Fin 4) (1 : Fin 4) a) x) =
      slots ∘ Equiv.swap (0 : Fin 4) (1 : Fin 4) := by
    funext a
    exact hV (Equiv.swap (0 : Fin 4) (1 : Fin 4) a)
  calc
    (nablaKRm04Field (I := I) S t 1 x)
        (Fin.cons u (slots ∘ Equiv.swap (0 : Fin 4) (1 : Fin 4))) +
      (nablaKRm04Field (I := I) S t 1 x) (Fin.cons u slots)
        = (nablaKRm04Field (I := I) S t 1 x)
            (Fin.cons u (fun a : Fin 4 => V (Equiv.swap (0 : Fin 4) (1 : Fin 4) a) x)) +
          (nablaKRm04Field (I := I) S t 1 x) (Fin.cons u (fun a : Fin 4 => V a x)) := by
          rw [← hswapV, ← hVat]
    _ = 0 := hsum'

omit [SigmaCompactSpace M] in
private theorem nablaKRm04Field_one_anti34_cond
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (u : TangentSpace I x) (slots : Fin 4 → TangentSpace I x) :
    (nablaKRm04Field (I := I) S t 1 x)
        (Fin.cons u (slots ∘ Equiv.swap (2 : Fin 4) (3 : Fin 4))) +
      (nablaKRm04Field (I := I) S t 1 x) (Fin.cons u slots) = 0 := by
  classical
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x u).choose
  have hX : X x = u :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x u).choose_spec
  let V : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    fun a => (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x (slots a)).choose
  have hV : ∀ a : Fin 4, V a x = slots a := fun a =>
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x (slots a)).choose_spec
  let perms : Bool → Equiv.Perm (Fin 4) :=
    fun k => if k then Equiv.swap (2 : Fin 4) (3 : Fin 4) else 1
  let c : Bool → ℝ := fun _ => 1
  have hhid : ∀ p : M, ∀ s : Fin 4 → TangentSpace I p,
      (∑ k : Bool, c k * (S.base.rm04 t p) (fun a : Fin 4 => s (perms k a))) = 0 := by
    intro p s
    have hA : (S.base.rm04 t p) = metricRm04At (I := I) (M := M) (S.base.metric t) p := by
      rfl
    have hform := (mem_algebraicCurvatureTensorSubmodule_iff_symmetries (I := I) (M := M)).1
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (S.base.metric t) p)
    have h1 := hform.2.1 (s 0) (s 1) (s 2) (s 3)
    rw [Fintype.sum_bool]
    change (1 : ℝ) * (S.base.rm04 t p)
          (fun a : Fin 4 => s (Equiv.swap (2 : Fin 4) (3 : Fin 4) a)) +
      (1 : ℝ) * (S.base.rm04 t p) (fun a : Fin 4 => s a) = 0
    simp only [one_mul]
    rw [vec4_comp_swap23 s, vec4_self s, hA]
    change tensor04StandardAt (I := I) (M := M) (metricRm04At (I := I) (M := M) (S.base.metric t) p)
        (s 0) (s 1) (s 3) (s 2) +
      tensor04StandardAt (I := I) (M := M) (metricRm04At (I := I) (M := M) (S.base.metric t) p)
        (s 0) (s 1) (s 2) (s 3) = 0
    rw [h1]
    ring
  have hmain := TotalNabla0SRealizes.deriv_linear_combination
    (I := I) (s := 4) (cov := S.family.connection t)
    (α := S.base.rm04 t) (nablaAlpha := nablaKRm04Field (I := I) S t 1)
    (h := nablaKRm04Field_realizes (I := I) S t 0)
    (perms := perms) (c := c)
    (hid := hhid) X V x
  have hsum' : (nablaKRm04Field (I := I) S t 1 x)
        (Fin.cons u (fun a : Fin 4 => V (Equiv.swap (2 : Fin 4) (3 : Fin 4) a) x)) +
      (nablaKRm04Field (I := I) S t 1 x) (Fin.cons u (fun a : Fin 4 => V a x)) = 0 := by
    rw [Fintype.sum_bool] at hmain
    rw [hX] at hmain
    change (1 : ℝ) * (nablaKRm04Field (I := I) S t 1 x)
        (Fin.cons u (fun a : Fin 4 => V (Equiv.swap (2 : Fin 4) (3 : Fin 4) a) x)) +
      (1 : ℝ) * (nablaKRm04Field (I := I) S t 1 x) (Fin.cons u (fun a : Fin 4 => V a x)) = 0 at hmain
    simpa using hmain
  have hVat : (fun a : Fin 4 => V a x) = slots := by
    funext a
    exact hV a
  have hswapV : (fun a : Fin 4 => V (Equiv.swap (2 : Fin 4) (3 : Fin 4) a) x) =
      slots ∘ Equiv.swap (2 : Fin 4) (3 : Fin 4) := by
    funext a
    exact hV (Equiv.swap (2 : Fin 4) (3 : Fin 4) a)
  calc
    (nablaKRm04Field (I := I) S t 1 x)
        (Fin.cons u (slots ∘ Equiv.swap (2 : Fin 4) (3 : Fin 4))) +
      (nablaKRm04Field (I := I) S t 1 x) (Fin.cons u slots)
        = (nablaKRm04Field (I := I) S t 1 x)
            (Fin.cons u (fun a : Fin 4 => V (Equiv.swap (2 : Fin 4) (3 : Fin 4) a) x)) +
          (nablaKRm04Field (I := I) S t 1 x) (Fin.cons u (fun a : Fin 4 => V a x)) := by
          rw [← hswapV, ← hVat]
    _ = 0 := hsum'

omit [CompleteSpace E] [FiniteDimensional Real E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem vec4_self_refl {x : M} (s : Fin 4 → TangentSpace I x) :
    (fun a : Fin 4 => s ((Equiv.refl (Fin 4)) a)) = vec4 (s 0) (s 1) (s 2) (s 3) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [vec4]
  | succ a0 =>
      cases a0 using Fin.cases with
      | zero => simp [vec4]
      | succ a1 =>
          cases a1 using Fin.cases with
          | zero => simp [vec4]
          | succ a2 =>
              cases a2 using Fin.cases with
              | zero => simp [vec4]
              | succ a3 => exact Fin.elim0 a3

omit [SigmaCompactSpace M] in
private theorem rm04BianchiCond'
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (p : M)
    (s : Fin 4 → TangentSpace I p) :
    tensor04StandardAt (I := I) (M := M) (S.base.rm04 t p) (s 0) (s 1) (s 2) (s 3) +
      tensor04StandardAt (I := I) (M := M) (S.base.rm04 t p) (s 1) (s 2) (s 0) (s 3) +
        tensor04StandardAt (I := I) (M := M) (S.base.rm04 t p) (s 2) (s 0) (s 1) (s 3) = 0 := by
  have hmem : (S.base.rm04 t p) ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) p :=
    metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (S.base.metric t) p
  have hform := (mem_algebraicCurvatureTensorSubmodule_iff_symmetries (I := I) (M := M)).1 hmem
  exact hform.2.2 (s 0) (s 1) (s 2) (s 3)

omit [SigmaCompactSpace M] in
private theorem rm04BianchiCond
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (p : M)
    (s : Fin 4 → TangentSpace I p) :
    (S.base.rm04 t p) (fun a : Fin 4 => s ((Equiv.refl (Fin 4)) a)) +
      (S.base.rm04 t p) (fun a : Fin 4 => s (finCycle012 a)) +
        (S.base.rm04 t p) (fun a : Fin 4 => s ((finCycle012.trans finCycle012) a)) = 0 := by
  rw [vec4_self_refl s]
  rw [vec4_comp_cycle012 s, vec4_comp_cycle012_sq s]
  have h1 := rm04BianchiCond' S t p s
  rw [show tensor04StandardAt (I := I) (M := M) (S.base.rm04 t p) (s 0) (s 1) (s 2) (s 3) =
      (S.base.rm04 t p) (vec4 (I := I) (s 0) (s 1) (s 2) (s 3)) by rfl,
    show tensor04StandardAt (I := I) (M := M) (S.base.rm04 t p) (s 1) (s 2) (s 0) (s 3) =
      (S.base.rm04 t p) (vec4 (I := I) (s 1) (s 2) (s 0) (s 3)) by rfl,
    show tensor04StandardAt (I := I) (M := M) (S.base.rm04 t p) (s 2) (s 0) (s 1) (s 3) =
      (S.base.rm04 t p) (vec4 (I := I) (s 2) (s 0) (s 1) (s 3)) by rfl] at h1
  nlinarith

end RoughLapAlgebraic

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Dim3Reaction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
variable [SigmaCompactSpace M] [T2Space M]
variable {T : ℝ} (hT : 0 < T) [I.Boundaryless]
variable (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
variable (hS : IsSolutionOn (I := I) S)
variable (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
variable (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
variable (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
variable (iota : MatrixComp M (Fin 3))
variable (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
variable (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
  movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
  movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)


section Helpers

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem fiberInner_compUhlenbeck_isometry_tensor
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : M)
    (X Y : Tensor04At (I := I) (M := M) x) :
    inner0S (I := I) (S.base.metric 0) x 4
        (X.compContinuousLinearMap (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t))
        (Y.compContinuousLinearMap (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t)) =
      inner0S (I := I) (S.base.metric t) x 4 X Y := by
  classical
  let moving : Module.Basis (Fin 3) Real (TangentSpace I x) :=
    uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x
  have hmovingOrth : ∀ i j : Fin 3,
      (S.base.metric t).inner x (moving i) (moving j) = delta3 i j := by
    intro i j
    dsimp [moving]
    exact uhlenbeckMovingBasis_orthonormalBasisAt (I := I) (M := M) hT S basisAt iota hiota0 hgram x
      (horth0 x) ht i j
  have hinv0 : MetricInverseInBasis (I := I) (S.base.metric 0) x (basisAt x)
      (identityInvMetric (Idx := Fin 3)) := by
    have h := Tensor0SBundle.metricInverseInBasis_identity_of_orthonormal (I := I)
      (S.base.metric 0) (basisAt x) (by
        intro i j
        simpa [delta3] using horth0 x i j)
    exact h
  have hinvT : MetricInverseInBasis (I := I) (S.base.metric t) x moving
      (identityInvMetric (Idx := Fin 3)) := by
    have h := Tensor0SBundle.metricInverseInBasis_identity_of_orthonormal (I := I)
      (S.base.metric t) moving hmovingOrth
    exact h
  have hU : ∀ a : Fin 3,
      uhlenbeckEndomorphismAt (basisAt x) iota t (basisAt x a) = moving a := by
    intro a
    exact (uhlenbeckMovingBasis_apply (I := I) (M := M) hT S basisAt iota hiota0 hgram t ht x a).symm
  let Xc : Tensor04At (I := I) (M := M) x :=
    X.compContinuousLinearMap (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t)
  let Yc : Tensor04At (I := I) (M := M) x :=
    Y.compContinuousLinearMap (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t)
  have hleft : inner0S (I := I) (S.base.metric 0) x 4 Xc Yc =
      coordInner0S (I := I) (x := x) 4 (identityInvMetric (Idx := Fin 3)) Xc Yc (basisAt x) := by
    exact inner0S_eq_coord (I := I) (S.base.metric 0) x 4 (basisAt x)
      (identityInvMetric (Idx := Fin 3)) hinv0 Xc Yc
  have hright : inner0S (I := I) (S.base.metric t) x 4 X Y =
      coordInner0S (I := I) (x := x) 4 (identityInvMetric (Idx := Fin 3)) X Y moving := by
    exact inner0S_eq_coord (I := I) (S.base.metric t) x 4 moving
      (identityInvMetric (Idx := Fin 3)) hinvT X Y
  have hXcomp : ∀ I0 : Fin 4 → Fin 3,
      tensor0SComponent (I := I) Xc (fun i : Fin 3 => basisAt x i) I0 =
        tensor0SComponent (I := I) X (fun i : Fin 3 => moving i) I0 := by
    intro I0
    change (X : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
        (fun a : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t (basisAt x (I0 a))) =
      (X : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
        (fun a : Fin 4 => moving (I0 a))
    have harg : (fun a : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t (basisAt x (I0 a))) =
        fun a : Fin 4 => moving (I0 a) := by
      funext a
      exact hU (I0 a)
    rw [harg]
  have hYcomp : ∀ J0 : Fin 4 → Fin 3,
      tensor0SComponent (I := I) Yc (fun i : Fin 3 => basisAt x i) J0 =
        tensor0SComponent (I := I) Y (fun i : Fin 3 => moving i) J0 := by
    intro J0
    change (Y : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
        (fun a : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t (basisAt x (J0 a))) =
      (Y : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
        (fun a : Fin 4 => moving (J0 a))
    have harg : (fun a : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t (basisAt x (J0 a))) =
        fun a : Fin 4 => moving (J0 a) := by
      funext a
      exact hU (J0 a)
    rw [harg]
  calc
    inner0S (I := I) (S.base.metric 0) x 4 Xc Yc
        = coordInner0S (I := I) (x := x) 4 (identityInvMetric (Idx := Fin 3)) Xc Yc (basisAt x) := hleft
    _ = coordInner0S (I := I) (x := x) 4 (identityInvMetric (Idx := Fin 3)) X Y moving := by
          unfold coordInner0S
          apply Finset.sum_congr rfl
          intro I0 _
          apply Finset.sum_congr rfl
          intro J0 _
          rw [hXcomp I0, hYcomp J0]
    _ = inner0S (I := I) (S.base.metric t) x 4 X Y := hright.symm

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 2 M]
  [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private lemma fiberRegion_tensor_sum_antiPair
    {n : ℕ} {x : M}
    (β : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) n x)
    (s d : Fin n → TangentSpace I x)
    (σ : Fin n → Fin n)
    (hσinv : ∀ a : Fin n, σ (σ a) = a)
    (hβ : ∀ u : Fin n → TangentSpace I x, β u + β (u ∘ σ) = 0) :
    (∑ a : Fin n, β (Function.update s a (d a))) +
        (∑ a : Fin n, β (Function.update (s ∘ σ) a (d (σ a)))) = 0 := by
  classical
  have hupdate : ∀ a : Fin n,
      Function.update (s ∘ σ) (σ a) (d a) = (Function.update s a (d a)) ∘ σ := by
    intro a
    funext b
    by_cases h : b = σ a
    · have hb : σ b = a := by
        rw [h]
        exact hσinv a
      simp [Function.update, h, hσinv a]
    · have hb : σ b ≠ a := by
        intro hb
        apply h
        have hσb : σ (σ b) = σ a := congrArg σ hb
        rwa [hσinv b] at hσb
      simp [Function.update, h, hb]
  have hreindex : (∑ a : Fin n, β (Function.update (s ∘ σ) a (d (σ a)))) =
      ∑ a : Fin n, β (Function.update (s ∘ σ) (σ a) (d a)) := by
    refine Finset.sum_bij (fun a _ => σ a) ?_ ?_ ?_ ?_
    · intro a ha
      simp
    · intro a₁ ha₁ a₂ ha₂ h
      have h' := congrArg σ h
      rwa [hσinv a₁, hσinv a₂] at h'
    · intro b hb
      refine ⟨σ b, by simp, ?_⟩
      exact hσinv b
    · intro a ha
      rw [hσinv a]
  calc
    (∑ a : Fin n, β (Function.update s a (d a))) +
        (∑ a : Fin n, β (Function.update (s ∘ σ) a (d (σ a))))
        = (∑ a : Fin n, β (Function.update s a (d a))) +
            (∑ a : Fin n, β (Function.update (s ∘ σ) (σ a) (d a))) := by
          rw [hreindex]
    _ = (∑ a : Fin n, (β (Function.update s a (d a)) +
          β (Function.update (s ∘ σ) (σ a) (d a)))) := by
          simp [Finset.sum_add_distrib]
    _ = 0 := by
          simp [hupdate, hβ]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 2 M]
  [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private lemma fiberRegion_tensor_sum_cyclePair
    {n : ℕ} {x : M}
    (β : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) n x)
    (s d : Fin n → TangentSpace I x)
    (τ : Fin n → Fin n)
    (hτ3id : ∀ a : Fin n, τ (τ (τ a)) = a)
    (hβ : ∀ u : Fin n → TangentSpace I x, β u + β (u ∘ τ) + β (u ∘ τ ∘ τ) = 0) :
    (∑ a : Fin n, β (Function.update s a (d a))) +
        (∑ a : Fin n, β (Function.update (s ∘ τ) a (d (τ a)))) +
        (∑ a : Fin n, β (Function.update (s ∘ τ ∘ τ) a (d (τ (τ a))))) = 0 := by
  classical
  have hupdate1 : ∀ a : Fin n,
      Function.update (s ∘ τ) (τ (τ a)) (d a) = (Function.update s a (d a)) ∘ τ := by
    intro a
    funext b
    by_cases h : b = τ (τ a)
    · have hb : τ b = a := by
        rw [h]
        exact hτ3id a
      simp [Function.update, h, hτ3id a]
    · have hb : τ b ≠ a := by
        intro hb
        apply h
        have hτb : τ (τ (τ b)) = τ (τ a) := congrArg τ (congrArg τ hb)
        rwa [hτ3id b] at hτb
      simp [Function.update, h, hb]
  have hupdate2 : ∀ a : Fin n,
      Function.update (s ∘ τ ∘ τ) (τ a) (d a) = (Function.update s a (d a)) ∘ τ ∘ τ := by
    intro a
    funext b
    by_cases h : b = τ a
    · have hb : τ (τ b) = a := by
        rw [h]
        exact hτ3id a
      simp [Function.update, h, hτ3id a]
    · have hb : τ (τ b) ≠ a := by
        intro hb
        apply h
        have hτb : τ (τ (τ b)) = τ a := congrArg τ hb
        rwa [hτ3id b] at hτb
      simp [Function.update, h, hb]
  have hreindex1 : (∑ a : Fin n, β (Function.update (s ∘ τ) a (d (τ a)))) =
      ∑ a : Fin n, β (Function.update (s ∘ τ) (τ (τ a)) (d a)) := by
    refine Finset.sum_bij (fun a _ => τ a) ?_ ?_ ?_ ?_
    · intro a ha
      simp
    · intro a₁ ha₁ a₂ ha₂ h
      have h' := congrArg τ (congrArg τ h)
      rwa [hτ3id a₁, hτ3id a₂] at h'
    · intro b hb
      refine ⟨τ (τ b), by simp, ?_⟩
      exact hτ3id b
    · intro a ha
      rw [hτ3id a]
  have hreindex2 : (∑ a : Fin n, β (Function.update (s ∘ τ ∘ τ) a (d (τ (τ a))))) =
      ∑ a : Fin n, β (Function.update (s ∘ τ ∘ τ) (τ a) (d a)) := by
    refine Finset.sum_bij (fun a _ => τ (τ a)) ?_ ?_ ?_ ?_
    · intro a ha
      simp
    · intro a₁ ha₁ a₂ ha₂ h
      have h' := congrArg τ h
      rwa [hτ3id a₁, hτ3id a₂] at h'
    · intro b hb
      refine ⟨τ b, by simp, ?_⟩
      exact hτ3id b
    · intro a ha
      rw [hτ3id a]
  calc
    (∑ a : Fin n, β (Function.update s a (d a))) +
        (∑ a : Fin n, β (Function.update (s ∘ τ) a (d (τ a)))) +
        (∑ a : Fin n, β (Function.update (s ∘ τ ∘ τ) a (d (τ (τ a)))))
        = (∑ a : Fin n, β (Function.update s a (d a))) +
            (∑ a : Fin n, β (Function.update (s ∘ τ) (τ (τ a)) (d a))) +
            (∑ a : Fin n, β (Function.update (s ∘ τ ∘ τ) (τ a) (d a))) := by
          rw [hreindex1, hreindex2]
    _ = (∑ a : Fin n, (β (Function.update s a (d a)) +
          β (Function.update (s ∘ τ) (τ (τ a)) (d a)) +
          β (Function.update (s ∘ τ ∘ τ) (τ a) (d a)))) := by
          simp [Finset.sum_add_distrib]
    _ = 0 := by
          simp [hupdate1, hupdate2, hβ]

omit [CompleteSpace E] [IsManifold I 3 M] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma fiberRegion_nabla_of_algCurvForm
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 4)
    (nablaα : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 5)
    (hA : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 cov α nablaα)
    (hAlg : ∀ y : M, IsAlgCurvForm
      (fun X Y Z W : TangentSpace I y => tensor04StandardAt (I := I) (M := M) (α y) X Y Z W))
    (x : M) :
    ∀ u X Y Z W : TangentSpace I x,
      nablaα x (Fin.cons u (vec4 X Y Z W)) = -nablaα x (Fin.cons u (vec4 Y X Z W)) ∧
      nablaα x (Fin.cons u (vec4 X Y Z W)) = -nablaα x (Fin.cons u (vec4 X Y W Z)) ∧
      nablaα x (Fin.cons u (vec4 X Y Z W)) + nablaα x (Fin.cons u (vec4 Y Z X W)) +
        nablaα x (Fin.cons u (vec4 Z X Y W)) = 0 := by
  classical
  intro u X Y Z W
  let U : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u).choose
  have hU : U x = u :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u).choose_spec
  let V : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    fun a => (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x
      (vec4 X Y Z W a)).choose
  have hV : ∀ a : Fin 4, V a x = vec4 X Y Z W a := fun a =>
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x
      (vec4 X Y Z W a)).choose_spec
  let s : Fin 4 → TangentSpace I x := fun b => V b x
  let d : Fin 4 → TangentSpace I x := fun a => (cov (fun p : M => V a p) x) (U x)
  let f : M → ℝ := fun p => α p (fun a : Fin 4 => V a p)
  have hslots : (fun a : Fin 4 => V a x) = vec4 X Y Z W := by
    funext a
    exact hV a
  have hderiv : nablaα x (Fin.cons u (vec4 X Y Z W)) =
      mvfderiv (I := I) f x (U x) - ∑ a : Fin 4, α x (Function.update s a (d a)) := by
    have h := TotalNabla0SRealizes.eval_smooth_slots (I := I) hA U V x
    simpa [hU, s, d, f, hslots] using h
  have hmdiff_f : MDifferentiableAt I 𝓘(Real, Real) f x :=
    ContMDiffAt.mdifferentiableAt
      (tensor0SField_eval_smooth_slots_contMDiffAt (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) α V x)
      (by simp)
  have hderiv_perm : ∀ (Wp : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
      (hW : (fun a : Fin 4 => Wp a x) = vec4 Y X Z W),
      nablaα x (Fin.cons u (vec4 Y X Z W)) =
        mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => Wp a p)) x (U x) -
          ∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => Wp b x) a
            ((cov (fun p : M => Wp a p) x) (U x))) := by
    intro Wp hW
    have h := TotalNabla0SRealizes.eval_smooth_slots (I := I) hA U Wp x
    simpa [hU, hW] using h
  have hanti1 : nablaα x (Fin.cons u (vec4 X Y Z W)) = -nablaα x (Fin.cons u (vec4 Y X Z W)) := by
    let σ01 : Fin 4 → Fin 4 := fun a => if a = 0 then 1 else if a = 1 then 0 else a
    let V01 : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
      fun a => V (σ01 a)
    have hV01 : (fun a : Fin 4 => V01 a x) = vec4 Y X Z W := by
      funext a
      fin_cases a <;> simp [V01, σ01, hV, vec4]
    have hderiv01 : nablaα x (Fin.cons u (vec4 Y X Z W)) =
        mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V01 a p)) x (U x) -
          ∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V01 b x) a
            ((cov (fun p : M => V01 a p) x) (U x))) := hderiv_perm V01 hV01
    have hfun01 : (fun p : M => α p (fun a : Fin 4 => V01 a p)) =
        fun p : M => -α p (fun a : Fin 4 => V a p) := by
      funext p
      have hrec1 : (fun a : Fin 4 => V01 a p) = vec4 (V 1 p) (V 0 p) (V 2 p) (V 3 p) := by
        funext a
        fin_cases a <;> simp [V01, σ01, vec4]
      have hrec2 : (fun a : Fin 4 => V a p) = vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p) := by
        funext a
        fin_cases a <;> simp [vec4]
      calc
        α p (fun a : Fin 4 => V01 a p)
            = tensor04StandardAt (I := I) (M := M) (α p) (V 1 p) (V 0 p) (V 2 p) (V 3 p) := by
              rw [hrec1]
              rfl
        _ = -tensor04StandardAt (I := I) (M := M) (α p) (V 0 p) (V 1 p) (V 2 p) (V 3 p) := by
              exact (hAlg p).anti_first (V 1 p) (V 0 p) (V 2 p) (V 3 p)
        _ = -α p (fun a : Fin 4 => V a p) := by
              rw [hrec2]
              rfl
    have hext01 : mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V01 a p)) x (U x) =
        -mvfderiv (I := I) f x (U x) := by
      have hneg : mvfderiv (I := I) (fun p : M => -α p (fun a : Fin 4 => V a p)) x (U x) =
          -mvfderiv (I := I) f x (U x) :=
        DifferentialGeometry.Tensor.RicciIdentity.mvfderiv_neg_at (I := I) (f := f) (x := x) (U x) hmdiff_f
      rw [← hfun01] at hneg
      simpa [f] using hneg
    have hβ : ∀ v : Fin 4 → TangentSpace I x, α x v + α x (v ∘ σ01) = 0 := by
      intro v
      have h1 : α x v = tensor04StandardAt (I := I) (M := M) (α x) (v 0) (v 1) (v 2) (v 3) := by
        congr 1
        funext b
        fin_cases b <;> simp [vec4]
      have h2 : α x (v ∘ σ01) = tensor04StandardAt (I := I) (M := M) (α x) (v 1) (v 0) (v 2) (v 3) := by
        congr 1
        funext b
        fin_cases b <;> simp [σ01, vec4]
      have hanti := (hAlg x).anti_first (v 0) (v 1) (v 2) (v 3)
      rw [h1, h2, hanti]
      ring
    have hsum01 : (∑ a : Fin 4, α x (Function.update s a (d a))) =
        -(∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V01 b x) a
          ((cov (fun p : M => V01 a p) x) (U x)))) := by
      have hpair := fiberRegion_tensor_sum_antiPair (α x) s d σ01
        (by intro a; fin_cases a <;> simp [σ01]) hβ
      have hsimpa : (∑ a : Fin 4, α x (Function.update (s ∘ σ01) a (d (σ01 a)))) =
          ∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V01 b x) a
            ((cov (fun p : M => V01 a p) x) (U x))) := by
        apply Finset.sum_congr rfl
        intro a _
        congr 1
      linarith [hpair, hsimpa]
    calc
      nablaα x (Fin.cons u (vec4 X Y Z W))
          = mvfderiv (I := I) f x (U x) - ∑ a : Fin 4, α x (Function.update s a (d a)) := hderiv
      _ = -nablaα x (Fin.cons u (vec4 Y X Z W)) := by
            rw [hderiv01]
            rw [hext01, hsum01]
            ring
  have hanti2 : nablaα x (Fin.cons u (vec4 X Y Z W)) = -nablaα x (Fin.cons u (vec4 X Y W Z)) := by
    let σ23 : Fin 4 → Fin 4 := fun a => if a = 2 then 3 else if a = 3 then 2 else a
    let V23 : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
      fun a => V (σ23 a)
    have hV23 : (fun a : Fin 4 => V23 a x) = vec4 X Y W Z := by
      funext a
      fin_cases a <;> simp [V23, σ23, hV, vec4]
    have hderiv23 : nablaα x (Fin.cons u (vec4 X Y W Z)) =
        mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V23 a p)) x (U x) -
          ∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V23 b x) a
            ((cov (fun p : M => V23 a p) x) (U x))) := by
      have h := TotalNabla0SRealizes.eval_smooth_slots (I := I) hA U V23 x
      simpa [hU, hV23] using h
    have hfun23 : (fun p : M => α p (fun a : Fin 4 => V23 a p)) =
        fun p : M => -α p (fun a : Fin 4 => V a p) := by
      funext p
      have hrec1 : (fun a : Fin 4 => V23 a p) = vec4 (V 0 p) (V 1 p) (V 3 p) (V 2 p) := by
        funext a
        fin_cases a <;> simp [V23, σ23, vec4]
      have hrec2 : (fun a : Fin 4 => V a p) = vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p) := by
        funext a
        fin_cases a <;> simp [vec4]
      calc
        α p (fun a : Fin 4 => V23 a p)
            = tensor04StandardAt (I := I) (M := M) (α p) (V 0 p) (V 1 p) (V 3 p) (V 2 p) := by
              rw [hrec1]
              rfl
        _ = -tensor04StandardAt (I := I) (M := M) (α p) (V 0 p) (V 1 p) (V 2 p) (V 3 p) := by
              exact (hAlg p).anti_last (V 0 p) (V 1 p) (V 3 p) (V 2 p)
        _ = -α p (fun a : Fin 4 => V a p) := by
              rw [hrec2]
              rfl
    have hext23 : mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V23 a p)) x (U x) =
        -mvfderiv (I := I) f x (U x) := by
      have hneg : mvfderiv (I := I) (fun p : M => -α p (fun a : Fin 4 => V a p)) x (U x) =
          -mvfderiv (I := I) f x (U x) :=
        DifferentialGeometry.Tensor.RicciIdentity.mvfderiv_neg_at (I := I) (f := f) (x := x) (U x) hmdiff_f
      rw [← hfun23] at hneg
      simpa [f] using hneg
    have hβ : ∀ v : Fin 4 → TangentSpace I x, α x v + α x (v ∘ σ23) = 0 := by
      intro v
      have h1 : α x v = tensor04StandardAt (I := I) (M := M) (α x) (v 0) (v 1) (v 2) (v 3) := by
        congr 1
        funext b
        fin_cases b <;> simp [vec4]
      have h2 : α x (v ∘ σ23) = tensor04StandardAt (I := I) (M := M) (α x) (v 0) (v 1) (v 3) (v 2) := by
        congr 1
        funext b
        fin_cases b <;> simp [σ23, vec4]
      have hanti := (hAlg x).anti_last (v 0) (v 1) (v 2) (v 3)
      rw [h1, h2, hanti]
      ring
    have hsum23 : (∑ a : Fin 4, α x (Function.update s a (d a))) =
        -(∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V23 b x) a
          ((cov (fun p : M => V23 a p) x) (U x)))) := by
      have hpair := fiberRegion_tensor_sum_antiPair (α x) s d σ23
        (by intro a; fin_cases a <;> simp [σ23]) hβ
      have hsimpa : (∑ a : Fin 4, α x (Function.update (s ∘ σ23) a (d (σ23 a)))) =
          ∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V23 b x) a
            ((cov (fun p : M => V23 a p) x) (U x))) := by
        apply Finset.sum_congr rfl
        intro a _
        congr 1
      linarith [hpair, hsimpa]
    calc
      nablaα x (Fin.cons u (vec4 X Y Z W))
          = mvfderiv (I := I) f x (U x) - ∑ a : Fin 4, α x (Function.update s a (d a)) := hderiv
      _ = -nablaα x (Fin.cons u (vec4 X Y W Z)) := by
            rw [hderiv23]
            rw [hext23, hsum23]
            ring
  have hbianchi : nablaα x (Fin.cons u (vec4 X Y Z W)) + nablaα x (Fin.cons u (vec4 Y Z X W)) +
      nablaα x (Fin.cons u (vec4 Z X Y W)) = 0 := by
    let τ : Fin 4 → Fin 4 := fun a => if a = 0 then 1 else if a = 1 then 2 else if a = 2 then 0 else a
    let V2 : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
      fun a => V (τ a)
    let V3 : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
      fun a => V (τ (τ a))
    have hV2 : (fun a : Fin 4 => V2 a x) = vec4 Y Z X W := by
      funext a
      fin_cases a <;> simp [V2, τ, hV, vec4]
    have hV3 : (fun a : Fin 4 => V3 a x) = vec4 Z X Y W := by
      funext a
      fin_cases a <;> simp [V3, τ, hV, vec4]
    have hderiv2 : nablaα x (Fin.cons u (vec4 Y Z X W)) =
        mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V2 a p)) x (U x) -
          ∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V2 b x) a
            ((cov (fun p : M => V2 a p) x) (U x))) := by
      have h := TotalNabla0SRealizes.eval_smooth_slots (I := I) hA U V2 x
      simpa [hU, hV2] using h
    have hderiv3 : nablaα x (Fin.cons u (vec4 Z X Y W)) =
        mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V3 a p)) x (U x) -
          ∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V3 b x) a
            ((cov (fun p : M => V3 a p) x) (U x))) := by
      have h := TotalNabla0SRealizes.eval_smooth_slots (I := I) hA U V3 x
      simpa [hU, hV3] using h
    have hfun2 : (fun p : M => α p (fun a : Fin 4 => V2 a p)) =
        fun p : M => α p (vec4 (V 1 p) (V 2 p) (V 0 p) (V 3 p)) := by
      funext p
      congr 1
      funext a
      fin_cases a <;> simp [V2, τ, vec4]
    have hfun3 : (fun p : M => α p (fun a : Fin 4 => V3 a p)) =
        fun p : M => α p (vec4 (V 2 p) (V 0 p) (V 1 p) (V 3 p)) := by
      funext p
      congr 1
      funext a
      fin_cases a <;> simp [V3, τ, vec4]
    have hfun : (fun p : M => α p (fun a : Fin 4 => V a p)) +
        (fun p : M => α p (fun a : Fin 4 => V2 a p)) +
        (fun p : M => α p (fun a : Fin 4 => V3 a p)) = 0 := by
      funext p
      have hrec1 : (fun a : Fin 4 => V a p) = vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p) := by
        funext a
        fin_cases a <;> simp [vec4]
      have hb := (hAlg p).bianchi (V 0 p) (V 1 p) (V 2 p) (V 3 p)
      have h2p : α p (fun a : Fin 4 => V2 a p) = α p (vec4 (V 1 p) (V 2 p) (V 0 p) (V 3 p)) := by
        congr 1
        funext a
        fin_cases a <;> simp [V2, τ, vec4]
      have h3p : α p (fun a : Fin 4 => V3 a p) = α p (vec4 (V 2 p) (V 0 p) (V 1 p) (V 3 p)) := by
        congr 1
        funext a
        fin_cases a <;> simp [V3, τ, vec4]
      calc
        α p (fun a : Fin 4 => V a p) + α p (fun a : Fin 4 => V2 a p) + α p (fun a : Fin 4 => V3 a p)
            = α p (vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p)) +
                α p (vec4 (V 1 p) (V 2 p) (V 0 p) (V 3 p)) +
                α p (vec4 (V 2 p) (V 0 p) (V 1 p) (V 3 p)) := by
              rw [hrec1, h2p, h3p]
        _ = 0 := hb
    have hext2 : mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V2 a p)) x (U x) =
        -mvfderiv (I := I) f x (U x) - mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V3 a p)) x (U x) := by
      let f2 : M → ℝ := fun p => α p (fun a : Fin 4 => V2 a p)
      let f3 : M → ℝ := fun p => α p (fun a : Fin 4 => V3 a p)
      have h1 : mvfderiv (I := I) (f + f2 + f3) x (U x) = 0 := by
        have hzero : f + f2 + f3 = 0 := hfun
        simp [hzero]
      have hmd1 : MDifferentiableAt I 𝓘(Real, Real) f x := hmdiff_f
      have hmd2 : MDifferentiableAt I 𝓘(Real, Real) f2 x :=
        ContMDiffAt.mdifferentiableAt
          (tensor0SField_eval_smooth_slots_contMDiffAt (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) α V2 x)
          (by simp)
      have hmd3 : MDifferentiableAt I 𝓘(Real, Real) f3 x :=
        ContMDiffAt.mdifferentiableAt
          (tensor0SField_eval_smooth_slots_contMDiffAt (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) α V3 x)
          (by simp)
      have h12 := mvfderiv_add (I := I) (g := f) (g' := f2) (x := x) hmd1 hmd2
      have h123 := mvfderiv_add (I := I) (g := f + f2) (g' := f3) (x := x) (hmd1.add hmd2) hmd3
      have hsum_deriv : mvfderiv (I := I) (f + f2 + f3) x (U x) =
          mvfderiv (I := I) f x (U x) + mvfderiv (I := I) f2 x (U x) +
            mvfderiv (I := I) f3 x (U x) := by
        calc
          mvfderiv (I := I) (f + f2 + f3) x (U x)
              = mvfderiv (I := I) (f + f2) x (U x) + mvfderiv (I := I) f3 x (U x) := by
                simpa [add_apply] using congr(($(h123) : _) (U x))
          _ = (mvfderiv (I := I) f x (U x) + mvfderiv (I := I) f2 x (U x)) +
                mvfderiv (I := I) f3 x (U x) := by
                have happ : mvfderiv (I := I) (f + f2) x (U x) =
                    mvfderiv (I := I) f x (U x) + mvfderiv (I := I) f2 x (U x) := by
                  simpa [add_apply] using congr(($(h12) : _) (U x))
                rw [happ]
          _ = mvfderiv (I := I) f x (U x) + mvfderiv (I := I) f2 x (U x) +
                mvfderiv (I := I) f3 x (U x) := by
                simp [add_assoc]
      have htotal : mvfderiv (I := I) f x (U x) + mvfderiv (I := I) f2 x (U x) +
            mvfderiv (I := I) f3 x (U x) = 0 := by
        rwa [hsum_deriv] at h1
      linarith
    have hβ : ∀ v : Fin 4 → TangentSpace I x, α x v + α x (v ∘ τ) + α x (v ∘ τ ∘ τ) = 0 := by
      intro v
      have h1 : α x v = tensor04StandardAt (I := I) (M := M) (α x) (v 0) (v 1) (v 2) (v 3) := by
        congr 1
        funext b
        fin_cases b <;> simp [vec4]
      have h2 : α x (v ∘ τ) = tensor04StandardAt (I := I) (M := M) (α x) (v 1) (v 2) (v 0) (v 3) := by
        congr 1
        funext b
        fin_cases b <;> simp [τ, vec4]
      have h3 : α x (v ∘ τ ∘ τ) = tensor04StandardAt (I := I) (M := M) (α x) (v 2) (v 0) (v 1) (v 3) := by
        congr 1
        funext b
        fin_cases b <;> simp [τ, vec4]
      have hb := (hAlg x).bianchi (v 0) (v 1) (v 2) (v 3)
      rw [h1, h2, h3]
      exact hb
    have hsum2 : (∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V2 b x) a
          ((cov (fun p : M => V2 a p) x) (U x)))) =
        ∑ a : Fin 4, α x (Function.update (s ∘ τ) a (d (τ a))) := by
      apply Finset.sum_congr rfl
      intro a _
      congr 1
    have hsum3 : (∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V3 b x) a
          ((cov (fun p : M => V3 a p) x) (U x)))) =
        ∑ a : Fin 4, α x (Function.update (s ∘ τ ∘ τ) a (d (τ (τ a)))) := by
      apply Finset.sum_congr rfl
      intro a _
      congr 1
    have hpair := fiberRegion_tensor_sum_cyclePair (α x) s d τ
      (by intro a; fin_cases a <;> simp [τ]) hβ
    have hS : (∑ a : Fin 4, α x (Function.update s a (d a))) +
        (∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V2 b x) a
          ((cov (fun p : M => V2 a p) x) (U x)))) +
        (∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V3 b x) a
          ((cov (fun p : M => V3 a p) x) (U x)))) = 0 := by
      simpa [hsum2, hsum3] using hpair
    calc
      nablaα x (Fin.cons u (vec4 X Y Z W)) + nablaα x (Fin.cons u (vec4 Y Z X W)) +
          nablaα x (Fin.cons u (vec4 Z X Y W))
          = (mvfderiv (I := I) f x (U x) - ∑ a : Fin 4, α x (Function.update s a (d a))) +
              (mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V2 a p)) x (U x) -
                ∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V2 b x) a
                  ((cov (fun p : M => V2 a p) x) (U x)))) +
              (mvfderiv (I := I) (fun p : M => α p (fun a : Fin 4 => V3 a p)) x (U x) -
                ∑ a : Fin 4, α x (Function.update (fun b : Fin 4 => V3 b x) a
                  ((cov (fun p : M => V3 a p) x) (U x)))) := by
            rw [hderiv, hderiv2, hderiv3]
      _ = 0 := by
            rw [hext2]
            linarith [hS]
  exact ⟨hanti1, hanti2, hbianchi⟩

private def fiberRegion_fin5_cons {α : Type*} (a0 : α) (f : Fin 4 → α) : Fin 5 → α :=
  fun a => Fin.cases (motive := fun _ : Fin 5 => α) a0 f a

@[simp] private lemma fiberRegion_fin5_cons_zero {α : Type*} (a0 : α) (f : Fin 4 → α) :
    fiberRegion_fin5_cons a0 f 0 = a0 := by
  change Fin.cases (motive := fun _ : Fin 5 => α) a0 f 0 = a0
  simp

@[simp] private lemma fiberRegion_fin5_cons_succ {α : Type*} (a0 : α) (f : Fin 4 → α) (i : Fin 4) :
    fiberRegion_fin5_cons a0 f i.succ = f i := by
  change Fin.cases (motive := fun _ : Fin 5 => α) a0 f i.succ = f i
  simp

@[simp] private lemma fiberRegion_fin5_cons_apply {α : Type*} (a0 : α) (f : Fin 4 → α) :
    fiberRegion_fin5_cons a0 f 1 = f 0 ∧
      fiberRegion_fin5_cons a0 f 2 = f 1 ∧
      fiberRegion_fin5_cons a0 f 3 = f 2 ∧
      fiberRegion_fin5_cons a0 f 4 = f 3 := by
  constructor
  · simpa using (fiberRegion_fin5_cons_succ a0 f (0 : Fin 4))
  · constructor
    · simpa using (fiberRegion_fin5_cons_succ a0 f (1 : Fin 4))
    · constructor
      · simpa using (fiberRegion_fin5_cons_succ a0 f (2 : Fin 4))
      · simpa using (fiberRegion_fin5_cons_succ a0 f (3 : Fin 4))

private lemma fiberRegion_fin5_cons_eq_cons {α : Type*} (a0 : α) (f : Fin 4 → α) :
    fiberRegion_fin5_cons a0 f = Fin.cons a0 f := by
  funext b
  cases b using Fin.cases with
  | zero => rfl
  | succ i => rfl

omit [CompleteSpace E] [IsManifold I 3 M] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma fiberRegion_nabla2_of_algCurvForm
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 4)
    (nablaα : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 5)
    (nabla2α : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 6)
    (hA : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 cov α nablaα)
    (h2A : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5 cov nablaα nabla2α)
    (hAlg : ∀ y : M, IsAlgCurvForm
      (fun X Y Z W : TangentSpace I y => tensor04StandardAt (I := I) (M := M) (α y) X Y Z W))
    (x : M) :
    ∀ u1 u2 X Y Z W : TangentSpace I x,
      nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 X Y Z W))) =
          -nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 Y X Z W))) ∧
      nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 X Y Z W))) =
          -nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 X Y W Z))) ∧
      nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 X Y Z W))) +
          nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 Y Z X W))) +
          nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 Z X Y W))) = 0 := by
  classical
  have hSym5 : ∀ y : M, ∀ u X Y Z W : TangentSpace I y,
      nablaα y (Fin.cons u (vec4 X Y Z W)) = -nablaα y (Fin.cons u (vec4 Y X Z W)) ∧
      nablaα y (Fin.cons u (vec4 X Y Z W)) = -nablaα y (Fin.cons u (vec4 X Y W Z)) ∧
      nablaα y (Fin.cons u (vec4 X Y Z W)) + nablaα y (Fin.cons u (vec4 Y Z X W)) +
        nablaα y (Fin.cons u (vec4 Z X Y W)) = 0 :=
    fun y => fiberRegion_nabla_of_algCurvForm (I := I) cov α nablaα hA hAlg y
  intro u1 u2 X Y Z W
  let U1 : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u1).choose
  have hU1 : U1 x = u1 :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u1).choose_spec
  let U2 : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u2).choose
  have hU2 : U2 x = u2 :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u2).choose_spec
  let V : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    fun a => (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x
      (vec4 X Y Z W a)).choose
  have hV : ∀ a : Fin 4, V a x = vec4 X Y Z W a := fun a =>
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x
      (vec4 X Y Z W a)).choose_spec
  let W2 : Fin 5 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
    fiberRegion_fin5_cons U2 V
  let s5 : Fin 5 → TangentSpace I x := fun b => W2 b x
  let d5 : Fin 5 → TangentSpace I x := fun a => (cov (fun p : M => W2 a p) x) (U1 x)
  let f : M → ℝ := fun p => nablaα p (fun a : Fin 5 => W2 a p)
  have hslots : (fun a : Fin 5 => W2 a x) = fiberRegion_fin5_cons u2 (vec4 X Y Z W) := by
    funext a
    fin_cases a <;> simp [W2, hU2, hV, vec4]
  have hderiv : nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 X Y Z W))) =
      mvfderiv (I := I) f x (U1 x) - ∑ a : Fin 5, nablaα x (Function.update s5 a (d5 a)) := by
    have h := TotalNabla0SRealizes.eval_smooth_slots (I := I) h2A U1 W2 x
    simpa [hU1, s5, d5, f, hslots] using h
  have hmdiff_f : MDifferentiableAt I 𝓘(Real, Real) f x :=
    ContMDiffAt.mdifferentiableAt
      (tensor0SField_eval_smooth_slots_contMDiffAt (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) nablaα W2 x)
      (by simp)
  have hrec5 : ∀ v : Fin 5 → TangentSpace I x,
      v = fiberRegion_fin5_cons (v 0) (vec4 (v 1) (v 2) (v 3) (v 4)) := by
    intro v
    funext b
    fin_cases b <;> simp [vec4]
  have hanti1 : nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 X Y Z W))) =
      -nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 Y X Z W))) := by
    let σ12 : Fin 5 → Fin 5 := fun a => if a = 1 then 2 else if a = 2 then 1 else a
    let V01 : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
      fun a => V (if a = 0 then 1 else if a = 1 then 0 else a)
    have hV01 : ∀ a : Fin 4, V01 a x = vec4 Y X Z W a := by
      intro a
      fin_cases a <;> simp [V01, hV, vec4]
    let W2' : Fin 5 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
      fiberRegion_fin5_cons U2 V01
    have hslots01 : (fun a : Fin 5 => W2' a x) = fiberRegion_fin5_cons u2 (vec4 Y X Z W) := by
      funext a
      fin_cases a <;> simp [W2', hU2, hV01, vec4]
    have hderiv01 : nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 Y X Z W))) =
        mvfderiv (I := I) (fun p : M => nablaα p (fun a : Fin 5 => W2' a p)) x (U1 x) -
          ∑ a : Fin 5, nablaα x (Function.update (fun b : Fin 5 => W2' b x) a
            ((cov (fun p : M => W2' a p) x) (U1 x))) := by
      have h := TotalNabla0SRealizes.eval_smooth_slots (I := I) h2A U1 W2' x
      simpa [hU1, hslots01] using h
    have hfun01 : (fun p : M => nablaα p (fun a : Fin 5 => W2' a p)) =
        fun p : M => -nablaα p (fun a : Fin 5 => W2 a p) := by
      funext p
      have hrec1 : (fun a : Fin 5 => W2' a p) = fiberRegion_fin5_cons (U2 p) (vec4 (V 1 p) (V 0 p) (V 2 p) (V 3 p)) := by
        funext a
        refine Fin.cases (motive := fun a => W2' a p =
            (fiberRegion_fin5_cons (U2 p) (vec4 (V 1 p) (V 0 p) (V 2 p) (V 3 p)) : Fin 5 → TangentSpace I p) a) ?_ ?_ a
        · simp [W2']
        · intro i
          change V01 i p = (vec4 (V 1 p) (V 0 p) (V 2 p) (V 3 p)) i
          fin_cases i <;> simp [V01, vec4]
      have hrec2 : (fun a : Fin 5 => W2 a p) = fiberRegion_fin5_cons (U2 p) (vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p)) := by
        funext a
        refine Fin.cases (motive := fun a => W2 a p =
            (fiberRegion_fin5_cons (U2 p) (vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p)) : Fin 5 → TangentSpace I p) a) ?_ ?_ a
        · simp [W2]
        · intro i
          change V i p = (vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p)) i
          fin_cases i <;> simp [vec4]
      have hsym := (hSym5 p (U2 p) (V 1 p) (V 0 p) (V 2 p) (V 3 p)).1
      calc
        nablaα p (fun a : Fin 5 => W2' a p)
            = nablaα p (fiberRegion_fin5_cons (U2 p) (vec4 (V 1 p) (V 0 p) (V 2 p) (V 3 p))) := by
              rw [hrec1]
        _ = -nablaα p (fiberRegion_fin5_cons (U2 p) (vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p))) := hsym
        _ = -nablaα p (fun a : Fin 5 => W2 a p) := by
              rw [hrec2]
    have hext01 : mvfderiv (I := I) (fun p : M => nablaα p (fun a : Fin 5 => W2' a p)) x (U1 x) =
        -mvfderiv (I := I) f x (U1 x) := by
      have hneg : mvfderiv (I := I) (fun p : M => -nablaα p (fun a : Fin 5 => W2 a p)) x (U1 x) =
          -mvfderiv (I := I) f x (U1 x) :=
        DifferentialGeometry.Tensor.RicciIdentity.mvfderiv_neg_at (I := I) (f := f) (x := x) (U1 x) hmdiff_f
      rw [← hfun01] at hneg
      simpa [f] using hneg
    have hβ : ∀ v : Fin 5 → TangentSpace I x, nablaα x v + nablaα x (v ∘ σ12) = 0 := by
      intro v
      have h1 : nablaα x v = nablaα x (fiberRegion_fin5_cons (v 0) (vec4 (v 1) (v 2) (v 3) (v 4))) := by
        rw [← hrec5 v]
      have h2 : nablaα x (v ∘ σ12) = nablaα x (fiberRegion_fin5_cons (v 0) (vec4 (v 2) (v 1) (v 3) (v 4))) := by
        congr 1
        funext b
        refine Fin.cases (motive := fun b => (v ∘ σ12) b =
            (fiberRegion_fin5_cons (v 0) (vec4 (v 2) (v 1) (v 3) (v 4)) : Fin 5 → TangentSpace I x) b) ?_ ?_ b
        · simp [σ12]
        · intro i
          change v (σ12 i.succ) = (vec4 (v 2) (v 1) (v 3) (v 4)) i
          fin_cases i <;> simp [σ12, vec4]
      have hsym := (hSym5 x (v 0) (v 1) (v 2) (v 3) (v 4)).1
      calc
        nablaα x v + nablaα x (v ∘ σ12)
            = nablaα x (fiberRegion_fin5_cons (v 0) (vec4 (v 1) (v 2) (v 3) (v 4))) +
                nablaα x (fiberRegion_fin5_cons (v 0) (vec4 (v 2) (v 1) (v 3) (v 4))) := by
              rw [h1, h2]
        _ = 0 := by
              rw [fiberRegion_fin5_cons_eq_cons (v 0) (vec4 (v 1) (v 2) (v 3) (v 4)),
                fiberRegion_fin5_cons_eq_cons (v 0) (vec4 (v 2) (v 1) (v 3) (v 4))]
              rw [hsym]
              ring
    have hpair : (∑ a : Fin 5, nablaα x (Function.update s5 a (d5 a))) +
        (∑ a : Fin 5, nablaα x (Function.update (s5 ∘ σ12) a (d5 (σ12 a)))) = 0 :=
      fiberRegion_tensor_sum_antiPair (nablaα x) s5 d5 σ12
        (by intro a; fin_cases a <;> simp [σ12]) hβ
    have hW2' : ∀ a : Fin 5, (fun p : M => W2' a p) = fun p : M => W2 (σ12 a) p := by
      intro a
      funext p
      fin_cases a <;> simp [W2, W2', V01, σ12]
    have hsimpa : (∑ a : Fin 5, nablaα x (Function.update (fun b : Fin 5 => W2' b x) a
          ((cov (fun p : M => W2' a p) x) (U1 x)))) =
        ∑ a : Fin 5, nablaα x (Function.update (s5 ∘ σ12) a (d5 (σ12 a))) := by
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      simp only [s5, d5]
      rw [hW2' a]
      congr 1
      funext b
      change W2' b x = W2 (σ12 b) x
      exact congrFun (hW2' b) x
    have hsum01 : (∑ a : Fin 5, nablaα x (Function.update s5 a (d5 a))) =
        -(∑ a : Fin 5, nablaα x (Function.update (fun b : Fin 5 => W2' b x) a
          ((cov (fun p : M => W2' a p) x) (U1 x)))) := by
      rw [hsimpa]
      linarith [hpair]
    calc
      nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 X Y Z W)))
          = mvfderiv (I := I) f x (U1 x) - ∑ a : Fin 5, nablaα x (Function.update s5 a (d5 a)) := hderiv
      _ = -nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 Y X Z W))) := by
            rw [hderiv01]
            rw [hext01, hsum01]
            ring
  have hanti2 : nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 X Y Z W))) =
      -nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 X Y W Z))) := by
    let σ34 : Fin 5 → Fin 5 := fun a => if a = 3 then 4 else if a = 4 then 3 else a
    let V02 : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
      fun a => V (if a = 2 then 3 else if a = 3 then 2 else a)
    have hV02 : ∀ a : Fin 4, V02 a x = vec4 X Y W Z a := by
      intro a
      fin_cases a <;> simp [V02, hV, vec4]
    let W2'' : Fin 5 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
      fiberRegion_fin5_cons U2 V02
    have hslots02 : (fun a : Fin 5 => W2'' a x) = fiberRegion_fin5_cons u2 (vec4 X Y W Z) := by
      funext a
      fin_cases a <;> simp [W2'', hU2, hV02, vec4]
    have hderiv02 : nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 X Y W Z))) =
        mvfderiv (I := I) (fun p : M => nablaα p (fun a : Fin 5 => W2'' a p)) x (U1 x) -
          ∑ a : Fin 5, nablaα x (Function.update (fun b : Fin 5 => W2'' b x) a
            ((cov (fun p : M => W2'' a p) x) (U1 x))) := by
      have h := TotalNabla0SRealizes.eval_smooth_slots (I := I) h2A U1 W2'' x
      simpa [hU1, hslots02] using h
    have hfun02 : (fun p : M => nablaα p (fun a : Fin 5 => W2'' a p)) =
        fun p : M => -nablaα p (fun a : Fin 5 => W2 a p) := by
      funext p
      have hrec1 : (fun a : Fin 5 => W2'' a p) = fiberRegion_fin5_cons (U2 p) (vec4 (V 0 p) (V 1 p) (V 3 p) (V 2 p)) := by
        funext a
        refine Fin.cases (motive := fun a => W2'' a p =
            (fiberRegion_fin5_cons (U2 p) (vec4 (V 0 p) (V 1 p) (V 3 p) (V 2 p)) : Fin 5 → TangentSpace I p) a) ?_ ?_ a
        · simp [W2'']
        · intro i
          change V02 i p = (vec4 (V 0 p) (V 1 p) (V 3 p) (V 2 p)) i
          fin_cases i <;> simp [V02, vec4]
      have hrec2 : (fun a : Fin 5 => W2 a p) = fiberRegion_fin5_cons (U2 p) (vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p)) := by
        funext a
        refine Fin.cases (motive := fun a => W2 a p =
            (fiberRegion_fin5_cons (U2 p) (vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p)) : Fin 5 → TangentSpace I p) a) ?_ ?_ a
        · simp [W2]
        · intro i
          change V i p = (vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p)) i
          fin_cases i <;> simp [vec4]
      have hsym := (hSym5 p (U2 p) (V 0 p) (V 1 p) (V 3 p) (V 2 p)).2.1
      calc
        nablaα p (fun a : Fin 5 => W2'' a p)
            = nablaα p (fiberRegion_fin5_cons (U2 p) (vec4 (V 0 p) (V 1 p) (V 3 p) (V 2 p))) := by
              rw [hrec1]
        _ = -nablaα p (fiberRegion_fin5_cons (U2 p) (vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p))) := hsym
        _ = -nablaα p (fun a : Fin 5 => W2 a p) := by
              rw [hrec2]
    have hext02 : mvfderiv (I := I) (fun p : M => nablaα p (fun a : Fin 5 => W2'' a p)) x (U1 x) =
        -mvfderiv (I := I) f x (U1 x) := by
      have hneg : mvfderiv (I := I) (fun p : M => -nablaα p (fun a : Fin 5 => W2 a p)) x (U1 x) =
          -mvfderiv (I := I) f x (U1 x) :=
        DifferentialGeometry.Tensor.RicciIdentity.mvfderiv_neg_at (I := I) (f := f) (x := x) (U1 x) hmdiff_f
      rw [← hfun02] at hneg
      simpa [f] using hneg
    have hβ : ∀ v : Fin 5 → TangentSpace I x, nablaα x v + nablaα x (v ∘ σ34) = 0 := by
      intro v
      have h1 : nablaα x v = nablaα x (fiberRegion_fin5_cons (v 0) (vec4 (v 1) (v 2) (v 3) (v 4))) := by
        rw [← hrec5 v]
      have h2 : nablaα x (v ∘ σ34) = nablaα x (fiberRegion_fin5_cons (v 0) (vec4 (v 1) (v 2) (v 4) (v 3))) := by
        congr 1
        funext b
        refine Fin.cases (motive := fun b => (v ∘ σ34) b =
            (fiberRegion_fin5_cons (v 0) (vec4 (v 1) (v 2) (v 4) (v 3)) : Fin 5 → TangentSpace I x) b) ?_ ?_ b
        · simp [σ34]
        · intro i
          change v (σ34 i.succ) = (vec4 (v 1) (v 2) (v 4) (v 3)) i
          fin_cases i <;> simp [σ34, vec4]
      have hsym := (hSym5 x (v 0) (v 1) (v 2) (v 3) (v 4)).2.1
      calc
        nablaα x v + nablaα x (v ∘ σ34)
            = nablaα x (fiberRegion_fin5_cons (v 0) (vec4 (v 1) (v 2) (v 3) (v 4))) +
                nablaα x (fiberRegion_fin5_cons (v 0) (vec4 (v 1) (v 2) (v 4) (v 3))) := by
              rw [h1, h2]
        _ = 0 := by
              rw [fiberRegion_fin5_cons_eq_cons (v 0) (vec4 (v 1) (v 2) (v 3) (v 4)),
                fiberRegion_fin5_cons_eq_cons (v 0) (vec4 (v 1) (v 2) (v 4) (v 3))]
              rw [hsym]
              ring
    have hpair : (∑ a : Fin 5, nablaα x (Function.update s5 a (d5 a))) +
        (∑ a : Fin 5, nablaα x (Function.update (s5 ∘ σ34) a (d5 (σ34 a)))) = 0 :=
      fiberRegion_tensor_sum_antiPair (nablaα x) s5 d5 σ34
        (by intro a; fin_cases a <;> simp [σ34]) hβ
    have hW2'' : ∀ a : Fin 5, (fun p : M => W2'' a p) = fun p : M => W2 (σ34 a) p := by
      intro a
      funext p
      fin_cases a <;> simp [W2, W2'', V02, σ34]
    have hsimpa : (∑ a : Fin 5, nablaα x (Function.update (fun b : Fin 5 => W2'' b x) a
          ((cov (fun p : M => W2'' a p) x) (U1 x)))) =
        ∑ a : Fin 5, nablaα x (Function.update (s5 ∘ σ34) a (d5 (σ34 a))) := by
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      simp only [s5, d5]
      rw [hW2'' a]
      congr 1
      funext b
      change W2'' b x = W2 (σ34 b) x
      exact congrFun (hW2'' b) x
    have hsum02 : (∑ a : Fin 5, nablaα x (Function.update s5 a (d5 a))) =
        -(∑ a : Fin 5, nablaα x (Function.update (fun b : Fin 5 => W2'' b x) a
          ((cov (fun p : M => W2'' a p) x) (U1 x)))) := by
      rw [hsimpa]
      linarith [hpair]
    calc
      nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 X Y Z W)))
          = mvfderiv (I := I) f x (U1 x) - ∑ a : Fin 5, nablaα x (Function.update s5 a (d5 a)) := hderiv
      _ = -nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 X Y W Z))) := by
            rw [hderiv02]
            rw [hext02, hsum02]
            ring
  have hbianchi : nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 X Y Z W))) +
      nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 Y Z X W))) +
      nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 Z X Y W))) = 0 := by
    let τ : Fin 5 → Fin 5 := fun a => if a = 1 then 2 else if a = 2 then 3 else if a = 3 then 1 else a
    let V2 : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
      fun a => V (if a = 0 then 1 else if a = 1 then 2 else if a = 2 then 0 else a)
    let V3 : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
      fun a => V (if a = 0 then 2 else if a = 1 then 0 else if a = 2 then 1 else a)
    have hV2 : ∀ a : Fin 4, V2 a x = vec4 Y Z X W a := by
      intro a
      fin_cases a <;> simp [V2, hV, vec4]
    have hV3 : ∀ a : Fin 4, V3 a x = vec4 Z X Y W a := by
      intro a
      fin_cases a <;> simp [V3, hV, vec4]
    let W2b : Fin 5 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
      fiberRegion_fin5_cons U2 V2
    let W2c : Fin 5 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
      fiberRegion_fin5_cons U2 V3
    have hslots2 : (fun a : Fin 5 => W2b a x) = fiberRegion_fin5_cons u2 (vec4 Y Z X W) := by
      funext a
      fin_cases a <;> simp [W2b, hU2, hV2, vec4]
    have hslots3 : (fun a : Fin 5 => W2c a x) = fiberRegion_fin5_cons u2 (vec4 Z X Y W) := by
      funext a
      fin_cases a <;> simp [W2c, hU2, hV3, vec4]
    have hderiv2 : nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 Y Z X W))) =
        mvfderiv (I := I) (fun p : M => nablaα p (fun a : Fin 5 => W2b a p)) x (U1 x) -
          ∑ a : Fin 5, nablaα x (Function.update (fun b : Fin 5 => W2b b x) a
            ((cov (fun p : M => W2b a p) x) (U1 x))) := by
      have h := TotalNabla0SRealizes.eval_smooth_slots (I := I) h2A U1 W2b x
      simpa [hU1, hslots2] using h
    have hderiv3 : nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 Z X Y W))) =
        mvfderiv (I := I) (fun p : M => nablaα p (fun a : Fin 5 => W2c a p)) x (U1 x) -
          ∑ a : Fin 5, nablaα x (Function.update (fun b : Fin 5 => W2c b x) a
            ((cov (fun p : M => W2c a p) x) (U1 x))) := by
      have h := TotalNabla0SRealizes.eval_smooth_slots (I := I) h2A U1 W2c x
      simpa [hU1, hslots3] using h
    let f2 : M → ℝ := fun p => nablaα p (fun a : Fin 5 => W2b a p)
    let f3 : M → ℝ := fun p => nablaα p (fun a : Fin 5 => W2c a p)
    have hfun : f + f2 + f3 = 0 := by
      funext p
      have hrec1 : (fun a : Fin 5 => W2 a p) = fiberRegion_fin5_cons (U2 p) (vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p)) := by
        funext a
        refine Fin.cases (motive := fun a => W2 a p =
            (fiberRegion_fin5_cons (U2 p) (vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p)) : Fin 5 → TangentSpace I p) a) ?_ ?_ a
        · simp [W2]
        · intro i
          change V i p = (vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p)) i
          fin_cases i <;> simp [vec4]
      have hrec2 : (fun a : Fin 5 => W2b a p) = fiberRegion_fin5_cons (U2 p) (vec4 (V 1 p) (V 2 p) (V 0 p) (V 3 p)) := by
        funext a
        refine Fin.cases (motive := fun a => W2b a p =
            (fiberRegion_fin5_cons (U2 p) (vec4 (V 1 p) (V 2 p) (V 0 p) (V 3 p)) : Fin 5 → TangentSpace I p) a) ?_ ?_ a
        · simp [W2b]
        · intro i
          change V2 i p = (vec4 (V 1 p) (V 2 p) (V 0 p) (V 3 p)) i
          fin_cases i <;> simp [V2, vec4]
      have hrec3 : (fun a : Fin 5 => W2c a p) = fiberRegion_fin5_cons (U2 p) (vec4 (V 2 p) (V 0 p) (V 1 p) (V 3 p)) := by
        funext a
        refine Fin.cases (motive := fun a => W2c a p =
            (fiberRegion_fin5_cons (U2 p) (vec4 (V 2 p) (V 0 p) (V 1 p) (V 3 p)) : Fin 5 → TangentSpace I p) a) ?_ ?_ a
        · simp [W2c]
        · intro i
          change V3 i p = (vec4 (V 2 p) (V 0 p) (V 1 p) (V 3 p)) i
          fin_cases i <;> simp [V3, vec4]
      have hsym := (hSym5 p (U2 p) (V 0 p) (V 1 p) (V 2 p) (V 3 p)).2.2
      calc
        nablaα p (fun a : Fin 5 => W2 a p) + nablaα p (fun a : Fin 5 => W2b a p) +
            nablaα p (fun a : Fin 5 => W2c a p)
            = nablaα p (fiberRegion_fin5_cons (U2 p) (vec4 (V 0 p) (V 1 p) (V 2 p) (V 3 p))) +
                nablaα p (fiberRegion_fin5_cons (U2 p) (vec4 (V 1 p) (V 2 p) (V 0 p) (V 3 p))) +
                nablaα p (fiberRegion_fin5_cons (U2 p) (vec4 (V 2 p) (V 0 p) (V 1 p) (V 3 p))) := by
              rw [hrec1, hrec2, hrec3]
        _ = 0 := hsym
    have hext2 : mvfderiv (I := I) f2 x (U1 x) =
        -mvfderiv (I := I) f x (U1 x) - mvfderiv (I := I) f3 x (U1 x) := by
      have h1 : mvfderiv (I := I) (f + f2 + f3) x (U1 x) = 0 := by
        have hzero : f + f2 + f3 = 0 := hfun
        simp [hzero]
      have hmd1 : MDifferentiableAt I 𝓘(Real, Real) f x := hmdiff_f
      have hmd2 : MDifferentiableAt I 𝓘(Real, Real) f2 x :=
        ContMDiffAt.mdifferentiableAt
          (tensor0SField_eval_smooth_slots_contMDiffAt (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) nablaα W2b x)
          (by simp)
      have hmd3 : MDifferentiableAt I 𝓘(Real, Real) f3 x :=
        ContMDiffAt.mdifferentiableAt
          (tensor0SField_eval_smooth_slots_contMDiffAt (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) nablaα W2c x)
          (by simp)
      have h12 := mvfderiv_add (I := I) (g := f) (g' := f2) (x := x) hmd1 hmd2
      have h123 := mvfderiv_add (I := I) (g := f + f2) (g' := f3) (x := x) (hmd1.add hmd2) hmd3
      have hsum_deriv : mvfderiv (I := I) (f + f2 + f3) x (U1 x) =
          mvfderiv (I := I) f x (U1 x) + mvfderiv (I := I) f2 x (U1 x) +
            mvfderiv (I := I) f3 x (U1 x) := by
        calc
          mvfderiv (I := I) (f + f2 + f3) x (U1 x)
              = mvfderiv (I := I) (f + f2) x (U1 x) + mvfderiv (I := I) f3 x (U1 x) := by
                simpa [add_apply] using congr(($(h123) : _) (U1 x))
          _ = (mvfderiv (I := I) f x (U1 x) + mvfderiv (I := I) f2 x (U1 x)) +
                mvfderiv (I := I) f3 x (U1 x) := by
                have happ : mvfderiv (I := I) (f + f2) x (U1 x) =
                    mvfderiv (I := I) f x (U1 x) + mvfderiv (I := I) f2 x (U1 x) := by
                  simpa [add_apply] using congr(($(h12) : _) (U1 x))
                rw [happ]
          _ = mvfderiv (I := I) f x (U1 x) + mvfderiv (I := I) f2 x (U1 x) +
                mvfderiv (I := I) f3 x (U1 x) := by
                simp [add_assoc]
      have htotal : mvfderiv (I := I) f x (U1 x) + mvfderiv (I := I) f2 x (U1 x) +
            mvfderiv (I := I) f3 x (U1 x) = 0 := by
        rwa [hsum_deriv] at h1
      linarith
    have hβ : ∀ v : Fin 5 → TangentSpace I x,
        nablaα x v + nablaα x (v ∘ τ) + nablaα x (v ∘ τ ∘ τ) = 0 := by
      intro v
      have h1 : nablaα x v = nablaα x (fiberRegion_fin5_cons (v 0) (vec4 (v 1) (v 2) (v 3) (v 4))) := by
        rw [← hrec5 v]
      have h2 : nablaα x (v ∘ τ) = nablaα x (fiberRegion_fin5_cons (v 0) (vec4 (v 2) (v 3) (v 1) (v 4))) := by
        congr 1
        funext b
        refine Fin.cases (motive := fun b => (v ∘ τ) b =
            (fiberRegion_fin5_cons (v 0) (vec4 (v 2) (v 3) (v 1) (v 4)) : Fin 5 → TangentSpace I x) b) ?_ ?_ b
        · simp [τ]
        · intro i
          change v (τ i.succ) = (vec4 (v 2) (v 3) (v 1) (v 4)) i
          fin_cases i <;> simp [τ, vec4]
      have h3 : nablaα x (v ∘ τ ∘ τ) = nablaα x (fiberRegion_fin5_cons (v 0) (vec4 (v 3) (v 1) (v 2) (v 4))) := by
        congr 1
        funext b
        refine Fin.cases (motive := fun b => (v ∘ τ ∘ τ) b =
            (fiberRegion_fin5_cons (v 0) (vec4 (v 3) (v 1) (v 2) (v 4)) : Fin 5 → TangentSpace I x) b) ?_ ?_ b
        · simp [τ]
        · intro i
          change v (τ (τ i.succ)) = (vec4 (v 3) (v 1) (v 2) (v 4)) i
          fin_cases i <;> simp [τ, vec4]
      have hsym := (hSym5 x (v 0) (v 1) (v 2) (v 3) (v 4)).2.2
      calc
        nablaα x v + nablaα x (v ∘ τ) + nablaα x (v ∘ τ ∘ τ)
            = nablaα x (fiberRegion_fin5_cons (v 0) (vec4 (v 1) (v 2) (v 3) (v 4))) +
                nablaα x (fiberRegion_fin5_cons (v 0) (vec4 (v 2) (v 3) (v 1) (v 4))) +
                nablaα x (fiberRegion_fin5_cons (v 0) (vec4 (v 3) (v 1) (v 2) (v 4))) := by
              rw [h1, h2, h3]
        _ = 0 := by
              rw [fiberRegion_fin5_cons_eq_cons (v 0) (vec4 (v 1) (v 2) (v 3) (v 4)),
                fiberRegion_fin5_cons_eq_cons (v 0) (vec4 (v 2) (v 3) (v 1) (v 4)),
                fiberRegion_fin5_cons_eq_cons (v 0) (vec4 (v 3) (v 1) (v 2) (v 4))]
              exact hsym
    have hW2b : ∀ a : Fin 5, (fun p : M => W2b a p) = fun p : M => W2 (τ a) p := by
      intro a
      funext p
      fin_cases a <;> simp [W2b, W2, V2, τ]
    have hW2c : ∀ a : Fin 5, (fun p : M => W2c a p) = fun p : M => W2 (τ (τ a)) p := by
      intro a
      funext p
      fin_cases a <;> simp [W2c, W2, V3, τ]
    have hupd2 : ∀ a : Fin 5,
        Function.update (fun b : Fin 5 => W2b b x) a ((cov (fun p : M => W2b a p) x) (U1 x)) =
          Function.update (s5 ∘ τ) a (d5 (τ a)) := by
      intro a
      apply funext
      intro b
      rcases eq_or_ne b a with rfl | hb
      · rw [hW2b b]
        simp [Function.update, d5]
      · have hf : W2b b x = (s5 ∘ τ) b := by
          fin_cases b <;> simp [s5, W2, W2b, V2, τ, hV, vec4]
        simp [Function.update, hb, hf]
    have hupd3 : ∀ a : Fin 5,
        Function.update (fun b : Fin 5 => W2c b x) a ((cov (fun p : M => W2c a p) x) (U1 x)) =
          Function.update (s5 ∘ τ ∘ τ) a (d5 (τ (τ a))) := by
      intro a
      apply funext
      intro b
      rcases eq_or_ne b a with rfl | hb
      · rw [hW2c b]
        simp [Function.update, d5]
      · have hf : W2c b x = (s5 ∘ τ ∘ τ) b := by
          fin_cases b <;> simp [s5, W2, W2c, V3, τ, hV, vec4]
        simp [Function.update, hb, hf]
    have hsum2 : (∑ a : Fin 5, nablaα x (Function.update (fun b : Fin 5 => W2b b x) a
          ((cov (fun p : M => W2b a p) x) (U1 x)))) =
        ∑ a : Fin 5, nablaα x (Function.update (s5 ∘ τ) a (d5 (τ a))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hupd2 a]
    have hsum3 : (∑ a : Fin 5, nablaα x (Function.update (fun b : Fin 5 => W2c b x) a
          ((cov (fun p : M => W2c a p) x) (U1 x)))) =
        ∑ a : Fin 5, nablaα x (Function.update (s5 ∘ τ ∘ τ) a (d5 (τ (τ a)))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hupd3 a]
    have hpair := fiberRegion_tensor_sum_cyclePair (nablaα x) s5 d5 τ
      (by intro a; fin_cases a <;> simp [τ]) hβ
    have hS : (∑ a : Fin 5, nablaα x (Function.update s5 a (d5 a))) +
        (∑ a : Fin 5, nablaα x (Function.update (fun b : Fin 5 => W2b b x) a
          ((cov (fun p : M => W2b a p) x) (U1 x)))) +
        (∑ a : Fin 5, nablaα x (Function.update (fun b : Fin 5 => W2c b x) a
          ((cov (fun p : M => W2c a p) x) (U1 x)))) = 0 := by
      simpa [hsum2, hsum3] using hpair
    calc
      nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 X Y Z W))) +
          nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 Y Z X W))) +
          nabla2α x (Fin.cons u1 (fiberRegion_fin5_cons u2 (vec4 Z X Y W)))
          = (mvfderiv (I := I) f x (U1 x) - ∑ a : Fin 5, nablaα x (Function.update s5 a (d5 a))) +
              (mvfderiv (I := I) f2 x (U1 x) -
                ∑ a : Fin 5, nablaα x (Function.update (fun b : Fin 5 => W2b b x) a
                  ((cov (fun p : M => W2b a p) x) (U1 x)))) +
              (mvfderiv (I := I) f3 x (U1 x) -
                ∑ a : Fin 5, nablaα x (Function.update (fun b : Fin 5 => W2c b x) a
                  ((cov (fun p : M => W2c a p) x) (U1 x)))) := by
            rw [hderiv, hderiv2, hderiv3]
      _ = 0 := by
            rw [hext2]
            linarith [hS]
  exact ⟨hanti1, hanti2, hbianchi⟩

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem fiberRegion_roughLapRm04_mem_algebraicCurvatureTensorSubmodule
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (t : ℝ) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x)) :
    metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3))
        (nablaKRm04Field (I := I) S t 2 x) ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x := by
  classical
  have hA1 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4
      (S.base.connection t) (S.base.rm04 t) (nablaKRm04Field (I := I) S t 1) := by
    simpa [nablaKRm04Field_zero] using (nablaKRm04Field_realizes (I := I) S t 0)
  have hA2 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5
      (S.base.connection t) (nablaKRm04Field (I := I) S t 1) (nablaKRm04Field (I := I) S t 2) := by
    simpa using (nablaKRm04Field_realizes (I := I) S t 1)
  have hAlg : ∀ y : M, IsAlgCurvForm
      (fun X Y Z W : TangentSpace I y => tensor04StandardAt (I := I) (M := M) (S.base.rm04 t y) X Y Z W) := by
    intro y
    exact mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (S.base.metric t) y)
  have hSym6 : ∀ u1 u2 X Y Z W : TangentSpace I x,
      nablaKRm04Field (I := I) S t 2 x (Fin.cons u1 (Fin.cons u2 (vec4 X Y Z W))) =
          -nablaKRm04Field (I := I) S t 2 x (Fin.cons u1 (Fin.cons u2 (vec4 Y X Z W))) ∧
      nablaKRm04Field (I := I) S t 2 x (Fin.cons u1 (Fin.cons u2 (vec4 X Y Z W))) =
          -nablaKRm04Field (I := I) S t 2 x (Fin.cons u1 (Fin.cons u2 (vec4 X Y W Z))) ∧
      nablaKRm04Field (I := I) S t 2 x (Fin.cons u1 (Fin.cons u2 (vec4 X Y Z W))) +
          nablaKRm04Field (I := I) S t 2 x (Fin.cons u1 (Fin.cons u2 (vec4 Y Z X W))) +
          nablaKRm04Field (I := I) S t 2 x (Fin.cons u1 (Fin.cons u2 (vec4 Z X Y W))) = 0 :=
    fiberRegion_nabla2_of_algCurvForm (I := I) (S.base.connection t) (S.base.rm04 t)
      (nablaKRm04Field (I := I) S t 1) (nablaKRm04Field (I := I) S t 2) hA1 hA2 hAlg x
  let T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 6 x :=
    nablaKRm04Field (I := I) S t 2 x
  let R : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
    metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3)) T
  have hRapply : ∀ tail : Fin 4 → TangentSpace I x,
      R tail = ∑ i : Fin 3, ∑ j : Fin 3,
        identityInvMetric (Idx := Fin 3) i j * T (metricTraceInput (I := I) (basis i) (basis j) tail) := by
    intro tail
    rw [metricTrace0S2TensorInBasis_apply]
    rfl
  have hcons : ∀ (u1 u2 : TangentSpace I x) (tail : Fin 4 → TangentSpace I x),
      metricTraceInput (I := I) u1 u2 tail = Fin.cons u1 (Fin.cons u2 tail) := by
    intro u1 u2 tail
    rfl
  rw [mem_algebraicCurvatureTensorSubmodule_iff_symmetries]
  refine ⟨?_, ?_, ?_⟩
  · intro X Y Z W
    have hsym_per : ∀ i j : Fin 3,
        T (metricTraceInput (I := I) (basis i) (basis j) (vec4 X Y Z W)) =
          -T (metricTraceInput (I := I) (basis i) (basis j) (vec4 Y X Z W)) := by
      intro i j
      have h := (hSym6 (basis i) (basis j) X Y Z W).1
      simpa [T, hcons] using h
    calc
      tensor04StandardAt (I := I) (M := M) R X Y Z W
          = ∑ i : Fin 3, ∑ j : Fin 3,
              identityInvMetric (Idx := Fin 3) i j *
                T (metricTraceInput (I := I) (basis i) (basis j) (vec4 X Y Z W)) := by
            simpa [R] using hRapply (vec4 X Y Z W)
      _ = -∑ i : Fin 3, ∑ j : Fin 3,
              identityInvMetric (Idx := Fin 3) i j *
                T (metricTraceInput (I := I) (basis i) (basis j) (vec4 Y X Z W)) := by
            simp_rw [hsym_per]
            simp [Finset.sum_neg_distrib, mul_neg]
      _ = -tensor04StandardAt (I := I) (M := M) R Y X Z W := by
            rw [← hRapply (vec4 Y X Z W)]
            rfl
  · intro X Y Z W
    have hsym_per : ∀ i j : Fin 3,
        T (metricTraceInput (I := I) (basis i) (basis j) (vec4 X Y Z W)) =
          -T (metricTraceInput (I := I) (basis i) (basis j) (vec4 X Y W Z)) := by
      intro i j
      have h := (hSym6 (basis i) (basis j) X Y Z W).2.1
      simpa [T, hcons] using h
    calc
      tensor04StandardAt (I := I) (M := M) R X Y Z W
          = ∑ i : Fin 3, ∑ j : Fin 3,
              identityInvMetric (Idx := Fin 3) i j *
                T (metricTraceInput (I := I) (basis i) (basis j) (vec4 X Y Z W)) := by
            simpa [R] using hRapply (vec4 X Y Z W)
      _ = -∑ i : Fin 3, ∑ j : Fin 3,
              identityInvMetric (Idx := Fin 3) i j *
                T (metricTraceInput (I := I) (basis i) (basis j) (vec4 X Y W Z)) := by
            simp_rw [hsym_per]
            simp [Finset.sum_neg_distrib, mul_neg]
      _ = -tensor04StandardAt (I := I) (M := M) R X Y W Z := by
            rw [← hRapply (vec4 X Y W Z)]
            rfl
  · intro X Y Z W
    have hsym_per : ∀ i j : Fin 3,
        T (metricTraceInput (I := I) (basis i) (basis j) (vec4 X Y Z W)) +
            T (metricTraceInput (I := I) (basis i) (basis j) (vec4 Y Z X W)) +
            T (metricTraceInput (I := I) (basis i) (basis j) (vec4 Z X Y W)) = 0 := by
      intro i j
      have h := (hSym6 (basis i) (basis j) X Y Z W).2.2
      simpa [T, hcons] using h
    calc
      tensor04StandardAt (I := I) (M := M) R X Y Z W +
          tensor04StandardAt (I := I) (M := M) R Y Z X W +
          tensor04StandardAt (I := I) (M := M) R Z X Y W
          = (∑ i : Fin 3, ∑ j : Fin 3,
              identityInvMetric (Idx := Fin 3) i j *
                T (metricTraceInput (I := I) (basis i) (basis j) (vec4 X Y Z W))) +
              (∑ i : Fin 3, ∑ j : Fin 3,
                identityInvMetric (Idx := Fin 3) i j *
                  T (metricTraceInput (I := I) (basis i) (basis j) (vec4 Y Z X W))) +
              (∑ i : Fin 3, ∑ j : Fin 3,
                identityInvMetric (Idx := Fin 3) i j *
                  T (metricTraceInput (I := I) (basis i) (basis j) (vec4 Z X Y W))) := by
            rw [show tensor04StandardAt (I := I) (M := M) R X Y Z W =
                ∑ i : Fin 3, ∑ j : Fin 3, identityInvMetric (Idx := Fin 3) i j *
                  T (metricTraceInput (I := I) (basis i) (basis j) (vec4 X Y Z W)) from by
              simpa [R] using hRapply (vec4 X Y Z W)]
            rw [show tensor04StandardAt (I := I) (M := M) R Y Z X W =
                ∑ i : Fin 3, ∑ j : Fin 3, identityInvMetric (Idx := Fin 3) i j *
                  T (metricTraceInput (I := I) (basis i) (basis j) (vec4 Y Z X W)) from by
              simpa [R] using hRapply (vec4 Y Z X W)]
            rw [show tensor04StandardAt (I := I) (M := M) R Z X Y W =
                ∑ i : Fin 3, ∑ j : Fin 3, identityInvMetric (Idx := Fin 3) i j *
                  T (metricTraceInput (I := I) (basis i) (basis j) (vec4 Z X Y W)) from by
              simpa [R] using hRapply (vec4 Z X Y W)]
      _ = 0 := by
            have hper2 : ∀ i j : Fin 3,
                identityInvMetric (Idx := Fin 3) i j *
                    T (metricTraceInput (I := I) (basis i) (basis j) (vec4 X Y Z W)) +
                  identityInvMetric (Idx := Fin 3) i j *
                    T (metricTraceInput (I := I) (basis i) (basis j) (vec4 Y Z X W)) +
                  identityInvMetric (Idx := Fin 3) i j *
                    T (metricTraceInput (I := I) (basis i) (basis j) (vec4 Z X Y W)) = 0 := by
              intro i j
              have h := hsym_per i j
              calc
                identityInvMetric (Idx := Fin 3) i j *
                      T (metricTraceInput (I := I) (basis i) (basis j) (vec4 X Y Z W)) +
                    identityInvMetric (Idx := Fin 3) i j *
                      T (metricTraceInput (I := I) (basis i) (basis j) (vec4 Y Z X W)) +
                    identityInvMetric (Idx := Fin 3) i j *
                      T (metricTraceInput (I := I) (basis i) (basis j) (vec4 Z X Y W))
                    = identityInvMetric (Idx := Fin 3) i j *
                        (T (metricTraceInput (I := I) (basis i) (basis j) (vec4 X Y Z W)) +
                          T (metricTraceInput (I := I) (basis i) (basis j) (vec4 Y Z X W)) +
                          T (metricTraceInput (I := I) (basis i) (basis j) (vec4 Z X Y W))) := by
                      ring
                _ = 0 := by
                      rw [h]
                      ring
            calc
              (∑ i : Fin 3, ∑ j : Fin 3,
                    identityInvMetric (Idx := Fin 3) i j *
                      T (metricTraceInput (I := I) (basis i) (basis j) (vec4 X Y Z W))) +
                  (∑ i : Fin 3, ∑ j : Fin 3,
                    identityInvMetric (Idx := Fin 3) i j *
                      T (metricTraceInput (I := I) (basis i) (basis j) (vec4 Y Z X W))) +
                  (∑ i : Fin 3, ∑ j : Fin 3,
                    identityInvMetric (Idx := Fin 3) i j *
                      T (metricTraceInput (I := I) (basis i) (basis j) (vec4 Z X Y W)))
                  = ∑ i : Fin 3, ∑ j : Fin 3,
                      (identityInvMetric (Idx := Fin 3) i j *
                          T (metricTraceInput (I := I) (basis i) (basis j) (vec4 X Y Z W)) +
                        identityInvMetric (Idx := Fin 3) i j *
                          T (metricTraceInput (I := I) (basis i) (basis j) (vec4 Y Z X W)) +
                        identityInvMetric (Idx := Fin 3) i j *
                          T (metricTraceInput (I := I) (basis i) (basis j) (vec4 Z X Y W))) := by
                    rw [← Finset.sum_add_distrib]
                    rw [← Finset.sum_add_distrib]
                    apply Finset.sum_congr rfl
                    intro i _
                    rw [← Finset.sum_add_distrib]
                    rw [← Finset.sum_add_distrib]
              _ = 0 := by
                    apply Finset.sum_eq_zero
                    intro i _
                    apply Finset.sum_eq_zero
                    intro j _
                    exact hper2 i j

omit [IsManifold I 3 M] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem fiberRegion_roughLapRm04_component_eq
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {t : ℝ} (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (hOrth : OrthonormalBasisAt (I := I) (S.base.metric t) x basis)
    (a b c d : Fin 3) :
    metricTraceFirstTwo0SAt (I := I) (S.base.metric t) (nablaKRm04Field (I := I) S t 2 x)
        (vec4 (I := I) (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d)) =
      tensor04StandardAt (I := I) (M := M)
        (metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3))
          (nablaKRm04Field (I := I) S t 2 x))
        (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d) := by
  have hinv : MetricInverseInBasis (I := I) (S.base.metric t) x basis
      (identityInvMetric (Idx := Fin 3)) := by
    exact Tensor0SBundle.metricInverseInBasis_identity_of_orthonormal (I := I)
      (S.base.metric t) basis (by
        intro i j
        simpa [delta3] using hOrth i j)
  rw [← metricTrace0S2InBasis_eq_metricTrace (I := I) (S.base.metric t) basis
    (identityInvMetric (Idx := Fin 3)) hinv (nablaKRm04Field (I := I) S t 2 x)
    (vec4 (I := I) (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d))]
  rw [← metricTrace0S2TensorInBasis_apply]
  rfl

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem pulledRmComp_pullback
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3)) :
    UhlenbeckPullbackRmComponents iota
      (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
      (pulledRmComp S basisAt iota) := by
  intro t x a b c d
  change tensor04StandardAt (I := I) (M := M) (uhlenbeckPulledRm04At S basisAt iota t x)
      (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d) =
    uhlenbeckPullbackRmInFrame iota
      (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)) t x a b c d
  convert uhlenbeckPulledRm04At_apply_basis
    (I := I) (M := M) S basisAt iota t x a b c d using 1 ; rfl

omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma fiberRegion_pulledComponent_continuousOn_time
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3))
    (hiotaCont : ∀ x : M, ContinuousOn (fun t : ℝ => iota t x) (Set.Icc 0 T))
    (x : M) (a b c d : Fin 3) :
    ContinuousOn (fun s : ℝ => tensor04StandardAt (I := I) (M := M)
        (uhlenbeckPulledRm04At S basisAt iota s x)
        (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d))
      (Set.Icc 0 T) := by
  classical
  have hiota_comp : ∀ a k : Fin 3, ContinuousOn (fun s : ℝ => iota s x a k) (Set.Icc 0 T) := by
    intro a k
    have h1 : ContinuousOn (fun s : ℝ => iota s x a) (Set.Icc 0 T) := (continuousOn_pi.mp (hiotaCont x)) a
    exact (continuousOn_pi.mp h1) k
  have hrm04_comp : ∀ v w y z : TangentSpace I x,
      ContinuousOn (fun s : ℝ => tensor04StandardAt (I := I) (M := M) (S.base.rm04 s x) v w y z)
        (Set.Icc 0 T) := by
    intro v w y z
    rw [continuousOn_iff_continuous_domRestrict]
    let P : Set ℝ := Set.Icc 0 T
    have hA : tensor0SFamilyContinuousOnSet (I := I) (M := M) 4 P
        (fun t x => S.base.rm04 t x) := by
      exact tensor0SFamilyContinuousOnSet.mono (I := I) (M := M)
        hS.rm04Cont (by intro s hs; exact hs)
    have heval := tensor0SFamilyContinuousOnSet.eval_continuous (I := I) (M := M) (s := 4)
      (K := P) (A := fun t x => S.base.rm04 t x) hA
      (P := {q : ℝ // q ∈ P}) (τ := fun p : {q : ℝ // q ∈ P} => p.1)
      (b := fun p : {q : ℝ // q ∈ P} => x)
      continuous_subtype_val (fun p : {q : ℝ // q ∈ P} => p.2) continuous_const
      (v := fun i : Fin 4 => fun p : {q : ℝ // q ∈ P} =>
        if i = 0 then v else if i = 1 then w else if i = 2 then y else z)
      (by
        intro i
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const)
    have hmain : Continuous (fun p : {q : ℝ // q ∈ P} =>
        tensor04StandardAt (I := I) (M := M) (S.base.rm04 p.1 x) v w y z) := by
      refine heval.congr (fun p => ?_)
      rfl
    change Continuous (fun p : {q : ℝ // q ∈ Set.Icc 0 T} =>
      tensor04StandardAt (I := I) (M := M) (S.base.rm04 p.1 x) v w y z)
    simpa only [P] using hmain
  have hpoly : ∀ s : ℝ,
      tensor04StandardAt (I := I) (M := M) (uhlenbeckPulledRm04At S basisAt iota s x)
          (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          iota s x a i * iota s x b j * iota s x c k * iota s x d l *
            tensor04StandardAt (I := I) (M := M) (S.base.rm04 s x)
              (basisAt x i) (basisAt x j) (basisAt x k) (basisAt x l) := by
    intro s
    have h := uhlenbeckPulledRm04At_apply_basis (I := I) (M := M) S basisAt iota s x a b c d
    convert h using 1 ; rfl
  rw [continuousOn_congr (fun s hs => hpoly s)]
  refine continuousOn_finsetSum Finset.univ ?_
  intro i _
  refine continuousOn_finsetSum Finset.univ ?_
  intro j _
  refine continuousOn_finsetSum Finset.univ ?_
  intro k _
  refine continuousOn_finsetSum Finset.univ ?_
  intro l _
  have hmul :=
    ((((hiota_comp a i).mul (hiota_comp b j)).mul (hiota_comp c k)).mul (hiota_comp d l)).mul
      (hrm04_comp (basisAt x i) (basisAt x j) (basisAt x k) (basisAt x l))
  rw [show (fun s ↦ iota s x a i * iota s x b j * iota s x c k * iota s x d l *
      tensor04StandardAt (I := I) (M := M) (S.base.rm04 s x)
        (basisAt x i) (basisAt x j) (basisAt x k) (basisAt x l)) =
    (fun s ↦ (((iota s x a i * iota s x b j) * iota s x c k) * iota s x d l) *
      tensor04StandardAt (I := I) (M := M) (S.base.rm04 s x)
        (basisAt x i) (basisAt x j) (basisAt x k) (basisAt x l)) by rfl]
  exact hmul

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [IsManifold I 1 M]
  [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem fiberRegion_pullbackTensorAt_apply
    (iota : MatrixComp M (Fin 3)) (t : ℝ) (x : M)
    (A : Tensor04At (I := I) (M := M) x) (X Y Z W : TangentSpace I x) :
    tensor04StandardAt (I := I) (M := M) (uhlenbeckPullbackTensorAt basisAt iota t x A) X Y Z W =
      tensor04StandardAt (I := I) (M := M) A
        (uhlenbeckEndomorphismAt (basisAt x) iota t X)
        (uhlenbeckEndomorphismAt (basisAt x) iota t Y)
        (uhlenbeckEndomorphismAt (basisAt x) iota t Z)
        (uhlenbeckEndomorphismAt (basisAt x) iota t W) := by
  change (A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
      (fun i : Fin 4 =>
        uhlenbeckEndomorphismAt (basisAt x) iota t (vec4 X Y Z W i)) =
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
      (vec4 (uhlenbeckEndomorphismAt (basisAt x) iota t X)
        (uhlenbeckEndomorphismAt (basisAt x) iota t Y)
        (uhlenbeckEndomorphismAt (basisAt x) iota t Z)
        (uhlenbeckEndomorphismAt (basisAt x) iota t W))
  congr 1
  funext i
  fin_cases i <;> simp [vec4]


omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem fiberRegion_sum4_factor (A B C D : Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, A i * B j * C k * D l) =
      (∑ i : Fin 3, A i) * (∑ j : Fin 3, B j) * (∑ k : Fin 3, C k) * (∑ l : Fin 3, D l) := by
  calc
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, A i * B j * C k * D l)
        = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, A i * B j * C k * (∑ l : Fin 3, D l) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum]
    _ = ∑ i : Fin 3, ∑ j : Fin 3, (A i * B j) * (∑ k : Fin 3, C k * (∑ l : Fin 3, D l)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [show (∑ k : Fin 3, A i * B j * C k * (∑ l : Fin 3, D l)) =
              ∑ k : Fin 3, (A i * B j) * (C k * (∑ l : Fin 3, D l)) by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_assoc]]
          rw [← Finset.mul_sum]
    _ = ∑ i : Fin 3, A i * (∑ j : Fin 3, B j * (∑ k : Fin 3, C k * (∑ l : Fin 3, D l))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show (∑ j : Fin 3, (A i * B j) * (∑ k : Fin 3, C k * (∑ l : Fin 3, D l))) =
              ∑ j : Fin 3, A i * (B j * (∑ k : Fin 3, C k * (∑ l : Fin 3, D l))) by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_assoc]]
          rw [← Finset.mul_sum]
    _ = (∑ i : Fin 3, A i) * ((∑ j : Fin 3, B j) * ((∑ k : Fin 3, C k) * (∑ l : Fin 3, D l))) := by
          rw [← Finset.sum_mul]
          rw [← Finset.sum_mul]
          rw [← Finset.sum_mul]
    _ = (∑ i : Fin 3, A i) * (∑ j : Fin 3, B j) * (∑ k : Fin 3, C k) * (∑ l : Fin 3, D l) := by
          rw [mul_assoc, mul_assoc]

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem fiberRegion_sum5_swap
    (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → (Fin 4 → Fin 3) → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ I0 : Fin 4 → Fin 3, F i j k l I0) =
      ∑ I0 : Fin 4 → Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, F i j k l I0 := by
  rw [show (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ I0 : Fin 4 → Fin 3, F i j k l I0) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ I0 : Fin 4 → Fin 3, ∑ l : Fin 3, F i j k l I0 by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]]
  rw [show (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ I0 : Fin 4 → Fin 3, ∑ l : Fin 3, F i j k l I0) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ I0 : Fin 4 → Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, F i j k l I0 by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]]
  rw [show (∑ i : Fin 3, ∑ j : Fin 3, ∑ I0 : Fin 4 → Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, F i j k l I0) =
      ∑ i : Fin 3, ∑ I0 : Fin 4 → Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, F i j k l I0 by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]]
  rw [show (∑ i : Fin 3, ∑ I0 : Fin 4 → Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, F i j k l I0) =
      ∑ I0 : Fin 4 → Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, F i j k l I0 by
    rw [Finset.sum_comm]]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [IsManifold I 1 M]
  [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem fiberRegion_compU_mem_algebraicCurvatureTensorSubmodule
    (iota : MatrixComp M (Fin 3)) (t : ℝ) (x : M)
    (A : Tensor04At (I := I) (M := M) x)
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    uhlenbeckPullbackTensorAt basisAt iota t x A ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x := by
  rw [mem_algebraicCurvatureTensorSubmodule]
  have hform : IsAlgCurvForm (tensor04StandardAt (I := I) (M := M) A) :=
    mem_algebraicCurvatureTensorSubmodule.mp hA
  change IsAlgCurvForm (fun X Y Z W =>
    tensor04StandardAt (uhlenbeckPullbackTensorAt basisAt iota t x A) X Y Z W)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ y z w
    rw [fiberRegion_pullbackTensorAt_apply (I := I) (M := M) basisAt iota t x A (x₁ + x₂) y z w,
      fiberRegion_pullbackTensorAt_apply (I := I) (M := M) basisAt iota t x A x₁ y z w,
      fiberRegion_pullbackTensorAt_apply (I := I) (M := M) basisAt iota t x A x₂ y z w]
    rw [show uhlenbeckEndomorphismAt (basisAt x) iota t (x₁ + x₂) =
        uhlenbeckEndomorphismAt (basisAt x) iota t x₁ +
          uhlenbeckEndomorphismAt (basisAt x) iota t x₂ from by simp]
    exact hform.add_left _ _ _ _ _
  · intro a u y z w
    rw [fiberRegion_pullbackTensorAt_apply (I := I) (M := M) basisAt iota t x A (a • u) y z w,
      fiberRegion_pullbackTensorAt_apply (I := I) (M := M) basisAt iota t x A u y z w]
    rw [show uhlenbeckEndomorphismAt (basisAt x) iota t (a • u) =
        a • uhlenbeckEndomorphismAt (basisAt x) iota t u from by simp]
    exact hform.smul_left _ _ _ _ _
  · intro u v y z
    rw [fiberRegion_pullbackTensorAt_apply (I := I) (M := M) basisAt iota t x A u v y z,
      fiberRegion_pullbackTensorAt_apply (I := I) (M := M) basisAt iota t x A v u y z]
    exact hform.anti_first _ _ _ _
  · intro u v y z
    rw [fiberRegion_pullbackTensorAt_apply (I := I) (M := M) basisAt iota t x A u v y z,
      fiberRegion_pullbackTensorAt_apply (I := I) (M := M) basisAt iota t x A u v z y]
    exact hform.anti_last _ _ _ _
  · intro u v y z
    rw [fiberRegion_pullbackTensorAt_apply (I := I) (M := M) basisAt iota t x A u v y z,
      fiberRegion_pullbackTensorAt_apply (I := I) (M := M) basisAt iota t x A v y u z,
      fiberRegion_pullbackTensorAt_apply (I := I) (M := M) basisAt iota t x A y u v z]
    exact hform.bianchi _ _ _ _

omit [CompleteSpace E] [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem fiberRegion_pulledTensor_scalarization_eq
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (iota : MatrixComp M (Fin 3)) (t : ℝ) (x : M)
    (horth : OrthonormalBasisAt (I := I) g x (basisAt x))
    (A : Tensor04At (I := I) (M := M) x)
    (hAlg : uhlenbeckPullbackTensorAt basisAt iota t x A ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (ν : Tensor04At (I := I) (M := M) x) :
    inner0S (I := I) g x 4 (uhlenbeckPullbackTensorAt basisAt iota t x A) ν =
      4 * inner ℝ (uhlenbeckCurvatureOperatorMatrix
        (fun t' x' a b c d => tensor04StandardAt (I := I) (M := M)
          (uhlenbeckPullbackTensorAt basisAt iota t' x' A)
          (basisAt x' a) (basisAt x' b) (basisAt x' c) (basisAt x' d)) t x)
        (regionSupportVector g basisAt x ν) := by
  have hmat : uhlenbeckCurvatureOperatorMatrix
        (fun t' x' a b c d => tensor04StandardAt (I := I) (M := M)
          (uhlenbeckPullbackTensorAt basisAt iota t' x' A)
          (basisAt x' a) (basisAt x' b) (basisAt x' c) (basisAt x' d)) t x =
      matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x)
        ⟨uhlenbeckPullbackTensorAt basisAt iota t x A, hAlg⟩) := by
    have hmain := uhlenbeckCurvatureOperatorMatrixAsMatrix_eq_curvatureOperatorMatrixAt
      (I := I) (M := M) (x := x) (basis := basisAt x)
      (A := ⟨uhlenbeckPullbackTensorAt basisAt iota t x A, hAlg⟩)
      (pulledRm := fun t' x' a b c d => tensor04StandardAt (I := I) (M := M)
        (uhlenbeckPullbackTensorAt basisAt iota t' x' A)
        (basisAt x' a) (basisAt x' b) (basisAt x' c) (basisAt x' d))
      (t := t)
      (by intro a b c d; rfl)
    rw [← hmain]
    unfold matrixToEuclidean uhlenbeckCurvatureOperatorMatrixAsMatrix uhlenbeckCurvatureOperatorMatrix
    rfl
  have hmain := inner0S_eq_four_mul_inner_regionProjMatrix (I := I) g x (basisAt x) horth hAlg ν
  rw [← hmat] at hmain
  rw [real_inner_comm] at hmain
  simpa [regionSupportVector] using hmain

omit [I.Boundaryless] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] in
private theorem fiberRegion_pulledRmComp_eq_rm
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : M) :
    ∀ a b c d : Fin 3,
      pulledRmComp S basisAt iota t x a b c d =
        rm (fun i j : Fin 3 => S.ricciAt t x (vec2 (I := I)
          (uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x i)
          (uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x j))) a b c d := by
  intro a b c d
  let moving : Module.Basis (Fin 3) Real (TangentSpace I x) :=
    uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x
  have hmovingOrth : ∀ i j : Fin 3, (S.base.metric t).inner x (moving i) (moving j) = kd i j := by
    intro i j
    dsimp [moving]
    exact uhlenbeckMovingBasis_orthonormalBasisAt (I := I) (M := M) hT S basisAt iota hiota0 hgram x
      (horth0 x) ht i j
  calc
    pulledRmComp S basisAt iota t x a b c d
        = tensor04StandardAt (uhlenbeckPulledRm04At S basisAt iota t x)
            (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d) := rfl
    _ = tensor04StandardAt (S.base.rm04 t x) (moving a) (moving b) (moving c) (moving d) := by
          rw [uhlenbeckPulledRm04At_apply]
          simp [moving, uhlenbeckMovingBasis_apply]
    _ = S.base.rm04 t x (vec4 (I := I) (moving a) (moving b) (moving c) (moving d)) := rfl
    _ = rm (fun i j : Fin 3 => S.ricciAt t x (vec2 (I := I) (moving i) (moving j))) a b c d := by
          have h := rm04Comp_ortho_eq_rm (I := I) S t (hdim x) moving hmovingOrth (slots4 a b c d)
          have hslots : (fun p : Fin 4 =>
              moving (if p = 0 then a else if p = 1 then b else if p = 2 then c else d)) =
              vec4 (I := I) (moving a) (moving b) (moving c) (moving d) := by
            funext p
            fin_cases p <;> rfl
          rw [← hslots]
          exact h

omit [I.Boundaryless] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] in
private theorem fiberRegion_pulledBTensor_eq_bTensorDown
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : M) (a b c d : Fin 3) :
    uhlenbeckPullbackRmInFrame iota
        (uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)))
        t x a b c d =
      bTensorDown (fun a' b' c' d' => pulledRmComp S basisAt iota t x a' b' c' d') a b c d := by
  let moving : Module.Basis (Fin 3) Real (TangentSpace I x) :=
    uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x
  let e : Fin 3 → TangentSpace I x := fun a => basisAt x a
  let P : Fin 3 → Fin 3 → ℝ := fun j i => moving.repr (basisAt x i) j
  have hP : ∀ i j : Fin 3, P j i = moving.repr (basisAt x i) j := by
    intro i j
    rfl
  have hmovingOrth : ∀ i j : Fin 3, (S.base.metric t).inner x (moving i) (moving j) = kd i j := by
    intro i j
    dsimp [moving]
    exact uhlenbeckMovingBasis_orthonormalBasisAt (I := I) (M := M) hT S basisAt iota hiota0 hgram x
      (horth0 x) ht i j
  have hginv : ∀ i j : Fin 3,
      (∑ k : Fin 3, solutionInverseMetricComponents S basisAt t x i k *
        (S.base.metric t).inner x (basisAt x k) (basisAt x j)) = kd i j := by
    intro i j
    have h := solutionInverseMetricComponents_mul_metric (I := I) (M := M) S basisAt t x i j
    simpa [metricCompInFrame, kd] using h
  have hiotaP : ∀ u v : Fin 3, (∑ i : Fin 3, iota t x u i * P v i) = kd u v := by
    intro u v
    calc
      (∑ i : Fin 3, iota t x u i * P v i)
          = moving.repr (∑ i : Fin 3, iota t x u i • basisAt x i) v := by
            rw [map_sum]
            simp [P, smul_eq_mul]
      _ = moving.repr (moving u) v := by
            congr 1
            rw [uhlenbeckMovingBasis_apply, uhlenbeckEndomorphism_apply_basis]
      _ = kd u v := by
            rw [moving.repr_self u, Finsupp.single_apply]
            simp [kd]
  let Rf : Fin 3 → Fin 3 → ℝ := fun i j => S.ricciAt t x (vec2 (I := I) (moving i) (moving j))
  have hBpull : uhlenbeckPullbackRmInFrame iota
        (uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)))
        t x a b c d =
      Bt Rf a b c d := by
    calc
      uhlenbeckPullbackRmInFrame iota
          (uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
            (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)))
          t x a b c d
          = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
              iota t x a i * iota t x b j * iota t x c k * iota t x d l *
                uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
                  (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
                  t x i j k l := rfl
      _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
              iota t x a i * iota t x b j * iota t x c k * iota t x d l *
                (∑ I0 : Fin 4 → Fin 3,
                  (∏ p : Fin 4, P (I0 p) (slots4 i j k l p)) * Bt Rf (I0 0) (I0 1) (I0 2) (I0 3)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            have h := uhlenbeckBTensorInFrame_fixedFrame_pullback (I := I) (M := M) S t (hdim x)
              (fun a => basisAt x a) moving P (solutionInverseMetricComponents S basisAt)
              hP hmovingOrth hginv i j k l
            have hval : uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
                  (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
                  t x i j k l =
                (∑ I0 : Fin 4 → Fin 3,
                  (∏ p : Fin 4, P (I0 p) (slots4 i j k l p)) * Bt Rf (I0 0) (I0 1) (I0 2) (I0 3)) := by
              calc
                uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
                    (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
                    t x i j k l
                    = uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
                        (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a _ => e a))
                        t x i j k l := by
                      unfold uhlenbeckBTensorInFrame
                      refine Finset.sum_congr rfl fun e0 _ => Finset.sum_congr rfl fun g0 _ =>
                        Finset.sum_congr rfl fun f0 _ => Finset.sum_congr rfl fun r0 _ => ?_
                      simp [solutionRm04CompInFrame, rm04Comp, e]
                _ = (∑ I0 : Fin 4 → Fin 3,
                      (∏ p : Fin 4, P (I0 p) (slots4 i j k l p)) * Bt Rf (I0 0) (I0 1) (I0 2) (I0 3)) := by
                      simpa [Rf] using h
            rw [hval]
      _ = ∑ I0 : Fin 4 → Fin 3,
              Bt Rf (I0 0) (I0 1) (I0 2) (I0 3) *
                (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
                  iota t x a i * iota t x b j * iota t x c k * iota t x d l *
                    (∏ p : Fin 4, P (I0 p) (slots4 i j k l p))) := by
            have hstep1 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
                  iota t x a i * iota t x b j * iota t x c k * iota t x d l *
                    (∑ I0 : Fin 4 → Fin 3,
                      (∏ p : Fin 4, P (I0 p) (slots4 i j k l p)) * Bt Rf (I0 0) (I0 1) (I0 2) (I0 3))) =
                ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ I0 : Fin 4 → Fin 3,
                  iota t x a i * iota t x b j * iota t x c k * iota t x d l *
                    (∏ p : Fin 4, P (I0 p) (slots4 i j k l p)) * Bt Rf (I0 0) (I0 1) (I0 2) (I0 3) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun I0 _ => ?_
              ring
            have hstep2 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ I0 : Fin 4 → Fin 3,
                  iota t x a i * iota t x b j * iota t x c k * iota t x d l *
                    (∏ p : Fin 4, P (I0 p) (slots4 i j k l p)) * Bt Rf (I0 0) (I0 1) (I0 2) (I0 3)) =
                ∑ I0 : Fin 4 → Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
                  iota t x a i * iota t x b j * iota t x c k * iota t x d l *
                    (∏ p : Fin 4, P (I0 p) (slots4 i j k l p)) * Bt Rf (I0 0) (I0 1) (I0 2) (I0 3) := by
              exact fiberRegion_sum5_swap (fun i j k l I0 =>
                iota t x a i * iota t x b j * iota t x c k * iota t x d l *
                  (∏ p : Fin 4, P (I0 p) (slots4 i j k l p)) * Bt Rf (I0 0) (I0 1) (I0 2) (I0 3))
            have hstep3 : (∑ I0 : Fin 4 → Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
                  iota t x a i * iota t x b j * iota t x c k * iota t x d l *
                    (∏ p : Fin 4, P (I0 p) (slots4 i j k l p)) * Bt Rf (I0 0) (I0 1) (I0 2) (I0 3)) =
                ∑ I0 : Fin 4 → Fin 3,
                  Bt Rf (I0 0) (I0 1) (I0 2) (I0 3) *
                    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
                      iota t x a i * iota t x b j * iota t x c k * iota t x d l *
                        (∏ p : Fin 4, P (I0 p) (slots4 i j k l p))) := by
              refine Finset.sum_congr rfl fun I0 _ => ?_
              rw [show (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
                    iota t x a i * iota t x b j * iota t x c k * iota t x d l *
                      (∏ p : Fin 4, P (I0 p) (slots4 i j k l p)) * Bt Rf (I0 0) (I0 1) (I0 2) (I0 3)) =
                  Bt Rf (I0 0) (I0 1) (I0 2) (I0 3) *
                    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
                      iota t x a i * iota t x b j * iota t x c k * iota t x d l *
                        (∏ p : Fin 4, P (I0 p) (slots4 i j k l p))) by
                calc
                  (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
                      iota t x a i * iota t x b j * iota t x c k * iota t x d l *
                        (∏ p : Fin 4, P (I0 p) (slots4 i j k l p)) * Bt Rf (I0 0) (I0 1) (I0 2) (I0 3))
                      = Bt Rf (I0 0) (I0 1) (I0 2) (I0 3) *
                          (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
                            iota t x a i * iota t x b j * iota t x c k * iota t x d l *
                              (∏ p : Fin 4, P (I0 p) (slots4 i j k l p))) := by
                        simp only [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
                        ring]
            exact (hstep1.trans hstep2).trans hstep3
      _ = ∑ I0 : Fin 4 → Fin 3,
              Bt Rf (I0 0) (I0 1) (I0 2) (I0 3) *
                ((∑ i : Fin 3, iota t x a i * P (I0 0) i) *
                  (∑ j : Fin 3, iota t x b j * P (I0 1) j) *
                  (∑ k : Fin 3, iota t x c k * P (I0 2) k) *
                  (∑ l : Fin 3, iota t x d l * P (I0 3) l)) := by
            refine Finset.sum_congr rfl fun I0 _ => ?_
            rw [show (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
                  iota t x a i * iota t x b j * iota t x c k * iota t x d l *
                    (∏ p : Fin 4, P (I0 p) (slots4 i j k l p))) =
                (∑ i : Fin 3, iota t x a i * P (I0 0) i) *
                  (∑ j : Fin 3, iota t x b j * P (I0 1) j) *
                  (∑ k : Fin 3, iota t x c k * P (I0 2) k) *
                  (∑ l : Fin 3, iota t x d l * P (I0 3) l) by
              simp only [Fin.prod_univ_four, slots4, Fin.isValue, Fin.reduceEq, reduceIte]
              rw [show (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
                    iota t x a i * iota t x b j * iota t x c k * iota t x d l *
                      (P (I0 0) i * P (I0 1) j * P (I0 2) k * P (I0 3) l)) =
                  (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
                    (iota t x a i * P (I0 0) i) * (iota t x b j * P (I0 1) j) *
                      (iota t x c k * P (I0 2) k) * (iota t x d l * P (I0 3) l)) by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
                ring]
              exact fiberRegion_sum4_factor (fun i => iota t x a i * P (I0 0) i)
                (fun j => iota t x b j * P (I0 1) j)
                (fun k => iota t x c k * P (I0 2) k)
                (fun l => iota t x d l * P (I0 3) l)]
      _ = ∑ I0 : Fin 4 → Fin 3,
              Bt Rf (I0 0) (I0 1) (I0 2) (I0 3) *
                (kd a (I0 0) * kd b (I0 1) * kd c (I0 2) * kd d (I0 3)) := by
            refine Finset.sum_congr rfl fun I0 _ => ?_
            rw [hiotaP a (I0 0), hiotaP b (I0 1), hiotaP c (I0 2), hiotaP d (I0 3)]
      _ = Bt Rf a b c d := by
            rw [Finset.sum_eq_single (slots4 a b c d)]
            · simp [slots4, kd]
            · intro I0 _ hI0
              have hne : ∃ p : Fin 4, I0 p ≠ slots4 a b c d p := by
                by_contra h
                apply hI0
                funext p
                by_contra hne
                exact h ⟨p, hne⟩
              rcases hne with ⟨p, hp⟩
              have hzero : kd (slots4 a b c d p) (I0 p) = 0 := by
                rw [kd, ite_eq_right]
                exact hp.symm
              calc
                Bt Rf (I0 0) (I0 1) (I0 2) (I0 3) *
                    (kd a (I0 0) * kd b (I0 1) * kd c (I0 2) * kd d (I0 3))
                    = Bt Rf (I0 0) (I0 1) (I0 2) (I0 3) *
                        (∏ q : Fin 4, kd (slots4 a b c d q) (I0 q)) := by
                      simp [Fin.prod_univ_four, slots4, Fin.isValue, Fin.reduceEq, reduceIte]
                _ = Bt Rf (I0 0) (I0 1) (I0 2) (I0 3) * 0 := by
                      rw [Finset.prod_eq_zero (f := fun q : Fin 4 => kd (slots4 a b c d q) (I0 q)) (by simp) hzero]
                _ = 0 := by ring
            · intro h
              exact absurd (Finset.mem_univ (slots4 a b c d)) h
  calc
    uhlenbeckPullbackRmInFrame iota
        (uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
          (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)))
        t x a b c d
        = Bt Rf a b c d := hBpull
    _ = bTensorDown (fun a' b' c' d' => pulledRmComp S basisAt iota t x a' b' c' d') a b c d := by
          have hrm : ∀ u v w z : Fin 3,
              pulledRmComp S basisAt iota t x u v w z =
                rm Rf u v w z := by
            intro u v w z
            have h := fiberRegion_pulledRmComp_eq_rm (I := I) (M := M) hT S basisAt iota hiota0 hgram
              hdim horth0 ht x u v w z
            simpa [Rf, moving] using h
          unfold Bt bTensorDown
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
          change rm Rf a e b f * rm Rf c e d f =
            pulledRmComp S basisAt iota t x a e b f * pulledRmComp S basisAt iota t x c e d f
          rw [hrm a e b f, hrm c e d f]

omit [I.Boundaryless] [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] in
private theorem fiberRegion_reaction_eq_reactionState
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : M) :
    uhlenbeckCurvatureOperatorReaction
        (fun t' x' a b c d => uhlenbeckPullbackRmInFrame iota
          (uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
            (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)))
          t' x' a b c d)
        t x =
      hamiltonIveyMatrixReactionEuclidean
        (uhlenbeckCurvatureOperatorMatrix (pulledRmComp S basisAt iota) t x) := by
  let moving : Module.Basis (Fin 3) Real (TangentSpace I x) :=
    uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x
  let Rf : Fin 3 → Fin 3 → ℝ := fun i j => S.ricciAt t x (vec2 (I := I) (moving i) (moving j))
  have hR : ∀ i j : Fin 3, Rf i j = Rf j i := by
    intro i j
    unfold Rf
    exact ricciAt_symm (I := I) (M := M) S t x (moving i) (moving j)
  have hrm : ∀ a b c d : Fin 3,
      pulledRmComp S basisAt iota t x a b c d = rm Rf a b c d := by
    intro a b c d
    have h := fiberRegion_pulledRmComp_eq_rm (I := I) (M := M) hT S basisAt iota hiota0 hgram
      hdim horth0 ht x a b c d
    simpa [Rf, moving] using h
  have hB : ∀ a b c d : Fin 3,
      uhlenbeckPullbackRmInFrame iota
          (uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
            (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)))
          t x a b c d =
        bTensorDown (fun a' b' c' d' => pulledRmComp S basisAt iota t x a' b' c' d') a b c d := by
    intro a b c d
    exact fiberRegion_pulledBTensor_eq_bTensorDown (I := I) (M := M) hT S basisAt iota hiota0 hgram
      hdim horth0 ht x a b c d
  exact uhlenbeckReaction_eq_reactionState_at (pulledRm := pulledRmComp S basisAt iota)
    (B := fun t' x' a b c d => uhlenbeckPullbackRmInFrame iota
      (uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
        (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)))
      t' x' a b c d)
    t x Rf hR hrm hB

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private lemma fiberRegion_continuousMultilinearMap_update_sum
    {ι : Type*} [Fintype ι] {x : M}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
    (m : Fin 4 → TangentSpace I x) (i : Fin 4)
    (c : ι → ℝ) (v : ι → TangentSpace I x) :
    f (Function.update m i (∑ p : ι, c p • v p)) =
      ∑ p : ι, c p * f (Function.update m i (v p)) := by
  classical
  have hsum : (∑ p : ι, c p • v p) = ∑ p ∈ Finset.univ, c p • v p := by simp
  have hsum2 : (∑ p : ι, c p * f (Function.update m i (v p))) =
      ∑ p ∈ Finset.univ, c p * f (Function.update m i (v p)) := by
    simp
  rw [hsum, hsum2]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rw [← zero_smul ℝ (0 : TangentSpace I x)]
      rw [ContinuousMultilinearMap.map_update_smul f m i (0 : ℝ) (0 : TangentSpace I x)]
      simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      rw [ContinuousMultilinearMap.map_update_add f m i (c a • v a) (∑ p ∈ s, c p • v p)]
      rw [ContinuousMultilinearMap.map_update_smul f m i (c a) (v a)]
      rw [ih]
      simp [Finset.sum_insert ha, smul_eq_mul]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private lemma fiberRegion_pulledTensor_apply_basis
    {x : M} (Q : Tensor04At (I := I) (M := M) x)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3)) (t : ℝ) (a b c d : Fin 3) :
    tensor04StandardAt (I := I) (M := M)
        (Q.compContinuousLinearMap (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t))
        (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d) =
      uhlenbeckPullbackRmInFrame iota
        (fun _s x a b c d => tensor04StandardAt (I := I) (M := M) Q
          (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d))
        t x a b c d := by
  classical
  change (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
      (fun i : Fin 4 =>
        uhlenbeckEndomorphismAt (basisAt x) iota t
          (vec4 (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d) i)) =
    uhlenbeckPullbackRmInFrame iota
      (fun s x a b c d => tensor04StandardAt (I := I) (M := M) Q
        (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d))
      t x a b c d
  simp only [uhlenbeckPullbackRmInFrame, tensor04StandardAt_apply]
  let g : Fin 4 → TangentSpace I x := fun _ => 0
  have harg : (fun i : Fin 4 =>
      uhlenbeckEndomorphismAt (basisAt x) iota t
        (vec4 (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d) i)) =
      Function.update (Function.update (Function.update (Function.update g 3
        (∑ l : Fin 3, iota t x d l • basisAt x l)) 2 (∑ k : Fin 3, iota t x c k • basisAt x k))
        1 (∑ j : Fin 3, iota t x b j • basisAt x j)) 0 (∑ i : Fin 3, iota t x a i • basisAt x i) := by
    funext i
    fin_cases i <;> simp [g, vec4, uhlenbeckEndomorphism_apply_basis]
  rw [harg]
  let m0 : Fin 4 → TangentSpace I x :=
    Function.update (Function.update (Function.update g 3
      (∑ l : Fin 3, iota t x d l • basisAt x l)) 2 (∑ k : Fin 3, iota t x c k • basisAt x k))
      1 (∑ j : Fin 3, iota t x b j • basisAt x j)
  have h0 : (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
      (Function.update m0 0 (∑ p : Fin 3, iota t x a p • basisAt x p)) =
      ∑ p : Fin 3, iota t x a p * (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
        (Function.update m0 0 (basisAt x p)) := by
    have h := fiberRegion_continuousMultilinearMap_update_sum (f := Q) m0 (0 : Fin 4)
      (fun p : Fin 3 => iota t x a p) (fun p : Fin 3 => basisAt x p)
    with_unfolding_all exact h
  rw [h0]
  have h1 : ∀ p : Fin 3,
      (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
        (Function.update m0 0 (basisAt x p)) =
      ∑ j : Fin 3, iota t x b j * (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
        (Function.update (Function.update m0 0 (basisAt x p)) 1 (basisAt x j)) := by
    intro p
    have h := fiberRegion_continuousMultilinearMap_update_sum (f := Q)
      (Function.update m0 0 (basisAt x p)) (1 : Fin 4)
      (fun j : Fin 3 => iota t x b j) (fun j : Fin 3 => basisAt x j)
    have hself : (Function.update (Function.update m0 0 (basisAt x p)) 1
        (∑ j : Fin 3, iota t x b j • basisAt x j)) = Function.update m0 0 (basisAt x p) := by
      funext n
      by_cases hn : n = 1
      · subst hn
        simp [m0]
      · simp [hn]
    simp only [hself] at h
    with_unfolding_all exact h
  have h2 : ∀ p q : Fin 3,
      (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
        (Function.update (Function.update m0 0 (basisAt x p)) 1 (basisAt x q)) =
      ∑ k : Fin 3, iota t x c k * (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
        (Function.update (Function.update (Function.update m0 0 (basisAt x p)) 1 (basisAt x q)) 2
          (basisAt x k)) := by
    intro p q
    have h := fiberRegion_continuousMultilinearMap_update_sum (f := Q)
      (Function.update (Function.update m0 0 (basisAt x p)) 1 (basisAt x q)) (2 : Fin 4)
      (fun k : Fin 3 => iota t x c k) (fun k : Fin 3 => basisAt x k)
    have hself : (Function.update (Function.update (Function.update m0 0 (basisAt x p)) 1 (basisAt x q)) 2
        (∑ k : Fin 3, iota t x c k • basisAt x k)) =
        Function.update (Function.update m0 0 (basisAt x p)) 1 (basisAt x q) := by
      funext n
      by_cases hn : n = 2
      · subst hn
        simp [m0]
      · simp [hn]
    simp only [hself] at h
    with_unfolding_all exact h
  have h3 : ∀ p q r : Fin 3,
      (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
        (Function.update (Function.update (Function.update m0 0 (basisAt x p)) 1
          (basisAt x q)) 2 (basisAt x r)) =
      ∑ l : Fin 3, iota t x d l * (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
        (Function.update (Function.update (Function.update (Function.update m0 0 (basisAt x p)) 1
          (basisAt x q)) 2 (basisAt x r)) 3 (basisAt x l)) := by
    intro p q r
    have h := fiberRegion_continuousMultilinearMap_update_sum (f := Q)
      (Function.update (Function.update (Function.update m0 0 (basisAt x p)) 1
        (basisAt x q)) 2 (basisAt x r)) (3 : Fin 4)
      (fun l : Fin 3 => iota t x d l) (fun l : Fin 3 => basisAt x l)
    have hself : (Function.update (Function.update (Function.update (Function.update m0 0 (basisAt x p)) 1
          (basisAt x q)) 2 (basisAt x r)) 3
        (∑ l : Fin 3, iota t x d l • basisAt x l)) =
        Function.update (Function.update (Function.update m0 0 (basisAt x p)) 1 (basisAt x q)) 2 (basisAt x r) := by
      funext n
      by_cases hn : n = 3
      · subst hn
        simp [m0]
      · simp [hn]
    simp only [hself] at h
    with_unfolding_all exact h
  have hbase : ∀ p q r l : Fin 3,
      (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
        (Function.update (Function.update (Function.update (Function.update m0 0
          (basisAt x p)) 1 (basisAt x q)) 2 (basisAt x r)) 3 (basisAt x l)) =
      (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
        (vec4 (basisAt x p) (basisAt x q) (basisAt x r) (basisAt x l)) := by
    intro p q r l
    congr 1
    funext n
    fin_cases n <;> simp [m0, vec4]
  calc
    ∑ p : Fin 3, iota t x a p * (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
        (Function.update m0 0 (basisAt x p))
        = ∑ p : Fin 3, iota t x a p * (∑ j : Fin 3, iota t x b j *
            (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
              (Function.update (Function.update m0 0 (basisAt x p)) 1 (basisAt x j))) := by
          refine Finset.sum_congr rfl ?_
          intro p hp
          rw [h1 p]
    _ = ∑ p : Fin 3, iota t x a p * (∑ j : Fin 3, iota t x b j * (∑ k : Fin 3, iota t x c k *
            (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
              (Function.update (Function.update (Function.update m0 0 (basisAt x p)) 1
                (basisAt x j)) 2 (basisAt x k)))) := by
          refine Finset.sum_congr rfl ?_
          intro p hp
          apply congrArg
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [h2 p j]
    _ = ∑ p : Fin 3, iota t x a p * (∑ j : Fin 3, iota t x b j * (∑ k : Fin 3, iota t x c k * (∑ l : Fin 3,
            iota t x d l * (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
              (Function.update (Function.update (Function.update
                (Function.update m0 0 (basisAt x p)) 1 (basisAt x j)) 2 (basisAt x k)) 3 (basisAt x l))))) := by
          refine Finset.sum_congr rfl ?_
          intro p hp
          apply congrArg
          refine Finset.sum_congr rfl ?_
          intro j hj
          apply congrArg
          refine Finset.sum_congr rfl ?_
          intro k hk
          rw [h3 p j k]
    _ = ∑ p : Fin 3, iota t x a p * (∑ j : Fin 3, iota t x b j * (∑ k : Fin 3, iota t x c k * (∑ l : Fin 3,
            iota t x d l * (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
              (vec4 (basisAt x p) (basisAt x j) (basisAt x k) (basisAt x l))))) := by
          refine Finset.sum_congr rfl ?_
          intro p hp
          apply congrArg
          refine Finset.sum_congr rfl ?_
          intro j hj
          apply congrArg
          refine Finset.sum_congr rfl ?_
          intro k hk
          apply congrArg
          refine Finset.sum_congr rfl ?_
          intro l hl
          rw [hbase p j k l]
    _ = ∑ p : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          iota t x a p * iota t x b j * iota t x c k * iota t x d l *
            (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ)
              (vec4 (basisAt x p) (basisAt x j) (basisAt x k) (basisAt x l)) := by
          simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

omit [SigmaCompactSpace M] in
private theorem fiber_region_heat_reaction_on
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)
    (hiotaCont : ∀ x : M, ContinuousOn (fun t : ℝ => iota t x) (Set.Icc 0 T))
    (hiotaODE : BundleIsomorphismODEInFrameOn (D := RealTimeInterval.closed 0 T hT.le) iota
      (solutionRicciOneUpInFrame (I := I) S (solutionInverseMetricComponents S basisAt)
        (fun a x => basisAt x a))) :
    (by
      letI : ∀ x : M, NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
        fun x => @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore
      letI : ∀ x : M, InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
        fun x => @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore.toCore
      letI : ∀ x : M, CompleteSpace (Tensor04At (I := I) (M := M) x) :=
        fun x => inferInstance
      exact IsBundleHeatReactionOn
        (V := fun x : M => Tensor04At (I := I) (M := M) x)
        (fiberRegionFlat (I := I) (M := M) S basisAt iota)
        (RealTimeInterval.closed 0 T hT.le) (flowG (I := I) S)
        (fun _ => fiberRegionSource hT (I := I) (M := M) S basisAt)
        (uhlenbeckPulledRm04At S basisAt iota)) := by
  classical
  let : ∀ x : M, NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    fun x => @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore
  let : ∀ x : M, InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
    fun x => @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore.toCore
  let : ∀ x : M, CompleteSpace (Tensor04At (I := I) (M := M) x) :=
    fun x => inferInstance
  classical
  let D : RealTimeInterval := RealTimeInterval.closed 0 T hT.le
  let u : Real → (x : M) → Tensor04At (I := I) (M := M) x := uhlenbeckPulledRm04At S basisAt iota
  let A : Real → M → EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    fun t x => uhlenbeckCurvatureOperatorMatrix (pulledRmComp S basisAt iota) t x
  let w (x : M) (ν : Tensor04At (I := I) (M := M) x) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    regionSupportVector (I := I) (S.base.metric 0) basisAt x ν
  have hAlg : ∀ (t : ℝ) (x : M), u t x ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x := by
    intro t x
    exact uhlenbeckPulledRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (M := M) S basisAt iota t x
  have hscalar_eq : ∀ (s : ℝ) (x : M) (ν : Tensor04At (I := I) (M := M) x),
      inner ℝ (u s x) ν = 4 * inner ℝ (A s x) (w x ν) := by
    intro s x ν
    rw [tensor0S_inner_eq_inner0S (I := I) (S.base.metric 0) x (u s x) ν]
    have hmain := pulledScalarization_eq (I := I) (S.base.metric 0) S basisAt iota s x (horth0 x)
      (hAlg s x) ν
    simpa [A, w, u] using hmain
  let roughLapRm04 : FourComp M (Fin 3) := fun t x a b c d =>
    metricTraceFirstTwo0SAt (I := I) (S.base.metric t) (nablaKRm04Field (I := I) S t 2 x)
      (vec4 (I := I) (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d))
  let Borig : FourComp M (Fin 3) :=
    uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
      (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
  have hrm := solutionRm04CompInFrame_fixed_frame_evolution T hT S hS hdim basisAt
  let roughLapD : FourComp M (Fin 3) := fun t x a b c d =>
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      iota t x a i * iota t x b j * iota t x c k * iota t x d l * roughLapRm04 t x i j k l
  let Bpull : FourComp M (Fin 3) := fun t x a b c d =>
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      iota t x a i * iota t x b j * iota t x c k * iota t x d l * Borig t x i j k l
  have hlap : UhlenbeckLaplacianPullbackComponents iota roughLapRm04 roughLapD := by
    intro t x a b c d
    rfl
  have hB : UhlenbeckPullbackBComponents iota Borig Bpull := by
    intro t x a b c d
    rfl
  have hU : UhlenbeckCurvatureEvolutionInFrameOn (D := D)
      (pulledRmComp S basisAt iota) roughLapD Bpull := by
    exact uhlenbeckCurvatureEvolutionInFrameOn_of_ricciFlow (D := D) iota
      (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
      (pulledRmComp S basisAt iota) roughLapRm04 roughLapD Borig Bpull
      (solutionRicciOneUpInFrame (I := I) S (solutionInverseMetricComponents S basisAt)
        (fun a x => basisAt x a))
      hiotaODE (pulledRmComp_pullback (I := I) (M := M) hT S basisAt iota) hlap hB hrm
  have hU_deriv : ∀ (t : ℝ) (ht : t ∈ D.regular) (x : M) (a b c d : Fin 3),
      HasDerivAt (fun s : ℝ => pulledRmComp S basisAt iota s x a b c d)
        (uhlenbeckCurvatureEvolutionRHSInFrame roughLapD Bpull t x a b c d) t := by
    intro t ht x a b c d
    have h := hU ⟨t, ht⟩ x a b c d
    exact h.hasDerivAt (D.regular_mem_nhds ht)
  refine ⟨?scalarTimeContinuousWithinAt, ?scalarSliceSmooth, ?equation⟩
  · intro ν t ht x hflat
    have hAcomp : ∀ ij : Fin 3 × Fin 3,
        ContinuousOn (fun s : ℝ => (A s x).ofLp ij) (Set.Icc 0 T) := by
      intro ij
      have h := fiberRegion_pulledComponent_continuousOn_time (I := I) (M := M) hT S hS basisAt iota
        hiotaCont x (bivectorIndex3 ij.1).1 (bivectorIndex3 ij.1).2 (bivectorIndex3 ij.2).2 (bivectorIndex3 ij.2).1
      change ContinuousOn
        (fun s : ℝ ↦ pulledRmComp S basisAt iota s x
          (bivectorIndex3 ij.1).1 (bivectorIndex3 ij.1).2
          (bivectorIndex3 ij.2).2 (bivectorIndex3 ij.2).1) (Set.Icc 0 T)
      exact h
    have hsum : ContinuousOn (fun s : ℝ => ∑ ij : Fin 3 × Fin 3,
        (A s x).ofLp ij * (w x (ν x)).ofLp ij) (Set.Icc 0 T) := by
      refine continuousOn_finsetSum Finset.univ ?_
      intro ij _
      exact (hAcomp ij).mul continuousOn_const
    have hinner_cont : ContinuousOn (fun s : ℝ => inner ℝ (A s x) (w x (ν x))) (Set.Icc 0 T) := by
      have hEq : (fun s : ℝ => inner ℝ (A s x) (w x (ν x))) =
          fun s : ℝ => ∑ ij : Fin 3 × Fin 3, (A s x).ofLp ij * (w x (ν x)).ofLp ij := by
        funext s
        rw [PiLp.inner_apply]
        simp [inner, mul_comm]
      simpa [hEq] using hsum
    have hmain : ContinuousOn (fun s : ℝ => bundleInnerScalarization u ν s x) (Set.Icc 0 T) := by
      have hfun : (fun s : ℝ => bundleInnerScalarization u ν s x) =
          fun s : ℝ => 4 * inner ℝ (A s x) (w x (ν x)) := by
        funext s
        unfold bundleInnerScalarization
        rw [hscalar_eq s x (ν x)]
      rw [hfun]
      exact hinner_cont.const_mul 4
    change ContinuousWithinAt (fun s : ℝ ↦ bundleInnerScalarization u ν s x)
      (Set.Icc 0 T) t
    exact hmain.continuousWithinAt ht
  · intro ν t ht x hflat
    rcases hflat with ⟨η, nablaη, nabla2η, basis, hOrth, heqν, hη, h2η, hflat1, hflat2⟩
    have hlocal : (fun y : M => bundleInnerScalarization u ν t y) =ᶠ[𝓝 x]
        fun y : M => inner0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) (η y) := by
      filter_upwards [heqν] with y hy
      unfold bundleInnerScalarization
      rw [tensor0S_inner_eq_inner0S (I := I) (S.base.metric 0) y (u t y) (ν y)]
      have hiso := fiberInner_compUhlenbeck_isometry_tensor (I := I) (M := M) hT S basisAt iota hiota0 hgram
        horth0 ht y (S.base.rm04 t y) (η y)
      have hu : u t y = (S.base.rm04 t y).compContinuousLinearMap
          (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt y) iota t) := rfl
      rw [hu, hy]
      simpa [uhlenbeckPullbackTensorAt] using hiso
    have hsm : ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M => inner0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) (η y)) x :=
      (inner0S_contMDiff (I := I) (S.base.metric t) (S.base.rm04 t) η).contMDiffAt
    exact hsm.congr_of_eventuallyEq hlocal
  · intro ν t ht x hflat
    rcases hflat with ⟨η, nablaη, nabla2η, basis, hOrth, heqν, hη, h2η, hflat1, hflat2⟩
    let wv : EuclideanSpace ℝ (Fin 3 × Fin 3) := w x (ν x)
    have hscalar_fun : (fun s : ℝ => bundleInnerScalarization u ν s x) =
        fun s : ℝ => 4 * inner ℝ (A s x) wv := by
      funext s
      unfold bundleInnerScalarization
      rw [tensor0S_inner_eq_inner0S (I := I) (S.base.metric 0) x (u s x) (ν x)]
      have hmain := pulledScalarization_eq (I := I) (S.base.metric 0) S basisAt iota s x (horth0 x)
        (hAlg s x) (ν x)
      simpa [A, w, wv, u] using hmain
    have hAderiv_comp : ∀ ij : Fin 3 × Fin 3,
        HasDerivAt (fun s : ℝ => (A s x).ofLp ij)
          ((uhlenbeckCurvatureOperatorMatrix roughLapD t x).ofLp ij +
            (uhlenbeckCurvatureOperatorReaction Bpull t x).ofLp ij) t := by
      intro ij
      let a : Fin 3 := (bivectorIndex3 ij.1).1
      let b : Fin 3 := (bivectorIndex3 ij.1).2
      let c : Fin 3 := (bivectorIndex3 ij.2).2
      let d : Fin 3 := (bivectorIndex3 ij.2).1
      have hd := hU_deriv t ht x a b c d
      have hA : (fun s : ℝ => (A s x).ofLp ij) = fun s : ℝ => pulledRmComp S basisAt iota s x a b c d := by
        funext s
        simp [A, uhlenbeckCurvatureOperatorMatrix, a, b, c, d]
      have hrhs : uhlenbeckCurvatureEvolutionRHSInFrame roughLapD Bpull t x a b c d =
          (uhlenbeckCurvatureOperatorMatrix roughLapD t x).ofLp ij +
            (uhlenbeckCurvatureOperatorReaction Bpull t x).ofLp ij := by
        simp [uhlenbeckCurvatureEvolutionRHSInFrame, uhlenbeckCurvatureOperatorMatrix,
          uhlenbeckCurvatureOperatorReaction, a, b, c, d]
        ring
      rw [hA]
      exact hd.congr_deriv hrhs
    have hscalar_deriv : HasDerivAt (fun s : ℝ => 4 * inner ℝ (A s x) wv)
        (4 * inner ℝ (uhlenbeckCurvatureOperatorMatrix roughLapD t x +
            uhlenbeckCurvatureOperatorReaction Bpull t x) wv) t := by
      have hinner : HasDerivAt (fun s : ℝ => inner ℝ (A s x) wv)
          (inner ℝ (uhlenbeckCurvatureOperatorMatrix roughLapD t x +
            uhlenbeckCurvatureOperatorReaction Bpull t x) wv) t := by
        have hsum : HasDerivAt (fun s : ℝ => ∑ ij : Fin 3 × Fin 3, (A s x).ofLp ij * wv.ofLp ij)
            (∑ ij : Fin 3 × Fin 3,
              ((uhlenbeckCurvatureOperatorMatrix roughLapD t x).ofLp ij +
                (uhlenbeckCurvatureOperatorReaction Bpull t x).ofLp ij) * wv.ofLp ij) t := by
          have hraw : HasDerivAt (fun s : ℝ => ∑ ij ∈ (Finset.univ : Finset (Fin 3 × Fin 3)),
                (A s x).ofLp ij * wv.ofLp ij)
              (∑ ij ∈ (Finset.univ : Finset (Fin 3 × Fin 3)),
                ((uhlenbeckCurvatureOperatorMatrix roughLapD t x).ofLp ij +
                  (uhlenbeckCurvatureOperatorReaction Bpull t x).ofLp ij) * wv.ofLp ij) t := by
            exact HasDerivAt.sum (u := Finset.univ) (fun ij hij => (hAderiv_comp ij).mul_const (wv.ofLp ij))
          simpa using hraw
        have hinner_eq : (fun s : ℝ => inner ℝ (A s x) wv) =
            fun s : ℝ => ∑ ij : Fin 3 × Fin 3, (A s x).ofLp ij * wv.ofLp ij := by
          funext s
          rw [PiLp.inner_apply]
          simp [inner, mul_comm]
        have hderiv_eq : (∑ ij : Fin 3 × Fin 3,
              ((uhlenbeckCurvatureOperatorMatrix roughLapD t x).ofLp ij +
                (uhlenbeckCurvatureOperatorReaction Bpull t x).ofLp ij) * wv.ofLp ij) =
            inner ℝ (uhlenbeckCurvatureOperatorMatrix roughLapD t x +
              uhlenbeckCurvatureOperatorReaction Bpull t x) wv := by
          rw [PiLp.inner_apply]
          simp [inner, mul_comm]
        simpa [hinner_eq, hderiv_eq] using hsum
      simpa [mul_add] using hinner.const_mul 4
    have hlapAt : laplacianAt (I := I) (flowG (I := I) S) t
          (bundleInnerScalarization u ν t) x =
        4 * inner ℝ (uhlenbeckCurvatureOperatorMatrix roughLapD t x) wv := by
      have hlocal : (fun y : M => bundleInnerScalarization u ν t y) =ᶠ[𝓝 x]
          fun y : M => inner0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) (η y) := by
        filter_upwards [heqν] with y hy
        unfold bundleInnerScalarization
        rw [tensor0S_inner_eq_inner0S (I := I) (S.base.metric 0) y (u t y) (ν y)]
        have hiso := fiberInner_compUhlenbeck_isometry_tensor (I := I) (M := M) hT S basisAt iota hiota0 hgram
          horth0 (D.regular_subset ht) y (S.base.rm04 t y) (η y)
        have hu : u t y = (S.base.rm04 t y).compContinuousLinearMap
            (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt y) iota t) := rfl
        rw [hu, hy]
        simpa [uhlenbeckPullbackTensorAt] using hiso
      have hsm : ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
          (fun y : M => inner0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) (η y)) x :=
        (inner0S_contMDiff (I := I) (S.base.metric t) (S.base.rm04 t) η).contMDiffAt
      have hsm' : ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
          (bundleInnerScalarization u ν t) x := hsm.congr_of_eventuallyEq hlocal
      have hlap0 : laplacian (I := I) ((flowG (I := I) S).connection t) ((flowG (I := I) S).metric t)
            (fun y : M => inner0S (I := I) (S.base.metric t) y 4 (S.base.rm04 t y) (η y)) x =
          inner0S (I := I) (S.base.metric t) x 4
            (metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3))
              (nablaKRm04Field (I := I) S t 2 x)) (η x) := by
        have hA1 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4
            (S.base.connection t) (S.base.rm04 t) (nablaKRm04Field (I := I) S t 1) := by
          simpa [nablaKRm04Field_zero] using (nablaKRm04Field_realizes (I := I) S t 0)
        have hA2 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5
            (S.base.connection t) (nablaKRm04Field (I := I) S t 1) (nablaKRm04Field (I := I) S t 2) := by
          simpa using (nablaKRm04Field_realizes (I := I) S t 1)
        have hinv : MetricInverseInBasis (I := I) (S.base.metric t) x basis
            (identityInvMetric (Idx := Fin 3)) := by
          exact Tensor0SBundle.metricInverseInBasis_identity_of_orthonormal (I := I)
            (S.base.metric t) basis (by
              intro i j
              simpa [delta3] using hOrth i j)
        have hlap1 := laplacianAt_inner0S_eq_inner_roughLap_flowG_of_flat (I := I) (M := M) S
          (S.base.rm04 t) (nablaKRm04Field (I := I) S t 1) (nablaKRm04Field (I := I) S t 2)
          η nablaη nabla2η hA1 hA2 hη h2η basis (identityInvMetric (Idx := Fin 3)) hinv
          hflat1 hflat2
        simpa [laplacianAt] using hlap1
      have hlap1 : laplacian (I := I) ((flowG (I := I) S).connection t) ((flowG (I := I) S).metric t)
          (bundleInnerScalarization u ν t) x =
          inner0S (I := I) (S.base.metric t) x 4
            (metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3))
              (nablaKRm04Field (I := I) S t 2 x)) (η x) := by
        exact laplacian_congr_of_eventuallyEq (I := I) ((flowG (I := I) S).connection t)
          ((flowG (I := I) S).metric t) hsm' hsm hlocal |>.trans hlap0
      let R : Tensor04At (I := I) (M := M) x :=
        metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3))
          (nablaKRm04Field (I := I) S t 2 x)
      have hR : R ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
        fiberRegion_roughLapRm04_mem_algebraicCurvatureTensorSubmodule (I := I) (M := M) hT S t x basis
      have hcomp : ∀ a b c d : Fin 3,
          roughLapD t x a b c d = tensor04StandardAt (I := I) (M := M)
            (uhlenbeckPullbackTensorAt basisAt iota t x R)
            (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d) := by
        intro a b c d
        calc
          roughLapD t x a b c d
              = uhlenbeckPullbackRmInFrame iota roughLapRm04 t x a b c d := rfl
          _ = uhlenbeckPullbackRmInFrame iota
                (fun s y a' b' c' d' =>
                  metricTraceFirstTwo0SAt (I := I) (S.base.metric s) (nablaKRm04Field (I := I) S s 2 y)
                    (vec4 (I := I) (basisAt y a') (basisAt y b') (basisAt y c') (basisAt y d')))
                t x a b c d := rfl
          _ = uhlenbeckPullbackRmInFrame iota
                (fun s y a' b' c' d' =>
                  tensor04StandardAt (I := I) (M := M)
                    (metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3))
                      (nablaKRm04Field (I := I) S s 2 y))
                    (basisAt y a') (basisAt y b') (basisAt y c') (basisAt y d'))
                t x a b c d := by
                apply Finset.sum_congr rfl; intro i _
                apply Finset.sum_congr rfl; intro j _
                apply Finset.sum_congr rfl; intro k _
                apply Finset.sum_congr rfl; intro l _
                simpa using (congrArg (fun z : ℝ => iota t x a i * iota t x b j * iota t x c k * iota t x d l * z)
                  (fiberRegion_roughLapRm04_component_eq (I := I) (M := M) hT S basisAt x basis hOrth i j k l))
          _ = tensor04StandardAt (I := I) (M := M) (uhlenbeckPullbackTensorAt basisAt iota t x R)
                (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d) := by
                rw [show uhlenbeckPullbackRmInFrame iota
                      (fun s y a' b' c' d' =>
                        tensor04StandardAt (I := I) (M := M)
                          (metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3))
                            (nablaKRm04Field (I := I) S s 2 y))
                          (basisAt y a') (basisAt y b') (basisAt y c') (basisAt y d'))
                      t x a b c d =
                    uhlenbeckPullbackRmInFrame iota
                      (fun s y a' b' c' d' =>
                        tensor04StandardAt (I := I) (M := M) R
                          (basisAt y a') (basisAt y b') (basisAt y c') (basisAt y d'))
                      t x a b c d by
                    unfold uhlenbeckPullbackRmInFrame
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
                    simp [R]]
                exact (fiberRegion_pulledTensor_apply_basis (I := I) (M := M) R basisAt iota t a b c d).symm
      have hRalg : uhlenbeckPullbackTensorAt basisAt iota t x R ∈
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
        fiberRegion_compU_mem_algebraicCurvatureTensorSubmodule (I := I) (M := M) basisAt iota t x R hR
      have hiso := fiberInner_compUhlenbeck_isometry_tensor (I := I) (M := M) hT S basisAt iota hiota0 hgram
        horth0 (D.regular_subset ht) x R (η x)
      have hνx : ν x = uhlenbeckPullbackTensorAt basisAt iota t x (η x) := by
        exact heqν.self_of_nhds
      have hscal := fiberRegion_pulledTensor_scalarization_eq (I := I) (M := M)
        basisAt (S.base.metric 0) iota t x (horth0 x) R hRalg (ν x)
      have hmat : uhlenbeckCurvatureOperatorMatrix
            (fun t' x' a b c d => tensor04StandardAt (I := I) (M := M)
              (uhlenbeckPullbackTensorAt basisAt iota t' x' R)
              (basisAt x' a) (basisAt x' b) (basisAt x' c) (basisAt x' d)) t x =
          uhlenbeckCurvatureOperatorMatrix roughLapD t x := by
        unfold uhlenbeckCurvatureOperatorMatrix
        apply congrArg
        funext ij
        exact (hcomp (bivectorIndex3 ij.1).1 (bivectorIndex3 ij.1).2 (bivectorIndex3 ij.2).2 (bivectorIndex3 ij.2).1).symm
      calc
        laplacianAt (I := I) (flowG (I := I) S) t (bundleInnerScalarization u ν t) x
            = inner0S (I := I) (S.base.metric t) x 4 R (η x) := hlap1
        _ = inner0S (I := I) (S.base.metric 0) x 4 (uhlenbeckPullbackTensorAt basisAt iota t x R) (ν x) := by
              calc
                inner0S (I := I) (S.base.metric t) x 4 R (η x)
                    = inner0S (I := I) (S.base.metric 0) x 4
                        (uhlenbeckPullbackTensorAt basisAt iota t x R)
                        (uhlenbeckPullbackTensorAt basisAt iota t x (η x)) := by
                          simpa [uhlenbeckPullbackTensorAt] using hiso.symm
                _ = inner0S (I := I) (S.base.metric 0) x 4
                      (uhlenbeckPullbackTensorAt basisAt iota t x R) (ν x) := by
                      rw [hνx]
        _ = 4 * inner ℝ (uhlenbeckCurvatureOperatorMatrix
              (fun t' x' a b c d => tensor04StandardAt (I := I) (M := M)
                (uhlenbeckPullbackTensorAt basisAt iota t' x' R)
                (basisAt x' a) (basisAt x' b) (basisAt x' c) (basisAt x' d)) t x)
              (regionSupportVector (I := I) (S.base.metric 0) basisAt x (ν x)) := hscal
        _ = 4 * inner ℝ (uhlenbeckCurvatureOperatorMatrix roughLapD t x) wv := by
              rw [hmat]
    have hsource : fiberRegionSource hT (I := I) (M := M) S basisAt x (u t x) (ν x) =
        4 * inner ℝ (hamiltonIveyMatrixReactionEuclidean (A t x)) wv := by
      unfold fiberRegionSource
      have hmain := regionSource_at_pulled_eq (I := I) (S.base.metric 0) S basisAt iota t x
        (hAlg t x) (ν x)
      simpa [A, w, wv, u] using hmain
    have hreaction : uhlenbeckCurvatureOperatorReaction Bpull t x =
        hamiltonIveyMatrixReactionEuclidean (A t x) := by
      simpa [A, Bpull, Borig, uhlenbeckPullbackRmInFrame] using
        (fiberRegion_reaction_eq_reactionState (I := I) (M := M) hT S basisAt iota
          hiota0 hgram hdim horth0 (D.regular_subset ht) x)
    have htarget : laplacianAt (I := I) (flowG (I := I) S) t (bundleInnerScalarization u ν t) x +
          fiberRegionSource hT (I := I) (M := M) S basisAt x (u t x) (ν x) =
        4 * inner ℝ (uhlenbeckCurvatureOperatorMatrix roughLapD t x +
          hamiltonIveyMatrixReactionEuclidean (A t x)) wv := by
      rw [hlapAt, hsource]
      simp [inner_add_left, mul_add]
    have hfun : (fun s : ℝ => bundleInnerScalarization u ν s x) =
        fun s : ℝ => 4 * inner ℝ (A s x) wv := by
      funext s
      unfold bundleInnerScalarization
      rw [hscalar_eq s x (ν x)]
    have hderiv' : HasDerivAt (fun s : ℝ => 4 * inner ℝ (A s x) wv)
        (4 * inner ℝ (uhlenbeckCurvatureOperatorMatrix roughLapD t x +
          hamiltonIveyMatrixReactionEuclidean (A t x)) wv) t := by
      simpa [hreaction] using hscalar_deriv
    simpa [u, hfun] using (hderiv'.congr_deriv htarget.symm)
end Helpers

section FlatSectionHelpers

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem hamiltonIveyConvexMatrixRegionSupportEuclidean_conj
    (K τ : ℝ) (M O : Matrix (Fin 3) (Fin 3) ℝ) (hO : O * O.transpose = 1) :
    hamiltonIveyConvexMatrixRegionSupportEuclidean K τ (matrixToEuclidean (O.transpose * M * O)) =
      hamiltonIveyConvexMatrixRegionSupportEuclidean K τ (matrixToEuclidean M) := by
  unfold hamiltonIveyConvexMatrixRegionSupportEuclidean
  have heig := euclideanMatrixSymmetrization_matrixToEuclidean_orthogonal_conj_eigenvalues₀ M O hO
  simp_rw [heig]

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem regionNormalDirections_conj_scale_condition
    {M O : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hO : O * O.transpose = 1)
    (hM : (euclideanMatrixSymmetrization_isHermitian (matrixToEuclidean M)).eigenvalues₀ 0 < 0 ∨
      euclideanMatrixSymmetrization (matrixToEuclidean M) = 0) :
    (euclideanMatrixSymmetrization_isHermitian (matrixToEuclidean (ρ • (O.transpose * M * O)))).eigenvalues₀ 0 < 0 ∨
      euclideanMatrixSymmetrization (matrixToEuclidean (ρ • (O.transpose * M * O))) = 0 := by
  have hSM : euclideanMatrixSymmetrization (matrixToEuclidean (ρ • (O.transpose * M * O))) =
      ρ • (O.transpose * euclideanMatrixSymmetrization (matrixToEuclidean M) * O) := by
    calc
      euclideanMatrixSymmetrization (matrixToEuclidean (ρ • (O.transpose * M * O)))
          = ρ • euclideanMatrixSymmetrization (matrixToEuclidean (O.transpose * M * O)) := by
              exact euclideanMatrixSymmetrization_matrixToEuclidean_smul ρ (O.transpose * M * O)
      _ = ρ • (O.transpose * euclideanMatrixSymmetrization (matrixToEuclidean M) * O) := by
              rw [euclideanMatrixSymmetrization_matrixToEuclidean_conj]
  rcases hM with hneg | hzero
  · by_cases hρ₀ : ρ = 0
    · subst ρ
      right
      rw [hSM]
      simp
    · left
      have hρpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ₀)
      have hB : (O.transpose * euclideanMatrixSymmetrization (matrixToEuclidean M) * O).IsHermitian := by
        have hc : (O.conjTranspose * euclideanMatrixSymmetrization (matrixToEuclidean M) * O).IsHermitian :=
          Matrix.isHermitian_conjTranspose_mul_mul O (euclideanMatrixSymmetrization_isHermitian (matrixToEuclidean M))
        simpa using hc
      have hρB : (ρ • (O.transpose * euclideanMatrixSymmetrization (matrixToEuclidean M) * O)).IsHermitian := by
        unfold Matrix.IsHermitian
        rw [Matrix.conjTranspose_smul]
        rw [hB]
        simp [star_trivial]
      have hMain1 : (euclideanMatrixSymmetrization_isHermitian (matrixToEuclidean (ρ • (O.transpose * M * O)))).eigenvalues₀ =
          hρB.eigenvalues₀ := by
        exact eigenvalues₀_eq_of_charpoly_eq_real
          (euclideanMatrixSymmetrization_isHermitian (matrixToEuclidean (ρ • (O.transpose * M * O)))) hρB
          (by
            rw [hSM])
      have hMain2 : hρB.eigenvalues₀ = ρ • hB.eigenvalues₀ :=
        eigenvalues₀_smul_of_nonneg (hS := hB) hρ hρB
      have hMain3 : ρ • hB.eigenvalues₀ =
          ρ • (euclideanMatrixSymmetrization_isHermitian (matrixToEuclidean M)).eigenvalues₀ := by
        have hconj : hB.eigenvalues₀ = (euclideanMatrixSymmetrization_isHermitian (matrixToEuclidean M)).eigenvalues₀ :=
          eigenvalues₀_orthogonal_conj (S := euclideanMatrixSymmetrization (matrixToEuclidean M))
            (euclideanMatrixSymmetrization_isHermitian (matrixToEuclidean M)) hO
        rw [show hB.eigenvalues₀ = (euclideanMatrixSymmetrization_isHermitian (matrixToEuclidean M)).eigenvalues₀ from hconj]
      have hMain : (euclideanMatrixSymmetrization_isHermitian (matrixToEuclidean (ρ • (O.transpose * M * O)))).eigenvalues₀ =
          ρ • (euclideanMatrixSymmetrization_isHermitian (matrixToEuclidean M)).eigenvalues₀ :=
        hMain1.trans (hMain2.trans hMain3)
      rw [hMain]
      have hlt : ρ * (euclideanMatrixSymmetrization_isHermitian (matrixToEuclidean M)).eigenvalues₀ 0 < 0 :=
        mul_neg_of_pos_of_neg hρpos hneg
      simpa using hlt
  · right
    rw [hSM, hzero]
    simp

end FlatSectionHelpers
section FlatSectionProjection

omit [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem algebraicCurvatureTensorProjection_compUhlenbeck_commute
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : M)
    (A : Tensor04At (I := I) (M := M) x) :
    (algebraicCurvatureTensorProjection (I := I) (S.base.metric 0) x
        (A.compContinuousLinearMap (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t))
      : Tensor04At (I := I) (M := M) x) =
      ContinuousMultilinearMap.compContinuousLinearMap
        (algebraicCurvatureTensorProjection (I := I) (S.base.metric t) x A : Tensor04At (I := I) (M := M) x)
        (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t) := by
  classical
  let U : TangentSpace I x →L[ℝ] TangentSpace I x := uhlenbeckEndomorphismAt (basisAt x) iota t
  let compU : Tensor04At (I := I) (M := M) x → Tensor04At (I := I) (M := M) x :=
    fun B => (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 x).symm
      ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 x B).compContinuousLinearMap
        (fun _ : Fin 4 => U))
  let e : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x :=
    LinearEquiv.ofBijective U.toLinearMap (uhlenbeckEndomorphism_invertible hT S basisAt iota hiota0 hgram ht x)
  let Uinv : TangentSpace I x →L[ℝ] TangentSpace I x := e.symm.toContinuousLinearMap
  let compUinv : Tensor04At (I := I) (M := M) x → Tensor04At (I := I) (M := M) x :=
    fun B => (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 x).symm
      ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 x B).compContinuousLinearMap
        (fun _ : Fin 4 => Uinv))
  have hUinvU : ∀ v : TangentSpace I x, Uinv (U v) = v := by
    intro v
    change e.symm (e v) = v
    exact e.symm_apply_apply v
  have hcompUinv : ∀ B : Tensor04At (I := I) (M := M) x, compU (compUinv B) = B := by
    intro B
    apply tensor0SSpace_ext 4 x
    intro v
    change Tensor0SSpace.eval (compU (compUinv B)) v = Tensor0SSpace.eval B v
    dsimp [compU, compUinv]
    rw [Tensor0SSpace.eval_fiber_equiv_symm,
      ContinuousLinearEquiv.apply_symm_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    exact hUinvU (v i)
  have hchar : ∀ q : algebraicCurvatureTensorSubmodule (I := I) (M := M) x,
      inner0S (I := I) (S.base.metric 0) x 4
        (algebraicCurvatureTensorProjection (I := I) (S.base.metric 0) x
          (A.compContinuousLinearMap (fun _ : Fin 4 => U))) q =
      inner0S (I := I) (S.base.metric 0) x 4
        (ContinuousMultilinearMap.compContinuousLinearMap
          (algebraicCurvatureTensorProjection (I := I) (S.base.metric t) x A : Tensor04At (I := I) (M := M) x)
          (fun _ : Fin 4 => U)) q := by
    intro q
    let q' : Tensor04At (I := I) (M := M) x :=
      ContinuousMultilinearMap.compContinuousLinearMap
        (q : Tensor04At (I := I) (M := M) x) (fun _ : Fin 4 => Uinv)
    have hq' : q' ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x := by
      exact compContinuousLinearMap_mem_algebraicCurvatureTensorSubmodule (I := I) Uinv
        ⟨q, q.2⟩
    have hqU : q'.compContinuousLinearMap (fun _ : Fin 4 => U) = (q : Tensor04At (I := I) (M := M) x) := by
      dsimp [q']
      exact hcompUinv (q : Tensor04At (I := I) (M := M) x)
    have hiso := fiberInner_compUhlenbeck_isometry_tensor hT S basisAt iota hiota0 hgram horth0 ht x A q'
    calc
      inner0S (I := I) (S.base.metric 0) x 4
          (algebraicCurvatureTensorProjection (I := I) (S.base.metric 0) x
            (A.compContinuousLinearMap (fun _ : Fin 4 => U))) q
          = inner0S (I := I) (S.base.metric 0) x 4
              (A.compContinuousLinearMap (fun _ : Fin 4 => U)) q := by
              exact algebraicCurvatureTensorProjection_inner (I := I) (S.base.metric 0) x
                (A.compContinuousLinearMap (fun _ : Fin 4 => U)) q
      _ = inner0S (I := I) (S.base.metric 0) x 4
              (A.compContinuousLinearMap (fun _ : Fin 4 => U))
              (q'.compContinuousLinearMap (fun _ : Fin 4 => U)) := by
              rw [hqU]
      _ = inner0S (I := I) (S.base.metric t) x 4 A q' := by
              exact hiso
      _ = inner0S (I := I) (S.base.metric t) x 4
              (algebraicCurvatureTensorProjection (I := I) (S.base.metric t) x A) q' := by
              rw [algebraicCurvatureTensorProjection_inner (I := I) (S.base.metric t) x A ⟨q', hq'⟩]
      _ = inner0S (I := I) (S.base.metric 0) x 4
              (ContinuousMultilinearMap.compContinuousLinearMap
                (algebraicCurvatureTensorProjection (I := I) (S.base.metric t) x A : Tensor04At (I := I) (M := M) x)
                (fun _ : Fin 4 => U)) q := by
              have hiso' := fiberInner_compUhlenbeck_isometry_tensor hT S basisAt iota hiota0 hgram horth0 ht x
                (algebraicCurvatureTensorProjection (I := I) (S.base.metric t) x A : Tensor04At (I := I) (M := M) x) q'
              rw [← hqU]
              exact hiso'.symm
  let p : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    algebraicCurvatureTensorProjection (I := I) (S.base.metric 0) x
      (A.compContinuousLinearMap (fun _ : Fin 4 => U))
  let u : algebraicCurvatureTensorSubmodule (I := I) (M := M) x := ⟨
    ContinuousMultilinearMap.compContinuousLinearMap
      (algebraicCurvatureTensorProjection (I := I) (S.base.metric t) x A : Tensor04At (I := I) (M := M) x)
      (fun _ : Fin 4 => U),
    compContinuousLinearMap_mem_algebraicCurvatureTensorSubmodule (I := I) U
      (algebraicCurvatureTensorProjection (I := I) (S.base.metric t) x A)⟩
  have hdiff : ∀ q : algebraicCurvatureTensorSubmodule (I := I) (M := M) x,
      inner0S (I := I) (S.base.metric 0) x 4 ((p - u) : Tensor04At (I := I) (M := M) x) q = 0 := by
    intro q
    have h1 := hchar q
    have h2 : inner0S (I := I) (S.base.metric 0) x 4 u q =
        inner0S (I := I) (S.base.metric 0) x 4
          (ContinuousMultilinearMap.compContinuousLinearMap
            (algebraicCurvatureTensorProjection (I := I) (S.base.metric t) x A : Tensor04At (I := I) (M := M) x)
            (fun _ : Fin 4 => U)) q := by
      rfl
    have hsub : inner0S (I := I) (S.base.metric 0) x 4 ((p - u) : Tensor04At (I := I) (M := M) x) q =
        inner0S (I := I) (S.base.metric 0) x 4 (p : Tensor04At (I := I) (M := M) x) q -
          inner0S (I := I) (S.base.metric 0) x 4 (u : Tensor04At (I := I) (M := M) x) q := by
      change (tensor0SMetricData (I := I) (S.base.metric 0) x 4).flat
          ((p : Tensor04At (I := I) (M := M) x) - u) (q : Tensor04At (I := I) (M := M) x) =
        (tensor0SMetricData (I := I) (S.base.metric 0) x 4).flat
          (p : Tensor04At (I := I) (M := M) x) (q : Tensor04At (I := I) (M := M) x) -
        (tensor0SMetricData (I := I) (S.base.metric 0) x 4).flat
          (u : Tensor04At (I := I) (M := M) x) (q : Tensor04At (I := I) (M := M) x)
      simp [map_sub]
    rw [hsub]
    rw [h2] at h1
    linarith
  have hself : inner0S (I := I) (S.base.metric 0) x 4
      ((p - u) : Tensor04At (I := I) (M := M) x) (p - u) = 0 := by
    simpa using hdiff ⟨(p - u : Tensor04At (I := I) (M := M) x), by
      exact Submodule.sub_mem (algebraicCurvatureTensorSubmodule (I := I) (M := M) x) p.2 u.2⟩
  have hzero : (p - u : Tensor04At (I := I) (M := M) x) = 0 := by
    change (tensor0SMetricData (I := I) (S.base.metric 0) x 4).inner
        ((p - u : Tensor04At (I := I) (M := M) x)) (p - u) = 0 at hself
    exact ((tensor0SMetricData (I := I) (S.base.metric 0) x 4).inner_self_eq_zero_iff
      (p - u : Tensor04At (I := I) (M := M) x)).mp hself
  have hpeq : p = u := by
    apply Subtype.ext
    exact sub_eq_zero.mp hzero
  simpa [p, u] using congrArg Subtype.val hpeq

omit [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem regionProjMatrix_uhlenbeckPullback_eq_moving
    {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota t x a b =
        movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x => basisAt x a)) iota 0 x a b)
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : M)
    (A : Tensor04At (I := I) (M := M) x) :
    regionProjMatrix (I := I) (S.base.metric 0) (basisAt x)
        (uhlenbeckPullbackTensorAt (I := I) basisAt iota t x A) =
      regionProjMatrix (I := I) (S.base.metric t)
        (uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x) A := by
  unfold regionProjMatrix
  let pt : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    algebraicCurvatureTensorProjection (I := I) (S.base.metric t) x A
  let p0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    algebraicCurvatureTensorProjection (I := I) (S.base.metric 0) x
      (uhlenbeckPullbackTensorAt (I := I) basisAt iota t x A)
  let u : algebraicCurvatureTensorSubmodule (I := I) (M := M) x := ⟨
    ContinuousMultilinearMap.compContinuousLinearMap
      (pt : Tensor04At (I := I) (M := M) x)
      (fun _ : Fin 4 => uhlenbeckEndomorphismAt (basisAt x) iota t),
    compUhlenbeck_mem_algebraicCurvatureTensorSubmodule basisAt iota t pt⟩
  have hproj := algebraicCurvatureTensorProjection_compUhlenbeck_commute
    (I := I) (M := M) hT S basisAt iota hiota0 hgram horth0 ht x A
  have hpu : p0 = u := by
    apply Subtype.ext
    simpa [p0, u, pt, uhlenbeckPullbackTensorAt] using hproj
  change curvatureOperatorMatrixAt (I := I) x (basisAt x) p0 = _
  rw [hpu]
  simpa [u, pt] using curvatureOperatorMatrixAt_compU_eq_moving
    (I := I) (M := M) hT S basisAt iota hiota0 hgram ht x
      (algebraicCurvatureTensorProjection (I := I) (S.base.metric t) x A)

end FlatSectionProjection

section RadialTransportLinear

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection

variable [NeZero (Module.finrank ℝ E)]
variable [T2Space (TangentBundle I M)]

section TensorTransport

omit [NeZero (Module.finrank ℝ E)] in
omit [IsManifold I 2 M] [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
private theorem radialTransportTensorExtension_regionProjMatrix_eq_conj
    (g : SmoothRiemannianMetric I M) (p : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I p))
    (horth : OrthonormalBasisAt (I := I) g p basis)
    (η₀ : Tensor04At (I := I) (M := M) p)
    (χ : SmoothBumpFunction I p)
    (W : Fin 3 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hsupport : tsupport (χ : M → Real) ⊆ radialTransportSectionDomain (I := I) g p)
    (hW : ∀ i y, W i y = χ y • radialTransportSection (I := I) g p (basis i) y)
    (y : M) (hy : y ∈ radialTransportSectionDomain (I := I) g p)
    (basis' : Module.Basis (Fin 3) Real (TangentSpace I y))
    (horth' : OrthonormalBasisAt (I := I) g y basis') :
    ∃ O : Matrix (Fin 3) (Fin 3) Real,
      O * O.transpose = 1 ∧
      regionProjMatrix (I := I) g basis'
          (radialTransportTensorExtension g p basis η₀ W y) =
        (χ y) ^ 4 •
          (O.transpose * regionProjMatrix (I := I) g basis η₀ * O) := by
  classical
  let Tlin : TangentSpace I p →ₗ[Real] TangentSpace I y := radialTransportLinearMapAt g p y
  have hTbij : Function.Bijective Tlin := by
    have hTinj : Function.Injective Tlin := by
      intro a b hab
      exact radialTransportSection_injective (I := I) g p y hy
        (by simpa [Tlin, radialTransportLinearMapAt] using hab)
    have hTsurj : Function.Surjective Tlin :=
      radialTransportLinearMapAt_surjective (I := I) g p y hy
    exact ⟨hTinj, hTsurj⟩
  let e : TangentSpace I p ≃ₗ[Real] TangentSpace I y := LinearEquiv.ofBijective Tlin hTbij
  let basisY : Module.Basis (Fin 3) Real (TangentSpace I y) := basis.map e
  have horthY : OrthonormalBasisAt (I := I) g y basisY := by
    intro a b
    have hinner := radialTransportSection_inner_eq (I := I) g p (basis a) (basis b) y hy
    have hTa : (basisY a : TangentSpace I y) =
        radialTransportSection (I := I) g p (basis a) y := by
      dsimp [basisY]
      change (e (basis a) : TangentSpace I y) = _
      rfl
    have hTb : (basisY b : TangentSpace I y) =
        radialTransportSection (I := I) g p (basis b) y := by
      dsimp [basisY]
      change (e (basis b) : TangentSpace I y) = _
      rfl
    rw [hTa, hTb]
    simpa [horth a b] using hinner
  let O : Matrix (Fin 3) (Fin 3) Real :=
    bivectorFrameChangeMatrix (I := I) g basisY basis'
  have hO : O * O.transpose = 1 :=
    bivectorFrameChangeMatrix_mul_transpose_of_orthonormal
      (I := I) (M := M) g basisY basis' horthY horth'
  refine ⟨O, hO, ?_⟩
  let A₀ : algebraicCurvatureTensorSubmodule (I := I) (M := M) p :=
    algebraicCurvatureTensorProjection (I := I) g p η₀
  let AY : algebraicCurvatureTensorSubmodule (I := I) (M := M) y :=
    algebraicCurvatureTensorProjection (I := I) g y (radialTransportSectionTensor g p η₀ y)
  have hAY : (AY : Tensor04At (I := I) (M := M) y) =
      radialTransportSectionTensor g p
        (A₀ : Tensor04At (I := I) (M := M) p) y := by
    exact algebraicCurvatureTensorProjection_radialTransport_commute (I := I) g p
      (Module.finrank_eq_card_basis basis) η₀ y hy
  have hmatrixY : curvatureOperatorMatrixAt (I := I) y basisY AY =
      curvatureOperatorMatrixAt (I := I) p basis A₀ := by
    ext i j
    rw [show curvatureOperatorMatrixAt (I := I) y basisY AY i j =
        tensor04CurvatureOperatorMatrixAt (I := I) basisY
          (AY : Tensor04At (I := I) (M := M) y) i j by rfl]
    rw [hAY]
    simp only [tensor04CurvatureOperatorMatrixAt_apply]
    rw [radialTransportSectionTensor, dite_eq_left hy]
    change (A₀ : Tensor04At (I := I) (M := M) p)
        (fun a ↦ radialTransportInverseAt g p y hy
          (vec4 (basisY (bivectorIndex3 i).1) (basisY (bivectorIndex3 i).2)
            (basisY (bivectorIndex3 j).2) (basisY (bivectorIndex3 j).1) a)) =
      (A₀ : Tensor04At (I := I) (M := M) p)
        (vec4 (basis (bivectorIndex3 i).1) (basis (bivectorIndex3 i).2)
          (basis (bivectorIndex3 j).2) (basis (bivectorIndex3 j).1))
    congr 1
    funext a
    fin_cases a <;>
      change radialTransportInverseAt g p y hy
        (radialTransportLinearMapAt g p y _) = _ <;>
      exact radialTransportInverseAt_left_inverse (I := I) g p y hy _
  have hconj : curvatureOperatorMatrixAt (I := I) y basis' AY =
      O.transpose * curvatureOperatorMatrixAt (I := I) y basisY AY * O := by
    rw [← tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt
      (I := I) basis' AY]
    rw [← tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt
      (I := I) basisY AY]
    simpa only [O] using tensor04CurvatureOperatorMatrixAt_conj_of_orthonormal
      (I := I) (M := M) g basisY basis' horthY AY
  rw [radialTransportTensorExtension_eq_smul g p basis horth η₀ χ W hsupport hW y]
  unfold regionProjMatrix
  have hproj := congrArg Subtype.val
    ((algebraicCurvatureTensorProjection (I := I) g y).map_smul
      ((χ y) ^ 4) (radialTransportSectionTensor g p η₀ y))
  ext i j
  change tensor04StandardAt (I := I) (M := M)
      (algebraicCurvatureTensorProjection (I := I) g y
        ((χ y) ^ 4 • radialTransportSectionTensor g p η₀ y) :
          Tensor04At (I := I) (M := M) y) _ _ _ _ = _
  rw [hproj]
  change (χ y) ^ 4 * curvatureOperatorMatrixAt (I := I) y basis' AY i j = _
  rw [hconj, hmatrixY]
  rfl


omit [IsManifold I 3 M] [SigmaCompactSpace M] [NeZero (Module.finrank Real E)]
  [T2Space (TangentBundle I M)] [I.Boundaryless] in
private theorem fiberRegion_hasFlatSupportSectionsOn
    {T : Real} (hT : 0 < T) [I.Boundaryless]
    [T2Space (TangentBundle I M)]
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x ↦ basisAt x a)) iota t x a b =
        movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x ↦ basisAt x a)) iota 0 x a b)
    (K : Real) :
    (by
      letI : ∀ x : M, NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
        fun x ↦ @InnerProductSpace.Core.toNormedAddCommGroup Real
          (Tensor04At (I := I) (M := M) x) inferInstance inferInstance inferInstance
          (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore
      letI : ∀ x : M, InnerProductSpace Real (Tensor04At (I := I) (M := M) x) :=
        fun x ↦ @InnerProductSpace.ofCore Real (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance
          (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore.toCore
      letI : ∀ x : M, CompleteSpace (Tensor04At (I := I) (M := M) x) :=
        fun _ ↦ inferInstance
      exact HasFlatSupportSectionsOn (I := I) (Set.Icc 0 T)
        (V := fun x : M ↦ Tensor04At (I := I) (M := M) x)
        (fiberRegionFlat (I := I) (M := M) S basisAt iota)
        (regionNormalDirections (I := I) (S.base.metric 0) basisAt)
        (fiberRegionSupport hT (I := I) (M := M) S basisAt K)) := by
  classical
  let : ∀ x : M, NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    fun x ↦ @InnerProductSpace.Core.toNormedAddCommGroup Real
      (Tensor04At (I := I) (M := M) x) inferInstance inferInstance inferInstance
      (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore
  let : ∀ x : M, InnerProductSpace Real (Tensor04At (I := I) (M := M) x) :=
    fun x ↦ @InnerProductSpace.ofCore Real (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance
      (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore.toCore
  let : ∀ x : M, CompleteSpace (Tensor04At (I := I) (M := M) x) :=
    fun _ ↦ inferInstance
  refine ⟨?_⟩
  intro t ht x₀ ν' hν'
  let U : TangentSpace I x₀ →L[Real] TangentSpace I x₀ :=
    uhlenbeckEndomorphismAt (basisAt x₀) iota t
  let e : TangentSpace I x₀ ≃ₗ[Real] TangentSpace I x₀ :=
    LinearEquiv.ofBijective U.toLinearMap
      (uhlenbeckEndomorphism_invertible hT S basisAt iota hiota0 hgram ht x₀)
  let Uinv : TangentSpace I x₀ →L[Real] TangentSpace I x₀ :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hUinvU : ∀ v : TangentSpace I x₀, Uinv (U v) = v := by
    intro v
    change e.symm (e v) = v
    exact e.symm_apply_apply v
  let η₀ : Tensor04At (I := I) (M := M) x₀ :=
    ν'.compContinuousLinearMap (fun _ : Fin 4 ↦ Uinv)
  have hpull : uhlenbeckPullbackTensorAt (I := I) basisAt iota t x₀ η₀ = ν' := by
    apply tensor0SSpace_ext 4 x₀
    intro v
    change ν' (fun a ↦ Uinv (U (v a))) = ν' v
    congr 1
    funext a
    exact hUinvU (v a)
  let basis : Module.Basis (Fin 3) Real (TangentSpace I x₀) :=
    uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht x₀
  have horth : OrthonormalBasisAt (I := I) (S.base.metric t) x₀ basis :=
    uhlenbeckMovingBasis_orthonormalBasisAt (I := I) (M := M)
      hT S basisAt iota hiota0 hgram x₀ (horth0 x₀) ht
  obtain ⟨χ, W, hsupport, hW, _⟩ :=
    exists_localized_radial_transport_sections (I := I) (S.base.metric t) x₀
      (fun i ↦ basis i)
  let η : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4 :=
    radialTransportTensorExtension (S.base.metric t) x₀ basis η₀ W
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (S.base.connection t) (∞ : WithTop ℕ∞) := by
    simpa [SolutionFamily.connection, metricCov] using
      metricCov_smooth (I := I) (M := M) (S.base.metric t)
  let d : CanonicalSpatialDerivs0S (I := I) (M := M) (S.base.connection t) η :=
    CanonicalSpatialDerivs0S.ofSmoothConnection
      (E := E) (H := H) (I := I) (M := M) (S.base.connection t) hcov η
  let ν : (x : M) → Tensor04At (I := I) (M := M) x := fun y ↦
    uhlenbeckPullbackTensorAt (I := I) basisAt iota t y (η y)
  refine ⟨ν, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨η, d.nablaA, d.nabla2A, basis, horth, ?_, d.first, d.second, ?_, ?_⟩
    · exact Filter.Eventually.of_forall (fun _ ↦ rfl)
    · exact radialTransportTensorExtension_nabla_center_zero
        (I := I) (S.base.metric t) x₀ basis horth η₀ χ W hsupport hW d
    · exact radialTransportTensorExtension_metricTrace_center_zero
        (I := I) (S.base.metric t) x₀ basis horth η₀ χ W hsupport hW d
  · dsimp [ν, η]
    rw [radialTransportTensorExtension_initial
      (I := I) (S.base.metric t) x₀ basis horth η₀ χ W hsupport hW]
    exact hpull
  · intro y
    by_cases hχ : χ y = 0
    · have hηy : η y = 0 := by
        dsimp [η]
        rw [radialTransportTensorExtension_eq_smul
          (I := I) (S.base.metric t) x₀ basis horth η₀ χ W hsupport hW y]
        simp [hχ]
      have hνy : ν y = 0 := by
        dsimp [ν]
        rw [hηy]
        apply tensor0SSpace_ext 4 y
        intro v
        rfl
      rw [hνy, regionNormalDirections]
      right
      have hproj0 : (algebraicCurvatureTensorProjection (I := I) (S.base.metric 0) y
          (0 : Tensor04At (I := I) (M := M) y) :
          Tensor04At (I := I) (M := M) y) = 0 := by
        exact congrArg Subtype.val
          ((algebraicCurvatureTensorProjection (I := I) (S.base.metric 0) y).map_zero)
      unfold regionProjMatrix
      rw [show algebraicCurvatureTensorProjection (I := I) (S.base.metric 0) y
          (0 : Tensor04At (I := I) (M := M) y) = 0 by
        apply Subtype.ext
        exact hproj0]
      have hmatrix0 : curvatureOperatorMatrixAt (I := I) y (basisAt y)
          (0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) y) = 0 := by
        ext i j
        rfl
      rw [hmatrix0]
      ext i j
      simp [euclideanMatrixSymmetrization, matrixToEuclidean, euclideanToMatrix]
    · have hy : y ∈ radialTransportSectionDomain (I := I) (S.base.metric t) x₀ :=
        hsupport (subset_closure (show y ∈ Function.support (χ : M → Real) from hχ))
      let basisY : Module.Basis (Fin 3) Real (TangentSpace I y) :=
        uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht y
      have horthY : OrthonormalBasisAt (I := I) (S.base.metric t) y basisY :=
        uhlenbeckMovingBasis_orthonormalBasisAt (I := I) (M := M)
          hT S basisAt iota hiota0 hgram y (horth0 y) ht
      obtain ⟨O, hO, hmatrix⟩ :=
        radialTransportTensorExtension_regionProjMatrix_eq_conj
          (I := I) (S.base.metric t) x₀ basis horth η₀ χ W hsupport hW y hy basisY horthY
      have hpullY := regionProjMatrix_uhlenbeckPullback_eq_moving
        (I := I) (M := M) hT S basisAt iota hiota0 hgram horth0 ht y (η y)
      have hcenter := regionProjMatrix_uhlenbeckPullback_eq_moving
        (I := I) (M := M) hT S basisAt iota hiota0 hgram horth0 ht x₀ η₀
      have hcenterEq : regionProjMatrix (I := I) (S.base.metric t) basis η₀ =
          regionProjMatrix (I := I) (S.base.metric 0) (basisAt x₀) ν' := by
        rw [← hpull]
        simpa [basis] using hcenter.symm
      have hmatrixTotal :
          regionProjMatrix (I := I) (S.base.metric 0) (basisAt y) (ν y) =
            (χ y) ^ 4 •
              (O.transpose *
                regionProjMatrix (I := I) (S.base.metric 0) (basisAt x₀) ν' * O) := by
        calc
          regionProjMatrix (I := I) (S.base.metric 0) (basisAt y) (ν y) =
              regionProjMatrix (I := I) (S.base.metric t) basisY (η y) := by
                simpa [ν, basisY] using hpullY
          _ = (χ y) ^ 4 •
                (O.transpose * regionProjMatrix (I := I) (S.base.metric t) basis η₀ * O) :=
              hmatrix
          _ = (χ y) ^ 4 •
                (O.transpose *
                  regionProjMatrix (I := I) (S.base.metric 0) (basisAt x₀) ν' * O) := by
              rw [hcenterEq]
      rw [regionNormalDirections] at hν' ⊢
      simp only [Set.mem_ofPred_eq] at hν' ⊢
      have hρ : 0 ≤ (χ y) ^ 4 := pow_nonneg (χ.nonneg : 0 ≤ χ y) 4
      have hmain := regionNormalDirections_conj_scale_condition
        (M := regionProjMatrix (I := I) (S.base.metric 0) (basisAt x₀) ν')
        (O := O) (ρ := (χ y) ^ 4) hρ hO hν'
      simpa only [hmatrixTotal] using hmain
  · intro y
    have hisoY := fiberInner_compUhlenbeck_isometry_tensor
      (I := I) (M := M) hT S basisAt iota hiota0 hgram horth0 ht y (η y) (η y)
    have hrad := radialTransportTensorExtension_inner_self_le
      (I := I) (S.base.metric t) x₀ (hdim x₀) basis horth η₀ χ W hsupport hW y
    have hiso0 := fiberInner_compUhlenbeck_isometry_tensor
      (I := I) (M := M) hT S basisAt iota hiota0 hgram horth0 ht x₀ η₀ η₀
    have hinner : inner Real (ν y) (ν y) ≤ inner Real ν' ν' := by
      rw [tensor0S_inner_eq_inner0S (I := I) (S.base.metric 0) y (ν y) (ν y)]
      rw [show inner0S (I := I) (S.base.metric 0) y 4 (ν y) (ν y) =
          inner0S (I := I) (S.base.metric t) y 4 (η y) (η y) by
        simpa [ν, uhlenbeckPullbackTensorAt] using hisoY]
      apply hrad.trans_eq
      calc
        inner0S (I := I) (S.base.metric t) x₀ 4 η₀ η₀ =
            inner0S (I := I) (S.base.metric 0) x₀ 4
              (uhlenbeckPullbackTensorAt (I := I) basisAt iota t x₀ η₀)
              (uhlenbeckPullbackTensorAt (I := I) basisAt iota t x₀ η₀) := by
                simpa [uhlenbeckPullbackTensorAt] using hiso0.symm
        _ = inner0S (I := I) (S.base.metric 0) x₀ 4 ν' ν' := by rw [hpull]
        _ = inner Real ν' ν' :=
          (tensor0S_inner_eq_inner0S (I := I) (S.base.metric 0) x₀ ν' ν').symm
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner
    nlinarith [norm_nonneg (ν y), norm_nonneg ν']
  · have hevent : ∀ᶠ y in nhds x₀,
        fiberRegionSupport hT (I := I) (M := M) S basisAt K t y (ν y) =
          fiberRegionSupport hT (I := I) (M := M) S basisAt K t x₀ ν' := by
      have hdomain : radialTransportSectionDomain (I := I) (S.base.metric t) x₀ ∈ nhds x₀ :=
        (radialTransportSectionDomain_isOpen (I := I) (S.base.metric t) x₀).mem_nhds
          (mem_radialTransportSectionDomain_self (I := I) (S.base.metric t) x₀)
      filter_upwards [χ.eventuallyEq_one, hdomain] with y hχ hy
      simp only [Pi.one_apply] at hχ
      let basisY : Module.Basis (Fin 3) Real (TangentSpace I y) :=
        uhlenbeckMovingBasis hT S basisAt iota hiota0 hgram t ht y
      have horthY : OrthonormalBasisAt (I := I) (S.base.metric t) y basisY :=
        uhlenbeckMovingBasis_orthonormalBasisAt (I := I) (M := M)
          hT S basisAt iota hiota0 hgram y (horth0 y) ht
      obtain ⟨O, hO, hmatrix⟩ :=
        radialTransportTensorExtension_regionProjMatrix_eq_conj
          (I := I) (S.base.metric t) x₀ basis horth η₀ χ W hsupport hW y hy basisY horthY
      have hpullY := regionProjMatrix_uhlenbeckPullback_eq_moving
        (I := I) (M := M) hT S basisAt iota hiota0 hgram horth0 ht y (η y)
      have hcenter := regionProjMatrix_uhlenbeckPullback_eq_moving
        (I := I) (M := M) hT S basisAt iota hiota0 hgram horth0 ht x₀ η₀
      unfold fiberRegionSupport regionSupport
      rw [show regionProjMatrix (I := I) (S.base.metric 0) (basisAt y) (ν y) =
          regionProjMatrix (I := I) (S.base.metric t) basisY (η y) by
        simpa [ν, basisY] using hpullY]
      rw [hmatrix, hχ, one_pow, one_smul]
      rw [show regionProjMatrix (I := I) (S.base.metric t) basis η₀ =
          regionProjMatrix (I := I) (S.base.metric 0) (basisAt x₀) ν' by
        rw [← hpull]
        simpa [basis] using hcenter.symm]
      rw [hamiltonIveyConvexMatrixRegionSupportEuclidean_conj K (max t 0)
        (regionProjMatrix (I := I) (S.base.metric 0) (basisAt x₀) ν') O hO]
    have hset : {y : M |
        fiberRegionSupport hT (I := I) (M := M) S basisAt K t y (ν y) =
          fiberRegionSupport hT (I := I) (M := M) S basisAt K t x₀ ν'} ∈ nhds x₀ :=
      hevent
    obtain ⟨V, hVsub, hVopen, hx₀V⟩ := mem_nhds_iff.mp hset
    exact ⟨V, hVopen, hx₀V, fun y hy ↦ hVsub hy⟩

omit [NeZero (Module.finrank Real E)] [T2Space (TangentBundle I M)] [I.Boundaryless]
    [SigmaCompactSpace M] in
private theorem fiberRegionPropagationOn_of_bundleMaximumPrinciple
    {T : Real} (hT : 0 < T) [I.Boundaryless] [CompactSpace M]
    [NeZero (Module.finrank Real E)] [T2Space (TangentBundle I M)]
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x))
    (iota : MatrixComp M (Fin 3))
    (hiota0 : ∀ x : M, ∀ a k : Fin 3, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x ↦ basisAt x a)) iota t x a b =
        movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x ↦ basisAt x a)) iota 0 x a b)
    {K : Real} (hK : 0 < K)
    (hinit : ∀ x : M,
      uhlenbeckPulledRm04At S basisAt iota 0 x ∈ fiberHamiltonIveyRegion basisAt K 0 x)
    (hsol : by
      letI : ∀ x : M, NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
        fun x ↦ @InnerProductSpace.Core.toNormedAddCommGroup Real
          (Tensor04At (I := I) (M := M) x) inferInstance inferInstance inferInstance
          (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore
      letI : ∀ x : M, InnerProductSpace Real (Tensor04At (I := I) (M := M) x) :=
        fun x ↦ @InnerProductSpace.ofCore Real (Tensor04At (I := I) (M := M) x)
          inferInstance inferInstance inferInstance
          (tensor0SMetricData (I := I) (S.base.metric 0) x 4).toCore.toCore
      letI : ∀ x : M, CompleteSpace (Tensor04At (I := I) (M := M) x) :=
        fun _ ↦ inferInstance
      exact IsBundleHeatReactionOn
        (V := fun x : M ↦ Tensor04At (I := I) (M := M) x)
        (fiberRegionFlat (I := I) (M := M) S basisAt iota)
        (RealTimeInterval.closed 0 T hT.le) (flowG (I := I) S)
        (fun _ => fiberRegionSource hT (I := I) (M := M) S basisAt)
        (uhlenbeckPulledRm04At S basisAt iota)) :
    ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M,
      uhlenbeckPulledRm04At S basisAt iota t x ∈ fiberHamiltonIveyRegion basisAt K t x := by
  apply fiberRegionPropagationOn_of_flatSupport
    (I := I) (M := M) hT S hS hdim basisAt horth0 iota hiota0 hgram hK hinit hsol
  exact fiberRegion_hasFlatSupportSectionsOn
    (I := I) (M := M) hT S hdim basisAt horth0 iota hiota0 hgram K

end TensorTransport


end RadialTransportLinear

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem curvatureOperatorRegionPropagationOn_zero_of_initial_region
    {T : Real} (hT : 0 < T) [I.Boundaryless] [CompactSpace M] [Nonempty M]
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    {K : Real} (hK : 0 < K)
    (hinit : ∀ (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
      OrthonormalBasisAt (I := I) (S.base.metric 0) x basis →
        curvatureOperatorMatrixAt x basis
          ⟨S.base.rm04 0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric 0) x⟩ ∈ hamiltonIveyConvexMatrixRegion K 0) :
    curvatureOperatorRegionPropagationOn (I := I) (M := M) S K 0 T := by
  classical
  let : NeZero (Module.finrank Real E) := ⟨by
    intro hzero
    have hthree := hdim (Classical.choice (inferInstance : Nonempty M))
    have hthree' : Module.finrank Real E = 3 := by
      with_unfolding_all exact hthree
    omega⟩
  let basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x) :=
    fun x ↦ Classical.choose
      (exists_orthonormalBasisAt (I := I) (S.base.metric 0) x (hdim x))
  have horth0 : ∀ x : M,
      OrthonormalBasisAt (I := I) (S.base.metric 0) x (basisAt x) := by
    intro x
    exact Classical.choose_spec
      (exists_orthonormalBasisAt (I := I) (S.base.metric 0) x (hdim x))
  let iota : MatrixComp M (Fin 3) := intrinsicUhlenbeckIota hT S hS basisAt
  have hspec := intrinsicUhlenbeckIota_spec (I := I) (M := M) hT S hS basisAt
  have hiota0 : ∀ x : M, ∀ a k : Fin 3,
      iota 0 x a k = if a = k then 1 else 0 := by
    simpa [iota] using hspec.1
  have hiotaCont : ∀ x : M,
      ContinuousOn (fun t : Real ↦ iota t x) (Set.Icc 0 T) := by
    simpa [iota] using hspec.2.1
  have hiotaODE : BundleIsomorphismODEInFrameOn
      (D := RealTimeInterval.closed 0 T hT.le) iota
      (solutionRicciOneUpInFrame (I := I) S (solutionInverseMetricComponents S basisAt)
        (fun a x ↦ basisAt x a)) := by
    change FrameRicciODEInFrameOn (D := RealTimeInterval.closed 0 T hT.le) iota
      (ricciOneUpCompInFrame (I := I) S (solutionInverseMetricComponents S basisAt)
        (fun a x ↦ basisAt x a))
    change FrameRicciODEInFrameOn (D := RealTimeInterval.closed 0 T hT.le) iota
      (uhlenbeckRupOfSolution (I := I) S (solutionInverseMetricComponents S basisAt)
        (fun a x ↦ basisAt x a))
    simpa only [iota] using hspec.2.2.1
  have hgram : ∀ t : Real, t ∈ Set.Icc 0 T → ∀ x : M, ∀ a b : Fin 3,
      movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x ↦ basisAt x a))
          iota t x a b =
        movingFrameGramInFrame (metricCompInFrame (I := I) S (fun a x ↦ basisAt x a))
          iota 0 x a b := by
    simpa [iota] using hspec.2.2.2
  have hsol := fiber_region_heat_reaction_on (I := I) (M := M) hT S hS hdim
    basisAt horth0 iota hiota0 hgram hiotaCont hiotaODE
  have hinitFiber : ∀ x : M,
      uhlenbeckPulledRm04At S basisAt iota 0 x ∈
        fiberHamiltonIveyRegion basisAt K 0 x := by
    intro x
    rw [uhlenbeckPulledRm04At_zero_eq_rm04 S basisAt iota hiota0 x]
    exact ⟨metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.base.metric 0) x,
      hinit x (basisAt x) (horth0 x)⟩
  have hfiber := fiberRegionPropagationOn_of_bundleMaximumPrinciple
    (I := I) (M := M) hT S hS hdim basisAt horth0 iota hiota0 hgram hK hinitFiber hsol
  have hprop := curvatureOperatorRegionPropagationOn_of_fiberRegion_mem
    (I := I) (M := M) hT S basisAt iota hiota0 hgram horth0 hfiber
  simpa [curvatureOperatorRegionPropagationOn] using hprop

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem curvatureOperatorRegionPropagationOn_of_initial_region_aux
    [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {t0 T K : Real} (hT : 0 < T) (hK : 0 < K)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hreg : Set.Ioo t0 (t0 + T) ⊆ D.regular)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
      OrthonormalBasisAt (I := I) (S.base.metric t0) x basis →
        curvatureOperatorMatrixAt x basis
          ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t0) x⟩ ∈ hamiltonIveyConvexMatrixRegion K 0) :
    curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 T := by
  classical
  cases isEmpty_or_nonempty M with
  | inl hM =>
      let := hM
      intro t ht x
      exact isEmptyElim x
  | inr hM =>
      let := hM
      have hdimT : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3 := by
        intro x
        rw [show Module.finrank Real (TangentSpace I x) = Module.finrank Real E from rfl]
        exact hdim
      let Sshift : SolutionOn (I := I) (M := M) (D.timeShift t0) := S.timeShift t0
      let D0 : RealTimeInterval := RealTimeInterval.closed 0 T hT.le
      let S0 : SolutionOn (I := I) (M := M) D0 := Sshift.timeRestrict D0
      have hSshift : IsSolutionOn (I := I) Sshift := by
        exact isSolutionOn_timeShift (I := I) hS t0
      have hS0 : IsSolutionOn (I := I) S0 := by
        apply isSolutionOn_timeRestrict (I := I) hSshift
        · intro t ht
          change t + t0 ∈ D.carrier
          exact hslab ⟨by linarith [ht.1], by linarith [ht.2]⟩
        · intro t ht
          change t + t0 ∈ D.regular
          exact hreg ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hinit0 : ∀ (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
          OrthonormalBasisAt (I := I) (S0.base.metric 0) x basis →
            curvatureOperatorMatrixAt x basis
              ⟨S0.base.rm04 0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (S0.base.metric 0) x⟩ ∈ hamiltonIveyConvexMatrixRegion K 0 := by
        intro x basis horth
        have horth' : OrthonormalBasisAt (I := I) (S.base.metric t0) x basis := by
          simpa [S0, Sshift, SolutionOn.timeRestrict, SolutionOn.timeShift,
            SolutionFamily.timeShift] using horth
        simpa [S0, Sshift, SolutionOn.timeRestrict, SolutionOn.timeShift,
          SolutionFamily.timeShift, SolutionFamily.rm04] using hinit x basis horth'
      have hprop0 := curvatureOperatorRegionPropagationOn_zero_of_initial_region
        (I := I) (M := M) hT S0 hS0 hdimT hK hinit0
      have hpropShift : curvatureOperatorRegionPropagationOn
          (I := I) (M := M) Sshift K 0 T := by
        unfold curvatureOperatorRegionPropagationOn at hprop0 ⊢
        exact hprop0
      exact curvatureOperatorRegionPropagationOn_timeShift
        (I := I) (M := M) S hpropShift

end DifferentialGeometry.PDE.RicciFlow

end


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

theorem curvatureOperatorRegionPropagationOn_of_initial_region
    [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {t0 T K : Real} (hT : 0 ≤ T) (hK : 0 < K)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hreg : Set.Ioo t0 (t0 + T) ⊆ D.regular)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
      OrthonormalBasisAt (I := I) (S.base.metric t0) x basis →
        curvatureOperatorMatrixAt x basis
          ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t0) x⟩ ∈ hamiltonIveyConvexMatrixRegion K 0) :
    curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 T := by
  rcases hT.eq_or_lt with hTzero | hTpos
  · subst T
    intro t ht x
    have htt : t = t0 := le_antisymm (by simpa only [add_zero] using ht.2) ht.1
    subst t
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (S.base.metric t0) x hdim
    exact ⟨basis, horth, by simpa only [sub_self] using hinit x basis horth⟩
  · let : IsManifold I 1 M :=
      IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    let : IsManifold I 2 M :=
      IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
        (by decide : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    let : IsManifold I 3 M :=
      IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
        (by decide : (3 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    let : SigmaCompactSpace M := CompactSpace.sigmaCompact
    exact curvatureOperatorRegionPropagationOn_of_initial_region_aux
      (I := I) (M := M) S hS hTpos hK hslab hreg hdim hinit

theorem curvatureOperatorRegionPropagationOn_of_initial_lower_bound
    [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {t0 T K : Real} (hT : 0 ≤ T) (hK : 0 < K)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hreg : Set.Ioo t0 (t0 + T) ⊆ D.regular)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M,
      curvatureOperatorLowerBoundAt (I := I) (S.base.metric t0) x
        ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t0) x⟩ K) :
    curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 T := by
  apply curvatureOperatorRegionPropagationOn_of_initial_region S hS hT hK hslab hreg hdim
  intro x basis horth
  exact curvatureOperatorMatrixAt_initial_mem_hamiltonIveyConvexMatrixRegion
    S hK basis horth (hinit x)

theorem hamilton_ivey_pinching
    [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {t0 T K : Real} (hT : 0 ≤ T) (hK : 0 < K)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hreg : Set.Ioo t0 (t0 + T) ⊆ D.regular)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M,
      curvatureOperatorLowerBoundAt (I := I) (S.base.metric t0) x
        ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t0) x⟩ K) :
    (∀ t : Real, t ∈ Set.Icc t0 (t0 + T) → ∀ x : M,
      -6 * K / (1 + 4 * K * (t - t0)) ≤ S.scalar t x) ∧
    (∀ t : Real, t ∈ Set.Icc t0 (t0 + T) → ∀ x : M,
      leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ < 0 →
        S.scalar t x ≥
          2 * (-leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
            ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (S.base.metric t) x⟩) *
            (Real.log ((-leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
              ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (S.base.metric t) x⟩) / K) +
            Real.log (1 + 2 * K * (t - t0)) - 3)) := by
  have hprop := curvatureOperatorRegionPropagationOn_of_initial_lower_bound
    (I := I) (M := M) S hS hT hK hslab hreg hdim hinit
  exact hamilton_ivey_pinching_of_curvatureOperatorRegionPropagationOn
    (I := I) (M := M) S hprop

theorem hamilton_ivey_pinching_k_one
    [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {t0 T : Real} (hT : 0 ≤ T)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hreg : Set.Ioo t0 (t0 + T) ⊆ D.regular)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M,
      curvatureOperatorLowerBoundAt (I := I) (S.base.metric t0) x
        ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t0) x⟩ 1) :
    (∀ t : Real, t ∈ Set.Icc t0 (t0 + T) → ∀ x : M,
      -6 / (1 + 4 * (t - t0)) ≤ S.scalar t x) ∧
    (∀ t : Real, t ∈ Set.Icc t0 (t0 + T) → ∀ x : M,
      leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ < 0 →
        S.scalar t x ≥
          2 * (-leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
            ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (S.base.metric t) x⟩) *
            (Real.log (-leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
              ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (S.base.metric t) x⟩) +
            Real.log (1 + 2 * (t - t0)) - 3)) := by
  have hmain := hamilton_ivey_pinching (I := I) (M := M) S hS hT
    (by norm_num : 0 < (1 : Real)) hslab hreg hdim hinit
  constructor
  · intro t ht x
    have h := hmain.1 t ht x
    norm_num at h ⊢
    simpa [one_mul] using h
  · intro t ht x hneg
    have h := hmain.2 t ht x hneg
    norm_num at h ⊢
    simpa [one_mul] using h

theorem hamilton_ivey_asymptotic_pinching
    [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {t0 T K delta : Real} (hT : 0 ≤ T) (hK : 0 < K) (hdelta : 0 < delta)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hreg : Set.Ioo t0 (t0 + T) ⊆ D.regular)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M,
      curvatureOperatorLowerBoundAt (I := I) (S.base.metric t0) x
        ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t0) x⟩ K) :
    ∀ t : Real, t ∈ Set.Icc t0 (t0 + T) → ∀ x : M,
      pinchHeight3 (leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩) ≤
        delta * S.scalar t x +
          2 * delta * K * Real.exp (2 + (2 * delta)⁻¹) /
            (1 + 2 * K * (t - t0)) := by
  have hprop := curvatureOperatorRegionPropagationOn_of_initial_lower_bound
    (I := I) (M := M) S hS hT hK hslab hreg hdim hinit
  exact hamilton_ivey_asymptotic_pinching_of_curvatureOperatorRegionPropagationOn
    (I := I) (M := M) S hK hdelta hprop

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/MaximumPrinciple.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/PinchingDatum.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open Bundle _root_.DifferentialGeometry.Tensor0SBundle
open Filter Set
open scoped Manifold ContDiff Topology

namespace Perelman

structure AdmissiblePinchingFunction (Phi : Real → Real) : Prop where
  contDiff : ContDiff Real 1 Phi
  pos : ∀ s : Real, 0 < Phi s
  mono : Monotone Phi
  quotientAntitoneOn : AntitoneOn (fun s : Real => Phi s / s) (Set.Ioi 0)
  quotientTendsto : Tendsto (fun s : Real => Phi s / s) atTop (nhds 0)

theorem tendsto_const_div_atTop (c : Real) :
    Tendsto (fun s : Real => c / s) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_id


theorem admissiblePinchingFunction_const {c : Real} (hc : 0 < c) :
    AdmissiblePinchingFunction (fun _ => c) where
  contDiff := contDiff_const
  pos := fun _ => hc
  mono := monotone_const
  quotientAntitoneOn := by
    intro a ha b hb hab
    have ha' : (0 : Real) < a := ha
    have hb' : (0 : Real) < b := hb
    dsimp only
    rw [div_le_div_iff₀ hb' ha']
    nlinarith
  quotientTendsto := tendsto_const_div_atTop c

theorem AdmissiblePinchingFunction.add_const {Phi : Real → Real} {c : Real}
    (hPhi : AdmissiblePinchingFunction Phi) (hc : 0 ≤ c) :
    AdmissiblePinchingFunction (fun s => Phi s + c) where
  contDiff := ContDiff.add hPhi.contDiff contDiff_const
  pos := fun s => by linarith [hPhi.pos s]
  mono := fun a b hab => by
    have := hPhi.mono hab
    dsimp only
    linarith
  quotientAntitoneOn := by
    intro a ha b hb hab
    have ha' : (0 : Real) < a := ha
    have hb' : (0 : Real) < b := hb
    have h1 := hPhi.quotientAntitoneOn ha hb hab
    dsimp only at h1 ⊢
    have h2 : c / b ≤ c / a := by
      rw [div_le_div_iff₀ hb' ha']
      nlinarith
    rw [add_div, add_div]
    linarith
  quotientTendsto := by
    have heq : (fun s : Real => (Phi s + c) / s) = fun s : Real => Phi s / s + c / s := by
      funext s
      rw [add_div]
    rw [heq]
    simpa using hPhi.quotientTendsto.add (tendsto_const_div_atTop c)


def rescalePinchingFunction (Q : Real) (Phi : Real → Real) : Real → Real :=
  fun u => Q⁻¹ * Phi (Q * u)

theorem rescalePinchingFunction_div {Q : Real} (hQ : 0 < Q) (Phi : Real → Real)
    {u : Real} (hu : 0 < u) :
    rescalePinchingFunction Q Phi u / u = Phi (Q * u) / (Q * u) := by
  unfold rescalePinchingFunction
  field_simp

theorem AdmissiblePinchingFunction.rescale {Phi : Real → Real}
    (hPhi : AdmissiblePinchingFunction Phi) {Q : Real} (hQ : 0 < Q) :
    AdmissiblePinchingFunction (rescalePinchingFunction Q Phi) where
  contDiff := by
    unfold rescalePinchingFunction
    exact ContDiff.mul contDiff_const
      (ContDiff.comp hPhi.contDiff (ContDiff.mul contDiff_const contDiff_id))
  pos := fun u => mul_pos (inv_pos.mpr hQ) (hPhi.pos _)
  mono := by
    intro a b hab
    unfold rescalePinchingFunction
    have hle : Phi (Q * a) ≤ Phi (Q * b) := hPhi.mono (by nlinarith)
    have hinv : (0 : Real) ≤ Q⁻¹ := le_of_lt (inv_pos.mpr hQ)
    exact mul_le_mul_of_nonneg_left hle hinv
  quotientAntitoneOn := by
    intro a ha b hb hab
    have ha' : (0 : Real) < a := ha
    have hb' : (0 : Real) < b := hb
    dsimp only
    rw [rescalePinchingFunction_div hQ Phi ha', rescalePinchingFunction_div hQ Phi hb']
    exact hPhi.quotientAntitoneOn (by simpa using mul_pos hQ ha')
      (by simpa using mul_pos hQ hb') (by nlinarith)
  quotientTendsto := by
    have hmul : Tendsto (fun u : Real => Q * u) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hQ tendsto_id
    have hcomp : Tendsto (fun u : Real => Phi (Q * u) / (Q * u)) atTop (nhds 0) :=
      hPhi.quotientTendsto.comp hmul
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : Real)] with u hu
    exact (rescalePinchingFunction_div hQ Phi hu).symm


theorem AdmissiblePinchingFunction.rescale_le {Phi : ℝ → ℝ}
    (hPhi : AdmissiblePinchingFunction Phi) {Q : ℝ} (hQ : 1 ≤ Q) (u : ℝ) :
    rescalePinchingFunction Q Phi u ≤ Phi u := by
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  by_cases hu : 0 < u
  · have huQ : u ≤ Q * u := by nlinarith
    have hquot := hPhi.quotientAntitoneOn hu (mul_pos hQpos hu) huQ
    change Phi (Q * u) / (Q * u) ≤ Phi u / u at hquot
    rw [← rescalePinchingFunction_div hQpos Phi hu] at hquot
    exact (div_le_div_iff_of_pos_right hu).mp hquot
  · have hum : u ≤ 0 := le_of_not_gt hu
    have hQu : Q * u ≤ u := by nlinarith
    have hle : Phi (Q * u) ≤ Phi u := hPhi.mono hQu
    have hInv : Q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ
    calc
      rescalePinchingFunction Q Phi u = Q⁻¹ * Phi (Q * u) := rfl
      _ ≤ Q⁻¹ * Phi u := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hQpos.le)
      _ ≤ Phi u := by nlinarith [hPhi.pos u]


theorem exists_forall_rescalePinchingFunction_le {Phi : Real → Real}
    (hPhi : AdmissiblePinchingFunction Phi) {eps B : Real} (heps : 0 < eps) :
    ∃ Q0 : Real, 0 < Q0 ∧ ∀ Q : Real, Q0 ≤ Q → ∀ u : Real, u ∈ Set.Icc (0 : Real) B →
      rescalePinchingFunction Q Phi u ≤ eps := by
  have hB : (0 : Real) < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hPhi.quotientTendsto (eps / max B 1) (by positivity)
  refine ⟨max 1 (max N 1 / max B 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro Q hQ0 u hu
  have hQ1 : (1 : Real) ≤ Q := le_trans (le_max_left _ _) hQ0
  have hQpos : (0 : Real) < Q := lt_of_lt_of_le zero_lt_one hQ1
  have hQB : N ≤ Q * max B 1 := by
    have h1 : max N 1 / max B 1 ≤ Q := le_trans (le_max_right _ _) hQ0
    have h2 : max N 1 ≤ Q * max B 1 := by
      rw [div_le_iff₀ hB] at h1
      linarith
    exact le_trans (le_max_left N 1) h2
  have hQBpos : (0 : Real) < Q * max B 1 := mul_pos hQpos hB
  have hdist := hN (Q * max B 1) hQB
  rw [Real.dist_eq, sub_zero] at hdist
  have hquot : Phi (Q * max B 1) / (Q * max B 1) < eps / max B 1 :=
    lt_of_abs_lt hdist
  have hle : Phi (Q * u) ≤ Phi (Q * max B 1) := by
    refine hPhi.mono ?_
    have hub : u ≤ max B 1 := le_trans hu.2 (le_max_left B 1)
    nlinarith
  have h1 : Phi (Q * max B 1) < eps / max B 1 * (Q * max B 1) := (div_lt_iff₀ hQBpos).mp hquot
  have h2 : eps / max B 1 * (Q * max B 1) = eps * Q := by
    field_simp
  rw [h2] at h1
  unfold rescalePinchingFunction
  rw [inv_mul_eq_div, div_le_iff₀ hQpos]
  linarith

private noncomputable def pinchingTailSlope (psi : Real → Real) (s : Real) : Real :=
  sSup ((fun v : Real => psi v / v) '' Set.Ici (max s 1))

private theorem exists_quotient_lt_one {psi : Real → Real}
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) :
    ∃ N : Real, 1 ≤ N ∧ ∀ v : Real, N ≤ v → psi v / v < 1 := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  intro v hv
  have h := hN v (le_trans (le_max_left N 1) hv)
  rw [Real.dist_eq, sub_zero] at h
  exact lt_of_abs_lt h

private theorem bddAbove_pinchingQuotient {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) (s : Real) :
    BddAbove ((fun v : Real => psi v / v) '' Set.Ici (max s 1)) := by
  obtain ⟨N, hN1, hN⟩ := exists_quotient_lt_one hlim
  refine ⟨max 1 (psi N), ?_⟩
  rintro y ⟨v, hv, rfl⟩
  have hv1 : (1 : Real) ≤ v := le_trans (le_max_right s 1) hv
  rcases le_total N v with h | h
  · exact le_trans (le_of_lt (hN v h)) (le_max_left _ _)
  · have h1 : psi v / v ≤ psi v := div_le_self (hnonneg v) hv1
    exact le_trans (le_trans h1 (hmono h)) (le_max_right _ _)

private theorem nonempty_pinchingQuotient (psi : Real → Real) (s : Real) :
    ((fun v : Real => psi v / v) '' Set.Ici (max s 1)).Nonempty :=
  ⟨psi (max s 1) / max s 1, Set.mem_image_of_mem _ (le_refl (max s 1))⟩

private theorem quotient_le_pinchingTailSlope {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) {s v : Real}
    (hv : max s 1 ≤ v) :
    psi v / v ≤ pinchingTailSlope psi s :=
  le_csSup (bddAbove_pinchingQuotient hmono hnonneg hlim s) ⟨v, hv, rfl⟩

private theorem pinchingTailSlope_nonneg {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) (s : Real) :
    0 ≤ pinchingTailSlope psi s := by
  have h := quotient_le_pinchingTailSlope hmono hnonneg hlim (s := s) (le_refl (max s 1))
  have h0 : 0 ≤ psi (max s 1) / max s 1 :=
    div_nonneg (hnonneg _) (le_trans zero_le_one (le_max_right s 1))
  linarith

private theorem pinchingTailSlope_antitone {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) :
    Antitone (pinchingTailSlope psi) := by
  intro a b hab
  refine csSup_le_csSup (bddAbove_pinchingQuotient hmono hnonneg hlim a)
    (nonempty_pinchingQuotient psi b) ?_
  exact Set.image_mono (Set.Ici_subset_Ici.mpr (max_le_max hab (le_refl 1)))

private theorem pinchingTailSlope_tendsto {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) :
    Tendsto (pinchingTailSlope psi) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro eps heps
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (eps / 2) (by positivity)
  refine ⟨max N 1, ?_⟩
  intro s hs
  have hub : pinchingTailSlope psi s ≤ eps / 2 := by
    refine csSup_le (nonempty_pinchingQuotient psi s) ?_
    rintro y ⟨v, hv, rfl⟩
    have hNs : N ≤ s := le_trans (le_max_left N 1) hs
    have hsv : s ≤ v := le_trans (le_max_left s 1) hv
    have h := hN v (le_trans hNs hsv)
    rw [Real.dist_eq, sub_zero] at h
    exact le_of_lt (lt_of_abs_lt h)
  have hlb := pinchingTailSlope_nonneg hmono hnonneg hlim s
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hlb]
  linarith

private noncomputable def pinchingEnvelope (psi : Real → Real) (s : Real) : Real :=
  max s 1 * pinchingTailSlope psi s + 1

private theorem one_le_pinchingEnvelope {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) (s : Real) :
    1 ≤ pinchingEnvelope psi s := by
  have h1 : (0 : Real) ≤ max s 1 := le_trans zero_le_one (le_max_right s 1)
  have h2 := pinchingTailSlope_nonneg hmono hnonneg hlim s
  unfold pinchingEnvelope
  nlinarith

private theorem pinchingEnvelope_monotone {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) :
    Monotone (pinchingEnvelope psi) := by
  intro s1 s2 h12
  have ha1 : (1 : Real) ≤ max s1 1 := le_max_right _ _
  have hapos : (0 : Real) < max s1 1 := lt_of_lt_of_le zero_lt_one ha1
  have hb1 : (1 : Real) ≤ max s2 1 := le_max_right _ _
  have hbpos : (0 : Real) < max s2 1 := lt_of_lt_of_le zero_lt_one hb1
  have hab : max s1 1 ≤ max s2 1 := max_le_max h12 (le_refl 1)
  have hT2 := pinchingTailSlope_nonneg hmono hnonneg hlim s2
  have hqb : psi (max s2 1) / max s2 1 ≤ pinchingTailSlope psi s2 :=
    quotient_le_pinchingTailSlope hmono hnonneg hlim (le_refl (max s2 1))
  have hkey : pinchingTailSlope psi s1 ≤
      max s2 1 * pinchingTailSlope psi s2 / max s1 1 := by
    refine csSup_le (nonempty_pinchingQuotient psi s1) ?_
    rintro y ⟨v, hv, rfl⟩
    rw [le_div_iff₀ hapos]
    have hv1 : (1 : Real) ≤ v := le_trans (le_max_right s1 1) hv
    have hvpos : (0 : Real) < v := lt_of_lt_of_le zero_lt_one hv1
    have hq0 : 0 ≤ psi v / v := div_nonneg (hnonneg v) (le_of_lt hvpos)
    have hav : max s1 1 ≤ v := hv
    rcases le_total (max s2 1) v with h | h
    · have hqv : psi v / v ≤ pinchingTailSlope psi s2 :=
        quotient_le_pinchingTailSlope hmono hnonneg hlim h
      nlinarith
    · have hcancel : psi v / v * v = psi v := div_mul_cancel₀ _ (ne_of_gt hvpos)
      have hmono' : psi v ≤ psi (max s2 1) := hmono h
      have hcancel2 : psi (max s2 1) / max s2 1 * max s2 1 = psi (max s2 1) :=
        div_mul_cancel₀ _ (ne_of_gt hbpos)
      nlinarith
  rw [le_div_iff₀ hapos] at hkey
  unfold pinchingEnvelope
  nlinarith

private theorem le_pinchingEnvelope {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) {s : Real} (hs : 0 ≤ s) :
    psi s ≤ pinchingEnvelope psi s := by
  rcases le_total s 1 with h | h
  · have hmax : max s 1 = 1 := max_eq_right h
    have hq : psi 1 / 1 ≤ pinchingTailSlope psi s :=
      quotient_le_pinchingTailSlope hmono hnonneg hlim (by rw [hmax])
    rw [div_one] at hq
    have hps : psi s ≤ psi 1 := hmono h
    unfold pinchingEnvelope
    rw [hmax]
    linarith
  · have hmax : max s 1 = s := max_eq_left h
    have hspos : (0 : Real) < s := lt_of_lt_of_le zero_lt_one h
    have hq : psi s / s ≤ pinchingTailSlope psi s :=
      quotient_le_pinchingTailSlope hmono hnonneg hlim (by rw [hmax])
    have hcancel : psi s / s * s = psi s := div_mul_cancel₀ _ (ne_of_gt hspos)
    unfold pinchingEnvelope
    rw [hmax]
    nlinarith

private theorem pinchingEnvelope_quotient {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) {s1 s2 : Real}
    (hs1 : 0 < s1) (h12 : s1 ≤ s2) :
    pinchingEnvelope psi s2 * s1 ≤ pinchingEnvelope psi s1 * s2 := by
  have hT2 := pinchingTailSlope_nonneg hmono hnonneg hlim s2
  have hTanti := pinchingTailSlope_antitone hmono hnonneg hlim h12
  have hmaxkey : max s2 1 * s1 ≤ max s1 1 * s2 := by
    rcases le_total 1 s1 with h | h
    · rw [max_eq_left h, max_eq_left (le_trans h h12)]
      exact le_of_eq (mul_comm s2 s1)
    · rcases le_total 1 s2 with h2 | h2
      · rw [max_eq_right h, max_eq_left h2]
        nlinarith
      · rw [max_eq_right h, max_eq_right h2]
        nlinarith
  have hs2 : (0 : Real) < s2 := lt_of_lt_of_le hs1 h12
  have ha1 : (1 : Real) ≤ max s1 1 := le_max_right _ _
  have hprod1 : pinchingTailSlope psi s2 * (max s2 1 * s1) ≤
      pinchingTailSlope psi s2 * (max s1 1 * s2) :=
    mul_le_mul_of_nonneg_left hmaxkey hT2
  have hprod2 : pinchingTailSlope psi s2 * (max s1 1 * s2) ≤
      pinchingTailSlope psi s1 * (max s1 1 * s2) := by
    refine mul_le_mul_of_nonneg_right hTanti ?_
    nlinarith
  unfold pinchingEnvelope
  nlinarith

private theorem pinchingEnvelope_quotient_tendsto {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) :
    Tendsto (fun s : Real => pinchingEnvelope psi s / s) atTop (nhds 0) := by
  have h1 : Tendsto (fun s : Real => pinchingTailSlope psi s + 1 / s) atTop (nhds 0) := by
    simpa using (pinchingTailSlope_tendsto hmono hnonneg hlim).add (tendsto_const_div_atTop 1)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : Real)] with s hs
  have hspos : (0 : Real) < s := lt_of_lt_of_le zero_lt_one hs
  unfold pinchingEnvelope
  rw [max_eq_left hs]
  field_simp

private noncomputable def unitAverage (f : Real → Real) (s : Real) : Real :=
  ∫ w in s..(s + 1), f w

private theorem unitAverage_eq_shift (f : Real → Real) (s : Real) :
    unitAverage f s = ∫ w in (0 : Real)..1, f (s + w) := by
  unfold unitAverage
  rw [intervalIntegral.integral_comp_add_left (f := f) s]
  norm_num

private theorem monotone_shift {f : Real → Real} (hf : Monotone f) (s : Real) :
    Monotone (fun w : Real => f (s + w)) := fun a b hab => hf (by linarith)

private theorem intervalIntegrable_shift {f : Real → Real} (hf : Monotone f) (s : Real) :
    IntervalIntegrable (fun w : Real => f (s + w)) MeasureTheory.volume 0 1 :=
  (monotone_shift hf s).intervalIntegrable

private theorem unitAverage_monotone {f : Real → Real} (hf : Monotone f) :
    Monotone (unitAverage f) := by
  intro s1 s2 h12
  rw [unitAverage_eq_shift, unitAverage_eq_shift]
  refine intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_shift hf s1)
    (intervalIntegrable_shift hf s2) ?_
  intro w _
  exact hf (by linarith)

private theorem le_unitAverage {f : Real → Real} (hf : Monotone f) (s : Real) :
    f s ≤ unitAverage f s := by
  rw [unitAverage_eq_shift]
  have h : (∫ _w in (0 : Real)..1, f s) ≤ ∫ w in (0 : Real)..1, f (s + w) := by
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (intervalIntegrable_shift hf s) ?_
    intro w hw
    exact hf (by linarith [hw.1])
  simpa using h

private theorem unitAverage_le {f : Real → Real} (hf : Monotone f) (s : Real) :
    unitAverage f s ≤ f (s + 1) := by
  rw [unitAverage_eq_shift]
  have h : (∫ w in (0 : Real)..1, f (s + w)) ≤ ∫ _w in (0 : Real)..1, f (s + 1) := by
    refine intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_shift hf s)
      intervalIntegrable_const ?_
    intro w hw
    exact hf (by linarith [hw.2])
  simpa using h

private theorem unitAverage_nonneg {f : Real → Real} (hf : ∀ s : Real, 0 ≤ f s) (s : Real) :
    0 ≤ unitAverage f s := by
  unfold unitAverage
  exact intervalIntegral.integral_nonneg (by linarith) (fun u _ => hf u)

private theorem unitAverage_quotient {f : Real → Real} (hf : Monotone f)
    (hf0 : ∀ s : Real, 0 ≤ f s)
    (hq : ∀ s1 s2 : Real, 0 < s1 → s1 ≤ s2 → f s2 * s1 ≤ f s1 * s2)
    {s1 s2 : Real} (hs1 : 0 < s1) (h12 : s1 ≤ s2) :
    unitAverage f s2 * s1 ≤ unitAverage f s1 * s2 := by
  rw [unitAverage_eq_shift, unitAverage_eq_shift, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((intervalIntegrable_shift hf s2).mul_const _)
    ((intervalIntegrable_shift hf s1).mul_const _) ?_
  intro w hw
  have hw0 : (0 : Real) ≤ w := hw.1
  have hbase := hq (s1 + w) (s2 + w) (by linarith) (by linarith)
  have hfnn1 : 0 ≤ f (s1 + w) := hf0 _
  have h1 : f (s2 + w) * (s1 + w) * s1 ≤ f (s1 + w) * (s2 + w) * s1 :=
    mul_le_mul_of_nonneg_right hbase (le_of_lt hs1)
  have h2 : f (s1 + w) * (s1 * w) ≤ f (s1 + w) * (s2 * w) := by
    refine mul_le_mul_of_nonneg_left ?_ hfnn1
    nlinarith
  have hpos : (0 : Real) < s1 + w := by linarith
  nlinarith [h1, h2, hpos]

private theorem unitAverage_quotient_tendsto {f : Real → Real} (hf : Monotone f)
    (hf0 : ∀ s : Real, 0 ≤ f s)
    (hlim : Tendsto (fun s : Real => f s / s) atTop (nhds 0)) :
    Tendsto (fun s : Real => unitAverage f s / s) atTop (nhds 0) := by
  have hshift : Tendsto (fun s : Real => f (s + 1) / (s + 1)) atTop (nhds 0) := by
    have hmap : Tendsto (fun s : Real => s + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_id
    simpa [Function.comp_def] using hlim.comp hmap
  have hratio : Tendsto (fun s : Real => 1 + 1 / s) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop 1)
  have hprod : Tendsto (fun s : Real => f (s + 1) / (s + 1) * (1 + 1 / s)) atTop (nhds 0) := by
    simpa using hshift.mul hratio
  refine squeeze_zero' ?_ ?_ hprod
  · filter_upwards [eventually_gt_atTop (0 : Real)] with s hs
    exact div_nonneg (unitAverage_nonneg hf0 s) (le_of_lt hs)
  · filter_upwards [eventually_gt_atTop (0 : Real)] with s hs
    have hs1 : s + 1 ≠ 0 := by
      have hpos : (0 : Real) < s + 1 := by linarith
      exact ne_of_gt hpos
    have heq : f (s + 1) / (s + 1) * (1 + 1 / s) = f (s + 1) / s := by
      field_simp
    rw [heq, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (unitAverage_le hf s) (le_of_lt (inv_pos.mpr hs))

private theorem unitAverage_eq_sub {f : Real → Real}
    (hf : ∀ a b : Real, IntervalIntegrable f MeasureTheory.volume a b) (s : Real) :
    unitAverage f s = (∫ w in (0 : Real)..(s + 1), f w) - ∫ w in (0 : Real)..s, f w := by
  unfold unitAverage
  rw [eq_sub_iff_add_eq, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hf 0 s) (hf s (s + 1))

private theorem unitAverage_continuous {f : Real → Real} (hf : Monotone f) :
    Continuous (unitAverage f) := by
  have hprim : Continuous (fun x : Real => ∫ w in (0 : Real)..x, f w) :=
    intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) 0
  have heq : unitAverage f =
      fun s : Real => (∫ w in (0 : Real)..(s + 1), f w) - ∫ w in (0 : Real)..s, f w :=
    funext (unitAverage_eq_sub (fun _ _ => hf.intervalIntegrable))
  rw [heq]
  exact (hprim.comp (continuous_id.add continuous_const)).sub hprim

private theorem unitAverage_hasDerivAt {f : Real → Real} (hf : Continuous f) (s : Real) :
    HasDerivAt (unitAverage f) (f (s + 1) - f s) s := by
  have h1 : HasDerivAt (fun x : Real => ∫ w in (0 : Real)..x, f w) (f (s + 1)) (s + 1) :=
    (hf.integral_hasStrictDerivAt 0 (s + 1)).hasDerivAt
  have h3 : HasDerivAt (fun x : Real => ∫ w in (0 : Real)..(x + 1), f w) (f (s + 1)) s :=
    HasDerivAt.comp_add_const s 1 h1
  have h4 : HasDerivAt (fun x : Real => ∫ w in (0 : Real)..x, f w) (f s) s :=
    (hf.integral_hasStrictDerivAt 0 s).hasDerivAt
  have heq : unitAverage f =
      fun x : Real => (∫ w in (0 : Real)..(x + 1), f w) - ∫ w in (0 : Real)..x, f w :=
    funext (unitAverage_eq_sub (fun a b => hf.intervalIntegrable a b))
  rw [heq]
  exact h3.sub h4

private theorem unitAverage_contDiff {f : Real → Real} (hf : Continuous f) :
    ContDiff Real 1 (unitAverage f) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (unitAverage_hasDerivAt hf s).differentiableAt, ?_⟩
  have hderiv : deriv (unitAverage f) = fun s : Real => f (s + 1) - f s :=
    funext fun s => (unitAverage_hasDerivAt hf s).deriv
  rw [hderiv]
  exact (hf.comp (continuous_id.add continuous_const)).sub hf

private theorem exists_admissiblePinchingFunction_ge_of_monotone {psi : Real → Real}
    (hmono : Monotone psi) (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) :
    ∃ Phi : Real → Real, AdmissiblePinchingFunction Phi ∧ ∀ s : Real, 0 ≤ s → psi s ≤ Phi s := by
  have henvMono := pinchingEnvelope_monotone hmono hnonneg hlim
  have henvOne := one_le_pinchingEnvelope hmono hnonneg hlim
  have henvNonneg : ∀ s : Real, 0 ≤ pinchingEnvelope psi s := fun s => by linarith [henvOne s]
  have haMono := unitAverage_monotone henvMono
  have haNonneg : ∀ s : Real, 0 ≤ unitAverage (pinchingEnvelope psi) s :=
    fun s => unitAverage_nonneg henvNonneg s
  have haCont := unitAverage_continuous henvMono
  have haQuot : ∀ s1 s2 : Real, 0 < s1 → s1 ≤ s2 →
      unitAverage (pinchingEnvelope psi) s2 * s1 ≤
        unitAverage (pinchingEnvelope psi) s1 * s2 := by
    intro s1 s2 hs1 h12
    exact unitAverage_quotient henvMono henvNonneg
      (fun a b ha hab => pinchingEnvelope_quotient hmono hnonneg hlim ha hab) hs1 h12
  refine ⟨unitAverage (unitAverage (pinchingEnvelope psi)), ⟨unitAverage_contDiff haCont, ?_, ?_,
    ?_, ?_⟩, ?_⟩
  · intro s
    have h1 : pinchingEnvelope psi s ≤ unitAverage (pinchingEnvelope psi) s :=
      le_unitAverage henvMono s
    have h2 : unitAverage (pinchingEnvelope psi) s ≤
        unitAverage (unitAverage (pinchingEnvelope psi)) s := le_unitAverage haMono s
    have h3 := henvOne s
    linarith
  · exact unitAverage_monotone haMono
  · intro a ha b hb hab
    have ha' : (0 : Real) < a := ha
    have hb' : (0 : Real) < b := hb
    dsimp only
    rw [div_le_div_iff₀ hb' ha']
    exact unitAverage_quotient haMono haNonneg haQuot ha' hab
  · exact unitAverage_quotient_tendsto haMono haNonneg
      (unitAverage_quotient_tendsto henvMono henvNonneg
        (pinchingEnvelope_quotient_tendsto hmono hnonneg hlim))
  · intro s hs
    have h0 := le_pinchingEnvelope hmono hnonneg hlim hs
    have h1 : pinchingEnvelope psi s ≤ unitAverage (pinchingEnvelope psi) s :=
      le_unitAverage henvMono s
    have h2 : unitAverage (pinchingEnvelope psi) s ≤
        unitAverage (unitAverage (pinchingEnvelope psi)) s := le_unitAverage haMono s
    linarith

theorem exists_admissiblePinchingFunction_ge {psi : Real → Real}
    (hmono : MonotoneOn psi (Set.Ici 0)) (hnonneg : ∀ s : Real, 0 ≤ s → 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) :
    ∃ Phi : Real → Real, AdmissiblePinchingFunction Phi ∧ ∀ s : Real, 0 ≤ s → psi s ≤ Phi s := by
  have hchiMono : Monotone (fun s : Real => psi (max s 0)) := by
    intro a b hab
    exact hmono (le_max_right a 0) (le_max_right b 0) (max_le_max hab (le_refl 0))
  have hchiNonneg : ∀ s : Real, 0 ≤ psi (max s 0) := fun s => hnonneg _ (le_max_right s 0)
  have hchiLim : Tendsto (fun s : Real => psi (max s 0) / s) atTop (nhds 0) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : Real)] with s hs
    rw [max_eq_left hs]
  obtain ⟨Phi, hPhi, hge⟩ :=
    exists_admissiblePinchingFunction_ge_of_monotone hchiMono hchiNonneg hchiLim
  refine ⟨Phi, hPhi, ?_⟩
  intro s hs
  have h := hge s hs
  rwa [max_eq_left hs] at h

theorem eventually_neg_le_div_of_admissiblePinchingFunction {Phi : Real → Real}
    (hPhi : AdmissiblePinchingFunction Phi) {lam scal Q : Nat → Real} {C : Real}
    (hQpos : ∀ᶠ i in atTop, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinch : ∀ᶠ i in atTop, -Phi (scal i) ≤ lam i)
    (hbound : ∀ᶠ i in atTop, scal i ≤ C * Q i) {eps : Real} (heps : 0 < eps) :
    ∀ᶠ i in atTop, -eps ≤ lam i / Q i := by
  have hC : (0 : Real) < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hPhi.quotientTendsto (eps / (2 * max C 1))
    (by positivity)
  have hbig : ∀ᶠ i in atTop, max N 1 * (Phi (max N 1) / eps) ≤ Q i :=
    Filter.tendsto_atTop.mp hQ (max N 1 * (Phi (max N 1) / eps))
  have hbig' : ∀ᶠ i in atTop, Phi (max N 1) / eps ≤ Q i := by
    filter_upwards [hbig] with i hi
    have h1 : (1 : Real) ≤ max N 1 := le_max_right N 1
    have h2 : 0 ≤ Phi (max N 1) / eps := le_of_lt (div_pos (hPhi.pos _) heps)
    nlinarith
  filter_upwards [hQpos, hpinch, hbound, hbig'] with i hQi hpi hbi hbgi
  have hkey : Phi (scal i) ≤ eps * Q i := by
    rcases le_total (scal i) (max N 1) with hcase | hcase
    · have h1 : Phi (scal i) ≤ Phi (max N 1) := hPhi.mono hcase
      have h2 : Phi (max N 1) ≤ eps * Q i := by
        rw [div_le_iff₀ heps] at hbgi
        linarith
      linarith
    · have hNpos : (0 : Real) < max N 1 := lt_of_lt_of_le zero_lt_one (le_max_right N 1)
      have hspos : (0 : Real) < scal i := lt_of_lt_of_le hNpos hcase
      have hdist := hN (scal i) (le_trans (le_max_left N 1) hcase)
      rw [Real.dist_eq, sub_zero] at hdist
      have hquot : Phi (scal i) / scal i < eps / (2 * max C 1) := lt_of_abs_lt hdist
      rw [div_lt_iff₀ hspos] at hquot
      have hsC : scal i ≤ max C 1 * Q i := by
        have h1 : C * Q i ≤ max C 1 * Q i :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) (le_of_lt hQi)
        linarith
      have hmul : eps / (2 * max C 1) * scal i ≤ eps / (2 * max C 1) * (max C 1 * Q i) :=
        mul_le_mul_of_nonneg_left hsC (le_of_lt (by positivity))
      have hsimp : eps / (2 * max C 1) * (max C 1 * Q i) = eps * Q i / 2 := by
        field_simp
      have hQinn : 0 ≤ eps * Q i := le_of_lt (mul_pos heps hQi)
      rw [hsimp] at hmul
      linarith
  have hlow : -(eps * Q i) ≤ lam i := by linarith
  rw [le_div_iff₀ hQi]
  linarith

theorem nonneg_of_tendsto_div_of_admissiblePinchingFunction {Phi : Real → Real}
    (hPhi : AdmissiblePinchingFunction Phi) {lam scal Q : Nat → Real} {C L : Real}
    (hQpos : ∀ᶠ i in atTop, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinch : ∀ᶠ i in atTop, -Phi (scal i) ≤ lam i)
    (hbound : ∀ᶠ i in atTop, scal i ≤ C * Q i)
    (hlam : Tendsto (fun i => lam i / Q i) atTop (nhds L)) :
    0 ≤ L := by
  by_contra hcon
  have hneg : L < 0 := not_le.mp hcon
  have heps : (0 : Real) < -L / 2 := by linarith
  have hev := eventually_neg_le_div_of_admissiblePinchingFunction hPhi hQpos hQ hpinch hbound heps
  have hle : -(-L / 2) ≤ L := ge_of_tendsto hlam hev
  linarith

def RescaledCurvatureTendsto (lam scal Q : Nat → Real) (lamLimit scalLimit : Real) : Prop :=
  Tendsto (fun i => lam i / Q i) atTop (nhds lamLimit) ∧
    Tendsto (fun i => scal i / Q i) atTop (nhds scalLimit)

theorem nonneg_of_rescaledCurvatureTendsto {Phi : Real → Real}
    (hPhi : AdmissiblePinchingFunction Phi) {lam scal Q : Nat → Real} {lamLimit scalLimit : Real}
    (hQpos : ∀ᶠ i in atTop, 0 < Q i) (hQ : Tendsto Q atTop atTop)
    (hpinch : ∀ᶠ i in atTop, -Phi (scal i) ≤ lam i)
    (hconv : RescaledCurvatureTendsto lam scal Q lamLimit scalLimit) :
    0 ≤ lamLimit := by
  have hscal : ∀ᶠ i in atTop, scal i / Q i ≤ scalLimit + 1 := by
    have hlt : ∀ᶠ i in atTop, scal i / Q i < scalLimit + 1 :=
      hconv.2.eventually_lt_const (by linarith)
    filter_upwards [hlt] with i hi
    exact le_of_lt hi
  have hbound : ∀ᶠ i in atTop, scal i ≤ (scalLimit + 1) * Q i := by
    filter_upwards [hQpos, hscal] with i hQi hi
    rw [div_le_iff₀ hQi] at hi
    linarith
  exact nonneg_of_tendsto_div_of_admissiblePinchingFunction hPhi hQpos hQ hpinch hbound hconv.1

end Perelman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

namespace Perelman

omit [FiniteDimensional Real E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem algebraicCurvatureOperatorQuadraticEval_of_coe_smul
    {x : M} {n : Nat} (Q : Real)
    (A B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (hB : (B : Tensor04At (I := I) (M := M) x) = Q • (A : Tensor04At (I := I) (M := M) x))
    (c : Fin n → Real) (v w : Fin n → TangentSpace I x) :
    algebraicCurvatureOperatorQuadraticEval (I := I) (M := M) B c v w =
      Q * algebraicCurvatureOperatorQuadraticEval (I := I) (M := M) A c v w := by
  unfold algebraicCurvatureOperatorQuadraticEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hval : tensor04StandardAt (I := I) (M := M) (B : Tensor04At (I := I) (M := M) x)
      (v i) (w i) (w j) (v j) =
      Q * tensor04StandardAt (I := I) (M := M) (A : Tensor04At (I := I) (M := M) x)
        (v i) (w i) (w j) (v j) := by
    unfold tensor04StandardAt
    rw [hB]
    simp
  rw [hval]
  ring

omit [FiniteDimensional Real E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem algebraicCurvatureIdentityQuadraticEval_scaleMetric
    {x : M} {n : Nat} {Q : Real} (hQ : 0 < Q) (g : SmoothRiemannianMetric I M)
    (c : Fin n → Real) (v w : Fin n → TangentSpace I x) :
    algebraicCurvatureIdentityQuadraticEval (I := I) (M := M)
        (scaleMetric (I := I) Q hQ g) c v w =
      Q ^ 2 * algebraicCurvatureIdentityQuadraticEval (I := I) (M := M) g c v w := by
  unfold algebraicCurvatureIdentityQuadraticEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [scaleMetric_inner]
  ring

omit [FiniteDimensional Real E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem curvatureOperatorLowerBoundAt_scaleMetric_smul_iff
    {Q : Real} (hQ : 0 < Q) (g g' : SmoothRiemannianMetric I M) (x : M)
    (A B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) (K : Real)
    (hg : g' = scaleMetric (I := I) Q hQ g)
    (hB : (B : Tensor04At (I := I) (M := M) x) = Q • (A : Tensor04At (I := I) (M := M) x)) :
    curvatureOperatorLowerBoundAt (I := I) g' x B (Q⁻¹ * K) ↔
      curvatureOperatorLowerBoundAt (I := I) g x A K := by
  subst hg
  have hkey : ∀ (n : Nat) (c : Fin n → Real) (v w : Fin n → TangentSpace I x),
      algebraicCurvatureOperatorQuadraticEval (I := I) (M := M) B c v w +
          Q⁻¹ * K * algebraicCurvatureIdentityQuadraticEval (I := I) (M := M)
            (scaleMetric (I := I) Q hQ g) c v w =
        Q * (algebraicCurvatureOperatorQuadraticEval (I := I) (M := M) A c v w +
          K * algebraicCurvatureIdentityQuadraticEval (I := I) (M := M) g c v w) := by
    intro n c v w
    rw [algebraicCurvatureOperatorQuadraticEval_of_coe_smul Q A B hB,
      algebraicCurvatureIdentityQuadraticEval_scaleMetric hQ g]
    field_simp
  constructor
  · intro h n c v w
    have hn := h n c v w
    rw [hkey n c v w] at hn
    nlinarith [hn, hQ]
  · intro h n c v w
    have hn := h n c v w
    rw [hkey n c v w]
    exact mul_nonneg (le_of_lt hQ) hn

def PhiAlmostNonnegative {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (W : Set Real) (Phi : Real → Real) : Prop :=
  ∀ t ∈ W, ∀ x : M,
    curvatureOperatorLowerBoundAt (I := I) (S.base.metric t) x
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩ (Phi (S.scalar t x))

omit [SigmaCompactSpace M] in
theorem phiAlmostNonnegative_iff_neg_le_leastCurvatureOperatorEigenvalueAt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (W : Set Real)
    (Phi : Real → Real) (hdim : Module.finrank Real E = 3) :
    PhiAlmostNonnegative (I := I) (M := M) S W Phi ↔
      ∀ t ∈ W, ∀ x : M,
        -Phi (S.scalar t x) ≤ leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
          ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ := by
  have hdimT : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3 := by
    intro x
    calc Module.finrank Real (TangentSpace I x) = Module.finrank Real E := rfl
      _ = 3 := hdim
  constructor
  · intro h t ht x
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) (S.base.metric t) x (hdimT x)
    have hiff := curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le (I := I)
      (S.base.metric t) basis horth
      (A := ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩) (K := Phi (S.scalar t x))
    have hle := hiff.mp (h t ht x)
    rw [leastCurvatureOperatorEigenvalueAt_eq_sectionalMin (I := I) (S.base.metric t) x
      basis horth]
    linarith
  · intro h t ht x
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I) (S.base.metric t) x (hdimT x)
    have hle := h t ht x
    rw [leastCurvatureOperatorEigenvalueAt_eq_sectionalMin (I := I) (S.base.metric t) x
      basis horth] at hle
    refine (curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le (I := I)
      (S.base.metric t) basis horth
      (A := ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩) (K := Phi (S.scalar t x))).mpr ?_
    linarith

omit [SigmaCompactSpace M] in
theorem neg_le_orderedSectionalCurvaturesAt_of_phiAlmostNonnegative
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D} {W : Set Real}
    {Phi : Real → Real} (h : PhiAlmostNonnegative (I := I) (M := M) S W Phi)
    {t : Real} (ht : t ∈ W) {x : M} (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) (S.base.metric t) x basis) (i : Fin 3) :
    -Phi (S.scalar t x) ≤ orderedSectionalCurvaturesAt (I := I) x basis
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩ i := by
  have hmin := (curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le (I := I)
    (S.base.metric t) basis horth
    (A := ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t) x⟩) (K := Phi (S.scalar t x))).mp (h t ht x)
  have hi : i ≤ (2 : Fin 3) := by
    fin_cases i <;> decide
  have hle := orderedSectionalCurvaturesAt_antitone (I := I) x basis
    ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t) x⟩ hi
  linarith

noncomputable def hamiltonIveyPinchingBound (K s : Real) : Real :=
  sInf {y : Real | ∃ d : Real, 0 < d ∧ y = d * max s 0 + 2 * d * K * Real.exp (2 + (2 * d)⁻¹)}

private theorem bddBelow_hamiltonIveyPinchingSet {K : Real} (hK : 0 ≤ K) (s : Real) :
    BddBelow {y : Real |
      ∃ d : Real, 0 < d ∧ y = d * max s 0 + 2 * d * K * Real.exp (2 + (2 * d)⁻¹)} := by
  refine ⟨0, ?_⟩
  rintro y ⟨d, hd, rfl⟩
  have h1 : 0 ≤ d * max s 0 := mul_nonneg (le_of_lt hd) (le_max_right s 0)
  have h2 : 0 ≤ 2 * d * K * Real.exp (2 + (2 * d)⁻¹) :=
    mul_nonneg (mul_nonneg (by linarith) hK) (le_of_lt (Real.exp_pos _))
  linarith

private theorem nonempty_hamiltonIveyPinchingSet (K s : Real) :
    {y : Real |
      ∃ d : Real, 0 < d ∧ y = d * max s 0 + 2 * d * K * Real.exp (2 + (2 * d)⁻¹)}.Nonempty :=
  ⟨1 * max s 0 + 2 * 1 * K * Real.exp (2 + (2 * 1)⁻¹), 1, one_pos, rfl⟩

theorem hamiltonIveyPinchingBound_nonneg {K : Real} (hK : 0 ≤ K) (s : Real) :
    0 ≤ hamiltonIveyPinchingBound K s := by
  refine le_csInf (nonempty_hamiltonIveyPinchingSet K s) ?_
  rintro y ⟨d, hd, rfl⟩
  have h1 : 0 ≤ d * max s 0 := mul_nonneg (le_of_lt hd) (le_max_right s 0)
  have h2 : 0 ≤ 2 * d * K * Real.exp (2 + (2 * d)⁻¹) :=
    mul_nonneg (mul_nonneg (by linarith) hK) (le_of_lt (Real.exp_pos _))
  linarith

theorem hamiltonIveyPinchingBound_monotone {K : Real} (hK : 0 ≤ K) :
    Monotone (hamiltonIveyPinchingBound K) := by
  intro s1 s2 h12
  refine le_csInf (nonempty_hamiltonIveyPinchingSet K s2) ?_
  rintro y ⟨d, hd, rfl⟩
  have hle : hamiltonIveyPinchingBound K s1 ≤
      d * max s1 0 + 2 * d * K * Real.exp (2 + (2 * d)⁻¹) :=
    csInf_le (bddBelow_hamiltonIveyPinchingSet hK s1) ⟨d, hd, rfl⟩
  have hmax : max s1 0 ≤ max s2 0 := max_le_max h12 (le_refl 0)
  nlinarith [hle, hmax, hd]

theorem hamiltonIveyPinchingBound_le_affine {K : Real} (hK : 0 ≤ K) {d : Real} (hd : 0 < d)
    {s : Real} (hs : 0 ≤ s) :
    hamiltonIveyPinchingBound K s ≤ d * s + 2 * d * K * Real.exp (2 + (2 * d)⁻¹) := by
  have h : hamiltonIveyPinchingBound K s ≤
      d * max s 0 + 2 * d * K * Real.exp (2 + (2 * d)⁻¹) :=
    csInf_le (bddBelow_hamiltonIveyPinchingSet hK s) ⟨d, hd, rfl⟩
  rwa [max_eq_left hs] at h

theorem hamiltonIveyPinchingBound_le_of_nonpos {K : Real} (hK : 0 ≤ K) {s : Real} (hs : s ≤ 0) :
    hamiltonIveyPinchingBound K s ≤ K * Real.exp 3 := by
  have h : hamiltonIveyPinchingBound K s ≤
      1 / 2 * max s 0 + 2 * (1 / 2) * K * Real.exp (2 + (2 * (1 / 2 : Real))⁻¹) :=
    csInf_le (bddBelow_hamiltonIveyPinchingSet hK s) ⟨1 / 2, by norm_num, rfl⟩
  have heq : 2 * (1 / 2 : Real) * K * Real.exp (2 + (2 * (1 / 2 : Real))⁻¹) = K * Real.exp 3 := by
    norm_num
  rw [max_eq_right hs, heq] at h
  linarith

theorem hamiltonIveyPinchingBound_quotient_tendsto {K : Real} (hK : 0 ≤ K) :
    Tendsto (fun s : Real => hamiltonIveyPinchingBound K s / s) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro eps heps
  have hd : (0 : Real) < eps / 4 := by linarith
  obtain ⟨C, hC, hCle⟩ : ∃ C : Real, 0 ≤ C ∧ ∀ s : Real, 0 ≤ s →
      hamiltonIveyPinchingBound K s ≤ eps / 4 * s + C :=
    ⟨2 * (eps / 4) * K * Real.exp (2 + (2 * (eps / 4))⁻¹),
      mul_nonneg (mul_nonneg (by linarith) hK) (le_of_lt (Real.exp_pos _)),
      fun s hs => hamiltonIveyPinchingBound_le_affine hK hd hs⟩
  refine ⟨max 1 (4 * C / eps), ?_⟩
  intro s hs
  have hs1 : (1 : Real) ≤ s := le_trans (le_max_left _ _) hs
  have hspos : (0 : Real) < s := lt_of_lt_of_le zero_lt_one hs1
  have hsC : 4 * C / eps ≤ s := le_trans (le_max_right _ _) hs
  rw [div_le_iff₀ heps] at hsC
  have hCs : C / s ≤ eps / 4 := by
    rw [div_le_div_iff₀ hspos (by norm_num : (0 : Real) < 4)]
    linarith
  have hnn := hamiltonIveyPinchingBound_nonneg hK s
  have hdiv : hamiltonIveyPinchingBound K s / s ≤ eps / 4 + C / s := by
    rw [div_le_iff₀ hspos]
    have hexp : (eps / 4 + C / s) * s = eps / 4 * s + C := by
      field_simp
    rw [hexp]
    exact hCle s (le_of_lt hspos)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnn (le_of_lt hspos))]
  linarith

private theorem half_neg_le_hamiltonIveyPinchingBound_of_fixedHamiltonIveyRegion
    {a₀ a R ν : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (h : (R, ν) ∈ fixedHamiltonIveyRegion a) :
    -ν / 2 ≤ hamiltonIveyPinchingBound ((2 * a₀)⁻¹) R := by
  by_cases hν : 0 ≤ ν
  · exact (by linarith : -ν / 2 ≤ 0).trans
      (hamiltonIveyPinchingBound_nonneg (by positivity) R)
  have hX : 0 < -ν := by linarith
  have hbar : fixedHamiltonIveyBarrier a (-ν) ≤ R := h.resolve_left hν
  have hbar₀ : fixedHamiltonIveyBarrier a₀ (-ν) ≤ R := by
    apply le_trans ?_ hbar
    unfold fixedHamiltonIveyBarrier
    apply mul_le_mul_of_nonneg_left _ hX.le
    exact sub_le_sub_right (Real.log_le_log (mul_pos ha₀ hX)
      (mul_le_mul_of_nonneg_right ha hX.le)) 3
  unfold hamiltonIveyPinchingBound
  refine le_csInf ⟨1 * max R 0 + 2 * 1 * (2 * a₀)⁻¹ * Real.exp (2 + (2 * 1 : ℝ)⁻¹),
    1, one_pos, rfl⟩ ?_
  rintro y ⟨d, hd, rfl⟩
  have hK : 0 < (2 * a₀)⁻¹ := by positivity
  have hbarhalf : hamiltonIveyBarrier ((2 * a₀)⁻¹) 0 (-ν / 2) ≤ R / 2 := by
    have heq := two_mul_hamiltonIveyBarrier_eq_fixedHamiltonIveyBarrier
      (K := (2 * a₀)⁻¹) (t := 0) hK le_rfl hX
    have hparam : (2 * (2 * a₀)⁻¹)⁻¹ + 0 = a₀ := by field_simp; ring
    rw [hparam] at heq
    linarith
  have hlin := pinchHeight_le_linear_sectionalSum_of_barrier hK hd le_rfl
    (by positivity : 0 ≤ -ν / 2) hbarhalf
  have hmax : d * R ≤ d * max R 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hd.le
  simp only [mul_zero, add_zero, div_one] at hlin
  nlinarith

theorem exists_admissiblePinchingFunction_neg_le_of_fixedHamiltonIveyRegion
    {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi ∧
      ∀ a : ℝ, a₀ ≤ a → ∀ R ν : ℝ,
        (R, ν) ∈ fixedHamiltonIveyRegion a → -ν ≤ Phi R := by
  let K := (2 * a₀)⁻¹
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨Phi₀, hPhi₀, hge⟩ := exists_admissiblePinchingFunction_ge
    (psi := fun R => 2 * hamiltonIveyPinchingBound K R)
    (fun x _ y _ hxy => mul_le_mul_of_nonneg_left
      (hamiltonIveyPinchingBound_monotone hK.le hxy) (by norm_num))
    (fun R _ => mul_nonneg (by norm_num) (hamiltonIveyPinchingBound_nonneg hK.le R))
    (by
      have hlim := (hamiltonIveyPinchingBound_quotient_tendsto hK.le).const_mul 2
      simpa only [mul_zero, mul_div_assoc] using hlim)
  let C := 2 * K * Real.exp 3
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨fun R => Phi₀ R + C, hPhi₀.add_const hC, ?_⟩
  intro a ha R ν h
  have hb := half_neg_le_hamiltonIveyPinchingBound_of_fixedHamiltonIveyRegion ha₀ ha h
  change -ν / 2 ≤ hamiltonIveyPinchingBound K R at hb
  by_cases hR : 0 ≤ R
  · have hm := hge R hR
    dsimp only
    linarith
  · have hm := hamiltonIveyPinchingBound_le_of_nonpos hK.le (le_of_not_ge hR)
    have hp := hPhi₀.pos R
    dsimp [C]
    nlinarith


omit [SigmaCompactSpace M] in
private theorem neg_leastCurvatureOperatorEigenvalueAt_le_hamiltonIveyPinchingBound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t0 T K : Real} (hK : 0 < K)
    (hprop : curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 T)
    {t : Real} (ht : t ∈ Set.Icc t0 (t0 + T)) (x : M) :
    -leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
        ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t) x⟩ ≤
      hamiltonIveyPinchingBound K (S.scalar t x) := by
  refine le_csInf (nonempty_hamiltonIveyPinchingSet K (S.scalar t x)) ?_
  rintro y ⟨d, hd, rfl⟩
  have hmain := hamilton_ivey_asymptotic_pinching_of_curvatureOperatorRegionPropagationOn
    (I := I) (M := M) S hK hd hprop t ht x
  have hpinch : -leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩ ≤
      pinchHeight3 (leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
        ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (S.base.metric t) x⟩) := le_max_left _ _
  have hden : (1 : Real) ≤ 1 + 2 * K * (t - t0) := by
    have h := ht.1
    nlinarith
  have hnum : 0 ≤ 2 * d * K * Real.exp (2 + (2 * d)⁻¹) :=
    mul_nonneg (mul_nonneg (by linarith) (le_of_lt hK)) (le_of_lt (Real.exp_pos _))
  have hfrac : 2 * d * K * Real.exp (2 + (2 * d)⁻¹) / (1 + 2 * K * (t - t0)) ≤
      2 * d * K * Real.exp (2 + (2 * d)⁻¹) := div_le_self hnum hden
  have hmax : d * S.scalar t x ≤ d * max (S.scalar t x) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hd)
  linarith

omit [SigmaCompactSpace M] in
theorem exists_admissiblePinchingFunction_phiAlmostNonnegative_of_curvatureOperatorRegionPropagationOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t0 T K : Real} (hK : 0 < K)
    (hprop : curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 T) :
    ∃ Phi : Real → Real, AdmissiblePinchingFunction Phi ∧
      PhiAlmostNonnegative (I := I) (M := M) S (Set.Icc t0 (t0 + T)) Phi := by
  obtain ⟨Phi0, hPhi0, hge⟩ := exists_admissiblePinchingFunction_ge
    (psi := hamiltonIveyPinchingBound K)
    (MonotoneOn.mono (Monotone.monotoneOn (hamiltonIveyPinchingBound_monotone (le_of_lt hK))
      Set.univ) (Set.subset_univ _))
    (fun s _ => hamiltonIveyPinchingBound_nonneg (le_of_lt hK) s)
    (hamiltonIveyPinchingBound_quotient_tendsto (le_of_lt hK))
  have hKexp : (0 : Real) < K * Real.exp 3 := mul_pos hK (Real.exp_pos 3)
  refine ⟨fun s => Phi0 s + K * Real.exp 3, hPhi0.add_const (le_of_lt hKexp), ?_⟩
  intro t ht x
  obtain ⟨basis, horth, _⟩ := hprop t ht x
  have hbound := neg_leastCurvatureOperatorEigenvalueAt_le_hamiltonIveyPinchingBound
    (I := I) (M := M) S hK hprop ht x
  have hkey : -leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
      ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩ ≤ Phi0 (S.scalar t x) + K * Real.exp 3 := by
    rcases le_total 0 (S.scalar t x) with hR | hR
    · have h1 := hge (S.scalar t x) hR
      linarith
    · have h1 := hamiltonIveyPinchingBound_le_of_nonpos (le_of_lt hK) hR
      have h2 := hPhi0.pos (S.scalar t x)
      linarith
  have heq := leastCurvatureOperatorEigenvalueAt_eq_sectionalMin (I := I) (S.base.metric t) x
    basis horth
    ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t) x⟩
  dsimp only
  rw [curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le (I := I) (S.base.metric t)
    basis horth
    (A := ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t) x⟩)
    (K := Phi0 (S.scalar t x) + K * Real.exp 3), ← heq]
  exact hkey

omit [SigmaCompactSpace M] in
theorem exists_admissiblePinchingFunction_phiAlmostNonnegative_of_curvatureOperatorLowerBoundAt
    [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {t0 T K : Real} (hT : 0 ≤ T) (hK : 0 < K)
    (hslab : Set.Icc t0 (t0 + T) ⊆ D.carrier)
    (hreg : Set.Ioo t0 (t0 + T) ⊆ D.regular)
    (hdim : Module.finrank Real E = 3)
    (hinit : ∀ x : M, curvatureOperatorLowerBoundAt (I := I) (S.base.metric t0) x
      ⟨S.base.rm04 t0 x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t0) x⟩ K) :
    ∃ Phi : Real → Real, AdmissiblePinchingFunction Phi ∧
      PhiAlmostNonnegative (I := I) (M := M) S (Set.Icc t0 (t0 + T)) Phi :=
  exists_admissiblePinchingFunction_phiAlmostNonnegative_of_curvatureOperatorRegionPropagationOn
    (I := I) (M := M) S hK
    (curvatureOperatorRegionPropagationOn_of_initial_lower_bound (I := I) (M := M) S hS hT hK
      hslab hreg hdim hinit)

theorem exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {a b : ℝ} (hab : a < b)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen a b hab))
    (hS : IsSolutionOn S) (hdim : Module.finrank ℝ E = 3) :
    ∃ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi ∧
      PhiAlmostNonnegative S (Ico a b) Phi := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨K, hK, hKbound⟩ :=
    exists_curvatureOperatorLowerBoundAt_metricRm04 (S.base.metric a) hdim
  have hinit : ∀ x : M, curvatureOperatorLowerBoundAt (S.base.metric a) x
      ⟨S.base.rm04 a x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (S.base.metric a) x⟩ K := by
    simpa only [SolutionFamily.rm04, metricRm04_apply] using hKbound
  obtain ⟨Phi0, hPhi0, hge⟩ := exists_admissiblePinchingFunction_ge
    (psi := hamiltonIveyPinchingBound K)
    (MonotoneOn.mono (Monotone.monotoneOn (hamiltonIveyPinchingBound_monotone hK.le)
      Set.univ) (Set.subset_univ _))
    (fun s _ => hamiltonIveyPinchingBound_nonneg hK.le s)
    (hamiltonIveyPinchingBound_quotient_tendsto hK.le)
  have hKexp : (0 : ℝ) < K * Real.exp 3 := mul_pos hK (Real.exp_pos 3)
  refine ⟨fun s => Phi0 s + K * Real.exp 3, hPhi0.add_const hKexp.le, ?_⟩
  apply (phiAlmostNonnegative_iff_neg_le_leastCurvatureOperatorEigenvalueAt
    S (Ico a b) (fun s => Phi0 s + K * Real.exp 3) hdim).mpr
  intro t ht x
  have hslab : Icc a (a + (t - a)) ⊆
      (RealTimeInterval.closedOpen a b hab).carrier := by
    intro s hs
    exact ⟨hs.1, by linarith [hs.2, ht.2]⟩
  have hreg : Ioo a (a + (t - a)) ⊆
      (RealTimeInterval.closedOpen a b hab).regular := by
    intro s hs
    exact ⟨hs.1, by linarith [hs.2, ht.2]⟩
  have htt : t ∈ Icc a (a + (t - a)) := ⟨ht.1, by ring_nf; exact le_rfl⟩
  have hprop := curvatureOperatorRegionPropagationOn_of_initial_lower_bound
    S hS (sub_nonneg.mpr ht.1) hK hslab hreg hdim hinit
  have hbound := neg_leastCurvatureOperatorEigenvalueAt_le_hamiltonIveyPinchingBound
    S hK hprop htt x
  rcases le_total 0 (S.scalar t x) with hR | hR
  · have h1 := hge (S.scalar t x) hR
    linarith
  · have h1 := hamiltonIveyPinchingBound_le_of_nonpos hK.le hR
    have h2 := hPhi0.pos (S.scalar t x)
    linarith

section Rescaling

variable [IsManifold I 1 M]

omit [SigmaCompactSpace M] in
theorem phiAlmostNonnegative_paraSolution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {tau Q : Real} (hQ : 0 < Q) (htau : tau ∈ D.carrier) {W : Set Real} {Phi : Real → Real}
    (h : PhiAlmostNonnegative (I := I) (M := M) S W Phi) :
    PhiAlmostNonnegative (I := I) (M := M) (parabolicSolution (I := I) S tau Q hQ htau)
      {s : Real | parabolicTime tau Q s ∈ W} (rescalePinchingFunction Q Phi) := by
  intro s hs x
  have hbase := h (parabolicTime tau Q s) hs x
  have hscalar : (parabolicSolution (I := I) S tau Q hQ htau).scalar s x =
      Q⁻¹ * S.scalar (parabolicTime tau Q s) x := by
    rw [parabolicSolution_scalar]
  have hrescale : rescalePinchingFunction Q Phi
      ((parabolicSolution (I := I) S tau Q hQ htau).scalar s x) =
      Q⁻¹ * Phi (S.scalar (parabolicTime tau Q s) x) := by
    rw [hscalar]
    unfold rescalePinchingFunction
    congr 2
    field_simp
  rw [hrescale]
  refine (curvatureOperatorLowerBoundAt_scaleMetric_smul_iff (I := I) (M := M) hQ
    (S.base.metric (parabolicTime tau Q s)) _ x
    ⟨S.base.rm04 (parabolicTime tau Q s) x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric (parabolicTime tau Q s)) x⟩ _
    (Phi (S.scalar (parabolicTime tau Q s) x)) rfl ?_).mpr hbase
  exact parabolicSolution_rm04 (I := I) S tau Q hQ htau s x

omit [SigmaCompactSpace M] in
theorem exists_admissiblePinchingFunction_phiAlmostNonnegative_paraSolution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {t0 T K Q : Real} (hK : 0 < K) (hQ : 0 < Q) (ht0 : t0 ∈ D.carrier)
    (hprop : curvatureOperatorRegionPropagationOn (I := I) (M := M) S K t0 T) :
    ∃ Phi : Real → Real, AdmissiblePinchingFunction (rescalePinchingFunction Q Phi) ∧
      PhiAlmostNonnegative (I := I) (M := M) (parabolicSolution (I := I) S t0 Q hQ ht0)
        {s : Real | parabolicTime t0 Q s ∈ Set.Icc t0 (t0 + T)} (rescalePinchingFunction Q Phi) := by
  obtain ⟨Phi, hPhi, hanc⟩ :=
    exists_admissiblePinchingFunction_phiAlmostNonnegative_of_curvatureOperatorRegionPropagationOn
      (I := I) (M := M) S hK hprop
  exact ⟨Phi, hPhi.rescale hQ, phiAlmostNonnegative_paraSolution (I := I) (M := M) S hQ ht0 hanc⟩

end Rescaling

end Perelman

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/PinchingDatum.lean ======
