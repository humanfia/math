-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/ParallelTransport/Pullback.lean, DifferentialGeometry/Geometry/Curvature/DimensionThree/LocalProduct.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/BundleEquivalence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureOperatorKernel.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/CurvatureSurface.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/CurvatureTrichotomy.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.ParallelTransport.Construction.Endpoint
import Submission.DG.Tensor.Alternating.Composition
import Submission.DG.Geometry.Curvature.CurvatureOperator.ImageLine
import Submission.DG.Geometry.Curvature.DimensionThree.ScalarPositivity
import Submission.DG.Geometry.Curvature.LocalProduct
import Submission.DG.Geometry.Curvature.DimensionTwo.SectionalCurvature
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.FrameExistence
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Ricci.Regularity.Joint
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Restriction
import Submission.DG.Analysis.ODE.Flow.BundleLinearODE
import Submission.DG.Bundle.Equiv
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.Isometry
import Submission.DG.Geometry.Curvature.CurvatureOperator.Smoothness
import Submission.DG.Geometry.Connection.Pullback
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.CurvatureKernel
import Submission.DG.Analysis.Parabolic.CurvatureOperatorRank
import Submission.DG.Geometry.Curvature.DimensionThree.CompleteTrichotomy
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureOperatorEigenvalues
import Submission.DG.Geometry.Curvature.DimensionThree.SectionalCurvature

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/ParallelTransport/Pullback.lean ======
section


set_option autoImplicit false

noncomputable section

namespace CovariantDerivative

open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

noncomputable def pullbackParallelTransportLinearEquivBetween
    [I.Boundaryless]
    (phi : ∀ x : M, TangentSpace I x ≃ₗ[Real] TangentSpace I x)
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    (hgamma : ContMDiff 𝓘(Real, Real) I (2 : ℕ∞) gamma)
    {a b : Real} (hab : a < b) :
    TangentSpace I (gamma a) ≃ₗ[Real] TangentSpace I (gamma b) :=
  (phi (gamma a)).trans
    ((parallelTransportLinearEquivBetween (I := I) g gamma hgamma hab).trans
      (phi (gamma b)).symm)

@[simp] theorem pullbackParallelTransportLinearEquivBetween_apply
    [I.Boundaryless]
    (phi : ∀ x : M, TangentSpace I x ≃ₗ[Real] TangentSpace I x)
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    (hgamma : ContMDiff 𝓘(Real, Real) I (2 : ℕ∞) gamma)
    {a b : Real} (hab : a < b) (v : TangentSpace I (gamma a)) :
    pullbackParallelTransportLinearEquivBetween phi g gamma hgamma hab v =
      (phi (gamma b)).symm
        (parallelTransportLinearEquivBetween (I := I) g gamma hgamma hab
          (phi (gamma a) v)) :=
  rfl

theorem pullbackParallelTransportLinearEquivBetween_intertwining
    [I.Boundaryless]
    (phi : ∀ x : M, TangentSpace I x ≃ₗ[Real] TangentSpace I x)
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    (hgamma : ContMDiff 𝓘(Real, Real) I (2 : ℕ∞) gamma)
    {a b : Real} (hab : a < b) :
    (phi (gamma b)).toLinearMap.comp
        (pullbackParallelTransportLinearEquivBetween
          phi g gamma hgamma hab).toLinearMap =
      (parallelTransportLinearEquivBetween (I := I) g gamma hgamma hab).toLinearMap.comp
        (phi (gamma a)).toLinearMap := by
  ext v
  simp

theorem pullbackParallelTransportContinuousAlternatingMap_intertwining
    [I.Boundaryless]
    (phi : ∀ x : M, TangentSpace I x ≃ₗ[Real] TangentSpace I x)
    (g : SmoothRiemannianMetric I M) (gamma : Real → M)
    (hgamma : ContMDiff 𝓘(Real, Real) I (2 : ℕ∞) gamma)
    {a b : Real} (hab : a < b) :
    let PSource := (pullbackParallelTransportLinearEquivBetween
      phi g gamma hgamma hab).toContinuousLinearEquiv
    let PTarget :=
      (parallelTransportLinearEquivBetween
        (I := I) g gamma hgamma hab).toContinuousLinearEquiv
    let FSource := (phi (gamma a)).toContinuousLinearEquiv
      |>.continuousAlternatingMapCongrLeft (ι := Fin 2) (F := Real)
    let FTarget := (phi (gamma b)).toContinuousLinearEquiv
      |>.continuousAlternatingMapCongrLeft (ι := Fin 2) (F := Real)
    FTarget.toLinearMap.comp
        (PSource.continuousAlternatingMapCongrLeft
          (ι := Fin 2) (F := Real)).toLinearMap =
      (PTarget.continuousAlternatingMapCongrLeft
        (ι := Fin 2) (F := Real)).toLinearMap.comp FSource.toLinearMap := by
  dsimp only
  apply LinearMap.ext
  intro alpha
  apply ContinuousAlternatingMap.ext
  intro v
  change alpha (fun i =>
      (phi (gamma a)).symm
        ((parallelTransportLinearEquivBetween
          (I := I) g gamma hgamma hab).symm
          (phi (gamma b) ((phi (gamma b)).symm (v i))))) =
    alpha (fun i =>
      (phi (gamma a)).symm
        ((parallelTransportLinearEquivBetween
          (I := I) g gamma hgamma hab).symm (v i)))
  simp

end CovariantDerivative
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ParallelTransport/Pullback.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/DimensionThree/LocalProduct.lean ======
section


noncomputable section

open Bundle
open DifferentialGeometry.Geometry.Connection
open TopologicalSpace Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_positive_surface_local_product_of_curvatureOperator_rank_one
    (hdim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (hcone : ∀ y, (⟨metricRm04At g y,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule g y⟩ :
        algebraicCurvatureTensorSubmodule (I := I) (M := M) y) ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hrank : ∀ y, Module.finrank ℝ (curvatureOperatorImageAt g y
      ⟨metricRm04At g y, metricRm04At_mem_algebraicCurvatureTensorSubmodule g y⟩) = 1)
    (hkernel : IsParallelContinuousAlternatingSubmoduleFamily g
      (fun y => curvatureOperatorKernelAt g y
        ⟨metricRm04At g y, metricRm04At_mem_algebraicCurvatureTensorSubmodule g y⟩))
    (x : M) :
    ∃ (e : TangentSpace I x) (K : Opens (perpSpace g x e))
      (O : Opens ℝ)
      (phi : PartialDiffeomorph ((perpModel g x e).prod 𝓘(ℝ, ℝ)) I
        (perpSpace g x e × ℝ) M ∞)
      (hPhi : IsLocalDiffeomorph ((perpModel g x e).prod 𝓘(ℝ, ℝ)) I ∞
        (fun y : K × O => phi (y.1.1, y.2.1)))
      (h : SmoothRiemannianMetric (perpModel g x e) K),
      e ∈ curvatureOperatorImageAnnihilatorAt g x
        ⟨metricRm04At g x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ ∧
      g.inner x e e = 1 ∧
      Module.finrank ℝ (perpSpace g x e) = 2 ∧
      (0 : perpSpace g x e) ∈ K ∧ (0 : ℝ) ∈ O ∧
      IsPreconnected (O : Set ℝ) ∧ phi.source = (K : Set _) ×ˢ (O : Set ℝ) ∧
      phi (0, 0) = x ∧
      (localPullMetric g
        (fun y : K × O => phi (y.1.1, y.2.1)) hPhi =
          h.prod ((euclideanMetric (E := ℝ)).restrictOpen O)) ∧
      (∀ k : K, 0 < metricScalarAt h k) ∧
      (∀ (k : K) (v w : TangentSpace (perpModel g x e) k),
        LinearIndependent ℝ ![v, w] → 0 < Geometry.Riemannian.sectionalCurvature h k v w) ∧
      ∀ k ∈ K, ∀ r ∈ O, ∀ v : TangentSpace I (phi (k, r)),
        (v ∈ curvatureOperatorImageAnnihilatorAt g (phi (k, r))
          ⟨metricRm04At g (phi (k, r)),
            metricRm04At_mem_algebraicCurvatureTensorSubmodule g (phi (k, r))⟩ ↔
          ∃ q : ℝ, mfderiv ((perpModel g x e).prod 𝓘(ℝ, ℝ)) I
            (fun z : perpSpace g x e × ℝ => phi z) (k, r) (0, q) = v) ∧
        ((∀ w ∈ curvatureOperatorImageAnnihilatorAt g (phi (k, r))
          ⟨metricRm04At g (phi (k, r)),
            metricRm04At_mem_algebraicCurvatureTensorSubmodule g (phi (k, r))⟩,
          g.inner (phi (k, r)) w v = 0) ↔
          ∃ u : TangentSpace (perpModel g x e) k,
            mfderiv ((perpModel g x e).prod 𝓘(ℝ, ℝ)) I
              (fun z : perpSpace g x e × ℝ => phi z) (k, r) (u, 0) = v) := by
  obtain ⟨L, hLrank, hLfiber, hLparallel⟩ :=
    exists_smooth_parallel_curvatureOperatorImageLine hdim g (metricRm04 g)
      (fun y => metricRm04At_mem_algebraicCurvatureTensorSubmodule g y) hrank hkernel
  obtain ⟨U, X, -, hxU, hmem, hunit, -, K, O, phi, hproduct,
      hOconnected, -, -, halign⟩ :=
    L.exists_local_product_chart_of_rank_eq_one g hLrank hLparallel x
  rcases hproduct with ⟨hKopen, hzeroK, hOopen, hzeroO, hsource, hbase, hproduct⟩
  let K' : Opens (perpSpace g x (X x)) := ⟨K, hKopen⟩
  let O' : Opens ℝ := ⟨O, hOopen⟩
  let _ : (perpModel g x (X x)).Boundaryless := by
    constructor
    ext y
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨y, rfl⟩
  obtain ⟨hPhi, h, -, hmetric, hscalar⟩ :=
    exists_metric_scalar_eq_of_local_product_partialDiffeomorph g
      K' O' hzeroO phi (by rw [hsource]; exact Subset.rfl) hproduct
  have hdimP : Module.finrank ℝ (perpSpace g x (X x)) = 2 := by
    rw [finrank_perpSpace _ _ _ (by
      intro hz
      have hu := hunit x hxU
      rw [hz, map_zero] at hu
      norm_num at hu), hdim]
  have hpos (k : K') : 0 < metricScalarAt h k := by
    rw [hscalar k ⟨0, hzeroO⟩]
    exact metricScalarAt_pos_of_mem_nonnegativeCone_of_curvatureOperator_rank_one
      hdim g _ (hcone _) (hrank _)
  refine ⟨X x, K', O', phi, hPhi, h, hLfiber x ▸ hmem x hxU, hunit x hxU,
    hdimP, hzeroK, hzeroO, hOconnected, hsource, hbase, hmetric, hpos, ?_, ?_⟩
  · intro k v w hvw
    exact Geometry.Riemannian.sectionalCurvature_pos_of_metricScalarAt_pos_of_finrank_eq_two
      h hdimP k (hpos k) v w hvw
  · intro k hk r hr v
    have ha := halign k hk r hr v
    simp only [hLfiber] at ha
    exact ha

end DifferentialGeometry.Geometry.Curvature.DimensionThree
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DimensionThree/LocalProduct.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/BundleEquivalence.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Set
open DifferentialGeometry.Analysis.ODE.Flow
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
private theorem exists_uhlenbeck_endomorphism_after
    [I.Boundaryless]
    {T : Real} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (hEpos : 0 < Module.finrank Real E)
    {s : Real} (hs : 0 < s) (hsT : s < T) :
    ∃ Phi : Real → ∀ x : M, TangentSpace I x →L[Real] TangentSpace I x,
      ContMDiffOn (𝓘(Real, Real).prod I) (I.prod 𝓘(Real, E →L[Real] E)) ∞
        (fun p : Real × M =>
          (⟨p.2, Phi p.1 p.2⟩ : TotalSpace (E →L[Real] E)
            (fun x : M => TangentSpace I x →L[Real] TangentSpace I x)))
        (Ioo 0 (T - s) ×ˢ (univ : Set M)) ∧
      (∀ r ∈ Icc 0 (T - s), ∀ x : M, Function.Bijective (Phi r x)) ∧
      (∀ r ∈ Icc 0 (T - s), ∀ x : M, ∀ v w : TangentSpace I x,
        (S.family.metric (r + s)).inner x (Phi r x v) (Phi r x w) =
          (S.family.metric s).inner x v w) ∧
      ∀ r ∈ Ico 0 (T - s), ∀ x : M, ∀ v : TangentSpace I x,
        HasDerivWithinAt (fun q : Real => Phi q x v)
          (ricciSharp (I := I) (S.family.metric (r + s)) x (Phi r x v))
          (Ici 0) r := by
  let _ : NeZero (Module.finrank Real E) := ⟨Nat.ne_of_gt hEpos⟩
  let width : Real := T - s
  have hwidth : 0 < width := by
    dsimp [width]
    linarith
  let D0 : RealTimeInterval := RealTimeInterval.closed 0 width hwidth.le
  let Sshift := S.timeShift s
  let S0 := Sshift.timeRestrict D0
  have hSshift : IsSolutionOn (I := I) Sshift := isSolutionOn_timeShift hS s
  have hcarrier : D0.carrier ⊆
      ((RealTimeInterval.closed 0 T hT.le).timeShift s).carrier := by
    intro r hr
    change r + s ∈ Icc 0 T
    change r ∈ Icc 0 width at hr
    dsimp [width] at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hregular : D0.regular ⊆
      ((RealTimeInterval.closed 0 T hT.le).timeShift s).regular := by
    intro r hr
    change r + s ∈ Ioo 0 T
    change r ∈ Ioo 0 width at hr
    dsimp [width] at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hS0 : IsSolutionOn (I := I) S0 :=
    isSolutionOn_timeRestrict (I := I) hSshift hcarrier hregular
  let basisAt : ∀ x : M,
      Module.Basis (Fin (Module.finrank Real E)) Real (TangentSpace I x) :=
    fun _ => Module.finBasis Real E
  let iota : MatrixComp M (Fin (Module.finrank Real E)) :=
    solutionUhlenbeckIota hwidth S0 hS0 basisAt
  let Phi0 : Real → ∀ x : M, TangentSpace I x →L[Real] TangentSpace I x :=
    fun r x => uhlenbeckEndomorphismAt (basisAt x) iota r
  let A : Real → ∀ x : M, TangentSpace I x →L[Real] TangentSpace I x :=
    fun r x => ricciSharp (I := I) (S0.family.metric r) x
  have hspec := solutionUhlenbeckIota_spec
    (I := I) (M := M) hwidth S0 hS0 basisAt
  have hiota0 : ∀ x : M, ∀ a k : Fin (Module.finrank Real E),
      iota 0 x a k = if a = k then 1 else 0 := by
    simpa only [iota] using hspec.1
  have hiotaCont : ∀ x : M,
      ContinuousOn (fun r : Real => iota r x) (Icc 0 width) := by
    simpa only [iota] using hspec.2.1
  have hiotaForward : ∀ r : Real, r ∈ Ico 0 width → ∀ x : M,
      ∀ a k : Fin (Module.finrank Real E),
        HasDerivWithinAt (fun q : Real => iota q x a k)
          (∑ l : Fin (Module.finrank Real E),
            uhlenbeckRupOfSolution (I := I) S0
                (solutionInverseMetricComponents S0 basisAt)
                (fun a x => basisAt x a) r x l k * iota r x a l)
          (Ici 0) r := by
    simpa only [iota] using hspec.2.2.1
  have hgram : ∀ r : Real, r ∈ Icc 0 width → ∀ x : M,
      ∀ a b : Fin (Module.finrank Real E),
        movingFrameGramInFrame
            (metricCompInFrame (I := I) S0 (fun a x => basisAt x a))
            iota r x a b =
          movingFrameGramInFrame
            (metricCompInFrame (I := I) S0 (fun a x => basisAt x a))
            iota 0 x a b := by
    simpa only [iota] using hspec.2.2.2.2
  have hAshift := ricciSharp_family_contMDiffOn
    (I := I) (M := M) Sshift hSshift
  have hA : ContMDiffOn (𝓘(Real, Real).prod I)
      (I.prod 𝓘(Real, E →L[Real] E)) ∞
      (fun p : Real × M =>
        (⟨p.2, A p.1 p.2⟩ : TotalSpace (E →L[Real] E)
          (fun x : M => TangentSpace I x →L[Real] TangentSpace I x)))
      (Ioo (-s) width ×ˢ (univ : Set M)) := by
    have hsub : Ioo (-s) width ×ˢ (univ : Set M) ⊆
        ((RealTimeInterval.closed 0 T hT.le).timeShift s).regular ×ˢ
          (univ : Set M) := by
      intro p hp
      refine ⟨?_, hp.2⟩
      change p.1 + s ∈ Ioo 0 T
      dsimp [width] at hp
      constructor <;> linarith [hp.1.1, hp.1.2]
    simpa [A, S0, Sshift, SolutionOn.timeRestrict, SolutionOn.timeShift,
      SolutionOn.family, SolutionFamily.timeShift] using hAshift.mono hsub
  have hPhi0 : ∀ x : M,
      Phi0 0 x = ContinuousLinearMap.id Real (TangentSpace I x) := by
    intro x
    exact uhlenbeckEndomorphism_eq_id_of_identity_components
      (basisAt x) iota (hiota0 x)
  have hPhiCont : ∀ x : M, ∀ v : TangentSpace I x,
      ContinuousOn (fun r : Real => Phi0 r x v) (Icc 0 width) := by
    intro x v
    exact uhlenbeckEndomorphism_continuousOn
      (basisAt x) iota (hiotaCont x) v
  have hPhiDeriv : ∀ x : M, ∀ v : TangentSpace I x,
      ∀ r ∈ Ico 0 width,
        HasDerivWithinAt (fun q : Real => Phi0 q x v)
          (A r x (Phi0 r x v)) (Ici 0) r := by
    intro x v r hr
    exact uhlenbeckEndomorphism_hasDerivWithinAt_right
      hwidth S0 (solutionInverseMetricComponents S0 basisAt) basisAt iota
      (fun q y i j => solutionInverseMetricComponents_mul_metric
        (I := I) (M := M) S0 basisAt q y i j)
      (fun q y i j => solutionInverseMetricComponents_symm
        (I := I) (M := M) S0 basisAt q y i j)
      hiotaForward hr x v
  have hzero : (0 : Real) ∈ Ioo (-s) width := by
    exact ⟨by linarith, hwidth⟩
  have hPhiSmooth : ContMDiffOn (𝓘(Real, Real).prod I)
      (I.prod 𝓘(Real, E →L[Real] E)) ∞
      (fun p : Real × M =>
        (⟨p.2, Phi0 p.1 p.2⟩ : TotalSpace (E →L[Real] E)
          (fun x : M => TangentSpace I x →L[Real] TangentSpace I x)))
      (Ioo 0 width ×ˢ (univ : Set M)) :=
    fiberwise_linear_ode_solution_contMDiffOn_right
      hzero A Phi0 hA hPhi0 hPhiCont hPhiDeriv
  have hPhiBij : ∀ r ∈ Icc 0 width, ∀ x : M,
      Function.Bijective (Phi0 r x) := by
    intro r hr x
    exact uhlenbeckEndomorphism_invertible
      hwidth S0 basisAt iota hiota0 hgram hr x
  refine ⟨Phi0, ?_, ?_, ?_, ?_⟩
  · simpa only [width] using hPhiSmooth
  · simpa only [width] using hPhiBij
  · intro r hr x v w
    have hiso := uhlenbeckEndomorphism_isometry
      (I := I) (M := M) hwidth S0 basisAt iota hiota0
        hgram (by simpa only [width] using hr) x v w
    simpa [S0, Sshift, SolutionOn.timeRestrict, SolutionOn.timeShift,
      SolutionOn.family, SolutionFamily.timeShift] using hiso
  · intro r hr x v
    simpa [A, S0, Sshift, SolutionOn.timeRestrict, SolutionOn.timeShift,
      SolutionOn.family, SolutionFamily.timeShift] using
        hPhiDeriv x v r (by simpa only [width] using hr)

omit [SigmaCompactSpace M] in
theorem exists_uhlenbeck_tangent_bundle_isometry_family_of_pos_finrank
    [I.Boundaryless]
    {T : Real} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (hEpos : 0 < Module.finrank Real E)
    {s : Real} (hs : 0 < s) (hsT : s < T) :
    ∃ Phi : Real → ∀ x : M, TangentSpace I x →L[Real] TangentSpace I x,
      ContMDiffOn (𝓘(Real, Real).prod I) (I.prod 𝓘(Real, E →L[Real] E)) ∞
        (fun p : Real × M =>
          (⟨p.2, Phi p.1 p.2⟩ : TotalSpace (E →L[Real] E)
            (fun x : M => TangentSpace I x →L[Real] TangentSpace I x)))
        (Ioo s T ×ˢ (univ : Set M)) ∧
      (∀ r ∈ Icc s T, ∀ x : M, Function.Bijective (Phi r x)) ∧
      (∀ r ∈ Icc s T, ∀ x : M, ∀ v w : TangentSpace I x,
        (S.family.metric r).inner x (Phi r x v) (Phi r x w) =
          (S.family.metric s).inner x v w) ∧
      ∀ r ∈ Ico s T, ∀ x : M, ∀ v : TangentSpace I x,
        @HasDerivWithinAt Real _ (TangentSpace I x)
          (Tensor0SBundle.tangentSpaceNormedAddCommGroup x).toAddCommGroup
          (Tensor0SBundle.tangentSpaceNormedSpace x).toModule
          (@UniformSpace.toTopologicalSpace (TangentSpace I x)
            (@PseudoMetricSpace.toUniformSpace (TangentSpace I x)
              (@MetricSpace.toPseudoMetricSpace (TangentSpace I x)
                (Tensor0SBundle.tangentSpaceNormedAddCommGroup x).toMetricSpace)))
          _ (fun q : Real => Phi q x v)
          (ricciSharp (I := I) (S.family.metric r) x (Phi r x v))
          (Ici s) r := by
  obtain ⟨Phi0, hPhiSmooth, hPhiBij, hPhiIso, hPhiDeriv⟩ :=
    exists_uhlenbeck_endomorphism_after
      (I := I) (M := M) hT S hS hEpos hs hsT
  let Phi : Real → ∀ x : M, TangentSpace I x →L[Real] TangentSpace I x :=
    fun r x => Phi0 (r - s) x
  refine ⟨Phi, ?_, ?_, ?_, ?_⟩
  · have hshift : ContMDiff (𝓘(Real, Real).prod I)
        (𝓘(Real, Real).prod I) ∞
        (fun p : Real × M => (p.1 - s, p.2)) :=
      (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
    have hmaps : Set.MapsTo (fun p : Real × M => (p.1 - s, p.2))
        (Ioo s T ×ˢ (univ : Set M))
        (Ioo 0 (T - s) ×ˢ (univ : Set M)) := by
      intro p hp
      exact ⟨⟨sub_pos.mpr hp.1.1, sub_lt_sub_right hp.1.2 s⟩, hp.2⟩
    exact (hPhiSmooth.comp hshift.contMDiffOn hmaps).congr fun p hp => rfl
  · intro r hr x
    exact hPhiBij (r - s) ⟨sub_nonneg.mpr hr.1, sub_le_sub_right hr.2 s⟩ x
  · intro r hr x v w
    simpa only [Phi, sub_add_cancel] using
      hPhiIso (r - s) ⟨sub_nonneg.mpr hr.1, sub_le_sub_right hr.2 s⟩ x v w
  · intro r hr x v
    have hq : r - s ∈ Ico 0 (T - s) :=
      ⟨sub_nonneg.mpr hr.1, sub_lt_sub_right hr.2 s⟩
    have hraw := hPhiDeriv (r - s) hq x v
    have hshift : HasDerivWithinAt (fun q : Real => q - s) 1 (Ici s) r :=
      ((hasDerivAt_id r).sub_const s).hasDerivWithinAt
    have hcomp := hraw.scomp (h := fun q : Real => q - s) r hshift
      (fun q hq => Set.mem_Ici.mpr (sub_nonneg.mpr hq))
    simpa only [Phi, Function.comp_def, one_smul, sub_add_cancel] using hcomp

omit [SigmaCompactSpace M] in
theorem exists_uhlenbeck_tangent_bundle_isometry
    [I.Boundaryless]
    {T : Real} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    {s t : Real} (hs : 0 < s) (hst : s < t) (htT : t < T) :
    ∃ phi : ∀ x : M, TangentSpace I x ≃ₗ[Real] TangentSpace I x,
      ContMDiff (I.prod 𝓘(Real, E)) (I.prod 𝓘(Real, E)) ∞
        (fun p : TangentBundle I M =>
          (⟨p.1, phi p.1 p.2⟩ : TangentBundle I M)) ∧
      ContMDiff (I.prod 𝓘(Real, E)) (I.prod 𝓘(Real, E)) ∞
        (fun p : TangentBundle I M =>
          (⟨p.1, (phi p.1).symm p.2⟩ : TangentBundle I M)) ∧
      ∀ x : M, ∀ v w : TangentSpace I x,
        (S.family.metric t).inner x (phi x v) (phi x w) =
          (S.family.metric s).inner x v w := by
  by_cases hdim : Module.finrank Real E = 0
  · let phi : ∀ x : M, TangentSpace I x ≃ₗ[Real] TangentSpace I x :=
      fun x => LinearEquiv.refl Real (TangentSpace I x)
    have hphiSmooth : ContMDiff (I.prod 𝓘(Real, E)) (I.prod 𝓘(Real, E)) ∞
        (fun p : TangentBundle I M =>
          (⟨p.1, phi p.1 p.2⟩ : TangentBundle I M)) := by
      exact (contMDiff_id : ContMDiff (I.prod 𝓘(Real, E))
        (I.prod 𝓘(Real, E)) ∞
        (_root_.id : TangentBundle I M → TangentBundle I M)).congr
          (fun p => by cases p; rfl)
    have hphiInvSmooth : ContMDiff (I.prod 𝓘(Real, E)) (I.prod 𝓘(Real, E)) ∞
        (fun p : TangentBundle I M =>
          (⟨p.1, (phi p.1).symm p.2⟩ : TangentBundle I M)) := by
      exact (contMDiff_id : ContMDiff (I.prod 𝓘(Real, E))
        (I.prod 𝓘(Real, E)) ∞
        (_root_.id : TangentBundle I M → TangentBundle I M)).congr
          (fun p => by cases p; rfl)
    refine ⟨phi, hphiSmooth, hphiInvSmooth, ?_⟩
    intro x v w
    have hv : v = 0 :=
      (finrank_zero_iff_forall_zero.mp
        (show Module.finrank Real (TangentSpace I x) = 0 by exact hdim)) v
    have hw : w = 0 :=
      (finrank_zero_iff_forall_zero.mp
        (show Module.finrank Real (TangentSpace I x) = 0 by exact hdim)) w
    simp [hv, hw]
  have hEpos : 0 < Module.finrank Real E := Nat.pos_of_ne_zero hdim
  obtain ⟨PhiFamily, hPhiJoint, hPhiBijFamily, hPhiIsoFamily, _⟩ :=
    exists_uhlenbeck_endomorphism_after
      (I := I) (M := M) hT S hS hEpos hs (lt_trans hst htT)
  let target : Real := t - s
  have htarget : target ∈ Ioo 0 (T - s) := by
    dsimp [target]
    constructor <;> linarith
  let Phi : ∀ x : M, TangentSpace I x →L[Real] TangentSpace I x :=
    fun x => PhiFamily target x
  have hPhiBij : ∀ x : M, Function.Bijective (Phi x) := by
    intro x
    exact hPhiBijFamily target ⟨le_of_lt htarget.1, le_of_lt htarget.2⟩ x
  have hPhiSection : ContMDiff I (I.prod 𝓘(Real, E →L[Real] E)) ∞
      (fun x : M =>
        (⟨x, Phi x⟩ : TotalSpace (E →L[Real] E)
          (fun y : M => TangentSpace I y →L[Real] TangentSpace I y))) := by
    have hpair : ContMDiff I (𝓘(Real, Real).prod I) ∞
        (fun x : M => (target, x)) :=
      contMDiff_const.prodMk contMDiff_id
    have hcomp := hPhiJoint.comp_contMDiff hpair
      (fun x => ⟨htarget, mem_univ x⟩)
    exact hcomp.congr fun x => rfl
  let phi : ∀ x : M, TangentSpace I x ≃ₗ[Real] TangentSpace I x :=
    fun x => LinearEquiv.ofBijective (Phi x).toLinearMap (hPhiBij x)
  have hphiSmooth : ContMDiff (I.prod 𝓘(Real, E)) (I.prod 𝓘(Real, E)) ∞
      (fun p : TangentBundle I M =>
        (⟨p.1, phi p.1 p.2⟩ : TangentBundle I M)) := by
    change ContMDiff (I.prod 𝓘(Real, E)) (I.prod 𝓘(Real, E)) ∞
      (fun p : TangentBundle I M =>
        (⟨p.1, Phi p.1 p.2⟩ : TangentBundle I M))
    have hsection : ContMDiff (I.prod 𝓘(Real, E))
        (I.prod 𝓘(Real, E →L[Real] E)) ∞
        (fun p : TangentBundle I M =>
          (⟨p.1, Phi p.1⟩ : TotalSpace (E →L[Real] E)
            (fun x : M => TangentSpace I x →L[Real] TangentSpace I x))) :=
      hPhiSection.comp (contMDiff_proj (TangentSpace I))
    exact hsection.clm_bundle_apply contMDiff_id
  let total : TangentBundle I M → TangentBundle I M :=
    fun p => ⟨p.1, Phi p.1 p.2⟩
  have htotalBij : Function.Bijective total := by
    constructor
    · rintro ⟨x, v⟩ ⟨y, w⟩ h
      have hxy : x = y := congrArg TotalSpace.proj h
      subst y
      have hvw : Phi x v = Phi x w := TotalSpace.mk_inj.mp h
      exact TotalSpace.mk_inj.mpr ((hPhiBij x).1 hvw)
    · rintro ⟨x, v⟩
      obtain ⟨w, hw⟩ := (hPhiBij x).2 v
      exact ⟨⟨x, w⟩, TotalSpace.mk_inj.mpr hw⟩
  let hom := ContMDiffVectorBundleHom.ofFiberwiseLinearMap
    (𝕜 := Real) (IB := I) (n := (∞ : WithTop ℕ∞)) (F₁ := E) (F₂ := E)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I)
    (_root_.id : M → M) (fun x => (Phi x).toLinearMap) hphiSmooth
  have hhomBij : Function.Bijective hom.toFun := by
    change Function.Bijective
      (fun p : TangentBundle I M =>
        (⟨p.1, Phi p.1 p.2⟩ : TangentBundle I M))
    exact htotalBij
  let e := hom.toContMDiffVectorBundleEquivId rfl hhomBij
  have hinv := e.toDiffeomorph.contMDiff_invFun
  have hphiInvSmooth : ContMDiff (I.prod 𝓘(Real, E)) (I.prod 𝓘(Real, E)) ∞
      (fun p : TangentBundle I M =>
        (⟨p.1, (phi p.1).symm p.2⟩ : TangentBundle I M)) := by
    have heq : (fun p : TangentBundle I M =>
        (⟨p.1, (phi p.1).symm p.2⟩ : TangentBundle I M)) =
        e.toDiffeomorph.symm := by
      funext p
      apply e.toDiffeomorph.toEquiv.eq_symm_apply.mpr
      obtain ⟨x, v⟩ := p
      change (⟨x, Phi x ((phi x).symm v)⟩ : TangentBundle I M) = ⟨x, v⟩
      exact TotalSpace.mk_inj.mpr ((phi x).apply_symm_apply v)
    rw [heq]
    exact hinv
  refine ⟨phi, hphiSmooth, hphiInvSmooth, ?_⟩
  intro x v w
  change (S.family.metric t).inner x (Phi x v) (Phi x w) =
    (S.family.metric s).inner x v w
  simpa only [Phi, target, sub_add_cancel] using
    hPhiIsoFamily target ⟨le_of_lt htarget.1, le_of_lt htarget.2⟩ x v w

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/BundleEquivalence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureOperatorKernel.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

noncomputable def uhlenbeckEndomorphismLinearEquivAt
    {T : Real} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basisAt : ∀ x : M, Module.Basis Idx Real (TangentSpace I x))
    (iota : MatrixComp M Idx)
    (hiota0 : ∀ x : M, ∀ a k : Idx, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : Real, t ∈ Icc 0 T → ∀ x : M, ∀ a b : Idx,
      movingFrameGramInFrame
          (metricCompInFrame (I := I) S (fun a x => basisAt x a))
          iota t x a b =
        movingFrameGramInFrame
          (metricCompInFrame (I := I) S (fun a x => basisAt x a))
          iota 0 x a b)
    {t : Real} (ht : t ∈ Icc 0 T) (x : M) :
    TangentSpace I x ≃ₗ[Real] TangentSpace I x :=
  LinearEquiv.ofBijective
    (uhlenbeckEndomorphismAt (basisAt x) iota t).toLinearMap
    (uhlenbeckEndomorphism_invertible hT S basisAt iota hiota0 hgram ht x)

omit [T2Space M] in
@[simp] theorem uhlenbeckEndomorphismLinearEquivAt_apply
    {T : Real} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basisAt : ∀ x : M, Module.Basis Idx Real (TangentSpace I x))
    (iota : MatrixComp M Idx)
    (hiota0 : ∀ x : M, ∀ a k : Idx, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : Real, t ∈ Icc 0 T → ∀ x : M, ∀ a b : Idx,
      movingFrameGramInFrame
          (metricCompInFrame (I := I) S (fun a x => basisAt x a))
          iota t x a b =
        movingFrameGramInFrame
          (metricCompInFrame (I := I) S (fun a x => basisAt x a))
          iota 0 x a b)
    {t : Real} (ht : t ∈ Icc 0 T) (x : M) (v : TangentSpace I x) :
    uhlenbeckEndomorphismLinearEquivAt hT S basisAt iota hiota0 hgram ht x v =
      uhlenbeckEndomorphismAt (basisAt x) iota t v :=
  rfl

theorem uhlenbeckPulledRm04At_eq_pullback
    [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
    {T : Real} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basisAt : ∀ x : M, Module.Basis Idx Real (TangentSpace I x))
    (iota : MatrixComp M Idx)
    (hiota0 : ∀ x : M, ∀ a k : Idx, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : Real, t ∈ Icc 0 T → ∀ x : M, ∀ a b : Idx,
      movingFrameGramInFrame
          (metricCompInFrame (I := I) S (fun a x => basisAt x a))
          iota t x a b =
        movingFrameGramInFrame
          (metricCompInFrame (I := I) S (fun a x => basisAt x a))
          iota 0 x a b)
    {t : Real} (ht : t ∈ Icc 0 T) (x : M) :
    (⟨uhlenbeckPulledRm04At S basisAt iota t x,
        uhlenbeckPulledRm04At_mem_algebraicCurvatureTensorSubmodule
          S basisAt iota t x⟩ :
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x) =
      algebraicCurvatureTensorPullbackCLE
        (uhlenbeckEndomorphismLinearEquivAt
          hT S basisAt iota hiota0 hgram ht x)
        ⟨S.base.rm04 t x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ := by
  apply Subtype.ext
  apply tensor0SSpace_ext 4 x
  intro v
  rfl

theorem curvatureOperatorKernelAt_map_uhlenbeckEndomorphism
    [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
    {T : Real} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basisAt : ∀ x : M, Module.Basis Idx Real (TangentSpace I x))
    (iota : MatrixComp M Idx)
    (hiota0 : ∀ x : M, ∀ a k : Idx, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : Real, t ∈ Icc 0 T → ∀ x : M, ∀ a b : Idx,
      movingFrameGramInFrame
          (metricCompInFrame (I := I) S (fun a x => basisAt x a))
          iota t x a b =
        movingFrameGramInFrame
          (metricCompInFrame (I := I) S (fun a x => basisAt x a))
          iota 0 x a b)
    {t : Real} (ht : t ∈ Icc 0 T) (x : M) :
    let e := uhlenbeckEndomorphismLinearEquivAt
      hT S basisAt iota hiota0 hgram ht x
    Submodule.map
        (e.toContinuousLinearEquiv.continuousAlternatingMapCongrLeft
          (ι := Fin 2)).toLinearMap
        (curvatureOperatorKernelAt (I := I) (S.family.metric 0) x
          ⟨uhlenbeckPulledRm04At S basisAt iota t x,
            uhlenbeckPulledRm04At_mem_algebraicCurvatureTensorSubmodule
              S basisAt iota t x⟩) =
      curvatureOperatorKernelAt (I := I) (S.family.metric t) x
        ⟨S.base.rm04 t x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ := by
  dsimp only
  rw [uhlenbeckPulledRm04At_eq_pullback
    hT S basisAt iota hiota0 hgram ht x]
  apply curvatureOperatorKernelAt_map_congrLeft
  intro v w
  exact uhlenbeckEndomorphism_isometry
    hT S basisAt iota hiota0 hgram ht x v w

omit [T2Space M] in
theorem uhlenbeckEndomorphism_parallelTransport_intertwining
    [I.Boundaryless]
    {T : Real} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (basisAt : ∀ x : M, Module.Basis Idx Real (TangentSpace I x))
    (iota : MatrixComp M Idx)
    (hiota0 : ∀ x : M, ∀ a k : Idx, iota 0 x a k = if a = k then 1 else 0)
    (hgram : ∀ t : Real, t ∈ Icc 0 T → ∀ x : M, ∀ a b : Idx,
      movingFrameGramInFrame
          (metricCompInFrame (I := I) S (fun a x => basisAt x a))
          iota t x a b =
        movingFrameGramInFrame
          (metricCompInFrame (I := I) S (fun a x => basisAt x a))
          iota 0 x a b)
    {t : Real} (ht : t ∈ Icc 0 T)
    (gamma : Real → M)
    (hgamma : ContMDiff 𝓘(Real, Real) I (2 : ℕ∞) gamma)
    {a b : Real} (hab : a < b) :
    let phi := fun x => uhlenbeckEndomorphismLinearEquivAt
      hT S basisAt iota hiota0 hgram ht x
    let PSource :=
      (_root_.CovariantDerivative.pullbackParallelTransportLinearEquivBetween
        phi (S.family.metric t) gamma hgamma hab).toContinuousLinearEquiv
    let PTarget :=
      (parallelTransportLinearEquivBetween
        (I := I) (S.family.metric t) gamma hgamma hab).toContinuousLinearEquiv
    let FSource := (phi (gamma a)).toContinuousLinearEquiv
      |>.continuousAlternatingMapCongrLeft (ι := Fin 2) (F := Real)
    let FTarget := (phi (gamma b)).toContinuousLinearEquiv
      |>.continuousAlternatingMapCongrLeft (ι := Fin 2) (F := Real)
    FTarget.toLinearMap.comp
        (PSource.continuousAlternatingMapCongrLeft
          (ι := Fin 2) (F := Real)).toLinearMap =
      (PTarget.continuousAlternatingMapCongrLeft
        (ι := Fin 2) (F := Real)).toLinearMap.comp FSource.toLinearMap := by
  dsimp only
  exact _root_.CovariantDerivative.pullbackParallelTransportContinuousAlternatingMap_intertwining
      (fun x => uhlenbeckEndomorphismLinearEquivAt
        hT S basisAt iota hiota0 hgram ht x)
      (S.family.metric t) gamma hgamma hab

theorem exists_uhlenbeck_curvatureOperatorKernel_intertwining
    [I.Boundaryless]
    [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
    {T : Real} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    {s t : Real} (hs : 0 < s) (hst : s < t) (htT : t < T) :
    ∃ (phi : ∀ x : M, TangentSpace I x ≃ₗ[Real] TangentSpace I x)
      (hphi : ContMDiff (I.prod 𝓘(Real, E)) (I.prod 𝓘(Real, E)) ∞
        (fun p : TangentBundle I M =>
          (⟨p.1, phi p.1 p.2⟩ : TangentBundle I M))),
      ContMDiff (I.prod 𝓘(Real, E)) (I.prod 𝓘(Real, E)) ∞
        (fun p : TangentBundle I M =>
          (⟨p.1, (phi p.1).symm p.2⟩ : TangentBundle I M)) ∧
      (∀ x : M, ∀ v w : TangentSpace I x,
        (S.family.metric t).inner x (phi x v) (phi x w) =
          (S.family.metric s).inner x v w) ∧
      (let cov := leviCivitaConnectionOfMetric (I := I) (S.family.metric t)
       let D := _root_.CovariantDerivative.pullbackFiberwiseLinearEquiv
         phi (hphi.of_le (by norm_num)) cov
       ∀ (sigma : ∀ x : M, TangentSpace I x) (x : M) (X : TangentSpace I x),
         phi x (D sigma x X) = cov (fun y => phi y (sigma y)) x X) ∧
      (∀ x : M,
        let A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
          ⟨S.base.rm04 t x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (S.base.metric t) x⟩
        let e := (phi x).toContinuousLinearEquiv
          |>.continuousAlternatingMapCongrLeft (ι := Fin 2) (F := Real)
        Submodule.map e.toLinearMap
            (curvatureOperatorKernelAt (I := I) (S.family.metric s) x
              (algebraicCurvatureTensorPullbackCLE (I := I) (M := M)
                (phi x) A)) =
          curvatureOperatorKernelAt (I := I) (S.family.metric t) x A) ∧
      ∀ (gamma : Real → M)
        (hgamma : ContMDiff 𝓘(Real, Real) I (2 : ℕ∞) gamma)
        {a b : Real} (hab : a < b),
        let PSource :=
          (_root_.CovariantDerivative.pullbackParallelTransportLinearEquivBetween
            phi (S.family.metric t) gamma hgamma hab).toContinuousLinearEquiv
        let PTarget :=
          (parallelTransportLinearEquivBetween
            (I := I) (S.family.metric t) gamma hgamma hab).toContinuousLinearEquiv
        let FSource := (phi (gamma a)).toContinuousLinearEquiv
          |>.continuousAlternatingMapCongrLeft (ι := Fin 2) (F := Real)
        let FTarget := (phi (gamma b)).toContinuousLinearEquiv
          |>.continuousAlternatingMapCongrLeft (ι := Fin 2) (F := Real)
        FTarget.toLinearMap.comp
            (PSource.continuousAlternatingMapCongrLeft
              (ι := Fin 2) (F := Real)).toLinearMap =
          (PTarget.continuousAlternatingMapCongrLeft
            (ι := Fin 2) (F := Real)).toLinearMap.comp FSource.toLinearMap := by
  obtain ⟨phi, hphi, hphiInv, hiso⟩ :=
    exists_uhlenbeck_tangent_bundle_isometry
      (I := I) (M := M) hT S hS hs hst htT
  refine ⟨phi, hphi, hphiInv, hiso, ?_, ?_, ?_⟩
  · dsimp only
    intro sigma x X
    exact _root_.CovariantDerivative.map_pullbackFiberwiseLinearEquiv_apply
      phi (hphi.of_le (by norm_num)) _ sigma x X
  · intro x
    dsimp only
    apply curvatureOperatorKernelAt_map_congrLeft
    exact hiso x
  · intro gamma hgamma a b hab
    dsimp only
    exact _root_.CovariantDerivative.pullbackParallelTransportContinuousAlternatingMap_intertwining
      phi (S.family.metric t) gamma hgamma hab

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureOperatorKernel.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/CurvatureSurface.lean ======
section


noncomputable section

open Bundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open TopologicalSpace Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_positive_surface_local_product_at_later_time
    [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3)
    {s t : ℝ} (hst : s < t) (hreg : Set.Icc s t ⊆ D.regular)
    (hR : ∀ r ∈ Set.Icc s t, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {x₀ : M} (hrank : Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) x₀
      ⟨metricRm04At (S.family.metric t) x₀,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x₀⟩) = 1) (x : M) :
    ∃ (e : TangentSpace I x) (K : Opens (perpSpace (S.family.metric t) x e))
      (O : Opens ℝ)
      (phi : PartialDiffeomorph ((perpModel (S.family.metric t) x e).prod 𝓘(ℝ, ℝ)) I
        (perpSpace (S.family.metric t) x e × ℝ) M ∞)
      (hPhi : IsLocalDiffeomorph ((perpModel (S.family.metric t) x e).prod 𝓘(ℝ, ℝ)) I ∞
        (fun y : K × O => phi (y.1.1, y.2.1)))
      (h : SmoothRiemannianMetric (perpModel (S.family.metric t) x e) K),
      e ∈ curvatureOperatorImageAnnihilatorAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ ∧
      (S.family.metric t).inner x e e = 1 ∧
      Module.finrank ℝ (perpSpace (S.family.metric t) x e) = 2 ∧
      (0 : perpSpace (S.family.metric t) x e) ∈ K ∧ (0 : ℝ) ∈ O ∧
      IsPreconnected (O : Set ℝ) ∧ phi.source = (K : Set _) ×ˢ (O : Set ℝ) ∧
      phi (0, 0) = x ∧
      (localPullMetric (S.family.metric t)
        (fun y : K × O => phi (y.1.1, y.2.1)) hPhi =
          h.prod ((euclideanMetric (E := ℝ)).restrictOpen O)) ∧
      (∀ k : K, 0 < metricScalarAt h k) ∧
      (∀ (k : K) (v w : TangentSpace (perpModel (S.family.metric t) x e) k),
        LinearIndependent ℝ ![v, w] → 0 < Geometry.Riemannian.sectionalCurvature h k v w) ∧
      ∀ k ∈ K, ∀ r ∈ O, ∀ v : TangentSpace I (phi (k, r)),
        (v ∈ curvatureOperatorImageAnnihilatorAt (S.family.metric t) (phi (k, r))
          ⟨metricRm04At (S.family.metric t) (phi (k, r)),
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) (phi (k, r))⟩ ↔
          ∃ q : ℝ, mfderiv ((perpModel (S.family.metric t) x e).prod 𝓘(ℝ, ℝ)) I
            (fun z : perpSpace (S.family.metric t) x e × ℝ => phi z) (k, r) (0, q) = v) ∧
        ((∀ w ∈ curvatureOperatorImageAnnihilatorAt (S.family.metric t) (phi (k, r))
          ⟨metricRm04At (S.family.metric t) (phi (k, r)),
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) (phi (k, r))⟩,
          (S.family.metric t).inner (phi (k, r)) w v = 0) ↔
          ∃ u : TangentSpace (perpModel (S.family.metric t) x e) k,
            mfderiv ((perpModel (S.family.metric t) x e).prod 𝓘(ℝ, ℝ)) I
              (fun z : perpSpace (S.family.metric t) x e × ℝ => phi z) (k, r) (u, 0) = v) := by
  exact DimensionThree.exists_positive_surface_local_product_of_curvatureOperator_rank_one
    hdim (S.family.metric t) (fun y => hR t (Set.right_mem_Icc.mpr hst.le) y)
    (fun y => (curvatureOperatorImageAt_finrank_eq_at_later_time
      S hS hdim hst hreg hR y x₀).trans hrank)
    (curvatureOperatorKernelAt_parallel_at_later_time S hS hdim hst hreg hR) x

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/CurvatureSurface.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/CurvatureTrichotomy.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.DimensionThree

open Bundle Set
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Operator
open CovariantDerivative
open PositiveSystem
open scoped ContDiff Manifold InnerProductSpace BigOperators

universe uE uH uM uF uV

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

noncomputable local instance twoFormFiniteDimensional (x : M) :
    FiniteDimensional Real (TangentSpace I x [⋀^Fin 2]→L[Real] Real) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis Real (TangentSpace I x))).finiteDimensional_of_finite

variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace Real F]
  [FiniteDimensional Real F]
variable {V : M → Type uV} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace Real (V x)]
  [∀ x, FiniteDimensional Real (V x)]
  [FiberBundle F V] [VectorBundle Real F V]
  [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

omit [CompleteSpace E] in
theorem positive_time_rank_spreading
    [I.Boundaryless] [ConnectedSpace M] [Nonempty M]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (cov : Real → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    {T : Real} (hT : 0 < T)
    (A : Real → Cₛ^∞⟮I; F →L[Real] F, (fun x : M => V x →L[Real] V x)⟯)
    (hAsymm : ∀ t x,
      ((A t x : V x →L[Real] V x) : V x →ₗ[Real] V x).IsSymmetric)
    (hApos : ∀ t ∈ Icc 0 T, ∀ x, (A t x).IsPositive)
    (hphiCont : ∀ k, k ≤ Module.finrank Real F →
      ContinuousOn (fun p : Real × M =>
        (hAsymm p.1 p.2).lowerKyFanSum k)
        (Set.prod (Icc 0 T) (Set.univ : Set M)))
    (hA_bound : ∀ {s t : Real}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset →
        ∃ R, ∀ q ∈ Icc s t, ∀ z ∈ Kset, ‖A q z‖ ≤ R)
    (X : Real → (x : M) → TangentSpace I x)
    (reaction : Real → (x : M) →
      (V x →L[Real] V x) → V x →L[Real] V x)
    (hreactionNull : ∀ t x, satisfiesNullEigenvectorCondition (reaction t x))
    (hreactionLip : ∀ {s t : Real}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset → ∀ R,
        ∃ Klip : NNReal, ∀ q ∈ Ioc s t, ∀ z ∈ interior Kset,
          LipschitzOnWith Klip (reaction q z)
            {B : V z →L[Real] V z | B.IsPositive ∧ ‖B‖ ≤ 2 * R})
    (hdirichlet : ∀ {s t : Real}, 0 ≤ s → s < t → t ≤ T →
      ∀ {Kset : Set M}, IsCompact Kset →
        IsConnected (interior Kset) →
        HasLocalScalarDirichletSolution (I := I) G T X s t Kset)
    (hGconn : ∀ q ∈ Ioc 0 T,
      G.connection q = LeviCivita (I := I) (G.metric q))
    (hAt : ∀ t ∈ Ioc 0 T, ∀ x,
      DifferentiableAt Real (fun s => A s x) t)
    (hevolution : ∀ t ∈ Ioc 0 T, ∀ x,
      deriv (fun s => A s x) t =
        rawBundleEndomorphismConnLap (I := I) (G.metric t) (cov t)
            (fun y => A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y => A t y) x (X t x) +
          reaction t x (A t x)) :
    (∀ t ∈ Ioc 0 T, ∀ x y,
      Module.finrank Real (A t x).range =
        Module.finrank Real (A t y).range) ∧
      (∀ x, MonotoneOn
        (fun t => Module.finrank Real (A t x).range) (Ioc 0 T)) ∧
      (∀ t ∈ Ioc 0 T, ∀ x,
        ∃ ε ∈ Ioc 0 t, ∀ s ∈ Ioc (t - ε) t,
          Module.finrank Real (A s x).range =
            Module.finrank Real (A t x).range) ∧
      ∃ δ ∈ Ioc 0 T, ∃ q : Nat, ∀ t ∈ Ioc 0 δ, ∀ x,
        Module.finrank Real (A t x).range = q := by
  exact PositiveSystem.finrank_range_spatially_constant_and_locally_constant_of_local_dirichlet_solution_exists
    (I := I) G cov hcov hT A hAsymm hApos hphiCont hA_bound X reaction
    hreactionNull hreactionLip hdirichlet hGconn hAt hevolution

omit [CompleteSpace E] [∀ x, FiniteDimensional Real (V x)] in
theorem positive_time_kernel_rigidity
    (g : Real → SmoothRiemannianMetric I M)
    (cov : Real → CovariantDerivative I F V)
    [∀ t, ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : ∀ t, (cov t).IsMetricCompatible)
    (A : Real → Cₛ^∞⟮I; F →L[Real] F, (fun x : M => V x →L[Real] V x)⟯)
    {a b : Real}
    (hAspace : ContMDiffOnSpacetimeEndomorphism
      (I := I) (F := F) (V := V) (n := ∞)
      (fun t x => A t x) (Set.prod (Ioo a b) (Set.univ : Set M)))
    (q : Nat) (hrange : ∀ t ∈ Ioo a b, ∀ x,
      Module.finrank Real (A t x).range = q)
    (hAsymm : ∀ t ∈ Ioo a b, ∀ x,
      ((A t x : V x →L[Real] V x) : V x →ₗ[Real] V x).IsSymmetric)
    (hApos : ∀ t ∈ Ioo a b, ∀ x, (A t x).IsPositive)
    (X : Real → (x : M) → TangentSpace I x)
    (reaction : Real → (x : M) →
      (V x →L[Real] V x) → V x →L[Real] V x)
    (hreactionNull : ∀ t x, satisfiesNullEigenvectorCondition (reaction t x))
    (hAt : ∀ t ∈ Ioo a b, ∀ x,
      DifferentiableAt Real (fun s => A s x) t)
    (hevolution : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun s => A s x) t =
        rawBundleEndomorphismConnLap (I := I) (g t) (cov t)
            (fun y => A t y) x +
          HomConnectionGen.homBundleCovariantDerivativeGen
            I M F V F V (cov t) (cov t) (fun y => A t y) x (X t x) +
          reaction t x (A t x)) :
    And
      (∀ p ∈ Set.prod (Ioo a b) (Set.univ : Set M),
        ∃ (U : Set (Real × M)) (w : Fin (Module.finrank Real F - q) →
          (p : Real × M) → V p.2),
          And (IsOpen U)
            (And (p ∈ U)
              (And (U ⊆ Set.prod (Ioo a b) (Set.univ : Set M))
                (And (∀ z ∈ U, LinearIndependent Real (w · z))
                  (And (∀ z ∈ U,
                    Submodule.span Real (Set.range (w · z)) = (A z.1 z.2).ker)
                    (∀ i, ContMDiffOn (𝓘(Real, Real).prod I)
                      ((𝓘(Real, Real).prod I).prod 𝓘(Real, F)) ∞
                      (fun z => TotalSpace.mk' F z (w i z) : Real × M →
                        TotalSpace F ((ContMDiffMap.snd :
                          C^∞⟮𝓘(Real, Real).prod I, Real × M; I, M⟯) *ᵖ V)) U))))))
      (And
        (∀ t ∈ Ioo a b,
          IsCovariantlyInvariantSubmoduleFamily (cov t)
            (fun x => (A t x).ker))
        (And
          (∀ t ∈ Ioo a b, ∀ x v, A t x v = 0 →
            inner Real (reaction t x (A t x) v) v = 0)
          (And
            (∀ t ∈ Ioo a b, ∀ x v, A t x v = 0 →
              deriv (fun s => A s x) t v = reaction t x (A t x) v)
            (∀ t ∈ Ioo a b,
              ∀ (w : (p : Real × M) → V p.2) {U : Set (Real × M)},
                IsOpen U → ∀ {x}, (t, x) ∈ U →
                ContMDiffOn (𝓘(Real, Real).prod I)
                  ((𝓘(Real, Real).prod I).prod 𝓘(Real, F)) ∞
                  (fun p => TotalSpace.mk' F p (w p) : Real × M →
                    TotalSpace F ((ContMDiffMap.snd :
                      C^∞⟮𝓘(Real, Real).prod I, Real × M; I, M⟯) *ᵖ V)) U →
                (∀ p ∈ U, A p.1 p.2 (w p) = 0) →
                And (A t x (deriv (fun s => w (s, x)) t) =
                    -reaction t x (A t x) (w (t, x)))
                  (deriv (fun s => A s x) t (w (t, x)) =
                    reaction t x (A t x) (w (t, x))))))) := by
  exact PositiveSystem.kernel_rigidity_of_constant_range_rank
    (I := I) g cov hcov A hAspace q hrange hAsymm hApos X reaction
      hreactionNull hAt hevolution

theorem curvature_time_slice_trichotomy_of_derived_data
    [I.Boundaryless] [Nonempty M]
    (hE : Module.finrank Real E = 3)
    (g : SmoothRiemannianMetric I M)
    (hpositive : ∀ x,
      ∀ a : TangentSpace I x [⋀^Fin 2]→L[Real] Real,
        0 ≤ (twoFormMetricData (I := I) g x).inner
          (curvatureOperatorEndomorphismAt (I := I) g x
            ⟨metricRm04 (I := I) g x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) g x⟩ a) a)
    (hnull : ∀ x,
      ∀ a : TangentSpace I x [⋀^Fin 2]→L[Real] Real,
        curvatureOperatorEndomorphismAt (I := I) g x
            ⟨metricRm04 (I := I) g x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) g x⟩ a = 0 →
          curvatureOperatorReactionEndomorphism3
            (curvatureOperatorEndomorphismAt (I := I) g x
              ⟨metricRm04 (I := I) g x,
                metricRm04At_mem_algebraicCurvatureTensorSubmodule
                  (I := I) g x⟩).toLinearMap a = 0)
    (hrank : ∀ x y,
      Module.finrank Real
          (curvatureOperatorImageAt (I := I) g x
            ⟨metricRm04 (I := I) g x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) g x⟩) =
        Module.finrank Real
          (curvatureOperatorImageAt (I := I) g y
            ⟨metricRm04 (I := I) g y,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) g y⟩))
    (hkernel : IsParallelContinuousAlternatingSubmoduleFamily g
      (fun x => curvatureOperatorKernelAt (I := I) g x
        ⟨metricRm04 (I := I) g x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) g x⟩)) :
    (∀ x, curvatureOperatorEndomorphismAt (I := I) g x
      ⟨metricRm04 (I := I) g x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩ = 0) ∨
      (And
        (∀ x, Module.finrank Real
          (curvatureOperatorImageAt (I := I) g x
            ⟨metricRm04 (I := I) g x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) g x⟩) = 1)
        (∀ x, ∃ e : TangentSpace I x,
          And (e ∈ curvatureOperatorImageAnnihilatorAt (I := I) g x
              ⟨metricRm04 (I := I) g x,
                metricRm04At_mem_algebraicCurvatureTensorSubmodule
                  (I := I) g x⟩)
          (And (g.inner x e e = 1)
            (HasLocalRiemannianProductAt (I := I) g x e)))) ∨
      And
        (∀ x, Module.finrank Real
          (curvatureOperatorImageAt (I := I) g x
            ⟨metricRm04 (I := I) g x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) g x⟩) = 3)
        (∀ x, ∀ a : TangentSpace I x [⋀^Fin 2]→L[Real] Real, a ≠ 0 →
          0 < (twoFormMetricData (I := I) g x).inner
            (curvatureOperatorEndomorphismAt (I := I) g x
              ⟨metricRm04 (I := I) g x,
                metricRm04At_mem_algebraicCurvatureTensorSubmodule
                  (I := I) g x⟩ a) a) := by
  exact curvatureOperator_time_slice_trichotomy_of_metric_nonnegative_reaction_constant_rank_parallel_kernel
    (I := I) hE g hpositive hnull hrank hkernel

inductive CurvatureTimeSliceGlobalAlternative
    {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners Real
      (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
    [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M] [Nonempty M]
    (g : SmoothRiemannianMetric I M) : Prop where
  | flat
      (hzero : ∀ x, curvatureOperatorEndomorphismAt (I := I) g x
        ⟨metricRm04 (I := I) g x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) g x⟩ = 0)
      (hcover : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.HasEuclideanUniversalCover
        (I := I) (M := M) g)
  | rankOne
      (hrank : ∀ x, Module.finrank Real
        (curvatureOperatorImageAt (I := I) g x
          ⟨metricRm04 (I := I) g x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) g x⟩) = 1)
      (hproduct : DifferentialGeometry.Geometry.Curvature.DimensionThree.HasCurvatureSurfaceProductSplitting
        (I := I) (M := M) g)
  | positive
      (hrank : ∀ x, Module.finrank Real
        (curvatureOperatorImageAt (I := I) g x
          ⟨metricRm04 (I := I) g x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) g x⟩) = 3)
      (hpositive : ∀ x,
        ∀ a : TangentSpace I x [⋀^Fin 2]→L[Real] Real, a ≠ 0 →
          0 < (twoFormMetricData (I := I) g x).inner
            (curvatureOperatorEndomorphismAt (I := I) g x
              ⟨metricRm04 (I := I) g x,
                metricRm04At_mem_algebraicCurvatureTensorSubmodule
                  (I := I) g x⟩ a) a)

theorem curvature_time_slice_global_trichotomy_of_derived_data
    {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners Real
      (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
    [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M] [Nonempty M]
    (g : SmoothRiemannianMetric I M)
    (hg : DifferentialGeometry.RiemannianMetricComplete (I := I) g)
    (hpositive : ∀ x,
      ∀ a : TangentSpace I x [⋀^Fin 2]→L[Real] Real,
        0 ≤ (twoFormMetricData (I := I) g x).inner
          (curvatureOperatorEndomorphismAt (I := I) g x
            ⟨metricRm04 (I := I) g x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) g x⟩ a) a)
    (hnull : ∀ x,
      ∀ a : TangentSpace I x [⋀^Fin 2]→L[Real] Real,
        curvatureOperatorEndomorphismAt (I := I) g x
            ⟨metricRm04 (I := I) g x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) g x⟩ a = 0 →
          curvatureOperatorReactionEndomorphism3
            (curvatureOperatorEndomorphismAt (I := I) g x
              ⟨metricRm04 (I := I) g x,
                metricRm04At_mem_algebraicCurvatureTensorSubmodule
                  (I := I) g x⟩).toLinearMap a = 0)
    (hrank : ∀ x y,
      Module.finrank Real
          (curvatureOperatorImageAt (I := I) g x
            ⟨metricRm04 (I := I) g x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) g x⟩) =
        Module.finrank Real
          (curvatureOperatorImageAt (I := I) g y
            ⟨metricRm04 (I := I) g y,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) g y⟩))
    (hkernel : IsParallelContinuousAlternatingSubmoduleFamily g
      (fun x => curvatureOperatorKernelAt (I := I) g x
        ⟨metricRm04 (I := I) g x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) g x⟩)) :
    CurvatureTimeSliceGlobalAlternative (I := I) (M := M) g := by
  rcases curvatureOperator_time_slice_rank_trichotomy_of_complete_metric_nonnegative_reaction_constant_rank_parallel_kernel
      (I := I) g hg hpositive hnull hrank hkernel with hzero | hline | hpositiveRank
  · exact .flat hzero.1 hzero.2
  · exact .rankOne hline.1 hline.2
  · exact .positive hpositiveRank.1 hpositiveRank.2

theorem flow_time_slice_global_trichotomy_of_derived_data
    {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners Real
      (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
    [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M] [Nonempty M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := I) (M := M) D)
    (hg : ∀ t ∈ D.carrier,
      DifferentialGeometry.RiemannianMetricComplete (I := I) (S.base.metric t))
    {t : Real} (ht : t ∈ D.carrier)
    (hpositive : ∀ x,
      ∀ a : TangentSpace I x [⋀^Fin 2]→L[Real] Real,
        0 ≤ (twoFormMetricData (I := I) (S.base.metric t) x).inner
          (curvatureOperatorEndomorphismAt (I := I) (S.base.metric t) x
            ⟨S.base.rm04 t x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (S.base.metric t) x⟩ a) a)
    (hnull : ∀ x,
      ∀ a : TangentSpace I x [⋀^Fin 2]→L[Real] Real,
        curvatureOperatorEndomorphismAt (I := I) (S.base.metric t) x
            ⟨S.base.rm04 t x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (S.base.metric t) x⟩ a = 0 →
          curvatureOperatorReactionEndomorphism3
            (curvatureOperatorEndomorphismAt (I := I) (S.base.metric t) x
              ⟨S.base.rm04 t x,
                metricRm04At_mem_algebraicCurvatureTensorSubmodule
                  (I := I) (S.base.metric t) x⟩).toLinearMap a = 0)
    (hrank : ∀ x y,
      Module.finrank Real
          (curvatureOperatorImageAt (I := I) (S.base.metric t) x
            ⟨S.base.rm04 t x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (S.base.metric t) x⟩) =
        Module.finrank Real
          (curvatureOperatorImageAt (I := I) (S.base.metric t) y
            ⟨S.base.rm04 t y,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) (S.base.metric t) y⟩))
    (hkernel : IsParallelContinuousAlternatingSubmoduleFamily
      (S.base.metric t)
      (fun x => curvatureOperatorKernelAt (I := I) (S.base.metric t) x
        ⟨S.base.rm04 t x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩)) :
    CurvatureTimeSliceGlobalAlternative (I := I) (M := M) (S.base.metric t) := by
  exact curvature_time_slice_global_trichotomy_of_derived_data
    (I := I) (M := M) (S.base.metric t) (hg t ht)
    hpositive hnull hrank hkernel

def curvatureOperatorImageRank
    {E : Type} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners Real E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M) : Nat :=
  Module.finrank Real
    (curvatureOperatorImageAt (I := I) g x
      ⟨metricRm04 (I := I) g x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) g x⟩)

structure CurvatureTimeSliceDerivedData
    {E : Type} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners Real E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [Nonempty M]
    (g : SmoothRiemannianMetric I M) where
  dimension : Module.finrank Real E = 3
  nonnegative : ∀ x,
    ∀ a : TangentSpace I x [⋀^Fin 2]→L[Real] Real,
      0 ≤ (twoFormMetricData (I := I) g x).inner
        (curvatureOperatorEndomorphismAt (I := I) g x
          ⟨metricRm04 (I := I) g x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) g x⟩ a) a
  nullReaction : ∀ x,
    ∀ a : TangentSpace I x [⋀^Fin 2]→L[Real] Real,
      curvatureOperatorEndomorphismAt (I := I) g x
          ⟨metricRm04 (I := I) g x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) g x⟩ a = 0 →
        curvatureOperatorReactionEndomorphism3
          (curvatureOperatorEndomorphismAt (I := I) g x
            ⟨metricRm04 (I := I) g x,
              metricRm04At_mem_algebraicCurvatureTensorSubmodule
                (I := I) g x⟩).toLinearMap a = 0
  spatialRank : ∀ x y, curvatureOperatorImageRank g x = curvatureOperatorImageRank g y
  parallelKernel : IsParallelContinuousAlternatingSubmoduleFamily g
    (fun x => curvatureOperatorKernelAt (I := I) g x
      ⟨metricRm04 (I := I) g x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) g x⟩)

structure CurvatureFlowDerivedData
    {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners Real
      (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
    [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M] [Nonempty M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := I) (M := M) D) where
  complete : ∀ t ∈ D.carrier,
    DifferentialGeometry.RiemannianMetricComplete (I := I) (S.base.metric t)
  slice : ∀ t ∈ D.carrier,
    CurvatureTimeSliceDerivedData (I := I) (M := M) (S.base.metric t)

inductive WholeFlowCurvatureAlternative
    {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners Real
      (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
    [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M] [Nonempty M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := I) (M := M) D) : Prop where
  | flat
      (hzero : ∀ t ∈ D.carrier, ∀ x,
        curvatureOperatorEndomorphismAt (I := I) (S.base.metric t) x
          ⟨metricRm04 (I := I) (S.base.metric t) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (S.base.metric t) x⟩ = 0)
      (hcover : ∀ t ∈ D.carrier,
        DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover.HasEuclideanUniversalCover
          (I := I) (M := M) (S.base.metric t))
  | rankOne
      (hrank : ∀ t ∈ D.carrier, ∀ x, curvatureOperatorImageRank (S.base.metric t) x = 1)
      (hproduct : ∀ t ∈ D.carrier,
        DifferentialGeometry.Geometry.Curvature.DimensionThree.HasCurvatureSurfaceProductSplitting
          (I := I) (M := M) (S.base.metric t))
  | positive
      (hrank : ∀ t ∈ D.carrier, ∀ x, curvatureOperatorImageRank (S.base.metric t) x = 3)
      (hpositive : ∀ t ∈ D.carrier, ∀ x,
        ∀ a : TangentSpace I x [⋀^Fin 2]→L[Real] Real, a ≠ 0 →
          0 < (twoFormMetricData (I := I) (S.base.metric t) x).inner
            (curvatureOperatorEndomorphismAt (I := I) (S.base.metric t) x
              ⟨metricRm04 (I := I) (S.base.metric t) x,
                metricRm04At_mem_algebraicCurvatureTensorSubmodule
                  (I := I) (S.base.metric t) x⟩ a) a)

theorem whole_flow_trichotomy_of_constant_rank_mode
    {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners Real
      (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
    [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M] [Nonempty M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := I) (M := M) D)
    (data : CurvatureFlowDerivedData (I := I) (M := M) S)
    (hmode : ∃ q : Nat, ∀ t ∈ D.carrier, ∀ x,
      curvatureOperatorImageRank (S.base.metric t) x = q)
    (hcarrier : ∃ t, t ∈ D.carrier) :
    WholeFlowCurvatureAlternative S := by
  let global := fun (t : Real) (ht : t ∈ D.carrier) =>
    curvatureOperator_time_slice_rank_trichotomy_of_complete_metric_nonnegative_reaction_constant_rank_parallel_kernel
      (I := I) (M := M) (S.base.metric t) (data.complete t ht)
      (data.slice t ht).nonnegative (data.slice t ht).nullReaction
      (fun x y => by
        simpa [curvatureOperatorImageRank] using (data.slice t ht).spatialRank x y)
      (data.slice t ht).parallelKernel
  obtain ⟨q, hq⟩ := hmode
  obtain ⟨t₀, ht₀⟩ := hcarrier
  have rank_zero_of_zero : ∀ {t : Real}, t ∈ D.carrier →
      (∀ x, curvatureOperatorEndomorphismAt (I := I) (S.base.metric t) x
        ⟨metricRm04 (I := I) (S.base.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ = 0) →
    ∀ x, curvatureOperatorImageRank (S.base.metric t) x = 0 := by
    intro t ht hzero x
    have hrange : curvatureOperatorImageAt (I := I) (S.base.metric t) x
        ⟨metricRm04 (I := I) (S.base.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩ = ⊥ := by
      apply le_antisymm
      · rintro v ⟨a, rfl⟩
        change (curvatureOperatorEndomorphismAt (I := I) (S.base.metric t) x
          ⟨metricRm04 (I := I) (S.base.metric t) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (S.base.metric t) x⟩) a = 0
        rw [hzero x]
        simp
      · exact bot_le
    change Module.finrank Real
      (curvatureOperatorImageAt (I := I) (S.base.metric t) x
        ⟨metricRm04 (I := I) (S.base.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule
            (I := I) (S.base.metric t) x⟩) = 0
    rw [hrange]
    simp
  have hq_cases : q = 0 ∨ q = 1 ∨ q = 3 := by
    rcases global t₀ ht₀ with hzero | hline | hpositive
    · exact Or.inl ((hq t₀ ht₀ (Classical.choice (inferInstance : Nonempty M))).symm.trans
        (rank_zero_of_zero ht₀ hzero.1
          (Classical.choice (inferInstance : Nonempty M))))
    · exact Or.inr (Or.inl ((hq t₀ ht₀ (Classical.choice (inferInstance : Nonempty M))).symm.trans
        (by simpa [curvatureOperatorImageRank] using
          hline.1 (Classical.choice (inferInstance : Nonempty M)))))
    · exact Or.inr (Or.inr ((hq t₀ ht₀ (Classical.choice (inferInstance : Nonempty M))).symm.trans
        (by simpa [curvatureOperatorImageRank] using
          hpositive.1 (Classical.choice (inferInstance : Nonempty M)))))
  rcases hq_cases with rfl | rfl | rfl
  · refine .flat ?_ ?_
    · intro t ht x
      rcases global t ht with hzero | hline | hpositive
      · exact hzero.1 x
      · exfalso
        have h := hq t ht x
        have h' : curvatureOperatorImageRank (S.base.metric t) x = 1 := by
          simpa [curvatureOperatorImageRank] using hline.1 x
        omega
      · exfalso
        have h := hq t ht x
        have h' : curvatureOperatorImageRank (S.base.metric t) x = 3 := by
          simpa [curvatureOperatorImageRank] using hpositive.1 x
        omega
    · intro t ht
      rcases global t ht with hzero | hline | hpositive
      · exact hzero.2
      · exfalso
        have h := hq t ht (Classical.choice (inferInstance : Nonempty M))
        have h' : curvatureOperatorImageRank (S.base.metric t)
            (Classical.choice (inferInstance : Nonempty M)) = 1 := by
          simpa [curvatureOperatorImageRank] using
            hline.1 (Classical.choice (inferInstance : Nonempty M))
        omega
      · exfalso
        have h := hq t ht (Classical.choice (inferInstance : Nonempty M))
        have h' : curvatureOperatorImageRank (S.base.metric t)
            (Classical.choice (inferInstance : Nonempty M)) = 3 := by
          simpa [curvatureOperatorImageRank] using
            hpositive.1 (Classical.choice (inferInstance : Nonempty M))
        omega
  · refine .rankOne ?_ ?_
    · intro t ht x
      rcases global t ht with hzero | hline | hpositive
      · have h := hq t ht x
        have h' := rank_zero_of_zero ht hzero.1 x
        omega
      · simpa [curvatureOperatorImageRank] using hline.1 x
      · have h := hq t ht x
        have h' : curvatureOperatorImageRank (S.base.metric t) x = 3 := by
          simpa [curvatureOperatorImageRank] using hpositive.1 x
        omega
    · intro t ht
      rcases global t ht with hzero | hline | hpositive
      · exfalso
        have h := hq t ht (Classical.choice (inferInstance : Nonempty M))
        have h' := rank_zero_of_zero ht hzero.1
          (Classical.choice (inferInstance : Nonempty M))
        omega
      · exact hline.2
      · exfalso
        have h := hq t ht (Classical.choice (inferInstance : Nonempty M))
        have h' : curvatureOperatorImageRank (S.base.metric t)
            (Classical.choice (inferInstance : Nonempty M)) = 3 := by
          simpa [curvatureOperatorImageRank] using
            hpositive.1 (Classical.choice (inferInstance : Nonempty M))
        omega
  · refine .positive ?_ ?_
    · intro t ht x
      rcases global t ht with hzero | hline | hpositive
      · have h := hq t ht x
        have h' := rank_zero_of_zero ht hzero.1 x
        omega
      · have h := hq t ht x
        have h' : curvatureOperatorImageRank (S.base.metric t) x = 1 := by
          simpa [curvatureOperatorImageRank] using hline.1 x
        omega
      · simpa [curvatureOperatorImageRank] using hpositive.1 x
    · intro t ht x a ha
      rcases global t ht with hzero | hline | hpositive
      · have h := hq t ht x
        have h' := rank_zero_of_zero ht hzero.1 x
        omega
      · have h := hq t ht x
        have h' : curvatureOperatorImageRank (S.base.metric t) x = 1 := by
          simpa [curvatureOperatorImageRank] using hline.1 x
        omega
      · exact hpositive.2 x a ha

theorem ancient_curvature_trichotomy_of_constant_rank_mode
    {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners Real
      (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
    [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M] [Nonempty M]
    {T : Real}
    (S : DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := I) (M := M)
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.ancient T))
    (data : CurvatureFlowDerivedData (I := I) (M := M) S)
    (hmode : ∃ q : Nat, ∀ t ∈
      (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.ancient T).carrier,
      ∀ x, curvatureOperatorImageRank (S.base.metric t) x = q) :
    WholeFlowCurvatureAlternative S := by
  apply whole_flow_trichotomy_of_constant_rank_mode S data hmode
  exact ⟨T - 1,
    (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.ancient T).initial_mem⟩

theorem flow_time_slice_global_trichotomy_at_later_time
    {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
    [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {s t : ℝ} (hst : s < t) (hreg : Icc s t ⊆ D.regular)
    (hR : ∀ r ∈ Icc s t, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hcomplete : RiemannianMetricComplete (S.family.metric t)) :
    CurvatureTimeSliceGlobalAlternative (S.family.metric t) := by
  have hdim : Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  have hnonneg := fun x => curvatureOperatorEndomorphismAt_inner_nonneg_of_mem_nonnegativeCone
    hdim (S.family.metric t) x _
    (hR t ⟨hst.le, le_rfl⟩ x)
  have hnull : ∀ x, ∀ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      curvatureOperatorEndomorphismAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ a = 0 →
      curvatureOperatorReactionEndomorphism3
        (curvatureOperatorEndomorphismAt (S.family.metric t) x
          ⟨metricRm04At (S.family.metric t) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩).toLinearMap a = 0 := by
    intro x a ha
    let _ : FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
      (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
        (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
    have htwoform : Module.finrank ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) = 3 := by
      rw [ContinuousAlternatingMap.finrank_continuousAlternatingMap]
      change (Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3)).choose 2 = 3
      rw [hdim]
      norm_num
    apply curvatureOperatorReactionEndomorphism3_eq_zero_of_mem_ker_of_finrank_range_ne_two
      htwoform _ _ ha
    have htri := curvatureOperatorImageAt_finrank_trichotomy_at_later_time S hS hdim hst hreg hR x
    change Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) x
      ⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) ≠ 2
    rcases htri with hzero | hone | hthree <;> omega
  exact curvature_time_slice_global_trichotomy_of_derived_data (S.family.metric t) hcomplete
    hnonneg hnull (curvatureOperatorImageAt_finrank_eq_at_later_time S hS hdim hst hreg hR)
    (curvatureOperatorKernelAt_parallel_at_later_time S hS hdim hst hreg hR)

theorem flow_time_slice_global_trichotomy_exclusive_at_later_time
    {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
    [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {s t : ℝ} (hst : s < t) (hreg : Icc s t ⊆ D.regular)
    (hR : ∀ r ∈ Icc s t, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hcomplete : RiemannianMetricComplete (S.family.metric t)) :
    let g := S.family.metric t
    let flat := (∀ x, curvatureOperatorEndomorphismAt g x
      ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ = 0) ∧
      Geometry.Riemannian.Topology.UniversalCover.HasEuclideanUniversalCover g
    let rankOne := (∀ x, curvatureOperatorImageRank g x = 1) ∧
      Geometry.Curvature.DimensionThree.HasCurvatureSurfaceProductSplitting g
    let positive := (∀ x, curvatureOperatorImageRank g x = 3) ∧
      ∀ x, ∀ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ, a ≠ 0 →
        0 < (twoFormMetricData g x).inner (curvatureOperatorEndomorphismAt g x
          ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ a) a
    (flat ∨ rankOne ∨ positive) ∧
      ¬(flat ∧ rankOne) ∧ ¬(flat ∧ positive) ∧ ¬(rankOne ∧ positive) := by
  intro g flat rankOne positive
  have halts : flat ∨ rankOne ∨ positive := by
    rcases flow_time_slice_global_trichotomy_at_later_time S hS hst hreg hR hcomplete with
      ⟨hzero, hcover⟩ | ⟨hrank, hsplit⟩ | ⟨hrank, hpos⟩
    · exact Or.inl ⟨hzero, hcover⟩
    · exact Or.inr (Or.inl ⟨hrank, hsplit⟩)
    · exact Or.inr (Or.inr ⟨hrank, hpos⟩)
  let x₀ : M := Classical.choice (inferInstance : Nonempty M)
  have hzero (hf : flat) : curvatureOperatorImageRank g x₀ = 0 := by
    have hrange : curvatureOperatorImageAt g x₀
        ⟨metricRm04At g x₀, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x₀⟩ = ⊥ := by
      change (curvatureOperatorEndomorphismAt g x₀
        ⟨metricRm04At g x₀, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x₀⟩).range = ⊥
      rw [hf.1 x₀]
      exact LinearMap.range_zero
    have hz : Module.finrank ℝ (curvatureOperatorImageAt g x₀
        ⟨metricRm04At g x₀, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x₀⟩) = 0 := by
      rw [hrange]
      exact finrank_bot ℝ _
    exact hz
  refine ⟨halts, ?_, ?_, ?_⟩
  · rintro ⟨hf, h1⟩
    have h0 := hzero hf
    have h1' := h1.1 x₀
    omega
  · rintro ⟨hf, h3⟩
    have h0 := hzero hf
    have h3' := h3.1 x₀
    omega
  · rintro ⟨h1, h3⟩
    have h1' := h1.1 x₀
    have h3' := h3.1 x₀
    omega

theorem flow_time_slice_trichotomy_exclusive_at_later_time
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank Real E = 3)
    {s t : Real} (hst : s < t) (hreg : Icc s t ⊆ D.regular)
    (hR : ∀ r ∈ Icc s t, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    let g := S.family.metric t
    let flat := ∀ x, curvatureOperatorEndomorphismAt g x
      ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ = 0
    let rankOne := (∀ x, Module.finrank Real (curvatureOperatorImageAt g x
      ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩) = 1) ∧
      (∀ (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
        OrthonormalBasisAt g x basis →
        let d := (traceNormalizedCurvatureOperatorMatrixAt_isHermitian x basis
          ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩).eigenvalues₀
        0 < d 0 ∧ d 1 = 0 ∧ d 2 = 0) ∧
      ∀ x,
    ∃ (e : TangentSpace I x) (K : TopologicalSpace.Opens (perpSpace g x e))
      (O : TopologicalSpace.Opens ℝ)
      (phi : PartialDiffeomorph ((perpModel g x e).prod 𝓘(ℝ, ℝ)) I
        (perpSpace g x e × ℝ) M ∞)
      (hPhi : IsLocalDiffeomorph ((perpModel g x e).prod 𝓘(ℝ, ℝ)) I ∞
        (fun y : K × O => phi (y.1.1, y.2.1)))
      (h : SmoothRiemannianMetric (perpModel g x e) K),
      e ∈ curvatureOperatorImageAnnihilatorAt g x
        ⟨metricRm04At g x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ ∧
      g.inner x e e = 1 ∧
      Module.finrank ℝ (perpSpace g x e) = 2 ∧
      (0 : perpSpace g x e) ∈ K ∧ (0 : ℝ) ∈ O ∧
      IsPreconnected (O : Set ℝ) ∧ phi.source = (K : Set _) ×ˢ (O : Set ℝ) ∧
      phi (0, 0) = x ∧
      (localPullMetric g
        (fun y : K × O => phi (y.1.1, y.2.1)) hPhi =
          h.prod ((euclideanMetric (E := ℝ)).restrictOpen O)) ∧
      (∀ k : K, 0 < metricScalarAt h k) ∧
      (∀ (k : K) (v w : TangentSpace (perpModel g x e) k),
        LinearIndependent ℝ ![v, w] → 0 < Geometry.Riemannian.sectionalCurvature h k v w) ∧
      ∀ k ∈ K, ∀ r ∈ O, ∀ v : TangentSpace I (phi (k, r)),
        (v ∈ curvatureOperatorImageAnnihilatorAt g (phi (k, r))
          ⟨metricRm04At g (phi (k, r)),
            metricRm04At_mem_algebraicCurvatureTensorSubmodule g (phi (k, r))⟩ ↔
          ∃ q : ℝ, mfderiv ((perpModel g x e).prod 𝓘(ℝ, ℝ)) I
            (fun z : perpSpace g x e × ℝ => phi z) (k, r) (0, q) = v) ∧
        ((∀ w ∈ curvatureOperatorImageAnnihilatorAt g (phi (k, r))
          ⟨metricRm04At g (phi (k, r)),
            metricRm04At_mem_algebraicCurvatureTensorSubmodule g (phi (k, r))⟩,
          g.inner (phi (k, r)) w v = 0) ↔
          ∃ u : TangentSpace (perpModel g x e) k,
            mfderiv ((perpModel g x e).prod 𝓘(ℝ, ℝ)) I
              (fun z : perpSpace g x e × ℝ => phi z) (k, r) (u, 0) = v)
    let positive := (∀ x, Module.finrank Real (curvatureOperatorImageAt g x
      ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩) = 3) ∧
      (∀ x, ∀ a : TangentSpace I x [⋀^Fin 2]→L[Real] Real, a ≠ 0 →
        0 < (twoFormMetricData g x).inner (curvatureOperatorEndomorphismAt g x
          ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ a) a) ∧
      (∀ (x : M) (basis : Module.Basis (Fin 3) Real (TangentSpace I x)),
        OrthonormalBasisAt g x basis →
        let d := (traceNormalizedCurvatureOperatorMatrixAt_isHermitian x basis
          ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩).eigenvalues₀
        d 1 ≤ d 0 ∧ d 2 ≤ d 1 ∧ 0 < d 2)
    (flat ∨ rankOne ∨ positive) ∧
      ¬(flat ∧ rankOne) ∧ ¬(flat ∧ positive) ∧ ¬(rankOne ∧ positive) := by
  intro g flat rankOne positive
  let _ : CompleteSpace E := FiniteDimensional.complete Real E
  have hnonneg := fun x => curvatureOperatorEndomorphismAt_inner_nonneg_of_mem_nonnegativeCone
    hdim g x _ (hR t ⟨hst.le, le_rfl⟩ x)
  have hnull : ∀ x, ∀ a : TangentSpace I x [⋀^Fin 2]→L[Real] Real,
      curvatureOperatorEndomorphismAt g x
        ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ a = 0 →
      curvatureOperatorReactionEndomorphism3 (curvatureOperatorEndomorphismAt g x
        ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩).toLinearMap a = 0 := by
    intro x a ha
    let _ : FiniteDimensional Real (TangentSpace I x [⋀^Fin 2]→L[Real] Real) :=
      (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
        (Module.finBasis Real (TangentSpace I x))).finiteDimensional_of_finite
    have htwoform : Module.finrank Real (TangentSpace I x [⋀^Fin 2]→L[Real] Real) = 3 := by
      rw [ContinuousAlternatingMap.finrank_continuousAlternatingMap]
      change (Module.finrank Real E).choose 2 = 3
      rw [hdim]
      norm_num
    apply curvatureOperatorReactionEndomorphism3_eq_zero_of_mem_ker_of_finrank_range_ne_two
      htwoform _ _ ha
    have htri := curvatureOperatorImageAt_finrank_trichotomy_at_later_time S hS hdim hst hreg hR x
    change Module.finrank Real (curvatureOperatorImageAt g x
      ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩) ≠ 2
    change Module.finrank Real (curvatureOperatorImageAt g x
        ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩) = 0 ∨
      Module.finrank Real (curvatureOperatorImageAt g x
        ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩) = 1 ∨
      Module.finrank Real (curvatureOperatorImageAt g x
        ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩) = 3 at htri
    rcases htri with hzero | hone | hthree
    · rw [hzero]
      decide
    · rw [hone]
      decide
    · rw [hthree]
      decide
  have halts : flat ∨ rankOne ∨ positive := by
    rcases curvature_time_slice_trichotomy_of_derived_data hdim g hnonneg hnull
      (curvatureOperatorImageAt_finrank_eq_at_later_time S hS hdim hst hreg hR)
      (curvatureOperatorKernelAt_parallel_at_later_time S hS hdim hst hreg hR) with
      hflat | ⟨hrank, _⟩ | hpositive
    · exact Or.inl hflat
    · refine Or.inr (Or.inl ⟨hrank, ?_, ?_⟩)
      · intro x basis horth
        exact traceNormalizedCurvatureOperatorMatrixAt_eigenvalues_of_image_finrank_eq_one
          g x basis horth _ (hR t ⟨hst.le, le_rfl⟩ x) (hrank x)
      · intro x
        exact exists_positive_surface_local_product_at_later_time S hS hdim hst hreg hR
          (hrank x) x
    · refine Or.inr (Or.inr ⟨hpositive.1, hpositive.2, ?_⟩)
      intro x basis horth
      refine ⟨Matrix.IsHermitian.eigenvalues₀_antitone _ (by decide),
        Matrix.IsHermitian.eigenvalues₀_antitone _ (by decide), ?_⟩
      exact traceNormalizedCurvatureOperatorMatrixAt_eigenvalues_pos_of_image_finrank_eq_three
        g x basis horth _ (hR t ⟨hst.le, le_rfl⟩ x) (hpositive.1 x) 2
  let x₀ : M := Classical.choice (inferInstance : Nonempty M)
  have hzero (hf : flat) : Module.finrank Real (curvatureOperatorImageAt g x₀
      ⟨metricRm04At g x₀, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x₀⟩) = 0 := by
    have hrange : curvatureOperatorImageAt g x₀
        ⟨metricRm04At g x₀, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x₀⟩ = ⊥ := by
      change (curvatureOperatorEndomorphismAt g x₀
        ⟨metricRm04At g x₀, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x₀⟩).range = ⊥
      rw [hf x₀]
      exact LinearMap.range_zero
    rw [hrange]
    exact finrank_bot Real _
  refine ⟨halts, ?_, ?_, ?_⟩
  · rintro ⟨hf, h1⟩
    have h0 := hzero hf
    have h1' := h1.1 x₀
    omega
  · rintro ⟨hf, h3⟩
    have h0 := hzero hf
    have h3' := h3.1 x₀
    omega
  · rintro ⟨h1, h3⟩
    have h1' := h1.1 x₀
    have h3' := h3.1 x₀
    omega

theorem flow_time_slice_dichotomy_of_least_eigenvalue_eq_zero_at_later_time
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank Real E = 3)
    {s t : Real} (hst : s < t) (hreg : Icc s t ⊆ D.regular)
    (hR : ∀ r ∈ Icc s t, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {x₀ : M} (hzero : leastCurvatureOperatorEigenvalueAt (S.family.metric t) x₀
      ⟨metricRm04At (S.family.metric t) x₀,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x₀⟩ = 0) :
    let g := S.family.metric t
    let flat := metricScalarAt g x₀ = 0 ∧ ∀ x, curvatureOperatorEndomorphismAt g x
      ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ = 0
    let rankOne := 0 < metricScalarAt g x₀ ∧ ∀ x, Module.finrank Real
      (curvatureOperatorImageAt g x
        ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩) = 1
    (flat ∨ rankOne) ∧ ¬(flat ∧ rankOne) := by
  intro g flat rankOne
  have hrank : ∀ x,
      Module.finrank Real (curvatureOperatorImageAt g x
        ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩) =
      Module.finrank Real (curvatureOperatorImageAt g x₀
        ⟨metricRm04At g x₀, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x₀⟩) :=
    fun x => curvatureOperatorImageAt_finrank_eq_at_later_time S hS hdim hst hreg hR x x₀
  have halts : flat ∨ rankOne := by
    have htri := curvatureOperatorImageAt_finrank_trichotomy_at_later_time
      S hS hdim hst hreg hR x₀
    change Module.finrank Real (curvatureOperatorImageAt g x₀
        ⟨metricRm04At g x₀, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x₀⟩) = 0 ∨
      Module.finrank Real (curvatureOperatorImageAt g x₀
        ⟨metricRm04At g x₀, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x₀⟩) = 1 ∨
      Module.finrank Real (curvatureOperatorImageAt g x₀
        ⟨metricRm04At g x₀, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x₀⟩) = 3 at htri
    rcases htri with hflat | hone | hthree
    · have hflat' : ∀ x, curvatureOperatorEndomorphismAt g x
          ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ = 0 := by
        intro x
        let _ : FiniteDimensional Real (TangentSpace I x [⋀^Fin 2]→L[Real] Real) :=
          (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
            (Module.finBasis Real (TangentSpace I x))).finiteDimensional_of_finite
        have hz := (hrank x).trans hflat
        have hrange : curvatureOperatorImageAt g x
            ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ = ⊥ :=
          Submodule.finrank_eq_zero.mp hz
        apply ContinuousLinearMap.ext
        intro a
        have ha := LinearMap.mem_range_self
          (curvatureOperatorEndomorphismAt g x
            ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩).toLinearMap a
        change curvatureOperatorEndomorphismAt g x
            ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ a ∈
          curvatureOperatorImageAt g x
            ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ at ha
        rw [hrange] at ha
        exact ha
      exact Or.inl ⟨metricScalarAt_eq_zero_of_curvatureOperatorEndomorphismAt_eq_zero
        g x₀ (hflat' x₀), hflat'⟩
    · exact Or.inr ⟨metricScalarAt_pos_of_mem_nonnegativeCone_of_curvatureOperator_rank_one
        hdim g x₀ (hR t ⟨hst.le, le_rfl⟩ x₀) hone,
        fun x => (hrank x).trans hone⟩
    · have hpos := leastCurvatureOperatorEigenvalueAt_pos_of_image_finrank_eq_three
        g x₀ hdim _ (hR t ⟨hst.le, le_rfl⟩ x₀) hthree
      exact False.elim ((ne_of_gt hpos) hzero)
  refine ⟨halts, ?_⟩
  rintro ⟨⟨hflat, _⟩, ⟨hpos, _⟩⟩
  exact (ne_of_gt hpos) hflat

theorem flow_time_slice_global_dichotomy_of_least_eigenvalue_eq_zero_at_later_time
    {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
    [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {s t : ℝ} (hst : s < t) (hreg : Icc s t ⊆ D.regular)
    (hR : ∀ r ∈ Icc s t, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hcomplete : RiemannianMetricComplete (S.family.metric t))
    {x₀ : M} (hzero : leastCurvatureOperatorEigenvalueAt (S.family.metric t) x₀
      ⟨metricRm04At (S.family.metric t) x₀,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x₀⟩ = 0) :
    let g := S.family.metric t
    let flat := metricScalarAt g x₀ = 0 ∧
      (∀ x, curvatureOperatorEndomorphismAt g x
        ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ = 0) ∧
      Geometry.Riemannian.Topology.UniversalCover.HasEuclideanUniversalCover g
    let rankOne := 0 < metricScalarAt g x₀ ∧
      (∀ x, curvatureOperatorImageRank g x = 1) ∧ HasCurvatureSurfaceProductSplitting g
    (flat ∨ rankOne) ∧ ¬(flat ∧ rankOne) := by
  intro g flat rankOne
  have hdim : Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  have halts : flat ∨ rankOne := by
    rcases flow_time_slice_global_trichotomy_at_later_time S hS hst hreg hR hcomplete with
      ⟨hflat, hcover⟩ | ⟨hrank, hsplit⟩ | ⟨hrank, _⟩
    · exact Or.inl ⟨metricScalarAt_eq_zero_of_curvatureOperatorEndomorphismAt_eq_zero
        g x₀ (hflat x₀), hflat, hcover⟩
    · exact Or.inr ⟨metricScalarAt_pos_of_mem_nonnegativeCone_of_curvatureOperator_rank_one
        hdim g x₀ (hR t ⟨hst.le, le_rfl⟩ x₀) (hrank x₀), hrank, hsplit⟩
    · have hpos := leastCurvatureOperatorEigenvalueAt_pos_of_image_finrank_eq_three
        g x₀ hdim _ (hR t ⟨hst.le, le_rfl⟩ x₀) (hrank x₀)
      exact False.elim ((ne_of_gt hpos) hzero)
  refine ⟨halts, ?_⟩
  rintro ⟨⟨hflat, _⟩, ⟨hpos, _⟩⟩
  exact (ne_of_gt hpos) hflat

theorem flow_time_slice_dichotomy_of_sectionalCurvature_eq_zero_at_later_time
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank Real E = 3)
    {s t : Real} (hst : s < t) (hreg : Icc s t ⊆ D.regular)
    (hR : ∀ r ∈ Icc s t, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {x₀ : M} (v w : TangentSpace I x₀) (hvw : LinearIndependent Real ![v, w])
    (hzero : Geometry.Riemannian.sectionalCurvature (S.family.metric t) x₀ v w = 0) :
    let g := S.family.metric t
    let flat := metricScalarAt g x₀ = 0 ∧ ∀ x, curvatureOperatorEndomorphismAt g x
      ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ = 0
    let rankOne := 0 < metricScalarAt g x₀ ∧ ∀ x, Module.finrank Real
      (curvatureOperatorImageAt g x
        ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩) = 1
    (flat ∨ rankOne) ∧ ¬(flat ∧ rankOne) := by
  exact flow_time_slice_dichotomy_of_least_eigenvalue_eq_zero_at_later_time
    S hS hdim hst hreg hR
    (leastCurvatureOperatorEigenvalueAt_eq_zero_of_sectionalCurvature_eq_zero
      (S.family.metric t) x₀ hdim (hR t ⟨hst.le, le_rfl⟩ x₀) v w hvw hzero)

theorem flow_time_slice_global_dichotomy_of_sectionalCurvature_eq_zero_at_later_time
    {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
    [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {s t : ℝ} (hst : s < t) (hreg : Icc s t ⊆ D.regular)
    (hR : ∀ r ∈ Icc s t, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hcomplete : RiemannianMetricComplete (S.family.metric t))
    {x₀ : M} (v w : TangentSpace I x₀) (hvw : LinearIndependent Real ![v, w])
    (hzero : Geometry.Riemannian.sectionalCurvature (S.family.metric t) x₀ v w = 0) :
    let g := S.family.metric t
    let flat := metricScalarAt g x₀ = 0 ∧
      (∀ x, curvatureOperatorEndomorphismAt g x
        ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ = 0) ∧
      Geometry.Riemannian.Topology.UniversalCover.HasEuclideanUniversalCover g
    let rankOne := 0 < metricScalarAt g x₀ ∧
      (∀ x, curvatureOperatorImageRank g x = 1) ∧ HasCurvatureSurfaceProductSplitting g
    (flat ∨ rankOne) ∧ ¬(flat ∧ rankOne) := by
  have hdim : Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  exact flow_time_slice_global_dichotomy_of_least_eigenvalue_eq_zero_at_later_time
    S hS hst hreg hR hcomplete
    (leastCurvatureOperatorEigenvalueAt_eq_zero_of_sectionalCurvature_eq_zero
      (S.family.metric t) x₀ hdim (hR t ⟨hst.le, le_rfl⟩ x₀) v w hvw hzero)

end DifferentialGeometry.PDE.RicciFlow.DimensionThree
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/CurvatureTrichotomy.lean ======
