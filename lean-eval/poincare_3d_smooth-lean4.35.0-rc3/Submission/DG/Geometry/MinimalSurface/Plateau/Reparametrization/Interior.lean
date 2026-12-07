-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Coordinates/Isothermal/Disk.lean, DifferentialGeometry/Geometry/Coordinates/Isothermal/PullbackConductivity.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Reparametrization/RegularizedMetric.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Reparametrization/ConductivityStream.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Reparametrization/EnergyTransport.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Reparametrization/Interior.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Complex.RiemannMapping.DiskCoordinates
import Submission.DG.Geometry.Coordinates.Isothermal.PullbackBeltrami
import Submission.DG.Analysis.Elliptic.Planar.Conductivity.StreamFunction
import Submission.DG.Analysis.Elliptic.Euclidean.Regularity.SmoothRepresentative
import Submission.DG.External.DeGiorgi.WeakFormulation.ExistenceTheory
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Classical
import Submission.DG.Analysis.Elliptic.Planar.Conductivity.Univalent
import Submission.DG.Geometry.MinimalSurface.Plateau.SmoothExtension
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Function.Jacobian
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskDifferential
import Submission.DG.Geometry.Measure.Area.Reparametrization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Coordinates/Isothermal/Disk.lean ======
section


section

noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold

namespace DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_normalized_conformal_inverse_regularized_metric
    (g : SmoothRiemannianMetric I M) (q : ℂ → M) (Ω : TopologicalSpace.Opens ℂ)
    (h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Ω) {δ : ℝ} (hδ : 0 < δ)
    (hinner : ∀ (x : Ω) (ξ ζ : ℂ), h.inner x ξ ζ =
      pullbackMetricCoefficients g q x.1 ξ ζ + δ * inner ℝ ξ ζ)
    {r : ℝ} (hr : 1 < r) (hD : Metric.closedBall (0 : ℂ) 1 ⊆ Ω)
    {W : ℂ → ℂ} (hW : ContDiffOn ℝ ∞ W (Metric.ball (0 : ℂ) r))
    (hi : InjOn W (Metric.ball (0 : ℂ) r))
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) r, (fderiv ℝ W z).toLinearMap.det ≠ 0)
    (hBel : ∀ z ∈ Metric.ball (0 : ℂ) r, complexAntilinearPart (fderiv ℝ W z) =
      pullbackBeltramiCoefficient g q δ z * complexLinearPart (fderiv ℝ W z)) :
    ∃ (e f ψ : OpenPartialHomeomorph ℂ ℂ),
      e.source = Metric.ball (0 : ℂ) r ∧ e.target = W '' Metric.ball (0 : ℂ) r ∧
      (e : ℂ → ℂ) = W ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      f.source = W '' Metric.ball (0 : ℂ) 1 ∧ f.target = Metric.ball (0 : ℂ) 1 ∧
      DifferentiableOn ℂ f f.source ∧ DifferentiableOn ℂ f.symm f.target ∧
      (∀ z ∈ f.source, deriv f z ≠ 0) ∧
      ψ.source = Metric.ball (0 : ℂ) 1 ∧ ψ.target = Metric.ball (0 : ℂ) 1 ∧
      ψ 0 = 0 ∧ ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      (∀ z, ψ z = f (W z)) ∧ (∀ z, ψ.symm z = e.symm (f.symm z)) ∧
      ∃ hψΩ : MapsTo ψ.symm ψ.target Ω,
        ∀ (z : ℂ) (hz : z ∈ ψ.target), ∃ lam : ℝ, 0 < lam ∧ ∀ ξ : ℂ,
          h.inner ⟨ψ.symm z, hψΩ hz⟩
            (fderiv ℝ ψ.symm z ξ) (fderiv ℝ ψ.symm z ξ) = lam * Complex.normSq ξ := by
  obtain ⟨e, f, ψ, hes, het, heW, he, hei, hfs, hft, _, hf, hfi, hfd,
    hψs, hψt, hψ0, hψ, hψi, hψeq, hψieq⟩ := exists_normalized_smooth_disk_coordinate hr hW hi hd
  have hsrc : ψ.source ⊆ Ω := by rw [hψs]; exact Metric.ball_subset_closedBall.trans hD
  have hψΩ : MapsTo ψ.symm ψ.target Ω := fun z hz => hsrc (ψ.map_target hz)
  have hψBel (z : ℂ) (hz : z ∈ ψ.source) :
      complexAntilinearPart (fderiv ℝ ψ z) =
        pullbackBeltramiCoefficient g q δ z * complexLinearPart (fderiv ℝ ψ z) := by
    have hzD : z ∈ Metric.ball (0 : ℂ) 1 := hψs ▸ hz
    have hzr : z ∈ Metric.ball (0 : ℂ) r := Metric.ball_subset_ball hr.le hzD
    have hWz : W z ∈ f.source := by rw [hfs]; exact mem_image_of_mem W hzD
    have heq : (ψ : ℂ → ℂ) = fun z => f (W z) := funext hψeq
    rw [heq]
    exact beltrami_fderiv_comp_holomorphic
      ((hW.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hzr))
      (hf.differentiableAt (f.open_source.mem_nhds hWz)) (hBel z hzr)
  refine ⟨e, f, ψ, hes, het, heW, he, hei, hfs, hft, hf, hfi, hfd,
    hψs, hψt, hψ0, hψ, hψi, hψeq, hψieq, hψΩ, ?_⟩
  exact exists_conformal_inverse_of_regularized_metric_beltrami g q Ω h hδ hinner ψ hsrc
    (hψ.differentiableOn (by simp)) (hψi.differentiableOn (by simp)) hψBel

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Coordinates/Isothermal/Disk.lean ======

-- ====== begin DifferentialGeometry/Geometry/Coordinates/Isothermal/PullbackConductivity.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory Manifold
open scoped ContDiff Topology Manifold ENNReal

namespace DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin 2)

def pullbackConductivity (g : SmoothRiemannianMetric I M) (q : ℂ → M) (δ : ℝ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  planarConductivity (pullbackMetricCoefficients g q z 1 1 + δ)
    (pullbackMetricCoefficients g q z Complex.I Complex.I + δ)
    (pullbackMetricCoefficients g q z 1 Complex.I)

theorem pullbackConductivity_posDef
    (g : SmoothRiemannianMetric I M) (q : ℂ → M) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    (pullbackConductivity g q δ z).PosDef :=
  planarConductivity_posDef
    (add_pos_of_nonneg_of_pos (metric_inner_self_nonneg g (q z) _) hδ)
    (regularized_pullback_gram_pos g q hδ z)

theorem contDiffOn_pullbackConductivity
    (g : SmoothRiemannianMetric I M) {q : ℂ → M} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ q Ω) {δ : ℝ} (hδ : 0 < δ) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => pullbackConductivity g q δ z i j) Ω := by
  have hA := contDiffOn_pullback_metric_coefficients g hΩ hq
  exact contDiffOn_planarConductivity
    (((hA.clm_apply contDiffOn_const).clm_apply contDiffOn_const).add contDiffOn_const)
    (((hA.clm_apply contDiffOn_const).clm_apply contDiffOn_const).add contDiffOn_const)
    ((hA.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
    (fun z _ => regularized_pullback_gram_pos g q hδ z) i j

theorem exists_smoothEllipticBilinearForm_pullbackConductivity
    (g : SmoothRiemannianMetric I M) {q : ℂ → M} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ q Ω) {δ : ℝ} (hδ : 0 < δ)
    {c : ℂ} {R : ℝ} (hball : Metric.closedBall c R ⊆ Ω) :
    ∃ B : SmoothEllipticBilinearForm 2 (univ : Set V),
      (∀ x ∈ Metric.closedBall (Complex.orthonormalBasisOneI.repr c) R,
        B.a x = pullbackConductivity g q δ (Complex.orthonormalBasisOneI.repr.symm x)) ∧
      (∀ x, (B.a x).PosDef) ∧ B.c = 0 := by
  let e := Complex.orthonormalBasisOneI.repr
  let S := e.symm ⁻¹' Ω
  have hS : IsOpen S := hΩ.preimage e.symm.continuous
  have hsub : Metric.closedBall (e c) R ⊆ S := by
    intro x hx
    apply hball
    simpa only [Metric.mem_closedBall, ← e.symm.dist_map,
      LinearIsometryEquiv.symm_apply_apply] using hx
  exact exists_smoothEllipticBilinearForm_extension hS (isCompact_closedBall _ _) hsub
    (fun x => pullbackConductivity g q δ (e.symm x))
    (fun i j => (contDiffOn_pullbackConductivity g hΩ hq hδ i j).comp
      e.symm.toContinuousLinearEquiv.contDiff.contDiffOn (fun x hx => hx))
    (fun x _ => pullbackConductivity_posDef g q hδ (e.symm x))

theorem exists_dirichlet_solution_pullbackConductivity
    (g : SmoothRiemannianMetric I M) {q : ℂ → M} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ q Ω) {δ : ℝ} (hδ : 0 < δ)
    {c : ℂ} {R : ℝ} (hball : Metric.closedBall c R ⊆ Ω) :
    ∃ (B : SmoothEllipticBilinearForm 2 (univ : Set V))
      (A : DeGiorgi.EllipticCoeff 2 (Metric.ball (Complex.orthonormalBasisOneI.repr c) R))
      (u : V → ℝ), A.a = B.a ∧ B.c = 0 ∧
      (∀ x ∈ Metric.closedBall (Complex.orthonormalBasisOneI.repr c) R,
        A.a x = pullbackConductivity g q δ (Complex.orthonormalBasisOneI.repr.symm x)) ∧
      DeGiorgi.IsHomogeneousWeakSolution A u ∧
      DeGiorgi.MemW01p 2 (fun x => u x - x 0)
        (Metric.ball (Complex.orthonormalBasisOneI.repr c) R) := by
  obtain ⟨B, hB, hBp, hBc⟩ := exists_smoothEllipticBilinearForm_pullbackConductivity
    g hΩ hq hδ hball
  obtain ⟨A, hA⟩ := ellipticCoeff_of_continuous_posDef_on_compact
    Metric.isOpen_ball.measurableSet Metric.ball_subset_closedBall
    (isCompact_closedBall (Complex.orthonormalBasisOneI.repr c) R)
    B.a (fun i j => (B.smooth_a i j).continuous.measurable)
    (fun i j => (B.smooth_a i j).continuous.continuousOn) (fun x _ => hBp x)
  obtain ⟨hw, _⟩ := exists_memW1pWitness_of_contDiffOn_closedBall isOpen_univ
    ((contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).contDiffOn)
    (subset_univ (Metric.closedBall (Complex.orthonormalBasisOneI.repr c) R)) 2
  obtain ⟨u, hu, htrace⟩ := DeGiorgi.aHarmonic_replacement_exists (by norm_num)
    Metric.isOpen_ball (Metric.isBounded_ball) A hw.memW1p
  exact ⟨B, A, u, hA, hBc, fun x hx => (congrFun hA x).trans (hB x hx), hu, htrace⟩

end DifferentialGeometry.Geometry

end

end

section

noncomputable section
open Set Filter MeasureTheory Manifold
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem exists_dirichlet_stream_pullbackConductivity
    (g : SmoothRiemannianMetric I M) {q : ℂ → M} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ q Ω) {δ : ℝ} (hδ : 0 < δ)
    {c : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hball : Metric.closedBall c R ⊆ Ω) :
    ∃ (B : SmoothEllipticBilinearForm 2 (univ : Set V))
      (A : DeGiorgi.EllipticCoeff 2 (Metric.ball (Complex.orthonormalBasisOneI.repr c) R))
      (u v s : V → ℝ), A.a = B.a ∧ B.c = 0 ∧
      (∀ x ∈ Metric.closedBall (Complex.orthonormalBasisOneI.repr c) R,
        A.a x = pullbackConductivity g q δ (Complex.orthonormalBasisOneI.repr.symm x)) ∧
      DeGiorgi.IsHomogeneousWeakSolution A u ∧
      DeGiorgi.MemW01p 2 (fun x => u x - x 0)
        (Metric.ball (Complex.orthonormalBasisOneI.repr c) R) ∧
      ContDiffOn ℝ ∞ v (Metric.ball (Complex.orthonormalBasisOneI.repr c) r) ∧
      ContDiffOn ℝ ∞ s (Metric.ball (Complex.orthonormalBasisOneI.repr c) r) ∧
      u =ᵐ[volume.restrict (Metric.ball (Complex.orthonormalBasisOneI.repr c) r)] v ∧
      (∀ x ∈ Metric.ball (Complex.orthonormalBasisOneI.repr c) r,
        HasFDerivAt s
          (planarFluxForm (fun y => DeGiorgi.matMulE (A.a y) (DeGiorgi.smoothGradField v y)) x) x) ∧
      ∀ z ∈ Metric.ball c r,
        complexAntilinearPart (fderiv ℝ (fun w =>
          (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
            (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z) =
          pullbackBeltramiCoefficient g q δ z * complexLinearPart (fderiv ℝ (fun w =>
            (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
              (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z) := by
  obtain ⟨B, A, u, hAB, hBc, hA, hu, htrace⟩ :=
    exists_dirichlet_solution_pullbackConductivity g hΩ hq hδ hball
  obtain ⟨v, s, hv, hs, huv, _, hds⟩ :=
    (DeGiorgi.isHomogeneousWeakSolution_isSolution hu).exists_smooth_representative_stream_function
      Metric.isOpen_ball B (fun x _ => congrFun hAB x) hr (Metric.closedBall_subset_ball hrR)
  refine ⟨B, A, u, v, s, hAB, hBc, hA, hu, htrace, hv, hs, huv, hds, ?_⟩
  intro z hz
  let e := Complex.orthonormalBasisOneI.repr
  have hzr : e z ∈ Metric.ball (e c) r := by simpa only [Metric.mem_ball, e.dist_map] using hz
  have hzR : e z ∈ Metric.closedBall (e c) R :=
    Metric.ball_subset_closedBall ((Metric.ball_subset_ball hrR.le) hzr)
  have heq := hA (e z) hzR
  rw [LinearIsometryEquiv.symm_apply_apply] at heq
  have hdsz := hds (e z) hzr
  have heqform : planarFluxForm
      (fun y => DeGiorgi.matMulE (A.a y) (DeGiorgi.smoothGradField v y)) (e z) =
      planarFluxForm
        (fun y => DeGiorgi.matMulE (pullbackConductivity g q δ z)
          (DeGiorgi.smoothGradField v y)) (e z) := by
    simp only [planarFluxForm, heq]
  rw [heqform] at hdsz
  exact beltrami_fderiv_of_conductivity_stream
    (add_pos_of_nonneg_of_pos (metric_inner_self_nonneg g (q z) _) hδ)
    (regularized_pullback_gram_pos g q hδ z)
    ((hv.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hzr)) hdsz

end DifferentialGeometry.Geometry

end

end

section

noncomputable section
open Set Filter MeasureTheory Manifold
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem det_pullbackConductivity
    (g : SmoothRiemannianMetric I M) (q : ℂ → M) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    (pullbackConductivity g q δ z).det = 1 :=
  det_planarConductivity (regularized_pullback_gram_pos g q hδ z)

theorem exists_positive_jacobian_dirichlet_stream_pullbackConductivity
    (g : SmoothRiemannianMetric I M) {q : ℂ → M} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ q Ω) {δ : ℝ} (hδ : 0 < δ)
    {R : ℝ} (hR : 0 < R) (hball : Metric.closedBall (0 : ℂ) R ⊆ Ω) :
    ∃ (B : SmoothEllipticBilinearForm 2 (univ : Set V))
      (A : DeGiorgi.EllipticCoeff 2 (Metric.ball (0 : V) R)) (u v s : V → ℝ),
      A.a = B.a ∧ B.c = 0 ∧
      (∀ x ∈ Metric.closedBall (0 : V) R,
        A.a x = pullbackConductivity g q δ (Complex.orthonormalBasisOneI.repr.symm x)) ∧
      DeGiorgi.IsHomogeneousWeakSolution A u ∧
      DeGiorgi.MemH01 (fun x => u x - x 0) (Metric.ball (0 : V) R) ∧
      ContDiffOn ℝ ∞ v (Metric.ball (0 : V) R) ∧
      ContDiffOn ℝ ∞ s (Metric.ball (0 : V) R) ∧
      ContinuousOn v (Metric.closedBall (0 : V) R) ∧
      u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v ∧
      (∀ x ∈ Metric.sphere (0 : V) R, v x = x 0) ∧
      (∀ x ∈ Metric.ball (0 : V) R, fderiv ℝ v x ≠ 0) ∧
      (∀ x ∈ Metric.ball (0 : V) R,
        HasFDerivAt s (planarFluxForm (fun y => DeGiorgi.matMulE (A.a y)
          (DeGiorgi.smoothGradField v y)) x) x) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R,
        0 < (fderiv ℝ (fun w => (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
          (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z).toLinearMap.det := by
  have hproducer := exists_dirichlet_solution_pullbackConductivity g hΩ hq hδ hball
  have hz : Complex.orthonormalBasisOneI.repr (0 : ℂ) = 0 := map_zero _
  rw [hz] at hproducer
  obtain ⟨B, A, u, hAB, hBc, hA, hu, ht⟩ := hproducer
  have heq : EqOn A.a B.a (Metric.ball (0 : V) R) := fun x _ => congrFun hAB x
  have hdet (x : V) (hx : x ∈ Metric.ball (0 : V) R) : (A.a x).det = 1 := by
    rw [hA x (Metric.ball_subset_closedBall hx)]
    exact det_pullbackConductivity g q hδ _
  have hsol := DeGiorgi.isHomogeneousWeakSolution_isSolution hu
  obtain ⟨v, hv, hc, huv, hbd, hn⟩ :=
    hsol.exists_continuous_noncritical_coordinate_representative hR B heq hdet ht
  obtain ⟨s, hs, hds⟩ := exists_smooth_stream_of_smooth_representative
    Metric.isOpen_ball (convex_ball (0 : V) R) hsol B heq hv huv
  exact ⟨B, A, u, v, s, hAB, hBc, hA, hu, ht, hv, hs, hc, huv, hbd, hn, hds,
    hsol.det_fderiv_pos_of_coordinate_boundary_stream hR B heq hdet hc huv hbd hds⟩

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Coordinates/Isothermal/PullbackConductivity.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Reparametrization/RegularizedMetric.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem SmoothDiskExtension.exists_regularized_pullback_metric_area_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {q : C(closedDisk, M)} {Q : ℂ → M} (hQ : SmoothDiskExtension (E := E) q Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : TopologicalSpace.Opens ℂ) (δ : ℝ)
      (h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Ω),
      Metric.closedBall (0 : ℂ) 1 ⊆ Ω ∧ 0 < δ ∧
      (∀ (x : Ω) (v w : ℂ), h.inner x v w =
        pullbackMetricCoefficients g Q x.1 v w + δ * inner ℝ v w) ∧
      (∀ (x : Ω) (v : ℂ), δ * ‖v‖ ^ 2 ≤ h.inner x v v) ∧
      (∫ z in Metric.closedBall (0 : ℂ) 1, regularizedPullbackAreaDensity g Q δ z) <
        riemannianDiskArea g q + ε := by
  obtain ⟨heq, N, hN, hDN, hQs⟩ := hQ
  let Ω : TopologicalSpace.Opens ℂ := ⟨N, hN⟩
  obtain ⟨δ, h, hδ, hinner, hbound, harea⟩ :=
    exists_regularized_pullback_disk_metric_area_lt g Ω hQs hDN hε
  have hid := riemannianDiskArea_eq_of_extension g q Q heq
  exact ⟨Ω, δ, h, hDN, hδ, hinner, hbound, by simpa only [hid] using harea⟩

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Reparametrization/RegularizedMetric.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Reparametrization/ConductivityStream.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Topology
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem SmoothDiskExtension.exists_regularized_metric_dirichlet_stream
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {q : C(closedDisk, M)} {Q : ℂ → M} (hQ : SmoothDiskExtension (E := E) q Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : TopologicalSpace.Opens ℂ) (δ r R : ℝ)
      (h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Ω)
      (B : SmoothEllipticBilinearForm 2 (univ : Set V))
      (A : DeGiorgi.EllipticCoeff 2 (Metric.ball (0 : V) R)) (u v s : V → ℝ),
      0 < δ ∧ 1 < r ∧ r < R ∧ Metric.closedBall (0 : ℂ) R ⊆ Ω ∧
      (∀ (x : Ω) (ξ ζ : ℂ), h.inner x ξ ζ =
        pullbackMetricCoefficients g Q x.1 ξ ζ + δ * inner ℝ ξ ζ) ∧
      (∀ (x : Ω) (ξ : ℂ), δ * ‖ξ‖ ^ 2 ≤ h.inner x ξ ξ) ∧
      (∫ z in Metric.closedBall (0 : ℂ) 1, regularizedPullbackAreaDensity g Q δ z) <
        riemannianDiskArea g q + ε ∧
      A.a = B.a ∧ B.c = 0 ∧
      (∀ x ∈ Metric.closedBall (0 : V) R,
        A.a x = pullbackConductivity g Q δ (Complex.orthonormalBasisOneI.repr.symm x)) ∧
      DeGiorgi.IsHomogeneousWeakSolution A u ∧
      DeGiorgi.MemW01p 2 (fun x => u x - x 0) (Metric.ball (0 : V) R) ∧
      ContDiffOn ℝ ∞ v (Metric.ball (0 : V) r) ∧
      ContDiffOn ℝ ∞ s (Metric.ball (0 : V) r) ∧
      u =ᵐ[volume.restrict (Metric.ball (0 : V) r)] v ∧
      (∀ x ∈ Metric.ball (0 : V) r,
        HasFDerivAt s
          (planarFluxForm (fun y => DeGiorgi.matMulE (A.a y) (DeGiorgi.smoothGradField v y)) x) x) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r,
        complexAntilinearPart (fderiv ℝ (fun w =>
          (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
            (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z) =
          pullbackBeltramiCoefficient g Q δ z * complexLinearPart (fderiv ℝ (fun w =>
            (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
              (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z) := by
  obtain ⟨heq, N, hN, hDN, hQs⟩ := hQ
  let Ω : TopologicalSpace.Opens ℂ := ⟨N, hN⟩
  obtain ⟨δ, h, hδ, hinner, hbound, harea⟩ :=
    exists_regularized_pullback_disk_metric_area_lt g Ω hQs hDN hε
  obtain ⟨η, hη, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hN hDN
  have hball : Metric.closedBall (0 : ℂ) (η + 1) ⊆ N := by
    simpa only [cthickening_closedBall hη.le (zero_le_one' ℝ)] using hsub
  have hr : 0 < η / 2 + 1 := by positivity
  have hrR : η / 2 + 1 < η + 1 := by linarith
  have hh := exists_dirichlet_stream_pullbackConductivity g hN hQs hδ hr hrR hball
  have hz : Complex.orthonormalBasisOneI.repr (0 : ℂ) = 0 := map_zero _
  rw [hz] at hh
  obtain ⟨B, A, u, v, s, hAB, hBc, hA, hu, ht, hv, hs, huv, hds, hBel⟩ := hh
  refine ⟨Ω, δ, η / 2 + 1, η + 1, h, B, A, u, v, s, hδ, by linarith,
    hrR, hball, hinner, hbound, ?_, hAB, hBc, hA, hu, ht, hv, hs, huv, hds, hBel⟩
  simpa only [riemannianDiskArea_eq_of_extension g q Q heq] using harea

end DifferentialGeometry.Geometry

end

end

section

noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Topology
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem SmoothDiskExtension.exists_regularized_metric_positive_jacobian_stream
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {q : C(closedDisk, M)} {Q : ℂ → M} (hQ : SmoothDiskExtension (E := E) q Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : TopologicalSpace.Opens ℂ) (δ r R : ℝ)
      (h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Ω)
      (B : SmoothEllipticBilinearForm 2 (univ : Set V))
      (A : DeGiorgi.EllipticCoeff 2 (Metric.ball (0 : V) R)) (u v s : V → ℝ),
      0 < δ ∧ 1 < r ∧ r < R ∧ Metric.closedBall (0 : ℂ) R ⊆ Ω ∧
      (∀ (x : Ω) (ξ ζ : ℂ), h.inner x ξ ζ =
        pullbackMetricCoefficients g Q x.1 ξ ζ + δ * inner ℝ ξ ζ) ∧
      (∀ (x : Ω) (ξ : ℂ), δ * ‖ξ‖ ^ 2 ≤ h.inner x ξ ξ) ∧
      (∫ z in Metric.closedBall (0 : ℂ) 1, regularizedPullbackAreaDensity g Q δ z) <
        riemannianDiskArea g q + ε ∧
      A.a = B.a ∧ B.c = 0 ∧
      (∀ x ∈ Metric.closedBall (0 : V) R,
        A.a x = pullbackConductivity g Q δ (Complex.orthonormalBasisOneI.repr.symm x)) ∧
      DeGiorgi.IsHomogeneousWeakSolution A u ∧
      DeGiorgi.MemW01p 2 (fun x => u x - x 0) (Metric.ball (0 : V) R) ∧
      ContDiffOn ℝ ∞ v (Metric.ball (0 : V) r) ∧
      ContDiffOn ℝ ∞ s (Metric.ball (0 : V) r) ∧
      u =ᵐ[volume.restrict (Metric.ball (0 : V) r)] v ∧
      (∀ x ∈ Metric.ball (0 : V) r,
        HasFDerivAt s
          (planarFluxForm (fun y => DeGiorgi.matMulE (A.a y) (DeGiorgi.smoothGradField v y)) x) x) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r,
        0 < (fderiv ℝ (fun w =>
          (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
            (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z).toLinearMap.det) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r,
        complexAntilinearPart (fderiv ℝ (fun w =>
          (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
            (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z) =
          pullbackBeltramiCoefficient g Q δ z * complexLinearPart (fderiv ℝ (fun w =>
            (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
              (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z) := by
  obtain ⟨Ω, δ, r, R, h, B, A, u, v, s, hδ, hr, hrR, hball,
    hinner, hbound, harea, hAB, hBc, hA, hu, ht, hv, hs, huv, hds, hBel⟩ :=
    hQ.exists_regularized_metric_dirichlet_stream g hε
  have hdet (x : V) (hx : x ∈ Metric.ball (0 : V) R) : (A.a x).det = 1 := by
    rw [hA x (Metric.ball_subset_closedBall hx)]
    exact det_pullbackConductivity g Q hδ _
  have hsol := DeGiorgi.isHomogeneousWeakSolution_isSolution hu
  have hJ := hsol.det_fderiv_pos_of_coordinate_trace_stream (zero_lt_one.trans hr) hrR.le B
      (fun x _ => congrFun hAB x) hdet ht hv.continuousOn huv hds
  exact ⟨Ω, δ, r, R, h, B, A, u, v, s, hδ, hr, hrR, hball, hinner, hbound, harea,
    hAB, hBc, hA, hu, ht, hv, hs, huv, hds, hJ, hBel⟩

end DifferentialGeometry.Geometry

end

end

section

noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Topology
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem SmoothDiskExtension.exists_regularized_metric_injective_stream
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {q : C(closedDisk, M)} {Q : ℂ → M} (hQ : SmoothDiskExtension (E := E) q Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : TopologicalSpace.Opens ℂ) (δ r R : ℝ)
      (h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Ω)
      (B : SmoothEllipticBilinearForm 2 (univ : Set V))
      (A : DeGiorgi.EllipticCoeff 2 (Metric.ball (0 : V) R)) (u v s : V → ℝ),
      0 < δ ∧ 1 < r ∧ r < R ∧ Metric.closedBall (0 : ℂ) R ⊆ Ω ∧
      (∀ (x : Ω) (ξ ζ : ℂ), h.inner x ξ ζ =
        pullbackMetricCoefficients g Q x.1 ξ ζ + δ * inner ℝ ξ ζ) ∧
      (∀ (x : Ω) (ξ : ℂ), δ * ‖ξ‖ ^ 2 ≤ h.inner x ξ ξ) ∧
      (∫ z in Metric.closedBall (0 : ℂ) 1, regularizedPullbackAreaDensity g Q δ z) <
        riemannianDiskArea g q + ε ∧
      A.a = B.a ∧ B.c = 0 ∧
      (∀ x ∈ Metric.closedBall (0 : V) R,
        A.a x = pullbackConductivity g Q δ (Complex.orthonormalBasisOneI.repr.symm x)) ∧
      DeGiorgi.IsHomogeneousWeakSolution A u ∧
      DeGiorgi.MemW01p 2 (fun x => u x - x 0) (Metric.ball (0 : V) R) ∧
      ContDiffOn ℝ ∞ v (Metric.ball (0 : V) r) ∧
      ContDiffOn ℝ ∞ s (Metric.ball (0 : V) r) ∧
      u =ᵐ[volume.restrict (Metric.ball (0 : V) r)] v ∧
      (∀ x ∈ Metric.ball (0 : V) r,
        HasFDerivAt s
          (planarFluxForm (fun y => DeGiorgi.matMulE (A.a y) (DeGiorgi.smoothGradField v y)) x) x) ∧
      InjOn (fun w => (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
        (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) (Metric.ball (0 : ℂ) r) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r,
        0 < (fderiv ℝ (fun w =>
          (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
            (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z).toLinearMap.det) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r,
        complexAntilinearPart (fderiv ℝ (fun w =>
          (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
            (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z) =
          pullbackBeltramiCoefficient g Q δ z * complexLinearPart (fderiv ℝ (fun w =>
            (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
              (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z) := by
  obtain ⟨Ω, δ, r, R, h, B, A, u, v, s, hδ, hr, hrR, hball,
    hinner, hbound, harea, hAB, hBc, hA, hu, ht, hv, hs, huv, hds, hJ, hBel⟩ :=
    hQ.exists_regularized_metric_positive_jacobian_stream g hε
  have hdet (x : V) (hx : x ∈ Metric.ball (0 : V) R) : (A.a x).det = 1 := by
    rw [hA x (Metric.ball_subset_closedBall hx)]
    exact det_pullbackConductivity g Q hδ _
  have hsol := DeGiorgi.isHomogeneousWeakSolution_isSolution hu
  have hinj := hsol.injOn_complex_stream_of_coordinate_trace (zero_lt_one.trans hr) hrR.le B
    (fun x _ => congrFun hAB x) hdet ht hv.continuousOn huv hds
  exact ⟨Ω, δ, r, R, h, B, A, u, v, s, hδ, hr, hrR, hball, hinner, hbound, harea,
    hAB, hBc, hA, hu, ht, hv, hs, huv, hds, hinj, hJ, hBel⟩

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Reparametrization/ConductivityStream.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Reparametrization/EnergyTransport.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem energy_comp_le_regularized_area
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Q : ℂ → M}
    (Ω : TopologicalSpace.Opens ℂ) (h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Ω)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (heq : ∀ (x : Ω) (v w : ℂ), h.inner x v w =
      pullbackMetricCoefficients g Q x.1 v w + δ * inner ℝ v w)
    {φ : ℂ → ℂ} {z : ℂ} (hz : φ z ∈ Ω)
    (hQ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q (φ z))
    (hφ : DifferentiableAt ℝ φ z)
    (hc : ∃ c : ℝ, ∀ v : ℂ,
      h.inner ⟨φ z, hz⟩ (fderiv ℝ φ z v) (fderiv ℝ φ z v) = c * Complex.normSq v) :
    diskMapEnergyDensity g (Q ∘ φ) z ≤
      |(fderiv ℝ φ z).toLinearMap.det| * regularizedPullbackAreaDensity g Q δ (φ z) := by
  obtain ⟨c, hc⟩ := hc
  let x : Ω := ⟨φ z, hz⟩
  let A := fderiv ℝ φ z
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := h.inner x
  have h1 := hc 1
  rw [Complex.normSq_one, mul_one] at h1
  change B (A 1) (A 1) = c at h1
  have hI := hc Complex.I
  rw [Complex.normSq_I, mul_one] at hI
  change B (A Complex.I) (A Complex.I) = c at hI
  have horth : B (A 1) (A Complex.I) = 0 := by
    have hsum := hc (1 + Complex.I)
    change B (A (1 + Complex.I)) (A (1 + Complex.I)) = _ at hsum
    simp only [map_add, _root_.add_apply] at hsum
    have hs : B (A Complex.I) (A 1) = B (A 1) (A Complex.I) := h.symm x _ _
    rw [hs, h1, hI] at hsum
    norm_num [Complex.normSq_apply] at hsum
    linarith
  have harea : c = |A.toLinearMap.det| * regularizedPullbackAreaDensity g Q δ (φ z) := by
    have hj := tangentTwoJacobian_of_conformal h horth (h1.trans hI.symm)
    have hf := tangentTwoJacobian_comp_complex h (x := x) (ContinuousLinearMap.id ℝ ℂ) A
    change tangentTwoJacobian h (A 1) (A Complex.I) =
      |A.toLinearMap.det| * tangentTwoJacobian h (1 : ℂ) Complex.I at hf
    rw [hj] at hf
    change B (A 1) (A 1) = _ at hf
    rw [h1] at hf
    rw [regularizedPullbackAreaDensity_eq_sqrt_metric_gram g Ω h δ heq x]
    exact hf
  have hbound (v : ℂ) : pullbackMetricCoefficients g Q (φ z) (A v) (A v) ≤
      h.inner x (A v) (A v) := by
    rw [heq]
    exact le_add_of_nonneg_right (mul_nonneg hδ (real_inner_self_nonneg))
  have hchain : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (Q ∘ φ) z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q (φ z)).comp A := by
    rw [mfderiv_comp z hQ hφ.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  have henergy : diskMapEnergyDensity g (Q ∘ φ) z =
      (pullbackMetricCoefficients g Q (φ z) (A 1) (A 1) +
        pullbackMetricCoefficients g Q (φ z) (A Complex.I) (A Complex.I)) / 2 := by
    simp only [diskMapEnergyDensity, diskMapPartial, hchain,
      pullbackMetricCoefficients_apply, Function.comp_apply]
    rfl
  rw [henergy, ← harea]
  have hb1 := hbound 1
  have hbI := hbound Complex.I
  change _ ≤ B (A 1) (A 1) at hb1
  change _ ≤ B (A Complex.I) (A Complex.I) at hbI
  rw [h1] at hb1
  rw [hI] at hbI
  linarith

theorem integral_diskMapEnergyDensity_comp_le_regularizedPullbackAreaDensity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Q : ℂ → M}
    (Ω : TopologicalSpace.Opens ℂ) (h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Ω)
    (hD : Metric.closedBall (0 : ℂ) 1 ⊆ Ω)
    (hQ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 Q Ω)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (heq : ∀ (x : Ω) (v w : ℂ), h.inner x v w =
      pullbackMetricCoefficients g Q x.1 v w + δ * inner ℝ v w)
    {φ : ℂ → ℂ} (hφ : ContDiffOn ℝ 1 φ (Metric.ball 0 1))
    (hbij : BijOn φ (Metric.ball 0 1) (Metric.ball 0 1))
    (hc : ∀ z (hz : z ∈ Metric.ball (0 : ℂ) 1), ∃ c : ℝ, ∀ v : ℂ,
      h.inner ⟨φ z, hD (Metric.ball_subset_closedBall (hbij.mapsTo hz))⟩
        (fderiv ℝ φ z v) (fderiv ℝ φ z v) = c * Complex.normSq v) :
    IntegrableOn (diskMapEnergyDensity g (Q ∘ φ)) (Metric.closedBall (0 : ℂ) 1) ∧
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapEnergyDensity g (Q ∘ φ) z) ≤
        ∫ z in Metric.closedBall (0 : ℂ) 1, regularizedPullbackAreaDensity g Q δ z := by
  let D : Set ℂ := Metric.ball 0 1
  let K : Set ℂ := Metric.closedBall 0 1
  let J := regularizedPullbackAreaDensity g Q δ
  let e := diskMapEnergyDensity g (Q ∘ φ)
  have hφD (z : ℂ) (hz : z ∈ D) : DifferentiableAt ℝ φ z :=
    ((hφ z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
  have hmaps : MapsTo φ D Ω := fun z hz => hD (Metric.ball_subset_closedBall (hbij.mapsTo hz))
  have hQD (z : ℂ) (hz : z ∈ D) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) Q (φ z) :=
    ((hQ (φ z) (hmaps hz)).contMDiffAt (Ω.isOpen.mem_nhds (hmaps hz))).mdifferentiableAt
      one_ne_zero
  have hpoint (z : ℂ) (hz : z ∈ D) :
      e z ≤ |(fderiv ℝ φ z).toLinearMap.det| * J (φ z) :=
    energy_comp_le_regularized_area g Ω h hδ heq (hmaps hz) (hQD z hz) (hφD z hz) (hc z hz)
  have hJ : IntegrableOn J K :=
    ((continuousOn_regularizedPullbackAreaDensity g Ω.isOpen hQ δ).mono hD).integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)
  have hJimage : IntegrableOn J (φ '' D) := by
    rw [hbij.image_eq]
    exact hJ.mono_set Metric.ball_subset_closedBall
  have hJac : ∀ z ∈ D, HasFDerivWithinAt φ (fderiv ℝ φ z) D z :=
    fun z hz => (hφD z hz).hasFDerivAt.hasFDerivWithinAt
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    Metric.isOpen_ball.measurableSet hJac hbij.injOn J).mp hJimage
  have hcQ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (Q ∘ φ) D :=
    hQ.comp (contMDiffOn_iff_contDiffOn.mpr hφ) hmaps
  have hcB := continuousOn_pullback_metric_coefficients_of_contMDiffOn_one g
    Metric.isOpen_ball hcQ
  have hecont : ContinuousOn e D :=
    ((((hcB.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      ((hcB.clm_apply continuousOn_const).clm_apply continuousOn_const)).div_const 2)
  have henonneg (z : ℂ) : 0 ≤ e z :=
    div_nonneg (add_nonneg (metric_inner_self_nonneg g ((Q ∘ φ) z) _)
      (metric_inner_self_nonneg g ((Q ∘ φ) z) _)) (by norm_num)
  have heint : IntegrableOn e D := by
    apply Integrable.mono' hi (hecont.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    rw [Real.norm_of_nonneg (henonneg z)]
    exact hpoint z hz
  have hmeasure : volume.restrict D = volume.restrict K := by
    apply Measure.restrict_congr_set
    have ha := (ae_restrict_iff' measurableSet_closedBall).mp ae_disk_interior
    filter_upwards [ha] with z hz
    exact propext ⟨fun hz => Metric.ball_subset_closedBall hz, hz⟩
  have hbound : (∫ z in D, e z) ≤ ∫ z in D, |(fderiv ℝ φ z).toLinearMap.det| • J (φ z) :=
    integral_mono_ae heint hi (by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
      exact hpoint z hz)
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul volume
    Metric.isOpen_ball.measurableSet hJac hbij.injOn J
  rw [hbij.image_eq] at hchange
  rw [← hchange] at hbound
  change (∫ z in D, e z) ≤ ∫ z in D, J z at hbound
  exact ⟨by simpa only [IntegrableOn, hmeasure] using heint,
    by simpa only [hmeasure] using hbound⟩

end DifferentialGeometry.Geometry

end

end

section

noncomputable section
open Set Filter MeasureTheory Manifold
open scoped ContDiff Topology Manifold

namespace DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem exists_normalized_disk_coordinate_energy_le_regularized_area
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (Q : ℂ → M) (Ω : TopologicalSpace.Opens ℂ)
    (h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Ω) {δ : ℝ} (hδ : 0 < δ)
    (hQ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 Q Ω)
    (hinner : ∀ (x : Ω) (ξ ζ : ℂ), h.inner x ξ ζ =
      pullbackMetricCoefficients g Q x.1 ξ ζ + δ * inner ℝ ξ ζ)
    {r : ℝ} (hr : 1 < r) (hD : Metric.closedBall (0 : ℂ) 1 ⊆ Ω)
    {W : ℂ → ℂ} (hW : ContDiffOn ℝ ∞ W (Metric.ball (0 : ℂ) r))
    (hi : InjOn W (Metric.ball (0 : ℂ) r))
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) r, (fderiv ℝ W z).toLinearMap.det ≠ 0)
    (hBel : ∀ z ∈ Metric.ball (0 : ℂ) r, complexAntilinearPart (fderiv ℝ W z) =
      pullbackBeltramiCoefficient g Q δ z * complexLinearPart (fderiv ℝ W z)) :
    ∃ (e f ψ : OpenPartialHomeomorph ℂ ℂ),
      e.source = Metric.ball (0 : ℂ) r ∧ e.target = W '' Metric.ball (0 : ℂ) r ∧
      (e : ℂ → ℂ) = W ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      f.source = W '' Metric.ball (0 : ℂ) 1 ∧ f.target = Metric.ball (0 : ℂ) 1 ∧
      DifferentiableOn ℂ f f.source ∧ DifferentiableOn ℂ f.symm f.target ∧
      (∀ z ∈ f.source, deriv f z ≠ 0) ∧
      ψ.source = Metric.ball (0 : ℂ) 1 ∧ ψ.target = Metric.ball (0 : ℂ) 1 ∧
      ψ 0 = 0 ∧ ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      (∀ z, ψ z = f (W z)) ∧ (∀ z, ψ.symm z = e.symm (f.symm z)) ∧
      IntegrableOn (diskMapEnergyDensity g (Q ∘ ψ.symm)) (Metric.closedBall (0 : ℂ) 1) ∧
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapEnergyDensity g (Q ∘ ψ.symm) z) ≤
        ∫ z in Metric.closedBall (0 : ℂ) 1, regularizedPullbackAreaDensity g Q δ z := by
  obtain ⟨e, f, ψ, hes, het, heW, he, hei, hfs, hft, hf, hfi, hfd,
    hψs, hψt, hψ0, hψ, hψi, hψeq, hψieq, hψΩ, hconf⟩ :=
    exists_normalized_conformal_inverse_regularized_metric g Q Ω h hδ hinner hr hD hW hi hd hBel
  have hφ : ContDiffOn ℝ 1 ψ.symm (Metric.ball (0 : ℂ) 1) :=
    hψt ▸ hψi.of_le (by norm_cast)
  have hbij : BijOn ψ.symm (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    simpa only [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_target, hψt, hψs]
      using ψ.symm.bijOn
  have hc : ∀ z (hz : z ∈ Metric.ball (0 : ℂ) 1), ∃ c : ℝ, ∀ ξ : ℂ,
      h.inner ⟨ψ.symm z, hD (Metric.ball_subset_closedBall (hbij.mapsTo hz))⟩
        (fderiv ℝ ψ.symm z ξ) (fderiv ℝ ψ.symm z ξ) = c * Complex.normSq ξ := by
    intro z hz
    obtain ⟨c, _, hce⟩ := hconf z (hψt.symm ▸ hz)
    exact ⟨c, hce⟩
  obtain ⟨hInt, hEn⟩ := integral_diskMapEnergyDensity_comp_le_regularizedPullbackAreaDensity
    g Ω h hD hQ hδ.le hinner hφ hbij hc
  exact ⟨e, f, ψ, hes, het, heW, he, hei, hfs, hft, hf, hfi, hfd,
    hψs, hψt, hψ0, hψ, hψi, hψeq, hψieq, hInt, hEn⟩

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Reparametrization/EnergyTransport.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Reparametrization/Interior.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Topology
open scoped ContDiff Topology Manifold ENNReal

namespace DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem SmoothDiskExtension.exists_interior_reparametrization_energy_lt_area
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {q : C(closedDisk, M)} {Q : ℂ → M} (hQ : SmoothDiskExtension (E := E) q Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (W : ℂ → ℂ) (e f ψ : OpenPartialHomeomorph ℂ ℂ),
      1 < r ∧ ContDiffOn ℝ ∞ W (Metric.ball (0 : ℂ) r) ∧
      InjOn W (Metric.ball (0 : ℂ) r) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, 0 < (fderiv ℝ W z).toLinearMap.det) ∧
      e.source = Metric.ball (0 : ℂ) r ∧ e.target = W '' Metric.ball (0 : ℂ) r ∧
      (e : ℂ → ℂ) = W ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      f.source = W '' Metric.ball (0 : ℂ) 1 ∧ f.target = Metric.ball (0 : ℂ) 1 ∧
      DifferentiableOn ℂ f f.source ∧ DifferentiableOn ℂ f.symm f.target ∧
      (∀ z ∈ f.source, deriv f z ≠ 0) ∧
      ψ.source = Metric.ball (0 : ℂ) 1 ∧ ψ.target = Metric.ball (0 : ℂ) 1 ∧
      ψ 0 = 0 ∧ ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      (∀ z, ψ z = f (W z)) ∧ (∀ z, ψ.symm z = e.symm (f.symm z)) ∧
      IntegrableOn (diskMapEnergyDensity g (Q ∘ ψ.symm)) (Metric.closedBall (0 : ℂ) 1) ∧
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapEnergyDensity g (Q ∘ ψ.symm) z) <
        riemannianDiskArea g q + ε := by
  obtain ⟨hext, N, hN, hDN, hQs⟩ := hQ
  let Ω : TopologicalSpace.Opens ℂ := ⟨N, hN⟩
  obtain ⟨δ, h, hδ, hinner, _, harea⟩ :=
    exists_regularized_pullback_disk_metric_area_lt g Ω hQs hDN hε
  obtain ⟨η, hη, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hN hDN
  have hball : Metric.closedBall (0 : ℂ) (η + 1) ⊆ N := by
    simpa only [cthickening_closedBall hη.le (zero_le_one' ℝ)] using hsub
  let r := η / 2 + 1
  have hr : 1 < r := by dsimp [r]; linarith
  have hrR : r < η + 1 := by dsimp [r]; linarith
  have hp := exists_dirichlet_stream_pullbackConductivity g hN hQs hδ
    (zero_lt_one.trans hr) hrR hball
  have hz : Complex.orthonormalBasisOneI.repr (0 : ℂ) = 0 := map_zero _
  rw [hz] at hp
  obtain ⟨B, A, u, v, s, hAB, _, hA, hu, ht, hv, hs, huv, hds, hBel⟩ := hp
  have hdet (x : V) (hx : x ∈ Metric.ball (0 : V) (η + 1)) : (A.a x).det = 1 := by
    rw [hA x (Metric.ball_subset_closedBall hx)]
    exact det_pullbackConductivity g Q hδ _
  have hsol := DeGiorgi.isHomogeneousWeakSolution_isSolution hu
  have hinj := hsol.injOn_complex_stream_of_coordinate_trace (zero_lt_one.trans hr) hrR.le B
    (fun x _ => congrFun hAB x) hdet ht hv.continuousOn huv hds
  have hJ := hsol.det_fderiv_pos_of_coordinate_trace_stream (zero_lt_one.trans hr) hrR.le B
    (fun x _ => congrFun hAB x) hdet ht hv.continuousOn huv hds
  let W := fun z => (v (Complex.orthonormalBasisOneI.repr z) : ℂ) +
    (s (Complex.orthonormalBasisOneI.repr z) : ℂ) * Complex.I
  have hmap : MapsTo Complex.orthonormalBasisOneI.repr (Metric.ball (0 : ℂ) r)
      (Metric.ball (0 : V) r) := by intro z hz; simpa using hz
  have hW : ContDiffOn ℝ ∞ W (Metric.ball (0 : ℂ) r) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hv.comp Complex.orthonormalBasisOneI.repr.contDiff.contDiffOn hmap)).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hs.comp Complex.orthonormalBasisOneI.repr.contDiff.contDiffOn hmap)).mul contDiffOn_const)
  obtain ⟨e, f, ψ, hes, het, heW, he, hei, hfs, hft, hf, hfi, hfd,
    hψs, hψt, hψ0, hψ, hψi, hψeq, hψieq, hInt, hEn⟩ :=
    exists_normalized_disk_coordinate_energy_le_regularized_area g Q Ω h hδ
      (hQs.of_le (by norm_cast)) hinner hr hDN hW hinj (fun z hz => (hJ z hz).ne') hBel
  have harea' : (∫ z in Metric.closedBall (0 : ℂ) 1, regularizedPullbackAreaDensity g Q δ z) <
      riemannianDiskArea g q + ε := by
    simpa only [riemannianDiskArea_eq_of_extension g q Q hext] using harea
  exact ⟨r, W, e, f, ψ, hr, hW, hinj, hJ, hes, het, heW, he, hei, hfs, hft, hf, hfi, hfd,
    hψs, hψt, hψ0, hψ, hψi, hψeq, hψieq, hInt, hEn.trans_lt harea'⟩

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Reparametrization/Interior.lean ======
