-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/Regularity/GradInner/Laplacian/Variational.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/GradInner/Laplacian/VariationalIdentity.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/Bochner/Polarised.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/Bochner/PolarisedLpSmooth.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/Bochner/PolarisedLp.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/GradInner/Laplacian/Smooth.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.Regularity.Hessian.Pairing.LaplacianDomain

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/GradInner/Laplacian/Variational.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace GradInnerLaplacianVariational

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.GradInnerLpIdentity
open DifferentialGeometry.Analysis.Laplacian.GradInnerLaplacianRhs
open DifferentialGeometry.Analysis.Laplacian.HessianPairingLapDom
open DifferentialGeometry.Analysis.Laplacian.HessianPairingChart
open DifferentialGeometry.Analysis.Laplacian.RicciPairingCLM

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def gradInnerLapU
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  gradInnerCLM (I := I) (M := M) g φ
    (u_h - preimageLift (I := I) (M := M) g hu_h)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma gradInnerLapU_def
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerLapU (I := I) (M := M) g φ hu_h =
      gradInnerCLM (I := I) (M := M) g φ
        (u_h - preimageLift (I := I) (M := M) g hu_h) := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma gradInnerLapU_eq_sub
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerLapU (I := I) (M := M) g φ hu_h =
      gradInnerCLM (I := I) (M := M) g φ u_h -
        gradInnerCLM (I := I) (M := M) g φ
          (preimageLift (I := I) (M := M) g hu_h) := by
  unfold gradInnerLapU
  rw [map_sub]

noncomputable def gradInnerLaplacianRhs
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  gradInnerCLM (I := I) (M := M) g φ u_h
    - gradInnerCLM (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
    - gradInnerLapU (I := I) (M := M) g φ hu_h
    - (2 : ℝ) • ricciPairingCLM (I := I) (M := M) g φ u_h
    - (2 : ℝ) • hessPairingLpOnLapDom (I := I) (M := M) g φ
        (laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h)

@[simp] theorem gradInnerLaplacianRhs_def
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h =
      gradInnerCLM (I := I) (M := M) g φ u_h
        - gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
        - gradInnerLapU (I := I) (M := M) g φ hu_h
        - (2 : ℝ) • ricciPairingCLM (I := I) (M := M) g φ u_h
        - (2 : ℝ) • hessPairingLpOnLapDom (I := I) (M := M) g φ
            (laplacianDomainPow_succ_subset_laplacianDomain
              (I := I) (M := M) g 1 hu_h) := rfl

theorem gradInnerLaplacianRhs_explicit
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h =
      - gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
        + gradInnerCLM (I := I) (M := M) g φ
            (preimageLift (I := I) (M := M) g hu_h)
        - (2 : ℝ) • ricciPairingCLM (I := I) (M := M) g φ u_h
        - (2 : ℝ) • hessPairingLpOnLapDom (I := I) (M := M) g φ
            (laplacianDomainPow_succ_subset_laplacianDomain
              (I := I) (M := M) g 1 hu_h) := by
  unfold gradInnerLaplacianRhs
  rw [gradInnerLapU_eq_sub]
  abel

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_mem_image_laplacianDomain_smooth
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) :=
  gradInnerCLM_smoothToH1Compl_mem_image_laplacianDomain
    (I := I) (M := M) g φ v

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem gradInnerCLM_mem_image_laplacianDomain_of_preimage
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    {w_lift : H1Compl (I := I) (M := M) g}
    (hw_lift_dom : w_lift ∈ laplacianDomain (I := I) (M := M) g)
    (hw_lift_eq : H1ComplToLp (I := I) (M := M) g w_lift =
      gradInnerCLM (I := I) (M := M) g φ u_h) :
    gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) :=
  ⟨w_lift, hw_lift_dom, hw_lift_eq⟩

theorem gradInnerLaplacianRhs_norm_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    ‖gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h‖ ≤
      ‖gradInnerCLM (I := I) (M := M) g φ u_h‖ +
      ‖gradInnerCLM (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ) u_h‖ +
      ‖gradInnerLapU (I := I) (M := M) g φ hu_h‖ +
      2 * ‖ricciPairingCLM (I := I) (M := M) g φ u_h‖ +
      2 * ‖hessPairingLpOnLapDom (I := I) (M := M) g φ
        (laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h)‖ := by
  unfold gradInnerLaplacianRhs
  have hstep1 := norm_sub_le
    (gradInnerCLM (I := I) (M := M) g φ u_h
      - gradInnerCLM (I := I) (M := M) g
          (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
      - gradInnerLapU (I := I) (M := M) g φ hu_h
      - (2 : ℝ) • ricciPairingCLM (I := I) (M := M) g φ u_h)
    ((2 : ℝ) • hessPairingLpOnLapDom (I := I) (M := M) g φ
      (laplacianDomainPow_succ_subset_laplacianDomain (I := I) (M := M) g 1 hu_h))
  have hstep2 := norm_sub_le
    (gradInnerCLM (I := I) (M := M) g φ u_h
      - gradInnerCLM (I := I) (M := M) g
          (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
      - gradInnerLapU (I := I) (M := M) g φ hu_h)
    ((2 : ℝ) • ricciPairingCLM (I := I) (M := M) g φ u_h)
  have hstep3 := norm_sub_le
    (gradInnerCLM (I := I) (M := M) g φ u_h
      - gradInnerCLM (I := I) (M := M) g
          (smoothLaplacianBundle (I := I) (M := M) g φ) u_h)
    (gradInnerLapU (I := I) (M := M) g φ hu_h)
  have hstep4 := norm_sub_le (gradInnerCLM (I := I) (M := M) g φ u_h)
    (gradInnerCLM (I := I) (M := M) g
      (smoothLaplacianBundle (I := I) (M := M) g φ) u_h)
  have h_smul_ricci :
      ‖(2 : ℝ) • ricciPairingCLM (I := I) (M := M) g φ u_h‖ =
      2 * ‖ricciPairingCLM (I := I) (M := M) g φ u_h‖ := by
    rw [norm_smul]; simp
  have h_smul_hess :
      ‖(2 : ℝ) • hessPairingLpOnLapDom (I := I) (M := M) g φ
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)‖ =
      2 * ‖hessPairingLpOnLapDom (I := I) (M := M) g φ
        (laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h)‖ := by
    rw [norm_smul]; simp
  linarith [hstep1, hstep2, hstep3, hstep4, h_smul_ricci, h_smul_hess]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma gradInnerCLM_smoothToH1Compl_eq_smoothToLp
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      smoothToLp (I := I) (M := M) g
        (gradInnerSmoothBundle (I := I) (M := M) g φ v) := by
  rw [gradInnerCLM_smoothToH1Compl]
  exact gradInnerSmooth_eq_smoothToLp_bundle (I := I) (M := M) g φ v

omit [NeZero (Module.finrank ℝ E)] in
lemma ricciPairingCLM_smoothToH1Compl_eq_smoothToLp
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    ricciPairingCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      smoothToLp (I := I) (M := M) g
        (smoothRicciPairingBundle (I := I) (M := M) g φ v) := by
  rw [ricciPairingCLM_smoothToH1Compl]
  rfl

noncomputable def smoothGradInnerPreimage
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    H1Compl (I := I) (M := M) g :=
  smoothToH1Compl (I := I) (M := M) g
    (gradInnerSmoothBundle (I := I) (M := M) g φ v)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothGradInnerPreimage_mem_laplacianDomain
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    smoothGradInnerPreimage (I := I) (M := M) g φ v ∈
      laplacianDomain (I := I) (M := M) g := by
  unfold smoothGradInnerPreimage
  exact smoothToH1Compl_mem_laplacianDomain
    (I := I) (M := M)
    (gradInnerSmoothBundle (I := I) (M := M) g φ v)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem H1ComplToLp_smoothGradInnerPreimage
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    H1ComplToLp (I := I) (M := M) g
        (smoothGradInnerPreimage (I := I) (M := M) g φ v) =
      gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) := by
  unfold smoothGradInnerPreimage
  rw [H1ComplToLp_smoothToH1Compl]
  rw [gradInnerCLM_smoothToH1Compl_eq_smoothToLp]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_eq_H1ComplToLp_smoothGradInnerPreimage
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      H1ComplToLp (I := I) (M := M) g
        (smoothGradInnerPreimage (I := I) (M := M) g φ v) := by
  rw [H1ComplToLp_smoothGradInnerPreimage]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_laplacianDomain_preimage_gradInnerCLM_smoothToH1Compl
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    ∃ w_lift : H1Compl (I := I) (M := M) g,
      w_lift ∈ laplacianDomain (I := I) (M := M) g ∧
      H1ComplToLp (I := I) (M := M) g w_lift =
        gradInnerCLM (I := I) (M := M) g φ
          (smoothToH1Compl (I := I) (M := M) g v) := by
  refine ⟨smoothGradInnerPreimage (I := I) (M := M) g φ v, ?_, ?_⟩
  · exact smoothGradInnerPreimage_mem_laplacianDomain (I := I) (M := M) g φ v
  · exact H1ComplToLp_smoothGradInnerPreimage (I := I) (M := M) g φ v

theorem gradInnerCLM_eq_H1ComplToLp_resolvent_of_variational
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (hvar_id :
      gradInnerCLM (I := I) (M := M) g φ u_h =
        H1ComplToLp (I := I) (M := M) g
          (resolvent (I := I) (M := M) g
            (gradInnerLaplacianRhs
              (I := I) (M := M) g φ hu_h))) :
    gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
  classical
  refine ⟨resolvent (I := I) (M := M) g
    (gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h),
    ?_, hvar_id.symm⟩
  exact (laplacianDomain_mem_iff (I := I) (M := M) g).mpr
    ⟨gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h, rfl⟩

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothGradInnerPreimage_eq_resolvent
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    smoothGradInnerPreimage (I := I) (M := M) g φ v =
      resolvent (I := I) (M := M) g
        (smoothToLp (I := I) (M := M) g
          (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical) := by
  unfold smoothGradInnerPreimage
  exact smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M)
    (gradInnerSmoothBundle (I := I) (M := M) g φ v)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_smoothToH1Compl_eq_H1ComplToLp_resolvent
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      H1ComplToLp (I := I) (M := M) g
        (resolvent (I := I) (M := M) g
          (smoothToLp (I := I) (M := M) g
            (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical)) := by
  rw [gradInnerCLM_eq_H1ComplToLp_smoothGradInnerPreimage]
  rw [smoothGradInnerPreimage_eq_resolvent]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_smoothToH1Compl_eq_resolventL2
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      resolventL2 (I := I) (M := M) g
        (smoothToLp (I := I) (M := M) g
          (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical) := by
  rw [gradInnerCLM_smoothToH1Compl_eq_H1ComplToLp_resolvent]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem hessPairingChart_polar
    (g : SmoothRiemannianMetric I M) (φ v : C^∞⟮I, M; ℝ⟯) (b : M) :
    4 * hessPairingChart (I := I) g φ v b =
      chartHessFrobeniusSq (I := I) g (fun x : M => φ x + v x) b -
        chartHessFrobeniusSq (I := I) g (fun x : M => φ x - v x) b := by
  rw [hessPairingChart_def]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartHessFrobeniusSq_polar_eq_hessPairing
    (g : SmoothRiemannianMetric I M) (φ v : C^∞⟮I, M; ℝ⟯) (b : M) :
    chartHessFrobeniusSq (I := I) g (fun x : M => φ x + v x) b -
        chartHessFrobeniusSq (I := I) g (fun x : M => φ x - v x) b =
      4 * hessPairingChart (I := I) g φ v b :=
  (hessPairingChart_polar (I := I) (M := M) g φ v b).symm

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem g_inner_polar
    (g : SmoothRiemannianMetric I M) (b : M) (u w : TangentSpace I b) :
    g.inner b (u + w) (u + w) - g.inner b (u - w) (u - w) =
      4 * g.inner b u w := by
  classical
  have h_inner_sym : g.inner b w u = g.inner b u w := g.symm b _ _
  have hp1 : g.inner b (u + w) (u + w) =
      g.inner b u u + g.inner b u w + g.inner b w u + g.inner b w w := by
    rw [ContinuousLinearMap.map_add (g.inner b) u w]
    rw [add_apply]
    rw [(g.inner b u).map_add, (g.inner b w).map_add]
    ring
  have hp2 : g.inner b (u - w) (u - w) =
      g.inner b u u - g.inner b u w - g.inner b w u + g.inner b w w := by
    rw [ContinuousLinearMap.map_sub (g.inner b) u w]
    rw [sub_apply]
    rw [(g.inner b u).map_sub, (g.inner b w).map_sub]
    ring
  rw [hp1, hp2, h_inner_sym]
  ring

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciTensor_polar
    (g : SmoothRiemannianMetric I M) (b : M) (u w : TangentSpace I b) :
    ricciTensor (I := I) g b (u + w) (u + w) -
        ricciTensor (I := I) g b (u - w) (u - w) =
      4 * ricciTensor (I := I) g b u w := by
  classical
  have h_sym : ricciTensor (I := I) g b w u =
      ricciTensor (I := I) g b u w :=
    ricciTensor_symm (I := I) g b w u
  have hp1 : ricciTensor (I := I) g b (u + w) (u + w) =
      ricciTensor (I := I) g b u u + ricciTensor (I := I) g b u w +
        ricciTensor (I := I) g b w u + ricciTensor (I := I) g b w w := by
    rw [ContinuousLinearMap.map_add (ricciTensor (I := I) g b) u w]
    rw [add_apply]
    rw [(ricciTensor (I := I) g b u).map_add,
      (ricciTensor (I := I) g b w).map_add]
    ring
  have hp2 : ricciTensor (I := I) g b (u - w) (u - w) =
      ricciTensor (I := I) g b u u - ricciTensor (I := I) g b u w -
        ricciTensor (I := I) g b w u + ricciTensor (I := I) g b w w := by
    rw [ContinuousLinearMap.map_sub (ricciTensor (I := I) g b) u w]
    rw [sub_apply]
    rw [(ricciTensor (I := I) g b u).map_sub,
      (ricciTensor (I := I) g b w).map_sub]
    ring
  rw [hp1, hp2, h_sym]
  ring

theorem gradInnerCLM_smoothToH1Compl_eq_resolvent_of_rhs_identification
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_identify :
      gradInnerLaplacianRhs (I := I) (M := M) g φ
          (smoothToH1Compl_mem_laplacianDomainPow_two (I := I) (M := M) g v) =
        smoothToLp (I := I) (M := M) g
          (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical) :
    gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      H1ComplToLp (I := I) (M := M) g
        (resolvent (I := I) (M := M) g
          (gradInnerLaplacianRhs (I := I) (M := M) g φ
            (smoothToH1Compl_mem_laplacianDomainPow_two
              (I := I) (M := M) g v))) := by
  rw [gradInnerCLM_smoothToH1Compl_eq_H1ComplToLp_resolvent]
  rw [h_identify]

end GradInnerLaplacianVariational
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/GradInner/Laplacian/Variational.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/GradInner/Laplacian/VariationalIdentity.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace GradInnerLaplacianDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.GradInnerLpIdentity
open DifferentialGeometry.Analysis.Laplacian.GradInnerLaplacianRhs
open DifferentialGeometry.Analysis.Laplacian.HessianPairingLapDom
open DifferentialGeometry.Analysis.Laplacian.HessianPairingChart
open DifferentialGeometry.Analysis.Laplacian.RicciPairingCLM
open DifferentialGeometry.Analysis.Laplacian.GradInnerLaplacianVariational

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def gradInnerLaplacianPreimage
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    H1Compl (I := I) (M := M) g :=
  resolvent (I := I) (M := M) g
    (gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h)

theorem gradInnerLaplacianPreimage_mem_laplacianDomain
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerLaplacianPreimage (I := I) (M := M) g φ hu_h ∈
      laplacianDomain (I := I) (M := M) g := by
  unfold gradInnerLaplacianPreimage
  exact (laplacianDomain_mem_iff (I := I) (M := M) g).mpr
    ⟨gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h, rfl⟩

theorem gradInnerCLM_mem_image_laplacianDomain_of_variational
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (hvar_id :
      gradInnerCLM (I := I) (M := M) g φ u_h =
        H1ComplToLp (I := I) (M := M) g
          (gradInnerLaplacianPreimage (I := I) (M := M) g φ hu_h)) :
    gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) :=
  ⟨gradInnerLaplacianPreimage (I := I) (M := M) g φ hu_h,
    gradInnerLaplacianPreimage_mem_laplacianDomain
      (I := I) (M := M) g φ hu_h, hvar_id.symm⟩

theorem gradInnerLaplacianPreimage_eq_resolvent
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerLaplacianPreimage (I := I) (M := M) g φ hu_h =
      resolvent (I := I) (M := M) g
        (gradInnerLaplacianRhs
          (I := I) (M := M) g φ hu_h) := rfl

theorem variational_identity_implies_mem_image
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (hvar_id :
      gradInnerCLM (I := I) (M := M) g φ u_h =
        H1ComplToLp (I := I) (M := M) g
          (resolvent (I := I) (M := M) g
            (gradInnerLaplacianRhs
              (I := I) (M := M) g φ hu_h))) :
    gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) :=
  gradInnerCLM_eq_H1ComplToLp_resolvent_of_variational
    (I := I) (M := M) g φ hu_h hvar_id

theorem gradInnerCLM_smoothToH1Compl_eq_resolventL2_of_rhs_identification
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_identify : gradInnerLaplacianRhs (I := I) (M := M) g φ
          (smoothToH1Compl_mem_laplacianDomainPow_two (I := I) (M := M) g v) =
        smoothToLp (I := I) (M := M) g
          (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical) :
    gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      H1ComplToLp (I := I) (M := M) g
        (resolvent (I := I) (M := M) g
          (gradInnerLaplacianRhs (I := I) (M := M) g φ
            (smoothToH1Compl_mem_laplacianDomainPow_two
              (I := I) (M := M) g v))) :=
  gradInnerCLM_smoothToH1Compl_eq_resolvent_of_rhs_identification
    (I := I) (M := M) g φ v h_identify

theorem gradInnerCLM_smoothToH1Compl_mem_image_laplacianDomain_of_rhs_identification
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_identify : gradInnerLaplacianRhs (I := I) (M := M) g φ
          (smoothToH1Compl_mem_laplacianDomainPow_two (I := I) (M := M) g v) =
        smoothToLp (I := I) (M := M) g
          (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical) :
    gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) :=
  variational_identity_implies_mem_image (I := I) (M := M) g φ
    (smoothToH1Compl_mem_laplacianDomainPow_two (I := I) (M := M) g v)
    (gradInnerCLM_smoothToH1Compl_eq_resolventL2_of_rhs_identification
      (I := I) (M := M) g φ v h_identify)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_smoothCase_mem_image_laplacianDomain
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) :=
  gradInnerCLM_mem_image_laplacianDomain_smooth (I := I) (M := M) g φ v

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem mem_image_laplacianDomain_iff_smoothMulH1Compl_mem_pow_two
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) ↔
      smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
        laplacianDomainPow (I := I) (M := M) g 2 := by
  rw [← smoothMulH1Compl_mem_pow_two_iff_gradInnerCLM_mem_image
    (I := I) (M := M) g φ hu_h]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_mem_image_laplacianDomain_of_iteratedClosure
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_sM : smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) :=
  gradInnerCLM_mem_image_of_smoothMulH1Compl_mem_pow_two
    (I := I) (M := M) g φ hu_h h_sM

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothMulH1Compl_mem_pow_two_iff_gradInnerCLM_mem_image_laplacianDomain
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      laplacianDomainPow (I := I) (M := M) g 2 ↔
    gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) :=
  smoothMulH1Compl_mem_pow_two_iff_gradInnerCLM_mem_image
    (I := I) (M := M) g φ hu_h

theorem smoothMulH1Compl_mem_pow_two_of_variational_identity
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (hvar_id :
      gradInnerCLM (I := I) (M := M) g φ u_h =
        H1ComplToLp (I := I) (M := M) g
          (resolvent (I := I) (M := M) g
            (gradInnerLaplacianRhs
              (I := I) (M := M) g φ hu_h))) :
    smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      laplacianDomainPow (I := I) (M := M) g 2 := by
  have h_image := variational_identity_implies_mem_image
    (I := I) (M := M) g φ hu_h hvar_id
  exact (smoothMulH1Compl_mem_pow_two_iff_gradInnerCLM_mem_image_laplacianDomain
    (I := I) (M := M) g φ hu_h).mpr h_image

end GradInnerLaplacianDomain
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/GradInner/Laplacian/VariationalIdentity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/Bochner/Polarised.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace BochnerPolarised

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Analysis.Laplacian.GradInnerLaplacianVariational
open DifferentialGeometry.Analysis.Laplacian.HessianPairingChart
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalLimitGeneral

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma grad_g_congr
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf₁ hf₂ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    (gradG (I := I) g ⟨_, hf₁⟩ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) =
      (gradG (I := I) g ⟨_, hf₂⟩ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) := by
  refine ContMDiffSection.ext (fun _ => rfl)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [SigmaCompactSpace M] in
lemma Δ_g_congr_func
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf₁ hf₂ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    ΔG (I := I) g ⟨_, hf₁⟩ x = ΔG (I := I) g ⟨_, hf₂⟩ x := by
  have h := grad_g_congr (I := I) g hf₁ hf₂
  change divergenceG (I := I) g (gradG (I := I) g ⟨_, hf₁⟩) x =
    divergenceG (I := I) g (gradG (I := I) g ⟨_, hf₂⟩) x
  rw [h]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma grad_g_congr_funext
    (g : SmoothRiemannianMetric I M) {f₁ f₂ : M → ℝ}
    (hf₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₁) (hf₂ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₂)
    (h_eq : f₁ = f₂) :
    (gradG (I := I) g ⟨_, hf₁⟩ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) =
      (gradG (I := I) g ⟨_, hf₂⟩ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) := by
  refine ContMDiffSection.ext (fun x => ?_)
  change gradFun (I := I) g f₁ x = gradFun (I := I) g f₂ x
  rw [h_eq]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [SigmaCompactSpace M] in
lemma Δ_g_congr_funext
    (g : SmoothRiemannianMetric I M) {f₁ f₂ : M → ℝ}
    (hf₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₁) (hf₂ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₂)
    (h_eq : f₁ = f₂) (x : M) :
    ΔG (I := I) g ⟨_, hf₁⟩ x = ΔG (I := I) g ⟨_, hf₂⟩ x := by
  have h := grad_g_congr_funext (I := I) g hf₁ hf₂ h_eq
  change divergenceG (I := I) g (gradG (I := I) g ⟨_, hf₁⟩) x =
    divergenceG (I := I) g (gradG (I := I) g ⟨_, hf₂⟩) x
  rw [h]

omit [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma gradFun_neg
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    gradFun (I := I) g (fun y : M => -f y) x =
      -gradFun (I := I) g f x := by
  have h_neg : (fun y : M => -f y) = (-1 : ℝ) • f := by
    funext y; simp [Pi.smul_apply]
  rw [h_neg]
  rw [DifferentialGeometry.Geometry.Operator.gradFun_const_smul
    (I := I) g (-1 : ℝ) hf]
  rw [neg_smul, one_smul]

omit [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma gradFun_sub
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x) :
    gradFun (I := I) g (fun y : M => f y - h y) x =
      gradFun (I := I) g f x - gradFun (I := I) g h x := by
  have h_sub : (fun y : M => f y - h y) = (fun y : M => f y + -h y) := by
    funext y; ring
  rw [h_sub]
  have h_neg_diff : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y : M => -h y) x := by
    have : (fun y : M => -h y) = (-1 : ℝ) • h := by funext y; simp [Pi.smul_apply]
    rw [this]
    exact hh.const_smul (-1 : ℝ)
  rw [DifferentialGeometry.Geometry.Connection.gradFun_add (I := I) g hf h_neg_diff]
  rw [gradFun_neg (I := I) g hh]
  abel

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [T2Space M] in
lemma Δ_g_neg
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ∀ (hneg : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : M => -f y)) (x : M),
    ΔG (I := I) g ⟨_, hneg⟩ x = -ΔG (I := I) g ⟨_, hf⟩ x := by
  intro hneg x
  have h_add := Δ_g_add (I := I) g ⟨_, hf⟩ ⟨_, hneg⟩ x
  have h_sum_eq_zero : (fun y : M => f y + -f y) = (fun _ : M => (0 : ℝ)) := by
    funext y; ring
  have h_zero_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => (0 : ℝ)) :=
    contMDiff_const
  have hΔ_sum_eq_zero :
      ΔG (I := I) g ⟨_, hf.add hneg⟩ x = 0 := by
    rw [Δ_g_congr_funext (I := I) g (hf.add hneg) h_zero_smooth h_sum_eq_zero x]
    exact Δ_g_const (I := I) g (0 : ℝ) x
  have h_sum_zero : ΔG (I := I) g ⟨_, hf⟩ x + ΔG (I := I) g ⟨_, hneg⟩ x = 0 := by
    rw [← h_add]
    exact hΔ_sum_eq_zero
  linarith

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [T2Space M] in
lemma Δ_g_sub
    (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
    ∀ (hsub : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : M => f y - h y)) (x : M),
    ΔG (I := I) g ⟨_, hsub⟩ x = ΔG (I := I) g ⟨_, hf⟩ x - ΔG (I := I) g ⟨_, hh⟩ x := by
  intro hsub x
  have hneg : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : M => -h y) := by
    have h_const : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => (-1 : ℝ)) := contMDiff_const
    have h_smul := h_const.mul hh
    refine h_smul.congr ?_
    intro y
    simp
  have h_sub_eq_add_neg : (fun y : M => f y - h y) = (fun y : M => f y + -h y) := by
    funext y; ring
  rw [Δ_g_congr_funext (I := I) g hsub (hf.add hneg) h_sub_eq_add_neg x]
  have h_add_eq : ΔG (I := I) g ⟨_, hf⟩ x + ΔG (I := I) g ⟨_, hneg⟩ x =
      ΔG (I := I) g ⟨_, hf.add hneg⟩ x := by
    rw [← Δ_g_add (I := I) g ⟨_, hf⟩ ⟨_, hneg⟩ x]
    rfl
  rw [← h_add_eq]
  rw [Δ_g_neg (I := I) g hh hneg x]
  ring

omit [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma normGradSqFun_polar
    (g : SmoothRiemannianMetric I M) (φ v : C^∞⟮I, M; ℝ⟯) (x : M) :
    normGradSqFun (I := I) g (fun y : M => φ y + v y) x -
        normGradSqFun (I := I) g (fun y : M => φ y - v y) x =
      4 * g.inner x
        (gradFun (I := I) g (φ : M → ℝ) x)
        (gradFun (I := I) g (v : M → ℝ) x) := by
  unfold normGradSqFun
  have hφ_diff : MDifferentiableAt I 𝓘(ℝ, ℝ) (φ : M → ℝ) x :=
    φ.contMDiff.mdifferentiable (by simp) x
  have hv_diff : MDifferentiableAt I 𝓘(ℝ, ℝ) (v : M → ℝ) x :=
    v.contMDiff.mdifferentiable (by simp) x
  rw [DifferentialGeometry.Geometry.Connection.gradFun_add (I := I) g hφ_diff hv_diff]
  rw [gradFun_sub (I := I) g hφ_diff hv_diff]
  exact g_inner_polar (I := I) (M := M) g x
    (gradFun (I := I) g (φ : M → ℝ) x)
    (gradFun (I := I) g (v : M → ℝ) x)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma ricciTensor_grad_polar
    (g : SmoothRiemannianMetric I M) (φ v : C^∞⟮I, M; ℝ⟯) (x : M) :
    ricciTensor (I := I) g x
        (gradFun (I := I) g (fun y : M => φ y + v y) x)
        (gradFun (I := I) g (fun y : M => φ y + v y) x) -
      ricciTensor (I := I) g x
        (gradFun (I := I) g (fun y : M => φ y - v y) x)
        (gradFun (I := I) g (fun y : M => φ y - v y) x) =
      4 * ricciTensor (I := I) g x
        (gradFun (I := I) g (φ : M → ℝ) x)
        (gradFun (I := I) g (v : M → ℝ) x) := by
  have hφ_diff : MDifferentiableAt I 𝓘(ℝ, ℝ) (φ : M → ℝ) x :=
    φ.contMDiff.mdifferentiable (by simp) x
  have hv_diff : MDifferentiableAt I 𝓘(ℝ, ℝ) (v : M → ℝ) x :=
    v.contMDiff.mdifferentiable (by simp) x
  rw [DifferentialGeometry.Geometry.Connection.gradFun_add (I := I) g hφ_diff hv_diff]
  rw [gradFun_sub (I := I) g hφ_diff hv_diff]
  exact ricciTensor_polar (I := I) (M := M) g x
    (gradFun (I := I) g (φ : M → ℝ) x)
    (gradFun (I := I) g (v : M → ℝ) x)

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma g_inner_grad_lap_polar
    (g : SmoothRiemannianMetric I M) (φ v : C^∞⟮I, M; ℝ⟯) (x : M)
    (hφv_add : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : M => (φ : M → ℝ) y + (v : M → ℝ) y))
    (hφv_sub : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : M => (φ : M → ℝ) y - (v : M → ℝ) y)) :
    g.inner x
        (gradFun (I := I) g (fun y : M => (φ : M → ℝ) y + (v : M → ℝ) y) x)
        (gradFun (I := I) g (ΔG (I := I) g ⟨_, hφv_add⟩) x) -
      g.inner x
        (gradFun (I := I) g (fun y : M => (φ : M → ℝ) y - (v : M → ℝ) y) x)
        (gradFun (I := I) g (ΔG (I := I) g ⟨_, hφv_sub⟩) x) =
      2 * (g.inner x
            (gradFun (I := I) g (φ : M → ℝ) x)
            (gradFun (I := I) g (ΔG (I := I) g v) x) +
          g.inner x
            (gradFun (I := I) g (v : M → ℝ) x)
            (gradFun (I := I) g (ΔG (I := I) g φ) x)) := by
  classical
  have hφ_diff : MDifferentiableAt I 𝓘(ℝ, ℝ) (φ : M → ℝ) x :=
    φ.contMDiff.mdifferentiable (by simp) x
  have hv_diff : MDifferentiableAt I 𝓘(ℝ, ℝ) (v : M → ℝ) x :=
    v.contMDiff.mdifferentiable (by simp) x
  rw [DifferentialGeometry.Geometry.Connection.gradFun_add (I := I) g hφ_diff hv_diff]
  rw [gradFun_sub (I := I) g hφ_diff hv_diff]
  set Δφ : M → ℝ := ΔG (I := I) g φ with hΔφ_def
  set Δv : M → ℝ := ΔG (I := I) g v with hΔv_def
  have hΔφ_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ Δφ :=
    Δ_g_contMDiff (I := I) g φ
  have hΔv_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ Δv :=
    Δ_g_contMDiff (I := I) g v
  have h_Δ_add_func :
      (fun y : M => ΔG (I := I) g ⟨_, hφv_add⟩ y) = (fun y : M => Δφ y + Δv y) := by
    funext y; exact Δ_g_add (I := I) g φ v y
  have h_Δ_sub_func :
      (fun y : M => ΔG (I := I) g ⟨_, hφv_sub⟩ y) = (fun y : M => Δφ y - Δv y) := by
    funext y; exact Δ_g_sub (I := I) g φ.contMDiff v.contMDiff hφv_sub y
  have h_grad_Δ_add :
      gradFun (I := I) g (ΔG (I := I) g ⟨_, hφv_add⟩) x =
      gradFun (I := I) g (fun y : M => Δφ y + Δv y) x := by
    rw [show (ΔG (I := I) g ⟨_, hφv_add⟩ : M → ℝ) = (fun y : M => Δφ y + Δv y) from
      h_Δ_add_func]
  have h_grad_Δ_sub :
      gradFun (I := I) g (ΔG (I := I) g ⟨_, hφv_sub⟩) x =
      gradFun (I := I) g (fun y : M => Δφ y - Δv y) x := by
    rw [show (ΔG (I := I) g ⟨_, hφv_sub⟩ : M → ℝ) = (fun y : M => Δφ y - Δv y) from
      h_Δ_sub_func]
  rw [h_grad_Δ_add, h_grad_Δ_sub]
  have hΔφ_diff : MDifferentiableAt I 𝓘(ℝ, ℝ) Δφ x :=
    hΔφ_smooth.mdifferentiable (by simp) x
  have hΔv_diff : MDifferentiableAt I 𝓘(ℝ, ℝ) Δv x :=
    hΔv_smooth.mdifferentiable (by simp) x
  rw [DifferentialGeometry.Geometry.Connection.gradFun_add (I := I) g hΔφ_diff hΔv_diff]
  rw [gradFun_sub (I := I) g hΔφ_diff hΔv_diff]
  set u : TangentSpace I x := gradFun (I := I) g (φ : M → ℝ) x with hu_def
  set w : TangentSpace I x := gradFun (I := I) g (v : M → ℝ) x with hw_def
  set p : TangentSpace I x := gradFun (I := I) g Δφ x with hp_def
  set q : TangentSpace I x := gradFun (I := I) g Δv x with hq_def
  have hp1 : g.inner x (u + w) (p + q) =
      g.inner x u p + g.inner x u q + g.inner x w p + g.inner x w q := by
    rw [ContinuousLinearMap.map_add (g.inner x) u w]
    rw [add_apply]
    rw [(g.inner x u).map_add, (g.inner x w).map_add]
    ring
  have hp2 : g.inner x (u - w) (p - q) =
      g.inner x u p - g.inner x u q - g.inner x w p + g.inner x w q := by
    rw [ContinuousLinearMap.map_sub (g.inner x) u w]
    rw [sub_apply]
    rw [(g.inner x u).map_sub, (g.inner x w).map_sub]
    ring
  rw [hp1, hp2]
  ring

omit [CompactSpace M] [SigmaCompactSpace M] in
theorem bochner_polarised_pointwise_of_smoothness
    (g : SmoothRiemannianMetric I M) (φ v : C^∞⟮I, M; ℝ⟯)
    (hφv_add : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : M => (φ : M → ℝ) y + (v : M → ℝ) y))
    (hφv_sub : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : M => (φ : M → ℝ) y - (v : M → ℝ) y))
    (h_gphi_gv_smooth :
      ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun y : M => g.inner y (gradFun (I := I) g (φ : M → ℝ) y)
          (gradFun (I := I) g (v : M → ℝ) y)))
    (x : M) :
    ΔG (I := I) g ⟨_, h_gphi_gv_smooth⟩ x =
      g.inner x
          (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g (ΔG (I := I) g v) x) +
        g.inner x
          (gradFun (I := I) g (v : M → ℝ) x)
          (gradFun (I := I) g (ΔG (I := I) g φ) x) +
        2 * hessPairingChart (I := I) g φ v x +
        2 * ricciTensor (I := I) g x
              (gradFun (I := I) g (φ : M → ℝ) x)
              (gradFun (I := I) g (v : M → ℝ) x) := by
  classical
  have hΔ_add := bochner_pointwise_concrete_metric
    (I := I) g hφv_add x
  have hΔ_sub := bochner_pointwise_concrete_metric
    (I := I) g hφv_sub x
  have hpolar_norm := normGradSqFun_polar (I := I) (M := M) g φ v x
  set N1 : M → ℝ := normGradSqFun (I := I) g (fun y : M => (φ : M → ℝ) y + (v : M → ℝ) y)
    with hN1_def
  set N2 : M → ℝ := normGradSqFun (I := I) g (fun y : M => (φ : M → ℝ) y - (v : M → ℝ) y)
    with hN2_def
  have hN1_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ N1 :=
    normGradSqFun_contMDiff (I := I) g hφv_add
  have hN2_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ N2 :=
    normGradSqFun_contMDiff (I := I) g hφv_sub
  have hN_sub_eq : ∀ y : M,
      (N1 y - N2 y) = 4 * g.inner y
        (gradFun (I := I) g (φ : M → ℝ) y)
        (gradFun (I := I) g (v : M → ℝ) y) :=
    fun y => normGradSqFun_polar (I := I) (M := M) g φ v y
  have hN_sub_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : M => N1 y - N2 y) :=
    hN1_smooth.sub hN2_smooth
  have h_4gphi_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun y : M => 4 * g.inner y
        (gradFun (I := I) g (φ : M → ℝ) y)
        (gradFun (I := I) g (v : M → ℝ) y)) := by
    have h_const : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => (4 : ℝ)) := contMDiff_const
    exact h_const.mul h_gphi_gv_smooth
  have h_Δ_N_sub := Δ_g_sub (I := I) g hN1_smooth hN2_smooth hN_sub_smooth x
  have hN_eq_4ginner :
      (fun y : M => N1 y - N2 y) =
      (fun y : M => 4 * g.inner y
        (gradFun (I := I) g (φ : M → ℝ) y)
        (gradFun (I := I) g (v : M → ℝ) y)) := by
    funext y; exact hN_sub_eq y
  have h_Δ_N_sub_eq_Δ_4ginner :
      ΔG (I := I) g ⟨_, hN_sub_smooth⟩ x =
      ΔG (I := I) g ⟨_, h_4gphi_smooth⟩ x := by
    let F : C^∞⟮I, M; ℝ⟯ := ⟨fun y : M => N1 y - N2 y, hN_sub_smooth⟩
    let G : C^∞⟮I, M; ℝ⟯ := ⟨fun y : M => 4 * g.inner y
      (gradFun (I := I) g (φ : M → ℝ) y)
      (gradFun (I := I) g (v : M → ℝ) y), h_4gphi_smooth⟩
    have hFG : F = G := by
      ext y
      exact hN_sub_eq y
    change ΔG (I := I) g F x = ΔG (I := I) g G x
    rw [hFG]
  have h_const_smul_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => (4 : ℝ)) := contMDiff_const
  have h_Δ_4ginner_eq :
      ΔG (I := I) g ⟨_, h_4gphi_smooth⟩ x = 4 * ΔG (I := I) g ⟨_, h_gphi_gv_smooth⟩ x := by
    have h_witness_eq :
        ΔG (I := I) g ⟨_, h_4gphi_smooth⟩ x =
        ΔG (I := I) g ⟨_, (h_const_smul_smooth.mul h_gphi_gv_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
            (fun y : M => 4 * g.inner y
              (gradFun (I := I) g (φ : M → ℝ) y)
              (gradFun (I := I) g (v : M → ℝ) y)))⟩ x :=
      Δ_g_congr_func (I := I) g h_4gphi_smooth _ x
    rw [h_witness_eq]
    rw [Δ_g_smul_eq (I := I) (M := M) g h_const_smul_smooth h_gphi_gv_smooth x]
    have h_grad_const_zero :
        gradFun (I := I) g (fun _ : M => (4 : ℝ)) x = (0 : TangentSpace I x) :=
      DifferentialGeometry.Geometry.Operator.gradFun_const
        (I := I) g (4 : ℝ) x
    rw [h_grad_const_zero]
    rw [show g.inner x (0 : TangentSpace I x) = (0 : TangentSpace I x →L[ℝ] ℝ) from
      map_zero _]
    have hΔ_const_4 :
        ΔG (I := I) g ⟨_, h_const_smul_smooth⟩ x = 0 := by
      have h_witness :
          ΔG (I := I) g ⟨_, h_const_smul_smooth⟩ x =
          ΔG (I := I) g ⟨_, (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => (4 : ℝ)))⟩ x :=
        Δ_g_congr_func (I := I) g h_const_smul_smooth _ x
      rw [h_witness]
      exact Δ_g_const (I := I) g (4 : ℝ) x
    rw [hΔ_const_4]
    simp only [zero_apply, mul_zero, add_zero]
  have h_Δ_4ginner_eq_sub :
      4 * ΔG (I := I) g ⟨_, h_gphi_gv_smooth⟩ x =
      ΔG (I := I) g ⟨_, hN1_smooth⟩ x - ΔG (I := I) g ⟨_, hN2_smooth⟩ x := by
    rw [← h_Δ_4ginner_eq]
    rw [← h_Δ_N_sub_eq_Δ_4ginner]
    exact h_Δ_N_sub
  have hN1_witness_eq : hN1_smooth = normGradSqFun_contMDiff (I := I) g hφv_add := rfl
  have hN2_witness_eq : hN2_smooth = normGradSqFun_contMDiff (I := I) g hφv_sub := rfl
  have hΔN1 :
      ΔG (I := I) g ⟨_, hN1_smooth⟩ x =
        2 * chartHessFrobeniusSq (I := I) g
              (fun y : M => (φ : M → ℝ) y + (v : M → ℝ) y) x +
          2 * ricciTensor (I := I) g x
                (gradFun (I := I) g (fun y : M => (φ : M → ℝ) y + (v : M → ℝ) y) x)
                (gradFun (I := I) g (fun y : M => (φ : M → ℝ) y + (v : M → ℝ) y) x) +
          2 * g.inner x
              (gradFun (I := I) g (fun y : M => (φ : M → ℝ) y + (v : M → ℝ) y) x)
              (gradFun (I := I) g (ΔG (I := I) g ⟨_, hφv_add⟩) x) := by
    rw [hN1_witness_eq]
    exact hΔ_add
  have hΔN2 :
      ΔG (I := I) g ⟨_, hN2_smooth⟩ x =
        2 * chartHessFrobeniusSq (I := I) g
              (fun y : M => (φ : M → ℝ) y - (v : M → ℝ) y) x +
          2 * ricciTensor (I := I) g x
                (gradFun (I := I) g (fun y : M => (φ : M → ℝ) y - (v : M → ℝ) y) x)
                (gradFun (I := I) g (fun y : M => (φ : M → ℝ) y - (v : M → ℝ) y) x) +
          2 * g.inner x
              (gradFun (I := I) g (fun y : M => (φ : M → ℝ) y - (v : M → ℝ) y) x)
              (gradFun (I := I) g (ΔG (I := I) g ⟨_, hφv_sub⟩) x) := by
    rw [hN2_witness_eq]
    exact hΔ_sub
  have h_hessPolar :
      chartHessFrobeniusSq (I := I) g
          (fun y : M => (φ : M → ℝ) y + (v : M → ℝ) y) x -
        chartHessFrobeniusSq (I := I) g
          (fun y : M => (φ : M → ℝ) y - (v : M → ℝ) y) x =
      4 * hessPairingChart (I := I) g φ v x :=
    chartHessFrobeniusSq_polar_eq_hessPairing (I := I) (M := M) g φ v x
  have h_ricciPolar :=
    ricciTensor_grad_polar (I := I) (M := M) g φ v x
  have h_gradLapPolar :=
    g_inner_grad_lap_polar (I := I) (M := M) g φ v x hφv_add hφv_sub
  have key :
      4 * ΔG (I := I) g ⟨_, h_gphi_gv_smooth⟩ x =
        8 * hessPairingChart (I := I) g φ v x +
          8 * ricciTensor (I := I) g x
                (gradFun (I := I) g (φ : M → ℝ) x)
                (gradFun (I := I) g (v : M → ℝ) x) +
          4 * (g.inner x
                (gradFun (I := I) g (φ : M → ℝ) x)
                (gradFun (I := I) g (ΔG (I := I) g v) x) +
              g.inner x
                (gradFun (I := I) g (v : M → ℝ) x)
                (gradFun (I := I) g (ΔG (I := I) g φ) x)) := by
    rw [h_Δ_4ginner_eq_sub]
    rw [hΔN1, hΔN2]
    linarith [h_hessPolar, h_ricciPolar, h_gradLapPolar]
  have h4 : 4 * ΔG (I := I) g ⟨_, h_gphi_gv_smooth⟩ x =
      4 * (g.inner x
            (gradFun (I := I) g (φ : M → ℝ) x)
            (gradFun (I := I) g (ΔG (I := I) g v) x) +
          g.inner x
            (gradFun (I := I) g (v : M → ℝ) x)
            (gradFun (I := I) g (ΔG (I := I) g φ) x) +
          2 * hessPairingChart (I := I) g φ v x +
          2 * ricciTensor (I := I) g x
            (gradFun (I := I) g (φ : M → ℝ) x)
            (gradFun (I := I) g (v : M → ℝ) x)) := by
    calc
      4 * ΔG (I := I) g ⟨_, h_gphi_gv_smooth⟩ x =
          8 * hessPairingChart (I := I) g φ v x +
            8 * ricciTensor (I := I) g x
              (gradFun (I := I) g (φ : M → ℝ) x)
              (gradFun (I := I) g (v : M → ℝ) x) +
            4 * (g.inner x
                  (gradFun (I := I) g (φ : M → ℝ) x)
                  (gradFun (I := I) g (ΔG (I := I) g v) x) +
                g.inner x
                  (gradFun (I := I) g (v : M → ℝ) x)
                  (gradFun (I := I) g (ΔG (I := I) g φ) x)) := key
      _ = _ := by ring
  exact mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) h4

omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem bochner_polarised_pointwise_oneSubLap_of_smoothness
    (g : SmoothRiemannianMetric I M) (φ v : C^∞⟮I, M; ℝ⟯)
    (hφv_add : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : M => (φ : M → ℝ) y + (v : M → ℝ) y))
    (hφv_sub : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : M => (φ : M → ℝ) y - (v : M → ℝ) y))
    (h_gphi_gv_smooth :
      ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun y : M => g.inner y (gradFun (I := I) g (φ : M → ℝ) y)
          (gradFun (I := I) g (v : M → ℝ) y)))
    (x : M) :
    g.inner x
        (gradFun (I := I) g (φ : M → ℝ) x)
        (gradFun (I := I) g (v : M → ℝ) x) -
      ΔG (I := I) g ⟨_, h_gphi_gv_smooth⟩ x =
      g.inner x
          (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g (v : M → ℝ) x)
        - g.inner x
            (gradFun (I := I) g (v : M → ℝ) x)
            (gradFun (I := I) g (ΔG (I := I) g φ) x)
        - g.inner x
            (gradFun (I := I) g (φ : M → ℝ) x)
            (gradFun (I := I) g (ΔG (I := I) g v) x)
        - 2 * hessPairingChart (I := I) g φ v x
        - 2 * ricciTensor (I := I) g x
              (gradFun (I := I) g (φ : M → ℝ) x)
              (gradFun (I := I) g (v : M → ℝ) x) := by
  rw [bochner_polarised_pointwise_of_smoothness (I := I) (M := M) g φ v hφv_add hφv_sub
    h_gphi_gv_smooth x]
  ring

end BochnerPolarised
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/Bochner/Polarised.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/Bochner/PolarisedLpSmooth.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace BochnerPolarisedLpSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Analysis.Laplacian.GradInnerLpIdentity
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Laplacian.HessianPairingChart
open DifferentialGeometry.Analysis.Laplacian.BochnerPolarised

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma contMDiff_phi_add_v
    (φ v : C^∞⟮I, M; ℝ⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : M => (φ : M → ℝ) y + (v : M → ℝ) y) :=
  φ.contMDiff.add v.contMDiff

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma contMDiff_phi_sub_v
    (φ v : C^∞⟮I, M; ℝ⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : M => (φ : M → ℝ) y - (v : M → ℝ) y) :=
  φ.contMDiff.sub v.contMDiff

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma contMDiff_g_inner_grad_phi_grad_v
    (g : SmoothRiemannianMetric I M) (φ v : C^∞⟮I, M; ℝ⟯) :
    ContMDiff I 𝓘(ℝ) ∞ (fun b : M => g.inner b
      (gradFun (I := I) g (φ : M → ℝ) b)
      (gradFun (I := I) g (v : M → ℝ) b)) := by
  have h := contMDiff_g_inner_of_smooth_sections (I := I) (M := M) g
    (gradG (I := I) g φ) (gradG (I := I) g v)
  refine h.congr ?_
  intro b
  simp only [grad_g_apply]

omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem bochner_polarised_pointwise
    (g : SmoothRiemannianMetric I M) (φ v : C^∞⟮I, M; ℝ⟯) (x : M) :
    ΔG (I := I) g ⟨_, (contMDiff_g_inner_grad_phi_grad_v (I := I) (M := M) g φ v)⟩ x =
      g.inner x
          (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g (ΔG (I := I) g v) x) +
        g.inner x
          (gradFun (I := I) g (v : M → ℝ) x)
          (gradFun (I := I) g (ΔG (I := I) g φ) x) +
        2 * hessPairingChart (I := I) g φ v x +
        2 * ricciTensor (I := I) g x
              (gradFun (I := I) g (φ : M → ℝ) x)
              (gradFun (I := I) g (v : M → ℝ) x) :=
  bochner_polarised_pointwise_of_smoothness (I := I) (M := M) g φ v
    (contMDiff_phi_add_v (I := I) (M := M) φ v)
    (contMDiff_phi_sub_v (I := I) (M := M) φ v)
    (contMDiff_g_inner_grad_phi_grad_v (I := I) (M := M) g φ v) x

omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem bochner_polarised_pointwise_oneSubLap
    (g : SmoothRiemannianMetric I M) (φ v : C^∞⟮I, M; ℝ⟯) (x : M) :
    g.inner x
        (gradFun (I := I) g (φ : M → ℝ) x)
        (gradFun (I := I) g (v : M → ℝ) x) -
      ΔG (I := I) g ⟨_, (contMDiff_g_inner_grad_phi_grad_v (I := I) (M := M) g φ v)⟩ x =
      g.inner x
          (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g (v : M → ℝ) x)
        - g.inner x
            (gradFun (I := I) g (v : M → ℝ) x)
            (gradFun (I := I) g (ΔG (I := I) g φ) x)
        - g.inner x
            (gradFun (I := I) g (φ : M → ℝ) x)
            (gradFun (I := I) g (ΔG (I := I) g v) x)
        - 2 * hessPairingChart (I := I) g φ v x
        - 2 * ricciTensor (I := I) g x
              (gradFun (I := I) g (φ : M → ℝ) x)
              (gradFun (I := I) g (v : M → ℝ) x) :=
  bochner_polarised_pointwise_oneSubLap_of_smoothness (I := I) (M := M) g φ v
    (contMDiff_phi_add_v (I := I) (M := M) φ v)
    (contMDiff_phi_sub_v (I := I) (M := M) φ v)
    (contMDiff_g_inner_grad_phi_grad_v (I := I) (M := M) g φ v) x

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma gradInnerSmoothBundle_toFun
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (b : M) :
    (gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun b =
      g.inner b
        (gradFun (I := I) g (φ : M → ℝ) b)
        (gradFun (I := I) g v.toFun b) :=
  rfl

omit [T2Space M] [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma Δ_g_gradInnerSmoothBundle_eq_contMDiff_g_inner
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (x : M) :
    ΔG (I := I) g ⟨(gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun,
      (gradInnerSmoothBundle (I := I) (M := M) g φ v).smooth⟩ x =
      ΔG (I := I) g ⟨_, (contMDiff_g_inner_grad_phi_grad_v (I := I) (M := M) g φ ⟨v.toFun,
        v.smooth⟩)⟩ x := by
  apply Δ_g_congr_func

end BochnerPolarisedLpSmooth
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/Bochner/PolarisedLpSmooth.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/Bochner/PolarisedLp.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace BochnerPolarisedLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Analysis.Laplacian.GradInnerLpIdentity
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.HessianPairingChart
open DifferentialGeometry.Analysis.Laplacian.HessianPairingLapDom
open DifferentialGeometry.Analysis.Laplacian.GradInnerLaplacianRhs
open DifferentialGeometry.Analysis.Laplacian.GradInnerLaplacianVariational
open DifferentialGeometry.Analysis.Laplacian.RicciPairingCLM
open DifferentialGeometry.Analysis.Laplacian.BochnerPolarised
open DifferentialGeometry.Analysis.Laplacian.BochnerPolarisedLpSmooth
open DifferentialGeometry.Analysis.Laplacian.GradInnerLaplacianDomain

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem H1ComplToLp_injOn_laplacianDomain
    (g : SmoothRiemannianMetric I M)
    {w₁ w₂ : H1Compl (I := I) (M := M) g}
    (hw₁ : w₁ ∈ laplacianDomain (I := I) (M := M) g)
    (hw₂ : w₂ ∈ laplacianDomain (I := I) (M := M) g)
    (heq : H1ComplToLp (I := I) (M := M) g w₁ =
      H1ComplToLp (I := I) (M := M) g w₂) :
    w₁ = w₂ := by
  classical
  set f₁ := laplacianDomain.preimage (I := I) (M := M) g ⟨w₁, hw₁⟩ with hf₁_def
  set f₂ := laplacianDomain.preimage (I := I) (M := M) g ⟨w₂, hw₂⟩ with hf₂_def
  have hw₁_eq : w₁ = resolvent (I := I) (M := M) g f₁ := by
    rw [hf₁_def]
    exact (resolvent_laplacianDomain_preimage_eq (I := I) (M := M) g ⟨w₁, hw₁⟩).symm
  have hw₂_eq : w₂ = resolvent (I := I) (M := M) g f₂ := by
    rw [hf₂_def]
    exact (resolvent_laplacianDomain_preimage_eq (I := I) (M := M) g ⟨w₂, hw₂⟩).symm
  have h_var₁ : ∀ v : H1Compl g,
      ⟪w₁, v⟫_ℝ = ⟪H1ComplToLp (I := I) (M := M) g v, f₁⟫_ℝ := by
    intro v
    rw [hw₁_eq]
    exact resolvent_inner_eq_lpFunctional (I := I) (M := M) g f₁ v
  have h_var₂ : ∀ v : H1Compl g,
      ⟪w₂, v⟫_ℝ = ⟪H1ComplToLp (I := I) (M := M) g v, f₂⟫_ℝ := by
    intro v
    rw [hw₂_eq]
    exact resolvent_inner_eq_lpFunctional (I := I) (M := M) g f₂ v
  have h_diff_var : ∀ v : H1Compl g,
      ⟪w₁ - w₂, v⟫_ℝ =
        ⟪H1ComplToLp (I := I) (M := M) g v, f₁ - f₂⟫_ℝ := by
    intro v
    rw [inner_sub_left, inner_sub_right]
    rw [h_var₁ v, h_var₂ v]
  specialize h_diff_var (w₁ - w₂)
  have h_H1ComplToLp_diff : H1ComplToLp (I := I) (M := M) g (w₁ - w₂) = 0 := by
    rw [(H1ComplToLp (I := I) (M := M) g).map_sub]
    rw [heq, sub_self]
  rw [h_H1ComplToLp_diff, inner_zero_left] at h_diff_var
  rw [real_inner_self_eq_norm_sq] at h_diff_var
  have h_norm_zero : ‖w₁ - w₂‖ = 0 := by
    have h_pow_zero : ‖w₁ - w₂‖ ^ 2 = 0 := h_diff_var
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h_pow_zero
  have h_sub_zero : w₁ - w₂ = 0 := norm_eq_zero.mp h_norm_zero
  exact sub_eq_zero.mp h_sub_zero

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem preimageLift_smoothCase
    (g : SmoothRiemannianMetric I M) (v : SmoothScalar g) :
    preimageLift (I := I) (M := M) g
        (smoothToH1Compl_mem_laplacianDomainPow_two (I := I) (M := M) g v) =
      smoothToH1Compl (I := I) (M := M) g v.oneSubLapClassical := by
  classical
  set u_h := smoothToH1Compl (I := I) (M := M) g v
  set hu_h := smoothToH1Compl_mem_laplacianDomainPow_two (I := I) (M := M) g v
  set hu_dom : u_h ∈ laplacianDomain (I := I) (M := M) g :=
    laplacianDomainPow_succ_subset_laplacianDomain
      (I := I) (M := M) g 1 hu_h
  have h_pl_dom : preimageLift (I := I) (M := M) g hu_h ∈
      laplacianDomain (I := I) (M := M) g :=
    preimageLift_mem_laplacianDomain (I := I) (M := M) g hu_h
  have h_st_dom : smoothToH1Compl (I := I) (M := M) g v.oneSubLapClassical ∈
      laplacianDomain (I := I) (M := M) g :=
    smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v.oneSubLapClassical
  have h_pl_H1ComplToLp :
      H1ComplToLp (I := I) (M := M) g
          (preimageLift (I := I) (M := M) g hu_h) =
        laplacianDomain.preimage (I := I) (M := M) g
          ⟨u_h, hu_dom⟩ :=
    H1ComplToLp_preimageLift (I := I) (M := M) g hu_h
  have h_st_H1ComplToLp :
      H1ComplToLp (I := I) (M := M) g
          (smoothToH1Compl (I := I) (M := M) g v.oneSubLapClassical) =
        smoothToLp (I := I) (M := M) g v.oneSubLapClassical :=
    H1ComplToLp_smoothToH1Compl (I := I) (M := M) g v.oneSubLapClassical
  have h_preimage_eq :
      laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩ =
        smoothToLp (I := I) (M := M) g v.oneSubLapClassical := by
    apply resolvent_injective (I := I) (M := M) g
    rw [resolvent_laplacianDomain_preimage_eq]
    exact smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M) v
  have h_H1ComplToLp_eq :
      H1ComplToLp (I := I) (M := M) g
          (preimageLift (I := I) (M := M) g hu_h) =
        H1ComplToLp (I := I) (M := M) g
          (smoothToH1Compl (I := I) (M := M) g v.oneSubLapClassical) := by
    rw [h_pl_H1ComplToLp, h_st_H1ComplToLp, h_preimage_eq]
  exact H1ComplToLp_injOn_laplacianDomain (I := I) (M := M) g h_pl_dom h_st_dom
    h_H1ComplToLp_eq

omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerLapU_smoothCase
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    gradInnerLapU (I := I) (M := M) g φ
        (smoothToH1Compl_mem_laplacianDomainPow_two
          (I := I) (M := M) g v) =
      smoothToLp (I := I) (M := M) g
          (gradInnerSmoothBundle (I := I) (M := M) g φ v) -
        smoothToLp (I := I) (M := M) g
          (gradInnerSmoothBundle (I := I) (M := M) g φ
            v.oneSubLapClassical) := by
  classical
  rw [gradInnerLapU_eq_sub]
  rw [gradInnerCLM_smoothToH1Compl_eq_smoothToLp]
  rw [preimageLift_smoothCase]
  rw [gradInnerCLM_smoothToH1Compl_eq_smoothToLp]

omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [SigmaCompactSpace M] in
theorem v_sub_oneSubLap_eq_lap
    (g : SmoothRiemannianMetric I M) (v : SmoothScalar g) (x : M) :
    v.toFun x - v.oneSubLapClassical.toFun x = ΔG (I := I) g ⟨v.toFun, v.smooth⟩ x := by
  rw [SmoothScalar.oneSubLapClassical_toFun, Pi.sub_apply]
  ring

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerSmoothBundle_sub_oneSubLap_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (b : M) :
    (gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun b -
        (gradInnerSmoothBundle (I := I) (M := M) g φ
          v.oneSubLapClassical).toFun b =
      g.inner b (gradFun (I := I) g (φ : M → ℝ) b)
        (gradFun (I := I) g (ΔG (I := I) g ⟨v.toFun, v.smooth⟩) b) := by
  classical
  rw [gradInnerSmoothBundle_apply, gradInnerSmoothBundle_apply]
  have hv_diff : MDifferentiableAt I 𝓘(ℝ, ℝ) v.toFun b :=
    v.smooth.mdifferentiable (by simp) b
  have hvl_diff : MDifferentiableAt I 𝓘(ℝ, ℝ) v.oneSubLapClassical.toFun b :=
    v.oneSubLapClassical.smooth.mdifferentiable (by simp) b
  have hΔv_diff : MDifferentiableAt I 𝓘(ℝ, ℝ) (ΔG (I := I) g ⟨v.toFun, v.smooth⟩) b :=
    (Δ_g_contMDiff (I := I) g ⟨v.toFun, v.smooth⟩).mdifferentiable (by simp) b
  have h_inner_sub : g.inner b
        (gradFun (I := I) g (φ : M → ℝ) b)
        (gradFun (I := I) g v.toFun b) -
      g.inner b
        (gradFun (I := I) g (φ : M → ℝ) b)
        (gradFun (I := I) g v.oneSubLapClassical.toFun b) =
      g.inner b
        (gradFun (I := I) g (φ : M → ℝ) b)
        (gradFun (I := I) g v.toFun b -
          gradFun (I := I) g v.oneSubLapClassical.toFun b) := by
    rw [(g.inner b (gradFun (I := I) g (φ : M → ℝ) b)).map_sub]
  rw [h_inner_sub]
  have h_grad_sub : gradFun (I := I) g v.toFun b -
        gradFun (I := I) g v.oneSubLapClassical.toFun b =
      gradFun (I := I) g
        (fun y : M => v.toFun y - v.oneSubLapClassical.toFun y) b := by
    rw [DifferentialGeometry.Geometry.Connection.gradFun_sub
      (I := I) g hv_diff hvl_diff]
  rw [h_grad_sub]
  have h_fun_eq : (fun y : M => v.toFun y - v.oneSubLapClassical.toFun y) =
      (fun y : M => ΔG (I := I) g ⟨v.toFun, v.smooth⟩ y) := by
    funext y
    exact v_sub_oneSubLap_eq_lap (I := I) (M := M) g v y
  rw [h_fun_eq]

noncomputable def smoothLaplacianAsScalar
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) : SmoothScalar g where
  toFun := ΔG (I := I) g φ
  smooth := Δ_g_contMDiff (I := I) g φ

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
@[simp] lemma smoothLaplacianAsScalar_toFun
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    (smoothLaplacianAsScalar (I := I) (M := M) g φ).toFun =
      ΔG (I := I) g φ := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
lemma smoothLaplacianBundle_toFun_eq_smoothLaplacianAsScalar
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    ((smoothLaplacianBundle (I := I) (M := M) g φ) : M → ℝ) =
      (smoothLaplacianAsScalar (I := I) (M := M) g φ).toFun := rfl

omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem oneSubLapClassical_gradInner_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (x : M) :
    (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical.toFun x =
      g.inner x
        (gradFun (I := I) g (φ : M → ℝ) x)
        (gradFun (I := I) g v.toFun x)
      - g.inner x
          (gradFun (I := I) g v.toFun x)
          (gradFun (I := I) g (ΔG (I := I) g φ) x)
      - g.inner x
          (gradFun (I := I) g (φ : M → ℝ) x)
          (gradFun (I := I) g (ΔG (I := I) g ⟨v.toFun, v.smooth⟩) x)
      - 2 * hessPairingChart (I := I) g φ
          ⟨v.toFun, v.smooth⟩ x
      - 2 * ricciTensor (I := I) g x
            (gradFun (I := I) g (φ : M → ℝ) x)
            (gradFun (I := I) g v.toFun x) := by
  classical
  rw [SmoothScalar.oneSubLapClassical_toFun, Pi.sub_apply]
  rw [gradInnerSmoothBundle_apply]
  have h_Δ_eq := Δ_g_gradInnerSmoothBundle_eq_contMDiff_g_inner
    (I := I) (M := M) g φ v x
  rw [h_Δ_eq]
  have h_polar := bochner_polarised_pointwise_oneSubLap (I := I) (M := M) g
    φ ⟨v.toFun, v.smooth⟩ x
  exact h_polar

theorem gradInnerLaplacianRhs_smooth_of_hessPairing
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_hess :
      hessPairingLpOnLapDom (I := I) (M := M) g φ
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1
            (smoothToH1Compl_mem_laplacianDomainPow_two
              (I := I) (M := M) g v)) =
        hessPairingSmoothLp (I := I) (M := M) g φ v) :
    gradInnerLaplacianRhs (I := I) (M := M) g φ
        (smoothToH1Compl_mem_laplacianDomainPow_two
          (I := I) (M := M) g v) =
      smoothToLp (I := I) (M := M) g
        (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical := by
  classical
  unfold gradInnerLaplacianRhs
  rw [gradInnerCLM_smoothToH1Compl_eq_smoothToLp (I := I) (M := M) g φ v]
  rw [gradInnerCLM_smoothToH1Compl_eq_smoothToLp (I := I) (M := M) g
      (smoothLaplacianBundle (I := I) (M := M) g φ) v]
  rw [gradInnerLapU_smoothCase (I := I) (M := M) g φ v]
  rw [ricciPairingCLM_smoothToH1Compl_eq_smoothToLp (I := I) (M := M) g φ v]
  rw [h_hess]
  apply MeasureTheory.Lp.ext
  set A1 := smoothToLp (I := I) (M := M) g
      (gradInnerSmoothBundle (I := I) (M := M) g φ v) with hA1_def
  set A2 := smoothToLp (I := I) (M := M) g
      (gradInnerSmoothBundle (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ) v) with hA2_def
  set A3 := smoothToLp (I := I) (M := M) g
      (gradInnerSmoothBundle (I := I) (M := M) g φ v) -
    smoothToLp (I := I) (M := M) g
      (gradInnerSmoothBundle (I := I) (M := M) g φ v.oneSubLapClassical) with hA3_def
  set A4 := ricciPairingSmooth (I := I) (M := M) g φ v with hA4_def
  set A5 := hessPairingSmoothLp (I := I) (M := M) g φ v with hA5_def
  set RHS := smoothToLp (I := I) (M := M) g
      (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical with hRHS_def
  have h_A1_coe : ((smoothToLp (I := I) (M := M) g
        (gradInnerSmoothBundle (I := I) (M := M) g φ v) :
        Lp ℝ 2 _) : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g]
      (gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun :=
    MemLp.coeFn_toLp
      (gradInnerSmoothBundle (I := I) (M := M) g φ v).memLp_two
  have h_A2_coe : ((smoothToLp (I := I) (M := M) g
        (gradInnerSmoothBundle (I := I) (M := M) g
          (smoothLaplacianBundle (I := I) (M := M) g φ) v) :
        Lp ℝ 2 _) : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g]
      (gradInnerSmoothBundle (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ) v).toFun :=
    MemLp.coeFn_toLp
      (gradInnerSmoothBundle (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ) v).memLp_two
  have h_A3a_coe : ((smoothToLp (I := I) (M := M) g
        (gradInnerSmoothBundle (I := I) (M := M) g φ v) :
        Lp ℝ 2 _) : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g]
      (gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun :=
    MemLp.coeFn_toLp
      (gradInnerSmoothBundle (I := I) (M := M) g φ v).memLp_two
  have h_A3b_coe : ((smoothToLp (I := I) (M := M) g
        (gradInnerSmoothBundle (I := I) (M := M) g φ v.oneSubLapClassical) :
        Lp ℝ 2 _) : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g]
      (gradInnerSmoothBundle (I := I) (M := M) g φ v.oneSubLapClassical).toFun :=
    MemLp.coeFn_toLp
      (gradInnerSmoothBundle (I := I) (M := M) g φ v.oneSubLapClassical).memLp_two
  have h_A4_coe := ricciPairingSmooth_coeFn (I := I) (M := M) g φ v
  have h_A5_coe := hessPairingSmoothLp_coeFn (I := I) (M := M) g φ v
  have h_RHS_coe : ((smoothToLp (I := I) (M := M) g
        (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical :
        Lp ℝ 2 _) : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g]
      (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical.toFun :=
    MemLp.coeFn_toLp
      (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical.memLp_two
  have h_A3_diff_coe : (A3 : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g]
    fun b : M =>
      (gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun b -
        (gradInnerSmoothBundle (I := I) (M := M) g φ v.oneSubLapClassical).toFun b := by
    change ((smoothToLp (I := I) (M := M) g
        (gradInnerSmoothBundle (I := I) (M := M) g φ v) -
      smoothToLp (I := I) (M := M) g
        (gradInnerSmoothBundle (I := I) (M := M) g φ v.oneSubLapClassical) : Lp ℝ 2 _) :
        M → ℝ) =ᵐ[_] _
    have h_sub := MeasureTheory.Lp.coeFn_sub
      (smoothToLp (I := I) (M := M) g
        (gradInnerSmoothBundle (I := I) (M := M) g φ v))
      (smoothToLp (I := I) (M := M) g
        (gradInnerSmoothBundle (I := I) (M := M) g φ v.oneSubLapClassical))
    refine h_sub.trans ?_
    filter_upwards [h_A3a_coe, h_A3b_coe] with b h_a h_b
    rw [Pi.sub_apply]
    rw [h_a, h_b]
  set LHS := A1 - A2 - A3 - (2 : ℝ) • A4 - (2 : ℝ) • A5 with hLHS_def
  have h_step1 : ((A1 - A2 : Lp ℝ 2 _) : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g]
    fun b => (gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun b -
      (gradInnerSmoothBundle (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ) v).toFun b := by
    refine (MeasureTheory.Lp.coeFn_sub A1 A2).trans ?_
    filter_upwards [h_A1_coe, h_A2_coe] with b h_a1 h_a2
    rw [Pi.sub_apply, h_a1, h_a2]
  have h_step2 : ((A1 - A2 - A3 : Lp ℝ 2 _) : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g]
    fun b => ((gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun b -
      (gradInnerSmoothBundle (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ) v).toFun b) -
      ((gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun b -
        (gradInnerSmoothBundle (I := I) (M := M) g φ v.oneSubLapClassical).toFun b) := by
    refine (MeasureTheory.Lp.coeFn_sub (A1 - A2) A3).trans ?_
    filter_upwards [h_step1, h_A3_diff_coe] with b h_12 h_3
    rw [Pi.sub_apply, h_12, h_3]
  have h_A4_smul_coe : (((2 : ℝ) • A4 : Lp ℝ 2 _) : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g]
    fun b => 2 * ricciTensor (I := I) g b
      (gradFun (I := I) g (φ : M → ℝ) b)
      (gradFun (I := I) g v.toFun b) := by
    refine (MeasureTheory.Lp.coeFn_smul (2 : ℝ) A4).trans ?_
    filter_upwards [h_A4_coe] with b h_a4
    rw [Pi.smul_apply, h_a4]
    rfl
  have h_step3 : ((A1 - A2 - A3 - (2 : ℝ) • A4 : Lp ℝ 2 _) : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g]
    fun b => (((gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun b -
        (gradInnerSmoothBundle (I := I) (M := M) g
          (smoothLaplacianBundle (I := I) (M := M) g φ) v).toFun b) -
        ((gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun b -
          (gradInnerSmoothBundle (I := I) (M := M) g φ v.oneSubLapClassical).toFun b)) -
      2 * ricciTensor (I := I) g b
        (gradFun (I := I) g (φ : M → ℝ) b)
        (gradFun (I := I) g v.toFun b) := by
    refine (MeasureTheory.Lp.coeFn_sub (A1 - A2 - A3) ((2 : ℝ) • A4)).trans ?_
    filter_upwards [h_step2, h_A4_smul_coe] with b h_123 h_4
    rw [Pi.sub_apply, h_123, h_4]
  have h_A5_smul_coe : (((2 : ℝ) • A5 : Lp ℝ 2 _) : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g]
    fun b => 2 * hessPairingChart (I := I) g φ
      ⟨v.toFun, v.smooth⟩ b := by
    refine (MeasureTheory.Lp.coeFn_smul (2 : ℝ) A5).trans ?_
    filter_upwards [h_A5_coe] with b h_a5
    rw [Pi.smul_apply, h_a5]
    rfl
  have h_LHS_coe : (LHS : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g]
    fun b => ((((gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun b -
          (gradInnerSmoothBundle (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) v).toFun b) -
          ((gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun b -
            (gradInnerSmoothBundle (I := I) (M := M) g φ v.oneSubLapClassical).toFun b)) -
          2 * ricciTensor (I := I) g b
            (gradFun (I := I) g (φ : M → ℝ) b)
            (gradFun (I := I) g v.toFun b)) -
        2 * hessPairingChart (I := I) g φ
          ⟨v.toFun, v.smooth⟩ b := by
    refine (MeasureTheory.Lp.coeFn_sub (A1 - A2 - A3 - (2 : ℝ) • A4) ((2 : ℝ) • A5)).trans ?_
    filter_upwards [h_step3, h_A5_smul_coe] with b h_1234 h_5
    rw [Pi.sub_apply, h_1234, h_5]
  have h_RHS_coe' : (RHS : M → ℝ) =ᵐ[
      riemannianVolumeMeasure (I := I) (M := M) g]
    fun b => (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical.toFun b := by
    change ((smoothToLp (I := I) (M := M) g
      (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical :
      Lp ℝ 2 _) : M → ℝ) =ᵐ[_] _
    exact h_RHS_coe
  refine h_LHS_coe.trans ?_
  refine EventuallyEq.symm ?_
  refine h_RHS_coe'.trans ?_
  refine Filter.Eventually.of_forall ?_
  intro b
  beta_reduce
  rw [oneSubLapClassical_gradInner_apply (I := I) (M := M) g φ v b]
  simp only [gradInnerSmoothBundle_apply]
  have h_phi_sym : g.inner b
        (gradFun (I := I) g
          ((smoothLaplacianBundle (I := I) (M := M) g φ) : M → ℝ) b)
        (gradFun (I := I) g v.toFun b) =
      g.inner b
        (gradFun (I := I) g v.toFun b)
        (gradFun (I := I) g (ΔG (I := I) g φ) b) := by
    rw [show ((smoothLaplacianBundle (I := I) (M := M) g φ) : M → ℝ) =
        ΔG (I := I) g φ from rfl]
    exact g.symm b _ _
  rw [h_phi_sym]
  have h_diff_eq : g.inner b
        (gradFun (I := I) g (φ : M → ℝ) b)
        (gradFun (I := I) g v.toFun b) -
      g.inner b
        (gradFun (I := I) g (φ : M → ℝ) b)
        (gradFun (I := I) g v.oneSubLapClassical.toFun b) =
      g.inner b
        (gradFun (I := I) g (φ : M → ℝ) b)
        (gradFun (I := I) g (ΔG (I := I) g ⟨v.toFun, v.smooth⟩) b) := by
    have h := gradInnerSmoothBundle_sub_oneSubLap_apply (I := I) (M := M) g φ v b
    rw [gradInnerSmoothBundle_apply, gradInnerSmoothBundle_apply] at h
    exact h
  linarith [h_diff_eq]

theorem gradInnerLaplacianRhs_smooth_eq_of_hessPairing
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_hess :
      hessPairingLpOnLapDom (I := I) (M := M) g φ
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1
            (smoothToH1Compl_mem_laplacianDomainPow_two
              (I := I) (M := M) g v)) =
        hessPairingSmoothLp (I := I) (M := M) g φ v) :
    gradInnerLaplacianRhs (I := I) (M := M) g φ
        (smoothToH1Compl_mem_laplacianDomainPow_two (I := I) (M := M) g v) =
      smoothToLp (I := I) (M := M) g
        (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical := by
  exact gradInnerLaplacianRhs_smooth_of_hessPairing
    (I := I) (M := M) g φ v h_hess

end BochnerPolarisedLp
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/Bochner/PolarisedLp.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/GradInner/Laplacian/Smooth.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace GradInnerLaplacianSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Analysis.Laplacian.GradInnerLpIdentity
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.HessianPairingChart
open DifferentialGeometry.Analysis.Laplacian.HessianPairingLapDom
open DifferentialGeometry.Analysis.Laplacian.GradInnerLaplacianRhs
open DifferentialGeometry.Analysis.Laplacian.GradInnerLaplacianVariational
open DifferentialGeometry.Analysis.Laplacian.RicciPairingCLM
open DifferentialGeometry.Analysis.Laplacian.GradInnerLaplacianDomain
open DifferentialGeometry.Analysis.Laplacian.BochnerPolarisedLp

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem gradInnerCLM_eq_H1ComplToLp_resolvent_smooth_of_hessHypothesis
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_hess :
      hessPairingLpOnLapDom (I := I) (M := M) g φ
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1
            (smoothToH1Compl_mem_laplacianDomainPow_two
              (I := I) (M := M) g v)) =
        hessPairingSmoothLp (I := I) (M := M) g φ v) :
    gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      H1ComplToLp (I := I) (M := M) g
        (resolvent (I := I) (M := M) g
          (gradInnerLaplacianRhs (I := I) (M := M) g φ
            (smoothToH1Compl_mem_laplacianDomainPow_two
              (I := I) (M := M) g v))) :=
  gradInnerCLM_smoothToH1Compl_eq_resolvent_of_rhs_identification (I := I) (M := M) g φ v
    (gradInnerLaplacianRhs_smooth_eq_of_hessPairing
      (I := I) (M := M) g φ v h_hess)

theorem gradInnerCLM_smoothToH1Compl_mem_image_laplacianDomain_of_hessHypothesis
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_hess :
      hessPairingLpOnLapDom (I := I) (M := M) g φ
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1
            (smoothToH1Compl_mem_laplacianDomainPow_two
              (I := I) (M := M) g v)) =
        hessPairingSmoothLp (I := I) (M := M) g φ v) :
    gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) :=
  gradInnerCLM_smoothToH1Compl_mem_image_laplacianDomain_of_rhs_identification
    (I := I) (M := M) g φ v
    (gradInnerLaplacianRhs_smooth_eq_of_hessPairing
      (I := I) (M := M) g φ v h_hess)

theorem smoothMulH1Compl_smoothToH1Compl_mem_laplacianDomainPow_two_of_rhs_identification
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_hess :
      hessPairingLpOnLapDom (I := I) (M := M) g φ
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1
            (smoothToH1Compl_mem_laplacianDomainPow_two
              (I := I) (M := M) g v)) =
        hessPairingSmoothLp (I := I) (M := M) g φ v) :
    smoothMulH1Compl (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) ∈
      laplacianDomainPow (I := I) (M := M) g 2 :=
  smoothMulH1Compl_mem_pow_two_of_variational_identity
    (I := I) (M := M) g φ
    (smoothToH1Compl_mem_laplacianDomainPow_two (I := I) (M := M) g v)
    (gradInnerCLM_eq_H1ComplToLp_resolvent_smooth_of_hessHypothesis
      (I := I) (M := M) g φ v h_hess)

theorem smoothCase_variational_identity_of_hessHypothesis
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_hess :
      hessPairingLpOnLapDom (I := I) (M := M) g φ
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1
            (smoothToH1Compl_mem_laplacianDomainPow_two
              (I := I) (M := M) g v)) =
        hessPairingSmoothLp (I := I) (M := M) g φ v) :
    gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      H1ComplToLp (I := I) (M := M) g
        (resolvent (I := I) (M := M) g
          (gradInnerLaplacianRhs (I := I) (M := M) g φ
            (smoothToH1Compl_mem_laplacianDomainPow_two
              (I := I) (M := M) g v))) :=
  gradInnerCLM_eq_H1ComplToLp_resolvent_smooth_of_hessHypothesis
    (I := I) (M := M) g φ v h_hess

end GradInnerLaplacianSmooth
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/GradInner/Laplacian/Smooth.lean ======
