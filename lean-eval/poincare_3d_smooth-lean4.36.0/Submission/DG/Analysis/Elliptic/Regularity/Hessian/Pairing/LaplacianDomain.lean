-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/Regularity/GradInner/Laplacian/LpIdentity.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/Lp/Basic.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/GradInner/Laplacian/Rhs/Pairings.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/Ricci/DualNorm.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/Ricci/PairingCLM.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/Pairing/Chart.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/Pairing/LaplacianDomain.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication.H1Completion
import Submission.DG.Analysis.Elliptic.Regularity.Iterated.Defs
import Submission.DG.Analysis.Elliptic.Regularity.Iterated.Bootstrap.H2RegularitySuccessor
import Submission.DG.Analysis.Elliptic.MetricExtension
import Submission.DG.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev
import Submission.DG.Analysis.Sobolev.Euclidean.Density
import Submission.DG.Analysis.Sobolev.Chart.Defs
import Submission.DG.Analysis.Sobolev.Approximation.Density.Smooth
import Submission.DG.Geometry.Curvature.Bochner.Scalar.CoordinateFormula
import Submission.DG.Geometry.Operator.Gradient.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Submission.DG.Analysis.Elliptic.Lichnerowicz
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Submission.DG.Analysis.Sobolev.Chart.ChartTransition.MeasurablePullback
import Submission.DG.Analysis.Integration.Measure.Chart.MeasureComparison

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/GradInner/Laplacian/LpIdentity.lean ======
section

open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace GradInnerLpIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Laplacian.MetricExtension

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private lemma sub_rearrange_three {α : Type*} [AddCommGroup α] {a b c d : α}
    (h : a = b - c - d) : c = b - a - d := by
  have hcomp : c = b - (b - c - d) - d := by abel
  rw [← h] at hcomp
  exact hcomp

private lemma add_sub_rearrange {α : Type*} [AddCommGroup α] {a b c d : α}
    (h : a + b = c - d) : a = c - b - d := by
  have : a = c - d - b := by
    rw [← h]; abel
  rw [this]; abel

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_eq_two_inv_preimageDiff
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_dom : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    (2 : ℝ) • gradInnerCLM (I := I) (M := M) g φ u_h =
      smoothMulLp (I := I) (M := M) g φ
          (laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩) -
        laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h,
            smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g φ hu_dom⟩ -
        smoothMulLp (I := I) (M := M) g
          (smoothLaplacianBundle (I := I) (M := M) g φ)
          (H1ComplToLp (I := I) (M := M) g u_h) := by
  classical
  have h_preimage :=
    laplacianDomain_preimage_smoothMulH1Compl (I := I) (M := M) g φ hu_dom
  unfold leibnizCompensatedSourceOfSmoothFactor at h_preimage
  have h_diff_eq :
      H1ComplToLp (I := I) (M := M) g u_h -
        laplacianOp (I := I) (M := M) g ⟨u_h, hu_dom⟩ =
      laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩ := by
    rw [laplacianOp_apply]
    abel
  rw [h_diff_eq] at h_preimage
  have h_residual_apply := leibnizCompensatedSourceResidualCLMOfSmoothFactor_apply
    (I := I) (M := M) g φ u_h
  rw [h_residual_apply] at h_preimage
  have h_rearrange :
      smoothMulLp (I := I) (M := M) g φ
          (laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩) +
        (-((2 : ℝ) • gradInnerCLM (I := I) (M := M) g φ u_h) -
          smoothMulLp (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ)
            (H1ComplToLp (I := I) (M := M) g u_h)) =
      laplacianDomain.preimage (I := I) (M := M) g
        ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h,
          smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g φ hu_dom⟩ :=
    h_preimage.symm
  rw [← h_rearrange]
  abel

noncomputable def preimageLift
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    H1Compl (I := I) (M := M) g :=
  Classical.choose (laplacianDomainPow_two_preimage_eq (I := I) (M := M) g hu_h)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma preimageLift_mem_laplacianDomain
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    preimageLift (I := I) (M := M) g hu_h ∈
      laplacianDomain (I := I) (M := M) g :=
  (Classical.choose_spec (laplacianDomainPow_two_preimage_eq
    (I := I) (M := M) g hu_h)).1

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma H1ComplToLp_preimageLift
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    H1ComplToLp (I := I) (M := M) g
        (preimageLift (I := I) (M := M) g hu_h) =
      laplacianDomain.preimage (I := I) (M := M) g
        ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h⟩ :=
  (Classical.choose_spec (laplacianDomainPow_two_preimage_eq
    (I := I) (M := M) g hu_h)).2

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothMulLp_preimage_in_image_laplacianDomain
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    smoothMulLp (I := I) (M := M) g φ
        (laplacianDomain.preimage (I := I) (M := M) g
          ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h⟩) ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
  classical
  have hvH_mem := preimageLift_mem_laplacianDomain (I := I) (M := M) g hu_h
  have h_sM_mem := smoothMulH1Compl_mem_laplacianDomain
    (I := I) (M := M) g φ hvH_mem
  refine ⟨smoothMulH1Compl (I := I) (M := M) g φ
    (preimageLift (I := I) (M := M) g hu_h), ?_, ?_⟩
  · exact h_sM_mem
  · rw [H1ComplToLp_smoothMulH1Compl]
    rw [H1ComplToLp_preimageLift]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothMulLp_DeltaPhi_in_image_laplacianDomain
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_dom : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    smoothMulLp (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ)
        (H1ComplToLp (I := I) (M := M) g u_h) ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
  classical
  have h_sM_mem := smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g
    (smoothLaplacianBundle (I := I) (M := M) g φ) hu_dom
  refine ⟨smoothMulH1Compl (I := I) (M := M) g
    (smoothLaplacianBundle (I := I) (M := M) g φ) u_h, ?_, ?_⟩
  · exact h_sM_mem
  · rw [H1ComplToLp_smoothMulH1Compl]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothMulH1Compl_mem_pow_two_of_gradInnerCLM_mem_image
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_grad : gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g))) :
    smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      laplacianDomainPow (I := I) (M := M) g 2 := by
  classical
  have hu_dom := laplacianDomainPow_succ_subset_laplacianDomain
    (I := I) (M := M) g 1 hu_h
  have h_lp_identity :
      laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h,
            smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g φ hu_dom⟩ =
        smoothMulLp (I := I) (M := M) g φ
            (laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩) -
          (2 : ℝ) • gradInnerCLM (I := I) (M := M) g φ u_h -
          smoothMulLp (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ)
            (H1ComplToLp (I := I) (M := M) g u_h) := by
    have h := gradInnerCLM_eq_two_inv_preimageDiff
      (I := I) (M := M) g φ hu_dom
    exact sub_rearrange_three h
  have h1 := smoothMulLp_preimage_in_image_laplacianDomain
    (I := I) (M := M) g φ hu_h
  obtain ⟨w1, hw1_dom, hw1_eq⟩ := h1
  obtain ⟨w2, hw2_dom, hw2_eq⟩ := h_grad
  have h3 := smoothMulLp_DeltaPhi_in_image_laplacianDomain
    (I := I) (M := M) g φ hu_dom
  obtain ⟨w3, hw3_dom, hw3_eq⟩ := h3
  have h_in_image :
      laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h,
            smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g φ hu_dom⟩ ∈
        Set.image (H1ComplToLp (I := I) (M := M) g)
          (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
    refine ⟨w1 - (2 : ℝ) • w2 - w3, ?_, ?_⟩
    · refine sub_mem (sub_mem hw1_dom ?_) hw3_dom
      exact (laplacianDomain (I := I) (M := M) g).smul_mem (2 : ℝ) hw2_dom
    · rw [map_sub, map_sub, map_smul]
      rw [hw1_eq, hw2_eq, hw3_eq]
      exact h_lp_identity.symm
  obtain ⟨w, hw_dom, hw_eq⟩ := h_in_image
  obtain ⟨f, hf⟩ := (laplacianDomain_mem_iff (I := I) (M := M) g).mp hw_dom
  rw [show (2 : ℕ) = 1 + 1 from rfl]
  rw [laplacianDomainPow_succ_mem_iff]
  refine ⟨f, ?_⟩
  rw [iteratedResolventL2_one]
  have h1 : (smoothMulH1Compl (I := I) (M := M) g φ u_h : H1Compl g) =
      resolvent (I := I) (M := M) g
        (laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h,
            smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g φ hu_dom⟩) := by
    rw [resolvent_laplacianDomain_preimage_eq]
  rw [h1]
  congr 1
  rw [← hw_eq]
  rw [hf]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_mem_image_of_smoothMulH1Compl_mem_pow_two
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_sM : smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
  classical
  have hu_dom := laplacianDomainPow_succ_subset_laplacianDomain
    (I := I) (M := M) g 1 hu_h
  have h_sM_dom := laplacianDomainPow_succ_subset_laplacianDomain
    (I := I) (M := M) g 1 h_sM
  have h_preimage_unique :
      laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h,
            smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g φ hu_dom⟩ =
        laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h, h_sM_dom⟩ := by
    rfl
  have h_identity := gradInnerCLM_eq_two_inv_preimageDiff
    (I := I) (M := M) g φ hu_dom
  have h1 := smoothMulLp_preimage_in_image_laplacianDomain
    (I := I) (M := M) g φ hu_h
  obtain ⟨w1, hw1_dom, hw1_eq⟩ := h1
  have w2_eq := H1ComplToLp_preimageLift (I := I) (M := M) g h_sM
  have w2_dom := preimageLift_mem_laplacianDomain (I := I) (M := M) g h_sM
  have h3 := smoothMulLp_DeltaPhi_in_image_laplacianDomain
    (I := I) (M := M) g φ hu_dom
  obtain ⟨w3, hw3_dom, hw3_eq⟩ := h3
  refine ⟨(1/2 : ℝ) • (w1 - preimageLift (I := I) (M := M) g h_sM - w3), ?_, ?_⟩
  · refine (laplacianDomain (I := I) (M := M) g).smul_mem (1/2 : ℝ) ?_
    refine sub_mem (sub_mem hw1_dom w2_dom) hw3_dom
  · rw [map_smul, map_sub, map_sub]
    rw [hw1_eq, w2_eq, hw3_eq]
    rw [h_preimage_unique.symm]
    rw [← h_identity]
    rw [smul_smul]
    norm_num

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothMulH1Compl_mem_pow_two_iff_gradInnerCLM_mem_image
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      laplacianDomainPow (I := I) (M := M) g 2 ↔
    gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
  refine ⟨gradInnerCLM_mem_image_of_smoothMulH1Compl_mem_pow_two
    (I := I) (M := M) g φ hu_h, ?_⟩
  exact smoothMulH1Compl_mem_pow_two_of_gradInnerCLM_mem_image
    (I := I) (M := M) g φ hu_h

noncomputable def gradInnerSmoothBundle
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    SmoothScalar g where
  toFun := fun x => g.inner x (gradFun (I := I) g (φ : C^∞⟮I, M; ℝ⟯) x)
    (gradFun (I := I) g v.toFun x)
  smooth := by
    let vSmooth : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨v.toFun, v.smooth⟩
    have h := contMDiff_g_inner_of_smooth_sections (I := I) (M := M) g
      (gradG (I := I) g φ) (gradG (I := I) g vSmooth)
    refine h.congr ?_
    intro x
    change g.inner x ((gradG (I := I) g φ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((gradG (I := I) g vSmooth :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
        g.inner x (gradFun (I := I) g φ x) (gradFun (I := I) g v.toFun x)
    rw [grad_g_apply, grad_g_apply]
    rw [show (vSmooth : M → ℝ) = v.toFun from rfl]

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma gradInnerSmoothBundle_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) (x : M) :
    (gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun x =
      g.inner x (gradFun (I := I) g φ x) (gradFun (I := I) g v.toFun x) := rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerSmooth_eq_smoothToLp_bundle
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    gradInnerSmooth (I := I) (M := M) g φ v =
      smoothToLp (I := I) (M := M) g
        (gradInnerSmoothBundle (I := I) (M := M) g φ v) := by
  apply MeasureTheory.Lp.ext
  refine (gradInnerSmooth_coeFn (I := I) (M := M) g φ v).trans ?_
  refine (MemLp.coeFn_toLp (gradInnerSmoothBundle (I := I) (M := M) g φ v).memLp_two).symm.trans ?_
  refine Filter.Eventually.of_forall ?_
  intro x; rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_smoothToH1Compl_mem_image_laplacianDomain
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
  classical
  refine ⟨smoothToH1Compl (I := I) (M := M) g
    (gradInnerSmoothBundle (I := I) (M := M) g φ v), ?_, ?_⟩
  · exact smoothToH1Compl_mem_laplacianDomain
      (I := I) (M := M) (gradInnerSmoothBundle (I := I) (M := M) g φ v)
  · rw [H1ComplToLp_smoothToH1Compl]
    rw [gradInnerCLM_smoothToH1Compl]
    rw [gradInnerSmooth_eq_smoothToLp_bundle]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothToH1Compl_mem_laplacianDomainPow_two
    (g : SmoothRiemannianMetric I M) (v : SmoothScalar g) :
    smoothToH1Compl (I := I) (M := M) g v ∈
      laplacianDomainPow (I := I) (M := M) g 2 := by
  classical
  rw [show (2 : ℕ) = 1 + 1 from rfl]
  rw [laplacianDomainPow_succ_mem_iff]
  refine ⟨smoothToLp (I := I) (M := M) g
    v.oneSubLapClassical.oneSubLapClassical, ?_⟩
  rw [iteratedResolventL2_one]
  rw [smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M) v]
  congr 1
  rw [show resolventL2 (I := I) (M := M) g
        (smoothToLp (I := I) (M := M) g v.oneSubLapClassical.oneSubLapClassical) =
      H1ComplToLp (I := I) (M := M) g
        (resolvent (I := I) (M := M) g
          (smoothToLp (I := I) (M := M) g v.oneSubLapClassical.oneSubLapClassical)) from rfl]
  rw [← smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M)
    v.oneSubLapClassical]
  rw [H1ComplToLp_smoothToH1Compl]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothMulH1Compl_smoothToH1Compl_mem_laplacianDomainPow_two
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    smoothMulH1Compl (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) ∈
      laplacianDomainPow (I := I) (M := M) g 2 := by
  rw [smoothMulH1Compl_mem_pow_two_iff_gradInnerCLM_mem_image
    (I := I) (M := M) g φ
    (smoothToH1Compl_mem_laplacianDomainPow_two (I := I) (M := M) g v)]
  exact gradInnerCLM_smoothToH1Compl_mem_image_laplacianDomain
    (I := I) (M := M) g φ v

end GradInnerLpIdentity
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/GradInner/Laplacian/LpIdentity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/Lp/Basic.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace HessianLpClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private noncomputable def chartPushedU
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) : EuclN → ℝ :=
  chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
    ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)

private lemma chartPushedU_memWkp_two
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    MemWkp (d := Module.finrank ℝ E) 2 2
      (chartPushedU (I := I) (M := M) g α u_h)
      (chartTargetEuclid (I := I) (M := M) α) := by
  have h := laplacianDomain_memWkpChart_two (I := I) (M := M) g hu_h
  exact h.1 α

private lemma chartPushedU_memW1p
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    DeGiorgi.MemW1p 2
      (chartPushedU (I := I) (M := M) g α u_h)
      (chartTargetEuclid (I := I) (M := M) α) :=
  (chartPushedU_memWkp_two (I := I) (M := M) g α hu_h).memW1p

private lemma chosenInner_memW1p
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    (i : Fin (Module.finrank ℝ E)) :
    DeGiorgi.MemW1p 2
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
        (chartPushedU (I := I) (M := M) g α u_h)
        (chartTargetEuclid (I := I) (M := M) α))
      (chartTargetEuclid (I := I) (M := M) α) := by
  have h := chartPushedU_memWkp_two (I := I) (M := M) g α hu_h
  have hstep := h.chosenWeakPartial_mem i
  rw [MemWkp.one_iff_memW1p] at hstep
  exact hstep

noncomputable def laplacianDomainHessianChart
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (i j : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j
    (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
      (chartPushedU (I := I) (M := M) g α u_h)
      (chartTargetEuclid (I := I) (M := M) α))
    (chartTargetEuclid (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] in
private lemma laplacianDomainHessianChart_def
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (i j : Fin (Module.finrank ℝ E)) :
    laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j =
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j
        (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
          (chartPushedU (I := I) (M := M) g α u_h)
          (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) := rfl

theorem laplacianDomainHessianChart_memLp_two
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    (i j : Fin (Module.finrank ℝ E)) :
    MemLp (laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  rw [laplacianDomainHessianChart_def]
  exact chosenWeakPartialOrZero_memLp_of_mem
    (chosenInner_memW1p (I := I) (M := M) g α hu_h i) j

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPushedU_ae_zero_off_support
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) :
    chartPushedU (I := I) (M := M) g α u_h
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartImagePOUTsupport (I := I) (M := M) α)]
      (fun _ : EuclN => (0 : ℝ)) := by
  classical
  set V : Set EuclN := chartTargetEuclid (I := I) (M := M) α \
    chartImagePOUTsupport (I := I) (M := M) α with hV_def
  have hK_closed : IsClosed (chartImagePOUTsupport (I := I) (M := M) α) :=
    (chartImagePOUTsupport_isCompact (I := I) (M := M) α).isClosed
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hV_open : IsOpen V := hΩ_open.sdiff hK_closed
  refine (ae_restrict_iff' hV_open.measurableSet).mpr ?_
  refine Filter.Eventually.of_forall ?_
  intro y hy
  unfold chartPushedU
  exact chartPushed_eq_zero_off_chartImagePOUTsupport (I := I) (M := M)
    α _ hy.1 hy.2

private lemma chartPushedU_memW1p_sdiff
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    DeGiorgi.MemW1p 2
      (chartPushedU (I := I) (M := M) g α u_h)
      (chartTargetEuclid (I := I) (M := M) α \
        chartImagePOUTsupport (I := I) (M := M) α) := by
  classical
  set V : Set EuclN := chartTargetEuclid (I := I) (M := M) α \
    chartImagePOUTsupport (I := I) (M := M) α with hV_def
  have hK_closed : IsClosed (chartImagePOUTsupport (I := I) (M := M) α) :=
    (chartImagePOUTsupport_isCompact (I := I) (M := M) α).isClosed
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hV_open : IsOpen V := hΩ_open.sdiff hK_closed
  have hV_subset : V ⊆ chartTargetEuclid (I := I) (M := M) α := Set.sdiff_subset
  have hu : DeGiorgi.MemW1p 2 (chartPushedU (I := I) (M := M) g α u_h)
      (chartTargetEuclid (I := I) (M := M) α) :=
    chartPushedU_memW1p (I := I) (M := M) g α hu_h
  refine ⟨?_, ?_⟩
  · exact hu.1.mono_measure (Measure.restrict_mono_set volume hV_subset)
  · intro k
    obtain ⟨gk, hgk_memLp, hgk_weak⟩ := hu.2 k
    refine ⟨gk, ?_, ?_⟩
    · exact hgk_memLp.mono_measure (Measure.restrict_mono_set volume hV_subset)
    · exact DeGiorgi.HasWeakPartialDeriv.restrict hV_open hV_subset hgk_weak

omit [NeZero (Module.finrank ℝ E)] in
private lemma chosenWeakPartial_chartPushedU_ae_zero_sdiff
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (_hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    (i : Fin (Module.finrank ℝ E)) :
    chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
        (chartPushedU (I := I) (M := M) g α u_h)
        (chartTargetEuclid (I := I) (M := M) α \
          chartImagePOUTsupport (I := I) (M := M) α)
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartImagePOUTsupport (I := I) (M := M) α)]
      (fun _ : EuclN => (0 : ℝ)) := by
  classical
  set V : Set EuclN := chartTargetEuclid (I := I) (M := M) α \
    chartImagePOUTsupport (I := I) (M := M) α with hV_def
  have hK_closed : IsClosed (chartImagePOUTsupport (I := I) (M := M) α) :=
    (chartImagePOUTsupport_isCompact (I := I) (M := M) α).isClosed
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hV_open : IsOpen V := hΩ_open.sdiff hK_closed
  have hae_zero :
      chartPushedU (I := I) (M := M) g α u_h
        =ᵐ[(volume : Measure EuclN).restrict V]
        (fun _ : EuclN => (0 : ℝ)) :=
    chartPushedU_ae_zero_off_support (I := I) (M := M) g α u_h
  exact chosenWeakPartialOrZero_ae_zero_of_ae_zero
    (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hV_open
    hae_zero i

private lemma chosenWeakPartial_chartPushedU_restrict_ae_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    (i : Fin (Module.finrank ℝ E)) :
    chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
        (chartPushedU (I := I) (M := M) g α u_h)
        (chartTargetEuclid (I := I) (M := M) α)
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartImagePOUTsupport (I := I) (M := M) α)]
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
        (chartPushedU (I := I) (M := M) g α u_h)
        (chartTargetEuclid (I := I) (M := M) α \
          chartImagePOUTsupport (I := I) (M := M) α) := by
  classical
  set V : Set EuclN := chartTargetEuclid (I := I) (M := M) α \
    chartImagePOUTsupport (I := I) (M := M) α with hV_def
  have hK_closed : IsClosed (chartImagePOUTsupport (I := I) (M := M) α) :=
    (chartImagePOUTsupport_isCompact (I := I) (M := M) α).isClosed
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hV_open : IsOpen V := hΩ_open.sdiff hK_closed
  have hV_subset : V ⊆ chartTargetEuclid (I := I) (M := M) α := Set.sdiff_subset
  have hu_full := chartPushedU_memW1p (I := I) (M := M) g α hu_h
  have hu_sdiff := chartPushedU_memW1p_sdiff (I := I) (M := M) g α hu_h
  have h_partial_Ω : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
        (chartPushedU (I := I) (M := M) g α u_h)
        (chartTargetEuclid (I := I) (M := M) α))
      (chartPushedU (I := I) (M := M) g α u_h)
      (chartTargetEuclid (I := I) (M := M) α) :=
    chosenWeakPartialOrZero_isWeakPartial_of_mem hu_full i
  have h_partial_Ω_on_V : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
        (chartPushedU (I := I) (M := M) g α u_h)
        (chartTargetEuclid (I := I) (M := M) α))
      (chartPushedU (I := I) (M := M) g α u_h) V :=
    DeGiorgi.HasWeakPartialDeriv.restrict hV_open hV_subset h_partial_Ω
  have h_partial_V : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
        (chartPushedU (I := I) (M := M) g α u_h) V)
      (chartPushedU (I := I) (M := M) g α u_h) V :=
    chosenWeakPartialOrZero_isWeakPartial_of_mem hu_sdiff i
  have hmemLp_Ω : MemLp
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
        (chartPushedU (I := I) (M := M) g α u_h)
        (chartTargetEuclid (I := I) (M := M) α)) 2
      ((volume : Measure EuclN).restrict V) := by
    have hLp := chosenWeakPartialOrZero_memLp_of_mem hu_full i
    exact hLp.mono_measure (Measure.restrict_mono_set volume hV_subset)
  have h_local_Ω : LocallyIntegrable
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
        (chartPushedU (I := I) (M := M) g α u_h)
        (chartTargetEuclid (I := I) (M := M) α))
      ((volume : Measure EuclN).restrict V) :=
    hmemLp_Ω.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hmemLp_V : MemLp
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
        (chartPushedU (I := I) (M := M) g α u_h) V) 2
      ((volume : Measure EuclN).restrict V) :=
    chosenWeakPartialOrZero_memLp_of_mem hu_sdiff i
  have h_local_V : LocallyIntegrable
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
        (chartPushedU (I := I) (M := M) g α u_h) V)
      ((volume : Measure EuclN).restrict V) :=
    hmemLp_V.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  exact DeGiorgi.HasWeakPartialDeriv.ae_eq hV_open h_partial_Ω_on_V h_partial_V
    h_local_Ω h_local_V

private lemma chosenWeakPartial_chartPushedU_ae_zero_off_support
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    (i : Fin (Module.finrank ℝ E)) :
    chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
        (chartPushedU (I := I) (M := M) g α u_h)
        (chartTargetEuclid (I := I) (M := M) α)
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartImagePOUTsupport (I := I) (M := M) α)]
      (fun _ : EuclN => (0 : ℝ)) := by
  exact (chosenWeakPartial_chartPushedU_restrict_ae_eq
      (I := I) (M := M) g α hu_h i).trans
    (chosenWeakPartial_chartPushedU_ae_zero_sdiff
      (I := I) (M := M) g α hu_h i)

private lemma chosenWeakPartial_outer_sdiff_ae_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    (i j : Fin (Module.finrank ℝ E)) :
    chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j
        (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
          (chartPushedU (I := I) (M := M) g α u_h)
          (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α \
          chartImagePOUTsupport (I := I) (M := M) α)
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartImagePOUTsupport (I := I) (M := M) α)]
      (fun _ : EuclN => (0 : ℝ)) := by
  classical
  set V : Set EuclN := chartTargetEuclid (I := I) (M := M) α \
    chartImagePOUTsupport (I := I) (M := M) α with hV_def
  have hK_closed : IsClosed (chartImagePOUTsupport (I := I) (M := M) α) :=
    (chartImagePOUTsupport_isCompact (I := I) (M := M) α).isClosed
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hV_open : IsOpen V := hΩ_open.sdiff hK_closed
  exact chosenWeakPartialOrZero_ae_zero_of_ae_zero
    (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hV_open
    (chosenWeakPartial_chartPushedU_ae_zero_off_support
      (I := I) (M := M) g α hu_h i) j

private lemma chosenInner_sdiff_memW1p
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    (i : Fin (Module.finrank ℝ E)) :
    DeGiorgi.MemW1p 2
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
        (chartPushedU (I := I) (M := M) g α u_h)
        (chartTargetEuclid (I := I) (M := M) α \
          chartImagePOUTsupport (I := I) (M := M) α))
      (chartTargetEuclid (I := I) (M := M) α \
        chartImagePOUTsupport (I := I) (M := M) α) := by
  have h : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (chartPushedU (I := I) (M := M) g α u_h)
      (chartTargetEuclid (I := I) (M := M) α \
        chartImagePOUTsupport (I := I) (M := M) α) := by
    classical
    set V : Set EuclN := chartTargetEuclid (I := I) (M := M) α \
      chartImagePOUTsupport (I := I) (M := M) α with hV_def
    set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
    have hK_closed : IsClosed (chartImagePOUTsupport (I := I) (M := M) α) :=
      (chartImagePOUTsupport_isCompact (I := I) (M := M) α).isClosed
    have hΩ_open : IsOpen Ω :=
      chartTargetEuclid_isOpen (I := I) (M := M) α
    have hV_open : IsOpen V := hΩ_open.sdiff hK_closed
    have hV_subset : V ⊆ Ω := Set.sdiff_subset
    refine ⟨chartPushedU_memW1p_sdiff (I := I) (M := M) g α hu_h, ?_⟩
    intro k
    rw [MemWkp.one_iff_memW1p]
    have h_inner_Ω := chosenInner_memW1p (I := I) (M := M) g α hu_h k
    have h_inner_V : DeGiorgi.MemW1p 2
        (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
          (chartPushedU (I := I) (M := M) g α u_h) Ω) V := by
      refine ⟨?_, ?_⟩
      · exact h_inner_Ω.1.mono_measure (Measure.restrict_mono_set volume hV_subset)
      · intro j
        obtain ⟨gj, hgj_memLp, hgj_weak⟩ := h_inner_Ω.2 j
        refine ⟨gj, ?_, ?_⟩
        · exact hgj_memLp.mono_measure (Measure.restrict_mono_set volume hV_subset)
        · exact DeGiorgi.HasWeakPartialDeriv.restrict hV_open hV_subset hgj_weak
    have hae := chosenWeakPartial_chartPushedU_restrict_ae_eq
      (I := I) (M := M) g α hu_h k
    exact (MemW1p_congr_ae
      (d := Module.finrank ℝ E) hV_open hae).mp h_inner_V
  have hstep := h.chosenWeakPartial_mem i
  rw [MemWkp.one_iff_memW1p] at hstep
  exact hstep

lemma laplacianDomainHessianChart_ae_zero_off_support
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    (i j : Fin (Module.finrank ℝ E)) :
    laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartImagePOUTsupport (I := I) (M := M) α)]
      (fun _ : EuclN => (0 : ℝ)) := by
  classical
  set V : Set EuclN := chartTargetEuclid (I := I) (M := M) α \
    chartImagePOUTsupport (I := I) (M := M) α with hV_def
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hK_closed : IsClosed (chartImagePOUTsupport (I := I) (M := M) α) :=
    (chartImagePOUTsupport_isCompact (I := I) (M := M) α).isClosed
  have hΩ_open : IsOpen Ω :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hV_open : IsOpen V := hΩ_open.sdiff hK_closed
  have hV_subset : V ⊆ Ω := Set.sdiff_subset
  set inner_Ω := chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
    (chartPushedU (I := I) (M := M) g α u_h) Ω with hinner_Ω_def
  set FΩ := chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j inner_Ω Ω
    with hFΩ_def
  set Fmid := chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j inner_Ω V
    with hFmid_def
  have h_outer_V_zero : Fmid =ᵐ[(volume : Measure EuclN).restrict V]
      (fun _ : EuclN => (0 : ℝ)) :=
    chosenWeakPartial_outer_sdiff_ae_zero (I := I) (M := M) g α hu_h i j
  have h_FΩ_partial_on_V : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E)
      j FΩ inner_Ω V := by
    have h_partial_Ω : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E)
        j FΩ inner_Ω Ω :=
      chosenWeakPartialOrZero_isWeakPartial_of_mem
        (chosenInner_memW1p (I := I) (M := M) g α hu_h i) j
    exact DeGiorgi.HasWeakPartialDeriv.restrict hV_open hV_subset h_partial_Ω
  have h_inner_Ω_W1p_V : DeGiorgi.MemW1p 2 inner_Ω V := by
    have h_inner_Ω_W1p_Ω := chosenInner_memW1p (I := I) (M := M) g α hu_h i
    refine ⟨?_, ?_⟩
    · exact h_inner_Ω_W1p_Ω.1.mono_measure (Measure.restrict_mono_set volume hV_subset)
    · intro k
      obtain ⟨gk, hgk_memLp, hgk_weak⟩ := h_inner_Ω_W1p_Ω.2 k
      refine ⟨gk, ?_, ?_⟩
      · exact hgk_memLp.mono_measure (Measure.restrict_mono_set volume hV_subset)
      · exact DeGiorgi.HasWeakPartialDeriv.restrict hV_open hV_subset hgk_weak
  have h_Fmid_partial_on_V : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E)
      j Fmid inner_Ω V :=
    chosenWeakPartialOrZero_isWeakPartial_of_mem h_inner_Ω_W1p_V j
  have h_FΩ_Lp_Ω : MemLp FΩ 2 ((volume : Measure EuclN).restrict Ω) :=
    chosenWeakPartialOrZero_memLp_of_mem
      (chosenInner_memW1p (I := I) (M := M) g α hu_h i) j
  have h_FΩ_Lp_V : MemLp FΩ 2 ((volume : Measure EuclN).restrict V) :=
    h_FΩ_Lp_Ω.mono_measure (Measure.restrict_mono_set volume hV_subset)
  have h_FΩ_local : LocallyIntegrable FΩ ((volume : Measure EuclN).restrict V) :=
    h_FΩ_Lp_V.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h_Fmid_Lp_V : MemLp Fmid 2 ((volume : Measure EuclN).restrict V) :=
    chosenWeakPartialOrZero_memLp_of_mem h_inner_Ω_W1p_V j
  have h_Fmid_local : LocallyIntegrable Fmid ((volume : Measure EuclN).restrict V) :=
    h_Fmid_Lp_V.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hae_FΩ_Fmid : FΩ =ᵐ[(volume : Measure EuclN).restrict V] Fmid :=
    DeGiorgi.HasWeakPartialDeriv.ae_eq hV_open
      h_FΩ_partial_on_V h_Fmid_partial_on_V h_FΩ_local h_Fmid_local
  change FΩ =ᵐ[(volume : Measure EuclN).restrict V] (fun _ : EuclN => (0 : ℝ))
  exact hae_FΩ_Fmid.trans h_outer_V_zero

noncomputable def laplacianDomainHessFrobeniusSqChart
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    : EuclN → ℝ :=
  fun y => ∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              ∑ k : Fin (Module.finrank ℝ E),
                ∑ l : Fin (Module.finrank ℝ E),
                  invGramOnEuclid (I := I) g α i k y *
                    invGramOnEuclid (I := I) g α j l y *
                    laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j y *
                    laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y

omit [NeZero (Module.finrank ℝ E)] in
@[simp] private lemma laplacianDomainHessFrobeniusSqChart_def
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (y : EuclN) :
    laplacianDomainHessFrobeniusSqChart (I := I) (M := M) g α (u_h := u_h) y =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              invGramOnEuclid (I := I) g α i k y *
                invGramOnEuclid (I := I) g α j l y *
                laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j y *
                laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y := rfl

noncomputable def chartCutoffα (α : M) : EuclN → ℝ :=
  Classical.choose
    (DifferentialGeometry.Analysis.Sobolev.Chart.exists_chartCutoff
      (I := I) (M := M) α).choose_spec

omit [NeZero (Module.finrank ℝ E)] in
lemma chartCutoffα_spec (α : M) :
    let cutoff := chartCutoffα (I := I) (M := M) α
    let δ := (DifferentialGeometry.Analysis.Sobolev.Chart.exists_chartCutoff
      (I := I) (M := M) α).choose
    0 < δ ∧
      Metric.cthickening δ (chartImagePOUTsupport (I := I) (M := M) α) ⊆
        chartTargetEuclid (I := I) (M := M) α ∧
      ContDiff ℝ (⊤ : ℕ∞) cutoff ∧
      HasCompactSupport cutoff ∧
      Set.range cutoff ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ y ∈ Metric.cthickening δ
        (chartImagePOUTsupport (I := I) (M := M) α), cutoff y = 1) ∧
      tsupport cutoff ⊆ chartTargetEuclid (I := I) (M := M) α :=
  (DifferentialGeometry.Analysis.Sobolev.Chart.exists_chartCutoff
    (I := I) (M := M) α).choose_spec.choose_spec

omit [NeZero (Module.finrank ℝ E)] in
lemma chartCutoffα_smooth (α : M) :
    ContDiff ℝ (⊤ : ℕ∞) (chartCutoffα (I := I) (M := M) α) :=
  (chartCutoffα_spec (I := I) (M := M) α).2.2.1

omit [NeZero (Module.finrank ℝ E)] in
lemma chartCutoffα_compactSupport (α : M) :
    HasCompactSupport (chartCutoffα (I := I) (M := M) α) :=
  (chartCutoffα_spec (I := I) (M := M) α).2.2.2.1

omit [NeZero (Module.finrank ℝ E)] in
lemma chartCutoffα_range (α : M) :
    Set.range (chartCutoffα (I := I) (M := M) α) ⊆ Set.Icc (0 : ℝ) 1 :=
  (chartCutoffα_spec (I := I) (M := M) α).2.2.2.2.1

omit [NeZero (Module.finrank ℝ E)] in
lemma chartCutoffα_eq_one_on_K (α : M) :
    ∀ y ∈ chartImagePOUTsupport (I := I) (M := M) α,
      chartCutoffα (I := I) (M := M) α y = 1 := by
  intro y hy
  have hone := (chartCutoffα_spec (I := I) (M := M) α).2.2.2.2.2.1
  apply hone y
  exact Metric.self_subset_cthickening _ hy

omit [NeZero (Module.finrank ℝ E)] in
lemma chartCutoffα_tsupport (α : M) :
    tsupport (chartCutoffα (I := I) (M := M) α) ⊆
      chartTargetEuclid (I := I) (M := M) α :=
  (chartCutoffα_spec (I := I) (M := M) α).2.2.2.2.2.2

omit [NeZero (Module.finrank ℝ E)] in
lemma abs_chartCutoffα_le (α : M) (y : EuclN) :
    |chartCutoffα (I := I) (M := M) α y| ≤ 1 := by
  have hrange := chartCutoffα_range (I := I) (M := M) α
  have hy : chartCutoffα (I := I) (M := M) α y ∈ Set.Icc (0 : ℝ) 1 :=
    hrange (Set.mem_range_self y)
  rw [abs_of_nonneg hy.1]
  exact hy.2

noncomputable def cutoffInvGram
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : EuclN) : ℝ :=
  chartCutoffα (I := I) (M := M) α y *
    invGramOnEuclid (I := I) g α i j y

omit [NeZero (Module.finrank ℝ E)] in
lemma cutoffInvGram_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : EuclN) :
    cutoffInvGram (I := I) (M := M) g α i j y =
      chartCutoffα (I := I) (M := M) α y *
        invGramOnEuclid (I := I) g α i j y := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma cutoffInvGram_bounded
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : EuclN,
      |cutoffInvGram (I := I) (M := M) g α i j y| ≤ C := by
  classical
  set η := chartCutoffα (I := I) (M := M) α with hη_def
  set Ω := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set Kη : Set EuclN := tsupport η with hKη_def
  have hKη_compact : IsCompact Kη :=
    chartCutoffα_compactSupport (I := I) (M := M) α
  have hKη_sub_Ω : Kη ⊆ Ω := chartCutoffα_tsupport (I := I) (M := M) α
  have hη_bdd : ∀ y : EuclN, |η y| ≤ 1 := abs_chartCutoffα_le (I := I) (M := M) α
  have h_zero_off : ∀ y : EuclN, y ∉ Kη →
      cutoffInvGram (I := I) (M := M) g α i j y = 0 := by
    intro y hy
    have hη_zero : chartCutoffα (I := I) (M := M) α y = 0 :=
      image_eq_zero_of_notMem_tsupport hy
    unfold cutoffInvGram
    rw [hη_zero, zero_mul]
  have hG_cont_on : ContinuousOn (invGramOnEuclid (I := I) g α i j) Ω :=
    (invGramOnEuclid_contDiffOn (I := I) g α i j).continuousOn
  by_cases hKη_ne : Kη.Nonempty
  · have hG_cont_on_Kη : ContinuousOn (invGramOnEuclid (I := I) g α i j) Kη :=
      hG_cont_on.mono hKη_sub_Ω
    have hG_norm_cont : ContinuousOn
        (fun y : EuclN => ‖invGramOnEuclid (I := I) g α i j y‖) Kη :=
      hG_cont_on_Kη.norm
    obtain ⟨y₀, _hy₀_K, hy₀_max⟩ :=
      hKη_compact.exists_isMaxOn hKη_ne hG_norm_cont
    set C := ‖invGramOnEuclid (I := I) g α i j y₀‖ with hC_def
    have hC_nn : 0 ≤ C := norm_nonneg _
    refine ⟨C, hC_nn, ?_⟩
    intro y
    by_cases hyK : y ∈ Kη
    · have h1 : |cutoffInvGram (I := I) (M := M) g α i j y| =
          |η y| * |invGramOnEuclid (I := I) g α i j y| := by
        unfold cutoffInvGram
        rw [abs_mul]
      rw [h1]
      have hηy : |η y| ≤ 1 := hη_bdd y
      have hGy : ‖invGramOnEuclid (I := I) g α i j y‖ ≤ C := hy₀_max hyK
      have hG_abs_eq : |invGramOnEuclid (I := I) g α i j y| =
          ‖invGramOnEuclid (I := I) g α i j y‖ := rfl
      rw [hG_abs_eq]
      calc |η y| * ‖invGramOnEuclid (I := I) g α i j y‖
          ≤ 1 * ‖invGramOnEuclid (I := I) g α i j y‖ := by
              exact mul_le_mul_of_nonneg_right hηy (norm_nonneg _)
        _ ≤ 1 * C := by exact mul_le_mul_of_nonneg_left hGy zero_le_one
        _ = C := one_mul _
    · rw [h_zero_off y hyK, abs_zero]
      exact hC_nn
  · refine ⟨0, le_refl 0, ?_⟩
    intro y
    have hy_notK : y ∉ Kη := fun hyK => hKη_ne ⟨y, hyK⟩
    rw [h_zero_off y hy_notK, abs_zero]

omit [NeZero (Module.finrank ℝ E)] in
lemma cutoffInvGram_continuous
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    Continuous (cutoffInvGram (I := I) (M := M) g α i j) := by
  classical
  set η := chartCutoffα (I := I) (M := M) α with hη_def
  set Ω := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set Kη : Set EuclN := tsupport η with hKη_def
  have hη_cont : Continuous η :=
    (chartCutoffα_smooth (I := I) (M := M) α).continuous
  have hKη_compact : IsCompact Kη :=
    chartCutoffα_compactSupport (I := I) (M := M) α
  have hKη_sub_Ω : Kη ⊆ Ω := chartCutoffα_tsupport (I := I) (M := M) α
  have hΩ_open : IsOpen Ω :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_zero_off : ∀ y : EuclN, y ∉ Kη →
      cutoffInvGram (I := I) (M := M) g α i j y = 0 := by
    intro y hy
    have hη_zero : chartCutoffα (I := I) (M := M) α y = 0 :=
      image_eq_zero_of_notMem_tsupport hy
    unfold cutoffInvGram
    rw [hη_zero, zero_mul]
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hyKη : y ∈ Kη
  · have hyΩ : y ∈ Ω := hKη_sub_Ω hyKη
    have hG_cont_at : ContinuousAt (invGramOnEuclid (I := I) g α i j) y := by
      have hG_cont_on : ContinuousOn (invGramOnEuclid (I := I) g α i j) Ω :=
        (invGramOnEuclid_contDiffOn (I := I) g α i j).continuousOn
      exact hG_cont_on.continuousAt (hΩ_open.mem_nhds hyΩ)
    have hη_cont_at : ContinuousAt η y := hη_cont.continuousAt
    exact hη_cont_at.mul hG_cont_at
  · have h_nbd : (Kη)ᶜ ∈ 𝓝 y :=
      (isClosed_tsupport η).isOpen_compl.mem_nhds hyKη
    have hVal_y : cutoffInvGram (I := I) (M := M) g α i j y = 0 :=
      h_zero_off y hyKη
    have h_eventually_zero :
        cutoffInvGram (I := I) (M := M) g α i j =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
      filter_upwards [h_nbd] with z hz
      exact h_zero_off z hz
    have h_const_continuous : ContinuousAt (fun _ : EuclN => (0 : ℝ)) y :=
      continuousAt_const
    have : ContinuousAt (cutoffInvGram (I := I) (M := M) g α i j) y :=
      h_const_continuous.congr h_eventually_zero.symm
    exact this

omit [NeZero (Module.finrank ℝ E)] in
lemma cutoffInvGram_aestronglyMeasurable
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E))
    (μ : Measure EuclN) :
    AEStronglyMeasurable (cutoffInvGram (I := I) (M := M) g α i j) μ :=
  (cutoffInvGram_continuous (I := I) (M := M) g α i j).aestronglyMeasurable

private lemma invGram_mul_H_H_ae_eq_cutoff_mul_H_H
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    (i j k l : Fin (Module.finrank ℝ E)) :
    (fun y : EuclN => invGramOnEuclid (I := I) g α i k y *
        invGramOnEuclid (I := I) g α j l y *
        laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j y *
        laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y) =ᵐ[
        (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      (fun y : EuclN => cutoffInvGram (I := I) (M := M) g α i k y *
        cutoffInvGram (I := I) (M := M) g α j l y *
        laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j y *
        laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set K : Set EuclN := chartImagePOUTsupport (I := I) (M := M) α with hK_def
  set V : Set EuclN := Ω \ K with hV_def
  have hΩ_meas : MeasurableSet Ω :=
    (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  have hK_compact : IsCompact K :=
    chartImagePOUTsupport_isCompact (I := I) (M := M) α
  have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
  have hK_sub_Ω : K ⊆ Ω := chartImagePOUTsupport_subset_target (I := I) (M := M) α
  have h_pt_K : ∀ y ∈ K,
      invGramOnEuclid (I := I) g α i k y *
        invGramOnEuclid (I := I) g α j l y *
        laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j y *
        laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y =
      cutoffInvGram (I := I) (M := M) g α i k y *
        cutoffInvGram (I := I) (M := M) g α j l y *
        laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j y *
        laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y := by
    intro y hy
    have hη_one : chartCutoffα (I := I) (M := M) α y = 1 :=
      chartCutoffα_eq_one_on_K (I := I) (M := M) α y hy
    unfold cutoffInvGram
    rw [hη_one]
    ring
  have h_H_zero_ij := laplacianDomainHessianChart_ae_zero_off_support
    (I := I) (M := M) g α hu_h i j
  have h_H_zero_kl := laplacianDomainHessianChart_ae_zero_off_support
    (I := I) (M := M) g α hu_h k l
  have hV_meas : MeasurableSet V := hΩ_meas.diff hK_meas
  refine (ae_restrict_iff' hΩ_meas).mpr ?_
  have hae_ij : (fun y : EuclN =>
      laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j y)
      =ᵐ[(volume : Measure EuclN).restrict V] (fun _ => (0 : ℝ)) :=
    h_H_zero_ij
  have hae_kl : (fun y : EuclN =>
      laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y)
      =ᵐ[(volume : Measure EuclN).restrict V] (fun _ => (0 : ℝ)) :=
    h_H_zero_kl
  have hae_ij' : ∀ᵐ y ∂(volume : Measure EuclN), y ∈ V →
      laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j y = 0 := by
    have := (ae_restrict_iff' hV_meas).mp hae_ij
    filter_upwards [this] with y hy hyV
    exact hy hyV
  have hae_kl' : ∀ᵐ y ∂(volume : Measure EuclN), y ∈ V →
      laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y = 0 := by
    have := (ae_restrict_iff' hV_meas).mp hae_kl
    filter_upwards [this] with y hy hyV
    exact hy hyV
  filter_upwards [hae_ij', hae_kl'] with y hy_ij hy_kl hyΩ
  by_cases hyK : y ∈ K
  · exact h_pt_K y hyK
  · have hyV : y ∈ V := ⟨hyΩ, hyK⟩
    have hH_ij_zero : laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j y = 0 :=
      hy_ij hyV
    have hH_kl_zero : laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y = 0 :=
      hy_kl hyV
    rw [hH_ij_zero, hH_kl_zero]
    ring

private lemma laplacianDomainHessianChart_aestronglyMeasurable
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    (i j : Fin (Module.finrank ℝ E)) :
    AEStronglyMeasurable
      (laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j)
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
  (laplacianDomainHessianChart_memLp_two
    (I := I) (M := M) g α hu_h i j).aestronglyMeasurable

private lemma H_ij_mul_H_kl_integrable
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    (i j k l : Fin (Module.finrank ℝ E)) :
    Integrable
      (fun y : EuclN =>
        laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j y *
          laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y)
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  have h_ij := laplacianDomainHessianChart_memLp_two
    (I := I) (M := M) g α hu_h i j
  have h_kl := laplacianDomainHessianChart_memLp_two
    (I := I) (M := M) g α hu_h k l
  exact MemLp.integrable_mul h_ij h_kl

private lemma cutoffSummand_memLp_one
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    (i j k l : Fin (Module.finrank ℝ E)) :
    MemLp (fun y : EuclN =>
        cutoffInvGram (I := I) (M := M) g α i k y *
          cutoffInvGram (I := I) (M := M) g α j l y *
          laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j y *
          laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y) 1
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  obtain ⟨C_ik, hC_ik_nn, hC_ik_bd⟩ :=
    cutoffInvGram_bounded (I := I) (M := M) g α i k
  obtain ⟨C_jl, hC_jl_nn, hC_jl_bd⟩ :=
    cutoffInvGram_bounded (I := I) (M := M) g α j l
  have h_HH_int := H_ij_mul_H_kl_integrable
    (I := I) (M := M) g α hu_h i j k l
  have h_HH_memLp_one : MemLp (fun y : EuclN =>
      laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j y *
        laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y) 1
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    memLp_one_iff_integrable.mpr h_HH_int
  set C := C_ik * C_jl with hC_def
  have hC_nn : 0 ≤ C := mul_nonneg hC_ik_nn hC_jl_nn
  set bdd_fn : EuclN → ℝ := fun y =>
    C * |laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j y *
      laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y|
    with hbdd_def
  have hbdd_memLp : MemLp bdd_fn 1
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
    have h_abs : MemLp (fun y => |laplacianDomainHessianChart
        (I := I) (M := M) g α (u_h := u_h) i j y *
        laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y|) 1
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := h_HH_memLp_one.abs
    exact h_abs.const_mul C
  refine MemLp.mono hbdd_memLp ?_ ?_
  · have h_cont_ik : Continuous (cutoffInvGram (I := I) (M := M) g α i k) :=
      cutoffInvGram_continuous (I := I) (M := M) g α i k
    have h_cont_jl : Continuous (cutoffInvGram (I := I) (M := M) g α j l) :=
      cutoffInvGram_continuous (I := I) (M := M) g α j l
    have h_aesm_ik : AEStronglyMeasurable
        (cutoffInvGram (I := I) (M := M) g α i k)
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) :=
      h_cont_ik.aestronglyMeasurable
    have h_aesm_jl : AEStronglyMeasurable
        (cutoffInvGram (I := I) (M := M) g α j l)
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) :=
      h_cont_jl.aestronglyMeasurable
    have h_aesm_ij_H := laplacianDomainHessianChart_aestronglyMeasurable
      (I := I) (M := M) g α hu_h i j
    have h_aesm_kl_H := laplacianDomainHessianChart_aestronglyMeasurable
      (I := I) (M := M) g α hu_h k l
    exact ((h_aesm_ik.mul h_aesm_jl).mul h_aesm_ij_H).mul h_aesm_kl_H
  · refine Filter.Eventually.of_forall ?_
    intro y
    simp only [Real.norm_eq_abs, hbdd_def]
    set H_ij := laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j with hH_ij_def
    set H_kl := laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l with hH_kl_def
    set Gik := cutoffInvGram (I := I) (M := M) g α i k with hGik_def
    set Gjl := cutoffInvGram (I := I) (M := M) g α j l with hGjl_def
    have h_abs : |Gik y * Gjl y * H_ij y * H_kl y| =
        |Gik y| * |Gjl y| * |H_ij y * H_kl y| := by
      rw [show Gik y * Gjl y * H_ij y * H_kl y =
            (Gik y * Gjl y) * (H_ij y * H_kl y) by ring]
      rw [abs_mul, abs_mul]
    rw [h_abs]
    have h_step1 : |Gik y| * |Gjl y| ≤ C_ik * C_jl := by
      have h1 := hC_ik_bd y
      have h2 := hC_jl_bd y
      calc |Gik y| * |Gjl y|
          ≤ C_ik * |Gjl y| := by
              exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ C_ik * C_jl := by
              exact mul_le_mul_of_nonneg_left h2 hC_ik_nn
    have h_nonneg_abs_HH : 0 ≤ |H_ij y * H_kl y| := abs_nonneg _
    have h_le_C : |Gik y| * |Gjl y| * |H_ij y * H_kl y| ≤
        C * |H_ij y * H_kl y| := by
      rw [hC_def]
      exact mul_le_mul_of_nonneg_right h_step1 h_nonneg_abs_HH
    set absHH := |H_ij y * H_kl y| with habsHH_def
    have habsHH_nn : 0 ≤ absHH := abs_nonneg _
    have h_eq_abs : C * absHH = |C * absHH| :=
      (abs_of_nonneg (mul_nonneg hC_nn habsHH_nn)).symm
    linarith [h_le_C, h_eq_abs.le, (h_eq_abs.symm).le]

private lemma summand_memLp_one
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    (i j k l : Fin (Module.finrank ℝ E)) :
    MemLp (fun y : EuclN =>
        invGramOnEuclid (I := I) g α i k y *
          invGramOnEuclid (I := I) g α j l y *
          laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j y *
          laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y) 1
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  have h_cutoff_memLp := cutoffSummand_memLp_one
    (I := I) (M := M) g α hu_h i j k l
  exact MemLp.ae_eq
    (invGram_mul_H_H_ae_eq_cutoff_mul_H_H
      (I := I) (M := M) g α hu_h i j k l).symm h_cutoff_memLp

theorem laplacianDomainHessFrobeniusSqChart_memLp_one
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    MemLp (laplacianDomainHessFrobeniusSqChart (I := I) (M := M) g α (u_h := u_h)) 1
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_eq : laplacianDomainHessFrobeniusSqChart (I := I) (M := M) g α (u_h := u_h) =
      fun y => ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              invGramOnEuclid (I := I) g α i k y *
                invGramOnEuclid (I := I) g α j l y *
                laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) i j y *
                laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y := by
    funext y
    rw [laplacianDomainHessFrobeniusSqChart_def]
  rw [h_eq]
  refine memLp_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun i _ => ?_)
  refine memLp_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun j _ => ?_)
  refine memLp_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun k _ => ?_)
  refine memLp_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun l _ => ?_)
  exact summand_memLp_one (I := I) (M := M) g α hu_h i j k l

omit [NeZero (Module.finrank ℝ E)] in
theorem laplacianDomainHessianChart_smooth_case
    (g : SmoothRiemannianMetric I M) (α : M)
    (f : SmoothScalar g) (i j : Fin (Module.finrank ℝ E))
    (h_bridge :
      chartPushedU (I := I) (M := M) g α
          (smoothToH1Compl (I := I) (M := M) g f)
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
        chartPushed (I := I) (M := M) (chartAtlasPOU I M) α f.toFun) :
    laplacianDomainHessianChart (I := I) (M := M) g α
        (u_h := smoothToH1Compl (I := I) (M := M) g f) i j
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j
        (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α f.toFun)
          (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set u_h_mem := smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) f
  set u₁ : EuclN → ℝ := chartPushedU (I := I) (M := M) g α
    (smoothToH1Compl (I := I) (M := M) g f) with hu₁_def
  set u₂ : EuclN → ℝ := chartPushed (I := I) (M := M) (chartAtlasPOU I M) α f.toFun
    with hu₂_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_inner_eq :
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i u₁ Ω
        =ᵐ[(volume : Measure EuclN).restrict Ω]
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i u₂ Ω :=
    chosenWeakPartialOrZero_ae_congr (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_bridge i
  have h_outer_eq :
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j
        (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i u₁ Ω) Ω
        =ᵐ[(volume : Measure EuclN).restrict Ω]
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j
        (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i u₂ Ω) Ω :=
    chosenWeakPartialOrZero_ae_congr (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_inner_eq j
  change chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i u₁ Ω) Ω
    =ᵐ[(volume : Measure EuclN).restrict Ω]
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 j
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 i u₂ Ω) Ω
  exact h_outer_eq

end HessianLpClass
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/Lp/Basic.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/GradInner/Laplacian/Rhs/Pairings.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace GradInnerLaplacianRhs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.GradInnerLpIdentity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma smoothRicciPairing_contMDiff
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun b : M =>
      ricciTensor (I := I) g b
        (gradFun (I := I) g φ b) (gradFun (I := I) g v.toFun b)) := by
  classical
  have hRic :=
    ricciTensor_contMDiff (I := I) g
  have hGradφ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun b : M => gradFun (I := I) g φ b)) :=
    gradFun_contMDiff_total_section (I := I) g φ.contMDiff
  have hGradv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun b : M => gradFun (I := I) g v.toFun b)) :=
    gradFun_contMDiff_total_section (I := I) g v.smooth
  have happ :
      ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun m : M => (⟨m,
            ricciTensor (I := I) g m
              (gradFun (I := I) g φ m)
              (gradFun (I := I) g v.toFun m)⟩ :
              TotalSpace ℝ (Bundle.Trivial M ℝ))) :=
    ContMDiff.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (b := id) hRic hGradφ hGradv
  intro m
  have hpm := happ m
  rw [Bundle.contMDiffAt_totalSpace] at hpm
  exact hpm.2

noncomputable def smoothRicciPairingBundle
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    SmoothScalar g where
  toFun := fun b => ricciTensor
    (I := I) g b
    (gradFun (I := I) g φ b) (gradFun (I := I) g v.toFun b)
  smooth := smoothRicciPairing_contMDiff (I := I) (M := M) g φ v

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
@[simp] lemma smoothRicciPairingBundle_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) (b : M) :
    (smoothRicciPairingBundle (I := I) (M := M) g φ v).toFun b =
      ricciTensor (I := I) g b
        (gradFun (I := I) g φ b) (gradFun (I := I) g v.toFun b) := rfl

noncomputable def smoothRicciPairingLp
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  smoothToLp (I := I) (M := M) g (smoothRicciPairingBundle g φ v)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma smoothRicciPairingLp_def
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    smoothRicciPairingLp (I := I) (M := M) g φ v =
      smoothToLp (I := I) (M := M) g
        (smoothRicciPairingBundle g φ v) := rfl

noncomputable def gradInnerLaplacianRhsOfPairings
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_ricci_part h_hess_part :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  gradInnerCLM (I := I) (M := M) g φ u_h
    - gradInnerCLM (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
    - gradInnerCLM (I := I) (M := M) g φ
        (preimageLift (I := I) (M := M) g hu_h)
    - (2 : ℝ) • h_ricci_part
    - (2 : ℝ) • h_hess_part

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem gradInnerLaplacianRhsOfPairings_def
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_ricci_part h_hess_part :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    gradInnerLaplacianRhsOfPairings (I := I) (M := M) g φ hu_h
        h_ricci_part h_hess_part =
      gradInnerCLM (I := I) (M := M) g φ u_h
        - gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
        - gradInnerCLM (I := I) (M := M) g φ
            (preimageLift (I := I) (M := M) g hu_h)
        - (2 : ℝ) • h_ricci_part
        - (2 : ℝ) • h_hess_part := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerLaplacianRhsOfPairings_ricci_add
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_ricci_part1 h_ricci_part2 h_hess_part :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    gradInnerLaplacianRhsOfPairings (I := I) (M := M) g φ hu_h
        (h_ricci_part1 + h_ricci_part2) h_hess_part =
      gradInnerLaplacianRhsOfPairings (I := I) (M := M) g φ hu_h
          h_ricci_part1 h_hess_part -
        (2 : ℝ) • h_ricci_part2 := by
  unfold gradInnerLaplacianRhsOfPairings
  rw [smul_add]
  abel

omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerLaplacianRhsOfPairings_hess_add
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_ricci_part h_hess_part1 h_hess_part2 :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    gradInnerLaplacianRhsOfPairings (I := I) (M := M) g φ hu_h
        h_ricci_part (h_hess_part1 + h_hess_part2) =
      gradInnerLaplacianRhsOfPairings (I := I) (M := M) g φ hu_h
          h_ricci_part h_hess_part1 -
        (2 : ℝ) • h_hess_part2 := by
  unfold gradInnerLaplacianRhsOfPairings
  rw [smul_add]
  abel

omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerLaplacianRhsOfPairings_norm_lt_top
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_ricci_part h_hess_part :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    eLpNorm
        ((gradInnerLaplacianRhsOfPairings (I := I) (M := M) g φ hu_h
            h_ricci_part h_hess_part : Lp ℝ 2 _) : M → ℝ) 2
        (riemannianVolumeMeasure (I := I) (M := M) g) < ⊤ :=
  Lp.memLp _

omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerLaplacianRhsOfPairings_norm_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_ricci_part h_hess_part :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ‖gradInnerLaplacianRhsOfPairings (I := I) (M := M) g φ hu_h
        h_ricci_part h_hess_part‖ ≤
      ‖gradInnerCLM (I := I) (M := M) g φ u_h‖ +
      ‖gradInnerCLM (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ) u_h‖ +
      ‖gradInnerCLM (I := I) (M := M) g φ
        (preimageLift (I := I) (M := M) g hu_h)‖ +
      2 * ‖h_ricci_part‖ +
      2 * ‖h_hess_part‖ := by
  unfold gradInnerLaplacianRhsOfPairings
  have hstep1 : ‖gradInnerCLM (I := I) (M := M) g φ u_h
        - gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
        - gradInnerCLM (I := I) (M := M) g φ
            (preimageLift (I := I) (M := M) g hu_h)
        - (2 : ℝ) • h_ricci_part
        - (2 : ℝ) • h_hess_part‖ ≤
      ‖gradInnerCLM (I := I) (M := M) g φ u_h
        - gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
        - gradInnerCLM (I := I) (M := M) g φ
            (preimageLift (I := I) (M := M) g hu_h)
        - (2 : ℝ) • h_ricci_part‖ +
      ‖(2 : ℝ) • h_hess_part‖ := by
    exact norm_sub_le _ _
  have hstep2 : ‖gradInnerCLM (I := I) (M := M) g φ u_h
        - gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
        - gradInnerCLM (I := I) (M := M) g φ
            (preimageLift (I := I) (M := M) g hu_h)
        - (2 : ℝ) • h_ricci_part‖ ≤
      ‖gradInnerCLM (I := I) (M := M) g φ u_h
        - gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
        - gradInnerCLM (I := I) (M := M) g φ
            (preimageLift (I := I) (M := M) g hu_h)‖ +
      ‖(2 : ℝ) • h_ricci_part‖ := by
    exact norm_sub_le _ _
  have hstep3 : ‖gradInnerCLM (I := I) (M := M) g φ u_h
        - gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
        - gradInnerCLM (I := I) (M := M) g φ
            (preimageLift (I := I) (M := M) g hu_h)‖ ≤
      ‖gradInnerCLM (I := I) (M := M) g φ u_h
        - gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h‖ +
      ‖gradInnerCLM (I := I) (M := M) g φ
        (preimageLift (I := I) (M := M) g hu_h)‖ := by
    exact norm_sub_le _ _
  have hstep4 : ‖gradInnerCLM (I := I) (M := M) g φ u_h
        - gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h‖ ≤
      ‖gradInnerCLM (I := I) (M := M) g φ u_h‖ +
      ‖gradInnerCLM (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ) u_h‖ := by
    exact norm_sub_le _ _
  have h_smul_ricci : ‖(2 : ℝ) • h_ricci_part‖ = 2 * ‖h_ricci_part‖ := by
    rw [norm_smul]
    simp
  have h_smul_hess : ‖(2 : ℝ) • h_hess_part‖ = 2 * ‖h_hess_part‖ := by
    rw [norm_smul]
    simp
  linarith [hstep1, hstep2, hstep3, hstep4, h_smul_ricci, h_smul_hess,
    norm_nonneg (gradInnerCLM (I := I) (M := M) g φ u_h),
    norm_nonneg (gradInnerCLM (I := I) (M := M) g
      (smoothLaplacianBundle (I := I) (M := M) g φ) u_h),
    norm_nonneg (gradInnerCLM (I := I) (M := M) g φ
      (preimageLift (I := I) (M := M) g hu_h)),
    norm_nonneg ((2 : ℝ) • h_ricci_part),
    norm_nonneg ((2 : ℝ) • h_hess_part)]

omit [NeZero (Module.finrank ℝ E)] in
lemma smoothRicciPairingLp_coeFn
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    (smoothRicciPairingLp (I := I) (M := M) g φ v :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (fun b : M =>
        ricciTensor (I := I) g b
          (gradFun (I := I) g φ b) (gradFun (I := I) g v.toFun b)) := by
  unfold smoothRicciPairingLp
  exact MemLp.coeFn_toLp
    (smoothRicciPairingBundle (I := I) (M := M) g φ v).memLp_two

end GradInnerLaplacianRhs
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/GradInner/Laplacian/Rhs/Pairings.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/Ricci/DualNorm.lean ======
section


open DifferentialGeometry.SmoothRiemannianMetric (metric_inner_cauchy_schwarz_sq)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace RicciDualNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem


private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def ricciCovectorChartCoord
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (j : Fin (Module.finrank ℝ E)) (b : M) : ℝ :=
  ricciTensor (I := I) g b (gradFun (I := I) g φ b)
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b)

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] lemma ricciCovectorChartCoord_def
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (j : Fin (Module.finrank ℝ E)) (b : M) :
    ricciCovectorChartCoord (I := I) g α φ j b =
      ricciTensor (I := I) g b (gradFun (I := I) g φ b)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem ricciCovectorChartCoord_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (ricciCovectorChartCoord (I := I) g α φ j)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  classical
  have hRic : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) b
        (ricciTensor (I := I) g b)) :=
    ricciTensor_contMDiff (I := I) g
  have hGrad : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun b : M => gradFun (I := I) g φ b)) :=
    gradFun_contMDiff_total_section (I := I) g φ.contMDiff
  have hBasis : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVec (I := I) α j)
      (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) α j
  have happ : ContMDiffOn I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun b : M => (⟨b,
          ricciTensor (I := I) g b
            (gradFun (I := I) g φ b)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b)⟩ :
          TotalSpace ℝ (Bundle.Trivial M ℝ)))
      (trivializationAt E (TangentSpace I) α).baseSet :=
    ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (b := id) hRic.contMDiffOn hGrad.contMDiffOn hBasis
  change ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun b : M => ricciTensor (I := I) g b
        (gradFun (I := I) g φ b) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b))
      (trivializationAt E (TangentSpace I) α).baseSet
  intro b hb
  have hpb := happ b hb
  rw [Bundle.contMDiffWithinAt_totalSpace] at hpb
  exact hpb.2

noncomputable def chartRicciDualNormSq
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯) (b : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    ricciCovectorChartCoord (I := I) g α φ i b *
      ricciCovectorChartCoord (I := I) g α φ j b *
      chartInvGramMatrix (I := I) g α b i j

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] lemma chartRicciDualNormSq_def
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯) (b : M) :
    chartRicciDualNormSq (I := I) g α φ b =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ricciCovectorChartCoord (I := I) g α φ i b *
          ricciCovectorChartCoord (I := I) g α φ j b *
          chartInvGramMatrix (I := I) g α b i j := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem chartRicciDualNormSq_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (chartRicciDualNormSq (I := I) g α φ)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  classical
  unfold chartRicciDualNormSq
  refine contMDiffOn_finsetSum (fun i _ => ?_)
  refine contMDiffOn_finsetSum (fun j _ => ?_)
  have h1 := ricciCovectorChartCoord_contMDiffOn (I := I) g α φ i
  have h2 := ricciCovectorChartCoord_contMDiffOn (I := I) g α φ j
  have h3 := chartInvGramMatrix_entry_contMDiffOn (I := I) g α i j
  exact (h1.mul h2).mul h3

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem chartRicciDualNormSq_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯) :
    ContinuousOn (chartRicciDualNormSq (I := I) g α φ)
      (trivializationAt E (TangentSpace I) α).baseSet :=
  (chartRicciDualNormSq_contMDiffOn (I := I) g α φ).continuousOn

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem chartRicciDualNormSq_bdd_on_compact
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {K : Set M} (hK_compact : IsCompact K)
    (hK_subset : K ⊆ (trivializationAt E (TangentSpace I) α).baseSet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ K, chartRicciDualNormSq (I := I) g α φ b ≤ C := by
  classical
  have h_cont : ContinuousOn (chartRicciDualNormSq (I := I) g α φ) K :=
    (chartRicciDualNormSq_continuousOn (I := I) g α φ).mono hK_subset
  by_cases hK_ne : K.Nonempty
  · obtain ⟨b_max, hb_max_mem, hb_max⟩ :=
      hK_compact.exists_isMaxOn hK_ne h_cont
    refine ⟨max (chartRicciDualNormSq (I := I) g α φ b_max) 0, le_max_right _ _, ?_⟩
    intro b hb
    have h := hb_max hb
    exact h.trans (le_max_left _ _)
  · refine ⟨0, le_refl 0, ?_⟩
    intro b hb
    exfalso; exact hK_ne ⟨b, hb⟩

noncomputable def ricciSharp (g : SmoothRiemannianMetric I M)
    (φ : C^∞⟮I, M; ℝ⟯) (b : M) : TangentSpace I b :=
  DifferentialGeometry.Geometry.Operator.metricSharp (I := I) g b
    (ricciTensor (I := I) g b (gradFun (I := I) g φ b)).toLinearMap

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] lemma ricciSharp_def (g : SmoothRiemannianMetric I M)
    (φ : C^∞⟮I, M; ℝ⟯) (b : M) :
    ricciSharp (I := I) g φ b =
      DifferentialGeometry.Geometry.Operator.metricSharp (I := I) g b
        (ricciTensor (I := I) g b (gradFun (I := I) g φ b)).toLinearMap := rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma inner_ricciSharp (g : SmoothRiemannianMetric I M)
    (φ : C^∞⟮I, M; ℝ⟯) (b : M) (w : TangentSpace I b) :
    g.inner b (ricciSharp (I := I) g φ b) w =
      ricciTensor (I := I) g b (gradFun (I := I) g φ b) w := by
  rw [ricciSharp_def]
  exact DifferentialGeometry.Geometry.Operator.inner_metricSharp (I := I) g b
    (ricciTensor (I := I) g b (gradFun (I := I) g φ b)).toLinearMap w

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma inner_ricciSharp_right (g : SmoothRiemannianMetric I M)
    (φ : C^∞⟮I, M; ℝ⟯) (b : M) (w : TangentSpace I b) :
    g.inner b w (ricciSharp (I := I) g φ b) =
      ricciTensor (I := I) g b (gradFun (I := I) g φ b) w := by
  rw [g.symm b w (ricciSharp (I := I) g φ b)]
  exact inner_ricciSharp (I := I) g φ b w

noncomputable def ricciSharpChartCoeff
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (k : Fin (Module.finrank ℝ E)) (b : M) : ℝ :=
  ∑ j : Fin (Module.finrank ℝ E),
    chartInvGramMatrix (I := I) g α b k j *
      ricciCovectorChartCoord (I := I) g α φ j b

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] lemma ricciSharpChartCoeff_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (k : Fin (Module.finrank ℝ E)) (b : M) :
    ricciSharpChartCoeff (I := I) g α φ k b =
      ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g α b k j *
          ricciCovectorChartCoord (I := I) g α φ j b := rfl

noncomputable def ricciSharpChartLocal
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (b : M) : TangentSpace I b :=
  ∑ k : Fin (Module.finrank ℝ E),
    ricciSharpChartCoeff (I := I) g α φ k b •
      DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma inner_ricciSharpChartLocal_chartBasis
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {b : M} (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (k : Fin (Module.finrank ℝ E)) :
    g.inner b (ricciSharpChartLocal (I := I) g α φ b)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b) =
      ricciCovectorChartCoord (I := I) g α φ k b := by
  classical
  unfold ricciSharpChartLocal
  rw [show g.inner b (∑ i, ricciSharpChartCoeff (I := I) g α φ i b •
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b) =
          ∑ i, ricciSharpChartCoeff (I := I) g α φ i b *
            g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b) from ?_]
  swap
  · rw [show (g.inner b (∑ i, ricciSharpChartCoeff (I := I) g α φ i b •
                DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b)) =
            (∑ i, ricciSharpChartCoeff (I := I) g α φ i b •
                g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b)) from ?_]
    · rw [sum_apply]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [smul_apply, smul_eq_mul]
    · rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [map_smul]
  have ha : ∀ i, ricciSharpChartCoeff (I := I) g α φ i b =
      ∑ j, chartInvGramMatrix (I := I) g α b i j *
        ricciCovectorChartCoord (I := I) g α φ j b := fun i => rfl
  rw [show ∑ i, ricciSharpChartCoeff (I := I) g α φ i b *
            g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b) =
          ∑ i, (∑ j, chartInvGramMatrix (I := I) g α b i j *
              ricciCovectorChartCoord (I := I) g α φ j b) *
              DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i k from ?_]
  swap
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [ha i]
    rfl
  rw [show ∑ i, (∑ j, chartInvGramMatrix (I := I) g α b i j *
              ricciCovectorChartCoord (I := I) g α φ j b) *
                DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i k =
          ∑ j, (∑ i, chartInvGramMatrix (I := I) g α b i j *
              DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i k) *
            ricciCovectorChartCoord (I := I) g α φ j b from ?_]
  swap
  · rw [show ∑ i, (∑ j, chartInvGramMatrix (I := I) g α b i j *
                ricciCovectorChartCoord (I := I) g α φ j b) *
                  DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i k =
              ∑ i, ∑ j, (chartInvGramMatrix (I := I) g α b i j *
                  DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i k) *
                  ricciCovectorChartCoord (I := I) g α φ j b from ?_]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [← Finset.sum_mul]
    · refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
  have hsym : ∀ i, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i k =
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b k i := fun i => g.symm b _ _
  have hkron : ∀ j, (∑ i, chartInvGramMatrix (I := I) g α b i j *
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i k) =
      if k = j then (1 : ℝ) else 0 := by
    intro j
    rw [show (∑ i, chartInvGramMatrix (I := I) g α b i j *
              DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i k) =
            (∑ i, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b k i *
              chartInvGramMatrix (I := I) g α b i j) from ?_]
    swap
    · refine Finset.sum_congr rfl ?_
      intro i _
      rw [hsym i]
      ring
    have hidentity : (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b *
          chartInvGramMatrix (I := I) g α b) k j =
        if k = j then (1 : ℝ) else 0 := by
      rw [chartGramMatrix_mul_chartInvGramMatrix (I := I) g α hb]
      rw [Matrix.one_apply]
    rw [← hidentity]
    rw [Matrix.mul_apply]
  rw [show ∑ j, (∑ i, chartInvGramMatrix (I := I) g α b i j *
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i k) *
              ricciCovectorChartCoord (I := I) g α φ j b =
          ∑ j, (if k = j then (1 : ℝ) else 0) *
            ricciCovectorChartCoord (I := I) g α φ j b from
      Finset.sum_congr rfl (fun j _ => by rw [hkron j])]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    rw [ite_eq_right (Ne.symm hjk), zero_mul]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma ricciSharpChartLocal_eq_ricciSharp
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {b : M} (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    ricciSharpChartLocal (I := I) g α φ b =
      ricciSharp (I := I) g φ b := by
  classical
  apply DifferentialGeometry.Geometry.Operator.metricFlatLinear_injective (I := I) g b
  ext v
  change g.inner b (ricciSharpChartLocal (I := I) g α φ b) v =
    g.inner b (ricciSharp (I := I) g φ b) v
  rw [inner_ricciSharp (I := I) g φ b v]
  set bs : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I b) :=
    DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hb
  set c : Fin (Module.finrank ℝ E) → ℝ := fun k => bs.repr v k
  have hv_decomp : v = ∑ k, c k • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b := by
    have h1 : v = ∑ k, bs.repr v k • bs k := (bs.sum_repr v).symm
    rw [h1]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply (I := I) α hb k]
  rw [hv_decomp]
  rw [show g.inner b (ricciSharpChartLocal (I := I) g α φ b)
        (∑ k, c k • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b) =
        ∑ k, c k * g.inner b (ricciSharpChartLocal (I := I) g α φ b)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b) from ?_]
  swap
  · rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
  rw [show (ricciTensor (I := I) g b (gradFun (I := I) g φ b))
        (∑ k, c k • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b) =
        ∑ k, c k *
          (ricciTensor (I := I) g b (gradFun (I := I) g φ b))
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b) from ?_]
  swap
  · rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl ?_
  intro k _
  congr 1
  rw [inner_ricciSharpChartLocal_chartBasis (I := I) g α φ hb k]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma inner_ricciSharpChartLocal_self_eq
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯) (b : M) :
    g.inner b (ricciSharpChartLocal (I := I) g α φ b)
        (ricciSharpChartLocal (I := I) g α φ b) =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        ricciSharpChartCoeff (I := I) g α φ k b *
          ricciSharpChartCoeff (I := I) g α φ l b *
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b k l := by
  classical
  unfold ricciSharpChartLocal
  have hexpand :
      g.inner b
          (∑ i, ricciSharpChartCoeff (I := I) g α φ i b •
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b)
          (∑ j, ricciSharpChartCoeff (I := I) g α φ j b •
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b)
        = ∑ i, ∑ j, (ricciSharpChartCoeff (I := I) g α φ i b *
            ricciSharpChartCoeff (I := I) g α φ j b) *
            g.inner b
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) := by
    have hL :
        g.inner b
            (∑ i, ricciSharpChartCoeff (I := I) g α φ i b •
                DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b)
          = ∑ i, ricciSharpChartCoeff (I := I) g α φ i b •
              g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b) := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [map_smul]
    rw [hL]
    rw [sum_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [smul_apply]
    have hR :
        g.inner b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b)
            (∑ j, ricciSharpChartCoeff (I := I) g α φ j b •
                DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b)
          = ∑ j, ricciSharpChartCoeff (I := I) g α φ j b *
              g.inner b
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i b)
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [map_smul, smul_eq_mul]
    rw [hR, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [hexpand]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma sum_sharp_coeff_gram_eq_invGram
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {b : M} (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        ricciSharpChartCoeff (I := I) g α φ k b *
          ricciSharpChartCoeff (I := I) g α φ l b *
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b k l =
      chartRicciDualNormSq (I := I) g α φ b := by
  classical
  set N := Module.finrank ℝ E with hN_def
  set α' : Fin N → ℝ :=
    fun i => ricciCovectorChartCoord (I := I) g α φ i b with hα'_def
  set Ginv : Fin N → Fin N → ℝ :=
    fun i j => chartInvGramMatrix (I := I) g α b i j with hGinv_def
  set G : Fin N → Fin N → ℝ :=
    fun i j => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b i j with hG_def
  have hsym : ∀ k l, G k l = G l k := fun k l => by
    rw [hG_def]; exact g.symm b _ _
  have hinner : ∀ i l, (∑ k, Ginv k i * G k l) =
      if l = i then (1 : ℝ) else 0 := by
    intro i l
    rw [show (∑ k, Ginv k i * G k l) =
        (∑ k, G l k * Ginv k i) from ?_]
    swap
    · refine Finset.sum_congr rfl ?_
      intro k _
      rw [hsym k l]; ring
    have hid : (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b *
            chartInvGramMatrix (I := I) g α b) l i =
        if l = i then (1 : ℝ) else 0 := by
      rw [chartGramMatrix_mul_chartInvGramMatrix (I := I) g α hb]
      rw [Matrix.one_apply]
    change (∑ k, G l k * Ginv k i) =
        if l = i then (1 : ℝ) else 0
    rw [hG_def, hGinv_def]
    rw [← hid, Matrix.mul_apply]
  have hkrInv : ∀ i j, (∑ k, ∑ l, Ginv k i * Ginv l j * G k l) = Ginv i j := by
    intro i j
    rw [show (∑ k, ∑ l, Ginv k i * Ginv l j * G k l) =
        (∑ l, Ginv l j * (∑ k, Ginv k i * G k l)) from ?_]
    swap
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      ring
    rw [show (∑ l, Ginv l j * (∑ k, Ginv k i * G k l)) =
        (∑ l, Ginv l j * (if l = i then (1 : ℝ) else 0)) from
      Finset.sum_congr rfl (fun l _ => by rw [hinner i l])]
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]; ring
    · intro l _ hli
      rw [ite_eq_right hli, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hLHS_full :
      (∑ k, ∑ l,
        ricciSharpChartCoeff (I := I) g α φ k b *
          ricciSharpChartCoeff (I := I) g α φ l b *
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b k l) =
      ∑ i, ∑ j, α' i * α' j * Ginv i j := by
    have hstep1 :
        ∀ k l, ricciSharpChartCoeff (I := I) g α φ k b *
            ricciSharpChartCoeff (I := I) g α φ l b *
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b k l =
          ∑ i, ∑ j, α' i * α' j * (Ginv k i * Ginv l j * G k l) := by
      intro k l
      rw [ricciSharpChartCoeff_def, ricciSharpChartCoeff_def]
      rw [show (∑ i, chartInvGramMatrix (I := I) g α b k i *
                ricciCovectorChartCoord (I := I) g α φ i b) =
              ∑ i, Ginv k i * α' i from
            Finset.sum_congr rfl (fun i _ => by rw [hα'_def, hGinv_def])]
      rw [show (∑ j, chartInvGramMatrix (I := I) g α b l j *
                ricciCovectorChartCoord (I := I) g α φ j b) =
              ∑ j, Ginv l j * α' j from
            Finset.sum_congr rfl (fun j _ => by rw [hα'_def, hGinv_def])]
      rw [show DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b k l = G k l from rfl]
      rw [Finset.sum_mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    have hLHS_subst :
        (∑ k, ∑ l,
          ricciSharpChartCoeff (I := I) g α φ k b *
            ricciSharpChartCoeff (I := I) g α φ l b *
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α b k l) =
        ∑ k, ∑ l, ∑ i, ∑ j,
          α' i * α' j * (Ginv k i * Ginv l j * G k l) :=
      Finset.sum_congr rfl (fun k _ =>
        Finset.sum_congr rfl (fun l _ => hstep1 k l))
    rw [hLHS_subst]
    have hsumprod1 :
        (∑ k, ∑ l, ∑ i, ∑ j,
            α' i * α' j * (Ginv k i * Ginv l j * G k l)) =
        ∑ kl ∈ (Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N)),
          ∑ ij ∈ (Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N)),
            α' ij.1 * α' ij.2 * (Ginv kl.1 ij.1 * Ginv kl.2 ij.2 * G kl.1 kl.2) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl ?_
      intro k _
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [Finset.sum_product]
    rw [hsumprod1]
    rw [Finset.sum_comm]
    have hsumprod2 :
        (∑ ij ∈ (Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N)),
          ∑ kl ∈ (Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N)),
            α' ij.1 * α' ij.2 * (Ginv kl.1 ij.1 * Ginv kl.2 ij.2 * G kl.1 kl.2)) =
        ∑ i, ∑ j, ∑ k, ∑ l,
            α' i * α' j * (Ginv k i * Ginv l j * G k l) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Finset.sum_product]
    rw [hsumprod2]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [show (∑ k, ∑ l, α' i * α' j * (Ginv k i * Ginv l j * G k l)) =
        α' i * α' j * (∑ k, ∑ l, Ginv k i * Ginv l j * G k l) from ?_]
    · rw [hkrInv]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.mul_sum]
  rw [hLHS_full]
  unfold chartRicciDualNormSq
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [hα'_def, hGinv_def]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartRicciDualNormSq_eq_inner_ricciSharp
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {b : M} (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    chartRicciDualNormSq (I := I) g α φ b =
      g.inner b (ricciSharp (I := I) g φ b) (ricciSharp (I := I) g φ b) := by
  classical
  rw [← ricciSharpChartLocal_eq_ricciSharp (I := I) g α φ hb]
  rw [inner_ricciSharpChartLocal_self_eq (I := I) g α φ b]
  exact (sum_sharp_coeff_gram_eq_invGram (I := I) g α φ hb).symm

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartRicciDualNormSq_nonneg
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {b : M} (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    0 ≤ chartRicciDualNormSq (I := I) g α φ b := by
  rw [chartRicciDualNormSq_eq_inner_ricciSharp (I := I) g α φ hb]
  exact metric_inner_self_nonneg (I := I) (M := M) g b _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma ricciPairing_cs_sq
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (b : M) (w : TangentSpace I b) :
    (ricciTensor (I := I) g b (gradFun (I := I) g φ b) w) ^ 2 ≤
      g.inner b (ricciSharp (I := I) g φ b) (ricciSharp (I := I) g φ b) *
        g.inner b w w := by
  rw [show ricciTensor (I := I) g b (gradFun (I := I) g φ b) w =
        g.inner b (ricciSharp (I := I) g φ b) w from
      (inner_ricciSharp (I := I) g φ b w).symm]
  exact metric_inner_cauchy_schwarz_sq (I := I) (M := M) g b _ w

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma ricciPairing_cs_sq_chartLocal
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {b : M} (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (w : TangentSpace I b) :
    (ricciTensor (I := I) g b (gradFun (I := I) g φ b) w) ^ 2 ≤
      chartRicciDualNormSq (I := I) g α φ b * g.inner b w w := by
  rw [chartRicciDualNormSq_eq_inner_ricciSharp (I := I) g α φ hb]
  exact ricciPairing_cs_sq (I := I) g φ b w

section GlobalBound

variable [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tsupport_chartAtlasPOU_compact (α : M) :
    IsCompact (tsupport (fun x : M =>
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x)) :=
  isClosed_tsupport _ |>.isCompact

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M] in
private lemma tsupport_chartAtlasPOU_subset_baseSet (α : M) :
    tsupport (fun x : M => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x) ⊆
      (trivializationAt E (TangentSpace I) α).baseSet := by
  intro x hx
  have hsrc : x ∈ (chartAt H α).source :=
    (chartAtlasPOU_isSubordinate I M) α hx
  rw [trivializationAt_baseSet_eq_chartAt_source]
  exact hsrc

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartRicciDualNormSq_bdd_on_chart_tsupport
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ tsupport (fun x : M =>
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x),
      chartRicciDualNormSq (I := I) g α φ b ≤ C :=
  chartRicciDualNormSq_bdd_on_compact (I := I) g α φ
    (tsupport_chartAtlasPOU_compact (I := I) (M := M) α)
    (tsupport_chartAtlasPOU_subset_baseSet (I := I) (M := M) α)

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_global_ricci_dual_normSq_bound
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : M,
      g.inner b (ricciSharp (I := I) g φ b) (ricciSharp (I := I) g φ b) ≤ C := by
  classical
  have hbound_each : ∀ α, ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ tsupport (fun x : M =>
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x),
      chartRicciDualNormSq (I := I) g α φ b ≤ C := fun α =>
    chartRicciDualNormSq_bdd_on_chart_tsupport (I := I) (M := M) g φ α
  choose Cfn hCfn_nn hCfn_bdd using hbound_each
  by_cases hM_ne : Nonempty M
  · let b₀ : M := Classical.arbitrary M
    obtain ⟨α_seed, _hα_seed_pos⟩ : ∃ α, 0 < (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b₀ :=
      (chartAtlasPOU I M).exists_pos_of_mem (Set.mem_univ b₀)
    have hα_seed_support : (Function.support ((chartAtlasPOU I M) α_seed)).Nonempty :=
      ⟨b₀, ne_of_gt _hα_seed_pos⟩
    have hα_seed_mem : α_seed ∈ chartAtlasPOUFinset (I := I) (M := M) := by
      rw [chartAtlasPOU_finset_mem]
      exact hα_seed_support
    have hS_ne : (chartAtlasPOUFinset (I := I) (M := M)).Nonempty :=
      ⟨α_seed, hα_seed_mem⟩
    refine ⟨(chartAtlasPOUFinset (I := I) (M := M)).sup' hS_ne Cfn, ?_, ?_⟩
    · exact le_trans (hCfn_nn α_seed)
        (Finset.le_sup' (f := Cfn) hα_seed_mem)
    · intro b
      obtain ⟨α₀, hα₀_pos⟩ : ∃ α, 0 < (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b :=
        (chartAtlasPOU I M).exists_pos_of_mem (Set.mem_univ b)
      have hα₀_support : (Function.support ((chartAtlasPOU I M) α₀)).Nonempty :=
        ⟨b, ne_of_gt hα₀_pos⟩
      have hα₀_mem : α₀ ∈ chartAtlasPOUFinset (I := I) (M := M) := by
        rw [chartAtlasPOU_finset_mem]
        exact hα₀_support
      have hb_tsupp : b ∈ tsupport (fun x : M =>
          (chartAtlasPOU I M α₀ : C^∞⟮I, M; ℝ⟯) x) :=
        subset_tsupport _ (ne_of_gt hα₀_pos)
      have hb_base : b ∈ (trivializationAt E (TangentSpace I) α₀).baseSet :=
        tsupport_chartAtlasPOU_subset_baseSet (I := I) (M := M) α₀ hb_tsupp
      have hg_eq : g.inner b (ricciSharp (I := I) g φ b)
            (ricciSharp (I := I) g φ b) =
          chartRicciDualNormSq (I := I) g α₀ φ b :=
        (chartRicciDualNormSq_eq_inner_ricciSharp (I := I) g α₀ φ hb_base).symm
      rw [hg_eq]
      have hb_le_Cα₀ : chartRicciDualNormSq (I := I) g α₀ φ b ≤ Cfn α₀ :=
        hCfn_bdd α₀ b hb_tsupp
      exact le_trans hb_le_Cα₀ (Finset.le_sup' (f := Cfn) hα₀_mem)
  · refine ⟨0, le_refl 0, ?_⟩
    intro b
    exact absurd ⟨b⟩ hM_ne

end GlobalBound

end RicciDualNorm
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/Ricci/DualNorm.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/Ricci/PairingCLM.lean ======
section



open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace RicciPairingCLM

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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def ricciPairingSmooth
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  smoothRicciPairingLp (I := I) (M := M) g φ v

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma ricciPairingSmooth_def
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) :
    ricciPairingSmooth (I := I) (M := M) g φ v =
      smoothRicciPairingLp (I := I) (M := M) g φ v := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma ricciPairingSmooth_coeFn
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) :
    (ricciPairingSmooth (I := I) (M := M) g φ v :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (fun b : M =>
        ricciTensor (I := I) g b
          (gradFun (I := I) g φ b) (gradFun (I := I) g v.toFun b)) :=
  smoothRicciPairingLp_coeFn (I := I) (M := M) g φ v

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma ricciPairingSmooth_pt_add
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (v w : SmoothScalar g) (b : M) :
    ricciTensor (I := I) g b (gradFun (I := I) g φ b)
        (gradFun (I := I) g (v + w).toFun b) =
      ricciTensor (I := I) g b (gradFun (I := I) g φ b)
          (gradFun (I := I) g v.toFun b) +
        ricciTensor (I := I) g b (gradFun (I := I) g φ b)
          (gradFun (I := I) g w.toFun b) := by
  have hgrad_add : gradFun (I := I) g (v + w).toFun b =
      gradFun (I := I) g v.toFun b + gradFun (I := I) g w.toFun b := by
    have hfun : (v + w).toFun = v.toFun + w.toFun := rfl
    rw [hfun]
    exact DifferentialGeometry.Geometry.Operator.gradFun_add (I := I) g
      (v.smooth.mdifferentiable (by simp) b)
      (w.smooth.mdifferentiable (by simp) b)
  rw [hgrad_add, ContinuousLinearMap.map_add]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma ricciPairingSmooth_pt_smul
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (c : ℝ) (v : SmoothScalar g) (b : M) :
    ricciTensor (I := I) g b (gradFun (I := I) g φ b)
        (gradFun (I := I) g (c • v).toFun b) =
      c * ricciTensor (I := I) g b (gradFun (I := I) g φ b)
        (gradFun (I := I) g v.toFun b) := by
  have hgrad_smul : gradFun (I := I) g (c • v).toFun b =
      c • gradFun (I := I) g v.toFun b := by
    have h := SmoothScalar.grad_g_smul_apply (I := I) (g := g) c v b
    change gradFun (I := I) g (c • v).toFun b =
      c • gradFun (I := I) g v.toFun b at h
    exact h
  rw [hgrad_smul]
  rw [ContinuousLinearMap.map_smul, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
theorem ricciPairingSmooth_add
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (v w : SmoothScalar g) :
    ricciPairingSmooth (I := I) (M := M) g φ (v + w) =
      ricciPairingSmooth (I := I) (M := M) g φ v +
        ricciPairingSmooth (I := I) (M := M) g φ w := by
  apply MeasureTheory.Lp.ext
  have h_sum_coe := MeasureTheory.Lp.coeFn_add
    (ricciPairingSmooth (I := I) (M := M) g φ v)
    (ricciPairingSmooth (I := I) (M := M) g φ w)
  have h_lhs := ricciPairingSmooth_coeFn (I := I) (M := M) g φ (v + w)
  have h_v := ricciPairingSmooth_coeFn (I := I) (M := M) g φ v
  have h_w := ricciPairingSmooth_coeFn (I := I) (M := M) g φ w
  refine h_lhs.trans ?_
  refine EventuallyEq.symm ?_
  filter_upwards [h_sum_coe, h_v, h_w] with b h_sum h_v_eq h_w_eq
  rw [h_sum, Pi.add_apply, h_v_eq, h_w_eq]
  exact (ricciPairingSmooth_pt_add (I := I) (M := M) g φ v w b).symm

omit [NeZero (Module.finrank ℝ E)] in
theorem ricciPairingSmooth_smul
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (c : ℝ) (v : SmoothScalar g) :
    ricciPairingSmooth (I := I) (M := M) g φ (c • v) =
      c • ricciPairingSmooth (I := I) (M := M) g φ v := by
  apply MeasureTheory.Lp.ext
  have h_smul_coe := MeasureTheory.Lp.coeFn_smul c
    (ricciPairingSmooth (I := I) (M := M) g φ v)
  have h_lhs := ricciPairingSmooth_coeFn (I := I) (M := M) g φ (c • v)
  have h_v := ricciPairingSmooth_coeFn (I := I) (M := M) g φ v
  refine h_lhs.trans ?_
  refine EventuallyEq.symm ?_
  filter_upwards [h_smul_coe, h_v] with b h_smul h_v_eq
  rw [h_smul, Pi.smul_apply, h_v_eq, smul_eq_mul]
  exact (ricciPairingSmooth_pt_smul (I := I) (M := M) g φ c v b).symm

noncomputable def ricciPairingSmoothLin
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    SmoothScalar g →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) where
  toFun v := ricciPairingSmooth (I := I) (M := M) g φ v
  map_add' v w := ricciPairingSmooth_add (I := I) (M := M) g φ v w
  map_smul' c v := ricciPairingSmooth_smul (I := I) (M := M) g φ c v

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma ricciPairingSmoothLin_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) :
    ricciPairingSmoothLin (I := I) (M := M) g φ v =
      ricciPairingSmooth (I := I) (M := M) g φ v := rfl

noncomputable def ricciPairingCLMOnSmoothOfBound
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (C : ℝ)
    (hC_bound : ∀ v : SmoothScalar g,
      ‖ricciPairingSmooth (I := I) (M := M) g φ v‖ ≤ C * ‖v‖) :
    SmoothScalar g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (ricciPairingSmoothLin (I := I) (M := M) g φ).mkContinuous C hC_bound

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma ricciPairingCLMOnSmoothOfBound_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (C : ℝ)
    (hC_bound : ∀ v : SmoothScalar g,
      ‖ricciPairingSmooth (I := I) (M := M) g φ v‖ ≤ C * ‖v‖)
    (v : SmoothScalar g) :
    ricciPairingCLMOnSmoothOfBound (I := I) (M := M) g φ C hC_bound v =
      ricciPairingSmooth (I := I) (M := M) g φ v := rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma denseRange_toComplL_smoothScalar
    (g : SmoothRiemannianMetric I M) :
    DenseRange (UniformSpace.Completion.toComplL :
      SmoothScalar g →L[ℝ] H1Compl g) := by
  rw [show (UniformSpace.Completion.toComplL : SmoothScalar g → H1Compl g) =
      ((↑) : SmoothScalar g → UniformSpace.Completion (SmoothScalar g)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.denseRange_coe

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma isUniformInducing_toComplL_smoothScalar
    (g : SmoothRiemannianMetric I M) :
    IsUniformInducing
      (UniformSpace.Completion.toComplL :
        SmoothScalar g →L[ℝ] H1Compl g) := by
  rw [show (UniformSpace.Completion.toComplL : SmoothScalar g → H1Compl g) =
      ((↑) : SmoothScalar g → UniformSpace.Completion (SmoothScalar g)) from
      UniformSpace.Completion.coe_toComplL]
  exact UniformSpace.Completion.isUniformInducing_coe (SmoothScalar g)

noncomputable def ricciPairingCLMOfBound
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (C : ℝ)
    (hC_bound : ∀ v : SmoothScalar g,
      ‖ricciPairingSmooth (I := I) (M := M) g φ v‖ ≤ C * ‖v‖) :
    H1Compl g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  ContinuousLinearMap.extend
    (ricciPairingCLMOnSmoothOfBound (I := I) (M := M) g φ C hC_bound)
    (UniformSpace.Completion.toComplL :
      SmoothScalar g →L[ℝ] H1Compl g)

omit [NeZero (Module.finrank ℝ E)] in
theorem ricciPairingCLMOfBound_smoothToH1Compl
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (C : ℝ)
    (hC_bound : ∀ v : SmoothScalar g,
      ‖ricciPairingSmooth (I := I) (M := M) g φ v‖ ≤ C * ‖v‖)
    (v : SmoothScalar g) :
    ricciPairingCLMOfBound (I := I) (M := M) g φ C hC_bound
        (smoothToH1Compl (I := I) (M := M) g v) =
      ricciPairingSmooth (I := I) (M := M) g φ v := by
  unfold ricciPairingCLMOfBound
  exact ContinuousLinearMap.extend_eq
    (ricciPairingCLMOnSmoothOfBound (I := I) (M := M) g φ C hC_bound)
    (e := UniformSpace.Completion.toComplL)
    (denseRange_toComplL_smoothScalar (I := I) (M := M) g)
    (isUniformInducing_toComplL_smoothScalar (I := I) (M := M) g) v

omit [NeZero (Module.finrank ℝ E)] in
lemma ricciPairingSmooth_norm_nonneg
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    0 ≤ ‖ricciPairingSmooth (I := I) (M := M) g φ v‖ :=
  norm_nonneg _

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma smoothRicciPairing_continuous
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) :
    Continuous (fun b : M => ricciTensor (I := I) g b
      (gradFun (I := I) g φ b) (gradFun (I := I) g v.toFun b)) :=
  (smoothRicciPairing_contMDiff (I := I) (M := M) g φ v).continuous

open DifferentialGeometry.Analysis.Laplacian.RicciDualNorm

omit [NeZero (Module.finrank ℝ E)] in
lemma ricciPairingSmooth_norm_sq
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    ‖ricciPairingSmooth (I := I) (M := M) g φ v‖ ^ 2 =
      ∫ b, (ricciTensor (I := I) g b
              (gradFun (I := I) g φ b) (gradFun (I := I) g v.toFun b)) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have h := real_inner_self_eq_norm_sq
    (ricciPairingSmooth (I := I) (M := M) g φ v)
  rw [L2.inner_def (𝕜 := ℝ)] at h
  have hae_coe := ricciPairingSmooth_coeFn (I := I) (M := M) g φ v
  have hae : (fun a : M =>
        @inner ℝ _ _
          ((ricciPairingSmooth (I := I) (M := M) g φ v :
              Lp ℝ 2 _) a)
          ((ricciPairingSmooth (I := I) (M := M) g φ v :
              Lp ℝ 2 _) a)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (fun a : M =>
        (ricciTensor (I := I) g a
          (gradFun (I := I) g φ a) (gradFun (I := I) g v.toFun a)) ^ 2) := by
    filter_upwards [hae_coe] with a hae_a
    rw [hae_a]
    rw [show (ricciTensor (I := I) g a (gradFun (I := I) g φ a)
            (gradFun (I := I) g v.toFun a)) ^ 2 =
        (ricciTensor (I := I) g a (gradFun (I := I) g φ a)
            (gradFun (I := I) g v.toFun a)) *
        (ricciTensor (I := I) g a (gradFun (I := I) g φ a)
            (gradFun (I := I) g v.toFun a)) from sq _]
    rfl
  rw [integral_congr_ae hae] at h
  exact h.symm

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma ricciPairing_sq_le_C_mul_grad
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {C : ℝ} (hC_bound : ∀ b : M,
      g.inner b (ricciSharp (I := I) g φ b) (ricciSharp (I := I) g φ b) ≤ C)
    (v : SmoothScalar g) (b : M) :
    (ricciTensor (I := I) g b
        (gradFun (I := I) g φ b) (gradFun (I := I) g v.toFun b)) ^ 2 ≤
      C * g.inner b (gradFun (I := I) g v.toFun b) (gradFun (I := I) g v.toFun b) := by
  have h_cs := ricciPairing_cs_sq (I := I) g φ b (gradFun (I := I) g v.toFun b)
  have h_grad_nn : 0 ≤ g.inner b (gradFun (I := I) g v.toFun b)
      (gradFun (I := I) g v.toFun b) :=
    metric_inner_self_nonneg (I := I) (M := M) g b _
  calc (ricciTensor (I := I) g b
          (gradFun (I := I) g φ b) (gradFun (I := I) g v.toFun b)) ^ 2
      ≤ g.inner b (ricciSharp (I := I) g φ b)
            (ricciSharp (I := I) g φ b) *
          g.inner b (gradFun (I := I) g v.toFun b)
            (gradFun (I := I) g v.toFun b) := h_cs
    _ ≤ C * g.inner b (gradFun (I := I) g v.toFun b)
            (gradFun (I := I) g v.toFun b) :=
        mul_le_mul_of_nonneg_right (hC_bound b) h_grad_nn

omit [NeZero (Module.finrank ℝ E)] in
lemma ricciPairingSmooth_norm_sq_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {C : ℝ} (hC_nn : 0 ≤ C) (hC_bound : ∀ b : M,
      g.inner b (ricciSharp (I := I) g φ b) (ricciSharp (I := I) g φ b) ≤ C)
    (v : SmoothScalar g) :
    ‖ricciPairingSmooth (I := I) (M := M) g φ v‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
  rw [ricciPairingSmooth_norm_sq (I := I) (M := M) g φ v]
  have h_pt : ∀ b : M,
      (ricciTensor (I := I) g b (gradFun (I := I) g φ b)
          (gradFun (I := I) g v.toFun b)) ^ 2 ≤
        C * g.inner b (gradFun (I := I) g v.toFun b)
            (gradFun (I := I) g v.toFun b) := fun b =>
    ricciPairing_sq_le_C_mul_grad (I := I) (M := M) g φ hC_bound v b
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hLHS_cont : Continuous (fun b : M =>
      (ricciTensor (I := I) g b (gradFun (I := I) g φ b)
          (gradFun (I := I) g v.toFun b)) ^ 2) :=
    (smoothRicciPairing_continuous (I := I) (M := M) g φ v).pow 2
  have hLHS_int : Integrable (fun b : M =>
      (ricciTensor (I := I) g b (gradFun (I := I) g φ b)
          (gradFun (I := I) g v.toFun b)) ^ 2)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hLHS_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgrad_cont : Continuous (fun b : M =>
      g.inner b (gradFun (I := I) g v.toFun b) (gradFun (I := I) g v.toFun b)) := by
    exact gradInnerSmooth_continuous (I := I) (M := M) g
      ⟨v.toFun, v.smooth⟩ v
  have hgrad_int : Integrable (fun b : M =>
      g.inner b (gradFun (I := I) g v.toFun b) (gradFun (I := I) g v.toFun b))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hgrad_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRHS_int : Integrable (fun b : M =>
      C * g.inner b (gradFun (I := I) g v.toFun b)
          (gradFun (I := I) g v.toFun b))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hgrad_int.const_mul _
  have h_int_le := integral_mono_ae hLHS_int hRHS_int
    (Filter.Eventually.of_forall h_pt)
  rw [integral_const_mul] at h_int_le
  have h_grad_int_le := integral_inner_grad_self_le_h1_norm_sq (g := g) v
  exact le_trans h_int_le (mul_le_mul_of_nonneg_left h_grad_int_le hC_nn)

omit [NeZero (Module.finrank ℝ E)] in
lemma ricciPairingSmooth_norm_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {C : ℝ} (hC_nn : 0 ≤ C) (hC_bound : ∀ b : M,
      g.inner b (ricciSharp (I := I) g φ b) (ricciSharp (I := I) g φ b) ≤ C)
    (v : SmoothScalar g) :
    ‖ricciPairingSmooth (I := I) (M := M) g φ v‖ ≤ Real.sqrt C * ‖v‖ := by
  have h_sq : ‖ricciPairingSmooth (I := I) (M := M) g φ v‖ ^ 2 ≤
      (Real.sqrt C * ‖v‖) ^ 2 := by
    have h := ricciPairingSmooth_norm_sq_le (I := I) (M := M) g φ hC_nn hC_bound v
    have hrhs : (Real.sqrt C * ‖v‖) ^ 2 = C * ‖v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC_nn]
    rw [hrhs]
    exact h
  have h_lhs_nn : 0 ≤ ‖ricciPairingSmooth (I := I) (M := M) g φ v‖ :=
    norm_nonneg _
  have h_rhs_nn : 0 ≤ Real.sqrt C * ‖v‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  exact abs_le_of_sq_le_sq' h_sq h_rhs_nn |>.2

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_ricciPairing_lipschitz_bound
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : SmoothScalar g,
      ‖ricciPairingSmooth (I := I) (M := M) g φ v‖ ≤ C * ‖v‖ := by
  obtain ⟨C_sq, hC_sq_nn, hC_bound⟩ :=
    exists_global_ricci_dual_normSq_bound (I := I) (M := M) g φ
  refine ⟨Real.sqrt C_sq, Real.sqrt_nonneg _, ?_⟩
  intro v
  exact ricciPairingSmooth_norm_le (I := I) (M := M) g φ hC_sq_nn hC_bound v

noncomputable def ricciPairingCLMOnSmooth
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    SmoothScalar g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  ricciPairingCLMOnSmoothOfBound (I := I) (M := M) g φ
    (Classical.choose (exists_ricciPairing_lipschitz_bound (I := I) (M := M) g φ))
    (Classical.choose_spec
      (exists_ricciPairing_lipschitz_bound (I := I) (M := M) g φ)).2

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma ricciPairingCLMOnSmooth_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) :
    ricciPairingCLMOnSmooth (I := I) (M := M) g φ v =
      ricciPairingSmooth (I := I) (M := M) g φ v := rfl

noncomputable def ricciPairingCLM
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) :
    H1Compl g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  ricciPairingCLMOfBound (I := I) (M := M) g φ
    (Classical.choose (exists_ricciPairing_lipschitz_bound (I := I) (M := M) g φ))
    (Classical.choose_spec
      (exists_ricciPairing_lipschitz_bound (I := I) (M := M) g φ)).2

omit [NeZero (Module.finrank ℝ E)] in
theorem ricciPairingCLM_smoothToH1Compl
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    ricciPairingCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      ricciPairingSmooth (I := I) (M := M) g φ v := by
  unfold ricciPairingCLM
  exact ricciPairingCLMOfBound_smoothToH1Compl (I := I) (M := M) g φ _ _ v

end RicciPairingCLM
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/Ricci/PairingCLM.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/Pairing/Chart.lean ======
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
namespace HessianPairingChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem


private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def hessPairingChart
    (g : SmoothRiemannianMetric I M) (φ v : C^∞⟮I, M; ℝ⟯) (b : M) : ℝ :=
  (chartHessFrobeniusSq (I := I) g
        (fun x : M => φ x + v x) b -
      chartHessFrobeniusSq (I := I) g
        (fun x : M => φ x - v x) b) / 4

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma hessPairingChart_def
    (g : SmoothRiemannianMetric I M) (φ v : C^∞⟮I, M; ℝ⟯) (b : M) :
    hessPairingChart (I := I) g φ v b =
      (chartHessFrobeniusSq (I := I) g
            (fun x : M => φ x + v x) b -
          chartHessFrobeniusSq (I := I) g
            (fun x : M => φ x - v x) b) / 4 := rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma smoothAddOfTwoSmooth
    (φ v : C^∞⟮I, M; ℝ⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => φ x + v x) :=
  φ.contMDiff.add v.contMDiff

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma smoothSubOfTwoSmooth
    (φ v : C^∞⟮I, M; ℝ⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => φ x - v x) :=
  φ.contMDiff.sub v.contMDiff

omit [SigmaCompactSpace M] in
omit [CompactSpace M] in
theorem hessPairingChart_continuous
    (g : SmoothRiemannianMetric I M) (φ v : C^∞⟮I, M; ℝ⟯) :
    Continuous (hessPairingChart (I := I) g φ v) := by
  classical
  unfold hessPairingChart
  have h1 := chartHessFrobeniusSq_continuous (I := I) g
    (smoothAddOfTwoSmooth (I := I) φ v)
  have h2 := chartHessFrobeniusSq_continuous (I := I) g
    (smoothSubOfTwoSmooth (I := I) φ v)
  exact (h1.sub h2).div_const 4

theorem hessPairingChart_memLp_two
    (g : SmoothRiemannianMetric I M) (φ v : C^∞⟮I, M; ℝ⟯) :
    MemLp (hessPairingChart (I := I) g φ v) 2
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  exact (hessPairingChart_continuous (I := I) g φ v).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

noncomputable def smoothScalarToContMDiffMap
    {g : SmoothRiemannianMetric I M} (v : SmoothScalar g) : C^∞⟮I, M; ℝ⟯ :=
  ⟨v.toFun, v.smooth⟩

noncomputable def hessPairingSmoothLp
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (hessPairingChart_memLp_two (I := I) g φ
      (smoothScalarToContMDiffMap (I := I) (g := g) v)).toLp _

@[simp] lemma hessPairingSmoothLp_def
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    hessPairingSmoothLp (I := I) (M := M) g φ v =
      (hessPairingChart_memLp_two (I := I) g φ
        (smoothScalarToContMDiffMap (I := I) (g := g) v)).toLp _ := rfl

lemma hessPairingSmoothLp_coeFn
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    (hessPairingSmoothLp (I := I) (M := M) g φ v :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (hessPairingChart (I := I) g φ
        (smoothScalarToContMDiffMap (I := I) (g := g) v)) :=
  MemLp.coeFn_toLp _

end HessianPairingChart
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/Pairing/Chart.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/Pairing/LaplacianDomain.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace HessianPairingLapDom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.HessianLpClass
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def chartHessianPhiOnEuclid
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (i j : Fin (Module.finrank ℝ E)) (y : EuclN) : ℝ :=
  chartHessianTensor (I := I) g α (φ : M → ℝ) i j
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma chartHessianPhiOnEuclid_def
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (i j : Fin (Module.finrank ℝ E)) (y : EuclN) :
    chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y =
      chartHessianTensor (I := I) g α (φ : M → ℝ) i j
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := rfl

private noncomputable def cutoffHessianPhi
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (i j : Fin (Module.finrank ℝ E)) (y : EuclN) : ℝ :=
  chartCutoffα (I := I) (M := M) α y *
    chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y

omit [NeZero (Module.finrank ℝ E)] in
private lemma cutoffHessianPhi_def
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (i j : Fin (Module.finrank ℝ E)) (y : EuclN) :
    cutoffHessianPhi (I := I) (M := M) g α φ i j y =
      chartCutoffα (I := I) (M := M) α y *
        chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y := rfl

noncomputable def hessPairingChartLocal
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (y : EuclN) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          invGramOnEuclid (I := I) g α i k y *
            invGramOnEuclid (I := I) g α j l y *
            chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y *
            laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma hessPairingChartLocal_def
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (y : EuclN) :
    hessPairingChartLocal (I := I) (M := M) g α φ (u_h := u_h) y =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              invGramOnEuclid (I := I) g α i k y *
                invGramOnEuclid (I := I) g α j l y *
                chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y *
                laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y := rfl

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartHessianPhiOnEuclid_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hrewrite : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
      chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y =
        chartIteratedPartialDeriv (I := I) α (φ : M → ℝ) i j
          ((toEuclidean (E := E)).symm y) -
        ∑ k : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g α i j k ((toEuclidean (E := E)).symm y) *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α (φ : M → ℝ))
              ((toEuclidean (E := E)).symm y) := by
    intro y hy
    have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target :=
      toEuclidean_symm_mem_target (I := I) hy
    have h_inv : extChartAt I α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
        (toEuclidean (E := E)).symm y :=
      (extChartAt I α).right_inv hy_target
    rw [chartHessianPhiOnEuclid_def, chartHessianTensor_def, h_inv]
  refine ContinuousOn.congr ?_ hrewrite
  refine ContinuousOn.fun_sub ?_ ?_
  · have h_toE_cont : Continuous (fun y : EuclN => (toEuclidean (E := E)).symm y) :=
      (toEuclidean (E := E)).symm.continuous
    have h_smooth_target : ContDiffOn ℝ ∞ (scalarOnE (I := I) α (φ : M → ℝ))
        (extChartAt I α).target :=
      scalarOnE_contDiffOn (I := I) α φ.contMDiff
    have h_int_eq_target : interior (extChartAt I α).target = (extChartAt I α).target :=
      (isOpen_extChartAt_target (I := I) α).interior_eq
    have h_smooth_iter : ContDiffOn ℝ ∞
        (chartIteratedPartialDeriv (I := I) α (φ : M → ℝ) i j)
        (extChartAt I α).target := by
      unfold chartIteratedPartialDeriv DifferentialGeometry.Tensor.Coordinates.partialDeriv
      have h_fder1 : ContDiffOn ℝ ∞
          (fderiv ℝ (scalarOnE (I := I) α (φ : M → ℝ)))
          (extChartAt I α).target :=
        h_smooth_target.fderiv_of_isOpen (isOpen_extChartAt_target (I := I) α)
          (by rw [ENat.coe_top_add_one])
      have h_pd_j : ContDiffOn ℝ ∞
          (fun z : E => fderiv ℝ (scalarOnE (I := I) α (φ : M → ℝ)) z
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j))
          (extChartAt I α).target :=
        h_fder1.clm_apply contDiffOn_const
      have h_fder2 : ContDiffOn ℝ ∞
          (fderiv ℝ (fun z : E => fderiv ℝ (scalarOnE (I := I) α (φ : M → ℝ)) z
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)))
          (extChartAt I α).target :=
        h_pd_j.fderiv_of_isOpen (isOpen_extChartAt_target (I := I) α)
          (by rw [ENat.coe_top_add_one])
      exact h_fder2.clm_apply contDiffOn_const
    have h_maps : MapsTo (fun y : EuclN => (toEuclidean (E := E)).symm y)
        (chartTargetEuclid (I := I) (M := M) α) (extChartAt I α).target := fun y hy =>
      toEuclidean_symm_mem_target (I := I) hy
    exact h_smooth_iter.continuousOn.comp h_toE_cont.continuousOn h_maps
  · refine continuousOn_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
      (fun k _ => ?_)
    have h_toE_cont : Continuous (fun y : EuclN => (toEuclidean (E := E)).symm y) :=
      (toEuclidean (E := E)).symm.continuous
    have h_int_eq_target : interior (extChartAt I α).target = (extChartAt I α).target :=
      (isOpen_extChartAt_target (I := I) α).interior_eq
    have h_chris_cont : ContinuousOn (chartChristoffel (I := I) g α i j k)
        (extChartAt I α).target := by
      rw [← h_int_eq_target]
      exact (chartChristoffel_contDiffOn_interior (I := I) g α i j k).continuousOn
    have h_smooth_target : ContDiffOn ℝ ∞ (scalarOnE (I := I) α (φ : M → ℝ))
        (extChartAt I α).target :=
      scalarOnE_contDiffOn (I := I) α φ.contMDiff
    have h_pd_cont : ContinuousOn
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α (φ : M → ℝ)))
        (extChartAt I α).target := by
      unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
      rw [← h_int_eq_target]
      have h_smooth_int : ContDiffOn ℝ ∞ (scalarOnE (I := I) α (φ : M → ℝ))
          (interior (extChartAt I α).target) := h_smooth_target.mono interior_subset
      have h_fder : ContDiffOn ℝ ∞
          (fderiv ℝ (scalarOnE (I := I) α (φ : M → ℝ)))
          (interior (extChartAt I α).target) :=
        h_smooth_int.fderiv_of_isOpen isOpen_interior
          (by rw [ENat.coe_top_add_one])
      exact (h_fder.clm_apply contDiffOn_const).continuousOn
    have h_maps : MapsTo (fun y : EuclN => (toEuclidean (E := E)).symm y)
        (chartTargetEuclid (I := I) (M := M) α) (extChartAt I α).target := fun y hy =>
      toEuclidean_symm_mem_target (I := I) hy
    have h_chris_comp : ContinuousOn
        (fun y : EuclN => chartChristoffel (I := I) g α i j k
          ((toEuclidean (E := E)).symm y))
        (chartTargetEuclid (I := I) (M := M) α) :=
      h_chris_cont.comp h_toE_cont.continuousOn h_maps
    have h_pd_comp : ContinuousOn
        (fun y : EuclN => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α (φ : M → ℝ))
          ((toEuclidean (E := E)).symm y))
        (chartTargetEuclid (I := I) (M := M) α) :=
      h_pd_cont.comp h_toE_cont.continuousOn h_maps
    exact h_chris_comp.mul h_pd_comp

omit [NeZero (Module.finrank ℝ E)] in
private lemma cutoffHessianPhi_continuous
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (i j : Fin (Module.finrank ℝ E)) :
    Continuous (cutoffHessianPhi (I := I) (M := M) g α φ i j) := by
  classical
  set η := chartCutoffα (I := I) (M := M) α with hη_def
  set Ω := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set Kη : Set EuclN := tsupport η with hKη_def
  have hη_cont : Continuous η :=
    (chartCutoffα_smooth (I := I) (M := M) α).continuous
  have hKη_compact : IsCompact Kη :=
    chartCutoffα_compactSupport (I := I) (M := M) α
  have hKη_sub_Ω : Kη ⊆ Ω := chartCutoffα_tsupport (I := I) (M := M) α
  have hΩ_open : IsOpen Ω :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_zero_off : ∀ y : EuclN, y ∉ Kη →
      cutoffHessianPhi (I := I) (M := M) g α φ i j y = 0 := by
    intro y hy
    have hη_zero : chartCutoffα (I := I) (M := M) α y = 0 :=
      image_eq_zero_of_notMem_tsupport hy
    unfold cutoffHessianPhi
    rw [hη_zero, zero_mul]
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hyKη : y ∈ Kη
  · have hyΩ : y ∈ Ω := hKη_sub_Ω hyKη
    have hH_cont_at : ContinuousAt (chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j) y :=
      (chartHessianPhiOnEuclid_continuousOn (I := I) (M := M) g α φ i j).continuousAt
        (hΩ_open.mem_nhds hyΩ)
    have hη_cont_at : ContinuousAt η y := hη_cont.continuousAt
    exact hη_cont_at.mul hH_cont_at
  · have h_nbd : (Kη)ᶜ ∈ 𝓝 y :=
      (isClosed_tsupport η).isOpen_compl.mem_nhds hyKη
    have h_eventually_zero :
        cutoffHessianPhi (I := I) (M := M) g α φ i j =ᶠ[𝓝 y]
          (fun _ => (0 : ℝ)) := by
      filter_upwards [h_nbd] with z hz
      exact h_zero_off z hz
    exact (continuousAt_const (y := (0 : ℝ))).congr h_eventually_zero.symm

omit [NeZero (Module.finrank ℝ E)] in
private lemma cutoffHessianPhi_bounded
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (i j : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : EuclN,
      |cutoffHessianPhi (I := I) (M := M) g α φ i j y| ≤ C := by
  classical
  set η := chartCutoffα (I := I) (M := M) α with hη_def
  set Kη : Set EuclN := tsupport η with hKη_def
  have hKη_compact : IsCompact Kη :=
    chartCutoffα_compactSupport (I := I) (M := M) α
  have h_cont : Continuous (cutoffHessianPhi (I := I) (M := M) g α φ i j) :=
    cutoffHessianPhi_continuous (I := I) (M := M) g α φ i j
  have h_zero_off : ∀ y : EuclN, y ∉ Kη →
      cutoffHessianPhi (I := I) (M := M) g α φ i j y = 0 := by
    intro y hy
    have hη_zero : chartCutoffα (I := I) (M := M) α y = 0 :=
      image_eq_zero_of_notMem_tsupport hy
    unfold cutoffHessianPhi
    rw [hη_zero, zero_mul]
  by_cases hKη_ne : Kη.Nonempty
  · have h_norm_cont : ContinuousOn
        (fun y : EuclN => ‖cutoffHessianPhi (I := I) (M := M) g α φ i j y‖) Kη :=
      h_cont.continuousOn.norm
    obtain ⟨y₀, _hy₀_K, hy₀_max⟩ :=
      hKη_compact.exists_isMaxOn hKη_ne h_norm_cont
    set C := ‖cutoffHessianPhi (I := I) (M := M) g α φ i j y₀‖ with hC_def
    have hC_nn : 0 ≤ C := norm_nonneg _
    refine ⟨C, hC_nn, ?_⟩
    intro y
    by_cases hyK : y ∈ Kη
    · have h := hy₀_max hyK
      have h_eq : |cutoffHessianPhi (I := I) (M := M) g α φ i j y| =
          ‖cutoffHessianPhi (I := I) (M := M) g α φ i j y‖ := rfl
      rw [h_eq]; exact h
    · rw [h_zero_off y hyK, abs_zero]; exact hC_nn
  · refine ⟨0, le_refl 0, ?_⟩
    intro y
    have hy_notK : y ∉ Kη := fun hyK => hKη_ne ⟨y, hyK⟩
    rw [h_zero_off y hy_notK, abs_zero]

omit [NeZero (Module.finrank ℝ E)] in
private lemma cutoffHessianPhi_aestronglyMeasurable
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (i j : Fin (Module.finrank ℝ E))
    (μ : Measure EuclN) :
    AEStronglyMeasurable (cutoffHessianPhi (I := I) (M := M) g α φ i j) μ :=
  (cutoffHessianPhi_continuous (I := I) (M := M) g α φ i j).aestronglyMeasurable

private lemma hessPairingChartLocal_ae_eq_cutoff
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    hessPairingChartLocal (I := I) (M := M) g α φ (u_h := u_h) =ᵐ[
        (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      (fun y : EuclN => ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              cutoffInvGram (I := I) (M := M) g α i k y *
                cutoffInvGram (I := I) (M := M) g α j l y *
                cutoffHessianPhi (I := I) (M := M) g α φ i j y *
                laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set K : Set EuclN := chartImagePOUTsupport (I := I) (M := M) α with hK_def
  set V : Set EuclN := Ω \ K with hV_def
  have hΩ_meas : MeasurableSet Ω :=
    (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  have hK_compact : IsCompact K :=
    chartImagePOUTsupport_isCompact (I := I) (M := M) α
  have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
  have hV_meas : MeasurableSet V := hΩ_meas.diff hK_meas
  have h_pt_K : ∀ y ∈ K, ∀ i j k l : Fin (Module.finrank ℝ E),
      invGramOnEuclid (I := I) g α i k y *
          invGramOnEuclid (I := I) g α j l y *
          chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y *
          laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y =
        cutoffInvGram (I := I) (M := M) g α i k y *
          cutoffInvGram (I := I) (M := M) g α j l y *
          cutoffHessianPhi (I := I) (M := M) g α φ i j y *
          laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y := by
    intro y hy i j k l
    have hη_one : chartCutoffα (I := I) (M := M) α y = 1 :=
      chartCutoffα_eq_one_on_K (I := I) (M := M) α y hy
    unfold cutoffInvGram cutoffHessianPhi
    rw [hη_one]; ring
  have hae_zero_all : ∀ᵐ y ∂(volume : Measure EuclN),
      ∀ (k l : Fin (Module.finrank ℝ E)), y ∈ V →
        laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y = 0 := by
    have h_pair_ae : ∀ (p : Fin (Module.finrank ℝ E) ×
        Fin (Module.finrank ℝ E)),
        ∀ᵐ y ∂(volume : Measure EuclN), y ∈ V →
          laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) p.1 p.2 y = 0 := by
      intro p
      have h := laplacianDomainHessianChart_ae_zero_off_support
        (I := I) (M := M) g α hu_h p.1 p.2
      have := (ae_restrict_iff' hV_meas).mp h
      filter_upwards [this] with y hy hyV
      exact hy hyV
    have h_all : ∀ᵐ y ∂(volume : Measure EuclN),
        ∀ (p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)),
          y ∈ V →
            laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) p.1 p.2 y = 0 :=
      ae_all_iff.mpr h_pair_ae
    filter_upwards [h_all] with y hy k l hyV
    exact hy ⟨k, l⟩ hyV
  refine (ae_restrict_iff' hΩ_meas).mpr ?_
  filter_upwards [hae_zero_all] with y hy_zeros hyΩ
  by_cases hyK : y ∈ K
  · rw [hessPairingChartLocal_def]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro k _
    refine Finset.sum_congr rfl ?_
    intro l _
    exact h_pt_K y hyK i j k l
  · have hyV : y ∈ V := ⟨hyΩ, hyK⟩
    rw [hessPairingChartLocal_def]
    have h_LHS_zero : (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              invGramOnEuclid (I := I) g α i k y *
                invGramOnEuclid (I := I) g α j l y *
                chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y *
                laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i _
      refine Finset.sum_eq_zero ?_
      intro j _
      refine Finset.sum_eq_zero ?_
      intro k _
      refine Finset.sum_eq_zero ?_
      intro l _
      have hH_zero : laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y = 0 :=
        hy_zeros k l hyV
      rw [hH_zero, mul_zero]
    have h_RHS_zero : (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              cutoffInvGram (I := I) (M := M) g α i k y *
                cutoffInvGram (I := I) (M := M) g α j l y *
                cutoffHessianPhi (I := I) (M := M) g α φ i j y *
                laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i _
      refine Finset.sum_eq_zero ?_
      intro j _
      refine Finset.sum_eq_zero ?_
      intro k _
      refine Finset.sum_eq_zero ?_
      intro l _
      have hH_zero : laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y = 0 :=
        hy_zeros k l hyV
      rw [hH_zero, mul_zero]
    rw [h_LHS_zero, h_RHS_zero]

private lemma cutoffSummand_memLp_two
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    (i j k l : Fin (Module.finrank ℝ E)) :
    MemLp (fun y : EuclN =>
        cutoffInvGram (I := I) (M := M) g α i k y *
          cutoffInvGram (I := I) (M := M) g α j l y *
          cutoffHessianPhi (I := I) (M := M) g α φ i j y *
          laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  obtain ⟨C_ik, hC_ik_nn, hC_ik_bd⟩ :=
    cutoffInvGram_bounded (I := I) (M := M) g α i k
  obtain ⟨C_jl, hC_jl_nn, hC_jl_bd⟩ :=
    cutoffInvGram_bounded (I := I) (M := M) g α j l
  obtain ⟨C_φ, hC_φ_nn, hC_φ_bd⟩ :=
    cutoffHessianPhi_bounded (I := I) (M := M) g α φ i j
  set Ctot := C_ik * C_jl * C_φ with hCtot_def
  have hCtot_nn : 0 ≤ Ctot := by
    rw [hCtot_def]
    exact mul_nonneg (mul_nonneg hC_ik_nn hC_jl_nn) hC_φ_nn
  have h_H_lp : MemLp (laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    laplacianDomainHessianChart_memLp_two (I := I) (M := M) g α hu_h k l
  set bdd_fn : EuclN → ℝ := fun y =>
    Ctot * |laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y|
    with hbdd_def
  have h_abs_H : MemLp (fun y => |laplacianDomainHessianChart
      (I := I) (M := M) g α (u_h := u_h) k l y|) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := h_H_lp.abs
  have hbdd_memLp : MemLp bdd_fn 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := h_abs_H.const_mul Ctot
  refine MemLp.mono hbdd_memLp ?_ ?_
  · have h_aesm_ik : AEStronglyMeasurable
        (cutoffInvGram (I := I) (M := M) g α i k)
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) :=
      cutoffInvGram_aestronglyMeasurable (I := I) (M := M) g α i k _
    have h_aesm_jl : AEStronglyMeasurable
        (cutoffInvGram (I := I) (M := M) g α j l)
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) :=
      cutoffInvGram_aestronglyMeasurable (I := I) (M := M) g α j l _
    have h_aesm_φ : AEStronglyMeasurable
        (cutoffHessianPhi (I := I) (M := M) g α φ i j)
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) :=
      cutoffHessianPhi_aestronglyMeasurable (I := I) (M := M) g α φ i j _
    have h_aesm_H : AEStronglyMeasurable
        (laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l)
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) :=
      h_H_lp.aestronglyMeasurable
    exact ((h_aesm_ik.mul h_aesm_jl).mul h_aesm_φ).mul h_aesm_H
  · refine Filter.Eventually.of_forall ?_
    intro y
    simp only [Real.norm_eq_abs, hbdd_def]
    set H := laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y with hH_def
    set Gik := cutoffInvGram (I := I) (M := M) g α i k y with hGik_def
    set Gjl := cutoffInvGram (I := I) (M := M) g α j l y with hGjl_def
    set Hφ := cutoffHessianPhi (I := I) (M := M) g α φ i j y with hHφ_def
    have h_abs_prod : |Gik * Gjl * Hφ * H| = |Gik| * |Gjl| * |Hφ| * |H| := by
      rw [abs_mul, abs_mul, abs_mul]
    rw [h_abs_prod]
    have h_bd_ik := hC_ik_bd y
    have h_bd_jl := hC_jl_bd y
    have h_bd_φ := hC_φ_bd y
    have h_H_nn : (0 : ℝ) ≤ |H| := abs_nonneg _
    have h_step1 : |Gik| * |Gjl| ≤ C_ik * C_jl := by
      calc |Gik| * |Gjl|
          ≤ C_ik * |Gjl| := mul_le_mul_of_nonneg_right h_bd_ik (abs_nonneg _)
        _ ≤ C_ik * C_jl := mul_le_mul_of_nonneg_left h_bd_jl hC_ik_nn
    have h_step2 : |Gik| * |Gjl| * |Hφ| ≤ C_ik * C_jl * C_φ :=
      calc |Gik| * |Gjl| * |Hφ|
          ≤ (C_ik * C_jl) * |Hφ| := mul_le_mul_of_nonneg_right h_step1 (abs_nonneg _)
        _ ≤ (C_ik * C_jl) * C_φ := mul_le_mul_of_nonneg_left h_bd_φ
              (mul_nonneg hC_ik_nn hC_jl_nn)
    have h_step3 : |Gik| * |Gjl| * |Hφ| * |H| ≤ Ctot * |H| := by
      rw [hCtot_def]
      exact mul_le_mul_of_nonneg_right h_step2 h_H_nn
    have h_rhs_nn : (0 : ℝ) ≤ Ctot * |H| := mul_nonneg hCtot_nn h_H_nn
    have h_abs_rhs : abs (Ctot * |H|) = Ctot * |H| := abs_of_nonneg h_rhs_nn
    rw [h_abs_rhs]
    exact h_step3

theorem hessPairingChartLocal_memLp_two
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    MemLp (hessPairingChartLocal (I := I) (M := M) g α φ (u_h := u_h)) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_ae := hessPairingChartLocal_ae_eq_cutoff
    (I := I) (M := M) g α φ hu_h
  have h_cutoff_memLp : MemLp (fun y : EuclN =>
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                cutoffInvGram (I := I) (M := M) g α i k y *
                  cutoffInvGram (I := I) (M := M) g α j l y *
                  cutoffHessianPhi (I := I) (M := M) g α φ i j y *
                  laplacianDomainHessianChart (I := I) (M := M) g α (u_h := u_h) k l y) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
    refine memLp_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
      (fun i _ => ?_)
    refine memLp_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
      (fun j _ => ?_)
    refine memLp_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
      (fun k _ => ?_)
    refine memLp_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
      (fun l _ => ?_)
    exact cutoffSummand_memLp_two (I := I) (M := M) g α φ hu_h i j k l
  exact MemLp.ae_eq h_ae.symm h_cutoff_memLp

noncomputable def hessPairingChartLocalLp
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    Lp ℝ 2 ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
  (hessPairingChartLocal_memLp_two (I := I) (M := M) g α φ hu_h).toLp _

@[simp] lemma hessPairingChartLocalLp_coeFn
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    (hessPairingChartLocalLp (I := I) (M := M) g α φ hu_h :
        Lp ℝ 2 ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α))) =ᵐ[
        (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      hessPairingChartLocal (I := I) (M := M) g α φ (u_h := u_h) :=
  MemLp.coeFn_toLp _

private noncomputable def hessPairingChartLocalMExt
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (x : M) : ℝ :=
  hessPairingChartLocal (I := I) (M := M) g α φ (u_h := u_h)
    ((toEuclidean (E := E)) (extChartAt I α x))

omit [NeZero (Module.finrank ℝ E)] in
lemma hessPairingChartLocalMExt_def
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (x : M) :
    hessPairingChartLocalMExt (I := I) (M := M) g φ α (u_h := u_h) x =
      hessPairingChartLocal (I := I) (M := M) g α φ (u_h := u_h)
        ((toEuclidean (E := E)) (extChartAt I α x)) := rfl

noncomputable def hessPairingMChartContribution
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (x : M) : ℝ :=
  (chartAtlasPOU I M α : M → ℝ) x *
    hessPairingChartLocalMExt (I := I) (M := M) g φ α (u_h := u_h) x

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma hessPairingMChartContribution_def
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (x : M) :
    hessPairingMChartContribution (I := I) (M := M) g φ α (u_h := u_h) x =
      (chartAtlasPOU I M α : M → ℝ) x *
        hessPairingChartLocalMExt (I := I) (M := M) g φ α (u_h := u_h) x := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma hessPairingMChartContribution_zero_off_tsupport
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    {x : M} (hx : x ∉ tsupport ((chartAtlasPOU I M α : M → ℝ))) :
    hessPairingMChartContribution (I := I) (M := M) g φ α (u_h := u_h) x = 0 := by
  unfold hessPairingMChartContribution
  have hρ_zero : (chartAtlasPOU I M α : M → ℝ) x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  rw [hρ_zero, zero_mul]

noncomputable def hessPairingMOnLapDom
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (x : M) : ℝ :=
  ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
    hessPairingMChartContribution (I := I) (M := M) g φ α (u_h := u_h) x

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma hessPairingMOnLapDom_def
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (x : M) :
    hessPairingMOnLapDom (I := I) (M := M) g φ (u_h := u_h) x =
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        hessPairingMChartContribution (I := I) (M := M) g φ α (u_h := u_h) x := rfl

private noncomputable def hessPairingChartLocalRep
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) : EuclN → ℝ :=
  (hessPairingChartLocalLp (I := I) (M := M) g α φ hu_h :
    Lp ℝ 2 ((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α)))

private lemma hessPairingChartLocalRep_stronglyMeasurable
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    StronglyMeasurable
      (hessPairingChartLocalRep (I := I) (M := M) g α φ hu_h) :=
  Lp.stronglyMeasurable _

private lemma hessPairingChartLocalRep_measurable
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    Measurable (hessPairingChartLocalRep (I := I) (M := M) g α φ hu_h) :=
  (hessPairingChartLocalRep_stronglyMeasurable (I := I) (M := M) g α φ hu_h).measurable

private lemma hessPairingChartLocalRep_ae_eq
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    hessPairingChartLocalRep (I := I) (M := M) g α φ hu_h =ᵐ[
        (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      hessPairingChartLocal (I := I) (M := M) g α φ (u_h := u_h) :=
  hessPairingChartLocalLp_coeFn (I := I) (M := M) g α φ hu_h

private lemma hessPairingChartLocalRep_memLp_two
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    MemLp (hessPairingChartLocalRep (I := I) (M := M) g α φ hu_h) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
  Lp.memLp _

private noncomputable def chartContribSurrogate
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) (x : M) : ℝ :=
  (chartAtlasPOU I M α : M → ℝ) x *
    DifferentialGeometry.Analysis.Sobolev.Chart.pullbackToManifold (I := I) α
      (hessPairingChartLocalRep (I := I) (M := M) g α φ hu_h) x

private lemma chartContribSurrogate_def
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) (x : M) :
    chartContribSurrogate (I := I) (M := M) g φ α hu_h x =
      (chartAtlasPOU I M α : M → ℝ) x *
        DifferentialGeometry.Analysis.Sobolev.Chart.pullbackToManifold (I := I) α
          (hessPairingChartLocalRep (I := I) (M := M) g α φ hu_h) x := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma chartAtlasPOU_continuous (α : M) :
    Continuous fun x : M => (chartAtlasPOU I M α : M → ℝ) x :=
  (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff.continuous

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma chartAtlasPOU_measurable (α : M) :
    Measurable fun x : M => (chartAtlasPOU I M α : M → ℝ) x :=
  (chartAtlasPOU_continuous (I := I) (M := M) α).measurable

private lemma chartContribSurrogate_measurable
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    Measurable (chartContribSurrogate (I := I) (M := M) g φ α hu_h) := by
  classical
  refine Measurable.mul ?_ ?_
  · exact chartAtlasPOU_measurable (I := I) (M := M) α
  · exact DifferentialGeometry.Analysis.Sobolev.Chart.pullbackToManifold_measurable
      (I := I) α (hessPairingChartLocalRep_measurable (I := I) (M := M) g α φ hu_h)

private lemma chartContribSurrogate_zero_off_source
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    {x : M} (hx : x ∉ (chartAt H α).source) :
    chartContribSurrogate (I := I) (M := M) g φ α hu_h x = 0 := by
  classical
  unfold chartContribSurrogate
  rw [DifferentialGeometry.Analysis.Sobolev.Chart.pullbackToManifold_apply_of_notMem
    (I := I) α _ hx]
  ring

private lemma chartContribSurrogate_tsupport_subset
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    tsupport (chartContribSurrogate (I := I) (M := M) g φ α hu_h) ⊆
      (chartAt H α).source := by
  classical
  have h_support_sub : Function.support
      (chartContribSurrogate (I := I) (M := M) g φ α hu_h) ⊆
        (chartAt H α).source := by
    intro x hx
    by_contra h_notin
    apply hx
    exact chartContribSurrogate_zero_off_source
      (I := I) (M := M) g φ α hu_h h_notin
  have h_support_in_pou : Function.support
      (chartContribSurrogate (I := I) (M := M) g φ α hu_h) ⊆
        Function.support fun x : M => (chartAtlasPOU I M α : M → ℝ) x := by
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    intro hρ_zero
    apply hx
    unfold chartContribSurrogate
    rw [hρ_zero]; ring
  have h_tsupp_in_pou : tsupport
      (chartContribSurrogate (I := I) (M := M) g φ α hu_h) ⊆
        tsupport fun x : M => (chartAtlasPOU I M α : M → ℝ) x :=
    closure_mono h_support_in_pou
  exact h_tsupp_in_pou.trans
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α)

private lemma chartContribSurrogate_eq_on_source
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    {x : M} (hx : x ∈ (chartAt H α).source) :
    chartContribSurrogate (I := I) (M := M) g φ α hu_h x =
      (chartAtlasPOU I M α : M → ℝ) x *
        hessPairingChartLocalRep (I := I) (M := M) g α φ hu_h
          ((toEuclidean (E := E)) ((extChartAt I α) x)) := by
  classical
  unfold chartContribSurrogate
  rw [DifferentialGeometry.Analysis.Sobolev.Chart.pullbackToManifold_apply_of_mem
    (I := I) α _ hx]

omit [NeZero (Module.finrank ℝ E)] in
theorem hessPairingMChartContribution_eq_on_source
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    {x : M} :
    hessPairingMChartContribution (I := I) (M := M) g φ α (u_h := u_h) x =
      (chartAtlasPOU I M α : M → ℝ) x *
        hessPairingChartLocal (I := I) (M := M) g α φ (u_h := u_h)
          ((toEuclidean (E := E)) ((extChartAt I α) x)) := by
  unfold hessPairingMChartContribution hessPairingChartLocalMExt
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem hessPairingMChartContribution_zero_off_source
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    {x : M} (hx : x ∉ (chartAt H α).source) :
    hessPairingMChartContribution (I := I) (M := M) g φ α (u_h := u_h) x = 0 := by
  classical
  unfold hessPairingMChartContribution
  have hsub :
      tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆
        (chartAt H α).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α
  have hx_notsupp : x ∉ tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) := fun h =>
    hx (hsub h)
  have hρ_zero : (chartAtlasPOU I M α : M → ℝ) x = 0 :=
    image_eq_zero_of_notMem_tsupport hx_notsupp
  rw [hρ_zero]
  ring

private lemma hessPairingChartLocalRep_exists_null_superset
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    ∃ N : Set EuclN, MeasurableSet N ∧
      (volume : Measure EuclN) (N ∩ chartTargetEuclid (I := I) (M := M) α) = 0 ∧
      ∀ y ∈ chartTargetEuclid (I := I) (M := M) α, y ∉ N →
        hessPairingChartLocalRep (I := I) (M := M) g α φ hu_h y =
        hessPairingChartLocal (I := I) (M := M) g α φ (u_h := u_h) y := by
  classical
  have h_ae := hessPairingChartLocalRep_ae_eq (I := I) (M := M) g α φ hu_h
  set badSet : Set EuclN := { y : EuclN |
      hessPairingChartLocalRep (I := I) (M := M) g α φ hu_h y ≠
      hessPairingChartLocal (I := I) (M := M) g α φ (u_h := u_h) y } with hbadSet_def
  have h_bad_null : ((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α)) badSet = 0 := h_ae
  obtain ⟨N, h_bad_sub_N, hN_meas, hN_null⟩ :=
    exists_measurable_superset_of_null h_bad_null
  refine ⟨N, hN_meas, ?_, ?_⟩
  · rw [MeasureTheory.Measure.restrict_apply hN_meas] at hN_null
    exact hN_null
  · intro y hy_in_target hy_notN
    have hy_not_bad : y ∉ badSet := fun hyb => hy_notN (h_bad_sub_N hyb)
    by_contra h_ne
    exact hy_not_bad h_ne

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem riemannianVolumeMeasure_pullback_null
    (g : SmoothRiemannianMetric I M) (α : M)
    {N : Set EuclN} (hN_meas : MeasurableSet N)
    (hN_null : (volume : Measure EuclN)
      (N ∩ chartTargetEuclid (I := I) (M := M) α) = 0) :
    (riemannianVolumeMeasure (I := I) (M := M) g)
      ((chartAt H α).source ∩
        { x : M | (toEuclidean (E := E)) ((extChartAt I α) x) ∈ N }) = 0 := by
  classical
  set NM : Set M := (chartAt H α).source ∩
    { x : M | (toEuclidean (E := E)) ((extChartAt I α) x) ∈ N } with hNM_def
  have h_source_meas : MeasurableSet ((chartAt H α).source) :=
    ((chartAt H α).open_source).measurableSet
  have h_extChartExt_meas : Measurable
      (DifferentialGeometry.Analysis.Sobolev.Chart.extChartAtExt (I := I) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.extChartAtExt_measurable
      (I := I) α
  have h_toE_meas : Measurable (toEuclidean (E := E)) :=
    (toEuclidean (E := E)).continuous.measurable
  have h_comp_meas : Measurable
      (fun x : M => (toEuclidean (E := E))
        (DifferentialGeometry.Analysis.Sobolev.Chart.extChartAtExt (I := I) α x)) :=
    h_toE_meas.comp h_extChartExt_meas
  have h_preim_meas : MeasurableSet
      { x : M | (toEuclidean (E := E))
        (DifferentialGeometry.Analysis.Sobolev.Chart.extChartAtExt (I := I) α x) ∈ N } :=
    h_comp_meas hN_meas
  have hNM_eq : NM = (chartAt H α).source ∩
      { x : M | (toEuclidean (E := E))
        (DifferentialGeometry.Analysis.Sobolev.Chart.extChartAtExt (I := I) α x) ∈ N } := by
    apply Set.eq_of_subset_of_subset
    · intro x ⟨hx_source, hx_N⟩
      refine ⟨hx_source, ?_⟩
      simp only [Set.mem_ofPred_eq]
      rw [DifferentialGeometry.Analysis.Sobolev.Chart.extChartAtExt_apply_of_mem
        (I := I) α hx_source]
      exact hx_N
    · intro x ⟨hx_source, hx_N⟩
      refine ⟨hx_source, ?_⟩
      simp only [Set.mem_ofPred_eq]
      simp only [Set.mem_ofPred_eq] at hx_N
      rw [DifferentialGeometry.Analysis.Sobolev.Chart.extChartAtExt_apply_of_mem
        (I := I) α hx_source] at hx_N
      exact hx_N
  have hNM_meas : MeasurableSet NM := by
    rw [hNM_eq]; exact h_source_meas.inter h_preim_meas
  have h_meas_as_lint : (riemannianVolumeMeasure (I := I) (M := M) g) NM =
      ∫⁻ a, NM.indicator (fun _ : M => (1 : ℝ≥0∞)) a
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [MeasureTheory.lintegral_indicator_const hNM_meas (1 : ℝ≥0∞)]
    rw [one_mul]
  rw [h_meas_as_lint]
  have hF_support : ∀ x : M, x ∉ (chartAt H α).source →
      NM.indicator (fun _ => (1 : ℝ≥0∞)) x = 0 := by
    intro x hx
    have hx_notNM : x ∉ NM := fun hxNM => hx hxNM.1
    exact Set.indicator_of_notMem hx_notNM _
  have hF_meas : Measurable (NM.indicator (fun _ => (1 : ℝ≥0∞))) :=
    Measurable.indicator measurable_const hNM_meas
  have h_bridge :=
    riemannianMeasure_lintegral_eq_chartLocalMeasure_of_supportIn
      (I := I) (M := M) g α hF_meas hF_support
  change ∫⁻ x, NM.indicator (fun _ : M => (1 : ℝ≥0∞)) x
      ∂(DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)) = 0
  rw [h_bridge]
  have h_via :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartLocalMeasure_lintegral_eq_chartTargetEuclid
      (I := I) (M := M) g α hF_meas
  rw [h_via]
  have h_setLInt_eq :
      ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
              (DifferentialGeometry.Integral.Measure.chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            NM.indicator (fun _ : M => (1 : ℝ≥0∞))
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          ∂(volume : Measure EuclN) =
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
              (DifferentialGeometry.Integral.Measure.chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            N.indicator (fun _ : EuclN => (1 : ℝ≥0∞)) y
          ∂(volume : Measure EuclN) := by
    refine MeasureTheory.setLIntegral_congr_fun
      (chartTargetEuclid_measurableSet (I := I) (M := M) α) ?_
    intro y hy_target
    have hy_target' : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      rcases hy_target with ⟨w, hw_target, hwy⟩
      have h_eq : (toEuclidean (E := E)).symm y = w := by
        rw [← hwy]; exact (toEuclidean (E := E)).symm_apply_apply w
      rw [h_eq]; exact hw_target
    have hx_in_source :
        (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈ (chartAt H α).source := by
      have : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈ (extChartAt I α).source :=
        (extChartAt I α).map_target hy_target'
      rwa [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
        (I := I) (M := M)] at this
    have h_toE_extChart_x :
        (toEuclidean (E := E)) ((extChartAt I α)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) = y := by
      have h_extChart_inv : (extChartAt I α)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
            (toEuclidean (E := E)).symm y :=
        (extChartAt I α).right_inv hy_target'
      rw [h_extChart_inv]
      exact (toEuclidean (E := E)).apply_symm_apply y
    have h_indic_eq : NM.indicator (fun _ : M => (1 : ℝ≥0∞))
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
          N.indicator (fun _ : EuclN => (1 : ℝ≥0∞)) y := by
      by_cases hxNM : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈ NM
      · rw [Set.indicator_of_mem hxNM]
        have hxN : (toEuclidean (E := E)) ((extChartAt I α)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ∈ N := hxNM.2
        rw [h_toE_extChart_x] at hxN
        rw [Set.indicator_of_mem hxN]
      · rw [Set.indicator_of_notMem hxNM]
        have h_not_in_preim : (toEuclidean (E := E)) ((extChartAt I α)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ∉ N := by
          intro h
          exact hxNM ⟨hx_in_source, h⟩
        rw [h_toE_extChart_x] at h_not_in_preim
        rw [Set.indicator_of_notMem h_not_in_preim]
    change ENNReal.ofReal _ * NM.indicator _ _ =
      ENNReal.ofReal _ * N.indicator _ _
    rw [h_indic_eq]
  rw [h_setLInt_eq]
  have h_factor_indicator : ∀ y : EuclN,
      ENNReal.ofReal
              (DifferentialGeometry.Integral.Measure.chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            N.indicator (fun _ : EuclN => (1 : ℝ≥0∞)) y =
      N.indicator
        (fun y : EuclN => ENNReal.ofReal
              (DifferentialGeometry.Integral.Measure.chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))) y := by
    intro y
    by_cases hyN : y ∈ N
    · rw [Set.indicator_of_mem hyN, Set.indicator_of_mem hyN, mul_one]
    · rw [Set.indicator_of_notMem hyN, Set.indicator_of_notMem hyN, mul_zero]
  rw [show (∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
      ENNReal.ofReal
              (DifferentialGeometry.Integral.Measure.chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            N.indicator (fun _ : EuclN => (1 : ℝ≥0∞)) y
          ∂(volume : Measure EuclN)) =
    ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
      N.indicator (fun y : EuclN => ENNReal.ofReal
              (DifferentialGeometry.Integral.Measure.chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))) y
          ∂(volume : Measure EuclN) from by
    refine MeasureTheory.lintegral_congr ?_
    intro y
    exact h_factor_indicator y]
  rw [show ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
      N.indicator (fun y : EuclN => ENNReal.ofReal
              (DifferentialGeometry.Integral.Measure.chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))) y
          ∂(volume : Measure EuclN) =
      ∫⁻ y in N ∩ chartTargetEuclid (I := I) (M := M) α,
        ENNReal.ofReal
            (DifferentialGeometry.Integral.Measure.chartDensity g α
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        ∂(volume : Measure EuclN) from
    MeasureTheory.setLIntegral_indicator hN_meas _]
  rw [MeasureTheory.setLIntegral_measure_zero
    (N ∩ chartTargetEuclid (I := I) (M := M) α) _ hN_null, mul_zero]

private lemma chartContribSurrogate_ae_eq
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    chartContribSurrogate (I := I) (M := M) g φ α hu_h =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      hessPairingMChartContribution (I := I) (M := M) g φ α (u_h := u_h) := by
  classical
  obtain ⟨N, hN_meas, hN_null, hN_agree⟩ :=
    hessPairingChartLocalRep_exists_null_superset
      (I := I) (M := M) g α φ hu_h
  have hpre_null := riemannianVolumeMeasure_pullback_null
    (I := I) (M := M) g α hN_meas hN_null
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null ?_ hpre_null
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  by_cases hx_source : x ∈ (chartAt H α).source
  · refine ⟨hx_source, ?_⟩
    simp only [Set.mem_ofPred_eq]
    have h_y_in_target : (toEuclidean (E := E)) ((extChartAt I α) x) ∈
        chartTargetEuclid (I := I) (M := M) α := by
      refine ⟨(extChartAt I α) x, ?_, rfl⟩
      have : x ∈ (extChartAt I α).source := by
        rwa [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
          (I := I) (M := M)]
      exact (extChartAt I α).map_source this
    by_contra h_not_in_N
    have h_agree_at_y :=
      hN_agree _ h_y_in_target h_not_in_N
    apply hx
    rw [chartContribSurrogate_eq_on_source (I := I) (M := M) g φ α hu_h hx_source,
        hessPairingMChartContribution_eq_on_source (I := I) (M := M) g φ α
          (u_h := u_h),
        h_agree_at_y]
  · exfalso
    apply hx
    rw [chartContribSurrogate_zero_off_source (I := I) (M := M) g φ α hu_h hx_source,
        hessPairingMChartContribution_zero_off_source (I := I) (M := M) g φ α
          (u_h := u_h) hx_source]

private lemma chartPushedRaw_chartContribSurrogate_le_rep
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) (y : EuclN) :
    ‖DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
        (chartContribSurrogate (I := I) (M := M) g φ α hu_h) y‖ₑ ≤
      ‖hessPairingChartLocalRep (I := I) (M := M) g α φ hu_h y‖ₑ := by
  classical
  by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
  · rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_mem
      (I := I) (M := M) α _ hy]
    have hy_target' : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      rcases hy with ⟨w, hw_target, hwy⟩
      have h_eq : (toEuclidean (E := E)).symm y = w := by
        rw [← hwy]; exact (toEuclidean (E := E)).symm_apply_apply w
      rw [h_eq]; exact hw_target
    have hx_source :
        (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈ (chartAt H α).source := by
      have : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈ (extChartAt I α).source :=
        (extChartAt I α).map_target hy_target'
      rwa [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
        (I := I) (M := M)] at this
    rw [chartContribSurrogate_eq_on_source (I := I) (M := M) g φ α hu_h hx_source]
    have h_toE_extChart_x :
        (toEuclidean (E := E)) ((extChartAt I α)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) = y := by
      have h_extChart_inv : (extChartAt I α)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
            (toEuclidean (E := E)).symm y :=
        (extChartAt I α).right_inv hy_target'
      rw [h_extChart_inv]
      exact (toEuclidean (E := E)).apply_symm_apply y
    rw [h_toE_extChart_x]
    have h_nn : (0 : ℝ) ≤ (chartAtlasPOU I M α : M → ℝ)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) :=
      (chartAtlasPOU I M).nonneg α _
    have h_le : (chartAtlasPOU I M α : M → ℝ)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) ≤ 1 :=
      (chartAtlasPOU I M).le_one α _
    rw [enorm_mul]
    have h_abs_le_one : ‖(chartAtlasPOU I M α : M → ℝ)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg h_nn]
      have : ENNReal.ofReal ((chartAtlasPOU I M α : M → ℝ)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ≤
            ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal h_le
      rw [show ((1 : ℝ≥0∞)) = ENNReal.ofReal 1 by simp]
      exact this
    calc ‖(chartAtlasPOU I M α : M → ℝ)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))‖ₑ *
            ‖hessPairingChartLocalRep (I := I) (M := M) g α φ hu_h y‖ₑ
        ≤ 1 * ‖hessPairingChartLocalRep (I := I) (M := M) g α φ hu_h y‖ₑ := by
          gcongr
      _ = ‖hessPairingChartLocalRep (I := I) (M := M) g α φ hu_h y‖ₑ := one_mul _
  · rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_notMem
      (I := I) (M := M) α _ hy]
    simp

private lemma chartContribSurrogate_memLp_two
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    MemLp (chartContribSurrogate (I := I) (M := M) g φ α hu_h) 2
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  have h_c_meas : Measurable (chartContribSurrogate (I := I) (M := M) g φ α hu_h) :=
    chartContribSurrogate_measurable (I := I) (M := M) g φ α hu_h
  have h_c_tsupp : tsupport (chartContribSurrogate (I := I) (M := M) g φ α hu_h) ⊆
      (chartAt H α).source :=
    chartContribSurrogate_tsupport_subset (I := I) (M := M) g φ α hu_h
  obtain ⟨C_α, hC_α_pos, hC_α_bnd⟩ :=
    eLpNorm_riemannianMeasure_le_const_mul_eLpNorm_chartPushedRaw
      (I := I) (M := M) g α (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) h_c_meas h_c_tsupp
  have h_chart_le : eLpNorm
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
        (chartContribSurrogate (I := I) (M := M) g φ α hu_h)) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) ≤
      eLpNorm (hessPairingChartLocalRep (I := I) (M := M) g α φ hu_h) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    eLpNorm_mono_enorm
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_measurable
        (I := I) (M := M) α h_c_meas).aestronglyMeasurable
      (chartPushedRaw_chartContribSurrogate_le_rep
        (I := I) (M := M) g φ α hu_h)
  have h_rep_memLp := hessPairingChartLocalRep_memLp_two
    (I := I) (M := M) g α φ hu_h
  have h_rep_eLp_lt_top := h_rep_memLp.eLpNorm_lt_top
  calc eLpNorm (chartContribSurrogate (I := I) (M := M) g φ α hu_h) 2
        (riemannianVolumeMeasure (I := I) (M := M) g)
      ≤ ENNReal.ofReal C_α *
          eLpNorm (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
            (chartContribSurrogate (I := I) (M := M) g φ α hu_h)) 2
            ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α)) := hC_α_bnd
    _ ≤ ENNReal.ofReal C_α *
          eLpNorm (hessPairingChartLocalRep (I := I) (M := M) g α φ hu_h) 2
            ((volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α)) := by gcongr
    _ < ⊤ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_rep_eLp_lt_top

theorem hessPairingMChartContribution_memLp_two
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    MemLp (hessPairingMChartContribution (I := I) (M := M) g φ α (u_h := u_h)) 2
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  have h_surr_memLp := chartContribSurrogate_memLp_two
    (I := I) (M := M) g φ α hu_h
  have h_ae_eq := chartContribSurrogate_ae_eq (I := I) (M := M) g φ α hu_h
  exact MemLp.ae_eq h_ae_eq h_surr_memLp

theorem hessPairingMOnLapDom_memLp_two
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    MemLp (hessPairingMOnLapDom (I := I) (M := M) g φ (u_h := u_h)) 2
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  unfold hessPairingMOnLapDom
  refine memLp_finsetSum _ ?_
  intro α _
  exact hessPairingMChartContribution_memLp_two
    (I := I) (M := M) g φ α hu_h

noncomputable def hessPairingLpOnLapDom
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (hessPairingMOnLapDom_memLp_two (I := I) (M := M) g φ hu_h).toLp _

lemma hessPairingLpOnLapDom_coeFn
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    (hessPairingLpOnLapDom (I := I) (M := M) g φ hu_h :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      hessPairingMOnLapDom (I := I) (M := M) g φ (u_h := u_h) :=
  MemLp.coeFn_toLp _

end HessianPairingLapDom
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/Pairing/LaplacianDomain.lean ======
