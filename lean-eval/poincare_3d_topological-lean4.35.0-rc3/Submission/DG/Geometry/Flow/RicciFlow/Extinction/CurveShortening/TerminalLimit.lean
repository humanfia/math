-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Family/DerivativeBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/TerminalLimit.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.CompactDerivative
import Submission.DG.Geometry.Metric.Family.UniformEquivalence
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Basic
import Submission.DG.Analysis.Calculus.LipschitzFamily
import Submission.DG.Topology.UniformConvergence
import Submission.DG.Topology.LoopSpace.PeriodicDescent

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/Family/DerivativeBounds.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_metric_mfderiv_bound_on_compact_time
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} (hK : IsCompact K)
    (hg : Curvature.tensor0SFamilyContinuousOnSet
      (I := I) (M := M) 2 K
      (fun t x => DifferentialGeometry.Tensor0SBundle.metricTensorField (I := I) (g t) x))
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 1 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      ‖(mfderiv I 𝓘(ℝ, F) f x v : F)‖ ≤ C * Real.sqrt ((g t).inner x v v) := by
  obtain ⟨A, hA, hmet⟩ :=
    Curvature.exists_metric_equivalence_bound_on_compact_time g hK hg (g 0)
  obtain ⟨B, hB⟩ := exists_metric_mfderiv_bound (g 0) hf
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hApos : 0 < A := zero_lt_one.trans_le hA
  refine ⟨(B : ℝ) * Real.sqrt A, mul_nonneg B.coe_nonneg (Real.sqrt_nonneg _), ?_⟩
  intro t ht x v
  have hlow := (hmet t ht x v).1
  have hlow' : (g 0).inner x v v ≤ A * (g t).inner x v v := by
    have hh := mul_le_mul_of_nonneg_left hlow hA0
    simpa only [← mul_assoc, mul_inv_cancel₀ hApos.ne', one_mul] using hh
  have hroot : Real.sqrt ((g 0).inner x v v) ≤
      Real.sqrt A * Real.sqrt ((g t).inner x v v) := by
    calc
      _ ≤ Real.sqrt (A * (g t).inner x v v) := Real.sqrt_le_sqrt hlow'
      _ = _ := Real.sqrt_mul hA0 _
  exact (hB x v).trans ((mul_le_mul_of_nonneg_left hroot B.coe_nonneg).trans_eq
    (mul_assoc _ _ _).symm)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Family/DerivativeBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/TerminalLimit.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_norm_mfderiv_curvatureVector_bound
    (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    {J K : Set ℝ} (hK : IsCompact K) (hJK : J ⊆ K)
    (hg : DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet
      (I := I) (M := M) 2 K
      (fun t x => DifferentialGeometry.Tensor0SBundle.metricTensorField (I := I) (g t) x))
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 1 f) {B : ℝ}
    (hcurv : ∀ x t, t ∈ J → c.curvature g x t ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, t ∈ J →
      ‖(mfderiv I 𝓘(ℝ, F) f (c.lift x t) (c.curvatureVector g x t) : F)‖ ≤ C := by
  obtain ⟨A, hA, hbound⟩ :=
    DifferentialGeometry.Geometry.exists_metric_mfderiv_bound_on_compact_time g hK hg hf
  refine ⟨A * max B 0, mul_nonneg hA (le_max_right _ _), ?_⟩
  intro x t ht
  exact (hbound t (hJK ht) (c.lift x t) (c.curvatureVector g x t)).trans
    (mul_le_mul_of_nonneg_left ((hcurv x t ht).trans (le_max_left _ _)) hA)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end

noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem CurveMap.IsSolutionOn.hasDerivWithinAt_comp
    {J : Set ℝ} {c : CurveMap M} {g : ℝ → SmoothRiemannianMetric I M}
    (hc : c.IsSolutionOn (I := I) g J) {f : M → F} {x t : ℝ} (ht : t ∈ J)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f (c.lift x t)) :
    HasDerivWithinAt (fun s : ℝ => f (c.lift x s))
      ((mfderiv I 𝓘(ℝ, F) f (c.lift x t)) (c.curvatureVector g x t)) J t := by
  have hγ := (c.time_slice_contMDiffWithinAt J hc.smooth x t ht).mdifferentiableWithinAt
    (by simp)
  have hcomp := hf.hasMFDerivAt.comp_hasMFDerivWithinAt t hγ.hasMFDerivWithinAt
  have hcompF : HasFDerivWithinAt (fun s : ℝ => f (c.lift x s))
      ((mfderiv I 𝓘(ℝ, F) f (c.lift x t)).comp
        (mfderivWithin 𝓘(ℝ, ℝ) I (c.lift x) J t)) J t :=
    hcomp.hasFDerivWithinAt
  have hderiv := @HasFDerivWithinAt.hasDerivWithinAt ℝ inferInstance F
    inferInstance inferInstance inferInstance (fun s : ℝ => f (c.lift x s)) t J
    inferInstance _ hcompF
  change HasDerivWithinAt (fun s => f (c.lift x s))
    ((mfderiv I 𝓘(ℝ, F) f (c.lift x t)) (c.velocity (I := I) J x t)) J t at hderiv
  rwa [hc.equation x t ht] at hderiv

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem IsSolutionOn.exists_tendstoUniformly_comp_at_terminal
    {c : CurveMap M} {g : ℝ → SmoothRiemannianMetric I M} {a T : ℝ}
    (haT : a < T) (hc : c.IsSolutionOn g (Ico a T))
    (hg : DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet
      (I := I) (M := M) 2 (Icc a T)
      (fun t x => DifferentialGeometry.Tensor0SBundle.metricTensorField (I := I) (g t) x))
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 1 f) {B : ℝ}
    (hcurv : ∀ x t, t ∈ Ico a T → c.curvature g x t ≤ B) :
    ∃ fT : ℝ → F, TendstoUniformly (fun t x => f (c.lift x t)) fT (𝓝[<] T) := by
  obtain ⟨C, hC, hbound⟩ := c.exists_norm_mfderiv_curvatureVector_bound g
    isCompact_Icc Ico_subset_Icc_self hg hf hcurv
  let W : ℝ → ℝ → F := fun t x =>
    mfderiv I 𝓘(ℝ, F) f (c.lift x t) (c.curvatureVector g x t)
  apply exists_tendstoUniformly_nhdsLT_of_hasDerivAt_nnnorm_le haT
    (fun t x => f (c.lift x t)) W ⟨C, hC⟩
  · intro t ht x
    exact (hc.hasDerivWithinAt_comp ⟨ht.1.le, ht.2⟩ (hf.mdifferentiableAt (by norm_num))).hasDerivAt
      (Ico_mem_nhds ht.1 ht.2)
  · intro t ht x
    exact_mod_cast hbound x t ⟨ht.1.le, ht.2⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem CurveMap.IsSolutionOn.exists_continuous_terminal_curve
    {c : CurveMap M} {g : ℝ → SmoothRiemannianMetric I M} {a T : ℝ}
    (haT : a < T) (hc : c.IsSolutionOn g (Ico a T))
    (hg : DifferentialGeometry.Geometry.Curvature.tensor0SFamilyContinuousOnSet
      (I := I) (M := M) 2 (Icc a T)
      (fun t x => DifferentialGeometry.Tensor0SBundle.metricTensorField (I := I) (g t) x))
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 1 f) (hinj : Function.Injective f)
    {K : ℝ} (hcurv : ∀ x t, t ∈ Ico a T → c.curvature g x t ≤ K) :
    ∃ cT : C(AddCircle (1 : ℝ), M),
      TendstoUniformly (fun t x => f (c.lift x t))
        (fun x : ℝ => f (cT (x : AddCircle (1 : ℝ)))) (𝓝[<] T) ∧
      ∀ θ, Tendsto (c θ) (𝓝[<] T) (𝓝 (cT θ)) := by
  have he : Topology.IsClosedEmbedding f := hf.continuous.isClosedEmbedding hinj
  let _ : T2Space M := he.isEmbedding.t2Space
  obtain ⟨fT, hfT⟩ := hc.exists_tendstoUniformly_comp_at_terminal haT hg hf hcurv
  have hcont : ∀ᶠ t in 𝓝[<] T, Continuous (fun x => c.lift x t) := by
    filter_upwards [Ico_mem_nhdsLT haT] with t ht
    exact continuousOn_univ.mp ((c.space_slice_contMDiffOn (Ico a T) hc.smooth t ht).continuousOn)
  obtain ⟨yT, hyT, hytend⟩ := he.exists_continuousMap_of_tendstoUniformly hfT hcont.frequently
  have hper : Function.Periodic yT 1 := by
    intro x
    apply tendsto_nhds_unique (hytend (x + 1))
    simpa only [CurveMap.lift, AddCircle.coe_add_period] using hytend x
  let cT := DifferentialGeometry.Topology.periodicLoop yT hper yT.continuous
  have hcT : ∀ x : ℝ, cT (x : AddCircle (1 : ℝ)) = yT x := by
    intro x
    exact DifferentialGeometry.Topology.periodicLoop_coe yT hper yT.continuous x
  refine ⟨cT, ?_, ?_⟩
  · have heq : (fun x : ℝ => f (cT (x : AddCircle (1 : ℝ)))) = fT := by
      funext x
      rw [hcT, hyT]
    rwa [heq]
  · intro θ
    let x := AddCircle.equivIco (1 : ℝ) 0 θ
    have hθ : (x.1 : AddCircle (1 : ℝ)) = θ := AddCircle.coe_equivIco
    have ht := hytend x.1
    rw [← hcT, hθ] at ht
    simpa only [CurveMap.lift, hθ] using ht

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/TerminalLimit.lean ======
