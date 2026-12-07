-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/ContinuousMapDerivative.lean, DifferentialGeometry/Geometry/Operator/WithBoundary/TimeLaplacian.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/SmoothTimeTest.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.ContinuousMap.Compact
import Submission.DG.Geometry.Operator.TimeLaplacian
import Submission.DG.Geometry.Operator.WithBoundary.VossWeyl
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletH1Compl
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.Basic
import Submission.DG.Analysis.Parabolic.TimeSobolev.TimeWeakDual
import Submission.DG.Analysis.Sobolev.Chart.ChartTransition.ChartPullbackSmooth

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/ContinuousMapDerivative.lean ======
section


open Filter Set
open scoped Topology

namespace ContinuousMap

variable {K F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasDerivAt_of_hasDerivAt_apply {f f' : ℝ → C(K, F)} {t : ℝ}
    (hf' : ContinuousAt f' t)
    (hf : ∀ᶠ s in 𝓝 t, ∀ x, HasDerivAt (fun r => f r x) (f' s x) s) :
    HasDerivAt f (f' t) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hg : ∀ᶠ s in 𝓝 t, dist (f' s) (f' t) < ε :=
    hf'.tendsto.eventually (Metric.ball_mem_nhds (f' t) hε)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (hf.and hg)
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro x
  have hder (r : ℝ) (hr : r ∈ Metric.ball t δ) :
      HasDerivWithinAt (fun r => f r x - (r - t) • f' t x)
        (f' r x - f' t x) (Metric.ball t δ) r := by
    simpa only [one_smul, Pi.sub_apply, id_eq] using
      ((hb hr).1 x |>.fun_sub (((hasDerivAt_id r).sub_const t).smul_const (f' t x))).hasDerivWithinAt
  have hbound (r : ℝ) (hr : r ∈ Metric.ball t δ) : ‖f' r x - f' t x‖ ≤ ε := by
    calc
      ‖f' r x - f' t x‖ ≤ ‖f' r - f' t‖ := norm_coe_le_norm (f' r - f' t) x
      _ ≤ ε := by simpa only [dist_eq_norm] using (hb hr).2.le
  have h := (convex_ball t δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hbound (Metric.mem_ball_self hδ) hs
  simpa only [sub_self, zero_smul, sub_zero, coe_sub, coe_smul, Pi.sub_apply,
    Pi.smul_apply, sub_right_comm] using h

theorem contDiffOn_one_of_hasDerivAt_apply {f f' : ℝ → C(K, F)} {J : Set ℝ}
    (hJ : IsOpen J)
    (hf' : ContinuousOn (fun p : ℝ × K => f' p.1 p.2) (J ×ˢ univ))
    (hf : ∀ s ∈ J, ∀ x, HasDerivAt (fun r => f r x) (f' s x) s) :
    ContDiffOn ℝ 1 f J := by
  have hg : ContinuousOn f' J := continuousOn_of_continuousOn_uncurry f' hf'
  have hd (s : ℝ) (hs : s ∈ J) : HasDerivAt f (f' s) s :=
    hasDerivAt_of_hasDerivAt_apply (hg.continuousAt (hJ.mem_nhds hs))
      (Filter.eventually_of_mem (hJ.mem_nhds hs) fun r hr => hf r hr)
  rw [contDiffOn_one_iff_derivWithin hJ.uniqueDiffOn]
  refine ⟨fun s hs => (hd s hs).differentiableAt.differentiableWithinAt, ?_⟩
  exact hg.congr fun s hs => ((hd s hs).hasDerivWithinAt.derivWithin
    (hJ.uniqueDiffWithinAt hs))

end ContinuousMap
end
-- ====== end DifferentialGeometry/Analysis/Calculus/ContinuousMapDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/WithBoundary/TimeLaplacian.lean ======
section


noncomputable section

open Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Operator.WithBoundary

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem hasDerivAt_Δ_g_with_boundary
    (g : SmoothRiemannianMetric I M) (f : ℝ → M → ℝ)
    (hfs : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f s))
    (hfint : ∀ s, tsupport (f s) ⊆ I.interior M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J) {f' : M → ℝ}
    (hf' : ContMDiff I 𝓘(ℝ, ℝ) ∞ f') (hf'int : tsupport f' ⊆ I.interior M)
    (hd : ∀ x, HasDerivAt (fun s => f s x) (f' x) t) (x : M) :
    HasDerivAt (fun s => ΔGWithBoundary (I := I) g (hfs s) (hfint s) x)
      (ΔGWithBoundary (I := I) g hf' hf'int x) t := by
  have hdeq : (fun w => deriv (fun s => f s w) t) = f' :=
    funext fun w => (hd w).deriv
  by_cases hx : x ∈ I.interior M
  · have hxi := extChartAt_mem_interior_target_of_isInteriorPoint (I := I) x
      (mem_chart_source H x) hx
    have h := hasDerivAt_chartVossWeylLaplacian g f hJ hf x ht x hxi
    rw [hdeq, ← voss_weyl_laplacian_with_boundary_formula g x hf' hf'int
      (mem_chart_source H x) hx] at h
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun s =>
      voss_weyl_laplacian_with_boundary_formula g x (hfs s) (hfint s)
        (mem_chart_source H x) hx
  · have hz (s : ℝ) : ΔGWithBoundary (I := I) g (hfs s) (hfint s) x = 0 := by
      by_contra hne
      exact hx (hfint s (tsupport_Δ_g_with_boundary_subset g (hfs s) (hfint s)
        (subset_tsupport _ hne)))
    have hz' : ΔGWithBoundary (I := I) g hf' hf'int x = 0 := by
      by_contra hne
      exact hx (hf'int (tsupport_Δ_g_with_boundary_subset g hf' hf'int
        (subset_tsupport _ hne)))
    simpa only [hz, hz'] using (hasDerivAt_const t (0 : ℝ))

theorem continuousOn_Δ_g_with_boundary_prod
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (g : SmoothRiemannianMetric I M) (f : P → M → ℝ)
    (hfs : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f p))
    (hfint : ∀ p, tsupport (f p) ⊆ I.interior M)
    {S : Set P} (hS : IsOpen S)
    (hf : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : P × M => f p.1 p.2) (S ×ˢ univ))
    {K : Set M} (hK : IsClosed K) (hKi : K ⊆ I.interior M)
    (hfK : ∀ p ∈ S, tsupport (f p) ⊆ K) :
    ContinuousOn (fun p : P × M => ΔGWithBoundary (I := I) g
      (hfs p.1) (hfint p.1) p.2) (S ×ˢ univ) := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  by_cases hx : p.2 ∈ K
  · have hxi := extChartAt_mem_interior_target_of_isInteriorPoint (I := I) p.2
      (mem_chart_source H p.2) (hKi hx)
    have h := (scalarOnE_chartVossWeylLaplacian_contDiffOn_prod g f hS hf p.2).continuousOn
    have hc := h.continuousAt (x := (p.1, extChartAt I p.2 p.2)) ((hS.prod isOpen_interior).mem_nhds ⟨hp.1, hxi⟩)
    have hchart : ContinuousAt (fun r : P × M => (r.1, extChartAt I p.2 r.2)) p :=
      continuousAt_fst.prodMk ((continuousAt_extChartAt (I := I) p.2).comp continuousAt_snd)
    apply (hc.comp (f := fun r : P × M => (r.1, extChartAt I p.2 r.2))
      (x := p) hchart).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually
        ((isOpen_extChartAt_source (I := I) p.2).mem_nhds (mem_extChartAt_source p.2)),
      continuousAt_snd.eventually ((I.isOpen_interior (n := ∞) (by simp)).mem_nhds (hKi hx))] with r hr hi
    simp only [Function.comp_apply]
    rw [scalarOnE_extChartAt p.2 _ hr]
    exact voss_weyl_laplacian_with_boundary_formula g p.2 (hfs r.1) (hfint r.1)
      (by rw [← extChartAt_source_eq_chartAt_source (I := I)]; exact hr) hi
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (hS.mem_nhds hp.1),
      continuousAt_snd.eventually (hK.isOpen_compl.mem_nhds hx)] with r hs hk
    by_contra hne
    exact hk (hfK r.1 hs (tsupport_Δ_g_with_boundary_subset g (hfs r.1) (hfint r.1)
      (subset_tsupport _ hne)))

end DifferentialGeometry.Geometry.Operator.WithBoundary
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/WithBoundary/TimeLaplacian.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/SmoothTimeTest.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Geometry.Operator.WithBoundary
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n

private theorem smoothToH1ComplDirichlet_time_regular
    (q : SmoothRiemannianMetric I_hs M) (v v' : ℝ → SmoothScalarDirichlet q)
    {J : Set ℝ} (hJ : IsOpen J)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (v p.1).toFun p.2) (J ×ˢ univ))
    (hv' : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (v' p.1).toFun p.2) (J ×ˢ univ))
    (hd : ∀ t ∈ J, ∀ x, HasDerivAt (fun s => (v s).toFun x) ((v' t).toFun x) t)
    {K : Set M} (hK : IsClosed K) (hKi : K ⊆ (I_hs).interior M)
    (hv'K : ∀ t ∈ J, tsupport (v' t).toFun ⊆ K) :
    ContDiffOn ℝ 1 (fun t => smoothToH1ComplDirichlet q (v t)) J ∧
      ∀ t ∈ J, HasDerivAt (fun s => smoothToH1ComplDirichlet q (v s))
        (smoothToH1ComplDirichlet q (v' t)) t := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (I := I_hs) (M := M) q
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I := I_hs) (M := M) q
  let F : ℝ → C(M, ℝ) := fun t =>
    ⟨(v t).oneSubLaplacian.toFun, (v t).oneSubLaplacian.smooth.continuous⟩
  let F' : ℝ → C(M, ℝ) := fun t =>
    ⟨(v' t).oneSubLaplacian.toFun, (v' t).oneSubLaplacian.smooth.continuous⟩
  have hF' : ContinuousOn (fun p : ℝ × M => F' p.1 p.2) (J ×ˢ univ) :=
    hv'.continuousOn.sub (continuousOn_Δ_g_with_boundary_prod q
      (fun t => (v' t).toFun) (fun t => (v' t).smooth)
      (fun t => (v' t).interior_support) hJ hv' hK hKi hv'K)
  have hFd (t : ℝ) (ht : t ∈ J) (x : M) :
      HasDerivAt (fun s => F s x) (F' t x) t :=
    (hd t ht x).fun_sub (hasDerivAt_Δ_g_with_boundary q (fun s => (v s).toFun)
      (fun s => (v s).smooth) (fun s => (v s).interior_support) hJ hv ht
      (v' t).smooth (v' t).interior_support (hd t ht) x)
  have hFC1 := ContinuousMap.contDiffOn_one_of_hasDerivAt_apply hJ hF' hFd
  let L : C(M, ℝ) →L[ℝ] H1ComplDirichlet q :=
    (resolventDirichlet q).comp (ContinuousMap.toLp 2 μ ℝ)
  have hLeq (t : ℝ) : L (F t) = smoothToH1ComplDirichlet q (v t) := by
    rw [smoothToH1ComplDirichlet_eq_resolventDirichlet_oneSubLap]
    apply congrArg (resolventDirichlet q)
    apply Lp.ext
    exact (ContinuousMap.coeFn_toLp μ (F t)).trans
      (MemLp.coeFn_toLp (v t).oneSubLap_memLp).symm
  have hLeq' (t : ℝ) : L (F' t) = smoothToH1ComplDirichlet q (v' t) := by
    rw [smoothToH1ComplDirichlet_eq_resolventDirichlet_oneSubLap]
    apply congrArg (resolventDirichlet q)
    apply Lp.ext
    exact (ContinuousMap.coeFn_toLp μ (F' t)).trans
      (MemLp.coeFn_toLp (v' t).oneSubLap_memLp).symm
  constructor
  · exact (L.contDiff.comp_contDiffOn hFC1).congr fun t _ => (hLeq t).symm
  · intro t ht
    have hFder : HasDerivAt F (F' t) t :=
      ContinuousMap.hasDerivAt_of_hasDerivAt_apply
        ((ContinuousMap.continuousOn_of_continuousOn_uncurry F' hF').continuousAt
          (hJ.mem_nhds ht))
        (Filter.eventually_of_mem (hJ.mem_nhds ht) fun s hs => hFd s hs)
    have h := L.hasFDerivAt.comp_hasDerivAt t hFder
    rw [hLeq'] at h
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun s => (hLeq s).symm

theorem contDiffOn_one_smoothToH1ComplDirichlet
    (q : SmoothRiemannianMetric I_hs M) (v v' : ℝ → SmoothScalarDirichlet q)
    {J : Set ℝ} (hJ : IsOpen J)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (v p.1).toFun p.2) (J ×ˢ univ))
    (hv' : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (v' p.1).toFun p.2) (J ×ˢ univ))
    (hd : ∀ t ∈ J, ∀ x, HasDerivAt (fun s => (v s).toFun x) ((v' t).toFun x) t)
    {K : Set M} (hK : IsClosed K) (hKi : K ⊆ (I_hs).interior M)
    (hv'K : ∀ t ∈ J, tsupport (v' t).toFun ⊆ K) :
    ContDiffOn ℝ 1 (fun t => smoothToH1ComplDirichlet q (v t)) J :=
  (smoothToH1ComplDirichlet_time_regular q v v' hJ hv hv' hd hK hKi hv'K).1

theorem hasDerivAt_smoothToH1ComplDirichlet
    (q : SmoothRiemannianMetric I_hs M) (v v' : ℝ → SmoothScalarDirichlet q)
    {J : Set ℝ} (hJ : IsOpen J)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (v p.1).toFun p.2) (J ×ˢ univ))
    (hv' : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (v' p.1).toFun p.2) (J ×ˢ univ))
    (hd : ∀ t ∈ J, ∀ x, HasDerivAt (fun s => (v s).toFun x) ((v' t).toFun x) t)
    {K : Set M} (hK : IsClosed K) (hKi : K ⊆ (I_hs).interior M)
    (hv'K : ∀ t ∈ J, tsupport (v' t).toFun ⊆ K)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s => smoothToH1ComplDirichlet q (v s))
      (smoothToH1ComplDirichlet q (v' t)) t :=
  (smoothToH1ComplDirichlet_time_regular q v v' hJ hv hv' hd hK hKi hv'K).2 t ht

theorem exists_timeH1_smoothToH1ComplDirichlet
    (q : SmoothRiemannianMetric I_hs M) (v v' : ℝ → SmoothScalarDirichlet q)
    {J : Set ℝ} (hJ : IsOpen J)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (v p.1).toFun p.2) (J ×ˢ univ))
    (hv' : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (v' p.1).toFun p.2) (J ×ˢ univ))
    (hd : ∀ t ∈ J, ∀ x, HasDerivAt (fun s => (v s).toFun x) ((v' t).toFun x) t)
    {K : Set M} (hK : IsClosed K) (hKi : K ⊆ (I_hs).interior M)
    (hv'K : ∀ t ∈ J, tsupport (v' t).toFun ⊆ K)
    {T : ℝ} (hT : 0 ≤ T) (hTJ : Icc (0 : ℝ) T ⊆ J) (hvT : v T = 0) :
    ∃ w : timeH1 (H1ComplDirichlet q) T,
      EqOn w.toFun (fun t => smoothToH1ComplDirichlet q (v t)) (Icc (0 : ℝ) T) ∧
      w.deriv =ᵐ[timeMeasure T] (fun t => smoothToH1ComplDirichlet q (v' t)) ∧
      w.initial = smoothToH1ComplDirichlet q (v 0) ∧ w.toFun T = 0 := by
  obtain ⟨hC1, hder⟩ := smoothToH1ComplDirichlet_time_regular q v v' hJ hv hv' hd hK hKi hv'K
  let w := timeH1.ofContDiffOn hT (fun t => smoothToH1ComplDirichlet q (v t))
    (hC1.mono hTJ)
  have hw : EqOn w.toFun (fun t => smoothToH1ComplDirichlet q (v t))
      (Icc (0 : ℝ) T) := timeH1.toFun_ofContDiffOn hT _ (hC1.mono hTJ)
  refine ⟨w, hw, ?_, ?_, ?_⟩
  · have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0 : ℝ) T :=
      self_mem_ae_restrict measurableSet_Icc
    filter_upwards [timeH1.deriv_ofContDiffOn hT
      (fun t => smoothToH1ComplDirichlet q (v t)) (hC1.mono hTJ), hmem] with t ht htJ
    exact ht.trans (hder t (hTJ htJ)).deriv
  · exact (timeH1.toFun_zero w).symm.trans (hw ⟨le_rfl, hT⟩)
  · rw [hw ⟨hT, le_rfl⟩]
    change smoothToH1ComplDirichlet q (v T) = 0
    rw [hvT, map_zero]

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.WithBoundary

local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

theorem exists_timeH1_chartPullback
    (q : SmoothRiemannianMetric I_hs M) (α : M) {φ : ℝ × EuStd → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφi : tsupport φ ⊆ univ ×ˢ
      (toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target))
    {T : ℝ} (hT : 0 ≤ T) (hφT : ∀ y, φ (T, y) = 0) :
    let μ := riemannianVolumeMeasure (I := I_hs) (M := M) q
    ∃ w : timeH1 (H1ComplDirichlet q) T,
      (∀ t ∈ Icc (0 : ℝ) T, H1ComplDirichletToLp q (w.toFun t) =ᵐ[μ]
        chartPullback I_hs α (fun y => φ (t, y))) ∧
      (∀ᵐ t ∂timeMeasure T, H1ComplDirichletToLp q (w.deriv t) =ᵐ[μ]
        chartPullback I_hs α (fun y => fderiv ℝ φ (t, y) (1, 0))) ∧
      (H1ComplDirichletToLp q w.initial =ᵐ[μ]
        chartPullback I_hs α (fun y => φ (0, y))) ∧ w.toFun T = 0 := by
  let e := toEuclidean (E := EuN)
  let K := Prod.snd '' tsupport φ
  have hK : IsCompact K := hφc.image continuous_snd
  have hKi : K ⊆ e '' interior (extChartAt I_hs α).target := by
    rintro y ⟨p, hp, rfl⟩
    exact (hφi hp).2
  have hKt : K ⊆ chartTargetEuclid (I := I_hs) (M := M) α :=
    hKi.trans (Set.image_mono interior_subset)
  have hs {ψ : ℝ × EuStd → ℝ} (hψ : tsupport ψ ⊆ tsupport φ) (t : ℝ) :
      tsupport (fun y => ψ (t, y)) ⊆ K := by
    have h := tsupport_comp_subset_preimage ψ (f := fun y : EuStd => (t, y))
      (continuous_const.prodMk continuous_id)
    exact h.trans fun y hy => ⟨(t, y), hψ hy, rfl⟩
  let pull (ψ : ℝ × EuStd → ℝ) (hψ : ContDiff ℝ ∞ ψ)
      (hψs : tsupport ψ ⊆ tsupport φ) (t : ℝ) : SmoothScalarDirichlet q :=
    ⟨chartPullback I_hs α (fun y => ψ (t, y)),
      chartPullback_contMDiff α (hψ.comp (contDiff_const.prodMk contDiff_id))
        (hK.of_isClosed_subset (isClosed_tsupport _) (hs hψs t)) ((hs hψs t).trans hKt),
      tsupport_chartPullback_subset_interior α
        (hK.of_isClosed_subset (isClosed_tsupport _) (hs hψs t)) ((hs hψs t).trans hKi)⟩
  let φ' : ℝ × EuStd → ℝ := fun p => fderiv ℝ φ p (1, 0)
  have hφ' : ContDiff ℝ ∞ φ' :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hφ's : tsupport φ' ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ (1, 0)
  let v := pull φ hφ Subset.rfl
  let v' := pull φ' hφ' hφ's
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (v p.1).toFun p.2) (univ ×ˢ univ) :=
    (chartPullback_contMDiff_prod_of_hasCompactSupport α hφ hφc
      (hφi.trans (Set.prod_mono Subset.rfl (Set.image_mono interior_subset)))).contMDiffOn
  have hv' : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (v' p.1).toFun p.2) (univ ×ˢ univ) :=
    (chartPullback_contMDiff_prod_of_hasCompactSupport α hφ'
      (hφc.fderiv_apply ℝ (1, 0))
      (hφ's.trans (hφi.trans (Set.prod_mono Subset.rfl (Set.image_mono interior_subset))))).contMDiffOn
  have hd : ∀ t ∈ (univ : Set ℝ), ∀ x,
      HasDerivAt (fun s => (v s).toFun x) ((v' t).toFun x) t := by
    intro t _ x
    change HasDerivAt
      (fun s => chartPullback I_hs α (fun y => φ (s, y)) x)
      (chartPullback I_hs α (fun y => φ' (t, y)) x) t
    by_cases hx : x ∈ (chartAt (EuclideanHalfSpace n) α).source
    · simp_rw [chartPullback_apply_of_mem (I := I_hs) (M := M) α _ hx]
      exact (hφ.differentiable (by simp) (t, toEuclidean (extChartAt I_hs α x))).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (toEuclidean (extChartAt I_hs α x))))
    · simp_rw [chartPullback_apply_of_notMem (I := I_hs) (M := M) α _ hx]
      exact hasDerivAt_const t 0
  let K_M := (extChartAt I_hs α).symm '' (e.symm '' K)
  have hEt : e.symm '' K ⊆ (extChartAt I_hs α).target := by
    rintro z ⟨y, hy, rfl⟩
    have hy' := hKt hy
    rw [chartTargetEuclid_eq_preimage_symm (I := I_hs) (M := M)] at hy'
    exact hy'
  have hKM : IsCompact K_M :=
    (hK.image e.symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I_hs) α).mono hEt)
  have hKMi : K_M ⊆ (I_hs).interior M := by
    rintro x ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hKi hy
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    have hsrc := (extChartAt I_hs α).map_target (interior_subset hz)
    rw [extChartAt_source] at hsrc
    apply ((I_hs).isInteriorPoint_iff_of_mem_atlas (M := M) (n := 1)
      (by simp) (chart_mem_atlas (EuclideanHalfSpace n) α) hsrc).2
    change extChartAt I_hs α ((extChartAt I_hs α).symm z) ∈
      interior (extChartAt I_hs α).target
    rwa [(extChartAt I_hs α).right_inv (interior_subset hz)]
  have hv'K : ∀ t ∈ (univ : Set ℝ), tsupport (v' t).toFun ⊆ K_M := by
    intro t _
    exact (tsupport_chartPullback_subset α
      (hK.of_isClosed_subset (isClosed_tsupport _) (hs hφ's t)) ((hs hφ's t).trans hKt)).trans
        (Set.image_mono (Set.image_mono (hs hφ's t)))
  have hvT : v T = 0 := by
    apply InteriorSmoothScalar.toFun_injective
    funext x
    change chartPullback I_hs α (fun y => φ (T, y)) x = 0
    by_cases hx : x ∈ (chartAt (EuclideanHalfSpace n) α).source
    · rw [chartPullback_apply_of_mem (I := I_hs) (M := M) α _ hx]
      exact hφT _
    · exact chartPullback_apply_of_notMem (I := I_hs) (M := M) α _ hx
  obtain ⟨w, hw, hwd, hwi, hwT⟩ := exists_timeH1_smoothToH1ComplDirichlet q v v'
    isOpen_univ hv hv' hd hKM.isClosed hKMi hv'K hT (subset_univ _) hvT
  refine ⟨w, ?_, ?_, ?_, hwT⟩
  · intro t ht
    rw [hw ht, H1ComplDirichletToLp_smoothToH1ComplDirichlet]
    exact MemLp.coeFn_toLp (v t).memLp_two
  · filter_upwards [hwd] with t ht
    rw [ht, H1ComplDirichletToLp_smoothToH1ComplDirichlet]
    exact MemLp.coeFn_toLp (v' t).memLp_two
  · rw [hwi, H1ComplDirichletToLp_smoothToH1ComplDirichlet]
    exact MemLp.coeFn_toLp (v 0).memLp_two

theorem exists_timeH1_chartPullback_of_tsupport_subset
    (q : SmoothRiemannianMetric I_hs M) (α : M) {φ : ℝ × EuStd → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    {T : ℝ} (hT : 0 ≤ T)
    (hφi : tsupport φ ⊆ Iio T ×ˢ
      (toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)) :
    let μ := riemannianVolumeMeasure (I := I_hs) (M := M) q
    ∃ w : timeH1 (H1ComplDirichlet q) T,
      (∀ t ∈ Icc (0 : ℝ) T, H1ComplDirichletToLp q (w.toFun t) =ᵐ[μ]
        chartPullback I_hs α (fun y => φ (t, y))) ∧
      (∀ᵐ t ∂timeMeasure T, H1ComplDirichletToLp q (w.deriv t) =ᵐ[μ]
        chartPullback I_hs α (fun y => fderiv ℝ φ (t, y) (1, 0))) ∧
      (H1ComplDirichletToLp q w.initial =ᵐ[μ]
        chartPullback I_hs α (fun y => φ (0, y))) ∧ w.toFun T = 0 := by
  apply exists_timeH1_chartPullback q α hφ hφc
    (hφi.trans (Set.prod_mono (subset_univ _) Subset.rfl)) hT
  intro y
  by_contra hne
  exact lt_irrefl T (hφi (subset_tsupport φ hne)).1

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem exists_smooth_dirichlet_time_test
    (q : SmoothRiemannianMetric I_hs M) {φ : ℝ × M → ℝ}
    (hφ : ContMDiff (𝓘(ℝ).prod I_hs) 𝓘(ℝ) ∞ φ)
    (hφc : HasCompactSupport φ) (hφi : tsupport φ ⊆ univ ×ˢ (I_hs).interior M)
    {T : ℝ} (hT : 0 ≤ T) (hφT : ∀ x, φ (T, x) = 0) :
    ∃ (v v' : ℝ → SmoothScalarDirichlet q) (w : timeH1 (H1ComplDirichlet q) T),
      (∀ t x, (v t).toFun x = φ (t, x)) ∧
      (∀ t x, (v' t).toFun x = deriv (fun s => φ (s, x)) t) ∧
      EqOn w.toFun (fun t => smoothToH1ComplDirichlet q (v t)) (Icc (0 : ℝ) T) ∧
      w.deriv =ᵐ[timeMeasure T] (fun t => smoothToH1ComplDirichlet q (v' t)) ∧
      w.toFun T = 0 := by
  let K := Prod.snd '' tsupport φ
  have hK : IsCompact K := hφc.image continuous_snd
  have hKi : K ⊆ (I_hs).interior M := by
    rintro x ⟨p, hp, rfl⟩
    exact (hφi hp).2
  have hφK (t : ℝ) : tsupport (fun x => φ (t, x)) ⊆ K := by
    have h := tsupport_comp_subset_preimage φ (f := fun x : M => (t, x))
      (continuous_const.prodMk continuous_id)
    exact h.trans fun x hx => ⟨(t, x), hx, rfl⟩
  let ψ : ℝ × M → ℝ := fun p => deriv (fun s => φ (s, p.2)) p.1
  have hψ : ContMDiff (𝓘(ℝ).prod I_hs) 𝓘(ℝ) ∞ ψ := by
    intro p
    exact timeDeriv_smoothAt (hφ p) (by simp)
  have hψK (t : ℝ) : tsupport (fun x => ψ (t, x)) ⊆ K := by
    apply closure_minimal ?_ hK.isClosed
    intro x hx
    by_contra hnot
    have hz : (fun s => φ (s, x)) = fun _ => 0 := by
      funext s
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      exact hnot ⟨(s, x), hs, rfl⟩
    have : ψ (t, x) = 0 := by
      dsimp only [ψ]
      rw [hz, deriv_const]
    exact hx this
  let v : ℝ → SmoothScalarDirichlet q := fun t =>
    ⟨fun x => φ (t, x), hφ.comp (contMDiff_const.prodMk contMDiff_id), (hφK t).trans hKi⟩
  let v' : ℝ → SmoothScalarDirichlet q := fun t =>
    ⟨fun x => ψ (t, x), hψ.comp (contMDiff_const.prodMk contMDiff_id), (hψK t).trans hKi⟩
  have hd (t : ℝ) (_ht : t ∈ (univ : Set ℝ)) (x : M) :
      HasDerivAt (fun s => (v s).toFun x) ((v' t).toFun x) t := by
    exact ((hφ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable
      (by simp) t).hasDerivAt
  have hvT : v T = 0 := by
    ext x
    exact hφT x
  obtain ⟨w, hw, hwd, _, hwT⟩ := exists_timeH1_smoothToH1ComplDirichlet q v v'
    isOpen_univ hφ.contMDiffOn hψ.contMDiffOn hd hK.isClosed hKi
    (fun t _ => hψK t) hT (subset_univ _) hvT
  exact ⟨v, v', w, fun _ _ => rfl, fun _ _ => rfl, hw, hwd, hwT⟩

theorem integral_smooth_test_of_timeH1_mass_dual
    (q : SmoothRiemannianMetric I_hs M) {T : ℝ} (hT : 0 ≤ T)
    (U : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q))
    (w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) T)
    (hmass : ∀ᵐ t ∂timeMeasure T, ∀ z,
      w.toFun t z = inner ℝ (U t) (H1ComplDirichletToLp q z))
    (v : ℝ → SmoothScalarDirichlet q)
    (hv : ContMDiff (𝓘(ℝ).prod I_hs) 𝓘(ℝ) ∞ (fun p : ℝ × M => (v p.1).toFun p.2))
    (hvc : HasCompactSupport (fun p : ℝ × M => (v p.1).toFun p.2))
    (hvi : tsupport (fun p : ℝ × M => (v p.1).toFun p.2) ⊆ univ ×ˢ (I_hs).interior M)
    (hvT : v T = 0) :
    (∫ t, ∫ x, U t x * deriv (fun s => (v s).toFun x) t
      ∂riemannianVolumeMeasure (I := I_hs) (M := M) q ∂timeMeasure T) +
      (∫ t, w.deriv t (smoothToH1ComplDirichlet q (v t)) ∂timeMeasure T) =
        -w.toFun 0 (smoothToH1ComplDirichlet q (v 0)) := by
  obtain ⟨v₁, v₂, z, hv₁, hv₂, hz, hzd, hzT⟩ :=
    exists_smooth_dirichlet_time_test q hv hvc hvi hT (by intro x; simp [hvT])
  have hv₁eq (t) : v₁ t = v t := by ext x; exact hv₁ t x
  have h := timeH1.integral_dual_deriv_add_deriv_dual hT w z
  rw [hzT, map_zero, hz ⟨le_rfl, hT⟩] at h
  simp only [hv₁eq, zero_sub] at h
  refine Eq.trans ?_ h
  apply congrArg₂ (fun a b : ℝ => a + b)
  · apply integral_congr_ae
    filter_upwards [hzd, hmass] with t hzt hmt
    rw [hzt, hmt, H1ComplDirichletToLp_smoothToH1ComplDirichlet, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (v₂ t).memLp_two] with x hx
    change (smoothToLpDirichlet q (v₂ t) : M → ℝ) x = (v₂ t).toFun x at hx
    rw [hx, hv₂]
    simp only [Real.inner_apply, mul_comm]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [hv₁eq] using congrArg (w.deriv t) (hz ht).symm

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/SmoothTimeTest.lean ======
