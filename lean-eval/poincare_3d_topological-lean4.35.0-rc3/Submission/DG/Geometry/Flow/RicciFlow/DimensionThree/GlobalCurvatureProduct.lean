-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/GlobalParallelLineFamily.lean, DifferentialGeometry/Geometry/Curvature/CurvatureOperator/GlobalImageLineFamily.lean, DifferentialGeometry/Geometry/Curvature/DimensionThree/ExteriorImage.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/Nullity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureOperatorTimeInvariance.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/CurvatureNullity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/GlobalCurvatureLine.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/GlobalCurvatureProduct.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.GlobalParallelLineSplitting
import Submission.DG.Geometry.Metric.Product
import Submission.DG.Geometry.Connection.Product
import Submission.DG.Geometry.Metric.Euclidean
import Submission.DG.Geometry.Curvature.CurvatureOperator.ImageLine
import Submission.DG.Geometry.Connection.GlobalParallelLine
import Submission.DG.Geometry.Curvature.DimensionThree.ExteriorKernel
import Submission.DG.Geometry.Curvature.DimensionThree.ExteriorRank
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic
import Submission.DG.Geometry.Curvature.CurvatureOperator.Identities.Ricci
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureOperatorSectionEvolution
import Submission.DG.Analysis.Parabolic.CurvatureOperatorRank
import Submission.DG.Geometry.Curvature.CurvatureOperator.ExteriorPositivity
import Submission.DG.Geometry.Curvature.CurvatureOperator.Nullity
import Submission.DG.Geometry.Metric.BundleMultilinear
import Submission.DG.Geometry.Connection.ModelNorm
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.CurvatureKernel
import Submission.DG.Geometry.Connection.ParallelLineSplitting

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/GlobalParallelLineFamily.lean ======
section


noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
variable {H' : Type*} [TopologicalSpace H']
variable {J : ModelWithCorners ℝ E' H'}
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
variable [IsManifold J ∞ N]

attribute [local instance] DifferentialGeometry.seminormedAddCommGroupTangentSpace
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
attribute [local instance] DifferentialGeometry.normedSpaceTangentSpace

private theorem inner_product_product_formula_of_parallel_section_of_metric_dual_eq
    (g₀ g : SmoothRiemannianMetric I M)
    (h₀ : SmoothRiemannianMetric J N)
    (X : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (hcomplete : ∀ x : M, ∃ gamma : ℝ → M,
      And (gamma 0 = x) (IsMIntegralCurve gamma X))
    (F : N × ℝ → M) (hF : ContMDiff (J.prod 𝓘(ℝ, ℝ)) I ∞ F)
    (hflow : ∀ y t, F (y, t) =
      DifferentialGeometry.Analysis.ODE.curveAt X hcomplete (F (y, 0)) t)
    (hvertical : ∀ y t r,
      mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (0, r) = r • X (F (y, t)))
    (hbase : ∀ y t (u v : TangentSpace J y) (r q : ℝ),
      g₀.inner (F (y, t))
        (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (u, r))
        (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (v, q)) = h₀.inner y u v + r * q)
    (hdual : ∀ x, ∀ v : TangentSpace I x,
      g.inner x (X x) v = g₀.inner x (X x) v)
    (hparallel : ∀ x, ∀ v : TangentSpace I x,
      (LeviCivita (I := I) g) X x v = 0)
    (y : N) (t : ℝ) (u v : TangentSpace J y) (r q : ℝ) :
    g.inner (F (y, t))
      (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (u, r))
      (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (v, q)) =
        g.inner (F (y, 0))
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, 0) (u, 0))
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, 0) (v, 0)) + r * q := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let Phi : ℝ → M → M := fun a x =>
    DifferentialGeometry.Analysis.ODE.curveAt X hcomplete x a
  let Ft : ℝ → N → M := fun a z => F (z, a)
  have hFt (a : ℝ) : ContMDiff J I ∞ (Ft a) :=
    hF.comp (contMDiff_id.prodMk contMDiff_const)
  have hPhi (a : ℝ) : ContMDiff I I ∞ (Phi a) :=
    (DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_complete
      X X.contMDiff hcomplete).comp (contMDiff_const.prodMk contMDiff_id)
  have hFtDerivative (a : ℝ) (w : TangentSpace J y) :
      mfderiv J I (Ft a) y w =
        mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, a) (w, 0) := by
    have hc := mfderiv_comp (I := J) (I' := J.prod 𝓘(ℝ, ℝ)) (I'' := I)
      (f := fun z : N => (z, a)) (g := F) y
      ((hF (y, a)).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    change ((mfderiv J I (F ∘ fun z : N => (z, a)) y) w) = _
    have hprod := mfderiv_prodMk (I := J) (I' := J) (I'' := 𝓘(ℝ, ℝ))
      (f := fun z : N => z) (g := fun _ : N => a) (x := y)
      mdifferentiableAt_id mdifferentiableAt_const
    have hprodApply :
        mfderiv J (J.prod 𝓘(ℝ, ℝ)) (fun z : N => (z, a)) y w =
          (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, a) from (w, 0)) := by
      rw [hprod]
      change ((mfderiv J J id y) w,
        (mfderiv J 𝓘(ℝ, ℝ) (fun _ : N => a) y) w) = (w, 0)
      rw [mfderiv_id, mfderiv_const]
      rfl
    rw [hc]
    change (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, a))
      ((mfderiv J (J.prod 𝓘(ℝ, ℝ)) (fun z : N => (z, a)) y) w) = _
    rw [hprodApply]
  have hfun : Ft t = Phi t ∘ Ft 0 := by
    funext z
    exact hflow z t
  have hhorizontal :
      g.inner (F (y, t))
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (u, 0))
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (v, 0)) =
        g.inner (F (y, 0))
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, 0) (u, 0))
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, 0) (v, 0)) := by
    rw [← hFtDerivative t u, ← hFtDerivative t v,
      ← hFtDerivative 0 u, ← hFtDerivative 0 v]
    change g.inner (Ft t y) (mfderiv J I (Ft t) y u) (mfderiv J I (Ft t) y v) = _
    rw [hfun]
    have hc := mfderiv_comp (I := J) (I' := I) (I'' := I)
      (f := Ft 0) (g := Phi t) y
      ((hPhi t (Ft 0 y)).mdifferentiableAt (by simp))
      ((hFt 0 y).mdifferentiableAt (by simp))
    rw [hc]
    exact globalIntegralCurve_inner_eq_of_parallel_section g X hcomplete hparallel
      t (Ft 0 y) (mfderiv J I (Ft 0) y u) (mfderiv J I (Ft 0) y v)
  let D : TangentSpace J y × ℝ →L[ℝ] TangentSpace I (F (y, t)) :=
    mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t)
  have hvertical' (a : ℝ) : D (0, a) = a • X (F (y, t)) := hvertical y t a
  have hbase' (w z : TangentSpace J y) (a b : ℝ) :
      g₀.inner (F (y, t)) (D (w, a)) (D (z, b)) = h₀.inner y w z + a * b :=
    hbase y t w z a b
  have horth (w : TangentSpace J y) :
      g.inner (F (y, t)) (X (F (y, t)))
        (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (w, 0)) = 0 := by
    rw [hdual]
    have hb := hbase' 0 w 1 0
    rw [hvertical', one_smul] at hb
    change g₀.inner (F (y, t)) (X (F (y, t))) (D (w, 0)) = 0
    simpa using hb
  have horth' (w : TangentSpace J y) :
      g.inner (F (y, t))
        (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (w, 0)) (X (F (y, t))) = 0 := by
    rw [g.symm]
    exact horth w
  have hunit : g.inner (F (y, t)) (X (F (y, t))) (X (F (y, t))) = 1 := by
    rw [hdual]
    have hb := hbase' 0 0 1 1
    rw [hvertical', one_smul] at hb
    simpa using hb
  have hsplit (w : TangentSpace J y) (a : ℝ) :
      mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (w, a) =
        mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) (w, 0) + a • X (F (y, t)) := by
    change D (w, a) = D (w, 0) + a • X (F (y, t))
    rw [show (w, a) = (w, (0 : ℝ)) + (0, a) by simp, map_add, hvertical']
  rw [hsplit u r, hsplit v q]
  simp only [map_add, add_apply, map_smul,
    smul_apply, smul_eq_mul, horth, horth', hunit, hhorizontal]
  ring

end DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Connection

universe uH uM

theorem exists_global_product_metric_family_from_common_parallel_unit_section
    {m : ℕ}
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ
      (DifferentialGeometry.Topology.Morse.MorseModel (m + 1)) H}
    [I.Boundaryless]
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [SimplyConnectedSpace M]
    {A : Type*} (g : A → SmoothRiemannianMetric I M) (a₀ : A)
    (hg : RiemannianMetricComplete (I := I) (g a₀))
    (X : Cₛ^∞⟮I; DifferentialGeometry.Topology.Morse.MorseModel (m + 1),
      TangentSpace I⟯)
    (hunit : ∀ x, (g a₀).inner x (X x) (X x) = 1)
    (hparallel : ∀ a x, ∀ v : TangentSpace I x,
      (LeviCivita (I := I) (g a)) X x v = 0)
    (hdual : ∀ a x, ∀ v : TangentSpace I x,
      (g a).inner x (X x) v = (g a₀).inner x (X x) v) :
    ∃ (N : Type uM) (_ : TopologicalSpace N)
      (hcs : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel m) N),
      let _ := hcs
      ∃ hmanifold : IsManifold
          𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m) ∞ N,
        let _ := hmanifold
        ∃ ht2 : T2Space N,
          let _ := ht2
          ∃ hσ : SigmaCompactSpace N,
            let _ := hσ
            ∃ (h : A → SmoothRiemannianMetric
                𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m) N)
              (F : Diffeomorph
                ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                  𝓘(ℝ, ℝ)) I (N × ℝ) M ∞),
              ConnectedSpace N ∧ SimplyConnectedSpace N ∧
              (∀ a, RiemannianMetricComplete (I := I) (g a) →
                RiemannianMetricComplete
                  (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)) (h a)) ∧
              (∀ a, Diffeomorph.pullbackMetricCross (g a) F =
                (h a).prod (euclideanMetric (E := ℝ))) ∧
              (∀ a (y : N)
                  (u v : TangentSpace
                    𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m) y),
                (h a).inner y u v = (g a).inner (F (y, 0))
                  (mfderiv
                    ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                      𝓘(ℝ, ℝ)) I F (y, 0) (u, 0))
                  (mfderiv
                    ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                      𝓘(ℝ, ℝ)) I F (y, 0) (v, 0))) ∧
              ∀ (y : N) (t r : ℝ),
                mfderiv
                  ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                    𝓘(ℝ, ℝ)) I F (y, t) (0, r) = r • X (F (y, t)) := by
  obtain ⟨f, hf, hdf, hreg, hcs, hmanifold, hσ, h₀, -, F,
      hF, hvertical, hconnected, hsimplyConnected, hbase⟩ :=
    exists_global_product_diffeomorph_with_potential_from_parallel_unit_section
      (g a₀) hg X hunit (hparallel a₀)
  let _ := hcs
  let _ := hmanifold
  let _ := hσ
  let N := DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0
  let J := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)
  let hcomplete := exists_globalIntegralCurve_of_unit_section (g a₀) hg X hunit
  have hflow (y : N) (t : ℝ) :
      F (y, t) = DifferentialGeometry.Analysis.ODE.curveAt X hcomplete (F (y, 0)) t := by
    rw [hF y t, hF y 0, DifferentialGeometry.Analysis.ODE.curveAt_zero]
  let h : A → SmoothRiemannianMetric J N :=
    fun a => (Diffeomorph.pullbackMetricCross (g a) F).sliceFst 0
  refine ⟨N, inferInstance, hcs, hmanifold, inferInstance, hσ, h, F,
    hconnected, hsimplyConnected, ?_, ?_, ?_, hvertical⟩
  · intro a ha
    exact RiemannianMetricComplete.sliceFst
      (Diffeomorph.pullbackMetricCross (g a) F) 0
      (RiemannianMetricComplete.pullbackCross (g a) F ha)
  · intro a
    apply SmoothRiemannianMetric.ext_inner
    intro z u v
    rcases z with ⟨y, t⟩
    rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.prod_inner]
    change (g a).inner (F (y, t))
      (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) u)
      (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, t) v) =
        (h a).inner y u.1 v.1 + inner ℝ (u.2 : ℝ) (v.2 : ℝ)
    have hs : (h a).inner y u.1 v.1 = (g a).inner (F (y, 0))
        (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, 0) (u.1, 0))
        (mfderiv (J.prod 𝓘(ℝ, ℝ)) I F (y, 0) (v.1, 0)) :=
      (SmoothRiemannianMetric.sliceFst_inner
        (Diffeomorph.pullbackMetricCross (g a) F) 0 y u.1 v.1).trans
        (Diffeomorph.pullbackMetricCross_inner (g a) F (y, 0) (u.1, 0) (v.1, 0))
    rw [hs]
    have hp := inner_product_product_formula_of_parallel_section_of_metric_dual_eq
      (g a₀) (g a) h₀ X hcomplete F F.contMDiff hflow hvertical hbase
      (hdual a) (hparallel a) y t u.1 v.1 u.2 v.2
    convert hp using 1
    · congr 2
    · simp only [RCLike.inner_apply, conj_trivial, mul_comm]
      rfl
  · intro a y u v
    exact (SmoothRiemannianMetric.sliceFst_inner
      (Diffeomorph.pullbackMetricCross (g a) F) 0 y u v).trans
      (Diffeomorph.pullbackMetricCross_inner (g a) F (y, 0) (u, 0) (v, 0))

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/GlobalParallelLineFamily.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/CurvatureOperator/GlobalImageLineFamily.lean ======
section


noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle Set
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_common_global_parallel_unit_section_of_curvatureOperatorImageAnnihilator_eq
    [SimplyConnectedSpace M]
    {A : Type*} (g : A → SmoothRiemannianMetric I M) (a₀ : A)
    (hdim : Module.finrank ℝ E = 3)
    (hrank : ∀ a y, Module.finrank ℝ (curvatureOperatorImageAt (g a) y
      ⟨metricRm04At (g a) y, metricRm04At_mem_algebraicCurvatureTensorSubmodule (g a) y⟩) = 1)
    (hkernel : ∀ a, IsParallelContinuousAlternatingSubmoduleFamily (g a)
      (fun y => curvatureOperatorKernelAt (g a) y
        ⟨metricRm04At (g a) y, metricRm04At_mem_algebraicCurvatureTensorSubmodule (g a) y⟩))
    (hline : ∀ a y, curvatureOperatorImageAnnihilatorAt (g a) y
      ⟨metricRm04At (g a) y, metricRm04At_mem_algebraicCurvatureTensorSubmodule (g a) y⟩ =
        curvatureOperatorImageAnnihilatorAt (g a₀) y
          ⟨metricRm04At (g a₀) y, metricRm04At_mem_algebraicCurvatureTensorSubmodule (g a₀) y⟩)
    (hdual : ∀ a y, ∀ v ∈ curvatureOperatorImageAnnihilatorAt (g a₀) y
      ⟨metricRm04At (g a₀) y, metricRm04At_mem_algebraicCurvatureTensorSubmodule (g a₀) y⟩,
      ∀ w, (g a).inner y v w = (g a₀).inner y v w) :
    ∃ s : Cₛ^∞⟮I; E, TangentSpace I⟯,
      (∀ a y, s y ∈ curvatureOperatorImageAnnihilatorAt (g a) y
        ⟨metricRm04At (g a) y, metricRm04At_mem_algebraicCurvatureTensorSubmodule (g a) y⟩) ∧
      (∀ a y, (g a).inner y (s y) (s y) = 1) ∧
      (∀ a y, ∀ v : TangentSpace I y, (LeviCivita (g a)) s y v = 0) ∧
      ∀ a y, ∀ v : TangentSpace I y,
        (g a).inner y (s y) v = (g a₀).inner y (s y) v := by
  have hex a := exists_smooth_parallel_curvatureOperatorImageLine hdim (g a) (metricRm04 (g a))
    (fun y => metricRm04At_mem_algebraicCurvatureTensorSubmodule (g a) y)
    (hrank a) (hkernel a)
  obtain ⟨L, hLrank, hLfiber, hLparallel⟩ := hex a₀
  obtain ⟨s, hs_mem, hs_unit, -⟩ :=
    L.exists_global_parallel_unit_section_of_rank_eq_one (g a₀) hLrank hLparallel
  have hmem a y : s y ∈ curvatureOperatorImageAnnihilatorAt (g a) y
      ⟨metricRm04At (g a) y, metricRm04At_mem_algebraicCurvatureTensorSubmodule (g a) y⟩ := by
    rw [hline a y]
    exact hLfiber y ▸ hs_mem y
  have hinner a y v : (g a).inner y (s y) v = (g a₀).inner y (s y) v :=
    hdual a y (s y) (hmem a₀ y) v
  have hunit a y : (g a).inner y (s y) (s y) = 1 :=
    (hinner a y (s y)).trans (hs_unit y)
  refine ⟨s, hmem, hunit, ?_, hinner⟩
  intro a y v
  obtain ⟨La, hLarank, hLafiber, hLaparallel⟩ := hex a
  exact La.covariantDerivative_eq_zero_of_unit_of_rank_eq_one (g a) hLarank hLaparallel
    univ isOpen_univ s (fun z _ => (hLafiber z).symm ▸ hmem a z)
    (fun z _ => hunit a z) y (mem_univ y) v

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CurvatureOperator/GlobalImageLineFamily.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/DimensionThree/ExteriorImage.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable local instance twoFormExteriorImageFiniteDimensional (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

private theorem twoFormMetricData_inner_pullback_musical
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    (g : SmoothRiemannianMetric I M) (x : M)
    (ι : F ≃L[ℝ] TangentSpace I x)
    (hmetric : ∀ v w, g.inner x (ι v) (ι w) = ⟪v, w⟫)
    (u v : ⋀[ℝ]^2 F) :
    (twoFormMetricData g x).inner
      (ι.continuousAlternatingMapCongrLeft (exteriorPower.musicalEquiv 2 u))
      (ι.continuousAlternatingMapCongrLeft (exteriorPower.musicalEquiv 2 v)) =
      2 * ⟪u, v⟫ := by
  classical
  let b := stdOrthonormalBasis ℝ F
  let b' := b.toBasis.map ι.toLinearEquiv
  have horth : ∀ i j, g.inner x (b' i) (b' j) = if i = j then 1 else 0 := by
    intro i j
    exact (hmetric (b i) (b j)).trans (b.inner_eq_ite i j)
  rw [twoFormMetricData_inner, DifferentialGeometry.Tensor0SBundle.inner0S_identity_eq_sum g x 2 b'
    (metricInverseInBasis_identity_of_orthonormal g b' horth)]
  have hs := exteriorPower.sum_mul_eq_factorial_mul_inner 2 b
    (exteriorPower.musicalEquiv 2 u) (exteriorPower.musicalEquiv 2 v)
  norm_num only [ContinuousLinearEquiv.symm_apply_apply, Nat.factorial_succ,
    Nat.factorial_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_one] at hs
  convert hs using 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [component0S_apply, twoFormTensorAt_apply]
  change (exteriorPower.musicalEquiv 2 u) (fun i => ι.symm (b' (j i))) *
    (exteriorPower.musicalEquiv 2 v) (fun i => ι.symm (b' (j i))) = _
  simp only [b', Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.symm_apply_apply, OrthonormalBasis.coe_toBasis]

theorem map_traceNormalizedCurvatureEndomorphism_range
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (hdim : Module.finrank ℝ F = 3)
    (g : SmoothRiemannianMetric I M) (x : M)
    (C : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (ι : F ≃L[ℝ] TangentSpace I x)
    (hmetric : ∀ v w, g.inner x (ι v) (ι w) = ⟪v, w⟫) :
    let T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ :=
      (C : Tensor04At (I := I) (M := M) x)
    let hT : IsAlgCurvForm (fun a b c d => T ![a, b, c, d]) := by
      have heq : tensor04StandardAt (C : Tensor04At (I := I) (M := M) x) =
          fun a b c d => T ![a, b, c, d] := by
        funext a b c d
        unfold tensor04StandardAt
        congr 1
        ext k
        fin_cases k <;> rfl
      rw [← heq]
      exact mem_algebraicCurvatureTensorSubmodule.mp C.property
    Submodule.map
      (((exteriorPower.musicalEquiv (E := F) 2).trans
        (ι.continuousAlternatingMapCongrLeft (ι := Fin 2))).toLinearMap)
      (exteriorPower.traceNormalizedCurvatureEndomorphism
        (T.compContinuousLinearMap (fun _ => ι.toContinuousLinearMap))
        (hT.compContinuousLinearMap ι.toContinuousLinearMap)).range =
      curvatureOperatorImageAt g x C := by
  intro T hT
  let e := (exteriorPower.musicalEquiv (E := F) 2).trans
    (ι.continuousAlternatingMapCongrLeft (ι := Fin 2))
  let R := exteriorPower.traceNormalizedCurvatureEndomorphism
    (T.compContinuousLinearMap (fun _ => ι.toContinuousLinearMap))
    (hT.compContinuousLinearMap ι.toContinuousLinearMap)
  let _ : FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
    e.toLinearEquiv.finiteDimensional
  have hker : Submodule.map e.toLinearMap R.ker = curvatureOperatorKernelAt g x C :=
    map_traceNormalizedCurvatureEndomorphism_ker hdim g x C ι hmetric
  have hincl : Submodule.map e.toLinearMap R.range ≤ curvatureOperatorImageAt g x C := by
    rintro a ⟨u, ⟨v, rfl⟩, rfl⟩
    rw [curvatureOperatorImageAt_eq_orthogonal_kernel]
    rw [MetricFiberData.mem_orthogonal]
    intro b hb
    rw [← hker] at hb
    obtain ⟨w, hw, rfl⟩ := hb
    have hzero : R w = 0 := hw
    change (twoFormMetricData g x).inner (e w) (e (R v)) = 0
    have hip : (twoFormMetricData g x).inner (e w) (e (R v)) = 2 * ⟪w, R v⟫ :=
      twoFormMetricData_inner_pullback_musical g x ι hmetric w (R v)
    rw [hip]
    have hsym := exteriorPower.traceNormalizedCurvatureEndomorphism_isSymmetric
      (T.compContinuousLinearMap (fun _ => ι.toContinuousLinearMap))
      (hT.compContinuousLinearMap ι.toContinuousLinearMap) w v
    change ⟪R w, v⟫ = ⟪w, R v⟫ at hsym
    rw [← hsym, hzero, inner_zero_left, mul_zero]
  apply Submodule.eq_of_le_of_finrank_eq hincl
  rw [LinearEquiv.finrank_map_eq e.toLinearEquiv]
  exact traceNormalizedCurvatureEndomorphism_pullback_finrank_range hdim g x C ι hmetric

theorem map_traceNormalizedCurvatureEndomorphism_range_contractionAnnihilator
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (hdim : Module.finrank ℝ F = 3)
    (g : SmoothRiemannianMetric I M) (x : M)
    (C : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (ι : F ≃L[ℝ] TangentSpace I x)
    (hmetric : ∀ v w, g.inner x (ι v) (ι w) = ⟪v, w⟫) :
    let T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ :=
      (C : Tensor04At (I := I) (M := M) x)
    let hT : IsAlgCurvForm (fun a b c d => T ![a, b, c, d]) := by
      have heq : tensor04StandardAt (C : Tensor04At (I := I) (M := M) x) =
          fun a b c d => T ![a, b, c, d] := by
        funext a b c d
        unfold tensor04StandardAt
        congr 1
        ext k
        fin_cases k <;> rfl
      rw [← heq]
      exact mem_algebraicCurvatureTensorSubmodule.mp C.property
    Submodule.map ι.toLinearMap
      (ContinuousAlternatingMap.contractionAnnihilator
        (Submodule.map (exteriorPower.musicalEquiv (E := F) 2).toLinearMap
          (exteriorPower.traceNormalizedCurvatureEndomorphism
            (T.compContinuousLinearMap (fun _ => ι.toContinuousLinearMap))
            (hT.compContinuousLinearMap ι.toContinuousLinearMap)).range)) =
      curvatureOperatorImageAnnihilatorAt g x C := by
  intro T hT
  apply ContinuousAlternatingMap.map_contractionAnnihilator_of_map_eq
  rw [← Submodule.map_comp]
  exact map_traceNormalizedCurvatureEndomorphism_range hdim g x C ι hmetric

theorem mem_curvatureOperatorImageAnnihilatorAt_pullback_musical_iff
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (hdim : Module.finrank ℝ F = 3)
    (g : SmoothRiemannianMetric I M) (x : M)
    (C : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (ι : F ≃L[ℝ] TangentSpace I x)
    (hmetric : ∀ v w, g.inner x (ι v) (ι w) = ⟪v, w⟫) :
    let T : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ :=
      (C : Tensor04At (I := I) (M := M) x)
    let hT : IsAlgCurvForm (fun a b c d => T ![a, b, c, d]) := by
      have heq : tensor04StandardAt (C : Tensor04At (I := I) (M := M) x) =
          fun a b c d => T ![a, b, c, d] := by
        funext a b c d
        unfold tensor04StandardAt
        congr 1
        ext k
        fin_cases k <;> rfl
      rw [← heq]
      exact mem_algebraicCurvatureTensorSubmodule.mp C.property
    ∀ v : F,
      ι v ∈ curvatureOperatorImageAnnihilatorAt g x C ↔
        v ∈ ContinuousAlternatingMap.contractionAnnihilator
          (Submodule.map (exteriorPower.musicalEquiv (E := F) 2).toLinearMap
            (exteriorPower.traceNormalizedCurvatureEndomorphism
              (T.compContinuousLinearMap (fun _ => ι.toContinuousLinearMap))
              (hT.compContinuousLinearMap ι.toContinuousLinearMap)).range) := by
  intro T hT v
  rw [← map_traceNormalizedCurvatureEndomorphism_range_contractionAnnihilator
    hdim g x C ι hmetric]
  constructor
  · rintro ⟨u, hu, heq⟩
    have : u = v := ι.injective heq
    simpa [this] using hu
  · intro hv
    exact ⟨v, hv, rfl⟩


end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DimensionThree/ExteriorImage.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/Nullity.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open Set
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

theorem uhlenbeck_section_eq_and_inner_eq_of_ricciSharp_eq_zero
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {J : Set ℝ} (hJ : J.OrdConnected)
    (hJreg : J ⊆ D.regular)
    (x : M) (Z : ℝ → TangentSpace I x)
    (hZ : ∀ t ∈ J,
      HasDerivWithinAt Z
        (ricciSharp (I := I) (S.family.metric t) x (Z t)) J t)
    (hzero : ∀ t ∈ J,
      ricciSharp (I := I) (S.family.metric t) x (Z t) = 0) :
    (∀ s ∈ J, ∀ t ∈ J, Z s = Z t) ∧
      (∀ s ∈ J, ∀ t ∈ J, ∀ w : TangentSpace I x,
        (S.family.metric s).inner x (Z s) w =
          (S.family.metric t).inner x (Z t) w) := by
  have hconv : Convex ℝ J := hJ.convex
  have hconstZ : ∀ s ∈ J, ∀ t ∈ J, Z s = Z t := by
    intro s hs t ht
    have hle : ‖Z t - Z s‖ ≤ (0 : ℝ) * ‖t - s‖ := by
      exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun r hr => (hZ r hr).hasFDerivWithinAt)
        (fun r hr => by
          rw [hzero r hr]
          simp only [ContinuousLinearMap.toSpanSingleton_zero, norm_zero, le_rfl])
        hs ht
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hle))).symm
  have hdual : ∀ s ∈ J, ∀ t ∈ J, ∀ w : TangentSpace I x,
      (S.family.metric s).inner x (Z s) w =
        (S.family.metric t).inner x (Z t) w := by
    intro s hs t ht w
    have hconstMetric : ∀ a b : J,
        (S.family.metric a).inner x (Z b) w =
          (S.family.metric b).inner x (Z b) w := by
      intro a b
      have hmetricZero : ∀ r ∈ J,
          HasFDerivWithinAt
            (fun s : ℝ => (S.family.metric s).inner x (Z b) w)
            (0 : ℝ →L[ℝ] ℝ) J r := by
        intro r hr
        have hmetric :=
          (metricDerivAt S hS ⟨r, hJreg hr⟩ x (Z b) w).hasDerivWithinAt (s := J)
        have hricci : ricciTensor (I := I) (S.family.metric r) x (Z b) w = 0 := by
          rw [← inner_ricciSharp (I := I) (S.family.metric r) x (Z b) w]
          rw [← hconstZ r hr b.1 b.2, hzero r hr]
          simp
        have hfd := hmetric.hasFDerivWithinAt
        simp only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
          metricRicciAt_apply_eq_ricciTensor] at hfd
        change ricciTensor (I := I) (S.base.metric r) x (Z b) w = 0 at hricci
        rw [hricci, mul_zero, ContinuousLinearMap.toSpanSingleton_zero] at hfd
        exact hfd
      have hle := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        hmetricZero (fun _ _ => norm_zero.le) b.2 a.2
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hle))
    calc
      (S.family.metric s).inner x (Z s) w =
          (S.family.metric s).inner x (Z t) w := by rw [hconstZ s hs t ht]
      _ = (S.family.metric t).inner x (Z t) w := hconstMetric ⟨s, hs⟩ ⟨t, ht⟩
  exact ⟨hconstZ, hdual⟩

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/Nullity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureOperatorTimeInvariance.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle CovariantDerivative Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

theorem traceNormalizedCurvatureEndomorphism_pullback_kernel_and_range_eq_of_constant_rank
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ F = 3)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x)
    {a b : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (hι : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] E) p.2
        (E := fun y => V y →L[ℝ] TangentSpace I y)
        (ι p.1 p.2).toContinuousLinearMap) (Ioo a b ×ˢ (univ : Set M)))
    (hmetric : ∀ t ∈ Ioo a b, ∀ x v w,
      (S.family.metric t).inner x (ι t x v) (ι t x w) = ⟪v, w⟫)
    (hode : ∀ t ∈ Ioo a b, ∀ x v, HasDerivWithinAt (fun s => ι s x v)
      (ricciSharp (S.family.metric t) x (ι t x v)) (Ioo a b) t)
    (hR : ∀ t ∈ Ioo a b, ∀ x,
      (⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (q : ℕ) (hrank : ∀ t ∈ Ioo a b, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) = q)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (x : M) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    let R := fun r y => exteriorPower.traceNormalizedCurvatureEndomorphism
      ((S.base.rm04 r y).compContinuousLinearMap (fun _ => (ι r y).toContinuousLinearMap))
      ((mem_algebraicCurvatureTensorSubmodule.mp
        (metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.base.metric r) y)).compContinuousLinearMap
          (ι r y).toContinuousLinearMap)
    (R s x).ker = (R t x).ker ∧ (R s x).range = (R t x).range := by
  dsimp only
  classical
  let _ : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let _ := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let _ := Bundle.ExteriorPower.fiberBundle F V 2
  let _ := Bundle.ExteriorPower.vector_bundle F V 2
  let _ := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  let _ := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
  let R := fun r y => exteriorPower.traceNormalizedCurvatureEndomorphism
    ((S.base.rm04 r y).compContinuousLinearMap (fun _ => (ι r y).toContinuousLinearMap))
    ((mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.base.metric r) y)).compContinuousLinearMap
        (ι r y).toContinuousLinearMap)
  obtain ⟨A, hA, -, hAspace, -⟩ :=
    exists_traceNormalizedCurvatureEndomorphism_pullback_sections (F := F) S hS ι hreg hι
  have hevolution : ∀ r ∈ Ioo a b,
      ∃ cov : CovariantDerivative I (⋀[ℝ]^2 F) (fun y => ⋀[ℝ]^2 (V y)),
        ContMDiffCovariantDerivative cov ∞ ∧ cov.IsMetricCompatible ∧
        ∀ y, HasDerivAt (fun u => A u y)
          (rawBundleEndomorphismConnLap (S.family.metric r) cov (fun z => A r z) y +
            (curvatureOperatorReactionEndomorphism3 (A r y).toLinearMap).toContinuousLinearMap) r := by
    intro r hr
    have hιr := hι.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨hr, mem_univ y⟩)
    have hp := traceNormalizedCurvatureEndomorphism_pullback_section_hasDerivWithinAt_of_ricci_ode
      (F := F) S hS ι hreg hr hιr (hmetric r hr) hdim (hode r hr)
    refine ⟨_, hp.1, hp.2.1, ?_⟩
    intro y
    exact (hp.2.2 A hA y).hasDerivAt (isOpen_Ioo.mem_nhds hr)
  let cov := fun r => if hr : r ∈ Ioo a b then (hevolution r hr).choose
    else (hevolution s hs).choose
  have hcovsmooth : ∀ r, ContMDiffCovariantDerivative (cov r) ∞ := by
    intro r
    dsimp only [cov]
    split_ifs with hr
    · exact (hevolution r hr).choose_spec.1
    · exact (hevolution s hs).choose_spec.1
  let _ := hcovsmooth
  have hcovmetric : ∀ r, (cov r).IsMetricCompatible := by
    intro r
    dsimp only [cov]
    split_ifs with hr
    · exact (hevolution r hr).choose_spec.2.1
    · exact (hevolution s hs).choose_spec.2.1
  have hevol : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun u => A u y)
      (rawBundleEndomorphismConnLap (S.family.metric r) (cov r) (fun z => A r z) y +
        HomConnectionGen.homBundleCovariantDerivativeGen I M
          (⋀[ℝ]^2 F) (fun z => ⋀[ℝ]^2 (V z)) (⋀[ℝ]^2 F) (fun z => ⋀[ℝ]^2 (V z))
          (cov r) (cov r) (fun z => A r z) y 0 +
        (curvatureOperatorReactionEndomorphism3 (A r y).toLinearMap).toContinuousLinearMap) r := by
    intro r hr y
    simpa only [cov, dite_eq_left hr, map_zero, add_zero] using (hevolution r hr).choose_spec.2.2 y
  have hArank : ∀ r ∈ Ioo a b, ∀ y, Module.finrank ℝ (A r y).range = q := by
    intro r hr y
    rw [hA r hr y]
    exact (traceNormalizedCurvatureEndomorphism_pullback_finrank_range
      ((VectorBundle.finrank_eq ℝ F V y).trans hdim) (S.family.metric r) y
      ⟨metricRm04At (S.family.metric r) y,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) y⟩
      (ι r y) (hmetric r hr y)).trans (hrank r hr y)
  have hApos : ∀ r ∈ Ioo a b, ∀ y, (A r y).IsPositive := by
    intro r hr y
    rw [hA r hr y]
    exact traceNormalizedCurvatureEndomorphism_pullback_isPositive_of_mem_nonnegativeCone
      ⟨metricRm04At (S.family.metric r) y,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) y⟩
      (hR r hr y) (ι r y).toContinuousLinearMap
  have h := DifferentialGeometry.Analysis.Parabolic.curvatureOperator_kernel_and_range_eq_of_constant_rank
    S.family.metric cov hcovmetric A hAspace q hArank hApos (fun _ _ => 0) hevol hs ht (x := x)
  rw [hA s hs x, hA t ht x] at h
  exact h


theorem exists_uhlenbeck_isometry_with_constant_curvatureOperator_kernel_and_range
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ F = 3)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (hreg : Ioo a b ⊆ D.regular)
    (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι₀ x).toContinuousLinearMap))
    (h₀ : ∀ x v w, (S.family.metric t₀).inner x (ι₀ x v) (ι₀ x w) = ⟪v, w⟫)
    (hR : ∀ t ∈ Ioo a b, ∀ x,
      (⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (q : ℕ) (hrank : ∀ t ∈ Ioo a b, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) = q) :
    ∃ ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x,
      (∀ x, ι t₀ x = ι₀ x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
        (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] E) p.2
          (E := fun y => V y →L[ℝ] TangentSpace I y)
          (ι p.1 p.2).toContinuousLinearMap) (Ioo a b ×ˢ (univ : Set M)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
        (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] F) p.2
          (E := fun y => TangentSpace I y →L[ℝ] V y)
          (ι p.1 p.2).symm.toContinuousLinearMap) (Ioo a b ×ˢ (univ : Set M)) ∧
      (∀ t ∈ Ioo a b, ∀ x v, HasDerivWithinAt (fun s => ι s x v)
        (ricciSharp (S.family.metric t) x (ι t x v)) (Ioo a b) t) ∧
      (∀ t ∈ Ioo a b, ∀ x v w,
        (S.family.metric t).inner x (ι t x v) (ι t x w) = ⟪v, w⟫) ∧
      letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
      let R := fun r y => exteriorPower.traceNormalizedCurvatureEndomorphism
        ((S.base.rm04 r y).compContinuousLinearMap (fun _ => (ι r y).toContinuousLinearMap))
        ((mem_algebraicCurvatureTensorSubmodule.mp
          (metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.base.metric r) y)).compContinuousLinearMap
            (ι r y).toContinuousLinearMap)
      ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, ∀ x,
        (R s x).ker = (R t x).ker ∧ (R s x).range = (R t x).range := by
  obtain ⟨ι, hinit, hι, hinv, hode, hmetric, -⟩ :=
    exists_uhlenbeck_isometry_with_traceNormalizedCurvatureEndomorphism_evolution
      (F := F) S hS hdim ordConnected_Ioo ht₀ hreg ι₀ hι₀ h₀
  refine ⟨ι, hinit, hι, hinv, (fun t ht x v => hode x v t ht), hmetric, ?_⟩
  dsimp only
  intro s hs t ht x
  exact traceNormalizedCurvatureEndomorphism_pullback_kernel_and_range_eq_of_constant_rank
    S hS hdim ι hreg hι hmetric (fun t ht x v => hode x v t ht) hR q hrank hs ht x

private theorem kernel_eq_of_continuousOn_constant_rank_and_interior
    {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : ℝ → W →L[ℝ] Z} {a b : ℝ} (hab : a < b)
    (hA : ContinuousOn A (Icc a b))
    (hrank : ∀ t ∈ Icc a b, Module.finrank ℝ (A t).range =
      Module.finrank ℝ (A a).range)
    (hinterior : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, (A s).ker = (A t).ker) :
    (A a).ker = (A b).ker := by
  let c := (a + b) / 2
  have hc : c ∈ Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hcle (r : ℝ) (hr : r ∈ Icc a b) : (A c).ker ≤ (A r).ker := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    have hzero : (Ioo a b).EqOn (fun t => A t v) (fun _ => (0 : Z)) := by
      intro t ht
      apply LinearMap.mem_ker.mp
      rw [← hinterior c hc t ht]
      exact hv
    have hzero' := hzero.of_subset_closure (hA.clm_apply continuousOn_const)
      continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo (ne_of_lt hab)])
    exact hzero' hr
  have hdim (r : ℝ) (hr : r ∈ Icc a b) :
      Module.finrank ℝ (A c).ker = Module.finrank ℝ (A r).ker := by
    have hcRank := hrank c ⟨hc.1.le, hc.2.le⟩
    have hrRank := hrank r hr
    have hcDim := (A c).toLinearMap.finrank_range_add_finrank_ker
    have hrDim := (A r).toLinearMap.finrank_range_add_finrank_ker
    omega
  have heq (r : ℝ) (hr : r ∈ Icc a b) : (A c).ker = (A r).ker :=
    Submodule.eq_of_le_of_finrank_eq (hcle r hr) (hdim r hr)
  exact (heq a ⟨le_rfl, hab.le⟩).symm.trans (heq b ⟨hab.le, le_rfl⟩)

theorem traceNormalizedCurvatureEndomorphism_pullback_kernel_and_range_eq_on_interval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ F = 3)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x)
    {J : Set ℝ} (hJ : J.OrdConnected) (hreg : J ⊆ D.regular)
    (hι : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] E) p.2
        (E := fun y => V y →L[ℝ] TangentSpace I y)
        (ι p.1 p.2).toContinuousLinearMap) (J ×ˢ (univ : Set M)))
    (hmetric : ∀ t ∈ J, ∀ x v w,
      (S.family.metric t).inner x (ι t x v) (ι t x w) = ⟪v, w⟫)
    (hode : ∀ t ∈ J, ∀ x v, HasDerivWithinAt (fun s => ι s x v)
      (ricciSharp (S.family.metric t) x (ι t x v)) J t)
    (hR : ∀ t ∈ J, ∀ x,
      (⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (q : ℕ) (hrank : ∀ t ∈ J, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) = q)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (x : M) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    let R := fun r y => exteriorPower.traceNormalizedCurvatureEndomorphism
      ((S.base.rm04 r y).compContinuousLinearMap (fun _ => (ι r y).toContinuousLinearMap))
      ((mem_algebraicCurvatureTensorSubmodule.mp
        (metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.base.metric r) y)).compContinuousLinearMap
          (ι r y).toContinuousLinearMap)
    (R s x).ker = (R t x).ker ∧ (R s x).range = (R t x).range := by
  dsimp only
  classical
  let _ : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let _ := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let _ := Bundle.ExteriorPower.fiberBundle F V 2
  let _ := Bundle.ExteriorPower.vector_bundle F V 2
  let R := fun r y => exteriorPower.traceNormalizedCurvatureEndomorphism
    ((S.base.rm04 r y).compContinuousLinearMap (fun _ => (ι r y).toContinuousLinearMap))
    ((mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.base.metric r) y)).compContinuousLinearMap
        (ι r y).toContinuousLinearMap)
  have hcont : ContinuousOn (fun r => R r x) J := by
    have hb := traceNormalizedCurvatureEndomorphism_pullback_continuousOn
      S hS ι (fun r hr => D.regular_subset (hreg hr)) hι.continuousOn
    have hslice := hb.comp (continuousOn_id.prodMk continuousOn_const)
      (fun r hr => ⟨hr, mem_univ x⟩)
    exact (totalSpaceMk_isInducing ((⋀[ℝ]^2 F) →L[ℝ] ⋀[ℝ]^2 F)
      (fun y => (⋀[ℝ]^2 (V y)) →L[ℝ] ⋀[ℝ]^2 (V y)) x).continuousOn_iff.mpr hslice
  have hArank : ∀ r ∈ J, Module.finrank ℝ (R r x).range = q := by
    intro r hr
    exact (traceNormalizedCurvatureEndomorphism_pullback_finrank_range
      ((VectorBundle.finrank_eq ℝ F V x).trans hdim) (S.family.metric r) x
      ⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩
      (ι r x) (hmetric r hr x)).trans (hrank r hr x)
  have hordered (a b : ℝ) (ha : a ∈ J) (hb : b ∈ J) (hab : a < b) :
      (R a x).ker = (R b x).ker := by
    have hcc := hJ.out ha hb
    have hoo : Ioo a b ⊆ J := Ioo_subset_Icc_self.trans hcc
    apply kernel_eq_of_continuousOn_constant_rank_and_interior hab (hcont.mono hcc)
    · intro r hr
      exact (hArank r (hcc hr)).trans (hArank a ha).symm
    · intro u hu v hv
      exact (traceNormalizedCurvatureEndomorphism_pullback_kernel_and_range_eq_of_constant_rank
        S hS hdim ι (hoo.trans hreg) (hι.mono (Set.prod_mono hoo Set.Subset.rfl))
        (fun r hr => hmetric r (hoo hr))
        (fun r hr x v => (hode r (hoo hr) x v).mono hoo)
        (fun r hr => hR r (hoo hr)) q (fun r hr => hrank r (hoo hr)) hu hv x).1
  have hker : (R s x).ker = (R t x).ker := by
    rcases lt_trichotomy s t with hst | rfl | hts
    · exact hordered s t hs ht hst
    · rfl
    · exact (hordered t s ht hs hts).symm
  refine ⟨hker, ?_⟩
  have hsSymm := exteriorPower.traceNormalizedCurvatureEndomorphism_isSymmetric
    ((S.base.rm04 s x).compContinuousLinearMap (fun _ => (ι s x).toContinuousLinearMap))
    ((mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.base.metric s) x)).compContinuousLinearMap
        (ι s x).toContinuousLinearMap)
  have htSymm := exteriorPower.traceNormalizedCurvatureEndomorphism_isSymmetric
    ((S.base.rm04 t x).compContinuousLinearMap (fun _ => (ι t x).toContinuousLinearMap))
    ((mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.base.metric t) x)).compContinuousLinearMap
        (ι t x).toContinuousLinearMap)
  have horth : (R s x).rangeᗮ = (R t x).rangeᗮ := by
    rw [hsSymm.orthogonal_range, htSymm.orthogonal_range]
    exact hker
  have horthorth := congrArg (fun K : Submodule ℝ (⋀[ℝ]^2 (V x)) => Kᗮ) horth
  simpa using horthorth

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureOperatorTimeInvariance.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/CurvatureNullity.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle (MetricFiberData)
open scoped Manifold ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem curvature_nullity_fixed_of_uhlenbeck_isometry
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    [IsContMDiffRiemannianBundle I ∞ F V]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ F = 3)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (hreg : Ioo a b ⊆ D.regular)
    (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι₀ x).toContinuousLinearMap))
    (h₀ : ∀ x v w, (S.family.metric t₀).inner x (ι₀ x v) (ι₀ x w) = ⟪v, w⟫)
    (hR : ∀ t ∈ Ioo a b, ∀ x,
      (⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (q : ℕ) (hrank : ∀ t ∈ Ioo a b, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) = q) :
    ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, ∀ x,
      let L := fun r => curvatureOperatorImageAnnihilatorAt (S.family.metric r) x
        ⟨metricRm04At (S.family.metric r) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩
      L s = L t ∧ ∀ v ∈ L s, ∀ w,
        (S.family.metric s).inner x v w = (S.family.metric t).inner x v w := by
  let _ : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  obtain ⟨ι, -, -, -, hode, hmetric, hfixed⟩ :=
    exists_uhlenbeck_isometry_with_constant_curvatureOperator_kernel_and_range
      (F := F) S hS hdim ht₀ hreg ι₀ hι₀ h₀ hR q hrank
  dsimp only at hfixed
  intro s hs t ht x
  let L := fun r => curvatureOperatorImageAnnihilatorAt (S.family.metric r) x
    ⟨metricRm04At (S.family.metric r) x,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩
  let R := fun r => exteriorPower.traceNormalizedCurvatureEndomorphism
    ((S.base.rm04 r x).compContinuousLinearMap (fun _ => (ι r x).toContinuousLinearMap))
    ((mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.base.metric r) x)).compContinuousLinearMap
        (ι r x).toContinuousLinearMap)
  have hiff (r : ℝ) (hr : r ∈ Ioo a b) (v : V x) :
      ι r x v ∈ L r ↔ v ∈ ContinuousAlternatingMap.contractionAnnihilator
        (Submodule.map (exteriorPower.musicalEquiv (E := V x) 2).toLinearMap (R r).range) := by
    exact mem_curvatureOperatorImageAnnihilatorAt_pullback_musical_iff
      ((VectorBundle.finrank_eq ℝ F V x).trans hdim) (S.family.metric r) x
      ⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩
      (ι r x) (hmetric r hr x) v
  have htransfer (u : ℝ) (hu : u ∈ Ioo a b) (v : TangentSpace I x) (hv : v ∈ L u) :
      ∀ r ∈ Ioo a b, v ∈ L r ∧ ∀ w,
        (S.family.metric u).inner x v w = (S.family.metric r).inner x v w := by
    let z := (ι u x).symm v
    have hmem (r : ℝ) (hr : r ∈ Ioo a b) : ι r x z ∈ L r := by
      apply (hiff r hr z).mpr
      have hz := (hiff u hu z).mp (by simpa [z] using hv)
      have heq : (R u).range = (R r).range := (hfixed u hu r hr x).2
      rwa [← heq]
    have hzero (r : ℝ) (hr : r ∈ Ioo a b) :
        ricciSharp (S.family.metric r) x (ι r x z) = 0 :=
      ricciSharp_eq_zero_of_mem_curvatureOperatorImageAnnihilatorAt
        (S.family.metric r) x (hmem r hr)
    have hc := uhlenbeck_section_eq_and_inner_eq_of_ricciSharp_eq_zero
      S hS ordConnected_Ioo hreg x (fun r => ι r x z)
      (fun r hr => hode r hr x z) hzero
    intro r hr
    have hvu : ι u x z = v := (ι u x).apply_symm_apply v
    have hvr : ι r x z = v := (hc.1 r hr u hu).trans hvu
    refine ⟨by simpa only [hvr] using hmem r hr, ?_⟩
    intro w
    simpa only [hvu, hvr] using hc.2 u hu r hr w
  refine ⟨le_antisymm (fun v hv => (htransfer s hs v hv t ht).1)
    (fun v hv => (htransfer t ht v hv s hs).1), ?_⟩
  intro v hv w
  exact (htransfer s hs v hv t ht).2 w

variable
  {F : Type*} [oldNorm : NormedAddCommGroup F] [oldSpace : NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

private theorem curvature_nullity_fixed_metric
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ F = 3)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (hreg : Ioo a b ⊆ D.regular)
    (h : ContMDiffRiemannianMetric I ∞ F V)
    (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι₀ x).toContinuousLinearMap))
    (h₀ : ∀ x v w, (S.family.metric t₀).inner x (ι₀ x v) (ι₀ x w) = h.inner x v w)
    (hR : ∀ t ∈ Ioo a b, ∀ x,
      (⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (q : ℕ) (hrank : ∀ t ∈ Ioo a b, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) = q) :
    ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, ∀ x,
      let L := fun r => curvatureOperatorImageAnnihilatorAt (S.family.metric r) x
        ⟨metricRm04At (S.family.metric r) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩
      L s = L t ∧ ∀ v ∈ L s, ∀ w,
        (S.family.metric s).inner x v w = (S.family.metric t).inner x v w := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  let sourceNorm : ∀ y, NormedAddCommGroup (V y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let : ∀ y, NormedAddCommGroup (V y) := sourceNorm
  let : ∀ y, SeminormedAddCommGroup (V y) := fun y => (sourceNorm y).toSeminormedAddCommGroup
  let : ∀ y, InnerProductSpace ℝ (V y) := fun y => Bundle.instInnerProductSpaceReal y
  let : IsContMDiffRiemannianBundle I ∞ F V := ⟨h.inner, h.contMDiff, fun _ _ _ => rfl⟩
  let m := MetricFiberData.ofFiniteDimensional F
  have hιwithin := fun y =>
    (contMDiffWithinAt_hom_totalSpace_domain_model_metric_iff
      (IA := I) (IB := I) (F := E) (V := TangentSpace I) (W := V) m
      (n := ∞) (f := fun z => TotalSpace.mk' (F →L[ℝ] E) z (ι₀ z).toContinuousLinearMap)
      (s := Set.univ) (x := y)).mpr ((hι₀ y).contMDiffWithinAt (s := Set.univ))
  let vb := vector_bundle_model_metric (V := V) m
  let svb := contMDiffVectorBundle_model_metric (IB := I) (V := V) (n := ∞) m
  let rm := isContMDiffRiemannianBundle_model_metric (IB := I) (V := V) (n := ∞) m
  let : NormedAddCommGroup F := m.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ F := @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ F := oldSpace
              infer_instance) _ _ m
  let : VectorBundle ℝ F V := vb
  let : ContMDiffVectorBundle ∞ F V I := svb
  let : IsContMDiffRiemannianBundle I ∞ F V := rm
  have hιnew : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] E) y (ι₀ y).toContinuousLinearMap) :=
    fun y => contMDiffWithinAt_univ.mp (hιwithin y)
  exact curvature_nullity_fixed_of_uhlenbeck_isometry (F := F) (V := V)
    S hS hdim ht₀ hreg ι₀ hιnew h₀ hR q hrank

theorem curvatureOperatorImageAnnihilatorAt_eq_and_inner_eq_of_constant_rank
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3)
    {a b s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hreg : Ioo a b ⊆ D.regular)
    (hR : ∀ r ∈ Ioo a b, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (q : ℕ) (hrank : ∀ r ∈ Ioo a b, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric r) x
        ⟨metricRm04At (S.family.metric r) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩) = q)
    (x : M) :
    let L := fun r => curvatureOperatorImageAnnihilatorAt (S.family.metric r) x
      ⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩
    L s = L t ∧ ∀ v ∈ L s, ∀ w,
      (S.family.metric s).inner x v w = (S.family.metric t).inner x v w := by
  exact curvature_nullity_fixed_metric (F := E) (V := TangentSpace I) S hS hdim hs hreg
    (S.family.metric s) (fun y => ContinuousLinearEquiv.refl ℝ (TangentSpace I y))
    (show ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y : M => TotalSpace.mk' (E →L[ℝ] E) y
        (ContinuousLinearMap.id ℝ (TangentSpace I y))) from
      (contMDiff_id : ContMDiff I I ∞ (fun y : M => y)).clm_bundle_id)
    (fun _ _ _ => rfl) hR q hrank s hs t ht x


omit [I.Boundaryless] in
private theorem tensor04StdAt_continuousAt_of_solution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) (x : M) (a b v w : TangentSpace I x) :
    ContinuousAt (fun r => tensor04StandardAt (metricRm04At (S.family.metric r) x) a b v w) t := by
  have hc : ContinuousOn
      (fun r => tensor04StandardAt (metricRm04At (S.family.metric r) x) a b v w) D.carrier := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hS.rm04Cont.eval_continuous (P := D.carrier) continuous_subtype_val
      (fun r => r.property) continuous_const (fun _ => continuous_const)
  exact (hc t (D.regular_subset ht)).continuousAt
    (Filter.mem_of_superset (D.regular_isOpen.mem_nhds ht) D.regular_subset)

private theorem curvature_nullity_fixed_between_endpoints
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (hR : ∀ r ∈ Icc a b, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hrank : ∀ r ∈ Icc a b, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric r) x
        ⟨metricRm04At (S.family.metric r) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩) = 1)
    (x : M) :
    let L := fun r => curvatureOperatorImageAnnihilatorAt (S.family.metric r) x
      ⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩
    L a = L b ∧ ∀ v ∈ L a, ∀ w,
      (S.family.metric a).inner x v w = (S.family.metric b).inner x v w := by
  let L := fun r => curvatureOperatorImageAnnihilatorAt (S.family.metric r) x
    ⟨metricRm04At (S.family.metric r) x,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hc : c ∈ Ioo a b := ⟨hac, hcb⟩
  have hfixed (r : ℝ) (hr : r ∈ Ioo a b) : L c = L r ∧ ∀ v ∈ L c, ∀ w,
      (S.family.metric c).inner x v w = (S.family.metric r).inner x v w :=
    curvatureOperatorImageAnnihilatorAt_eq_and_inner_eq_of_constant_rank S hS hdim hc hr
      (Ioo_subset_Icc_self.trans hreg) (fun r hr => hR r (Ioo_subset_Icc_self hr))
      1 (fun r hr => hrank r (Ioo_subset_Icc_self hr)) x
  have hmem_end (r : ℝ) (hr : r ∈ Icc a b) : L c ≤ L r := by
    intro v hv
    apply (mem_curvatureOperatorImageAnnihilatorAt_iff_tensor04StandardAt_eq_zero
      (S.family.metric r) x _ v).mpr
    intro u w z
    apply (tensor04StdAt_continuousAt_of_solution S hS (hreg hr) x u w v z).continuousWithinAt.eq_const_of_mem_closure
    · rw [closure_Ioo hab.ne]
      exact hr
    · intro y hy
      exact tensor04StdAt_eq_zero_of_mem_curvatureOperatorImageAnnihilatorAt
        (S.family.metric y) x _ ((hfixed y hy).1 ▸ hv) u w z
  have heq_end (r : ℝ) (hr : r ∈ Icc a b) : L c = L r :=
    Submodule.eq_of_le_of_finrank_eq (hmem_end r hr)
      ((curvatureOperatorImageAnnihilatorAt_finrank hdim (S.family.metric c) x _
        (hrank c ⟨hac.le, hcb.le⟩ x)).trans
          (curvatureOperatorImageAnnihilatorAt_finrank hdim (S.family.metric r) x _
            (hrank r hr x)).symm)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  refine ⟨(heq_end a ha).symm.trans (heq_end b hb), ?_⟩
  intro v hv w
  have hvc : v ∈ L c := (heq_end a ha).symm ▸ hv
  have hinner_end (r : ℝ) (hr : r ∈ Icc a b) :
      (S.family.metric r).inner x v w = (S.family.metric c).inner x v w := by
    apply (metricDerivAt S hS ⟨r, hreg hr⟩ x v w).continuousAt.continuousWithinAt.eq_const_of_mem_closure
    · rw [closure_Ioo hab.ne]
      exact hr
    · intro y hy
      exact ((hfixed y hy).2 v hvc w).symm
  exact (hinner_end a ha).trans (hinner_end b hb).symm

theorem curvatureOperatorImageAnnihilatorAt_eq_and_inner_eq_of_rank_one_on_interval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3)
    {J : Set ℝ} (hJ : J.OrdConnected) (hreg : J ⊆ D.regular)
    (hR : ∀ r ∈ J, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hrank : ∀ r ∈ J, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric r) x
        ⟨metricRm04At (S.family.metric r) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩) = 1)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (x : M) :
    let L := fun r => curvatureOperatorImageAnnihilatorAt (S.family.metric r) x
      ⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩
    L s = L t ∧ ∀ v ∈ L s, ∀ w,
      (S.family.metric s).inner x v w = (S.family.metric t).inner x v w := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hsub := hJ.out hs ht
    exact curvature_nullity_fixed_between_endpoints S hS hdim hst (hsub.trans hreg)
      (fun r hr => hR r (hsub hr)) (fun r hr => hrank r (hsub hr)) x
  · exact ⟨rfl, fun _ _ _ => rfl⟩
  · have hsub := hJ.out ht hs
    obtain ⟨heq, hinner⟩ := curvature_nullity_fixed_between_endpoints S hS hdim hts
      (hsub.trans hreg) (fun r hr => hR r (hsub hr)) (fun r hr => hrank r (hsub hr)) x
    refine ⟨heq.symm, ?_⟩
    intro v hv w
    exact (hinner v (heq.symm ▸ hv) w).symm

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/CurvatureNullity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/GlobalCurvatureLine.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_global_parallel_unit_section_of_curvatureOperatorImage_rank_eq_one
    [SimplyConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3)
    {U : Set ℝ} (hU : IsOpen U) (hreg : U ⊆ D.regular)
    {J : Set ℝ} (hJ : J.OrdConnected) (hJsub : J ⊆ U)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hR : ∀ t ∈ U, ∀ x,
      (⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hrank : ∀ t ∈ J, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) = 1) :
    ∃ s : Cₛ^∞⟮I; E, TangentSpace I⟯,
      (∀ t ∈ J, ∀ x, s x ∈ curvatureOperatorImageAnnihilatorAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) ∧
      (∀ t ∈ J, ∀ x, (S.family.metric t).inner x (s x) (s x) = 1) ∧
      (∀ t ∈ J, ∀ x, ∀ v : TangentSpace I x,
        (LeviCivita (S.family.metric t)) s x v = 0) ∧
      ∀ t ∈ J, ∀ x, ∀ v : TangentSpace I x,
        (S.family.metric t).inner x (s x) v = (S.family.metric t₀).inner x (s x) v := by
  have hregJ : J ⊆ D.regular := hJsub.trans hreg
  have hRJ r (hr : r ∈ J) := hR r (hJsub hr)
  have hkernel r (hr : r ∈ J) :
      IsParallelContinuousAlternatingSubmoduleFamily (S.family.metric r)
        (fun x => curvatureOperatorKernelAt (S.family.metric r) x
          ⟨metricRm04At (S.family.metric r) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩) := by
    obtain ⟨a, b, hrange, hab⟩ :=
      (mem_nhds_iff_exists_Ioo_subset).mp (hU.mem_nhds (hJsub hr))
    obtain ⟨c, hac, hcr⟩ := exists_between hrange.1
    have hrb : r < b := hrange.2
    have hsub : Icc c r ⊆ U := fun q hq =>
      hab ⟨hac.trans_le hq.1, hq.2.trans_lt hrb⟩
    exact curvatureOperatorKernelAt_parallel_at_later_time S hS hdim hcr
      (hsub.trans hreg) (fun q hq => hR q (hsub hq))
  obtain ⟨s, hmem, hunit, hparallel, hdual⟩ :=
    exists_common_global_parallel_unit_section_of_curvatureOperatorImageAnnihilator_eq
      (fun r : J => S.family.metric r.1) ⟨t₀, ht₀⟩ hdim
      (fun r => hrank r.1 r.2) (fun r => hkernel r.1 r.2)
      (fun r x => (curvatureOperatorImageAnnihilatorAt_eq_and_inner_eq_of_rank_one_on_interval
        S hS hdim hJ hregJ hRJ hrank r.2 ht₀ x).1)
      (fun r x v hv w => (curvatureOperatorImageAnnihilatorAt_eq_and_inner_eq_of_rank_one_on_interval
        S hS hdim hJ hregJ hRJ hrank ht₀ r.2 x).2 v hv w |>.symm)
  exact ⟨s, (fun t ht => hmem ⟨t, ht⟩), (fun t ht => hunit ⟨t, ht⟩),
    (fun t ht => hparallel ⟨t, ht⟩), (fun t ht => hdual ⟨t, ht⟩)⟩

theorem exists_global_parallel_unit_section_on_interval_of_curvatureOperatorImage_rank_eq_one
    [SimplyConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3)
    {α β : ℝ} (hreg : Ioo α β ⊆ D.regular)
    {J : Set ℝ} (hJ : J.OrdConnected) (hJsub : J ⊆ Ioo α β)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hR : ∀ t ∈ Ioo α β, ∀ x,
      (⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hrank : ∀ t ∈ J, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) = 1) :
    ∃ s : Cₛ^∞⟮I; E, TangentSpace I⟯,
      (∀ t ∈ J, ∀ x, s x ∈ curvatureOperatorImageAnnihilatorAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) ∧
      (∀ t ∈ J, ∀ x, (S.family.metric t).inner x (s x) (s x) = 1) ∧
      (∀ t ∈ J, ∀ x, ∀ v : TangentSpace I x,
        (LeviCivita (S.family.metric t)) s x v = 0) ∧
      ∀ t ∈ J, ∀ x, ∀ v : TangentSpace I x,
        (S.family.metric t).inner x (s x) v = (S.family.metric t₀).inner x (s x) v := by
  exact exists_global_parallel_unit_section_of_curvatureOperatorImage_rank_eq_one
    S hS hdim isOpen_Ioo hreg hJ hJsub ht₀ hR hrank

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/GlobalCurvatureLine.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/GlobalCurvatureProduct.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

universe uH uM

variable {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
  [I.Boundaryless] {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M]

theorem exists_global_product_of_curvatureOperatorImage_rank_eq_one
    [SimplyConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {U : Set ℝ} (hU : IsOpen U) (hreg : U ⊆ D.regular)
    {J : Set ℝ} (hJ : J.OrdConnected) (hJsub : J ⊆ U)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hg : RiemannianMetricComplete (I := I) (S.family.metric t₀))
    (hR : ∀ t ∈ U, ∀ x,
      (⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hrank : ∀ t ∈ J, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) = 1) :
    ∃ (N : Type uM) (_ : TopologicalSpace N)
      (hcs : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) N),
      let _ := hcs
      ∃ hmanifold : IsManifold
          𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) ∞ N,
        let _ := hmanifold
        ∃ ht2 : T2Space N,
          let _ := ht2
          ∃ hσ : SigmaCompactSpace N,
            let _ := hσ
            ∃ (h : ℝ → SmoothRiemannianMetric
                𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) N)
              (F : Diffeomorph
                ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod
                  𝓘(ℝ, ℝ)) I (N × ℝ) M ∞),
              ConnectedSpace N ∧ SimplyConnectedSpace N ∧
              (∀ t ∈ J, RiemannianMetricComplete (I := I) (S.family.metric t) →
                RiemannianMetricComplete
                  (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)) (h t)) ∧
              ∀ t ∈ J, Diffeomorph.pullbackMetricCross (S.family.metric t) F =
                (h t).prod (euclideanMetric (E := ℝ)) := by
  have hdim : Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) = 3 := by
    simp [DifferentialGeometry.Topology.Morse.MorseModel]
  obtain ⟨s, -, hunit, hparallel, hdual⟩ :=
    exists_global_parallel_unit_section_of_curvatureOperatorImage_rank_eq_one
      S hS hdim hU hreg hJ hJsub ht₀ hR hrank
  obtain ⟨N, htop, hcs, hmanifold, ht2, hσ, h, F, hconn, hsimply, hcomp, hprod, -, -⟩ :=
    exists_global_product_metric_family_from_common_parallel_unit_section (m := 2)
      (fun t : J => S.family.metric t.1) ⟨t₀, ht₀⟩ hg s
      (hunit t₀ ht₀) (fun t => hparallel t.1 t.2) (fun t => hdual t.1 t.2)
  let _ := htop
  let _ := hcs
  let _ := hmanifold
  let _ := ht2
  let _ := hσ
  classical
  let h' : ℝ → SmoothRiemannianMetric
      𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) N :=
    fun t => if ht : t ∈ J then h ⟨t, ht⟩ else h ⟨t₀, ht₀⟩
  refine ⟨N, htop, hcs, hmanifold, ht2, hσ, h', F, hconn, hsimply, ?_, ?_⟩
  · intro t ht hc
    simpa only [h', dite_eq_left ht] using hcomp ⟨t, ht⟩ hc
  · intro t ht
    simpa only [h', dite_eq_left ht] using hprod ⟨t, ht⟩

theorem exists_global_product_on_interval_of_curvatureOperatorImage_rank_eq_one
    [SimplyConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {α β : ℝ} (hreg : Ioo α β ⊆ D.regular)
    {J : Set ℝ} (hJ : J.OrdConnected) (hJsub : J ⊆ Ioo α β)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hg : RiemannianMetricComplete (I := I) (S.family.metric t₀))
    (hR : ∀ t ∈ Ioo α β, ∀ x,
      (⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hrank : ∀ t ∈ J, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) = 1) :
    ∃ (N : Type uM) (_ : TopologicalSpace N)
      (hcs : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) N),
      let _ := hcs
      ∃ hmanifold : IsManifold
          𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) ∞ N,
        let _ := hmanifold
        ∃ ht2 : T2Space N,
          let _ := ht2
          ∃ hσ : SigmaCompactSpace N,
            let _ := hσ
            ∃ (h : ℝ → SmoothRiemannianMetric
                𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) N)
              (F : Diffeomorph
                ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod
                  𝓘(ℝ, ℝ)) I (N × ℝ) M ∞),
              ConnectedSpace N ∧ SimplyConnectedSpace N ∧
              (∀ t ∈ J, RiemannianMetricComplete (I := I) (S.family.metric t) →
                RiemannianMetricComplete
                  (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)) (h t)) ∧
              ∀ t ∈ J, Diffeomorph.pullbackMetricCross (S.family.metric t) F =
                (h t).prod (euclideanMetric (E := ℝ)) := by
  exact exists_global_product_of_curvatureOperatorImage_rank_eq_one
    S hS isOpen_Ioo hreg hJ hJsub ht₀ hg hR hrank

end DifferentialGeometry.PDE.RicciFlow

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

universe uH uM

variable {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
  [I.Boundaryless] {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [SimplyConnectedSpace M]

theorem exists_global_product_on_Icc_of_curvatureOperatorImage_rank_eq_one
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ}
    (hcar : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hg : RiemannianMetricComplete (S.family.metric t₀))
    (hR : ∀ t ∈ Ioo a b, ∀ x,
      metricAlgebraicCurvatureTensorAt (S.family.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hrank : ∀ t ∈ Ioo a b, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.family.metric t) x)) = 1) :
    ∃ (N : Type uM) (_ : TopologicalSpace N)
      (hcs : ChartedSpace (DifferentialGeometry.Topology.Morse.MorseModel 2) N),
      let _ := hcs
      ∃ hmanifold : IsManifold
          𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) ∞ N,
        let _ := hmanifold
        ∃ ht2 : T2Space N,
          let _ := ht2
          ∃ hσ : SigmaCompactSpace N,
            let _ := hσ
            ∃ (h : ℝ → SmoothRiemannianMetric
                𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2) N)
              (Phi : Diffeomorph
                ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel 2)).prod
                  𝓘(ℝ, ℝ)) I (N × ℝ) M ∞),
              ConnectedSpace N ∧ SimplyConnectedSpace N ∧
              (∀ t ∈ Icc a b, Diffeomorph.pullbackMetricCross (S.family.metric t) Phi =
                (h t).prod (euclideanMetric (E := ℝ))) := by
  obtain ⟨N, htop, hcs, hman, ht2, hσ, h, Phi, hconn, hsimply, _, hprod⟩ :=
    exists_global_product_of_curvatureOperatorImage_rank_eq_one S hS isOpen_Ioo hreg
      ordConnected_Ioo Subset.rfl ht₀ hg hR hrank
  let _ := htop
  let _ := hcs
  let _ := hman
  let _ := ht2
  let _ := hσ
  have hlocal (t : ℝ) (ht : t ∈ Ioo a b) :
      localPullMetric (S.family.metric t) Phi Phi.isLocalDiffeomorph =
        (h t).prod (euclideanMetric (E := ℝ)) := by
    rw [← Diffeomorph.pullbackMetricCross_eq_localPullMetric]
    exact hprod t ht
  obtain ⟨k, _, _, hk⟩ := exists_metric_prod_eq_on_closure_of_localPullMetric
    S.family.metric h (fun _ => euclideanMetric (E := ℝ)) Phi Phi.isLocalDiffeomorph
    (0 : ℝ) (show Icc a b ⊆ closure (Ioo a b) by rw [closure_Ioo (ht₀.1.trans ht₀.2).ne])
    (fun t ht x u v => (hS.smoothMetric.coeff_cont x u v t (hcar ht)).mono
      (Ioo_subset_Icc_self.trans hcar))
    (fun _ _ _ _ _ => continuousWithinAt_const) hlocal
  refine ⟨N, htop, hcs, hman, ht2, hσ, k, Phi, hconn, hsimply, ?_⟩
  intro t ht
  rw [Diffeomorph.pullbackMetricCross_eq_localPullMetric]
  exact hk t ht

end DifferentialGeometry.PDE.RicciFlow
end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/GlobalCurvatureProduct.lean ======
