-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/MetricFamily.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/SmoothAttainment.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/MetricAction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistorySurvivorAction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Submission.DG.Geometry.Curvature.Metric.Defs
import Submission.DG.Geometry.Metric.CurveSpeedCalculus
import Submission.DG.Analysis.Integration.Measure.Riemannian.Invariance
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.LocallyConstant.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Minimizer.Domain
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.SmoothExtension
import Submission.DG.Topology.Manifold.ZeroDimensional
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFlow
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.LocalPullback
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.CarrierBaseTime

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/MetricFamily.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry (SmoothRiemannianMetric)

universe u

noncomputable def reducedAction {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ M]
    (g : ℝ → SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (t₀ : ℝ) (τ : ℝ) (γ : ℝ → M) : ℝ :=
  ∫ s in (0 : ℝ)..τ,
    Real.sqrt s *
      (metricScalarAt (g (t₀ - s)) (γ s) +
        DifferentialGeometry.Geometry.riemannianCurveSpeed (g (t₀ - s)) γ s ^ 2)

noncomputable def reducedLength {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ M]
    (g : ℝ → SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (t₀ : ℝ)
    (admissible : (ℝ → M) → Prop) (p : M) (τ : ℝ) (x : M) : ℝ :=
  sInf {r : ℝ | ∃ γ : ℝ → M,
    admissible γ ∧ γ 0 = p ∧ γ τ = x ∧ reducedAction g t₀ τ γ = r}

noncomputable def reducedVolume {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (t₀ : ℝ)
    (admissible : (ℝ → M) → Prop) (p : M) (τ : ℝ) (V : Set M) : ℝ≥0∞ :=
  ∫⁻ x in V, ENNReal.ofReal
    ((4 * Real.pi * τ) ^ (-(3 / 2 : ℝ)) *
      Real.exp (-(reducedLength g t₀ admissible p τ x) / (2 * Real.sqrt τ)))
    ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) (M := M)
      (g (t₀ - τ)))

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/MetricFamily.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/SmoothAttainment.lean ======
section


noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval}

theorem exists_contMDiff_lCost_minimizer
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T τ : ℝ) (hτ : 0 < τ) (hreg : Icc (T - τ) T ⊆ D.regular)
    (x y : M) (α₀ : ℝ → M) (hα₀ : ContMDiff 𝓘(ℝ, ℝ) I 1 α₀)
    (h₀ : α₀ 0 = x) (h₁ : α₀ (Real.sqrt τ) = y) :
    ∃ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ α ∧ α 0 = x ∧ α (Real.sqrt τ) = y ∧
      lLength S T (squareRootReparametrization α) 0 τ = lCost S T x y τ := by
  by_cases hdim : Module.finrank ℝ E = 0
  · let _ : DiscreteTopology M := DifferentialGeometry.discrete_topology_of_finrank_eq_zero I hdim
    have hconst (β : ℝ → M) (hβ : ContMDiff 𝓘(ℝ, ℝ) I 1 β) (hβ0 : β 0 = x) : β = fun _ => x := by
      funext t
      exact ((IsLocallyConstant.iff_continuous β).mpr hβ.continuous).apply_eq_of_preconnectedSpace t 0 |>.trans hβ0
    have hy : y = x := h₁.symm.trans (congrFun (hconst α₀ hα₀ h₀) (Real.sqrt τ))
    let α : ℝ → M := fun _ => x
    refine ⟨α,contMDiff_const,rfl,hy.symm,?_⟩
    unfold lCost
    have hset : {r : ℝ | ∃ β : ℝ → M,
        ContMDiff 𝓘(ℝ, ℝ) I 1 β ∧ β 0 = x ∧ β (Real.sqrt τ) = y ∧
          lLength S T (squareRootReparametrization β) 0 τ = r} =
        {lLength S T (squareRootReparametrization α) 0 τ} := by
      ext r
      constructor
      · rintro ⟨β,hβ,hβ0,_,hr⟩
        rw [hconst β hβ hβ0] at hr
        exact hr.symm
      · intro hr
        exact ⟨α,contMDiff_const,rfl,hy.symm,hr.symm⟩
    rw [hset,csInf_singleton]
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  have hback (s : ℝ) (hs : s ∈ Icc (0:ℝ) (Real.sqrt τ)) : T-s^2 ∈ Icc (T - τ) T := by
    have hsq : s^2 ≤ τ := (sq_le_sq₀ hs.1 (Real.sqrt_nonneg τ)).mpr hs.2 |>.trans_eq (Real.sq_sqrt hτ.le)
    exact ⟨by linarith,by linarith [sq_nonneg s]⟩
  obtain ⟨Z,hmin,hend⟩ := exists_lMinimizingVector S hS T (T - τ) T τ hτ
    (hreg.trans D.regular_subset) hback x y α₀ hα₀ h₀ h₁
    (fun s hs => hreg (hback s hs))
  obtain ⟨hdom,hcost⟩ := (mem_lMinDomain S T x Z τ).mp hmin
  obtain ⟨_,_,hroot⟩ := (mem_lExpPosDom S T x Z τ).mp hdom
  obtain ⟨ρ,hρ,hρid,_,hρrange⟩ := exists_lRegularizedDomain_smoothClamp S T x Z
    (Real.sqrt_pos.mpr hτ) hroot
  let α : ℝ → M := fun s => lRegularizedCurve S T x Z (ρ s)
  have hα : ContMDiff 𝓘(ℝ, ℝ) I ∞ α := by
    rw [← contMDiffOn_univ]
    exact (lRegularizedCurve_smoothOn S hS T x).comp
      (contMDiff_const.prodMk hρ.contMDiff).contMDiffOn (fun s _ => hρrange s)
  have hαeq : EqOn α (lRegularizedCurve S T x Z) (Icc (0:ℝ) (Real.sqrt τ)) := by
    intro s hs
    exact congrArg (lRegularizedCurve S T x Z) (hρid hs)
  have hα0 : α 0 = x := (hαeq ⟨le_rfl,Real.sqrt_nonneg τ⟩).trans (lRegularizedCurve_zero S T x Z)
  have hα1 : α (Real.sqrt τ) = y := (hαeq ⟨Real.sqrt_nonneg τ,le_rfl⟩).trans hend
  refine ⟨α,hα,hα0,hα1,?_⟩
  rw [lLength_squareRootReparametrization_eq_lRegularizedAction S T α τ hτ.le]
  have heq : lRegularizedAction S T α 0 (Real.sqrt τ) =
      lRegularizedAction S T (lRegularizedCurve S T x Z) 0 (Real.sqrt τ) := by
    apply lRegularizedAction_congr
    intro s hs
    have hs' : s ∈ Ioo (0:ℝ) (Real.sqrt τ) := by
      simpa only [uIoo_of_le (Real.sqrt_nonneg τ)] using hs
    exact hαeq ⟨hs'.1.le,hs'.2.le⟩
  rw [heq,← lLength_squareRootReparametrization_eq_lRegularizedAction S T (lRegularizedCurve S T x Z) τ hτ.le]
  exact hcost.trans (congrArg (fun z => lCost S T x z τ) hend)

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/SmoothAttainment.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/MetricAction.lean ======
section


noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ M]

theorem reducedAction_eq_lLength {D : RealTimeInterval}
    (S : SolutionOn (I := (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) (M := M) D) (T τ : ℝ) (γ : ℝ → M) :
    reducedAction S.base.metric T τ γ = lLength S T γ 0 τ := by
  unfold reducedAction lLength lDensity lSpeedSq lVelocity
  congr 1
  funext s
  change Real.sqrt s * (_ + Real.sqrt _ ^ 2) = _
  rw [Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg _ _ _)]
  rfl

def isRegularizedAdmissible (γ : ℝ → M) : Prop :=
  ∃ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 1 α ∧ squareRootReparametrization α = γ

theorem reducedLength_eq_lCost {D : RealTimeInterval}
    (S : SolutionOn (I := (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) (M := M) D) (T τ : ℝ) (x y : M) :
    reducedLength S.base.metric T isRegularizedAdmissible x τ y = lCost S T x y τ := by
  unfold reducedLength lCost
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨γ,⟨α,hα,rfl⟩,h0,h1,hr⟩
    refine ⟨α,hα,?_,h1,?_⟩
    · simpa only [squareRootReparametrization,Real.sqrt_zero] using h0
    · rwa [reducedAction_eq_lLength] at hr
  · rintro ⟨α,hα,h0,h1,hr⟩
    refine ⟨squareRootReparametrization α,⟨α,hα,rfl⟩,?_,h1,?_⟩
    · simpa only [squareRootReparametrization,Real.sqrt_zero] using h0
    · rwa [reducedAction_eq_lLength]

variable [T2Space M] [CompactSpace M]

theorem exists_reducedAction_minimizer_of_regular_interval {D : RealTimeInterval}
    (S : SolutionOn (I := (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) (M := M) D) (hS : IsSolutionOn S)
    (T τ : ℝ) (hτ : 0 < τ) (hreg : Icc (T - τ) T ⊆ D.regular)
    (x y : M) (α₀ : ℝ → M) (hα₀ : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 1 α₀)
    (h₀ : α₀ 0 = x) (h₁ : α₀ (Real.sqrt τ) = y) :
    ∃ α : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ α ∧ α 0 = x ∧ α (Real.sqrt τ) = y ∧
      isRegularizedAdmissible (squareRootReparametrization α) ∧
      reducedAction S.base.metric T τ (squareRootReparametrization α) =
        reducedLength S.base.metric T isRegularizedAdmissible x τ y := by
  obtain ⟨α,hα,h0,h1,hmin⟩ := exists_contMDiff_lCost_minimizer S hS T τ hτ hreg x y α₀ hα₀ h₀ h₁
  refine ⟨α,hα,h0,h1,⟨α,hα.of_le (by simp),rfl⟩,?_⟩
  rw [reducedAction_eq_lLength,reducedLength_eq_lCost]
  exact hmin

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/MetricAction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistorySurvivorAction.lean ======
section


noncomputable section

open Set Manifold MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman

universe u

private theorem intervalIntegrable_lRegularizedLagrangian
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] {D : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := M) D) (hS : IsSolutionOn S)
    (T a b : ℝ) (α : ℝ → M) (hα : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 α)
    (hcarrier : ∀ s ∈ uIcc a b, T - s ^ 2 ∈ D.carrier) :
    IntervalIntegrable (lRegularizedLagrangian S T α) volume a b := by
  have hmap : ContinuousOn (fun s : ℝ => (T, s)) (uIcc a b) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hmaps : MapsTo (fun s : ℝ => (T, s)) (uIcc a b)
      {q : ℝ × ℝ | q.1 - q.2 ^ 2 ∈ D.carrier} := hcarrier
  have hc : ContinuousOn (lRegularizedLagrangian S T α) (uIcc a b) :=
    (lRegularizedLagrangian_continuousOn_carrier (I := ThreeModel) (M := M) (D := D)
      S hS α hα).comp (f := fun s : ℝ => (T, s)) hmap hmaps
  exact ContinuousOn.intervalIntegrable (μ := volume) hc

variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)

theorem backwardSurvivorSlabMetric_before
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last)
    {t : ℝ} (ht : t < H.time i.succ) :
    H.backwardSurvivorSlabMetric first last hle i hf hl t =
      localPullMetric ((H.event i).incoming.flow.base.metric t)
        (H.backwardSurvivorMap first last hle i.castSucc hf (i.castSucc_lt_succ.le.trans hl))
        (H.backwardSurvivorMap_isLocalDiffeomorph first last hle i.castSucc hf
          (i.castSucc_lt_succ.le.trans hl)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [H.backwardSurvivorSlabMetric_inner,
    (H.event i).terminal.extendedMetric_before ht,
    SmoothRiemannianMetric.restrictOpen_inner, localPullMetric_inner]
  have hd := DifferentialGeometry.mfderiv_subtypeVal_comp (I := ThreeModel) (J := ThreeModel)
    (H.backwardSurvivorTerminalMap first last hle i hf hl) x
  change mfderiv ThreeModel ThreeModel
      (H.backwardSurvivorMap first last hle i.castSucc hf (i.castSucc_lt_succ.le.trans hl)) x =
      mfderiv ThreeModel ThreeModel
        (H.backwardSurvivorTerminalMap first last hle i hf hl) x at hd
  rw [hd]
  rfl

theorem lRegularizedLagrangian_backwardSurvivorMap
    {D : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := H.backwardSurvivorDomain first last hle) D)
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last)
    (hmetric : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      S.base.metric t = H.backwardSurvivorSlabMetric first last hle i hf hl t)
    (T : ℝ) {α : ℝ → H.backwardSurvivorDomain first last hle} {s : ℝ}
    (hα : MDifferentiableAt 𝓘(ℝ, ℝ) ThreeModel α s)
    (hs : T - s ^ 2 ∈ Ico (H.time i.castSucc) (H.time i.succ)) :
    lRegularizedLagrangian S T α s =
      lRegularizedLagrangian (H.event i).incoming.flow T
        (H.backwardSurvivorMap first last hle i.castSucc hf
          (i.castSucc_lt_succ.le.trans hl) ∘ α) s := by
  let p := H.backwardSurvivorMap first last hle i.castSucc hf (i.castSucc_lt_succ.le.trans hl)
  let hp := H.backwardSurvivorMap_isLocalDiffeomorph first last hle i.castSucc hf
    (i.castSucc_lt_succ.le.trans hl)
  have hm : S.base.metric (T - s ^ 2) =
      ((H.event i).incoming.flow.localPullback p hp).base.metric (T - s ^ 2) :=
    (hmetric _ ⟨hs.1, hs.2.le⟩).trans
      (H.backwardSurvivorSlabMetric_before first last hle i hf hl hs.2)
  calc
    _ = lRegularizedLagrangian ((H.event i).incoming.flow.localPullback p hp) T α s := by
      unfold lRegularizedLagrangian SolutionOn.scalar SolutionFamily.scalar
      rw [hm]
    _ = _ := lRegularizedLagrangian_localPullback (H.event i).incoming.flow p hp T hα

theorem lRegularizedAction_backwardSurvivorMap
    {D : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := H.backwardSurvivorDomain first last hle) D)
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last)
    (hmetric : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      S.base.metric t = H.backwardSurvivorSlabMetric first last hle i hf hl t)
    (T : ℝ) {α : ℝ → H.backwardSurvivorDomain first last hle}
    (a b : ℝ) (hα : ∀ s ∈ uIoo a b, MDifferentiableAt 𝓘(ℝ, ℝ) ThreeModel α s)
    (hslab : ∀ s ∈ uIoo a b, T - s ^ 2 ∈ Ico (H.time i.castSucc) (H.time i.succ)) :
    lRegularizedAction S T α a b =
      lRegularizedAction (H.event i).incoming.flow T
        (H.backwardSurvivorMap first last hle i.castSucc hf
          (i.castSucc_lt_succ.le.trans hl) ∘ α) a b := by
  unfold lRegularizedAction
  apply intervalIntegral.integral_congr_uIoo
  intro s hs
  exact H.lRegularizedLagrangian_backwardSurvivorMap first last hle S i hf hl hmetric T
    (hα s hs) (hslab s hs)

theorem sum_lRegularizedAction_backwardSurvivorMap
    {D : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := H.backwardSurvivorDomain first last hle) D)
    (hS : IsSolutionOn S) (T : ℝ)
    (α : ℝ → H.backwardSurvivorDomain first last hle)
    (hα : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 α)
    {n : ℕ} (t : ℕ → ℝ) (event : Fin n → Fin H.eventCount)
    (hf : ∀ k, first ≤ (event k).castSucc) (hl : ∀ k, (event k).succ ≤ last)
    (hmetric : ∀ k, ∀ u ∈ Icc (H.time (event k).castSucc) (H.time (event k).succ),
      S.base.metric u = H.backwardSurvivorSlabMetric first last hle (event k) (hf k) (hl k) u)
    (hslab : ∀ k : Fin n, ∀ s ∈ uIoo (t k.val) (t (k.val + 1)),
      T - s ^ 2 ∈ Ico (H.time (event k).castSucc) (H.time (event k).succ))
    (hcarrier : ∀ k < n, ∀ s ∈ uIcc (t k) (t (k + 1)), T - s ^ 2 ∈ D.carrier) :
    (∑ k : Fin n, lRegularizedAction (H.event (event k)).incoming.flow T
      (H.backwardSurvivorMap first last hle (event k).castSucc (hf k)
        ((event k).castSucc_lt_succ.le.trans (hl k)) ∘ α) (t k.val) (t (k.val + 1))) =
      lRegularizedAction S T α (t 0) (t n) := by
  have hint (k : ℕ) (hk : k < n) :
      IntervalIntegrable (lRegularizedLagrangian S T α) volume (t k) (t (k + 1)) := by
    exact intervalIntegrable_lRegularizedLagrangian S hS T (t k) (t (k + 1)) α hα
      (hcarrier k hk)
  calc
    _ = ∑ k : Fin n, lRegularizedAction S T α (t k.val) (t (k.val + 1)) := by
      apply Finset.sum_congr rfl
      intro k _
      exact (H.lRegularizedAction_backwardSurvivorMap first last hle S
        (event k) (hf k) (hl k) (hmetric k) T (t k.val) (t (k.val + 1))
        (fun s _ => hα.mdifferentiable one_ne_zero s) (hslab k)).symm
    _ = lRegularizedAction S T α (t 0) (t n) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => lRegularizedAction S T α (t k) (t (k + 1))) n]
      exact lRegularizedAction_sum S T α hint

omit hle in
theorem exists_backwardSurvivor_isSolutionOn_preserving_action (hlt : first < last) :
    ∃ S : SolutionOn (I := ThreeModel) (M := H.backwardSurvivorDomain first last hlt.le)
        (RealTimeInterval.closed (H.time first) (H.time last) (H.time_strictMono hlt).le),
      IsSolutionOn S ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
          S.base.metric t = H.backwardSurvivorSlabMetric first last hlt.le i hf hl t) ∧
      (∀ (j : Fin (H.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ last),
        S.base.metric (H.time j) = H.backwardSurvivorInitialMetric first last hlt.le j hj hl) ∧
      ∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last)
        (T : ℝ) (α : ℝ → H.backwardSurvivorDomain first last hlt.le),
        ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 α → ∀ a b : ℝ,
        (∀ s ∈ uIoo a b, T - s ^ 2 ∈ Ico (H.time i.castSucc) (H.time i.succ)) →
        lRegularizedAction S T α a b =
          lRegularizedAction (H.event i).incoming.flow T
            (H.backwardSurvivorMap first last hlt.le i.castSucc hf
              (i.castSucc_lt_succ.le.trans hl) ∘ α) a b := by
  obtain ⟨G, hslabs, hinitial, _, hS⟩ := H.exists_backwardSurvivor_isSolutionOn first last hlt
  let S : SolutionOn (I := ThreeModel) (M := H.backwardSurvivorDomain first last hlt.le)
      (RealTimeInterval.closed (H.time first) (H.time last) (H.time_strictMono hlt).le) :=
    { base := { metric := G } }
  refine ⟨S, hS, hslabs, hinitial, ?_⟩
  intro i hf hl T α hα a b hslab
  exact H.lRegularizedAction_backwardSurvivorMap first last hlt.le S i hf hl
    (hslabs i hf hl) T a b (fun s _ => hα.mdifferentiable one_ne_zero s) hslab

theorem reducedAction_backwardSurvivorMap
    {D : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := H.backwardSurvivorDomain first last hle) D)
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last)
    (hmetric : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      S.base.metric t = H.backwardSurvivorSlabMetric first last hle i hf hl t)
    (T τ : ℝ) (hτ : 0 ≤ τ) (α : ℝ → H.backwardSurvivorDomain first last hle)
    (hα : ∀ s ∈ Ioo 0 (Real.sqrt τ), MDifferentiableAt 𝓘(ℝ, ℝ) ThreeModel α s)
    (hslab : ∀ s ∈ Ioo 0 (Real.sqrt τ),
      T - s ^ 2 ∈ Ico (H.time i.castSucc) (H.time i.succ)) :
    reducedAction S.base.metric T τ (squareRootReparametrization α) =
      reducedAction (H.event i).incoming.flow.base.metric T τ
        (squareRootReparametrization
          (H.backwardSurvivorMap first last hle i.castSucc hf
            (i.castSucc_lt_succ.le.trans hl) ∘ α)) := by
  rw [reducedAction_eq_lLength, reducedAction_eq_lLength,
    lLength_squareRootReparametrization_eq_lRegularizedAction _ _ _ _ hτ,
    lLength_squareRootReparametrization_eq_lRegularizedAction _ _ _ _ hτ]
  exact H.lRegularizedAction_backwardSurvivorMap first last hle S i hf hl hmetric T
    0 (Real.sqrt τ) (by simpa only [uIoo_of_le (Real.sqrt_nonneg τ)] using hα)
    (by simpa only [uIoo_of_le (Real.sqrt_nonneg τ)] using hslab)

theorem reducedAction_eq_sum_stage_lLength
    {D : RealTimeInterval}
    (S : SolutionOn (I := ThreeModel) (M := H.backwardSurvivorDomain first last hle) D)
    (hS : IsSolutionOn S) (T τ : ℝ) (hτ : 0 ≤ τ)
    (α : ℝ → H.backwardSurvivorDomain first last hle)
    (hα : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 α)
    {n : ℕ} (t : ℕ → ℝ) (ht : ∀ k ≤ n, 0 ≤ t k)
    (hzero : t 0 = 0) (hlast : t n = Real.sqrt τ) (event : Fin n → Fin H.eventCount)
    (hf : ∀ k, first ≤ (event k).castSucc) (hl : ∀ k, (event k).succ ≤ last)
    (hmetric : ∀ k, ∀ u ∈ Icc (H.time (event k).castSucc) (H.time (event k).succ),
      S.base.metric u = H.backwardSurvivorSlabMetric first last hle (event k) (hf k) (hl k) u)
    (hslab : ∀ k : Fin n, ∀ s ∈ uIoo (t k.val) (t (k.val + 1)),
      T - s ^ 2 ∈ Ico (H.time (event k).castSucc) (H.time (event k).succ))
    (hcarrier : ∀ k < n, ∀ s ∈ uIcc (t k) (t (k + 1)), T - s ^ 2 ∈ D.carrier) :
    reducedAction S.base.metric T τ (squareRootReparametrization α) =
      ∑ k : Fin n, lLength (H.event (event k)).incoming.flow T
        (squareRootReparametrization
          (H.backwardSurvivorMap first last hle (event k).castSucc (hf k)
            ((event k).castSucc_lt_succ.le.trans (hl k)) ∘ α))
        ((t k.val) ^ 2) ((t (k.val + 1)) ^ 2) := by
  rw [reducedAction_eq_lLength,
    lLength_squareRootReparametrization_eq_lRegularizedAction _ _ _ _ hτ,
    ← hzero, ← hlast]
  rw [← H.sum_lRegularizedAction_backwardSurvivorMap first last hle S hS T α hα
    t event hf hl hmetric hslab hcarrier]
  apply Finset.sum_congr rfl
  intro k _
  exact (lLength_squareRootReparametrization_sq (H.event (event k)).incoming.flow T _
    (t k.val) (t (k.val + 1)) (ht k.val k.isLt.le) (ht (k.val + 1) k.isLt)).symm

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

end

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u
variable (H : ObservedHistory.{u})

theorem exists_backwardSurvivor_isSolutionOn_action_mem_history
    (first last : Fin (H.eventCount + 1)) (hlt : first < last) :
    ∃ S : SolutionOn (I := ThreeModel) (M := H.backwardSurvivorDomain first last hlt.le)
        (RealTimeInterval.closed (H.time first) (H.time last) (H.time_strictMono hlt).le),
      IsSolutionOn S ∧
      (∀ (i : Fin H.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
        ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
          S.base.metric t = H.backwardSurvivorSlabMetric first last hlt.le i hf hl t) ∧
      (∀ (j : Fin (H.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ last),
        S.base.metric (H.time j) = H.backwardSurvivorInitialMetric first last hlt.le j hj hl) ∧
      ∀ γ : ℝ → H.backwardSurvivorDomain first last hlt.le,
        ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ →
        lRegularizedAction S (H.time last) γ 0 (Real.sqrt (H.time last - H.time first)) ∈
          H.regularizedC1ActionValues first last hlt.le (H.time last) 0
            (Real.sqrt (H.time last - H.time first)) (γ 0).val
            (H.backwardSurvivorMap first last hlt.le first le_rfl hlt.le
              (γ (Real.sqrt (H.time last - H.time first)))) := by
  obtain ⟨S, hS, hslabs, hinitial, _⟩ := H.exists_backwardSurvivor_isSolutionOn_preserving_action first last hlt
  refine ⟨S, hS, hslabs, hinitial, ?_⟩
  intro γ hγ
  let T := H.time last
  let v := Real.sqrt (H.time last - H.time first)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v ^ 2 = H.time last - H.time first := Real.sq_sqrt (sub_nonneg.mpr (H.time_strictMono hlt).le)
  have hupper : T - (0 : ℝ) ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := by
    simp only [zero_pow two_ne_zero, sub_zero, T]
    exact ⟨le_rfl, H.time_le_stageEndTime last⟩
  have hlower : T - v ^ 2 ∈ H.stageDomain first := by
    rw [hv2]
    simpa only [T, sub_sub_cancel] using H.time_mem_stageDomain first
  let f : (j : H.StageInterval first last) → H.backwardSurvivorDomain first last hlt.le → (H.stage j.val).Carrier :=
    fun j => H.backwardSurvivorMap first last hlt.le j.val j.property.1 j.property.2
  have hf (j : H.StageInterval first last) : IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j) :=
    H.backwardSurvivorMap_isLocalDiffeomorph first last hlt.le j.val j.property.1 j.property.2
  have hmetric (j : H.StageInterval first last)
      (t : ℝ) (ht : t ∈ Ioo (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T v j.val)) :
      S.base.metric (T - t ^ 2) = localPullMetric (H.stageMetric j.val (T - t ^ 2)) (f j) (hf j) := by
    by_cases hjlast : j.val = last
    · have he : H.regularizedStageEnd T v j.val = 0 := by
        rw [hjlast, regularizedStageEnd]
        simp only [T, max_eq_right (sub_le_self _ (sq_nonneg v)), sub_self, Real.sqrt_zero]
      have hs : 0 ≤ H.regularizedStageStart T 0 j.val := Real.sqrt_nonneg _
      rw [he] at ht
      exact False.elim ((not_lt_of_ge hs) (ht.1.trans ht.2))
    · have hjlt : j.val < last := lt_of_le_of_ne j.property.2 hjlast
      obtain ⟨i, hi⟩ : ∃ i : Fin H.eventCount, j.val = i.castSucc := by
        have hjN : j.val.val < H.eventCount := lt_of_lt_of_le hjlt (Fin.le_last last)
        exact ⟨⟨j.val.val, hjN⟩, Fin.ext rfl⟩
      rcases j with ⟨j, hjfirst, hjlast'⟩
      dsimp only at hi
      subst j
      have hiLast : i.succ ≤ last := hjlt
      have hstage := H.mapsTo_regularizedStage_Ioo T 0 v i.castSucc ht
      simp only [stageDomain, Fin.lastCases_castSucc, mem_Ico] at hstage
      have hh := (hslabs i hjfirst hiLast _ ⟨hstage.1, hstage.2.le⟩).trans
        (H.backwardSurvivorSlabMetric_before first last hlt.le i hjfirst hiLast hstage.2)
      simpa only [stageMetric, Fin.lastCases_castSucc, f] using hh
  have hmem := H.action_mem_regularizedC1ActionValues_of_common_curve first last hlt.le f hf
    (fun i hi hl z => H.backwardSurvivorMap_crossing first last hlt.le i hi hl z) S hS T le_rfl hv
    hupper hlower (fun t ht => by
      change H.time first ≤ T - t ^ 2 ∧ T - t ^ 2 ≤ H.time last
      have ht2 := (sq_le_sq₀ ht.1 hv).mpr ht.2
      rw [hv2] at ht2
      constructor <;> dsimp only [T] <;> nlinarith [sq_nonneg t]) hmetric γ hγ
  simpa only [f, backwardSurvivorMap_last] using hmem

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/HistorySurvivorAction.lean ======
