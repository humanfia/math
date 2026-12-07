-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Derivative/Punctured.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Regularity/PiecewiseAcceleration.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Regularity/PiecewiseC2.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Regularity/AccelerationAtNodes.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.LocalMinimality
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.MinimizerEquation
import Submission.DG.Geometry.Exponential.Variation.Jacobi
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Minimality.CarrierRefinedSegments
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Regularity.C1
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Regularity.CarrierC1

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Derivative/Punctured.lean ======
section


noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivAt_of_punct {f g : ℝ → E} {x : ℝ}
    (h : ∀ᶠ y in 𝓝[≠] x, HasDerivAt f (g y) y) (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) : HasDerivAt f (g x) x := by
  have hGT : ∀ᶠ y in 𝓝[>] x, HasDerivAt f (g y) y :=
    h.filter_mono (nhdsGT_le_nhdsNE x)
  have hLT : ∀ᶠ y in 𝓝[<] x, HasDerivAt f (g y) y :=
    h.filter_mono (nhdsLT_le_nhdsNE x)
  have hgGT : Tendsto g (𝓝[>] x) (𝓝 (g x)) := tendsto_inf_left hg
  have hgLT : Tendsto g (𝓝[<] x) (𝓝 (g x)) := tendsto_inf_left hg
  have hright : HasDerivWithinAt f (g x) (Ici x) x := by
    apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (s := {y | HasDerivAt f (g y) y})
    · intro y hy
      exact hy.differentiableAt.differentiableWithinAt
    · exact hf.continuousWithinAt
    · exact hGT
    · exact hgGT.congr' (hGT.mono fun _ hy => hy.deriv.symm)
  have hleft : HasDerivWithinAt f (g x) (Iic x) x := by
    apply hasDerivWithinAt_Iic_of_tendsto_deriv
      (s := {y | HasDerivAt f (g y) y})
    · intro y hy
      exact hy.differentiableAt.differentiableWithinAt
    · exact hf.continuousWithinAt
    · exact hLT
    · exact hgLT.congr' (hLT.mono fun _ hy => hy.deriv.symm)
  have hfull := hleft.union hright
  rw [Iic_union_Ici] at hfull
  exact hfull.hasDerivAt univ_mem

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Derivative/Punctured.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Regularity/PiecewiseAcceleration.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [CompactSpace M] in
theorem lRegularizedAction_minimizer_acceleration_eq_on_chart_piece_interior
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (ht : StrictMono t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ∀ (i : Fin m) (s : Real), s ∈ Ioo (t i.castSucc) (t i.succ) →
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
          gamma (fun q ↦ lVelocity (I := I) gamma q) s =
        lRegularizedAccel S T s (gamma s) (lVelocity (I := I) gamma s) := by
  classical
  let hSc : ScalarSTContOn (I := I) (M := M) S := ⟨hS.scalarCont⟩
  intro i s hs
  have hpos : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
  have hL : 0 < partitionIntervalLength t i := by
    simpa only [partitionIntervalLength] using sub_pos.mpr hpos
  have hleft : a ≤ t i.castSucc := by
    rw [← ht0]
    exact ht.monotone (Fin.zero_le _)
  have hright : t i.succ ≤ b := by
    rw [← htlast]
    exact ht.monotone (Fin.le_last _)
  have hshift : MapsTo (fun r : Real ↦ t i.castSucc + r)
      (Icc (0 : Real) (partitionIntervalLength t i))
      (Icc (t i.castSucc) (t i.succ)) := by
    intro r hr
    change r ∈ Icc (0 : Real) (t i.succ - t i.castSucc) at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hregi : ∀ r ∈ Icc (0 : Real) (partitionIntervalLength t i),
      T - (t i.castSucc + r) ^ 2 ∈ D.regular := by
    intro r hr
    exact hreg (t i.castSucc + r)
      ⟨hleft.trans (hshift hr).1, (hshift hr).2.trans hright⟩
  have hchart : MapsTo (u i).toFun (Icc (0 : Real) (partitionIntervalLength t i))
      (interior (extChartAt I (p i)).target) := by
    rw [(isOpen_extChartAt_target (I := I) (p i)).interior_eq]
    intro r hr
    rw [hrep i hr]
    exact (extChartAt I (p i)).map_source (by
      simpa only [extChartAt_source] using hsrc i (hshift hr))
  have hlocal : IsLocalMinOn
      (lChartAction S T (t i.castSucc) (p i))
      (sameTimeEnds (u i)) (u i) :=
    lChartAction_isLocalMinOn_of_lRegularizedAction_minimizer S hS.smoothMetric hSc T a b t ht.monotone
      ht0 htlast p gamma hgamma u hsrc hrep hreg hmin i hpos
  let r : Real := s - t i.castSucc
  have hr : r ∈ Ioo (0 : Real) (partitionIntervalLength t i) := by
    dsimp only [r, partitionIntervalLength]
    constructor <;> linarith [hs.1, hs.2]
  let alpha : Real → M := fun q ↦
    (extChartAt I (p i)).symm ((u i).toFun (q - t i.castSucc))
  have hacc := lChartAction_minimizer_acceleration_eq (I := I) S hS T (t i.castSucc)
    (p i) hL (u i) hregi hchart hlocal r hr
  have hsadd : t i.castSucc + r = s := by
    dsimp only [r]
    ring
  have heqOn : EqOn gamma alpha (Ioo (t i.castSucc) (t i.succ)) := by
    intro q hq
    have hqr : q - t i.castSucc ∈ Icc (0 : Real) (partitionIntervalLength t i) := by
      dsimp only [partitionIntervalLength]
      constructor <;> linarith [hq.1, hq.2]
    have hqsrc : gamma q ∈ (extChartAt I (p i)).source := by
      simpa only [extChartAt_source] using
        hsrc i ⟨hq.1.le, hq.2.le⟩
    have hinv := (extChartAt I (p i)).left_inv hqsrc
    dsimp only [alpha]
    rw [hrep i hqr]
    have hsum : t i.castSucc + (q - t i.castSucc) = q := by ring
    simpa only [hsum] using hinv.symm
  have heq : gamma =ᶠ[nhds s] alpha :=
    heqOn.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
  have hvel : ∀ᶠ q in nhds s,
      (lVelocity (I := I) gamma q : E) =
        (lVelocity (I := I) alpha q : E) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with q hq
    have hqeq : gamma =ᶠ[nhds q] alpha :=
      heqOn.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hq)
    exact congrArg (fun L : Real →L[Real] E ↦ L (1 : Real))
      (Filter.EventuallyEq.mfderiv_eq
        (I := modelWithCornersSelf Real Real) (I' := I) hqeq)
  have hcov :=
    DifferentialGeometry.Geometry.Riemannian.covDerivAlong_congr_curve
      (I := I) (S.base.metric (T - s ^ 2))
      (fun q ↦ lVelocity (I := I) gamma q)
      (fun q ↦ lVelocity (I := I) alpha q) heq hvel
  change
    (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) gamma
        (fun q ↦ lVelocity (I := I) gamma q) s : E) =
      (lRegularizedAccel S T s (gamma s) (lVelocity (I := I) gamma s) : E)
  rw [hcov, heq.self_of_nhds, hvel.self_of_nhds, ← hsadd]
  exact congrArg (fun v : TangentSpace I (alpha (t i.castSucc + r)) ↦ (v : E)) hacc

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}
omit [CompactSpace M] in
theorem lRegularizedAction_minimizer_acceleration_eq_on_chart_piece_interior_of_spatial_derivatives
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (ht : StrictMono t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (J : Set Real) (hJ : J ⊆ D.carrier)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (hreg : ∀ s ∈ Ioo a b, T - s ^ 2 ∈ D.regular)
    (hGramFd : ∀ i, ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => chartGramOp (I := I) S.family (p i) (z.1, y)) z.2)
      (J ×ˢ interior (extChartAt I (p i)).target))
    (hScalFd : ∀ i, ContinuousOn (fun z : Real × E => fderiv Real
      (DifferentialGeometry.Tensor.Coordinates.scalarOnE (I := I) (p i) (S.scalar z.1)) z.2)
      (J ×ˢ interior (extChartAt I (p i)).target))
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b)
    (i : Fin m) (s : Real) (hs : s ∈ Ioo (t i.castSucc) (t i.succ)) :
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
          gamma (fun q ↦ lVelocity (I := I) gamma q) s =
        lRegularizedAccel S T s (gamma s) (lVelocity (I := I) gamma s) := by
  classical
  let hSc : ScalarSTContOn (I := I) (M := M) S := ⟨hS.scalarCont⟩
  have hpos : t i.castSucc < t i.succ :=
    ht Fin.castSucc_lt_succ
  have hL : 0 < partitionIntervalLength t i := by
    simpa only [partitionIntervalLength] using sub_pos.mpr hpos
  have hleft : a ≤ t i.castSucc := by
    rw [← ht0]
    exact ht.monotone (Fin.zero_le _)
  have hright : t i.succ ≤ b := by
    rw [← htlast]
    exact ht.monotone (Fin.le_last _)
  have hshift : MapsTo (fun r : Real ↦ t i.castSucc + r)
      (Icc (0 : Real) (partitionIntervalLength t i))
      (Icc (t i.castSucc) (t i.succ)) := by
    intro r hr
    change r ∈ Icc (0 : Real) (t i.succ - t i.castSucc) at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have htimei : ∀ r ∈ Icc (0 : Real) (partitionIntervalLength t i),
      T - (t i.castSucc + r) ^ 2 ∈ J := by
    intro r hr
    exact htime (t i.castSucc + r)
      ⟨hleft.trans (hshift hr).1, (hshift hr).2.trans hright⟩
  have hregi : ∀ r ∈ Ioo (0 : Real) (partitionIntervalLength t i),
      T - (t i.castSucc + r) ^ 2 ∈ D.regular := by
    intro r hr
    apply hreg
    change r ∈ Ioo (0 : Real) (t i.succ - t i.castSucc) at hr
    constructor <;> linarith [hr.1, hr.2]
  have hchart : MapsTo (u i).toFun (Icc (0 : Real) (partitionIntervalLength t i))
      (interior (extChartAt I (p i)).target) := by
    rw [(isOpen_extChartAt_target (I := I) (p i)).interior_eq]
    intro r hr
    rw [hrep i hr]
    exact (extChartAt I (p i)).map_source (by
      simpa only [extChartAt_source] using hsrc i (hshift hr))
  have hlocal : IsLocalMinOn
      (lChartAction S T (t i.castSucc) (p i))
      (sameTimeEnds (u i)) (u i) :=
    lChartAction_isLocalMinOn_of_lRegularizedAction_minimizer_of_carrier S hS.smoothMetric hSc T a b t ht.monotone
      ht0 htlast p gamma hgamma u hsrc hrep (fun s hs => hJ (htime s hs)) hmin i hpos
  let r : Real := s - t i.castSucc
  have hr : r ∈ Ioo (0 : Real) (partitionIntervalLength t i) := by
    dsimp only [r, partitionIntervalLength]
    constructor <;> linarith [hs.1, hs.2]
  let alpha : Real → M := fun q ↦
    (extChartAt I (p i)).symm ((u i).toFun (q - t i.castSucc))
  have hacc := lChartAction_minimizer_acceleration_eq_of_spatial_derivatives (I := I) S hS T (t i.castSucc)
    (p i) hL (u i) hJ htimei hregi (hGramFd i) (hScalFd i) hchart hlocal r hr
  have hsadd : t i.castSucc + r = s := by
    dsimp only [r]
    ring
  have heqOn : EqOn gamma alpha (Ioo (t i.castSucc) (t i.succ)) := by
    intro q hq
    have hqr : q - t i.castSucc ∈ Icc (0 : Real) (partitionIntervalLength t i) := by
      dsimp only [partitionIntervalLength]
      constructor <;> linarith [hq.1, hq.2]
    have hqsrc : gamma q ∈ (extChartAt I (p i)).source := by
      simpa only [extChartAt_source] using
        hsrc i ⟨hq.1.le, hq.2.le⟩
    have hinv := (extChartAt I (p i)).left_inv hqsrc
    dsimp only [alpha]
    rw [hrep i hqr]
    have hsum : t i.castSucc + (q - t i.castSucc) = q := by ring
    simpa only [hsum] using hinv.symm
  have heq : gamma =ᶠ[nhds s] alpha :=
    heqOn.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
  have hvel : ∀ᶠ q in nhds s,
      (lVelocity (I := I) gamma q : E) =
        (lVelocity (I := I) alpha q : E) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with q hq
    have hqeq : gamma =ᶠ[nhds q] alpha :=
      heqOn.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hq)
    exact congrArg (fun L : Real →L[Real] E ↦ L (1 : Real))
      (Filter.EventuallyEq.mfderiv_eq
        (I := modelWithCornersSelf Real Real) (I' := I) hqeq)
  have hcov :=
    DifferentialGeometry.Geometry.Riemannian.covDerivAlong_congr_curve
      (I := I) (S.base.metric (T - s ^ 2))
      (fun q ↦ lVelocity (I := I) gamma q)
      (fun q ↦ lVelocity (I := I) alpha q) heq hvel
  change
    (covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) gamma
        (fun q ↦ lVelocity (I := I) gamma q) s : E) =
      (lRegularizedAccel S T s (gamma s) (lVelocity (I := I) gamma s) : E)
  rw [hcov, heq.self_of_nhds, hvel.self_of_nhds, ← hsadd]
  exact congrArg (fun v : TangentSpace I (alpha (t i.castSucc + r)) ↦ (v : E)) hacc
end DifferentialGeometry.PDE.RicciFlow.Perelman

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Regularity/PiecewiseAcceleration.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Regularity/PiecewiseC2.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [CompactSpace M] in
theorem lRegularizedAction_minimizer_chart_piece_contDiffOn_two
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (ht : StrictMono t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ∀ i, ContDiffOn Real 2 (u i).toFun
      (Icc (0 : Real) (partitionIntervalLength t i)) := by
  classical
  let hSc : ScalarSTContOn (I := I) (M := M) S := ⟨hS.scalarCont⟩
  intro i
  have hpos : t i.castSucc < t i.succ :=
    ht Fin.castSucc_lt_succ
  have hL : 0 < partitionIntervalLength t i := by
    simpa only [partitionIntervalLength] using sub_pos.mpr hpos
  have hleft : a ≤ t i.castSucc := by
    rw [← ht0]
    exact ht.monotone (Fin.zero_le _)
  have hright : t i.succ ≤ b := by
    rw [← htlast]
    exact ht.monotone (Fin.le_last _)
  have hshift : MapsTo (fun r : Real ↦ t i.castSucc + r)
      (Icc (0 : Real) (partitionIntervalLength t i))
      (Icc (t i.castSucc) (t i.succ)) := by
    intro r hr
    change r ∈ Icc (0 : Real) (t i.succ - t i.castSucc) at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hregi : ∀ r ∈ Icc (0 : Real) (partitionIntervalLength t i),
      T - (t i.castSucc + r) ^ 2 ∈ D.regular := by
    intro r hr
    exact hreg (t i.castSucc + r)
      ⟨hleft.trans (hshift hr).1, (hshift hr).2.trans hright⟩
  have hchart : MapsTo (u i).toFun (Icc (0 : Real) (partitionIntervalLength t i))
      (interior (extChartAt I (p i)).target) := by
    rw [(isOpen_extChartAt_target (I := I) (p i)).interior_eq]
    intro r hr
    rw [hrep i hr]
    exact (extChartAt I (p i)).map_source (by
      simpa only [extChartAt_source] using hsrc i (hshift hr))
  have hlocal : IsLocalMinOn
      (lChartAction S T (t i.castSucc) (p i))
      (sameTimeEnds (u i)) (u i) :=
    lChartAction_isLocalMinOn_of_lRegularizedAction_minimizer S hS.smoothMetric hSc T a b t ht.monotone
      ht0 htlast p gamma hgamma u hsrc hrep hreg hmin i hpos
  obtain ⟨q₀, hq₀c, hq₀ae, hu1, _⟩ :=
    lChartAction_minimizer_contDiffOn_one (I := I) S hS T (t i.castSucc) (p i) hL
      (u i) hregi hchart hlocal
  have hEuler :=
    (lChartAction_weak_euler_lagrange_of_isLocalMinOn (I := I) S hS T (t i.castSucc) (p i) hL
      (u i) hregi hchart hlocal).2
  obtain ⟨q, hq1, _hqae, hder⟩ :=
    lChartAction_minimizer_velocity_contDiffOn_one (I := I) S hS T (t i.castSucc) (p i) hL
      (u i) hregi hchart q₀ hq₀c hq₀ae hEuler
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hL)]
  exact ⟨hu1.differentiableOn (by norm_num), by simp, hq1.congr hder⟩

omit [CompactSpace M] in
theorem lRegularizedAction_minimizer_contMDiffAt_two_of_mem_chart_piece_interior
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (ht : StrictMono t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b)
    (i : Fin m) (s : Real) (hs : s ∈ Ioo (t i.castSucc) (t i.succ)) :
    ContMDiffAt (modelWithCornersSelf Real Real) I 2 gamma s := by
  let r : Real := s - t i.castSucc
  have hr : r ∈ Ioo (0 : Real) (partitionIntervalLength t i) := by
    dsimp only [r, partitionIntervalLength]
    constructor <;> linarith [hs.1, hs.2]
  have hsadd : t i.castSucc + r = s := by
    dsimp only [r]
    ring
  have hu2 := lRegularizedAction_minimizer_chart_piece_contDiffOn_two (I := I) S hS T a b t ht ht0 htlast
    p gamma hgamma u hsrc hrep hreg hmin i
  have hIcc : Icc (0 : Real) (partitionIntervalLength t i) ∈ 𝓝 r :=
    mem_of_superset (Ioo_mem_nhds hr.1 hr.2) Ioo_subset_Icc_self
  have hur : ContDiffAt Real 2 (u i).toFun r := hu2.contDiffAt hIcc
  let alpha : Real → M := fun q ↦
    (extChartAt I (p i)).symm ((u i).toFun (q - t i.castSucc))
  have hshift : ContDiffAt Real 2
      (fun q : Real ↦ (u i).toFun (q - t i.castSucc)) s := by
    exact (hur.comp s (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have htarget : (u i).toFun r ∈ interior (extChartAt I (p i)).target := by
    rw [(isOpen_extChartAt_target (I := I) (p i)).interior_eq]
    rw [hrep i ⟨hr.1.le, hr.2.le⟩]
    apply (extChartAt I (p i)).map_source
    simpa only [extChartAt_source, hsadd] using
      hsrc i ⟨hs.1.le, hs.2.le⟩
  have halpha : ContMDiffAt (modelWithCornersSelf Real Real) I 2 alpha s := by
    have hsymm :=
      (contMDiffOn_extChartAt_symm (I := I) (n := (2 : Nat)) (p i)).contMDiffAt
        ((isOpen_extChartAt_target (I := I) (p i)).mem_nhds
          (interior_subset htarget))
    exact hsymm.comp s (contMDiffAt_iff_contDiffAt.mpr hshift)
  have heqOn : EqOn gamma alpha (Ioo (t i.castSucc) (t i.succ)) := by
    intro q hq
    have hqr : q - t i.castSucc ∈ Icc (0 : Real) (partitionIntervalLength t i) := by
      dsimp only [partitionIntervalLength]
      constructor <;> linarith [hq.1, hq.2]
    have hqsrc : gamma q ∈ (extChartAt I (p i)).source := by
      simpa only [extChartAt_source] using
        hsrc i ⟨hq.1.le, hq.2.le⟩
    dsimp only [alpha]
    rw [hrep i hqr]
    change gamma q = (extChartAt I (p i)).symm
      (extChartAt I (p i) (gamma (t i.castSucc + (q - t i.castSucc))))
    rw [show t i.castSucc + (q - t i.castSucc) = q by ring]
    exact ((extChartAt I (p i)).left_inv hqsrc).symm
  exact halpha.congr_of_eventuallyEq
    (heqOn.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs))

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}
omit [CompactSpace M] in
theorem lRegularizedAction_minimizer_chart_piece_contDiffOn_two_of_spatial_derivatives
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (ht : StrictMono t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (J : Set Real) (hJ : J ⊆ D.carrier)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (hreg : ∀ s ∈ Ioo a b, T - s ^ 2 ∈ D.regular)
    (hGramFd : ∀ i, ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => chartGramOp (I := I) S.family (p i) (z.1, y)) z.2)
      (J ×ˢ interior (extChartAt I (p i)).target))
    (hScalFd : ∀ i, ContinuousOn (fun z : Real × E => fderiv Real
      (DifferentialGeometry.Tensor.Coordinates.scalarOnE (I := I) (p i) (S.scalar z.1)) z.2)
      (J ×ˢ interior (extChartAt I (p i)).target))
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ∀ i, ContDiffOn Real 2 (u i).toFun
      (Ioo (0 : Real) (partitionIntervalLength t i)) := by
  classical
  let hSc : ScalarSTContOn (I := I) (M := M) S := ⟨hS.scalarCont⟩
  intro i
  have hpos : t i.castSucc < t i.succ :=
    ht Fin.castSucc_lt_succ
  have hL : 0 < partitionIntervalLength t i := by
    simpa only [partitionIntervalLength] using sub_pos.mpr hpos
  have hleft : a ≤ t i.castSucc := by
    rw [← ht0]
    exact ht.monotone (Fin.zero_le _)
  have hright : t i.succ ≤ b := by
    rw [← htlast]
    exact ht.monotone (Fin.le_last _)
  have hshift : MapsTo (fun r : Real ↦ t i.castSucc + r)
      (Icc (0 : Real) (partitionIntervalLength t i))
      (Icc (t i.castSucc) (t i.succ)) := by
    intro r hr
    change r ∈ Icc (0 : Real) (t i.succ - t i.castSucc) at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have htimei : ∀ r ∈ Icc (0 : Real) (partitionIntervalLength t i),
      T - (t i.castSucc + r) ^ 2 ∈ J := by
    intro r hr
    exact htime (t i.castSucc + r)
      ⟨hleft.trans (hshift hr).1, (hshift hr).2.trans hright⟩
  have hregi : ∀ r ∈ Ioo (0 : Real) (partitionIntervalLength t i),
      T - (t i.castSucc + r) ^ 2 ∈ D.regular := by
    intro r hr
    apply hreg
    change r ∈ Ioo (0 : Real) (t i.succ - t i.castSucc) at hr
    constructor <;> linarith [hr.1, hr.2]
  have hchart : MapsTo (u i).toFun (Icc (0 : Real) (partitionIntervalLength t i))
      (interior (extChartAt I (p i)).target) := by
    rw [(isOpen_extChartAt_target (I := I) (p i)).interior_eq]
    intro r hr
    rw [hrep i hr]
    exact (extChartAt I (p i)).map_source (by
      simpa only [extChartAt_source] using hsrc i (hshift hr))
  have hlocal : IsLocalMinOn
      (lChartAction S T (t i.castSucc) (p i))
      (sameTimeEnds (u i)) (u i) :=
    lChartAction_isLocalMinOn_of_lRegularizedAction_minimizer_of_carrier S hS.smoothMetric hSc T a b t ht.monotone
      ht0 htlast p gamma hgamma u hsrc hrep (fun s hs => hJ (htime s hs)) hmin i hpos
  exact lChartAction_minimizer_contDiffOn_two_of_spatial_derivatives S hS T (t i.castSucc) (p i) hL
    (u i) hJ htimei hregi (hGramFd i) (hScalFd i) hchart hlocal

omit [CompactSpace M] in
theorem lRegularizedAction_minimizer_contMDiffAt_two_of_mem_chart_piece_interior_of_spatial_derivatives
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 1) → Real)
    (ht : StrictMono t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (J : Set Real) (hJ : J ⊆ D.carrier)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (hreg : ∀ s ∈ Ioo a b, T - s ^ 2 ∈ D.regular)
    (hGramFd : ∀ i, ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => chartGramOp (I := I) S.family (p i) (z.1, y)) z.2)
      (J ×ˢ interior (extChartAt I (p i)).target))
    (hScalFd : ∀ i, ContinuousOn (fun z : Real × E => fderiv Real
      (DifferentialGeometry.Tensor.Coordinates.scalarOnE (I := I) (p i) (S.scalar z.1)) z.2)
      (J ×ˢ interior (extChartAt I (p i)).target))
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b)
    (i : Fin m) (s : Real) (hs : s ∈ Ioo (t i.castSucc) (t i.succ)) :
    ContMDiffAt (modelWithCornersSelf Real Real) I 2 gamma s := by
  let r : Real := s - t i.castSucc
  have hr : r ∈ Ioo (0 : Real) (partitionIntervalLength t i) := by
    dsimp only [r, partitionIntervalLength]
    constructor <;> linarith [hs.1, hs.2]
  have hsadd : t i.castSucc + r = s := by
    dsimp only [r]
    ring
  have hu2 := lRegularizedAction_minimizer_chart_piece_contDiffOn_two_of_spatial_derivatives (I := I) S hS T a b t ht ht0 htlast
    p gamma hgamma u hsrc hrep J hJ htime hreg hGramFd hScalFd hmin i
  have hur : ContDiffAt Real 2 (u i).toFun r :=
    hu2.contDiffAt (isOpen_Ioo.mem_nhds hr)
  let alpha : Real → M := fun q ↦
    (extChartAt I (p i)).symm ((u i).toFun (q - t i.castSucc))
  have hshift : ContDiffAt Real 2
      (fun q : Real ↦ (u i).toFun (q - t i.castSucc)) s := by
    exact (hur.comp s (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have htarget : (u i).toFun r ∈ interior (extChartAt I (p i)).target := by
    rw [(isOpen_extChartAt_target (I := I) (p i)).interior_eq]
    rw [hrep i ⟨hr.1.le, hr.2.le⟩]
    apply (extChartAt I (p i)).map_source
    simpa only [extChartAt_source, hsadd] using
      hsrc i ⟨hs.1.le, hs.2.le⟩
  have halpha : ContMDiffAt (modelWithCornersSelf Real Real) I 2 alpha s := by
    have hsymm :=
      (contMDiffOn_extChartAt_symm (I := I) (n := (2 : Nat)) (p i)).contMDiffAt
        ((isOpen_extChartAt_target (I := I) (p i)).mem_nhds
          (interior_subset htarget))
    exact hsymm.comp s (contMDiffAt_iff_contDiffAt.mpr hshift)
  have heqOn : EqOn gamma alpha (Ioo (t i.castSucc) (t i.succ)) := by
    intro q hq
    have hqr : q - t i.castSucc ∈ Icc (0 : Real) (partitionIntervalLength t i) := by
      dsimp only [partitionIntervalLength]
      constructor <;> linarith [hq.1, hq.2]
    have hqsrc : gamma q ∈ (extChartAt I (p i)).source := by
      simpa only [extChartAt_source] using
        hsrc i ⟨hq.1.le, hq.2.le⟩
    dsimp only [alpha]
    rw [hrep i hqr]
    change gamma q = (extChartAt I (p i)).symm
      (extChartAt I (p i) (gamma (t i.castSucc + (q - t i.castSucc))))
    rw [show t i.castSucc + (q - t i.castSucc) = q by ring]
    exact ((extChartAt I (p i)).left_inv hqsrc).symm
  exact halpha.congr_of_eventuallyEq
    (heqOn.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs))
end DifferentialGeometry.PDE.RicciFlow.Perelman

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Regularity/PiecewiseC2.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Regularity/AccelerationAtNodes.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [CompactSpace M] in
theorem lRegularizedAction_minimizer_acceleration_eq_at_partition_nodes
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 3) → Real)
    (ht : StrictMono t) (ht0 : t 0 = a)
    (htlast : t (Fin.last (m + 2)) = b)
    (p : Fin (m + 2) → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (i : Fin (m + 2)) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ∀ q : Fin (m + 1),
      let c := t q.succ.castSucc
      MDifferentiableAt (modelWithCornersSelf Real Real) I gamma c ∧
      DifferentiableAt Real
        (chartRepAt (I := I) gamma
          (fun r ↦ lVelocity (I := I) gamma r) c) c ∧
      covDerivAlong (I := I) (S.base.metric (T - c ^ 2)) gamma
          (fun r ↦ lVelocity (I := I) gamma r) c =
        lRegularizedAccel S T c (gamma c) (lVelocity (I := I) gamma c) := by
  classical
  intro q
  dsimp only
  let i : Fin (m + 2) := q.castSucc
  let j : Fin (m + 2) := q.succ
  let c : Real := t q.succ.castSucc
  let x : M := gamma c
  let X : ∀ r, TangentSpace I (gamma r) :=
    fun r ↦ lVelocity (I := I) gamma r
  let z : Real → E × E := fun r ↦
    (chartCurve (I := I) x gamma r,
      chartRepAtBase (I := I) x gamma X r)
  have hic : t i.castSucc < c := by
    change t q.castSucc.castSucc < t q.succ.castSucc
    exact ht Fin.castSucc_lt_succ
  have hcj : c < t j.succ := by
    change t q.succ.castSucc < t q.succ.succ
    exact ht Fin.castSucc_lt_succ
  have hac : a < c := by
    rw [← ht0]
    exact (ht.monotone (Fin.zero_le i.castSucc)).trans_lt hic
  have hcb : c < b := by
    rw [← htlast]
    exact hcj.trans_le (ht.monotone (Fin.le_last j.succ))
  have hcurve1 := lRegularizedAction_minimizer_contMDiffOn_one_of_chart_partition (I := I) S hS T a b (m := m + 2)
    (by omega) t ht0 htlast p gamma hgamma u
    (fun k ↦ ht Fin.castSucc_lt_succ) hsrc hrep hreg hmin
  have hIcc : Icc a b ∈ 𝓝 c :=
    mem_of_superset (Ioo_mem_nhds hac hcb) Ioo_subset_Icc_self
  have hgamma1 : ContMDiffAt (modelWithCornersSelf Real Real) I 1 gamma c :=
    hcurve1.contMDiffAt hIcc
  have hmdiff : MDifferentiableAt
      (modelWithCornersSelf Real Real) I gamma c :=
    hgamma1.mdifferentiableAt (by norm_num)
  have hxsrc : gamma c ∈ (chartAt H x).source := by
    simpa only [x] using mem_chart_source H (gamma c)
  have hchart1 : ContDiffAt Real 1 (chartCurve (I := I) x gamma) c := by
    exact contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt (I := I) (x := x)).comp c hgamma1)
  let v : Real → E := fun r ↦
    (fderiv Real (chartCurve (I := I) x gamma) r) (1 : Real)
  have hvcont : ContinuousAt v c := by
    exact (hchart1.continuousAt_fderiv (by norm_num)).clm_apply
      continuousAt_const
  have hgamma1' : ∀ᶠ r in 𝓝 c,
      ContMDiffAt (modelWithCornersSelf Real Real) I 1 gamma r :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp hgamma1
  have hxsrc' : ∀ᶠ r in 𝓝 c, gamma r ∈ (chartAt H x).source :=
    hgamma1.continuousAt.preimage_mem_nhds
      ((chartAt H x).open_source.mem_nhds hxsrc)
  have hrepv : (fun r ↦ chartRepAtBase (I := I) x gamma X r)
      =ᶠ[𝓝 c] v := by
    filter_upwards [hgamma1', hxsrc'] with r hr1 hrsrc
    have hbridge :=
      DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
        (I := I) (M := M) (hr1.mdifferentiableAt (by norm_num)) x hrsrc
    change
      (trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real
          (gamma r) ((mfderiv (modelWithCornersSelf Real Real) I gamma r) 1) =
        (fderiv Real ((extChartAt I x) ∘ gamma) r) 1
    exact hbridge
  have hzcont : ContinuousAt z c := by
    apply hchart1.continuousAt.prodMk
    exact hvcont.congr_of_eventuallyEq hrepv
  have hzc : (z c).1 ∈ interior (extChartAt I x).target := by
    rw [(isOpen_extChartAt_target (I := I) x).interior_eq]
    exact (extChartAt I x).map_source (by
      simpa only [extChartAt_source] using hxsrc)
  have htreg : T - c ^ 2 ∈ D.regular := hreg c ⟨hac.le, hcb.le⟩
  have hgcont : ContinuousAt
      (fun r ↦ lPhaseField S T x r (z r)) c := by
    exact (lPhaseField_smoothAt S hS T x htreg hzc).continuousAt.comp_of_eq
      (continuousAt_id.prodMk hzcont) rfl
  have hpunc : ∀ᶠ r in 𝓝[≠] c,
      HasDerivAt z (lPhaseField S T x r (z r)) r := by
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioo_mem_nhds hic hcj),
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hxsrc']
      with r hrc hrwin hrsrc
    have hrne : r ≠ c := by simpa only [mem_compl_iff, mem_singleton_iff] using hrc
    rcases lt_or_gt_of_ne hrne with hrc' | hcr'
    · have hri : r ∈ Ioo (t i.castSucc) (t i.succ) := by
        simpa only [i, c] using ⟨hrwin.1, hrc'⟩
      have hr2 := lRegularizedAction_minimizer_contMDiffAt_two_of_mem_chart_piece_interior (I := I) S hS T a b t ht ht0 htlast
        p gamma hgamma u hsrc hrep hreg hmin i r hri
      have hvel :=
        DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.velocity_coord_diff
          (I := I) gamma r hr2
      have hacc := lRegularizedAction_minimizer_acceleration_eq_on_chart_piece_interior (I := I) S hS T a b t ht ht0
        htlast p gamma hgamma u hsrc hrep hreg hmin i r hri
      simpa only [z, X] using
        lRegularizedCurve_phase (I := I) S T x gamma r
          (hr2.mdifferentiableAt (by norm_num)) hrsrc hvel hacc
    · have hrj : r ∈ Ioo (t j.castSucc) (t j.succ) := by
        simpa only [j, c] using ⟨hcr', hrwin.2⟩
      have hr2 := lRegularizedAction_minimizer_contMDiffAt_two_of_mem_chart_piece_interior (I := I) S hS T a b t ht ht0 htlast
        p gamma hgamma u hsrc hrep hreg hmin j r hrj
      have hvel :=
        DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.velocity_coord_diff
          (I := I) gamma r hr2
      have hacc := lRegularizedAction_minimizer_acceleration_eq_on_chart_piece_interior (I := I) S hS T a b t ht ht0
        htlast p gamma hgamma u hsrc hrep hreg hmin j r hrj
      simpa only [z, X] using
        lRegularizedCurve_phase (I := I) S T x gamma r
          (hr2.mdifferentiableAt (by norm_num)) hrsrc hvel hacc
  have hzder : HasDerivAt z (lPhaseField S T x c (z c)) c :=
    DifferentialGeometry.hasDerivAt_of_punct hpunc hzcont hgcont
  have hveldiff : DifferentiableAt Real
      (chartRepAt (I := I) gamma X c) c := by
    have hsnd := hasFDerivAt_snd.comp_hasDerivAt c hzder
    change HasDerivAt (chartRepAtBase (I := I) x gamma X) _ c at hsnd
    have hx : x = gamma c := rfl
    rw [hx, chartRepAtBase_foot] at hsnd
    exact hsnd.differentiableAt
  have hphase := lPhase_accel (I := I) S T x z c hzder hzc
  have hcurve : lPhaseCurve (I := I) x z =ᶠ[𝓝 c] gamma := by
    filter_upwards [hxsrc'] with r hrsrc
    simp only [lPhaseCurve, z, chartCurve]
    exact (extChartAt I x).left_inv (by
      simpa only [extChartAt_source] using hrsrc)
  have hvelEq : ∀ᶠ r in 𝓝 c,
      (lPhaseVelocity (I := I) x z r : E) = (X r : E) := by
    filter_upwards [hxsrc'] with r hrsrc
    have hrbase : gamma r ∈
        (trivializationAt E (TangentSpace I) x).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hrsrc
    simp only [lPhaseVelocity, lPhaseCurve, z, chartCurve, chartRepAtBase_apply]
    rw [(extChartAt I x).left_inv (by
      simpa only [extChartAt_source] using hrsrc)]
    exact congrArg (fun A : TangentSpace I (gamma r) ↦ (A : E))
      (trivFromE_trivToE (I := I) x hrbase (X r))
  have hcov :=
    DifferentialGeometry.Geometry.Riemannian.covDerivAlong_congr_curve
      (I := I) (S.base.metric (T - c ^ 2))
      (lPhaseVelocity (I := I) x z) X hcurve hvelEq
  refine ⟨hmdiff, hveldiff, ?_⟩
  change
    (covDerivAlong (I := I) (S.base.metric (T - c ^ 2)) gamma X c : E) =
      (lRegularizedAccel S T c (gamma c) (X c) : E)
  rw [← hcov]
  have hphaseE :
      (covDerivAlong (I := I) (S.base.metric (T - c ^ 2))
          (lPhaseCurve (I := I) x z) (lPhaseVelocity (I := I) x z) c : E) =
        (lRegularizedAccel S T c (lPhaseCurve (I := I) x z c)
          (lPhaseVelocity (I := I) x z c) : E) :=
    congrArg
      (fun A : TangentSpace I (lPhaseCurve (I := I) x z c) ↦ (A : E)) hphase
  exact hphaseE.trans (by
    rw [hcurve.self_of_nhds, hvelEq.self_of_nhds])

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Filter Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [CompactSpace M] in
theorem lRegularizedAction_minimizer_acceleration_eq_at_partition_nodes_of_spatial_derivatives
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T a b : Real) {m : Nat} (t : Fin (m + 3) → Real)
    (ht : StrictMono t) (ht0 : t 0 = a)
    (htlast : t (Fin.last (m + 2)) = b)
    (p : Fin (m + 2) → M) (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (i : Fin (m + 2)) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (J : Set Real) (hJ : J ⊆ D.carrier)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (hreg : ∀ s ∈ Ioo a b, T - s ^ 2 ∈ D.regular)
    (hGramFd : ∀ i, ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => chartGramOp (I := I) S.family (p i) (z.1, y)) z.2)
      (J ×ˢ interior (extChartAt I (p i)).target))
    (hScalFd : ∀ i, ContinuousOn (fun z : Real × E => fderiv Real
      (DifferentialGeometry.Tensor.Coordinates.scalarOnE (I := I) (p i) (S.scalar z.1)) z.2)
      (J ×ˢ interior (extChartAt I (p i)).target))
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ∀ q : Fin (m + 1),
      let c := t q.succ.castSucc
      MDifferentiableAt (modelWithCornersSelf Real Real) I gamma c ∧
      DifferentiableAt Real
        (chartRepAt (I := I) gamma
          (fun r ↦ lVelocity (I := I) gamma r) c) c ∧
      covDerivAlong (I := I) (S.base.metric (T - c ^ 2)) gamma
          (fun r ↦ lVelocity (I := I) gamma r) c =
        lRegularizedAccel S T c (gamma c) (lVelocity (I := I) gamma c) := by
  classical
  intro q
  dsimp only
  let i : Fin (m + 2) := q.castSucc
  let j : Fin (m + 2) := q.succ
  let c : Real := t q.succ.castSucc
  let x : M := gamma c
  let X : ∀ r, TangentSpace I (gamma r) :=
    fun r ↦ lVelocity (I := I) gamma r
  let z : Real → E × E := fun r ↦
    (chartCurve (I := I) x gamma r,
      chartRepAtBase (I := I) x gamma X r)
  have hic : t i.castSucc < c := by
    change t q.castSucc.castSucc < t q.succ.castSucc
    exact ht Fin.castSucc_lt_succ
  have hcj : c < t j.succ := by
    change t q.succ.castSucc < t q.succ.succ
    exact ht Fin.castSucc_lt_succ
  have hac : a < c := by
    rw [← ht0]
    exact (ht.monotone (Fin.zero_le i.castSucc)).trans_lt hic
  have hcb : c < b := by
    rw [← htlast]
    exact hcj.trans_le (ht.monotone (Fin.le_last j.succ))
  have hcurve1 := lRegularizedAction_minimizer_contMDiffOn_one_of_chart_partition_of_spatial_derivatives (I := I) S hS T a b (m := m + 2)
    (by omega) t ht0 htlast p gamma hgamma u
    (fun k ↦ ht Fin.castSucc_lt_succ) hsrc hrep J hJ htime hreg hGramFd hScalFd hmin
  have hIcc : Icc a b ∈ 𝓝 c :=
    mem_of_superset (Ioo_mem_nhds hac hcb) Ioo_subset_Icc_self
  have hgamma1 : ContMDiffAt (modelWithCornersSelf Real Real) I 1 gamma c :=
    hcurve1.contMDiffAt hIcc
  have hmdiff : MDifferentiableAt
      (modelWithCornersSelf Real Real) I gamma c :=
    hgamma1.mdifferentiableAt (by norm_num)
  have hxsrc : gamma c ∈ (chartAt H x).source := by
    simpa only [x] using mem_chart_source H (gamma c)
  have hchart1 : ContDiffAt Real 1 (chartCurve (I := I) x gamma) c := by
    exact contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt (I := I) (x := x)).comp c hgamma1)
  let v : Real → E := fun r ↦
    (fderiv Real (chartCurve (I := I) x gamma) r) (1 : Real)
  have hvcont : ContinuousAt v c := by
    exact (hchart1.continuousAt_fderiv (by norm_num)).clm_apply
      continuousAt_const
  have hgamma1' : ∀ᶠ r in 𝓝 c,
      ContMDiffAt (modelWithCornersSelf Real Real) I 1 gamma r :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp hgamma1
  have hxsrc' : ∀ᶠ r in 𝓝 c, gamma r ∈ (chartAt H x).source :=
    hgamma1.continuousAt.preimage_mem_nhds
      ((chartAt H x).open_source.mem_nhds hxsrc)
  have hrepv : (fun r ↦ chartRepAtBase (I := I) x gamma X r)
      =ᶠ[𝓝 c] v := by
    filter_upwards [hgamma1', hxsrc'] with r hr1 hrsrc
    have hbridge :=
      DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
        (I := I) (M := M) (hr1.mdifferentiableAt (by norm_num)) x hrsrc
    change
      (trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real
          (gamma r) ((mfderiv (modelWithCornersSelf Real Real) I gamma r) 1) =
        (fderiv Real ((extChartAt I x) ∘ gamma) r) 1
    exact hbridge
  have hzcont : ContinuousAt z c := by
    apply hchart1.continuousAt.prodMk
    exact hvcont.congr_of_eventuallyEq hrepv
  have hzc : (z c).1 ∈ interior (extChartAt I x).target := by
    rw [(isOpen_extChartAt_target (I := I) x).interior_eq]
    exact (extChartAt I x).map_source (by
      simpa only [extChartAt_source] using hxsrc)
  have htreg : T - c ^ 2 ∈ D.regular := hreg c ⟨hac, hcb⟩
  have hgcont : ContinuousAt
      (fun r ↦ lPhaseField S T x r (z r)) c := by
    exact (lPhaseField_smoothAt S hS T x htreg hzc).continuousAt.comp_of_eq
      (continuousAt_id.prodMk hzcont) rfl
  have hpunc : ∀ᶠ r in 𝓝[≠] c,
      HasDerivAt z (lPhaseField S T x r (z r)) r := by
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioo_mem_nhds hic hcj),
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hxsrc']
      with r hrc hrwin hrsrc
    have hrne : r ≠ c := by simpa only [mem_compl_iff, mem_singleton_iff] using hrc
    rcases lt_or_gt_of_ne hrne with hrc' | hcr'
    · have hri : r ∈ Ioo (t i.castSucc) (t i.succ) := by
        simpa only [i, c] using ⟨hrwin.1, hrc'⟩
      have hr2 := lRegularizedAction_minimizer_contMDiffAt_two_of_mem_chart_piece_interior_of_spatial_derivatives (I := I) S hS T a b t ht ht0 htlast
        p gamma hgamma u hsrc hrep J hJ htime hreg hGramFd hScalFd hmin i r hri
      have hvel :=
        DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.velocity_coord_diff
          (I := I) gamma r hr2
      have hacc := lRegularizedAction_minimizer_acceleration_eq_on_chart_piece_interior_of_spatial_derivatives (I := I) S hS T a b t ht ht0
        htlast p gamma hgamma u hsrc hrep J hJ htime hreg hGramFd hScalFd hmin i r hri
      simpa only [z, X] using
        lRegularizedCurve_phase (I := I) S T x gamma r
          (hr2.mdifferentiableAt (by norm_num)) hrsrc hvel hacc
    · have hrj : r ∈ Ioo (t j.castSucc) (t j.succ) := by
        simpa only [j, c] using ⟨hcr', hrwin.2⟩
      have hr2 := lRegularizedAction_minimizer_contMDiffAt_two_of_mem_chart_piece_interior_of_spatial_derivatives (I := I) S hS T a b t ht ht0 htlast
        p gamma hgamma u hsrc hrep J hJ htime hreg hGramFd hScalFd hmin j r hrj
      have hvel :=
        DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.velocity_coord_diff
          (I := I) gamma r hr2
      have hacc := lRegularizedAction_minimizer_acceleration_eq_on_chart_piece_interior_of_spatial_derivatives (I := I) S hS T a b t ht ht0
        htlast p gamma hgamma u hsrc hrep J hJ htime hreg hGramFd hScalFd hmin j r hrj
      simpa only [z, X] using
        lRegularizedCurve_phase (I := I) S T x gamma r
          (hr2.mdifferentiableAt (by norm_num)) hrsrc hvel hacc
  have hzder : HasDerivAt z (lPhaseField S T x c (z c)) c :=
    DifferentialGeometry.hasDerivAt_of_punct hpunc hzcont hgcont
  have hveldiff : DifferentiableAt Real
      (chartRepAt (I := I) gamma X c) c := by
    have hsnd := hasFDerivAt_snd.comp_hasDerivAt c hzder
    change HasDerivAt (chartRepAtBase (I := I) x gamma X) _ c at hsnd
    have hx : x = gamma c := rfl
    rw [hx, chartRepAtBase_foot] at hsnd
    exact hsnd.differentiableAt
  have hphase := lPhase_accel (I := I) S T x z c hzder hzc
  have hcurve : lPhaseCurve (I := I) x z =ᶠ[𝓝 c] gamma := by
    filter_upwards [hxsrc'] with r hrsrc
    simp only [lPhaseCurve, z, chartCurve]
    exact (extChartAt I x).left_inv (by
      simpa only [extChartAt_source] using hrsrc)
  have hvelEq : ∀ᶠ r in 𝓝 c,
      (lPhaseVelocity (I := I) x z r : E) = (X r : E) := by
    filter_upwards [hxsrc'] with r hrsrc
    have hrbase : gamma r ∈
        (trivializationAt E (TangentSpace I) x).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hrsrc
    simp only [lPhaseVelocity, lPhaseCurve, z, chartCurve, chartRepAtBase_apply]
    rw [(extChartAt I x).left_inv (by
      simpa only [extChartAt_source] using hrsrc)]
    exact congrArg (fun A : TangentSpace I (gamma r) ↦ (A : E))
      (trivFromE_trivToE (I := I) x hrbase (X r))
  have hcov :=
    DifferentialGeometry.Geometry.Riemannian.covDerivAlong_congr_curve
      (I := I) (S.base.metric (T - c ^ 2))
      (lPhaseVelocity (I := I) x z) X hcurve hvelEq
  refine ⟨hmdiff, hveldiff, ?_⟩
  change
    (covDerivAlong (I := I) (S.base.metric (T - c ^ 2)) gamma X c : E) =
      (lRegularizedAccel S T c (gamma c) (X c) : E)
  rw [← hcov]
  have hphaseE :
      (covDerivAlong (I := I) (S.base.metric (T - c ^ 2))
          (lPhaseCurve (I := I) x z) (lPhaseVelocity (I := I) x z) c : E) =
        (lRegularizedAccel S T c (lPhaseCurve (I := I) x z c)
          (lPhaseVelocity (I := I) x z c) : E) :=
    congrArg
      (fun A : TangentSpace I (lPhaseCurve (I := I) x z c) ↦ (A : E)) hphase
  exact hphaseE.trans (by
    rw [hcurve.self_of_nhds, hvelEq.self_of_nhds])

end DifferentialGeometry.PDE.RicciFlow.Perelman

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/ChartPartition/Regularity/AccelerationAtNodes.lean ======
