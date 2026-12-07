-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/ScalarParameterDerivatives.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ArcLengthTensorBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParameterDerivatives.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RicciDerivativeBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParameterSpeedBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SpeedBounds.lean, DifferentialGeometry/Geometry/Metric/Family/CovariantDerivativeBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SpatialDerivativeBounds.lean, DifferentialGeometry/Topology/Manifold/LeftInverse.lean, DifferentialGeometry/Topology/Manifold/EndpointRegularity.lean, DifferentialGeometry/Topology/Manifold/SpatialJets.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/TerminalEndpoint.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCurveShortTime.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampEndpoint.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.ODE.Gronwall
import Submission.DG.Analysis.Calculus.TimeJet.SpatialDerivatives
import Submission.DG.Analysis.Calculus.IteratedDerivative.Weighted
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.CurvatureContractions
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.DerivativeEvolution
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Algebra
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.BackgroundBounds
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ArcLengthBounds
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Evolution
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.WindowGluing
import Submission.DG.Analysis.Calculus.Periodic.Affine
import Mathlib.Topology.Instances.Real.Lemmas
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.CalculusGeometry
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ContinuationFrontier
import Submission.DG.Geometry.Flow.RicciFlow.Extension.Regularity
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.ParametricComponents
import Submission.DG.Geometry.Coordinates.MetricCompatibility.Inverse
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
import Submission.DG.Tensor.Multilinear.Bundle.Evaluation
import Submission.DG.Geometry.Metric.Family.JointSmoothness
import Submission.DG.Geometry.Metric.Family.ChartCurvature.MetricFamilySmoothOn
import Submission.DG.Tensor.RSTensor.Coordinates.Field
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Topology.Order.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Submission.DG.Analysis.Calculus.IteratedDerivative.SpaceJets
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Ramps
import Submission.DG.Analysis.Calculus.Compactness.SmoothLimits
import Submission.DG.Analysis.Calculus.TimeJet.ClosedJetEvolution
import Submission.DG.Topology.Order.Interval
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ChartEquation
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.SpeedContinuity
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.TerminalLimit
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductSolutionLift
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductSolutionCorrespondence
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.RampCurvatureBound
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductLiftInvariants
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductBackground

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/ScalarParameterDerivatives.lean ======
section


open scoped ContDiff

namespace DifferentialGeometry.Analysis

private theorem iteratedDeriv_neg_mul (v q : ℝ → ℝ) (j : ℕ) (x : ℝ)
    (hv : ContDiffAt ℝ j v x) (hq : ContDiffAt ℝ j q x) :
    iteratedDeriv j (fun y => -(q y * v y)) x =
      -q x * iteratedDeriv j v x -
        ∑ i ∈ Finset.range j,
          (j.choose i : ℝ) * iteratedDeriv (j - i) q x * iteratedDeriv i v x := by
  have hmul : (fun y => -(q y * v y)) = fun y => (-1 : ℝ) * (v y * q y) := by
    funext y
    ring
  rw [hmul, iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul hv hq,
    Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.sub_self, iteratedDeriv_zero, Nat.cast_one, one_mul]
  have hsum : (∑ i ∈ Finset.range j,
      (j.choose i : ℝ) * iteratedDeriv i v x * iteratedDeriv (j - i) q x) =
      ∑ i ∈ Finset.range j,
        (j.choose i : ℝ) * iteratedDeriv (j - i) q x * iteratedDeriv i v x := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsum]
  ring

end DifferentialGeometry.Analysis


namespace DifferentialGeometry.Analysis

theorem hasDerivWithinAt_iteratedDeriv_of_derivWithin_eq_neg_mul
    {v q : ℝ → ℝ → ℝ} {U J : Set ℝ}
    (hU : IsOpen U) (hJ : UniqueDiffOn ℝ J) (hacc : J ⊆ closure (interior J))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (U ×ˢ J))
    {j : ℕ} {x t : ℝ} (hx : x ∈ U) (ht : t ∈ J)
    (hq : ContDiffAt ℝ j (fun y => q y t) x)
    (heq : ∀ y ∈ U, derivWithin (v y) J t = -(q y t * v y t)) :
    HasDerivWithinAt (fun s => iteratedDeriv j (fun y => v y s) x)
      (-q x t * iteratedDeriv j (fun y => v y t) x -
        ∑ i ∈ Finset.range j,
          (j.choose i : ℝ) * iteratedDeriv (j - i) (fun y => q y t) x *
            iteratedDeriv i (fun y => v y t) x) J t := by
  have hvx : ContDiffAt ℝ j (fun y => v y t) x :=
    (((hv (x, t) ⟨hx, ht⟩).comp (s := U) (f := fun y : ℝ => (y, t)) x
      (contDiffWithinAt_id.prodMk contDiffWithinAt_const)
      (fun y hy => ⟨hy, ht⟩)).contDiffAt (hU.mem_nhds hx)).of_le
        (by exact_mod_cast le_top)
  have hjet := hasDerivWithinAt_iteratedDeriv_fst hU hJ hacc hv j hx ht
  have heqjet := Set.EqOn.iteratedDeriv_of_isOpen heq hU j hx
  rw [heqjet, iteratedDeriv_neg_mul _ _ j x hvx hq] at hjet
  exact hjet

end DifferentialGeometry.Analysis


namespace DifferentialGeometry.Analysis

theorem hasDerivAt_iteratedDeriv_of_deriv_eq_neg_mul
    {v q : ℝ → ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V)
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (U ×ˢ V))
    {j : ℕ} {x t : ℝ} (hx : x ∈ U) (ht : t ∈ V)
    (hq : ContDiffAt ℝ j (fun y => q y t) x)
    (heq : ∀ y ∈ U, deriv (v y) t = -(q y t * v y t)) :
    HasDerivAt (fun s => iteratedDeriv j (fun y => v y s) x)
      (-q x t * iteratedDeriv j (fun y => v y t) x -
        ∑ i ∈ Finset.range j,
          (j.choose i : ℝ) * iteratedDeriv (j - i) (fun y => q y t) x *
            iteratedDeriv i (fun y => v y t) x) t := by
  have hacc : V ⊆ closure (interior V) := by
    rw [hV.interior_eq]
    exact subset_closure
  have heqWithin : ∀ y ∈ U, derivWithin (v y) V t = -(q y t * v y t) := by
    intro y hy
    simpa only [derivWithin_of_isOpen hV ht] using heq y hy
  exact (hasDerivWithinAt_iteratedDeriv_of_derivWithin_eq_neg_mul
    hU hV.uniqueDiffOn hacc hv hx ht hq heqWithin).hasDerivAt (hV.mem_nhds ht)

end DifferentialGeometry.Analysis

open Set

namespace DifferentialGeometry.Analysis

theorem norm_iteratedDeriv_le_gronwallBound_of_deriv_eq_neg_mul
    {v q : ℝ → ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V)
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (U ×ˢ V))
    {j : ℕ} {x s T t R : ℝ} (hx : x ∈ U) (ht : t ∈ Ico s T)
    (hwindow : Ico s T ⊆ V)
    (hq : ∀ r ∈ Ico s T, ContDiffAt ℝ j (fun y => q y r) x)
    (heq : ∀ r ∈ Ico s T, ∀ y ∈ U, deriv (v y) r = -(q y r * v y r))
    {Q A : ℕ → ℝ}
    (hQ : ∀ i ≤ j, ∀ r ∈ Ico s T, ‖iteratedDeriv i (fun y => q y r) x‖ ≤ Q i)
    (hA : ∀ i < j, ∀ r ∈ Ico s T, ‖iteratedDeriv i (fun y => v y r) x‖ ≤ A i)
    (hinit : ‖iteratedDeriv j (fun y => v y s) x‖ ≤ R) :
    ‖iteratedDeriv j (fun y => v y t) x‖ ≤
      gronwallBound R (Q 0)
        (∑ i ∈ Finset.range j, (j.choose i : ℝ) * Q (j - i) * A i) (t - s) := by
  let w := fun r => iteratedDeriv j (fun y => v y r) x
  let w' := fun r => -q x r * w r -
    ∑ i ∈ Finset.range j, (j.choose i : ℝ) *
      iteratedDeriv (j - i) (fun y => q y r) x * iteratedDeriv i (fun y => v y r) x
  have hsub : Icc s t ⊆ Ico s T := fun r hr => ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩
  have hd (r : ℝ) (hr : r ∈ Ico s T) : HasDerivAt w (w' r) r :=
    hasDerivAt_iteratedDeriv_of_deriv_eq_neg_mul hU hV hv hx (hwindow hr)
      (hq r hr) (heq r hr)
  apply norm_le_gronwallBound_of_norm_deriv_right_le
    (fun r hr => (hd r (hsub hr)).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (hsub (Ico_subset_Icc_self hr))).hasDerivWithinAt)
    hinit ?_ t (right_mem_Icc.mpr ht.1)
  intro r hr
  have hr' := hsub (Ico_subset_Icc_self hr)
  have hq0 : ‖q x r‖ ≤ Q 0 := by simpa only [iteratedDeriv_zero] using hQ 0 (Nat.zero_le j) r hr'
  have hsum : ‖∑ i ∈ Finset.range j, (j.choose i : ℝ) *
      iteratedDeriv (j - i) (fun y => q y r) x * iteratedDeriv i (fun y => v y r) x‖ ≤
      ∑ i ∈ Finset.range j, (j.choose i : ℝ) * Q (j - i) * A i := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    have hij := Finset.mem_range.mp hi
    have hqi := hQ (j - i) (Nat.sub_le j i) r hr'
    have hai := hA i hij r hr'
    have hQnonneg : 0 ≤ Q (j - i) := (norm_nonneg _).trans hqi
    rw [norm_mul, norm_mul, Real.norm_natCast]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hqi (Nat.cast_nonneg _)) hai
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hQnonneg)
  calc
    ‖w' r‖ ≤ ‖-q x r * w r‖ + ‖∑ i ∈ Finset.range j, (j.choose i : ℝ) *
        iteratedDeriv (j - i) (fun y => q y r) x * iteratedDeriv i (fun y => v y r) x‖ :=
      norm_sub_le _ _
    _ ≤ Q 0 * ‖w r‖ + ∑ i ∈ Finset.range j, (j.choose i : ℝ) * Q (j - i) * A i := by
      apply add_le_add _ hsum
      simpa only [norm_mul, norm_neg] using mul_le_mul_of_nonneg_right hq0 (norm_nonneg (w r))


theorem norm_iteratedDeriv_le_of_deriv_eq_neg_mul
    {v q : ℝ → ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V)
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (U ×ˢ V))
    {j : ℕ} {x s T t R : ℝ} (hx : x ∈ U) (ht : t ∈ Ico s T)
    (hwindow : Ico s T ⊆ V)
    (hq : ∀ r ∈ Ico s T, ContDiffAt ℝ j (fun y => q y r) x)
    (heq : ∀ r ∈ Ico s T, ∀ y ∈ U, deriv (v y) r = -(q y r * v y r))
    {Q A : ℕ → ℝ}
    (hQ : ∀ i ≤ j, ∀ r ∈ Ico s T, ‖iteratedDeriv i (fun y => q y r) x‖ ≤ Q i)
    (hA : ∀ i < j, ∀ r ∈ Ico s T, ‖iteratedDeriv i (fun y => v y r) x‖ ≤ A i)
    (hinit : ‖iteratedDeriv j (fun y => v y s) x‖ ≤ R) :
    ‖iteratedDeriv j (fun y => v y t) x‖ ≤
      gronwallBound R (Q 0)
        (∑ i ∈ Finset.range j, (j.choose i : ℝ) * Q (j - i) * A i) (T - s) := by
  have hs : s ∈ Ico s T := ⟨le_rfl, lt_of_le_of_lt ht.1 ht.2⟩
  have hRnonneg : 0 ≤ R := (norm_nonneg _).trans hinit
  have hQnonneg (i : ℕ) (hi : i ≤ j) : 0 ≤ Q i :=
    (norm_nonneg _).trans (hQ i hi s hs)
  have hAnonneg (i : ℕ) (hi : i < j) : 0 ≤ A i :=
    (norm_nonneg _).trans (hA i hi s hs)
  have hsum : 0 ≤ ∑ i ∈ Finset.range j, (j.choose i : ℝ) * Q (j - i) * A i := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (hQnonneg (j - i) (Nat.sub_le j i)))
      (hAnonneg i (Finset.mem_range.mp hi))
  exact (norm_iteratedDeriv_le_gronwallBound_of_deriv_eq_neg_mul hU hV hv hx ht hwindow
    hq heq hQ hA hinit).trans
    (gronwallBound_mono hRnonneg hsum (hQnonneg 0 (Nat.zero_le j))
      (sub_le_sub_right ht.2.le s))

end DifferentialGeometry.Analysis


namespace DifferentialGeometry.Analysis

theorem exists_iteratedDeriv_bounds_of_weightedDeriv_and_deriv_eq_neg_mul
    {v q : ℝ → ℝ → ℝ} {U V : Set ℝ} {s T : ℝ}
    (hU : IsOpen U) (hV : IsOpen V)
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (U ×ˢ V))
    (hwindow : Ico s T ⊆ V)
    (hq : ∀ x ∈ U, ∀ t ∈ Ico s T, ContDiffAt ℝ ∞ (fun y => q y t) x)
    (hvn : ∀ x ∈ U, ∀ t ∈ Ico s T, v x t ≠ 0)
    (heq : ∀ t ∈ Ico s T, ∀ x ∈ U, deriv (v x) t = -(q x t * v x t))
    (hinit : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ‖iteratedDeriv j (fun y => v y s) x‖ ≤ C)
    (hqb : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ t ∈ Ico s T,
      ‖((weightedDeriv (fun y => (v y t)⁻¹))^[j] (fun y => q y t)) x‖ ≤ C) :
    ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ t ∈ Ico s T,
      ‖iteratedDeriv j (fun y => v y t) x‖ ≤ C := by
  classical
  have hfin (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by
    exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
  have hvx (x : ℝ) (hx : x ∈ U) (t : ℝ) (ht : t ∈ Ico s T) :
      ContDiffAt ℝ ∞ (fun y => v y t) x :=
    ((hv (x, t) ⟨hx, hwindow ht⟩).contDiffAt ((hU.prod hV).mem_nhds ⟨hx, hwindow ht⟩)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hqderiv (i : ℕ) (hi : i ≤ j) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ t ∈ Ico s T,
          ‖iteratedDeriv i (fun y => q y t) x‖ ≤ C := by
      let P := {p : ℝ × ℝ // p.1 ∈ U ∧ p.2 ∈ Ico s T}
      obtain ⟨C, hC, hbound⟩ := exists_iteratedDeriv_bound_of_weightedDeriv i
        (fun p : P => p.1.1) (fun p : P => fun y => v y p.1.2)
        (fun p : P => fun y => q y p.1.2)
        (fun p => (hvx p.1.1 p.2.1 p.1.2 p.2.2).of_le (hfin (i - 1)))
        (fun p => (hq p.1.1 p.2.1 p.1.2 p.2.2).of_le (hfin i))
        (fun p => hvn p.1.1 p.2.1 p.1.2 p.2.2)
        (fun k hk => by
          obtain ⟨A, hA, hb⟩ := ih k (lt_of_lt_of_le hk hi)
          exact ⟨A, hA, fun p => hb p.1.1 p.2.1 p.1.2 p.2.2⟩)
        (fun k _ => by
          obtain ⟨A, hA, hb⟩ := hqb k
          exact ⟨A, hA, fun p => hb p.1.1 p.2.1 p.1.2 p.2.2⟩)
      exact ⟨C, hC, fun x hx t ht => hbound ⟨(x, t), hx, ht⟩⟩
    have hQ (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
        (i ≤ j → ∀ x ∈ U, ∀ t ∈ Ico s T, ‖iteratedDeriv i (fun y => q y t) x‖ ≤ C) := by
      by_cases hi : i ≤ j
      · obtain ⟨C, hC, hb⟩ := hqderiv i hi
        exact ⟨C, hC, fun _ => hb⟩
      · exact ⟨0, le_rfl, fun h => (hi h).elim⟩
    have hA (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
        (i < j → ∀ x ∈ U, ∀ t ∈ Ico s T, ‖iteratedDeriv i (fun y => v y t) x‖ ≤ C) := by
      by_cases hi : i < j
      · obtain ⟨C, hC, hb⟩ := ih i hi
        exact ⟨C, hC, fun _ => hb⟩
      · exact ⟨0, le_rfl, fun h => (hi h).elim⟩
    choose Q hQpos hQbound using hQ
    choose A hApos hAbound using hA
    obtain ⟨R, hR, hRbound⟩ := hinit j
    let C := gronwallBound R (Q 0)
      (∑ i ∈ Finset.range j, (j.choose i : ℝ) * Q (j - i) * A i) (T - s)
    refine ⟨max 0 C, le_max_left _ _, fun x hx t ht => ?_⟩
    exact (norm_iteratedDeriv_le_of_deriv_eq_neg_mul hU hV hv hx ht hwindow
      (fun r hr => (hq x hx r hr).of_le (hfin j)) heq
      (fun i hi r hr => hQbound i hi x hx r hr)
      (fun i hi r hr => hAbound i hi x hx r hr) (hRbound x hx)).trans (le_max_right _ _)

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/ODE/ScalarParameterDerivatives.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ArcLengthTensorBounds.lean ======
section


noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem iterated_ds_slice_congr (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    {f h : ℝ → ℝ → ℝ} {t : ℝ} (heq : ∀ x, f x t = h x t) (m : ℕ) (x : ℝ) :
    (c.ds g)^[m] f x t = (c.ds g)^[m] h x t := by
  induction m generalizing x with
  | zero => exact heq x
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ds]
    rw [funext ih]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem iterated_ds_add (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (f h : ℝ → ℝ → ℝ) (t : ℝ) (ht : t ∈ J)
    (hf : ContDiff ℝ ∞ (fun x => f x t)) (hh : ContDiff ℝ ∞ (fun x => h x t))
    (m : ℕ) (x : ℝ) :
    (c.ds g)^[m] (fun y τ => f y τ + h y τ) x t =
      (c.ds g)^[m] f x t + (c.ds g)^[m] h x t := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    change (c.speed g x t)⁻¹ * deriv (fun y => (c.ds g)^[m] (fun z τ => f z τ + h z τ) y t) x = _
    rw [funext ih, deriv_fun_add
      ((c.iterated_ds_contDiff g hc hi f t ht hf m).differentiable (by simp) x)
      ((c.iterated_ds_contDiff g hc hi h t ht hh m).differentiable (by simp) x), mul_add]
    rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem iterated_ds_sum (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ → ℝ) (t : ℝ) (ht : t ∈ J)
    (hf : ∀ i ∈ S, ContDiff ℝ ∞ (fun x => f i x t)) (m : ℕ) (x : ℝ) :
    (c.ds g)^[m] (fun y τ => ∑ i ∈ S, f i y τ) x t =
      ∑ i ∈ S, (c.ds g)^[m] (f i) x t := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    change (c.speed g x t)⁻¹ * deriv (fun y => (c.ds g)^[m] (fun z τ => ∑ i ∈ S, f i z τ) y t) x = _
    rw [funext ih, deriv_fun_sum (fun i hiS =>
      (c.iterated_ds_contDiff g hc hi (f i) t ht (hf i hiS) m).differentiable (by simp) x), Finset.mul_sum]
    rfl

private def tensorTangentJet (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    {r : ℕ} (A : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) r)
    (j : ℕ) (v : Fin (r + j) → ℕ) (x t : ℝ) : ℝ :=
  iterCov (g t) r (A t) j (c.lift x t)
    (fun i => c.iteratedDs g (v i) (c.unitTangent g) x t)

private theorem tensorTangentJet_contDiff (c : CurveMap M)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {r : ℕ} (A : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) r)
    (j : ℕ) (v : Fin (r + j) → ℕ) (t : ℝ) (ht : t ∈ J) :
    ContDiff ℝ ∞ (fun x => tensorTangentJet c g A j v x t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact c.contDiffAt_tensor_eval (iterCov (g t) r (A t) j)
    (fun i => c.iteratedDs g (v i) (c.unitTangent g)) x t
    ((contMDiffOn_univ.mp (c.space_slice_contMDiffOn J hc t ht)) x)
    (fun i => c.iteratedDs_contMDiff g hc hi _ t ht
      (c.unitTangent_contMDiff g J hc hi t ht) (v i) x)

private theorem ds_tensorTangentJet (c : CurveMap M)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {r : ℕ} (A : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) r)
    (j : ℕ) (v : Fin (r + j) → ℕ) (x t : ℝ) (ht : t ∈ J) :
    c.ds g (tensorTangentJet c g A j v) x t =
      tensorTangentJet c g A (j + 1) (Fin.cons 0 v) x t +
      ∑ i, tensorTangentJet c g A j (Function.update v i (v i + 1)) x t := by
  classical
  let Z := fun d => c.iteratedDs g d (c.unitTangent g)
  have hZ (d : ℕ) : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => (⟨c.lift y t, Z d y t⟩ : TangentBundle I M)) :=
    c.iteratedDs_contMDiff g hc hi _ t ht (c.unitTangent_contMDiff g J hc hi t ht) d
  have hγ := contMDiffOn_univ.mp (c.space_slice_contMDiffOn J hc t ht)
  have hh := c.ds_tensor_eval g (fun τ => iterCov (g τ) r (A τ) j)
    (fun i => Z (v i)) x t ((hγ x).mdifferentiableAt (by simp))
    (fun i => chartRep_diff _ _ (hZ (v i)) x)
  have hsucc (d : ℕ) : c.Ds g (Z d) = Z (d + 1) := by
    simp only [Z, CurveMap.iteratedDs, Function.iterate_succ_apply']
  simp_rw [hsucc] at hh
  have hv (i : Fin (r + j)) : (fun l => Z (Function.update v i (v i + 1) l) x t) =
      Function.update (fun l => Z (v l) x t) i (Z (v i + 1) x t) := by
    funext l
    by_cases hl : l = i
    · subst l; simp
    · simp only [Function.update_of_ne hl]
  have hhead : (fun i => Z (Fin.cons (α := fun _ : Fin (r + j + 1) => ℕ) 0 v i) x t) =
      Fin.cons (c.unitTangent g x t) (fun i => Z (v i) x t) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  simp_rw [← hv] at hh
  simp only [LeviCivita_eq_leviCivitaConnectionOfMetric] at hh
  change c.ds g (tensorTangentJet c g A j v) x t = _ at hh
  rw [hh]
  congr 1
  change _ = covStep (g t) (r + j) (iterCov (g t) r (A t) j) (c.lift x t)
    (fun i => Z (Fin.cons (α := fun _ : Fin (r + j + 1) => ℕ) 0 v i) x t)
  rw [covStep_apply, hhead]

private theorem exists_iterated_ds_tensorTangentJet_bound (c : CurveMap M)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {r : ℕ} (A : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) r)
    (hambient : ∀ j, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (normSq0S (g t) (c.lift x t) (r + j)
        (iterCov (g t) r (A t) j (c.lift x t))) ≤ C)
    (hjets : ∀ j, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (c.normSq g (c.iteratedDs g j (c.unitTangent g)) x t) ≤ C)
    (m j : ℕ) (v : Fin (r + j) → ℕ) :
    ∃ C : ℝ, ∀ x t, t ∈ J → |(c.ds g)^[m] (tensorTangentJet c g A j v) x t| ≤ C := by
  classical
  induction m generalizing j with
  | zero =>
    obtain ⟨C, hC⟩ := hambient j
    choose B hB using hjets
    let P := fun k => max 0 (B k)
    have hP (k : ℕ) : 0 ≤ P k := le_max_left _ _
    refine ⟨max 0 C * ∏ i, P (v i), fun x t ht => ?_⟩
    change |iterCov (g t) r (A t) j (c.lift x t)
      (fun i => c.iteratedDs g (v i) (c.unitTangent g) x t)| ≤ _
    refine (abs_apply_le_norm0S (g t) (c.lift x t) (r + j) _ _).trans ?_
    apply mul_le_mul ((hC x t ht).trans (le_max_right _ _))
    · exact Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
        (fun i _ => (hB (v i) x t ht).trans (le_max_right _ _))
    · exact Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)
    · exact le_max_left _ _
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih (j + 1) (Fin.cons 0 v)
    have hterm := fun i : Fin (r + j) => ih j (Function.update v i (v i + 1))
    choose B hB using hterm
    refine ⟨C + ∑ i, B i, fun x t ht => ?_⟩
    have heq := fun y => ds_tensorTangentJet c g hc hi A j v y t ht
    rw [Function.iterate_succ_apply]
    rw [iterated_ds_slice_congr c g
      (h := fun y τ => tensorTangentJet c g A (j + 1) (Fin.cons 0 v) y τ +
        ∑ i, tensorTangentJet c g A j (Function.update v i (v i + 1)) y τ) heq m x]
    rw [iterated_ds_add c g hc hi _ _ t ht
      (tensorTangentJet_contDiff c g hc hi A (j + 1) (Fin.cons 0 v) t ht)
      (ContDiff.sum (fun i _ => tensorTangentJet_contDiff c g hc hi A j
        (Function.update v i (v i + 1)) t ht)) m x]
    rw [iterated_ds_sum c g hc hi Finset.univ _ t ht
      (fun i _ => tensorTangentJet_contDiff c g hc hi A j
        (Function.update v i (v i + 1)) t ht) m x]
    exact (abs_add_le _ _).trans (add_le_add (hC x t ht)
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hB i x t ht))))

theorem exists_iterated_ds_tensor_unitTangent_bound (c : CurveMap M)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {r : ℕ} (A : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) r)
    (hambient : ∀ j, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (normSq0S (g t) (c.lift x t) (r + j)
        (iterCov (g t) r (A t) j (c.lift x t))) ≤ C)
    (hjets : ∀ j, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (c.normSq g (c.iteratedDs g j (c.unitTangent g)) x t) ≤ C)
    (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x t, t ∈ J →
      |(c.ds g)^[m] (fun y τ => A τ (c.lift y τ)
        (fun _ => c.unitTangent g y τ)) x t| ≤ C := by
  obtain ⟨C, hC⟩ := exists_iterated_ds_tensorTangentJet_bound c g hc hi A hambient hjets m 0 (fun _ => 0)
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun x t ht => ?_⟩
  exact (hC x t ht).trans (le_max_right _ _)

theorem exists_iterated_ds_ricciTangent_bound (c : CurveMap M)
    (G : SolutionFamily (I := I) (M := M)) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (hambient : ∀ j, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (normSq0S (G.metric t) (c.lift x t) (2 + j)
        (iterCov (G.metric t) 2 (G.ricci t) j (c.lift x t))) ≤ C)
    (hjets : ∀ j, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (c.normSq G.metric (c.iteratedDs G.metric j (c.unitTangent G.metric)) x t) ≤ C)
    (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x t, t ∈ J → |(c.ds G.metric)^[m] (c.ricciTangent G) x t| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := c.exists_iterated_ds_tensor_unitTangent_bound G.metric hc hi G.ricci
    hambient hjets m
  refine ⟨C, hC, fun x t ht => ?_⟩
  have heq : (fun y τ => G.ricci τ (c.lift y τ) (fun _ => c.unitTangent G.metric y τ)) =
      c.ricciTangent G := by
    funext y τ
    unfold ricciTangent
    rw [SolutionFamily.ricci_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [heq] at hbound
  exact hbound x t ht

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ArcLengthTensorBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParameterDerivatives.lean ======
section


open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace CurveMap

theorem iterate_ds_eq_weightedDeriv (c : CurveMap M)
    (g : ℝ → SmoothRiemannianMetric I M) (f : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    (fun x => (c.ds g)^[k] f x t) =
      (DifferentialGeometry.Analysis.weightedDeriv (fun x => (c.speed g x t)⁻¹))^[k]
        (fun x => f x t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    funext x
    simp only [Function.iterate_succ_apply', ds, DifferentialGeometry.Analysis.weightedDeriv]
    rw [ih]

theorem exists_iteratedDeriv_bound_of_iterate_ds (c : CurveMap M)
    (g : ℝ → SmoothRiemannianMetric I M) (q : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) (n : ℕ)
    (hv : ∀ p ∈ S, ContDiffAt ℝ ((n - 1 : ℕ) : ℕ∞ω) (fun y => c.speed g y p.2) p.1)
    (hq : ∀ p ∈ S, ContDiffAt ℝ n (fun y => q y p.2) p.1)
    (hvn : ∀ p ∈ S, c.speed g p.1 p.2 ≠ 0)
    (hvb : ∀ i < n, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S,
      ‖iteratedDeriv i (fun y => c.speed g y p.2) p.1‖ ≤ C)
    (hqb : ∀ k ≤ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ‖(c.ds g)^[k] q p.1 p.2‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ‖iteratedDeriv n (fun y => q y p.2) p.1‖ ≤ C := by
  have hb := DifferentialGeometry.Analysis.exists_iteratedDeriv_bound_of_weightedDeriv n
    (fun p : S => p.val.1) (fun p : S => fun y => c.speed g y p.val.2)
    (fun p : S => fun y => q y p.val.2) (fun p => hv p.val p.property)
    (fun p => hq p.val p.property) (fun p => hvn p.val p.property)
    (fun i hi => by
      obtain ⟨C, hC, hb⟩ := hvb i hi
      exact ⟨C, hC, fun p => hb p.val p.property⟩)
    (fun k hk => by
      obtain ⟨C, hC, hb⟩ := hqb k hk
      refine ⟨C, hC, fun p => ?_⟩
      rw [← c.iterate_ds_eq_weightedDeriv g q k p.val.2]
      exact hb p.val p.property)
  obtain ⟨C, hC, hb⟩ := hb
  exact ⟨C, hC, fun p hp => hb ⟨p, hp⟩⟩

end CurveMap
end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParameterDerivatives.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RicciDerivativeBounds.lean ======
section


open Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    {D : RealTimeInterval} {a b : ℝ}

omit [SigmaCompactSpace M] in
theorem RicciBackground.exists_iterCov_ricci_bound
    [I.Boundaryless] [CompactSpace M]
    (B : RicciBackground (I := I) (M := M) D a b) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Icc a b, ∀ p : M,
        normSq0S (B.family.metric t) p (2 + m)
          (iterCov (B.family.metric t) 2 (B.family.ricci t) m p) ≤ C ^ 2 := by
  let F : SolutionOn (I := I) (M := M) D := ⟨B.family⟩
  obtain ⟨_, _, hbound⟩ := rfs_csf_background F B.equation B.lt B.regular
  obtain ⟨K, _, hRm⟩ := hbound m
  let N : ℝ := (Module.finrank ℝ E : ℝ) ^ ((2 + m) + 2) * K ^ 2
  have hN : 0 ≤ N := by
    dsimp only [N]
    positivity
  let C : ℝ := N + 1
  have hC : 0 < C := by
    dsimp only [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro t ht p
  have htower := ricTower_normSq_le F t m p
  change normSq0S (B.family.metric t) p (2 + m)
      (iterCov (B.family.metric t) 2 (B.family.ricci t) m p) ≤
    (Module.finrank ℝ E : ℝ) ^ ((2 + m) + 2) *
      normSq0S (B.family.metric t) p (4 + m)
        (nablaKRm04Field F t m p) at htower
  have hboundN : normSq0S (B.family.metric t) p (2 + m)
      (iterCov (B.family.metric t) 2 (B.family.ricci t) m p) ≤ N :=
    htower.trans (mul_le_mul_of_nonneg_left (hRm t ht p)
      (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) ^ ((2 + m) + 2)))
  exact hboundN.trans (by
    dsimp only [C]
    nlinarith only [hN, sq_nonneg (N + 1)])

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RicciDerivativeBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParameterSpeedBounds.lean ======
section


open Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
private theorem iterated_ds_add_eq (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (f h : ℝ → ℝ → ℝ) (t : ℝ) (ht : t ∈ J)
    (hf : ContDiff ℝ ∞ (fun x => f x t)) (hh : ContDiff ℝ ∞ (fun x => h x t))
    (m : ℕ) (x : ℝ) :
    (c.ds g)^[m] (fun y τ => f y τ + h y τ) x t =
      (c.ds g)^[m] f x t + (c.ds g)^[m] h x t := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    change (c.speed g x t)⁻¹ * deriv (fun y => (c.ds g)^[m] (fun z τ => f z τ + h z τ) y t) x = _
    rw [funext ih, deriv_fun_add
      ((c.iterated_ds_contDiff g hc hi f t ht hf m).differentiable (by simp) x)
      ((c.iterated_ds_contDiff g hc hi h t ht hh m).differentiable (by simp) x), mul_add]
    rfl

variable [CompactSpace M] {D : RealTimeInterval} {a b : ℝ}

theorem exists_iterated_ds_q_bounds_on_Ico_of_curvature_le
    (B : RicciBackground (I := I) (M := M) D a b) {T : ℝ}
    (haT : a < T) (hTb : T ≤ b) (c : CurveMap M)
    (hc : c.IsSolutionOn B.family.metric (Ico a T)) {K : ℝ}
    (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    (s : ℝ) (has : a < s) :
    ∀ m, ∃ C : ℝ, 0 < C ∧ ∀ x t, t ∈ Ico s T →
      |(c.ds B.family.metric)^[m] (c.q B.family) x t| ≤ C := by
  have hsub : Ico s T ⊆ Ico a T := fun t ht => ⟨has.le.trans ht.1, ht.2⟩
  have hsm : c.SmoothOn (I := I) (Ico s T) := hc.smooth.mono (prod_mono_right hsub)
  have him : c.ImmersedOn (I := I) (Ico s T) := fun x t ht => hc.immersed x t (hsub ht)
  have hT := c.exists_iteratedDs_unitTangent_bounds_on_Ico_of_curvature_le B haT hTb hc hcurv s has
  have hH := c.exists_iterated_ds_curvatureSq_bounds_on_Ico_of_curvature_le B haT hTb hc hcurv s has
  have hR (j : ℕ) : ∃ C : ℝ, ∀ x t, t ∈ Ico s T →
      Real.sqrt (normSq0S (B.family.metric t) (c.lift x t) (2 + j)
        (iterCov (B.family.metric t) 2 (B.family.ricci t) j (c.lift x t))) ≤ C := by
    obtain ⟨C, hC, hb⟩ := B.exists_iterCov_ricci_bound j
    exact ⟨C, fun x t ht => Real.sqrt_le_iff.mpr ⟨hC.le,
      hb t ⟨has.le.trans ht.1, ht.2.le.trans hTb⟩ (c.lift x t)⟩⟩
  intro m
  obtain ⟨CH, hCH⟩ := hH m
  obtain ⟨CR, hCR, hbR⟩ := c.exists_iterated_ds_ricciTangent_bound B.family hsm him hR hT m
  refine ⟨max 1 (CH + CR), zero_lt_one.trans_le (le_max_left _ _), fun x t ht => ?_⟩
  have hTs := c.unitTangent_contMDiff B.family.metric (Ico s T) hsm him t ht
  have hRs : ContDiff ℝ ∞ (fun y => c.ricciTangent B.family y t) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    exact contDiffWithinAt_univ.mp
      (c.contDiffWithinAt_ricciTangent_slice (B.family.metric t) (Ico s T)
        hsm (c.unitTangent B.family.metric) (c.unitTangent B.family.metric) y t ht hTs hTs)
  change |(c.ds B.family.metric)^[m]
    (fun y τ => c.curvatureSq B.family.metric y τ + c.ricciTangent B.family y τ) x t| ≤ _
  rw [iterated_ds_add_eq c B.family.metric hsm him _ _ t ht
    (c.curvatureSq_contDiff B.family.metric (Ico s T) hsm him t ht) hRs m x]
  exact ((abs_add_le _ _).trans (add_le_add (hCH x t ht) (hbR x t ht))).trans
    (le_max_right _ _)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
variable {D : RealTimeInterval} {a b T : ℝ}

namespace CurveMap

theorem deriv_speed_Ioo (B : RicciBackground (I := I) (M := M) D a b)
    (hTb : T ≤ b) (c : CurveMap M)
    (hc : c.IsSolutionOn B.family.metric (Ico a T)) {t : ℝ} (ht : t ∈ Ioo a T) (x : ℝ) :
    deriv (c.speed B.family.metric x) t =
      -(c.q B.family x t * c.speed B.family.metric x t) := by
  obtain ⟨u, htu, huT⟩ := exists_between ht.2
  have hau : a < u := ht.1.trans htu
  have hsub : Icc a u ⊆ Ico a T := fun r hr => ⟨hr.1, hr.2.trans_lt huT⟩
  have hc' : c.IsSolutionOn B.family.metric (Icc a u) :=
    hc.mono hsub (fun r hr => ((uniqueDiffOn_Icc hau) r hr).uniqueMDiffWithinAt)
  have heq := (rfs_csf_speed B hau (Icc_subset_Icc le_rfl (huT.le.trans hTb))
    c hc' x t ⟨ht.1.le, htu.le⟩).1
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 htu)] at heq
  simpa only [neg_mul] using heq

omit [SigmaCompactSpace M] in
theorem contDiff_q_slice (G : SolutionFamily (I := I) (M := M)) (c : CurveMap M)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {t : ℝ} (ht : t ∈ J) : ContDiff ℝ ∞ (fun x => c.q G x t) := by
  have hT := c.unitTangent_contMDiff G.metric J hc hi t ht
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((c.curvatureSq_contDiff G.metric J hc hi t ht).contDiffAt).add
    (contDiffWithinAt_univ.mp (c.contDiffWithinAt_ricciTangent_slice (G.metric t) J hc
      (c.unitTangent G.metric) (c.unitTangent G.metric) x t ht hT hT))

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M]
  [I.Boundaryless] in
private theorem exists_iteratedDeriv_speed_bound (c : CurveMap M)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {t : ℝ} (ht : t ∈ J) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖iteratedDeriv n (fun y => c.speed g y t) x‖ ≤ C := by
  have hsp := c.speed_contDiff g J hc hi t ht
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun y => c.lift y t) :=
    contMDiffOn_univ.mp (c.space_slice_contMDiffOn J hc t ht)
  have hper : Function.Periodic (fun x => c.speed g x t) 1 :=
    fun x => c.speed_add_period g t x (hγ.mdifferentiableAt (by norm_num))
  have hpern : Function.Periodic (iteratedDeriv n (fun y => c.speed g y t)) 1 := by
    intro x
    have h := congrFun (iteratedDeriv_comp_add_const n (fun y => c.speed g y t) 1) x
    rw [show (fun z => c.speed g (z + 1) t) = (fun z => c.speed g z t) from funext hper] at h
    exact h.symm
  exact DifferentialGeometry.Analysis.exists_bound_of_continuous_unit_periodic
    (hsp.continuous_iteratedDeriv n (by exact_mod_cast le_top)) hpern

theorem exists_iteratedDeriv_speed_bounds_of_iterate_ds_q_bounds
    (B : RicciBackground (I := I) (M := M) D a b)
    (hTb : T ≤ b) (c : CurveMap M)
    (hc : c.IsSolutionOn B.family.metric (Ico a T)) {s : ℝ} (has : a < s)
    (hqb : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, t ∈ Ico s T →
      ‖(c.ds B.family.metric)^[j] (c.q B.family) x t‖ ≤ C) :
    ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, t ∈ Ico s T →
      ‖iteratedDeriv j (fun y => c.speed B.family.metric y t) x‖ ≤ C := by
  by_cases hsT : s < T
  · have hs : s ∈ Ico a T := ⟨has.le, hsT⟩
    have hwindow : Ico s T ⊆ Ioo a T := fun t ht => ⟨has.trans_le ht.1, ht.2⟩
    have hco : Ioo a T ⊆ Ico a T := fun t ht => ⟨ht.1.le, ht.2⟩
    have hsp := Field.smoothOn_speed B.family.metric B.smooth
      (fun t (ht : t ∈ Ioo a T) => B.regular ⟨ht.1.le, ht.2.le.trans hTb⟩)
      c (hc.smooth.mono (Set.prod_mono Subset.rfl hco))
      (fun x t ht => hc.immersed x t (hco ht))
    have hb := DifferentialGeometry.Analysis.exists_iteratedDeriv_bounds_of_weightedDeriv_and_deriv_eq_neg_mul
      (v := c.speed B.family.metric) (q := c.q B.family)
      (U := univ) (V := Ioo a T) isOpen_univ isOpen_Ioo hsp hwindow
      (fun x _ t ht => (c.contDiff_q_slice B.family hc.smooth hc.immersed (hco (hwindow ht))).contDiffAt)
      (fun x _ t ht => (c.speed_pos B.family.metric hc.immersed x t (hco (hwindow ht))).ne')
      (fun t ht x _ => c.deriv_speed_Ioo B hTb hc (hwindow ht) x)
      (fun j => by
        obtain ⟨C, hC, hbound⟩ := c.exists_iteratedDeriv_speed_bound B.family.metric hc.smooth hc.immersed hs j
        exact ⟨C, hC.le, fun x _ => hbound x⟩)
      (fun j => by
        obtain ⟨C, hC, hbound⟩ := hqb j
        refine ⟨C, hC, fun x _ t ht => ?_⟩
        rw [← c.iterate_ds_eq_weightedDeriv B.family.metric (c.q B.family) j t]
        exact hbound x t ht)
    exact fun j => by
      obtain ⟨C, hC, hbound⟩ := hb j
      exact ⟨C, hC, fun x t ht => hbound x (mem_univ x) t ht⟩
  · exact fun j => ⟨0, le_rfl, fun x t ht => (hsT (ht.1.trans_lt ht.2)).elim⟩

end CurveMap
end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening


namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval} {a b : ℝ}

theorem exists_iteratedDeriv_speed_bounds_on_Ico_of_curvature_le
    (B : RicciBackground (I := I) (M := M) D a b) {T : ℝ}
    (haT : a < T) (hTb : T ≤ b) (c : CurveMap M)
    (hc : c.IsSolutionOn B.family.metric (Ico a T)) {K : ℝ}
    (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    (s : ℝ) (has : a < s) :
    ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, t ∈ Ico s T →
      ‖iteratedDeriv j (fun y => c.speed B.family.metric y t) x‖ ≤ C := by
  apply c.exists_iteratedDeriv_speed_bounds_of_iterate_ds_q_bounds B hTb hc has
  intro j
  obtain ⟨C, hC, hb⟩ := c.exists_iterated_ds_q_bounds_on_Ico_of_curvature_le
    B haT hTb hc hcurv s has j
  exact ⟨C, hC.le, fun x t ht => by simpa only [Real.norm_eq_abs] using hb x t ht⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ParameterSpeedBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SpeedBounds.lean ======
section


section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace CurveMap

theorem speed_continuous (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (t : ℝ) (hc : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun x => c.lift x t)) :
    Continuous (fun x => c.speed g x t) := by
  have hone : Continuous (fun x : ℝ =>
      (TotalSpace.mk' ℝ x (1 : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    ((contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ => (1 : ℝ))).mpr
      (contDiff_const (n := 0))).continuous
  have hX : Continuous (fun x =>
      (TotalSpace.mk' E (c.lift x t) (c.X (I := I) x t) : TangentBundle I M)) :=
    (hc.continuous_tangentMap le_rfl).comp hone
  have hq : Continuous (fun x => (g t).inner (c.lift x t)
      (c.X (I := I) x t) (c.X (I := I) x t)) := by
    have hb : Continuous (fun x =>
        TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (c.lift x t)
          ((g t).inner (c.lift x t) (c.X (I := I) x t) (c.X (I := I) x t))) :=
      ((g t).contMDiff.continuous.comp hc.continuous).clm_bundle_apply₂
        (F₁ := E) (F₂ := E) hX hX
    apply continuous_iff_continuousAt.mpr
    intro x
    have hx := hb.continuousAt (x := x)
    rw [FiberBundle.continuousAt_totalSpace] at hx
    exact hx.2
  exact Real.continuous_sqrt.comp hq

theorem exists_speed_bounds (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (t : ℝ) (hc : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun x => c.lift x t))
    (hi : ∀ x, c.X (I := I) x t ≠ 0) :
    ∃ m b : ℝ, 0 < m ∧ 0 < b ∧ ∀ x : ℝ, m ≤ c.speed g x t ∧ c.speed g x t ≤ b := by
  have hs := c.speed_continuous g t hc
  have hp : Function.Periodic (fun x => c.speed g x t) 1 := fun x =>
    c.speed_add_period g t x (hc.mdifferentiableAt (by simp))
  have hK := hp.compact_of_continuous one_ne_zero hs
  obtain ⟨m, hm, hmb⟩ := hK.exists_forall_le' continuousOn_id (by
    rintro _ ⟨x, rfl⟩
    exact Real.sqrt_pos.2 ((g t).pos _ _ (hi x)))
  obtain ⟨b, hb⟩ := hK.bddAbove
  have hbpos : 0 < b := (Real.sqrt_pos.2 ((g t).pos _ _ (hi 0))).trans_le (hb (mem_range_self 0))
  exact ⟨m, b, hm, hbpos, fun x => ⟨hmb _ (mem_range_self x), hb (mem_range_self x)⟩⟩

theorem exists_inv_speed_sq_bounds (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (t : ℝ) (hc : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun x => c.lift x t))
    (hi : ∀ x, c.X (I := I) x t ≠ 0) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
      ∀ x : ℝ, a ≤ (c.speed g x t ^ 2)⁻¹ ∧ (c.speed g x t ^ 2)⁻¹ ≤ A := by
  obtain ⟨m, b, hm, hb, hbound⟩ := c.exists_speed_bounds g t hc hi
  refine ⟨(b ^ 2)⁻¹, (m ^ 2)⁻¹, by positivity, by positivity, ?_⟩
  intro x
  have hs := Real.sqrt_pos.2 ((g t).pos _ _ (hi x))
  constructor
  · exact (inv_le_inv₀ (sq_pos_of_pos hb) (sq_pos_of_pos hs)).2
      (pow_le_pow_left₀ hs.le (hbound x).2 2)
  · exact (inv_le_inv₀ (sq_pos_of_pos hs) (sq_pos_of_pos hm)).2
      (pow_le_pow_left₀ hm.le (hbound x).1 2)

end CurveMap

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

end

section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval} {a b : ℝ}

namespace CurveMap

theorem speed_exponential_bounds_Ico
    (B : RicciBackground (I := I) (M := M) D a b) {T : ℝ} (hTb : T ≤ b)
    (c : CurveMap M) (hc : c.IsSolutionOn B.family.metric (Ico a T))
    {K : ℝ} (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    (x t : ℝ) (ht : t ∈ Ico a T) :
    c.speed B.family.metric x a * Real.exp (-(K ^ 2 + B.B₀) * (t - a)) ≤
      c.speed B.family.metric x t ∧
    c.speed B.family.metric x t ≤
      c.speed B.family.metric x a * Real.exp (B.B₀ * (t - a)) := by
  rcases lt_or_eq_of_le ht.1 with hat | heq
  · have hsub : Icc a t ⊆ Ico a T := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hc' : c.IsSolutionOn B.family.metric (Icc a t) :=
      hc.mono hsub (fun s hs => ((uniqueDiffOn_Icc hat) s hs).uniqueMDiffWithinAt)
    exact speed_exponential_bounds B hat
      (Set.Icc_subset_Icc le_rfl (ht.2.le.trans hTb)) c hc' K
      (fun y s hs => hcurv y s (hsub hs)) x t ⟨ht.1, le_rfl⟩
  · simp [← heq]

theorem exists_speed_bounds_of_curvature_le_Ico
    (B : RicciBackground (I := I) (M := M) D a b) {T : ℝ} (haT : a < T) (hTb : T ≤ b)
    (c : CurveMap M) (hc : c.IsSolutionOn B.family.metric (Ico a T))
    {K : ℝ} (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K) :
    ∃ m C : ℝ, 0 < m ∧ 0 < C ∧
      ∀ x t, t ∈ Ico a T → m ≤ c.speed B.family.metric x t ∧
        c.speed B.family.metric x t ≤ C := by
  have ha : a ∈ Ico a T := ⟨le_rfl, haT⟩
  have hslice : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun x => c.lift x a) :=
    (contMDiffOn_univ.mp (c.space_slice_contMDiffOn (Ico a T) hc.smooth a ha)).of_le
      (by simp)
  obtain ⟨m, C, hm, hC, hbase⟩ := c.exists_speed_bounds B.family.metric a hslice
    (fun x => hc.immersed x a ha)
  refine ⟨m * Real.exp (-(K ^ 2 + B.B₀) * (T - a)),
    C * Real.exp (B.B₀ * (T - a)), mul_pos hm (Real.exp_pos _),
    mul_pos hC (Real.exp_pos _), ?_⟩
  intro x t ht
  obtain ⟨hlower, hupper⟩ := c.speed_exponential_bounds_Ico B hTb hc hcurv x t ht
  have hlowexp : Real.exp (-(K ^ 2 + B.B₀) * (T - a)) ≤
      Real.exp (-(K ^ 2 + B.B₀) * (t - a)) := by
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left (sub_le_sub_right ht.2.le a)
      (neg_nonpos.mpr (add_nonneg (sq_nonneg K) B.B₀_nonneg))
  have hupexp : Real.exp (B.B₀ * (t - a)) ≤ Real.exp (B.B₀ * (T - a)) := by
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le a) B.B₀_nonneg
  constructor
  · exact (mul_le_mul (hbase x).1 hlowexp (Real.exp_nonneg _) (c.speed_nonneg _ _ _)).trans
      hlower
  · exact hupper.trans (mul_le_mul (hbase x).2 hupexp (Real.exp_nonneg _) hC.le)

end CurveMap

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SpeedBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Family/CovariantDerivativeBounds.lean ======
section


noncomputable section

open Set Filter Bundle Manifold
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff BigOperators Topology

namespace DifferentialGeometry.Geometry.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

private theorem tensor_iterCov_components_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (hJ : UniqueDiffOn ℝ J)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {r : ℕ} (A : Tensor0SField (I := I) (M := M) ∞ r)
    (x₀ : M) (k : ℕ) (n : Fin (r + k) → CoordinateIdx (𝕜 := ℝ) E) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => iterCov (g p.1) r A k p.2
        (frameTuple (coordinateFrameAt (I := I) x₀) p.2 n))
      (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
  have hsub : chartLeviCivitaGoodSet (I := I) x₀ ⊆ coordinateFrameSet (I := I) x₀ :=
    fun _ hx => chartLeviCivitaGoodSet_mem_baseSet hx
  have hbase : ∀ n : Fin r → CoordinateIdx (𝕜 := ℝ) E,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => frameComp0S A (coordinateFrameAt (I := I) x₀) p.2 n)
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀) := by
    intro n p hp
    have hx : p.2 ∈ coordinateFrameSet (I := I) x₀ :=
      chartLeviCivitaGoodSet_mem_baseSet hp.2
    have he := DifferentialGeometry.TensorMultilinear.contMDiffAt_section_apply
      (T := fun y : M => A y) (A.contMDiff p.2)
      (fun a : Fin r => coordinateFrameAt (I := I) x₀ (n a))
      (fun a => (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
        (coordinateFrameSet_open (I := I) x₀) hx (n a))
    exact (he.comp p contMDiffAt_snd).contMDiffWithinAt
  have hc := iterCovComp_joint_contMDiffOn J (chartLeviCivitaGoodSet (I := I) x₀)
    (chartLeviCivitaGoodSet_isOpen (I := I) x₀) (coordinateFrameAt (I := I) x₀)
    (fun i => ((coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffOn i).mono hsub)
    (fun t x => christoffelSymbolInFrame (leviCivitaConnectionOfMetric (g t))
      (coordinateFrameAt (I := I) x₀) (coordinateFrameAt_isLocalFrame_one (I := I) x₀) x)
    (fun _ => frameComp0S A (coordinateFrameAt (I := I) x₀))
    (fun i j l => connectionComponents_contMDiffOn g J hgram hJ x₀ i j l)
    hbase k n
  apply hc.congr
  intro p hp
  exact (iterCovComp_eq_iterCov (g p.1) A (coordinateFrameAt (I := I) x₀)
    (coordinateFrameAt_isLocalFrame_one (I := I) x₀) (coordinateFrameSet_open (I := I) x₀)
    k (hsub hp.2) n).symm

private theorem tensor_iterCov_normSq_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (hJ : UniqueDiffOn ℝ J)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x₀ p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {r : ℕ} (A : Tensor0SField (I := I) (M := M) ∞ r) (k : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normSq0S (g p.1) p.2 (r + k)
        (iterCov (g p.1) r A k p.2))
      (J ×ˢ (univ : Set M)) := by
  classical
  intro p hp
  let u := chartLeviCivitaGoodSet (I := I) p.2
  let frame := coordinateFrameAt (I := I) p.2
  let inv := fun q : ℝ × M => fun i j : CoordinateIdx (𝕜 := ℝ) E =>
    inverseMetricFlatModelInChartComponent (g q.1) p.2 i j (extChartAt I p.2 q.2)
  let comp := fun q : ℝ × M => fun n : Fin (r + k) → CoordinateIdx (𝕜 := ℝ) E =>
    iterCov (g q.1) r A k q.2
      (frameTuple frame q.2 n)
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => ∑ ns : Fin (r + k) → CoordinateIdx (𝕜 := ℝ) E,
        ∑ ms : Fin (r + k) → CoordinateIdx (𝕜 := ℝ) E,
          (∏ i : Fin (r + k), inv q (ns i) (ms i)) * comp q ns * comp q ms) (J ×ˢ u) := by
    intro q hq
    refine ContMDiffWithinAt.sum fun ns _ => ContMDiffWithinAt.sum fun ms _ => ?_
    exact ((ContMDiffWithinAt.prod fun i _ =>
      inverseComponents_contMDiffOn g J hgram p.2 (ns i) (ms i) q hq).mul
        (tensor_iterCov_components_contMDiffOn g J hJ hgram A p.2 k ns q hq)).mul
        (tensor_iterCov_components_contMDiffOn g J hJ hgram A p.2 k ms q hq)
  have hn : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => normSq0S (g q.1) q.2 (r + k)
        (iterCov (g q.1) r A k q.2)) (J ×ˢ u) := by
    apply hs.congr
    intro q hq
    have hx := chartLeviCivitaGoodSet_mem_baseSet hq.2
    rw [normSq0S_eq_coord (g q.1) q.2 (r + k) (coordinateFrameAtBasis (I := I) p.2 hx)
      (inv q) (gInvBasisAt (g q.1) p.2 hx)]
    have hb (slots : Fin (r + k) → CoordinateIdx (𝕜 := ℝ) E) :
        (fun j => coordinateFrameAtBasis (I := I) p.2 hx (slots j)) = frameTuple frame q.2 slots := by
      funext j
      exact coordinateFrameAt_basis_apply (I := I) p.2 hx (slots j)
    simp only [coordInner0S, tensor0SComponent_apply, hb]
    rfl
  have hx : p.2 ∈ u := self_mem_chartLeviCivitaGoodSet (I := I) p.2
  apply (hn p ⟨hp.1, hx⟩).mono_of_mem_nhdsWithin
  have hu : {q : ℝ × M | q.2 ∈ u} ∈ 𝓝 p :=
    ((chartLeviCivitaGoodSet_isOpen (I := I) p.2).preimage continuous_snd).mem_nhds hx
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hu] with q hq hqu
  exact ⟨hq.1, hqu⟩

theorem exists_pos_bound_iterCov_on_compact_time
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn (I := I) (M := M) D g)
    {r : ℕ} (A : Tensor0SField (I := I) (M := M) ∞ r) (k : ℕ)
    {K : Set ℝ} {L : Set M} (hK : IsCompact K) (hL : IsCompact L)
    (hKreg : K ⊆ D.regular) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ x ∈ L,
      Real.sqrt (normSq0S (g t) x (r + k)
        (iterCov (g t) r A k x)) ≤ C := by
  have hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (D.regular ×ˢ (Set.univ : Set M)) := by
    intro p hp
    exact (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt
  have hgram := chartGramMatrix_joint_contMDiffOn g D.regular hmetric
  have hn := tensor_iterCov_normSq_contMDiffOn g D.regular D.regular_isOpen.uniqueDiffOn hgram A k
  have hc := hn.continuousOn.sqrt.mono (prod_mono hKreg (subset_univ L))
  obtain ⟨C, hC⟩ := (hK.prod hL).exists_bound_of_continuousOn hc
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro t ht x hx
  have hh := hC (t, x) ⟨ht, hx⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hh
  exact hh.trans (le_max_right _ _)

theorem exists_pos_bound_iterCov_scalar_on_compact
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn (I := I) (M := M) D g)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (k : ℕ)
    {K : Set ℝ} {L : Set M} (hK : IsCompact K) (hL : IsCompact L)
    (hKreg : K ⊆ D.regular) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ x ∈ L,
      Real.sqrt (normSq0S (g t) x (0 + k)
        (iterCov (g t) 0 (Tensor0SField.fromScalarField ∞ f hf) k x)) ≤ C :=
  exists_pos_bound_iterCov_on_compact_time hg (Tensor0SField.fromScalarField ∞ f hf) k hK hL hKreg

end DifferentialGeometry.Geometry.Tensor
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Family/CovariantDerivativeBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SpatialDerivativeBounds.lean ======
section


open scoped ContDiff

namespace DifferentialGeometry.Analysis

private theorem exists_iteratedDeriv_bound_of_scalar {F α : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (n : ℕ) (x : α → ℝ) (f : α → ℝ → F)
    (hf : ∀ a, ContDiffAt ℝ n (f a) (x a))
    (hb : ∀ L : F →L[ℝ] ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a,
      ‖iteratedDeriv n (fun y => L (f a y)) (x a)‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖iteratedDeriv n (f a) (x a)‖ ≤ C := by
  classical
  let b := Module.finBasis ℝ F
  let L (i : Fin (Module.finrank ℝ F)) : F →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap
  choose C hC hbound using fun i => hb (L i)
  refine ⟨∑ i, C i * ‖b i‖, Finset.sum_nonneg fun i _ => mul_nonneg (hC i) (norm_nonneg _), ?_⟩
  intro a
  have hcoord (i : Fin (Module.finrank ℝ F)) :
      ‖b.equivFun (iteratedDeriv n (f a) (x a)) i‖ ≤ C i := by
    have heq : iteratedDeriv n (fun y => L i (f a y)) (x a) =
        L i (iteratedDeriv n (f a) (x a)) := by
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
        show (fun y => L i (f a y)) = L i ∘ f a from rfl,
        (L i).iteratedFDeriv_comp_left (hf a) le_rfl]
      rfl
    have h := hbound i a
    rw [heq] at h
    exact h
  conv_lhs => rw [← b.sum_equivFun (iteratedDeriv n (f a) (x a))]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hcoord i) (norm_nonneg _)

end DifferentialGeometry.Analysis

open Set
open scoped Manifold
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem exists_scalar_derivative_bound (c : CurveMap M)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hambient : ∀ j, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (normSq0S (g t) (c.lift x t) (0 + j)
        (iterCov (g t) 0 (Tensor0SField.fromScalarField ∞ f hf) j (c.lift x t))) ≤ C)
    (hjets : ∀ j, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (c.normSq g (c.iteratedDs g j (c.unitTangent g)) x t) ≤ C)
    (n : ℕ)
    (hvb : ∀ i < n, ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, t ∈ J →
      ‖iteratedDeriv i (fun y => c.speed g y t) x‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, t ∈ J →
      ‖iteratedDeriv n (fun y => f (c.lift y t)) x‖ ≤ C := by
  have hb (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, t ∈ J →
      ‖(c.ds g)^[k] (fun y τ => f (c.lift y τ)) x t‖ ≤ C := by
    obtain ⟨C, hC, hb⟩ := c.exists_iterated_ds_tensor_unitTangent_bound g hc hi
      (fun _ => Tensor0SField.fromScalarField ∞ f hf) hambient hjets k
    refine ⟨C, hC.le, ?_⟩
    simpa only [Tensor0SField.fromScalarField_apply, Real.norm_eq_abs] using hb
  obtain ⟨C, hC, hb⟩ := c.exists_iteratedDeriv_bound_of_iterate_ds g
    (fun y τ => f (c.lift y τ)) (univ ×ˢ J) n
    (fun p hp => (c.speed_contDiff g J hc hi p.2 hp.2).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top))
    (fun p hp => by
      have hq : ContDiffAt ℝ (∞ : ℕ∞ω)
          (fun y => f (c.lift y p.2)) p.1 :=
        (hf.contMDiffAt.comp p.1
          (contMDiffWithinAt_univ.mp
            (c.space_slice_contMDiffWithinAt J hc p.1 p.2 hp.2))).contDiffAt
      exact hq.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun p hp => (c.speed_pos g hi p.1 p.2 hp.2).ne')
    (fun i hi => by
      obtain ⟨C, hC, hb⟩ := hvb i hi
      exact ⟨C, hC, fun p hp => hb p.1 p.2 hp.2⟩)
    (fun k _ => by
      obtain ⟨C, hC, hb⟩ := hb k
      exact ⟨C, hC, fun p hp => hb p.1 p.2 hp.2⟩)
  exact ⟨C, hC, fun x t ht => hb (x, t) ⟨mem_univ _, ht⟩⟩


theorem exists_iteratedDeriv_comp_lift_bound [CompactSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (c : CurveMap M) {D : RealTimeInterval} (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilySmoothOn (I := I) (M := M) D g)
    {K J : Set ℝ} (hK : IsCompact K) (hKreg : K ⊆ D.regular) (hJK : J ⊆ K)
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hjets : ∀ j, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (c.normSq g (c.iteratedDs g j (c.unitTangent g)) x t) ≤ C)
    (n : ℕ)
    (hvb : ∀ i < n, ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, t ∈ J →
      ‖iteratedDeriv i (fun y => c.speed g y t) x‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, t ∈ J →
      ‖iteratedDeriv n (fun y => f (c.lift y t)) x‖ ≤ C := by
  have hmap (x t : ℝ) (ht : t ∈ J) :
      ContDiffAt ℝ n (fun y => f (c.lift y t)) x := by
    have h : ContDiffAt ℝ ∞ (fun y => f (c.lift y t)) x :=
      (hf.contMDiffAt.comp x
        (contMDiffWithinAt_univ.mp (c.space_slice_contMDiffWithinAt J hc x t ht))).contDiffAt
    exact h.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨C, hC, hb⟩ := DifferentialGeometry.Analysis.exists_iteratedDeriv_bound_of_scalar
    n (fun p : ℝ × J => p.1) (fun p : ℝ × J => fun y => f (c.lift y p.2))
    (fun p => hmap p.1 p.2 p.2.property) (fun L => by
      have hLf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => L (f x)) := L.contMDiff.comp hf
      have hambient (j : ℕ) : ∃ C : ℝ, ∀ x t, t ∈ J →
          Real.sqrt (normSq0S (g t) (c.lift x t) (0 + j)
            (iterCov (g t) 0 (Tensor0SField.fromScalarField ∞ (fun x => L (f x)) hLf) j
              (c.lift x t))) ≤ C := by
        obtain ⟨C, _, hb⟩ := DifferentialGeometry.Geometry.Tensor.exists_pos_bound_iterCov_scalar_on_compact
          hg (fun x => L (f x)) hLf j hK isCompact_univ hKreg
        exact ⟨C, fun x t ht => hb t (hJK ht) (c.lift x t) (mem_univ _)⟩
      obtain ⟨C, hC, hb⟩ := exists_scalar_derivative_bound c g hc hi (fun x => L (f x)) hLf
        hambient hjets n hvb
      exact ⟨C, hC, fun p => hb p.1 p.2 p.2.property⟩)
  exact ⟨C, hC, fun x t ht => hb (x, ⟨t, ht⟩)⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap


namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval} {a b : ℝ}

theorem exists_iteratedDeriv_comp_lift_bounds_on_Ico_of_curvature_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (B : RicciBackground (I := I) (M := M) D a b) {T : ℝ}
    (haT : a < T) (hTb : T ≤ b) (c : CurveMap M)
    (hc : c.IsSolutionOn B.family.metric (Ico a T)) {K : ℝ}
    (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (s : ℝ) (has : a < s) :
    ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, t ∈ Ico s T →
      ‖iteratedDeriv j (fun y => f (c.lift y t)) x‖ ≤ C := by
  have hsub : Ico s T ⊆ Ico a T := fun t ht => ⟨has.le.trans ht.1, ht.2⟩
  have hT := c.exists_iteratedDs_unitTangent_bounds_on_Ico_of_curvature_le B haT hTb hc hcurv s has
  have hv := c.exists_iteratedDeriv_speed_bounds_on_Ico_of_curvature_le B haT hTb hc hcurv s has
  intro j
  apply c.exists_iteratedDeriv_comp_lift_bound B.family.metric B.smooth isCompact_Icc
    B.regular (fun t (ht : t ∈ Ico s T) => ⟨has.le.trans ht.1, ht.2.le.trans hTb⟩)
    (hc.smooth.mono (prod_mono_right hsub)) (fun x t ht => hc.immersed x t (hsub ht))
    f hf hT j
  exact fun i _ => hv i

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SpatialDerivativeBounds.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/LeftInverse.lean ======
section


section

open scoped Manifold ContDiff

namespace Function.LeftInverse

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners 𝕜 E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners 𝕜 E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners 𝕜 E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

theorem contMDiffOn_of_comp {f : M₁ → M₂} {r : M₂ → M₁}
    (hleft : LeftInverse r f) {g : M₀ → M₁} {s : Set M₀} {u : Set M₂} {n : ℕ∞ω}
    (hr : ContMDiffOn I₂ I₁ n r u) (hg : ContMDiffOn I₀ I₂ n (f ∘ g) s)
    (hmem : Set.MapsTo (f ∘ g) s u) : ContMDiffOn I₀ I₁ n g s := by
  exact (hr.comp hg hmem).congr (fun x _ => (hleft (g x)).symm)

theorem contMDiff_of_comp {f : M₁ → M₂} {r : M₂ → M₁}
    (hleft : LeftInverse r f) {g : M₀ → M₁} {u : Set M₂} {n : ℕ∞ω}
    (hr : ContMDiffOn I₂ I₁ n r u) (hg : ContMDiff I₀ I₂ n (f ∘ g))
    (hmem : ∀ x, f (g x) ∈ u) : ContMDiff I₀ I₁ n g := by
  exact contMDiffOn_univ.mp
    (hleft.contMDiffOn_of_comp hr hg.contMDiffOn (fun x _ => hmem x))

end Function.LeftInverse

end
end
-- ====== end DifferentialGeometry/Topology/Manifold/LeftInverse.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/EndpointRegularity.lean ======
section


open Set
open scoped Manifold ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {n : WithTop ℕ∞} {f : M × ℝ → N} {S : Set M} {a b : ℝ}

theorem ContMDiffOn.prod_Icc_of_prod_Ico_of_locally_Icc
    (hf : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I' n f (S ×ˢ Ico a b))
    (hb : ∀ x ∈ S, ∃ s < b, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I' n f ((S ∩ V) ×ˢ Icc s b)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I' n f (S ×ˢ Icc a b) := by
  rintro ⟨x, t⟩ ⟨hx, hat, htb⟩
  rcases lt_or_eq_of_le htb with htb | htb
  · apply (hf (x, t) ⟨hx, hat, htb⟩).mono_of_mem_nhdsWithin
    have ht : {p : M × ℝ | p.2 < b} ∈ 𝓝[S ×ˢ Icc a b] (x, t) :=
      continuous_snd.continuousWithinAt (Iio_mem_nhds htb)
    filter_upwards [self_mem_nhdsWithin, ht] with p hp hpt
    exact ⟨hp.1, hp.2.1, hpt⟩
  · change t = b at htb
    subst t
    obtain ⟨s, hsb, V, hV, hxV, hfV⟩ := hb x hx
    apply (hfV (x, b) ⟨⟨hx, hxV⟩, hsb.le, le_rfl⟩).mono_of_mem_nhdsWithin
    have hVn : {p : M × ℝ | p.1 ∈ V} ∈ 𝓝[S ×ˢ Icc a b] (x, b) :=
      continuous_fst.continuousWithinAt (hV.mem_nhds hxV)
    have hsn : {p : M × ℝ | s < p.2} ∈ 𝓝[S ×ˢ Icc a b] (x, b) :=
      continuous_snd.continuousWithinAt (Ioi_mem_nhds hsb)
    filter_upwards [self_mem_nhdsWithin, hVn, hsn] with p hp hpV hps
    exact ⟨⟨hp.1, hpV⟩, hps.le, hp.2.2⟩
end
-- ====== end DifferentialGeometry/Topology/Manifold/EndpointRegularity.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SpatialJets.lean ======
section


open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

variable {E F S : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem contDiffOn_and_continuousOn_spatial_iteratedFDeriv_extChartAt_of_leftInverse
    {G : ℝ → S → M} {f : M → F} {r : F → M} {J : Set ℝ} {V : Set S}
    {U : Set F} (p : M) (hV : IsOpen V) (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) I ∞ r U) (hleft : Function.LeftInverse r f)
    (hUmap : MapsTo (fun q : ℝ × S => f (G q.1 q.2)) (J ×ˢ V) U)
    (hchart : MapsTo (Function.uncurry G) (J ×ˢ V) (extChartAt I p).source)
    (hGs : ∀ t ∈ J, ContDiffOn ℝ ∞ (fun x => f (G t x)) V)
    (hjets : ∀ k : ℕ, ContinuousOn
      (fun q : ℝ × S => iteratedFDeriv ℝ k (fun x => f (G q.1 x)) q.2) (J ×ˢ V)) :
    (∀ t ∈ J, ContDiffOn ℝ ∞ (fun x => extChartAt I p (G t x)) V) ∧
      ∀ k : ℕ, ContinuousOn
        (fun q : ℝ × S => iteratedFDeriv ℝ k
          (fun x => extChartAt I p (G q.1 x)) q.2) (J ×ˢ V) := by
  let Ω : Set F := U ∩ r ⁻¹' (extChartAt I p).source
  have hΩ : IsOpen Ω := by
    apply hr.continuousOn.isOpen_inter_preimage hU
    rw [extChartAt_source]
    exact (chartAt H p).open_source
  have hR : ContDiffOn ℝ ∞ (fun y => extChartAt I p (r y)) Ω := by
    apply ContMDiffOn.contDiffOn
    apply (contMDiffOn_extChartAt (I := I) (x := p)).comp (hr.mono inter_subset_left)
    intro y hy
    simpa only [extChartAt_source] using hy.2
  have hmap : MapsTo (fun q : ℝ × S => f (G q.1 q.2)) (J ×ˢ V) Ω := by
    intro q hq
    refine ⟨hUmap hq, ?_⟩
    change r (f (G q.1 q.2)) ∈ (extChartAt I p).source
    rw [hleft]
    exact hchart hq
  have hcomp := contDiffOn_and_continuousOn_spatial_iteratedFDeriv_comp
    (G := fun t x => f (G t x)) (R := fun y => extChartAt I p (r y))
    hV hΩ hmap hR hGs hjets
  refine ⟨?_, ?_⟩
  · intro t ht
    have hc := hcomp.1 t ht
    have hfun : (fun x => extChartAt I p (r (f (G t x)))) =
        (fun x => extChartAt I p (G t x)) := by
      funext x
      rw [hleft (G t x)]
    rw [hfun] at hc
    exact hc
  · intro k
    apply ContinuousOn.congr (hcomp.2 k)
    intro q hq
    have hfun : (fun x => extChartAt I p (r (f (G q.1 x)))) =
        (fun x => extChartAt I p (G q.1 x)) := by
      funext x
      rw [hleft (G q.1 x)]
    exact congrArg (fun u : S → E => iteratedFDeriv ℝ k u q.2) hfun.symm

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Topology/Manifold/SpatialJets.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/TerminalEndpoint.lean ======
section


section

open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width.SmoothTubularRetraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem contMDiffOn_of_contDiffOn_comp {N : ℕ}
    {e : SmoothLoopEmbedding (I := I) (Q := Q) N} (R : SmoothTubularRetraction e)
    {g : F → Q} {s : Set F} {n : ℕ∞ω} (hn : n ≤ ∞)
    (hg : ContDiffOn ℝ n (e.map ∘ g) s) : ContMDiffOn 𝓘(ℝ, F) I n g s := by
  exact R.leftInverse.contMDiffOn_of_comp (R.smoothOn.of_le hn) hg.contMDiffOn
    (fun x _ => R.range_subset (Set.mem_range_self (g x)))

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width.SmoothTubularRetraction

end

section

open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [T2Space Q] [CompactSpace Q] [Nonempty Q]

private theorem exists_smoothLoopEmbedding_with_retraction :
    ∃ N : ℕ, ∃ e : SmoothLoopEmbedding (I := I) (Q := Q) N,
      Nonempty (SmoothTubularRetraction e) := by
  obtain ⟨N, ⟨e⟩⟩ := smoothLoopEmbedding_exists (I := I) (Q := Q)
  obtain ⟨r, U, hU, hrange, hr, hleft⟩ :=
    DifferentialGeometry.Geometry.exists_smooth_neighborhood_retraction e.smooth
      e.isClosedEmbedding.isEmbedding e.injective_mfderiv
  exact ⟨N, e, ⟨⟨U, hU, hrange, r, hr, hleft⟩⟩⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width

end


noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {D : RealTimeInterval} {a b : ℝ}

theorem exists_embedded_spatial_endpoint_extension
    (B : RicciBackground (I := I) (M := M) D a b) {T s : ℝ}
    (hTb : T ≤ b) (has : a < s) (hsT : s < T)
    (c : CurveMap M) (hc : c.IsSolutionOn B.family.metric (Ico a T))
    {K : ℝ} (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : M → F)
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hinj : Function.Injective f) :
    ∃ closed : CurveMap M,
      (∀ z t, t ∈ Ico a T → closed z t = c z t) ∧
      Continuous (fun z => closed z T) ∧
      TendstoUniformly (fun t x => f (c.lift x t))
        (fun x => f (closed.lift x T)) (𝓝[<] T) ∧
      (∀ z, Tendsto (c z) (𝓝[<] T) (𝓝 (closed z T))) ∧
      (∀ t ∈ Icc s T, ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun x : ℝ => f (closed.lift x t)) Set.univ) ∧
      (∀ r : ℕ, ContinuousOn
        (fun p : ℝ × ℝ => iteratedFDeriv ℝ r (fun x => f (closed.lift x p.1)) p.2)
        (Icc s T ×ˢ Set.univ)) := by
  have haT : a < T := has.trans hsT
  have hsub : Ico s T ⊆ Ico a T := fun t ht => ⟨has.le.trans ht.1, ht.2⟩
  have hg := metricTensor_cont_restrict_of_metricFamilySmoothOn B.family.metric B.smooth
    (fun t (ht : t ∈ Icc a T) => D.regular_subset (B.regular ⟨ht.1, ht.2.trans hTb⟩))
  obtain ⟨cT, hcTlim, hcTpoint⟩ :=
    hc.exists_continuous_terminal_curve haT hg (hf.of_le (by norm_num)) hinj hcurv
  let closed : CurveMap M := fun z t => if t < T then c z t else cT z
  have heq : ∀ z t, t ∈ Ico a T → closed z t = c z t := by
    intro z t ht
    simp [closed, ht.2]
  have hpoint : ∀ x : ℝ, x ∈ Set.univ →
      Tendsto (fun t => f (closed.lift x t)) (𝓝[Ico s T] T)
        (𝓝 (f (closed.lift x T))) := by
    intro x _
    have hct := hcTpoint (x : AddCircle (1 : ℝ))
    have hft : Tendsto (fun t => f (c.lift x t)) (𝓝[<] T)
        (𝓝 (f (cT (x : AddCircle (1 : ℝ))))) :=
      (hf.continuous.continuousAt.tendsto.comp hct)
    have heqT : closed.lift x T = cT (x : AddCircle (1 : ℝ)) := by simp [closed, CurveMap.lift]
    rw [heqT]
    apply (hft.mono_left (nhdsWithin_mono _ Ico_subset_Iio_self)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [closed, CurveMap.lift, ite_eq_left ht.2]
  have hGtime : ∀ x : ℝ, x ∈ Set.univ →
      ContinuousOn (fun t => f (closed.lift x t)) (Ico s T) := by
    intro x _
    have ht := hf.continuous.comp_continuousOn
      ((c.time_slice_contMDiffOn (Ico a T) hc.smooth x).continuousOn.mono hsub)
    exact ht.congr (fun t htm => by simp [closed, CurveMap.lift, htm.2])
  have hGs : ∀ t ∈ Ico s T, ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun x : ℝ => f (closed.lift x t)) Set.univ := by
    intro t ht
    have hsmooth := c.space_slice_contMDiffOn (Ico a T) hc.smooth t
      ⟨has.le.trans ht.1, ht.2⟩
    have hsm := (hf.comp (contMDiffOn_univ.mp hsmooth)).contDiff.contDiffOn (s := Set.univ)
    simpa only [Function.comp_def, closed, CurveMap.lift, ite_eq_left ht.2] using hsm
  have hbdd : ∀ r : ℕ, ∀ Q : Set ℝ, IsCompact Q → Q ⊆ Set.univ →
      ∃ C : ℝ, ∀ t ∈ Ico s T, ∀ x ∈ Q,
        ‖iteratedFDeriv ℝ r (fun y : ℝ => f (closed.lift y t)) x‖ ≤ C := by
    intro r Q hQ hQsub
    obtain ⟨C, hC, hbound⟩ := c.exists_iteratedDeriv_comp_lift_bounds_on_Ico_of_curvature_le
      B haT hTb hc hcurv f hf s has r
    refine ⟨C, fun t ht x hx => ?_⟩
    rw [show (fun y : ℝ => f (closed.lift y t)) = (fun y => f (c.lift y t)) by
      funext y; simp [closed, CurveMap.lift, ht.2]]
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hbound x t ht
  obtain ⟨hsmooth, hjets⟩ :=
    DifferentialGeometry.CheegerGromovCompactness.contDiffOn_and_continuousOn_spatial_iteratedFDeriv_Icc
      (show s < T from hsT) (isOpen_univ) (fun t x => f (closed.lift x t)) hGtime hpoint hGs hbdd
  refine ⟨closed, heq, ?_, ?_, ?_, hsmooth, hjets⟩
  · simpa only [closed, lt_self_iff_false, ite_false] using cT.continuous
  · simpa only [closed, CurveMap.lift, lt_self_iff_false, ite_false] using hcTlim
  · intro z
    simpa only [closed, lt_self_iff_false, ite_false] using hcTpoint z

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end

section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

open DifferentialGeometry.PDE.RicciFlow.Extinction.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {D : RealTimeInterval} {a b : ℝ}

theorem exists_spatially_smooth_immersed_endpoint_extension
    (B : RicciBackground (I := I) (M := M) D a b) {T s : ℝ}
    (hTb : T ≤ b) (has : a < s) (hsT : s < T)
    (c : CurveMap M) (hc : c.IsSolutionOn B.family.metric (Ico a T))
    {K : ℝ} (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    {N : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := M) N)
    (R : SmoothTubularRetraction (I := I) (Q := M) e) :
    ∃ closed : CurveMap M,
      (∀ z t, t ∈ Ico a T → closed z t = c z t) ∧
      Continuous (fun z => closed z T) ∧
      TendstoUniformly (fun t x => e.map (c.lift x t))
        (fun x => e.map (closed.lift x T)) (𝓝[<] T) ∧
      (∀ z, Tendsto (c z) (𝓝[<] T) (𝓝 (closed z T))) ∧
      (∀ t ∈ Icc s T, ContDiff ℝ ∞ (fun x : ℝ => e.map (closed.lift x t))) ∧
      (∀ r : ℕ, ContinuousOn
        (fun p : ℝ × ℝ => iteratedFDeriv ℝ r (fun x => e.map (closed.lift x p.1)) p.2)
        (Icc s T ×ˢ univ)) ∧
      (∀ t ∈ Icc s T, ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun x => closed.lift x t)) ∧
      closed.ImmersedOn (I := I) (Icc s T) := by
  obtain ⟨closed, heq, hcontT, hunif, hpoint, hsmooth, hjets⟩ :=
    exists_embedded_spatial_endpoint_extension B hTb has hsT c hc hcurv e.map
      e.smooth e.isClosedEmbedding.injective
  have hsm : ∀ t ∈ Icc s T,
      ContDiff ℝ ∞ (fun x : ℝ => e.map (closed.lift x t)) :=
    fun t ht => contDiffOn_univ.mp (hsmooth t ht)
  have hman : ∀ t ∈ Icc s T,
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun x => closed.lift x t) := by
    intro t ht
    exact contMDiffOn_univ.mp
      (R.contMDiffOn_of_contDiffOn_comp le_rfl (hsmooth t ht))
  obtain ⟨m, C, hm, hC, hbound⟩ :=
    exists_speed_bounds_of_curvature_le_Ico B (has.trans hsT) hTb c hc hcurv
  have hslice : ∀ t ∈ Icc s T, Differentiable ℝ
      (fun x => e.map (closed.lift x t)) :=
    fun t ht => (hsm t ht).differentiable (by simp)
  have hval : ContinuousOn
      (fun p : ℝ × ℝ => e.map (closed.lift p.1 p.2)) (univ ×ˢ Icc s T) := by
    have h' := (hjets 0).comp
      (continuous_swap.continuousOn (s := univ ×ˢ Icc s T))
      (by intro p hp; exact ⟨hp.2, hp.1⟩)
    simpa [Function.comp_def, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_zero_apply] using
      (ContinuousMultilinearMap.apply (𝕜 := ℝ) (E := fun _ : Fin 0 => ℝ)
        (F := EuclideanSpace ℝ (Fin N)) 0).continuous.comp_continuousOn h'
  have hder : ContinuousOn
      (fun p : ℝ × ℝ => deriv (fun x => e.map (closed.lift x p.2)) p.1)
      (univ ×ˢ Icc s T) := by
    have h' := (hjets 1).comp
      (continuous_swap.continuousOn (s := univ ×ˢ Icc s T))
      (by intro p hp; exact ⟨hp.2, hp.1⟩)
    simpa [Function.comp_def, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply, fderiv_apply_one_eq_deriv] using
      (ContinuousMultilinearMap.apply (𝕜 := ℝ) (E := fun _ : Fin 1 => ℝ)
        (F := EuclideanSpace ℝ (Fin N)) 1).continuous.comp_continuousOn h'
  refine ⟨closed, heq, hcontT, hunif, hpoint, hsm, hjets, hman, ?_⟩
  apply immersedOn_Icc_of_leftInverse_of_speed_lower_bound B.smooth hsT
    (fun t ht => D.regular_subset (B.regular ⟨has.le.trans ht.1, ht.2.trans hTb⟩))
    e.map R.retract R.isOpen_neighborhood (R.smoothOn.of_le (by simp))
    (fun x t _ => R.range_subset ⟨closed.lift x t, rfl⟩)
    (fun x t _ => R.leftInverse (closed.lift x t)) hslice hval hder hm
  intro x t ht
  have hat : t ∈ Ico a T := ⟨has.le.trans ht.1, ht.2⟩
  have hmaps : ∀ y : ℝ, closed.lift y t = c.lift y t := fun y => heq y t hat
  have hX := X_congr (I := I) hmaps x
  have hs : closed.speed B.family.metric x t = c.speed B.family.metric x t := by
    unfold CurveMap.speed
    rw [hmaps x, hX]
  rw [hs]
  exact (hbound x t hat).1

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end

end


noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [I.Boundaryless]
    {D : Geometry.Curvature.RealTimeInterval} {a T : ℝ}

namespace CurveMap

theorem isSolutionOn_Icc_of_Ico
    (haT : a < T) (g : ℝ → SmoothRiemannianMetric I M)
    (hG : Geometry.Curvature.MetricFamilySmoothOn (I := I) (M := M) D g)
    (hreg : Icc a T ⊆ D.regular)
    {c c' : CurveMap M}
    (hsol : c.IsSolutionOn (I := I) g (Ico a T))
    (hsm : c'.SmoothOn (I := I) (Icc a T))
    (himm : c'.ImmersedOn (I := I) (Icc a T))
    (heq : ∀ x t, t ∈ Ico a T → c'.lift x t = c.lift x t) :
    c'.IsSolutionOn (I := I) g (Icc a T) := by
  have hJun : UniqueDiffOn ℝ (Icc a T) := uniqueDiffOn_Icc haT
  have hsol' : c'.IsSolutionOn (I := I) g (Ico a T) := isSolutionOn_congr heq hsol
  have hvel := Field.smoothOn_velocity c' hsm hJun
  have hcurv := Field.smoothOn_curvatureVector g hG hreg hJun c' hsm himm
  refine ⟨hsm, himm, ?_⟩
  intro x t ht
  let V : ℝ → TangentBundle I M :=
    fun s => ⟨c'.lift x s, c'.velocity (I := I) (Icc a T) x s⟩
  let W : ℝ → TangentBundle I M := fun s => ⟨c'.lift x s, c'.curvatureVector g x s⟩
  have hvcont : ContinuousOn V (Icc a T) :=
    hvel.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs => ⟨mem_univ x, hs⟩)
  have hwcont : ContinuousOn W (Icc a T) :=
    hcurv.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs => ⟨mem_univ x, hs⟩)
  have hprior : EqOn V W (Ico a T) := by
    intro s hs
    have hMD : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (c'.lift x) (Icc a T) s :=
      (c'.time_slice_contMDiffWithinAt (I := I) (Icc a T) hsm x s
        (Ico_subset_Icc_self hs)).mdifferentiableWithinAt (by simp)
    have hmem : Icc a T ∈ 𝓝[Ico a T] s :=
      Filter.mem_of_superset self_mem_nhdsWithin Ico_subset_Icc_self
    have hder := hMD.mfderivWithin_mono_of_mem_nhdsWithin
      (((uniqueDiffOn_Ico a T) s hs).uniqueMDiffWithinAt) hmem
    have hv : c'.velocity (I := I) (Ico a T) x s =
        c'.velocity (I := I) (Icc a T) x s := congrArg (fun L => L 1) hder
    have h := hv.symm.trans (hsol'.equation x s hs)
    exact congrArg (fun v : TangentSpace I (c'.lift x s) =>
      (⟨c'.lift x s, v⟩ : TangentBundle I M)) h
  have hext := hprior.of_subset_closure hvcont hwcont Ico_subset_Icc_self
    (by rw [closure_Ico haT.ne])
  have htotal := hext ht
  exact congrArg (fun z : TangentBundle I M => z.2) htotal

end CurveMap
end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {c : CurveMap M} {a b : ℝ}

theorem smoothOn_Icc_of_Ico_of_locally_Icc
    (hc : c.SmoothOn (I := I) (Ico a b))
    (hb : ∀ x : ℝ, ∃ s < b, ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
        (fun p : ℝ × ℝ => c.lift p.1 p.2) (V ×ˢ Icc s b)) :
    c.SmoothOn (I := I) (Icc a b) := by
  have hc' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
      (fun p : ℝ × ℝ => c.lift p.1 p.2) (univ ×ˢ Ico a b) := by
    rw [CurveMap.SmoothOn] at hc
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hc
    exact hc
  have h := hc'.prod_Icc_of_prod_Ico_of_locally_Icc (fun x _ => ?_)
  · rw [CurveMap.SmoothOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h
  · obtain ⟨s, hsb, V, hV, hxV, hcV⟩ := hb x
    refine ⟨s, hsb, V, hV, hxV, ?_⟩
    rw [univ_inter]
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hcV
    exact hcV

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem contMDiffOn_Icc_prod_of_chart_spatial_jets
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {a s T : ℝ} (has : a ≤ s) (hsT : s < T)
    (hreg : Icc s T ⊆ D.regular) {c d : CurveMap M}
    (hc : c.IsSolutionOn g (Ico a T))
    (heq : ∀ z t, t ∈ Ico a T → d z t = c z t)
    (β : M) {V : Set ℝ} (hV : IsOpen V)
    (hi : ∀ x ∈ V, ∀ t ∈ Icc s T, d.X (I := I) x t ≠ 0)
    (hchart : MapsTo (fun p : ℝ × ℝ => d.lift p.2 p.1)
      (Icc s T ×ˢ V) (extChartAt I β).source)
    (hGs : ∀ t ∈ Icc s T, ContDiffOn ℝ ∞
      (fun x => extChartAt I β (d.lift x t)) V)
    (hjets : ∀ r : ℕ, ContinuousOn
      (fun p : ℝ × ℝ => iteratedFDeriv ℝ r
        (fun x => extChartAt I β (d.lift x p.1)) p.2) (Icc s T ×ˢ V)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => d.lift p.2 p.1) (Icc s T ×ˢ V) := by
  let G : ℝ → ℝ → E := fun t x => extChartAt I β (d.lift x t)
  have hmap : MapsTo (fun p : ℝ × ℝ => (p, Analysis.jet2 (G p.1) p.2))
      (Icc s T ×ˢ V) (curveShorteningChartDomainJet D g β) := by
    intro p hp
    exact d.chartJet_mem_curveShorteningChartDomainJet β (hreg hp.1)
      (hchart hp) (hi p.2 hp.2 p.1 hp.1)
  have hpde : ∀ t ∈ Ioo s T, ∀ x ∈ V,
      HasDerivAt (fun τ => G τ x)
        (curveShorteningChartRhsJet g β ((t, x), Analysis.jet2 (G t) x)) t := by
    intro t ht x hx
    have htold : t ∈ Ico a T := ⟨has.trans ht.1.le, ht.2⟩
    have hloc : Ico a T ∈ 𝓝 t := Ico_mem_nhds (has.trans_lt ht.1) ht.2
    have hslice : (fun y => extChartAt I β (d.lift y t)) =
        (fun y => extChartAt I β (c.lift y t)) := by
      funext y
      rw [show d.lift y t = c.lift y t from heq (y : AddCircle (1 : ℝ)) t htold]
    have hsrc : c.lift x t ∈ (extChartAt I β).source := by
      rw [← show d.lift x t = c.lift x t from heq (x : AddCircle (1 : ℝ)) t htold]
      exact hchart (x := (t, x)) ⟨⟨ht.1.le, ht.2.le⟩, hx⟩
    have h := hc.hasDerivAt_chartRhsJet β x t hloc hsrc
    have hev : (fun τ => G τ x) =ᶠ[𝓝 t]
        (fun τ => extChartAt I β (c.lift x τ)) := by
      filter_upwards [hloc] with τ hτ
      dsimp [G]
      rw [show d.lift x τ = c.lift x τ from heq (x : AddCircle (1 : ℝ)) τ hτ]
    dsimp only [G]
    rw [hslice]
    exact h.congr_of_eventuallyEq hev
  have hboot := Analysis.contDiffOn_and_equation_Icc_of_time_dependent_spatial_jets
    G s T hsT V hV (curveShorteningChartRhsJet g β)
    (curveShorteningChartDomainJet D g β) (isOpen_curveShorteningChartDomainJet hg β)
    (contDiffOn_curveShorteningChartRhsJet hg β) hmap hGs hjets hpde
  have hback := (contMDiffOn_extChartAt_symm (I := I) β).comp hboot.1.contMDiffOn
    (fun p hp => (extChartAt I β).mapsTo (hchart hp))
  exact hback.congr (fun p hp => ((extChartAt I β).left_inv (hchart hp)).symm)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Extinction.Width

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem isSolutionOn_Icc_of_embedded_spatial_jets
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {a s T : ℝ} (has : a ≤ s) (hsT : s < T)
    (hreg : Icc a T ⊆ D.regular) {c d : CurveMap M}
    (hc : c.IsSolutionOn g (Ico a T))
    (heq : ∀ z t, t ∈ Ico a T → d z t = c z t)
    (hiT : ∀ x, d.X (I := I) x T ≠ 0)
    {N : ℕ} (e : SmoothLoopEmbedding (I := I) (Q := M) N)
    (R : SmoothTubularRetraction e)
    (hGs : ∀ t ∈ Icc s T, ContDiffOn ℝ ∞ (fun x => e.map (d.lift x t)) univ)
    (hjets : ∀ r : ℕ, ContinuousOn
      (fun p : ℝ × ℝ => iteratedFDeriv ℝ r (fun x => e.map (d.lift x p.1)) p.2)
      (Icc s T ×ˢ univ)) :
    d.IsSolutionOn g (Icc a T) := by
  have hiclosed : d.ImmersedOn (I := I) (Icc a T) := by
    intro x t ht
    by_cases hlt : t < T
    · have hXt : d.X (I := I) x t = c.X (I := I) x t :=
        X_congr (fun y => heq (y : AddCircle (1 : ℝ)) t ⟨ht.1, hlt⟩) x
      rw [hXt]
      exact hc.immersed x t ⟨ht.1, hlt⟩
    · have htT : t = T := le_antisymm ht.2 (le_of_not_gt hlt)
      rw [htT]
      exact hiT x
  have hval : ContinuousOn (fun p : ℝ × ℝ => e.map (d.lift p.2 p.1))
      (Icc s T ×ˢ univ) := by
    have h := (continuousMultilinearCurryFin0 ℝ ℝ (EuclideanSpace ℝ (Fin N))).continuous.comp_continuousOn
      (hjets 0)
    exact h.congr (fun p _ => rfl)
  have hcont : ContinuousOn (fun p : ℝ × ℝ => d.lift p.2 p.1) (Icc s T ×ˢ univ) := by
    have h := R.smoothOn.continuousOn.comp hval
      (fun p _ => R.range_subset (mem_range_self (d.lift p.2 p.1)))
    exact h.congr (fun p _ => (R.leftInverse (d.lift p.2 p.1)).symm)
  have hsold : d.SmoothOn (I := I) (Ico a T) := by
    apply hc.smooth.congr
    intro p hp
    exact heq (p.1 : AddCircle (1 : ℝ)) p.2 hp.2
  have hsclosed : d.SmoothOn (I := I) (Icc a T) := by
    apply smoothOn_Icc_of_Ico_of_locally_Icc hsold
    intro x
    let β : M := d.lift x T
    obtain ⟨s', hss', hs'T, V, hV, hxV, hchart⟩ :=
      hcont.exists_mapsTo_Icc_prod_nhds hsT
        (show IsOpen (extChartAt I β).source by rw [extChartAt_source]; exact (chartAt H β).open_source)
        (show d.lift x T ∈ (extChartAt I β).source by exact mem_extChartAt_source β)
    have hsub : Icc s' T ⊆ Icc s T := Icc_subset_Icc hss' le_rfl
    have hsG : ∀ t ∈ Icc s' T, ContDiffOn ℝ ∞ (fun y => e.map (d.lift y t)) V :=
      fun t ht => (hGs t (hsub ht)).mono (subset_univ V)
    have hsjet : ∀ r : ℕ, ContinuousOn
        (fun p : ℝ × ℝ => iteratedFDeriv ℝ r (fun y => e.map (d.lift y p.1)) p.2)
        (Icc s' T ×ˢ V) :=
      fun r => (hjets r).mono (Set.prod_mono hsub (subset_univ V))
    obtain ⟨hcs, hcj⟩ := Analysis.contDiffOn_and_continuousOn_spatial_iteratedFDeriv_extChartAt_of_leftInverse
      (G := fun t x => d.lift x t) (f := e.map) (r := R.retract)
      β hV R.isOpen_neighborhood R.smoothOn R.leftInverse
      (fun p _ => R.range_subset (mem_range_self (d.lift p.2 p.1))) hchart hsG hsjet
    have hlocal := contMDiffOn_Icc_prod_of_chart_spatial_jets hg (has.trans hss') hs'T
      (fun t ht => hreg ⟨has.trans (hsub ht).1, ht.2⟩) hc heq
      β hV (fun y _ t ht => hiclosed y t ⟨has.trans (hsub ht).1, ht.2⟩) hchart hcs hcj
    refine ⟨s', hs'T, V, hV, hxV, ?_⟩
    exact hlocal.comp (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffOn
      (fun p hp => ⟨hp.2, hp.1⟩)
  exact isSolutionOn_Icc_of_Ico (has.trans_lt hsT) g hg hreg hc hsclosed hiclosed
    (fun x t ht => heq (x : AddCircle (1 : ℝ)) t ht)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end

noncomputable section
open Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Extinction.Width

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {D : RealTimeInterval} {a b : ℝ}

theorem exists_isSolutionOn_Icc_of_curvature_le
    (B : RicciBackground (I := I) (M := M) D a b) {T : ℝ}
    (haT : a < T) (hTb : T ≤ b)
    (c : CurveMap M) (hc : c.IsSolutionOn B.family.metric (Ico a T))
    {K : ℝ} (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K) :
    ∃ closed : CurveMap M,
      closed.IsSolutionOn B.family.metric (Icc a T) ∧
      ∀ z t, t ∈ Ico a T → closed z t = c z t := by
  let : Nonempty M := ⟨c 0 0⟩
  obtain ⟨N, e, ⟨R⟩⟩ := exists_smoothLoopEmbedding_with_retraction (I := I) (Q := M)
  let s : ℝ := (a + T) / 2
  have has : a < s := by dsimp [s]; linarith
  have hsT : s < T := by dsimp [s]; linarith
  obtain ⟨closed, heq, _, _, _, hGs, hjets, _, hi⟩ :=
    exists_spatially_smooth_immersed_endpoint_extension B hTb has hsT c hc hcurv e R
  refine ⟨closed, ?_, heq⟩
  exact isSolutionOn_Icc_of_embedded_spatial_jets B.smooth has.le hsT
    (fun t ht => B.regular ⟨ht.1, ht.2.trans hTb⟩) hc heq
    (fun x => hi x T ⟨hsT.le, le_rfl⟩) e R
    (fun t ht => (hGs t ht).contDiffOn) hjets

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end

section

open Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {D : RealTimeInterval} {a b : ℝ}

theorem curveShorteningTerminalClosure_of_ricciBackground
    (B : RicciBackground (I := I) (M := M) D a b) :
    curveShorteningTerminalClosure B := by
  intro T haT hTb c K _ hc hcurv
  exact CurveMap.exists_isSolutionOn_Icc_of_curvature_le B haT hTb c hc hcurv

theorem curveShorteningExtension_of_localWindow
    (B : RicciBackground (I := I) (M := M) D a b)
    (hwin : curveShorteningLocalWindow (I := I) (M := M) B.toSmoothMetricWindow)
    (huniq : curveShorteningLocalUniqueness (I := I) (M := M) B.toSmoothMetricWindow) :
    curveShorteningExtension (I := I) (M := M) B := by
  intro T haT hTb c K hK hc hcurv
  let : Nonempty M := ⟨c 0 0⟩
  obtain ⟨N, ⟨e⟩⟩ := Width.smoothLoopEmbedding_exists (I := I) (Q := M)
  exact curveShorteningExtension_of_terminalClosure_and_localWindow B
    (curveShorteningTerminalClosure_of_ricciBackground B) hwin huniq e
    T haT hTb c K hK hc hcurv

theorem curveShorteningContinuation_of_localWindow
    (B : RicciBackground (I := I) (M := M) D a b)
    (hwin : curveShorteningLocalWindow (I := I) (M := M) B.toSmoothMetricWindow)
    (huniq : curveShorteningLocalUniqueness (I := I) (M := M) B.toSmoothMetricWindow) :
    curveShorteningContinuation (I := I) (M := M) B :=
  (curveShorteningContinuation_iff_terminalClosure_and_extension B).mpr
    ⟨curveShorteningTerminalClosure_of_ricciBackground B,
      curveShorteningExtension_of_localWindow B hwin huniq⟩

theorem curveShorteningExtension_of_ricciBackground
    (B : RicciBackground (I := I) (M := M) D a b) :
    curveShorteningExtension (I := I) (M := M) B := by
  intro T haT hTb c K _ hc hcurv
  obtain ⟨closed, hclosed, heq⟩ :=
    CurveMap.exists_isSolutionOn_Icc_of_curvature_le B haT hTb.le c hc hcurv
  obtain ⟨u, hTu, hub, extended, hextended, hagree⟩ :=
    closed.exists_solution_extension B.toSmoothMetricWindow haT hTb hclosed
  refine ⟨u - T, sub_pos.mpr hTu, ?_, extended, ?_, ?_⟩
  · simpa only [add_sub_cancel] using hub
  · simpa only [add_sub_cancel] using hextended
  · intro z t ht
    exact (hagree z t ⟨ht.1, ht.2.le⟩).trans (heq z t ht)

theorem curveShorteningContinuation_of_ricciBackground
    (B : RicciBackground (I := I) (M := M) D a b) :
    curveShorteningContinuation (I := I) (M := M) B :=
  (curveShorteningContinuation_iff_terminalClosure_and_extension B).mpr
    ⟨curveShorteningTerminalClosure_of_ricciBackground B,
      curveShorteningExtension_of_ricciBackground B⟩

theorem CurveMap.curvature_unbounded_of_maximal
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : CurveMap M) {T : ℝ} (haT : a < T) (hTb : T < b)
    (hc : c.IsSolutionOn B.family.metric (Ico a T))
    (hmax : ∀ u : ℝ, T < u → u ≤ b →
      ¬∃ extended : CurveMap M, extended.IsSolutionOn B.family.metric (Icc a u) ∧
        ∀ z t, t ∈ Ico a T → extended z t = c z t) :
    ∀ K : ℝ, ∃ x t, t ∈ Ico a T ∧ K < c.curvature B.family.metric x t := by
  intro K
  by_contra! hbound
  have hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ max K 0 := by
    intro x t ht
    exact (hbound x t ht).trans (le_max_left K 0)
  obtain ⟨τ, hτ, hτb, extended, hsol, heq⟩ :=
    curveShorteningExtension_of_ricciBackground B T haT hTb c (max K 0)
      (le_max_right K 0) hc hcurv
  exact hmax (T + τ) (lt_add_of_pos_right T hτ) hτb ⟨extended, hsol, heq⟩


end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/TerminalEndpoint.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCurveShortTime.lean ======
section


noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {D : RealTimeInterval} {a b : ℝ}

namespace ProductCurve

def LocalExistence (B : SmoothMetricWindow (I := I) (M := M) D a b) (lambda : ℝ) : Prop :=
  ∀ t₀ ∈ Ico a b, ∀ c₀ : ProductCurve M, c₀.SmoothOn (I := I) {t₀} →
    c₀.ImmersedOn (I := I) {t₀} →
    ∃ τ > 0, t₀ + τ ≤ b ∧ ∃ c : ProductCurve M,
      c.IsSolutionOn (I := I) B.family.metric lambda (Icc t₀ (t₀ + τ)) ∧
      ∀ z, c.map z t₀ = c₀.map z t₀

def TerminalClosure [T2Space M]
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) : Prop :=
  ∀ (T : ℝ), a < T → T ≤ b → ∀ (c : ProductCurve M) (K : ℝ), 0 ≤ K →
    c.IsSolutionOn (I := I) B.family.metric lambda (Ico a T) →
    (∀ x t, t ∈ Ico a T → c.curvature (I := I) B.family.metric lambda x t ≤ K) →
    ∃ closed : ProductCurve M,
      closed.IsSolutionOn (I := I) B.family.metric lambda (Icc a T) ∧
      ∀ z t, t ∈ Ico a T → closed.map z t = c.map z t

def Extension [T2Space M]
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) : Prop :=
  ∀ (T : ℝ), a < T → T < b → ∀ (c : ProductCurve M) (K : ℝ), 0 ≤ K →
    c.IsSolutionOn (I := I) B.family.metric lambda (Ico a T) →
    (∀ x t, t ∈ Ico a T → c.curvature (I := I) B.family.metric lambda x t ≤ K) →
    ∃ τ > 0, T + τ ≤ b ∧ ∃ extended : ProductCurve M,
      extended.IsSolutionOn (I := I) B.family.metric lambda (Icc a (T + τ)) ∧
      ∀ z t, t ∈ Ico a T → extended.map z t = c.map z t

def Continuation [T2Space M]
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) : Prop :=
  ∀ (T : ℝ), a < T → T ≤ b → ∀ (c : ProductCurve M) (K : ℝ), 0 ≤ K →
    c.IsSolutionOn (I := I) B.family.metric lambda (Ico a T) →
    (∀ x t, t ∈ Ico a T → c.curvature (I := I) B.family.metric lambda x t ≤ K) →
    (∃ closed : ProductCurve M,
        closed.IsSolutionOn (I := I) B.family.metric lambda (Icc a T) ∧
        ∀ z t, t ∈ Ico a T → closed.map z t = c.map z t) ∧
      (T < b → ∃ τ > 0, T + τ ≤ b ∧ ∃ extended : ProductCurve M,
        extended.IsSolutionOn (I := I) B.family.metric lambda (Icc a (T + τ)) ∧
        ∀ z t, t ∈ Ico a T → extended.map z t = c.map z t)

theorem continuation_iff_terminalClosure_and_extension [T2Space M]
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) :
    Continuation B lambda ↔ TerminalClosure B lambda ∧ Extension B lambda := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro T haT hTb c K hK hc hcurv
      exact (h T haT hTb c K hK hc hcurv).1
    · intro T haT hTb c K hK hc hcurv
      exact (h T haT hTb.le c K hK hc hcurv).2 hTb
  · rintro ⟨hclose, hext⟩ T haT hTb c K hK hc hcurv
    exact ⟨hclose T haT hTb c K hK hc hcurv,
      fun hlt => hext T haT hlt c K hK hc hcurv⟩

omit [CompleteSpace E] in
theorem map_curvature_eq (c : ProductCurve M) (A : QuotientProductAtlas I M) [T2Space M]
    [I.Boundaryless] (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (hU : (c.unitTangent g lambda).SmoothOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    letI := A.charts
    letI := A.smoothManifold
    c.map.curvature (I := I.prod 𝓘(ℝ, ℝ))
        (fun s => quotientProductMetric A (g s) lambda hlambda) x t =
      c.curvature (I := I) g lambda x t := by
  let := A.charts
  let := A.smoothManifold
  have hvec := c.map_curvatureVector_eq (I := I) A g lambda hlambda hc hU x t ht
  have hprod : (quotientProductMetric A (g t) lambda hlambda).inner
        (productCoverProjection (M := M) (c.coverLift x t))
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
          (c.coverLift x t) (c.curvatureVector g lambda x t))
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
          (c.coverLift x t) (c.curvatureVector g lambda x t)) =
      c.inner g lambda x t (c.curvatureVector g lambda x t)
        (c.curvatureVector g lambda x t) := by
    refine (localPullMetric_inner (quotientProductMetric A (g t) lambda hlambda)
      (productCoverProjection (M := M)) (isLocalDiffeomorph_productCoverProjection A)
      (c.coverLift x t) (c.curvatureVector g lambda x t)
      (c.curvatureVector g lambda x t)).symm.trans ?_
    rw [quotientProductMetric_localPull A (g t) lambda hlambda,
      coverProductMetric_inner (g t) lambda hlambda (c.coverLift x t)
        (c.curvatureVector g lambda x t) (c.curvatureVector g lambda x t)]
    simp only [ProductCurve.inner]
    rfl
  have hstep := (c.coverProjection_lift x t) ▸ hvec ▸ hprod
  have hsq : c.map.curvatureSq (I := I.prod 𝓘(ℝ, ℝ))
        (fun s => quotientProductMetric A (g s) lambda hlambda) x t =
      c.curvatureSq (I := I) g lambda x t := by
    simp only [ProductCurve.curvatureSq, ProductCurve.normSq, CurveMap.curvatureSq,
      CurveMap.normSq]
    exact hstep
  rw [CurveMap.curvature, ProductCurve.curvature, hsq]

omit [CompleteSpace E] in
theorem localExistence_of_quotientCurveLocalExistence (A : QuotientProductAtlas I M)
    [T2Space M] [I.Boundaryless]
    (B : SmoothMetricWindow (I := I) (M := M) D a b) (lambda : ℝ) (hlambda : 0 < lambda) :
    letI := A.charts
    letI := A.smoothManifold
    ∀ (Bhat : SmoothMetricWindow (I := I.prod 𝓘(ℝ, ℝ))
        (M := M × Surgery.Topology.Circle) D a b),
      Bhat.family.metric =
        (fun t => quotientProductMetric A (B.family.metric t) lambda hlambda) →
      curveShorteningLocalExistence (I := I.prod 𝓘(ℝ, ℝ))
        (M := M × Surgery.Topology.Circle) Bhat →
      LocalExistence B lambda := by
  let := A.charts
  let := A.smoothManifold
  intro Bhat hBhat H t₀ ht₀ c₀ hsm₀ himm₀
  have hmap : c₀.map.SmoothOn (I := I.prod 𝓘(ℝ, ℝ)) {t₀} :=
    c₀.smoothOn_map (I := I) A hsm₀
  have himmMap : c₀.map.ImmersedOn (I := I.prod 𝓘(ℝ, ℝ)) {t₀} :=
    (c₀.map_immersedOn_iff (I := I) A hsm₀).mpr himm₀
  let d₀ : SmoothImmersion (I := I.prod 𝓘(ℝ, ℝ))
      (M := M × Surgery.Topology.Circle) :=
    SmoothImmersion.slice (I := I.prod 𝓘(ℝ, ℝ)) (M := M × Surgery.Topology.Circle)
      c₀.map hmap himmMap t₀ (by simp)
  obtain ⟨τ, hτ, hτb, c, hc, hinit⟩ := H t₀ ht₀ d₀
  have hc' : c.IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
      (fun t => quotientProductMetric A (B.family.metric t) lambda hlambda)
      (Icc t₀ (t₀ + τ)) := by
    rw [← hBhat]
    exact hc
  have hsu : t₀ < t₀ + τ := by linarith
  obtain ⟨ĉ, hĉsol, hĉmap⟩ := product_solution_lift (I := I) (M := M) A
    (fun t => B.family.metric t) lambda hlambda c hsu (Icc t₀ (t₀ + τ)) (Or.inr rfl) hc'
  exact ⟨τ, hτ, hτb, ĉ, hĉsol,
    fun z => (hĉmap z t₀ ⟨le_rfl, by linarith⟩).trans (hinit z)⟩

theorem terminalClosure_of_quotient (A : QuotientProductAtlas I M)
    [T2Space M] [CompactSpace M] [I.Boundaryless]
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) (hlambda : 0 < lambda) :
    letI := A.charts
    letI := A.smoothManifold
    ∀ (Bhat : RicciBackground (I := I.prod 𝓘(ℝ, ℝ))
        (M := M × Surgery.Topology.Circle) D a b),
      Bhat.family.metric =
        (fun t => quotientProductMetric A (B.family.metric t) lambda hlambda) →
      TerminalClosure B lambda := by
  let := A.charts
  let := A.smoothManifold
  intro Bhat hBhat T haT hTb c K hK hc hcurv
  have H := curveShorteningTerminalClosure_of_ricciBackground Bhat
  have hU : (c.unitTangent B.family.metric lambda).SmoothOn (I := I) (Ico a T) :=
    c.field_smoothOn_unitTangent (I := I) B.family.metric lambda hlambda hc.smooth hc.immersed
  have hmap : c.map.IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
      (fun t => quotientProductMetric A (B.family.metric t) lambda hlambda) (Ico a T) :=
    c.map_isSolutionOn_of_interval_of_isSolutionOn (I := I) A B.family.metric lambda hlambda
      haT (Or.inl rfl) hc
  have hcurvMap : ∀ x t, t ∈ Ico a T →
      c.map.curvature (I := I.prod 𝓘(ℝ, ℝ))
        (fun s => quotientProductMetric A (B.family.metric s) lambda hlambda) x t ≤ K :=
    fun x t ht => by
      rw [c.map_curvature_eq (I := I) A B.family.metric lambda hlambda hc.smooth hU x t ht]
      exact hcurv x t ht
  obtain ⟨closed, hsol, hagr⟩ := H T haT hTb c.map K hK (by rw [hBhat]; exact hmap)
    (fun x t ht => by rw [hBhat]; exact hcurvMap x t ht)
  obtain ⟨ĉ, hĉsol, hĉmap⟩ := product_solution_lift (I := I) (M := M) A
    (fun t => B.family.metric t) lambda hlambda closed haT (Icc a T) (Or.inr rfl)
    (by rw [← hBhat]; exact hsol)
  exact ⟨ĉ, hĉsol, fun z t ht =>
    (hĉmap z t ⟨ht.1, ht.2.le⟩).trans (hagr z t ht)⟩

theorem extension_of_quotient (A : QuotientProductAtlas I M)
    [T2Space M] [I.Boundaryless]
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) (hlambda : 0 < lambda) :
    letI := A.charts
    letI := A.smoothManifold
    ∀ (Bhat : RicciBackground (I := I.prod 𝓘(ℝ, ℝ))
        (M := M × Surgery.Topology.Circle) D a b),
      Bhat.family.metric =
        (fun t => quotientProductMetric A (B.family.metric t) lambda hlambda) →
      curveShorteningExtension (I := I.prod 𝓘(ℝ, ℝ))
        (M := M × Surgery.Topology.Circle) Bhat →
      Extension B lambda := by
  let := A.charts
  let := A.smoothManifold
  intro Bhat hBhat H T haT hTb c K hK hc hcurv
  have hU : (c.unitTangent B.family.metric lambda).SmoothOn (I := I) (Ico a T) :=
    c.field_smoothOn_unitTangent (I := I) B.family.metric lambda hlambda hc.smooth hc.immersed
  have hmap : c.map.IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
      (fun t => quotientProductMetric A (B.family.metric t) lambda hlambda) (Ico a T) :=
    c.map_isSolutionOn_of_interval_of_isSolutionOn (I := I) A B.family.metric lambda hlambda
      haT (Or.inl rfl) hc
  have hcurvMap : ∀ x t, t ∈ Ico a T →
      c.map.curvature (I := I.prod 𝓘(ℝ, ℝ))
        (fun s => quotientProductMetric A (B.family.metric s) lambda hlambda) x t ≤ K :=
    fun x t ht => by
      rw [c.map_curvature_eq (I := I) A B.family.metric lambda hlambda hc.smooth hU x t ht]
      exact hcurv x t ht
  obtain ⟨τ, hτ, hτb, extended, hsol, hagr⟩ := H T haT hTb c.map K hK
    (by rw [hBhat]; exact hmap) (fun x t ht => by rw [hBhat]; exact hcurvMap x t ht)
  have hsu : a < T + τ := by linarith
  obtain ⟨ê, hêsol, hêmap⟩ := product_solution_lift (I := I) (M := M) A
    (fun t => B.family.metric t) lambda hlambda extended hsu (Icc a (T + τ)) (Or.inr rfl)
    (by rw [← hBhat]; exact hsol)
  exact ⟨τ, hτ, hτb, ê, hêsol, fun z t ht =>
    (hêmap z t ⟨ht.1, by linarith [ht.2, hτ]⟩).trans (hagr z t ht)⟩

theorem continuation_of_quotient (A : QuotientProductAtlas I M)
    [T2Space M] [CompactSpace M] [I.Boundaryless]
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) (hlambda : 0 < lambda) :
    letI := A.charts
    letI := A.smoothManifold
    ∀ (Bhat : RicciBackground (I := I.prod 𝓘(ℝ, ℝ))
        (M := M × Surgery.Topology.Circle) D a b),
      Bhat.family.metric =
        (fun t => quotientProductMetric A (B.family.metric t) lambda hlambda) →
      curveShorteningContinuation (I := I.prod 𝓘(ℝ, ℝ))
        (M := M × Surgery.Topology.Circle) Bhat →
      Continuation B lambda := by
  let := A.charts
  let := A.smoothManifold
  intro Bhat hBhat H
  have hsplit := (curveShorteningContinuation_iff_terminalClosure_and_extension
    (I := I.prod 𝓘(ℝ, ℝ)) (M := M × Surgery.Topology.Circle) Bhat).mp H
  exact (continuation_iff_terminalClosure_and_extension
      (I := I) (M := M) B lambda).mpr
    ⟨terminalClosure_of_quotient (I := I) (M := M) A B lambda hlambda Bhat hBhat,
      extension_of_quotient (I := I) (M := M) A B lambda hlambda Bhat hBhat hsplit.2⟩

end ProductCurve

namespace ProductCurve

variable [IsEmpty M]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
theorem isEmpty_of_isEmpty : IsEmpty (ProductCurve M) :=
  ⟨fun c => (inferInstance : IsEmpty M).elim (c.map 0 0).1⟩

omit [CompleteSpace E] in
theorem localExistence_of_isEmpty
    (B : SmoothMetricWindow (I := I) (M := M) D a b) (lambda : ℝ) :
    LocalExistence B lambda := by
  intro t₀ ht₀ c₀
  exact ((isEmpty_of_isEmpty : IsEmpty (ProductCurve M)).false c₀).elim

theorem terminalClosure_of_isEmpty [T2Space M]
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) :
    TerminalClosure B lambda := by
  intro T haT hTb c
  exact ((isEmpty_of_isEmpty : IsEmpty (ProductCurve M)).false c).elim

theorem extension_of_isEmpty [T2Space M]
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) :
    Extension B lambda := by
  intro T haT hTb c
  exact ((isEmpty_of_isEmpty : IsEmpty (ProductCurve M)).false c).elim

theorem continuation_of_isEmpty [T2Space M]
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) :
    Continuation B lambda := by
  intro T haT hTb c
  exact ((isEmpty_of_isEmpty : IsEmpty (ProductCurve M)).false c).elim

end ProductCurve

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCurveShortTime.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampEndpoint.lean ======
section


noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private theorem continuous_height_slice (c : ProductCurve M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) {t : ℝ} (ht : t ∈ J) :
    Continuous (fun x => c.y x t) :=
  (contDiffOn_univ.mp (hc.2.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun x _ => ⟨mem_univ x, ht⟩))).continuous

theorem angle_eq_of_map_eq (c d : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda t : ℝ)
    (hc : c.SmoothOn (I := I) {t}) (hd : d.SmoothOn (I := I) {t})
    (hmap : ∀ z, c.map z t = d.map z t) (x : ℝ) :
    c.angle g lambda x t = d.angle g lambda x t := by
  have hy (y : ℝ) : deriv (fun z => c.y z t) y = deriv (fun z => d.y z t) y :=
    c.deriv_y_eq_of_snd_map_eq d (fun z => congrArg Prod.snd (hmap z)) y
      (continuous_height_slice c hc (mem_singleton t)).continuousAt
      (continuous_height_slice d hd (mem_singleton t)).continuousAt
  have hM : (fun y : ℝ => (c.map (y : Surgery.Topology.Circle) t).1) =
      fun y : ℝ => (d.map (y : Surgery.Topology.Circle) t).1 := by
    funext y
    exact congrArg Prod.fst (hmap (y : Surgery.Topology.Circle))
  have hxM := congrArg Prod.fst (hmap (x : Surgery.Topology.Circle))
  have hs : c.speed g lambda x t = d.speed g lambda x t := by
    simp only [speed, inner, X, projection, CurveMap.lift, CurveMap.X]
    rw [hM, hxM, hy x]
    rfl
  rw [c.angle_eq, d.angle_eq, hs, hy x]

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless]
  {D : RealTimeInterval} {a b : ℝ}

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
  [I.Boundaryless] in
private theorem smoothOn_singleton (c : ProductCurve M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) {t : ℝ} (ht : t ∈ J) :
    c.SmoothOn (I := I) {t} :=
  ⟨hc.1.mono (Set.prod_mono Subset.rfl (singleton_subset_iff.mpr ht)),
    hc.2.mono (Set.prod_mono Subset.rfl (singleton_subset_iff.mpr ht))⟩

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem initial_angle_lower_bound (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {T : ℝ} (haT : a < T) (hc : c.SmoothOn (I := I) (Ico a T))
    (hramp : c.IsRampOn g lambda (Ico a T)) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ x, u₀ ≤ c.angle g lambda x a := by
  have ha : a ∈ Ico a T := ⟨le_rfl, haT⟩
  have hcont := (c.angle_contDiff_of_immersedOn g lambda hlambda hc hramp.1 a ha).continuous
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨(0 : ℝ), by norm_num⟩ : (Icc (0 : ℝ) 1).Nonempty) hcont.continuousOn
  refine ⟨c.angle g lambda y a, hramp.2 y a ha, ?_⟩
  intro x
  have hper : Function.Periodic (fun x => c.angle g lambda x a) 1 :=
    c.angle_add_period g lambda hc a ha
  obtain ⟨z, hz, hxz⟩ := hper.exists_mem_Ico₀ zero_lt_one x
  rw [hxz]
  exact hmin ⟨hz.1, hz.2.le⟩

private theorem angle_lower_bound_Ico
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    {T : ℝ} (hTb : T ≤ b)
    (hc : c.IsSolutionOn B.family.metric lambda (Ico a T))
    (hramp : c.IsRampOn B.family.metric lambda (Ico a T))
    (u₀ : ℝ) (hinit : ∀ x, u₀ ≤ c.angle B.family.metric lambda x a)
    (x t : ℝ) (ht : t ∈ Ico a T) :
    u₀ * Real.exp (-B.B₀ * (t - a)) ≤ c.angle B.family.metric lambda x t := by
  let u := (t + T) / 2
  have hau : a < u := by dsimp [u]; linarith [ht.1, ht.2]
  have huT : u < T := by dsimp [u]; linarith [ht.2]
  have htu : t ≤ u := by dsimp [u]; linarith [ht.2]
  have hsub : Icc a u ⊆ Ico a T := fun τ hτ => ⟨hτ.1, hτ.2.trans_lt huT⟩
  exact c.angle_lower_bound_of_isRampOn B lambda hlambda hau
    (Icc_subset_Icc le_rfl (huT.le.trans hTb))
    (hc.mono hsub (fun τ hτ => ((uniqueDiffOn_Icc hau) τ hτ).uniqueMDiffWithinAt))
    (hramp.mono hsub) u₀ hinit x t ⟨ht.1, htu⟩

theorem exists_isSolutionOn_Icc_of_curvature_le
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    {T : ℝ} (haT : a < T) (hTb : T ≤ b)
    (hc : c.IsSolutionOn B.family.metric lambda (Ico a T))
    {K : ℝ} (hK : 0 ≤ K)
    (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric lambda x t ≤ K) :
    ∃ closed : ProductCurve M,
      closed.IsSolutionOn B.family.metric lambda (Icc a T) ∧
      ∀ z t, t ∈ Ico a T → closed.map z t = c.map z t := by
  let A : QuotientProductAtlas I M := quotientProductAtlas
  let _ := A.charts
  let _ := A.smoothManifold
  obtain ⟨D', _, _, hB⟩ := exists_quotientProduct_ricciBackground_on_regular A B
  obtain ⟨Bhat, hf, _, _, _, _⟩ := hB lambda hlambda
  have hm : Bhat.family.metric =
      fun τ => quotientProductMetric A (B.family.metric τ) lambda hlambda :=
    congrArg (fun F => F.metric) hf
  have hsol : c.map.IsSolutionOn Bhat.family.metric (Ico a T) := by
    rw [hm]
    exact c.isSolutionOn_map A B.family.metric lambda hlambda (uniqueDiffOn_Ico a T) hc
  have hbound : ∀ x t, t ∈ Ico a T → c.map.curvature Bhat.family.metric x t ≤ K := by
    intro x t ht
    dsimp only [CurveMap.curvature, ProductCurve.curvature] at hcurv ⊢
    rw [hm, c.map_curvatureSq_eq A B.family.metric lambda hlambda hc.smooth hc.immersed x t ht]
    exact hcurv x t ht
  obtain ⟨q, hq, hqeq⟩ := curveShorteningTerminalClosure_of_ricciBackground Bhat
    T haT hTb c.map K hK hsol hbound
  obtain ⟨closed, hclosed, heq⟩ := product_solution_lift A B.family.metric lambda hlambda q
    haT (Icc a T) (Or.inr rfl) (by rw [← hm]; exact hq)
  exact ⟨closed, hclosed, fun z t ht =>
    (heq z t ⟨ht.1, ht.2.le⟩).trans (hqeq z t ht)⟩

theorem isRampOn_Icc_of_isRampOn_Ico
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    {T : ℝ} (haT : a < T) (hTb : T ≤ b)
    (hc : c.IsSolutionOn B.family.metric lambda (Icc a T))
    (hramp : c.IsRampOn B.family.metric lambda (Ico a T)) :
    c.IsRampOn B.family.metric lambda (Icc a T) := by
  have hsub : Ico a T ⊆ Icc a T := Ico_subset_Icc_self
  have hco : c.IsSolutionOn B.family.metric lambda (Ico a T) :=
    hc.mono hsub (fun t ht => ((uniqueDiffOn_Ico a T) t ht).uniqueMDiffWithinAt)
  obtain ⟨u₀, hu₀, hinit⟩ := initial_angle_lower_bound c B.family.metric lambda hlambda haT
    hco.smooth hramp
  have hsm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => c.angle B.family.metric lambda p.1 p.2)
      (univ ×ˢ Icc a T) :=
    c.angle_contDiffOn B.family.metric B.smooth lambda hlambda
      (uniqueDiffOn_Icc haT) (fun τ hτ => B.regular ⟨hτ.1, hτ.2.trans hTb⟩)
      hc.smooth hc.immersed
  refine ⟨hc.immersed, ?_⟩
  intro x t ht
  have hcont : ContinuousOn (fun τ => c.angle B.family.metric lambda x τ) (Icc a T) :=
    hsm.continuousOn.comp (f := fun τ : ℝ => (x, τ))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun τ hτ => ⟨mem_univ x, hτ⟩)
  have hle : u₀ * Real.exp (-B.B₀ * (t - a)) ≤ c.angle B.family.metric lambda x t := by
    have hb : ∀ τ ∈ Ico a T, u₀ * Real.exp (-B.B₀ * (τ - a)) ≤
        c.angle B.family.metric lambda x τ :=
      fun τ hτ => angle_lower_bound_Ico B c lambda hlambda hTb hco hramp u₀ hinit x τ hτ
    have hc' : ContinuousOn (fun τ => c.angle B.family.metric lambda x τ)
        (closure (Ico a T)) := by rwa [closure_Ico haT.ne]
    have he' : ContinuousOn (fun τ => u₀ * Real.exp (-B.B₀ * (τ - a)))
        (closure (Ico a T)) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
    have ht' : t ∈ closure (Ico a T) := by rwa [closure_Ico haT.ne]
    exact le_on_closure hb he' hc' ht'
  exact (mul_pos hu₀ (Real.exp_pos _)).trans_le hle

theorem exists_isSolutionOn_Icc_isRampOn_of_isRampOn_Ico
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    {T : ℝ} (haT : a < T) (hTb : T ≤ b)
    (hc : c.IsSolutionOn B.family.metric lambda (Ico a T))
    (hramp : c.IsRampOn B.family.metric lambda (Ico a T)) :
    ∃ closed : ProductCurve M,
      closed.IsSolutionOn B.family.metric lambda (Icc a T) ∧
      closed.IsRampOn B.family.metric lambda (Icc a T) ∧
      ∀ z t, t ∈ Ico a T → closed.map z t = c.map z t := by
  obtain ⟨K, hK, hcurv⟩ := c.exists_curvature_bound_on_Ico_of_isRampOn B lambda hlambda hTb hc hramp
  obtain ⟨closed, hclosed, hagree⟩ :=
    c.exists_isSolutionOn_Icc_of_curvature_le B lambda hlambda haT hTb hc hK hcurv
  have hr : closed.IsRampOn B.family.metric lambda (Ico a T) := by
    refine ⟨fun x t ht => hclosed.immersed x t ⟨ht.1, ht.2.le⟩, ?_⟩
    intro x t ht
    rw [closed.angle_eq_of_map_eq c B.family.metric lambda t
      (smoothOn_singleton closed hclosed.smooth ⟨ht.1, ht.2.le⟩)
      (smoothOn_singleton c hc.smooth ht) (fun z => hagree z t ht) x]
    exact hramp.2 x t ht
  exact ⟨closed, hclosed,
    closed.isRampOn_Icc_of_isRampOn_Ico B lambda hlambda haT hTb hclosed hr, hagree⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampEndpoint.lean ======
