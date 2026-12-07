-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/Solution/Basic.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Evolution/ReactionEstimate.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/TowerEquation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.Bernstein.Reaction
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.CovariantDerivativeFields
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Frame.Invariant
import Submission.DG.Geometry.Connection.ChartBridge.Metric.OrthonormalComponents
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import Submission.DG.Geometry.Metric.QuadraticBounds.FiniteArrayNorm
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.StarSum.HeatEquation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/Solution/Basic.lean ======
section


open DifferentialGeometry.Analysis.Parabolic (towerReactionSum towerReactionSum_mono_const)

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [T2Space M]
variable [I.Boundaryless] [CompactSpace M]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

omit [DecidableEq Idx] in
theorem towerLevelConst_mono {k m : ℕ} (hkm : k <= m) :
    2 * (Fintype.card Idx : Real) ^ (6 + k) <= 2 * (Fintype.card Idx : Real) ^ (6 + m) := by
  have hcard : (0 : Real) <= (Fintype.card Idx : Real) := by positivity
  have hpow : (Fintype.card Idx : Real) ^ (6 + k) <= (Fintype.card Idx : Real) ^ (6 + m) := by
    rcases Nat.eq_zero_or_pos (Fintype.card Idx) with hc0 | hcpos
    · rw [hc0]
      simp only [Nat.cast_zero]
      rw [zero_pow (by omega : 6 + k ≠ 0), zero_pow (by omega : 6 + m ≠ 0)]
    · have h1 : (1 : Real) <= (Fintype.card Idx : Real) := by
        have : (1 : ℕ) <= Fintype.card Idx := hcpos
        exact_mod_cast this
      exact pow_le_pow_right₀ h1 (by omega)
  linarith [mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : Real) <= 2)]

omit [DecidableEq Idx] in
omit [CompleteSpace E] [T2Space M] in
theorem bernsteinShi_solution_estimate
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real)
    {level : (k : ℕ) → Real → M → (Fin (4 + k) → Idx) → Real}
    {star : (k : ℕ) → Real → M → ℕ → (Fin (4 + k) → Idx) → Real}
    {w wLap : ℕ → Real → M → Real}
    (tower : IteratedRmTowerOn (D := D) level star w wLap)
    (K α T : Real)
    (hT : 0 < T) (hK : 0 < K) (hα : 0 <= α)
    (hslab : Set.Icc 0 T ⊆ D.carrier)
    (hregular : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> t ∈ D.regular)
    (hw_nonneg : ∀ k : ℕ, ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M, 0 <= w k t x)
    (hw0_bound : ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M, w 0 t x <= K ^ 2)
    (hTK : T <= α / K)
    (hLap : ∀ k : ℕ, ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ x : M,
      DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift (I := I) G t
        (fun _y : M => (0 : TangentSpace I _y)) (w k t) x = wLap k t x)
    (hw_cont : ∀ k : ℕ, ContinuousOn (fun p : Real × M => w k p.1 p.2)
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T))
    (hw_space : ∀ k : ℕ, ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ y : M,
      MDifferentiableAt I 𝓘(Real, Real) (w k t) y)
    (hw_grad : ∀ k : ℕ, ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t -> ∀ x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (w k t) y) x)
    (m : ℕ) {t : Real} (htmem : t ∈ Set.Icc 0 T) (htpos : 0 < t) (x : M) :
    w m t x <=
      (towerConst (2 * (Fintype.card Idx : Real) ^ (6 + m)) α m) ^ 2 * K ^ 2 / t ^ m := by
  classical
  set c : Real := 2 * (Fintype.card Idx : Real) ^ (6 + m) with hc_def
  have hc_nonneg : (0 : Real) <= c := by rw [hc_def]; positivity
  set w' : ℕ -> Real -> M -> Real := fun k => if k <= m then w k else fun _ _ => 0 with hw'_def
  set wLap' : ℕ -> Real -> M -> Real := fun k => if k <= m then wLap k else fun _ _ => 0
    with hwLap'_def
  have hw'_le : ∀ k : ℕ, k <= m -> w' k = w k := by
    intro k hk; simp only [hw'_def, ite_eq_left hk]
  have hw'_gt : ∀ k : ℕ, ¬ k <= m -> w' k = fun _ _ => 0 := by
    intro k hk; simp only [hw'_def, ite_eq_right hk]
  have hwLap'_le : ∀ k : ℕ, k <= m -> wLap' k = wLap k := by
    intro k hk; simp only [hwLap'_def, ite_eq_left hk]
  have hwLap'_gt : ∀ k : ℕ, ¬ k <= m -> wLap' k = fun _ _ => 0 := by
    intro k hk; simp only [hwLap'_def, ite_eq_right hk]
  have hw'_val_le : ∀ k : ℕ, k <= m -> ∀ (s : Real) (y : M), w' k s y = w k s y := by
    intro k hk s y; rw [hw'_le k hk]
  have hw'_val_gt : ∀ k : ℕ, ¬ k <= m -> ∀ (s : Real) (y : M), w' k s y = 0 := by
    intro k hk s y; rw [hw'_gt k hk]
  have hwLap'_val_le : ∀ k : ℕ, k <= m -> ∀ (s : Real) (y : M), wLap' k s y = wLap k s y := by
    intro k hk s y; rw [hwLap'_le k hk]
  have hwLap'_val_gt : ∀ k : ℕ, ¬ k <= m -> ∀ (s : Real) (y : M), wLap' k s y = 0 := by
    intro k hk s y; rw [hwLap'_gt k hk]
  have hw'_nonneg : ∀ k : ℕ, ∀ s : Real, s ∈ Set.Icc 0 T -> ∀ y : M, 0 <= w' k s y := by
    intro k s hs y
    by_cases hk : k <= m
    · rw [hw'_val_le k hk]; exact hw_nonneg k s hs y
    · rw [hw'_val_gt k hk]
  have hreact_eq : ∀ k : ℕ, k <= m -> ∀ (s : Real) (y : M),
      towerReactionSum (M := M) w' c k s y = towerReactionSum (M := M) w c k s y := by
    intro k hk s y
    unfold towerReactionSum
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    have hjk : j <= k := by omega
    have hj_le : j <= m := le_trans hjk hk
    have hkj_le : k - j <= m := le_trans (Nat.sub_le k j) hk
    rw [hw'_val_le j hj_le, hw'_val_le (k - j) hkj_le, hw'_val_le k hk]
  set B : BernsteinTower (I := I) G :=
    { D := D
      w := w'
      wLap := wLap'
      c := c
      K := K
      α := α
      T := T
      time_pos := hT
      reactionConstant_nonneg := hc_nonneg
      curvatureBound_pos := hK
      scale_nonneg := hα
      time_window_subset := hslab
      regular_on_positive_time := hregular
      quantity_nonneg := hw'_nonneg
      initial_order_bound := by
        intro s hs y
        rw [hw'_val_le 0 (Nat.zero_le m)]
        exact hw0_bound s hs y
      time_le_scale_div_curvatureBound := hTK
      towerHeatBound := by
        intro k τ y
        rcases lt_trichotomy k m with hlt | heq | hgt
        · have hk_le : k <= m := le_of_lt hlt
          have hk1_le : k + 1 <= m := hlt
          obtain ⟨d, hderiv, hle⟩ :=
            iteratedRmTower_heatBound tower k τ y
          refine ⟨d, ?_, ?_⟩
          · have : (fun s : Real => w' k s y) = (fun s : Real => w k s y) := by
              funext s; rw [hw'_val_le k hk_le]
            rw [this]; exact hderiv
          · rw [hwLap'_val_le k hk_le, hw'_val_le (k + 1) hk1_le,
              hreact_eq k hk_le]
            have hmono : towerReactionSum (M := M) w
                  (2 * (Fintype.card Idx : Real) ^ (6 + k)) k (τ : Real) y <=
                towerReactionSum (M := M) w c k (τ : Real) y :=
              towerReactionSum_mono_const w (towerLevelConst_mono (Idx := Idx) hk_le)
                k (τ : Real) y
            linarith [hle, hmono]
        · subst heq
          have hk_le : k <= k := le_refl k
          have hk1_gt : ¬ k + 1 <= k := by omega
          obtain ⟨d, hderiv, hle⟩ :=
            iteratedRmTower_heatBound tower k τ y
          rw [← hc_def] at hle
          refine ⟨d, ?_, ?_⟩
          · have : (fun s : Real => w' k s y) = (fun s : Real => w k s y) := by
              funext s; rw [hw'_val_le k hk_le]
            rw [this]; exact hderiv
          · rw [hwLap'_val_le k hk_le, hw'_val_gt (k + 1) hk1_gt,
              hreact_eq k hk_le]
            have hnn : 0 <= w (k + 1) (τ : Real) y := by
              rw [tower.wDef (k + 1) (τ : Real) y]
              exact compNormSqMulti_nonneg _
            nlinarith [hle, hnn]
        · have hk_gt : ¬ k <= m := by omega
          have hk1_gt : ¬ k + 1 <= m := by omega
          refine ⟨0, ?_, ?_⟩
          · have : (fun s : Real => w' k s y) = (fun _s : Real => (0 : Real)) := by
              funext s; rw [hw'_val_gt k hk_gt]
            rw [this]; exact hasDerivWithinAt_const _ _ _
          · rw [hwLap'_val_gt k hk_gt, hw'_val_gt (k + 1) hk1_gt]
            have hreact0 : towerReactionSum (M := M) w' c k (τ : Real) y = 0 := by
              unfold towerReactionSum
              apply Finset.sum_eq_zero
              intro j _
              rw [hw'_val_gt k hk_gt]
              simp
            rw [hreact0]; norm_num
      heatOperator_eq := by
        intro k s hs hspos y
        by_cases hk : k <= m
        · have hfun : (w' k s) = (w k s) := by funext z; rw [hw'_val_le k hk]
          rw [hwLap'_val_le k hk, hfun]
          exact hLap k s hs hspos y
        · have hfun : (w' k s) = (fun _z : M => (0 : Real)) := by
            funext z; rw [hw'_val_gt k hk]
          rw [hwLap'_val_gt k hk, hfun]
          rw [DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift_zero_drift,
            DifferentialGeometry.Geometry.Curvature.heatOperator_eq_laplacianAt,
            DifferentialGeometry.Geometry.Curvature.laplacianAt_eq]
          exact DifferentialGeometry.Geometry.Operator.laplacian_const
            (I := I) (G.connection s) (G.metric s) 0 y
      continuous := by
        intro k
        by_cases hk : k <= m
        · have hfun : (fun p : Real × M => w' k p.1 p.2) =
              (fun p : Real × M => w k p.1 p.2) := by
            funext p; rw [hw'_val_le k hk]
          rw [hfun]; exact hw_cont k
        · have hfun : (fun p : Real × M => w' k p.1 p.2) =
              (fun _p : Real × M => (0 : Real)) := by
            funext p; rw [hw'_val_gt k hk]
          rw [hfun]; exact continuousOn_const
      spatial_differentiable := by
        intro k s hs hspos y
        by_cases hk : k <= m
        · have hfun : (w' k s) = (w k s) := by funext z; rw [hw'_val_le k hk]
          rw [hfun]; exact hw_space k s hs hspos y
        · have hfun : (w' k s) = (fun _z : M => (0 : Real)) := by
            funext z; rw [hw'_val_gt k hk]
          rw [hfun]; exact mdifferentiableAt_const
      gradient_differentiable := by
        intro k s hs hspos y
        by_cases hk : k <= m
        · have hfun : (w' k s) = (w k s) := by funext z; rw [hw'_val_le k hk]
          simp only [hfun]; exact hw_grad k s hs hspos y
        · have hfun : (w' k s) = (fun _z : M => (0 : Real)) := by
            funext z; rw [hw'_val_gt k hk]
          simp only [hfun]
          refine (mdifferentiableAt_zeroSection (𝕜 := Real) (F := E)
            (E := (TangentSpace I : M -> Type _)) (x := y)).congr_of_eventuallyEq ?_
          filter_upwards with z
          exact congrArg (fun v => (⟨z, v⟩ : TotalSpace E (TangentSpace I)))
            (DifferentialGeometry.Geometry.Operator.gradientFun_const (I := I) (G.metric s) 0 z) }
    with hB_def
  have hkey : B.w m t x <= (towerConst B.c B.α m) ^ 2 * B.K ^ 2 / t ^ m :=
    B.estimate_div m htmem htpos x
  simp only [hB_def] at hkey
  rw [hw'_val_le m (le_refl m) t x] at hkey
  exact hkey

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/Solution/Basic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Evolution/ReactionEstimate.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates

open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]


section ReactionBridge

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

def combinedStarArray {s : ℕ}
    (ric : Idx → Idx → Real)
    (rmComp residualComp : (Fin s → Idx) → Real) :
    (Fin s → Idx) → Real :=
  fun m => covariantEndomorphismActionArray ric rmComp m + residualComp m

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKRm04Reaction_orthoBasis_eq_compContract
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℕ)
    (basis : (x : M) → Module.Basis Idx Real (TangentSpace I x))
    (gInv : Real → M → Idx → Idx → Real)
    (ric : Real → M → Idx → Idx → Real)
    (Tdot : Real → (x : M) → Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (4 + k) x)
    (t : Real) (x : M)
    (horth : ∀ i j : Idx,
      (S.base.metric t).inner x (basis x i) (basis x j) =
        if i = j then (1 : Real) else 0)
    (hgInv : gInv t x = identityInvMetric (Idx := Idx)) :
    nablaKRm04ReactionIntrinsic (I := I) S k basis gInv ric Tdot t x =
      2 * ∑ m : Fin (4 + k) → Idx,
        tensor0SComponent (I := I) (nablaKRm04Field (I := I) S t k x)
            (fun i => basis x i) m *
          combinedStarArray (ric t x)
            (fun I0 : Fin (4 + k) → Idx =>
              tensor0SComponent (I := I) (nablaKRm04Field (I := I) S t k x)
                (fun i => basis x i) I0)
            (fun m : Fin (4 + k) → Idx =>
              tensor0SComponent (I := I)
                (Tdot t x -
                  metricTrace0S2TensorInBasis (I := I) (basis x) (gInv t x)
                    (nablaKRm04Field (I := I) S t (k + 2) x))
                (fun i => basis x i) m)
            m := by
  classical
  rw [nablaKRm04ReactionIntrinsic]
  set rmC : (Fin (4 + k) → Idx) → Real :=
    fun I0 => tensor0SComponent (I := I) (nablaKRm04Field (I := I) S t k x)
      (fun i => basis x i) I0 with hrmC
  set resid : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (4 + k) x :=
    Tdot t x -
      metricTrace0S2TensorInBasis (I := I) (basis x) (gInv t x)
        (nablaKRm04Field (I := I) S t (k + 2) x) with hresid
  set residC : (Fin (4 + k) → Idx) → Real :=
    fun m => tensor0SComponent (I := I) resid (fun i => basis x i) m with hresidC
  rw [hgInv]
  rw [metricVariationContract_identityInvMetric (Idx := Idx) (ric t x) rmC rmC]
  rw [inner0S_orthoBasis_eq_compContract (I := I) (S.base.metric t) (basis x) horth
    resid (nablaKRm04Field (I := I) S t k x)]
  have hcombine :
      (∑ I0 : Fin (4 + k) → Idx, rmC I0 * covariantEndomorphismActionArray (ric t x) rmC I0) +
          (∑ m : Fin (4 + k) → Idx, residC m * rmC m) =
        ∑ m : Fin (4 + k) → Idx,
          rmC m * combinedStarArray (ric t x) rmC residC m := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold combinedStarArray
    ring
  rw [show
      2 * (∑ I0 : Fin (4 + k) → Idx, rmC I0 * covariantEndomorphismActionArray (ric t x) rmC I0) +
          2 * (∑ m : Fin (4 + k) → Idx, residC m * rmC m) =
        2 * ((∑ I0 : Fin (4 + k) → Idx,
              rmC I0 * covariantEndomorphismActionArray (ric t x) rmC I0) +
              (∑ m : Fin (4 + k) → Idx, residC m * rmC m)) from by ring]
  rw [hcombine]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKReactionAt_eq
    [Module.Finite ℝ E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℕ) (t : Real) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv ric : Idx → Idx → Real)
    (Tdot : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (4 + k) x)
    (horth : ∀ i j : Idx,
      (S.base.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (hgInv : gInv = identityInvMetric (Idx := Idx)) :
    nablaKReactionAt (I := I) S k t x basis gInv ric Tdot =
      2 * ∑ m : Fin (4 + k) → Idx,
        tensor0SComponent (I := I) (nablaKRm04Field (I := I) S t k x)
            (fun i => basis i) m *
          combinedStarArray ric
            (fun I0 : Fin (4 + k) → Idx =>
              tensor0SComponent (I := I) (nablaKRm04Field (I := I) S t k x)
                (fun i => basis i) I0)
            (fun m : Fin (4 + k) → Idx =>
              tensor0SComponent (I := I)
                (Tdot - metricTrace0S2TensorInBasis (I := I) basis gInv
                    (nablaKRm04Field (I := I) S t (k + 2) x))
                (fun i => basis i) m)
            m := by
  classical
  rw [nablaKReactionAt]
  set rmC : (Fin (4 + k) → Idx) → Real :=
    fun I0 => tensor0SComponent (I := I) (nablaKRm04Field (I := I) S t k x)
      (fun i => basis i) I0 with hrmC
  set resid : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (4 + k) x :=
    Tdot - metricTrace0S2TensorInBasis (I := I) basis gInv
      (nablaKRm04Field (I := I) S t (k + 2) x) with hresid
  set residC : (Fin (4 + k) → Idx) → Real :=
    fun m => tensor0SComponent (I := I) resid (fun i => basis i) m with hresidC
  rw [hgInv]
  rw [metricVariationContract_identityInvMetric (Idx := Idx) ric rmC rmC]
  rw [inner0S_orthoBasis_eq_compContract (I := I) (S.base.metric t) basis horth
    resid (nablaKRm04Field (I := I) S t k x)]
  have hcombine :
      (∑ I0 : Fin (4 + k) → Idx, rmC I0 * covariantEndomorphismActionArray ric rmC I0) +
          (∑ m : Fin (4 + k) → Idx, residC m * rmC m) =
        ∑ m : Fin (4 + k) → Idx,
          rmC m * combinedStarArray ric rmC residC m := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold combinedStarArray
    ring
  rw [show
      2 * (∑ I0 : Fin (4 + k) → Idx, rmC I0 * covariantEndomorphismActionArray ric rmC I0) +
          2 * (∑ m : Fin (4 + k) → Idx, residC m * rmC m) =
        2 * ((∑ I0 : Fin (4 + k) → Idx, rmC I0 * covariantEndomorphismActionArray ric rmC I0) +
              (∑ m : Fin (4 + k) → Idx, residC m * rmC m)) from by ring]
  rw [hcombine]

end ReactionBridge

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Evolution/ReactionEstimate.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/TowerEquation.lean ======
section


open DifferentialGeometry.Analysis.Parabolic (towerReactionSum TowerHeatBoundOn)

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.PDE.RicciFlow

attribute [local instance] Fintype.ofFinite Classical.propDecidable

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

theorem compNormSqMulti_le_card {Idx : Type*} [Fintype Idx] {r : ℕ}
    (f : (Fin r → Idx) → Real) (B : Real) (hB : ∀ m : Fin r → Idx, |f m| ≤ B) :
    compNormSqMulti f ≤ (Fintype.card (Fin r → Idx) : Real) * B ^ 2 := by
  have hsq : ∀ m : Fin r → Idx, (f m) ^ 2 ≤ B ^ 2 := by
    intro m
    obtain ⟨hl, hr⟩ := abs_le.mp (hB m)
    exact sq_le_sq' hl hr
  calc compNormSqMulti f = ∑ _m : Fin r → Idx, (f _m) ^ 2 := rfl
    _ ≤ ∑ _m : Fin r → Idx, B ^ 2 := Finset.sum_le_sum fun m _ => hsq m
    _ = (Fintype.card (Fin r → Idx) : Real) * B ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem normSq0S_le_card
    [Module.Finite ℝ E]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M} {s : ℕ}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j : Idx, g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (B : Real) (hB : ∀ m : Fin s → Idx, |A (fun p => basis (m p))| ≤ B) :
    normSq0S (I := I) g x s A ≤ (Fintype.card (Fin s → Idx) : Real) * B ^ 2 := by
  rw [← compNormSqMulti_orthoBasis_eq_normSq0S (I := I) g basis horth A]
  exact compNormSqMulti_le_card (fun idx : Fin s → Idx => A (fun p => basis (idx p))) B hB

theorem reactionContract_le {k : ℕ} {Idx : Type*} [Fintype Idx]
    (level resid : (Fin (4 + k) → Idx) → Real) (ric : Idx → Idx → Real)
    (w : ℕ → Real)
    (hlevel : compNormSqMulti level ≤ w k)
    (hRic : ∀ p q : Idx, |ric p q| ≤ (Fintype.card Idx : Real) * Real.sqrt (w 0))
    (Cres : Real) (hCres : 0 ≤ Cres)
    (hresid : ∀ m : Fin (4 + k) → Idx, |resid m| ≤
        Cres * ∑ j ∈ Finset.range (k + 1), Real.sqrt (w j) * Real.sqrt (w (k - j))) :
    |2 * ∑ m : Fin (4 + k) → Idx,
      level m * (covariantEndomorphismActionArray ric level m + resid m)|
      ≤ ∑ j ∈ Finset.range (k + 1),
          (2 * Real.sqrt ((Fintype.card (Fin (4 + k) → Idx) : Real)) *
            (((4 + k : ℕ) : Real) * (Fintype.card Idx : Real) ^ 2 + Cres)) *
          (Real.sqrt (w j) * Real.sqrt (w (k - j)) * Real.sqrt (w k)) := by
  classical
  set card : Real := (Fintype.card Idx : Real) with hcard
  set Ncard : Real := (Fintype.card (Fin (4 + k) → Idx) : Real) with hNcard
  set Ssum : Real := ∑ j ∈ Finset.range (k + 1), Real.sqrt (w j) * Real.sqrt (w (k - j)) with hSsum
  have hcard0 : 0 ≤ card := by positivity
  have hNcard0 : 0 ≤ Ncard := by positivity
  have hSsum0 : 0 ≤ Ssum :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  set Br : Real := ((4 + k : ℕ) : Real) * card ^ 2 * Real.sqrt (w 0) * Real.sqrt (w k) with hBr
  set Bres : Real := Cres * Ssum with hBres
  have hBr0 : 0 ≤ Br := by rw [hBr]; positivity
  have hBres0 : 0 ≤ Bres := by rw [hBres]; positivity
  have hcomb : ∀ m : Fin (4 + k) → Idx,
      |covariantEndomorphismActionArray ric level m + resid m| ≤ Br + Bres := by
    intro m
    refine le_trans (abs_add_le _ _) (add_le_add ?_ (hresid m))
    refine le_trans (abs_covariantEndomorphismActionArray_le ric level (card * Real.sqrt (w 0))
      (mul_nonneg hcard0 (Real.sqrt_nonneg _)) hRic m) ?_
    have hsq : Real.sqrt (compNormSqMulti level) ≤ Real.sqrt (w k) := Real.sqrt_le_sqrt hlevel
    calc ((4 + k : ℕ) : Real) * card * (card * Real.sqrt (w 0)) *
            Real.sqrt (compNormSqMulti level)
        ≤ ((4 + k : ℕ) : Real) * card * (card * Real.sqrt (w 0)) * Real.sqrt (w k) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Br := by rw [hBr]; ring
  have hcombnorm :
      compNormSqMulti (fun m : Fin (4 + k) → Idx =>
        covariantEndomorphismActionArray ric level m + resid m)
        ≤ Ncard * (Br + Bres) ^ 2 :=
    compNormSqMulti_le_card _ (Br + Bres) hcomb
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ level
    (fun m : Fin (4 + k) → Idx => covariantEndomorphismActionArray ric level m + resid m)
  have hAbs : |∑ m : Fin (4 + k) → Idx,
      level m * (covariantEndomorphismActionArray ric level m + resid m)|
      ≤ Real.sqrt (compNormSqMulti level) *
          Real.sqrt (compNormSqMulti
            (fun m : Fin (4 + k) → Idx =>
              covariantEndomorphismActionArray ric level m + resid m)) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (compNormSqMulti_nonneg _)]
    exact Real.sqrt_le_sqrt hcs
  have hsqcomb : Real.sqrt (compNormSqMulti
        (fun m : Fin (4 + k) → Idx => covariantEndomorphismActionArray ric level m + resid m))
      ≤ Real.sqrt Ncard * (Br + Bres) := by
    refine le_trans (Real.sqrt_le_sqrt hcombnorm) ?_
    rw [Real.sqrt_mul hNcard0, Real.sqrt_sq (by positivity)]
  have hsqlevel : Real.sqrt (compNormSqMulti level) ≤ Real.sqrt (w k) := Real.sqrt_le_sqrt hlevel
  have hmain : |2 * ∑ m : Fin (4 + k) → Idx,
      level m * (covariantEndomorphismActionArray ric level m + resid m)|
      ≤ 2 * (Real.sqrt (w k) * (Real.sqrt Ncard * (Br + Bres))) := by
    rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine le_trans hAbs ?_
    exact mul_le_mul hsqlevel hsqcomb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine le_trans hmain ?_
  have hj0 : Real.sqrt (w 0) * Real.sqrt (w k) ≤ Ssum := by
    have hmem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
    have := Finset.single_le_sum
      (f := fun j => Real.sqrt (w j) * Real.sqrt (w (k - j)))
      (fun j _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hmem
    simpa using this
  have hRHS : ∑ j ∈ Finset.range (k + 1),
        (2 * Real.sqrt Ncard * (((4 + k : ℕ) : Real) * card ^ 2 + Cres)) *
          (Real.sqrt (w j) * Real.sqrt (w (k - j)) * Real.sqrt (w k))
      = (2 * Real.sqrt Ncard * (((4 + k : ℕ) : Real) * card ^ 2 + Cres)) * Real.sqrt (w k) *
        Ssum := by
    rw [hSsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hRHS]
  have hBrBres : Br + Bres ≤ (((4 + k : ℕ) : Real) * card ^ 2 + Cres) * Ssum := by
    rw [hBr, hBres, add_mul]
    refine add_le_add ?_ (le_of_eq (by ring))
    calc ((4 + k : ℕ) : Real) * card ^ 2 * Real.sqrt (w 0) * Real.sqrt (w k)
        = (((4 + k : ℕ) : Real) * card ^ 2) * (Real.sqrt (w 0) * Real.sqrt (w k)) := by ring
      _ ≤ (((4 + k : ℕ) : Real) * card ^ 2) * Ssum :=
          mul_le_mul_of_nonneg_left hj0 (by positivity)
  calc 2 * (Real.sqrt (w k) * (Real.sqrt Ncard * (Br + Bres)))
      = 2 * Real.sqrt Ncard * Real.sqrt (w k) * (Br + Bres) := by ring
    _ ≤ 2 * Real.sqrt Ncard * Real.sqrt (w k) *
          ((((4 + k : ℕ) : Real) * card ^ 2 + Cres) * Ssum) :=
        mul_le_mul_of_nonneg_left hBrBres (by positivity)
    _ = (2 * Real.sqrt Ncard * (((4 + k : ℕ) : Real) * card ^ 2 + Cres)) * Real.sqrt (w k) *
      Ssum := by
        ring

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKReactionAt_le
    [Module.Finite ℝ E]
    {k : ℕ} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : Real) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv ric : Idx → Idx → Real)
    (Tdot : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (4 + k) x)
    (w : ℕ → Real → M → Real)
    (horth : ∀ i j : Idx,
      (S.base.metric t).inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (hgInv : gInv = identityInvMetric (Idx := Idx))
    (hlevel : compNormSqMulti (fun I0 : Fin (4 + k) → Idx =>
        tensor0SComponent (I := I) (nablaKRm04Field (I := I) S t k x)
          (fun i => basis i) I0) ≤ w k t x)
    (hRic : ∀ p q : Idx, |ric p q| ≤
      (Fintype.card Idx : Real) * Real.sqrt (w 0 t x))
    (Cres : Real) (hCres : 0 ≤ Cres)
    (hresid : ∀ m : Fin (4 + k) → Idx,
      |tensor0SComponent (I := I)
          (Tdot - metricTrace0S2TensorInBasis (I := I) basis gInv
            (nablaKRm04Field (I := I) S t (k + 2) x))
          (fun i => basis i) m| ≤
        Cres * ∑ j ∈ Finset.range (k + 1),
          Real.sqrt (w j t x) * Real.sqrt (w (k - j) t x)) :
    |nablaKReactionAt (I := I) S k t x basis gInv ric Tdot| ≤
      towerReactionSum (M := M) w
        (2 * Real.sqrt ((Fintype.card (Fin (4 + k) → Idx) : Real)) *
          (((4 + k : ℕ) : Real) * (Fintype.card Idx : Real) ^ 2 + Cres)) k t x := by
  rw [nablaKReactionAt_eq (I := I) S k t x basis gInv ric Tdot horth hgInv]
  refine le_trans (reactionContract_le
    (fun I0 : Fin (4 + k) → Idx =>
      tensor0SComponent (I := I) (nablaKRm04Field (I := I) S t k x)
        (fun i => basis i) I0)
    (fun m : Fin (4 + k) → Idx =>
      tensor0SComponent (I := I)
        (Tdot - metricTrace0S2TensorInBasis (I := I) basis gInv
          (nablaKRm04Field (I := I) S t (k + 2) x))
        (fun i => basis i) m)
    ric (fun j => w j t x) hlevel hRic Cres hCres hresid) ?_
  rw [towerReactionSum]
  refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
  ring

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKReaction_le
    [Module.Finite ℝ E]
    {k : ℕ} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (basis : (x : M) → Module.Basis Idx Real (TangentSpace I x))
    (gInv : Real → M → Idx → Idx → Real)
    (ric : Real → M → Idx → Idx → Real)
    (Tdot : Real → (x : M) → Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (4 + k)
      x)
    (t : Real) (x : M) (w : ℕ → Real → M → Real)
    (horth : ∀ i j : Idx,
      (S.base.metric t).inner x (basis x i) (basis x j) = if i = j then (1 : Real) else 0)
    (hgInv : gInv t x = identityInvMetric (Idx := Idx))
    (hlevel : compNormSqMulti (fun I0 : Fin (4 + k) → Idx =>
        tensor0SComponent (I := I) (nablaKRm04Field (I := I) S t k x) (fun i => basis x i) I0)
        ≤ w k t x)
    (hRic : ∀ p q : Idx, |ric t x p q| ≤ (Fintype.card Idx : Real) * Real.sqrt (w 0 t x))
    (Cres : Real) (hCres : 0 ≤ Cres)
    (hresid : ∀ m : Fin (4 + k) → Idx,
        |tensor0SComponent (I := I)
            (Tdot t x - metricTrace0S2TensorInBasis (I := I) (basis x) (gInv t x)
              (nablaKRm04Field (I := I) S t (k + 2) x)) (fun i => basis x i) m|
          ≤ Cres * ∑ j ∈ Finset.range (k + 1),
              Real.sqrt (w j t x) * Real.sqrt (w (k - j) t x)) :
    |nablaKRm04ReactionIntrinsic (I := I) S k basis gInv ric Tdot t x|
      ≤ towerReactionSum (M := M) w
          (2 * Real.sqrt ((Fintype.card (Fin (4 + k) → Idx) : Real)) *
            (((4 + k : ℕ) : Real) * (Fintype.card Idx : Real) ^ 2 + Cres)) k t x := by
  change |nablaKReactionAt (I := I) S k t x (basis x) (gInv t x)
      (ric t x) (Tdot t x)| ≤ _
  exact nablaKReactionAt_le (I := I) S t x (basis x) (gInv t x) (ric t x)
    (Tdot t x) w horth hgInv hlevel hRic Cres hCres hresid

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] in
theorem towerHeatBoundOn_of_heatReact
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {w wLap : ℕ → Real → M → Real}
    {c : Real} {k : ℕ}
    {nablaKRmNormLap reaction : Real → M → Real}
    (hHeatEq : NablaRm04NormHeatEquationOn (D := D) (w k) nablaKRmNormLap (w (k + 1)) reaction)
    (hReact : ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
        (x : M),
      |reaction (t : Real) x| ≤ towerReactionSum (M := M) w c k (t : Real) x)
    (hLap : ∀ (t : Real) (x : M), nablaKRmNormLap t x = wLap k t x) :
    TowerHeatBoundOn (D := D) w wLap c k := by
  intro t x
  refine ⟨nablaKRmNormLap (↑t) x + (-2 * w (k + 1) (↑t) x + reaction (↑t) x), hHeatEq t x, ?_⟩
  rw [hLap]
  linarith [le_abs_self (reaction (↑t) x), hReact t x]

end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/TowerEquation.lean ======
