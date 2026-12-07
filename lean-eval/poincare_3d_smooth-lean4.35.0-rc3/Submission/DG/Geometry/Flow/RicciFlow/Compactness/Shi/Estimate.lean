-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/SolutionHeatEquation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/Solution/TimeTruncation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Shi/Estimate.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.Bernstein.Reaction
import Submission.DG.Geometry.Connection.ChartFrame.RicciIdentitySmoothFrame
import Submission.DG.Geometry.Curvature.Bounds.RicciOperatorNorm
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Connection.Christoffel
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.StarSum.SolutionResidual
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.StarSum.TowerEquation
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Regularity.Norm
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/SolutionHeatEquation.lean ======
section


open DifferentialGeometry.Analysis.Parabolic (towerReactionSum TowerHeatBoundOn)

open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev.SmoothCcTensorHs
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I 1 M]

private theorem localFrame_reindex
    {Idx Idx' : Type*} {n : WithTop ℕ∞} {u : Set M}
    (e : Idx' ≃ Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (hframe : IsLocalFrameOn I E n frame u) :
    IsLocalFrameOn I E n (fun i x => frame (e i) x) u where
  linearIndependent := by
    intro x hx
    exact (hframe.linearIndependent hx).comp e e.injective
  generating := by
    intro x hx
    rw [show Set.range (fun i : Idx' => frame (e i) x) =
        Set.range (fun i : Idx => frame i x) by
      ext v
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨e i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨e.symm i, by simp⟩]
    exact hframe.generating hx
  contMDiffOn i := hframe.contMDiffOn (e i)

variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable [I.Boundaryless]
variable [IsManifold I ∞ M] [IsManifold I 2 M]
variable [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

def towerSolutionConst (k : Nat) : Real :=
  2 * Real.sqrt (Fintype.card (Fin (4 + k) -> Fin 3) : Real) *
    (((4 + k : Nat) : Real) * (3 : Real) ^ 2 + resStarCost k)

omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem towerHeatSolution
    {alpha t0 omega : Real} {hAlphaOmega : alpha < omega}
    {S : SolutionOn (I := I) (M := M)
      (RealTimeInterval.closedOpen alpha omega hAlphaOmega)}
    (hS : IsSolutionOn (I := I) S)
    (hAlphaT0 : alpha < t0) (hT0Omega : t0 < omega)
    (hdim : Module.finrank Real E = 3) (k : Nat) :
    let D' := RealTimeInterval.closedOpen t0 omega hT0Omega
    let S' := S.timeRestrict D'
    TowerHeatBoundOn (D := D')
      (nablaKRm04NormSqIntrinsic (I := I) S')
      (nablaKNormLap (I := I) S') (towerSolutionConst k) k := by
  classical
  let D' := RealTimeInterval.closedOpen t0 omega hT0Omega
  let S' := S.timeRestrict D'
  change TowerHeatBoundOn (D := D')
    (nablaKRm04NormSqIntrinsic (I := I) S')
    (nablaKNormLap (I := I) S') (towerSolutionConst k) k
  have hS' : IsSolutionOn (I := I) S' := by
    simpa [S', D'] using isSolutionOn_tailRestrict (I := I) hS hAlphaT0 hT0Omega
  intro t x
  let g := S'.base.metric (t : Real)
  let e : Fin 3 ≃ Fin (Module.finrank Real E) := finCongr hdim.symm
  let rawFrame := smoothOrthoFrame (I := I) g x
  let frame : Fin 3 -> (y : M) -> TangentSpace I y := fun i y => rawFrame (e i) y
  let u := smoothOrthoOpen (I := I) (M := M) x
  have hu : IsOpen u := by
    simpa [u] using smoothOrthoOpen_open (I := I) (M := M) x
  have hx : x ∈ u := by
    simpa [u] using mem_smoothOrthoOpen (I := I) (M := M) x
  have hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u := by
    simpa [frame, rawFrame, u] using
      localFrame_reindex (I := I) (M := M) e
        (smoothOrthoFrame (I := I) g x)
        (smoothOrtho_local (I := I) g x)
  have horthU : ∀ y : M, y ∈ u -> ∀ i j : Fin 3,
      g.inner y (frame i y) (frame j y) = if i = j then (1 : Real) else 0 := by
    intro y hy i j
    have h := smoothOrthoFrame_orthonormal (I := I) g x
      (interior_subset hy) (e i) (e j)
    simpa [frame, rawFrame] using h
  let basis := hframe.toBasisAt hx
  have horth : ∀ i j : Fin 3,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0 := by
    intro i j
    simpa [basis, IsLocalFrameOn.toBasisAt_coe] using horthU x hx i j
  have hdimT : ∀ y : M, Module.finrank Real (TangentSpace I y) = 3 := by
    intro y
    calc
      Module.finrank Real (TangentSpace I y) = Module.finrank Real E := rfl
      _ = 3 := hdim
  obtain ⟨T, _hTmem, hrest⟩ :=
    resStarSolution (I := I) (S := S) hS hAlphaT0 hT0Omega k t
      frame hframe hu hdimT horthU
  obtain ⟨C, hCeq, hC, htail⟩ := hrest
  obtain ⟨hcompDt, hres⟩ := htail
  subst C
  let gInvAll := localFrameInv (I := I) S' frame hframe
  let gInvDtAll := localFrameInvDt (I := I) S' frame hframe
  have hreg0 :=
    tailFrameTimeRegularity (I := I) (S := S) hS hAlphaT0 hT0Omega frame hframe
  have hreg : MetricFrameTimeRegularityInFrameOnLocal
      (I := I) S' gInvAll gInvDtAll frame u := by
    simpa [S', D', gInvAll, gInvDtAll] using hreg0
  let gInv : Real -> Fin 3 -> Fin 3 -> Real := fun r => gInvAll r x
  have hinv : ∀ r : Real,
      MetricInverseInBasis (I := I) (S'.base.metric r) x basis (gInv r) := by
    intro r i j
    constructor
    · simpa [gInv, gInvAll, basis, metricCompInFrame,
        IsLocalFrameOn.toBasisAt_coe] using
          (hreg.nondegenerateGram r x hx i j).1
    · simpa [gInv, gInvAll, basis, metricCompInFrame,
        IsLocalFrameOn.toBasisAt_coe] using
          (hreg.nondegenerateGram r x hx i j).2
  have hinvId : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Fin 3)) :=
    metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth
  have hgInv : gInv (t : Real) = identityInvMetric (Idx := Fin 3) :=
    MetricInverseInBasis.unique (I := I) g x basis _ _ (by simpa [g] using hinv (t : Real)) hinvId
  let ric : Fin 3 -> Fin 3 -> Real := fun i j =>
    S'.ricciAt (t : Real) x (vec2 (I := I) (basis i) (basis j))
  have hInvEvolution :=
    inverseMetricEvolution_of_metricFrameTimeRegularity
      (I := I) S' hS' gInvAll gInvDtAll frame hreg
  have hgInvDt : ∀ i j : Fin 3,
      HasDerivWithinAt (fun r : Real => gInv r i j)
        (2 * (∑ p : Fin 3, ∑ q : Fin 3,
          gInv (t : Real) i p * gInv (t : Real) j q * ric p q))
        D'.carrier (t : Real) := by
    intro i j
    simpa [gInv, gInvAll, ric, basis, inverseMetricEvolutionRHSInFrame,
      raisedRicciCompInFrame_apply, ricciCompInFrame,
      IsLocalFrameOn.toBasisAt_coe] using hInvEvolution t x hx i j
  let Tdot : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (4 + k) x :=
    metricTrace0S2TensorInBasis (I := I) basis (identityInvMetric (Idx := Fin 3))
        (nablaKRm04Field (I := I) S' (t : Real) (k + 2) x) + T x
  have hT : ∀ I0 : Fin (4 + k) -> Fin 3,
      HasDerivWithinAt
        (fun r : Real => tensor0SComponent (I := I)
          (nablaKRm04Field (I := I) S' r k x) (fun i => basis i) I0)
        (tensor0SComponent (I := I) Tdot (fun i => basis i) I0)
        D'.carrier (t : Real) := by
    intro I0
    simpa [S', D', Tdot, basis, IsLocalFrameOn.toBasisAt_coe] using
      hcompDt x hx I0
  have hst (j : Nat) : stNormSq (I := I) S' (t : Real) j x basis =
      nablaKRm04NormSqIntrinsic (I := I) S' j (t : Real) x := by
    simpa [stNormSq, nablaKRm04NormSqIntrinsic] using
      (compNormSqMulti_orthoBasis_eq_normSq0S (I := I)
        (S'.base.metric (t : Real)) basis (by simpa [g] using horth)
        (nablaKRm04Field (I := I) S' (t : Real) j x))
  have hresid : ∀ m : Fin (4 + k) -> Fin 3,
      |tensor0SComponent (I := I)
          (Tdot - metricTrace0S2TensorInBasis (I := I) basis (gInv (t : Real))
            (nablaKRm04Field (I := I) S' (t : Real) (k + 2) x))
          (fun i => basis i) m| ≤
        resStarCost k * ∑ j ∈ Finset.range (k + 1),
          Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S' j (t : Real) x) *
          Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S' (k - j) (t : Real) x) := by
    intro m
    have hcancel :
        Tdot - metricTrace0S2TensorInBasis (I := I) basis (gInv (t : Real))
            (nablaKRm04Field (I := I) S' (t : Real) (k + 2) x) = T x := by
      rw [hgInv]
      dsimp only [Tdot]
      abel
    rw [hcancel]
    simpa [S', D', basis, IsLocalFrameOn.toBasisAt_coe, hst] using
      hres x hx m
  have hlevel : compNormSqMulti (fun I0 : Fin (4 + k) -> Fin 3 =>
      tensor0SComponent (I := I) (nablaKRm04Field (I := I) S' (t : Real) k x)
        (fun i => basis i) I0) ≤
      nablaKRm04NormSqIntrinsic (I := I) S' k (t : Real) x := by
    exact le_of_eq (by
      simpa [tensor0SComponent_apply, nablaKRm04NormSqIntrinsic] using
        (compNormSqMulti_orthoBasis_eq_normSq0S (I := I)
          (S'.base.metric (t : Real)) basis (by simpa [g] using horth)
          (nablaKRm04Field (I := I) S' (t : Real) k x)))
  have hRic : ∀ p q : Fin 3, |ric p q| ≤
      (Fintype.card (Fin 3) : Real) *
        Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S' 0 (t : Real) x) := by
    intro p q
    change |metricRicciAt (I := I) (S'.base.metric (t : Real)) x
        (vec2 (I := I) (basis p) (basis q))| ≤
      (3 : Real) * Real.sqrt
        (inner0S (I := I) (S'.base.metric (t : Real)) x 4
          (metricRm04At (I := I) (S'.base.metric (t : Real)) x)
          (metricRm04At (I := I) (S'.base.metric (t : Real)) x))
    exact metricRicciComp_le (I := I) (g := S'.base.metric (t : Real))
      basis (by simpa [g] using horth) p q
  have hheat := nablaKNormHeatAt (I := I) S' k t x basis gInv ric Tdot
    (fun r => by simpa [MetricInverseInBasis, MetricInverseInBasis] using hinv r)
    hT hgInvDt
  have hreact0 := nablaKReactionAt_le (I := I) S' (t : Real) x basis
    (gInv (t : Real)) ric Tdot
    (nablaKRm04NormSqIntrinsic (I := I) S')
    (by simpa [g] using horth) hgInv hlevel hRic
    (resStarCost k) hC hresid
  have hreact : |nablaKReactionAt (I := I) S' k (t : Real) x basis
      (gInv (t : Real)) ric Tdot| ≤
      towerReactionSum (M := M) (nablaKRm04NormSqIntrinsic (I := I) S')
        (towerSolutionConst k) k (t : Real) x := by
    simpa [towerSolutionConst] using hreact0
  refine ⟨nablaKNormLap (I := I) S' k (t : Real) x +
      (-2 * nablaKRm04NormSqIntrinsic (I := I) S' (k + 1) (t : Real) x +
        nablaKReactionAt (I := I) S' k (t : Real) x basis
          (gInv (t : Real)) ric Tdot), hheat, ?_⟩
  linarith [le_abs_self (nablaKReactionAt (I := I) S' k (t : Real) x basis
    (gInv (t : Real)) ric Tdot), hreact]

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/StarSum/SolutionHeatEquation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/Solution/TimeTruncation.lean ======
section


open DifferentialGeometry.Analysis.Parabolic (towerReactionSum TowerHeatBoundOn towerReactionSum_mono_const)

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Set
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [T2Space M]
variable [I.Boundaryless] [CompactSpace M]
variable [VectorBundle Real E (TangentSpace I : M -> Type _)]

namespace BernsteinTower

omit [CompleteSpace E] [T2Space M] in
theorem estimate_of_heat
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily
      (I := I) (M := M) Real)
    {w wLap : Nat -> Real -> M -> Real}
    (levelC : Nat -> Real)
    (K aScale T : Real)
    (hT : 0 < T) (hK : 0 < K) (haScale : 0 <= aScale)
    (hslab : Set.Icc 0 T ⊆ D.carrier)
    (hregular : forall t : Real, t ∈ Set.Icc 0 T -> 0 < t -> t ∈ D.regular)
    (hw_nonneg : forall k : Nat, forall t : Real, forall x : M, 0 <= w k t x)
    (hw0_bound : forall t : Real, t ∈ Set.Icc 0 T -> forall x : M,
      w 0 t x <= K ^ 2)
    (hTK : T <= aScale / K)
    (hheat : forall k : Nat, TowerHeatBoundOn (D := D) w wLap (levelC k) k)
    (hLap : forall k : Nat, forall t : Real, t ∈ Set.Icc 0 T -> 0 < t -> forall x : M,
      DifferentialGeometry.Geometry.Curvature.heatOperatorWithDrift (I := I) G t
        (fun _y : M => (0 : TangentSpace I _y)) (w k t) x = wLap k t x)
    (hw_cont : forall k : Nat, ContinuousOn (fun p : Real × M => w k p.1 p.2)
      (DifferentialGeometry.Analysis.Parabolic.spacetimeSlab (M := M) T))
    (hw_space : forall k : Nat, forall t : Real, t ∈ Set.Icc 0 T -> 0 < t -> forall y : M,
      MDifferentiableAt I (modelWithCornersSelf Real Real) (w k t) y)
    (hw_grad : forall k : Nat, forall t : Real, t ∈ Set.Icc 0 T -> 0 < t -> forall x : M,
      MDiffAt (T% fun y : M =>
        DifferentialGeometry.Geometry.Operator.gradientFun (I := I) (G.metric t) (w k t) y) x)
    (m : Nat) (c : Real) (hc : 0 <= c)
    (hlevelC : forall k : Nat, k <= m -> levelC k <= c)
    {t : Real} (htmem : t ∈ Set.Icc 0 T) (htpos : 0 < t) (x : M) :
    w m t x <= (towerConst c aScale m) ^ 2 * K ^ 2 / t ^ m := by
  classical
  let w' : Nat -> Real -> M -> Real := fun k =>
    if k <= m then w k else fun _ _ => 0
  let wLap' : Nat -> Real -> M -> Real := fun k =>
    if k <= m then wLap k else fun _ _ => 0
  have hw'_le : forall k : Nat, k <= m -> w' k = w k := by
    intro k hk
    simp only [w', ite_eq_left hk]
  have hw'_gt : forall k : Nat, ¬ k <= m -> w' k = fun _ _ => 0 := by
    intro k hk
    simp only [w', ite_eq_right hk]
  have hwLap'_le : forall k : Nat, k <= m -> wLap' k = wLap k := by
    intro k hk
    simp only [wLap', ite_eq_left hk]
  have hwLap'_gt : forall k : Nat, ¬ k <= m -> wLap' k = fun _ _ => 0 := by
    intro k hk
    simp only [wLap', ite_eq_right hk]
  have hw'_val_le : forall k : Nat, k <= m -> forall s : Real, forall y : M,
      w' k s y = w k s y := by
    intro k hk s y
    rw [hw'_le k hk]
  have hw'_val_gt : forall k : Nat, ¬ k <= m -> forall s : Real, forall y : M,
      w' k s y = 0 := by
    intro k hk s y
    rw [hw'_gt k hk]
  have hwLap'_val_le : forall k : Nat, k <= m -> forall s : Real, forall y : M,
      wLap' k s y = wLap k s y := by
    intro k hk s y
    rw [hwLap'_le k hk]
  have hwLap'_val_gt : forall k : Nat, ¬ k <= m -> forall s : Real, forall y : M,
      wLap' k s y = 0 := by
    intro k hk s y
    rw [hwLap'_gt k hk]
  have hw'_nonneg : forall k : Nat, forall s : Real, forall y : M, 0 <= w' k s y := by
    intro k s y
    by_cases hk : k <= m
    · rw [hw'_val_le k hk]
      exact hw_nonneg k s y
    · rw [hw'_val_gt k hk]
  have hreact_eq : forall k : Nat, k <= m -> forall s : Real, forall y : M,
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
  let B : BernsteinTower (I := I) G :=
    { D := D
      w := w'
      wLap := wLap'
      c := c
      K := K
      α := aScale
      T := T
      time_pos := hT
      reactionConstant_nonneg := hc
      curvatureBound_pos := hK
      scale_nonneg := haScale
      time_window_subset := hslab
      regular_on_positive_time := hregular
      quantity_nonneg := by
        intro k s _hs y
        exact hw'_nonneg k s y
      initial_order_bound := by
        intro s hs y
        rw [hw'_val_le 0 (Nat.zero_le m)]
        exact hw0_bound s hs y
      time_le_scale_div_curvatureBound := hTK
      towerHeatBound := by
        intro k tau y
        rcases lt_trichotomy k m with hlt | heq | hgt
        · have hk_le : k <= m := le_of_lt hlt
          have hk1_le : k + 1 <= m := hlt
          obtain ⟨d, hderiv, hle⟩ := hheat k tau y
          refine ⟨d, ?_, ?_⟩
          · have hfun : (fun s : Real => w' k s y) = (fun s : Real => w k s y) := by
              funext s
              rw [hw'_val_le k hk_le]
            rw [hfun]
            exact hderiv
          · rw [hwLap'_val_le k hk_le, hw'_val_le (k + 1) hk1_le,
              hreact_eq k hk_le]
            have hmono : towerReactionSum (M := M) w (levelC k) k (tau : Real) y <=
                towerReactionSum (M := M) w c k (tau : Real) y :=
              towerReactionSum_mono_const w (hlevelC k hk_le) k (tau : Real) y
            linarith
        · subst heq
          have hk_le : k <= k := le_rfl
          have hk1_gt : ¬ k + 1 <= k := by omega
          obtain ⟨d, hderiv, hle⟩ := hheat k tau y
          refine ⟨d, ?_, ?_⟩
          · have hfun : (fun s : Real => w' k s y) = (fun s : Real => w k s y) := by
              funext s
              rw [hw'_val_le k hk_le]
            rw [hfun]
            exact hderiv
          · rw [hwLap'_val_le k hk_le, hw'_val_gt (k + 1) hk1_gt,
              hreact_eq k hk_le]
            have hmono : towerReactionSum (M := M) w (levelC k) k (tau : Real) y <=
                towerReactionSum (M := M) w c k (tau : Real) y :=
              towerReactionSum_mono_const w (hlevelC k hk_le) k (tau : Real) y
            have hnn : 0 <= w (k + 1) (tau : Real) y := hw_nonneg (k + 1) (tau : Real) y
            nlinarith
        · have hk_gt : ¬ k <= m := by omega
          have hk1_gt : ¬ k + 1 <= m := by omega
          refine ⟨0, ?_, ?_⟩
          · have hfun : (fun s : Real => w' k s y) = (fun _s : Real => (0 : Real)) := by
              funext s
              rw [hw'_val_gt k hk_gt]
            rw [hfun]
            exact hasDerivWithinAt_const _ _ _
          · rw [hwLap'_val_gt k hk_gt, hw'_val_gt (k + 1) hk1_gt]
            have hreact0 : towerReactionSum (M := M) w' c k (tau : Real) y = 0 := by
              unfold towerReactionSum
              apply Finset.sum_eq_zero
              intro j _
              rw [hw'_val_gt k hk_gt]
              simp
            rw [hreact0]
            norm_num
      heatOperator_eq := by
        intro k s hs hspos y
        by_cases hk : k <= m
        · have hfun : w' k s = w k s := by
            funext z
            rw [hw'_val_le k hk]
          rw [hwLap'_val_le k hk, hfun]
          exact hLap k s hs hspos y
        · have hfun : w' k s = fun _z : M => (0 : Real) := by
            funext z
            rw [hw'_val_gt k hk]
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
            funext p
            rw [hw'_val_le k hk]
          rw [hfun]
          exact hw_cont k
        · have hfun : (fun p : Real × M => w' k p.1 p.2) =
              (fun _p : Real × M => (0 : Real)) := by
            funext p
            rw [hw'_val_gt k hk]
          rw [hfun]
          exact continuousOn_const
      spatial_differentiable := by
        intro k s hs hspos y
        by_cases hk : k <= m
        · have hfun : w' k s = w k s := by
            funext z
            rw [hw'_val_le k hk]
          rw [hfun]
          exact hw_space k s hs hspos y
        · have hfun : w' k s = fun _z : M => (0 : Real) := by
            funext z
            rw [hw'_val_gt k hk]
          rw [hfun]
          exact mdifferentiableAt_const
      gradient_differentiable := by
        intro k s hs hspos y
        by_cases hk : k <= m
        · have hfun : w' k s = w k s := by
            funext z
            rw [hw'_val_le k hk]
          simp only [hfun]
          exact hw_grad k s hs hspos y
        · have hfun : w' k s = fun _z : M => (0 : Real) := by
            funext z
            rw [hw'_val_gt k hk]
          simp only [hfun]
          refine (mdifferentiableAt_zeroSection (𝕜 := Real) (F := E)
            (E := (TangentSpace I : M -> Type _)) (x := y)).congr_of_eventuallyEq ?_
          filter_upwards with z
          exact congrArg (fun v => (⟨z, v⟩ : TotalSpace E (TangentSpace I)))
            (DifferentialGeometry.Geometry.Operator.gradientFun_const (I := I) (G.metric s) 0 z) }
  have hkey : B.w m t x <= (towerConst B.c B.α m) ^ 2 * B.K ^ 2 / t ^ m :=
    B.estimate_div m htmem htpos x
  simp only [B] at hkey
  rw [hw'_val_le m le_rfl t x] at hkey
  exact hkey

end BernsteinTower

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/Solution/TimeTruncation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Shi/Estimate.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Set DifferentialGeometry.Tensor0SBundle

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
variable [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [IsManifold I 2 M]
  [CompactSpace M] [BoundarylessManifold I M] in
theorem canonical_curvature_norm_sq_bounded_of_realization
    {alpha omega : Real} {hAlphaOmega : alpha < omega}
    {S : SolutionOn (I := I) (M := M)
      (RealTimeInterval.closedOpen alpha omega hAlphaOmega)}
    (Rm04 : Real -> Tensor04Section (I := I) (M := M))
    (hRm : ∀ t ∈ Set.Ico alpha omega,
      rm04RealizesConnection (I := I) (S.base.metric t)
        (metricCov (I := I) (M := M) (S.base.metric t)) (Rm04 t))
    (hbound : exists K : Real, forall t : Real, forall x : M,
      alpha <= t -> t < omega ->
        normSq0S (I := I) (S.base.metric t) x 4 (Rm04 t x) <= K) :
    exists K : Real, forall t : Real, forall x : M,
      alpha <= t -> t < omega ->
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) <= K := by
  obtain ⟨K, hK⟩ := hbound
  refine ⟨K, fun t x htAlpha htOmega => ?_⟩
  have hcan :
      rm04RealizesConnection (I := I) (S.base.metric t)
        (metricCov (I := I) (M := M) (S.base.metric t)) (S.base.rm04 t) := by
    change rm04RealizesConnection (I := I) (S.base.metric t)
      (leviCivitaConnectionOfMetric (I := I) (S.base.metric t))
      (metricRm04 (I := I) (M := M) (S.base.metric t))
    rw [show metricRm04 (I := I) (M := M) (S.base.metric t) =
      (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm04 by rfl]
    exact (metricCurvatureSections (I := I) (M := M) (S.base.metric t)).rm04Realizes
  have heq := rm04_eq_of_realizes (I := I) (S.base.metric t)
    (metricCov (I := I) (M := M) (S.base.metric t)) hcan
    (hRm t ⟨htAlpha, htOmega⟩) x
  rw [heq]
  exact hK t x htAlpha htOmega

theorem movingRmBoundSolution
    {alpha omega : Real} {hAlphaOmega : alpha < omega}
    {S : SolutionOn (I := I) (M := M)
      (RealTimeInterval.closedOpen alpha omega hAlphaOmega)}
    (beta : Real) (hBeta : beta ∈ Set.Ioo alpha omega) (order : Nat)
    (hdim : Module.finrank Real E = 3)
    (hS : IsSolutionOn (I := I) S)
    (hbound : exists K0 : Real, forall t : Real, forall x : M,
      alpha <= t -> t < omega ->
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) <= K0) :
    ∃ KRm : Real, 0 <= KRm ∧
      ∀ psi : Real, psi ∈ Set.Ico beta omega ->
        ∀ k : Nat, k <= order -> ∀ t : Real, t ∈ Set.Icc beta psi -> ∀ x : M,
          nablaKRm04NormSqIntrinsic (I := I) S k t x <= KRm := by
  classical
  obtain ⟨K0, hK0⟩ := hbound
  obtain ⟨t0, hAlphaT0, hT0Beta⟩ := exists_between hBeta.1
  have hT0Omega : t0 < omega := hT0Beta.trans hBeta.2
  have hShift : alpha - t0 < omega - t0 := sub_lt_sub_right hAlphaOmega t0
  let DShift := RealTimeInterval.closedOpen (alpha - t0) (omega - t0) hShift
  let SShift : SolutionOn (I := I) (M := M) DShift :=
    (S.timeShift t0).timeRestrict DShift
  have hSShift : IsSolutionOn (I := I) SShift := by
    apply isSolutionOn_timeRestrict (I := I) (isSolutionOn_timeShift (I := I) hS t0)
    · intro s hs
      change s + t0 ∈ Set.Ico alpha omega
      change s ∈ Set.Ico (alpha - t0) (omega - t0) at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · intro s hs
      change s + t0 ∈ Set.Ioo alpha omega
      change s ∈ Set.Ioo (alpha - t0) (omega - t0) at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hZeroOmega : 0 < omega - t0 := sub_pos.mpr hT0Omega
  let D0 := RealTimeInterval.closedOpen 0 (omega - t0) hZeroOmega
  let S0 : SolutionOn (I := I) (M := M) D0 := SShift.timeRestrict D0
  have hS0 : IsSolutionOn (I := I) S0 := by
    simpa only [S0, D0, DShift] using
      (isSolutionOn_tailRestrict (I := I) hSShift (sub_neg.mpr hAlphaT0) hZeroOmega)
  have hHeat (k : Nat) :
      TowerHeatBoundOn (D := D0)
        (nablaKRm04NormSqIntrinsic (I := I) S0)
        (nablaKNormLap (I := I) S0) (towerSolutionConst k) k := by
    simpa only [S0, D0, DShift] using
      (towerHeatSolution (I := I) hSShift (sub_neg.mpr hAlphaT0) hZeroOmega hdim k)
  let delta : Real := beta - t0
  have hDelta : 0 < delta := by simpa only [delta] using sub_pos.mpr hT0Beta
  let K : Real := max 1 K0
  have hKOne : 1 <= K := by exact le_max_left 1 K0
  have hKPos : 0 < K := lt_of_lt_of_le zero_lt_one hKOne
  have hK0K : K0 <= K := by exact le_max_right 1 K0
  let aScale : Real := K * (omega - t0)
  have hScale : 0 <= aScale := by
    exact mul_nonneg hKPos.le hZeroOmega.le
  let levels : Finset Nat := Finset.range (order + 1)
  have hLevels : levels.Nonempty := by
    refine ⟨0, ?_⟩
    simp only [levels, Finset.mem_range]
    omega
  let c : Real := max 0 (levels.sup' hLevels towerSolutionConst)
  have hc : 0 <= c := le_max_left _ _
  have hLevel (k : Nat) (hk : k <= order) : towerSolutionConst k <= c := by
    have hkMem : k ∈ levels := by
      simp only [levels, Finset.mem_range]
      omega
    exact (Finset.le_sup' towerSolutionConst hkMem).trans (le_max_right _ _)
  let B : Nat -> Real := fun k =>
    (towerConst c aScale k) ^ 2 * K ^ 2 / delta ^ k
  let KRm : Real := levels.sup' hLevels B
  have hKRm : 0 <= KRm := by
    have hB0 : 0 <= B 0 := by
      simp only [B, pow_zero, div_one]
      positivity
    have hZeroMem : 0 ∈ levels := by
      simp only [levels, Finset.mem_range]
      omega
    exact hB0.trans (Finset.le_sup' B hZeroMem)
  refine ⟨KRm, hKRm, ?_⟩
  intro psi hPsi k hk t ht x
  have hT : 0 < psi - t0 := by linarith [hT0Beta, hPsi.1]
  have hSlab : Set.Icc 0 (psi - t0) ⊆ D0.carrier := by
    intro s hs
    change s ∈ Set.Ico 0 (omega - t0)
    exact ⟨hs.1, by linarith [hs.2, hPsi.2]⟩
  have hRegular : forall s : Real, s ∈ Set.Icc 0 (psi - t0) -> 0 < s ->
      s ∈ D0.regular := by
    intro s hs hsPos
    change s ∈ Set.Ioo 0 (omega - t0)
    exact ⟨hsPos, by linarith [hs.2, hPsi.2]⟩
  have hw0 : forall s : Real, s ∈ Set.Icc 0 (psi - t0) -> forall y : M,
      nablaKRm04NormSqIntrinsic (I := I) S0 0 s y <= K ^ 2 := by
    intro s hs y
    have hRaw := hK0 (s + t0) y (by linarith [hAlphaT0, hs.1])
      (by linarith [hs.2, hPsi.2])
    have hRaw' : nablaKRm04NormSqIntrinsic (I := I) S0 0 s y <= K0 := by
      rw [nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero]
      change normSq0S (I := I) (S.base.metric (s + t0)) y 4
        (S.base.rm04 (s + t0) y) ≤ K0
      exact hRaw
    nlinarith [hK0K, hKOne]
  have hTK : psi - t0 <= aScale / K := by
    calc
      psi - t0 <= omega - t0 := by linarith [hPsi.2]
      _ = aScale / K := by
        apply (eq_div_iff (ne_of_gt hKPos)).2
        dsimp only [aScale]
        ring
  have hLap : forall j : Nat, forall s : Real, s ∈ Set.Icc 0 (psi - t0) ->
      0 < s -> forall y : M,
        heatOperatorWithDrift (I := I) (flowG (I := I) S0) s
          (fun _z : M => (0 : TangentSpace I _z))
          (nablaKRm04NormSqIntrinsic (I := I) S0 j s) y =
            nablaKNormLap (I := I) S0 j s y := by
    intro j s _hs _hsPos y
    rw [heatOperatorWithDrift_zero_drift, heatOperator_eq_laplacianAt,
      laplacianAt_eq]
    rfl
  have hwCont : forall j : Nat, ContinuousOn
      (fun p : Real × M => nablaKRm04NormSqIntrinsic (I := I) S0 j p.1 p.2)
      (spacetimeSlab (M := M) (psi - t0)) := by
    intro j
    have hJoint := (towerNorm_joint (I := I) hSShift j).continuousOn
    have hSub : spacetimeSlab (M := M) (psi - t0) ⊆ DShift.regular ×ˢ Set.univ := by
      intro p hp
      change p.1 ∈ Set.Icc 0 (psi - t0) ∧ p.2 ∈ Set.univ at hp
      change p.1 ∈ Set.Ioo (alpha - t0) (omega - t0) ∧ p.2 ∈ Set.univ
      exact ⟨⟨by linarith [hAlphaT0, hp.1.1], by linarith [hp.1.2, hPsi.2]⟩, hp.2⟩
    have hfun :
        (fun p : Real × M => nablaKRm04NormSqIntrinsic (I := I) S0 j p.1 p.2) =
          (fun p : Real × M => nablaKRm04NormSqIntrinsic (I := I) SShift j p.1 p.2) := by
      funext p
      simp only [nablaKRm04NormSqIntrinsic]
      rw [nablaKRm_eq_iterCov (I := I) S0 p.1 j,
        nablaKRm_eq_iterCov (I := I) SShift p.1 j]
      rfl
    rw [hfun]
    exact hJoint.mono hSub
  have hwSpace : forall j : Nat, forall s : Real, s ∈ Set.Icc 0 (psi - t0) ->
      0 < s -> forall y : M,
        MDifferentiableAt I (modelWithCornersSelf Real Real)
          (nablaKRm04NormSqIntrinsic (I := I) S0 j s) y := by
    intro j s _hs _hsPos y
    exact (nablaKNorm_smooth (I := I) S0 s j).contMDiffAt.mdifferentiableAt (by simp)
  have htShiftMem : t - t0 ∈ Set.Icc 0 (psi - t0) :=
    ⟨by linarith [hT0Beta, ht.1], by linarith [ht.2]⟩
  have htShiftPos : 0 < t - t0 := by linarith [hT0Beta, ht.1]
  have hEstimate := BernsteinTower.estimate_of_heat (I := I)
    (D := D0) (flowG (I := I) S0)
    (w := nablaKRm04NormSqIntrinsic (I := I) S0)
    (wLap := nablaKNormLap (I := I) S0) towerSolutionConst
    K aScale (psi - t0) hT hKPos hScale hSlab hRegular
    (fun j s y => nablaKRm04NormSqIntrinsic_nonneg (I := I) S0 j s y)
    hw0 hTK hHeat hLap hwCont hwSpace
    (fun j s _hs _hsPos y => gradientFun_mdiffAt (I := I) (S0.base.metric s)
      (nablaKNorm_smooth (I := I) S0 s j) y)
    k c hc
    (fun j hj => hLevel j (hj.trans hk)) htShiftMem htShiftPos x
  have hNum : 0 <= (towerConst c aScale k) ^ 2 * K ^ 2 := by positivity
  have hPow : delta ^ k <= (t - t0) ^ k := by
    gcongr
    linarith [ht.1]
  have hUniform : nablaKRm04NormSqIntrinsic (I := I) S0 k (t - t0) x <=
      (towerConst c aScale k) ^ 2 * K ^ 2 / delta ^ k :=
    hEstimate.trans (div_le_div_of_nonneg_left hNum (pow_pos hDelta k) hPow)
  have hField :
      nablaKRm04Field (I := I) S0 (t - t0) k =
        nablaKRm04Field (I := I) S t k := by
    have hTime : t - t0 + t0 = t := by ring
    rw [nablaKRm_eq_iterCov (I := I) S0 (t - t0) k,
      nablaKRm_eq_iterCov (I := I) S t k]
    simp [S0, SShift, SolutionOn.timeRestrict, SolutionOn.timeShift,
      SolutionFamily.timeShift, SolutionFamily.rm04, hTime]
  have hUniformS : nablaKRm04NormSqIntrinsic (I := I) S k t x <= B k := by
    unfold nablaKRm04NormSqIntrinsic at hUniform ⊢
    rw [hField] at hUniform
    simpa [B, S0, SShift, SolutionOn.timeRestrict, SolutionOn.timeShift,
      SolutionFamily.timeShift] using hUniform
  have hkMem : k ∈ levels := by
    simp only [levels, Finset.mem_range]
    omega
  exact hUniformS.trans (Finset.le_sup' B hkMem)

theorem movingShiBoundN
    {alpha omega : Real} {hAlphaOmega : alpha < omega}
    {S : SolutionOn (I := I) (M := M)
      (RealTimeInterval.closedOpen alpha omega hAlphaOmega)}
    (beta : Real) (hBeta : beta ∈ Set.Ioo alpha omega) (order : Nat)
    (hdim : Module.finrank Real E = 3)
    (hS : IsSolutionOn (I := I) S)
    (hbound : exists K0 : Real, forall t : Real, forall x : M,
      alpha <= t -> t < omega ->
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) <= K0) :
    exists KShi : Real, 0 <= KShi ∧
      forall psi : Real, psi ∈ Set.Ico beta omega ->
        MovingShiBoundOn (I := I) Set.univ beta psi
          (fun _ t => S.base.metric t) order KShi := by
  classical
  obtain ⟨KRm, hKRm, hRm⟩ :=
    movingRmBoundSolution (I := I) beta hBeta order hdim hS hbound
  let levels : Finset Nat := Finset.range (order + 1)
  have hLevels : levels.Nonempty := by
    refine ⟨0, ?_⟩
    simp only [levels, Finset.mem_range]
    omega
  let A : Nat -> Real := fun k =>
    (Module.finrank Real E : Real) ^ ((2 + k) + 2) * KRm
  let KShi : Real := Real.sqrt (levels.sup' hLevels A)
  have hKShi : 0 <= KShi := Real.sqrt_nonneg _
  refine ⟨KShi, hKShi, ?_⟩
  intro psi hPsi k hk _i t ht x _hx
  have hRmK := hRm psi hPsi k hk t ht x
  have hRic := ricTower_normSq_le (I := I) S t k x
  have hRicA :
      normSq0S (I := I) (S.base.metric t) x (2 + k)
          (ricCovTower (I := I) (S.base.metric t) (S.base.metric t) k x) <= A k := by
    calc
      _ <= (Module.finrank Real E : Real) ^ ((2 + k) + 2) *
          nablaKRm04NormSqIntrinsic (I := I) S k t x := hRic
      _ <= (Module.finrank Real E : Real) ^ ((2 + k) + 2) * KRm :=
        mul_le_mul_of_nonneg_left hRmK (by positivity)
      _ = A k := rfl
  have hkMem : k ∈ levels := by
    simp only [levels, Finset.mem_range]
    omega
  have hTerm : Real.sqrt (A k) <= KShi := by
    exact (Real.sqrt_le_sqrt (Finset.le_sup' A hkMem))
  exact (Real.sqrt_le_sqrt hRicA).trans hTerm

theorem movingShiBoundSolution
    {alpha omega : Real} {hAlphaOmega : alpha < omega}
    {S : SolutionOn (I := I) (M := M)
      (RealTimeInterval.closedOpen alpha omega hAlphaOmega)}
    (hdim : Module.finrank Real E = 3)
    (hS : IsSolutionOn (I := I) S)
    (hbound : exists K0 : Real, forall t : Real, forall x : M,
      alpha <= t -> t < omega ->
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) <= K0) :
    ∃ KShi : Real, 0 <= KShi ∧ ∃ tShi : Real, tShi ∈ Set.Ico alpha omega ∧
      ∀ psi : Real, psi ∈ Set.Ico tShi omega ->
        MovingShiBoundOn (I := I) Set.univ tShi psi
          (fun _ t => S.base.metric t) 3 KShi := by
  obtain ⟨tShi, hAlphaShi, hShiOmega⟩ := exists_between hAlphaOmega
  obtain ⟨KShi, hKShi, hShi⟩ :=
    movingShiBoundN (I := I) tShi ⟨hAlphaShi, hShiOmega⟩ 3 hdim hS hbound
  exact ⟨KShi, hKShi, tShi, ⟨hAlphaShi.le, hShiOmega⟩, hShi⟩

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Shi/Estimate.lean ======
