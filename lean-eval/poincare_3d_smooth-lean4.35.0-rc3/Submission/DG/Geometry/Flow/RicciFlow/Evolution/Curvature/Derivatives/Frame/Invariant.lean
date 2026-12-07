-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Curvature/MultiNormHeat.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Solution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/FrozenSlot.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Commutator/Bound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Commutator/FirstTermBound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Evolution/ReactionBound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Frame/Invariant.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Raising
import Submission.DG.Geometry.Connection.MetricTrace.Higher
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.SecondTermBound
import Submission.DG.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ContractionLeibniz
import Submission.DG.Geometry.Operator.Gradient.CotangentSharpSmoothness
import Submission.DG.Geometry.Connection.ChartBridge.Metric.OrthonormalComponents

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Curvature/MultiNormHeat.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Tensor0SBundle
open scoped BigOperators

section PointwiseAlgebra

variable {Idx : Type*} [Fintype Idx]

def compPairMulti {r : ℕ} (A B : (Fin r → Idx) → Real) : Real :=
  ∑ m : Fin r → Idx, A m * B m

theorem compPairMulti_self {r : ℕ} (A : (Fin r → Idx) → Real) :
    compPairMulti A A = compNormSqMulti A := by
  unfold compPairMulti compNormSqMulti
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

theorem compPairMulti_comm {r : ℕ} (A B : (Fin r → Idx) → Real) :
    compPairMulti A B = compPairMulti B A := by
  unfold compPairMulti
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

end PointwiseAlgebra

section Producer

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

def MultiLevelTimeDerivOn {r : ℕ}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (level : Real -> M -> (Fin r → Idx) → Real)
    (levelDt : Real -> M -> (Fin r → Idx) → Real) : Prop :=
  ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
    (m : Fin r → Idx),
    HasDerivWithinAt
      (fun s : Real => level s x m)
      (levelDt (t : Real) x m)
      D.carrier
      (t : Real)

def MultiNormSqDef {r : ℕ}
    (level : Real -> M -> (Fin r → Idx) → Real)
    (normSq : Real -> M -> Real) : Prop :=
  ∀ (t : Real) (x : M), normSq t x = compNormSqMulti (level t x)

def MultiNormLaplacianSplit {r : ℕ}
    (level : Real -> M -> (Fin r → Idx) → Real)
    (levelLap : Real -> M -> (Fin r → Idx) → Real)
    (nextLevel : Real -> M -> (Fin (r + 1) → Idx) → Real)
    (normLap nextNormSq : Real -> M -> Real) : Prop :=
  (∀ (t : Real) (x : M),
      normLap t x =
        2 * compPairMulti (levelLap t x) (level t x) +
          2 * nextNormSq t x) ∧
    (∀ (t : Real) (x : M),
      nextNormSq t x = compNormSqMulti (nextLevel t x))

def multiReactionDown {r : ℕ}
    (level levelDt levelLap : Real -> M -> (Fin r → Idx) → Real)
    (t : Real) (x : M) : Real :=
  2 * compPairMulti (fun m => levelDt t x m - levelLap t x m) (level t x)

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] [DecidableEq Idx] in
theorem hasDerivWithinAt_compNormSqMulti {r : ℕ}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (level levelDt : Real -> M -> (Fin r → Idx) → Real)
    (h_dt : MultiLevelTimeDerivOn (D := D) level levelDt)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M) :
    HasDerivWithinAt
      (fun s : Real => compNormSqMulti (level s x))
      (2 * compPairMulti (levelDt (t : Real) x) (level (t : Real) x))
      D.carrier
      (t : Real) := by
  classical
  have hsum :
      HasDerivWithinAt
        (fun s : Real => ∑ m : Fin r → Idx, (level s x m) ^ 2)
        (∑ m : Fin r → Idx,
          2 * level (t : Real) x m * levelDt (t : Real) x m)
        D.carrier
        (t : Real) := by
    refine HasDerivWithinAt.fun_sum ?_
    intro m _hm
    have hm := h_dt t x m
    have hmul := hm.mul hm
    have hgoal :
        HasDerivWithinAt (fun s : Real => level s x m * level s x m)
          (2 * level (t : Real) x m * levelDt (t : Real) x m) D.carrier (t : Real) := by
      refine hmul.congr_deriv ?_
      ring
    simpa [pow_two] using hgoal
  have hval :
      (∑ m : Fin r → Idx,
          2 * level (t : Real) x m * levelDt (t : Real) x m) =
        2 * compPairMulti (levelDt (t : Real) x) (level (t : Real) x) := by
    unfold compPairMulti
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hval] at hsum
  simpa [compNormSqMulti] using hsum

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] [DecidableEq Idx] in
theorem multiNormHeatEquationOn_of_components {r : ℕ}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (level levelDt levelLap : Real -> M -> (Fin r → Idx) → Real)
    (nextLevel : Real -> M -> (Fin (r + 1) → Idx) → Real)
    (normSq normLap nextNormSq : Real -> M -> Real)
    (h_dt : MultiLevelTimeDerivOn (D := D) level levelDt)
    (h_normSq : MultiNormSqDef (M := M) level normSq)
    (h_lap : MultiNormLaplacianSplit (M := M) level levelLap nextLevel
      normLap nextNormSq) :
    ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
      HasDerivWithinAt
        (fun s : Real => normSq s x)
        (normLap (t : Real) x +
          (-2 * nextNormSq (t : Real) x +
            multiReactionDown level levelDt levelLap (t : Real) x))
        D.carrier
        (t : Real) := by
  classical
  obtain ⟨h_lap_eq, _h_next⟩ := h_lap
  intro t x
  have hderiv :
      HasDerivWithinAt
        (fun s : Real => compNormSqMulti (level s x))
        (2 * compPairMulti (levelDt (t : Real) x) (level (t : Real) x))
        D.carrier
        (t : Real) :=
    hasDerivWithinAt_compNormSqMulti (D := D) level levelDt h_dt t x
  have hfun :
      HasDerivWithinAt
        (fun s : Real => normSq s x)
        (2 * compPairMulti (levelDt (t : Real) x) (level (t : Real) x))
        D.carrier
        (t : Real) := by
    refine hderiv.congr ?_ ?_
    · intro s _hs; exact h_normSq s x
    · exact h_normSq (t : Real) x
  have hval :
      normLap (t : Real) x +
          (-2 * nextNormSq (t : Real) x +
            multiReactionDown level levelDt levelLap (t : Real) x) =
        2 * compPairMulti (levelDt (t : Real) x) (level (t : Real) x) := by
    rw [h_lap_eq (t : Real) x]
    set N : Real := nextNormSq (t : Real) x with hNdef
    have hpair :
        compPairMulti (levelLap (t : Real) x) (level (t : Real) x) +
            compPairMulti
              (fun m => levelDt (t : Real) x m - levelLap (t : Real) x m)
              (level (t : Real) x) =
          compPairMulti (levelDt (t : Real) x) (level (t : Real) x) := by
      unfold compPairMulti
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    unfold multiReactionDown
    have : 2 * compPairMulti (levelLap (t : Real) x) (level (t : Real) x) + 2 * N +
          (-2 * N +
            2 * compPairMulti
              (fun m => levelDt (t : Real) x m - levelLap (t : Real) x m)
              (level (t : Real) x)) =
        2 * (compPairMulti (levelLap (t : Real) x) (level (t : Real) x) +
          compPairMulti
            (fun m => levelDt (t : Real) x m - levelLap (t : Real) x m)
            (level (t : Real) x)) := by ring
    rw [this, hpair]
  rw [hval]
  exact hfun

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] [DecidableEq Idx] in
theorem multiReactionDown_eq_of_residual {r : ℕ}
    (level levelDt levelLap star : Real -> M -> (Fin r → Idx) → Real)
    (t : Real) (x : M)
    (hres : ∀ m : Fin r → Idx,
      levelDt t x m - levelLap t x m = star t x m) :
    multiReactionDown level levelDt levelLap t x =
      2 * compPairMulti (star t x) (level t x) := by
  unfold multiReactionDown compPairMulti
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only []
  rw [hres m]

end Producer

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Curvature/MultiNormHeat.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Solution.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open scoped BigOperators

section ScalarProducer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [TopologicalSpace M] in
theorem nablaRm04NormHeatBoundSharp_scalar
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (u uLap nabla2 reaction v : Real -> M -> Real) (cReact : Real)
    (h_heat : NablaRm04NormHeatEquationOn (D := D) u uLap nabla2 reaction)
    (hreact_bound : ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M), reaction (t : Real) x ≤ cReact * Real.sqrt (v (t : Real) x) * u (t : Real) x) :
    ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
      ∃ d : Real,
        HasDerivWithinAt (fun s : Real => u s x) d D.carrier (t : Real) ∧
        d ≤ uLap (t : Real) x +
          (-2 * nabla2 (t : Real) x +
            cReact * Real.sqrt (v (t : Real) x) * u (t : Real) x) := by
  intro t x
  refine ⟨_, h_heat t x, ?_⟩
  have hr := hreact_bound t x
  linarith [hr]

omit [TopologicalSpace M] in
theorem nablaRm04NormHeatBoundOn_scalar
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (u uLap nabla2 reaction v : Real -> M -> Real) (cReact : Real)
    (h_heat : NablaRm04NormHeatEquationOn (D := D) u uLap nabla2 reaction)
    (hnabla2_nonneg : ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime
      D)
      (x : M), 0 ≤ nabla2 (t : Real) x)
    (hreact_bound : ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M), reaction (t : Real) x ≤ cReact * Real.sqrt (v (t : Real) x) * u (t : Real) x) :
    NablaRm04NormHeatBoundOn (D := D) u uLap v cReact := by
  intro t x
  obtain ⟨d, hderiv, hle⟩ :=
    nablaRm04NormHeatBoundSharp_scalar (D := D) u uLap nabla2 reaction v cReact
      h_heat hreact_bound t x
  refine ⟨d, hderiv, ?_⟩
  have hdrop : 0 ≤ 2 * nabla2 (t : Real) x := by
    have := hnabla2_nonneg t x; linarith
  linarith [hle, hdrop]

end ScalarProducer

section BochnerBridge

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] [DecidableEq Idx] in
theorem nablaRm04NormHeatEquationOn_of_multiBochner
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (level levelDt levelLap : Real -> M -> (Fin 5 → Idx) → Real)
    (nextLevel : Real -> M -> (Fin (5 + 1) → Idx) → Real)
    (normSq normLap nextNormSq : Real -> M -> Real)
    (h_dt : MultiLevelTimeDerivOn (D := D) level levelDt)
    (h_normSq : MultiNormSqDef (M := M) level normSq)
    (h_lap : MultiNormLaplacianSplit (M := M) level levelLap nextLevel
      normLap nextNormSq) :
    NablaRm04NormHeatEquationOn (D := D) normSq normLap nextNormSq
      (multiReactionDown level levelDt levelLap) := by
  intro t x
  exact multiNormHeatEquationOn_of_components (D := D) level levelDt levelLap
    nextLevel normSq normLap nextNormSq h_dt h_normSq h_lap t x

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] [DecidableEq Idx] in
theorem nablaRm04NormHeatBoundOn_of_multiBochner_residual
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (level levelDt levelLap : Real -> M -> (Fin 5 → Idx) → Real)
    (nextLevel : Real -> M -> (Fin (5 + 1) → Idx) → Real)
    (star : Real -> M -> (Fin 5 → Idx) → Real)
    (normSq normLap nextNormSq v : Real -> M -> Real) (cReact : Real)
    (h_dt : MultiLevelTimeDerivOn (D := D) level levelDt)
    (h_normSq : MultiNormSqDef (M := M) level normSq)
    (h_lap : MultiNormLaplacianSplit (M := M) level levelLap nextLevel
      normLap nextNormSq)
    (hres : ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
      (m : Fin 5 → Idx),
      levelDt (t : Real) x m - levelLap (t : Real) x m = star (t : Real) x m)
    (hnext_nonneg : ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M), 0 ≤ nextNormSq (t : Real) x)
    (hstar_bound : ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (x : M),
      2 * compPairMulti (star (t : Real) x) (level (t : Real) x) ≤
        cReact * Real.sqrt (v (t : Real) x) * normSq (t : Real) x) :
    NablaRm04NormHeatBoundOn (D := D) normSq normLap v cReact := by
  have h_heat :
      NablaRm04NormHeatEquationOn (D := D) normSq normLap nextNormSq
        (multiReactionDown level levelDt levelLap) :=
    nablaRm04NormHeatEquationOn_of_multiBochner (D := D) level levelDt levelLap
      nextLevel normSq normLap nextNormSq h_dt h_normSq h_lap
  refine nablaRm04NormHeatBoundOn_scalar (D := D) normSq normLap nextNormSq
    (multiReactionDown level levelDt levelLap) v cReact h_heat hnext_nonneg ?_
  intro t x
  rw [multiReactionDown_eq_of_residual level levelDt levelLap star (t : Real) x
    (hres t x)]
  exact hstar_bound t x

end BochnerBridge

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Solution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/FrozenSlot.lean ======
section

open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle Filter
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def freezeAllButSlots
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (q : Fin 4)
    (Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
  Function.update Y q Z

omit [FiniteDimensional ℝ E] in
private theorem freezeAllButSlots_apply
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (q : Fin 4)
    (Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (p : M) :
    (fun i : Fin 4 => freezeAllButSlots (I := I) Y q Z i p) =
      Function.update (fun i : Fin 4 => Y i p) q (Z p) := by
  funext i
  by_cases hi : i = q
  · subst hi; simp [freezeAllButSlots]
  · simp [freezeAllButSlots, Function.update_of_ne hi]


noncomputable def freezeAllBut04Field
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (q : Fin 4)
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 := by
  letI := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I)
    (M := M) 1
  let F : (p : M) →
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 p :=
    fun p : M => oneFormAtSlot0S (I := I) (A p) (fun i : Fin 4 => Y i p) q
  refine ⟨F, ?_⟩
  let d := Module.finrank Real E
  let b : Module.Basis (Fin d) Real E := Module.finBasis Real E
  refine (contMDiff_multilinearSection_iff_coord (TangentSpace I)
    (∞ : WithTop ℕ∞) b F).mpr ?_
  intro σ x₀
  have hcoeff :
      ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun y : M =>
          A y (Function.update (fun i : Fin 4 => Y i y) q
            (coordinateFrameAt (I := I) x₀ (σ 0) y)))
        x₀ := by
    let v : Fin 4 → (y : M) → TangentSpace I y :=
      fun i y => Function.update (fun j : Fin 4 => Y j y) q
        (coordinateFrameAt (I := I) x₀ (σ 0) y) i
    have hv : ∀ i : Fin 4,
        ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
          (fun y : M =>
            TotalSpace.mk' E (E := fun x : M => TangentSpace I x) y (v i y)) x₀ := by
      intro i
      by_cases hi : i = q
      · subst hi
        have hframe :
            ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
              (fun y : M =>
                TotalSpace.mk' E (E := fun x : M => TangentSpace I x) y
                  (coordinateFrameAt (I := I) x₀ (σ 0) y)) x₀ :=
          (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
            (coordinateFrameSet_open (I := I) x₀)
            (coordinateFrameAt_mem (I := I) x₀) (σ 0)
        refine hframe.congr_of_eventuallyEq ?_
        filter_upwards with y
        simp [v, Function.update_self]
      · have hYi := (Y i).contMDiff x₀
        refine hYi.congr_of_eventuallyEq ?_
        filter_upwards with y
        simp [v, Function.update_of_ne hi]
    change ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun y : M => Tensor0SSpace.toModel (A y) (fun i : Fin 4 => v i y)) x₀
    exact TensorMultilinear.contMDiffAt_section_apply
      (𝕜 := Real) (I := I) (M := M) (n := 4)
      (T := fun y : M => A y) (A.contMDiff x₀) v hv
  refine hcoeff.congr_of_eventuallyEq ?_
  let e := coordinateTrivializationAt (𝕜 := Real) (I := I) x₀
  have hx₀ : x₀ ∈ coordinateFrameSet (𝕜 := Real) (I := I) x₀ :=
    coordinateFrameAt_mem (𝕜 := Real) (I := I) x₀
  filter_upwards [(coordinateFrameSet_open (𝕜 := Real) (I := I) x₀).mem_nhds hx₀]
    with y hy
  rw [continuousMultilinearMap_basis_repr]
  change ((trivializationAt (Tensor0SModel 1 Real E)
      (Bundle.continuousMultilinearMap Real 1 E
        (TangentSpace I : M → Type _)) x₀
      ⟨y, F y⟩).2)
      (fun a : Fin 1 => b (σ a)) =
    A y (Function.update (fun i : Fin 4 => Y i y) q
      (coordinateFrameAt (I := I) x₀ (σ 0) y))
  change (Tensor0SSpace.toModel (F y)).compContinuousLinearMap
      (fun _ : Fin 1 =>
        (tangentSpaceModelContinuousLinearEquiv (I := I) y).toContinuousLinearMap.comp
          ((trivializationAt E (TangentSpace I : M → Type _) x₀).symmL Real y))
      (fun a : Fin 1 => b (σ a)) =
    A y (Function.update (fun i : Fin 4 => Y i y) q
      (coordinateFrameAt (I := I) x₀ (σ 0) y))
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [Tensor0SSpace.toModel_apply_model_vector]
  simp only [ContinuousLinearMap.comp_apply]
  have hy_e : y ∈ e.baseSet := by
    simpa [e, coordinateFrameSet] using hy
  have hslot :
      (fun a : Fin 1 =>
        (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
          ((tangentSpaceModelContinuousLinearEquiv (I := I) y).toContinuousLinearMap
            ((trivializationAt E (TangentSpace I : M → Type _) x₀).symmL Real y
              (b (σ a))))) =
        (fun _ : Fin 1 => coordinateFrameAt (I := I) x₀ (σ 0) y) := by
    funext a
    fin_cases a
    · change
        (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
          ((tangentSpaceModelContinuousLinearEquiv (I := I) y).toContinuousLinearMap
            ((trivializationAt E (TangentSpace I : M → Type _) x₀).symmL Real y
              (b (σ 0)))) =
          coordinateFrameAt (I := I) x₀ (σ 0) y
      rw [ContinuousLinearEquiv.coe_apply,
        (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm_apply_apply]
      change e.symmL Real y (b (σ 0)) = e.localFrame b (σ 0) y
      rw [Bundle.Trivialization.localFrame_apply_of_mem_baseSet
        (e := e) (b := b) (i := σ 0) hy_e]
      unfold Bundle.Trivialization.basisAt
      rw [Module.Basis.map_apply]
      exact (congrFun (e.symm_continuousLinearEquivAt_eq hy_e) (b (σ 0))).symm
  rw [hslot]
  change F y (fun _ : Fin 1 => coordinateFrameAt (I := I) x₀ (σ 0) y) = _
  simp only [F, oneFormAtSlot0S_apply]

@[simp] theorem freezeAllBut04Field_apply
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (q : Fin 4)
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x : M) :
    freezeAllBut04Field (I := I) (M := M) A q Y x =
      oneFormAtSlot0S (I := I) (A x) (fun i : Fin 4 => Y i x) q := by
  unfold freezeAllBut04Field
  rfl

theorem freezeAllBut04Field_apply_vec
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (q : Fin 4)
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x : M) (W : TangentSpace I x) :
    freezeAllBut04Field (I := I) (M := M) A q Y x (fun _ : Fin 1 => W) =
      A x (Function.update (fun i : Fin 4 => Y i x) q W) := by
  rw [freezeAllBut04Field_apply]
  exact oneFormAtSlot0S_apply (I := I) (A x) (fun i : Fin 4 => Y i x) q W

private theorem allBut04FreezeNabla
    [T2Space M] [IsManifold I 1 M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (q : Fin 4)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    {x : M}
    (hYzero : ∀ i : Fin 4, i ≠ q → ((cov (fun p : M => Y i p) x) (X x)) = 0)
    (U : TangentSpace I x) :
    let B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 1 :=
      freezeAllBut04Field (I := I) (M := M) A q Y
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        1 cov B x (vec2 (I := I) (X x) U) =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov A x (Fin.cons (X x)
          (Function.update (fun i : Fin 4 => Y i x) q U)) := by
  classical
  let B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 :=
    freezeAllBut04Field (I := I) (M := M) A q Y
  obtain ⟨Usec, hUsec, hUcov⟩ :=
    TensorLieDeriv.exists_cov_zero_at_apply (I := I) cov x U
  let V4 : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    freezeAllButSlots (I := I) Y q Usec
  let V1 : Fin 1 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)
    | _ => Usec
  have hBtot :=
    totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 1 cov X B x (fun _ : Fin 1 => U)
  have hAtot :=
    totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 4 cov X A x
      (Function.update (fun i : Fin 4 => Y i x) q U)
  have hBeval :=
    nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V1 B x
  have hAeval :=
    nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V4 A x
  have hderiv :
      mvfderiv (I := I)
          (fun p : M => B p (fun a : Fin 1 => V1 a p)) x (X x) =
        mvfderiv (I := I)
          (fun p : M => A p (fun a : Fin 4 => V4 a p)) x (X x) := by
    have hfun :
        (fun p : M => B p (fun a : Fin 1 => V1 a p)) =
          fun p : M => A p (fun a : Fin 4 => V4 a p) := by
      funext p
      have hV1p :
          (fun a : Fin 1 => V1 a p) = (fun _ : Fin 1 => Usec p) := by
        funext a
        fin_cases a
        rfl
      have hV4p :
          (fun a : Fin 4 => V4 a p) =
            Function.update (fun i : Fin 4 => Y i p) q (Usec p) :=
        freezeAllButSlots_apply (I := I) Y q Usec p
      rw [hV1p, hV4p]
      rw [show
          B p (fun _ : Fin 1 => Usec p) =
            A p (Function.update (fun i : Fin 4 => Y i p) q (Usec p)) from
        freezeAllBut04Field_apply_vec (I := I) (M := M) A q Y p (Usec p)]
    rw [hfun]
  have hBcorr :
      (∑ a : Fin 1,
        B x
          (Function.update (fun b : Fin 1 => V1 b x) a
            ((cov (fun p : M => V1 a p) x) (X x)))) =
        A x
          (Function.update (fun i : Fin 4 => Y i x) q
            ((cov (fun p : M => Usec p) x) (X x))) := by
    rw [Fin.sum_univ_one]
    rw [show
        Function.update (fun b : Fin 1 => V1 b x) 0
            ((cov (fun p : M => V1 0 p) x) (X x)) =
          (fun _ : Fin 1 => (cov (fun p : M => Usec p) x) (X x)) by
      funext a
      fin_cases a
      simp [V1]]
    rw [show
        B x (fun _ : Fin 1 => (cov (fun p : M => Usec p) x) (X x)) =
          A x (Function.update (fun i : Fin 4 => Y i x) q
            ((cov (fun p : M => Usec p) x) (X x))) from
      freezeAllBut04Field_apply_vec (I := I) (M := M) A q Y x
        ((cov (fun p : M => Usec p) x) (X x))]
  have hAcorr :
      (∑ a : Fin 4,
        A x
          (Function.update (fun b : Fin 4 => V4 b x) a
            ((cov (fun p : M => V4 a p) x) (X x)))) =
        A x
          (Function.update (fun i : Fin 4 => Y i x) q
            ((cov (fun p : M => Usec p) x) (X x))) := by
    have hV4x :
        (fun a : Fin 4 => V4 a x) =
          Function.update (fun i : Fin 4 => Y i x) q (Usec x) :=
      freezeAllButSlots_apply (I := I) Y q Usec x
    rw [Finset.sum_eq_single q]
    · have hVq : (fun p : M => V4 q p) = (fun p : M => Usec p) := by
        funext p
        simp [V4, freezeAllButSlots]
      rw [hVq, hV4x]
      congr 1
      funext i
      by_cases hi : i = q
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    · intro a _ ha
      have hVa : (fun p : M => V4 a p) = (fun p : M => Y a p) := by
        funext p
        simp [V4, freezeAllButSlots, Function.update_of_ne ha]
      rw [hVa, hYzero a ha]
      exact metricTrace_tensor0S_update_zero (I := I) (A x) _ a
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  calc
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        1 cov B x (vec2 (I := I) (X x) U)
        =
      nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        1 cov X B x (fun _ : Fin 1 => U) := by
        have h := hBtot
        rw [show Fin.cons (X x) (fun _ : Fin 1 => U) = vec2 (I := I) (X x) U by
          funext a
          fin_cases a <;> rfl] at h
        exact h
    _ =
      nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov X A x (Function.update (fun i : Fin 4 => Y i x) q U) := by
        have hV1x :
            (fun a : Fin 1 => V1 a x) = (fun _ : Fin 1 => U) := by
          funext a
          fin_cases a
          simp [V1, hUsec]
        have hV4x :
            (fun a : Fin 4 => V4 a x) =
              Function.update (fun i : Fin 4 => Y i x) q U := by
          rw [freezeAllButSlots_apply (I := I) Y q Usec x, hUsec]
        rw [← hV1x, ← hV4x]
        rw [hBeval, hAeval, hderiv, hBcorr, hAcorr]
    _ =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        4 cov A x (Fin.cons (X x)
          (Function.update (fun i : Fin 4 => Y i x) q U)) := hAtot.symm

end DifferentialGeometry.PDE.RicciFlow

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

def rmFrozenSlotField
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (q : Fin 4)
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 :=
  freezeAllBut04Field (I := I) (M := M) (S.base.rm04 t) q Y

omit [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
@[simp] theorem rmFrozenSlotField_apply
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (q : Fin 4)
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x : M) :
    rmFrozenSlotField (I := I) S t q Y x =
      oneFormAtSlot0S (I := I) (S.base.rm04 t x) (fun i : Fin 4 => Y i x) q :=
  freezeAllBut04Field_apply (I := I) (M := M) (S.base.rm04 t) q Y x

omit [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem rmFrozenSlotField_apply_vec
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (q : Fin 4)
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x : M) (W : TangentSpace I x) :
    rmFrozenSlotField (I := I) S t q Y x (fun _ : Fin 1 => W) =
      S.base.rm04 t x (Function.update (fun i : Fin 4 => Y i x) q W) :=
  freezeAllBut04Field_apply_vec (I := I) (M := M) (S.base.rm04 t) q Y x W

omit [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] [T2Space M] in
private theorem rmFrozen_connSmoothInf
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (S.family.connection t) (∞ : WithTop ℕ∞) := by
  simpa [SolutionFamily.connection, metricCov] using
    metricCov_smooth (I := I) (M := M) (S.base.metric t)

def nablaRmFrozenSlotField
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (q : Fin 4)
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
  totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    1 (S.family.connection t) (rmFrozenSlotField (I := I) S t q Y)
    (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      1 (S.family.connection t) (rmFrozen_connSmoothInf (I := I) S t)
      (rmFrozenSlotField (I := I) S t q Y))

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaRmFrozenSlotField_realizes
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (q : Fin 4)
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      1 (S.family.connection t) (rmFrozenSlotField (I := I) S t q Y)
      (nablaRmFrozenSlotField (I := I) S t q Y) :=
  totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    1 (S.family.connection t) (rmFrozenSlotField (I := I) S t q Y)
    (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      1 (S.family.connection t) (rmFrozen_connSmoothInf (I := I) S t)
      (rmFrozenSlotField (I := I) S t q Y))

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem nablaRmFrozenSlot_eval
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (q : Fin 4)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x₀ : M)
    (hYzero : ∀ i : Fin 4, i ≠ q →
      ((S.family.connection (t : Real) (fun p : M => Y i p) x₀) (X x₀)) = 0)
    (U : TangentSpace I x₀) :
    nablaRmFrozenSlotField (I := I) S (t : Real) q Y x₀
        (vec2 (I := I) (X x₀) U) =
      nablaRm04Field (I := I) S (t : Real) x₀
        (Fin.cons (X x₀)
          (Function.update (fun i : Fin 4 => Y i x₀) q U)) := by
  have hBval :
      nablaRmFrozenSlotField (I := I) S (t : Real) q Y x₀
          (vec2 (I := I) (X x₀) U) =
        totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          1 (S.family.connection (t : Real))
          (rmFrozenSlotField (I := I) S (t : Real) q Y) x₀
          (vec2 (I := I) (X x₀) U) := by
    rfl
  have hAval :
      nablaRm04Field (I := I) S (t : Real) x₀
          (Fin.cons (X x₀)
            (Function.update (fun i : Fin 4 => Y i x₀) q U)) =
        totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          4 (S.family.connection (t : Real)) (S.base.rm04 (t : Real)) x₀
          (Fin.cons (X x₀)
            (Function.update (fun i : Fin 4 => Y i x₀) q U)) := by
    rfl
  rw [hBval, hAval]
  exact allBut04FreezeNabla (I := I) (M := M)
    (S.family.connection (t : Real)) (S.base.rm04 (t : Real)) q X Y hYzero U

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/FrozenSlot.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Commutator/Bound.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.PDE.RicciFlow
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

private local instance tensor0SModelNormedSpace_local {s : ℕ} :
    NormedSpace Real (Tensor0SModel s Real E) :=
  Tensor0SBundle.tensor0SModelNormedSpace s

private local instance tensor0SModelNormedAddCommGroup_local {s : ℕ} :
    NormedAddCommGroup (Tensor0SModel s Real E) := inferInstance

def nabla3SlotFields
    (frame : CoordinateIdx (𝕜 := Real) E → (x : M) → TangentSpace I x)
    (d₁ d₂ : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    Fin 6 → (x : M) → TangentSpace I x :=
  Fin.cons (frame d₁) (Fin.cons (frame d₂) (fun q : Fin 4 => frame (m q)))

omit [I.Boundaryless] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem nabla3SlotFields_swap
    (frame : CoordinateIdx (𝕜 := Real) E → (x : M) → TangentSpace I x)
    (d₁ d₂ : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    nabla3SlotFields (I := I) frame d₂ d₁ m =
      fun q : Fin 6 => nabla3SlotFields (I := I) frame d₁ d₂ m (Equiv.swap (0 : Fin 6) 1 q) := by
  funext q
  refine Fin.cases ?_ (fun q => ?_) q
  · change nabla3SlotFields (I := I) frame d₂ d₁ m 0 =
      nabla3SlotFields (I := I) frame d₁ d₂ m (Equiv.swap (0 : Fin 6) 1 0)
    rw [Equiv.swap_apply_left]; rfl
  · refine Fin.cases ?_ (fun q => ?_) q
    · change nabla3SlotFields (I := I) frame d₂ d₁ m 1 =
        nabla3SlotFields (I := I) frame d₁ d₂ m (Equiv.swap (0 : Fin 6) 1 1)
      rw [Equiv.swap_apply_right]; rfl
    · have hne0 : Fin.succ (Fin.succ q) ≠ (0 : Fin 6) := Fin.succ_ne_zero _
      have hne1 : Fin.succ (Fin.succ q) ≠ (1 : Fin 6) := by
        rw [show (1 : Fin 6) = Fin.succ 0 from rfl]
        exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
      change nabla3SlotFields (I := I) frame d₂ d₁ m (Fin.succ (Fin.succ q)) =
        nabla3SlotFields (I := I) frame d₁ d₂ m (Equiv.swap (0 : Fin 6) 1 (Fin.succ (Fin.succ q)))
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]; rfl

omit [I.Boundaryless] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem nabla3FrameTuple_eq_cons_slotFields
    (frame : CoordinateIdx (𝕜 := Real) E → (x : M) → TangentSpace I x) (x : M)
    (a d₁ d₂ : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    nabla3FrameTuple (I := I) frame x a d₁ d₂ m =
      Fin.cons (frame a x)
        (fun q : Fin 6 => nabla3SlotFields (I := I) frame d₁ d₂ m q x) := by
  funext q
  refine Fin.cases ?_ (fun q => ?_) q
  · rfl
  · simp only [nabla3FrameTuple, nabla3InnerSlots, metricTraceInput, nabla3SlotFields,
      Fin.cons_succ]
    refine Fin.cases ?_ (fun q => ?_) q
    · rfl
    · refine Fin.cases ?_ (fun q => ?_) q
      · rfl
      · rfl

omit [I.Boundaryless] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem nabla3InnerSlots_eq_tail_slotFields
    (frame : CoordinateIdx (𝕜 := Real) E → (x : M) → TangentSpace I x) (x : M)
    (d₁ d₂ : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    nabla3InnerSlots (I := I) frame x d₂ m =
      fun q : Fin 5 =>
        (Fin.tail (fun r : Fin 6 => nabla3SlotFields (I := I) frame d₁ d₂ m r x)) q := by
  funext q
  simp only [nabla3InnerSlots, nabla3SlotFields, Fin.tail]
  refine Fin.cases ?_ (fun q => ?_) q
  · rfl
  · rfl

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nabla3Rm04Field_eval_expand
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x₀ : M)
    (a d₁ d₂ : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    nabla3Rm04Field (I := I) S t x₀
        (nabla3FrameTuple (I := I) (coordinateFrameAt (I := I) x₀) x₀ a d₁ d₂ m) =
      mvfderiv (I := I)
          (fun p : M =>
            nabla2Rm04Field (I := I) S t p
              (fun q : Fin 6 => nabla3SlotFields (I := I) (coordinateFrameAt (I := I) x₀) d₁ d₂ m q
                p))
          x₀ (coordinateFrameAt (I := I) x₀ a x₀) -
        ∑ q : Fin 6,
          nabla2Rm04Field (I := I) S t x₀
            (Function.update
              (fun r : Fin 6 => nabla3SlotFields (I := I) (coordinateFrameAt (I := I) x₀) d₁ d₂ m r
                x₀) q
              ((S.family.connection t
                  (nabla3SlotFields (I := I) (coordinateFrameAt (I := I) x₀) d₁ d₂ m q) x₀)
                (coordinateFrameAt (I := I) x₀ a x₀))) := by
  classical
  set frame := coordinateFrameAt (I := I) x₀ with hframe_def
  set V : Fin 6 → (x : M) → TangentSpace I x :=
    nabla3SlotFields (I := I) frame d₁ d₂ m with hV_def
  obtain ⟨X, hX⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x₀ (frame a x₀)
  have hV_at : ∀ q : Fin 6,
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, V q y⟩ : TotalSpace E (TangentSpace I : M → Type _))) x₀ := by
    intro q
    have hbase : ∀ i : CoordinateIdx (𝕜 := Real) E,
        ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
          (fun y : M => (⟨y, frame i y⟩ : TotalSpace E (TangentSpace I : M → Type _))) x₀ :=
      fun i =>
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀).contMDiffAt
          (coordinateFrameSet_open (I := I) x₀) (coordinateFrameAt_mem (I := I) x₀) i
    refine Fin.cases ?_ (fun q => ?_) q
    · simpa [hV_def, nabla3SlotFields] using hbase d₁
    · refine Fin.cases ?_ (fun q => ?_) q
      · simpa [hV_def, nabla3SlotFields] using hbase d₂
      · simpa [hV_def, nabla3SlotFields] using hbase (m q)
  have heval :=
    (nabla3Rm04Field_realizes (I := I) S t).eval_C1_slots X V x₀ hV_at
  rw [nabla3FrameTuple_eq_cons_slotFields (I := I) frame x₀ a d₁ d₂ m]
  rw [hX] at heval
  exact heval

omit [I.Boundaryless] [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem nabla3SlotFields_eq_metricTraceInput
    (frame : CoordinateIdx (𝕜 := Real) E → (x : M) → TangentSpace I x) (x : M)
    (b c : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    (fun q : Fin 6 => nabla3SlotFields (I := I) frame b c m q x) =
      metricTraceInput (I := I) (frame b x) (frame c x)
        (frameTuple (I := I) frame x m) := by
  funext q
  simp only [nabla3SlotFields, metricTraceInput]
  refine Fin.cases ?_ (fun q => ?_) q
  · rfl
  · refine Fin.cases ?_ (fun q => ?_) q
    · rfl
    · rfl

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nabla2Rm04Field_antisym_eq_curvatureAction_field
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (b c : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    (fun p : M =>
        nabla2Rm04Field (I := I) S (t : Real) p
            (fun q : Fin 6 =>
              nabla3SlotFields (I := I) (coordinateFrameAt (I := I) x₀) b c m q p) -
          nabla2Rm04Field (I := I) S (t : Real) p
            (fun q : Fin 6 =>
              nabla3SlotFields (I := I) (coordinateFrameAt (I := I) x₀) c b m q p)) =
      fun p : M =>
        curvatureAction0SAt (I := I) (S.base.rm13 (t : Real))
          (S.base.rm04 (t : Real) p)
          (coordinateFrameAt (I := I) x₀ b p) (coordinateFrameAt (I := I) x₀ c p)
          (frameTuple (I := I) (coordinateFrameAt (I := I) x₀) p m) := by
  funext p
  set frame := coordinateFrameAt (I := I) x₀ with hframe_def
  have hR := rm04_ricciIdentityAt (I := I) S t p
    (frame b p) (frame c p) (frameTuple (I := I) frame p m)
  rw [nabla3SlotFields_eq_metricTraceInput (I := I) frame p b c m,
    nabla3SlotFields_eq_metricTraceInput (I := I) frame p c b m]
  exact hR

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [IsManifold I 1 M]
    [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem fin6_eq_metricTraceInput {x : M} (W : Fin 6 → TangentSpace I x) :
    W =
      metricTraceInput (I := I) (W 0) (W 1)
        (fun q : Fin 4 => W (Fin.succ (Fin.succ q))) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [IsManifold I 1 M]
    [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem fin6_comp_swap_eq_metricTraceInput {x : M} (W : Fin 6 → TangentSpace I x) :
    W ∘ Equiv.swap (0 : Fin 6) 1 =
      metricTraceInput (I := I) (W 1) (W 0)
        (fun q : Fin 4 => W (Fin.succ (Fin.succ q))) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · change W (Equiv.swap (0 : Fin 6) 1 0) = _
    rw [Equiv.swap_apply_left]; rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · change W (Equiv.swap (0 : Fin 6) 1 1) = _
      rw [Equiv.swap_apply_right]; rfl
    · have hne0 : Fin.succ (Fin.succ j) ≠ (0 : Fin 6) := Fin.succ_ne_zero _
      have hne1 : Fin.succ (Fin.succ j) ≠ (1 : Fin 6) := by
        rw [show (1 : Fin 6) = Fin.succ 0 from rfl]
        exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
      change W (Equiv.swap (0 : Fin 6) 1 (Fin.succ (Fin.succ j))) = _
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]; rfl

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nabla2Rm04Field_slot01_antisym
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M) (W : Fin 6 → TangentSpace I x₀) :
    nabla2Rm04Field (I := I) S (t : Real) x₀ W -
        nabla2Rm04Field (I := I) S (t : Real) x₀ (W ∘ Equiv.swap (0 : Fin 6) 1) =
      curvatureAction0SAt (I := I) (S.base.rm13 (t : Real)) (S.base.rm04 (t : Real) x₀)
        (W 0) (W 1) (fun q : Fin 4 => W (Fin.succ (Fin.succ q))) := by
  have hR := rm04_ricciIdentityAt (I := I) S t x₀
    (W 0) (W 1) (fun q : Fin 4 => W (Fin.succ (Fin.succ q)))
  rw [← fin6_eq_metricTraceInput (I := I) W,
    ← fin6_comp_swap_eq_metricTraceInput (I := I) W] at hR
  exact hR

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nabla2Rm04Field_slotFields_mdifferentiableAt
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x₀ : M)
    (d₁ d₂ : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun p : M =>
        nabla2Rm04Field (I := I) S t p
          (fun q : Fin 6 => nabla3SlotFields (I := I) (coordinateFrameAt (I := I) x₀) d₁ d₂ m q p))
      x₀ := by
  classical
  set frame := coordinateFrameAt (I := I) x₀ with hframe_def
  set V : Fin 6 → (x : M) → TangentSpace I x :=
    nabla3SlotFields (I := I) frame d₁ d₂ m with hV_def
  have hV_at : ∀ q : Fin 6,
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M =>
          (⟨y, V q y⟩ : TotalSpace E (TangentSpace I : M → Type _))) x₀ := by
    intro q
    have hbase : ∀ i : CoordinateIdx (𝕜 := Real) E,
        ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
          (fun y : M =>
            (⟨y, frame i y⟩ : TotalSpace E (TangentSpace I : M → Type _))) x₀ :=
      fun i =>
        (coordinateFrameAt_isLocalFrame_one (I := I) x₀).contMDiffAt
          (coordinateFrameSet_open (I := I) x₀) (coordinateFrameAt_mem (I := I) x₀) i
    refine Fin.cases ?_ (fun q => ?_) q
    · simpa [hV_def, nabla3SlotFields] using hbase d₁
    · refine Fin.cases ?_ (fun q => ?_) q
      · simpa [hV_def, nabla3SlotFields] using hbase d₂
      · simpa [hV_def, nabla3SlotFields] using hbase (m q)
  exact tensor0SField_eval_C1_slots_mdiffAt
    (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (nabla2Rm04Field (I := I) S t) V x₀ hV_at

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [IsManifold I 2 M]
    [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem correction_sum_swap_reindex {x₀ : M}
    (α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 6 x₀)
    (S : Fin 6 → TangentSpace I x₀) (D : Fin 6 → TangentSpace I x₀) :
    (∑ q : Fin 6,
        α (Function.update (fun r : Fin 6 => S (Equiv.swap (0 : Fin 6) 1 r)) q
          (D (Equiv.swap (0 : Fin 6) 1 q)))) =
      ∑ q : Fin 6,
        α (Function.update S q (D q) ∘ Equiv.swap (0 : Fin 6) 1) := by
  classical
  set σ : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 1 with hσ
  rw [← Equiv.sum_comp σ
        (fun q : Fin 6 =>
          α (Function.update (fun r : Fin 6 => S (σ r)) q (D (σ q))))]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hσσ : σ (σ q) = q := by rw [hσ]; exact Equiv.swap_apply_self _ _ q
  rw [hσσ]
  congr 1
  have hinj : Function.Injective σ := σ.injective
  have hupd :
      Function.update S (σ (σ q)) (D q) ∘ σ =
        Function.update (S ∘ σ) (σ q) (D q) :=
    Function.update_comp_eq_of_injective S hinj (σ q) (D q)
  rw [hσσ] at hupd
  exact hupd.symm

def nabla3CorrectedSlots
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x₀ : M)
    (a b c : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E)
    (q : Fin 6) : Fin 6 → TangentSpace I x₀ :=
  Function.update
    (fun r : Fin 6 => nabla3SlotFields (I := I) (coordinateFrameAt (I := I) x₀) b c m r x₀) q
    ((S.family.connection t
        (nabla3SlotFields (I := I) (coordinateFrameAt (I := I) x₀) b c m q) x₀)
      (coordinateFrameAt (I := I) x₀ a x₀))

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaLapComm_T1_eq_covDeriv_curvatureAction
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (a b c : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    nabla3Rm04Field (I := I) S (t : Real) x₀
        (nabla3FrameTuple (I := I) (coordinateFrameAt (I := I) x₀) x₀ a b c m) -
      nabla3Rm04Field (I := I) S (t : Real) x₀
        (nabla3FrameTuple (I := I) (coordinateFrameAt (I := I) x₀) x₀ a c b m) =
      mvfderiv (I := I)
          (fun p : M =>
            curvatureAction0SAt (I := I) (S.base.rm13 (t : Real))
              (S.base.rm04 (t : Real) p)
              (coordinateFrameAt (I := I) x₀ b p) (coordinateFrameAt (I := I) x₀ c p)
              (frameTuple (I := I) (coordinateFrameAt (I := I) x₀) p m))
          x₀ (coordinateFrameAt (I := I) x₀ a x₀) -
        ∑ q : Fin 6,
          curvatureAction0SAt (I := I) (S.base.rm13 (t : Real)) (S.base.rm04 (t : Real) x₀)
            (nabla3CorrectedSlots (I := I) S (t : Real) x₀ a b c m q 0)
            (nabla3CorrectedSlots (I := I) S (t : Real) x₀ a b c m q 1)
            (fun r : Fin 4 =>
              nabla3CorrectedSlots (I := I) S (t : Real) x₀ a b c m q (Fin.succ (Fin.succ r))) := by
  classical
  set frame := coordinateFrameAt (I := I) x₀ with hframe_def
  set Sbc : Fin 6 → TangentSpace I x₀ :=
    fun r : Fin 6 => nabla3SlotFields (I := I) frame b c m r x₀ with hSbc_def
  rw [nabla3Rm04Field_eval_expand (I := I) S (t : Real) x₀ a b c m,
    nabla3Rm04Field_eval_expand (I := I) S (t : Real) x₀ a c b m]
  rw [show
    ∀ Ebc Ecb Cbc Ccb : Real, (Ebc - Cbc) - (Ecb - Ccb) = (Ebc - Ecb) - (Cbc - Ccb)
    from fun _ _ _ _ => by ring]
  congr 1
  · rw [← mvfderiv_sub_at (I := I) (frame a x₀)
      (nabla2Rm04Field_slotFields_mdifferentiableAt (I := I) S (t : Real) x₀ b c m)
      (nabla2Rm04Field_slotFields_mdifferentiableAt (I := I) S (t : Real) x₀ c b m)]
    rw [nabla2Rm04Field_antisym_eq_curvatureAction_field (I := I) S t x₀ b c m]
  · have hStep1 :
        (∑ q : Fin 6,
            nabla2Rm04Field (I := I) S (t : Real) x₀
              (Function.update
                (fun r : Fin 6 => nabla3SlotFields (I := I) frame c b m r x₀) q
                ((S.family.connection (t : Real)
                    (nabla3SlotFields (I := I) frame c b m q) x₀) (frame a x₀)))) =
          ∑ q : Fin 6,
            nabla2Rm04Field (I := I) S (t : Real) x₀
              (Function.update (fun r : Fin 6 => Sbc (Equiv.swap (0 : Fin 6) 1 r)) q
                ((S.family.connection (t : Real)
                    (nabla3SlotFields (I := I) frame b c m (Equiv.swap (0 : Fin 6) 1 q)) x₀)
                  (frame a x₀))) := by
      simp only [nabla3SlotFields_swap (I := I) frame b c m, hSbc_def]
    rw [hStep1, correction_sum_swap_reindex (I := I)
      (nabla2Rm04Field (I := I) S (t : Real) x₀) Sbc
      (fun q : Fin 6 =>
        (S.family.connection (t : Real)
          (nabla3SlotFields (I := I) frame b c m q) x₀) (frame a x₀))]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hW := nabla2Rm04Field_slot01_antisym (I := I) S t x₀
      (nabla3CorrectedSlots (I := I) S (t : Real) x₀ a b c m q)
    simp only [nabla3CorrectedSlots, hframe_def, hSbc_def] at hW ⊢
    exact hW

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaLapCommReactionTerm_eq_covDeriv_curvatureAction_add_curvatureAction
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (a b c : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    nablaLapCommReactionTerm (I := I) S (t : Real) x₀ a b c m =
      (mvfderiv (I := I)
            (fun p : M =>
              curvatureAction0SAt (I := I) (S.base.rm13 (t : Real))
                (S.base.rm04 (t : Real) p)
                (coordinateFrameAt (I := I) x₀ b p) (coordinateFrameAt (I := I) x₀ c p)
                (frameTuple (I := I) (coordinateFrameAt (I := I) x₀) p m))
            x₀ (coordinateFrameAt (I := I) x₀ a x₀) -
          ∑ q : Fin 6,
            curvatureAction0SAt (I := I) (S.base.rm13 (t : Real)) (S.base.rm04 (t : Real) x₀)
              (nabla3CorrectedSlots (I := I) S (t : Real) x₀ a b c m q 0)
              (nabla3CorrectedSlots (I := I) S (t : Real) x₀ a b c m q 1)
              (fun r : Fin 4 =>
                nabla3CorrectedSlots (I := I) S (t : Real) x₀ a b c m q (Fin.succ (Fin.succ r)))) +
        curvatureAction0SAt (I := I) (S.base.rm13 (t : Real))
          (nablaRm04Field (I := I) S (t : Real) x₀)
          (coordinateFrameAt (I := I) x₀ a x₀) (coordinateFrameAt (I := I) x₀ c x₀)
          (nabla3InnerSlots (I := I) (coordinateFrameAt (I := I) x₀) x₀ b m) := by
  rw [nablaLapCommReactionTerm]
  rw [nablaLapComm_T1_eq_covDeriv_curvatureAction (I := I) S t x₀ a b c m]

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Commutator/Bound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Commutator/FirstTermBound.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature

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

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaLapComm_T1_eq_covDerivK
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (a b c : CoordinateIdx (𝕜 := Real) E) (m : Fin 4 → CoordinateIdx (𝕜 := Real) E) :
    nabla3Rm04Field (I := I) S (t : Real) x₀
        (nabla3FrameTuple (I := I) (coordinateFrameAt (I := I) x₀) x₀ a b c m) -
      nabla3Rm04Field (I := I) S (t : Real) x₀
        (nabla3FrameTuple (I := I) (coordinateFrameAt (I := I) x₀) x₀ a c b m) =
      mvfderiv (I := I)
          (fun p : M =>
            curvatureAction0SAt (I := I) (S.base.rm13 (t : Real))
              (S.base.rm04 (t : Real) p)
              (coordinateFrameAt (I := I) x₀ b p) (coordinateFrameAt (I := I) x₀ c p)
              (frameTuple (I := I) (coordinateFrameAt (I := I) x₀) p m))
          x₀ (coordinateFrameAt (I := I) x₀ a x₀) -
        ∑ q : Fin 6,
          curvatureAction0SAt (I := I) (S.base.rm13 (t : Real)) (S.base.rm04 (t : Real) x₀)
            (nabla3CorrectedSlots (I := I) S (t : Real) x₀ a b c m q 0)
            (nabla3CorrectedSlots (I := I) S (t : Real) x₀ a b c m q 1)
            (fun r : Fin 4 =>
              nabla3CorrectedSlots (I := I) S (t : Real) x₀ a b c m q (Fin.succ (Fin.succ r))) :=
  nablaLapComm_T1_eq_covDeriv_curvatureAction (I := I) S t x₀ a b c m

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Commutator/FirstTermBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Evolution/ReactionBound.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.PDE.RicciFlow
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

omit [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem solution_isMetricCompatible
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
      (S.family.connection t) (S.base.metric t) := by
  simpa [SolutionFamily.connection, metricCov] using
    leviCivitaConnectionOfMetric_isMetricCompatible (I := I) (S.base.metric t)

open DifferentialGeometry.Integral.DivergenceTheorem
  DifferentialGeometry.Integral.Measure in
omit [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem rmFrozenSlot_chartBasis_contMDiffOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (q : Fin 4)
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (α : M) (j : Fin (Module.finrank Real E)) :
    ContMDiffOn I 𝓘(Real) ∞
      (fun b : M =>
        rmFrozenSlotField (I := I) S t q Y b
          (fun _ : Fin 1 => chartBasisVecFiber (I := I) α j b))
      (chartAt H α).source := by
  have hval : ∀ b : M,
      rmFrozenSlotField (I := I) S t q Y b
          (fun _ : Fin 1 => chartBasisVecFiber (I := I) α j b) =
        (freezeAllBut04Field (I := I) (M := M) (S.base.rm04 t) q Y) b
          (fun _ : Fin 1 => chartBasisVecFiber (I := I) α j b) := by
    intro b; rfl
  simp only [hval]
  intro x₀ hx₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hv_at :
      ContMDiffAt I (I.prod 𝓘(Real, E)) ∞
        (fun b : M =>
          TotalSpace.mk' E (E := fun y : M => TangentSpace I y) b
            (chartBasisVecFiber (I := I) α j b)) x₀ :=
    (chartBasisVec_contMDiffOn (I := I) α j).contMDiffAt
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds
        (by
          rw [trivializationAt_baseSet_eq_chartAt_source (I := I) (M := M)]
          exact hx₀))
  have h_eval := TensorMultilinear.contMDiffAt_section_apply
    (𝕜 := Real) (I := I) (M := M) (n := 1) (x₀ := x₀)
    (T := fun b : M => (freezeAllBut04Field (I := I) (M := M) (S.base.rm04 t) q Y) b)
    ((freezeAllBut04Field (I := I) (M := M) (S.base.rm04 t) q Y).contMDiff x₀)
    (v := fun _ : Fin 1 => fun b : M => chartBasisVecFiber (I := I) α j b)
    (fun _ => hv_at)
  change ContMDiffAt I 𝓘(Real, Real) ∞
    (fun b : M =>
      ((freezeAllBut04Field (I := I) (M := M) (S.base.rm04 t) q Y) b).toModel
        (fun _ : Fin 1 => chartBasisVecFiber (I := I) α j b)) x₀
  exact h_eval

open DifferentialGeometry.Integral.DivergenceTheorem in
omit [Module.Finite ℝ E] in
omit [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem rmFrozenSlotSharp_mdiffAt
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (q : Fin 4)
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x : M) :
    MDiffAt
      (T% (fun y : M =>
        cotangentSharp (I := I) (S.base.metric t) y
          (rmFrozenSlotField (I := I) S t q Y y))) x :=
  cotangentSharp_gen_mdiffAt (I := I) (S.base.metric t)
    (β := fun y : M => rmFrozenSlotField (I := I) S t q Y y)
    (fun α j => rmFrozenSlot_chartBasis_contMDiffOn (I := I) S t q Y α j) x

open DifferentialGeometry.Integral.DivergenceTheorem in
def rmFrozenSlotSharpSection
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (q : Fin 4)
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
  ContMDiffSection.mk
    (fun y : M =>
      cotangentSharp (I := I) (S.base.metric t) y
        (rmFrozenSlotField (I := I) S t q Y y))
    (cotangentSharp_gen_contMDiff_total (I := I) (S.base.metric t)
      (β := fun y : M => rmFrozenSlotField (I := I) S t q Y y)
      (fun α j => rmFrozenSlot_chartBasis_contMDiffOn (I := I) S t q Y α j))

omit [Module.Finite ℝ E] in
omit [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
@[simp] theorem rmFrozenSlotSharpSection_apply [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (q : Fin 4)
    (Y : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (y : M) :
    rmFrozenSlotSharpSection (I := I) S t q Y y =
      cotangentSharp (I := I) (S.base.metric t) y
        (rmFrozenSlotField (I := I) S t q Y y) :=
  rfl

def rmRaiseSlotSections
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (q : Fin 4)
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
  ![Vb, Vc, Vm q, rmFrozenSlotSharpSection (I := I) S t q Vm]

omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem rmRaise_summand_covDeriv
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M) (q : Fin 4)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (hVb : ((S.family.connection (t : Real) (fun p : M => Vb p) x₀) (X x₀)) = 0)
    (hVc : ((S.family.connection (t : Real) (fun p : M => Vc p) x₀) (X x₀)) = 0)
    (hVm : ∀ i : Fin 4,
      ((S.family.connection (t : Real) (fun p : M => Vm i p) x₀) (X x₀)) = 0) :
    mvfderiv (I := I)
        (fun y : M =>
          S.base.rm04 (t : Real) y
            (vec4 (I := I) (Vb y) (Vc y) (Vm q y)
              (cotangentSharp (I := I) (S.base.metric (t : Real)) y
                (rmFrozenSlotField (I := I) S (t : Real) q Vm y))))
        x₀ (X x₀) =
      nablaRm04Field (I := I) S (t : Real) x₀
          (vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
            (cotangentSharp (I := I) (S.base.metric (t : Real)) x₀
              (rmFrozenSlotField (I := I) S (t : Real) q Vm x₀))) +
        S.base.rm04 (t : Real) x₀
          (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)
            (cotangentSharp (I := I) (S.base.metric (t : Real)) x₀
              (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀)))) := by
  classical
  set cov := S.family.connection (t : Real) with hcov_def
  set W : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    rmRaiseSlotSections (I := I) S (t : Real) q Vb Vc Vm with hW_def
  have hW0 : W 0 = Vb := rfl
  have hW1 : W 1 = Vc := rfl
  have hW2 : W 2 = Vm q := rfl
  have hW3 : W 3 = rmFrozenSlotSharpSection (I := I) S (t : Real) q Vm := rfl
  have heval :=
    (nablaRm04Field_realizes (I := I) S (t : Real)).eval_smooth_slots X W x₀
  have hscalar :
      (fun y : M => S.base.rm04 (t : Real) y (fun a : Fin 4 => W a y)) =
        fun y : M =>
          S.base.rm04 (t : Real) y
            (vec4 (I := I) (Vb y) (Vc y) (Vm q y)
              (cotangentSharp (I := I) (S.base.metric (t : Real)) y
                (rmFrozenSlotField (I := I) S (t : Real) q Vm y))) := by
    funext y
    congr 1
    funext a
    fin_cases a <;>
      simp [hW_def, rmRaiseSlotSections, vec4, rmFrozenSlotSharpSection_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcons :
      (Fin.cons (X x₀) (fun a : Fin 4 => W a x₀) : Fin 5 → TangentSpace I x₀) =
        vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
          (cotangentSharp (I := I) (S.base.metric (t : Real)) x₀
            (rmFrozenSlotField (I := I) S (t : Real) q Vm x₀)) := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · rfl
    · rw [Fin.cons_succ]
      fin_cases j <;>
        simp [hW_def, rmRaiseSlotSections, vec5, rmFrozenSlotSharpSection_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcorr :
      (∑ a : Fin 4,
          S.base.rm04 (t : Real) x₀
            (Function.update (fun b : Fin 4 => W b x₀) a
              ((cov (fun p : M => W a p) x₀) (X x₀)))) =
        S.base.rm04 (t : Real) x₀
          (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)
            (cotangentSharp (I := I) (S.base.metric (t : Real)) x₀
              (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀)))) := by
    rw [Fin.sum_univ_four]
    have hc0 : (cov (fun p : M => W 0 p) x₀) (X x₀) = 0 := by rw [hW0]; exact hVb
    have hc1 : (cov (fun p : M => W 1 p) x₀) (X x₀) = 0 := by rw [hW1]; exact hVc
    have hc2 : (cov (fun p : M => W 2 p) x₀) (X x₀) = 0 := by rw [hW2]; exact hVm q
    have hc3 :
        (cov (fun p : M => W 3 p) x₀) (X x₀) =
          cotangentSharp (I := I) (S.base.metric (t : Real)) x₀
            (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
              (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀)) := by
      have hsharp :=
        cotangentSharp_cov_eq_sharp_curry_of_mdiffAt (I := I)
          cov (S.base.metric (t : Real))
          (solution_isMetricCompatible (I := I) S (t : Real))
          (rmFrozenSlotField (I := I) S (t : Real) q Vm)
          (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm)
          (nablaRmFrozenSlotField_realizes (I := I) S (t : Real) q Vm)
          X x₀
          (rmFrozenSlotSharp_mdiffAt (I := I) S (t : Real) q Vm x₀)
      rw [hW3]
      simpa [rmFrozenSlotSharpSection_apply] using hsharp
    rw [hc0, hc1, hc2, hc3]
    rw [show
        S.base.rm04 (t : Real) x₀
            (Function.update (fun b : Fin 4 => W b x₀) 0 (0 : TangentSpace I x₀)) = 0 from
      (S.base.rm04 (t : Real) x₀).map_update_zero _ 0]
    rw [show
        S.base.rm04 (t : Real) x₀
            (Function.update (fun b : Fin 4 => W b x₀) 1 (0 : TangentSpace I x₀)) = 0 from
      (S.base.rm04 (t : Real) x₀).map_update_zero _ 1]
    rw [show
        S.base.rm04 (t : Real) x₀
            (Function.update (fun b : Fin 4 => W b x₀) 2 (0 : TangentSpace I x₀)) = 0 from
      (S.base.rm04 (t : Real) x₀).map_update_zero _ 2]
    simp only [zero_add, add_zero]
    congr 1
    funext b
    fin_cases b <;>
      simp [hW_def, rmRaiseSlotSections, vec4, Function.update]
  rw [← hscalar]
  rw [hcons] at heval
  rw [hcorr] at heval
  linarith [heval]

def nabla2SlotSections
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    Fin 6 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
  Fin.cons Vb (Fin.cons Vc Vm)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem nabla2SlotSections_apply
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) (y : M) :
    (fun a : Fin 6 => nabla2SlotSections (I := I) Vb Vc Vm a y) =
      metricTraceInput (I := I) (Vb y) (Vc y)
        (fun i : Fin 4 => Vm i y) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · rfl

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nabla3_antisym_eq_covDeriv_curvatureAction_covConst
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (hVb : ((S.family.connection (t : Real) (fun p : M => Vb p) x₀) (X x₀)) = 0)
    (hVc : ((S.family.connection (t : Real) (fun p : M => Vc p) x₀) (X x₀)) = 0)
    (hVm : ∀ i : Fin 4,
      ((S.family.connection (t : Real) (fun p : M => Vm i p) x₀) (X x₀)) = 0) :
    nabla3Rm04Field (I := I) S (t : Real) x₀
        (Fin.cons (X x₀)
          (metricTraceInput (I := I) (Vb x₀) (Vc x₀) (fun i : Fin 4 => Vm i x₀))) -
      nabla3Rm04Field (I := I) S (t : Real) x₀
        (Fin.cons (X x₀)
          (metricTraceInput (I := I) (Vc x₀) (Vb x₀) (fun i : Fin 4 => Vm i x₀))) =
      mvfderiv (I := I)
        (fun y : M =>
          curvatureAction0SAt (I := I) (S.base.rm13 (t : Real))
            (S.base.rm04 (t : Real) y) (Vb y) (Vc y) (fun i : Fin 4 => Vm i y))
        x₀ (X x₀) := by
  classical
  set cov := S.family.connection (t : Real) with hcov_def
  set Wbc := nabla2SlotSections (I := I) Vb Vc Vm with hWbc_def
  set Wcb := nabla2SlotSections (I := I) Vc Vb Vm with hWcb_def
  have hWbc_cov : ∀ a : Fin 6, (cov (fun p : M => Wbc a p) x₀) (X x₀) = 0 := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa [hWbc_def, nabla2SlotSections] using hVb
    · refine Fin.cases ?_ (fun k => ?_) j
      · simpa [hWbc_def, nabla2SlotSections] using hVc
      · simpa [hWbc_def, nabla2SlotSections] using hVm k
  have hWcb_cov : ∀ a : Fin 6, (cov (fun p : M => Wcb a p) x₀) (X x₀) = 0 := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa [hWcb_def, nabla2SlotSections] using hVc
    · refine Fin.cases ?_ (fun k => ?_) j
      · simpa [hWcb_def, nabla2SlotSections] using hVb
      · simpa [hWcb_def, nabla2SlotSections] using hVm k
  have hbc :=
    (nabla3Rm04Field_realizes (I := I) S (t : Real)).eval_smooth_slots X Wbc x₀
  have hcb :=
    (nabla3Rm04Field_realizes (I := I) S (t : Real)).eval_smooth_slots X Wcb x₀
  have hbc_correction :
      (∑ a : Fin 6,
          nabla2Rm04Field (I := I) S (t : Real) x₀
            (Function.update (fun b : Fin 6 => Wbc b x₀) a
              ((cov (fun p : M => Wbc a p) x₀) (X x₀)))) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hWbc_cov a]
    exact (nabla2Rm04Field (I := I) S (t : Real) x₀).map_update_zero _ a
  have hcb_correction :
      (∑ a : Fin 6,
          nabla2Rm04Field (I := I) S (t : Real) x₀
            (Function.update (fun b : Fin 6 => Wcb b x₀) a
              ((cov (fun p : M => Wcb a p) x₀) (X x₀)))) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hWcb_cov a]
    exact (nabla2Rm04Field (I := I) S (t : Real) x₀).map_update_zero _ a
  have hWbc_x : (fun a : Fin 6 => Wbc a x₀) =
      metricTraceInput (I := I) (Vb x₀) (Vc x₀) (fun i : Fin 4 => Vm i x₀) :=
    nabla2SlotSections_apply (I := I) Vb Vc Vm x₀
  have hWcb_x : (fun a : Fin 6 => Wcb a x₀) =
      metricTraceInput (I := I) (Vc x₀) (Vb x₀) (fun i : Fin 4 => Vm i x₀) :=
    nabla2SlotSections_apply (I := I) Vc Vb Vm x₀
  rw [hbc_correction, sub_zero] at hbc
  rw [hcb_correction, sub_zero] at hcb
  rw [hWbc_x] at hbc
  rw [hWcb_x] at hcb
  rw [hbc, hcb]
  have hmdiff_bc :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M =>
          nabla2Rm04Field (I := I) S (t : Real) p (fun a : Fin 6 => Wbc a p)) x₀ :=
    (tensor0SField_eval_smooth_slots_contMDiffAt
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (nabla2Rm04Field (I := I) S (t : Real)) Wbc x₀).mdifferentiableAt (by simp)
  have hmdiff_cb :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun p : M =>
          nabla2Rm04Field (I := I) S (t : Real) p (fun a : Fin 6 => Wcb a p)) x₀ :=
    (tensor0SField_eval_smooth_slots_contMDiffAt
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (nabla2Rm04Field (I := I) S (t : Real)) Wcb x₀).mdifferentiableAt (by simp)
  rw [← mvfderiv_sub_at (I := I) (X x₀) hmdiff_bc hmdiff_cb]
  have hfield :
      (fun y : M =>
          nabla2Rm04Field (I := I) S (t : Real) y (fun a : Fin 6 => Wbc a y) -
            nabla2Rm04Field (I := I) S (t : Real) y (fun a : Fin 6 => Wcb a y)) =
        fun y : M =>
          curvatureAction0SAt (I := I) (S.base.rm13 (t : Real))
            (S.base.rm04 (t : Real) y) (Vb y) (Vc y) (fun i : Fin 4 => Vm i y) := by
    funext y
    rw [nabla2SlotSections_apply (I := I) Vb Vc Vm y,
      nabla2SlotSections_apply (I := I) Vc Vb Vm y]
    exact rm04_ricciIdentityAt (I := I) S t y
      (Vb y) (Vc y) (fun i : Fin 4 => Vm i y)
  rw [hfield]

omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem nablaLapComm_T1_eq_rm04_raise_leibniz
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (hVb : ((S.family.connection (t : Real) (fun p : M => Vb p) x₀) (X x₀)) = 0)
    (hVc : ((S.family.connection (t : Real) (fun p : M => Vc p) x₀) (X x₀)) = 0)
    (hVm : ∀ i : Fin 4,
      ((S.family.connection (t : Real) (fun p : M => Vm i p) x₀) (X x₀)) = 0) :
    nabla3Rm04Field (I := I) S (t : Real) x₀
        (Fin.cons (X x₀)
          (metricTraceInput (I := I) (Vb x₀) (Vc x₀) (fun i : Fin 4 => Vm i x₀))) -
      nabla3Rm04Field (I := I) S (t : Real) x₀
        (Fin.cons (X x₀)
          (metricTraceInput (I := I) (Vc x₀) (Vb x₀) (fun i : Fin 4 => Vm i x₀))) =
      -∑ q : Fin 4,
        (nablaRm04Field (I := I) S (t : Real) x₀
            (vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) (S.base.metric (t : Real)) x₀
                (rmFrozenSlotField (I := I) S (t : Real) q Vm x₀))) +
          S.base.rm04 (t : Real) x₀
            (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) (S.base.metric (t : Real)) x₀
                (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                  (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀))))) := by
  classical
  rw [nabla3_antisym_eq_covDeriv_curvatureAction_covConst (I := I) S t x₀
    X Vb Vc Vm hVb hVc hVm]
  have hKfield :
      (fun y : M =>
          curvatureAction0SAt (I := I) (S.base.rm13 (t : Real))
            (S.base.rm04 (t : Real) y) (Vb y) (Vc y) (fun i : Fin 4 => Vm i y)) =
        fun y : M =>
          -∑ q : Fin 4,
            S.base.rm04 (t : Real) y
              (vec4 (I := I) (Vb y) (Vc y) (Vm q y)
                (cotangentSharp (I := I) (S.base.metric (t : Real)) y
                  (rmFrozenSlotField (I := I) S (t : Real) q Vm y))) := by
    funext y
    rw [curvatureAction0SAt_eq_rm04_raise (I := I) (S.base.metric (t : Real))
      (S.base.rm13 (t : Real)) (S.base.rm04 (t : Real) y)
      (solution_rm04LowersRm13At (I := I) S (t : Real) y)
      (S.base.rm04 (t : Real) y) (Vb y) (Vc y) (fun i : Fin 4 => Vm i y)]
    rfl
  rw [hKfield]
  set g : Fin 4 → M → Real := fun q y =>
    S.base.rm04 (t : Real) y
      (vec4 (I := I) (Vb y) (Vc y) (Vm q y)
        (cotangentSharp (I := I) (S.base.metric (t : Real)) y
          (rmFrozenSlotField (I := I) S (t : Real) q Vm y))) with hg_def
  have hmdiff_q : ∀ q : Fin 4,
      MDifferentiableAt I 𝓘(Real, Real) (g q) x₀ := by
    intro q
    have h := (tensor0SField_eval_smooth_slots_contMDiffAt
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (S.base.rm04 (t : Real))
      (rmRaiseSlotSections (I := I) S (t : Real) q Vb Vc Vm) x₀).mdifferentiableAt (by simp)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards with y
    rw [hg_def]
    dsimp only
    congr 1
    funext a
    fin_cases a <;>
      simp [rmRaiseSlotSections, vec4, rmFrozenSlotSharpSection_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
  have hstep3 :
      mvfderiv (I := I) (fun y : M => -∑ q : Fin 4, g q y) x₀ (X x₀) =
        -∑ q : Fin 4, mvfderiv (I := I) (g q) x₀ (X x₀) := by
    have hsumfun : (fun y : M => ∑ q : Fin 4, g q y) =
        (Finset.univ : Finset (Fin 4)).sum g := by
      funext y; simp [Finset.sum_apply]
    have hneg :
        mvfderiv (I := I) (fun y : M => -∑ q : Fin 4, g q y) x₀ (X x₀) =
          -mvfderiv (I := I) (fun y : M => ∑ q : Fin 4, g q y) x₀ (X x₀) :=
      mvfderiv_neg_at (I := I) (f := fun y : M => ∑ q : Fin 4, g q y) (X x₀)
        (by
          rw [hsumfun]
          exact MDifferentiableAt.sum (𝕜 := Real) (I := I)
            (t := (Finset.univ : Finset (Fin 4))) (fun q _ => hmdiff_q q))
    rw [hneg, hsumfun]
    rw [DifferentialGeometry.Tensor.Coordinates.mvfderiv_finset_sum_real (I := I)
      (t := (Finset.univ : Finset (Fin 4))) g (X x₀) (fun q _ => hmdiff_q q)]
  rw [hstep3]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hg_def]
  exact rmRaise_summand_covDeriv (I := I) S t x₀ q X Vb Vc Vm hVb hVc (fun i => hVm i)

section T1Bound

variable {n : ℕ}

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem cotangent_sharp_orthonormal_basis_expand
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j : Fin n,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (β : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x) :
    cotangentSharp (I := I) g x β =
      ∑ e : Fin n, (β (fun _ : Fin 1 => basis e)) • basis e := by
  classical
  set gInv : Fin n → Fin n → Real := fun i j => if i = j then 1 else 0 with hgInv
  have hdiag : ∀ i : Fin n, gInv i i = 1 := by intro i; simp [hgInv]
  have hoff : ∀ i k : Fin n, i ≠ k → gInv i k = 0 := by
    intro i k hk; simp [hgInv, hk]
  have hinv : MetricInverseInBasis (I := I) g x basis gInv := by
    intro i j
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_eq_single i]
      · rw [hdiag i, one_mul]; exact horth i j
      · intro k _ hk; rw [hoff i k (fun h => hk h.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [Finset.sum_eq_single j]
      · rw [hdiag j, mul_one]; exact horth i j
      · intro k _ hk; rw [hoff k j hk, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
  rw [cotangentSharp_eq_sum_inv (I := I) g x basis gInv hinv β]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [hdiag i, one_mul, cotangentToDual_apply]
  · intro j _ hj; rw [hoff i j (fun h => hj h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem tensor_zero_five_vec_five_sum_last
    {x : M}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5 x)
    (A B C D : TangentSpace I x)
    (coef : Fin n → Real) (vecs : Fin n → TangentSpace I x) :
    T (vec5 (I := I) A B C D (∑ e : Fin n, coef e • vecs e)) =
      ∑ e : Fin n, coef e * T (vec5 (I := I) A B C D (vecs e)) := by
  classical
  have hupd : ∀ Z : TangentSpace I x,
      vec5 (I := I) A B C D Z =
        Function.update (vec5 (I := I) A B C D (0 : TangentSpace I x)) 4 Z := by
    intro Z; funext i; fin_cases i <;> simp [vec5, Function.update]
  rw [hupd]
  rw [show T (Function.update (vec5 (I := I) A B C D (0 : TangentSpace I x)) 4
        (∑ e : Fin n, coef e • vecs e)) =
      T.toMultilinearMap (Function.update
        (vec5 (I := I) A B C D (0 : TangentSpace I x)) 4
        (∑ e : Fin n, coef e • vecs e)) from rfl]
  rw [T.toMultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show T.toMultilinearMap (Function.update
        (vec5 (I := I) A B C D (0 : TangentSpace I x)) 4 (coef e • vecs e)) =
      T (Function.update (vec5 (I := I) A B C D (0 : TangentSpace I x)) 4
        (coef e • vecs e)) from rfl]
  rw [T.map_update_smul, ← hupd]
  simp [smul_eq_mul]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem tensor_zero_four_vec_four_sum_last
    {x : M}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x)
    (A B C : TangentSpace I x)
    (coef : Fin n → Real) (vecs : Fin n → TangentSpace I x) :
    T (vec4 (I := I) A B C (∑ e : Fin n, coef e • vecs e)) =
      ∑ e : Fin n, coef e * T (vec4 (I := I) A B C (vecs e)) := by
  classical
  have hupd : ∀ Z : TangentSpace I x,
      vec4 (I := I) A B C Z =
        Function.update (vec4 (I := I) A B C (0 : TangentSpace I x)) 3 Z := by
    intro Z; funext i; fin_cases i <;> simp [vec4, Function.update]
  rw [hupd]
  rw [show T (Function.update (vec4 (I := I) A B C (0 : TangentSpace I x)) 3
        (∑ e : Fin n, coef e • vecs e)) =
      T.toMultilinearMap (Function.update
        (vec4 (I := I) A B C (0 : TangentSpace I x)) 3
        (∑ e : Fin n, coef e • vecs e)) from rfl]
  rw [T.toMultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show T.toMultilinearMap (Function.update
        (vec4 (I := I) A B C (0 : TangentSpace I x)) 3 (coef e • vecs e)) =
      T (Function.update (vec4 (I := I) A B C (0 : TangentSpace I x)) 3
        (coef e • vecs e)) from rfl]
  rw [T.map_update_smul, ← hupd]
  simp [smul_eq_mul]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem abs_tensor05_sharp_last_le
    [FiniteDimensional Real E]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j : Fin n,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5 x)
    (A B C D : TangentSpace I x)
    (β : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x) :
    |T (vec5 (I := I) A B C D (cotangentSharp (I := I) g x β))| ≤
      (Fintype.card (Fin n) : Real) *
        (Real.sqrt (∑ e : Fin n, (T (vec5 (I := I) A B C D (basis e))) ^ 2) *
          Real.sqrt (∑ e : Fin n, (β (fun _ : Fin 1 => basis e)) ^ 2)) := by
  classical
  set NT : Real := Real.sqrt (∑ e : Fin n, (T (vec5 (I := I) A B C D (basis e))) ^ 2)
    with hNT
  set Nβ : Real := Real.sqrt (∑ e : Fin n, (β (fun _ : Fin 1 => basis e)) ^ 2) with hNβ
  have hNTnn : 0 ≤ NT := Real.sqrt_nonneg _
  have hNβnn : 0 ≤ Nβ := Real.sqrt_nonneg _
  rw [cotangent_sharp_orthonormal_basis_expand (I := I) g basis horth β]
  rw [tensor_zero_five_vec_five_sum_last (I := I) T A B C D]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ : Fin n => NT * Nβ) ?_) ?_
  · intro e _
    rw [abs_mul, mul_comm]
    have hTbnd : |T (vec5 (I := I) A B C D (basis e))| ≤ NT := by
      rw [hNT, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum
          (f := fun e' : Fin n => (T (vec5 (I := I) A B C D (basis e'))) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ e))
    have hβbnd : |β (fun _ : Fin 1 => basis e)| ≤ Nβ := by
      rw [hNβ, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum
          (f := fun e' : Fin n => (β (fun _ : Fin 1 => basis e')) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ e))
    exact mul_le_mul hTbnd hβbnd (abs_nonneg _) hNTnn
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E]
    [SigmaCompactSpace M] [T2Space M] in
theorem abs_tensor04_sharp_last_le
    [FiniteDimensional Real E]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j : Fin n,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x)
    (A B C : TangentSpace I x)
    (β : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x) :
    |T (vec4 (I := I) A B C (cotangentSharp (I := I) g x β))| ≤
      (Fintype.card (Fin n) : Real) *
        (Real.sqrt (∑ e : Fin n, (T (vec4 (I := I) A B C (basis e))) ^ 2) *
          Real.sqrt (∑ e : Fin n, (β (fun _ : Fin 1 => basis e)) ^ 2)) := by
  classical
  set NT : Real := Real.sqrt (∑ e : Fin n, (T (vec4 (I := I) A B C (basis e))) ^ 2)
    with hNT
  set Nβ : Real := Real.sqrt (∑ e : Fin n, (β (fun _ : Fin 1 => basis e)) ^ 2) with hNβ
  have hNTnn : 0 ≤ NT := Real.sqrt_nonneg _
  have hNβnn : 0 ≤ Nβ := Real.sqrt_nonneg _
  rw [cotangent_sharp_orthonormal_basis_expand (I := I) g basis horth β]
  rw [tensor_zero_four_vec_four_sum_last (I := I) T A B C]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ : Fin n => NT * Nβ) ?_) ?_
  · intro e _
    rw [abs_mul, mul_comm]
    have hTbnd : |T (vec4 (I := I) A B C (basis e))| ≤ NT := by
      rw [hNT, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum
          (f := fun e' : Fin n => (T (vec4 (I := I) A B C (basis e'))) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ e))
    have hβbnd : |β (fun _ : Fin 1 => basis e)| ≤ Nβ := by
      rw [hNβ, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum
          (f := fun e' : Fin n => (β (fun _ : Fin 1 => basis e')) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ e))
    exact mul_le_mul hTbnd hβbnd (abs_nonneg _) hNTnn
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem sum_sq_update_le_compNormSqMulti {r : ℕ}
    {x : M}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) r x)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (idx : Fin r → Fin n) (q : Fin r) :
    (∑ e : Fin n,
        (T (fun p : Fin r => basis (Function.update idx q e p))) ^ 2) ≤
      compNormSqMulti (fun jdx : Fin r → Fin n => T (fun p => basis (jdx p))) := by
  classical
  set F : Fin n → (Fin r → Fin n) := fun e => Function.update idx q e with hF
  set P : (Fin r → Fin n) → Real :=
    fun jdx => (T (fun p => basis (jdx p))) ^ 2 with hP
  have hinj : Set.InjOn F (Finset.univ : Finset (Fin n)) := by
    intro e₁ _ e₂ _ heq
    have := congrFun heq q
    simpa [hF, Function.update_self] using this
  have himg : (∑ e : Fin n, P (F e)) = ∑ jdx ∈ Finset.univ.image F, P jdx :=
    (Finset.sum_image (fun e _ e' _ h => hinj (Finset.mem_univ e) (Finset.mem_univ e') h)).symm
  have hlhs : (∑ e : Fin n,
        (T (fun p : Fin r => basis (Function.update idx q e p))) ^ 2) =
      ∑ e : Fin n, P (F e) := rfl
  rw [hlhs, himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => sq_nonneg _)

end T1Bound

section SolutionT1Bound

variable {n : ℕ}

omit [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem rmFrozenSlot_basis_component
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (q : Fin 4)
    (Vm : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x₀ : M) (e : TangentSpace I x₀) :
    rmFrozenSlotField (I := I) S t q Vm x₀ (fun _ : Fin 1 => e) =
      S.base.rm04 t x₀ (Function.update (fun i : Fin 4 => Vm i x₀) q e) :=
  rmFrozenSlotField_apply_vec (I := I) S t q Vm x₀ e

open DifferentialGeometry.TensorLieDeriv in
omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem abs_nablaLapComm_T1_covConst_le
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x₀))
    (horth : ∀ i j : Fin n,
      (S.base.metric (t : Real)).inner x₀ (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vb Vc : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (Vm : Fin 4 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (a b c : Fin n) (m : Fin 4 → Fin n)
    (hXa : X x₀ = basis a) (hVb : Vb x₀ = basis b) (hVc : Vc x₀ = basis c)
    (hVm : ∀ i : Fin 4, Vm i x₀ = basis (m i))
    (hVbcov : ((S.family.connection (t : Real) (fun p : M => Vb p) x₀) (X x₀)) = 0)
    (hVccov : ((S.family.connection (t : Real) (fun p : M => Vc p) x₀) (X x₀)) = 0)
    (hVmcov : ∀ i : Fin 4,
      ((S.family.connection (t : Real) (fun p : M => Vm i p) x₀) (X x₀)) = 0) :
    |nabla3Rm04Field (I := I) S (t : Real) x₀
          (Fin.cons (X x₀)
            (metricTraceInput (I := I) (Vb x₀) (Vc x₀) (fun i : Fin 4 => Vm i x₀))) -
        nabla3Rm04Field (I := I) S (t : Real) x₀
          (Fin.cons (X x₀)
            (metricTraceInput (I := I) (Vc x₀) (Vb x₀) (fun i : Fin 4 => Vm i x₀)))| ≤
      (8 : Real) * (Fintype.card (Fin n) : Real) *
        (Real.sqrt (compNormSqMulti (fun idx : Fin 5 → Fin n =>
            nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p)))) *
          Real.sqrt (compNormSqMulti (fun idx : Fin 4 → Fin n =>
            S.base.rm04 (t : Real) x₀ (fun p => basis (idx p))))) := by
  classical
  set g := S.base.metric (t : Real) with hg_def
  set Nnab : Real := Real.sqrt (compNormSqMulti (fun idx : Fin 5 → Fin n =>
      nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p)))) with hNnab
  set NRm : Real := Real.sqrt (compNormSqMulti (fun idx : Fin 4 → Fin n =>
      S.base.rm04 (t : Real) x₀ (fun p => basis (idx p)))) with hNRm
  have hNnabnn : 0 ≤ Nnab := Real.sqrt_nonneg _
  have hNRmnn : 0 ≤ NRm := Real.sqrt_nonneg _
  have hcardnn : (0 : Real) ≤ (Fintype.card (Fin n) : Real) := by positivity
  rw [nablaLapComm_T1_eq_rm04_raise_leibniz (I := I) S t x₀ X Vb Vc Vm
    hVbcov hVccov hVmcov]
  rw [abs_neg]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hper : ∀ q : Fin 4,
      |nablaRm04Field (I := I) S (t : Real) x₀
            (vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) g x₀
                (rmFrozenSlotField (I := I) S (t : Real) q Vm x₀))) +
          S.base.rm04 (t : Real) x₀
            (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) g x₀
                (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                  (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀))))| ≤
        (2 : Real) * (Fintype.card (Fin n) : Real) * (Nnab * NRm) := by
    intro q
    refine le_trans (abs_add_le _ _) ?_
    have hT1a :
        |nablaRm04Field (I := I) S (t : Real) x₀
            (vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) g x₀
                (rmFrozenSlotField (I := I) S (t : Real) q Vm x₀)))| ≤
          (Fintype.card (Fin n) : Real) * (Nnab * NRm) := by
      have hCS := abs_tensor05_sharp_last_le (I := I) g basis horth
        (nablaRm04Field (I := I) S (t : Real) x₀)
        (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
        (rmFrozenSlotField (I := I) S (t : Real) q Vm x₀)
      refine le_trans hCS ?_
      have hf1 :
          Real.sqrt (∑ e : Fin n,
              (nablaRm04Field (I := I) S (t : Real) x₀
                (vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀) (basis e))) ^ 2) ≤ Nnab := by
        rw [hNnab]
        refine Real.sqrt_le_sqrt ?_
        rw [hXa, hVb, hVc, hVm q]
        have hidx : ∀ e : Fin n,
            vec5 (I := I) (basis a) (basis b) (basis c) (basis (m q)) (basis e) =
              fun p : Fin 5 => basis ((Function.update ![a, b, c, m q, a] 4 e) p) := by
          intro e; funext p; fin_cases p <;> simp [vec5, Function.update]
        simp only [hidx]
        exact sum_sq_update_le_compNormSqMulti (I := I)
          (nablaRm04Field (I := I) S (t : Real) x₀) basis ![a, b, c, m q, a] 4
      have hf2 :
          Real.sqrt (∑ e : Fin n,
              (rmFrozenSlotField (I := I) S (t : Real) q Vm x₀
                (fun _ : Fin 1 => basis e)) ^ 2) ≤ NRm := by
        rw [hNRm]
        refine Real.sqrt_le_sqrt ?_
        have hβ : ∀ e : Fin n,
            (rmFrozenSlotField (I := I) S (t : Real) q Vm x₀
                (fun _ : Fin 1 => basis e)) ^ 2 =
              (S.base.rm04 (t : Real) x₀
                (fun p : Fin 4 => basis ((Function.update m q e) p))) ^ 2 := by
          intro e
          rw [rmFrozenSlot_basis_component (I := I) S (t : Real) q Vm x₀ (basis e)]
          congr 2
          funext p
          by_cases hp : p = q
          · subst hp; simp [Function.update]
          · simp [Function.update, hp, hVm p]
        rw [Finset.sum_congr rfl (fun e _ => hβ e)]
        exact sum_sq_update_le_compNormSqMulti (I := I)
          (S.base.rm04 (t : Real) x₀) basis m q
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hf1 hf2 (Real.sqrt_nonneg _) hNnabnn) hcardnn
    have hT1b :
        |S.base.rm04 (t : Real) x₀
            (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) g x₀
                (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                  (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀))))| ≤
          (Fintype.card (Fin n) : Real) * (Nnab * NRm) := by
      have hCS := abs_tensor04_sharp_last_le (I := I) g basis horth
        (S.base.rm04 (t : Real) x₀)
        (Vb x₀) (Vc x₀) (Vm q x₀)
        (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
          (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀))
      refine le_trans hCS ?_
      have hf1 :
          Real.sqrt (∑ e : Fin n,
              (S.base.rm04 (t : Real) x₀
                (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀) (basis e))) ^ 2) ≤ NRm := by
        rw [hNRm]
        refine Real.sqrt_le_sqrt ?_
        rw [hVb, hVc, hVm q]
        have hidx : ∀ e : Fin n,
            vec4 (I := I) (basis b) (basis c) (basis (m q)) (basis e) =
              fun p : Fin 4 => basis ((Function.update ![b, c, m q, b] 3 e) p) := by
          intro e; funext p; fin_cases p <;> simp [vec4, Function.update]
        simp only [hidx]
        exact sum_sq_update_le_compNormSqMulti (I := I)
          (S.base.rm04 (t : Real) x₀) basis ![b, c, m q, b] 3
      have hf2 :
          Real.sqrt (∑ e : Fin n,
              (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀)
                (fun _ : Fin 1 => basis e)) ^ 2) ≤ Nnab := by
        have hcomb : ∀ e : Fin n,
            (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀)
                (fun _ : Fin 1 => basis e)) ^ 2 =
              (nablaRm04Field (I := I) S (t : Real) x₀
                (fun p : Fin 5 =>
                  basis ((Function.update (Fin.cons a m : Fin 5 → Fin n) q.succ e) p))) ^ 2 := by
          intro e
          rw [tensor0S_curry_apply_cons]
          have hcons2 :
              (Fin.cons (X x₀) (fun _ : Fin 1 => basis e) : Fin 2 → TangentSpace I x₀) =
                vec2 (I := I) (X x₀) (basis e) := by
            funext p; fin_cases p <;> rfl
          rw [hcons2, nablaRmFrozenSlot_eval (I := I) S t q X Vm x₀
            (fun i _ => hVmcov i) (basis e)]
          have htuple :
              (Fin.cons (X x₀)
                  (Function.update (fun i : Fin 4 => Vm i x₀) q (basis e)) :
                    Fin 5 → TangentSpace I x₀) =
                fun p : Fin 5 =>
                  basis ((Function.update (Fin.cons a m : Fin 5 → Fin n) q.succ e) p) := by
            funext p
            refine Fin.cases ?_ (fun j => ?_) p
            · simp only [Fin.cons_zero]
              rw [Function.update_of_ne (Fin.succ_ne_zero q).symm, Fin.cons_zero, hXa]
            · simp only [Fin.cons_succ]
              by_cases hj : j = q
              · subst hj; rw [Function.update_self, Function.update_self]
              · rw [Function.update_of_ne hj,
                  Function.update_of_ne (fun h => hj (Fin.succ_injective _ h)),
                  Fin.cons_succ, hVm j]
          rw [htuple]
        rw [hNnab]
        refine Real.sqrt_le_sqrt ?_
        rw [Finset.sum_congr rfl (fun e (_ : e ∈ (Finset.univ : Finset (Fin n))) => hcomb e)]
        exact sum_sq_update_le_compNormSqMulti (I := I)
          (nablaRm04Field (I := I) S (t : Real) x₀) basis (Fin.cons a m) q.succ
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hf1 hf2 (Real.sqrt_nonneg _) hNRmnn) hcardnn) ?_
      rw [mul_comm NRm Nnab]
    calc
      |nablaRm04Field (I := I) S (t : Real) x₀
            (vec5 (I := I) (X x₀) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) g x₀
                (rmFrozenSlotField (I := I) S (t : Real) q Vm x₀)))| +
          |S.base.rm04 (t : Real) x₀
            (vec4 (I := I) (Vb x₀) (Vc x₀) (Vm q x₀)
              (cotangentSharp (I := I) g x₀
                (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x₀
                  (nablaRmFrozenSlotField (I := I) S (t : Real) q Vm x₀) (X x₀))))|
          ≤ (Fintype.card (Fin n) : Real) * (Nnab * NRm) +
              (Fintype.card (Fin n) : Real) * (Nnab * NRm) := add_le_add hT1a hT1b
      _ = (2 : Real) * (Fintype.card (Fin n) : Real) * (Nnab * NRm) := by ring
  refine le_trans (Finset.sum_le_sum fun q _ => hper q) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring_nf
  rfl

open DifferentialGeometry.TensorLieDeriv in
omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem abs_nablaLapComm_T1_orthoBasis_le
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (frame : Fin n → (x : M) → TangentSpace I x)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x₀))
    (hframe : ∀ i : Fin n, frame i x₀ = basis i)
    (horth : ∀ i j : Fin n,
      (S.base.metric (t : Real)).inner x₀ (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b c : Fin n) (m : Fin 4 → Fin n) :
    |nabla3Rm04Field (I := I) S (t : Real) x₀
          (nabla3FrameTupleF (I := I) frame x₀ a b c m) -
        nabla3Rm04Field (I := I) S (t : Real) x₀
          (nabla3FrameTupleF (I := I) frame x₀ a c b m)| ≤
      (8 : Real) * (Fintype.card (Fin n) : Real) *
        (Real.sqrt (compNormSqMulti (fun idx : Fin 5 → Fin n =>
            nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p)))) *
          Real.sqrt (compNormSqMulti (fun idx : Fin 4 → Fin n =>
            S.base.rm04 (t : Real) x₀ (fun p => basis (idx p))))) := by
  classical
  obtain ⟨Xa, hXa, _⟩ := exists_cov_zero_at_apply (I := I)
    (S.family.connection (t : Real)) x₀ (basis a)
  obtain ⟨Vb, hVb, hVbcov⟩ := exists_cov_zero_at_apply (I := I)
    (S.family.connection (t : Real)) x₀ (basis b)
  obtain ⟨Vc, hVc, hVccov⟩ := exists_cov_zero_at_apply (I := I)
    (S.family.connection (t : Real)) x₀ (basis c)
  choose Vm hVm hVmcov using fun i : Fin 4 =>
    exists_cov_zero_at_apply (I := I)
      (S.family.connection (t : Real)) x₀ (basis (m i))
  have hmtail : frameTuple (I := I) frame x₀ m = (fun i : Fin 4 => Vm i x₀) := by
    funext i
    change frame (m i) x₀ = Vm i x₀
    rw [hframe (m i), hVm i]
  have htuple_a :
      nabla3FrameTupleF (I := I) frame x₀ a b c m =
        Fin.cons (Xa x₀)
          (metricTraceInput (I := I) (Vb x₀) (Vc x₀) (fun i : Fin 4 => Vm i x₀)) := by
    simp only [nabla3FrameTupleF, nabla3InnerSlotsF]
    rw [hframe a, hframe b, hframe c, hXa, hVb, hVc, hmtail]
    rfl
  have htuple_acb :
      nabla3FrameTupleF (I := I) frame x₀ a c b m =
        Fin.cons (Xa x₀)
          (metricTraceInput (I := I) (Vc x₀) (Vb x₀) (fun i : Fin 4 => Vm i x₀)) := by
    simp only [nabla3FrameTupleF, nabla3InnerSlotsF]
    rw [hframe a, hframe c, hframe b, hXa, hVc, hVb, hmtail]
    rfl
  rw [htuple_a, htuple_acb]
  exact abs_nablaLapComm_T1_covConst_le (I := I) S t x₀ basis horth Xa Vb Vc Vm
    a b c m hXa hVb hVc hVm
    (hVbcov Xa) (hVccov Xa) (fun i => hVmcov i Xa)

end SolutionT1Bound

section ReactionBound

variable {n : ℕ}

private theorem sum_pi_fin_succ {Idx : Type*} [Fintype Idx] {k : ℕ}
    (f : (Fin (k + 1) → Idx) → Real) :
    (∑ idx : Fin (k + 1) → Idx, f idx) =
      ∑ a : Idx, ∑ rest : Fin k → Idx, f (Fin.cons a rest) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Idx)).sum_comp f]
  rw [Fintype.sum_prod_type]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem compNormSqMulti_eq_compNormSq4_basis
    {x₀ : M}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x₀)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x₀)) :
    compNormSqMulti (fun idx : Fin 4 → Fin n => T (fun p => basis (idx p))) =
      compNormSq4 (fun i j k l : Fin n =>
        T (vec4 (I := I) (basis i) (basis j) (basis k) (basis l))) := by
  classical
  set A : (Fin 4 → Fin n) → Real := fun idx => T (fun p => basis (idx p)) with hA
  unfold compNormSqMulti compNormSq4
  rw [sum_pi_fin_succ (fun idx => (A idx) ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_pi_fin_succ (fun idx => (A (Fin.cons i idx)) ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_pi_fin_succ (fun idx => (A (Fin.cons i (Fin.cons j idx))) ^ 2)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_pi_fin_succ (fun idx => (A (Fin.cons i (Fin.cons j (Fin.cons k idx)))) ^ 2)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single (default : Fin 0 → Fin n)]
  · have htuple :
        (Fin.cons i (Fin.cons j (Fin.cons k
          (Fin.cons l (default : Fin 0 → Fin n)))) : Fin 4 → Fin n) =
          ![i, j, k, l] := by
      funext p; fin_cases p <;> rfl
    change (A (Fin.cons i (Fin.cons j (Fin.cons k (Fin.cons l (default : Fin 0 → Fin n)))))) ^ 2 = _
    rw [htuple, hA]
    dsimp only
    have hvec : (fun p : Fin 4 => basis ((![i, j, k, l] : Fin 4 → Fin n) p)) =
        vec4 (I := I) (basis i) (basis j) (basis k) (basis l) := by
      funext p; fin_cases p <;> rfl
    rw [hvec]
  · intro y _ hy; exact absurd (Subsingleton.elim y default) hy
  · intro h; exact absurd (Finset.mem_univ _) h

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem abs_nablaLapCommReactionTermF_orthoBasis_le
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (frame : Fin n → (x : M) → TangentSpace I x)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x₀))
    (hframe : ∀ i : Fin n, frame i x₀ = basis i)
    (horth : ∀ i j : Fin n,
      (S.base.metric (t : Real)).inner x₀ (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b c : Fin n) (m : Fin 4 → Fin n) :
    |nablaLapCommReactionTermF (I := I) S (t : Real) x₀ frame a b c m| ≤
      (13 : Real) * (Fintype.card (Fin n) : Real) *
        (Real.sqrt (compNormSq4 (fun i j k l : Fin n =>
            S.base.rm04 (t : Real) x₀ (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))) *
          Real.sqrt (compNormSqMulti (fun idx : Fin 5 → Fin n =>
            nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p))))) := by
  classical
  have horth' : ∀ i j : Fin n,
      (S.family.metric (t : Real)).inner x₀ (basis i) (basis j) =
        if i = j then (1 : Real) else 0 := horth
  rw [nablaLapCommReactionTermF]
  refine le_trans (abs_add_le _ _) ?_
  have hT1 := abs_nablaLapComm_T1_orthoBasis_le (I := I) S t x₀ frame basis hframe
    horth a b c m
  rw [compNormSqMulti_eq_compNormSq4_basis (I := I) (S.base.rm04 (t : Real) x₀) basis] at hT1
  have hT2 := abs_nablaLapComm_T2_orthoBasis_le (I := I) S (t : Real) x₀ frame basis
    hframe horth' a b c m
  have hsum := add_le_add hT1 hT2
  refine le_trans hsum (le_of_eq ?_)
  ring

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem abs_nablaLapCommReactionTerm_diag_orthoBasis_le
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (frame : Fin n → (x : M) → TangentSpace I x)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x₀))
    (hframe : ∀ i : Fin n, frame i x₀ = basis i)
    (horth : ∀ i j : Fin n,
      (S.base.metric (t : Real)).inner x₀ (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (c : Fin n) (m : Fin 4 → Fin n) :
    |∑ a : Fin n, nablaLapCommReactionTermF (I := I) S (t : Real) x₀ frame a a c m| ≤
      (13 : Real) * (Fintype.card (Fin n) : Real) ^ 2 *
        (Real.sqrt (compNormSq4 (fun i j k l : Fin n =>
            S.base.rm04 (t : Real) x₀ (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))) *
          Real.sqrt (compNormSqMulti (fun idx : Fin 5 → Fin n =>
            nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p))))) := by
  classical
  set NRm : Real := Real.sqrt (compNormSq4 (fun i j k l : Fin n =>
      S.base.rm04 (t : Real) x₀ (vec4 (I := I) (basis i) (basis j) (basis k) (basis l))))
    with hNRm
  set Nnab : Real := Real.sqrt (compNormSqMulti (fun idx : Fin 5 → Fin n =>
      nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p)))) with hNnab
  have hper : ∀ a : Fin n,
      |nablaLapCommReactionTermF (I := I) S (t : Real) x₀ frame a a c m| ≤
        (13 : Real) * (Fintype.card (Fin n) : Real) * (NRm * Nnab) := by
    intro a
    have h := abs_nablaLapCommReactionTermF_orthoBasis_le (I := I) S t x₀
      frame basis hframe horth a a c m
    rw [← hNRm, ← hNnab] at h
    exact h
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun a _ => hper a) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq
  ring

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem abs_spatialCommNablaRm_orthoFrame_le
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M) :
    ∃ (n : ℕ) (frame : Fin n → (x : M) → TangentSpace I x),
      (∀ i j : Fin n,
        (S.family.metric (t : Real)).inner x₀ (frame i x₀) (frame j x₀) =
          if i = j then (1 : Real) else 0) ∧
      InverseMetricOrthonormalAt (M := M) (Idx := Fin n)
        (deltaInvMetric (M := M)) (t : Real) x₀ ∧
      ∀ (c : Fin n) (m : Fin 4 → Fin n),
        |roughLapNablaRmCompF (I := I) S (t : Real) x₀ frame
            (deltaInvMetric (M := M) (Idx := Fin n) (t : Real) x₀) c m -
          nablaRoughLapRmCompF (I := I) S (t : Real) x₀ frame
            (deltaInvMetric (M := M) (Idx := Fin n) (t : Real) x₀) c m| ≤
          (13 : Real) * (Fintype.card (Fin n) : Real) ^ 2 *
            (Real.sqrt (rm04NormSqInFrame (I := I) (fun s => S.base.rm04 s)
                (deltaInvMetric (M := M)) frame (t : Real) x₀) *
              Real.sqrt (nablaRm04NormSqInFrame (M := M)
                (fun s y i j k l p =>
                  nablaRm04Field (I := I) S s y (vec5 (I := I)
                    (frame i y) (frame j y) (frame k y) (frame l y) (frame p y)))
                (deltaInvMetric (M := M)) (t : Real) x₀)) := by
  classical
  obtain ⟨n, frame, basis, hframe, horth⟩ := exists_orthoBasisFrameAt (I := I) S (t : Real) x₀
  refine ⟨n, frame, ?_, deltaInvMetric_orthonormal (M := M) (t : Real) x₀, ?_⟩
  · intro i j; rw [hframe i, hframe j]; exact horth i j
  intro c m
  rw [nablaLapCommF_orthonormalTrace (I := I) S t x₀ frame
    (deltaInvMetric (M := M) (Idx := Fin n) (t : Real) x₀) (fun i j => rfl) c m]
  have hbnd := abs_nablaLapCommReactionTerm_diag_orthoBasis_le (I := I) S t x₀
    frame basis hframe horth c m
  have hRm :
      compNormSq4 (fun i j k l : Fin n =>
          S.base.rm04 (t : Real) x₀ (vec4 (I := I) (basis i) (basis j) (basis k) (basis l))) =
        rm04NormSqInFrame (I := I) (fun s => S.base.rm04 s)
          (deltaInvMetric (M := M)) frame (t : Real) x₀ := by
    rw [rm04NormSqInFrame_eq_compNormSq4 (I := I) (fun s => S.base.rm04 s)
      (deltaInvMetric (M := M)) frame (t : Real) x₀
      (deltaInvMetric_orthonormal (M := M) (t : Real) x₀)]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [DifferentialGeometry.Geometry.Curvature.rm04Comp]
    rw [hframe i, hframe j, hframe k, hframe l]
  have hNab :
      compNormSqMulti (fun idx : Fin 5 → Fin n =>
          nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p))) =
        nablaRm04NormSqInFrame (M := M)
          (fun s y i j k l p =>
            nablaRm04Field (I := I) S s y (vec5 (I := I)
              (frame i y) (frame j y) (frame k y) (frame l y) (frame p y)))
          (deltaInvMetric (M := M)) (t : Real) x₀ := by
    rw [nablaRm04NormSqInFrame_eq_compNormSq5 (M := M) _
      (deltaInvMetric (M := M)) (t : Real) x₀
      (deltaInvMetric_orthonormal (M := M) (t : Real) x₀)]
    rw [compNormSqMulti_eq_compNormSq5
      (fun idx : Fin 5 → Fin n =>
        nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p)))]
    refine Finset.sum_congr rfl fun mi _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c' _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only
    have htup : (fun p : Fin 5 => basis ((![mi, a, b, c', d] : Fin 5 → Fin n) p)) =
        vec5 (I := I) (frame mi x₀) (frame a x₀) (frame b x₀) (frame c' x₀) (frame d x₀) := by
      funext p; fin_cases p <;> simp [vec5, hframe]
    rw [htup]
  rw [hRm, hNab] at hbnd
  exact hbnd

end ReactionBound

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Evolution/ReactionBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Frame/Invariant.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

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


section ProducerNorms

variable {n : ℕ}

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem rm04NormSqInFrame_orthoBasis_eq_normSq0S
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (frame : Fin n → (x : M) → TangentSpace I x)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x₀))
    (hframe : ∀ i : Fin n, frame i x₀ = basis i)
    (horth : ∀ i j : Fin n,
      (S.base.metric (t : Real)).inner x₀ (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    rm04NormSqInFrame (I := I) (fun s => S.base.rm04 s)
        (deltaInvMetric (M := M)) frame (t : Real) x₀ =
      normSq0S (I := I) (S.base.metric (t : Real)) x₀ 4 (S.base.rm04 (t : Real) x₀) := by
  classical
  rw [rm04NormSqInFrame_eq_compNormSq4 (I := I) (fun s => S.base.rm04 s)
    (deltaInvMetric (M := M)) frame (t : Real) x₀
    (deltaInvMetric_orthonormal (M := M) (t : Real) x₀)]
  rw [← compNormSqMulti_orthoBasis_eq_normSq0S (I := I) (S.base.metric (t : Real))
    basis horth (S.base.rm04 (t : Real) x₀)]
  rw [compNormSqMulti_eq_compNormSq4_basis (I := I) (S.base.rm04 (t : Real) x₀) basis]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [DifferentialGeometry.Geometry.Curvature.rm04Comp]
  rw [hframe i, hframe j, hframe k, hframe l]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaRm04NormSqInFrame_orthoBasis_eq_normSq0S
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M)
    (frame : Fin n → (x : M) → TangentSpace I x)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x₀))
    (hframe : ∀ i : Fin n, frame i x₀ = basis i)
    (horth : ∀ i j : Fin n,
      (S.base.metric (t : Real)).inner x₀ (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    nablaRm04NormSqInFrame (M := M)
        (fun s y i j k l p =>
          nablaRm04Field (I := I) S s y (vec5 (I := I)
            (frame i y) (frame j y) (frame k y) (frame l y) (frame p y)))
        (deltaInvMetric (M := M)) (t : Real) x₀ =
      normSq0S (I := I) (S.base.metric (t : Real)) x₀ 5
        (nablaRm04Field (I := I) S (t : Real) x₀) := by
  classical
  rw [nablaRm04NormSqInFrame_eq_compNormSq5 (M := M) _
    (deltaInvMetric (M := M)) (t : Real) x₀
    (deltaInvMetric_orthonormal (M := M) (t : Real) x₀)]
  rw [← compNormSqMulti_orthoBasis_eq_normSq0S (I := I) (S.base.metric (t : Real))
    basis horth (nablaRm04Field (I := I) S (t : Real) x₀)]
  rw [compNormSqMulti_eq_compNormSq5
    (fun idx : Fin 5 → Fin n =>
      nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p)))]
  refine Finset.sum_congr rfl fun mi _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  dsimp only
  have htup : (fun p : Fin 5 => basis ((![mi, a, b, c, d] : Fin 5 → Fin n) p)) =
      vec5 (I := I) (frame mi x₀) (frame a x₀) (frame b x₀) (frame c x₀) (frame d x₀) := by
    funext p; fin_cases p <;> simp [vec5, hframe]
  rw [htup]

end ProducerNorms

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem abs_spatialCommNablaRm_intrinsic_le
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x₀ : M) :
    ∃ (n : ℕ) (frame : Fin n → (x : M) → TangentSpace I x),
      (∀ i j : Fin n,
        (S.family.metric (t : Real)).inner x₀ (frame i x₀) (frame j x₀) =
          if i = j then (1 : Real) else 0) ∧
      InverseMetricOrthonormalAt (M := M) (Idx := Fin n)
        (deltaInvMetric (M := M)) (t : Real) x₀ ∧
      ∀ (c : Fin n) (m : Fin 4 → Fin n),
        |roughLapNablaRmCompF (I := I) S (t : Real) x₀ frame
            (deltaInvMetric (M := M) (Idx := Fin n) (t : Real) x₀) c m -
          nablaRoughLapRmCompF (I := I) S (t : Real) x₀ frame
            (deltaInvMetric (M := M) (Idx := Fin n) (t : Real) x₀) c m| ≤
          (13 : Real) * (Fintype.card (Fin n) : Real) ^ 2 *
            (Real.sqrt (normSq0S (I := I) (S.base.metric (t : Real)) x₀ 4
                (S.base.rm04 (t : Real) x₀)) *
              Real.sqrt (normSq0S (I := I) (S.base.metric (t : Real)) x₀ 5
                (nablaRm04Field (I := I) S (t : Real) x₀))) := by
  classical
  obtain ⟨n, frame, hortho, hinv, hbnd⟩ :=
    abs_spatialCommNablaRm_orthoFrame_le (I := I) S t x₀
  obtain ⟨n', frame', basis, hframe', horth'⟩ :=
    exists_orthoBasisFrameAt (I := I) S (t : Real) x₀
  refine ⟨n', frame', ?_, deltaInvMetric_orthonormal (M := M) (t : Real) x₀, ?_⟩
  · intro i j; rw [hframe' i, hframe' j]; exact horth' i j
  intro c m
  have hbnd' :
      |roughLapNablaRmCompF (I := I) S (t : Real) x₀ frame'
            (deltaInvMetric (M := M) (Idx := Fin n') (t : Real) x₀) c m -
          nablaRoughLapRmCompF (I := I) S (t : Real) x₀ frame'
            (deltaInvMetric (M := M) (Idx := Fin n') (t : Real) x₀) c m| ≤
        (13 : Real) * (Fintype.card (Fin n') : Real) ^ 2 *
          (Real.sqrt (rm04NormSqInFrame (I := I) (fun s => S.base.rm04 s)
              (deltaInvMetric (M := M)) frame' (t : Real) x₀) *
            Real.sqrt (nablaRm04NormSqInFrame (M := M)
              (fun s y i j k l p =>
                nablaRm04Field (I := I) S s y (vec5 (I := I)
                  (frame' i y) (frame' j y) (frame' k y) (frame' l y) (frame' p y)))
              (deltaInvMetric (M := M)) (t : Real) x₀)) := by
    rw [nablaLapCommF_orthonormalTrace (I := I) S t x₀ frame'
      (deltaInvMetric (M := M) (Idx := Fin n') (t : Real) x₀) (fun i j => rfl) c m]
    have hreact := abs_nablaLapCommReactionTerm_diag_orthoBasis_le (I := I) S t x₀
      frame' basis hframe' horth' c m
    have hRm :
        compNormSq4 (fun i j k l : Fin n' =>
            S.base.rm04 (t : Real) x₀ (vec4 (I := I) (basis i) (basis j) (basis k) (basis l))) =
          rm04NormSqInFrame (I := I) (fun s => S.base.rm04 s)
            (deltaInvMetric (M := M)) frame' (t : Real) x₀ := by
      rw [rm04NormSqInFrame_eq_compNormSq4 (I := I) (fun s => S.base.rm04 s)
        (deltaInvMetric (M := M)) frame' (t : Real) x₀
        (deltaInvMetric_orthonormal (M := M) (t : Real) x₀)]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [DifferentialGeometry.Geometry.Curvature.rm04Comp]
      rw [hframe' i, hframe' j, hframe' k, hframe' l]
    have hNab :
        compNormSqMulti (fun idx : Fin 5 → Fin n' =>
            nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p))) =
          nablaRm04NormSqInFrame (M := M)
            (fun s y i j k l p =>
              nablaRm04Field (I := I) S s y (vec5 (I := I)
                (frame' i y) (frame' j y) (frame' k y) (frame' l y) (frame' p y)))
            (deltaInvMetric (M := M)) (t : Real) x₀ := by
      rw [nablaRm04NormSqInFrame_eq_compNormSq5 (M := M) _
        (deltaInvMetric (M := M)) (t : Real) x₀
        (deltaInvMetric_orthonormal (M := M) (t : Real) x₀)]
      rw [compNormSqMulti_eq_compNormSq5
        (fun idx : Fin 5 → Fin n' =>
          nablaRm04Field (I := I) S (t : Real) x₀ (fun p => basis (idx p)))]
      refine Finset.sum_congr rfl fun mi _ => ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c' _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only
      have htup : (fun p : Fin 5 => basis ((![mi, a, b, c', d] : Fin 5 → Fin n') p)) =
          vec5 (I := I) (frame' mi x₀) (frame' a x₀) (frame' b x₀) (frame' c' x₀)
            (frame' d x₀) := by
        funext p; fin_cases p <;> simp [vec5, hframe']
      rw [htup]
    rw [hRm, hNab] at hreact
    exact hreact
  rw [rm04NormSqInFrame_orthoBasis_eq_normSq0S (I := I) S t x₀ frame' basis hframe' horth',
    nablaRm04NormSqInFrame_orthoBasis_eq_normSq0S (I := I) S t x₀ frame' basis hframe' horth']
    at hbnd'
  exact hbnd'

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/Curvature/Derivatives/Frame/Invariant.lean ======
