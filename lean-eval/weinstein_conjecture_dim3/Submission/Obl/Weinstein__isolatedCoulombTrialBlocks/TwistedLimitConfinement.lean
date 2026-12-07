-- Adapted from this LOT tree, o060/x0157 at c26c742, TwistedLimitConfinement.lean.
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.TwistedPeriod
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.TwistedGraphRegularity
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombLimitConfinement

/-! # A priori estimates for every strong interpolated Coulomb limit -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CorrectedInterior

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleActionArcs
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers (SmoothLift)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (reference_solves scalarBlock onSmooth onMeasured onMeasured_smooth)
open Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.SpatialFiberMaps
open Set Function Filter MeasureTheory UniformSpace SpectralBands HessianGradient
open scoped Manifold ContDiff GraphHilbert VariationHilbert Topology ENNReal NNReal RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "X" => GraphHilbert.Space A
local notation "K" => GraphHilbert.testGraph A
local notation "J" => graphValue g h₀ 0 1
local notation "T" => graphAction g h₀ 0 1
local notation "L" => graphL4 g h₀ 0 1
local notation "G" => ShiftedHessian.graphInverse g h₀ 0 1
local notation "P" => powerMap g h₀ 0 1 0 spatialRows
local notation "S" => onSmooth g scalarBlock
local notation "F" => onMeasured g scalarBlock
local notation "Q" => graphBilinear g h₀ 0 1 quadraticFiber
local notation "σ" => GaugePrimitive.phaseMap g h₀ 0 1
local notation "B" => exactProjection g

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]

/-- The cap on the strong graph limit is independent of the a priori radius
used to extract it. The action is controlled everywhere, and the raw graph
norm is controlled whenever the harmonic lift is in the prescribed ball. -/
theorem strong_twisted_confinement (d : Domain g) (hd : ∀ y, (field g d y).2.1 = 0)
    (sc : ∀ y, (field g d y).2.2 = 0) (forceCap : ℝ) (size speed harmonic coupling H₀ H₁ : ℝ≥0) :
    ∃ R ≥ (0:ℝ), ∃ V ≥ (0:ℝ), ∀ (x : ℝ → X)
      (β : ℝ → Domain g) (α : ℝ → ℝ), ContDiff ℝ ∞ α → LipschitzWith H₁ α → (∀ t, |α t| ≤ H₀) →
      (∀ k, SmoothLift G k (fun t => K (β t))) →
      Continuous x → (∃ initial : ℝ, ∀ t, ‖x t‖ ≤ initial) →
      (∀ t, P (x t) = x t ∧ F (T (x t)) = 0) →
      LipschitzWith speed (fun t => smoothAsLp g (β t)) → (∀ t, ‖β t‖ ≤ size) →
      (∀ t y, (field g (β t) y).2.1 = 0) → (∀ t y, ∑ j, |(field g (β t) y).1 j| ≤ forceCap) →
      (∀ t, let f := Q (x t) (x t)+(α t • Q (x t) (K d)+smoothAsLp g (β t))
        HasDerivAt (fun s => J (x s)) (-(T (x t)+(f-B f-σ (L (x t)) (B f)))) t) →
      (∀ t (s : ℝ), |s| ≤ coupling → |CoulombAction.action g h₀ 0 s (x t)| ≤ V) ∧
      ∀ t (v : Domain g), K v = x t → ‖harmonicCoordinate g v‖ ≤ harmonic → ‖x t‖ ≤ R := by
  obtain ⟨S₀,spin⟩ := twisted_spinor_bound g h d hd sc forceCap H₀ H₁
  obtain ⟨R,hR,graph⟩ := twisted_raw_graph g h d S₀ size speed H₀ H₁ harmonic
  obtain ⟨_,_,V,hV,action⟩ := twisted_period_confinement g h d hd S₀ size speed H₀ H₁ coupling
  refine ⟨R,hR,V,hV,?_⟩
  obtain ⟨res⟩ := hessian_resolution_of_weak_eigen g h₀ 0 1
    (fun e _ he => weakEigen_smooth_rep g 0 _ 1 e h₀ he)
  intro x β α hα la ba src cx initial rows lip force pure point flow
  obtain ⟨u,z,vu,cu,_,cs,scalar,velocity⟩ := smooth_twisted_solution g h res d β src hα cx (fun t => (rows t).1) flow
  have div (t : ℝ) := divergence_of_action_row g h (u t) (by rw [vu]; exact (rows t).2)
  have dv (t : ℝ) : |deriv α t| ≤ (H₁:ℝ) := by
    simpa only [Real.norm_eq_abs] using ((hα.differentiable (by simp) t).hasDerivAt.le_of_lipschitz la)
  have su := spin u z β α hα ba dv cu cs scalar pure point velocity
  obtain ⟨D,hD⟩ := initial
  have individual : ∃ b, ∀ t, ∃ w, referenceHessian g w = 0 ∧ ‖abelianPart g (u t)-w‖ ≤ b := by
    refine ⟨D,fun t => ⟨0,map_zero _,?_⟩⟩
    rw [sub_zero]
    apply (abelianPart_norm_le g _).trans
    apply le_trans _ (hD t)
    rw [←vu t]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [GraphHilbert.completed_norm_sq,GraphHilbert.inclusion_testGraph,Completion.norm_coe]
    linarith only [sq_nonneg ‖GraphHilbert.action A (K (u t))‖]
  constructor
  · intro t s hs
    obtain ⟨_,_,_,_,_,_,work⟩ := action u z β α cu lip force la ba pure scalar div su velocity individual t
    simpa only [vu] using work s hs
  · intro t v ve hv
    have uv : u t = v := (Completion.coe_injective _).comp (GraphHilbert.value A).symm.injective ((vu t).trans ve.symm)
    rw [←uv] at hv
    simpa only [vu] using graph u z β α cu lip force la ba scalar div su velocity individual t hv

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CorrectedInterior
