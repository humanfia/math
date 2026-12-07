-- Adapted from this LOT tree, o070/x0183 at fb27250, CoulombLimitConfinement.lean.
-- Adapted from this LOT tree, o060/98472b2 at 98472b2, CoulombLimitConfinement.lean.
-- Adapted from this LOT tree, o060/x0157 at d119cbe, CoulombLimitConfinement.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombSmoothRealization
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombRawGraph

/-! # Confinement and action bounds for graph limits of finite spatial trials -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior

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
open Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SpatialFiberMaps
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

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [BorelSpace M] [I.Boundaryless] in
private theorem scalar_test_zero (v : Domain g) (hv : ∀ y, (field g v y).2.2 = 0) : S v = 0 := by
  apply field_injective g
  funext y
  exact Prod.ext rfl (Prod.ext rfl (hv y))

/-- The physical and co-closed constraints are closed in graph norm.
This applies directly to a converging sequence of ordinary finite spatial modes. -/
theorem graph_limit_constraints {ι : Type*} {l : Filter ι} [l.NeBot] {v : ι → Domain g} {x : X}
    (hlim : Tendsto (fun i => K (v i)) l (𝓝 x))
    (sp : ∀ i y, (field g (v i) y).2.2 = 0)
    (div : ∀ i y, g.frame.divergence (fun p => (field g (v i) p).1) y = 0) :
    P x = x ∧ F (T x) = 0 := by
  have sval (i : ι) : P (K (v i)) = K (v i) := by
    rw [spatial_graph_split,powerMap_test]
    change K (v i)-K (S (v i)) = K (v i)
    rw [scalar_test_zero g _ (sp i),map_zero,sub_zero]
  have dval (i : ι) : F (T (K (v i))) = 0 := by
    rw [graphAction_test,physicalEquiv_coe,onMeasured_smooth,scalar_test_zero g,map_zero]
    intro y
    rw [CoulombAction.reference_rows,div]
  constructor
  · apply tendsto_nhds_unique (((P).continuous.tendsto _).comp hlim)
    simpa only [Function.comp_def,sval] using hlim
  · apply tendsto_nhds_unique ((((F).continuous.comp (T).continuous).tendsto _).comp hlim)
    simpa only [Function.comp_def,dval] using (tendsto_const_nhds (f := l) (x := (0:SectionL2 g)))

/-- Once a graph limit has its smooth representative, the vanishing
measured scalar action row is exactly the pointwise Coulomb condition. -/
theorem divergence_of_action_row (v : Domain g) (hz : F (T (K v)) = 0) :
    ∀ y, g.frame.divergence (fun p => (field g v p).1) y = 0 := by
  rw [graphAction_test,physicalEquiv_coe,onMeasured_smooth] at hz
  have hS : S (A v) = 0 := ShiftedHessian.measured_core_injective g (hz.trans (smoothAsLp g).map_zero.symm)
  intro y
  have q := congrArg (fun d => (field g d y).2.2) hS
  change (field g (A v) y).2.2 = 0 at q
  rwa [CoulombAction.reference_rows] at q

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]

/-- The cap on the strong graph limit is independent of the a priori radius
used to extract it. The action is controlled everywhere, and the raw graph
norm is controlled whenever the harmonic lift is in the prescribed ball. -/
theorem strong_limit_confinement (forceCap : ℝ) (size speed harmonic coupling : ℝ≥0) :
    ∃ R ≥ (0:ℝ), ∃ V ≥ (0:ℝ), ∀ (x : ℝ → X)
      (β : ℝ → Domain g), (∀ k, SmoothLift G k (fun t => K (β t))) →
      Continuous x → (∃ initial : ℝ, ∀ t, ‖x t‖ ≤ initial) →
      (∀ t, P (x t) = x t ∧ F (T (x t)) = 0) →
      LipschitzWith speed (fun t => smoothAsLp g (β t)) → (∀ t, ‖β t‖ ≤ size) →
      (∀ t y, (field g (β t) y).2.1 = 0) → (∀ t y, ∑ j, |(field g (β t) y).1 j| ≤ forceCap) →
      (∀ t, let f := Q (x t) (x t)+smoothAsLp g (β t)
        HasDerivAt (fun s => J (x s)) (-(T (x t)+(f-B f-σ (L (x t)) (B f)))) t) →
      (∀ t (s : ℝ), |s| ≤ coupling → |CoulombAction.action g h₀ 0 s (x t)| ≤ V) ∧
      ∀ t (v : Domain g), K v = x t → ‖harmonicCoordinate g v‖ ≤ harmonic → ‖x t‖ ≤ R := by
  obtain ⟨S₀,spin⟩ := based_spinor_bound g h forceCap
  obtain ⟨R,hR,graph⟩ := coulomb_raw_graph g h S₀ size speed harmonic
  obtain ⟨_,_,V,hV,action⟩ := coulomb_confinement g h S₀ size speed coupling
  refine ⟨R,hR,V,hV,?_⟩
  obtain ⟨res⟩ := hessian_resolution_of_weak_eigen g h₀ 0 1
    (fun e _ he => weakEigen_smooth_rep g 0 _ 1 e h₀ he)
  intro x β src cx initial rows lip force pure point flow
  obtain ⟨u,z,vu,cu,_,cs,scalar,_,velocity⟩ := smooth_based_solution g h res β src cx (fun t => (rows t).1) flow
  have div (t : ℝ) := divergence_of_action_row g h (u t) (by rw [vu]; exact (rows t).2)
  have su := spin u z β cu cs scalar pure point velocity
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
    obtain ⟨_,_,_,_,_,_,work⟩ := action u z β cu lip force pure scalar div su velocity individual t
    simpa only [vu] using work s hs
  · intro t v ve hv
    have uv : u t = v := (Completion.coe_injective _).comp (GraphHilbert.value A).symm.injective ((vu t).trans ve.symm)
    rw [←uv] at hv
    simpa only [vu] using graph u z β cu lip force scalar div su velocity individual t hv

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior
