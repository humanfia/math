-- Adapted from this LOT tree, o070/x0182 at febcd2a, NativeGraphCompactness.lean.
-- Adapted from this LOT tree, o060/x0157 at 72e9ad7, NativeGraphCompactness.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.NativeTangent
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombLimitConfinement

/-! # Strong compactness for the native finite Coulomb trial equation -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (reference_solves onSmooth scalarBlock onMeasured)
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open CorrectedInterior SpatialFiberMaps Set Filter UniformSpace MorseIndex MeasureTheory
open scoped Manifold ContDiff Topology GraphHilbert VariationHilbert NNReal ENNReal RealInnerProductSpace
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "F" => physicalEquiv g
local notation "C" => spatialSpace D S
local notation "j" => spatialInclusion D S F
local notation "e" => exactInclusion D S F
local notation "g₀" => And.left (reference_solves g (0 : OneForm I (M := M)))
local notation "A" => operator g g₀ 0 1
local notation "X" => GraphHilbert.Space A
local notation "K" => GraphHilbert.testGraph A
local notation "L" => graphL4 g g₀ 0 1
local notation "J" => graphValue g g₀ 0 1
local notation "T" => graphAction g g₀ 0 1
local notation "B" => exactProjection g
local notation "σ" => GaugePrimitive.phaseMap g g₀ 0 1
local notation "P" => extendedSpatialProjection D S F
local notation "Eₙ" => finiteExactProjection g
local notation "W" => Lp Variation 4 g.vol

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : (exactConnections g).HasOrthogonalProjection := by
  let : CompleteSpace (exactConnections g) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

/-- The graph limit of spatial trials is a scalar-free, co-closed field. -/
theorem native_limit_constraints {ι : Type*} {l : Filter ι} [l.NeBot] (n : ι → ℕ)
    (d : (i : ι) → C (n i)) {x : X} (cv : Tendsto (fun i => K (d i).val) l (𝓝 x)) :
    powerMap g g₀ 0 1 0 spatialRows x = x ∧ onMeasured g scalarBlock (T x) = 0 := by
  apply graph_limit_constraints g 0 cv
  · intro i
    exact no_scalar g ((mem_spatialSpace ..).mp (d i).property).2.1
  · intro i y
    have h := no_scalar g ((mem_spatialSpace ..).mp (d i).property).2.2 y
    change (field g (A (d i).val) y).2.2 = 0 at h
    rwa [CoulombAction.reference_rows] at h

set_option maxHeartbeats 900000 in
/-- Entire native trajectories in a fixed original graph ball converge,
along a subsequence, in graph norm uniformly on every compact time set.
A uniformly disappearing finite Morse velocity is allowed on each trajectory. -/
theorem native_graph_compact_with_error {Z : Type*} [PseudoMetricSpace Z]
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop) (p : ℕ → C(ℝ,Z)) (q : C(ℝ,Z))
    (hp : Tendsto p atTop (𝓝 q)) {d₀ : ℝ≥0} (lp : ∀ n, LipschitzWith d₀ (p n))
    {U : Set Z} (hU : IsCompact U) (inU : ∀ n t, p n t ∈ U)
    (f : C(W × Z,SectionL2 g))
    (lip : ∀ V : Set W, IsCompact V → ∃ l : ℝ≥0, LipschitzOnWith l f (V ×ˢ U))
    (d : (n : ℕ) → ℝ → C (cut n)) {R : ℝ} (hR : 0 ≤ R) (bound : ∀ n t, ‖K (d n t).val‖ ≤ R)
    (raw : ℕ → ℝ → SectionL2 g)
    (hr : ∀ n t, T (K (d n t).val)+f (L (K (d n t).val),p n t) = raw n t)
    (scalarFree : ∀ n t v, ⟪raw n t,smoothAsLp g (S v)⟫ = 0)
    (horizontal : ∀ n t z, ⟪raw n t,e (cut n) z+trialPhase g (cut n) (d n t).val z⟫ = 0)
    (m : (n : ℕ) → ℝ → C (cut n)) (err : ℕ → C(ℝ,SectionL2 g))
    (measure : ∀ n t, j (cut n) (m n t) = err n t)
    (vanish : TendstoUniformly (fun n => ⇑(err n)) (fun _ => 0) atTop)
    {d₁ : ℝ≥0} (lm : ∀ n, LipschitzWith d₁ (err n)) {V₁ : Set (SectionL2 g)}
    (hV : IsCompact V₁) (inV : ∀ n t, err n t ∈ V₁)
    (vel : ∀ n t, HasDerivAt (d n)
      (-(tangent (trialPhaseOperator g (cut n) (d n t)) ((j (cut n)).adjoint (raw n t))+m n t)) t) :
    ∃ (φ : ℕ → ℕ) (v : C(ℝ,X)), StrictMono φ ∧ (∀ t, ‖v t‖ ≤ R) ∧
      (∀ H : Set ℝ, IsCompact H → TendstoUniformlyOn (fun n t => K (d (φ n) t).val) v atTop H) ∧
      (∀ t, powerMap g g₀ 0 1 0 spatialRows (v t) = v t ∧ onMeasured g scalarBlock (T (v t)) = 0) ∧
      ∀ t, let y := f (L (v t),q t)
           HasDerivAt (fun s => J (v s)) (-(T (v t)+(y-B y-σ (L (v t)) (B y)))) t := by
  let x (n : ℕ) (t : ℝ) : X := K (d n t).val
  have action (n : ℕ) (t : ℝ) :
      T (x n t) = j (cut n) ⟨(D).op (d n t).val,reference_spatial_preserved g (cut n) (d n t)⟩ :=
    graphAction_test g g₀ 0 1 _
  have pr (n : ℕ) (t : ℝ) : P (cut n) (T (x n t)) = T (x n t) ∧ Eₙ (cut n) (T (x n t)) = 0 := by
    rw [action]
    exact native_spatial_projection g _ _
  obtain ⟨b,hb,est⟩ := MonopoleCompact.graph_interpolation g g₀ 0 1
  obtain ⟨φ,v,mono,vb,cv,dv⟩ := CorrectedFlowLimit.compact_with_error (D).resolution F (D).symmetric
    (hessian_graph_inclusion_compact g g₀ 0 1) L (MonopoleCompact.graphL4_compact g g₀ 0 1)
    hb est cut hc (fun n => P (cut n)) (fun n => Eₙ (cut n)) (exactConnections g)ᗮ.starProjection B
    (fun n => extended_projection_norm D S F (cut n)) (fun n => finite_exact_norm g (cut n))
    (fun y => (native_projection_limits g y).2.comp hc) (fun y => (native_projection_limits g y).1.comp hc)
    (fun n => extended_projection_target D S F (cut n)) p q hp lp hU inU σ f lip
    x hR bound (fun n t => trial_modes D _ (d n t).property.1)
    (fun n t => (pr n t).1) (fun n t => (pr n t).2) (fun n => finite_exact_self g (cut n))
    (fun n t y => by
      change ⟪T (x n t)+f (L (x n t),p n t),Eₙ (cut n) y+σ (L (x n t)) (Eₙ (cut n) y)⟫ = 0
      rw [hr n t,show L (x n t) = _ from graphL4_test g g₀ 0 1 (d n t).val]
      exact horizontal n t ((e (cut n)).adjoint y))
    err vanish lm hV inV (fun n t => by
      rw [←measure,←trial_target]
      exact ⟨⟨(m n t).val,(m n t).property.1⟩,rfl⟩)
    (fun n t => by
      let i := cut n
      have dval (s : ℝ) : J (x n s) = j i (d n s) := graphValue_test g g₀ 0 1 _
      change HasDerivAt (fun s => J (x n s)) (-(CorrectedFlowLimit.tangent (P i) (Eₙ i)
        (σ (L (x n t))) (T (x n t)+f (L (x n t),p n t))+err n t)) t
      rw [funext dval,hr n t,show L (x n t) = _ from graphL4_test g g₀ 0 1 (d n t).val,
        ←native_tangent g i (d n t) (raw n t) (scalarFree n t),←measure,←map_add,←map_neg]
      exact (j i).hasFDerivAt.comp_hasDerivAt t (vel n t))
  refine ⟨φ,v,mono,vb,cv,fun t => ?_,fun t => ?_⟩
  · exact native_limit_constraints g (cut ∘ φ) (fun n => d (φ n) t)
      ((cv {t} isCompact_singleton).tendsto_at (mem_singleton t))
  · exact (dv t).congr_deriv (congrArg (fun z : SectionL2 g => -(T (v t)+z))
      (continuum_lower g g₀ 0 1 (L (v t)) (f (L (v t),q t))))

set_option maxHeartbeats 900000 in
/-- Entire native trajectories in a fixed original graph ball converge,
along a subsequence, in graph norm uniformly on every compact time set.
The limiting equation retains the exact based scalar and its spinor phase. -/
theorem native_graph_compact {Z : Type*} [PseudoMetricSpace Z]
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop) (p : ℕ → C(ℝ,Z)) (q : C(ℝ,Z))
    (hp : Tendsto p atTop (𝓝 q)) {d₀ : ℝ≥0} (lp : ∀ n, LipschitzWith d₀ (p n))
    {U : Set Z} (hU : IsCompact U) (inU : ∀ n t, p n t ∈ U)
    (f : C(W × Z,SectionL2 g))
    (lip : ∀ V : Set W, IsCompact V → ∃ l : ℝ≥0, LipschitzOnWith l f (V ×ˢ U))
    (d : (n : ℕ) → ℝ → C (cut n)) {R : ℝ} (hR : 0 ≤ R) (bound : ∀ n t, ‖K (d n t).val‖ ≤ R)
    (raw : ℕ → ℝ → SectionL2 g)
    (hr : ∀ n t, T (K (d n t).val)+f (L (K (d n t).val),p n t) = raw n t)
    (scalarFree : ∀ n t v, ⟪raw n t,smoothAsLp g (S v)⟫ = 0)
    (horizontal : ∀ n t z, ⟪raw n t,e (cut n) z+trialPhase g (cut n) (d n t).val z⟫ = 0)
    (vel : ∀ n t, HasDerivAt (d n)
      (-tangent (trialPhaseOperator g (cut n) (d n t)) ((j (cut n)).adjoint (raw n t))) t) :
    ∃ (φ : ℕ → ℕ) (v : C(ℝ,X)), StrictMono φ ∧ (∀ t, ‖v t‖ ≤ R) ∧
      (∀ H : Set ℝ, IsCompact H → TendstoUniformlyOn (fun n t => K (d (φ n) t).val) v atTop H) ∧
      (∀ t, powerMap g g₀ 0 1 0 spatialRows (v t) = v t ∧ onMeasured g scalarBlock (T (v t)) = 0) ∧
      ∀ t, let y := f (L (v t),q t)
           HasDerivAt (fun s => J (v s)) (-(T (v t)+(y-B y-σ (L (v t)) (B y)))) t := by
  apply native_graph_compact_with_error g cut hc p q hp lp hU inU f lip d hR bound raw hr scalarFree horizontal
    (fun _ _ => 0) (fun _ => (0 : C(ℝ,SectionL2 g))) (fun n _ => (j (cut n)).map_zero)
    (Metric.tendstoUniformly_iff.mpr (fun ε he => Eventually.of_forall (fun _ _ => by simpa only [ContinuousMap.zero_apply,dist_self] using he)))
    (d₁ := 0) (fun _ => LipschitzWith.const' (0:SectionL2 g))
    (isCompact_singleton (x := (0:SectionL2 g))) (fun _ _ => mem_singleton _)
  intro n t
  simpa only [add_zero] using vel n t

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombMetric
