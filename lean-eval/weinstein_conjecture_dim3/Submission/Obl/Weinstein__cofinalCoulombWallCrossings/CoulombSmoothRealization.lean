-- Adapted from this LOT tree, o070/x0183 at fb27250, CoulombSmoothRealization.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, CoulombSmoothRealization.lean.
-- Adapted from this LOT tree, o060/x0157 at 4be6663, CoulombSmoothRealization.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CoulombSpatialRegularity

/-! # Smooth pointwise realization of the corrected continuum Coulomb path -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior
open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers (SmoothLift)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (reference_solves scalarBlock onSmooth)
open Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SpatialFiberMaps
open Set Function MeasureTheory UniformSpace HessianGradient
open scoped Manifold ContDiff GraphHilbert VariationHilbert Topology ENNReal NNReal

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
local notation "U" => ShiftedHessian.inverse g h₀ 0 1
local notation "G" => ShiftedHessian.graphInverse g h₀ 0 1
local notation "P" => powerMap g h₀ 0 1 0 spatialRows
local notation "Z" => powerMap g h₀ 0 1 0 scalarBlock
local notation "S" => onSmooth g scalarBlock
local notation "Q" => graphBilinear g h₀ 0 1 quadraticFiber
local notation "σ" => GaugePrimitive.phaseMap g h₀ 0 1
local notation "B" => exactProjection g

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private def phaseProduct (z u : Domain g) : Domain g :=
  testProduct g ((fiberEquiv.symm.toContinuousLinearMap.postcomp Variation).comp GaugePrimitive.phaseFiber) z u

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] [BorelSpace M] in
private theorem phaseProduct_rows (z u : Domain g) (p : M) :
    field g (phaseProduct g z u) p =
      (0,(field g z p).2.2 • (Complex.I • (field g u p).2.1),0) := by
  change fiberEquiv.symm (GaugePrimitive.phaseFiber _ _) = _
  rw [GaugePrimitive.phaseFiber_apply,fiberEquiv.symm_apply_apply]

private theorem phaseProduct_measured (z u : Domain g) :
    smoothAsLp g (phaseProduct g (GaugePrimitive.basedPart g h₀ 0 1 (S z)) u) =
      σ (smoothAsL4 g u) (smoothAsLp g (A (S z))) := by
  apply Lp.ext
  filter_upwards [smoothAsLp_ae g (phaseProduct g (GaugePrimitive.basedPart g h₀ 0 1 (S z)) u),
    GaugePrimitive.phaseMap_test_action g h₀ 0 1 (S z) u] with y hx hz
  rw [hx,phaseProduct_rows,hz]

variable [ConnectedSpace M]

set_option maxHeartbeats 650000 in
/-- A continuous strong solution on the Coulomb complement has an actual
smooth spacetime field and a smooth based scalar satisfying the pointwise
physical equation. The external field can be any smooth family with lifts
in all shifted spatial graph domains. -/
theorem smooth_based_solution (res : DiscreteSpectral.Resolution A) {x : ℝ → X}
    (β : ℝ → Domain g) (src : ∀ k, SmoothLift G k (fun t => K (β t)))
    (cx : Continuous x) (sp : ∀ t, P (x t) = x t)
    (flow : ∀ t, let f := Q (x t) (x t)+smoothAsLp g (β t)
      HasDerivAt (fun s => J (x s)) (-(T (x t)+(f-B f-σ (L (x t)) (B f)))) t) :
    ∃ u z : ℝ → Domain g, (∀ t, K (u t) = x t) ∧
      TimePath.Smooth I (fun p : ℝ × M => field g (u p.1) p.2) ∧
      TimePath.Smooth I (fun p : ℝ × M => field g (z p.1) p.2) ∧
      TimePath.Smooth I (fun p : ℝ × M =>
        (field g (GaugePrimitive.basedPart g h₀ 0 1 (S (z p.1))) p.2).2.2) ∧
      (∀ t p, (field g (u t) p).2.2 = 0) ∧
      (∀ t, smoothAsLp g (A (S (z t))) = -B (Q (x t) (x t)+smoothAsLp g (β t))) ∧
      ∀ t p, HasDerivAt (fun s => field g (u s) p) (basedVelocity g h (u t) (z t) (β t) p) t := by
  let p (t : ℝ) := K (β t)
  let raw (t : ℝ) := Q (x t) (x t)+smoothAsLp g (β t)
  let pp := scalarPotential g h
  let w (t : ℝ) := augmentedField g h (x t) (J (p t))
  have emb (v : Domain g) : J (K v) = smoothAsLp g v := (graphValue_test g h₀ 0 1 v).trans (physicalEquiv_coe g v)
  have act (v : Domain g) : T (K v) = smoothAsLp g (A v) := (graphAction_test g h₀ 0 1 v).trans (physicalEquiv_coe g _)
  have inj : Injective K := (Completion.coe_injective _).comp (GraphHilbert.value A).symm.injective
  have cp : ContDiff ℝ ∞ p := (src 0).smooth
  have inc (t : ℝ) : J (p t) = smoothAsLp g (β t) := emb _
  have cβ : ContDiff ℝ ∞ (fun t => smoothAsLp g (β t)) := (funext inc : J ∘ p = _) ▸ ((J).contDiff.comp cp)
  have sx := corrected_graph_time g h res cx cβ flow
  have lifts (k : ℕ) : SmoothLift G k w := augmented_spatial_lifts g h sx cp src sp
    (fun t => by simpa only [inc] using (show HasDerivAt _ (-(T (x t)+
      ((Q (x t) (x t)+smoothAsLp g (β t))-B (raw t)-σ (L (x t)) (B (raw t))))) t from flow t)) k
  have rowlift (F : Variation →L[ℝ] Variation) (k : ℕ) :
      SmoothLift G k (fun t => powerMap g h₀ 0 1 0 F (w t)) := by
    obtain ⟨d,cd,hd⟩ := lifts k
    exact ⟨fun t => powerMap g h₀ 0 1 k F (d t),(powerMap g h₀ 0 1 k F).contDiff.comp cd,fun t =>
      (powerMap_commute g h₀ 0 1 k F (d t)).trans (congrArg _ (hd t))⟩
  have px (t : ℝ) : P (w t) = x t := augmented_spatial g h _ _ (sp t)
  have sz (t : ℝ) : Z (w t) = -pp (B (raw t)) := by
    have eq := spatial_graph_split g h (w t)
    rw [px] at eq
    change x t = x t-pp (B (Q (x t) (x t)+J (p t)))-Z (w t) at eq
    rw [inc] at eq
    change x t = x t-pp (B (raw t))-Z (w t) at eq
    linear_combination (norm := abel) eq
  have lx (k : ℕ) : SmoothLift G k x := funext px ▸ rowlift spatialRows k
  obtain ⟨u,hu,us,du⟩ := SpatialTimePowers.joint_core g h₀ 0 1 lx
  obtain ⟨z,hz,zs,_⟩ := SpatialTimePowers.joint_core g h₀ 0 1 (rowlift scalarBlock)
  have vu (t : ℝ) : K (u 0 t) = x t := by simpa only [iteratedDeriv_zero] using hu 0 t
  have vu' (t : ℝ) : K (u 1 t) = deriv x t := by simpa only [iteratedDeriv_one] using hu 1 t
  have vz (t : ℝ) : K (z 0 t) = -pp (B (raw t)) := (by
    simpa only [iteratedDeriv_zero] using hz 0 t : K (z 0 t) = Z (w t)).trans (sz t)
  have col (t : ℝ) : smoothAsLp g (A (S (z 0 t))) = -B (raw t) := by
    have ek : K (S (z 0 t)) = Z (K (z 0 t)) := (powerMap_test g h₀ 0 1 0 scalarBlock _).symm
    rw [←act,ek,vz,map_neg]
    change T (-(Z (Z (U (B (raw t)))))) = _
    rw [scalar_graph_idem,map_neg]
    exact congrArg Neg.neg (scalarPotential_action g h (raw t))
  have based (t : ℝ) : S (GaugePrimitive.basedPart g h₀ 0 1 (S (z 0 t))) = z 0 t := by
    apply inj
    rw [←scalarPotential_test,col,map_neg,vz]
  have bs : TimePath.Smooth I (fun q : ℝ × M =>
      (field g (GaugePrimitive.basedPart g h₀ 0 1 (S (z 0 q.1))) q.2).2.2) := by
    have eq (q : ℝ × M) := congrArg (fun v => (field g v q.2).2.2) (based q.1)
    exact (funext eq).symm ▸ gaugePart.contDiff.contMDiff.comp (zs 0)
  refine ⟨u 0,z 0,vu,us 0,zs 0,bs,?_,col,?_⟩
  · intro t y
    have e : onSmooth g spatialRows (u 0 t) = u 0 t := inj <| calc
      K (onSmooth g spatialRows (u 0 t)) = P (K (u 0 t)) := (powerMap_test g h₀ 0 1 0 spatialRows _).symm
      _ = K (u 0 t) := by rw [vu,sp]
    have v := congrArg (fun n => (field g n y).2.2) e
    change (field g (u 0 t) y).2.2-(field g (u 0 t) y).2.2 = _ at v
    exact v.symm.trans (sub_self _)
  intro t y
  let c := GaugePrimitive.basedPart g h₀ 0 1 (S (z 0 t))
  let b := u 0 t
  let V := -(A b+(quadraticDomain g b+β t)+A (S (z 0 t))+phaseProduct g c b)
  have q : smoothAsLp g (quadraticDomain g b) = Q (x t) (x t) := by
    rw [←vu t]
    exact SpatialTimePowers.quadratic_measured g h₀ 0 1 b b
  have ph : smoothAsLp g (phaseProduct g c b) = -σ (L (x t)) (B (raw t)) := by
    rw [show smoothAsLp g (phaseProduct g c b) = _ from phaseProduct_measured g h (z 0 t) b,
      col,←graphL4_test g h₀ 0 1 b,show K b = x t from vu t,map_neg]
  have eqv : smoothAsLp g (u 1 t) = smoothAsLp g V := by
    have v := ((J).hasFDerivAt.comp_hasDerivAt t ((contDiff_infty_iff_deriv.mp sx).1 t).hasDerivAt).unique (flow t)
    have jac : smoothAsLp g (u 1 t) = J (deriv x t) := (emb _).symm.trans (congrArg J (vu' t))
    rw [jac,v]
    change -(T (x t)+(raw t-B (raw t)-σ (L (x t)) (B (raw t)))) = _
    have ab : smoothAsLp g (A b) = T (x t) := (act b).symm.trans (congrArg T (vu t))
    simp only [V,map_neg,map_add,q,col,ph,ab]
    dsimp only [raw]
    abel
  have v := congrArg (fun d => field g d y) (ShiftedHessian.measured_core_injective g eqv)
  apply (du 0 t y).congr_deriv
  exact v.trans (by
    change -(field g (A b) y+(field g (quadraticDomain g b) y+field g (β t) y)+field g (A (S (z 0 t))) y+
      field g (phaseProduct g c b) y) = _
    rw [phaseProduct_rows]
    rfl)

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedInterior
