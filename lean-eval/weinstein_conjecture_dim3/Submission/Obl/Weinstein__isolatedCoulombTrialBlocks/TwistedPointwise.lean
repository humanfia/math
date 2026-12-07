-- Adapted from this LOT tree, o060/x0157 at db94754, TwistedPointwise.lean.
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.TwistedMagneticFlow
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.TwistedSlab
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers

/-! # Interior confinement of smooth interpolated Coulomb trajectories -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CorrectedInterior

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (reference_solves onSmooth scalarBlock)
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open MeasureTheory UniformSpace SpectralBands HessianGradient
open scoped Manifold ContDiff RealInnerProductSpace GraphHilbert VariationHilbert NNReal ENNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "G" => GraphHilbert.testGraph A
local notation "J" => graphValue g h₀ 0 1
local notation "T" => graphAction g h₀ 0 1
local notation "L" => graphL4 g h₀ 0 1
local notation "σ" => GaugePrimitive.phaseMap g h₀ 0 1
local notation "S" => onSmooth g scalarBlock

local instance : (exactConnections g).HasOrthogonalProjection := by
  let : CompleteSpace (exactConnections g) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have e : (4:ℝ≥0)⁻¹+4⁻¹=2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add,ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num),ENNReal.coe_ofNat]
    using congrArg (fun v : ℝ≥0 => (v:ℝ≥0∞)) e

local notation "Q" => graphBilinear g h₀ 0 1 quadraticFiber
local notation "B" => exactProjection g
local notation "C" => Submodule.starProjection ((exactConnections g)ᗮ)

/-- The pointwise velocity implies the equation on the Coulomb complement,
also for field-dependent external sources. -/
theorem pointwise_projected_velocity (u z p : ℝ → Domain g)
    (hu : TimePath.Smooth I (fun q : ℝ × M => field g (u q.1) q.2))
    (scalar : ∀ t x, (field g (u t) x).2.2 = 0)
    (div : ∀ t x, g.frame.divergence (fun y => (field g (u t) y).1) x = 0)
    (ode : ∀ t x, HasDerivAt (fun s => field g (u s) x) (basedVelocity g h (u t) (z t) (p t) x) t) :
    ∀ t, HasDerivAt (fun s => J (G (u s)))
      (-(T (G (u t))+CoulombForcing.lower C B (σ (L (G (u t))))
        (Q (G (u t)) (G (u t))+smoothAsLp g (p t)))) t := by
  let inc (t : ℝ) := smoothAsLp g (u t)
  let lin (t : ℝ) := smoothAsLp g (A (u t))
  let raw (t : ℝ) := smoothAsLp g (quadraticDomain g (u t))+smoothAsLp g (p t)
  let col (t : ℝ) := smoothAsLp g (A (S (z t)))
  have eq := projected_velocity g h₀ 0 1 (fun t => smoothAsL4 g (u t)) inc lin raw col
    (fun t => exactProjection_coclosed g _ (div t)) (fun t => exactProjection_reference g h _ (scalar t))
    (fun t => by dsimp only [col]; rw [reference_scalar_column,exact_projection_scalar])
    (strong_coulomb_velocity g h u z p hu ode)
  have iv (t : ℝ) : J (G (u t)) = inc t := (graphValue_test g h₀ 0 1 _).trans (physicalEquiv_coe g _)
  have lv (t : ℝ) : T (G (u t)) = lin t := (graphAction_test g h₀ 0 1 _).trans (physicalEquiv_coe g _)
  have qv (t : ℝ) : Q (G (u t)) (G (u t)) = smoothAsLp g (quadraticDomain g (u t)) :=
    (SpatialTimePowers.quadratic_measured g h₀ 0 1 (u t) (u t)).symm
  intro t
  simp only [iv,lv,qv,graphL4_test]
  exact (eq t).2

/-- Spatially varying based phases and arbitrary ramp centers are allowed.
The Lipschitz assumption concerns only the prescribed magnetic force and
the scalar coefficient of the fixed connection column. -/
theorem pointwise_twisted_graph_bound (d : Domain g) (spinCap fieldCap speed H₀ H₁ : ℝ≥0) :
    ∃ R : ℝ, ∀ (u z β : ℝ → Domain g) (α : ℝ → ℝ),
      TimePath.Smooth I (fun q : ℝ × M => field g (u q.1) q.2) →
      LipschitzWith speed (fun t => smoothAsLp g (β t)) → LipschitzWith H₁ α → (∀ t, |α t| ≤ H₀) →
      (∀ t x, (field g (u t) x).2.2 = 0) →
      (∀ t x, g.frame.divergence (fun y => (field g (u t) y).1) x = 0) →
      (∀ t x, HasDerivAt (fun s => field g (u s) x)
        (basedVelocity g h (u t) (z t) (α t • testProduct g quadraticVariation (u t) d+β t) x) t) →
      ∀ t, (∀ s, |s-t| ≤ 1 → ‖u s‖ ≤ fieldCap ∧ ‖β s‖ ≤ fieldCap ∧
        ∀ x, ‖(field g (u s) x).2.1‖ ≤ spinCap) → ‖G (u t)‖ ≤ R := by
  obtain ⟨b⟩ := hessian_resolution_of_weak_eigen g h₀ 0 1
    (fun e _ he => weakEigen_smooth_rep g 0 _ 1 e h₀ he)
  obtain ⟨R,est⟩ := physical_twisted_graph_bound g h₀ 0 1 b (G d) (fun _ => C) (fun _ => B)
    (fun _ => Submodule.starProjection_norm_le _) (fun _ => Submodule.starProjection_norm_le _)
    spinCap fieldCap speed H₀ H₁
  refine ⟨R,?_⟩
  intro u z β α hu lip lα bα scalar div ode t bd
  let v (s : ℝ) := G (u s)
  let p (s : ℝ) := smoothAsLp g (β s)
  let ext (s : ℝ) := α s • testProduct g quadraticVariation (u s) d+β s
  let raw (s : ℝ) := Q (v s) (v s)+(α s • Q (v s) (G d)+p s)
  let f (s : ℝ) := raw s-B (raw s)-σ (L (v s)) (B (raw s))
  have cv : Continuous v := CylinderField.continuous_testGraph g A u hu.continuous
    (smooth_reference_action g h u hu).continuous
  have cr : Continuous raw := (((Q).continuous.comp cv).clm_apply cv).add
    ((lα.continuous.smul (((Q).continuous.comp cv).clm_apply continuous_const)).add lip.continuous)
  have cf : Continuous f := (cr.sub ((B).continuous.comp cr)).sub
    (((σ).continuous.comp ((L).continuous.comp cv)).clm_apply ((B).continuous.comp cr))
  have value (s : ℝ) : smoothAsLp g (ext s) = α s • Q (v s) (G d)+p s := by
    change smoothAsLp g (_+_) = _
    rw [(smoothAsLp g).map_add,(smoothAsLp g).map_smul,SpatialTimePowers.quadratic_measured g h₀ 0 1]
  have vel := pointwise_projected_velocity g h u z ext hu scalar div ode
  have eq (s : ℝ) : f s = CoulombForcing.lower C B (σ (L (v s))) (raw s) := (continuum_lower g h₀ 0 1 _ _).symm
  let τ (s : ℝ) := s+t
  have cτ : Continuous τ := continuous_id.add continuous_const
  have lp : LipschitzWith speed (fun s => p (τ s)) := fun x y => by
    simpa only [τ,edist_add_right] using lip (τ x) (τ y)
  have la : LipschitzWith H₁ (fun s => α (τ s)) := fun x y => by
    simpa only [τ,edist_add_right] using lα (τ x) (τ y)
  have e := est 0 (fun s => v (τ s)) (fun s => p (τ s)) (fun s => f (τ s)) (fun s => α (τ s))
    (cv.comp cτ) (cf.comp cτ) lp la (fun s _ => bα (τ s)) (fun s _ => eq (τ s)) (fun s => ?_) (fun s hs => ?_)
  · simpa only [τ,zero_add] using e
  · have vs := (vel (τ s)).comp_add_const s t
    rw [value] at vs
    rw [eq]
    exact vs
  · obtain ⟨bf,bp,bs⟩ := bd (τ s) (by simpa only [τ,add_sub_cancel_right] using hs)
    refine ⟨?_,?_,?_⟩
    · change ‖J (G (u (τ s)))‖ ≤ _
      rwa [graphValue_test,LinearIsometryEquiv.norm_map,UniformSpace.Completion.norm_coe]
    · change ‖smoothAsLp g (β (τ s))‖ ≤ _
      rwa [←physicalEquiv_coe,LinearIsometryEquiv.norm_map,UniformSpace.Completion.norm_coe]
    · change ∀ᵐ x ∂g.vol, ‖(L (G (u (τ s))) x).2.1‖ ≤ _
      rw [graphL4_test]
      filter_upwards [smoothAsL4_ae g (u (τ s))] with x hx
      rw [hx]
      exact bs x

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CorrectedInterior
