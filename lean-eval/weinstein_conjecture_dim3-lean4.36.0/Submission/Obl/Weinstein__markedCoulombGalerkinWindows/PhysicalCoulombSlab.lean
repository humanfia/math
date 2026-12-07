-- Adapted from this LOT tree, o070/x0171 at deb4397, PhysicalCoulombSlab.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, PhysicalCoulombSlab.lean.
-- Adapted from this LOT tree, o060/x0157 at f64f0df, PhysicalCoulombSlab.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedSlab
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GaugePrimitive
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.PhysicalSource

/-! # Interior graph confinement from physical field and spinor bounds -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open MeasureTheory SpectralBands HessianGradient
open scoped Manifold ContDiff NNReal ENNReal GraphHilbert VariationHilbert

private theorem phase_fiber_bound (v w : Variation) :
    ‖GaugePrimitive.phaseFiber v w‖ ≤ ‖GaugePrimitive.phaseFiber‖*‖w.2.1‖*‖fiberEquiv v‖ := by
  let z : Variation := (0,w.2.1,0)
  have h : GaugePrimitive.phaseFiber v w = GaugePrimitive.phaseFiber v z := by
    rw [GaugePrimitive.phaseFiber_apply,GaugePrimitive.phaseFiber_apply]
  have hz : ‖z‖ = ‖w.2.1‖ := by simp [z,Prod.norm_def]
  have hv : ‖v‖ ≤ ‖fiberEquiv v‖ :=
    le_of_sq_le_sq ((norm_sq_le_metric v).trans_eq (physical_norm_sq v).symm) (norm_nonneg _)
  rw [h,← hz]
  calc
    _ ≤ ‖GaugePrimitive.phaseFiber v‖ * ‖z‖ := (GaugePrimitive.phaseFiber v).le_opNorm _
    _ ≤ (‖GaugePrimitive.phaseFiber‖*‖fiberEquiv v‖)*‖z‖ := by
      exact mul_le_mul_of_nonneg_right ((GaugePrimitive.phaseFiber.le_opNorm v).trans
        (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r τ : ℝ)

local notation "A" => operator g hu r τ
local notation "J" => graphValue g hu r τ
local notation "L" => graphL4 g hu r τ
local notation "U" => ShiftedHessian.inverse g hu r τ
local notation "σ" => GaugePrimitive.phaseMap g hu r τ

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have h : (4:ℝ≥0)⁻¹+4⁻¹=2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add,ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num),ENNReal.coe_ofNat] using congrArg (fun v : ℝ≥0 => (v:ℝ≥0∞)) h

/-- A pointwise spinor bound gives an operator bound on the continuum gauge
phase. The connection is unrestricted. -/
theorem phase_norm (w : Lp Variation 4 g.vol) (S : ℝ≥0)
    (spin : ∀ᵐ x ∂g.vol, ‖(w x).2.1‖ ≤ S) :
    ‖σ w‖ ≤ ‖GaugePrimitive.phaseFiber‖ * S * ‖(J).comp (U).toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  have prod : (fun x => (σ w y) x) =ᵐ[g.vol] fun x => GaugePrimitive.phaseFiber (L (U y) x) (w x) :=
    GaugePrimitive.phaseFiber.coeFn_holder (r := 2) (L (U y)) w
  have phys : ‖σ w y‖ ≤ (‖GaugePrimitive.phaseFiber‖*(S:ℝ))*‖J (U y)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [prod,PhysicalSource.graph_field_ae g hu r τ (U y),spin] with x hp hv hs
    rw [hp,hv]
    exact (phase_fiber_bound _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (norm_nonneg GaugePrimitive.phaseFiber)) (norm_nonneg _))
  apply phys.trans
  rw [mul_assoc (‖GaugePrimitive.phaseFiber‖ * (S:ℝ))]
  exact mul_le_mul_of_nonneg_left (((J).comp (U).toContinuousLinearMap).le_opNorm y) (by positivity)

/-- The actual corrected Coulomb vector field is confined in graph norm at
the center of a normalized slab. Only the L² field and external source, its
time modulus, and the pointwise spinor enter the estimate. -/
theorem physical_graph_bound (b : DiscreteSpectral.Resolution A)
    (C D : ℕ → SectionL2 g →L[ℝ] SectionL2 g) (hc : ∀ n, ‖C n‖ ≤ 1) (hd : ∀ n, ‖D n‖ ≤ 1)
    (S N K : ℝ≥0) :
    ∃ R : ℝ, ∀ (n : ℕ) (v : ℝ → GraphHilbert.Space A) (p f : ℝ → SectionL2 g),
      Continuous v → Continuous f → LipschitzWith K p →
      (∀ t, |t| ≤ 1 → f t = CoulombForcing.lower (C n) (D n) (σ (L (v t)))
        (graphBilinear g hu r τ quadraticFiber (v t) (v t)+p t)) →
      (∀ t, HasDerivAt (fun s => J (v s)) (-(graphAction g hu r τ (v t)+f t)) t) →
      (∀ t, |t| ≤ 1 → ‖J (v t)‖ ≤ N ∧ ‖p t‖ ≤ N ∧
        ∀ᵐ x ∂g.vol, ‖(L (v t) x).2.1‖ ≤ S) → ‖v 0‖ ≤ R := by
  let M₀ : ℝ≥0 := ⟨‖quadraticFiber‖*S*N+N,by positivity⟩
  let S₀ : ℝ≥0 := ⟨‖GaugePrimitive.phaseFiber‖*S*‖(J).comp (U).toContinuousLinearMap‖,by positivity⟩
  obtain ⟨I₀,hI,interp⟩ := MonopoleCompact.graph_interpolation g hu r τ
  obtain ⟨R,est⟩ := corrected_graph_bound b (physicalEquiv g) (operator_symmetric g hu r τ) L hI interp
    (quadraticFiber.holderL g.vol 4 4 2) σ C D hc hd S₀ M₀ K
  refine ⟨R,?_⟩
  intro n v p f cv cf lip source flow bound
  apply est n v p f cv cf lip source flow
  intro t ht
  obtain ⟨val,ext,spin⟩ := bound t ht
  refine ⟨val.trans (le_add_of_nonneg_left (by positivity)),phase_norm g hu r τ _ S spin,?_⟩
  apply (norm_add_le _ _).trans
  apply add_le_add _ ext
  exact (PhysicalSource.quadratic_bound g hu r τ (v t) spin).trans
    (mul_le_mul_of_nonneg_left val (by positivity))

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior
