-- Adapted from this LOT tree, o060/x0157 at 02b8384, TwistedConfinement.lean.
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.TwistedPointwise
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombRawGraph

/-! # Uniform confinement along variable-background Coulomb ramps -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CorrectedInterior

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (reference_solves onSmooth scalarBlock)
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open ActionConfinement MeasureTheory UniformSpace SpectralBands HessianGradient
open scoped Manifold ContDiff RealInnerProductSpace GraphHilbert VariationHilbert NNReal ENNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "G" => GraphHilbert.testGraph A
local notation "S₀" => onSmooth g scalarBlock

local notation "Q" => testProduct g quadraticVariation

omit [I.Boundaryless] in
private theorem measured_norm (v : Domain g) : ‖smoothAsLp g v‖ = ‖v‖ := by
  rw [←physicalEquiv_coe,LinearIsometryEquiv.norm_map,Completion.norm_coe]

include h in
/-- On an entire interpolated trajectory the varying Dirac term is bounded
in the measured norm solely by the fixed column and the spinor bound. -/
theorem test_twist_bound (u d : Domain g) {S : ℝ}
    (spin : ∀ x, realPair (field g u x).2.1 (field g u x).2.1 ≤ S) :
    ‖Q u d‖ ≤ ‖quadraticFiber‖*Real.sqrt S*‖d‖ := by
  have su : ∀ᵐ x ∂g.vol, ‖(graphL4 g h₀ 0 1 (G u) x).2.1‖ ≤ Real.sqrt S := by
    rw [graphL4_test]
    filter_upwards [smoothAsL4_ae g u] with x hx
    rw [hx]
    exact (spin_norm_le _).trans (by rw [spinPair_value]; exact Real.sqrt_le_sqrt (spin x))
  have m := mixed_spin_bound g h₀ 0 1 (G u) (G d) su
  rw [←SpatialTimePowers.quadratic_measured g h₀ 0 1 u d,measured_norm,graphValue_test,
    LinearIsometryEquiv.norm_map,Completion.norm_coe] at m
  exact m

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]

/-- One static period normalizes every sub-interval of radius one. The
constant is independent of the initial individual bound modulo the kernel. -/
theorem twisted_normalization (d : Domain g) (S : ℝ) (K H₀ : ℝ≥0) :
    ∃ B ≥ (0:ℝ), ∀ (u z β : ℝ → Domain g) (α : ℝ → ℝ),
      TimePath.Smooth I (fun w : ℝ × M => field g (u w.1) w.2) →
      (∀ t, ‖β t‖ ≤ K) → (∀ t, |α t| ≤ H₀) →
      (∀ t x, (field g (u t) x).2.2 = 0) →
      (∀ t x, g.frame.divergence (fun y => (field g (u t) y).1) x = 0) →
      (∀ t x, realPair (field g (u t) x).2.1 (field g (u t) x).2.1 ≤ S) →
      (∀ t x, HasDerivAt (fun s => field g (u s) x) (basedVelocity g h (u t) (z t) (α t • Q (u t) d+β t) x) t) →
      (∃ b, ∀ t, ∃ w, referenceHessian g w = 0 ∧ ‖abelianPart g (u t)-w‖ ≤ b) →
      ∀ t, ∃ (p : periodLattice g) (q : M → ℂ) (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q),
        (∀ x, q x * star (q x) = 1) ∧
        (∀ j x, g.frame.deriv j q x = Complex.I*(p.val.val x j:ℂ)*q x) ∧
          ∀ s, |s-t| ≤ 1 → ‖periodShift g p.val hq (u s)‖ ≤ B := by
  let bound := (H₀:ℝ)*(‖quadraticFiber‖*Real.sqrt S*‖d‖)+K
  have nonneg : 0 ≤ bound := by dsimp [bound]; positivity
  obtain ⟨B,hB,near⟩ := normalized_coulomb g S nonneg
  refine ⟨B,hB,?_⟩
  intro u z β α hu bβ bα scalar div spin ode individual
  let ext (t : ℝ) := α t • Q (u t) d+β t
  have norm (t : ℝ) : ‖ext t‖ ≤ bound := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul (bα t) (test_twist_bound g h (u t) d (spin t)) (norm_nonneg _) H₀.coe_nonneg) (bβ t)
  obtain ⟨f,weak,corr⟩ := weak_coulomb_source g h u z ext hu ode
  exact near u f ext weak scalar div spin norm corr individual

/-- A common raw graph bound on all entire interpolated solutions whose
harmonic coordinate at the center is bounded. Only the initial bound modulo
the abelian kernel may depend on the solution. -/
theorem twisted_raw_graph (d : Domain g) (S : ℝ) (K D H₀ H₁ H₂ : ℝ≥0) :
    ∃ R ≥ (0:ℝ), ∀ (u z β : ℝ → Domain g) (α : ℝ → ℝ),
      TimePath.Smooth I (fun w : ℝ × M => field g (u w.1) w.2) →
      LipschitzWith D (fun t => smoothAsLp g (β t)) → (∀ t, ‖β t‖ ≤ K) →
      LipschitzWith H₁ α → (∀ t, |α t| ≤ H₀) →
      (∀ t x, (field g (u t) x).2.2 = 0) →
      (∀ t x, g.frame.divergence (fun y => (field g (u t) y).1) x = 0) →
      (∀ t x, realPair (field g (u t) x).2.1 (field g (u t) x).2.1 ≤ S) →
      (∀ t x, HasDerivAt (fun s => field g (u s) x) (basedVelocity g h (u t) (z t) (α t • Q (u t) d+β t) x) t) →
      (∃ b, ∀ t, ∃ w, referenceHessian g w = 0 ∧ ‖abelianPart g (u t)-w‖ ≤ b) →
      ∀ t, ‖harmonicCoordinate g (u t)‖ ≤ H₂ → ‖G (u t)‖ ≤ R := by
  obtain ⟨B,_,near⟩ := twisted_normalization g h d S K H₀
  let N : ℝ≥0 := ⟨max (2*B+H₂) K,K.coe_nonneg.trans (le_max_right ..)⟩
  let S₁ : ℝ≥0 := ⟨Real.sqrt S,Real.sqrt_nonneg _⟩
  obtain ⟨R,graph⟩ := pointwise_twisted_graph_bound g h d S₁ N D H₀ H₁
  refine ⟨max R 0,le_max_right ..,?_⟩
  intro u z β α hu lp bp la ba scalar div spin ode individual t lift
  obtain ⟨p,q,hq,unit,_,slab⟩ := near u z β α hu bp ba scalar div spin ode individual t
  have raw := raw_slab_bound g p.val hq unit u t B H₂ lift slab
  apply le_trans (graph u z β α hu lp la ba scalar div ode t ?_) (le_max_left ..)
  intro s hs
  refine ⟨(raw s hs).trans (le_max_left ..),(bp s).trans (le_max_right ..),?_⟩
  intro x
  apply (spin_norm_le _).trans
  rw [spinPair_value]
  exact Real.sqrt_le_sqrt (spin s x)

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CorrectedInterior
