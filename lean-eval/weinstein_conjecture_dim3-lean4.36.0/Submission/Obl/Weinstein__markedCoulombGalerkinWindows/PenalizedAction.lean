-- Adapted from this LOT tree, o070/x0171 at deb4397, PenalizedAction.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, PenalizedAction.lean.
-- Adapted from this LOT tree, o060/x0156 at 4daffe9, PenalizedAction.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.PhysicalTrialDynamics
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FiniteActionCalculus

/-! # A smooth finite action connecting the reference and the perturbed sample fibers -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction (referenceConfig reference_solves onSmooth scalarBlock)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open MeasureTheory UniformSpace HessianGradient MorseIndex Set
open scoped Manifold ContDiff Topology RealInnerProductSpace Gradient NNReal
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "C" => spatialSpace D S
local notation "h₀" => And.left (reference_solves g h)

def physicalAction (n : ℕ) (z : ℝ × C n) : ℝ :=
  CoulombAction.action g h₀ 0 z.1 (CoulombAction.lift g h₀ 0 (C n) z.2)

theorem smooth_physicalAction (n : ℕ) : ContDiff ℝ ∞ (physicalAction g h n) := by
  unfold physicalAction CoulombAction.action
  exact GalerkinAction.smooth_lift (graphValue g h₀ 0 1) (graphAction g h₀ 0 1)
    (graphBilinear g h₀ 0 1 SpatialCubic.spatialFiber) (couplingColumn g) (CoulombAction.lift g h₀ 0 (C n))

/-- Driver coordinates are the perturbation interpolation, the coupling, and the harmonic coefficient. -/
abbrev Driver := ℝ × ℝ × ℝ

def familyAction (n : ℕ) (q : Driver) (x : C n) : ℝ :=
  (1-q.1)*physicalAction g 0 n (q.2.1,x) + q.1*physicalAction g h n (q.2.1,x) +
    q.2.2*trialHeight g n x

def familyGradient (n : ℕ) (z : Driver × C n) : C n :=
  (1-z.1.1) • physicalGradient g 0 n (z.1.2.1,z.2) + z.1.1 • physicalGradient g h n (z.1.2.1,z.2) +
    z.1.2.2 • harmonicGradient g n z.2

theorem smooth_familyAction (n : ℕ) : ContDiff ℝ ∞ (Function.uncurry (familyAction g h n)) := by
  have ch : ContDiff ℝ ∞ (trialHeight g n) :=
    HarmonicPenalty.smooth_height.comp (trialHarmonic g n).orthogonalProjectionOnto.contDiff
  exact GalerkinAction.smooth_interpolate (smooth_physicalAction g 0 n) (smooth_physicalAction g h n) ch

theorem smooth_familyGradient (n : ℕ) : ContDiff ℝ ∞ (familyGradient g h n) :=
  GalerkinAction.smooth_interpolate (smooth_physicalGradient g 0 n) (smooth_physicalGradient g h n)
    (smooth_harmonic g n)

theorem family_gradient (n : ℕ) (q : Driver) (d : C n) :
    HasGradientAt (familyAction g h n q) (familyGradient g h n (q,d)) d := by
  have g₁ := (physical_trial_gradient g 0 n q.2.1 d).hasFDerivAt.const_mul (1-q.1)
  have g₂ := (physical_trial_gradient g h n q.2.1 d).hasFDerivAt.const_mul q.1
  have g₃ := (gradient_trialHeight g n d).hasFDerivAt.const_mul q.2.2
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (g₁.add g₂).add g₃ using 1
  · rfl
  · ext v
    change ⟪(1-q.1) • physicalGradient g 0 n (q.2.1,d)+q.1 • physicalGradient g h n (q.2.1,d)+
      q.2.2 • harmonicGradient g n d,v⟫ =
      (1-q.1)*⟪physicalGradient g 0 n (q.2.1,d),v⟫ + q.1*⟪physicalGradient g h n (q.2.1,d),v⟫ +
        q.2.2*⟪harmonicGradient g n d,v⟫
    simp only [inner_add_left,real_inner_smul_left]

theorem sampled_gradient (n : ℕ) (s μ : ℝ) (d : C n) :
    familyGradient g h n ((1,s,μ),d) = physicalGradient g h n (s,d)+ μ • harmonicGradient g n d := by
  simp [familyGradient]

/-- The whole penalized physical family, including the connection interpolation,
has a capped evolution over arbitrary compact continuous coefficient paths. -/
theorem physical_family {P : Type*} [TopologicalSpace P] (n : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {U : Set Driver} (hu : IsCompact U) (a : P → Driver) (ρ : P → P → ℝ → Driver)
    (cρ : Continuous (fun z : (P × P) × ℝ => ρ z.1.1 z.1.2 z.2)) (range : ∀ p q t, ρ p q t ∈ U)
    (left : ∀ p q t, t ≤ 0 → ρ p q t = a p) (right : ∀ p q t, 1 ≤ t → ρ p q t = a q)
    (diag : ∀ p t, ρ p p t = a p) :
    let field := downward (trialPhaseOperator g n) (familyGradient g h n)
    Nonempty (RegularizedFlow.DrivenFamily (fun p x => RegularizedFlow.truncated field R hR (a p,x))
      (fun p q t x => RegularizedFlow.truncated field R hR (ρ p q t,x)) 1) :=
  RegularizedFlow.truncated_family (smooth_downward _ (smooth_familyGradient g h n)) hR hu a ρ 1 cρ range left right diag

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
