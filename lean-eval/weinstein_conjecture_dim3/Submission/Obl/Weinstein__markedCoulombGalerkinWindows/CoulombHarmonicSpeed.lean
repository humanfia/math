-- Adapted from this LOT tree, o070/x0171 at deb4397, CoulombHarmonicSpeed.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, CoulombHarmonicSpeed.lean.
-- Adapted from this LOT tree, o060/x0157 at f64f0df, CoulombHarmonicSpeed.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombFieldBound
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.ProjectionSpeed

/-! # Time modulus of the actual harmonic force along a Coulomb trajectory -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open scoped Manifold ContDiff RealInnerProductSpace NNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local notation "Y" => LinearMap.range (harmonicDomain g)
local instance : (Y).HasOrthogonalProjection := by
  let := finite_harmonic g
  let : FiniteDimensional ℝ Y := Module.Finite.range _
  infer_instance

/-- Orthogonal harmonic coordinate in the measured smooth domain. -/
def harmonicCoordinate : Domain g →L[ℝ] Domain g := (Y).starProjection

variable [ConnectedSpace M]

/-- A Coulomb time derivative measured against the harmonic modes has no
linear Hessian contribution. Both the coordinate and the penalty have a
uniform speed controlled by the spinor and external force. -/
theorem harmonic_time_bounds (S : ℝ) (K : ℝ≥0) :
    ∃ D : ℝ≥0, ∀ (u f β : ℝ → Domain g),
      (∀ v t, HasDerivAt (fun s => ⟪v,u s⟫) ⟪v,-referenceHessian g (u t)+f t⟫ t) →
      (∀ t x, (field g (u t) x).2.2 = 0) →
      (∀ t x, g.frame.divergence (fun y => (field g (u t) y).1) x = 0) →
      (∀ t x, realPair (field g (u t) x).2.1 (field g (u t) x).2.1 ≤ S) →
      (∀ t, ‖β t‖ ≤ K) →
      (∀ t, ∃ z : M → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ z ∧ ∀ x,
        field g (abelianPart g (f t)-abelianPart g (-(quadraticDomain g (u t)+β t))) x =
          (fun j => g.frame.deriv j z x,0,0)) →
      LipschitzWith D (fun t => harmonicCoordinate g (u t)) ∧
        ∀ (μ : ℝ → ℝ) (P L : ℝ≥0), LipschitzWith P μ → (∀ t, |μ t| ≤ L) →
          LipschitzWith (P+L*(2*D)) (fun t => μ t • HarmonicPenalty.force (harmonicCoordinate g (u t))) := by
  let D : ℝ≥0 := ⟨Real.sqrt ((S^2/2)*g.vol.real Set.univ)+K,by positivity⟩
  refine ⟨D,?_⟩
  intro u f β vel scalar div spin force corr
  have bound := abelian_contraction g u f (fun t => -(quadraticDomain g (u t)+β t)) vel scalar div corr
  have bd (t : ℝ) : ‖(Y).starProjection (abelianPart g (f t))‖ ≤ D :=
    (((Y).norm_starProjection_apply_le _).trans (bound t)).trans
      (raw_abelian_bound g (u t) (β t) (spin t) (force t))
  have tested (v : Domain g) (hv : v ∈ Y) (t : ℝ) :
      HasDerivAt (fun s => ⟪v,u s⟫) ⟪v,abelianPart g (f t)⟫ t := by
    obtain ⟨b,rfl⟩ := hv
    have h := vel (harmonicDomain g b) t
    rw [inner_add_right,inner_neg_right,← referenceHessian_symmetric g,
      referenceHessian_harmonic,inner_zero_left,neg_zero,zero_add] at h
    rwa [← abelianPart_symmetric g (harmonicDomain g b) (f t)]
  exact ⟨HarmonicForce.projection_speed Y u _ D tested bd,fun μ P L lip coeff =>
    HarmonicForce.ramp_force_speed Y u _ μ D P L tested bd lip coeff⟩

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior
