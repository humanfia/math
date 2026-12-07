-- Adapted from this LOT tree, o070/x0171 at deb4397, PhaseHorizontal.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, PhaseHorizontal.lean.
-- Adapted from this LOT tree, o060/x0156 at 3a0850c, PhaseHorizontal.lean.
-- Adapted from this LOT tree, o058/x0146 at efacffa, PhaseHorizontal.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GaugePrimitive

/-! # Orthogonality of the physical residual to the based measured gauge columns -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GaugePrimitive

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration
open MeasureTheory UniformSpace Set SpectralBands
open scoped Manifold ContDiff Topology GraphHilbert VariationHilbert RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {base : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ base.spinor) (r τ : ℝ)

local notation "A" => operator g hu r τ
local notation "G" => GraphHilbert.testGraph A
local notation "T" => graphAction g hu r τ
local notation "L" => graphL4 g hu r τ
local notation "σ" => phaseMap g hu r τ
local notation "Q" => graphBilinear g hu r τ phaseFiber

theorem phase_test_eq (v w z : Domain g)
    (rows : ∀ y, field g z y = (0,(field g v y).2.2 • (Complex.I • (field g w y).2.1),0)) :
    Q (G v) (G w) = smoothAsLp g z := by
  apply Lp.ext
  filter_upwards [graphBilinear_test g hu r τ phaseFiber v w,smoothAsLp_ae g z] with y hy hz
  rw [hy,hz,rows,phaseFiber_apply]

/-- Any smooth projection commuting with the Hessian square preserves its
kernel, so basing a scalar primitive leaves its exact-connection action fixed. -/
theorem scalar_based_action (S : Domain g →ₗ[ℝ] Domain g) (red : ∀ v, A (A (S v)) = S (A (A v)))
    (v : Domain g) : A (S (basedPart g hu r τ v)) = A (S v) := by
  let k := ShiftedHessian.kernelTest g hu r τ (smoothAsLp g v)
  have hk : A k = 0 := ShiftedHessian.kernelTest_action g hu r τ _
  have hz : A (A (S k)) = 0 := by rw [red,hk,map_zero,map_zero]
  have hs := operator_symmetric g hu r τ (S k) (A (S k))
  change ⟪A (S k), A (S k)⟫ = ⟪S k, A (A (S k))⟫ at hs
  rw [hz,inner_zero_right,real_inner_self_eq_norm_sq,sq_eq_zero_iff,norm_eq_zero] at hs
  change A (S (v-k)) = A (S v)
  rw [map_sub,map_sub,hs,sub_zero]

/-- Convert the smooth infinitesimal gauge identity into the orthogonality
hypothesis for the quotient metric. No choice of a scalar representative is
needed, even if the supplied smooth generator has a nonzero constant part. -/
theorem horizontal (S : Domain g →ₗ[ℝ] Domain g) (idem : ∀ v, S (S v) = S v)
    (red : ∀ v, A (A (S v)) = S (A (A v))) (w : Domain g) (F : SectionL2 g)
    (gauge : ∀ v, ⟪F,smoothAsLp g (A (S v))⟫ + ⟪F,Q (G v) (G w)⟫ = 0) (v : Domain g) :
    ⟪F, smoothAsLp g (A (S v)) + σ (smoothAsL4 g w) (smoothAsLp g (A (S v)))⟫ = 0 := by
  let b := basedPart g hu r τ (S v)
  have based : ShiftedHessian.kernelProjection g hu r τ (graphValue g hu r τ (G b)) = 0 := by
    rw [graphValue_test,physicalEquiv_coe]
    exact basedPart_projection g hu r τ _
  have eq := phaseMap_action g hu r τ (G b) (G w) based
  rw [graphL4_test,graphAction_test,physicalEquiv_coe,show A b = A (S v) from basedPart_action ..] at eq
  have ab : A (S b) = A (S v) := (scalar_based_action g hu r τ S red (S v)).trans (congrArg A (idem v))
  rw [inner_add_right,eq,← ab]
  exact gauge b

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GaugePrimitive
