-- Adapted from this LOT tree, o070/x0183 at fb27250, PowerLimit.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, PowerLimit.lean.
-- Adapted from this LOT tree, o060/x0156 at 36a9027, PowerLimit.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.ForcedAction
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.HigherGraph
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.PhysicalGain

/-! # The contact work depends continuously on the physical field -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity (couplingTest)
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__expandingSlabGainApproximation
open VariationHilbert ReferenceFlow HessianGradient SpectralBands MeasureTheory Set Filter
open scoped Manifold ContDiff Interval Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The curl in the observed work can be moved to the adapted contact form.
The resulting spatial test is a single fixed physical Hilbert vector. -/
theorem power_test {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {F : ℝ × M → Variation}
    (hF : TimePath.Smooth I F) (t : ℝ) :
    contactPower g ρ (fun z => (F z).1) t =
      deriv ρ t * ⟪smoothAsLp g (couplingTest g),KineticTests.path g hF t⟫ := by
  let _ : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let B := fun z => (F z).1
  have hB : PhysicalGain.Smooth (I := I) B := formPart.contDiff.contMDiff.comp hF
  unfold contactPower
  rw [← integral_const_mul,PhysicalGain.contact_test g hρ hB,PhysicalGain.inner_row,
    KineticTests.at_slice,KineticTests.inner_measured,inner_eq]
  unfold l2Pair
  rw [← integral_const_mul]
  apply integral_congr_ae (.of_forall fun x => ?_)
  change (∑ j, (deriv ρ t*g.frame.components a x j)*(F (t,x)).1 j) =
    deriv ρ t * fiberPair (g.frame.components a x,0,0) (F (t,x))
  simp [fiberPair_apply,variationPair,realPair,Finset.mul_sum,mul_assoc]

/-- Work on each finite interval converges in the same local L² topology as the
based fields. -/
theorem power_limit {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {F : ℕ → ℝ × M → Variation}
    {W : ℝ × M → Variation} (hF : ∀ n, TimePath.Smooth I (F n)) (hW : TimePath.Smooth I W)
    (hc : Tendsto (fun n => KineticTests.path g (hF n)) atTop (𝓝 (KineticTests.path g hW))) (s t : ℝ) :
    Tendsto (fun n => ∫ u in s..t, contactPower g ρ (fun z => (F n z).1) u) atTop
      (𝓝 (∫ u in s..t, contactPower g ρ (fun z => (W z).1) u)) := by
  let v := smoothAsLp g (couplingTest g)
  have cont : Continuous (fun y : C(ℝ,SectionL2 g) => ∫ u in s..t, deriv ρ u * ⟪v,y u⟫) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((hρ.continuous_deriv (by simp)).comp continuous_snd).mul (continuous_const.inner (𝕜 := ℝ) continuous_eval)) s t
  simp_rw [power_test g hρ (hF _),power_test g hρ hW]
  exact (cont.tendsto _).comp hc

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings
