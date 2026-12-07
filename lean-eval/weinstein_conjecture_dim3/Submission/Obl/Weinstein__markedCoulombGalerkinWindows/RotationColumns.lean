-- Adapted from this LOT tree, o070/x0171 at deb4397, RotationColumns.lean.
-- Adapted from this LOT tree, o063/935a6ef at 935a6ef, RotationColumns.lean.
-- Adapted from this LOT tree, o060/x0156 at 8f62d8d, RotationColumns.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.TrialCircle
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.PhysicalTrialDynamics

/-! # Covariance of the physical gradient and the based gauge columns -/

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
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local notation "D" => CoulombGrading.reference g
local notation "S" => onSmooth g scalarBlock
local notation "h₀" => And.left (reference_solves g h)
local notation "g₀" => And.left (reference_solves g 0)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)
local notation "F" => physicalEquiv g
local notation "C" => spatialSpace D S
local notation "X" => exactSpace D S
local notation "j" => spatialInclusion D S F

private theorem rotate_pair {z : ℂ} (hz : z*star z = 1) (v w : Variation) :
    variationPair (changeVariation z v) (changeVariation z w) = variationPair v w := by
  simp only [changeVariation_apply,variationPair,realPair_unit_phase hz]

theorem rotation_residual (z : ℂ) (hz : z*star z = 1) (d : Domain g) (hs : S d = 0) (s : ℝ) (x : M) :
    sliceResidual g (u := referenceConfig g h) 0 (field g (spinRotation g z d)) s x =
      changeVariation z (sliceResidual g (u := referenceConfig g h) 0 (field g d) s x) := by
  rw [CoulombAction.spatial_residual_rows g h _ (no_scalar g ((scalar_spinRotation g z d).trans hs)),
    CoulombAction.spatial_residual_rows g h d (no_scalar g hs),changeVariation_apply]
  apply Prod.ext
  · funext i
    change _ - moment i (z • (field g d x).2.1) / 2 + _ = _
    rw [moment_unit_phase hz]
    rfl
  · apply Prod.ext
    · let pot : M → Fin 3 → ℝ := fun y k => g.frame.components h y k + (field g d y).1 k
      change g.frame.dirac pot (fun y => z • (field g d y).2.1) x =
        z • g.frame.dirac pot (fun y => (field g d y).2.1) x
      exact ContactSpinConnection.dirac_complex_smul g.frame pot
        (spinPart.contDiff.contMDiff.comp (field_smooth g d)) z x
    · rfl

private theorem rotate_of_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (U : V ≃ₗᵢ[ℝ] V) {x y : V} (hxy : ∀ w, ⟪y,U w⟫ = ⟪x,w⟫) : y = U x := by
  apply ext_inner_right ℝ
  intro v
  obtain ⟨w,rfl⟩ := U.surjective v
  exact (hxy w).trans (U.inner_map_map x w).symm

theorem physicalGradient_rotate (n : ℕ) (z : ℂ) (hz : z*star z = 1) (s : ℝ) (d : C n) :
    let U := trialCircle g n z hz
    physicalGradient g h n (s,U d) = U (physicalGradient g h n (s,d)) := by
  apply rotate_of_pair
  intro w
  let U := trialCircle g n z hz
  change ⟪(j n).adjoint (monopoleResidual g h₀ 0 (G (spinRotation g z d.val),s)),U w⟫ =
    ⟪(j n).adjoint (monopoleResidual g h₀ 0 (G d.val,s)),w⟫
  rw [(j n).adjoint_inner_left,(j n).adjoint_inner_left,
    show j n (U w) = smoothAsLp g (spinRotation g z w.val) from physicalEquiv_coe g _,
    show j n w = smoothAsLp g w.val from physicalEquiv_coe g _,
    CoulombAction.residual_test_pair,CoulombAction.residual_test_pair]
  apply integral_congr_ae (.of_forall fun x => ?_)
  rw [rotation_residual g h z hz d.val ((mem_spatialSpace ..).mp d.property).2.1]
  exact rotate_pair hz _ _

theorem phaseTest_rotate (z : ℂ) (b d : Domain g) : CoulombAction.phaseTest g b (spinRotation g z d) =
    spinRotation g z (CoulombAction.phaseTest g b d) := by
  apply field_injective g
  funext x
  simp only [spinRotation_field,CoulombAction.phaseTest_field]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact (congrArg (fun w : Spinor => (field g b x).2.2 • w) (smul_comm Complex.I z _)).trans
    (smul_comm (field g b x).2.2 z _)

private theorem phase_pair (n : ℕ) (d : C n) (w : C n) (y : X n) (v : Domain g) (hy : (D).op v = y.val) :
    ⟪trialPhaseOperator g n d y,w⟫ = ⟪CoulombAction.phaseTest g (GaugePrimitive.basedPart g g₀ 0 1 v) d.val,w.val⟫ := by
  change ⟪(j n).adjoint (trialPhase g n d.val y),w⟫ = _
  rw [(j n).adjoint_inner_left,phase_primitive_test g n d.val v y hy,← physicalEquiv_coe]
  change ⟪F (_ : L2 g),F (w.val : L2 g)⟫ = _
  rw [(F).inner_map_map,Completion.inner_coe]

theorem trialPhaseOperator_rotate (n : ℕ) (z : ℂ) (hz : z*star z = 1) (d : C n) (y : X n) :
    let U := trialCircle g n z hz
    trialPhaseOperator g n (U d) y = U (trialPhaseOperator g n d y) := by
  apply rotate_of_pair
  intro w
  obtain ⟨v,_,hy⟩ := y.property
  rw [phase_pair g n _ _ y v hy,phase_pair g n _ _ y v hy]
  let b := GaugePrimitive.basedPart g g₀ 0 1 v
  change ⟪CoulombAction.phaseTest g b (spinRotation g z d.val),spinRotation g z w.val⟫ = _
  rw [phaseTest_rotate,spinRotation_inner g z hz]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
