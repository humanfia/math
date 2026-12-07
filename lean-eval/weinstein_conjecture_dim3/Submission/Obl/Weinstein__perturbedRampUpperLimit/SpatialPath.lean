import Submission.Obl.Weinstein__perturbedRampUpperLimit.TimePath
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianEnergy

/-! # The reference spatial operator on a smooth time-dependent field -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.TimePath

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open VariationHilbert SpectralBands HessianGradient
open scoped Manifold ContDiff
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Frame I M)

theorem smooth_space_deriv {U : ℝ × M → V} (hU : Smooth I U) (j : Fin 3) :
    Smooth I (fun p : ℝ × M => f.deriv j (fun y => U (p.1,y)) p.2) := by
  intro p
  apply Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry.frame_deriv_parameter f
    (F := fun z y => U (z.1,y)) (q := Prod.snd) _ contMDiffAt_snd j
  exact (hU.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)) _

variable [FiniteDimensional ℝ E]

theorem smooth_curl {B : ℝ × M → Fin 3 → ℝ} (hB : Smooth I B) :
    Smooth I (fun p : ℝ × M => f.curl (fun y => B (p.1,y)) p.2) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hc := contMDiff_pi_module_iff.mp hB
  apply contMDiff_pi_module_iff.mpr
  intro j
  exact ((smooth_space_deriv f (hc (j+2)) (j+1)).sub (smooth_space_deriv f (hc (j+1)) (j+2))).sub
    (ContMDiff.sum fun k _ => ((frame_bracket_smooth f _ _ k).comp contMDiff_snd).mul (hc k))

theorem smooth_divergence {B : ℝ × M → Fin 3 → ℝ} (hB : Smooth I B) :
    Smooth I (fun p : ℝ × M => f.divergence (fun y => B (p.1,y)) p.2) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hc := contMDiff_pi_module_iff.mp hB
  exact ContMDiff.sum fun j _ => (smooth_space_deriv f (hc j) j).sub (ContMDiff.sum fun k _ =>
    ((ChartAxes.smooth_christoffel f j j k).comp contMDiff_snd).mul (hc k))

theorem smooth_dirac {B : ℝ × M → Fin 3 → ℝ} {S : ℝ × M → Spinor}
    (hB : Smooth I B) (hS : Smooth I S) :
    Smooth I (fun p : ℝ × M => f.dirac (fun y => B (p.1,y)) (fun y => S (p.1,y)) p.2) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hc := contMDiff_pi_module_iff.mp hB
  have cl (i : Fin 3) {F : ℝ × M → Spinor} (h : Smooth I F) : Smooth I (fun z => cliff i (F z)) := by
    simp_rw [← cliffL_apply]
    exact ((cliffL i).restrictScalars ℝ).contDiff.contMDiff.comp h
  apply ContMDiff.sum
  intro j _
  apply cl
  apply ContMDiff.add
  · apply (smooth_space_deriv f hS j).add
    exact (ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)).isBoundedBilinearMap.contDiff.contMDiff.comp
      ((imagCoeff.contDiff.contMDiff.comp (hc j)).prodMk_space hS)
  · exact ContMDiff.sum fun k _ => ContMDiff.sum fun l _ =>
      (((ChartAxes.smooth_christoffel f j k l).comp contMDiff_snd).div_const 4).smul (cl k (cl l hS))

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)

local notation "A" => operator g hu 0 0

omit [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Smoothness on the product gives smooth physical paths after applying the
unbounded reference Hessian to each slice. -/
theorem smooth_action {F : ℝ × M → Variation} (hF : Smooth I F) :
    Smooth I (fun p : ℝ × M => field g (A (sectionAt g hF p.1)) p.2) := by
  have hval (t x) : field g (sectionAt g hF t) x = F (t,x) := rfl
  simp_rw [operator_field,hessian_at_zero,hval]
  have hB : Smooth I (fun p => (F p).1) := formPart.contDiff.contMDiff.comp hF
  have hS : Smooth I (fun p => (F p).2.1) := spinPart.contDiff.contMDiff.comp hF
  have hZ : Smooth I (fun p => (F p).2.2) := gaugePart.contDiff.contMDiff.comp hF
  apply ContMDiff.prodMk_space
  · apply contMDiff_pi_module_iff.mpr
    intro j
    exact ((contMDiff_pi_module_iff.mp (smooth_curl g.frame (B := fun p => (F p).1) hB)) j).sub (smooth_space_deriv g.frame hZ j)
  · apply ContMDiff.prodMk_space
    · exact smooth_dirac (I := I) g.frame (B := fun _ _ => (0:ℝ)) (S := fun p => (F p).2.1) contMDiff_const hS
    · exact smooth_divergence g.frame (B := fun p => (F p).1) hB

theorem smooth_action_L2 {F : ℝ × M → Variation} (hF : Smooth I F) :
    ContDiff ℝ ∞ (fun t => (A (sectionAt g hF t) : L2 g)) :=
  smooth_L2 g (smooth_action g hu hF)

end Submission.Obl.Weinstein__perturbedRampUpperLimit.TimePath
