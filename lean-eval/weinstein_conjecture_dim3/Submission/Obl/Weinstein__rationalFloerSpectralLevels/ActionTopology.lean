import Submission.Lib.MonopoleCurve
import Submission.Lib.FramedWeitzenbock.SpinorJet
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedVolume
import Submission.Obl.Weinstein__rationalFloerSpectralLevels.GaugeSquare

/-! The unshifted action is continuous on a fixed solution fiber in the uniform topology. -/

noncomputable section
namespace Submission.Obl.Weinstein__rationalFloerSpectralLevels

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleCurve
open Submission.Lib.FramedWeitzenbock (smooth_frame_curl)
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c)

private theorem cont_moment (j : Fin 3) : Continuous (moment j) := by
  have h := ((Submission.Lib.SpinorFrame.cliffL j).continuous).const_smul (-Complex.I)
  have hh : Continuous fun z : Spinor => (-Complex.I) • cliff j z := by
    exact h.congr (fun z => congrArg (fun s : Spinor => (-Complex.I) • s) (Submission.Lib.SpinorFrame.cliffL_apply j z))
  unfold moment realPair
  exact Complex.continuous_re.comp (((hh.fst.star.mul continuous_fst).add (hh.snd.star.mul continuous_snd)))

variable [FiniteDimensional ℝ E] [CompactSpace M] [BorelSpace M]

private theorem continuous_integral_family {X : Type*} [TopologicalSpace X] (F : X × M → ℝ)
    (hF : Continuous F) : Continuous (fun p => ∫ x, F (p,x) ∂g.vol) := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  apply continuousOn_univ.mp
  exact continuousOn_integral_of_compact_support (k := univ) isCompact_univ hF.continuousOn
    (fun _ _ _ h => (h (mem_univ _)).elim)

/-- The magnetic equation expresses the integrands for charge and energy
using just the potential and spinor. Uniform convergence of these fields
therefore suffices for continuity of the action on solutions. -/
theorem continuous_solution_action {X : Type*} [TopologicalSpace X]
    (h : OneForm I (M := M)) (r : ℝ) (u : X → Configuration I M)
    (hu : ∀ p, Solves g h r (u p))
    (hB : Continuous (fun z : X × M => g.frame.components (u z.1).potential z.2))
    (hψ : Continuous (fun z : X × M => (u z.1).spinor z.2)) :
    Continuous (fun p => criticalValue g h r (u p)) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have ha := (frame_components_continuous g a).comp (continuous_snd (X := X))
  have hh := (frame_components_continuous g h).comp (continuous_snd (X := X))
  have hmag (j : Fin 3) :
      Continuous (fun z : X × M => g.frame.magnetic (u z.1).curvature z.2 j) := by
    simp_rw [fun p => (hu p).2.2.2]
    exact (continuous_const.mul (((cont_moment j).comp hψ).sub ((continuous_apply j).comp ha))).add
      ((smooth_frame_curl g.frame h j).continuous.comp continuous_snd)
  have hpair (P : X → OneForm I (M := M))
      (hP : Continuous (fun z : X × M => g.frame.components (P z.1) z.2)) :
      Continuous (fun p => pairing g (P p) (u p).curvature) := by
    apply continuous_integral_family g (fun z => ∑ j, g.frame.components (P z.1) z.2 j * g.frame.magnetic (u z.1).curvature z.2 j)
    exact continuous_finsetSum _ (fun j _ => ((continuous_apply j).comp hP).mul (hmag j))
  exact (((hpair _ hB).sub (continuous_const.mul (hpair (fun _ => h) hh))).sub
    (continuous_const.mul (continuous_const.sub (hpair (fun _ => a) ha)))).div_const 2

end Submission.Obl.Weinstein__rationalFloerSpectralLevels
