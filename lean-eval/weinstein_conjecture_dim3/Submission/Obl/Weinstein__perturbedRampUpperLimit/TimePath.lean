import Submission.Lib.FramedRampEstimate.CylinderJet
import Submission.Obl.Weinstein__hessianSpectralWindows.PhysicalSections
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.KernelDerivative
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry.MatrixDerivatives

/-! # Time slices of smooth sections in the physical Hilbert space -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.TimePath

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open UniformSpace Filter MeasureTheory
open scoped Manifold ContDiff Topology
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Smooth (I : ModelWithCorners ℝ E H) (F : ℝ × M → V) :=
  ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ,V) ∞ F

def dt (F : ℝ × M → V) (z : ℝ × M) := deriv (fun t => F (t,z.2)) z.1

theorem smooth_dt {F : ℝ × M → V} (hF : Smooth I F) : Smooth I (dt F) :=
  Submission.Lib.FramedRampEstimate.smooth_time_derivative F hF

omit [IsManifold I ∞ M] in
theorem hasDerivAt_slice {F : ℝ × M → V} (hF : Smooth I F) (t : ℝ) (x : M) :
    HasDerivAt (fun s => F (s,x)) (dt F (t,x)) t :=
  ((hF.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) _).hasDerivAt

def slice {F : ℝ × M → V} (hF : Continuous F) (t : ℝ) : C(M,V) :=
  ⟨fun x => F (t,x), hF.comp (continuous_const.prodMk continuous_id)⟩

variable [CompactSpace M] [CompleteSpace V]

theorem hasDerivAt_slice_map {F : ℝ × M → V} (hF : Smooth I F) (t : ℝ) :
    HasDerivAt (slice hF.continuous) (slice (smooth_dt hF).continuous t) t := by
  let K (r : ℝ) := slice hF.continuous (r + (t-1))
  let D (r : ℝ) := slice (smooth_dt hF).continuous (r + (t-1))
  have h := Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.KernelDerivative.hasDerivAt K D
    (by
      apply Continuous.continuousOn
      exact (smooth_dt hF).continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd))
    (fun r _ x => (hasDerivAt_slice hF (r+(t-1)) x).comp_add_const r (t-1)) (t := 1) one_pos
  have h' : HasDerivAt K (D 1) (t-(t-1)) := by simpa only [sub_sub_cancel] using h
  simpa only [K,D,sub_add_cancel,show 1+(t-1) = t by ring] using h'.comp_sub_const t (t-1)

theorem smooth_slice_map {F : ℝ × M → V} (hF : Smooth I F) :
    ContDiff ℝ ∞ (slice hF.continuous) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    apply contDiff_zero.mpr
    exact ContinuousMap.continuous_of_continuous_uncurry _ hF.continuous
  | succ n ih =>
    rw [Nat.cast_add_one, contDiff_succ_iff_deriv]
    exact ⟨fun t => (hasDerivAt_slice_map hF t).differentiableAt, by simp,
      by rw [funext fun t => (hasDerivAt_slice_map hF t).deriv]; exact ih (smooth_dt hF)⟩

variable [FiniteDimensional ℝ E] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

def sectionAt {F : ℝ × M → Variation} (hF : Smooth I F) (t : ℝ) : Domain g :=
  ofSmooth g (v := fun x => F (t,x)) (hF.comp (contMDiff_const.prodMk contMDiff_id))

private def lift : C(M,Variation) →L[ℝ] L2 g :=
  let _ := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  (physicalEquiv g).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousMap.toLp 2 g.vol ℝ).comp (fiberEquiv.toContinuousLinearMap.compLeftContinuous ℝ M))

private theorem lift_slice {F : ℝ × M → Variation} (hF : Smooth I F) (t : ℝ) :
    lift g (slice hF.continuous t) = (sectionAt g hF t : L2 g) := by
  apply (physicalEquiv g).injective
  rw [physicalEquiv_coe]
  exact (physicalEquiv g).apply_symm_apply _

theorem smooth_L2 {F : ℝ × M → Variation} (hF : Smooth I F) :
    ContDiff ℝ ∞ (fun t => (sectionAt g hF t : L2 g)) := by
  simp_rw [← lift_slice g hF]
  exact (lift g).contDiff.comp (smooth_slice_map hF)

theorem hasDerivAt_L2 {F : ℝ × M → Variation} (hF : Smooth I F) (t : ℝ) :
    HasDerivAt (fun s => (sectionAt g hF s : L2 g)) (sectionAt g (smooth_dt hF) t : L2 g) t := by
  simp_rw [← lift_slice g hF, ← lift_slice g (smooth_dt hF)]
  exact (lift g).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_slice_map hF t)

end Submission.Obl.Weinstein__perturbedRampUpperLimit.TimePath
