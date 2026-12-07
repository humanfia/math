import Submission.Obl.Weinstein__perturbedRampUpperLimit.SmoothLimit
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SymmetricRamp

/-! # The physical compactness theorem applied to the gauged defects -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FloerContinuationData
open Submission.Obl.Weinstein__hessianSpectralWindows
open VariationHilbert SpectralBands HessianGradient ReferenceFlow MeasureTheory Filter Set
open scoped Manifold ContDiff Interval Topology NNReal
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

omit [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem core_residual {F : ℝ × M → Variation} (hF : TimePath.Smooth I F)
    (ρ : ℝ → ℝ) (t : ℝ) (x : M) :
    CylinderCore.residual g (SpatialTimePowers.magneticSource g h) ρ F t x =
      Extended.residual g h ρ F (t,x) := by
  let v := CylinderCore.velocity F (t,x)
  have dv : HasDerivAt (fun s => F (s,x)) v t := TimePath.hasDerivAt_slice hF t x
  apply Prod.ext
  · funext j
    have d : deriv (fun s => (F (s,x)).1 j) t = v.1 j :=
      (((ContinuousLinearMap.proj j).comp formPart).hasFDerivAt.comp_hasDerivAt t dv).deriv
    change v.1 j + (g.frame.curl _ x j - g.frame.deriv j _ x - moment j _ / 2 +
      ρ t * g.frame.components a x j - g.frame.curl (g.frame.components h) x j) = _
    dsimp only [Extended.residual,Extended.electric]
    rw [d]
    ring
  · apply Prod.ext
    · have d : deriv (fun s => (F (s,x)).2.1) t = v.2.1 :=
        (spinPart.hasFDerivAt.comp_hasDerivAt t dv).deriv
      change v.2.1 + ((g.frame.dirac _ _ x + (Complex.I * ((F (t,x)).2.2:ℂ)) • (F (t,x)).2.1) +
        ρ t • (0:Spinor) - 0) = _
      dsimp only [Extended.residual,TimePath.dt]
      rw [d,smul_zero,add_zero,sub_zero,add_assoc]
    · have d : deriv (fun s => (F (s,x)).2.2) t = v.2.2 :=
        (gaugePart.hasFDerivAt.comp_hasDerivAt t dv).deriv
      change v.2.2 + (g.frame.divergence _ x + ρ t * 0 - 0) = _
      dsimp only [Extended.residual,TimePath.dt]
      rw [d,mul_zero,add_zero,sub_zero]

private theorem measured_slice {F : ℝ × M → Variation} (hF : TimePath.Smooth I F) (t : ℝ) :
    smoothAsLp g (TimePath.sectionAt g hF t) = CylinderCore.measured g hF.continuous t := by
  apply Lp.ext
  exact (smoothAsLp_ae g (TimePath.sectionAt g hF t)).trans (CylinderCore.measured_ae g hF.continuous t).symm

theorem compact_limit {p q : ℝ} {ρ : ℝ → ℝ} (hρ : UnitRamp p q ρ) (K : ℝ) :
    CompactLimit g h ρ K p q := by
  intro F hF spin mass small
  let P := SpatialTimePowers.magneticSource g h
  have rows (n : ℕ) (t : ℝ) (x : M) := core_residual g h (hF n) ρ t x
  obtain ⟨φ,w,_,hc,cap,flow⟩ := RawRampCompact.compact_symmetric g P hρ F hF K spin
    (by
      intro R _
      obtain ⟨C,hC⟩ := mass (R:ℝ) (Nat.cast_nonneg _)
      exact ⟨C,.of_forall fun n => by simpa only [physical_norm_sq,Extended.fieldMass] using! hC n⟩)
    (by
      intro R _
      simpa only [P,rows,physical_norm_sq,Extended.fieldMass] using! small (R:ℝ) (Nat.cast_nonneg _))
  refine ⟨φ,?_⟩
  apply smooth_limit_gain g h hρ (fun n => hF (φ n)) w (Real.sqrt K).toNNReal cap flow
  simpa only [measured_slice] using! hc (Icc (0:ℝ) 1) isCompact_Icc

end Submission.Obl.Weinstein__perturbedRampUpperLimit
