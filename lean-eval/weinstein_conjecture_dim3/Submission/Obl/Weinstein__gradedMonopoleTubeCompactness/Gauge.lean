import Submission.Lib.MonopoleCurve
import Submission.Obl.Weinstein__hessianSpectralWindows
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedEnergy

/-! # Graded representatives under smooth circle gauges -/

noncomputable section

namespace Submission.Obl.Weinstein__gradedMonopoleTubeCompactness

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleCurve
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__framedPrimitivePairing (continuous_frame_component)
open MeasureTheory Filter Set
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The spectral square of a unitary gauge has a discrete resolution throughout,
so the fixed-reference integer is unchanged even for gauges with winding. -/
theorem grading_gauge_invariant {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ, ℂ) ∞ q)
    (h1 : ∀ x, q x * star (q x) = 1) (r : ℝ) (u : Configuration I M)
    (hu : ContMDiff I 𝓘(ℝ, Spinor) ∞ u.spinor) (d : ℤ) :
    HasGrading g r (gaugeChange hq u) d ↔ HasGrading g r u d := by
  let U (z : ℝ × ℝ) := gaugeSquare hq u z.1 z.2
  have hΦ := (ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)).isBoundedBilinearMap.contDiff.contMDiff.comp
    (hq.prodMk_space hu)
  have hU (z : ℝ × ℝ) : ContMDiff I 𝓘(ℝ, Spinor) ∞ (U z).spinor :=
    ((z.2 • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hΦ)
  apply hasGrading_gaugeChange g hq h1 r u _ d
  apply VariationHilbert.regular_square_of_resolution g (fun _ => r) (fun _ => 1) U hU
  · apply Continuous.prodMk
    · apply continuous_pi
      intro j
      change Continuous (fun z : (ℝ × ℝ) × M => 1 *
        (z.1.2 * g.frame.components u.potential z.2 j +
          (z.1.2 + z.1.1*(1-z.1.2)) * g.frame.components (phaseConnection hq) z.2 j))
      have hB := (continuous_frame_component g u.potential j).comp (continuous_snd (X := ℝ × ℝ))
      have hP := (continuous_frame_component g (phaseConnection hq) j).comp (continuous_snd (X := ℝ × ℝ))
      fun_prop
    · change Continuous (fun z : (ℝ × ℝ) × M =>
        (1 * Real.sqrt (2*r)) • (z.1.2 • (q z.2 • u.spinor z.2)))
      have hphase : Continuous (fun z : (ℝ × ℝ) × M => q z.2 • u.spinor z.2) :=
        (hq.continuous.comp continuous_snd).smul (hu.continuous.comp continuous_snd)
      exact (continuous_const (y := 1 * Real.sqrt (2*r))).smul
        ((show Continuous (fun z : (ℝ × ℝ) × M => z.1.2) from continuous_fst.snd).smul hphase)
  · intro z
    apply VariationHilbert.hessian_resolution_of_weak_eigen g (hU z) r 1
    exact fun e w he => weakEigen_smooth_rep g r (U z) 1 e (hU z) he

/-- A gauge change of an irreducible solution supplies all three properties required
of its new representative in the tube conclusion. -/
theorem gauge_representative {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ, ℂ) ∞ q)
    (h1 : ∀ x, q x * star (q x) = 1) {h : OneForm I (M := M)} {r : ℝ}
    {u : Configuration I M} (hu : IrreducibleAt g h r u) {d : ℤ} (hd : HasGrading g r u d) :
    IrreducibleAt g h r (gaugeChange hq u) ∧ HasGrading g r (gaugeChange hq u) d ∧
      criticalValue g h r (gaugeChange hq u) = criticalValue g h r u := by
  let : IsFiniteMeasure g.vol := framed_volume_finite g
  refine ⟨⟨solves_gaugeChange g hq h1 hu.1, ?_⟩,
    (grading_gauge_invariant g hq h1 r u hu.1.1 d).mpr hd, ?_⟩
  · intro hz
    apply hu.2
    funext x
    have hq0 : q x ≠ 0 := by intro e; simpa [e] using h1 x
    exact (smul_eq_zero.mp (congrFun hz x)).resolve_left hq0
  · unfold criticalValue
    rw [charge_gaugeChange g hq h1 h u hu.1.2.1]
    rfl

end Submission.Obl.Weinstein__gradedMonopoleTubeCompactness
