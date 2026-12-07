import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.GaugeDistance

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.TrialGauge

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)

theorem inverse_connection :
    phaseConnection (Complex.conjCLE.contDiff.contMDiff.comp hq) = -phaseConnection hq := by
  ext x v
  change phaseConnection _ x v = -(phaseConnection hq x v)
  rw [phaseConnection_apply,phaseConnection_apply]
  change -(q x).im * mvfderiv I (fun y => (q y).re) x v -
    (q x).re * mvfderiv I (fun y => -(q y).im) x v = _
  rw [mvfderiv_fun_neg,neg_apply]
  ring

theorem inverse_change (unit : ∀ x, q x * star (q x) = 1) (w : Configuration I M) :
    gaugeChange hq (gaugeChange (Complex.conjCLE.contDiff.contMDiff.comp hq) w) = w := by
  have field : (fun x => q x • (star (q x) • w.spinor x)) = w.spinor := funext fun x => by
    rw [smul_smul,unit,one_smul]
  change Configuration.mk (w.potential + phaseConnection (Complex.conjCLE.contDiff.contMDiff.comp hq) +
    phaseConnection hq) w.curvature (fun x => q x • (star (q x) • w.spinor x)) = w
  rw [inverse_connection hq,neg_add_cancel_right,field]

variable [FiniteDimensional ℝ E] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

omit [FiniteDimensional ℝ E] in
theorem inverse_distance (unit : ∀ x, q x * star (q x) = 1) {w v : Configuration I M}
    (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) (hv : ContMDiff I 𝓘(ℝ,Spinor) ∞ v.spinor) (r : ℝ) :
    coefficientDistance g (smooth (Complex.conjCLE.contDiff.contMDiff.comp hq) hw) r hv r =
      coefficientDistance g hw r (smooth hq hv) r := by
  let hc := Complex.conjCLE.contDiff.contMDiff.comp hq
  have inv := inverse_change hq unit w
  have eq := distance g hq unit (smooth hc hw) r hv r
  rw [← eq]
  congr 1

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.TrialGauge
