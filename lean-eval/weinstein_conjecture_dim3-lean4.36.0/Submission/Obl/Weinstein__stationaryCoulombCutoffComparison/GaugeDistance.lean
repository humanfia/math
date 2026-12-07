-- Adapted from o060/x0158, TrialGaugeAction.lean at 5e61c16.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Compactness
import Submission.Obl.Weinstein__hessianSpectralWindows.GaugeSpectrum

/-! # The same smooth gauge on two physical trials -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.TrialGauge

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
  (displacement displacement_smooth smoothAsL4 smoothAsL4_ae)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade
  (coefficientDistance endpoint_graph_bound)
open VariationHilbert SpectralBands MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (unit : ∀ x, q x * star (q x) = 1)

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] in
theorem smooth {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) :
    ContMDiff I 𝓘(ℝ,Spinor) ∞ (gaugeChange hq u).spinor :=
  ((ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)).contDiff.contMDiff.comp hq).clm_apply hu

private theorem norm_phase {z : ℂ} (h : z * star z = 1) (v : Variation) :
    ‖changeVariation z v‖ = ‖v‖ := by
  have eq := congrArg norm h
  rw [norm_mul,norm_star,norm_one] at eq
  have hz : ‖z‖ = 1 := by nlinarith only [eq,norm_nonneg z]
  rw [changeVariation_apply,Prod.norm_def,Prod.norm_def,Prod.norm_def v,Prod.norm_def v.2]
  simp only [norm_smul,hz,one_mul]

local instance : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩

include unit in
omit [FiniteDimensional ℝ E] in
/-- Common smooth changes of gauge preserve the physical L⁴ coefficient distance exactly. -/
theorem distance {u w : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (r : ℝ) (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) (s : ℝ) :
    coefficientDistance g (smooth hq hu) r (smooth hq hw) s = coefficientDistance g hu r hw s := by
  let ξ := ofSmooth g (displacement_smooth g hu hw (r := r) (s := s))
  let ξ' := ofSmooth g (displacement_smooth g (smooth hq hu) (smooth hq hw) (r := r) (s := s))
  change ‖smoothAsL4 g ξ'‖ = ‖smoothAsL4 g ξ‖
  rw [Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [smoothAsL4_ae g ξ',smoothAsL4_ae g ξ] with x hx hy
  rw [hx,hy,← norm_phase (unit x) (field g ξ x)]
  apply congrArg norm
  apply Prod.ext
  · funext i
    change (_ + _ - (_ + _) : ℝ) = _
    exact add_sub_add_right_eq_sub ..
  · apply Prod.ext
    · change Real.sqrt (2*s) • (q x • w.spinor x) - Real.sqrt (2*r) • (q x • u.spinor x) =
        q x • (Real.sqrt (2*s) • w.spinor x - Real.sqrt (2*r) • u.spinor x)
      rw [smul_sub,smul_comm (Real.sqrt (2*s)) (q x),smul_comm (Real.sqrt (2*r)) (q x)]
    · rfl

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.TrialGauge
