-- Adapted from this LOT tree, o060 at f6e9829, TrialGaugeAction.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialPhaseDistance
import Submission.Obl.Weinstein__hessianSpectralWindows.GaugeSpectrum

/-! # The same smooth gauge on two physical trials -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGauge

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

/-- Multiplication of the spinor tests by a smooth unit phase is a linear
isometry of the physical smooth domain, including its two real field components. -/
def tests : Domain g ≃ₗᵢ[ℝ] Domain g where
  toFun v := ofSmooth g (changeVariation_smooth hq (field_smooth g v))
  invFun v := ofSmooth g (changeVariation_smooth (Complex.conjCLE.contDiff.contMDiff.comp hq) (field_smooth g v))
  left_inv v := (field_injective g) ((changeVariationEquiv q unit).left_inv (field g v))
  right_inv v := (field_injective g) ((changeVariationEquiv q unit).right_inv (field g v))
  map_add' v w := (field_injective g) ((changeVariationEquiv q unit).map_add (field g v) (field g w))
  map_smul' t v := (field_injective g) ((changeVariationEquiv q unit).map_smul t (field g v))
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq,norm_sq_eq]
    apply integral_congr_ae (.of_forall fun x => ?_)
    let y := field g v x
    change fiberPair (changeVariation (q x) y) (changeVariation (q x) y) = fiberPair y y
    simp only [fiberPair_apply,variationPair,changeVariation_apply,realPair_unit_phase (unit x)]

theorem conjugate {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r : ℝ)
    (v : Domain g) :
    operator g (smooth hq hu) r 1 (tests g hq unit v) =
      tests g hq unit (operator g hu r 1 v) := by
  apply field_injective g
  funext x
  exact hessian_phase_intertwines g hq unit (u := u) (u' := gaugeChange hq u) (r := r) (t := 1)
    (r' := r) (t' := 1) (fun y j => by simp [gaugeChange,Frame.components])
    (fun y => by simp only [one_mul,gaugeChange,smul_comm (Real.sqrt (2*r)) (q y)]) (field_smooth g v) x

theorem phase {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) :
    TrialColumns.rawPhase g (smooth hq hu) = tests g hq unit (TrialColumns.rawPhase g hu) := by
  apply field_injective g
  funext x
  change ((0 : Fin 3 → ℝ),Complex.I • (q x • u.spinor x),(0:ℝ)) = (0,q x • (Complex.I • u.spinor x),0)
  rw [smul_comm]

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

/-- The relative graph estimate has one constant on the whole gauge orbit
of a center. Its graph norm is that of the transformed endpoint operator. -/
theorem graph_bound [T2Space M] [I.Boundaryless] {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r : ℝ) :
    ∃ K ≥ (1:ℝ), ∀ {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (_unit : ∀ x, q x * star (q x) = 1)
      {w : Configuration I M} (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) (s : ℝ) (v : Domain g),
      ‖operator g (smooth hq hw) s 1 v - operator g (smooth hq hu) r 1 v‖ ≤
        K * coefficientDistance g hu r hw s * (‖v‖+‖operator g (smooth hq hu) r 1 v‖) := by
  obtain ⟨K,hK,estimate⟩ := endpoint_graph_bound g hu r
  refine ⟨K,hK,?_⟩
  intro q hq unit w hw s v
  obtain ⟨x,rfl⟩ := (tests g hq unit).surjective v
  rw [conjugate g hq unit hw,conjugate g hq unit hu,← map_sub]
  simpa only [LinearIsometryEquiv.norm_map] using estimate hw s x

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGauge
