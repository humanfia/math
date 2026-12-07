import Submission.Obl.Weinstein__irreducibleActionHalfArcs.PhaseSobolev
import Submission.Obl.Weinstein__gradedMonopoleTubeCompactness.ChartLimits

/-! # Smooth representatives from all reference graph powers -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__coulombMonopoleChartBounds
open Submission.Obl.Weinstein__gradedMonopoleTubeCompactness (manifold_subsequence_of_jet_bounds)
open VariationHilbert MeasureTheory Set Filter UniformSpace Metric
open scoped Manifold ContDiff Topology
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)

local notation "A" => operator g hu 0 0

/-- The intersection of all reference spectral domains consists of smooth
fields. Convergence of the spectral sums in L² identifies the smooth limit. -/
theorem smooth_rep_of_all_powers (res : DiscreteSpectral.Resolution A) {x : L2 g}
    (hx : ∀ m, SpectralApproximation.HasPower res m x) :
    ∃ d : Domain g, (d : L2 g) = x := by
  let T := SpectralApproximation.trunc res x
  let U := fun n => field g (T n)
  have hU n : ContMDiff I 𝓘(ℝ,Variation) ∞ (U n) := field_smooth g _
  have fj (w : List (Fin 3)) : ∃ C : ℝ, ∀ n y, ‖frameJet g.frame w (U n) y‖ ≤ C := by
    have h₂ := uniformOrder_frameJet g.frame g.vol w 2 U (trunc_uniformOrder g hu res (hx _))
    exact (productEmbeddings g (V := Variation)).sup _ (fun n => frameJet_smooth _ _ (hU n)) h₂
  obtain ⟨k,hk,f,hf,conv,_⟩ := manifold_subsequence_of_jet_bounds c U hU
    (chart_jet_bounds_of_frame g.frame c U hU fj)
  let d := ofSmooth g hf
  refine ⟨d,(physicalEquiv g).injective ?_⟩
  let fields (n) : C(M,Variation) := ⟨U (k n),(hU (k n)).continuous⟩
  let limit : C(M,Variation) := ⟨f,hf.continuous⟩
  have hc : Tendsto fields atTop (𝓝 limit) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp conv ε hε] with n hn
    apply (ContinuousMap.dist_lt_iff hε).mpr
    intro y
    exact (dist_comm _ _).trans_lt (hn y)
  let := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let L := fiberEquiv.toContinuousLinearMap.compLeftContinuous ℝ M
  have he n : L (fields n) = asContinuous g (T (k n)) := ContinuousMap.ext (fun _ => rfl)
  have hef : L limit = asContinuous g d := ContinuousMap.ext (fun _ => rfl)
  have hc' := (L.continuous.tendsto limit).comp hc
  simp only [Function.comp_def,he,hef] at hc'
  have h₁ : Tendsto (fun n => physicalEquiv g (T (k n) : L2 g)) atTop (𝓝 (physicalEquiv g (d : L2 g))) := by
    simp only [physicalEquiv_coe]
    change Tendsto ((ContinuousMap.toLp 2 g.vol ℝ) ∘ fun n => asContinuous g (T (k n))) atTop
      (𝓝 ((ContinuousMap.toLp 2 g.vol ℝ) (asContinuous g d)))
    exact ((ContinuousMap.toLp 2 g.vol ℝ).continuous.tendsto _).comp hc'
  have h₂ := (physicalEquiv g).continuous.tendsto x |>.comp ((SpectralApproximation.trunc_tendsto res x).comp hk.tendsto_atTop)
  exact tendsto_nhds_unique h₁ h₂

end Submission.Obl.Weinstein__irreducibleActionHalfArcs
