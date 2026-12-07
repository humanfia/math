-- Adapted from this LOT tree, o008/x0017 at ea8ec44, SmoothLimit.lean.
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.HigherGraph
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.Bootstrap
import Submission.Obl.Weinstein__gradedMonopoleTubeCompactness.ChartLimits

/-! # Identification of smooth limits of uniformly regular graph sections -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open Submission.Obl.Weinstein__coulombMonopoleChartBounds
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open MeasureTheory Set Filter UniformSpace Function
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

/-- A graph limit of smooth fields with uniform bounds in all orders has a smooth representative. -/
theorem smooth_of_uniform_orders (v : ℕ → Domain g) (x : GraphHilbert.Space (operator g hu r t))
    (h : ∀ m : ℕ, UniformOrder g.frame g.vol (m+2) (fun n => field g (v n)))
    (hx : Tendsto (fun n => GraphHilbert.testGraph (operator g hu r t) (v n)) atTop (𝓝 x)) :
    ∃ w : Domain g, GraphHilbert.testGraph (operator g hu r t) w = x := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let F := fun n => field g (v n)
  have hs n : ContMDiff I 𝓘(ℝ,Variation) ∞ (F n) := field_smooth g (v n)
  have hb (word : List (Fin 3)) : ∃ C : ℝ, ∀ n z, ‖frameJet g.frame word (F n) z‖ ≤ C := by
    apply (productEmbeddings g).sup _ (fun n => frameJet_smooth g.frame word (hs n))
    exact uniformOrder_frameJet g.frame g.vol word 2 F (by simpa [Nat.add_comm 2] using h word.length)
  obtain ⟨k,hk,f,hf,hconv,_⟩ := Submission.Obl.Weinstein__gradedMonopoleTubeCompactness.manifold_subsequence_of_jet_bounds
    c F hs (chart_jet_bounds_of_frame g.frame c F hs hb)
  let w := ofSmooth g hf
  let q (d : Domain g) : C(M,Fiber) := ⟨fun z => fiberEquiv (field g d z),fiberEquiv.continuous.comp (field_smooth g d).continuous⟩
  let L := ContinuousMap.toLp (E := Fiber) 2 g.vol ℝ
  have he (d : Domain g) : L (q d) = smoothAsLp g d := Lp.ext <|
    (ContinuousMap.coeFn_toLp (p := 2) g.vol (𝕜 := ℝ) (q d)).trans (smoothAsLp_ae g d).symm
  have hq : Tendsto (fun n => q (v (k n))) atTop (𝓝 (q w)) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr (fiberEquiv.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformly hconv)
  have hL := L.continuous.continuousAt.tendsto.comp hq
  have hj := (graphValue g hu r t).continuous.continuousAt.tendsto.comp (hx.comp hk.tendsto_atTop)
  have lim₁ : Tendsto (fun n => smoothAsLp g (v (k n))) atTop (𝓝 (smoothAsLp g w)) := by
    simpa only [comp_def,he] using hL
  have lim₂ : Tendsto (fun n => smoothAsLp g (v (k n))) atTop (𝓝 (graphValue g hu r t x)) := by
    simpa only [comp_def,graphValue_test,physicalEquiv_coe] using hj
  refine ⟨w,GraphHilbert.inclusion_injective _ (operator_symmetric g hu r t) ((physicalEquiv g).injective ?_)⟩
  rw [GraphHilbert.inclusion_testGraph,physicalEquiv_coe]
  exact tendsto_nhds_unique lim₁ lim₂

end Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
