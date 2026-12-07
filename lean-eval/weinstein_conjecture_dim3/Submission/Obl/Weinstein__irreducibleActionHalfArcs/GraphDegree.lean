-- Adapted from this LOT tree, o027/x0053 at e231066, GraphDegree.lean.
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.RelativeGrading
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.PerturbedSlice

/-! # Certified degrees on the completed monopole graph -/

noncomputable section

namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
  (graphL4 graphL4_test smoothAsL4 smoothAsL4_ae displacement displacement_smooth)
open MeasureTheory Filter Set UniformSpace
open scoped ContDiff Manifold Topology VariationHilbert GraphHilbert Submission.Lib.MonopoleLpAction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local instance : IsFiniteMeasure g.vol := framed_volume_finite g

omit [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] in
private theorem graph_test_bound {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (r : ℝ) : ∃ K : ℝ, ∀ v : Domain g, ‖smoothTestL4 g v‖ ≤ K * (‖v‖ + ‖operator g hu r 1 v‖) := by
  let A := operator g hu r 1
  let S := (fiberEquiv.toContinuousLinearMap.compLpL 4 g.vol).comp (graphL4 g hu r 1)
  refine ⟨‖S‖, fun v => ?_⟩
  have hSv : S (GraphHilbert.testGraph A v) = smoothTestL4 g v := by
    change fiberEquiv.toContinuousLinearMap.compLpL 4 g.vol (graphL4 g hu r 1 (GraphHilbert.testGraph _ v)) = _
    rw [graphL4_test]
    apply Lp.ext
    filter_upwards [fiberEquiv.toContinuousLinearMap.coeFn_compLpL (smoothAsL4 g v), smoothAsL4_ae g v,
      ContinuousMap.coeFn_toLp (p := 4) (𝕜 := ℝ) g.vol (asContinuous g v)] with x hx hv hy
    exact hx.trans ((congrArg fiberEquiv hv).trans hy.symm)
  have hn := GraphHilbert.completed_norm_sq A (GraphHilbert.testGraph A v)
  simp only [GraphHilbert.inclusion_testGraph, GraphHilbert.action_testGraph, Completion.norm_coe] at hn
  have hle : ‖GraphHilbert.testGraph A v‖ ≤ ‖v‖ + ‖A v‖ := le_of_sq_le_sq
    (by nlinarith only [hn, mul_nonneg (norm_nonneg v) (norm_nonneg (A v))])
    (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [← hSv]
  exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left hle (norm_nonneg _))

/-- Every smooth regular positive-coupling endpoint has an L⁴ ball of smooth
coefficients on which all certified degrees agree, including at different couplings. -/
theorem grading_in_L4_ball {r : ℝ} (hr : 0 < r) {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (hgap : inGap g r u 1 0) :
    ∃ ε > 0, ∀ (s : ℝ) (w : Configuration I M), 0 < s →
      ∀ hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor, ‖endpointL4 g s hw - endpointL4 g r hu‖ < ε →
      ∀ d, HasGrading g r u d ↔ HasGrading g s w d := by
  obtain ⟨K,hK⟩ := graph_test_bound g hu r
  exact physical_grade_stability_L4 g hr hu hgap hK

/-- The bounded linear part of the endpoint coefficients as a function of
displacement in the affine graph at the center. -/
def graphCoefficients {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r : ℝ) :
    GraphHilbert.Space (operator g hu r 1) →L[ℝ] Lp HessianCoefficient 4 g.vol :=
  let B := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  let S := (ContinuousLinearMap.fst ℝ Spinor ℝ).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ))
  ((B.prod S).compLpL 4 g.vol).comp (graphL4 g hu r 1)

/-- Place the displacement of two smooth endpoints into the fixed graph space. -/
def testDisplacement {u w : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (r s : ℝ) (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) : GraphHilbert.Space (operator g hu r 1) :=
  GraphHilbert.testGraph _ (ofSmooth g (displacement_smooth (r := r) (s := s) g hu hw))

omit [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] in
theorem graphCoefficients_test {u w : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (r s : ℝ) (hw : ContMDiff I 𝓘(ℝ,Spinor) ∞ w.spinor) :
    endpointL4 g r hu + graphCoefficients g hu r (testDisplacement g hu r s hw) = endpointL4 g s hw := by
  let d := ofSmooth g (displacement_smooth (r := r) (s := s) g hu hw)
  let C : Variation →L[ℝ] HessianCoefficient := (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ Spinor ℝ).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ)))
  change endpointL4 g r hu + C.compLpL 4 g.vol (graphL4 g hu r 1 (GraphHilbert.testGraph _ d)) = _
  rw [graphL4_test]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (endpointL4 g r hu) (C.compLpL 4 g.vol (smoothAsL4 g d)),
    C.coeFn_compLpL (smoothAsL4 g d), smoothAsL4_ae g d, endpointL4_ae g r hu,
    endpointL4_ae g s hw] with x hx hc hd h₀ h₁
  rw [hx, Pi.add_apply, h₀, hc, hd, h₁]
  change coefficients g r u 1 x +
    (g.frame.components w.potential x - g.frame.components u.potential x,
    Real.sqrt (2*s) • w.spinor x - Real.sqrt (2*r) • u.spinor x) = coefficients g s w 1 x
  simp [coefficients, Prod.mk_add_mk]

/-- Along a continuous graph curve, a smooth physical representative carries
the same certified degree throughout a neighborhood of a regular point. -/
theorem grading_on_graph_curve {X : Type*} [TopologicalSpace X] {y : X} {r : ℝ} {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (γ : X → GraphHilbert.Space (operator g hu r 1)) (hγ : ContinuousAt γ y)
    (ρ : X → ℝ) (hρ : ∀ᶠ t in 𝓝 y, 0 < ρ t) (w : X → Configuration I M)
    (hw : ∀ t, ContMDiff I 𝓘(ℝ,Spinor) ∞ (w t).spinor)
    (hrep : ∀ᶠ t in 𝓝 y, γ t = testDisplacement g hu r (ρ t) (hw t))
    (hgap : inGap g (ρ y) (w y) 1 0) :
    ∀ᶠ t in 𝓝 y, ∀ d, HasGrading g (ρ y) (w y) d ↔ HasGrading g (ρ t) (w t) d := by
  obtain ⟨K,hK⟩ := graph_test_bound g (hw y) (ρ y)
  apply locally_constant_degree_L4 g ρ hρ w hw _ hgap hK
  have hC : ContinuousAt (fun t => endpointL4 g r hu + graphCoefficients g hu r (γ t)) y :=
    continuousAt_const.add ((graphCoefficients g hu r).continuous.continuousAt.comp hγ)
  apply hC.congr
  filter_upwards [hrep] with t ht
  rw [ht]
  exact graphCoefficients_test g hu r (ρ t) (hw t)

end Submission.Obl.Weinstein__irreducibleActionHalfArcs
