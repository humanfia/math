-- Adapted from this LOT tree, o008/x0017 at ea8ec44, IterationRegularity.lean.
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.SmoothIteration
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.QuadraticIteration

/-! # Sobolev bootstrap along smooth quadratic iterations -/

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
open MeasureTheory Set Filter UniformSpace
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M]

private theorem prepend_order (f : Frame I M) (μ : Measure M) (m : ℕ) (U : ℕ → M → Variation)
    (h : UniformOrder f μ m (fun n => U (n+1))) : UniformOrder f μ m U := by
  induction m generalizing U with
  | zero =>
    obtain ⟨C,hC⟩ := h
    refine ⟨max (∫ x, ‖U 0 x‖^2 ∂μ) C,?_⟩
    rintro (_|n)
    · exact le_max_left ..
    · exact (hC n).trans (le_max_right ..)
  | succ m ih => exact ⟨ih U h.1,fun j => ih _ (h.2 j)⟩

variable [FiniteDimensional ℝ E] [CompactSpace M] [BorelSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) {u : Configuration I M}
  (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r : ℝ) [I.Boundaryless]
  (e : BorderedSpace (operator g hu r 1) ≃L[ℝ] SectionL2 g × ℝ)
  (he : ∀ p, (e p).1 = parameterOperator g hu r p)

/-- The smooth inverse states of a quadratic iteration bounded in the first
source graph norm are uniformly bounded in every Sobolev order. -/
theorem iteration_all_orders (z : ℕ → BorderedCore (operator g hu r 1)) (hz : ∀ n, ‖z n‖ ≤ 1)
    (next : ∀ n, (z (n+1)).1 = -borderedProduct g hu r e he quadraticVariation (z n) (z n)) (m : ℕ) :
    UniformOrder g.frame g.vol (m+2) (fun n => field g (borderedInverseCore g hu r e he (z n))) := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let A := operator g hu r 1
  let P := borderedInverse g hu r e
  let v := fun n => borderedInverseCore g hu r e he (z n)
  let y := fun n => GraphHilbert.value A (z n).1
  let τ := fun n => (P (borderedInclusion A (z n))).2
  have hτ : ∃ C : ℝ, ∀ n, |τ n| ≤ C := by
    refine ⟨‖P‖,fun n => (norm_snd_le _).trans ((P.le_opNorm _).trans ?_)⟩
    rw [(borderedInclusion_isometry A).norm_map_of_map_zero (borderedInclusion A).map_zero]
    exact mul_le_of_le_one_right (norm_nonneg P) (hz n)
  have hv := borderedInverseCore_order_two g hu r e he z hz
  have heq n : A (v n) = y n - τ n • couplingTest g := borderedInverseCore_action g hu r e he (z n)
  have hshift : (fun n => field g (y (n+1))) =
      fun n x => (-quadraticVariation) (field g (v n) x) (field g (v n) x) := by
    funext n x
    change field g (GraphHilbert.value A (z (n+1)).1) x = _
    rw [next]
    rfl
  induction m with
  | zero => exact hv
  | succ m ih =>
    apply parameter_uniform_regularity g hu r v y τ hτ heq hv.1.1 (m+2)
    apply prepend_order
    rw [hshift]
    exact uniformOrder_bilinear _ _ (-quadraticVariation) (productEmbeddings g) (productEmbeddings g) m
      (fun n => field_smooth g (v n)) (fun n => field_smooth g (v n)) ih ih

/-- The lifted iteration satisfies the same bordered quadratic recurrence in
the original L²-target graph equation. -/
theorem bordered_iteration_step (v w : BorderedCore (operator g hu r 1))
    (h : w.1 = -borderedProduct g hu r e he quadraticVariation v v) :
    let p := borderedInverse g hu r e (borderedInclusion (operator g hu r 1) v)
    e (borderedInverse g hu r e (borderedInclusion (operator g hu r 1) w)) =
      (-graphBilinear g hu r 1 quadraticFiber p.1 p.1,w.2) := by
  let A := operator g hu r 1
  have eqn : e (borderedInverse g hu r e (borderedInclusion A w)) =
      (graphValue g hu r 1 (GraphHilbert.testGraph A (GraphHilbert.value A w.1)),w.2) :=
    e.apply_symm_apply _
  dsimp only
  rw [eqn]
  refine Prod.ext ?_ rfl
  change graphValue g hu r 1 (GraphHilbert.testGraph A (GraphHilbert.value A w.1)) = _
  rw [graphValue_test,physicalEquiv_coe,h]
  change smoothAsLp g (-testProduct g quadraticVariation (borderedInverseCore g hu r e he v)
    (borderedInverseCore g hu r e he v)) = _
  rw [map_neg,quadraticProduct_measured,borderedInverseCore_test]

end Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
