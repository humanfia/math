-- Adapted from this LOT tree, o008/x0017 at ea8ec44, BorderedInverse.lean.
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.HigherGraph
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.SobolevExtension

/-! # Higher-order estimates for the bordered Hessian inverse -/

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
open Set Filter UniformSpace Function MeasureTheory
open scoped Manifold ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : V →ₗ[ℝ] V)

/-- The smooth source with its Hessian graph norm and a real coordinate. -/
abbrev BorderedCore := GraphHilbert.Domain A × ℝ

/-- The Banach space of sources with one graph derivative and a real coordinate. -/
abbrev BorderedSpace := GraphHilbert.Space A × ℝ

def borderedInclusion : BorderedCore A →L[ℝ] BorderedSpace A :=
  Completion.toComplL.prodMap (ContinuousLinearMap.id ℝ ℝ)

theorem borderedInclusion_isometry : Isometry (borderedInclusion A) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro z
  change max ‖(z.1 : GraphHilbert.Space A)‖ ‖z.2‖ = max ‖z.1‖ ‖z.2‖
  rw [Completion.norm_coe]

theorem borderedInclusion_dense : DenseRange (borderedInclusion A) :=
  Completion.denseRange_coe.prodMap denseRange_id

private theorem testGraph_injective : Injective (GraphHilbert.testGraph A) :=
  (Completion.coe_injective _).comp (GraphHilbert.value A).symm.injective

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r : ℝ)

variable (e : BorderedSpace (operator g hu r 1) ≃L[ℝ] SectionL2 g × ℝ)
  (he : ∀ p, (e p).1 = parameterOperator g hu r p)

/-- The bordered inverse restricted to sources with one graph derivative. -/
def borderedInverse : BorderedSpace (operator g hu r 1) →L[ℝ] BorderedSpace (operator g hu r 1) :=
  e.symm.toContinuousLinearMap.comp ((graphValue g hu r 1).prodMap (ContinuousLinearMap.id ℝ ℝ))

include he

theorem borderedInverse_equation (z : BorderedSpace (operator g hu r 1)) :
    parameterOperator g hu r (borderedInverse g hu r e z) = graphValue g hu r 1 z.1 := by
  rw [← he]
  exact congrArg Prod.fst (e.apply_symm_apply _)

private theorem smooth_borderedInverse (z : BorderedCore (operator g hu r 1)) :
    ∃ v : Domain g, GraphHilbert.testGraph (operator g hu r 1) v = (borderedInverse g hu r e (borderedInclusion (operator g hu r 1) z)).1 ∧
      (operator g hu r 1) v = GraphHilbert.value (operator g hu r 1) z.1 - (borderedInverse g hu r e (borderedInclusion (operator g hu r 1) z)).2 • couplingTest g := by
  apply smooth_parameter_preimage
  rw [borderedInverse_equation g hu r e he]
  change graphValue g hu r 1 (GraphHilbert.testGraph (operator g hu r 1) (GraphHilbert.value (operator g hu r 1) z.1)) = _
  rw [graphValue_test,physicalEquiv_coe]

/-- The unique smooth representative of the inverse on smooth source data. -/
def borderedInverseCore : BorderedCore (operator g hu r 1) →ₗ[ℝ] Domain g where
  toFun z := (smooth_borderedInverse g hu r e he z).choose
  map_add' z w := by
    let A := operator g hu r 1
    let L := (ContinuousLinearMap.fst ℝ (GraphHilbert.Space A) ℝ).comp
      ((borderedInverse g hu r e).comp (borderedInclusion A))
    apply testGraph_injective A
    exact (smooth_borderedInverse g hu r e he (z+w)).choose_spec.1.trans <|
      (L.map_add z w).trans <| (congrArg₂ (·+·) (smooth_borderedInverse g hu r e he z).choose_spec.1.symm
        (smooth_borderedInverse g hu r e he w).choose_spec.1.symm).trans ((GraphHilbert.testGraph A).map_add _ _).symm
  map_smul' k z := by
    let A := operator g hu r 1
    let L := (ContinuousLinearMap.fst ℝ (GraphHilbert.Space A) ℝ).comp
      ((borderedInverse g hu r e).comp (borderedInclusion A))
    apply testGraph_injective A
    exact (smooth_borderedInverse g hu r e he (k • z)).choose_spec.1.trans <|
      (L.map_smul k z).trans <| (congrArg (k • ·) (smooth_borderedInverse g hu r e he z).choose_spec.1.symm).trans
        ((GraphHilbert.testGraph A).map_smul k _).symm

theorem borderedInverseCore_test (z : BorderedCore (operator g hu r 1)) :
    GraphHilbert.testGraph (operator g hu r 1) (borderedInverseCore g hu r e he z) =
      (borderedInverse g hu r e (borderedInclusion (operator g hu r 1) z)).1 :=
  (smooth_borderedInverse g hu r e he z).choose_spec.1

theorem borderedInverseCore_action (z : BorderedCore (operator g hu r 1)) :
    (operator g hu r 1) (borderedInverseCore g hu r e he z) = GraphHilbert.value (operator g hu r 1) z.1 -
      (borderedInverse g hu r e (borderedInclusion (operator g hu r 1) z)).2 • couplingTest g :=
  (smooth_borderedInverse g hu r e he z).choose_spec.2

variable [I.Boundaryless]

/-- Bounded smooth sources in the Hessian graph give uniformly H² smooth states. -/
theorem borderedInverseCore_order_two (z : ℕ → BorderedCore (operator g hu r 1)) (hz : ∀ n, ‖z n‖ ≤ 1) :
    UniformOrder g.frame g.vol 2 (fun n => field g (borderedInverseCore g hu r e he (z n))) := by
  let P := borderedInverse g hu r e
  let p := fun n => P (borderedInclusion (operator g hu r 1) (z n))
  let y := fun n => GraphHilbert.value (operator g hu r 1) (z n).1
  let v := fun n => borderedInverseCore g hu r e he (z n)
  have hp (n) : ‖p n‖ ≤ ‖P‖ := by
    apply (P.le_opNorm _).trans
    rw [(borderedInclusion_isometry (operator g hu r 1)).norm_map_of_map_zero (borderedInclusion (operator g hu r 1)).map_zero]
    exact mul_le_of_le_one_right (norm_nonneg P) (hz n)
  have hτ : ∃ C : ℝ, ∀ n, |(p n).2| ≤ C := ⟨‖P‖,fun n => (norm_snd_le (p n)).trans (hp n)⟩
  have hv : UniformOrder g.frame g.vol 1 (fun n => field g (v n)) := by
    apply (uniformOrder_one_iff g hu r 1 v).mpr
    refine ⟨‖P‖^2,fun n => ?_⟩
    rw [show GraphHilbert.testGraph (operator g hu r 1) (v n) = (p n).1 from borderedInverseCore_test g hu r e he _]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le (p n)).trans (hp n)) 2
  have hy : UniformOrder g.frame g.vol 1 (fun n => field g (y n)) := by
    apply (uniformOrder_one_iff g hu r 1 y).mpr
    refine ⟨1,fun n => ?_⟩
    change ‖((z n).1 : GraphHilbert.Space (operator g hu r 1))‖^2 ≤ 1
    rw [Completion.norm_coe]
    exact pow_le_one₀ (norm_nonneg _) ((norm_fst_le (z n)).trans (hz n))
  exact parameter_uniform_regularity g hu r v y (fun n => (p n).2) hτ
    (fun n => borderedInverseCore_action g hu r e he (z n)) hv.1 1 hy

end Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
