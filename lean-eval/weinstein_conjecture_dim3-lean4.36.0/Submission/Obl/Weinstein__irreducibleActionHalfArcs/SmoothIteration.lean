-- Adapted from this LOT tree, o008/x0017 at ea8ec44, SmoothIteration.lean.
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.BorderedInverse
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.MonopoleResidual

/-! # Smooth Picard iteration for the monopole graph equation -/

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

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r : ℝ)

/-- Pointwise bilinear multiplication preserves smooth tests. -/
def testProduct (B : Variation →L[ℝ] Variation →L[ℝ] Variation) : Domain g →ₗ[ℝ] Domain g →ₗ[ℝ] Domain g :=
  LinearMap.mk₂ ℝ (fun v w => ofSmooth g ((B.contDiff.contMDiff.comp (field_smooth g v)).clm_apply (field_smooth g w)))
    (fun v v' w => field_injective g (funext fun x => B.map_add₂ (field g v x) (field g v' x) (field g w x)))
    (fun k v w => field_injective g (funext fun x => B.map_smul₂ k (field g v x) (field g w x)))
    (fun v w w' => field_injective g (funext fun x => (B (field g v x)).map_add (field g w x) (field g w' x)))
    (fun k v w => field_injective g (funext fun x => (B (field g v x)).map_smul k (field g w x)))

/-- The variation-valued coefficient of the quadratic monopole terms. -/
def quadraticVariation : Variation →L[ℝ] Variation →L[ℝ] Variation :=
  (fiberEquiv.symm.toContinuousLinearMap.postcomp Variation).comp quadraticFiber

variable (e : BorderedSpace (operator g hu r 1) ≃L[ℝ] SectionL2 g × ℝ)
  (he : ∀ p, (e p).1 = parameterOperator g hu r p) [I.Boundaryless]

/-- Multiplying two smooth inverse states is a bounded bilinear operation on sources
with the first graph norm. Its output remains in the smooth, uncompleted core. -/
def borderedProduct (B : Variation →L[ℝ] Variation →L[ℝ] Variation) :
    BorderedCore (operator g hu r 1) →L[ℝ] BorderedCore (operator g hu r 1) →L[ℝ] GraphHilbert.Domain (operator g hu r 1) :=
  let A := operator g hu r 1
  let S := borderedInverseCore g hu r e he
  let L := ((testProduct g B).compl₁₂ S S).compr₂ (GraphHilbert.value A).symm.toLinearMap
  SobolevExtension.bilinear L (by
    let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
    intro v w hv hw
    let U := fun n => testProduct g B (S (v n)) (S (w n))
    have hU : UniformOrder g.frame g.vol 2 (fun n => field g (U n)) :=
      uniformOrder_bilinear _ _ B (productEmbeddings g) (productEmbeddings g) 0
        (fun n => field_smooth g (S (v n))) (fun n => field_smooth g (S (w n)))
        (borderedInverseCore_order_two g hu r e he v hv) (borderedInverseCore_order_two g hu r e he w hw)
    obtain ⟨C,hC⟩ := (uniformOrder_one_iff g hu r 1 U).mp hU.1
    refine ⟨Real.sqrt C,fun n => ?_⟩
    apply Real.le_sqrt_of_sq_le
    have hn := hC n
    change ‖((L (v n) (w n)) : GraphHilbert.Space A)‖^2 ≤ C at hn
    simpa only [Completion.norm_coe] using hn)

theorem borderedProduct_apply (B : Variation →L[ℝ] Variation →L[ℝ] Variation)
    (v w : BorderedCore (operator g hu r 1)) :
    GraphHilbert.value (operator g hu r 1) (borderedProduct g hu r e he B v w) =
      testProduct g B (borderedInverseCore g hu r e he v) (borderedInverseCore g hu r e he w) := rfl

/-- On smooth data, the strong quadratic coefficient gives exactly the measured
quadratic term of the monopole equation. -/
theorem quadraticProduct_measured (v w : Domain g) :
    smoothAsLp g (testProduct g quadraticVariation v w) =
      graphBilinear g hu r 1 quadraticFiber (GraphHilbert.testGraph (operator g hu r 1) v)
        (GraphHilbert.testGraph (operator g hu r 1) w) := by
  apply Lp.ext
  filter_upwards [smoothAsLp_ae g (testProduct g quadraticVariation v w),
    graphBilinear_test g hu r 1 quadraticFiber v w] with x hx hy
  rw [hx,hy]
  exact fiberEquiv.apply_symm_apply _

end Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
