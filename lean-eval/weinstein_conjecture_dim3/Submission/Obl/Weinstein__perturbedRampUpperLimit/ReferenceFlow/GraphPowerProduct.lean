-- Adapted from this LOT tree, o058/x0145 at a0036ea, GraphPowerProduct.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ShiftPowers
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.MixedMultiplication

/-! # Multiplication in the higher shifted Hessian domains -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.GraphPowerProduct

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__coulombMonopoleChartBounds
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Set Filter Function MeasureTheory UniformSpace ShiftedHessian
open scoped Topology ContDiff Manifold
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

local notation "A" => operator g hu r t
local notation "J" => graphValue g hu r t
local notation "G" => graphInverse g hu r t
local notation "V" => inverseCoreLinear g hu r t
local notation "U" => forwardCore g hu r t
local notation "X" => GraphHilbert.Space A
local notation "D₁" => GraphHilbert.Domain A

/-- Conjugate a pointwise bilinear product by a positive power of the shifted
inverse. Its smooth graph core estimate is the Sobolev algebra estimate
at framed order k+2. -/
def core (k : ℕ) (B : Variation →L[ℝ] Variation →L[ℝ] Variation) : D₁ →L[ℝ] D₁ →L[ℝ] X :=
  let v := (GraphHilbert.value A).toLinearMap
  let w := (V^(k+1)).comp v
  let q := ((testProduct g B).compl₁₂ w w).compr₂ ((GraphHilbert.testGraph A).comp (U^(k+1)))
  SobolevExtension.bilinear q (by
    let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
    intro z y hz hy
    have high (s : ℕ → D₁) (hs : ∀ n, ‖s n‖ ≤ 1) :
        UniformOrder g.frame g.vol (k+2) (fun n => field g (w (s n))) := by
      have low : UniformOrder g.frame g.vol 1 (fun n => field g (v (s n))) := by
        apply (uniformOrder_one_iff g hu r t _).mpr
        refine ⟨1,fun n => ?_⟩
        change ‖(s n : X)‖^2 ≤ 1
        rw [Completion.norm_coe]
        exact pow_le_one₀ (norm_nonneg _) (hs n)
      have h := inverse_pow_order g hu r t (k+1) 1 _ low
      simpa only [w,LinearMap.comp_apply,show 1+(k+1) = k+2 by omega] using h
    let pair n := testProduct g B (w (z n)) (w (y n))
    have hp : UniformOrder g.frame g.vol (k+2) (fun n => field g (pair n)) :=
      uniformOrder_bilinear _ _ B (productEmbeddings g) (productEmbeddings g) k
        (fun n => field_smooth g (w (z n))) (fun n => field_smooth g (w (y n))) (high z hz) (high y hy)
    have ho := forward_pow_order g hu r t (k+1) 1 pair (by simpa only [show 1+(k+1) = k+2 by omega] using hp)
    obtain ⟨C,hC⟩ := (uniformOrder_one_iff g hu r t _).mp ho
    exact ⟨Real.sqrt C,fun n => Real.le_sqrt_of_sq_le (hC n)⟩)

/-- The pointwise product in the completed spatial domain of order k+2. -/
def product (k : ℕ) (B : Variation →L[ℝ] Variation →L[ℝ] Variation) : X →L[ℝ] X →L[ℝ] X :=
  SobolevExtension.extendBilinear (core g hu r t k B) Completion.toComplL

theorem product_test (k : ℕ) (B : Variation →L[ℝ] Variation →L[ℝ] Variation) (v w : Domain g) :
    product g hu r t k B (GraphHilbert.testGraph A v) (GraphHilbert.testGraph A w) =
      GraphHilbert.testGraph A ((U^(k+1)) (testProduct g B ((V^(k+1)) v) ((V^(k+1)) w))) :=
  SobolevExtension.extendBilinear_eq (core g hu r t k B) Completion.toComplL
    Completion.denseRange_coe (Completion.isUniformInducing_coe _) ((GraphHilbert.value A).symm v)
      ((GraphHilbert.value A).symm w)

theorem product_value (k : ℕ) (B : Variation →L[ℝ] Variation →L[ℝ] Variation)
    (D : X →L[ℝ] X →L[ℝ] SectionL2 g)
    (test : ∀ v w : Domain g, smoothAsLp g (testProduct g B v w) =
      D (GraphHilbert.testGraph A v) (GraphHilbert.testGraph A w)) (x y : X) :
    J ((G^(k+1)) (product g hu r t k B x y)) = D ((G^(k+1)) x) ((G^(k+1)) y) := by
  let Q := product g hu r t k B
  let Gk := G^(k+1)
  apply isClosed_property2 (p := fun x y : X => J (Gk (Q x y)) = D (Gk x) (Gk y))
    (GraphHilbert.dense_testGraph A) _ _ x y
  · exact isClosed_eq ((J).continuous.comp (Gk.continuous.comp ((Q.continuous.comp continuous_fst).clm_apply continuous_snd)))
      ((D.continuous.comp (Gk.continuous.comp continuous_fst)).clm_apply (Gk.continuous.comp continuous_snd))
  · intro v w
    simp only [Q,Gk,product_test,graphInverse_pow_test,inverse_forward_pow,graphValue_test,physicalEquiv_coe,test]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.GraphPowerProduct
