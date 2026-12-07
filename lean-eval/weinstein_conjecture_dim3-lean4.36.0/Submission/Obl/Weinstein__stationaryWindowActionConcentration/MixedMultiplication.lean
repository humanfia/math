-- Adapted from this LOT tree, o058/x0147 at 7a7615f, MixedMultiplication.lean.
-- Adapted from this LOT tree, o028/x0139 at 28a70e1, MixedMultiplication.lean.
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.ShiftedEstimates
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.SmoothIteration

/-! # Multiplication with one argument in the second Hessian domain -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryWindowActionConcentration.MixedMultiplication

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__coulombMonopoleChartBounds

section Product
open MeasureTheory Set
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] (f : Frame I M) (μ : Measure M)
  {V W Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable [CompactSpace M] [BorelSpace M] [IsFiniteMeasure μ]

-- These two low-order estimates are adapted from the private lemmas in this LOT
-- tree, o051, Weinstein__coulombMonopoleChartBounds/SobolevProducts.lean,
-- itself adapted from o041/x0078 at 6fc1e5e, SobolevProducts.lean.
private theorem bilinear_fourth (B : V →L[ℝ] W →L[ℝ] Y) {U : ℕ → M → V} {Z : ℕ → M → W}
    (hU : ∀ n, Continuous (U n)) (hZ : ∀ n, Continuous (Z n))
    (u : ∃ A : ℝ, ∀ n, (∫ x, ‖U n x‖^4 ∂μ) ≤ A) (z : ∃ C : ℝ, ∀ n, (∫ x, ‖Z n x‖^4 ∂μ) ≤ C) :
    UniformOrder f μ 0 (fun n x => B (U n x) (Z n x)) := by
  obtain ⟨A,hA⟩ := u
  obtain ⟨C,hC⟩ := z
  refine ⟨‖B‖^2 * (A+C),fun n => ?_⟩
  have h₁ : Integrable (fun x => ‖U n x‖^4) μ := ((hU n).norm.pow 4).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable (fun x => ‖Z n x‖^4) μ := ((hZ n).norm.pow 4).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hu := (B.continuous.comp (hU n)).clm_apply (hZ n)
  calc
    _ ≤ ∫ x, ‖B‖^2 * (‖U n x‖^4 + ‖Z n x‖^4) ∂μ := by
      apply integral_mono ((hu.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) ((h₁.add h₂).const_mul _)
      intro x
      change ‖B (U n x) (Z n x)‖^2 ≤ ‖B‖^2 * (‖U n x‖^4 + ‖Z n x‖^4)
      apply (pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm₂ ..) 2).trans
      rw [mul_assoc, mul_pow, mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith only [sq_nonneg (‖U n x‖^2 - ‖Z n x‖^2), sq_nonneg (‖U n x‖^2), sq_nonneg (‖Z n x‖^2)]
    _ ≤ _ := by rw [integral_const_mul, integral_add h₁ h₂]; exact mul_le_mul_of_nonneg_left (add_le_add (hA n) (hC n)) (sq_nonneg _)

private theorem bilinear_first (B : V →L[ℝ] W →L[ℝ] Y) (eV : ProductEmbeddings f μ V) (eW : ProductEmbeddings f μ W)
    {U : ℕ → M → V} {Z : ℕ → M → W} (hU : ∀ n, ContMDiff I 𝓘(ℝ,V) ∞ (U n))
    (hZ : ∀ n, ContMDiff I 𝓘(ℝ,W) ∞ (Z n)) (u : UniformOrder f μ 2 U) (z : UniformOrder f μ 1 Z) :
    UniformOrder f μ 1 (fun n x => B (U n x) (Z n x)) := by
  have us := eV.sup U hU u
  have zf := eW.fourth Z hZ z
  refine ⟨uniformOrder_zero_bilinear_sup f μ B (fun n => (hU n).continuous) (fun n => (hZ n).continuous) us z.1,fun j => ?_⟩
  have hD n := frame_deriv_smooth f (hU n) j
  have hD' n := frame_deriv_smooth f (hZ n) j
  have hd n := funext (frame_deriv_bilinear f B (hU n) (hZ n) j)
  simp_rw [hd]
  exact uniformOrder_add f μ 0 (fun n => (B.contDiff.contMDiff.comp (hD n)).clm_apply (hZ n))
    (fun n => (B.contDiff.contMDiff.comp (hU n)).clm_apply (hD' n))
    (bilinear_fourth f μ B (fun n => (hD n).continuous) (fun n => (hZ n).continuous) (eV.fourth _ hD (u.2 j)) zf)
    (uniformOrder_zero_bilinear_sup f μ B (fun n => (hU n).continuous) (fun n => (hD' n).continuous) us (z.2 j))

end Product

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Lib.FramedHessianL2
open Set MeasureTheory UniformSpace Filter Function
open scoped Manifold ContDiff Topology
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

local notation "A" => operator g hu r t
local notation "J" => graphValue g hu r t
local notation "S" => ShiftedHessian.inverse g hu r t
local notation "X" => GraphHilbert.Space A
local notation "D₁" => GraphHilbert.Domain A

private theorem core_order (z : ℕ → D₁) (hz : ∀ n, ‖z n‖ ≤ 1) :
    UniformOrder g.frame g.vol 1 (fun n => field g (GraphHilbert.value A (z n))) := by
  apply (uniformOrder_one_iff g hu r t _).mpr
  refine ⟨1,fun n => ?_⟩
  change ‖(z n : X)‖^2 ≤ 1
  rw [Completion.norm_coe]
  exact pow_le_one₀ (norm_nonneg _) (hz n)

/-- The product of a graph-core section with the inverse of a graph-core
source is bounded in the graph norm. -/
def core (B : Variation →L[ℝ] Variation →L[ℝ] Variation) : D₁ →L[ℝ] D₁ →L[ℝ] X :=
  let v := (GraphHilbert.value A).toLinearMap
  let w := (ShiftedHessian.inverseCoreLinear g hu r t).comp v
  let L := ((testProduct g B).compl₁₂ v w).compr₂ (GraphHilbert.testGraph A)
  SobolevExtension.bilinear L (by
    let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
    intro z y hz hy
    have h := bilinear_first g.frame g.vol B.flip (productEmbeddings g) (productEmbeddings g)
      (fun n => field_smooth g (w (y n))) (fun n => field_smooth g (v (z n)))
      (ShiftedHessian.inverseCore_uniform g hu r t 1 (fun n => v (y n)) (core_order g hu r t y hy))
      (core_order g hu r t z hz)
    obtain ⟨C,hC⟩ := (uniformOrder_one_iff g hu r t (fun n => testProduct g B (v (z n)) (w (y n)))).mp h
    exact ⟨Real.sqrt C,fun n => Real.le_sqrt_of_sq_le (hC n)⟩)

/-- Extension of the mixed product to completed sections and sources. -/
def mixed (B : Variation →L[ℝ] Variation →L[ℝ] Variation) : X →L[ℝ] X →L[ℝ] X :=
  SobolevExtension.extendBilinear (core g hu r t B) Completion.toComplL

theorem mixed_test (B : Variation →L[ℝ] Variation →L[ℝ] Variation) (v y : Domain g) :
    mixed g hu r t B (GraphHilbert.testGraph A v) (GraphHilbert.testGraph A y) =
      GraphHilbert.testGraph A (testProduct g B v (ShiftedHessian.inverseCore g hu r t y)) :=
  SobolevExtension.extendBilinear_eq (core g hu r t B) Completion.toComplL
    Completion.denseRange_coe (Completion.isUniformInducing_coe _) ((GraphHilbert.value A).symm v)
      ((GraphHilbert.value A).symm y)

/-- The lifted product agrees with the measured product on every graph input. -/
theorem mixed_value (B : Variation →L[ℝ] Variation →L[ℝ] Variation)
    (D : X →L[ℝ] X →L[ℝ] SectionL2 g)
    (test : ∀ v w : Domain g, smoothAsLp g (testProduct g B v w) =
      D (GraphHilbert.testGraph A v) (GraphHilbert.testGraph A w))
    (e z : X) : J (mixed g hu r t B e z) = D e (S (J z)) := by
  let F := mixed g hu r t B
  apply isClosed_property2 (p := fun e z : X => J (F e z) = D e (S (J z)))
    (GraphHilbert.dense_testGraph A) _ _ e z
  · exact isClosed_eq ((J).continuous.comp ((F.continuous.comp continuous_fst).clm_apply continuous_snd))
      ((D.continuous.comp continuous_fst).clm_apply ((S).continuous.comp ((J).continuous.comp continuous_snd)))
  · intro v y
    change J (mixed g hu r t B _ _) = _
    rw [mixed_test,graphValue_test,physicalEquiv_coe,graphValue_test,physicalEquiv_coe,
      ← ShiftedHessian.inverseCore_test,test]

end Submission.Obl.Weinstein__stationaryWindowActionConcentration.MixedMultiplication
