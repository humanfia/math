import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace.KernelBridge
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace.LocalizedRows
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry.Localization
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.PhysicalTrial

/-! # Summing the signed spectral comparison over the source charts -/

noncomputable section
namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedHeatColumns
open Submission.Lib.FramedWeitzenbock Submission.Lib.FramedHessianL2 Submission.Lib.FramedHeatTrace
open Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry
open Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution
open MeasureTheory Real Set
open scoped Manifold ContDiff RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  [IsFiniteMeasure g.vol] {r s : ℝ} {u : Configuration I M}

/-- Signed difference of one localized exact diagonal and the corresponding
diagonal of the trial kernel, before normalization. -/
def chartDifference (m : Modes g r u s) (χ : C(M,ℝ)) (P : OneForm I (M := M))
    (K : C(M × M,SpinEnd)) (W : ℝ) (n : m.carrier) : ℝ :=
  let z := weightedSpin g χ (spinMode g m n)
  let y := PhysicalTrial.row g m (rowKernelMap M K) n
  exp (-((m.ev n/W)^2)) * inner ℝ z (spinMultiplication g P z) -
    inner ℝ y (spinMultiplication g P y)

/-- A normalized error bound for each chart adds across the squared
partition of unity. Matrix Parseval evaluates the trial diagonal exactly. -/
theorem trialTrace_of_chart_differences (m : Modes g r u s) [Countable m.carrier]
    (L : Localization g.frame c) (Q : OneForm I (M := M)) (G : TwoForm I (M := M))
    (P : OneForm I (M := M)) {W D : ℝ} (hW : 0 < W)
    (K : Fin c.size → C(M × M,SpinEnd))
    (hK : ∀ i x y, K i (x,y) = kernel L Q G i (1/(2*W^2)) x y)
    (h : ∀ i, let q := chartDifference g m ((chartCutoffsOfLocalization L).χ i) P (K i) W
      Summable (fun n => ‖q n‖) ∧ W⁻¹ * (∑' n, ‖q n‖) ≤ D) :
    |m.insertedTrace P W - trialTrace g L Q G P W| ≤ (√π)⁻¹ * (c.size * D) := by
  let χ := (chartCutoffsOfLocalization L).χ
  let B := spinMultiplication g P
  let Z i n := weightedSpin g (χ i) (spinMode g m n)
  let Y i n := PhysicalTrial.row g m (rowKernelMap M (K i)) n
  let q i := chartDifference g m (χ i) P (K i) W
  let v (i : Fin c.size) := ∫ x, ∫ y, matrixInsertion (K i (x,y))
    (g.frame.components P x) ∂g.vol ∂g.vol
  have hq i : Summable (q i) := (h i).1.of_norm
  have hv i : HasSum (fun n => inner ℝ (Y i n) (B (Y i n))) (v i) := by
    exact (matrixRows_hasSum g m (K i) P).congr_fun fun n => real_inner_comm _ _
  have hd i : HasSum (fun n => exp (-((m.ev n/W)^2))*inner ℝ (B (Z i n)) (Z i n))
      ((∑' n, q i n) + v i) := by
    apply ((hq i).hasSum.add (hv i)).congr_fun
    intro n
    change _ = (_ - _) + _
    rw [sub_add_cancel,real_inner_comm (B (Z i n))]
  have htotal : HasSum (fun n : m.carrier => exp (-((m.ev n/W)^2))*potentialElement g P n.val n.val)
      (∑ i, ((∑' n, q i n) + v i)) := by
    apply (hasSum_sum (s := Finset.univ) (fun i _ => hd i)).congr_fun
    intro n
    rw [← spinMode_diagonal g m P n, ← weightedSpin_diagonal g χ L.sum_sq P (spinMode g m n),
      Finset.mul_sum]
  let N := (√π)⁻¹ * W⁻¹
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have htrue : m.insertedTrace P W = N * ∑ i, ((∑' n, q i n) + v i) := by
    apply HasSum.tsum_eq
    apply (htotal.mul_left N).congr_fun
    intro n
    change (√π)⁻¹ * _ * (W⁻¹ * _) = N * (_ * _)
    dsimp only [N]
    ring
  have htrial : trialTrace g L Q G P W = N * ∑ i, v i := by
    simp only [trialTrace,N,v,matrixInsertion,hK]
    rfl
  have hsum : |∑ i, ∑' n, q i n| ≤ ∑ i, ∑' n, ‖q i n‖ :=
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun i _ => norm_tsum_le_tsum_norm (h i).1))
  rw [htrue,htrial,Finset.sum_add_distrib,← mul_sub,add_sub_cancel_right,abs_mul,abs_of_nonneg hN]
  calc
    _ ≤ N * ∑ i, ∑' n, ‖q i n‖ := mul_le_mul_of_nonneg_left hsum hN
    _ = (√π)⁻¹ * ∑ i, W⁻¹ * ∑' n, ‖q i n‖ := by dsimp only [N]; rw [mul_assoc,Finset.mul_sum]
    _ ≤ (√π)⁻¹ * ∑ _i : Fin c.size, D :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (h i).2) (by positivity)
    _ = _ := by simp

end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace
