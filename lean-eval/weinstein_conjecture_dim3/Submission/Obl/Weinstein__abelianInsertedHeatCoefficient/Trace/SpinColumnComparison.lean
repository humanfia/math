-- Adapted from this LOT tree, o022/x0046 at b2372b6, Submission/Obl/Weinstein__abelianDiracGradingAsymptotic/SpinColumnComparison.lean.
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace.SpinHeatRows
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace.ColumnTrace

/-! # Comparing the actual inserted trace with physical trial columns -/

noncomputable section

namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole
open Submission.Lib.FramedHessianL2 Submission.Lib.FramedHeatTrace
open MeasureTheory Real Set
open scoped Manifold ContDiff RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  [BorelSpace M] [CompactSpace M] [IsFiniteMeasure g.vol]
  {r s : ℝ} {u : Configuration I M} (m : Modes g r u s)

omit [BorelSpace M] [CompactSpace M] [IsFiniteMeasure g.vol] in
theorem trueSpinRow_mass {W : ℝ} (hW : W ≠ 0)
    (hm : Summable (fun i => Real.exp (-((m.ev i/W)^2) / 4))) (S : Finset m.carrier) :
    ∑ i ∈ S, ‖trueSpinRow g m (1/(2*W^2)) i‖^2 ≤ ∑' i, Real.exp (-((m.ev i/W)^2) / 4) := by
  apply (Finset.sum_le_sum (g := fun i => Real.exp (-((m.ev i/W)^2) / 4)) ?_).trans
    (hm.sum_le_tsum S (fun _ _ => exp_nonneg _))
  intro i _
  let z := exp (-(1/(2*W^2))*(m.ev i)^2)
  have h : ‖trueSpinRow g m (1/(2*W^2)) i‖ ≤ z := by
    rw [trueSpinRow, norm_smul, Real.norm_of_nonneg (exp_nonneg _)]
    exact mul_le_of_le_one_right (exp_nonneg _) (spinMode_norm g m i)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  rw [show z^2 = exp (-((m.ev i/W)^2)) by
    rw [sq, ← Real.exp_add]
    congr 1
    field_simp [z]
    ring]
  exact exp_le_exp.mpr (by nlinarith only [sq_nonneg (m.ev i / W)])

/-- Integrated Parseval for the actual physical L² insertion on trial rows.
The columns act on the four-dimensional real spin fiber. -/
theorem spin_trial_hasSum [Countable m.carrier] (P : OneForm I (M := M))
    (K : M → SpinHilbert →L[ℝ] SectionL2 g) (Y : m.carrier → SpinL2 g)
    (hY : ∀ i, ⇑(Y i) =ᵐ[g.vol] fun x => (K x).adjoint (m.basis i))
    (hI : Integrable (fun x => ‖spinAction g P x‖ * ∑ j, ‖K x (spinBasis j)‖^2) g.vol) :
    HasSum (fun i => ⟪spinMultiplication g P (Y i),Y i⟫)
      (∫ x, ∑ j, ⟪K x (spinAction g P x (spinBasis j)), K x (spinBasis j)⟫ ∂g.vol) := by
  let A := spinMultiplication g P
  let q i x := inner ℝ (spinAction g P x ((K x).adjoint (m.basis i))) ((K x).adjoint (m.basis i))
  have he (i) : (fun x => ⟪(A (Y i)) x,Y i x⟫) =ᵐ[g.vol] q i := by
    filter_upwards [spinMultiplication_apply g P (Y i), hY i] with x h h'
    change ⟪(spinMultiplication g P (Y i)) x,Y i x⟫ = _
    rw [h,h']
  have hm (i) : AEStronglyMeasurable (q i) g.vol :=
    ((Lp.aestronglyMeasurable (A (Y i))).inner (𝕜 := ℝ) (Lp.aestronglyMeasurable (Y i))).congr (he i)
  apply (integrated_column_trace g.vol m.basis spinBasis K (spinAction g P) hm hI).congr_fun
  intro i
  exact (L2.inner_def ..).trans (integral_congr_ae (he i))

/-- The normalized trace error follows directly from a Hilbert–Schmidt bound
on the physical heat rows minus the trial rows. -/
theorem physical_column_trace_error (P : OneForm I (M := M)) {W D N : ℝ} (hW : 0 < W)
    (hD : 0 ≤ D) (hN : 0 ≤ N)
    (hm : Summable (fun i => Real.exp (-((m.ev i/W)^2) / 4)))
    (hcount : (∑' i, Real.exp (-((m.ev i/W)^2) / 4)) ≤ N^2)
    (K : M → SpinHilbert →L[ℝ] SectionL2 g) (Y : m.carrier → SpinL2 g)
    (hY : ∀ i, ⇑(Y i) =ᵐ[g.vol] fun x => (K x).adjoint (m.basis i))
    (hI : Integrable (fun x => ‖spinAction g P x‖ * ∑ j, ‖K x (spinBasis j)‖^2) g.vol)
    (hd : ∀ S : Finset m.carrier,
      ∑ i ∈ S, ‖trueSpinRow g m (1/(2*W^2)) i - Y i‖^2 ≤ D^2) :
    let n := (√π)⁻¹ * W⁻¹
    |m.insertedTrace P W - n * (∫ x, ∑ j, ⟪K x (spinAction g P x (spinBasis j)),K x (spinBasis j)⟫ ∂g.vol)| ≤
      n * (‖spinMultiplication g P‖*D*(2*N+D)) := by
  have hcs := hm.countable_support
  have hsupp : Function.support (fun i => Real.exp (-((m.ev i/W)^2) / 4)) = univ :=
    eq_univ_of_forall fun _ => (exp_pos _).ne'
  rw [hsupp, countable_univ_iff] at hcs
  let := hcs
  have h := compare_row_sums (spinMultiplication g P) (trueSpinRow g m (1/(2*W^2))) Y hD hN
    hd (fun S => (trueSpinRow_mass g m hW.ne' hm S).trans hcount) (spin_trial_hasSum g m P K Y hY hI)
  dsimp only
  rw [insertedTrace_spinRows g m P hW.ne', ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (√π)⁻¹*W⁻¹)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace
