-- Adapted from this LOT tree, o022/x0046 at 81bfcd7, Submission/Obl/Weinstein__abelianDiracGradingAsymptotic/LocalizedRows.lean.
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace.SpinColumnComparison
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace.ChartWeights

/-! # Localized spin rows with squared chart weights -/

noncomputable section

namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole
open Submission.Lib.FramedHessianL2 Submission.Lib.FramedHeatTrace
open MeasureTheory Set Real
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  [BorelSpace M] [CompactSpace M] [IsFiniteMeasure g.vol]

def weightedSpin (χ : C(M,ℝ)) : SpinL2 g →L[ℝ] SpinL2 g :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := SpinHilbert)).holderL g.vol ∞ 2 2
    (ContinuousMap.toLp ∞ g.vol ℝ χ)

theorem weightedSpin_apply (χ : C(M,ℝ)) (v : SpinL2 g) :
    ⇑(weightedSpin g χ v) =ᵐ[g.vol] fun x => χ x • v x := by
  let W := ContinuousMap.toLp ∞ g.vol ℝ χ
  have h := (ContinuousLinearMap.lsmul ℝ ℝ (E := SpinHilbert)).coeFn_holder (r := 2) W v
  filter_upwards [h, ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℝ) g.vol χ]
    with x hx hx'
  exact hx.trans (congrArg (fun a : ℝ => a • v x) hx')

theorem weightedSpin_norm (χ : C(M,ℝ)) (hχ : ∀ x, |χ x| ≤ 1) (v : SpinL2 g) :
    ‖weightedSpin g χ v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [weightedSpin_apply g χ v] with x hx
  rw [hx, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ x)

/-- The source insertion is exactly the sum of the chart-local insertions
when the chart weights have squared sum one. -/
theorem weightedSpin_diagonal {J : Type*} [Fintype J] (χ : J → C(M,ℝ))
    (hone : ∀ x, ∑ j, (χ j x)^2 = 1) (P : OneForm I (M := M)) (v : SpinL2 g) :
    ∑ j, ⟪spinMultiplication g P (weightedSpin g (χ j) v),weightedSpin g (χ j) v⟫ =
      ⟪spinMultiplication g P v,v⟫ := by
  let Z (j : J) := weightedSpin g (χ j) v
  let A := spinMultiplication g P
  change (∑ j, ⟪A (Z j),Z j⟫) = ⟪A v,v⟫
  simp only [L2.inner_def]
  rw [← integral_finsetSum Finset.univ (fun j _ => L2.integrable_inner (𝕜 := ℝ) (A (Z j)) (Z j))]
  apply integral_congr_ae
  have hz : ∀ᵐ x ∂g.vol, ∀ j, Z j x = χ j x • v x :=
    ae_all_iff.mpr (fun j => weightedSpin_apply g (χ j) v)
  have ha : ∀ᵐ x ∂g.vol, ∀ j, A (Z j) x = spinAction g P x (Z j x) :=
    ae_all_iff.mpr (fun j => spinMultiplication_apply g P (Z j))
  filter_upwards [hz,ha,spinMultiplication_apply g P v] with x h₁ h₂ h₃
  have h (j : J) : ⟪A (Z j) x,Z j x⟫ = (χ j x)^2 * ⟪spinAction g P x (v x),v x⟫ := by
    rw [h₂ j,h₁ j,map_smul,real_inner_smul_left,real_inner_smul_right]
    ring
  change A v x = _ at h₃
  simp only [h, ← Finset.sum_mul, hone, one_mul, h₃]

/-- Add the comparisons from the individual charts. Each trial trace is
evaluated using columns from just its own chart. -/
theorem localized_trace_error {J : Type*} [Fintype J] {r s : ℝ} {u : Configuration I M}
    (m : Modes g r u s) (χ : J → C(M,ℝ)) (hχ : ∀ j x, |χ j x| ≤ 1)
    (hone : ∀ x, ∑ j, (χ j x)^2 = 1) (P : OneForm I (M := M)) {W D N : ℝ}
    (hW : 0 < W) (hD : 0 ≤ D) (hN : 0 ≤ N)
    (hm : Summable (fun i => Real.exp (-((m.ev i/W)^2) / 4)))
    (hcount : (∑' i, Real.exp (-((m.ev i/W)^2) / 4)) ≤ N^2)
    (Y : J → m.carrier → SpinL2 g) (v : J → ℝ)
    (hY : ∀ j, HasSum (fun i => ⟪spinMultiplication g P (Y j i),Y j i⟫) (v j))
    (hd : ∀ j (S : Finset m.carrier), ∑ i ∈ S,
      ‖weightedSpin g (χ j) (trueSpinRow g m (1/(2*W^2)) i) - Y j i‖^2 ≤ D^2) :
    let n := (√π)⁻¹ * W⁻¹
    |m.insertedTrace P W - n * ∑ j, v j| ≤
      n * (Fintype.card J * (‖spinMultiplication g P‖*D*(2*N+D))) := by
  let X := trueSpinRow g m (1/(2*W^2))
  let Z (j : J) (i : m.carrier) := weightedSpin g (χ j) (X i)
  let A := spinMultiplication g P
  let q (j : J) (i : m.carrier) := inner ℝ (A (Z j i)) (Z j i)
  have hcol (j) (S : Finset m.carrier) : ∑ i ∈ S, ‖Z j i‖^2 ≤ N^2 := by
    apply (Finset.sum_le_sum (g := fun i => ‖X i‖^2) (fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (weightedSpin_norm g (χ j) (hχ j) (X i)) 2)).trans
    exact (trueSpinRow_mass g m hW.ne' hm S).trans hcount
  have hsum (j) : Summable (q j) := by
    apply summable_abs_iff.mp
    apply summable_of_sum_le (fun i => abs_nonneg (q j i)) (c := ‖A‖ * N^2)
    intro S
    apply (Finset.sum_le_sum (g := fun i => ‖A‖*‖Z j i‖^2) fun i _ => ?_).trans
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hcol j S) (norm_nonneg _)
    · exact (norm_inner_le_norm (𝕜 := ℝ) (A (Z j i)) (Z j i)).trans
        ((mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)).trans_eq (by ring))
  have htot := hasSum_sum (s := Finset.univ) (fun j _ => (hsum j).hasSum)
  have he : (∑' i, ⟪A (X i),X i⟫) = ∑ j, ∑' i, q j i :=
    (htot.congr_fun (fun i => (weightedSpin_diagonal g χ hone P (X i)).symm)).tsum_eq
  have hloc j : |(∑' i, q j i) - v j| ≤ ‖A‖*D*(2*N+D) :=
    compare_row_sums A (Z j) (Y j) hD hN (hd j) (hcol j) (hY j)
  have htotal : |(∑' i, ⟪A (X i),X i⟫) - ∑ j, v j| ≤ Fintype.card J*(‖A‖*D*(2*N+D)) := by
    rw [he, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hloc j)
  dsimp only
  rw [insertedTrace_spinRows g m P hW.ne', ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (√π)⁻¹*W⁻¹)]
  exact mul_le_mul_of_nonneg_left htotal (by positivity)

end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace
