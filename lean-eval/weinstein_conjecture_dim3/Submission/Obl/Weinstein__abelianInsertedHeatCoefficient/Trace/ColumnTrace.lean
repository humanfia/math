-- Adapted from this LOT tree, o022/x0046 at b2372b6, Submission/Obl/Weinstein__abelianDiracGradingAsymptotic/ColumnTrace.lean.
import Mathlib

/-! # Parseval's identity for the trace of squared heat columns

At a source point the columns form an operator from the finite spin fiber
to the physical Hilbert space. Its adjoint evaluates a spectral row there.
-/

noncomputable section

namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace

open MeasureTheory
open scoped RealInnerProductSpace

variable {H V ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [Fintype κ]

private theorem column_expansion (e : OrthonormalBasis κ ℝ V) (K : V →L[ℝ] H)
    (A : V →L[ℝ] V) (y : H) :
    ⟪A (K.adjoint y), K.adjoint y⟫ =
      ∑ j, ⟪K (A (e j)), y⟫ * ⟪y, K (e j)⟫ := by
  let z := K.adjoint y
  calc
    ⟪A z, z⟫ = ⟪A (∑ j, (e.repr z j) • e j), z⟫ :=
      congrArg (fun u => inner ℝ (A u) z) (e.sum_repr z).symm
    _ = _ := by
      rw [map_sum, sum_inner]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, real_inner_smul_left, e.repr_apply_apply, real_inner_comm z (e j)]
      change ⟪K.adjoint y, e j⟫ * ⟪A (e j), K.adjoint y⟫ = _
      rw [K.adjoint_inner_left, K.adjoint_inner_right, mul_comm]

/-- Summing the inserted adjoint-row diagonal over any physical Hilbert basis
gives the trace computed with the finite source fiber basis. -/
theorem column_trace_hasSum (b : HilbertBasis ι ℝ H) (e : OrthonormalBasis κ ℝ V)
    (K : V →L[ℝ] H) (A : V →L[ℝ] V) :
    HasSum (fun i => ⟪A (K.adjoint (b i)), K.adjoint (b i)⟫)
      (∑ j, ⟪K (A (e j)), K (e j)⟫) := by
  simp_rw [column_expansion e]
  exact hasSum_sum fun j _ => b.hasSum_inner_mul_inner (K (A (e j))) (K (e j))

theorem column_squares_hasSum (b : HilbertBasis ι ℝ H) (e : OrthonormalBasis κ ℝ V)
    (K : V →L[ℝ] H) :
    HasSum (fun i => ‖K.adjoint (b i)‖^2) (∑ j, ‖K (e j)‖^2) := by
  simpa only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] using
    column_trace_hasSum b e K (ContinuousLinearMap.id ℝ V)

/-- Integrated squared-column trace. Absolute summability follows from the
integral of the column masses times the insertion norm. -/
theorem integrated_column_trace [Countable ι] {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (b : HilbertBasis ι ℝ H) (e : OrthonormalBasis κ ℝ V)
    (K : X → V →L[ℝ] H) (A : X → V →L[ℝ] V)
    (hm : ∀ i, AEStronglyMeasurable (fun x => ⟪A x ((K x).adjoint (b i)), (K x).adjoint (b i)⟫) μ)
    (hI : Integrable (fun x => ‖A x‖ * ∑ j, ‖K x (e j)‖^2) μ) :
    HasSum (fun i => ∫ x, ⟪A x ((K x).adjoint (b i)), (K x).adjoint (b i)⟫ ∂μ)
      (∫ x, ∑ j, ⟪K x (A x (e j)), K x (e j)⟫ ∂μ) := by
  let B (i : ι) (x : X) := ‖A x‖ * ‖(K x).adjoint (b i)‖^2
  have hsum (x) := (column_squares_hasSum b e (K x)).mul_left ‖A x‖
  apply hasSum_integral_of_dominated_convergence B hm
  · intro i
    apply Filter.Eventually.of_forall
    intro x
    let z := (K x).adjoint (b i)
    exact (norm_inner_le_norm (𝕜 := ℝ) (A x z) z).trans
      ((mul_le_mul_of_nonneg_right ((A x).le_opNorm z) (norm_nonneg _)).trans_eq
        (by dsimp [B,z]; ring))
  · exact Filter.Eventually.of_forall fun x => (hsum x).summable
  · simpa only [B, fun x => (hsum x).tsum_eq] using hI
  · exact Filter.Eventually.of_forall fun x => column_trace_hasSum b e (K x) (A x)

omit [CompleteSpace H] in
/-- A Hilbert–Schmidt error estimate for rows and a bound on the exact heat
rows control the signed trace against its already-evaluated column sum. -/
theorem compare_row_sums (A : H →L[ℝ] H) (X Y : ι → H) {D E value : ℝ}
    (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hd : ∀ S : Finset ι, ∑ i ∈ S, ‖X i - Y i‖^2 ≤ D^2)
    (hx : ∀ S : Finset ι, ∑ i ∈ S, ‖X i‖^2 ≤ E^2)
    (hY : HasSum (fun i => ⟪A (Y i),Y i⟫) value) :
    |(∑' i, ⟪A (X i),X i⟫) - value| ≤ ‖A‖*D*(2*E+D) := by
  let δ i := X i-Y i
  let q i := ⟪A (X i),X i⟫ - ⟪A (Y i),Y i⟫
  have hinner (v w : H) : |⟪A v,w⟫| ≤ ‖A‖*‖v‖*‖w‖ :=
    (norm_inner_le_norm (𝕜 := ℝ) (A v) w).trans
      (mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg w))
  have hterm (i) : |q i| ≤ ‖A‖ * (2*(‖δ i‖*‖X i‖) + ‖δ i‖^2) := by
    have heq : q i = (⟪A (δ i),X i⟫ + ⟪A (X i),δ i⟫) - ⟪A (δ i),δ i⟫ := by
      simp only [q,δ,map_sub,inner_sub_left,inner_sub_right]
      ring
    rw [heq]
    apply (abs_sub ..).trans
    apply (add_le_add_left (abs_add_le ⟪A (δ i),X i⟫ ⟪A (X i),δ i⟫) _).trans
    exact (add_le_add (add_le_add (hinner (δ i) (X i)) (hinner (X i) (δ i)))
      (hinner (δ i) (δ i))).trans_eq (by ring)
  have hsum (S : Finset ι) : ∑ i ∈ S, |q i| ≤ ‖A‖*D*(2*E+D) := by
    have hCS : ∑ i ∈ S, ‖δ i‖*‖X i‖ ≤ D*E :=
      (Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans (mul_le_mul
        (Real.sqrt_le_iff.mpr ⟨hD,hd S⟩) (Real.sqrt_le_iff.mpr ⟨hE,hx S⟩)
        (Real.sqrt_nonneg _) hD)
    apply (Finset.sum_le_sum (fun i _ => hterm i)).trans
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hCS (by norm_num)) (hd S))
      (norm_nonneg A)).trans_eq (by ring)
  have hqa := summable_of_sum_le (fun i => abs_nonneg (q i)) hsum
  have hq := summable_abs_iff.mp hqa
  have hX := hq.hasSum.add hY
  have heq (i) : q i + ⟪A (Y i),Y i⟫ = ⟪A (X i),X i⟫ := sub_add_cancel .. 
  rw [((hX.congr_fun (fun i => (heq i).symm)).tsum_eq), add_sub_cancel_right]
  have hn : ‖∑' i, q i‖ ≤ ∑' i, ‖q i‖ := norm_tsum_le_tsum_norm (f := q) hqa
  have hb : (∑' i, |q i|) ≤ ‖A‖*D*(2*E+D) := Real.tsum_le_of_sum_le
    (f := fun i => |q i|) (fun i => abs_nonneg (q i)) hsum
  exact hn.trans hb

end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace
