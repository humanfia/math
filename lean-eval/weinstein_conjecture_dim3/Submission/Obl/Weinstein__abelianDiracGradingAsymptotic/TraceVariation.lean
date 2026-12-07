import Mathlib

/-! # Variation of spectral traces under an affine perturbation

The two Hilbert bases in the trace comparison may be indexed independently.
The inner product of an old and a new mode records the change of eigenbasis,
including inside multiple eigenspaces.
-/

noncomputable section

namespace Submission.Obl.Weinstein__abelianDiracGradingAsymptotic

open Filter Asymptotics
open scoped Topology RealInnerProductSpace

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem squares_hasSum (b : HilbertBasis κ ℝ H) (v : H) :
    HasSum (fun j => ⟪v, b j⟫ ^ 2) (‖v‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq]
  exact (b.hasSum_inner_mul_inner v v).congr_fun fun j => by
    rw [sq, real_inner_comm (b j) v]

private theorem square_matrix_summable (b : HilbertBasis κ ℝ H) {v : ι → H}
    {K : ℝ} (hv : ∀ i, ‖v i‖ ≤ K) {f : ι → ℝ} (hf : Summable f) :
    Summable (fun p : ι × κ => f p.1 * ⟪v p.1, b p.2⟫ ^ 2) := by
  apply summable_abs_iff.mp
  simp only [abs_mul, abs_pow, sq_abs]
  apply (summable_prod_of_nonneg ?_).2
  swap
  · exact fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  constructor
  · intro i
    exact ((squares_hasSum b (v i)).mul_left |f i|).summable
  · simp_rw [fun i => ((squares_hasSum b (v i)).mul_left |f i|).tsum_eq]
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (fun i => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (hf.abs.mul_right (K ^ 2))
    exact pow_le_pow_left₀ (norm_nonneg _) (hv i) _

/-- Weighted Parseval identity with both indices summed absolutely. -/
theorem matrix_hasSum (b : HilbertBasis κ ℝ H) {v u : ι → H} {K L : ℝ}
    (hv : ∀ i, ‖v i‖ ≤ K) (hu : ∀ i, ‖u i‖ ≤ L) {f : ι → ℝ} (hf : Summable f) :
    HasSum (fun p : ι × κ => f p.1 * (⟪v p.1, b p.2⟫ * ⟪u p.1, b p.2⟫))
      (∑' i, f i * ⟪v i, u i⟫) := by
  have hs := (square_matrix_summable b hv hf.abs).add (square_matrix_summable b hu hf.abs)
  have habs (a b : ℝ) : |a * b| ≤ a ^ 2 + b ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b, sq_nonneg a, sq_nonneg b]
  have h : Summable (fun p : ι × κ => f p.1 * (⟪v p.1, b p.2⟫ * ⟪u p.1, b p.2⟫)) := by
    apply hs.of_norm_bounded
    intro p
    simp only [Real.norm_eq_abs, abs_mul (f _), ← mul_add]
    exact mul_le_mul_of_nonneg_left (habs _ _) (abs_nonneg _)
  convert h.hasSum using 1
  rw [h.tsum_prod]
  apply tsum_congr
  intro i
  apply Eq.symm
  exact ((b.hasSum_inner_mul_inner (v i) (u i)).mul_left (f i)).congr_fun
    (fun j => by rw [real_inner_comm (b j) (u i)]) |>.tsum_eq

/-- In an affine family the two eigenvalues and their overlap satisfy the weak
eigenvalue equations tested against the opposite mode. -/
structure SpectralPencil (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  Index : ℝ → Type*
  basis : (s : ℝ) → HilbertBasis (Index s) ℝ H
  ev : (s : ℝ) → Index s → ℝ
  variation : H →L[ℝ] H
  overlap : ∀ s t i j, (ev t j - ev s i) * ⟪basis s i, basis t j⟫ =
    (t - s) * ⟪variation (basis s i), basis t j⟫

namespace SpectralPencil

variable (A : SpectralPencil H)

def trace (f : ℝ → ℝ) (s : ℝ) : ℝ := ∑' i, f (A.ev s i)

def inserted (d : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑' i, d (A.ev s i) * ⟪A.variation (A.basis s i), A.basis s i⟫

private theorem norm_mode_le (s : ℝ) (i : A.Index s) :
    ‖A.variation (A.basis s i)‖ ≤ ‖A.variation‖ := by
  simpa only [(A.basis s).orthonormal.norm_eq_one, mul_one] using
    A.variation.le_opNorm (A.basis s i)

private theorem overlap_trace (s t : ℝ) {f : ℝ → ℝ}
    (hf : Summable (fun i => f (A.ev s i))) :
    HasSum (fun p : A.Index s × A.Index t =>
      f (A.ev s p.1) * ⟪A.basis s p.1, A.basis t p.2⟫ ^ 2) (A.trace f s) := by
  simpa only [trace, real_inner_self_eq_norm_sq, (A.basis s).orthonormal.norm_eq_one,
    one_pow, mul_one, sq] using matrix_hasSum (A.basis t)
      (fun i => ((A.basis s).orthonormal.norm_eq_one i).le)
      (fun i => ((A.basis s).orthonormal.norm_eq_one i).le) hf

private theorem overlap_first (s t : ℝ) {d : ℝ → ℝ}
    (hd : Summable (fun i => d (A.ev s i))) :
    HasSum (fun p : A.Index s × A.Index t =>
      d (A.ev s p.1) * (A.ev t p.2 - A.ev s p.1) *
        ⟪A.basis s p.1, A.basis t p.2⟫ ^ 2) ((t - s) * A.inserted d s) := by
  have h := matrix_hasSum (A.basis t) (A.norm_mode_le s)
    (fun i => ((A.basis s).orthonormal.norm_eq_one i).le) hd
  apply (h.mul_left (t - s)).congr_fun
  intro ⟨i,j⟩
  change _ = (t - s) * (d (A.ev s i) *
    (⟪A.variation (A.basis s i), A.basis t j⟫ * ⟪A.basis s i, A.basis t j⟫))
  linear_combination d (A.ev s i) * ⟪A.basis s i, A.basis t j⟫ * A.overlap s t i j

private theorem overlap_second (s t : ℝ) {w : ℝ → ℝ}
    (hw : Summable (fun i => w (A.ev s i))) :
    HasSum (fun p : A.Index s × A.Index t =>
      w (A.ev s p.1) * (A.ev t p.2 - A.ev s p.1) ^ 2 * ⟪A.basis s p.1, A.basis t p.2⟫ ^ 2)
      ((t - s) ^ 2 * ∑' i, w (A.ev s i) * ‖A.variation (A.basis s i)‖ ^ 2) := by
  have h := (matrix_hasSum (A.basis t) (A.norm_mode_le s) (A.norm_mode_le s) hw).mul_left
    ((t-s)^2)
  simp only [real_inner_self_eq_norm_sq] at h
  apply h.congr_fun
  intro ⟨i,j⟩
  dsimp only
  rw [mul_assoc, ← mul_pow, A.overlap, mul_pow]
  ring

/-- A second order scalar estimate weighted at both endpoints gives an
absolutely summed trace estimate. No correspondence of eigenvalue labels is
needed, even when multiplicities change. -/
theorem trace_remainder (s t : ℝ) {f d w : ℝ → ℝ}
    (hfs : Summable (fun i => f (A.ev s i))) (hft : Summable (fun j => f (A.ev t j)))
    (hd : Summable (fun i => d (A.ev s i))) (hw : ∀ x, 0 ≤ w x)
    (hws : Summable (fun i => w (A.ev s i))) (hwt : Summable (fun j => w (A.ev t j)))
    (h : ∀ i j, |f (A.ev t j) - f (A.ev s i) - d (A.ev s i) * (A.ev t j - A.ev s i)| ≤
      (w (A.ev s i) + w (A.ev t j)) * (A.ev t j - A.ev s i) ^ 2) :
    |A.trace f t - A.trace f s - (t - s) * A.inserted d s| ≤
      (t - s) ^ 2 * ‖A.variation‖ ^ 2 * (A.trace w s + A.trace w t) := by
  let swap := Equiv.prodComm (A.Index s) (A.Index t)
  have ht := swap.hasSum_iff.mpr (A.overlap_trace t s hft)
  have herr := (ht.sub (A.overlap_trace s t hfs)).sub (A.overlap_first s t hd)
  have ht2 := swap.hasSum_iff.mpr (A.overlap_second t s hwt)
  have hmajor := (A.overlap_second s t hws).add ht2
  have bound (z : ℝ) (hz : Summable (fun i => w (A.ev z i))) :
      (∑' i, w (A.ev z i) * ‖A.variation (A.basis z i)‖ ^ 2) ≤
        A.trace w z * ‖A.variation‖ ^ 2 := by
    have hn (i : A.Index z) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (A.norm_mode_le z i) 2) (hw (A.ev z i))
    have hc := hz.mul_right (‖A.variation‖ ^ 2)
    exact (Summable.tsum_le_tsum hn
      (Summable.of_nonneg_of_le (fun _ => mul_nonneg (hw _) (sq_nonneg _)) hn hc) hc).trans_eq
        (hz.tsum_mul_right _)
  have hh := add_le_add (mul_le_mul_of_nonneg_left (bound s hws) (sq_nonneg (t-s)))
      (mul_le_mul_of_nonneg_left (bound t hwt) (sq_nonneg (s-t)))
  apply le_trans _ (hh.trans_eq (by ring))
  rw [abs_le]
  constructor
  · apply neg_le.mp
    apply hasSum_le _ herr.neg hmajor
    intro ⟨i,j⟩
    dsimp [swap]
    rw [real_inner_comm (A.basis s i) (A.basis t j)]
    have hl := (abs_le.mp (h i j)).1
    linear_combination mul_le_mul_of_nonneg_right hl (sq_nonneg ⟪A.basis s i, A.basis t j⟫)
  · apply hasSum_le _ herr hmajor
    intro ⟨i,j⟩
    dsimp [swap]
    rw [real_inner_comm (A.basis s i) (A.basis t j)]
    linear_combination mul_le_mul_of_nonneg_right (le_abs_self _ |>.trans (h i j))
      (sq_nonneg ⟪A.basis s i, A.basis t j⟫)

/-- The derivative of a local trace with summable weighted quadratic remainder. -/
theorem hasDerivWithinAt_trace {S : Set ℝ} {s : ℝ} {f d w : ℝ → ℝ} {C : ℝ}
    (hfs : Summable (fun i => f (A.ev s i))) (hd : Summable (fun i => d (A.ev s i)))
    (hw : ∀ x, 0 ≤ w x) (hws : Summable (fun i => w (A.ev s i)))
    (h : ∀ᶠ t in 𝓝[S] s, Summable (fun j => f (A.ev t j)) ∧
      Summable (fun j => w (A.ev t j)) ∧ A.trace w t ≤ C ∧
      ∀ i j, |f (A.ev t j) - f (A.ev s i) - d (A.ev s i) * (A.ev t j - A.ev s i)| ≤
        (w (A.ev s i) + w (A.ev t j)) * (A.ev t j - A.ev s i) ^ 2) :
    HasDerivWithinAt (A.trace f) (A.inserted d s) S s := by
  rw [hasDerivWithinAt_iff_isLittleO]
  have ht : Tendsto (fun t : ℝ => t - s) (𝓝[S] s) (𝓝 0) := by
    simpa [Function.id_def, Pi.sub_def] using (continuousWithinAt_id.sub (continuousWithinAt_const (b := s)) :
      ContinuousWithinAt (fun t : ℝ => t - s) S s).tendsto
  have hpow := (isLittleO_pow_pow (𝕜 := ℝ) (show 1 < 2 by decide)).comp_tendsto ht
  simp only [Function.comp_def, pow_one] at hpow
  apply IsBigO.trans_isLittleO _ hpow
  apply IsBigO.of_bound (‖A.variation‖ ^ 2 * (A.trace w s + C))
  filter_upwards [h] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (t-s)), smul_eq_mul]
  calc
    _ ≤ _ := A.trace_remainder s t hfs ht.1 hd hw hws ht.2.1 ht.2.2.2
    _ ≤ (t-s)^2 * ‖A.variation‖^2 * (A.trace w s + C) := by
      gcongr
      exact ht.2.2.1
    _ = _ := by ring

end SpectralPencil
end Submission.Obl.Weinstein__abelianDiracGradingAsymptotic
