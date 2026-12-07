import Submission.Obl.Weinstein__abelianDiracGradingAsymptotic.TraceVariation
import Submission.Obl.Weinstein__abelianDiracGradingAsymptotic.GaussianCut

/-! # Spectral flow and the inserted Gaussian trace

On each subdivision interval subtract the step at the upper cut. Its trace has
a derivative there, including one-sided derivatives at the interval endpoints.
Moving the step back to zero recovers precisely the half-open window count.
-/

noncomputable section

namespace Submission.Obl.Weinstein__abelianDiracGradingAsymptotic

open Real Set Filter Metric
open scoped Topology

private theorem positive_gap {ι : Type*} {v : ι → ℝ}
    (hv : Summable (fun i => gaussianWeight (v i))) {w : ℝ} (hw : ∀ i, v i ≠ w) :
    ∃ δ > (0 : ℝ), ∀ i, δ ≤ |v i - w| := by
  let R := |w| + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hf := eventually_cofinite.mp (hv.tendsto_cofinite_zero.eventually_lt_const
    (exp_pos (-(R^2)/4)))
  let T := {i | |v i| ≤ R}
  have hT : T.Finite := by
    apply hf.subset
    intro i (hi : |v i| ≤ R)
    change ¬ gaussianWeight (v i) < exp (-(R^2)/4)
    apply not_lt.mpr (exp_le_exp.mpr _)
    nlinarith [sq_le_sq₀ (abs_nonneg _) hR |>.2 hi, sq_abs (v i)]
  have hmem : w ∈ (v '' T)ᶜ := fun ⟨i, _, h⟩ => hw i h
  obtain ⟨δ, hδ, hsub⟩ := isOpen_iff.mp (hT.image v).isClosed.isOpen_compl w hmem
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun i => ?_⟩
  by_contra! hi
  have hi1 := hi.trans_le (min_le_left 1 δ)
  have hvi : i ∈ T := by
    change |v i| ≤ |w| + 1
    linarith [abs_sub_abs_le_abs_sub (v i) w]
  exact hsub (show v i ∈ ball w δ from hi.trans_le (min_le_right 1 δ)) ⟨i, hvi, rfl⟩

private theorem weight_summable {ι : Type*} {v : ι → ℝ} {f : ℝ → ℝ} {D : ℝ}
    (hv : Summable (fun i => gaussianWeight (v i)))
    (hf : ∀ x, |f x| ≤ D * gaussianWeight x) : Summable (fun i => f (v i)) :=
  (hv.mul_left D).of_norm_bounded (fun i => hf (v i))

namespace SpectralPencil

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (A : SpectralPencil H)

/-- The numerical count of modes in the half-open positive spectral window. -/
def count (s w : ℝ) : ℝ := A.trace (fun x => (Ico 0 w).indicator 1 x) s

private theorem step_difference {w : ℝ} (hw : 0 ≤ w) (x : ℝ) :
    stepAt 0 x - stepAt w x = (Ico 0 w).indicator 1 x := by
  by_cases hx : x < 0
  · simp [stepAt, not_le.mpr hx, not_le.mpr (hx.trans_le hw), indicator, mem_Ico]
  by_cases hy : x < w
  · simp [stepAt, le_of_not_gt hx, not_le.mpr hy, indicator, mem_Ico, hy]
  · simp [stepAt, le_of_not_gt hx, le_of_not_gt hy, indicator, mem_Ico, hy]

private theorem cut_trace {s w D : ℝ} {G : ℝ → ℝ}
    (hs : Summable (fun i => gaussianWeight (A.ev s i))) (hw : 0 ≤ w)
    (htail : ∀ x, |G x - stepAt 0 x| ≤ D * gaussianWeight x) :
    A.trace (fun x => G x - stepAt w x) s =
      A.trace (fun x => G x - stepAt 0 x) s + A.count s w := by
  have h1 := weight_summable hs htail
  have h2 := weight_summable hs (shifted_step_bound hw htail)
  have he := h2.tsum_sub h1
  change _ = _ + ∑' i, (Ico 0 w).indicator 1 (A.ev s i)
  rw [add_comm, ← sub_eq_iff_eq_add]
  unfold trace
  rw [← he]
  apply tsum_congr
  intro i
  rw [← step_difference hw]
  ring

/-- Smooth the jump locally at a cut which avoids the spectrum. A uniform
Gaussian mode bound on the path suffices even at an eigenvalue crossing. -/
theorem hasDerivWithinAt_cut {G : ℝ → ℝ} {D c w s B : ℝ} {S : Set ℝ}
    (hG : ∀ x, HasDerivAt G (c * exp (-(x^2))) x)
    (htail : ∀ x, |G x - stepAt 0 x| ≤ D * gaussianWeight x) (hD : 0 ≤ D)
    (hw : 0 ≤ w) (hgap : ∀ i, A.ev s i ≠ w) (hs : s ∈ S)
    (hB : ∀ z ∈ S, Summable (fun i => gaussianWeight (A.ev z i)) ∧ A.trace gaussianWeight z ≤ B) :
    HasDerivWithinAt (A.trace fun x => G x - stepAt w x)
      (A.inserted (fun x => c * exp (-(x^2))) s) S s := by
  have hgc := shifted_step_bound hw htail
  obtain ⟨δ, hδ, hcut⟩ := positive_gap (hB s hs).1 hgap
  obtain ⟨K, hK, h2⟩ := gaussian_cut_remainder hG hgc
    (add_nonneg hD (exp_pos _).le) hδ
  have hd (x : ℝ) : |c * exp (-(x^2))| ≤ |c| * gaussianWeight x := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact exp_le_exp.mpr (by nlinarith [sq_nonneg x])
  apply A.hasDerivWithinAt_trace (w := fun x => K * gaussianWeight x) (C := K * B)
    (weight_summable (hB s hs).1 hgc) (weight_summable (hB s hs).1 hd)
    (fun x => mul_nonneg hK (exp_pos _).le) ((hB s hs).1.mul_left _)
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine ⟨weight_summable (hB t ht).1 hgc, (hB t ht).1.mul_left _, ?_,
    fun i j => h2 _ _ (hcut i)⟩
  unfold trace
  rw [(hB t ht).1.tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hB t ht).2 hK

private theorem telescope {N : ℕ} (u : Fin (N+1) → ℝ) :
    ∑ j : Fin N, (u j.succ - u j.castSucc) = u (Fin.last N) - u 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [(Fin.sum_univ_succ u).symm.trans (Fin.sum_univ_castSucc u)]

/-- Comparison of spectral flow with a primitive of the leading inserted
trace. The endpoint estimate includes modes at zero. Eigenvalue labels need
only be chosen separately at each parameter. -/
theorem flow_comparison {G Q Q' : ℝ → ℝ} {c D B Err : ℝ}
    (hG : ∀ x, HasDerivAt G (c * exp (-(x^2))) x)
    (htail : ∀ x, |G x - stepAt 0 x| ≤ D * gaussianWeight x) (hD : 0 ≤ D)
    (hB : ∀ s ∈ Icc (0:ℝ) 1, Summable (fun i => gaussianWeight (A.ev s i)) ∧
      A.trace gaussianWeight s ≤ B)
    (hQ : ∀ s, HasDerivAt Q (Q' s) s)
    (hins : ∀ s ∈ Icc (0:ℝ) 1, |A.inserted (fun x => c * exp (-(x^2))) s - Q' s| ≤ Err)
    {N : ℕ} (s : Fin (N+1) → ℝ) (w : Fin N → ℝ)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last N) = 1) (hs : Monotone s)
    (hcut : ∀ j, 0 ≤ w j ∧ ∀ t ∈ Icc (s j.castSucc) (s j.succ), ∀ i, A.ev t i ≠ w j) :
    |(∑ j : Fin N, (A.count (s j.succ) (w j) - A.count (s j.castSucc) (w j))) -
      (Q 1 - Q 0)| ≤ Err + 2 * D * B := by
  let η := A.trace (fun x => G x - stepAt 0 x)
  let R := fun t => η t - Q t
  have hsI (j) : s j ∈ Icc (0:ℝ) 1 := ⟨hs0 ▸ hs (Fin.zero_le j), hs1 ▸ hs (Fin.le_last j)⟩
  have herr (j : Fin N) :
      |A.count (s j.succ) (w j) - A.count (s j.castSucc) (w j) +
        (R (s j.succ) - R (s j.castSucc))| ≤ Err * (s j.succ - s j.castSucc) := by
    let S := Icc (s j.castSucc) (s j.succ)
    have hsub : S ⊆ Icc 0 1 := Icc_subset_Icc (hsI _).1 (hsI _).2
    have hle : s j.castSucc ≤ s j.succ := hs (Fin.castSucc_le_succ _)
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht => (A.hasDerivWithinAt_cut hG htail hD (hcut j).1 ((hcut j).2 t ht) ht
        (fun x hx => hB x (hsub hx))).sub (hQ t).hasDerivWithinAt)
      (fun t ht => hins t (hsub (Ico_subset_Icc_self ht))) (s j.succ) (right_mem_Icc.mpr hle)
    simp only [Pi.sub_apply, Real.norm_eq_abs] at h
    rw [A.cut_trace (hB _ (hsI _)).1 (hcut j).1 htail,
      A.cut_trace (hB _ (hsI _)).1 (hcut j).1 htail] at h
    convert h using 1
    congr 1
    dsimp only [R, η]
    ring
  have hsum := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun j _ => herr j)
  rw [Finset.sum_add_distrib, telescope (fun j => R (s j)), ← Finset.mul_sum, telescope s, hs0, hs1] at hsum
  simp only [sub_zero, mul_one] at hsum
  have heta (t : ℝ) (ht : t ∈ Icc 0 1) : |η t| ≤ D * B := by
    have hb := (hB t ht).1.mul_left D
    have hh := weight_summable (hB t ht).1 htail
    apply (norm_tsum_le_tsum_norm hh.norm).trans
    apply (hh.norm.tsum_le_tsum (fun i => htail (A.ev t i)) hb).trans
    exact ((hB t ht).1.tsum_mul_left _).trans_le (mul_le_mul_of_nonneg_left (hB t ht).2 hD)
  have hη := (abs_sub (η 1) (η 0)).trans (add_le_add (heta _ (by simp)) (heta _ (by simp)))
  dsimp only [R] at hsum
  calc
    _ ≤ _ := (abs_sub_le _ _ _ : _ ≤
      |(∑ j : Fin N, (A.count (s j.succ) (w j) - A.count (s j.castSucc) (w j))) -
        ((Q 1 - Q 0) - (η 1 - η 0))| + |((Q 1 - Q 0) - (η 1 - η 0)) - (Q 1 - Q 0)|)
    _ ≤ Err + 2 * D * B := by
      rw [show (Q 1 - Q 0) - (η 1 - η 0) - (Q 1 - Q 0) = -(η 1 - η 0) by ring, abs_neg]
      apply add_le_add _ (hη.trans_eq (by ring))
      convert hsum using 1
      congr 1
      ring

end SpectralPencil
end Submission.Obl.Weinstein__abelianDiracGradingAsymptotic
