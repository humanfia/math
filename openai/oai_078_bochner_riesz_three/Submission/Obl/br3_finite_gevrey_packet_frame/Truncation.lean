import Mathlib
import Submission.Obl.br3_finite_gevrey_packet_frame.Interface

/-!
# Truncating a weak frame expansion

A test pairing of the input is the sum `T = Σ coᵢ tᵢ` of the coefficients against the test
pairings `tᵢ` of the atoms. Keep only the atoms of a finite interior set `I` whose coefficients
satisfy the floor `δ N² ≤ |coᵢ|²`. The remainder is the exterior sum, bounded by Cauchy–Schwarz
with the coefficient energy `C₁ N²` and a uniform square bound `ε²` on the exterior pairings, plus
the discarded interior atoms, each with coefficient below `√δ N` and pairing at most `C₀`.
-/

open MeasureTheory
open scoped ContDiff

namespace Submission.Obl.br3_finite_gevrey_packet_frame

/-- Cauchy–Schwarz for a finite family of complex products. -/
theorem norm_sum_mul_le_sqrt {ι : Type*} (q : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ q, a i * b i‖ ≤
      Real.sqrt (∑ i ∈ q, ‖a i‖ ^ 2) * Real.sqrt (∑ i ∈ q, ‖b i‖ ^ 2) := by
  calc ‖∑ i ∈ q, a i * b i‖ ≤ ∑ i ∈ q, ‖a i‖ * ‖b i‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt q (fun i => ‖a i‖) (fun i => ‖b i‖)

/-- **Truncation of a weak frame expansion.** -/
theorem truncation_bound {ι : Type*} (co t : ι → ℂ) {T : ℂ}
    (hT : HasSum (fun i => co i * t i) T) (I : Finset ι) {C₁ N ε C₀ δ : ℝ}
    (hC₁ : 0 ≤ C₁) (hN : 0 ≤ N) (hε : 0 ≤ ε) (hC₀ : 0 ≤ C₀) (hδ : 0 ≤ δ)
    (henergy : ∀ q : Finset ι, ∑ i ∈ q, ‖co i‖ ^ 2 ≤ C₁ * N ^ 2)
    (hext : ∀ q : Finset ι, (∀ i ∈ q, i ∉ I) → ∑ i ∈ q, ‖t i‖ ^ 2 ≤ ε ^ 2)
    (hint : ∀ i ∈ I, ‖t i‖ ≤ C₀) :
    ‖T - ∑ i ∈ I.filter (fun i => δ * N ^ 2 ≤ ‖co i‖ ^ 2), co i * t i‖ ≤
      Real.sqrt C₁ * N * ε + I.card * (Real.sqrt δ * N * C₀) := by
  classical
  -- the exterior part
  have hcompl : HasSum (fun x : {x // x ∉ I} => co x * t x) (T - ∑ i ∈ I, co i * t i) :=
    (Finset.hasSum_iff_compl I).mp hT
  have hextb : ‖T - ∑ i ∈ I, co i * t i‖ ≤ Real.sqrt C₁ * N * ε := by
    refine le_of_tendsto' hcompl.norm (fun q => ?_)
    have hq : ∑ x ∈ q, co x * t x =
        ∑ i ∈ q.map (Function.Embedding.subtype _), co i * t i := by
      simp
    rw [hq]
    refine (norm_sum_mul_le_sqrt _ co t).trans ?_
    have h1 : Real.sqrt (∑ i ∈ q.map (Function.Embedding.subtype _), ‖co i‖ ^ 2) ≤
        Real.sqrt C₁ * N := by
      rw [← Real.sqrt_sq hN, ← Real.sqrt_mul hC₁]
      exact Real.sqrt_le_sqrt (henergy _)
    have h2 : Real.sqrt (∑ i ∈ q.map (Function.Embedding.subtype _), ‖t i‖ ^ 2) ≤ ε := by
      rw [← Real.sqrt_sq hε]
      refine Real.sqrt_le_sqrt (hext _ ?_)
      intro i hi
      simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hi
      obtain ⟨x, _, rfl⟩ := hi
      exact x.2
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
  -- the small interior coefficients
  have hsplit : T - ∑ i ∈ I.filter (fun i => δ * N ^ 2 ≤ ‖co i‖ ^ 2), co i * t i =
      (T - ∑ i ∈ I, co i * t i) +
        ∑ i ∈ I.filter (fun i => ¬ (δ * N ^ 2 ≤ ‖co i‖ ^ 2)), co i * t i := by
    rw [← Finset.sum_filter_add_sum_filter_not I (fun i => δ * N ^ 2 ≤ ‖co i‖ ^ 2)]
    ring
  have hsmall : ‖∑ i ∈ I.filter (fun i => ¬ (δ * N ^ 2 ≤ ‖co i‖ ^ 2)), co i * t i‖ ≤
      I.card * (Real.sqrt δ * N * C₀) := by
    calc _ ≤ ∑ i ∈ I.filter (fun i => ¬ (δ * N ^ 2 ≤ ‖co i‖ ^ 2)), ‖co i * t i‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ I.filter (fun i => ¬ (δ * N ^ 2 ≤ ‖co i‖ ^ 2)), Real.sqrt δ * N * C₀ := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_filter] at hi
          rw [norm_mul]
          have hco : ‖co i‖ ≤ Real.sqrt δ * N := by
            rw [← Real.sqrt_sq hN, ← Real.sqrt_mul hδ, ← Real.sqrt_sq (norm_nonneg (co i))]
            apply Real.sqrt_le_sqrt
            have := not_le.mp hi.2
            linarith
          exact mul_le_mul hco (hint i hi.1) (norm_nonneg _) (by positivity)
      _ ≤ ∑ i ∈ I, Real.sqrt δ * N * C₀ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun i _ _ => by positivity)
      _ = I.card * (Real.sqrt δ * N * C₀) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hextb hsmall)

/-- The truncation bound in the form used by the final assembly: energy `F²`, exterior square
bound `H²`, interior pairings at most `T`, floor `τ² ≤ |coᵢ|²`. -/
theorem norm_sub_filtered_sum_le {ι : Type*} (I : Finset ι) (co t : ι → ℂ) {F H T τ : ℝ}
    {z : ℂ} (hF : 0 ≤ F) (hH : 0 ≤ H) (hT : 0 ≤ T) (hτ : 0 ≤ τ)
    (henergy : ∀ q : Finset ι, ∑ i ∈ q, ‖co i‖ ^ 2 ≤ F ^ 2)
    (hext : ∀ q : Finset ι, (∀ i ∈ q, i ∉ I) → ∑ i ∈ q, ‖t i‖ ^ 2 ≤ H ^ 2)
    (hint : ∀ i ∈ I, ‖t i‖ ≤ T) (hz : HasSum (fun i => co i * t i) z) :
    ‖z - ∑ i ∈ I.filter (fun i => τ ^ 2 ≤ ‖co i‖ ^ 2), co i * t i‖ ≤
      F * H + I.card * τ * T := by
  have h := truncation_bound co t hz I (C₁ := 1) (N := F) (ε := H) (C₀ := T) (δ := τ ^ 2 / F ^ 2)
    zero_le_one hF hH hT (by positivity) (fun q => by rw [one_mul]; exact henergy q) hext hint
  rcases eq_or_lt_of_le hF with hF0 | hFpos
  · -- zero energy: every coefficient vanishes
    subst hF0
    have hco : ∀ i, co i = 0 := by
      intro i
      have := henergy {i}
      simp only [Finset.sum_singleton, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at this
      exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        (le_antisymm this (by positivity)))
    have hz0 : z = 0 := by
      have : HasSum (fun i => co i * t i) 0 := by simp [hco]
      exact hz.unique this
    simp [hz0, hco]
    positivity
  · have hfilt : I.filter (fun i => τ ^ 2 / F ^ 2 * F ^ 2 ≤ ‖co i‖ ^ 2) =
        I.filter (fun i => τ ^ 2 ≤ ‖co i‖ ^ 2) := by
      congr 1
      funext i
      rw [div_mul_cancel₀ _ (by positivity)]
    rw [hfilt] at h
    refine h.trans (le_of_eq ?_)
    rw [Real.sqrt_one, Real.sqrt_div' _ (sq_nonneg F), Real.sqrt_sq hτ, Real.sqrt_sq hF]
    field_simp

end Submission.Obl.br3_finite_gevrey_packet_frame
