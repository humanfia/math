/- Adapted from this LOT tree, o083 session x0307, commit 82e536d,
   Submission/Obl/br3_intermediate_packet_decomposition/ScalarTails.lean. Original attributions are retained below. -/
import Submission.Obl.br3_mixed_packet_decay_and_tails.MixedPacking

open Finset
open scoped BigOperators

namespace Submission.Obl.br3_mixed_packet_decay_and_tails.ScalarTails

open Submission.Obl.br3_restricted_root_packet_bounds
open MixedPacking

/-- Squaring the normalized entry decay and using transported packing
cancels the two different velocity scales exactly. -/
theorem square_tail_le {ι : Type*} (F : Finset ι) (V X : ι → E)
    {J : ℕ} (col : ι → Fin J) (a : ι → ℂ)
    {s rho K C δ T : ℝ} (hs : 0 < s) (hsrho : s ≤ rho)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hδ : |δ| ≤ 1) (hT : 1 ≤ T)
    (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → col i = col j →
      s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖)
    (W Y : E) (hV : ∀ i ∈ F, ‖V i - W‖ ≤ K * rho)
    (k : ℕ) (ha : ∀ i ∈ F, ‖a i‖ ≤ C * (s / rho) *
      ((1 + ‖Y - X i - δ • V i‖ / s)⁻¹) ^ (k + 2)) :
    (∑ i ∈ F.filter (fun i => T ≤ ‖Y - X i - δ • V i‖ / s), ‖a i‖ ^ 2) ≤
      (3200 * J * C ^ 2 * (16 * K + 2) ^ 2) / T ^ (2 * k + 2) := by
  classical
  have hrho : 0 < rho := hs.trans_le hsrho
  have hT0 : 0 < T := by linarith
  let d : ι → ℝ := fun i => ‖Y - X i - δ • V i‖ / s
  let L : ℝ := J * (400 * (16 * K + 2) ^ 2 * (rho / s) ^ 2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hc := coloured_transported_quadratic_count F V X col hs hsrho hK hδ hsep W Y hV
  have hd := sum_one_add_inv_pow_tail_le F d hL hT hc (2 * k + 1)
  have hsq (i : ι) (hi : i ∈ F) :
      ‖a i‖ ^ 2 ≤ (C * (s / rho)) ^ 2 * (1 / (1 + d i) ^ ((2 * k + 1) + 3)) := by
    have hdi : 0 ≤ d i := div_nonneg (norm_nonneg _) hs.le
    have hnonneg : 0 ≤ C * (s / rho) * ((1 + d i)⁻¹) ^ (k + 2) := by positivity
    have hb := (sq_le_sq₀ (norm_nonneg _) hnonneg).mpr (ha i hi)
    apply hb.trans_eq
    have he : (k + 2) * 2 = (2 * k + 1) + 3 := by omega
    rw [mul_pow, ← pow_mul, he, inv_pow, one_div]
  calc
    _ ≤ ∑ i ∈ F.filter (fun i => T ≤ d i),
        (C * (s / rho)) ^ 2 * (1 / (1 + d i) ^ ((2 * k + 1) + 3)) := by
      apply sum_le_sum
      intro i hi
      exact hsq i (mem_filter.mp hi).1
    _ = (C * (s / rho)) ^ 2 *
        ∑ i ∈ F.filter (fun i => T ≤ d i), 1 / (1 + d i) ^ ((2 * k + 1) + 3) := by
      rw [mul_sum]
    _ ≤ (C * (s / rho)) ^ 2 * (8 * L / T ^ ((2 * k + 1) + 1)) :=
      mul_le_mul_of_nonneg_left hd (sq_nonneg _)
    _ = _ := by
      dsimp [L]
      have he : (2 * k + 1) + 1 = 2 * k + 2 := by omega
      rw [he]
      field_simp
      ring

/-- Cauchy--Schwarz turns the squared entry tail into a bound for every
coefficient family. The entry may vanish outside the test velocity window. -/
theorem sum_tail_le {ι : Type*} (F : Finset ι) (V X : ι → E)
    {J : ℕ} (col : ι → Fin J) (a co : ι → ℂ)
    {s rho K C δ T E₀ : ℝ} (hs : 0 < s) (hsrho : s ≤ rho)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hδ : |δ| ≤ 1) (hT : 1 ≤ T) (hE : 0 ≤ E₀)
    (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → col i = col j →
      s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖)
    (W Y : E) (hV : ∀ i ∈ F, a i ≠ 0 → ‖V i - W‖ ≤ K * rho)
    (hco : (∑ i ∈ F, ‖co i‖ ^ 2) ≤ E₀ ^ 2)
    (k : ℕ) (ha : ∀ i ∈ F, ‖a i‖ ≤ C * (s / rho) *
      ((1 + ‖Y - X i - δ • V i‖ / s)⁻¹) ^ (k + 2)) :
    ‖∑ i ∈ F.filter (fun i => T ≤ ‖Y - X i - δ • V i‖ / s), co i * a i‖ ≤
      (1 + 3200 * J * C ^ 2 * (16 * K + 2) ^ 2) * (T⁻¹) ^ (k + 1) * E₀ := by
  classical
  let d : ι → ℝ := fun i => ‖Y - X i - δ • V i‖ / s
  let F₀ := F.filter (fun i => a i ≠ 0)
  let G := F₀.filter (fun i => T ≤ d i)
  let A : ℝ := 3200 * J * C ^ 2 * (16 * K + 2) ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAsq : A ≤ (1 + A) ^ 2 := by nlinarith
  have hG : G ⊆ F := fun i hi => (mem_filter.mp (mem_filter.mp hi).1).1
  have henergy : (∑ i ∈ G, ‖co i‖ ^ 2) ≤ E₀ ^ 2 := by
    apply le_trans _ hco
    apply sum_le_sum_of_subset_of_nonneg hG
    intro i hi hnot
    positivity
  have hmass : (∑ i ∈ G, ‖a i‖ ^ 2) ≤ A / T ^ (2 * k + 2) := by
    exact square_tail_le F₀ V X col a hs hsrho hK hC hδ hT
      (fun i hi j hj hij hcol => hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij hcol)
      W Y (fun i hi => hV i (mem_filter.mp hi).1 (mem_filter.mp hi).2) k
      (fun i hi => ha i (mem_filter.mp hi).1)
  have hsum : (∑ i ∈ F.filter (fun i => T ≤ d i), co i * a i) =
      ∑ i ∈ G, co i * a i := by
    simp only [G, F₀, sum_filter]
    apply sum_congr rfl
    intro i hi
    by_cases hz : a i = 0 <;> simp [hz]
  change ‖∑ i ∈ F.filter (fun i => T ≤ d i), co i * a i‖ ≤ _
  rw [hsum]
  have hn : ‖∑ i ∈ G, co i * a i‖ ≤ ∑ i ∈ G, ‖co i‖ * ‖a i‖ := by
    simpa only [norm_mul] using norm_sum_le G (fun i => co i * a i)
  have hT0 : 0 < T := by linarith
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    _ ≤ (∑ i ∈ G, ‖co i‖ * ‖a i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ (∑ i ∈ G, ‖co i‖ ^ 2) * ∑ i ∈ G, ‖a i‖ ^ 2 :=
      sum_mul_sq_le_sq_mul_sq G (fun i => ‖co i‖) (fun i => ‖a i‖)
    _ ≤ E₀ ^ 2 * (A / T ^ (2 * k + 2)) :=
      mul_le_mul henergy hmass (by positivity) (sq_nonneg _)
    _ ≤ E₀ ^ 2 * ((1 + A) ^ 2 / T ^ (2 * k + 2)) := by gcongr
    _ = ((1 + A) * T⁻¹ ^ (k + 1) * E₀) ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega,
        inv_pow]
      ring

end Submission.Obl.br3_mixed_packet_decay_and_tails.ScalarTails
