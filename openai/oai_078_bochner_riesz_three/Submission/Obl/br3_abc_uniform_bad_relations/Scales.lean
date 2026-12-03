import Mathlib

namespace Submission.Obl.br3_abc_uniform_bad_relations

open Filter
open scoped Topology

/-- Every sufficiently long block absorbs the linear pruning loss. -/
theorem exists_block_threshold (t : ℝ) (ht : 0 < t) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      2 * ((N : ℝ) + 1) ≤ ((2 : ℝ) ^ N) ^ t := by
  have hr : 1 < (2 : ℝ) ^ t := Real.one_lt_rpow (by norm_num) ht
  have hlim : Tendsto (fun m : ℕ => 4 * ((m : ℝ) / ((2 : ℝ) ^ t) ^ m))
      atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt 1 hr).const_mul 4
  have hev := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max M 1, ?_⟩
  intro N hN
  have hN1 : (1 : ℝ) ≤ N := by
    exact_mod_cast (le_max_right M 1).trans hN
  have hratio := hM N ((le_max_left M 1).trans hN)
  have hpow : 0 < ((2 : ℝ) ^ t) ^ N := pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _
  have hlinear : 4 * (N : ℝ) < ((2 : ℝ) ^ t) ^ N := by
    apply (div_lt_one hpow).mp
    simpa only [mul_div_assoc] using hratio
  calc
    2 * ((N : ℝ) + 1) ≤ 4 * N := by linarith
    _ ≤ ((2 : ℝ) ^ t) ^ N := hlinear.le
    _ = ((2 : ℝ) ^ N) ^ t := Real.rpow_pow_comm (by norm_num) t N

/-- At sufficiently fine resolution, the pruning loss is a prescribed small power. -/
theorem block_loss_at_resolution
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hδ1 : δ < 1)
    (N n : ℕ)
    (hblock : 2 * ((N : ℝ) + 1) ≤ ((2 : ℝ) ^ N) ^ (η / 2))
    (hδN : δ < 1 / (4 * (2 : ℝ) ^ N))
    (hlo : 1 / (2 : ℝ) ^ (N * n) ≤ δ / 4)
    (hhi : δ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1))) :
    δ ^ η * (2 * ((N : ℝ) + 1)) ^ n ≤ 1 := by
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    simp only [hn0, Nat.mul_zero, pow_zero, div_one] at hlo
    linarith
  let a : ℝ := (2 : ℝ) ^ N
  have ha : 0 < a := by dsimp [a]; positivity
  have hprev : (δ / 4) * a ^ (n - 1) < 1 := by
    apply (lt_div_iff₀ (pow_pos ha _)).mp
    simpa only [a, pow_mul] using hhi
  have hsucc : a ^ n = a ^ (n - 1) * a := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hmesh : δ * a ^ n ≤ 4 * a := by
    rw [hsucc]
    nlinarith [mul_lt_mul_of_pos_right hprev ha]
  have hsmall : δ * (4 * a) ≤ 1 := by
    apply le_of_lt
    exact (lt_div_iff₀ (by positivity : 0 < 4 * a)).mp hδN
  have hproduct : δ ^ 2 * a ^ n ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hmesh hδ.le
    nlinarith
  calc
    δ ^ η * (2 * ((N : ℝ) + 1)) ^ n ≤ δ ^ η * (a ^ (η / 2)) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hblock n)
        (Real.rpow_nonneg hδ.le _)
    _ = (δ ^ 2 * a ^ n) ^ (η / 2) := by
      rw [Real.mul_rpow (sq_nonneg δ) (pow_nonneg ha.le _),
        ← Real.rpow_natCast_mul hδ.le, ← Real.rpow_pow_comm ha.le (η / 2) n]
      simp only [Nat.cast_ofNat, show (2 : ℝ) * (η / 2) = η by ring]
    _ ≤ 1 := Real.rpow_le_one (by positivity) hproduct (by positivity)

end Submission.Obl.br3_abc_uniform_bad_relations
