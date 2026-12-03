/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ChainTangent.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ChainSlope

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Set

/-- Fixed finite chains at the inner precision limit force the correct
outer derivative. Neither scalar shape is assumed absolutely continuous. -/
theorem chain_aspect_slope_ge {D : Set ℝ} {b a : ℝ → ℝ} {m C x b' a' : ℝ}
    (hD : PositiveDenseTimes D) (hchain : ChainAspectLowerBound D b a m C)
    (hC : 0 ≤ C) (hm : 0 < m) (hx : x ∈ Ioo (0 : ℝ) 1) (he : 0 < a x - b x)
    (hb : HasDerivAt b b' x) (ha : HasDerivAt a a' x) : m ≤ a' - b' := by
  have hmax : m ≤ max (a' - b') 0 := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    let η := δ / (5 * C + 5)
    have hCpos : 0 < 5 * C + 5 := by linarith only [hC]
    have hη : 0 < η := div_pos hδ hCpos
    let M := |a'| + |b'| + 1
    let Q := 3 * M + (5 * C + 7) * η
    have hM : 0 < M := by dsimp [M]; positivity
    have hQ : 0 < Q := by dsimp [Q]; positivity
    obtain ⟨Rb, hRb, hb_error⟩ := hasDerivAt_local_error hb hη
    obtain ⟨Ra, hRa, ha_error⟩ := hasDerivAt_local_error ha hη
    have hbound : 0 < min Rb (min Ra (min x (min (1 - x) ((a x - b x) / (2 * Q))))) :=
      lt_min hRb (lt_min hRa (lt_min hx.1 (lt_min (by linarith only [hx.2]) (by positivity))))
    obtain ⟨h, hh, hsmallall⟩ := exists_between hbound
    rcases lt_min_iff.mp hsmallall with ⟨hhRb, hrest⟩
    rcases lt_min_iff.mp hrest with ⟨hhRa, hrest⟩
    rcases lt_min_iff.mp hrest with ⟨hhx, hrest⟩
    rcases lt_min_iff.mp hrest with ⟨hh1x, hhQ⟩
    have hsmall : Q * h ≤ (a x - b x) / 2 := by
      have hm := (lt_div_iff₀ (show 0 < 2 * Q by positivity)).mp hhQ
      nlinarith only [hm]
    obtain ⟨k, hk⟩ := exists_nat_gt (max 2 (3 * M / η))
    have hk2 : 2 ≤ k := by
      exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hk).le
    have hstep : 3 * M ≤ ((k : ℝ) + 1) * η := by
      have hn := (div_lt_iff₀ hη).mp (lt_of_le_of_lt (le_max_right _ _) hk)
      nlinarith only [hn, hη]
    obtain ⟨q, hq, hqD, hnear, hspan, hmesh⟩ := exists_dense_chain (x := x) (k := k) hD hh
      (by linarith only [hhx]) (by linarith only [hh1x]) hk2
    have hmesh' (j : Fin k) : M * (q j.succ - q j.castSucc) ≤ η * h := by
      have hm := mul_le_mul_of_nonneg_left (hmesh j) hM.le
      have hcost : M * (3 * h / ((k : ℝ) + 1)) ≤ η * h := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (show 0 < (k : ℝ) + 1 by positivity)).mpr
        have hn := mul_le_mul_of_nonneg_right hstep hh.le
        nlinarith only [hn]
      exact hm.trans hcost
    have hberr (j : Fin (k + 1)) : |b (q j) - b x - b' * (q j - x)| ≤ η * h :=
      (hb_error (q j) ((hnear j).trans hhRb)).trans
        (mul_le_mul_of_nonneg_left (hnear j).le hη.le)
    have haerr (j : Fin (k + 1)) : |a (q j) - a x - a' * (q j - x)| ≤ η * h :=
      (ha_error (q j) ((hnear j).trans hhRa)).trans
        (mul_le_mul_of_nonneg_left (hnear j).le hη.le)
    have hmain := chain_slope_bound_from_errors hchain hC hη hh he (by omega : 0 < k)
      q hq hqD (fun j => (hnear j).le) hspan hmesh' hberr haerr hsmall
    have hηeq : (5 * C + 5) * η = δ := by dsimp [η]; field_simp
    simpa only [hηeq] using hmain
  by_cases hE : 0 ≤ a' - b'
  · simpa only [max_eq_left hE] using hmax
  · rw [max_eq_right (le_of_not_ge hE)] at hmax
    exact False.elim (not_le_of_gt hm hmax)

end Submission.Obl.br3_selected_profile_affine_block_laws
