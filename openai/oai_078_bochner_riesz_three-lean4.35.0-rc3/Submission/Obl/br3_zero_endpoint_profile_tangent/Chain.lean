import Mathlib

namespace Submission.Obl.br3_zero_endpoint_profile_tangent

/-- A uniform mesh, including its endpoints and exact step length. -/
theorem exists_uniform_mesh {r t : ℝ} (hrt : r < t) {J : ℕ} (hJ : 0 < J) :
    ∃ q : Fin (J + 1) → ℝ, StrictMono q ∧ q 0 = r ∧ q (Fin.last J) = t ∧
      ∀ j : Fin J, q j.succ - q j.castSucc = (t - r) / J := by
  have hJR : 0 < (J : ℝ) := by exact_mod_cast hJ
  let q : Fin (J + 1) → ℝ := fun j => r + (j.val : ℝ) * ((t - r) / J)
  have hstep (j : Fin J) : q j.succ - q j.castSucc = (t - r) / J := by
    simp only [q, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨q, ?_, ?_, ?_, hstep⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have hs := hstep j
    have hp : 0 < (t - r) / (J : ℝ) := div_pos (sub_pos.mpr hrt) hJR
    linarith
  · simp [q]
  · dsimp only [q]
    rw [Fin.val_last, mul_div_cancel₀ _ hJR.ne']
    ring

/-- Small errors in outer-duration units allow a finite chain even when
there are discontinuities away from the selected regular point. -/
theorem exists_coherent_chain {K ζ r t vb va : ℝ} {b a : ℝ → ℝ}
    (hK : 1 ≤ K) (hζ : 0 < ζ) (hrt : r < t) (he : 0 ≤ a t - b t)
    (hwidth : ∀ y : ℝ, r ≤ y → y ≤ t →
      (a t - b t) - (a y - b y) ≤ (ζ / 8) * (t - r))
    (hb : ∀ y z : ℝ, r ≤ y → y ≤ z → z ≤ t →
      |b z - b y| ≤ |vb| * (z - y) + (ζ / (16 * K)) * (t - r))
    (ha : ∀ y z : ℝ, r ≤ y → y ≤ z → z ≤ t →
      |a z - a y| ≤ |va| * (z - y) + (ζ / (16 * K)) * (t - r)) :
    ∃ (d : ℝ) (J : ℕ) (q : Fin (J + 1) → ℝ),
      0 ≤ d ∧ d ≤ a t - b t ∧ 0 < J ∧ StrictMono q ∧ q 0 = r ∧
      q (Fin.last J) = t ∧
      (∀ j : Fin J, 0 < d →
        d < min (a (q j.castSucc) - b (q j.castSucc))
          (a (q j.succ) - b (q j.succ)) - K *
          (|b (q j.castSucc) - b (q j.succ)| +
            |a (q j.castSucc) - a (q j.succ)| + q j.succ - q j.castSucc)) ∧
      a t - b t - d ≤ ζ * (t - r) := by
  have hK0 : 0 < K := by linarith
  have hL : 0 < t - r := sub_pos.mpr hrt
  let B : ℝ := |vb| + |va| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (8 * K * B / ζ)
  have hJ0R : 0 < (J : ℝ) := lt_trans (by positivity) hJ
  have hJ0 : 0 < J := by exact_mod_cast hJ0R
  have hmesh : K * B / (J : ℝ) < ζ / 8 := by
    have hh := (div_lt_iff₀ hζ).mp hJ
    apply (div_lt_iff₀ hJ0R).mpr
    nlinarith
  obtain ⟨q, hq, hq0, hqJ, hstep⟩ := exists_uniform_mesh hrt hJ0
  have hqrange (j : Fin (J + 1)) : r ≤ q j ∧ q j ≤ t := by
    constructor
    · rw [← hq0]
      exact hq.monotone (Fin.zero_le j)
    · rw [← hqJ]
      exact hq.monotone (Fin.le_last j)
  let d := max 0 (a t - b t - (ζ / 2) * (t - r))
  have hd0 : 0 ≤ d := le_max_left _ _
  have hde : d ≤ a t - b t := by
    apply max_le he
    have : 0 ≤ (ζ / 2) * (t - r) := by positivity
    linarith
  refine ⟨d, J, q, hd0, hde, hJ0, hq, hq0, hqJ, ?_, ?_⟩
  · intro j hd
    have hdeq : d = a t - b t - (ζ / 2) * (t - r) := by
      apply max_eq_right
      by_contra hn
      have hh : d = 0 := max_eq_left (le_of_not_ge hn)
      linarith
    have hy := hqrange j.castSucc
    have hz := hqrange j.succ
    have hyz : q j.castSucc ≤ q j.succ := hq.monotone (Fin.castSucc_lt_succ.le)
    have hbj := hb _ _ hy.1 hyz hz.2
    have haj := ha _ _ hy.1 hyz hz.2
    have hmin : a t - b t - (ζ / 8) * (t - r) ≤
        min (a (q j.castSucc) - b (q j.castSucc)) (a (q j.succ) - b (q j.succ)) := by
      exact le_min (by linarith [hwidth _ hy.1 hy.2])
        (by linarith [hwidth _ hz.1 hz.2])
    have hcost : K * (|b (q j.castSucc) - b (q j.succ)| +
        |a (q j.castSucc) - a (q j.succ)| + q j.succ - q j.castSucc) <
        (ζ / 4) * (t - r) := by
      have hsum : |b (q j.castSucc) - b (q j.succ)| +
          |a (q j.castSucc) - a (q j.succ)| + q j.succ - q j.castSucc ≤
          B * ((t - r) / J) + 2 * (ζ / (16 * K)) * (t - r) := by
        rw [abs_sub_comm (b (q j.castSucc)), abs_sub_comm (a (q j.castSucc))]
        dsimp only [B]
        rw [hstep j] at hbj haj
        have hs := hstep j
        nlinarith only [hbj, haj, hs]
      have hmul := mul_le_mul_of_nonneg_left hsum hK0.le
      have heps : K * (2 * (ζ / (16 * K))) = ζ / 8 := by
        field_simp
        <;> ring
      have hmain : K * B * ((t - r) / J) < (ζ / 8) * (t - r) := by
        have hh := mul_lt_mul_of_pos_right hmesh hL
        convert hh using 1 <;> ring
      rw [mul_add] at hmul
      have herr : K * (2 * (ζ / (16 * K)) * (t - r)) = (ζ / 8) * (t - r) := by
        rw [← mul_assoc, heps]
      rw [herr] at hmul
      linarith
    rw [hdeq]
    have hp : 0 < ζ * (t - r) := mul_pos hζ hL
    linarith
  · have hh : a t - b t - (ζ / 2) * (t - r) ≤ d := le_max_right _ _
    have hp : 0 < ζ * (t - r) := mul_pos hζ hL
    linarith

end Submission.Obl.br3_zero_endpoint_profile_tangent
