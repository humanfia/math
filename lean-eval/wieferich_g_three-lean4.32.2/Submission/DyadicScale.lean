import Submission.DyadicCover

namespace Submission.DyadicScale

def IsMultiplier (d : ℕ) : Prop :=
  d = 41 ∨ d = 47 ∨ d = 53 ∨ d = 59 ∨ d = 71

theorem multiplier_prime {d : ℕ} (hd : IsMultiplier d) : d.Prime := by
  rcases hd with rfl | rfl | rfl | rfl | rfl <;>
    norm_num

theorem multiplier_mod_three {d : ℕ} (hd : IsMultiplier d) : d % 3 = 2 := by
  rcases hd with rfl | rfl | rfl | rfl | rfl <;>
    norm_num

theorem multiplier_gt_eight {d : ℕ} (hd : IsMultiplier d) : 8 < d := by
  rcases hd with rfl | rfl | rfl | rfl | rfl <;>
    norm_num

theorem multiplier_ge_41 {d : ℕ} (hd : IsMultiplier d) : 41 ≤ d := by
  rcases hd with rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private theorem self_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
      omega

private theorem scaled_overlap (u v t : ℕ)
    (h : 13 * v ^ 3 ≤ 24 * u ^ 3) :
    13 * (v * t) ^ 3 ≤ 24 * (u * t) ^ 3 := by
  simpa only [mul_pow, mul_assoc] using Nat.mul_le_mul_right (t ^ 3) h

private theorem overlap_41_47 (t : ℕ) :
    13 * (47 * t) ^ 3 ≤ 24 * (41 * t) ^ 3 :=
  scaled_overlap 41 47 t (by norm_num)

private theorem overlap_47_53 (t : ℕ) :
    13 * (53 * t) ^ 3 ≤ 24 * (47 * t) ^ 3 :=
  scaled_overlap 47 53 t (by norm_num)

private theorem overlap_53_59 (t : ℕ) :
    13 * (59 * t) ^ 3 ≤ 24 * (53 * t) ^ 3 :=
  scaled_overlap 53 59 t (by norm_num)

private theorem overlap_59_71 (t : ℕ) :
    13 * (71 * t) ^ 3 ≤ 24 * (59 * t) ^ 3 :=
  scaled_overlap 59 71 t (by norm_num)

private theorem overlap_71_82 (t : ℕ) :
    13 * (82 * t) ^ 3 ≤ 24 * (71 * t) ^ 3 :=
  scaled_overlap 71 82 t (by norm_num)

/-- The five explicit multipliers form a cyclic multiplicative net fine enough
for the intervals `[13a³ / 2, 12a³]` to overlap. -/
theorem exists_dyadic_scale
    (n : ℕ) (hn : 13 * (41 * 2 ^ 3) ^ 3 ≤ 2 * n) :
    ∃ d k : ℕ,
      IsMultiplier d ∧ 3 ≤ k ∧
        13 * (d * 2 ^ k) ^ 3 ≤ 2 * n ∧
          n ≤ 12 * (d * 2 ^ k) ^ 3 := by
  let P : ℕ → Prop := fun c ↦ 2 * n < 13 * (41 * 2 ^ c) ^ 3
  have hP : ∃ c : ℕ, P c := by
    refine ⟨n + 1, ?_⟩
    dsimp [P]
    have htwo : n + 1 ≤ 2 ^ (n + 1) := self_le_two_pow (n + 1)
    let t := 2 ^ (n + 1)
    have htpos : 0 < t := by
      dsimp [t]
      positivity
    have htA : t ≤ 41 * t := by omega
    have hApow : 41 * t ≤ (41 * t) ^ 3 := by
      have hp :=
        Nat.pow_le_pow_right
          (Nat.mul_pos (by norm_num : 0 < (41 : ℕ)) htpos)
          (by omega : 1 ≤ 3)
      simpa only [pow_one] using hp
    dsimp [t] at htA hApow
    omega
  let c := Nat.find hP
  have hc : 2 * n < 13 * (41 * 2 ^ c) ^ 3 := Nat.find_spec hP
  have hc4 : 4 ≤ c := by
    by_contra h
    have hc3 : c ≤ 3 := by omega
    have hpow : 2 ^ c ≤ 2 ^ 3 :=
      Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hc3
    have hscale :
        13 * (41 * 2 ^ c) ^ 3 ≤ 13 * (41 * 2 ^ 3) ^ 3 := by
      exact Nat.mul_le_mul_left 13
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left 41 hpow) 3)
    omega
  let k := c - 1
  have hk : 3 ≤ k := by
    dsimp [k]
    omega
  have hkc : k < c := by
    dsimp [k]
    omega
  have hck : c = k + 1 := by
    dsimp [k]
    omega
  have hlower : 13 * (41 * 2 ^ k) ^ 3 ≤ 2 * n := by
    have hminimal := Nat.find_min hP hkc
    dsimp [P] at hminimal
    omega
  have hnext : 2 * n < 13 * (82 * 2 ^ k) ^ 3 := by
    rw [hck, pow_succ] at hc
    convert hc using 1
    ring
  let t := 2 ^ k
  by_cases h41 : n ≤ 12 * (41 * t) ^ 3
  · exact ⟨41, k, by simp [IsMultiplier], hk, by simpa [t] using hlower, h41⟩
  have h47lower : 13 * (47 * t) ^ 3 ≤ 2 * n :=
    (overlap_41_47 t).trans (by omega)
  by_cases h47 : n ≤ 12 * (47 * t) ^ 3
  · exact ⟨47, k, by simp [IsMultiplier], hk, h47lower, h47⟩
  have h53lower : 13 * (53 * t) ^ 3 ≤ 2 * n :=
    (overlap_47_53 t).trans (by omega)
  by_cases h53 : n ≤ 12 * (53 * t) ^ 3
  · exact ⟨53, k, by simp [IsMultiplier], hk, h53lower, h53⟩
  have h59lower : 13 * (59 * t) ^ 3 ≤ 2 * n :=
    (overlap_53_59 t).trans (by omega)
  by_cases h59 : n ≤ 12 * (59 * t) ^ 3
  · exact ⟨59, k, by simp [IsMultiplier], hk, h59lower, h59⟩
  have h71lower : 13 * (71 * t) ^ 3 ≤ 2 * n :=
    (overlap_59_71 t).trans (by omega)
  have h71 : n ≤ 12 * (71 * t) ^ 3 := by
    have hover := overlap_71_82 t
    have hnext' : 2 * n < 13 * (82 * t) ^ 3 := by
      simpa only [t] using hnext
    omega
  exact ⟨71, k, by simp [IsMultiplier], hk, h71lower, h71⟩

end Submission.DyadicScale
