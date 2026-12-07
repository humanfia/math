import Mathlib
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian
variable {S : Type*} [Ring S]
private theorem power_cubic_remainder (d : S) (n : ℕ) :
    ∃ t : S, (1 + d) ^ n = 1 + n • d + n.choose 2 • d ^ 2 + d ^ 3 * t := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + n.choose 2 • 1 + d * t, ?_⟩
    rw [pow_succ', ht, Nat.choose_succ_succ, Nat.choose_one_right]
    simp only [add_mul, mul_add, one_mul, mul_one, add_nsmul, succ_nsmul, pow_succ',
      pow_zero, mul_assoc, mul_smul_comm]
    abel_nf
    simp only [smul_add]
    abel
private theorem prime_power_factor (p : ℕ) (hp : p.Prime) (ho : 2 < p) (d : S) :
    ∃ z : S, (1 + p • d) ^ p = 1 + (p ^ 2) • (d + p • (d * z)) := by
  obtain ⟨t, ht⟩ := power_cubic_remainder (p • d) p
  obtain ⟨k,hk⟩ := hp.dvd_choose_self (by decide : 2 ≠ 0) ho
  refine ⟨k • d + d * d * t, ?_⟩
  rw [ht, hk]
  simp only [pow_succ', pow_zero, mul_one, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    mul_assoc, Nat.mul_comm k p, Nat.mul_left_comm k p]
  abel
/-- A right multiple of itself by a separated scalar belongs to every
power of that scalar. -/
theorem eq_zero_of_separated_multiple (p : ℕ) (d z : S)
    (sep : ∀ x : S, (∀ k : ℕ, ∃ w : S, x = p ^ k • w) → x = 0)
    (he : d = p • (d * z)) : d = 0 := by
  have hs (k : ℕ) : d = p ^ k • (d * z ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        d = p • (d * z) := he
        _ = p • ((p ^ k • (d * z ^ k)) * z) := congrArg (fun w : S ↦ p • (w * z)) ih
        _ = p ^ (k + 1) • (d * z ^ (k + 1)) := by
          rw [smul_mul_assoc, smul_smul, pow_succ' p, pow_succ z, mul_assoc]
  exact sep d (fun k ↦ ⟨_, hs k⟩)
/-- A ring element congruent to one modulo an odd prime cannot have order
that prime in a separated ring whose additive group is torsion-free. -/
theorem eq_one_of_prime_order_congruence [IsAddTorsionFree S] (p : ℕ) (hp : p.Prime)
    (ho : 2 < p) (sep : ∀ x : S, (∀ k : ℕ, ∃ w : S, x = p ^ k • w) → x = 0)
    (a : S) (red : ∃ d : S, a = 1 + p • d) (ha : a ^ p = 1) : a = 1 := by
  let : HasUniqueDiv S := IsAddTorsionFree.hasUniqueDiv
  obtain ⟨d, rfl⟩ := red
  obtain ⟨z, hz⟩ := prime_power_factor p hp ho d
  have hzero : p ^ 2 • (d + p • (d * z)) = 0 := by
    rw [ha] at hz
    exact (add_eq_left.mp hz.symm)
  have hd : d + p • (d * z) = 0 :=
    nsmul_right_injective (M := S) (pow_ne_zero 2 hp.ne_zero) (hzero.trans (smul_zero _).symm)
  have he : d = p • (d * (-z)) := by
    rw [mul_neg, smul_neg]
    exact eq_neg_of_add_eq_zero_left hd
  rw [eq_zero_of_separated_multiple p d (-z) sep he, smul_zero, add_zero]
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian
