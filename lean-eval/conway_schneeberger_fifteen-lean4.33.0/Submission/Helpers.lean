import ChallengeDeps

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem

namespace Submission.Helpers

theorem universal_represents_Icc {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hU : IsUniversal Q) :
    ∀ k ∈ Finset.Icc (1 : ℤ) 15, Represents Q k := by
  intro k hk
  have hkpos : 0 < k := lt_of_lt_of_le Int.zero_lt_one (Finset.mem_Icc.mp hk).1
  have hk_nonneg : 0 ≤ k := hkpos.le
  have hk_toNat_pos : 0 < k.toNat := Int.pos_iff_toNat_pos.mp hkpos
  simpa [Int.toNat_of_nonneg hk_nonneg] using hU k.toNat hk_toNat_pos

def criticalValues : Finset ℤ := {1, 2, 3, 5, 6, 7, 10, 14, 15}

theorem criticalValues_subset_Icc :
    criticalValues ⊆ Finset.Icc (1 : ℤ) 15 := by
  intro k hk
  simp only [criticalValues, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_Icc]

theorem represents_critical_of_Icc {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hsmall : ∀ k ∈ Finset.Icc (1 : ℤ) 15, Represents Q k) :
    ∀ k ∈ criticalValues, Represents Q k := by
  intro k hk
  exact hsmall k (criticalValues_subset_Icc hk)

def Missing {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) : Prop :=
  0 < m ∧ ¬ Represents Q (m : ℤ)

theorem exists_missing_of_not_universal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hU : ¬ IsUniversal Q) : ∃ m, Missing Q m := by
  classical
  simpa [Missing, IsUniversal] using hU

noncomputable def truant {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (hU : ¬ IsUniversal Q) : ℕ := by
  classical
  exact Nat.find (exists_missing_of_not_universal hU)

theorem truant_spec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hU : ¬ IsUniversal Q) : Missing Q (truant Q hU) := by
  classical
  exact Nat.find_spec (exists_missing_of_not_universal hU)

theorem truant_pos {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hU : ¬ IsUniversal Q) : 0 < truant Q hU :=
  (truant_spec hU).1

theorem truant_not_represents {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hU : ¬ IsUniversal Q) : ¬ Represents Q (truant Q hU : ℤ) :=
  (truant_spec hU).2

theorem represents_of_lt_truant {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hU : ¬ IsUniversal Q) {m : ℕ} (hmpos : 0 < m) (hm : m < truant Q hU) :
    Represents Q (m : ℤ) := by
  classical
  by_contra hrep
  have hle : truant Q hU ≤ m :=
    Nat.find_min' (exists_missing_of_not_universal hU) ⟨hmpos, hrep⟩
  exact (Nat.not_le_of_lt hm) hle

theorem evalQ_smul {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (c : ℤ)
    (x : Fin n → ℤ) : evalQ Q (fun i => c * x i) = c ^ 2 * evalQ Q x := by
  simp only [evalQ]
  calc
    ∑ i, ∑ j, Q i j * (c * x i) * (c * x j) =
        ∑ i, ∑ j, c ^ 2 * (Q i j * x i * x j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = c ^ 2 * ∑ i, ∑ j, Q i j * x i * x j := by
      simp only [Finset.mul_sum]

theorem represents_mul_sq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} {m : ℤ}
    (hrep : Represents Q m) (c : ℤ) : Represents Q (c ^ 2 * m) := by
  obtain ⟨x, hx⟩ := hrep
  refine ⟨fun i => c * x i, ?_⟩
  rw [evalQ_smul, hx]

theorem truant_squarefree {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hU : ¬ IsUniversal Q) : Squarefree (truant Q hU) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdiv
  obtain ⟨r, hr⟩ := hdiv
  have hrpos : 0 < r := by
    by_contra hrzero
    have hrzero' : r = 0 := Nat.eq_zero_of_not_pos hrzero
    subst r
    simp at hr
    exact (Nat.ne_of_gt (truant_pos hU)) hr
  have hrlt : r < truant Q hU := by
    have hsq : 1 < p * p := by nlinarith [hp.two_le]
    calc
      r = 1 * r := by simp
      _ < (p * p) * r := (Nat.mul_lt_mul_right hrpos).2 hsq
      _ = truant Q hU := hr.symm
  have hrep : Represents Q (r : ℤ) := represents_of_lt_truant hU hrpos hrlt
  apply truant_not_represents hU
  have hcast : (p : ℤ) ^ 2 * (r : ℤ) = (truant Q hU : ℤ) := by
    norm_num [pow_two]
    exact_mod_cast hr.symm
  rw [← hcast]
  exact represents_mul_sq hrep p

theorem critical_forces_universal_of_truant_mem {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ}
    (hcritical : ∀ k ∈ criticalValues, Represents Q k)
    (htruant : ∀ hU : ¬ IsUniversal Q, (truant Q hU : ℤ) ∈ criticalValues) :
    IsUniversal Q := by
  by_contra hU
  exact truant_not_represents hU (hcritical _ (htruant hU))

end Submission.Helpers
