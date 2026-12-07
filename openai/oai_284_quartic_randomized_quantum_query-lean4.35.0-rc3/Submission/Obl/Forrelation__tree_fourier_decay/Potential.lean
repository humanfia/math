import Submission.Obl.Forrelation__tree_fourier_decay.Restrictions
import Submission.Obl.Forrelation__tree_fourier_decay.Moments

namespace Submission.Obl.Forrelation__tree_fourier_decay

open scoped BigOperators

variable {n : ℕ}

/-- Weighted even moments of the nonconstant coefficients. -/
noncomputable def potential (q : ℕ) (K : ℝ) (c : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.erase ∅, K ^ (S.card - 1) * c S ^ (2 * q)

theorem potential_nonneg (q : ℕ) {K : ℝ} (hK : 0 ≤ K) (c : Finset (Fin n) → ℝ) :
    0 ≤ potential q K c := by
  apply Finset.sum_nonneg
  intro S hS
  rw [pow_mul]
  positivity

theorem singleton_le_potential (q : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (c : Finset (Fin n) → ℝ) (i : Fin n) :
    c {i} ^ (2 * q) ≤ potential q K c := by
  classical
  have h := Finset.single_le_sum
    (f := fun S : Finset (Fin n) => K ^ (S.card - 1) * c S ^ (2 * q))
    (s := Finset.univ.erase ∅) (a := {i})
    (fun S _ => by rw [pow_mul]; positivity)
    (by simp)
  change c {i} ^ (2 * q) ≤ ∑ S ∈ Finset.univ.erase ∅, K ^ (S.card - 1) * c S ^ (2 * q)
  simpa only [Finset.card_singleton, Nat.sub_self, pow_zero, one_mul] using h

/-- Inserting the queried coordinate injects the derivative coefficients into the potential. -/
theorem derivative_potential_le (q : ℕ) {K : ℝ} (hK : 0 < K)
    (c : Finset (Fin n) → ℝ) (i : Fin n) :
    K * (∑ S ∈ (Finset.univ.erase ∅).filter (fun S => i ∉ S),
      K ^ (S.card - 1) * c (insert i S) ^ (2 * q)) ≤ potential q K c := by
  classical
  let A : Finset (Finset (Fin n)) := (Finset.univ.erase ∅).filter (fun S => i ∉ S)
  have hne {S : Finset (Fin n)} (hS : S ∈ A) : S ≠ ∅ :=
    (Finset.mem_erase.mp (Finset.mem_filter.mp hS).1).1
  have hnot {S : Finset (Fin n)} (hS : S ∈ A) : i ∉ S :=
    (Finset.mem_filter.mp hS).2
  have hinj : Set.InjOn (insert i) (A : Set (Finset (Fin n))) := by
    intro S hS U hU he
    have := congrArg (fun V : Finset (Fin n) => V.erase i) he
    simpa [Finset.erase_insert, hnot hS, hnot hU] using this
  have hsub : A.image (insert i) ⊆ Finset.univ.erase ∅ := by
    intro S hS
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hS
    simp
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun S : Finset (Fin n) => K ^ (S.card - 1) * c S ^ (2 * q))
    (fun S _ _ => by rw [pow_mul]; positivity)
  rw [Finset.sum_image hinj] at hsum
  calc
    K * (∑ S ∈ A, K ^ (S.card - 1) * c (insert i S) ^ (2 * q)) =
        ∑ S ∈ A, K ^ ((insert i S).card - 1) * c (insert i S) ^ (2 * q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.card_insert_of_notMem (hnot hS), Nat.add_sub_cancel,
        ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Finset.one_le_card.mpr
          (Finset.nonempty_iff_ne_empty.mpr (hne hS)))]
    _ ≤ potential q K c := hsum

/-- A scalar even-moment inequality lifts to all the nonconstant coefficients. -/
theorem potential_step (q : ℕ) {K A B : ℝ} (hK : 0 < K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hscalar : ∀ x y : ℝ, ((x + y) ^ (2 * q) + (x - y) ^ (2 * q)) / 2 ≤
      A * x ^ (2 * q) + B * y ^ (2 * q))
    (hq : 0 < q) (c : Finset (Fin n) → ℝ) (i : Fin n) :
    (potential q K (restrictCoeff i false c) + potential q K (restrictCoeff i true c)) / 2 ≤
      (A + B / K) * potential q K c := by
  classical
  let M : Finset (Finset (Fin n)) := Finset.univ.erase ∅
  let H := ∑ S ∈ M.filter (fun S => i ∉ S), K ^ (S.card - 1) * c (insert i S) ^ (2 * q)
  have hsum :
      (potential q K (restrictCoeff i false c) + potential q K (restrictCoeff i true c)) / 2 ≤
        A * potential q K c + B * H := by
    unfold potential
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    dsimp [H]
    rw [Finset.mul_sum, Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S hS
    by_cases hi : i ∈ S
    · simp only [restrictCoeff, hi, if_true, zero_pow (by omega : 2 * q ≠ 0),
        mul_zero, add_zero, zero_div, not_true_eq_false, if_false]
      apply mul_nonneg hA
      rw [pow_mul]
      positivity
    · simp only [restrictCoeff, hi, if_false, bitSign, Bool.false_eq_true, if_false,
        if_true, one_mul, neg_one_mul, not_false_eq_true]
      have hs := mul_le_mul_of_nonneg_left (hscalar (c S) (c (insert i S)))
        (show 0 ≤ K ^ (S.card - 1) by positivity)
      simp only [sub_eq_add_neg] at hs
      nlinarith
  have hder : H ≤ potential q K c / K := by
    apply (le_div_iff₀ hK).mpr
    simpa [H, M, mul_comm] using derivative_potential_le q hK c i
  have hm := mul_le_mul_of_nonneg_left hder hB
  calc
    _ ≤ A * potential q K c + B * (potential q K c / K) :=
      hsum.trans (add_le_add (le_refl _) hm)
    _ = (A + B / K) * potential q K c := by ring

noncomputable def energy (q : ℕ) (K : ℝ) (c : Finset (Fin n) → ℝ) : ℝ :=
  potential q K c ^ (q : ℝ)⁻¹

theorem energy_nonneg (q : ℕ) {K : ℝ} (hK : 0 ≤ K) (c : Finset (Fin n) → ℝ) :
    0 ≤ energy q K c := Real.rpow_nonneg (potential_nonneg q hK c) _

theorem singleton_sq_le_energy {q : ℕ} (hq : 0 < q) {K : ℝ} (hK : 0 ≤ K)
    (c : Finset (Fin n) → ℝ) (i : Fin n) : c {i} ^ 2 ≤ energy q K c := by
  have h := singleton_le_potential q hK c i
  rw [pow_mul] at h
  have hm := Real.rpow_le_rpow (pow_nonneg (sq_nonneg (c {i})) q) h
    (by positivity : 0 ≤ (q : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (sq_nonneg (c {i})) (Nat.ne_of_gt hq)] at hm
  exact hm

theorem energy_step {q : ℕ} (hq : 0 < q) {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (c : Finset (Fin n) → ℝ) (i : Fin n)
    (hp : (potential q K (restrictCoeff i false c) +
      potential q K (restrictCoeff i true c)) / 2 ≤ B ^ q * potential q K c) :
    (energy q K (restrictCoeff i false c) + energy q K (restrictCoeff i true c)) / 2 ≤
      B * energy q K c := by
  have hr := root_average_le hq (potential_nonneg q hK (restrictCoeff i false c))
    (potential_nonneg q hK (restrictCoeff i true c))
  have hn : 0 ≤ (potential q K (restrictCoeff i false c) +
      potential q K (restrictCoeff i true c)) / 2 := by
    have := potential_nonneg q hK (restrictCoeff i false c)
    have := potential_nonneg q hK (restrictCoeff i true c)
    positivity
  have hm := Real.rpow_le_rpow hn hp (by positivity : 0 ≤ (q : ℝ)⁻¹)
  rw [Real.mul_rpow (pow_nonneg hB q) (potential_nonneg q hK c),
    Real.pow_rpow_inv_natCast hB (Nat.ne_of_gt hq)] at hm
  exact hr.trans hm

end Submission.Obl.Forrelation__tree_fourier_decay
