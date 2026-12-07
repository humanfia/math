import ChallengeDeps

set_option autoImplicit false

namespace Submission.Obl.Root

open Finset Matrix

noncomputable section

/-- Killing and survival probabilities. -/
def kill (t : ℕ) : ℝ := ((t : ℝ)+1)⁻¹
def survive (t : ℕ) : ℝ := 1-kill t

lemma kill_pos (t : ℕ) : 0 < kill t := by unfold kill; positivity
lemma kill_nonneg (t : ℕ) : 0 ≤ kill t := (kill_pos t).le
lemma kill_le_one (t : ℕ) : kill t ≤ 1 := by
  unfold kill
  exact (inv_le_one₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) t])
lemma survive_nonneg (t : ℕ) : 0 ≤ survive t := sub_nonneg.mpr (kill_le_one t)
lemma survive_lt_one (t : ℕ) : survive t < 1 := by unfold survive; linarith [kill_pos t]
lemma kill_add_survive (t : ℕ) : kill t+survive t = 1 := by unfold survive; ring
lemma survive_eq (t : ℕ) : survive t = kill t*(t : ℝ) := by
  unfold survive kill
  field_simp
  <;> ring

lemma geometric_hasSum (t : ℕ) : HasSum (fun s : ℕ => kill t*survive t^s) 1 := by
  have h := (hasSum_geometric_of_lt_one (survive_nonneg t) (survive_lt_one t)).mul_left (kill t)
  have hh : kill t*(1-survive t)⁻¹ = 1 := by
    rw [show 1-survive t = kill t by unfold survive; ring]
    exact mul_inv_cancel₀ (ne_of_gt (kill_pos t))
  simpa only [hh] using h

variable {I : Type*} [Fintype I] [DecidableEq I]

lemma pow_stochastic {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I) (s : ℕ) :
    A^s ∈ rowStochastic ℝ I := (rowStochastic ℝ I).pow_mem hA s

lemma geom_entry_summable {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I)
    (t : ℕ) (i j : I) : Summable (fun s : ℕ => kill t*survive t^s*(A^s) i j) := by
  apply Summable.of_nonneg_of_le
    (fun s => mul_nonneg (mul_nonneg (kill_nonneg t) (pow_nonneg (survive_nonneg t) s))
      (nonneg_of_mem_rowStochastic (pow_stochastic hA s)))
    (fun s => ?_) (geometric_hasSum t).summable
  exact mul_le_of_le_one_right (mul_nonneg (kill_nonneg t) (pow_nonneg (survive_nonneg t) _))
    (le_one_of_mem_rowStochastic (pow_stochastic hA s))

/-- Geometric endpoint matrix, equation (5.1). -/
def geom (A : Matrix I I ℝ) (t : ℕ) : Matrix I I ℝ :=
  fun i j => ∑' s : ℕ, kill t*survive t^s*(A^s) i j

lemma geom_nonneg {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I)
    (t : ℕ) (i j : I) : 0 ≤ geom A t i j := by
  apply tsum_nonneg
  intro s
  exact mul_nonneg (mul_nonneg (kill_nonneg t) (pow_nonneg (survive_nonneg t) s))
    (nonneg_of_mem_rowStochastic (pow_stochastic hA s))

lemma geom_stochastic {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I)
    (t : ℕ) : geom A t ∈ rowStochastic ℝ I := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨geom_nonneg hA t, fun i => ?_⟩
  unfold geom
  rw [← Summable.tsum_finsetSum (fun j _ => geom_entry_summable hA t i j)]
  simp_rw [← mul_sum, sum_row_of_mem_rowStochastic (pow_stochastic hA _), mul_one]
  exact (geometric_hasSum t).tsum_eq

lemma geom_right {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I)
    (t : ℕ) (i j : I) :
    geom A t i j = kill t*(1 : Matrix I I ℝ) i j+
      survive t*∑ k, geom A t i k*A k j := by
  unfold geom
  rw [(geom_entry_summable hA t i j).tsum_eq_zero_add]
  simp only [pow_zero, mul_one]
  congr 1
  simp_rw [← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun k _ => (geom_entry_summable hA t i k).mul_right (A k j))]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro s
  rw [pow_succ A s, Matrix.mul_apply, pow_succ]
  simp only [mul_sum]
  apply sum_congr rfl
  intro k _
  ring

lemma geom_left {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I)
    (t : ℕ) (i j : I) :
    geom A t i j = kill t*(1 : Matrix I I ℝ) i j+
      survive t*∑ k, A i k*geom A t k j := by
  unfold geom
  rw [(geom_entry_summable hA t i j).tsum_eq_zero_add]
  simp only [pow_zero, mul_one]
  congr 1
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun k _ => (geom_entry_summable hA t k j).mul_left (A i k))]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro s
  rw [pow_succ' A s, Matrix.mul_apply, pow_succ]
  simp only [mul_sum]
  apply sum_congr rfl
  intro k _
  ring

lemma stationary_pow {A : Matrix I I ℝ} {π : I → ℝ}
    (hπ : ∀ j, ∑ i, π i*A i j = π j) (s : ℕ) :
    ∀ j, ∑ i, π i*(A^s) i j = π j := by
  induction s with
  | zero => intro j; simp [Matrix.one_apply]
  | succ s ih =>
    intro j
    simp only [pow_succ, Matrix.mul_apply, mul_sum]
    rw [sum_comm]
    simp_rw [← mul_assoc, ← sum_mul, ih]
    exact hπ j

lemma geom_stationary {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I)
    (t : ℕ) {π : I → ℝ} (hπ : ∀ j, ∑ i, π i*A i j = π j) :
    ∀ j, ∑ i, π i*geom A t i j = π j := by
  intro j
  simp only [geom, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun i _ => (geom_entry_summable hA t i j).mul_left (π i))]
  have hterm : ∀ s : ℕ, (∑ i, π i*(kill t*survive t^s*(A^s) i j)) =
      kill t*survive t^s*π j := by
    intro s
    calc
      _ = kill t*survive t^s*(∑ i, π i*(A^s) i j) := by
        simp only [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [stationary_pow hπ s j]
  simp_rw [hterm]
  rw [tsum_mul_right, (geometric_hasSum t).tsum_eq, one_mul]

lemma reversible_stationary {A : Matrix I I ℝ} (hA : A ∈ rowStochastic ℝ I)
    {π : I → ℝ} (hrev : MetricMarkovCotype.IsReversible π A) :
    ∀ j, ∑ i, π i*A i j = π j := by
  intro j
  change ∀ i j, π i*A i j = π j*A j i at hrev
  simp_rw [hrev, ← mul_sum, sum_row_of_mem_rowStochastic hA j, mul_one]

end
end Submission.Obl.Root
