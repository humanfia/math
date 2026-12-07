import Submission.Obl.br3_rw_regularize.Combinatorics
import Mathlib

namespace Submission.Obl.br3_weighted_integer_tree_inverse

open Finset

/-- Integer block labels, including the constant continuation at the leaves. -/
def integerLabel (m l k : ℕ) (z : ℤ) : ℤ := z / (2 : ℤ) ^ (m * (l - k))

theorem integerLabel_nested (m l : ℕ) {k h : ℕ} (hkh : k ≤ h) (x y : ℤ)
    (hxy : integerLabel m l h x = integerLabel m l h y) :
    integerLabel m l k x = integerLabel m l k y := by
  have hexp : m * (l - h) ≤ m * (l - k) :=
    Nat.mul_le_mul_left m (Nat.sub_le_sub_left hkh l)
  have hsum : m * (l - h) + (m * (l - k) - m * (l - h)) = m * (l - k) :=
    Nat.add_sub_of_le hexp
  have hf (z : ℤ) : integerLabel m l k z =
      integerLabel m l h z / (2 : ℤ) ^ (m * (l - k) - m * (l - h)) := by
    simp only [integerLabel]
    rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add, hsum]
  rw [hf x, hf y, hxy]

theorem integerLabel_children (m l : ℕ) {k : ℕ} (hk : k < l)
    (S : Finset ℤ) (x : ℤ) :
    ((S.filter (fun z => integerLabel m l k z = integerLabel m l k x)).image
      (integerLabel m l (k + 1))).card ≤ 2 ^ m := by
  have hstep : m * (l - k) = m * (l - (k + 1)) + m := by
    have hh : l - k = (l - (k + 1)) + 1 := by omega
    rw [hh, Nat.mul_add, Nat.mul_one]
  have hparent (z : ℤ) : integerLabel m l (k + 1) z / (2 : ℤ) ^ m =
      integerLabel m l k z := by
    simp only [integerLabel]
    rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add, ← hstep]
  let a := integerLabel m l k x
  let Q : ℤ := (2 : ℤ) ^ m
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hsub : (S.filter (fun z => integerLabel m l k z = a)).image
      (integerLabel m l (k + 1)) ⊆ Ico (a * Q) ((a + 1) * Q) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
    have hzparent : integerLabel m l (k + 1) z / Q = a :=
      (hparent z).trans (mem_filter.mp hz).2
    apply mem_Ico.mpr
    constructor
    · exact (Int.le_ediv_iff_mul_le hQ).mp (by omega)
    · exact (Int.ediv_lt_iff_lt_mul hQ).mp (by omega)
  have hcard := card_le_card hsub
  have hlength : (Ico (a * Q) ((a + 1) * Q)).card = 2 ^ m := by
    rw [Int.card_Ico]
    have hh : (a + 1) * Q - a * Q = Q := by ring
    rw [hh]
    norm_cast
  exact hcard.trans_eq hlength

/-- The accepted pruning theorem gives exact equal cell populations, without
selecting a root or altering the first summand. -/
theorem regularize_integer_second (m l : ℕ) (S : Finset ℤ) (hS : S.Nonempty) :
    ∃ U : Finset ℤ, U ⊆ S ∧ U.Nonempty ∧
      S.card ≤ (2 * (m + 1)) ^ l * U.card ∧
      ∀ k : ℕ, k ≤ l → ∀ x ∈ U, ∀ y ∈ U,
        (U.filter (fun z => integerLabel m l k z = integerLabel m l k x)).card =
        (U.filter (fun z => integerLabel m l k z = integerLabel m l k y)).card := by
  classical
  obtain ⟨U, b, hUS, hU, hret, hreg⟩ :=
    Submission.Obl.br3_rw_regularize.regularize_levels m l S (integerLabel m l) hS
      (fun k h hkh x _ y _ hxy => integerLabel_nested m l hkh x y hxy)
      (fun k hk x _ => integerLabel_children m l hk S x)
      (by intro x _ y _ h; simpa [integerLabel] using h)
  exact ⟨U, hUS, hU, hret, fun k hk x hx y hy =>
    (hreg k hk x hx).trans (hreg k hk y hy).symm⟩

/-- The regularization cost per block is eventually below any prescribed
positive exponential rate. -/
theorem exists_regularization_block_threshold (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      (2 * ((m : ℝ) + 1)) ≤ (2 : ℝ) ^ (ρ * m) := by
  let c : ℝ := Real.log 2 * ρ
  have hc : 0 < c := mul_pos (Real.log_pos (by norm_num)) hρ
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (8 / c ^ 2))
  refine ⟨M, ?_⟩
  intro m hm
  have hmreal : (M : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by have := le_max_left 1 (8 / c ^ 2); linarith
  have hlarge : 8 / c ^ 2 ≤ (m : ℝ) := by
    have := le_max_right 1 (8 / c ^ 2)
    linarith
  have hlarge' : 8 ≤ (m : ℝ) * c ^ 2 := (div_le_iff₀ (sq_pos_of_pos hc)).mp hlarge
  have hquadratic := mul_le_mul_of_nonneg_right hlarge' (by positivity : (0 : ℝ) ≤ m)
  have hexp := Real.quadratic_le_exp_of_nonneg (show 0 ≤ c * m by positivity)
  have heq : (2 : ℝ) ^ (ρ * m) = Real.exp (c * m) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    dsimp [c]
    ring
  rw [heq]
  nlinarith

end Submission.Obl.br3_weighted_integer_tree_inverse
