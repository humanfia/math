import Submission.Obl.br3_affine_block_law_closure_rules.Interface

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

namespace GroupedBlockLaw

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
  (D : GroupedBlockLaw r A s σ ρ κ)

theorem nonneg (a : Fin D.N) (k : Fin D.M) : 0 ≤ D.π a k := (D.pair a k).1

theorem label_nonneg (k : Fin D.M) : 0 ≤ D.ν k := by
  rw [D.marginal]
  exact sum_nonneg (fun a _ => D.nonneg a k)

theorem label_total : ∑ k, D.ν k = 1 := by
  simp_rw [D.marginal]
  rw [sum_comm]
  exact D.total

theorem label_pos {a : Fin D.N} {k : Fin D.M} (h : 0 < D.π a k) : 0 < D.ν k := by
  rw [D.marginal]
  exact h.trans_le (single_le_sum (fun b _ => D.nonneg b k) (mem_univ a))

theorem point_pos {a : Fin D.N} {k : Fin D.M} (h : 0 < D.π a k) :
    0 < ∑ k', D.π a k' :=
  h.trans_le (single_le_sum (fun k' _ => D.nonneg a k') (mem_univ k))

theorem o_zero (a : Fin D.N) (k : Fin D.M) : D.o a k 0 = D.y a 0 := by
  rw [D.shear]
  rfl

theorem o_one (a : Fin D.N) (k : Fin D.M) :
    D.o a k 1 = D.y a 1 + D.g k * D.y a 0 := by
  rw [D.shear]
  rfl

theorem o_two (a : Fin D.N) (k : Fin D.M) :
    D.o a k 2 = D.y a 2 + D.e k * D.y a 0 := by
  rw [D.shear]
  rfl

theorem o_three (a : Fin D.N) (k : Fin D.M) :
    D.o a k 3 = D.y a 3 + D.g k * D.y a 2 + D.e k * D.y a 1 +
      D.g k * D.e k * D.y a 0 := by
  rw [D.shear]
  rfl

/-- Passing from one label to another uses the differences of the two parameters. -/
theorem change_label (a : Fin D.N) (k l : Fin D.M) :
    D.o a l 0 = D.o a k 0 ∧
    D.o a l 1 = D.o a k 1 + (D.g l - D.g k) * D.o a k 0 ∧
    D.o a l 2 = D.o a k 2 + (D.e l - D.e k) * D.o a k 0 ∧
    D.o a l 3 = D.o a k 3 + (D.g l - D.g k) * D.o a k 2 +
      (D.e l - D.e k) * D.o a k 1 +
      (D.g l - D.g k) * (D.e l - D.e k) * D.o a k 0 := by
  simp only [D.o_zero, D.o_one, D.o_two, D.o_three]
  constructor
  · trivial
  constructor
  · ring
  constructor <;> ring

/-- The normalization leaves room for the rotations used in the projection tests. -/
theorem abs_o_le_half (a : Fin D.N) (k : Fin D.M) (j : Fin 4) : |D.o a k j| ≤ 1 / 2 := by
  have h0 := D.data_bound a 0
  have h1 := D.data_bound a 1
  have h2 := D.data_bound a 2
  have h3 := D.data_bound a 3
  obtain ⟨hg, he⟩ := D.parameter_bound k
  have hg0 : |D.g k * D.y a 0| ≤ 1 / 16 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (D.g k), abs_nonneg (D.y a 0)]
  have he0 : |D.e k * D.y a 0| ≤ 1 / 16 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (D.e k), abs_nonneg (D.y a 0)]
  have hg2 : |D.g k * D.y a 2| ≤ 1 / 16 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (D.g k), abs_nonneg (D.y a 2)]
  have he1 : |D.e k * D.y a 1| ≤ 1 / 16 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (D.e k), abs_nonneg (D.y a 1)]
  have hge0 : |D.g k * D.e k * D.y a 0| ≤ 1 / 64 := by
    have hge : |D.g k * D.e k| ≤ 1 / 16 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (D.g k), abs_nonneg (D.e k)]
    rw [abs_mul]
    nlinarith [abs_nonneg (D.g k * D.e k), abs_nonneg (D.y a 0)]
  rw [D.shear]
  fin_cases j
  · change |D.y a 0| ≤ 1 / 2
    linarith
  · change |D.y a 1 + D.g k * D.y a 0| ≤ 1 / 2
    linarith [abs_add_le (D.y a 1) (D.g k * D.y a 0)]
  · change |D.y a 2 + D.e k * D.y a 0| ≤ 1 / 2
    linarith [abs_add_le (D.y a 2) (D.e k * D.y a 0)]
  · change |D.y a 3 + D.g k * D.y a 2 + D.e k * D.y a 1 +
      D.g k * D.e k * D.y a 0| ≤ 1 / 2
    have ht0 := abs_add_le (D.y a 3) (D.g k * D.y a 2)
    have ht1 := abs_add_le (D.y a 3 + D.g k * D.y a 2) (D.e k * D.y a 1)
    have ht2 := abs_add_le (D.y a 3 + D.g k * D.y a 2 + D.e k * D.y a 1)
      (D.g k * D.e k * D.y a 0)
    linarith

end GroupedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
