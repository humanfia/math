import Submission.Lib.BR3TwoSided.Tree.Grid

/-! Adapted from: here:o161

Mesh arithmetic and constant-fibre counting from accepted o098,
`Submission/Obl/br3_critical_sparse_of_kt/Grid.lean` and `Finite.lean`.
-/

namespace Submission.Lib.BR3TwoSided.Finite

open Finset
open scoped BigOperators

noncomputable def scale (N k : ℕ) : ℝ := 1 / (2 : ℝ) ^ (N * k)

theorem scale_pos (N k : ℕ) : 0 < scale N k := by
  unfold scale
  positivity

theorem scale_le_one (N k : ℕ) : scale N k ≤ 1 := by
  unfold scale
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))

theorem scale_antitone (N : ℕ) {k l : ℕ} (hkl : k ≤ l) : scale N l ≤ scale N k := by
  unfold scale
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left N hkl))

theorem scale_pow (N n j : ℕ) (hj : j ≤ n) :
    (2 : ℝ) ^ (N * j) * scale N n = scale N (n - j) := by
  have he : N * (n - j) + N * j = N * n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hj]
  unfold scale
  rw [← he, pow_add]
  field_simp

theorem image_card_mul {X Y : Type*} [DecidableEq Y]
    (S : Finset X) (f : X → Y) (M : ℕ)
    (hmass : ∀ y ∈ S.image f, (S.filter (fun x => f x = y)).card = M) :
    S.card = (S.image f).card * M := by
  classical
  calc
    S.card = ∑ y ∈ S.image f, (S.filter (fun x => f x = y)).card :=
      card_eq_sum_card_image f S
    _ = ∑ _y ∈ S.image f, M := sum_congr rfl hmass
    _ = _ := by simp

end Submission.Lib.BR3TwoSided.Finite
