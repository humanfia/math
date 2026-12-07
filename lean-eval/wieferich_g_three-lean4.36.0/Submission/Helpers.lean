import ChallengeDeps

open LeanEval.NumberTheory

namespace Submission.Helpers

theorem cons_cube {k n : ℕ} (a : ℕ) (h : IsSumOfCubes k n) :
    IsSumOfCubes (k + 1) (a ^ 3 + n) := by
  rcases h with ⟨x, hx⟩
  refine ⟨Fin.lastCases a x, ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp [hx, add_comm]

theorem pad_cube {k n : ℕ} (h : IsSumOfCubes k n) :
    IsSumOfCubes (k + 1) n := by
  simpa using cons_cube 0 h

theorem scale_cubes {k n : ℕ} (c : ℕ) (h : IsSumOfCubes k n) :
    IsSumOfCubes k (c ^ 3 * n) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨fun i ↦ c * x i, ?_⟩
  simp_rw [mul_pow, ← Finset.mul_sum]
  rw [hx]

theorem symmetric_cube_pair (a b : ℕ) (h : b ≤ a) :
    (a + b) ^ 3 + (a - b) ^ 3 = 2 * a ^ 3 + 6 * a * b ^ 2 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.add_sub_cancel_left]
  ring

theorem offset_cube_pair (a b : ℕ) (h : b ≤ a) :
    4 * ((a + b + 1) ^ 3 + (a - b) ^ 3) =
      (2 * a + 1) ^ 3 + 3 * (2 * a + 1) * (2 * b + 1) ^ 2 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.add_sub_cancel_left]
  ring

theorem six_cubes_from_bounded_three_squares
    (a p q r m : ℕ)
    (hp : p ≤ a) (hq : q ≤ a) (hr : r ≤ a)
    (hm : p ^ 2 + q ^ 2 + r ^ 2 = m) :
    IsSumOfCubes 6 (6 * a ^ 3 + 6 * a * m) := by
  have h0 : IsSumOfCubes 0 0 := ⟨Fin.elim0, by simp⟩
  have h1 := cons_cube (a - r) h0
  have h2 := cons_cube (a + r) h1
  have h3 := cons_cube (a - q) h2
  have h4 := cons_cube (a + q) h3
  have h5 := cons_cube (a - p) h4
  have h6 := cons_cube (a + p) h5
  have heq :
      (a + p) ^ 3 +
          ((a - p) ^ 3 +
            ((a + q) ^ 3 +
              ((a - q) ^ 3 + ((a + r) ^ 3 + ((a - r) ^ 3 + 0))))) =
        6 * a ^ 3 + 6 * a * m := by
    calc
      _ = ((a + p) ^ 3 + (a - p) ^ 3) +
          ((a + q) ^ 3 + (a - q) ^ 3) +
          ((a + r) ^ 3 + (a - r) ^ 3) := by ring
      _ = (2 * a ^ 3 + 6 * a * p ^ 2) +
          (2 * a ^ 3 + 6 * a * q ^ 2) +
          (2 * a ^ 3 + 6 * a * r ^ 2) := by
            rw [symmetric_cube_pair a p hp, symmetric_cube_pair a q hq,
              symmetric_cube_pair a r hr]
      _ = 6 * a ^ 3 + 6 * a * m := by rw [← hm]; ring
  rw [← heq]
  exact h6

theorem nine_cubes_from_three_squares
    (a x y z p q r m : ℕ)
    (hp : p ≤ a) (hq : q ≤ a) (hr : r ≤ a)
    (hm : p ^ 2 + q ^ 2 + r ^ 2 = m) :
    IsSumOfCubes 9
      (x ^ 3 + y ^ 3 + z ^ 3 + (6 * a ^ 3 + 6 * a * m)) := by
  have h6 := six_cubes_from_bounded_three_squares a p q r m hp hq hr hm
  simpa [Nat.add_assoc] using cons_cube x (cons_cube y (cons_cube z h6))

theorem nine_cubes_of_three_square_decomposition
    (a x y z m : ℕ)
    (hm : m ≤ a ^ 2)
    (hthree : ∃ p q r : ℕ, p ^ 2 + q ^ 2 + r ^ 2 = m) :
    IsSumOfCubes 9
      (x ^ 3 + y ^ 3 + z ^ 3 + (6 * a ^ 3 + 6 * a * m)) := by
  obtain ⟨p, q, r, hsum⟩ := hthree
  have hp2 : p ^ 2 ≤ m := by omega
  have hq2 : q ^ 2 ≤ m := by omega
  have hr2 : r ^ 2 ≤ m := by omega
  have hp : p ≤ a := by
    by_contra h
    have hap : a + 1 ≤ p := by omega
    have hpow : (a + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hap 2
    nlinarith
  have hq : q ≤ a := by
    by_contra h
    have haq : a + 1 ≤ q := by omega
    have hpow : (a + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left haq 2
    nlinarith
  have hr : r ≤ a := by
    by_contra h
    have har : a + 1 ≤ r := by omega
    have hpow : (a + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left har 2
    nlinarith
  exact nine_cubes_from_three_squares a x y z p q r m hp hq hr hsum

theorem eight_cubes_from_bounded_four_squares
    (a p q r s m : ℕ)
    (hp : p ≤ a) (hq : q ≤ a) (hr : r ≤ a) (hs : s ≤ a)
    (hm : p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 = m) :
    IsSumOfCubes 8 (8 * a ^ 3 + 6 * a * m) := by
  have h0 : IsSumOfCubes 0 0 := ⟨Fin.elim0, by simp⟩
  have h1 := cons_cube (a - s) h0
  have h2 := cons_cube (a + s) h1
  have h3 := cons_cube (a - r) h2
  have h4 := cons_cube (a + r) h3
  have h5 := cons_cube (a - q) h4
  have h6 := cons_cube (a + q) h5
  have h7 := cons_cube (a - p) h6
  have h8 := cons_cube (a + p) h7
  have heq :
      (a + p) ^ 3 +
          ((a - p) ^ 3 +
            ((a + q) ^ 3 +
              ((a - q) ^ 3 +
                ((a + r) ^ 3 +
                  ((a - r) ^ 3 + ((a + s) ^ 3 + ((a - s) ^ 3 + 0))))))) =
        8 * a ^ 3 + 6 * a * m := by
    calc
      _ = ((a + p) ^ 3 + (a - p) ^ 3) +
          ((a + q) ^ 3 + (a - q) ^ 3) +
          ((a + r) ^ 3 + (a - r) ^ 3) +
          ((a + s) ^ 3 + (a - s) ^ 3) := by ring
      _ = (2 * a ^ 3 + 6 * a * p ^ 2) +
          (2 * a ^ 3 + 6 * a * q ^ 2) +
          (2 * a ^ 3 + 6 * a * r ^ 2) +
          (2 * a ^ 3 + 6 * a * s ^ 2) := by
            rw [symmetric_cube_pair a p hp, symmetric_cube_pair a q hq,
              symmetric_cube_pair a r hr, symmetric_cube_pair a s hs]
      _ = 8 * a ^ 3 + 6 * a * m := by rw [← hm]; ring
  rw [← heq]
  exact h8

theorem eight_cubes_of_le_square (a m : ℕ) (hm : m ≤ a ^ 2) :
    IsSumOfCubes 8 (8 * a ^ 3 + 6 * a * m) := by
  obtain ⟨p, q, r, s, hsum⟩ := Nat.sum_four_squares m
  have hp2 : p ^ 2 ≤ m := by omega
  have hq2 : q ^ 2 ≤ m := by omega
  have hr2 : r ^ 2 ≤ m := by omega
  have hs2 : s ^ 2 ≤ m := by omega
  have hp : p ≤ a := by
    by_contra h
    have hap : a + 1 ≤ p := by omega
    have hpow : (a + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hap 2
    nlinarith
  have hq : q ≤ a := by
    by_contra h
    have haq : a + 1 ≤ q := by omega
    have hpow : (a + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left haq 2
    nlinarith
  have hr : r ≤ a := by
    by_contra h
    have har : a + 1 ≤ r := by omega
    have hpow : (a + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left har 2
    nlinarith
  have hs : s ≤ a := by
    by_contra h
    have has : a + 1 ≤ s := by omega
    have hpow : (a + 1) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left has 2
    nlinarith
  exact eight_cubes_from_bounded_four_squares a p q r s m hp hq hr hs hsum

theorem nine_cubes_of_center_decomposition (a b m : ℕ) (hm : m ≤ a ^ 2) :
    IsSumOfCubes 9 (b ^ 3 + (8 * a ^ 3 + 6 * a * m)) := by
  exact cons_cube b (eight_cubes_of_le_square a m hm)

theorem eight_cubes_from_bounded_odd_four_squares
    (a p q r s m : ℕ)
    (hp : p ≤ a) (hq : q ≤ a) (hr : r ≤ a) (hs : s ≤ a)
    (hm :
      (2 * p + 1) ^ 2 + (2 * q + 1) ^ 2 +
        (2 * r + 1) ^ 2 + (2 * s + 1) ^ 2 = 4 * m) :
    IsSumOfCubes 8 ((2 * a + 1) ^ 3 + 3 * (2 * a + 1) * m) := by
  have h0 : IsSumOfCubes 0 0 := ⟨Fin.elim0, by simp⟩
  have h1 := cons_cube (a - s) h0
  have h2 := cons_cube (a + s + 1) h1
  have h3 := cons_cube (a - r) h2
  have h4 := cons_cube (a + r + 1) h3
  have h5 := cons_cube (a - q) h4
  have h6 := cons_cube (a + q + 1) h5
  have h7 := cons_cube (a - p) h6
  have h8 := cons_cube (a + p + 1) h7
  have heq :
      (a + p + 1) ^ 3 +
          ((a - p) ^ 3 +
            ((a + q + 1) ^ 3 +
              ((a - q) ^ 3 +
                ((a + r + 1) ^ 3 +
                  ((a - r) ^ 3 +
                    ((a + s + 1) ^ 3 + ((a - s) ^ 3 + 0))))))) =
        (2 * a + 1) ^ 3 + 3 * (2 * a + 1) * m := by
    have hscaled :
        4 *
            ((a + p + 1) ^ 3 +
              ((a - p) ^ 3 +
                ((a + q + 1) ^ 3 +
                  ((a - q) ^ 3 +
                    ((a + r + 1) ^ 3 +
                      ((a - r) ^ 3 +
                        ((a + s + 1) ^ 3 + ((a - s) ^ 3 + 0)))))))) =
          4 * ((2 * a + 1) ^ 3 + 3 * (2 * a + 1) * m) := by
      calc
        _ = 4 * ((a + p + 1) ^ 3 + (a - p) ^ 3) +
            4 * ((a + q + 1) ^ 3 + (a - q) ^ 3) +
            4 * ((a + r + 1) ^ 3 + (a - r) ^ 3) +
            4 * ((a + s + 1) ^ 3 + (a - s) ^ 3) := by ring
        _ = ((2 * a + 1) ^ 3 + 3 * (2 * a + 1) * (2 * p + 1) ^ 2) +
            ((2 * a + 1) ^ 3 + 3 * (2 * a + 1) * (2 * q + 1) ^ 2) +
            ((2 * a + 1) ^ 3 + 3 * (2 * a + 1) * (2 * r + 1) ^ 2) +
            ((2 * a + 1) ^ 3 + 3 * (2 * a + 1) * (2 * s + 1) ^ 2) := by
              rw [offset_cube_pair a p hp, offset_cube_pair a q hq,
                offset_cube_pair a r hr, offset_cube_pair a s hs]
        _ = 4 * (2 * a + 1) ^ 3 +
            3 * (2 * a + 1) *
              ((2 * p + 1) ^ 2 + (2 * q + 1) ^ 2 +
                (2 * r + 1) ^ 2 + (2 * s + 1) ^ 2) := by ring
        _ = 4 * ((2 * a + 1) ^ 3 + 3 * (2 * a + 1) * m) := by
              rw [hm]
              ring
    omega
  rw [← heq]
  exact h8

theorem nine_cubes_from_bounded_odd_four_squares
    (a b p q r s m : ℕ)
    (hp : p ≤ a) (hq : q ≤ a) (hr : r ≤ a) (hs : s ≤ a)
    (hm :
      (2 * p + 1) ^ 2 + (2 * q + 1) ^ 2 +
        (2 * r + 1) ^ 2 + (2 * s + 1) ^ 2 = 4 * m) :
    IsSumOfCubes 9
      (b ^ 3 + ((2 * a + 1) ^ 3 + 3 * (2 * a + 1) * m)) := by
  exact cons_cube b
    (eight_cubes_from_bounded_odd_four_squares a p q r s m hp hq hr hs hm)

theorem six_cubes_from_three_odd_squares
    (a p q r m : ℕ)
    (hp : p ≤ a) (hq : q ≤ a) (hr : r ≤ a)
    (hm :
      (2 * p + 1) ^ 2 + (2 * q + 1) ^ 2 + (2 * r + 1) ^ 2 =
        8 * m + 3) :
    IsSumOfCubes 6
      (3 * ((a + 1) ^ 3 + a ^ 3) + 6 * (2 * a + 1) * m) := by
  have h0 : IsSumOfCubes 0 0 := ⟨Fin.elim0, by simp⟩
  have h1 := cons_cube (a - r) h0
  have h2 := cons_cube (a + r + 1) h1
  have h3 := cons_cube (a - q) h2
  have h4 := cons_cube (a + q + 1) h3
  have h5 := cons_cube (a - p) h4
  have h6 := cons_cube (a + p + 1) h5
  have heq :
      (a + p + 1) ^ 3 +
          ((a - p) ^ 3 +
            ((a + q + 1) ^ 3 +
              ((a - q) ^ 3 +
                ((a + r + 1) ^ 3 + ((a - r) ^ 3 + 0))))) =
        3 * ((a + 1) ^ 3 + a ^ 3) + 6 * (2 * a + 1) * m := by
    have hscaled :
        4 *
            ((a + p + 1) ^ 3 +
              ((a - p) ^ 3 +
                ((a + q + 1) ^ 3 +
                  ((a - q) ^ 3 +
                    ((a + r + 1) ^ 3 + ((a - r) ^ 3 + 0)))))) =
          4 *
            (3 * ((a + 1) ^ 3 + a ^ 3) +
              6 * (2 * a + 1) * m) := by
      calc
        _ = 4 * ((a + p + 1) ^ 3 + (a - p) ^ 3) +
            4 * ((a + q + 1) ^ 3 + (a - q) ^ 3) +
            4 * ((a + r + 1) ^ 3 + (a - r) ^ 3) := by ring
        _ = ((2 * a + 1) ^ 3 +
              3 * (2 * a + 1) * (2 * p + 1) ^ 2) +
            ((2 * a + 1) ^ 3 +
              3 * (2 * a + 1) * (2 * q + 1) ^ 2) +
            ((2 * a + 1) ^ 3 +
              3 * (2 * a + 1) * (2 * r + 1) ^ 2) := by
              rw [offset_cube_pair a p hp, offset_cube_pair a q hq,
                offset_cube_pair a r hr]
        _ = 3 * (2 * a + 1) ^ 3 +
            3 * (2 * a + 1) *
              ((2 * p + 1) ^ 2 + (2 * q + 1) ^ 2 +
                (2 * r + 1) ^ 2) := by ring
        _ = 4 *
            (3 * ((a + 1) ^ 3 + a ^ 3) +
              6 * (2 * a + 1) * m) := by
              rw [hm]
              ring
    omega
  rw [← heq]
  exact h6

theorem nine_cubes_from_three_odd_squares
    (a x y z p q r m : ℕ)
    (hp : p ≤ a) (hq : q ≤ a) (hr : r ≤ a)
    (hm :
      (2 * p + 1) ^ 2 + (2 * q + 1) ^ 2 + (2 * r + 1) ^ 2 =
        8 * m + 3) :
    IsSumOfCubes 9
      (x ^ 3 + y ^ 3 + z ^ 3 +
        (3 * ((a + 1) ^ 3 + a ^ 3) + 6 * (2 * a + 1) * m)) := by
  have h6 := six_cubes_from_three_odd_squares a p q r m hp hq hr hm
  simpa [Nat.add_assoc] using cons_cube x (cons_cube y (cons_cube z h6))

theorem isSumOfCubes_nine_23 : IsSumOfCubes 9 23 := by
  refine ⟨![2, 2, 1, 1, 1, 1, 1, 1, 1], ?_⟩
  norm_num [Fin.sum_univ_succ]

theorem isSumOfCubes_nine_239 : IsSumOfCubes 9 239 := by
  refine ⟨![4, 4, 3, 3, 3, 3, 1, 1, 1], ?_⟩
  norm_num [Fin.sum_univ_succ]

theorem not_isSumOfCubes_eight_23 : ¬ IsSumOfCubes 8 23 := by
  rintro ⟨x, hsum⟩
  have hcube (i : Fin 8) : x i ^ 3 = 0 ∨ x i ^ 3 = 1 ∨ x i ^ 3 = 8 := by
    have hle : x i ^ 3 ≤ 23 := by
      rw [← hsum]
      exact Finset.single_le_sum
        (s := Finset.univ) (f := fun j : Fin 8 ↦ x j ^ 3)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hxi : x i ≤ 2 := by
      by_contra h
      have hthree : 3 ≤ x i := by omega
      have hpow : 3 ^ 3 ≤ x i ^ 3 := Nat.pow_le_pow_left hthree 3
      norm_num at hpow
      omega
    have : x i = 0 ∨ x i = 1 ∨ x i = 2 := by omega
    rcases this with h | h | h <;> simp [h]
  have h0 := hcube (0 : Fin 8)
  have h1 := hcube (1 : Fin 8)
  have h2 := hcube (2 : Fin 8)
  have h3 := hcube (3 : Fin 8)
  have h4 := hcube (4 : Fin 8)
  have h5 := hcube (5 : Fin 8)
  have h6 := hcube (6 : Fin 8)
  have h7 := hcube (7 : Fin 8)
  simp [Fin.sum_univ_succ] at hsum
  omega

theorem exists_not_isSumOfCubes_eight : ∃ n : ℕ, ¬ IsSumOfCubes 8 n :=
  ⟨23, not_isSumOfCubes_eight_23⟩

end Submission.Helpers
