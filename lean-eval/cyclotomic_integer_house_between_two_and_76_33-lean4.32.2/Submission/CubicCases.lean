import Mathlib

namespace Submission.CubicCases

set_option maxHeartbeats 0

def cubicCases : List (ℤ × ℤ × ℤ) :=
  [(-6, 11, -6), (-5, 6, 0), (-4, 3, 0), (-4, 3, 1), (-4, 1, 6),
   (-3, 2, 0), (-3, 0, 1), (-3, 0, 3), (-3, -1, 3),
   (-2, -1, 1), (-2, -1, 2), (-2, -3, 0), (-2, -3, 5), (-2, -5, 6),
   (-1, -2, 0), (-1, -2, 1), (-1, -4, -1), (-1, -4, 4),
   (-1, -6, 0), (-1, -6, 7),
   (0, -3, -1), (0, -3, 1), (0, -4, 0), (0, -7, -7),
   (0, -7, -6), (0, -7, 6), (0, -7, 7),
   (1, -2, -1), (1, -2, 0), (1, -4, -4), (1, -4, 1),
   (1, -6, -7), (1, -6, 0),
   (2, -1, -2), (2, -1, -1), (2, -3, -5), (2, -3, 0), (2, -5, -6),
   (3, 2, 0), (3, 0, -3), (3, 0, -1), (3, -1, -3),
   (4, 3, -1), (4, 3, 0), (4, 1, -6), (5, 6, 0), (6, 11, 6)]

def aVal (i : Fin 13) : ℤ := (i : ℕ) - 6
def bVal (i : Fin 31) : ℤ := (i : ℕ) - 15
def cVal (i : Fin 25) : ℤ := (i : ℕ) - 12
def dVal (i : Fin 24) : ℤ := (i : ℕ) + 1

def cubicDisc (A B C : ℤ) : ℤ :=
  A ^ 2 * B ^ 2 - 4 * B ^ 3 - 4 * A ^ 3 * C - 27 * C ^ 2 + 18 * A * B * C

theorem cubicCases_certificate : ∀ (i : Fin 13) (j : Fin 31) (k : Fin 25),
    3 ≤ aVal i ^ 2 - 2 * bVal j →
    aVal i ^ 2 - 2 * bVal j ≤ 15 →
    -36 ≤ aVal i ^ 3 - 3 * aVal i * bVal j + 3 * cVal k →
    aVal i ^ 3 - 3 * aVal i * bVal j + 3 * cVal k ≤ 36 →
    (∃ l : Fin 24, dVal l ^ 2 = cubicDisc (aVal i) (bVal j) (cVal k)) →
      (aVal i, bVal j, cVal k) ∈ cubicCases := by
  decide

lemma cubicCases_of_integer_data
    (A B C D : ℤ)
    (hAlo : -6 ≤ A) (hAhi : A ≤ 6)
    (hBlo : -15 ≤ B) (hBhi : B ≤ 15)
    (hClo : -12 ≤ C) (hChi : C ≤ 12)
    (hDlo : 1 ≤ D) (hDhi : D ≤ 24)
    (hp2lo : 3 ≤ A ^ 2 - 2 * B) (hp2hi : A ^ 2 - 2 * B ≤ 15)
    (hp3lo : -36 ≤ A ^ 3 - 3 * A * B + 3 * C)
    (hp3hi : A ^ 3 - 3 * A * B + 3 * C ≤ 36)
    (hdisc : D ^ 2 = cubicDisc A B C) : (A, B, C) ∈ cubicCases := by
  let i : Fin 13 := ⟨(A + 6).toNat, by omega⟩
  let j : Fin 31 := ⟨(B + 15).toNat, by omega⟩
  let k : Fin 25 := ⟨(C + 12).toNat, by omega⟩
  let l : Fin 24 := ⟨(D - 1).toNat, by omega⟩
  have hi : aVal i = A := by dsimp [i, aVal]; omega
  have hj : bVal j = B := by dsimp [j, bVal]; omega
  have hk : cVal k = C := by dsimp [k, cVal]; omega
  have hl : dVal l = D := by dsimp [l, dVal]; omega
  simpa [hi, hj, hk] using cubicCases_certificate i j k
    (by simpa [hi, hj] using hp2lo)
    (by simpa [hi, hj] using hp2hi)
    (by simpa [hi, hj, hk] using hp3lo)
    (by simpa [hi, hj, hk] using hp3hi)
    ⟨l, by simpa [hi, hj, hk, hl] using hdisc⟩

def bern0 : ℤ × ℤ × ℤ → ℤ
  | (A, B, C) => 107811 * (8 - 4 * A + 2 * B - C)

def bern1 : ℤ × ℤ × ℤ → ℤ
  | (A, B, C) =>
      107811 * (8 - 4 * A + 2 * B - C) + 10890 * (12 - 4 * A + B)

def bern3 : ℤ × ℤ × ℤ → ℤ
  | (A, B, C) =>
      3 * (76 ^ 3 - 33 * A * 76 ^ 2 + 33 ^ 2 * B * 76 - 33 ^ 3 * C)

def bern2 : ℤ × ℤ × ℤ → ℤ
  | (A, B, C) =>
      3 * (76 ^ 3 - 33 * A * 76 ^ 2 + 33 ^ 2 * B * 76 - 33 ^ 3 * C) -
        10 * (3 * 76 ^ 2 - 2 * A * 76 * 33 + B * 33 ^ 2)

def sameWeakSign (q : ℤ × ℤ × ℤ) : Prop :=
  (0 ≤ bern0 q ∧ 0 ≤ bern1 q ∧ 0 ≤ bern2 q ∧ 0 ≤ bern3 q ∧
      (0 < bern0 q ∨ 0 < bern1 q ∨ 0 < bern2 q ∨ 0 < bern3 q)) ∨
    (bern0 q ≤ 0 ∧ bern1 q ≤ 0 ∧ bern2 q ≤ 0 ∧ bern3 q ≤ 0 ∧
      (bern0 q < 0 ∨ bern1 q < 0 ∨ bern2 q < 0 ∨ bern3 q < 0))

instance (q : ℤ × ℤ × ℤ) : Decidable (sameWeakSign q) := by
  unfold sameWeakSign
  infer_instance

def positiveCertificate (q : ℤ × ℤ × ℤ) : Bool :=
  decide (q = (1, -6, -7) ∨ q = (2, -1, -1) ∨ sameWeakSign q)

theorem cubicCases_positive_certificate : cubicCases.all positiveCertificate = true := by
  decide

lemma cubicCases_exception_or_sign {q : ℤ × ℤ × ℤ} (hq : q ∈ cubicCases) :
    q = (1, -6, -7) ∨ q = (2, -1, -1) ∨ sameWeakSign q := by
  have h := (List.all_eq_true.mp cubicCases_positive_certificate) q hq
  exact of_decide_eq_true (by simpa [positiveCertificate] using h)

lemma bernstein_ne_zero
    (A B C : ℤ) (x : ℝ)
    (hxlo : 2 < x) (hxhi : x < (76 : ℝ) / 33)
    (hsign : sameWeakSign (A, B, C)) :
    x ^ 3 - (A : ℝ) * x ^ 2 + (B : ℝ) * x - C ≠ 0 := by
  intro hp
  let t : ℝ := x - 2
  let u : ℝ := (76 : ℝ) / 33 - x
  have ht : 0 < t := by dsimp [t]; linarith
  have hu : 0 < u := by dsimp [u]; linarith
  have ht3 : 0 < t ^ 3 := pow_pos ht 3
  have hu3 : 0 < u ^ 3 := pow_pos hu 3
  have hid :
      (107811 : ℝ) * ((10 : ℝ) / 33) ^ 3 *
          (x ^ 3 - (A : ℝ) * x ^ 2 + (B : ℝ) * x - C) =
        (bern0 (A, B, C) : ℝ) * u ^ 3 +
          3 * (bern1 (A, B, C) : ℝ) * t * u ^ 2 +
          3 * (bern2 (A, B, C) : ℝ) * t ^ 2 * u +
          (bern3 (A, B, C) : ℝ) * t ^ 3 := by
    dsimp [t, u, bern0, bern1, bern2, bern3]
    push_cast
    ring
  rw [hp, mul_zero] at hid
  rcases hsign with ⟨h0, h1, h2, h3, hs⟩ | ⟨h0, h1, h2, h3, hs⟩
  · have h0' : 0 ≤ (bern0 (A, B, C) : ℝ) := by exact_mod_cast h0
    have h1' : 0 ≤ (bern1 (A, B, C) : ℝ) := by exact_mod_cast h1
    have h2' : 0 ≤ (bern2 (A, B, C) : ℝ) := by exact_mod_cast h2
    have h3' : 0 ≤ (bern3 (A, B, C) : ℝ) := by exact_mod_cast h3
    have hr0 : 0 ≤ (bern0 (A, B, C) : ℝ) * u ^ 3 := by positivity
    have hr1 : 0 ≤ 3 * (bern1 (A, B, C) : ℝ) * t * u ^ 2 := by positivity
    have hr2 : 0 ≤ 3 * (bern2 (A, B, C) : ℝ) * t ^ 2 * u := by positivity
    have hr3 : 0 ≤ (bern3 (A, B, C) : ℝ) * t ^ 3 := by positivity
    rcases hs with hs | hs | hs | hs
    · have hs' : 0 < (bern0 (A, B, C) : ℝ) := by exact_mod_cast hs
      have hrs : 0 < (bern0 (A, B, C) : ℝ) * u ^ 3 := by positivity
      nlinarith
    · have hs' : 0 < (bern1 (A, B, C) : ℝ) := by exact_mod_cast hs
      have hrs : 0 < 3 * (bern1 (A, B, C) : ℝ) * t * u ^ 2 := by positivity
      nlinarith
    · have hs' : 0 < (bern2 (A, B, C) : ℝ) := by exact_mod_cast hs
      have hrs : 0 < 3 * (bern2 (A, B, C) : ℝ) * t ^ 2 * u := by positivity
      nlinarith
    · have hs' : 0 < (bern3 (A, B, C) : ℝ) := by exact_mod_cast hs
      have hrs : 0 < (bern3 (A, B, C) : ℝ) * t ^ 3 := by positivity
      nlinarith
  · have h0' : (bern0 (A, B, C) : ℝ) ≤ 0 := by exact_mod_cast h0
    have h1' : (bern1 (A, B, C) : ℝ) ≤ 0 := by exact_mod_cast h1
    have h2' : (bern2 (A, B, C) : ℝ) ≤ 0 := by exact_mod_cast h2
    have h3' : (bern3 (A, B, C) : ℝ) ≤ 0 := by exact_mod_cast h3
    have hr0 : (bern0 (A, B, C) : ℝ) * u ^ 3 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h0' (le_of_lt hu3)
    have hr1 : 3 * (bern1 (A, B, C) : ℝ) * t * u ^ 2 ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h1') (le_of_lt ht)
      · exact sq_nonneg u
    have hr2 : 3 * (bern2 (A, B, C) : ℝ) * t ^ 2 * u ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h2') (sq_nonneg t)
      · exact le_of_lt hu
    have hr3 : (bern3 (A, B, C) : ℝ) * t ^ 3 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h3' (le_of_lt ht3)
    rcases hs with hs | hs | hs | hs
    · have hs' : (bern0 (A, B, C) : ℝ) < 0 := by exact_mod_cast hs
      have hrs : (bern0 (A, B, C) : ℝ) * u ^ 3 < 0 :=
        mul_neg_of_neg_of_pos hs' hu3
      nlinarith
    · have hs' : (bern1 (A, B, C) : ℝ) < 0 := by exact_mod_cast hs
      have hrs : 3 * (bern1 (A, B, C) : ℝ) * t * u ^ 2 < 0 := by
        apply mul_neg_of_neg_of_pos
        · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hs') ht
        · exact sq_pos_of_pos hu
      nlinarith
    · have hs' : (bern2 (A, B, C) : ℝ) < 0 := by exact_mod_cast hs
      have hrs : 3 * (bern2 (A, B, C) : ℝ) * t ^ 2 * u < 0 := by
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hs')
            (sq_pos_of_pos ht)) hu
      nlinarith
    · have hs' : (bern3 (A, B, C) : ℝ) < 0 := by exact_mod_cast hs
      have hrs : (bern3 (A, B, C) : ℝ) * t ^ 3 < 0 :=
        mul_neg_of_neg_of_pos hs' ht3
      nlinarith

lemma positive_root_forces_exception
    (A B C : ℤ) (x : ℝ) (hmem : (A, B, C) ∈ cubicCases)
    (hxlo : 2 < x) (hxhi : x < (76 : ℝ) / 33)
    (hpoly : x ^ 3 - (A : ℝ) * x ^ 2 + (B : ℝ) * x - C = 0) :
    (A, B, C) = (1, -6, -7) ∨ (A, B, C) = (2, -1, -1) := by
  rcases cubicCases_exception_or_sign hmem with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (bernstein_ne_zero A B C x hxlo hxhi h hpoly).elim

lemma first_exception_no_negative_root
    (y : ℝ) (hylo : -(76 : ℝ) / 33 < y) (hyhi : y < -1) :
    y ^ 3 - y ^ 2 - 6 * y + 7 ≠ 0 := by
  intro hp
  let t : ℝ := y + (76 : ℝ) / 33
  let u : ℝ := -1 - y
  have ht : 0 < t := by dsimp [t]; linarith
  have hu : 0 < u := by dsimp [u]; linarith
  have h0 : 0 < (118559 : ℝ) / 35937 * u ^ 3 := by positivity
  have h1 : 0 < 3 * ((31379 : ℝ) / 3267) * t * u ^ 2 := by positivity
  have h2 : 0 < 3 * ((1132 : ℝ) / 99) * t ^ 2 * u := by positivity
  have h3 : 0 < 11 * t ^ 3 := by positivity
  have hid :
      ((43 : ℝ) / 33) ^ 3 * (y ^ 3 - y ^ 2 - 6 * y + 7) =
        (118559 : ℝ) / 35937 * u ^ 3 +
          3 * ((31379 : ℝ) / 3267) * t * u ^ 2 +
          3 * ((1132 : ℝ) / 99) * t ^ 2 * u + 11 * t ^ 3 := by
    dsimp [t, u]
    ring
  rw [hp, mul_zero] at hid
  nlinarith

lemma second_exception_no_negative_root
    (y : ℝ) (hylo : -(76 : ℝ) / 33 < y) (hyhi : y < -1) :
    y ^ 3 - 2 * y ^ 2 - y + 1 ≠ 0 := by
  intro hp
  let t : ℝ := y + (76 : ℝ) / 33
  let u : ℝ := -1 - y
  have ht : 0 < t := by dsimp [t]; linarith
  have hu : 0 < u := by dsimp [u]; linarith
  have hc0 : (-(701491 : ℝ) / 35937) < 0 := by norm_num
  have hc1 : (-(29540 : ℝ) / 3267) < 0 := by norm_num
  have hc2 : (-(119 : ℝ) / 33) < 0 := by norm_num
  have h0 : (-(701491 : ℝ) / 35937) * u ^ 3 < 0 :=
    mul_neg_of_neg_of_pos hc0 (pow_pos hu 3)
  have h1 : 3 * (-(29540 : ℝ) / 3267) * t * u ^ 2 < 0 := by
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hc1) ht)
      (sq_pos_of_pos hu)
  have h2 : 3 * (-(119 : ℝ) / 33) * t ^ 2 * u < 0 := by
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hc2)
        (sq_pos_of_pos ht)) hu
  have h3 : -t ^ 3 < 0 := by linarith [pow_pos ht 3]
  have hid :
      ((43 : ℝ) / 33) ^ 3 * (y ^ 3 - 2 * y ^ 2 - y + 1) =
        (-(701491 : ℝ) / 35937) * u ^ 3 +
          3 * (-(29540 : ℝ) / 3267) * t * u ^ 2 +
          3 * (-(119 : ℝ) / 33) * t ^ 2 * u - t ^ 3 := by
    dsimp [t, u]
    ring
  rw [hp, mul_zero] at hid
  nlinarith

lemma exception_no_negative_root
    (A B C : ℤ) (y : ℝ)
    (hcase : (A, B, C) = (1, -6, -7) ∨ (A, B, C) = (2, -1, -1))
    (hylo : -(76 : ℝ) / 33 < y) (hyhi : y < -1)
    (hpoly : y ^ 3 - (A : ℝ) * y ^ 2 + (B : ℝ) * y - C = 0) : False := by
  rcases hcase with hcase | hcase
  · norm_num at hcase
    rcases hcase with ⟨rfl, rfl, rfl⟩
    exact first_exception_no_negative_root y hylo hyhi (by norm_num at hpoly ⊢; exact hpoly)
  · norm_num at hcase
    rcases hcase with ⟨rfl, rfl, rfl⟩
    exact second_exception_no_negative_root y hylo hyhi (by norm_num at hpoly ⊢; exact hpoly)

def reflectCubic : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | (A, B, C) => (-A, B, -C)

def reflectionCertificate (q : ℤ × ℤ × ℤ) : Bool :=
  decide (reflectCubic q ∈ cubicCases)

theorem cubicCases_reflection_certificate : cubicCases.all reflectionCertificate = true := by
  decide

lemma reflect_mem_cubicCases {q : ℤ × ℤ × ℤ} (hq : q ∈ cubicCases) :
    reflectCubic q ∈ cubicCases := by
  have h := (List.all_eq_true.mp cubicCases_reflection_certificate) q hq
  exact of_decide_eq_true (by simpa [reflectionCertificate] using h)

lemma cubicCases_contradiction
    (A B C : ℤ) (x y z : ℝ)
    (hmem : (A, B, C) ∈ cubicCases)
    (hsum : x + y + z = A)
    (hpair : x * y + y * z + z * x = B)
    (hprod : x * y * z = C)
    (hxhi : x < (76 : ℝ) / 33) (hylo : -(76 : ℝ) / 33 < y)
    (hmax : 1 < x) (hmin : y < -1)
    (hhouse : 2 < x ∨ y < -2) : False := by
  have hxpoly : x ^ 3 - (A : ℝ) * x ^ 2 + (B : ℝ) * x - C = 0 := by
    nlinarith
  have hypoly : y ^ 3 - (A : ℝ) * y ^ 2 + (B : ℝ) * y - C = 0 := by
    nlinarith
  rcases hhouse with hxhouse | hyhouse
  · exact exception_no_negative_root A B C y
      (positive_root_forces_exception A B C x hmem hxhouse hxhi hxpoly) hylo hmin hypoly
  · have hreflect : reflectCubic (A, B, C) ∈ cubicCases := reflect_mem_cubicCases hmem
    have hnegpoly :
        (-y) ^ 3 - ((-A : ℤ) : ℝ) * (-y) ^ 2 + (B : ℝ) * (-y) - (-C : ℤ) = 0 := by
      push_cast
      nlinarith
    have hcase := positive_root_forces_exception (-A) B (-C) (-y)
      (by simpa [reflectCubic] using hreflect) (by linarith) (by linarith) hnegpoly
    have hxnegpoly :
        (-x) ^ 3 - ((-A : ℤ) : ℝ) * (-x) ^ 2 + (B : ℝ) * (-x) - (-C : ℤ) = 0 := by
      push_cast
      nlinarith
    exact exception_no_negative_root (-A) B (-C) (-x) hcase (by linarith) (by linarith)
      hxnegpoly

end Submission.CubicCases
