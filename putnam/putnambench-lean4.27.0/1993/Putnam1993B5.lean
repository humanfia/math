import Mathlib

private def putnam1993B5Det {R : Type*} [CommRing R] (A B C U V W : R) : R :=
  (2 * A) * (2 * B) * (2 * C) - (2 * A) * (B + C - W) * (B + C - W) -
    (A + B - U) * (A + B - U) * (2 * C) +
    (A + B - U) * (B + C - W) * (A + C - V) +
    (A + C - V) * (A + B - U) * (B + C - W) -
    (A + C - V) * (2 * B) * (A + C - V)

private lemma putnam1993B5_odd_sq_zmod_eight (n : ℤ) (hn : Odd n) :
    ((n ^ 2 : ℤ) : ZMod 8) = 1 := by
  rcases hn with ⟨k, hk⟩
  rw [hk]
  push_cast
  change (2 * (k : ZMod 8) + 1) ^ 2 = 1
  generalize (k : ZMod 8) = z
  fin_cases z <;> decide

private lemma putnam1993B5_det_zmod_eight (A B C U V W : ℤ)
    (hA : ((A : ℤ) : ZMod 8) = 1)
    (hB : ((B : ℤ) : ZMod 8) = 1)
    (hC : ((C : ℤ) : ZMod 8) = 1)
    (hU : ((U : ℤ) : ZMod 8) = 1)
    (hV : ((V : ℤ) : ZMod 8) = 1)
    (hW : ((W : ℤ) : ZMod 8) = 1) :
    ((putnam1993B5Det A B C U V W : ℤ) : ZMod 8) = 4 := by
  unfold putnam1993B5Det
  push_cast
  rw [hA, hB, hC, hU, hV, hW]
  native_decide

private lemma putnam1993B5_det_zero_of_coords (x1 y1 x2 y2 x3 y3 : ℝ) :
    putnam1993B5Det (x1 ^ 2 + y1 ^ 2) (x2 ^ 2 + y2 ^ 2) (x3 ^ 2 + y3 ^ 2)
      ((x1 - x2) ^ 2 + (y1 - y2) ^ 2)
      ((x1 - x3) ^ 2 + (y1 - y3) ^ 2)
      ((x2 - x3) ^ 2 + (y2 - y3) ^ 2) = 0 := by
  unfold putnam1993B5Det
  ring

private lemma putnam1993B5_sqdist_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, Real.dist_eq]

/--
Show there do not exist four points in the Euclidean plane such that the pairwise distances between the points are all odd integers.
-/
theorem putnam_1993_b5:
  ¬∃ p : Fin 4 → (EuclideanSpace ℝ (Fin 2)),
    ∀ i j, i ≠ j →
      (∃ n : ℤ, dist (p i) (p j) = n ∧ Odd n) :=
by
  rintro ⟨p, hp⟩
  obtain ⟨n10, hn10dist, hn10odd⟩ := hp 1 0 (by decide)
  obtain ⟨n20, hn20dist, hn20odd⟩ := hp 2 0 (by decide)
  obtain ⟨n30, hn30dist, hn30odd⟩ := hp 3 0 (by decide)
  obtain ⟨n12, hn12dist, hn12odd⟩ := hp 1 2 (by decide)
  obtain ⟨n13, hn13dist, hn13odd⟩ := hp 1 3 (by decide)
  obtain ⟨n23, hn23dist, hn23odd⟩ := hp 2 3 (by decide)
  let A : ℤ := n10 ^ 2
  let B : ℤ := n20 ^ 2
  let C : ℤ := n30 ^ 2
  let U : ℤ := n12 ^ 2
  let V : ℤ := n13 ^ 2
  let W : ℤ := n23 ^ 2
  have hA8 : ((A : ℤ) : ZMod 8) = 1 := by
    dsimp [A]
    exact putnam1993B5_odd_sq_zmod_eight n10 hn10odd
  have hB8 : ((B : ℤ) : ZMod 8) = 1 := by
    dsimp [B]
    exact putnam1993B5_odd_sq_zmod_eight n20 hn20odd
  have hC8 : ((C : ℤ) : ZMod 8) = 1 := by
    dsimp [C]
    exact putnam1993B5_odd_sq_zmod_eight n30 hn30odd
  have hU8 : ((U : ℤ) : ZMod 8) = 1 := by
    dsimp [U]
    exact putnam1993B5_odd_sq_zmod_eight n12 hn12odd
  have hV8 : ((V : ℤ) : ZMod 8) = 1 := by
    dsimp [V]
    exact putnam1993B5_odd_sq_zmod_eight n13 hn13odd
  have hW8 : ((W : ℤ) : ZMod 8) = 1 := by
    dsimp [W]
    exact putnam1993B5_odd_sq_zmod_eight n23 hn23odd
  let x1 : ℝ := p 1 0 - p 0 0
  let y1 : ℝ := p 1 1 - p 0 1
  let x2 : ℝ := p 2 0 - p 0 0
  let y2 : ℝ := p 2 1 - p 0 1
  let x3 : ℝ := p 3 0 - p 0 0
  let y3 : ℝ := p 3 1 - p 0 1
  have hAreal : (A : ℝ) = x1 ^ 2 + y1 ^ 2 := by
    dsimp [A, x1, y1]
    calc
      ((n10 ^ 2 : ℤ) : ℝ) = dist (p 1) (p 0) ^ 2 := by
        rw [hn10dist]
        norm_num
      _ = (p 1 0 - p 0 0) ^ 2 + (p 1 1 - p 0 1) ^ 2 :=
        putnam1993B5_sqdist_eq _ _
  have hBreal : (B : ℝ) = x2 ^ 2 + y2 ^ 2 := by
    dsimp [B, x2, y2]
    calc
      ((n20 ^ 2 : ℤ) : ℝ) = dist (p 2) (p 0) ^ 2 := by
        rw [hn20dist]
        norm_num
      _ = (p 2 0 - p 0 0) ^ 2 + (p 2 1 - p 0 1) ^ 2 :=
        putnam1993B5_sqdist_eq _ _
  have hCreal : (C : ℝ) = x3 ^ 2 + y3 ^ 2 := by
    dsimp [C, x3, y3]
    calc
      ((n30 ^ 2 : ℤ) : ℝ) = dist (p 3) (p 0) ^ 2 := by
        rw [hn30dist]
        norm_num
      _ = (p 3 0 - p 0 0) ^ 2 + (p 3 1 - p 0 1) ^ 2 :=
        putnam1993B5_sqdist_eq _ _
  have hUreal : (U : ℝ) = (x1 - x2) ^ 2 + (y1 - y2) ^ 2 := by
    dsimp [U, x1, y1, x2, y2]
    calc
      ((n12 ^ 2 : ℤ) : ℝ) = dist (p 1) (p 2) ^ 2 := by
        rw [hn12dist]
        norm_num
      _ = (p 1 0 - p 2 0) ^ 2 + (p 1 1 - p 2 1) ^ 2 :=
        putnam1993B5_sqdist_eq _ _
      _ = ((p 1 0 - p 0 0) - (p 2 0 - p 0 0)) ^ 2 +
          ((p 1 1 - p 0 1) - (p 2 1 - p 0 1)) ^ 2 := by
        ring
  have hVreal : (V : ℝ) = (x1 - x3) ^ 2 + (y1 - y3) ^ 2 := by
    dsimp [V, x1, y1, x3, y3]
    calc
      ((n13 ^ 2 : ℤ) : ℝ) = dist (p 1) (p 3) ^ 2 := by
        rw [hn13dist]
        norm_num
      _ = (p 1 0 - p 3 0) ^ 2 + (p 1 1 - p 3 1) ^ 2 :=
        putnam1993B5_sqdist_eq _ _
      _ = ((p 1 0 - p 0 0) - (p 3 0 - p 0 0)) ^ 2 +
          ((p 1 1 - p 0 1) - (p 3 1 - p 0 1)) ^ 2 := by
        ring
  have hWreal : (W : ℝ) = (x2 - x3) ^ 2 + (y2 - y3) ^ 2 := by
    dsimp [W, x2, y2, x3, y3]
    calc
      ((n23 ^ 2 : ℤ) : ℝ) = dist (p 2) (p 3) ^ 2 := by
        rw [hn23dist]
        norm_num
      _ = (p 2 0 - p 3 0) ^ 2 + (p 2 1 - p 3 1) ^ 2 :=
        putnam1993B5_sqdist_eq _ _
      _ = ((p 2 0 - p 0 0) - (p 3 0 - p 0 0)) ^ 2 +
          ((p 2 1 - p 0 1) - (p 3 1 - p 0 1)) ^ 2 := by
        ring
  have hdetReal : putnam1993B5Det (A : ℝ) B C U V W = 0 := by
    rw [hAreal, hBreal, hCreal, hUreal, hVreal, hWreal]
    exact putnam1993B5_det_zero_of_coords x1 y1 x2 y2 x3 y3
  have hdetInt : putnam1993B5Det A B C U V W = 0 := by
    have hcast : ((putnam1993B5Det A B C U V W : ℤ) : ℝ) = 0 := by
      rw [show ((putnam1993B5Det A B C U V W : ℤ) : ℝ) =
          putnam1993B5Det (A : ℝ) B C U V W by
        unfold putnam1993B5Det
        push_cast
        ring]
      exact hdetReal
    exact_mod_cast hcast
  have hdetMod := putnam1993B5_det_zmod_eight A B C U V W hA8 hB8 hC8 hU8 hV8 hW8
  have hzeroMod : ((putnam1993B5Det A B C U V W : ℤ) : ZMod 8) = 0 := by
    simp [hdetInt]
  rw [hzeroMod] at hdetMod
  have : (0 : ZMod 8) ≠ 4 := by
    native_decide
  exact this hdetMod
