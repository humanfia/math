import Mathlib

open Set Interval

noncomputable section

private lemma putnam_2014_b6_grid
    {f : ℝ → ℝ}
    (hrat : ∀ r ∈ Icc (0 : ℚ) 1, ∃ a b : ℤ, f r = a + b * r)
    {p q : ℕ} (hq : 0 < q) (hpq : p ≤ q) :
    ∃ A : ℤ, (q : ℝ) * f ((p : ℝ) / q) = A := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hratCast : (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) = (p : ℝ) / (q : ℝ) := by norm_num
  have hmem : ((p : ℚ) / (q : ℚ) : ℚ) ∈ Icc (0 : ℚ) 1 := by
    constructor
    · positivity
    · rw [div_le_one (show (0 : ℚ) < q by exact_mod_cast hq)]
      exact_mod_cast hpq
  obtain ⟨a, b, hb⟩ := hrat ((p : ℚ) / (q : ℚ)) hmem
  refine ⟨a * (q : ℤ) + b * (p : ℤ), ?_⟩
  calc
    (q : ℝ) * f ((p : ℝ) / (q : ℝ))
        = (q : ℝ) * f (((p : ℚ) / (q : ℚ) : ℚ) : ℝ) := by rw [hratCast]
    _ = (q : ℝ) * ((a : ℝ) + (b : ℝ) * (((p : ℚ) / (q : ℚ) : ℚ) : ℝ)) := by rw [hb]
    _ = (a * (q : ℤ) + b * (p : ℤ) : ℤ) := by
      rw [hratCast]
      field_simp [hqR]
      norm_num
      ring

private lemma putnam_2014_b6_abs_div_le_abs_one_div
    {A K D : ℝ} (hD : 0 < D) (h : |A / D| ≤ K * |(1 : ℝ) / D|) :
    |A| ≤ K := by
  rw [abs_div, abs_of_pos hD, abs_of_pos (one_div_pos.mpr hD)] at h
  field_simp [ne_of_gt hD] at h
  simpa using h

private structure SBPair where
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ
  deriving DecidableEq, Repr

namespace SBPair

private def x (P : SBPair) : ℝ := (P.p : ℝ) / (P.q : ℝ)
private def y (P : SBPair) : ℝ := (P.r : ℝ) / (P.s : ℝ)
private def mid (P : SBPair) : ℝ := ((P.p + P.r : ℕ) : ℝ) / ((P.q + P.s : ℕ) : ℝ)
private def denomSum (P : SBPair) : ℕ := P.q + P.s

private def good (P : SBPair) : Prop :=
  0 < P.q ∧ 0 < P.s ∧ P.r * P.q = P.p * P.s + 1 ∧ P.p ≤ P.q ∧ P.r ≤ P.s

private def base : SBPair := ⟨0, 1, 1, 1⟩
private def left (P : SBPair) : SBPair := ⟨P.p, P.q, P.p + P.r, P.q + P.s⟩
private def right (P : SBPair) : SBPair := ⟨P.p + P.r, P.q + P.s, P.r, P.s⟩

private lemma good_base : good base := by
  simp [good, base]

private lemma good.left {P : SBPair} (hP : good P) : good P.left := by
  rcases hP with ⟨hq, hs, hdet, hpq, hrs⟩
  dsimp [good, SBPair.left]
  refine ⟨hq, by omega, ?_, hpq, by omega⟩
  · rw [Nat.add_mul, Nat.mul_add, hdet]
    omega

private lemma good.right {P : SBPair} (hP : good P) : good P.right := by
  rcases hP with ⟨hq, hs, hdet, hpq, hrs⟩
  dsimp [good, SBPair.right]
  refine ⟨by omega, hs, ?_, by omega, hrs⟩
  · rw [Nat.mul_add, Nat.add_mul, hdet]
    omega

private lemma x_le_y {P : SBPair} (hP : good P) : P.x ≤ P.y := by
  rcases hP with ⟨hq, hs, hdet, hpq, hrs⟩
  have hqR : (0 : ℝ) < P.q := by exact_mod_cast hq
  have hsR : (0 : ℝ) < P.s := by exact_mod_cast hs
  rw [x, y, div_le_div_iff₀ hqR hsR]
  have hnat : P.p * P.s ≤ P.r * P.q := by omega
  exact_mod_cast hnat

private lemma x_nonneg {P : SBPair} : 0 ≤ P.x := by
  unfold x
  positivity

private lemma y_le_one {P : SBPair} (hP : good P) : P.y ≤ 1 := by
  rcases hP with ⟨hq, hs, hdet, hpq, hrs⟩
  unfold y
  rw [div_le_one (show (0 : ℝ) < P.s by exact_mod_cast hs)]
  exact_mod_cast hrs

private lemma x_le_one {P : SBPair} (hP : good P) : P.x ≤ 1 := by
  exact (x_le_y hP).trans (y_le_one hP)

private lemma left_x {P : SBPair} : P.left.x = P.x := rfl
private lemma left_y {P : SBPair} : P.left.y = P.mid := by simp [left, y, mid]
private lemma right_x {P : SBPair} : P.right.x = P.mid := by simp [right, x, mid]
private lemma right_y {P : SBPair} : P.right.y = P.y := rfl

private lemma x_le_mid {P : SBPair} (hP : good P) : P.x ≤ P.mid := by
  have h := x_le_y hP.left
  rw [left_y] at h
  exact h

private lemma mid_le_y {P : SBPair} (hP : good P) : P.mid ≤ P.y := by
  have h := x_le_y hP.right
  rw [right_x] at h
  exact h

private lemma mid_sub_x {P : SBPair} (hP : good P) :
    P.mid - P.x = 1 / ((P.q : ℝ) * (P.denomSum : ℝ)) := by
  rcases hP with ⟨hq, hs, hdet, hpq, hrs⟩
  have hqR : (P.q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hsumR : (P.denomSum : ℝ) ≠ 0 := by
    dsimp [denomSum]
    positivity
  have hdetR : (P.r : ℝ) * (P.q : ℝ) = (P.p : ℝ) * (P.s : ℝ) + 1 := by
    exact_mod_cast hdet
  dsimp [mid, x, denomSum]
  field_simp [hqR, hsumR]
  calc
    ((P.p + P.r : ℕ) : ℝ) * (P.q : ℝ) - ((P.q + P.s : ℕ) : ℝ) * (P.p : ℝ)
        = (P.r : ℝ) * (P.q : ℝ) - (P.s : ℝ) * (P.p : ℝ) := by
      norm_num
      ring
    _ = 1 := by
      rw [hdetR]
      ring

private lemma y_sub_mid {P : SBPair} (hP : good P) :
    P.y - P.mid = 1 / ((P.s : ℝ) * (P.denomSum : ℝ)) := by
  rcases hP with ⟨hq, hs, hdet, hpq, hrs⟩
  have hsR : (P.s : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hs)
  have hsumR : (P.denomSum : ℝ) ≠ 0 := by
    dsimp [denomSum]
    positivity
  have hdetR : (P.r : ℝ) * (P.q : ℝ) = (P.p : ℝ) * (P.s : ℝ) + 1 := by
    exact_mod_cast hdet
  dsimp [mid, y, denomSum]
  field_simp [hsR, hsumR]
  calc
    (P.r : ℝ) * ((P.q + P.s : ℕ) : ℝ) - (P.s : ℝ) * ((P.p + P.r : ℕ) : ℝ)
        = (P.r : ℝ) * (P.q : ℝ) - (P.s : ℝ) * (P.p : ℝ) := by
      norm_num
      ring
    _ = 1 := by
      rw [hdetR]
      ring

private lemma y_sub_x {P : SBPair} (hP : good P) :
    P.y - P.x = 1 / ((P.q : ℝ) * (P.s : ℝ)) := by
  rcases hP with ⟨hq, hs, hdet, hpq, hrs⟩
  have hqR : (P.q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hsR : (P.s : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hs)
  have hdetR : (P.r : ℝ) * (P.q : ℝ) = (P.p : ℝ) * (P.s : ℝ) + 1 := by
    exact_mod_cast hdet
  dsimp [x, y]
  field_simp [hqR, hsR]
  calc
    (P.r : ℝ) * (P.q : ℝ) - (P.s : ℝ) * (P.p : ℝ)
        = 1 := by
      rw [hdetR]
      ring

private lemma length_le_two_div_denomSum {P : SBPair} (hP : good P) :
    P.y - P.x ≤ 2 / (P.denomSum : ℝ) := by
  rcases hP with ⟨hq, hs, hdet, hpq, hrs⟩
  have hPgood : good P := ⟨hq, hs, hdet, hpq, hrs⟩
  have hq_pos : (0 : ℝ) < P.q := by exact_mod_cast hq
  have hs_pos : (0 : ℝ) < P.s := by exact_mod_cast hs
  have hsum_pos : (0 : ℝ) < P.denomSum := by
    dsimp [denomSum]
    positivity
  have hprod_pos : (0 : ℝ) < (P.q : ℝ) * (P.s : ℝ) := mul_pos hq_pos hs_pos
  have hq_le_prod : P.q ≤ P.q * P.s := Nat.le_mul_of_pos_right P.q hs
  have hs_le_prod : P.s ≤ P.q * P.s := by
    rw [Nat.mul_comm]
    exact Nat.le_mul_of_pos_right P.s hq
  have hsum_le : P.denomSum ≤ P.q * P.s * 2 := by
    dsimp [denomSum]
    omega
  rw [y_sub_x hPgood]
  field_simp [ne_of_gt hprod_pos, ne_of_gt hsum_pos]
  exact_mod_cast hsum_le

private lemma denomSum_left {P : SBPair} : P.left.denomSum = P.denomSum + P.q := by
  simp [denomSum, left, Nat.add_comm]

private lemma denomSum_right {P : SBPair} : P.right.denomSum = P.denomSum + P.s := by
  simp [denomSum, right, Nat.add_comm, Nat.add_left_comm]

private lemma denomSum_left_ge_succ {P : SBPair} (hP : good P) :
    P.denomSum + 1 ≤ P.left.denomSum := by
  rcases hP with ⟨hq, hs, hdet, hpq, hrs⟩
  rw [denomSum_left]
  omega

private lemma denomSum_right_ge_succ {P : SBPair} (hP : good P) :
    P.denomSum + 1 ≤ P.right.denomSum := by
  rcases hP with ⟨hq, hs, hdet, hpq, hrs⟩
  rw [denomSum_right]
  omega

private def leaves (N fuel : ℕ) (P : SBPair) : List SBPair :=
  match fuel with
  | 0 => [P]
  | fuel + 1 =>
      if P.denomSum ≤ N then
        leaves N fuel P.left ++ leaves N fuel P.right
      else
        [P]

private lemma mem_leaves_good {N fuel : ℕ} {P Q : SBPair} (hP : good P)
    (hQ : Q ∈ leaves N fuel P) : good Q := by
  induction fuel generalizing P with
  | zero =>
      simp [leaves] at hQ
      simpa [hQ] using hP
  | succ fuel ih =>
      by_cases hsplit : P.denomSum ≤ N
      · simp [leaves, hsplit] at hQ
        rcases hQ with hQ | hQ
        · exact ih hP.left hQ
        · exact ih hP.right hQ
      · simp [leaves, hsplit] at hQ
        simpa [hQ] using hP

private lemma mem_leaves_denomSum_gt {N fuel : ℕ} {P Q : SBPair} (hP : good P)
    (hstart : N < P.denomSum + fuel) (hQ : Q ∈ leaves N fuel P) :
    N < Q.denomSum := by
  induction fuel generalizing P with
  | zero =>
      simp [leaves] at hQ
      simpa [hQ] using hstart
  | succ fuel ih =>
      by_cases hsplit : P.denomSum ≤ N
      · simp [leaves, hsplit] at hQ
        rcases hQ with hQ | hQ
        · have hinc := denomSum_left_ge_succ hP
          have hstart' : N < P.left.denomSum + fuel := by omega
          exact ih hP.left hstart' hQ
        · have hinc := denomSum_right_ge_succ hP
          have hstart' : N < P.right.denomSum + fuel := by omega
          exact ih hP.right hstart' hQ
      · have hgt : N < P.denomSum := by omega
        simp [leaves, hsplit] at hQ
        simpa [hQ] using hgt

private def coverSet (L : List SBPair) : Set ℝ :=
  {z : ℝ | ∃ P, P ∈ L ∧ z ∈ Icc P.x P.y}

private lemma coverSet_append (A B : List SBPair) :
    coverSet (A ++ B) = coverSet A ∪ coverSet B := by
  classical
  ext z
  simp [coverSet]
  constructor
  · rintro ⟨P, hmem, hx, hy⟩
    rcases hmem with hA | hB
    · left
      exact ⟨P, hA, hx, hy⟩
    · right
      exact ⟨P, hB, hx, hy⟩
  · rintro (⟨P, hA, hx, hy⟩ | ⟨P, hB, hx, hy⟩)
    · exact ⟨P, Or.inl hA, hx, hy⟩
    · exact ⟨P, Or.inr hB, hx, hy⟩

private lemma leaves_cover {N fuel : ℕ} {P : SBPair} (hP : good P) :
    Icc P.x P.y = coverSet (leaves N fuel P) := by
  induction fuel generalizing P with
  | zero =>
      ext z
      simp [coverSet, leaves]
  | succ fuel ih =>
      by_cases hsplit : P.denomSum ≤ N
      · have hleft := ih hP.left
        have hright := ih hP.right
        calc
          Icc P.x P.y = Icc P.x P.mid ∪ Icc P.mid P.y := by
            rw [Icc_union_Icc_eq_Icc (x_le_mid hP) (mid_le_y hP)]
          _ = coverSet (leaves N fuel P.left) ∪ coverSet (leaves N fuel P.right) := by
            rw [← hleft, ← hright]
            simp [left_x, left_y, right_x, right_y]
          _ = coverSet (leaves N (fuel + 1) P) := by
            simp [leaves, hsplit, coverSet_append]
      · ext z
        simp [coverSet, leaves, hsplit]

private def refine (fuel : ℕ) (P : SBPair) : List SBPair :=
  match fuel with
  | 0 => [P]
  | fuel + 1 => refine fuel P.left ++ refine fuel P.right

private lemma mem_refine_good {fuel : ℕ} {P Q : SBPair} (hP : good P)
    (hQ : Q ∈ refine fuel P) : good Q := by
  induction fuel generalizing P with
  | zero =>
      simp [refine] at hQ
      simpa [hQ] using hP
  | succ fuel ih =>
      simp [refine] at hQ
      rcases hQ with hQ | hQ
      · exact ih hP.left hQ
      · exact ih hP.right hQ

private lemma mem_refine_denomSum_ge {fuel : ℕ} {P Q : SBPair} (hP : good P)
    (hQ : Q ∈ refine fuel P) :
    P.denomSum + fuel ≤ Q.denomSum := by
  induction fuel generalizing P with
  | zero =>
      simp [refine] at hQ
      simp [hQ]
  | succ fuel ih =>
      simp [refine] at hQ
      rcases hQ with hQ | hQ
      · have hinc := denomSum_left_ge_succ hP
        have hrec := ih hP.left hQ
        omega
      · have hinc := denomSum_right_ge_succ hP
        have hrec := ih hP.right hQ
        omega

private lemma refine_cover {fuel : ℕ} {P : SBPair} (hP : good P) :
    Icc P.x P.y = coverSet (refine fuel P) := by
  induction fuel generalizing P with
  | zero =>
      ext z
      simp [coverSet, refine]
  | succ fuel ih =>
      have hleft := ih hP.left
      have hright := ih hP.right
      calc
        Icc P.x P.y = Icc P.x P.mid ∪ Icc P.mid P.y := by
          rw [Icc_union_Icc_eq_Icc (x_le_mid hP) (mid_le_y hP)]
        _ = coverSet (refine fuel P.left) ∪ coverSet (refine fuel P.right) := by
          rw [← hleft, ← hright]
          simp [left_x, left_y, right_x, right_y]
        _ = coverSet (refine (fuel + 1) P) := by
          simp [refine, coverSet_append]

private lemma line_endpoints {f : ℝ → ℝ}
    (hrat : ∀ r ∈ Icc (0 : ℚ) 1, ∃ a b : ℤ, f r = a + b * r)
    {P : SBPair} (hP : good P) :
    ∃ m c : ℤ, f P.x = (c : ℝ) + (m : ℝ) * P.x ∧
      f P.y = (c : ℝ) + (m : ℝ) * P.y := by
  rcases hP with ⟨hq, hs, hdet, hpq, hrs⟩
  obtain ⟨X, hX⟩ := putnam_2014_b6_grid hrat hq hpq
  obtain ⟨Y, hY⟩ := putnam_2014_b6_grid hrat hs hrs
  let m : ℤ := (P.q : ℤ) * Y - (P.s : ℤ) * X
  let c : ℤ := (P.r : ℤ) * X - (P.p : ℤ) * Y
  refine ⟨m, c, ?_, ?_⟩
  · have hqR : (P.q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
    have hdetR : (P.r : ℝ) * (P.q : ℝ) = (P.p : ℝ) * (P.s : ℝ) + 1 := by
      exact_mod_cast hdet
    dsimp [x, m, c]
    field_simp [hqR] at hX ⊢
    rw [hX]
    norm_num [m, c]
    calc
      (X : ℝ) = (X : ℝ) * ((P.r : ℝ) * (P.q : ℝ) - (P.p : ℝ) * (P.s : ℝ)) := by
        rw [hdetR]
        ring
      _ = (P.q : ℝ) * ((P.r : ℝ) * (X : ℝ) - (P.p : ℝ) * (Y : ℝ)) +
          (P.p : ℝ) * ((P.q : ℝ) * (Y : ℝ) - (P.s : ℝ) * (X : ℝ)) := by
        ring
  · have hsR : (P.s : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hs)
    have hdetR : (P.r : ℝ) * (P.q : ℝ) = (P.p : ℝ) * (P.s : ℝ) + 1 := by
      exact_mod_cast hdet
    dsimp [y, m, c]
    field_simp [hsR] at hY ⊢
    rw [hY]
    norm_num [m, c]
    calc
      (Y : ℝ) = (Y : ℝ) * ((P.r : ℝ) * (P.q : ℝ) - (P.p : ℝ) * (P.s : ℝ)) := by
        rw [hdetR]
        ring
      _ = (P.s : ℝ) * ((P.r : ℝ) * (X : ℝ) - (P.p : ℝ) * (Y : ℝ)) +
          (P.r : ℝ) * ((P.q : ℝ) * (Y : ℝ) - (P.s : ℝ) * (X : ℝ)) := by
        ring

private lemma mediant_on_line {f : ℝ → ℝ} {K : ℝ}
    (hlip : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |f x - f y| ≤ K * |x - y|)
    (hrat : ∀ r ∈ Icc (0 : ℚ) 1, ∃ a b : ℤ, f r = a + b * r)
    {P : SBPair} (hP : good P) (hlarge : 2 * K < (P.denomSum : ℝ))
    {m c : ℤ}
    (hxline : f P.x = (c : ℝ) + (m : ℝ) * P.x)
    (hyline : f P.y = (c : ℝ) + (m : ℝ) * P.y) :
    f P.mid = (c : ℝ) + (m : ℝ) * P.mid := by
  rcases hP with ⟨hq, hs, hdet, hpq, hrs⟩
  have hPgood : good P := ⟨hq, hs, hdet, hpq, hrs⟩
  have hsum_pos_nat : 0 < P.denomSum := by
    dsimp [denomSum]
    omega
  have hsum_pos : (0 : ℝ) < P.denomSum := by exact_mod_cast hsum_pos_nat
  have hsum_ne : (P.denomSum : ℝ) ≠ 0 := ne_of_gt hsum_pos
  have hq_pos : (0 : ℝ) < P.q := by exact_mod_cast hq
  have hs_pos : (0 : ℝ) < P.s := by exact_mod_cast hs
  have hq_ne : (P.q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hs_ne : (P.s : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hmid_num_le : P.p + P.r ≤ P.q + P.s := by omega
  obtain ⟨M, hM0⟩ :=
    putnam_2014_b6_grid (f := f) hrat (p := P.p + P.r) (q := P.q + P.s)
      (by omega) hmid_num_le
  have hM : (P.denomSum : ℝ) * f P.mid = (M : ℝ) := by
    simpa [mid, denomSum] using hM0
  let Lint : ℤ := c * (P.denomSum : ℤ) + m * ((P.p + P.r : ℕ) : ℤ)
  let t : ℤ := M - Lint
  have hLineScaled :
      (P.denomSum : ℝ) * ((c : ℝ) + (m : ℝ) * P.mid) = (Lint : ℝ) := by
    dsimp [Lint, mid, denomSum]
    field_simp [hsum_ne]
    norm_num
    ring
  have ht :
      (P.denomSum : ℝ) *
        (f P.mid - ((c : ℝ) + (m : ℝ) * P.mid)) = (t : ℝ) := by
    dsimp [t]
    rw [mul_sub, hM, hLineScaled]
    norm_num
  have hdelta :
      f P.mid - ((c : ℝ) + (m : ℝ) * P.mid) = (t : ℝ) / (P.denomSum : ℝ) := by
    field_simp [hsum_ne]
    simpa [mul_comm] using ht
  have hx01 : P.x ∈ Icc (0 : ℝ) 1 := ⟨x_nonneg, x_le_one hPgood⟩
  have hy01 : P.y ∈ Icc (0 : ℝ) 1 := ⟨le_trans x_nonneg (x_le_y hPgood), y_le_one hPgood⟩
  have hmid01 : P.mid ∈ Icc (0 : ℝ) 1 :=
    ⟨le_trans x_nonneg (x_le_mid hPgood), (mid_le_y hPgood).trans (y_le_one hPgood)⟩
  have hfm :
      f P.mid = (c : ℝ) + (m : ℝ) * P.mid + (t : ℝ) / (P.denomSum : ℝ) := by
    linarith
  have hdiffL :
      f P.mid - f P.x =
        ((m : ℝ) + (P.q : ℝ) * (t : ℝ)) /
          ((P.q : ℝ) * (P.denomSum : ℝ)) := by
    rw [hfm, hxline]
    calc
      (c : ℝ) + (m : ℝ) * P.mid + (t : ℝ) / (P.denomSum : ℝ) -
          ((c : ℝ) + (m : ℝ) * P.x)
          = (m : ℝ) * (P.mid - P.x) + (t : ℝ) / (P.denomSum : ℝ) := by
            ring
      _ = (m : ℝ) * (1 / ((P.q : ℝ) * (P.denomSum : ℝ))) +
          (t : ℝ) / (P.denomSum : ℝ) := by
            rw [mid_sub_x hPgood]
      _ = ((m : ℝ) + (P.q : ℝ) * (t : ℝ)) /
          ((P.q : ℝ) * (P.denomSum : ℝ)) := by
            field_simp [hq_ne, hsum_ne]
  have hdiffR :
      f P.y - f P.mid =
        ((m : ℝ) - (P.s : ℝ) * (t : ℝ)) /
          ((P.s : ℝ) * (P.denomSum : ℝ)) := by
    rw [hyline, hfm]
    calc
      (c : ℝ) + (m : ℝ) * P.y -
          ((c : ℝ) + (m : ℝ) * P.mid + (t : ℝ) / (P.denomSum : ℝ))
          = (m : ℝ) * (P.y - P.mid) - (t : ℝ) / (P.denomSum : ℝ) := by
            ring
      _ = (m : ℝ) * (1 / ((P.s : ℝ) * (P.denomSum : ℝ))) -
          (t : ℝ) / (P.denomSum : ℝ) := by
            rw [y_sub_mid hPgood]
      _ = ((m : ℝ) - (P.s : ℝ) * (t : ℝ)) /
          ((P.s : ℝ) * (P.denomSum : ℝ)) := by
            field_simp [hs_ne, hsum_ne]
  have hDq_pos : 0 < (P.q : ℝ) * (P.denomSum : ℝ) := mul_pos hq_pos hsum_pos
  have hDs_pos : 0 < (P.s : ℝ) * (P.denomSum : ℝ) := mul_pos hs_pos hsum_pos
  have hleft_lip := hlip P.mid hmid01 P.x hx01
  have hleft_scaled :
      |((m : ℝ) + (P.q : ℝ) * (t : ℝ)) /
          ((P.q : ℝ) * (P.denomSum : ℝ))| ≤
        K * |(1 : ℝ) / ((P.q : ℝ) * (P.denomSum : ℝ))| := by
    simpa [hdiffL, mid_sub_x hPgood] using hleft_lip
  have hleft_bound :
      |(m : ℝ) + (P.q : ℝ) * (t : ℝ)| ≤ K :=
    putnam_2014_b6_abs_div_le_abs_one_div hDq_pos hleft_scaled
  have hright_lip := hlip P.y hy01 P.mid hmid01
  have hright_scaled :
      |((m : ℝ) - (P.s : ℝ) * (t : ℝ)) /
          ((P.s : ℝ) * (P.denomSum : ℝ))| ≤
        K * |(1 : ℝ) / ((P.s : ℝ) * (P.denomSum : ℝ))| := by
    simpa [hdiffR, y_sub_mid hPgood] using hright_lip
  have hright_bound :
      |(m : ℝ) - (P.s : ℝ) * (t : ℝ)| ≤ K :=
    putnam_2014_b6_abs_div_le_abs_one_div hDs_pos hright_scaled
  have ht_abs_mul_le : |(t : ℝ)| * (P.denomSum : ℝ) ≤ 2 * K := by
    calc
      |(t : ℝ)| * (P.denomSum : ℝ)
          = |(t : ℝ) * (P.denomSum : ℝ)| := by
            rw [abs_mul, abs_of_pos hsum_pos]
      _ = |((m : ℝ) + (P.q : ℝ) * (t : ℝ)) -
              ((m : ℝ) - (P.s : ℝ) * (t : ℝ))| := by
            congr 1
            dsimp [denomSum]
            norm_num
            ring
      _ ≤ |(m : ℝ) + (P.q : ℝ) * (t : ℝ)| +
          |(m : ℝ) - (P.s : ℝ) * (t : ℝ)| := abs_sub _ _
      _ ≤ K + K := add_le_add hleft_bound hright_bound
      _ = 2 * K := by ring
  have ht_zero : t = 0 := by
    by_contra htne
    have ht_abs_ge_one : (1 : ℝ) ≤ |(t : ℝ)| := by
      exact_mod_cast Int.one_le_abs htne
    have hsum_le : (P.denomSum : ℝ) ≤ |(t : ℝ)| * (P.denomSum : ℝ) := by
      nlinarith [hsum_pos, ht_abs_ge_one]
    nlinarith
  have hzero :
      f P.mid - ((c : ℝ) + (m : ℝ) * P.mid) = 0 := by
    rw [ht_zero, Int.cast_zero, zero_div] at hdelta
    exact hdelta
  linarith

private lemma refine_endpoints_on_line {f : ℝ → ℝ} {K : ℝ}
    (hlip : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |f x - f y| ≤ K * |x - y|)
    (hrat : ∀ r ∈ Icc (0 : ℚ) 1, ∃ a b : ℤ, f r = a + b * r)
    {P Q : SBPair} (hP : good P) (hlarge : 2 * K < (P.denomSum : ℝ))
    {m c : ℤ}
    (hxline : f P.x = (c : ℝ) + (m : ℝ) * P.x)
    (hyline : f P.y = (c : ℝ) + (m : ℝ) * P.y)
    {fuel : ℕ} (hQ : Q ∈ refine fuel P) :
    f Q.x = (c : ℝ) + (m : ℝ) * Q.x ∧
      f Q.y = (c : ℝ) + (m : ℝ) * Q.y := by
  induction fuel generalizing P with
  | zero =>
      simp [refine] at hQ
      subst hQ
      exact ⟨hxline, hyline⟩
  | succ fuel ih =>
      simp [refine] at hQ
      have hmid := mediant_on_line hlip hrat hP hlarge hxline hyline
      rcases hQ with hQ | hQ
      · have hmono : P.denomSum ≤ P.left.denomSum := by
          have hinc := denomSum_left_ge_succ hP
          omega
        have hlarge_left : 2 * K < (P.left.denomSum : ℝ) :=
          hlarge.trans_le (by exact_mod_cast hmono)
        exact ih hP.left hlarge_left
          (by simpa [left_x] using hxline)
          (by simpa [left_y] using hmid) hQ
      · have hmono : P.denomSum ≤ P.right.denomSum := by
          have hinc := denomSum_right_ge_succ hP
          omega
        have hlarge_right : 2 * K < (P.right.denomSum : ℝ) :=
          hlarge.trans_le (by exact_mod_cast hmono)
        exact ih hP.right hlarge_right
          (by simpa [right_x] using hmid)
          (by simpa [right_y] using hyline) hQ

private lemma affine_on_pair {f : ℝ → ℝ} {K : ℝ} (hK : 0 < K)
    (hlip : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |f x - f y| ≤ K * |x - y|)
    (hrat : ∀ r ∈ Icc (0 : ℚ) 1, ∃ a b : ℤ, f r = a + b * r)
    {P : SBPair} (hP : good P) (hlarge : 2 * K < (P.denomSum : ℝ)) :
    ∃ m c : ℝ, ∀ x ∈ Icc P.x P.y, f x = c + m * x := by
  obtain ⟨m, c, hxline, hyline⟩ := line_endpoints hrat hP
  let L : ℝ → ℝ := fun x => (c : ℝ) + (m : ℝ) * x
  let E : Set ℝ := {z | ∃ fuel Q, Q ∈ refine fuel P ∧ (z = Q.x ∨ z = Q.y)}
  have hLipOn : LipschitzOnWith (Real.toNNReal K) f (Icc (0 : ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := hlip x hx y hy
    simpa [Real.dist_eq, Real.toNNReal_of_nonneg hK.le] using h
  have hfCont01 : ContinuousOn f (Icc (0 : ℝ) 1) := hLipOn.continuousOn
  have hPair_subset_01 : Icc P.x P.y ⊆ Icc (0 : ℝ) 1 := by
    intro z hz
    exact ⟨le_trans x_nonneg hz.1, hz.2.trans (y_le_one hP)⟩
  have hfCont : ContinuousOn f (Icc P.x P.y) := hfCont01.mono hPair_subset_01
  have hLCont : ContinuousOn L (Icc P.x P.y) := by
    exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hE_subset : E ⊆ Icc P.x P.y := by
    intro z hz
    rcases hz with ⟨fuel, Q, hQ, rfl | rfl⟩
    · have hQg := mem_refine_good hP hQ
      have hzcover : Q.x ∈ coverSet (refine fuel P) :=
        ⟨Q, hQ, by exact ⟨le_rfl, x_le_y hQg⟩⟩
      simpa [← refine_cover hP] using hzcover
    · have hQg := mem_refine_good hP hQ
      have hzcover : Q.y ∈ coverSet (refine fuel P) :=
        ⟨Q, hQ, by exact ⟨x_le_y hQg, le_rfl⟩⟩
      simpa [← refine_cover hP] using hzcover
  have hEqE : Set.EqOn f L E := by
    intro z hz
    rcases hz with ⟨fuel, Q, hQ, rfl | rfl⟩
    · exact (refine_endpoints_on_line hlip hrat hP hlarge hxline hyline hQ).1
    · exact (refine_endpoints_on_line hlip hrat hP hlarge hxline hyline hQ).2
  have hdense : Icc P.x P.y ⊆ closure E := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hδ : 0 < ε := hε
    obtain ⟨fuel, hfuel⟩ := exists_nat_gt (2 / ε : ℝ)
    have hfuel_pos_nat : 0 < fuel := by
      by_contra h0
      have : fuel = 0 := by omega
      rw [this, Nat.cast_zero] at hfuel
      have htwo_pos : (0 : ℝ) < 2 / ε := by positivity
      linarith
    have hcover := (refine_cover (fuel := fuel) hP).symm
    have hxcover : x ∈ coverSet (refine fuel P) := by
      simpa [hcover] using hx
    rcases hxcover with ⟨Q, hQ, hxQ⟩
    have hQg := mem_refine_good hP hQ
    refine ⟨Q.x, ?_, ?_⟩
    · exact ⟨fuel, Q, hQ, Or.inl rfl⟩
    · have hdist_eq : dist x Q.x = x - Q.x := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxQ.1)]
      rw [hdist_eq]
      have hx_len : x - Q.x ≤ Q.y - Q.x := by linarith [hxQ.2]
      have hlen_two : Q.y - Q.x ≤ 2 / (Q.denomSum : ℝ) :=
        length_le_two_div_denomSum hQg
      have hfuel_le_sum_nat : fuel ≤ Q.denomSum := by
        have hgrowth := mem_refine_denomSum_ge hP hQ
        omega
      have hfuel_pos : (0 : ℝ) < fuel := by exact_mod_cast hfuel_pos_nat
      have hsum_pos : (0 : ℝ) < Q.denomSum := by
        have hqg := hQg
        rcases hqg with ⟨hqQ, hsQ, hdetQ, hpqQ, hrsQ⟩
        dsimp [denomSum]
        positivity
      have htwo_sum_le : 2 / (Q.denomSum : ℝ) ≤ 2 / (fuel : ℝ) := by
        gcongr
      have htwo_fuel_lt : 2 / (fuel : ℝ) < ε := by
        have hfuel_gt : (2 / ε : ℝ) < fuel := hfuel
        have hpos : (0 : ℝ) < ε := hε
        have hfuelRpos : (0 : ℝ) < (fuel : ℝ) := hfuel_pos
        rw [div_lt_iff₀ hfuelRpos]
        rw [div_lt_iff₀ hpos] at hfuel_gt
        nlinarith
      exact lt_of_le_of_lt (hx_len.trans (hlen_two.trans htwo_sum_le)) htwo_fuel_lt
  have hEqPair := hEqE.of_subset_closure hfCont hLCont hE_subset hdense
  refine ⟨(m : ℝ), (c : ℝ), ?_⟩
  intro x hx
  exact hEqPair hx

private def intervalOfPair (P : SBPair) : Interval ℝ :=
  (⟨⟨min P.x P.y, max P.x P.y⟩,
    (min_le_max : min P.x P.y ≤ max P.x P.y)⟩ : NonemptyInterval ℝ)

private lemma coe_intervalOfPair {P : SBPair} (hP : good P) :
    (Interval.coeHom (intervalOfPair P) : Set ℝ) = Icc P.x P.y := by
  ext z
  change z ∈ (Icc (min P.x P.y) (max P.x P.y) : Set ℝ) ↔ z ∈ Icc P.x P.y
  simp [min_eq_left (x_le_y hP), max_eq_right (x_le_y hP)]

open Classical in
private lemma coverSet_to_interval_union (L : List SBPair)
    (hgood : ∀ P, P ∈ L → good P) :
    coverSet L = ⋃ Ii ∈ L.toFinset.image intervalOfPair, Interval.coeHom Ii := by
  classical
  ext z
  constructor
  · rintro ⟨P, hPL, hz⟩
    refine mem_iUnion.2 ⟨intervalOfPair P, ?_⟩
    refine mem_iUnion.2 ⟨?_, ?_⟩
    · exact Finset.mem_image.2 ⟨P, by simpa using hPL, rfl⟩
    · simpa [coe_intervalOfPair (hgood P hPL)] using hz
  · intro hz
    rcases mem_iUnion.1 hz with ⟨Ii, hz⟩
    rcases mem_iUnion.1 hz with ⟨hIi, hzIi⟩
    rcases Finset.mem_image.1 hIi with ⟨P, hPL, rfl⟩
    have hPL' : P ∈ L := by simpa using hPL
    exact ⟨P, hPL', by simpa [coe_intervalOfPair (hgood P hPL')] using hzIi⟩

end SBPair

/--
Let $f: [0,1] \to \mathbb{R}$ be a function for which there exists a constant $K>0$ such that $\left| f(x) - f(y) \right| \leq K \left| x - y \right|$ for all $x,y \in [0,1]$. Suppose also that for each rational number $r \in [0,1]$, there exist integers $a$ and $b$ such that $f(r) = a + br$. Prove that there exist finitely many intervals $I_1, \dots, I_n$ such that $f$ is a linear function on each $I_i$ and $[0,1] = \bigcup_{i=1}^n I_i$.
-/
theorem putnam_2014_b6
(f : ℝ → ℝ)
(hlip : ∃ K > 0, ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |f x - f y| ≤ K * |x - y|)
(hrat : ∀ r ∈ Icc (0 : ℚ) 1, ∃ a b : ℤ, f r = a + b * r)
: (∃ I : Finset (Interval ℝ), (∀ Ii ∈ I, ∃ m c : ℝ, ∀ x ∈ coeHom Ii, f x = c + m * x) ∧ Icc 0 1 = ⋃ Ii ∈ I, coeHom Ii) := by
  classical
  obtain ⟨K, hK, hLip⟩ := hlip
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * K)
  let pairs := SBPair.leaves N N SBPair.base
  let I : Finset (Interval ℝ) := pairs.toFinset.image SBPair.intervalOfPair
  refine ⟨I, ?_, ?_⟩
  · intro Ii hIi
    rcases Finset.mem_image.1 hIi with ⟨P, hPmemFin, rfl⟩
    have hPmem : P ∈ pairs := by simpa using hPmemFin
    have hPgood : SBPair.good P := SBPair.mem_leaves_good SBPair.good_base hPmem
    have hstart : N < SBPair.base.denomSum + N := by
      dsimp [SBPair.base, SBPair.denomSum]
      omega
    have hNltP : N < P.denomSum :=
      SBPair.mem_leaves_denomSum_gt SBPair.good_base hstart hPmem
    have hlarge : 2 * K < (P.denomSum : ℝ) :=
      hN.trans_le (by exact_mod_cast hNltP.le)
    obtain ⟨m, c, hmc⟩ := SBPair.affine_on_pair hK hLip hrat hPgood hlarge
    refine ⟨m, c, ?_⟩
    intro x hx
    exact hmc x (by simpa [SBPair.coe_intervalOfPair hPgood] using hx)
  · have hgoodPairs : ∀ P, P ∈ pairs → SBPair.good P := by
      intro P hP
      exact SBPair.mem_leaves_good SBPair.good_base hP
    have hcover := SBPair.leaves_cover (N := N) (fuel := N) (P := SBPair.base) SBPair.good_base
    have hunion := SBPair.coverSet_to_interval_union pairs hgoodPairs
    calc
      Icc (0 : ℝ) 1 = Icc SBPair.base.x SBPair.base.y := by
        simp [SBPair.base, SBPair.x, SBPair.y]
      _ = SBPair.coverSet pairs := by simpa [pairs] using hcover
      _ = ⋃ Ii ∈ I, Interval.coeHom Ii := by simpa [I] using hunion
