import Mathlib

private lemma putnam1980A4_abs_linear_lt (a b c : ℤ)
    (ha : |(a : ℝ)| < 1000000)
    (hb : |(b : ℝ)| < 1000000)
    (hc : |(c : ℝ)| < 1000000) :
    |(a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3| < 5000000 := by
  have hsqrt2 : Real.sqrt 2 < (2 : ℝ) := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have hsqrt3 : Real.sqrt 3 < (2 : ℝ) := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have hbterm : |(b : ℝ) * Real.sqrt 2| < 2000000 := by
    have hprod : |(b : ℝ)| * Real.sqrt 2 < (1000000 : ℝ) * 2 := by
      exact mul_lt_mul' hb.le hsqrt2 (Real.sqrt_nonneg _) (by norm_num)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (2 : ℝ))]
    norm_num at hprod ⊢
    exact hprod
  have hcterm : |(c : ℝ) * Real.sqrt 3| < 2000000 := by
    have hprod : |(c : ℝ)| * Real.sqrt 3 < (1000000 : ℝ) * 2 := by
      exact mul_lt_mul' hc.le hsqrt3 (Real.sqrt_nonneg _) (by norm_num)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (3 : ℝ))]
    norm_num at hprod ⊢
    exact hprod
  have htri : |(a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3| ≤
      |(a : ℝ)| + |(b : ℝ) * Real.sqrt 2| + |(c : ℝ) * Real.sqrt 3| := by
    calc
      |(a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3| ≤
          |(a : ℝ) + (b : ℝ) * Real.sqrt 2| + |(c : ℝ) * Real.sqrt 3| :=
        abs_add_le _ _
      _ ≤ |(a : ℝ)| + |(b : ℝ) * Real.sqrt 2| + |(c : ℝ) * Real.sqrt 3| := by
        nlinarith [abs_add_le (a : ℝ) ((b : ℝ) * Real.sqrt 2)]
  nlinarith

private lemma putnam1980A4_nonsquare_two : Zsqrtd.Nonsquare 2 := by
  constructor
  intro n hn
  exact Nat.prime_two.not_isSquare ⟨n, by simpa [sq] using hn⟩

private lemma putnam1980A4_nonsquare_three : Zsqrtd.Nonsquare 3 := by
  constructor
  intro n hn
  exact Nat.prime_three.not_isSquare ⟨n, by simpa [sq] using hn⟩

private lemma putnam1980A4_nonsquare_six : Zsqrtd.Nonsquare 6 := by
  constructor
  intro n hn
  have hns : ¬ IsSquare (6 : ℕ) := by norm_num
  exact hns ⟨n, by simpa [sq] using hn⟩

private lemma putnam1980A4_norm_ne_zero (a b c : ℤ)
    (hnz : ¬(a = 0 ∧ b = 0 ∧ c = 0)) :
    ((a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2) ^ 2 - 8 * a ^ 2 * b ^ 2 : ℤ) ≠ 0 := by
  intro hN
  let A : ℤ := a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2
  have hsq : A * A = (2 : ℤ) * (2 * a * b) * (2 * a * b) := by
    change A ^ 2 - 8 * a ^ 2 * b ^ 2 = 0 at hN
    nlinarith [hN]
  have hzero : A = 0 ∧ 2 * a * b = 0 := by
    haveI : Zsqrtd.Nonsquare 2 := putnam1980A4_nonsquare_two
    exact Zsqrtd.divides_sq_eq_zero_z hsq
  have hA : A = 0 := hzero.1
  have hab0 : a * b = 0 := by nlinarith [hzero.2]
  rcases mul_eq_zero.mp hab0 with ha0 | hb0
  · have hbc : (2 * b) * (2 * b) = (6 : ℤ) * c * c := by
      change a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2 = 0 at hA
      nlinarith [hA, ha0]
    have hz : 2 * b = 0 ∧ c = 0 := by
      haveI : Zsqrtd.Nonsquare 6 := putnam1980A4_nonsquare_six
      exact Zsqrtd.divides_sq_eq_zero_z hbc
    have hb : b = 0 := by nlinarith [hz.1]
    exact hnz ⟨ha0, hb, hz.2⟩
  · have hac : a * a = (3 : ℤ) * c * c := by
      change a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2 = 0 at hA
      nlinarith [hA, hb0]
    have hz : a = 0 ∧ c = 0 := by
      haveI : Zsqrtd.Nonsquare 3 := putnam1980A4_nonsquare_three
      exact Zsqrtd.divides_sq_eq_zero_z hac
    exact hnz ⟨hz.1, hb0, hz.2⟩

private lemma putnam1980A4_norm_identity (a b c : ℤ) :
    (((a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3) *
      ((a : ℝ) + (b : ℝ) * Real.sqrt 2 - (c : ℝ) * Real.sqrt 3) *
      ((a : ℝ) - (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3) *
      ((a : ℝ) - (b : ℝ) * Real.sqrt 2 - (c : ℝ) * Real.sqrt 3)) =
      (((a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2) ^ 2 - 8 * a ^ 2 * b ^ 2 : ℤ) : ℝ) := by
  have hreal :
      (((a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3) *
        ((a : ℝ) + (b : ℝ) * Real.sqrt 2 - (c : ℝ) * Real.sqrt 3) *
        ((a : ℝ) - (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3) *
        ((a : ℝ) - (b : ℝ) * Real.sqrt 2 - (c : ℝ) * Real.sqrt 3)) =
        (((a : ℝ) ^ 2 + 2 * (b : ℝ) ^ 2 - 3 * (c : ℝ) ^ 2) ^ 2 -
          8 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2) := by
    have hs2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
    have hs2four : Real.sqrt 2 ^ 4 = (4 : ℝ) := by
      calc
        Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = 4 := by rw [hs2]; norm_num
    have hs3four : Real.sqrt 3 ^ 4 = (9 : ℝ) := by
      calc
        Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
        _ = 9 := by rw [hs3]; norm_num
    ring_nf
    rw [hs2, hs3, hs2four, hs3four]
    ring
  have hcast :
      (((a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2) ^ 2 - 8 * a ^ 2 * b ^ 2 : ℤ) : ℝ) =
        (((a : ℝ) ^ 2 + 2 * (b : ℝ) ^ 2 - 3 * (c : ℝ) ^ 2) ^ 2 -
          8 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2) := by
    norm_num
  rw [hreal, ← hcast]

private lemma putnam1980A4_lower_bound (a b c : ℤ)
    (hnz : ¬(a = 0 ∧ b = 0 ∧ c = 0))
    (ha : |(a : ℝ)| < 1000000)
    (hb : |(b : ℝ)| < 1000000)
    (hc : |(c : ℝ)| < 1000000) :
    |(a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3| >
      (10 : ℝ) ^ (-(21 : ℝ)) := by
  let x : ℝ := (a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3
  let y : ℝ := (a : ℝ) + (b : ℝ) * Real.sqrt 2 - (c : ℝ) * Real.sqrt 3
  let z : ℝ := (a : ℝ) - (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3
  let w : ℝ := (a : ℝ) - (b : ℝ) * Real.sqrt 2 - (c : ℝ) * Real.sqrt 3
  let N : ℤ := (a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2) ^ 2 - 8 * a ^ 2 * b ^ 2
  have hNne : N ≠ 0 := putnam1980A4_norm_ne_zero a b c hnz
  have hNabs : (1 : ℝ) ≤ |(N : ℝ)| := by
    exact_mod_cast (Int.one_le_abs hNne)
  have hnorm : x * y * z * w = (N : ℝ) := by
    simpa [x, y, z, w, N] using putnam1980A4_norm_identity a b c
  have hprod_abs : (1 : ℝ) ≤ |x| * |y| * |z| * |w| := by
    calc
      (1 : ℝ) ≤ |(N : ℝ)| := hNabs
      _ = |x * y * z * w| := by rw [hnorm]
      _ = |x| * |y| * |z| * |w| := by rw [abs_mul, abs_mul, abs_mul]
  have hy : |y| < 5000000 := by
    have hcneg : |((-c : ℤ) : ℝ)| < 1000000 := by simpa using hc
    simpa [y, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using
      putnam1980A4_abs_linear_lt a b (-c) ha hb hcneg
  have hz : |z| < 5000000 := by
    have hbneg : |((-b : ℤ) : ℝ)| < 1000000 := by simpa using hb
    simpa [z, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using
      putnam1980A4_abs_linear_lt a (-b) c ha hbneg hc
  have hw : |w| < 5000000 := by
    have hbneg : |((-b : ℤ) : ℝ)| < 1000000 := by simpa using hb
    have hcneg : |((-c : ℤ) : ℝ)| < 1000000 := by simpa using hc
    simpa [w, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using
      putnam1980A4_abs_linear_lt a (-b) (-c) ha hbneg hcneg
  by_contra hnot
  have hxle : |x| ≤ (10 : ℝ) ^ (-(21 : ℝ)) := le_of_not_gt hnot
  have hpowpos : 0 < (10 : ℝ) ^ (-(21 : ℝ)) := by positivity
  have hxy : |x| * |y| < ((10 : ℝ) ^ (-(21 : ℝ))) * 5000000 := by
    exact mul_lt_mul' hxle hy (abs_nonneg _) hpowpos
  have hxyz :
      (|x| * |y|) * |z| < (((10 : ℝ) ^ (-(21 : ℝ))) * 5000000) * 5000000 := by
    exact mul_lt_mul' hxy.le hz (abs_nonneg _) (by positivity)
  have hxyzw :
      ((|x| * |y|) * |z|) * |w| <
        ((((10 : ℝ) ^ (-(21 : ℝ))) * 5000000) * 5000000) * 5000000 := by
    exact mul_lt_mul' hxyz.le hw (abs_nonneg _) (by positivity)
  have hupper : |x| * |y| * |z| * |w| < 1 := by
    calc
      |x| * |y| * |z| * |w| = ((|x| * |y|) * |z|) * |w| := by ring
      _ < ((((10 : ℝ) ^ (-(21 : ℝ))) * 5000000) * 5000000) * 5000000 := hxyzw
      _ < 1 := by norm_num
  nlinarith

private lemma putnam1980A4_witness_small :
    |((-153704 : ℤ) : ℝ) + ((56075 : ℤ) : ℝ) * Real.sqrt 2 +
        ((42956 : ℤ) : ℝ) * Real.sqrt 3| < (10 : ℝ) ^ (-(11 : ℝ)) := by
  have h2lo : (141421356237309504 / 100000000000000000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2hi : Real.sqrt 2 < (141421356237309505 / 100000000000000000 : ℝ) := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have h3lo : (173205080756887729 / 100000000000000000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h3hi : Real.sqrt 3 < (173205080756887730 / 100000000000000000 : ℝ) := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  rw [abs_lt]
  constructor <;> norm_num
  · nlinarith
  · nlinarith

/--
\begin{enumerate}
\item[(a)] Prove that there exist integers $a,b,c$, not all zero and each of absolute value less than one million, such that $|a+b\sqrt{2}+c\sqrt{3}|<10^{-11}$.
\item[(b)] Let $a,b,c$ be integers, not all zero and each of absolute value less than one million. Prove that $|a+b\sqrt{2}+c\sqrt{3}|>10^{-21}$.
\end{enumerate}
-/
theorem putnam_1980_a4
    (abcvals : ℤ → ℤ → ℤ → Prop)
    (habcvals : ∀ a b c : ℤ, abcvals a b c ↔ ¬(a = 0 ∧ b = 0 ∧ c = 0) ∧ |a| < 1000000 ∧ |b| < 1000000 ∧ |c| < 1000000) :
    (∃ a b c : ℤ,
      abcvals a b c ∧
      |a + b * Real.sqrt 2 + c * Real.sqrt 3| < 10 ^ (-(11 : ℝ))) ∧
      (∀ a b c : ℤ, abcvals a b c → |a + b * Real.sqrt 2 + c * Real.sqrt 3| > 10 ^ (-(21 : ℝ))) :=
by
  constructor
  · refine ⟨-153704, 56075, 42956, ?_, ?_⟩
    · exact (habcvals (-153704) 56075 42956).mpr (by norm_num)
    · simpa using putnam1980A4_witness_small
  · intro a b c habc
    rcases (habcvals a b c).mp habc with ⟨hnz, ha, hb, hc⟩
    have haR : |(a : ℝ)| < 1000000 := by exact_mod_cast ha
    have hbR : |(b : ℝ)| < 1000000 := by exact_mod_cast hb
    have hcR : |(c : ℝ)| < 1000000 := by exact_mod_cast hc
    simpa using putnam1980A4_lower_bound a b c hnz haR hbR hcR
