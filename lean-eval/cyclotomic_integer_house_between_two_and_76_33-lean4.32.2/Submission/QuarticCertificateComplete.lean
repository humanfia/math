import Submission.QuarticCertificateFive

namespace Submission.QuarticCases

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

lemma conclusion_of_candidateGood
    {A B C D R : ℤ}
    {candidates : List (ℤ × ℤ × ℤ × ℤ × ℤ)}
    (hall : candidates.all candidateGood = true)
    (hmem : (A, B, C, D, R) ∈ candidates)
    (hgal : galoisCondition A B C D R = true) :
    (exceptional A B C D ∨
        sameWeakSign (bern 66 76 33 A B C D) ∨
        sameWeakSign (bern (-76) (-33) 33 A B C D)) ∧
      (exceptional A B C D ∨
        sameWeakSign (bern 66 76 33 (-A) B (-C) D) ∨
        sameWeakSign (bern (-76) (-33) 33 (-A) B (-C) D)) := by
  have hgood := List.all_eq_true.mp hall _ hmem
  simp only [candidateGood, decide_eq_true_eq] at hgood
  exact hgood (galoisConditionSmall_of_galoisCondition hgal)

lemma coefficient_cases_of_integer_data
    (A B C D R : ℤ)
    (hAlo : -5 ≤ A) (hAhi : A ≤ 5)
    (hp2lo : 6 ≤ p2 A B) (hp2hi : p2 A B ≤ 21)
    (hp3lo : -48 ≤ p3 A B C) (hp3hi : p3 A B C ≤ 48)
    (hp4lo : 18 ≤ p4 A B C D) (hp4hi : p4 A B C D ≤ 112)
    (hClo : -48 ≤ C) (hChi : C ≤ 48) (hDlo : -28 ≤ D) (hDhi : D ≤ 28)
    (hp6lo : 0 ≤ p6 A B C D) (hp6hi : p6 A B C D ≤ 596)
    (hp8lo : 0 ≤ p8 A B C D) (hp8hi : p8 A B C D ≤ 3165)
    (hRlo : -10 ≤ R) (hRhi : R ≤ 10)
    (hres : resolvent A B C D R = 0)
    (hgal : galoisCondition A B C D R = true) :
    (exceptional A B C D ∨
        sameWeakSign (bern 66 76 33 A B C D) ∨
        sameWeakSign (bern (-76) (-33) 33 A B C D)) ∧
      (exceptional A B C D ∨
        sameWeakSign (bern 66 76 33 (-A) B (-C) D) ∨
        sameWeakSign (bern (-76) (-33) 33 (-A) B (-C) D)) := by
  have hAsq : A ^ 2 ≤ 25 := by nlinarith
  have hB2lo : -21 ≤ 2 * B := by
    dsimp [p2] at hp2hi
    nlinarith [sq_nonneg A]
  have hB2hi : 2 * B ≤ 19 := by
    dsimp [p2] at hp2lo
    nlinarith
  have hBlo : -11 ≤ B := by omega
  have hBhi : B ≤ 9 := by omega
  have hmem := mem_arithmeticCandidatesFor A B C D R hBlo hBhi hp2lo hp2hi
    hp3lo hp3hi hClo hChi hp4lo hp4hi hDlo hDhi hp6lo hp6hi hp8lo hp8hi
    hRlo hRhi hres
  interval_cases A
  · exact conclusion_of_candidateGood arithmeticCandidates_m5_good hmem hgal
  · exact conclusion_of_candidateGood arithmeticCandidates_m4_good hmem hgal
  · exact conclusion_of_candidateGood arithmeticCandidates_m3_good hmem hgal
  · exact conclusion_of_candidateGood arithmeticCandidates_m2_good hmem hgal
  · exact conclusion_of_candidateGood arithmeticCandidates_m1_good hmem hgal
  · exact conclusion_of_candidateGood arithmeticCandidates_0_good hmem hgal
  · exact conclusion_of_candidateGood arithmeticCandidates_1_good hmem hgal
  · exact conclusion_of_candidateGood arithmeticCandidates_2_good hmem hgal
  · exact conclusion_of_candidateGood arithmeticCandidates_3_good hmem hgal
  · exact conclusion_of_candidateGood arithmeticCandidates_4_good hmem hgal
  · exact conclusion_of_candidateGood arithmeticCandidates_5_good hmem hgal

lemma bernstein_sum_ne_zero (q : Fin 5 → ℤ) (t u : ℝ)
    (ht : 0 < t) (hu : 0 < u)
    (hsign : sameWeakSign q) :
    (q 0 : ℝ) * u ^ 4 + 4 * (q 1 : ℝ) * t * u ^ 3 +
      6 * (q 2 : ℝ) * t ^ 2 * u ^ 2 + 4 * (q 3 : ℝ) * t ^ 3 * u +
      (q 4 : ℝ) * t ^ 4 ≠ 0 := by
  intro hzero
  rcases hsign with ⟨hnonneg, hpos⟩ | ⟨hnonpos, hneg⟩
  · have h0 : 0 ≤ (q 0 : ℝ) := by exact_mod_cast hnonneg 0
    have h1 : 0 ≤ (q 1 : ℝ) := by exact_mod_cast hnonneg 1
    have h2 : 0 ≤ (q 2 : ℝ) := by exact_mod_cast hnonneg 2
    have h3 : 0 ≤ (q 3 : ℝ) := by exact_mod_cast hnonneg 3
    have h4 : 0 ≤ (q 4 : ℝ) := by exact_mod_cast hnonneg 4
    have hr0 : 0 ≤ (q 0 : ℝ) * u ^ 4 := by positivity
    have hr1 : 0 ≤ 4 * (q 1 : ℝ) * t * u ^ 3 := by positivity
    have hr2 : 0 ≤ 6 * (q 2 : ℝ) * t ^ 2 * u ^ 2 := by positivity
    have hr3 : 0 ≤ 4 * (q 3 : ℝ) * t ^ 3 * u := by positivity
    have hr4 : 0 ≤ (q 4 : ℝ) * t ^ 4 := by positivity
    obtain ⟨i, hi⟩ := hpos
    fin_cases i
    · have hi' : 0 < (q 0 : ℝ) := by exact_mod_cast hi
      have hs : 0 < (q 0 : ℝ) * u ^ 4 := mul_pos hi' (pow_pos hu 4)
      nlinarith
    · have hi' : 0 < (q 1 : ℝ) := by exact_mod_cast hi
      have hs : 0 < 4 * (q 1 : ℝ) * t * u ^ 3 := by positivity
      nlinarith
    · have hi' : 0 < (q 2 : ℝ) := by exact_mod_cast hi
      have hs : 0 < 6 * (q 2 : ℝ) * t ^ 2 * u ^ 2 := by positivity
      nlinarith
    · have hi' : 0 < (q 3 : ℝ) := by exact_mod_cast hi
      have hs : 0 < 4 * (q 3 : ℝ) * t ^ 3 * u := by positivity
      nlinarith
    · have hi' : 0 < (q 4 : ℝ) := by exact_mod_cast hi
      have hs : 0 < (q 4 : ℝ) * t ^ 4 := mul_pos hi' (pow_pos ht 4)
      nlinarith
  · have h0 : (q 0 : ℝ) ≤ 0 := by exact_mod_cast hnonpos 0
    have h1 : (q 1 : ℝ) ≤ 0 := by exact_mod_cast hnonpos 1
    have h2 : (q 2 : ℝ) ≤ 0 := by exact_mod_cast hnonpos 2
    have h3 : (q 3 : ℝ) ≤ 0 := by exact_mod_cast hnonpos 3
    have h4 : (q 4 : ℝ) ≤ 0 := by exact_mod_cast hnonpos 4
    have hr0 : (q 0 : ℝ) * u ^ 4 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h0 (pow_nonneg hu.le 4)
    have hr1 : 4 * (q 1 : ℝ) * t * u ^ 3 ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h1) ht.le) (pow_nonneg hu.le 3)
    have hr2 : 6 * (q 2 : ℝ) * t ^ 2 * u ^ 2 ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h2) (sq_nonneg t)) (sq_nonneg u)
    have hr3 : 4 * (q 3 : ℝ) * t ^ 3 * u ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h3) (pow_nonneg ht.le 3)) hu.le
    have hr4 : (q 4 : ℝ) * t ^ 4 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h4 (pow_nonneg ht.le 4)
    obtain ⟨i, hi⟩ := hneg
    fin_cases i
    · have hi' : (q 0 : ℝ) < 0 := by exact_mod_cast hi
      have hs : (q 0 : ℝ) * u ^ 4 < 0 := mul_neg_of_neg_of_pos hi' (pow_pos hu 4)
      nlinarith
    · have hi' : (q 1 : ℝ) < 0 := by exact_mod_cast hi
      have hs : 4 * (q 1 : ℝ) * t * u ^ 3 < 0 := by
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hi') ht) (pow_pos hu 3)
      nlinarith
    · have hi' : (q 2 : ℝ) < 0 := by exact_mod_cast hi
      have hs : 6 * (q 2 : ℝ) * t ^ 2 * u ^ 2 < 0 := by
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hi')
            (sq_pos_of_pos ht)) (sq_pos_of_pos hu)
      nlinarith
    · have hi' : (q 3 : ℝ) < 0 := by exact_mod_cast hi
      have hs : 4 * (q 3 : ℝ) * t ^ 3 * u < 0 := by
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hi') (pow_pos ht 3)) hu
      nlinarith
    · have hi' : (q 4 : ℝ) < 0 := by exact_mod_cast hi
      have hs : (q 4 : ℝ) * t ^ 4 < 0 := mul_neg_of_neg_of_pos hi' (pow_pos ht 4)
      nlinarith

lemma positive_bernstein_ne_zero (A B C D : ℤ) (x : ℝ)
    (hxlo : 2 < x) (hxhi : x < (76 : ℝ) / 33)
    (hsign : sameWeakSign (bern 66 76 33 A B C D)) :
    x ^ 4 - (A : ℝ) * x ^ 3 + (B : ℝ) * x ^ 2 - (C : ℝ) * x + D ≠ 0 := by
  intro hp
  let t : ℝ := x - 2
  let u : ℝ := (76 : ℝ) / 33 - x
  have ht : 0 < t := by dsimp [t]; linarith
  have hu : 0 < u := by dsimp [u]; linarith
  have hsum := bernstein_sum_ne_zero (bern 66 76 33 A B C D) t u ht hu hsign
  apply hsum
  have hid :
      (12 : ℝ) * 10 ^ 4 *
          (x ^ 4 - (A : ℝ) * x ^ 3 + (B : ℝ) * x ^ 2 - (C : ℝ) * x + D) =
        (bern 66 76 33 A B C D 0 : ℝ) * u ^ 4 +
          4 * (bern 66 76 33 A B C D 1 : ℝ) * t * u ^ 3 +
          6 * (bern 66 76 33 A B C D 2 : ℝ) * t ^ 2 * u ^ 2 +
          4 * (bern 66 76 33 A B C D 3 : ℝ) * t ^ 3 * u +
          (bern 66 76 33 A B C D 4 : ℝ) * t ^ 4 := by
    dsimp [t, u, bern]
    push_cast
    ring
  rw [hp, mul_zero] at hid
  exact hid.symm

lemma negative_bernstein_ne_zero (A B C D : ℤ) (x : ℝ)
    (hxlo : -(76 : ℝ) / 33 < x) (hxhi : x < -1)
    (hsign : sameWeakSign (bern (-76) (-33) 33 A B C D)) :
    x ^ 4 - (A : ℝ) * x ^ 3 + (B : ℝ) * x ^ 2 - (C : ℝ) * x + D ≠ 0 := by
  intro hp
  let t : ℝ := x + (76 : ℝ) / 33
  let u : ℝ := -1 - x
  have ht : 0 < t := by dsimp [t]; linarith
  have hu : 0 < u := by dsimp [u]; linarith
  have hsum := bernstein_sum_ne_zero (bern (-76) (-33) 33 A B C D) t u ht hu hsign
  apply hsum
  have hid :
      (12 : ℝ) * 43 ^ 4 *
          (x ^ 4 - (A : ℝ) * x ^ 3 + (B : ℝ) * x ^ 2 - (C : ℝ) * x + D) =
        (bern (-76) (-33) 33 A B C D 0 : ℝ) * u ^ 4 +
          4 * (bern (-76) (-33) 33 A B C D 1 : ℝ) * t * u ^ 3 +
          6 * (bern (-76) (-33) 33 A B C D 2 : ℝ) * t ^ 2 * u ^ 2 +
          4 * (bern (-76) (-33) 33 A B C D 3 : ℝ) * t ^ 3 * u +
          (bern (-76) (-33) 33 A B C D 4 : ℝ) * t ^ 4 := by
    dsimp [t, u, bern]
    push_cast
    ring
  rw [hp, mul_zero] at hid
  exact hid.symm

end Submission.QuarticCases
