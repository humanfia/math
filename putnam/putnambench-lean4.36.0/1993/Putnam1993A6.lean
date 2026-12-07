import Mathlib

private noncomputable def putnam_1993_a6_alpha : ℝ := 2 + Real.sqrt 3
private noncomputable def putnam_1993_a6_gamma : ℝ := 2 - Real.sqrt 3

private lemma putnam_1993_a6_alpha_mul_gamma :
    putnam_1993_a6_alpha * putnam_1993_a6_gamma = 1 := by
  rw [putnam_1993_a6_alpha, putnam_1993_a6_gamma]
  have hs : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma putnam_1993_a6_gamma_mul_alpha :
    putnam_1993_a6_gamma * putnam_1993_a6_alpha = 1 := by
  rw [mul_comm]
  exact putnam_1993_a6_alpha_mul_gamma

private lemma putnam_1993_a6_alpha_add_gamma :
    putnam_1993_a6_alpha + putnam_1993_a6_gamma = 4 := by
  rw [putnam_1993_a6_alpha, putnam_1993_a6_gamma]
  ring

private lemma putnam_1993_a6_alpha_sq :
    putnam_1993_a6_alpha ^ 2 = 4 * putnam_1993_a6_alpha - 1 := by
  have hmul := putnam_1993_a6_alpha_mul_gamma
  have hsum := putnam_1993_a6_alpha_add_gamma
  nlinarith

private lemma putnam_1993_a6_alpha_gt_three : 3 < putnam_1993_a6_alpha := by
  rw [putnam_1993_a6_alpha]
  have hs : 1 < Real.sqrt (3 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]
  linarith

private lemma putnam_1993_a6_alpha_pos : 0 < putnam_1993_a6_alpha := by
  linarith [putnam_1993_a6_alpha_gt_three]

private lemma putnam_1993_a6_alpha_lt_four : putnam_1993_a6_alpha < 4 := by
  rw [putnam_1993_a6_alpha]
  have hs : Real.sqrt (3 : ℝ) < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]
  linarith

private lemma putnam_1993_a6_alpha_mul_succ (n : ℕ) :
    putnam_1993_a6_alpha * ((n + 1 : ℕ) : ℝ) =
      putnam_1993_a6_alpha * (n : ℝ) + putnam_1993_a6_alpha := by
  norm_num
  ring

private lemma putnam_1993_a6_gamma_pos : 0 < putnam_1993_a6_gamma := by
  rw [putnam_1993_a6_gamma]
  have hs : Real.sqrt (3 : ℝ) < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]
  linarith

private lemma putnam_1993_a6_gamma_lt_one : putnam_1993_a6_gamma < 1 := by
  rw [putnam_1993_a6_gamma]
  have hs : 1 < Real.sqrt (3 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]
  linarith

private lemma putnam_1993_a6_nat_le_floor_alpha_mul (n : ℕ) :
    (n : ℤ) ≤ Int.floor (putnam_1993_a6_alpha * (n : ℝ)) := by
  apply Int.le_floor.mpr
  have ha : 1 ≤ putnam_1993_a6_alpha := by
    linarith [putnam_1993_a6_alpha_gt_three]
  have hn : 0 ≤ (n : ℝ) := by positivity
  norm_num
  simpa using mul_le_mul_of_nonneg_right ha hn

private lemma putnam_1993_a6_mem_gap_three {n k : ℕ}
    (h : (n : ℤ) = Int.floor (putnam_1993_a6_alpha * (k : ℝ))) :
    Int.floor (putnam_1993_a6_alpha * ((n + 1 : ℕ) : ℝ)) =
      Int.floor (putnam_1993_a6_alpha * (n : ℝ)) + 3 := by
  let A : ℤ := Int.floor (putnam_1993_a6_alpha * (n : ℝ))
  let C : ℤ := 4 * (n : ℤ) - (k : ℤ)
  have hk_bounds : ((n : ℤ) : ℝ) ≤ putnam_1993_a6_alpha * (k : ℝ) ∧
      putnam_1993_a6_alpha * (k : ℝ) < ((n : ℤ) : ℝ) + 1 := by
    simpa using (Int.floor_eq_iff.mp h.symm)
  have htheta_nonneg : 0 ≤ putnam_1993_a6_alpha * (k : ℝ) - (n : ℝ) := by
    norm_num at hk_bounds
    linarith
  have htheta_lt : putnam_1993_a6_alpha * (k : ℝ) - (n : ℝ) < 1 := by
    norm_num at hk_bounds
    linarith
  have hdecomp : putnam_1993_a6_alpha * (n : ℝ) =
      (C : ℝ) + putnam_1993_a6_gamma *
        (putnam_1993_a6_alpha * (k : ℝ) - (n : ℝ)) := by
    have hmul := putnam_1993_a6_gamma_mul_alpha
    have hsum := putnam_1993_a6_alpha_add_gamma
    dsimp [C]
    norm_num
    ring_nf
    nlinarith
  have hA : A = C := by
    apply Int.floor_eq_iff.mpr
    constructor
    · have hg := putnam_1993_a6_gamma_pos
      nlinarith
    · have hg := putnam_1993_a6_gamma_pos
      have hg1 := putnam_1993_a6_gamma_lt_one
      nlinarith
  have hsucc := putnam_1993_a6_alpha_mul_succ n
  apply Int.floor_eq_iff.mpr
  constructor
  · have hfloorle := Int.floor_le (putnam_1993_a6_alpha * (n : ℝ))
    have ha3 := putnam_1993_a6_alpha_gt_three
    have htarget : (((Int.floor (putnam_1993_a6_alpha * (n : ℝ)) + 3 : ℤ) : ℝ) ≤
        putnam_1993_a6_alpha * ((n + 1 : ℕ) : ℝ)) := by
      norm_num
      nlinarith [hfloorle, hsucc, ha3]
    exact htarget
  · have hg := putnam_1993_a6_gamma_pos
    have hsum := putnam_1993_a6_alpha_add_gamma
    have htarget : putnam_1993_a6_alpha * ((n + 1 : ℕ) : ℝ) <
        (((Int.floor (putnam_1993_a6_alpha * (n : ℝ)) + 3 : ℤ) : ℝ) + 1) := by
      rw [show Int.floor (putnam_1993_a6_alpha * (n : ℝ)) = C by exact hA]
      norm_num
      nlinarith [hsucc, hdecomp, hsum, hg, htheta_lt]
    exact htarget

private lemma putnam_1993_a6_gap_three_mem {n : ℕ}
    (hgap : Int.floor (putnam_1993_a6_alpha * ((n + 1 : ℕ) : ℝ)) =
      Int.floor (putnam_1993_a6_alpha * (n : ℝ)) + 3) :
    ∃ k : ℕ, (n : ℤ) = Int.floor (putnam_1993_a6_alpha * (k : ℝ)) := by
  let A : ℤ := Int.floor (putnam_1993_a6_alpha * (n : ℝ))
  let Kz : ℤ := 4 * (n : ℤ) - A
  have hsucc := putnam_1993_a6_alpha_mul_succ n
  have hgap_bounds : (((A + 3 : ℤ) : ℝ) ≤
        putnam_1993_a6_alpha * ((n + 1 : ℕ) : ℝ)) ∧
      putnam_1993_a6_alpha * ((n + 1 : ℕ) : ℝ) < ((A + 3 : ℤ) : ℝ) + 1 := by
    dsimp [A]
    simpa using (Int.floor_eq_iff.mp hgap)
  have htheta_nonneg : 0 ≤ putnam_1993_a6_alpha * (n : ℝ) - (A : ℝ) := by
    have hfloorle := Int.floor_le (putnam_1993_a6_alpha * (n : ℝ))
    change 0 ≤ putnam_1993_a6_alpha * (n : ℝ) -
      ((Int.floor (putnam_1993_a6_alpha * (n : ℝ)) : ℤ) : ℝ)
    linarith
  have htheta_lt_gamma :
      putnam_1993_a6_alpha * (n : ℝ) - (A : ℝ) < putnam_1993_a6_gamma := by
    have hsum := putnam_1993_a6_alpha_add_gamma
    norm_num at hgap_bounds
    nlinarith [hgap_bounds.2, hsucc, hsum]
  have hKcast : (Kz : ℝ) = putnam_1993_a6_gamma * (n : ℝ) +
      (putnam_1993_a6_alpha * (n : ℝ) - (A : ℝ)) := by
    have hsum := putnam_1993_a6_alpha_add_gamma
    dsimp [Kz]
    norm_num
    ring_nf
    nlinarith
  have hK_nonneg_real : 0 ≤ (Kz : ℝ) := by
    have hg := putnam_1993_a6_gamma_pos
    have hn : 0 ≤ (n : ℝ) := by positivity
    nlinarith
  have hK_nonneg : 0 ≤ Kz := by
    exact_mod_cast hK_nonneg_real
  refine ⟨Kz.toNat, ?_⟩
  have hK_toNat_int : ((Kz.toNat : ℕ) : ℤ) = Kz := Int.toNat_of_nonneg hK_nonneg
  have hK_toNat_real : ((Kz.toNat : ℕ) : ℝ) = (Kz : ℝ) := by
    exact_mod_cast hK_toNat_int
  have hKmul : putnam_1993_a6_alpha * (Kz : ℝ) =
      (n : ℝ) + putnam_1993_a6_alpha *
        (putnam_1993_a6_alpha * (n : ℝ) - (A : ℝ)) := by
    have hs := putnam_1993_a6_alpha_sq
    dsimp [Kz]
    norm_num
    ring_nf
    nlinarith
  have hαtheta_nonneg : 0 ≤ putnam_1993_a6_alpha *
      (putnam_1993_a6_alpha * (n : ℝ) - (A : ℝ)) := by
    exact mul_nonneg putnam_1993_a6_alpha_pos.le htheta_nonneg
  have hαtheta_lt_one : putnam_1993_a6_alpha *
      (putnam_1993_a6_alpha * (n : ℝ) - (A : ℝ)) < 1 := by
    have hlt := mul_lt_mul_of_pos_left htheta_lt_gamma putnam_1993_a6_alpha_pos
    nlinarith [hlt, putnam_1993_a6_alpha_mul_gamma]
  apply Eq.symm
  apply Int.floor_eq_iff.mpr
  constructor
  · rw [hK_toNat_real, hKmul]
    norm_num
    nlinarith
  · rw [hK_toNat_real, hKmul]
    norm_num
    nlinarith

private lemma putnam_1993_a6_gap_three_or_four (n : ℕ) :
    Int.floor (putnam_1993_a6_alpha * ((n + 1 : ℕ) : ℝ)) =
        Int.floor (putnam_1993_a6_alpha * (n : ℝ)) + 3 ∨
      Int.floor (putnam_1993_a6_alpha * ((n + 1 : ℕ) : ℝ)) =
        Int.floor (putnam_1993_a6_alpha * (n : ℝ)) + 4 := by
  let A : ℤ := Int.floor (putnam_1993_a6_alpha * (n : ℝ))
  let B : ℤ := Int.floor (putnam_1993_a6_alpha * ((n + 1 : ℕ) : ℝ))
  have hsucc := putnam_1993_a6_alpha_mul_succ n
  have hle : A + 3 ≤ B := by
    apply Int.le_floor.mpr
    have hfloorle := Int.floor_le (putnam_1993_a6_alpha * (n : ℝ))
    have ha3 := putnam_1993_a6_alpha_gt_three
    dsimp [A, B]
    norm_num
    nlinarith [hfloorle, hsucc, ha3]
  have hge : B ≤ A + 4 := by
    apply Int.floor_le_iff.mpr
    have hfloorlt := Int.lt_floor_add_one (putnam_1993_a6_alpha * (n : ℝ))
    have ha4 := putnam_1993_a6_alpha_lt_four
    dsimp [A, B]
    norm_num
    nlinarith [hfloorlt, hsucc, ha4]
  have hor : B = A + 3 ∨ B = A + 4 := by omega
  rcases hor with h | h
  · left
    dsimp [A, B] at h ⊢
    exact h
  · right
    dsimp [A, B] at h ⊢
    exact h

private lemma putnam_1993_a6_not_mem_gap_four (n : ℕ)
    (hmem : ¬ ∃ k : ℕ, (n : ℤ) = Int.floor (putnam_1993_a6_alpha * (k : ℝ))) :
    Int.floor (putnam_1993_a6_alpha * ((n + 1 : ℕ) : ℝ)) =
      Int.floor (putnam_1993_a6_alpha * (n : ℝ)) + 4 := by
  have hor := putnam_1993_a6_gap_three_or_four n
  rcases hor with h3 | h4
  · exact False.elim (hmem (putnam_1993_a6_gap_three_mem h3))
  · exact h4

private def putnam_1993_a6_sum (seq : ℕ → ℤ) (N : ℕ) : ℤ :=
  ∑ i : Fin N, (seq i + 1)

private lemma putnam_1993_a6_sum_succ (seq : ℕ → ℤ) (n : ℕ) :
    putnam_1993_a6_sum seq (n + 1) =
      putnam_1993_a6_sum seq n + (seq n + 1) := by
  rw [putnam_1993_a6_sum, putnam_1993_a6_sum, Fin.sum_univ_castSucc]
  simp

private lemma putnam_1993_a6_sum_ge_nat (seq : ℕ → ℤ)
    (hseq23 : ∀ n, seq n = 2 ∨ seq n = 3) :
    ∀ N : ℕ, (N : ℤ) ≤ putnam_1993_a6_sum seq N := by
  intro N
  induction N with
  | zero =>
      simp [putnam_1993_a6_sum]
  | succ n ih =>
      rw [putnam_1993_a6_sum_succ]
      have hterm : 1 ≤ seq n + 1 := by
        rcases hseq23 n with h | h <;> omega
      omega

/--
The infinite sequence of $2$'s and $3$'s $2,3,3,2,3,3,3,2,3,3,3,2,3,3,2,3,3,3,2,3,3,3,2,3,3,3,2,3,3,2,3,3,3,2,\dots$ has the property that, if one forms a second sequence that records the number of $3$'s between successive $2$'s, the result is identical to the given sequence. Show that there exists a real number $r$ such that, for any $n$, the $n$th term of the sequence is $2$ if and only if $n=1+\lfloor rm \rfloor$ for some nonnegative integer $m$. (Note: $\lfloor x \rfloor$ denotes the largest integer less than or equal to $x$.)
-/
theorem putnam_1993_a6
(seq : ℕ → ℤ)
(hseq23 : ∀ n, seq n = 2 ∨ seq n = 3)
(hseq2inds : ∀ n, seq n = 2 ↔ (∃ N : ℕ, n = ∑ i : Fin N, (seq i + 1)))
: ∃ r : ℝ, ∀ n, seq n = 2 ↔ (∃ m : ℤ, n + 1 = 1 + Int.floor (r * m)) :=
by
  classical
  have hsum_ge := putnam_1993_a6_sum_ge_nat seq hseq23
  have hsum_floor : ∀ N : ℕ,
      putnam_1993_a6_sum seq N =
        Int.floor (putnam_1993_a6_alpha * (N : ℝ)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
        cases N with
        | zero =>
            simp [putnam_1993_a6_sum]
        | succ m =>
            have ihm : putnam_1993_a6_sum seq m =
                Int.floor (putnam_1993_a6_alpha * (m : ℝ)) :=
              ih m (Nat.lt_succ_self m)
            have hmem_equiv :
                (∃ K : ℕ, (m : ℤ) = putnam_1993_a6_sum seq K) ↔
                  (∃ K : ℕ, (m : ℤ) =
                    Int.floor (putnam_1993_a6_alpha * (K : ℝ))) := by
              constructor
              · rintro ⟨K, hK⟩
                have hKle_int : (K : ℤ) ≤ (m : ℤ) := by
                  calc
                    (K : ℤ) ≤ putnam_1993_a6_sum seq K := hsum_ge K
                    _ = (m : ℤ) := hK.symm
                have hKle : K ≤ m := by exact_mod_cast hKle_int
                have hKF := ih K (Nat.lt_succ_of_le hKle)
                exact ⟨K, by rw [hK, hKF]⟩
              · rintro ⟨K, hK⟩
                have hKle_int : (K : ℤ) ≤ (m : ℤ) := by
                  calc
                    (K : ℤ) ≤ Int.floor (putnam_1993_a6_alpha * (K : ℝ)) :=
                      putnam_1993_a6_nat_le_floor_alpha_mul K
                    _ = (m : ℤ) := hK.symm
                have hKle : K ≤ m := by exact_mod_cast hKle_int
                have hKF := ih K (Nat.lt_succ_of_le hKle)
                exact ⟨K, by rw [hKF]; exact hK⟩
            have hseq_floor :
                seq m = 2 ↔
                  (∃ K : ℕ, (m : ℤ) =
                    Int.floor (putnam_1993_a6_alpha * (K : ℝ))) := by
              simpa [putnam_1993_a6_sum] using (hseq2inds m).trans hmem_equiv
            by_cases hmem : ∃ K : ℕ, (m : ℤ) =
                Int.floor (putnam_1993_a6_alpha * (K : ℝ))
            · have hseqm : seq m = 2 := hseq_floor.mpr hmem
              calc
                putnam_1993_a6_sum seq (m + 1)
                    = putnam_1993_a6_sum seq m + (seq m + 1) :=
                      putnam_1993_a6_sum_succ seq m
                _ = Int.floor (putnam_1993_a6_alpha * (m : ℝ)) + 3 := by
                      rw [ihm, hseqm]
                      norm_num
                _ = Int.floor (putnam_1993_a6_alpha * ((m + 1 : ℕ) : ℝ)) := by
                      rcases hmem with ⟨K, hK⟩
                      have hgap := putnam_1993_a6_mem_gap_three hK
                      exact hgap.symm
            · have hseqm_ne : seq m ≠ 2 := fun h2 => hmem (hseq_floor.mp h2)
              have hseqm : seq m = 3 := by
                rcases hseq23 m with h2 | h3
                · exact False.elim (hseqm_ne h2)
                · exact h3
              calc
                putnam_1993_a6_sum seq (m + 1)
                    = putnam_1993_a6_sum seq m + (seq m + 1) :=
                      putnam_1993_a6_sum_succ seq m
                _ = Int.floor (putnam_1993_a6_alpha * (m : ℝ)) + 4 := by
                      rw [ihm, hseqm]
                      norm_num
                _ = Int.floor (putnam_1993_a6_alpha * ((m + 1 : ℕ) : ℝ)) := by
                      have hgap := putnam_1993_a6_not_mem_gap_four m hmem
                      exact hgap.symm
  refine ⟨putnam_1993_a6_alpha, ?_⟩
  intro n
  have hseq_floor :
      seq n = 2 ↔
        (∃ N : ℕ, (n : ℤ) =
          Int.floor (putnam_1993_a6_alpha * (N : ℝ))) := by
    constructor
    · intro h2
      obtain ⟨N, hN⟩ := (hseq2inds n).mp h2
      have hN' : (n : ℤ) = putnam_1993_a6_sum seq N := by
        change (n : ℤ) = putnam_1993_a6_sum seq N
        exact hN
      exact ⟨N, by rw [hN', hsum_floor N]⟩
    · rintro ⟨N, hN⟩
      apply (hseq2inds n).mpr
      refine ⟨N, ?_⟩
      change (n : ℤ) = putnam_1993_a6_sum seq N
      rw [hsum_floor N]
      exact hN
  constructor
  · intro h2
    obtain ⟨N, hN⟩ := hseq_floor.mp h2
    refine ⟨(N : ℤ), ?_⟩
    norm_num
    omega
  · rintro ⟨m, hm⟩
    have hfloor_m : (n : ℤ) = Int.floor (putnam_1993_a6_alpha * (m : ℝ)) := by
      omega
    have hm_nonneg : 0 ≤ m := by
      by_contra hnot
      have hm_neg : m < 0 := by omega
      have hm_real_neg : (m : ℝ) < 0 := by exact_mod_cast hm_neg
      have hprod_neg : putnam_1993_a6_alpha * (m : ℝ) < 0 := by
        exact mul_neg_of_pos_of_neg putnam_1993_a6_alpha_pos hm_real_neg
      have hfloor_neg : Int.floor (putnam_1993_a6_alpha * (m : ℝ)) < 0 := by
        exact (Int.floor_lt (a := putnam_1993_a6_alpha * (m : ℝ)) (z := 0)).mpr
          (by simpa using hprod_neg)
      omega
    have hm_toNat_int : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
    have hm_toNat_real : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast hm_toNat_int
    apply hseq_floor.mpr
    refine ⟨m.toNat, ?_⟩
    rw [hm_toNat_real]
    exact hfloor_m
