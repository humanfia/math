import Submission.Obl.Root.Basic
import Submission.Obl.Root.Arith

/-!
# IMO 2025 Problem 5: the three strategies

We prove the four key facts about plays:

* `bazza_saturation`: if every even move is answered by `√(2 - a²)` and `c < √2/2`,
  the first invalid move is an even one (Bazza wins);
* `alice_dump`: if at even indices Alice plays her greedy rule and `c > √2/2`,
  the first invalid move is an odd one (Alice wins);
* `mirror_no_odd` and `zero_no_even`: at and above the critical value the corresponding
  player can avoid losing.
-/

open Imo2025P5
open scoped BigOperators

namespace Submission.Obl.Root

/-- The sum of the first `2J` moves is the sum of the even moves plus the sum of the odd moves. -/
lemma P_two_mul (f : (k : ℕ) → (Fin k → ℝ) → ℝ) (J : ℕ) :
    P f (2*J) = (∑ i ∈ Finset.range J, seqMove f (2*i)) +
      ∑ i ∈ Finset.range J, seqMove f (2*i+1) := by
  induction J with
  | zero => simp [P]
  | succ J ih =>
    have h2 : 2*(J+1) = 2*J+2 := by ring
    rw [h2, show 2*J+2 = 2*J+1+1 from rfl, P_succ, P_succ, ih]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    ring

lemma Q_two_mul (f : (k : ℕ) → (Fin k → ℝ) → ℝ) (J : ℕ) :
    Q f (2*J) = (∑ i ∈ Finset.range J, (seqMove f (2*i))^2) +
      ∑ i ∈ Finset.range J, (seqMove f (2*i+1))^2 := by
  induction J with
  | zero => simp [Q]
  | succ J ih =>
    have h2 : 2*(J+1) = 2*J+2 := by ring
    rw [h2, show 2*J+2 = 2*J+1+1 from rfl, Q_succ, Q_succ, ih]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- Every first-invalid move of the play is unique. -/
lemma firstBad_unique {c : ℝ} {f : (k : ℕ) → (Fin k → ℝ) → ℝ} {i j : ℕ}
    (hi : FirstBad c f i) (hj : FirstBad c f j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (hj.2 i h) hi.1
  · exact h
  · exact absurd (hi.2 j h) hj.1

/-- **Bazza's saturating strategy.** If the odd move at `2j+1` is `√(2 - a²)` where `a` is
the preceding even move, and `c < √2/2`, then the first invalid move exists and is even. -/
lemma bazza_saturation (c : ℝ) (hc : c < Real.sqrt 2 / 2)
    (f : (k : ℕ) → (Fin k → ℝ) → ℝ)
    (hf : ∀ j, seqMove f (2*j+1) = Real.sqrt (2 - (seqMove f (2*j))^2)) :
    ∃ i, FirstBad c f i ∧ Even i := by
  have claim : ∀ j, (∀ k < 2*j, Good c f k) →
      Q f (2*j) = 2*(j:ℝ) ∧ (j:ℝ)*Real.sqrt 2 ≤ P f (2*j) := by
    intro j
    induction j with
    | zero =>
      intro _
      constructor
      · simp [Q]
      · simp [P]
    | succ j ih =>
      intro hgood
      have hprev : ∀ k < 2*j, Good c f k := fun k hk => hgood k (by omega)
      obtain ⟨hQ, hP⟩ := ih hprev
      have hg := hgood (2*j) (by omega)
      have ha0 : 0 ≤ seqMove f (2*j) := hg.1
      have hbound : P f (2*j+1) ≤ c * (((2*j:ℕ) : ℝ) + 1) := hg.2.1 ⟨j, by ring⟩
      have hP1 : P f (2*j+1) = P f (2*j) + seqMove f (2*j) := P_succ f (2*j)
      have hcast : (((2*j:ℕ) : ℝ) + 1) = 2*(j:ℝ)+1 := by push_cast; ring
      rw [hcast] at hbound
      set a := seqMove f (2*j) with ha
      have hale : a ≤ Real.sqrt 2 := by
        have h1 : a ≤ c*(2*(j:ℝ)+1) - (j:ℝ)*Real.sqrt 2 := by rw [hP1] at hbound; linarith
        have h2 : c*(2*(j:ℝ)+1) < Real.sqrt 2*((j:ℝ)+1) := by
          have h3 : c*(2*(j:ℝ)+1) < (Real.sqrt 2/2)*(2*(j:ℝ)+1) := by nlinarith
          have h4 : (Real.sqrt 2/2)*(2*(j:ℝ)+1) ≤ Real.sqrt 2*((j:ℝ)+1) := by
            nlinarith [sqrt2_nonneg]
          linarith
        linarith
      have ha2 : a^2 ≤ 2 := by nlinarith [ha0, hale, sqrt2_sq]
      have hb : seqMove f (2*j+1) = Real.sqrt (2 - a^2) := hf j
      have hb2 : (seqMove f (2*j+1))^2 = 2 - a^2 := by
        rw [hb, Real.sq_sqrt]; linarith
      have hb0 : 0 ≤ seqMove f (2*j+1) := by rw [hb]; exact Real.sqrt_nonneg _
      constructor
      · have e1 : Q f (2*j+2) = Q f (2*j+1) + (seqMove f (2*j+1))^2 := Q_succ f (2*j+1)
        have e2 : Q f (2*j+1) = Q f (2*j) + a^2 := Q_succ f (2*j)
        have h2j : 2*(j+1) = 2*j+2 := by ring
        rw [h2j, e1, e2, hb2, hQ]
        push_cast
        ring
      · have e1 : P f (2*j+2) = P f (2*j+1) + seqMove f (2*j+1) := P_succ f (2*j+1)
        have h2j : 2*(j+1) = 2*j+2 := by ring
        rw [h2j, e1, hP1]
        have hge := add_sqrt_ge a ha0 hale
        push_cast
        nlinarith [hP, hge]
  have hex : ∃ i, ¬ Good c f i := by
    by_contra h
    push_neg at h
    obtain ⟨J, hJ, hJineq⟩ := exists_large' c hc
    have hall : ∀ k < 2*J, Good c f k := fun k _ => h k
    obtain ⟨hQ, hP⟩ := claim J hall
    have hg := h (2*J)
    have hbound : P f (2*J+1) ≤ c * (((2*J:ℕ) : ℝ) + 1) := hg.2.1 ⟨J, by ring⟩
    have hP1 : P f (2*J+1) = P f (2*J) + seqMove f (2*J) := P_succ f (2*J)
    have ha0 : 0 ≤ seqMove f (2*J) := hg.1
    have hcast : (((2*J:ℕ) : ℝ) + 1) = 2*(J:ℝ)+1 := by push_cast; ring
    rw [hcast] at hbound
    rw [hP1] at hbound
    linarith
  classical
  have hmbad : ¬ Good c f (Nat.find hex) := Nat.find_spec hex
  have hmprev : ∀ j < Nat.find hex, Good c f j := fun j hj => by
    by_contra h
    exact Nat.find_min hex hj h
  refine ⟨Nat.find hex, ⟨hmbad, hmprev⟩, ?_⟩
  rcases Nat.even_or_odd (Nat.find hex) with hev | hod
  · exact hev
  · exfalso
    obtain ⟨j, hj⟩ := hod
    rw [hj] at hmbad hmprev
    have hprev : ∀ k < 2*j, Good c f k := fun k hk => hmprev k (by omega)
    obtain ⟨hQ, hP⟩ := claim j hprev
    have hg := hmprev (2*j) (by omega)
    have ha0 : 0 ≤ seqMove f (2*j) := hg.1
    have hbound : P f (2*j+1) ≤ c * (((2*j:ℕ) : ℝ) + 1) := hg.2.1 ⟨j, by ring⟩
    have hP1 : P f (2*j+1) = P f (2*j) + seqMove f (2*j) := P_succ f (2*j)
    have hcast : (((2*j:ℕ) : ℝ) + 1) = 2*(j:ℝ)+1 := by push_cast; ring
    rw [hcast] at hbound
    rw [hP1] at hbound
    set a := seqMove f (2*j) with ha
    have hale : a ≤ Real.sqrt 2 := by
      have h1 : a ≤ c*(2*(j:ℝ)+1) - (j:ℝ)*Real.sqrt 2 := by linarith
      have h2 : c*(2*(j:ℝ)+1) < Real.sqrt 2*((j:ℝ)+1) := by
        have h3 : c*(2*(j:ℝ)+1) < (Real.sqrt 2/2)*(2*(j:ℝ)+1) := by nlinarith
        have h4 : (Real.sqrt 2/2)*(2*(j:ℝ)+1) ≤ Real.sqrt 2*((j:ℝ)+1) := by
          nlinarith [sqrt2_nonneg]
        linarith
      linarith
    have ha2 : a^2 ≤ 2 := by nlinarith [ha0, hale, sqrt2_sq]
    have hb : seqMove f (2*j+1) = Real.sqrt (2 - a^2) := hf j
    have hb2 : (seqMove f (2*j+1))^2 = 2 - a^2 := by
      rw [hb, Real.sq_sqrt]; linarith
    have hb0 : 0 ≤ seqMove f (2*j+1) := by rw [hb]; exact Real.sqrt_nonneg _
    have hgood : Good c f (2*j+1) := by
      refine ⟨hb0, ?_, ?_⟩
      · intro hev
        obtain ⟨k, hk⟩ := hev
        omega
      · intro _
        have e1 : Q f (2*j+2) = Q f (2*j+1) + (seqMove f (2*j+1))^2 := Q_succ f (2*j+1)
        have e2 : Q f (2*j+1) = Q f (2*j) + a^2 := Q_succ f (2*j)
        rw [e1, e2, hb2, hQ]
        push_cast
        linarith
    exact hmbad hgood

/-- The arithmetic of the dumping strategy. -/
lemma dump_arith (c : ℝ) (hc : Real.sqrt 2 / 2 < c) (b : ℕ → ℝ) :
    ∃ J : ℕ, 0 < J ∧ (c*(2*(J:ℝ)+1) - ∑ i ∈ Finset.range J, b i)^2 >
      2*((J:ℝ)+1) - ∑ i ∈ Finset.range J, (b i)^2 := by
  by_contra h
  push_neg at h
  obtain ⟨J, hJ, hJineq⟩ := exists_large c hc
  have hJpos : (0:ℝ) < (J:ℝ) := by exact_mod_cast hJ
  have h1 := h J hJ
  have hB : (∑ i ∈ Finset.range J, b i)^2 / (J:ℝ) ≤ ∑ i ∈ Finset.range J, (b i)^2 := by
    rw [div_le_iff₀ hJpos]
    linarith [sq_sum_range_le b J]
  have hsum : (c*(2*(J:ℝ)+1) - ∑ i ∈ Finset.range J, b i)^2 +
      (∑ i ∈ Finset.range J, b i)^2/(J:ℝ) ≤ 2*((J:ℝ)+1) := by linarith
  have hmin := min_bound J hJ c (∑ i ∈ Finset.range J, b i)
  have h4 : c^2 * (2*(J:ℝ)+1)^2 ≤ 2*((J:ℝ)+1)^2 := by
    have hJ1 : (0:ℝ) < (J:ℝ)+1 := by linarith
    have hdiv : c^2*(2*(J:ℝ)+1)^2/((J:ℝ)+1) ≤ 2*((J:ℝ)+1) := le_trans hmin hsum
    rw [div_le_iff₀ hJ1] at hdiv
    nlinarith [hdiv]
  have h5 : (c*(2*(J:ℝ)+1))^2 ≤ (Real.sqrt 2*((J:ℝ)+1))^2 := by
    have := sqrt2_sq
    nlinarith
  have h6 : c*(2*(J:ℝ)+1) ≤ Real.sqrt 2*((J:ℝ)+1) := by
    rw [sq_le_sq] at h5
    rwa [abs_of_nonneg (by nlinarith [sqrt2_nonneg] : (0:ℝ) ≤ c*(2*(J:ℝ)+1)),
      abs_of_nonneg (by nlinarith [sqrt2_nonneg] : (0:ℝ) ≤ Real.sqrt 2*((J:ℝ)+1))] at h5
  linarith


/-- Alice's greedy rule: if spending the whole remaining sum budget already makes the sum of
squares exceed the opponent's budget, do it; otherwise play zero. -/
noncomputable def aliceRule (c : ℝ) (k : ℕ) (x : Fin k → ℝ) : ℝ :=
  if (c*((k:ℝ)+1) - ∑ i : Fin k, x i)^2 > ((k:ℝ)+2) - ∑ i : Fin k, (x i)^2
  then c*((k:ℝ)+1) - ∑ i : Fin k, x i else 0

/-- The greedy rule at an even index, in terms of `P` and `Q`. -/
lemma aliceRule_even (c : ℝ) (f : (k : ℕ) → (Fin k → ℝ) → ℝ) (j : ℕ) :
    aliceRule c (2*j) (mkPlay f (2*j)) =
      (if (c*(2*(j:ℝ)+1) - P f (2*j))^2 > (2*(j:ℝ)+2) - Q f (2*j)
       then c*(2*(j:ℝ)+1) - P f (2*j) else 0) := by
  simp only [aliceRule, P, Q]
  have h1 : (((2*j : ℕ)) : ℝ) + 1 = 2*(j:ℝ)+1 := by push_cast; ring
  have h2 : (((2*j : ℕ)) : ℝ) + 2 = 2*(j:ℝ)+2 := by push_cast; ring
  rw [h1, h2]
  rfl

/-- **Alice's dumping strategy.** If at every even index Alice uses the greedy rule and
`c > √2/2`, then the first invalid move exists and is odd. -/
lemma alice_dump (c : ℝ) (hc : Real.sqrt 2 / 2 < c)
    (f : (k : ℕ) → (Fin k → ℝ) → ℝ)
    (hf : ∀ j : ℕ, seqMove f (2*j) = (if (c*(2*(j:ℝ)+1) - P f (2*j))^2 >
        (2*(j:ℝ)+2) - Q f (2*j) then c*(2*(j:ℝ)+1) - P f (2*j) else 0)) :
    ∃ i, FirstBad c f i ∧ Odd i := by
  have hdump : ∀ j : ℕ, (c*(2*(j:ℝ)+1) - P f (2*j))^2 > (2*(j:ℝ)+2) - Q f (2*j) →
      seqMove f (2*j) = c*(2*(j:ℝ)+1) - P f (2*j) := by
    intro j h; rw [hf j]; exact if_pos h
  have hzero : ∀ j : ℕ, ¬((c*(2*(j:ℝ)+1) - P f (2*j))^2 > (2*(j:ℝ)+2) - Q f (2*j)) →
      seqMove f (2*j) = 0 := by
    intro j h; rw [hf j]; exact if_neg h
  -- firing the dump while the current position is good kills the opponent's next move
  have hfire : ∀ i : ℕ, (c*(2*(i:ℝ)+1) - P f (2*i))^2 > (2*(i:ℝ)+2) - Q f (2*i) →
      Good c f (2*i) → ¬ Good c f (2*i+1) := by
    intro i hcond hg hgood
    have hd := hdump i hcond
    have hQ1 : Q f (2*i+1) = Q f (2*i) + (seqMove f (2*i))^2 := Q_succ f (2*i)
    have hQ2 : Q f (2*i+2) = Q f (2*i+1) + (seqMove f (2*i+1))^2 := Q_succ f (2*i+1)
    have hgt : Q f (2*i+2) > 2*(i:ℝ)+2 := by
      rw [hQ2, hQ1, hd]
      nlinarith [hcond, sq_nonneg (seqMove f (2*i+1))]
    have hle := hgood.2.2 (show Odd (2*i+1) by exact ⟨i, by ring⟩)
    have hcast : ((2*i+1 : ℕ) : ℝ) + 1 = 2*(i:ℝ)+2 := by push_cast; ring
    rw [hcast] at hle
    exact absurd hle (not_le.mpr hgt)
  -- Step 1: the first bad index is not even
  have hnoeven : ∀ i, FirstBad c f i → ¬ Even i := by
    rintro i ⟨hbad, hprev⟩ hev
    obtain ⟨j, hj⟩ := hev
    have hj2 : i = 2*j := by omega
    rw [hj2] at hbad hprev
    have hzeros : ∀ i' : ℕ, i' < j → seqMove f (2*i') = 0 := by
      intro i' hi'
      by_contra hne
      have hcond : (c*(2*(i':ℝ)+1) - P f (2*i'))^2 > (2*(i':ℝ)+2) - Q f (2*i') := by
        by_contra hc'
        exact hne (hzero i' hc')
      exact (hfire i' hcond (hprev (2*i') (by omega))) (hprev (2*i'+1) (by omega))
    have hsum0 : (∑ i' ∈ Finset.range j, seqMove f (2*i')) = 0 := by
      apply Finset.sum_eq_zero
      intro i' hi'
      exact hzeros i' (Finset.mem_range.mp hi')
    have hsq0 : (∑ i' ∈ Finset.range j, (seqMove f (2*i'))^2) = 0 := by
      apply Finset.sum_eq_zero
      intro i' hi'
      rw [hzeros i' (Finset.mem_range.mp hi')]
      ring
    have hP2 : P f (2*j) = ∑ i' ∈ Finset.range j, seqMove f (2*i'+1) := by
      rw [P_two_mul, hsum0, zero_add]
    have hQ2 : Q f (2*j) = ∑ i' ∈ Finset.range j, (seqMove f (2*i'+1))^2 := by
      rw [Q_two_mul, hsq0, zero_add]
    have hQle : Q f (2*j) ≤ 2*(j:ℝ) := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0; simp [Q]
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j-1, by omega⟩
        have hg := hprev (2*j'+1) (by omega)
        have hle := hg.2.2 (show Odd (2*j'+1) by exact ⟨j', by ring⟩)
        have hcast : ((2*j'+1 : ℕ) : ℝ) + 1 = 2*((j':ℝ)+1) := by push_cast; ring
        rw [hcast] at hle
        push_cast
        exact hle
    have hPnn : 0 ≤ P f (2*j) := by
      rw [hP2]
      exact Finset.sum_nonneg (fun i' hi' => (hprev (2*i'+1) (by
        have := Finset.mem_range.mp hi'; omega)).1)
    have hCs : (P f (2*j))^2 ≤ (j:ℝ) * Q f (2*j) := by
      rw [hP2, hQ2]
      exact sq_sum_range_le _ j
    have hPle : P f (2*j) ≤ Real.sqrt 2 * (j:ℝ) := by
      have hstep : (P f (2*j))^2 ≤ (j:ℝ) * (2*(j:ℝ)) := by
        nlinarith [hCs, hQle, Nat.cast_nonneg (α := ℝ) j]
      have h1 : (P f (2*j))^2 ≤ (Real.sqrt 2*(j:ℝ))^2 := by
        have hs := sqrt2_sq
        nlinarith [hstep]
      rw [sq_le_sq] at h1
      rwa [abs_of_nonneg hPnn, abs_of_nonneg (by nlinarith [sqrt2_nonneg])] at h1
    have hlt : P f (2*j) < c*(2*(j:ℝ)+1) := by
      have h2 : Real.sqrt 2*(j:ℝ) < c*(2*(j:ℝ)+1) := by nlinarith [sqrt2_nonneg]
      linarith
    have hgood : Good c f (2*j) := by
      have ha0 : 0 ≤ seqMove f (2*j) := by
        by_cases hcond : (c*(2*(j:ℝ)+1) - P f (2*j))^2 > (2*(j:ℝ)+2) - Q f (2*j)
        · have h := hdump j hcond; linarith
        · have h := hzero j hcond; linarith
      refine ⟨ha0, ?_, ?_⟩
      · intro _
        have hP1 : P f (2*j+1) = P f (2*j) + seqMove f (2*j) := P_succ f (2*j)
        have hcast : (((2*j : ℕ)) : ℝ) + 1 = 2*(j:ℝ)+1 := by push_cast; ring
        rw [hcast, hP1]
        by_cases hcond : (c*(2*(j:ℝ)+1) - P f (2*j))^2 > (2*(j:ℝ)+2) - Q f (2*j)
        · have h := hdump j hcond; linarith
        · have h := hzero j hcond; linarith
      · intro hod
        obtain ⟨r, hr⟩ := hod
        omega
    exact hbad hgood
  -- Step 2: some index is bad
  have hex : ∃ i, ¬ Good c f i := by
    by_contra h
    push_neg at h
    have hzeros : ∀ i' : ℕ, seqMove f (2*i') = 0 := by
      intro i'
      by_contra hne
      have hcond : (c*(2*(i':ℝ)+1) - P f (2*i'))^2 > (2*(i':ℝ)+2) - Q f (2*i') := by
        by_contra hc'
        exact hne (hzero i' hc')
      exact (hfire i' hcond (h (2*i'))) (h (2*i'+1))
    obtain ⟨J, hJ, hJineq⟩ := dump_arith c hc (fun i' => seqMove f (2*i'+1))
    have hsum0 : (∑ i' ∈ Finset.range J, seqMove f (2*i')) = 0 := by
      apply Finset.sum_eq_zero
      intro i' _
      exact hzeros i'
    have hsq0 : (∑ i' ∈ Finset.range J, (seqMove f (2*i'))^2) = 0 := by
      apply Finset.sum_eq_zero
      intro i' _
      rw [hzeros i']
      ring
    have hP2 : P f (2*J) = ∑ i' ∈ Finset.range J, seqMove f (2*i'+1) := by
      rw [P_two_mul, hsum0, zero_add]
    have hQ2 : Q f (2*J) = ∑ i' ∈ Finset.range J, (seqMove f (2*i'+1))^2 := by
      rw [Q_two_mul, hsq0, zero_add]
    have hQle : Q f (2*J) ≤ 2*(J:ℝ) := by
      rcases Nat.eq_zero_or_pos J with h0 | hpos
      · subst h0; simp [Q]
      · obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J-1, by omega⟩
        have hg := h (2*J'+1)
        have hle := hg.2.2 (show Odd (2*J'+1) by exact ⟨J', by ring⟩)
        have hcast : ((2*J'+1 : ℕ) : ℝ) + 1 = 2*((J':ℝ)+1) := by push_cast; ring
        rw [hcast] at hle
        push_cast
        exact hle
    have hcond : (c*(2*(J:ℝ)+1) - P f (2*J))^2 > (2*(J:ℝ)+2) - Q f (2*J) := by
      rw [hP2, hQ2]
      convert hJineq using 2 <;> ring
    have hd := hdump J hcond
    rw [hzeros J] at hd
    have hc0 : c*(2*(J:ℝ)+1) - P f (2*J) = 0 := hd.symm
    rw [hc0] at hcond
    nlinarith [hQle, sq_nonneg (0:ℝ)]
  -- Step 3: conclude
  classical
  have hmbad : ¬ Good c f (Nat.find hex) := Nat.find_spec hex
  have hmprev : ∀ j < Nat.find hex, Good c f j := fun j hj => by
    by_contra hh
    exact Nat.find_min hex hj hh
  refine ⟨Nat.find hex, ⟨hmbad, hmprev⟩, ?_⟩
  rcases Nat.even_or_odd (Nat.find hex) with hev | hod
  · exact absurd hev (hnoeven _ ⟨hmbad, hmprev⟩)
  · exact hod


/-- **Bazza's mirroring strategy at the critical value.** If the odd move at `2j+1` is
`√2` minus the preceding even move, no first invalid move can be odd. -/
lemma mirror_no_odd (f : (k : ℕ) → (Fin k → ℝ) → ℝ)
    (hf : ∀ j : ℕ, seqMove f (2*j+1) = Real.sqrt 2 - seqMove f (2*j)) :
    ∀ i, FirstBad (Real.sqrt 2 / 2) f i → Even i := by
  intro i ⟨hbad, hprev⟩
  by_contra hodd
  have hod : Odd i := by
    rcases Nat.even_or_odd i with h | h
    · exact absurd h hodd
    · exact h
  obtain ⟨j, hj⟩ := hod
  have hj2 : i = 2*j+1 := by omega
  rw [hj2] at hbad hprev
  have claim : ∀ j' ≤ j+1, P f (2*j') = (j':ℝ)*Real.sqrt 2 ∧ Q f (2*j') ≤ 2*(j':ℝ) := by
    intro j'
    induction j' with
    | zero =>
      intro _
      exact ⟨by simp [P], by simp [Q]⟩
    | succ j' ih =>
      intro hle
      obtain ⟨hP, hQ⟩ := ih (by omega)
      have hg := hprev (2*j') (by omega)
      have ha0 : 0 ≤ seqMove f (2*j') := hg.1
      have hbound : P f (2*j'+1) ≤ (Real.sqrt 2/2) * (((2*j':ℕ):ℝ)+1) := hg.2.1 ⟨j', by ring⟩
      have hP1 : P f (2*j'+1) = P f (2*j') + seqMove f (2*j') := P_succ f (2*j')
      have hcast : (((2*j':ℕ):ℝ)+1) = 2*(j':ℝ)+1 := by push_cast; ring
      rw [hcast] at hbound
      set a := seqMove f (2*j') with ha
      have hale : a ≤ Real.sqrt 2 / 2 := by
        have h1 : a ≤ (Real.sqrt 2/2)*(2*(j':ℝ)+1) - (j':ℝ)*Real.sqrt 2 := by
          rw [hP1] at hbound; linarith
        have h2 : (Real.sqrt 2/2)*(2*(j':ℝ)+1) - (j':ℝ)*Real.sqrt 2 = Real.sqrt 2/2 := by
          ring
        linarith
      have hale' : a ≤ Real.sqrt 2 := by linarith [sqrt2_nonneg]
      have hb : seqMove f (2*j'+1) = Real.sqrt 2 - a := hf j'
      constructor
      · have e1 : P f (2*j'+2) = P f (2*j'+1) + seqMove f (2*j'+1) := P_succ f (2*j'+1)
        have h2j : 2*(j'+1) = 2*j'+2 := by ring
        rw [h2j, e1, hP1, hb]
        push_cast
        linarith
      · have e1 : Q f (2*j'+2) = Q f (2*j'+1) + (seqMove f (2*j'+1))^2 := Q_succ f (2*j'+1)
        have e2 : Q f (2*j'+1) = Q f (2*j') + a^2 := Q_succ f (2*j')
        have h2j : 2*(j'+1) = 2*j'+2 := by ring
        rw [h2j, e1, e2, hb]
        have hm := mirror_sq_le a ha0 hale'
        push_cast
        linarith
  have hgood : Good (Real.sqrt 2 / 2) f (2*j+1) := by
    have hPj := (claim j (by omega)).1
    have hg := hprev (2*j) (by omega)
    have ha_le : seqMove f (2*j) ≤ Real.sqrt 2 / 2 := by
      have hbound : P f (2*j+1) ≤ (Real.sqrt 2/2)*(((2*j:ℕ):ℝ)+1) := hg.2.1 ⟨j, by ring⟩
      have hP1 : P f (2*j+1) = P f (2*j) + seqMove f (2*j) := P_succ f (2*j)
      have hcast : (((2*j:ℕ):ℝ)+1) = 2*(j:ℝ)+1 := by push_cast; ring
      rw [hcast, hP1, hPj] at hbound
      linarith
    have hb0 : 0 ≤ seqMove f (2*j+1) := by
      have h := hf j
      linarith [sqrt2_pos]
    refine ⟨hb0, ?_, ?_⟩
    · intro hev
      obtain ⟨r, hr⟩ := hev
      omega
    · intro _
      have hQ := (claim (j+1) (le_refl _)).2
      have h2j : 2*(j+1) = 2*j+2 := by ring
      rw [h2j] at hQ
      convert hQ using 2 <;> push_cast <;> ring
  exact hbad hgood

/-- **Alice draws above the critical value.** If every even move is zero and `c ≥ √2/2`,
no first invalid move can be even. -/
lemma zero_no_even (c : ℝ) (hc : Real.sqrt 2 / 2 ≤ c)
    (f : (k : ℕ) → (Fin k → ℝ) → ℝ)
    (hf : ∀ j : ℕ, seqMove f (2*j) = 0) :
    ∀ i, FirstBad c f i → Odd i := by
  intro i ⟨hbad, hprev⟩
  by_contra hodd
  have hev : Even i := by
    rcases Nat.even_or_odd i with h | h
    · exact h
    · exact absurd h hodd
  obtain ⟨j, hj⟩ := hev
  have hj2 : i = 2*j := by omega
  rw [hj2] at hbad hprev
  have hQle : Q f (2*j) ≤ 2*(j:ℝ) := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp [Q]
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j-1, by omega⟩
      have hg := hprev (2*j'+1) (by omega)
      have hle := hg.2.2 (show Odd (2*j'+1) by exact ⟨j', by ring⟩)
      have hcast : ((2*j'+1 : ℕ) : ℝ) + 1 = 2*((j':ℝ)+1) := by push_cast; ring
      rw [hcast] at hle
      push_cast
      exact hle
  have hP2 : P f (2*j) = ∑ i' ∈ Finset.range j, seqMove f (2*i'+1) := by
    rw [P_two_mul]
    have h0 : (∑ i' ∈ Finset.range j, seqMove f (2*i')) = 0 := by
      apply Finset.sum_eq_zero
      intro i' _
      exact hf i'
    rw [h0, zero_add]
  have hQ2 : Q f (2*j) = ∑ i' ∈ Finset.range j, (seqMove f (2*i'+1))^2 := by
    rw [Q_two_mul]
    have h0 : (∑ i' ∈ Finset.range j, (seqMove f (2*i'))^2) = 0 := by
      apply Finset.sum_eq_zero
      intro i' _
      rw [hf i']
      ring
    rw [h0, zero_add]
  have hPnn : 0 ≤ P f (2*j) := by
    rw [hP2]
    exact Finset.sum_nonneg (fun i' hi' => (hprev (2*i'+1) (by
      have := Finset.mem_range.mp hi'; omega)).1)
  have hCs : (P f (2*j))^2 ≤ (j:ℝ) * Q f (2*j) := by
    rw [hP2, hQ2]
    exact sq_sum_range_le _ j
  have hPle : P f (2*j) ≤ Real.sqrt 2 * (j:ℝ) := by
    have hstep : (P f (2*j))^2 ≤ (j:ℝ) * (2*(j:ℝ)) := by
      nlinarith [hCs, hQle, Nat.cast_nonneg (α := ℝ) j]
    have h1 : (P f (2*j))^2 ≤ (Real.sqrt 2*(j:ℝ))^2 := by
      have hs := sqrt2_sq
      nlinarith [hstep]
    rw [sq_le_sq] at h1
    rwa [abs_of_nonneg hPnn, abs_of_nonneg (by nlinarith [sqrt2_nonneg])] at h1
  have hPle2 : P f (2*j) ≤ c*(2*(j:ℝ)+1) := by
    have h2 : Real.sqrt 2*(j:ℝ) ≤ c*(2*(j:ℝ)+1) := by nlinarith [sqrt2_nonneg]
    linarith
  have hgood : Good c f (2*j) := by
    have ha0 : 0 ≤ seqMove f (2*j) := by
      have h := hf j; linarith
    refine ⟨ha0, ?_, ?_⟩
    · intro _
      have hP1 : P f (2*j+1) = P f (2*j) + seqMove f (2*j) := P_succ f (2*j)
      have hcast : (((2*j : ℕ)) : ℝ) + 1 = 2*(j:ℝ)+1 := by push_cast; ring
      rw [hcast, hP1, hf j, add_zero]
      exact hPle2
    · intro hod
      obtain ⟨r, hr⟩ := hod
      omega
  exact hbad hgood

end Submission.Obl.Root
