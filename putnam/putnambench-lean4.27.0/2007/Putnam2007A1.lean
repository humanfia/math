import Mathlib

noncomputable section

private def putnam_2007_a1_f (a t : ℝ) : ℝ :=
  a * t ^ 2 + a * t + 1 / 24

private lemma putnam_2007_a1_deriv_f (a x : ℝ) :
    deriv (putnam_2007_a1_f a) x = a * (2 * x + 1) := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_id x).pow 2
  have hquad : HasDerivAt (fun t : ℝ => a * t ^ 2) (a * (2 * x)) x := by
    simpa [mul_assoc] using hsq.const_mul a
  have hlin : HasDerivAt (fun t : ℝ => a * t) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ) / 24) 0 x :=
    hasDerivAt_const x (1 / 24 : ℝ)
  have hsum : HasDerivAt (fun t : ℝ => a * t ^ 2 + a * t + 1 / 24)
      (a * (2 * x + 1)) x := by
    convert (hquad.add hlin).add hconst using 1
    ring
  change deriv (fun t : ℝ => a * t ^ 2 + a * t + 1 / 24) x = a * (2 * x + 1)
  exact hsum.deriv

abbrev putnam_2007_a1_solution : Set ℝ :=
  {2 / 3, 3 / 2, (13 + Real.sqrt 601) / 12, (13 - Real.sqrt 601) / 12}
-- {2 / 3, 3 / 2, (13 + √601) / 12, (13 - √601) / 12}

private lemma putnam_2007_a1_mem_solution_iff (a : ℝ) :
    a ∈ putnam_2007_a1_solution ↔
      6 * a ^ 2 - 13 * a + 6 = 0 ∨ 6 * a ^ 2 - 13 * a - 18 = 0 := by
  constructor
  · intro h
    simp [putnam_2007_a1_solution] at h
    rcases h with h | h | h | h
    · left
      subst a
      norm_num
    · left
      subst a
      norm_num
    · right
      subst a
      have hr : (Real.sqrt 601) ^ 2 = (601 : ℝ) := Real.sq_sqrt (by norm_num)
      nlinarith
    · right
      subst a
      have hr : (Real.sqrt 601) ^ 2 = (601 : ℝ) := Real.sq_sqrt (by norm_num)
      nlinarith
  · intro h
    simp [putnam_2007_a1_solution]
    rcases h with h | h
    · have hfac : (3 * a - 2) * (2 * a - 3) = 0 := by
        nlinarith
      rcases mul_eq_zero.mp hfac with hzero | hzero
      · left
        linarith
      · right
        left
        linarith
    · let r : ℝ := Real.sqrt 601
      have hr : r ^ 2 = 601 := by
        dsimp [r]
        exact Real.sq_sqrt (by norm_num)
      have hfac : (a - (13 + r) / 12) * (a - (13 - r) / 12) = 0 := by
        nlinarith
      rcases mul_eq_zero.mp hfac with hzero | hzero
      · right
        right
        left
        dsimp [r] at hzero ⊢
        linarith
      · right
        right
        right
        dsimp [r] at hzero ⊢
        linarith

private lemma putnam_2007_a1_fixed_quad {a x : ℝ}
    (hfix : putnam_2007_a1_f a x = x)
    (hder : (a * (2 * x + 1)) * (a * (2 * x + 1)) = 1) :
    6 * a ^ 2 - 13 * a + 6 = 0 ∨ 6 * a ^ 2 - 13 * a - 18 = 0 := by
  have hsq : (a * (2 * x + 1)) ^ 2 = 1 := by
    nlinarith
  rcases sq_eq_one_iff.mp hsq with hpos | hneg
  · left
    dsimp [putnam_2007_a1_f] at hfix
    nlinarith
  · right
    dsimp [putnam_2007_a1_f] at hfix
    nlinarith

private lemma putnam_2007_a1_exists_pos_of_quad {a : ℝ}
    (h : 6 * a ^ 2 - 13 * a + 6 = 0) :
    ∃ x, putnam_2007_a1_f a x = x ∧ a * (2 * x + 1) = 1 := by
  have ha0 : a ≠ 0 := by
    intro ha
    subst a
    norm_num at h
  refine ⟨(1 / a - 1) / 2, ?_, ?_⟩
  · dsimp [putnam_2007_a1_f]
    field_simp [ha0]
    nlinarith
  · field_simp [ha0]
    ring

private lemma putnam_2007_a1_exists_neg_of_quad {a : ℝ}
    (h : 6 * a ^ 2 - 13 * a - 18 = 0) :
    ∃ x, putnam_2007_a1_f a x = x ∧ a * (2 * x + 1) = -1 := by
  have ha0 : a ≠ 0 := by
    intro ha
    subst a
    norm_num at h
  refine ⟨((-1) / a - 1) / 2, ?_, ?_⟩
  · dsimp [putnam_2007_a1_f]
    field_simp [ha0]
    nlinarith
  · field_simp [ha0]
    ring

private lemma putnam_2007_a1_tangent_iff (a : ℝ) :
    (∃ x y, putnam_2007_a1_f a x = y ∧ putnam_2007_a1_f a y = x ∧
      deriv (putnam_2007_a1_f a) x * deriv (putnam_2007_a1_f a) y = 1) ↔
      6 * a ^ 2 - 13 * a + 6 = 0 ∨ 6 * a ^ 2 - 13 * a - 18 = 0 := by
  constructor
  · rintro ⟨x, y, hxy, hyx, hder⟩
    rw [putnam_2007_a1_deriv_f a x, putnam_2007_a1_deriv_f a y] at hder
    have hy_eq : y = x := by
      have hdiff : (y - x) * (1 + a * (x + y + 1)) = 0 := by
        dsimp [putnam_2007_a1_f] at hxy hyx ⊢
        nlinarith
      rcases mul_eq_zero.mp hdiff with hsame | hsum
      · linarith
      · have hsame : y - x = 0 := by
          have ha0 : a ≠ 0 := by
            intro ha
            subst a
            norm_num at hsum
          have hsquare : a ^ 2 * (x - y) ^ 2 = 0 := by
            nlinarith
          have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
          have hxy_sq : (x - y) ^ 2 = 0 := (mul_eq_zero.mp hsquare).resolve_left ha2
          have hxy_zero : x - y = 0 := sq_eq_zero_iff.mp hxy_sq
          linarith
        linarith
    have hfix : putnam_2007_a1_f a x = x := by
      rw [hxy, hy_eq]
    have hder_same : (a * (2 * x + 1)) * (a * (2 * x + 1)) = 1 := by
      rw [hy_eq] at hder
      exact hder
    exact putnam_2007_a1_fixed_quad hfix hder_same
  · intro h
    rcases h with hquad | hquad
    · rcases putnam_2007_a1_exists_pos_of_quad hquad with ⟨x, hfix, hsign⟩
      refine ⟨x, x, hfix, hfix, ?_⟩
      rw [putnam_2007_a1_deriv_f a x]
      nlinarith
    · rcases putnam_2007_a1_exists_neg_of_quad hquad with ⟨x, hfix, hsign⟩
      refine ⟨x, x, hfix, hfix, ?_⟩
      rw [putnam_2007_a1_deriv_f a x]
      nlinarith

/--
Find all values of $\alpha$ for which the curves $y = \alpha*x^2 + \alpha*x + 1/24$ and $x = \alpha*y^2 + \alpha*y + 1/24$ are tangent to each other.
-/
theorem putnam_2007_a1
    (P : (ℝ → ℝ) → Prop)
    (P_def : ∀ f, P f ↔ ∃ x y, f x = y ∧ f y = x ∧ deriv f x * deriv f y = 1)
    (α : ℝ) :
    P (fun t ↦ α * t ^ 2 + α * t + 1 / 24) ↔ α ∈ putnam_2007_a1_solution :=
by
  rw [P_def]
  change (∃ x y, putnam_2007_a1_f α x = y ∧ putnam_2007_a1_f α y = x ∧
      deriv (putnam_2007_a1_f α) x * deriv (putnam_2007_a1_f α) y = 1) ↔
    α ∈ putnam_2007_a1_solution
  rw [putnam_2007_a1_tangent_iff, putnam_2007_a1_mem_solution_iff]
