import Mathlib

open Topology Filter Set Polynomial Function

abbrev putnam_1981_a5_solution : Prop := True
-- True

private lemma putnam_1981_a5_factor (P : Polynomial ℝ) :
    (X^2 + 1) * P * derivative P + X * (P^2 + (derivative P)^2) =
      (X * P + derivative P) * (P + X * derivative P) := by
  ring

private lemma putnam_1981_a5_ncard_ge_neg_one (s : Set ℝ) :
    (-1 : ℝ) ≤ (s.ncard : ℝ) := by
  have hnonneg : (0 : ℝ) ≤ (s.ncard : ℝ) := by
    positivity
  linarith

private lemma putnam_1981_a5_left_factor_ne_zero {P : Polynomial ℝ} (hP : P ≠ 0) :
    X * P + derivative P ≠ 0 := by
  classical
  let d := P.natDegree
  have hlc : P.coeff d ≠ 0 := by
    change P.leadingCoeff ≠ 0
    exact leadingCoeff_ne_zero.mpr hP
  have hcoeff :
      (X * P + derivative P).coeff (d + 1) = P.coeff d := by
    rw [coeff_add, coeff_X_mul, coeff_derivative]
    have hzero : P.coeff ((d + 1) + 1) = 0 := by
      exact coeff_eq_zero_of_natDegree_lt (by simp [d])
    rw [hzero, zero_mul, add_zero]
  intro hzero
  have h := congrArg (fun R : Polynomial ℝ => R.coeff (d + 1)) hzero
  change (X * P + derivative P).coeff (d + 1) = (0 : Polynomial ℝ).coeff (d + 1) at h
  rw [hcoeff, coeff_zero] at h
  exact hlc h

private lemma putnam_1981_a5_right_factor_ne_zero {P : Polynomial ℝ} (hP : P ≠ 0) :
    P + X * derivative P ≠ 0 := by
  classical
  let d := P.natDegree
  have hlc : P.coeff d ≠ 0 := by
    change P.leadingCoeff ≠ 0
    exact leadingCoeff_ne_zero.mpr hP
  have hcoeff_ne : (P + X * derivative P).coeff d ≠ 0 := by
    by_cases hd : d = 0
    · rw [hd, coeff_add, coeff_X_mul_zero, add_zero]
      simpa [hd] using hlc
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
      have hsucc : d - 1 + 1 = d := Nat.succ_pred_eq_of_pos hdpos
      have hcastsucc : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
        exact_mod_cast hsucc
      have hcoeff :
          (P + X * derivative P).coeff d =
            P.coeff d + P.coeff d * (d : ℝ) := by
        conv_lhs => rw [← hsucc]
        rw [coeff_add, coeff_X_mul, coeff_derivative, hsucc]
        rw [hcastsucc]
      rw [hcoeff]
      have hfac : P.coeff d + P.coeff d * (d : ℝ) =
          P.coeff d * ((d : ℝ) + 1) := by
        ring
      rw [hfac]
      exact mul_ne_zero hlc (by positivity)
  intro hzero
  apply hcoeff_ne
  have h := congrArg (fun R : Polynomial ℝ => R.coeff d) hzero
  change (P + X * derivative P).coeff d = (0 : Polynomial ℝ).coeff d at h
  simpa using h

private lemma putnam_1981_a5_left_factor_root_between
    (P : Polynomial ℝ) {x y : ℝ} (hxy : x < y)
    (hx : P.eval x = 0) (hy : P.eval y = 0) :
    ∃ z, x < z ∧ z < y ∧ (X * P + derivative P).eval z = 0 := by
  classical
  let f : ℝ → ℝ := fun t => Real.exp (t ^ 2 / 2) * P.eval t
  have hcont : ContinuousOn f (Icc x y) := by
    dsimp [f]
    fun_prop
  have hend : f x = f y := by
    simp [f, hx, hy]
  have hderiv :
      ∀ t ∈ Ioo x y,
        HasDerivAt f
          (Real.exp (t ^ 2 / 2) * ((X * P + derivative P).eval t)) t := by
    intro t _ht
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id t).pow 2
    have hquad : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
      convert hsq.div_const 2 using 1
      ring
    have hexp :
        HasDerivAt (fun u : ℝ => Real.exp (u ^ 2 / 2))
          (Real.exp (t ^ 2 / 2) * t) t := by
      simpa using hquad.exp
    have hpoly : HasDerivAt (fun u : ℝ => P.eval u) ((derivative P).eval t) t :=
      P.hasDerivAt t
    have hmul := hexp.mul hpoly
    dsimp [f] at hmul ⊢
    convert hmul using 1
    · simp [eval_add, eval_mul, eval_X]
      ring
  rcases exists_hasDerivAt_eq_zero hxy hcont hend hderiv with ⟨z, hz, hzderiv⟩
  refine ⟨z, hz.1, hz.2, ?_⟩
  exact (mul_eq_zero.mp hzderiv).resolve_left (Real.exp_ne_zero _)

private lemma putnam_1981_a5_main (P : Polynomial ℝ) :
    ({x : ℝ |
        ((X^2 + 1) * P * derivative P + X * (P^2 + (derivative P)^2)).eval x = 0}.ncard : ℝ)
      ≥ 2 * (({x ∈ Ioi (1 : ℝ) | P.eval x = 0}.ncard : ℝ)) - 1 := by
  classical
  let q : Polynomial ℝ :=
    (X^2 + 1) * P * derivative P + X * (P^2 + (derivative P)^2)
  by_cases hP : P = 0
  · have hrootsP : {x ∈ Ioi (1 : ℝ) | P.eval x = 0} = Ioi (1 : ℝ) := by
      ext x
      simp [hP]
    have hnrootsP : {x ∈ Ioi (1 : ℝ) | P.eval x = 0}.ncard = 0 := by
      rw [hrootsP]
      exact Set.Infinite.ncard (Ioi_infinite (1 : ℝ))
    rw [hnrootsP]
    have hle : (-1 : ℝ) ≤
        ({x : ℝ |
          ((X^2 + 1) * P * derivative P + X * (P^2 + (derivative P)^2)).eval x = 0}.ncard : ℝ) :=
      putnam_1981_a5_ncard_ge_neg_one _
    norm_num at hle ⊢
    exact hle
  · let A : Polynomial ℝ := X * P + derivative P
    let B : Polynomial ℝ := P + X * derivative P
    have hA0 : A ≠ 0 := by
      dsimp [A]
      exact putnam_1981_a5_left_factor_ne_zero hP
    have hB0 : B ≠ 0 := by
      dsimp [B]
      exact putnam_1981_a5_right_factor_ne_zero hP
    have hfactor : q = A * B := by
      dsimp [q, A, B]
      exact putnam_1981_a5_factor P
    have hq0 : q ≠ 0 := by
      rw [hfactor]
      exact mul_ne_zero hA0 hB0
    let S : Finset ℝ := P.roots.toFinset.filter fun x => 1 < x
    have hSset : {x ∈ Ioi (1 : ℝ) | P.eval x = 0} = (S : Set ℝ) := by
      ext x
      simp [S, mem_roots hP, IsRoot, and_comm]
    have hnS : {x ∈ Ioi (1 : ℝ) | P.eval x = 0}.ncard = S.card := by
      rw [hSset]
      exact Set.ncard_coe_finset S
    by_cases hScard : S.card = 0
    · rw [hnS, hScard]
      have hle : (-1 : ℝ) ≤
          ({x : ℝ |
            ((X^2 + 1) * P * derivative P + X * (P^2 + (derivative P)^2)).eval x = 0}.ncard : ℝ) :=
        putnam_1981_a5_ncard_ge_neg_one _
      norm_num at hle ⊢
      exact hle
    · have hScard_pos : 0 < S.card := Nat.pos_of_ne_zero hScard
      have hXP0 : X * P ≠ 0 := mul_ne_zero X_ne_zero hP
      let T : Finset ℝ := B.roots.toFinset \ (X * P).roots.toFinset
      let U : Finset ℝ := (A.roots.toFinset.filter fun x => 1 < x) \ S
      have hzero_not_mem_S : (0 : ℝ) ∉ S := by
        simp [S]
      have hinsert_subset : insert (0 : ℝ) S ⊆ (X * P).roots.toFinset := by
        intro x hx
        rw [Finset.mem_insert] at hx
        apply Multiset.mem_toFinset.mpr
        rw [mem_roots hXP0, IsRoot]
        rcases hx with rfl | hxS
        · simp
        · have hxPmem : x ∈ P.roots.toFinset := (Finset.mem_filter.mp hxS).1
          have hxPzero : P.eval x = 0 := by
            have hxroot : x ∈ P.roots := Multiset.mem_toFinset.mp hxPmem
            simpa [IsRoot] using (isRoot_of_mem_roots hxroot)
          simp [hxPzero]
      have hXP_card_lower : S.card + 1 ≤ (X * P).roots.toFinset.card := by
        have hcard : (insert (0 : ℝ) S).card = S.card + 1 := by
          simp [hzero_not_mem_S]
        have hle := Finset.card_le_card hinsert_subset
        rw [hcard] at hle
        exact hle
      have hB_deriv : derivative (X * P) = B := by
        dsimp [B]
        rw [derivative_mul, derivative_X]
        ring
      have hrolle_B :
          (X * P).roots.toFinset.card ≤ T.card + 1 := by
        have hrolle :=
          card_roots_toFinset_le_card_roots_derivative_diff_roots_succ (X * P)
        rw [hB_deriv] at hrolle
        simpa [T] using hrolle
      have hT_card : S.card ≤ T.card := by
        have hle : S.card + 1 ≤ T.card + 1 := hXP_card_lower.trans hrolle_B
        omega
      have hU_interleaved : S.card ≤ U.card + 1 := by
        dsimp [U]
        refine Finset.card_le_diff_of_interleaved ?_
        intro x hx y hy hxy _hbetween
        have hxPmem : x ∈ P.roots.toFinset := (Finset.mem_filter.mp hx).1
        have hyPmem : y ∈ P.roots.toFinset := (Finset.mem_filter.mp hy).1
        have hxPzero : P.eval x = 0 := by
          have hxroot : x ∈ P.roots := Multiset.mem_toFinset.mp hxPmem
          simpa [IsRoot] using (isRoot_of_mem_roots hxroot)
        have hyPzero : P.eval y = 0 := by
          have hyroot : y ∈ P.roots := Multiset.mem_toFinset.mp hyPmem
          simpa [IsRoot] using (isRoot_of_mem_roots hyroot)
        rcases putnam_1981_a5_left_factor_root_between P hxy hxPzero hyPzero with
          ⟨z, hxz, hzy, hzA⟩
        refine ⟨z, ?_, hxz, hzy⟩
        have hzAroot : z ∈ A.roots.toFinset := by
          apply Multiset.mem_toFinset.mpr
          rw [mem_roots hA0, IsRoot]
          simpa [A] using hzA
        have hzgt1 : 1 < z :=
          lt_trans (Finset.mem_filter.mp hx).2 hxz
        exact Finset.mem_filter.mpr ⟨hzAroot, hzgt1⟩
      have hU_card : S.card - 1 ≤ U.card := by
        omega
      have hdisj : Disjoint T U := by
        rw [Finset.disjoint_left]
        intro x hxT hxU
        have hxBmem : x ∈ B.roots.toFinset := (Finset.mem_sdiff.mp hxT).1
        have hxnotXP : x ∉ (X * P).roots.toFinset := (Finset.mem_sdiff.mp hxT).2
        have hxUfilter :
            x ∈ A.roots.toFinset.filter (fun x => 1 < x) :=
          (Finset.mem_sdiff.mp hxU).1
        have hxAmem : x ∈ A.roots.toFinset := (Finset.mem_filter.mp hxUfilter).1
        have hxgt1 : 1 < x := (Finset.mem_filter.mp hxUfilter).2
        have hxBzero : B.eval x = 0 := by
          have hxroot : x ∈ B.roots := Multiset.mem_toFinset.mp hxBmem
          simpa [IsRoot] using (isRoot_of_mem_roots hxroot)
        have hxAzero : A.eval x = 0 := by
          have hxroot : x ∈ A.roots := Multiset.mem_toFinset.mp hxAmem
          simpa [IsRoot] using (isRoot_of_mem_roots hxroot)
        have hxPne : P.eval x ≠ 0 := by
          intro hxPzero
          apply hxnotXP
          apply Multiset.mem_toFinset.mpr
          rw [mem_roots hXP0, IsRoot]
          simp [hxPzero]
        have hAeq : x * P.eval x + (derivative P).eval x = 0 := by
          simpa [A, eval_add, eval_mul, eval_X] using hxAzero
        have hBeq : P.eval x + x * (derivative P).eval x = 0 := by
          simpa [B, eval_add, eval_mul, eval_X] using hxBzero
        have hcomb : (1 - x ^ 2) * P.eval x = 0 := by
          calc
            (1 - x ^ 2) * P.eval x =
                (P.eval x + x * (derivative P).eval x) -
                  x * (x * P.eval x + (derivative P).eval x) := by
              ring
            _ = 0 := by
              rw [hBeq, hAeq]
              ring
        have hxone : 1 - x ^ 2 = 0 := (mul_eq_zero.mp hcomb).resolve_right hxPne
        nlinarith
      have hUnion_subset :
          ((T ∪ U : Finset ℝ) : Set ℝ) ⊆ {x : ℝ | q.eval x = 0} := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_union] at hx
        have hqeval : q.eval x = A.eval x * B.eval x := by
          rw [hfactor]
          simp [eval_mul]
        rcases hx with hxT | hxU
        · have hxBmem : x ∈ B.roots.toFinset := (Finset.mem_sdiff.mp hxT).1
          have hxBzero : B.eval x = 0 := by
            have hxroot : x ∈ B.roots := Multiset.mem_toFinset.mp hxBmem
            simpa [IsRoot] using (isRoot_of_mem_roots hxroot)
          show q.eval x = 0
          rw [hqeval, hxBzero, mul_zero]
        · have hxUfilter :
              x ∈ A.roots.toFinset.filter (fun x => 1 < x) :=
            (Finset.mem_sdiff.mp hxU).1
          have hxAmem : x ∈ A.roots.toFinset := (Finset.mem_filter.mp hxUfilter).1
          have hxAzero : A.eval x = 0 := by
            have hxroot : x ∈ A.roots := Multiset.mem_toFinset.mp hxAmem
            simpa [IsRoot] using (isRoot_of_mem_roots hxroot)
          show q.eval x = 0
          rw [hqeval, hxAzero, zero_mul]
      have hq_finite : {x : ℝ | q.eval x = 0}.Finite := by
        simpa [IsRoot] using (finite_setOf_isRoot (p := q) hq0)
      have hUnion_card_le :
          (T ∪ U).card ≤ {x : ℝ | q.eval x = 0}.ncard := by
        calc
          (T ∪ U).card = (((T ∪ U : Finset ℝ) : Set ℝ).ncard) := by
            exact (Set.ncard_coe_finset (T ∪ U)).symm
          _ ≤ {x : ℝ | q.eval x = 0}.ncard :=
            Set.ncard_le_ncard hUnion_subset hq_finite
      have hUnion_lower : 2 * S.card - 1 ≤ (T ∪ U).card := by
        rw [Finset.card_union_of_disjoint hdisj]
        omega
      have hnat :
          2 * S.card - 1 ≤ {x : ℝ | q.eval x = 0}.ncard :=
        hUnion_lower.trans hUnion_card_le
      rw [hnS]
      have hreal :
          ((2 * S.card - 1 : ℕ) : ℝ) ≤
            ({x : ℝ | q.eval x = 0}.ncard : ℝ) := by
        exact_mod_cast hnat
      have hcast :
          ((2 * S.card - 1 : ℕ) : ℝ) =
            2 * (S.card : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * S.card)]
        norm_num
      have hqset :
          {x : ℝ | q.eval x = 0} =
            {x : ℝ |
              ((X^2 + 1) * P * derivative P + X * (P^2 + (derivative P)^2)).eval x = 0} := by
        rfl
      rw [← hqset]
      linarith

/--
Let $P(x)$ be a polynomial with real coefficients; let $$Q(x) = (x^2 + 1)P(x)P'(x) + x((P(x))^2 + (P'(x))^2).$$
Given that $P$ has $n$ distinct real roots all greater than $1$, prove or disprove that $Q$ must have at least $2n - 1$ distinct real roots.
-/
theorem putnam_1981_a5
(Q : Polynomial ℝ → Polynomial ℝ)
(hQ : Q = fun P : Polynomial ℝ => (X^2 + 1)*P*(derivative P) + X*(P^2 + (derivative P)^2))
(n : Polynomial ℝ → ℝ)
(hn : n = fun P : Polynomial ℝ => ({x ∈ Ioi 1 | P.eval x = 0}.ncard : ℝ))
: (∀ P : Polynomial ℝ, {x : ℝ | (Q P).eval x = 0}.ncard ≥ 2*(n P) - 1) ↔ putnam_1981_a5_solution :=
by
  rw [putnam_1981_a5_solution]
  constructor
  · intro _h
    trivial
  · intro _h P
    rw [hQ, hn]
    simpa using putnam_1981_a5_main P
