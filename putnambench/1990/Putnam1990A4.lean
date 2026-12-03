import Mathlib

open Filter Topology Nat

local notation "E" => EuclideanSpace ℝ (Fin 2)

noncomputable abbrev putnam_1990_a4_solution : ℕ := 3
-- 3

noncomputable def putnam_1990_a4_xaxis (a : ℝ) : E :=
  EuclideanSpace.single 0 a

noncomputable def putnam_1990_a4_rot90 (v : E) : E :=
  EuclideanSpace.single 0 (-(v 1)) + EuclideanSpace.single 1 (v 0)

lemma putnam_1990_a4_xaxis_dist_sq (a : ℝ) (Q : E) :
    dist (putnam_1990_a4_xaxis a) Q ^ 2 = (Q 0 - a) ^ 2 + (Q 1) ^ 2 := by
  rw [dist_eq_norm]
  rw [sq]
  rw [← sq]
  rw [EuclideanSpace.norm_sq_eq]
  simp [putnam_1990_a4_xaxis, EuclideanSpace.single_apply, Fin.sum_univ_two,
    sub_eq_add_neg, add_comm, pow_two]
  ring

lemma putnam_1990_a4_inner_rot90 (v : E) :
    inner ℝ v (putnam_1990_a4_rot90 v) = 0 := by
  simp [putnam_1990_a4_rot90, PiLp.inner_apply, Fin.sum_univ_two]
  ring

lemma putnam_1990_a4_norm_rot90 (v : E) :
    ‖putnam_1990_a4_rot90 v‖ = ‖v‖ := by
  apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)|>.mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [putnam_1990_a4_rot90, Fin.sum_univ_two, pow_two]
  ring

lemma putnam_1990_a4_rat_sq_ne_of_irr_sqrt {m : ℝ} (hm : Irrational (Real.sqrt m))
    (q : ℚ) : (q : ℝ) ^ 2 ≠ m := by
  intro h
  have hq : Real.sqrt m = |(q : ℝ)| := by
    rw [← h, Real.sqrt_sq_eq_abs]
  rcases abs_choice (q : ℝ) with hp | hn
  · exact hm.ne_rat q (by rw [hq, hp])
  · exact hm.ne_rat (-q) (by rw [hq, hn, Rat.cast_neg])

lemma putnam_1990_a4_rat_sq_ne_three (q : ℚ) : (q : ℝ) ^ 2 ≠ 3 := by
  exact putnam_1990_a4_rat_sq_ne_of_irr_sqrt (by norm_num) q

lemma putnam_1990_a4_rat_sq_ne_six (q : ℚ) : (q : ℝ) ^ 2 ≠ 6 := by
  exact putnam_1990_a4_rat_sq_ne_of_irr_sqrt (by norm_num) q

lemma putnam_1990_a4_sqrt23_expr_ne_rat (q r : ℚ) :
    (Real.sqrt 2 + Real.sqrt 3) ^ 2 -
        2 * (q : ℝ) * (Real.sqrt 2 + Real.sqrt 3) ≠ (r : ℝ) := by
  intro h
  let c : ℚ := (r - 5) / 2
  have hmain :
      Real.sqrt 2 * Real.sqrt 3 - (q : ℝ) * Real.sqrt 2 -
          (q : ℝ) * Real.sqrt 3 = (c : ℝ) := by
    have h2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
      rw [Real.sq_sqrt]
      norm_num
    have h3 : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by
      rw [Real.sq_sqrt]
      norm_num
    have hc : (c : ℝ) = ((r : ℝ) - 5) / 2 := by norm_num [c]
    nlinarith [h, h2, h3]
  have hsquare :
      (2 * (q : ℝ) * ((c : ℝ) + 3)) * Real.sqrt 2 =
        (6 : ℝ) + (q : ℝ) ^ 2 - (c : ℝ) ^ 2 := by
    have h2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
      rw [Real.sq_sqrt]
      norm_num
    have h3 : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by
      rw [Real.sq_sqrt]
      norm_num
    have hsq :
        ((c : ℝ) + (q : ℝ) * Real.sqrt 2) ^ 2 =
          (Real.sqrt 3 * (Real.sqrt 2 - (q : ℝ))) ^ 2 := by
      rw [← hmain]
      ring
    ring_nf at hsq
    rw [h2, h3] at hsq
    ring_nf at hsq ⊢
    linarith
  by_cases hA : (2 * (q : ℝ) * ((c : ℝ) + 3)) = 0
  · have hB : (6 : ℝ) + (q : ℝ) ^ 2 - (c : ℝ) ^ 2 = 0 := by
      rw [← hsquare, hA, zero_mul]
    have hcases : q = 0 ∨ c = -3 := by
      have hprod : (q : ℝ) * ((c : ℝ) + 3) = 0 := by nlinarith [hA]
      rcases mul_eq_zero.mp hprod with hq | hc
      · left
        exact Rat.cast_injective (by simpa using hq)
      · right
        have hc0 : (c : ℝ) = ((-3 : ℚ) : ℝ) := by
          norm_num
          linarith
        exact Rat.cast_injective hc0
    rcases hcases with hq | hc
    · have hqR : (q : ℝ) = 0 := by exact_mod_cast hq
      have hc2 : (c : ℝ) ^ 2 = 6 := by nlinarith [hB, hqR]
      exact putnam_1990_a4_rat_sq_ne_six c hc2
    · have hcR : (c : ℝ) = -3 := by exact_mod_cast hc
      have hq2 : (q : ℝ) ^ 2 = 3 := by nlinarith [hB, hcR]
      exact putnam_1990_a4_rat_sq_ne_three q hq2
  · have hden : 2 * (q : ℝ) * ((c : ℝ) + 3) ≠ 0 := hA
    have hden' : (q : ℝ) * ((c : ℝ) + 3) ≠ 0 := by
      intro hz
      apply hden
      nlinarith
    have hs2rat :
        Real.sqrt 2 =
          ((6 : ℝ) + (q : ℝ) ^ 2 - (c : ℝ) ^ 2) /
            (2 * (q : ℝ) * ((c : ℝ) + 3)) := by
      calc
        Real.sqrt 2 =
            ((2 * (q : ℝ) * ((c : ℝ) + 3)) * Real.sqrt 2) /
              (2 * (q : ℝ) * ((c : ℝ) + 3)) := by
          field_simp [hden, hden']
          rw [div_self hden']
        _ = ((6 : ℝ) + (q : ℝ) ^ 2 - (c : ℝ) ^ 2) /
              (2 * (q : ℝ) * ((c : ℝ) + 3)) := by
          rw [hsquare]
    have hs2irr : Irrational (Real.sqrt 2) := by norm_num
    let z : ℚ := (6 + q ^ 2 - c ^ 2) / (2 * q * (c + 3))
    have hz :
        (z : ℝ) =
          ((6 : ℝ) + (q : ℝ) ^ 2 - (c : ℝ) ^ 2) /
            (2 * (q : ℝ) * ((c : ℝ) + 3)) := by
      norm_num [z]
    exact hs2irr.ne_rat z (by rw [hs2rat, hz])

lemma putnam_1990_a4_dist_pair_point (A B : E) (hAB : A ≠ B) (N : ℕ)
    (hN : ‖B - A‖ / 2 < (N : ℝ)) :
    let d := ‖B - A‖
    let h := Real.sqrt ((N : ℝ) ^ 2 - (d / 2) ^ 2)
    let Q : E := A + (1 / 2 : ℝ) • (B - A) +
      (h / d) • putnam_1990_a4_rot90 (B - A)
    dist A Q = (N : ℝ) ∧ dist B Q = (N : ℝ) := by
  intro d h Q
  have hv_ne : B - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hAB)
  have hd_pos : 0 < d := by simpa [d] using norm_pos_iff.mpr hv_ne
  have hd_nonneg : 0 ≤ d := le_of_lt hd_pos
  have hd2_nonneg : 0 ≤ d / 2 := by positivity
  have hrad_pos : 0 < (N : ℝ) ^ 2 - (d / 2) ^ 2 := by
    have hs := (sq_lt_sq₀ hd2_nonneg (by positivity : 0 ≤ (N : ℝ))).2 hN
    nlinarith
  have hrad_nonneg : 0 ≤ (N : ℝ) ^ 2 - (d / 2) ^ 2 := le_of_lt hrad_pos
  have hh_nonneg : 0 ≤ h := by simp [h]
  have hscale_nonneg : 0 ≤ h / d := div_nonneg hh_nonneg hd_nonneg
  let w : E := (1 / 2 : ℝ) • (B - A) +
    (h / d) • putnam_1990_a4_rot90 (B - A)
  have hinner :
      inner ℝ ((1 / 2 : ℝ) • (B - A))
        ((h / d) • putnam_1990_a4_rot90 (B - A)) = 0 := by
    simp [inner_smul_left, inner_smul_right, putnam_1990_a4_inner_rot90]
  have hw_sq : ‖w‖ ^ 2 = (N : ℝ) ^ 2 := by
    have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_real hinner
    dsimp [w]
    rw [pow_two]
    rw [hnorm]
    rw [norm_smul, norm_smul, putnam_1990_a4_norm_rot90]
    have hhalf : ‖(1 / 2 : ℝ)‖ = (1 / 2 : ℝ) := by norm_num [Real.norm_eq_abs]
    have hscale : ‖h / d‖ = h / d := by
      rw [Real.norm_eq_abs, abs_of_nonneg hscale_nonneg]
    have hh_sq : h ^ 2 = (N : ℝ) ^ 2 - (d / 2) ^ 2 := by
      simpa [h] using Real.sq_sqrt hrad_nonneg
    rw [hhalf, hscale]
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    field_simp [hd_ne]
    nlinarith [hh_sq]
  have hw_norm : ‖w‖ = (N : ℝ) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    exact hw_sq
  constructor
  · rw [_root_.dist_comm, dist_eq_norm]
    have hsub : Q - A = w := by
      dsimp [Q, w]
      abel
    rw [hsub, hw_norm]
  · rw [_root_.dist_comm, dist_eq_norm]
    have hsub :
        Q - B = -((1 / 2 : ℝ) • (B - A)) +
          (h / d) • putnam_1990_a4_rot90 (B - A) := by
      dsimp [Q]
      module
    rw [hsub]
    have hinner' :
        inner ℝ (-((1 / 2 : ℝ) • (B - A)))
          ((h / d) • putnam_1990_a4_rot90 (B - A)) = 0 := by
      simp [inner_smul_left, inner_smul_right, putnam_1990_a4_inner_rot90]
    have hw2_sq :
        ‖-((1 / 2 : ℝ) • (B - A)) +
            (h / d) • putnam_1990_a4_rot90 (B - A)‖ ^ 2 = (N : ℝ) ^ 2 := by
      have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_real hinner'
      rw [pow_two]
      rw [hnorm]
      rw [norm_neg, norm_smul, norm_smul, putnam_1990_a4_norm_rot90]
      have hhalf : ‖(1 / 2 : ℝ)‖ = (1 / 2 : ℝ) := by norm_num [Real.norm_eq_abs]
      have hscale : ‖h / d‖ = h / d := by
        rw [Real.norm_eq_abs, abs_of_nonneg hscale_nonneg]
      have hh_sq : h ^ 2 = (N : ℝ) ^ 2 - (d / 2) ^ 2 := by
        simpa [h] using Real.sq_sqrt hrad_nonneg
      rw [hhalf, hscale]
      have hd_ne : d ≠ 0 := ne_of_gt hd_pos
      field_simp [hd_ne]
      nlinarith [hh_sq]
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    exact hw2_sq

lemma putnam_1990_a4_pair_has_rational_point (A B : E) :
    ∃ Q : E, ∀ P ∈ ({A, B} : Set E), ¬ Irrational (dist P Q) := by
  classical
  by_cases hAB : A = B
  · subst B
    refine ⟨A, ?_⟩
    intro P hP
    rcases hP with rfl | rfl <;> simp
  · obtain ⟨N, hN⟩ := exists_nat_gt (‖B - A‖ / 2)
    let d := ‖B - A‖
    let h := Real.sqrt ((N : ℝ) ^ 2 - (d / 2) ^ 2)
    let Q : E := A + (1 / 2 : ℝ) • (B - A) +
      (h / d) • putnam_1990_a4_rot90 (B - A)
    have hdist : dist A Q = (N : ℝ) ∧ dist B Q = (N : ℝ) := by
      simpa [d, h, Q] using putnam_1990_a4_dist_pair_point A B hAB N hN
    refine ⟨Q, ?_⟩
    intro P hP
    rcases hP with rfl | rfl
    · rw [hdist.1]
      exact N.not_irrational
    · rw [hdist.2]
      exact N.not_irrational

lemma putnam_1990_a4_small_set_has_rational_point {S : Set E} {n : ℕ}
    (hcard : S.encard = n) (hn : n < 3) :
    ∃ Q : E, ∀ P ∈ S, ¬ Irrational (dist P Q) := by
  classical
  interval_cases n
  · have hSempty : S = ∅ := by
      simpa using (Set.encard_eq_zero.mp hcard)
    refine ⟨0, ?_⟩
    intro P hP
    simp [hSempty] at hP
  · obtain ⟨A, hS⟩ := Set.encard_eq_one.mp hcard
    refine ⟨A, ?_⟩
    intro P hP
    have hPA : P = A := by simpa [hS] using hP
    subst P
    simp
  · obtain ⟨A, B, hAB, hS⟩ := Set.encard_eq_two.mp hcard
    obtain ⟨Q, hQ⟩ := putnam_1990_a4_pair_has_rational_point A B
    refine ⟨Q, ?_⟩
    intro P hP
    exact hQ P (by simpa [hS] using hP)

/--
Consider a paper punch that can be centered at any point of the plane and that, when operated, removes from the plane precisely those points whose distance from the center is irrational. How many punches are needed to remove every point?
-/
theorem putnam_1990_a4
: sInf {n : ℕ | ∃ S : Set (EuclideanSpace ℝ (Fin 2)), S.encard = n ∧ ∀ Q : EuclideanSpace ℝ (Fin 2), ∃ P ∈ S, Irrational (dist P Q)} = putnam_1990_a4_solution :=
by
  classical
  let T : Set ℕ :=
    {n : ℕ | ∃ S : Set E, S.encard = n ∧ ∀ Q : E, ∃ P ∈ S, Irrational (dist P Q)}
  change sInf T = putnam_1990_a4_solution
  have hupper : 3 ∈ T := by
    let a : ℝ := Real.sqrt 2 + Real.sqrt 3
    let S : Set E :=
      {putnam_1990_a4_xaxis 0, putnam_1990_a4_xaxis 1, putnam_1990_a4_xaxis a}
    have xaxis_inj : ∀ {u v : ℝ}, putnam_1990_a4_xaxis u = putnam_1990_a4_xaxis v → u = v := by
      intro u v h
      have := congrArg (fun p : E => p 0) h
      simpa [putnam_1990_a4_xaxis] using this
    have ha_pos : 0 < a := by
      dsimp [a]
      have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
      nlinarith
    have h1a_lt : (1 : ℝ) < a := by
      dsimp [a]
      have h2 : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
      have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
      nlinarith
    have h01 : putnam_1990_a4_xaxis 0 ≠ putnam_1990_a4_xaxis 1 := by
      intro h
      have := xaxis_inj h
      norm_num at this
    have h0a : putnam_1990_a4_xaxis 0 ≠ putnam_1990_a4_xaxis a := by
      intro h
      have := xaxis_inj h
      nlinarith
    have h1a : putnam_1990_a4_xaxis 1 ≠ putnam_1990_a4_xaxis a := by
      intro h
      have := xaxis_inj h
      nlinarith
    have hcard : S.encard = 3 := by
      exact Set.encard_eq_three.mpr
        ⟨putnam_1990_a4_xaxis 0, putnam_1990_a4_xaxis 1,
          putnam_1990_a4_xaxis a, h01, h0a, h1a, rfl⟩
    refine ⟨S, hcard, ?_⟩
    intro Q
    by_contra hnot
    push_neg at hnot
    have hnot0 : ¬ Irrational (dist (putnam_1990_a4_xaxis 0) Q) :=
      hnot (putnam_1990_a4_xaxis 0) (by simp [S])
    have hnot1 : ¬ Irrational (dist (putnam_1990_a4_xaxis 1) Q) :=
      hnot (putnam_1990_a4_xaxis 1) (by simp [S])
    have hnota : ¬ Irrational (dist (putnam_1990_a4_xaxis a) Q) :=
      hnot (putnam_1990_a4_xaxis a) (by simp [S])
    obtain ⟨r0, hr0⟩ := exists_rat_of_not_irrational hnot0
    obtain ⟨r1, hr1⟩ := exists_rat_of_not_irrational hnot1
    obtain ⟨ra, hra⟩ := exists_rat_of_not_irrational hnota
    let qx : ℚ := (r0 ^ 2 - r1 ^ 2 + 1) / 2
    have hx : Q 0 = (qx : ℝ) := by
      have hdist0 := putnam_1990_a4_xaxis_dist_sq 0 Q
      have hdist1 := putnam_1990_a4_xaxis_dist_sq 1 Q
      rw [hr0] at hdist0
      rw [hr1] at hdist1
      norm_num [qx] at hdist0 hdist1 ⊢
      nlinarith
    have hexpr :
        a ^ 2 - 2 * (qx : ℝ) * a = ((ra ^ 2 - r0 ^ 2 : ℚ) : ℝ) := by
      have hdist0 := putnam_1990_a4_xaxis_dist_sq 0 Q
      have hdista := putnam_1990_a4_xaxis_dist_sq a Q
      rw [hr0] at hdist0
      rw [hra] at hdista
      norm_num at hdist0 ⊢
      rw [hx] at hdist0 hdista
      nlinarith
    exact putnam_1990_a4_sqrt23_expr_ne_rat qx (ra ^ 2 - r0 ^ 2) (by simpa [a] using hexpr)
  have hge_member : ∀ {n : ℕ}, n ∈ T → 3 ≤ n := by
    intro n hn
    rcases hn with ⟨S, hcard, hcover⟩
    by_contra hlt
    have hnlt : n < 3 := by omega
    obtain ⟨Q, hQ⟩ := putnam_1990_a4_small_set_has_rational_point hcard hnlt
    rcases hcover Q with ⟨P, hPS, hirr⟩
    exact hQ P hPS hirr
  have hle : sInf T ≤ 3 := Nat.sInf_le hupper
  have hge : 3 ≤ sInf T := by
    exact hge_member (Nat.sInf_mem ⟨3, hupper⟩)
  exact le_antisymm hle hge
