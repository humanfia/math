import Mathlib

open Topology Filter Nat Function Polynomial MeasureTheory

noncomputable section

private def putnam_1992_b3_step (y x : ℝ) : ℝ := (x ^ 2 + y ^ 2) / 2

private def putnam_1992_b3_alpha (y : ℝ) : ℝ := 1 - Real.sqrt (1 - y ^ 2)

private def putnam_1992_b3_beta (y : ℝ) : ℝ := 1 + Real.sqrt (1 - y ^ 2)

private def putnam_1992_b3_region : Set (Fin 2 → ℝ) :=
  {p | |p 1| ≤ 1 ∧ |p 0| ≤ putnam_1992_b3_beta (p 1)}

private def putnam_1992_b3_pair_region : Set (ℝ × ℝ) :=
  {q | |q.2| ≤ 1 ∧ |q.1| ≤ putnam_1992_b3_beta q.2}

noncomputable abbrev putnam_1992_b3_solution : ℝ :=
  4 + Real.pi
-- 4 + Real.pi

private lemma putnam_1992_b3_alpha_mul_beta {y : ℝ} (hy : |y| ≤ 1) :
    putnam_1992_b3_alpha y * putnam_1992_b3_beta y = y ^ 2 := by
  have hnonneg : 0 ≤ 1 - y ^ 2 := by
    have hy2 : y ^ 2 ≤ (1 : ℝ) ^ 2 := by
      exact sq_le_sq.mpr (by simpa using hy)
    nlinarith
  unfold putnam_1992_b3_alpha putnam_1992_b3_beta
  ring_nf
  rw [Real.sq_sqrt hnonneg]
  ring

private lemma putnam_1992_b3_step_sub {y x : ℝ} (hy : |y| ≤ 1) :
    putnam_1992_b3_step y x - x =
      ((x - putnam_1992_b3_alpha y) * (x - putnam_1992_b3_beta y)) / 2 := by
  have hsum : putnam_1992_b3_alpha y + putnam_1992_b3_beta y = 2 := by
    unfold putnam_1992_b3_alpha putnam_1992_b3_beta
    ring
  have hprod : putnam_1992_b3_alpha y * putnam_1992_b3_beta y = y ^ 2 :=
    putnam_1992_b3_alpha_mul_beta hy
  calc
    putnam_1992_b3_step y x - x = (x ^ 2 - 2 * x + y ^ 2) / 2 := by
      unfold putnam_1992_b3_step
      ring
    _ = (x ^ 2 - x * (putnam_1992_b3_alpha y + putnam_1992_b3_beta y) +
          putnam_1992_b3_alpha y * putnam_1992_b3_beta y) / 2 := by
      rw [hsum, hprod]
      ring
    _ = ((x - putnam_1992_b3_alpha y) * (x - putnam_1992_b3_beta y)) / 2 := by
      ring

private lemma putnam_1992_b3_beta_fixed {y : ℝ} (hy : |y| ≤ 1) :
    putnam_1992_b3_step y (putnam_1992_b3_beta y) = putnam_1992_b3_beta y := by
  have h := putnam_1992_b3_step_sub (x := putnam_1992_b3_beta y) hy
  nlinarith

private lemma putnam_1992_b3_alpha_fixed {y : ℝ} (hy : |y| ≤ 1) :
    putnam_1992_b3_step y (putnam_1992_b3_alpha y) = putnam_1992_b3_alpha y := by
  have h := putnam_1992_b3_step_sub (x := putnam_1992_b3_alpha y) hy
  nlinarith

private lemma putnam_1992_b3_alpha_nonneg {y : ℝ} (hy : |y| ≤ 1) :
    0 ≤ putnam_1992_b3_alpha y := by
  have hnonneg : 0 ≤ 1 - y ^ 2 := by
    have hy2 : y ^ 2 ≤ (1 : ℝ) ^ 2 := by
      exact sq_le_sq.mpr (by simpa using hy)
    nlinarith
  have hsqr : Real.sqrt (1 - y ^ 2) ≤ 1 := by
    have hs := Real.sq_sqrt hnonneg
    nlinarith [sq_nonneg (Real.sqrt (1 - y ^ 2))]
  unfold putnam_1992_b3_alpha
  linarith

private lemma putnam_1992_b3_beta_nonneg {y : ℝ} :
    0 ≤ putnam_1992_b3_beta y := by
  unfold putnam_1992_b3_beta
  positivity

private lemma putnam_1992_b3_alpha_le_beta (y : ℝ) :
    putnam_1992_b3_alpha y ≤ putnam_1992_b3_beta y := by
  unfold putnam_1992_b3_alpha putnam_1992_b3_beta
  nlinarith [Real.sqrt_nonneg (1 - y ^ 2)]

private lemma putnam_1992_b3_step_le_beta {y x : ℝ}
    (hy : |y| ≤ 1) (hx : |x| ≤ putnam_1992_b3_beta y) :
    putnam_1992_b3_step y x ≤ putnam_1992_b3_beta y := by
  have hβnonneg : 0 ≤ putnam_1992_b3_beta y := putnam_1992_b3_beta_nonneg
  have hx2 : x ^ 2 ≤ (putnam_1992_b3_beta y) ^ 2 := by
    exact sq_le_sq.mpr (by simpa [abs_of_nonneg hβnonneg] using hx)
  have hfix : putnam_1992_b3_step y (putnam_1992_b3_beta y) =
      putnam_1992_b3_beta y := putnam_1992_b3_beta_fixed hy
  unfold putnam_1992_b3_step at hfix ⊢
  nlinarith

private lemma putnam_1992_b3_step_nonneg {y x : ℝ} :
    0 ≤ putnam_1992_b3_step y x := by
  unfold putnam_1992_b3_step
  positivity

private lemma putnam_1992_b3_step_mem_Icc_zero_alpha {y x : ℝ}
    (hy : |y| ≤ 1) (hx0 : 0 ≤ x) (hxα : x ≤ putnam_1992_b3_alpha y) :
    x ≤ putnam_1992_b3_step y x ∧
      putnam_1992_b3_step y x ≤ putnam_1992_b3_alpha y := by
  have hαβ : putnam_1992_b3_alpha y ≤ putnam_1992_b3_beta y :=
    putnam_1992_b3_alpha_le_beta y
  have hsub := putnam_1992_b3_step_sub (x := x) hy
  have hfixα : putnam_1992_b3_step y (putnam_1992_b3_alpha y) =
      putnam_1992_b3_alpha y := putnam_1992_b3_alpha_fixed hy
  constructor
  · have hprod_nonneg :
        0 ≤ (x - putnam_1992_b3_alpha y) * (x - putnam_1992_b3_beta y) := by
      nlinarith [sub_nonpos.mpr hxα, sub_nonpos.mpr (le_trans hxα hαβ)]
    nlinarith
  · unfold putnam_1992_b3_step at hfixα ⊢
    have hx2 : x ^ 2 ≤ (putnam_1992_b3_alpha y) ^ 2 := by
      nlinarith [sq_nonneg (putnam_1992_b3_alpha y - x)]
    nlinarith

private lemma putnam_1992_b3_step_mem_Icc_alpha_beta {y x : ℝ}
    (hy : |y| ≤ 1)
    (hxα : putnam_1992_b3_alpha y ≤ x) (hxβ : x ≤ putnam_1992_b3_beta y) :
    putnam_1992_b3_alpha y ≤ putnam_1992_b3_step y x ∧
      putnam_1992_b3_step y x ≤ x ∧
      putnam_1992_b3_step y x ≤ putnam_1992_b3_beta y := by
  have hαnonneg : 0 ≤ putnam_1992_b3_alpha y := putnam_1992_b3_alpha_nonneg hy
  have hx0 : 0 ≤ x := le_trans hαnonneg hxα
  have hβnonneg : 0 ≤ putnam_1992_b3_beta y := putnam_1992_b3_beta_nonneg
  have hsub := putnam_1992_b3_step_sub (x := x) hy
  have hfixα : putnam_1992_b3_step y (putnam_1992_b3_alpha y) =
      putnam_1992_b3_alpha y := putnam_1992_b3_alpha_fixed hy
  have hleβ : putnam_1992_b3_step y x ≤ putnam_1992_b3_beta y := by
    apply putnam_1992_b3_step_le_beta hy
    rw [abs_le]
    constructor
    · nlinarith [hβnonneg, hxβ]
    · exact hxβ
  constructor
  · unfold putnam_1992_b3_step at hfixα ⊢
    have hx2 : (putnam_1992_b3_alpha y) ^ 2 ≤ x ^ 2 := by
      nlinarith [sq_nonneg (x - putnam_1992_b3_alpha y)]
    nlinarith
  constructor
  · have hprod_nonpos :
        (x - putnam_1992_b3_alpha y) * (x - putnam_1992_b3_beta y) ≤ 0 := by
      nlinarith [sub_nonneg.mpr hxα, sub_nonpos.mpr hxβ]
    nlinarith
  · exact hleβ

private lemma putnam_1992_b3_exists_tendsto_of_mem_region {u : ℕ → ℝ} {x y : ℝ}
    (h0 : u 0 = x) (hrec : ∀ n, u (n + 1) = putnam_1992_b3_step y (u n))
    (hy : |y| ≤ 1) (hx : |x| ≤ putnam_1992_b3_beta y) :
    ∃ L, Tendsto u atTop (𝓝 L) := by
  let b : ℕ → ℝ := fun n => u (n + 1)
  have hbrec : ∀ n, b (n + 1) = putnam_1992_b3_step y (b n) := by
    intro n
    dsimp [b]
    simpa [Nat.add_assoc] using hrec (n + 1)
  have hb0 : b 0 = putnam_1992_b3_step y x := by
    dsimp [b]
    rw [hrec 0, h0]
  have hb0_nonneg : 0 ≤ b 0 := by
    rw [hb0]
    exact putnam_1992_b3_step_nonneg
  have hb0_le_beta : b 0 ≤ putnam_1992_b3_beta y := by
    rw [hb0]
    exact putnam_1992_b3_step_le_beta hy hx
  by_cases hcase : b 0 ≤ putnam_1992_b3_alpha y
  · have hinv : ∀ n, 0 ≤ b n ∧ b n ≤ putnam_1992_b3_alpha y := by
      intro n
      induction n with
      | zero => exact ⟨hb0_nonneg, hcase⟩
      | succ n ih =>
          rw [hbrec n]
          have hm := putnam_1992_b3_step_mem_Icc_zero_alpha hy ih.1 ih.2
          exact ⟨le_trans ih.1 hm.1, hm.2⟩
    have hmono : Monotone b := by
      apply monotone_nat_of_le_succ
      intro n
      rw [hbrec n]
      exact (putnam_1992_b3_step_mem_Icc_zero_alpha hy (hinv n).1 (hinv n).2).1
    have hbdd : BddAbove (Set.range b) :=
      ⟨putnam_1992_b3_alpha y, by rintro _ ⟨n, rfl⟩; exact (hinv n).2⟩
    refine ⟨⨆ n, b n, ?_⟩
    exact (tendsto_add_atTop_iff_nat 1).1 (tendsto_atTop_ciSup hmono hbdd)
  · have hαb0 : putnam_1992_b3_alpha y ≤ b 0 := (lt_of_not_ge hcase).le
    have hinv : ∀ n, putnam_1992_b3_alpha y ≤ b n ∧ b n ≤ putnam_1992_b3_beta y := by
      intro n
      induction n with
      | zero => exact ⟨hαb0, hb0_le_beta⟩
      | succ n ih =>
          have hm := putnam_1992_b3_step_mem_Icc_alpha_beta hy ih.1 ih.2
          rw [hbrec n]
          exact ⟨hm.1, hm.2.2⟩
    have hanti : Antitone b := by
      apply antitone_nat_of_succ_le
      intro n
      rw [hbrec n]
      exact (putnam_1992_b3_step_mem_Icc_alpha_beta hy (hinv n).1 (hinv n).2).2.1
    have hbdd : BddBelow (Set.range b) :=
      ⟨putnam_1992_b3_alpha y, by rintro _ ⟨n, rfl⟩; exact (hinv n).1⟩
    refine ⟨⨅ n, b n, ?_⟩
    exact (tendsto_add_atTop_iff_nat 1).1 (tendsto_atTop_ciInf hanti hbdd)

private lemma putnam_1992_b3_beta_lt_step_of_beta_lt {y x : ℝ}
    (hy : |y| ≤ 1) (hx : putnam_1992_b3_beta y < x) :
    x < putnam_1992_b3_step y x := by
  have hαβ : putnam_1992_b3_alpha y ≤ putnam_1992_b3_beta y :=
    putnam_1992_b3_alpha_le_beta y
  have hsub := putnam_1992_b3_step_sub (x := x) hy
  have hprod_pos :
      0 < (x - putnam_1992_b3_alpha y) * (x - putnam_1992_b3_beta y) := by
    have h1 : 0 < x - putnam_1992_b3_alpha y := by linarith
    have h2 : 0 < x - putnam_1992_b3_beta y := by linarith
    positivity
  nlinarith

private lemma putnam_1992_b3_beta_lt_step_of_beta_lt_abs {y x : ℝ}
    (hy : |y| ≤ 1) (hx : putnam_1992_b3_beta y < |x|) :
    putnam_1992_b3_beta y < putnam_1992_b3_step y x := by
  have hβnonneg : 0 ≤ putnam_1992_b3_beta y := putnam_1992_b3_beta_nonneg
  have hx2 : (putnam_1992_b3_beta y) ^ 2 < x ^ 2 := by
    have hsq :=
      (sq_lt_sq.mpr (by simpa [abs_of_nonneg hβnonneg] using hx) :
        (putnam_1992_b3_beta y) ^ 2 < x ^ 2)
    simpa using hsq
  have hfix : putnam_1992_b3_step y (putnam_1992_b3_beta y) =
      putnam_1992_b3_beta y := putnam_1992_b3_beta_fixed hy
  unfold putnam_1992_b3_step at hfix ⊢
  nlinarith

private lemma putnam_1992_b3_abs_y_le_one_of_fixed {y L : ℝ}
    (hfix : putnam_1992_b3_step y L = L) :
    |y| ≤ 1 := by
  have hcircle : (L - 1) ^ 2 + y ^ 2 = 1 := by
    unfold putnam_1992_b3_step at hfix
    nlinarith
  have hy2 : y ^ 2 ≤ (1 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (L - 1)]
  simpa using (sq_le_sq.mp hy2)

private lemma putnam_1992_b3_fixed_le_beta {y L : ℝ}
    (hy : |y| ≤ 1) (hfix : putnam_1992_b3_step y L = L) :
    L ≤ putnam_1992_b3_beta y := by
  have hsub := putnam_1992_b3_step_sub (x := L) hy
  have hprod0 :
      (L - putnam_1992_b3_alpha y) * (L - putnam_1992_b3_beta y) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hprod0 with hL | hL
  · have hαβ : putnam_1992_b3_alpha y ≤ putnam_1992_b3_beta y :=
      putnam_1992_b3_alpha_le_beta y
    nlinarith
  · nlinarith

private lemma putnam_1992_b3_limit_fixed {u : ℕ → ℝ} {y L : ℝ}
    (hrec : ∀ n, u (n + 1) = putnam_1992_b3_step y (u n))
    (hlim : Tendsto u atTop (𝓝 L)) :
    putnam_1992_b3_step y L = L := by
  have hshift : Tendsto (fun n => u (n + 1)) atTop (𝓝 L) := by
    exact hlim.comp (tendsto_add_atTop_nat 1)
  have hf : Tendsto (fun n => putnam_1992_b3_step y (u n)) atTop
      (𝓝 (putnam_1992_b3_step y L)) := by
    unfold putnam_1992_b3_step
    exact (((hlim.pow 2).add (tendsto_const_nhds.pow 2)).div_const 2)
  have hshift' : Tendsto (fun n => putnam_1992_b3_step y (u n)) atTop (𝓝 L) := by
    convert hshift using 1
    ext n
    exact (hrec n).symm
  exact (tendsto_nhds_unique hshift' hf).symm

private lemma putnam_1992_b3_abs_le_beta_of_tendsto {u : ℕ → ℝ} {x y L : ℝ}
    (h0 : u 0 = x) (hrec : ∀ n, u (n + 1) = putnam_1992_b3_step y (u n))
    (hlim : Tendsto u atTop (𝓝 L)) :
    |x| ≤ putnam_1992_b3_beta y := by
  have hfixL : putnam_1992_b3_step y L = L := putnam_1992_b3_limit_fixed hrec hlim
  have hy : |y| ≤ 1 := putnam_1992_b3_abs_y_le_one_of_fixed hfixL
  have hLβ : L ≤ putnam_1992_b3_beta y := putnam_1992_b3_fixed_le_beta hy hfixL
  rw [abs_le]
  constructor
  · by_contra hlt
    push_neg at hlt
    have hβnonneg : 0 ≤ putnam_1992_b3_beta y := putnam_1992_b3_beta_nonneg
    have hxabs : putnam_1992_b3_beta y < |x| := by
      rw [abs_of_neg (by linarith)]
      linarith
    have hu1β : putnam_1992_b3_beta y < u 1 := by
      rw [hrec 0, h0]
      exact putnam_1992_b3_beta_lt_step_of_beta_lt_abs hy hxabs
    let b : ℕ → ℝ := fun n => u (n + 1)
    have hbrec : ∀ n, b (n + 1) = putnam_1992_b3_step y (b n) := by
      intro n
      dsimp [b]
      simpa [Nat.add_assoc] using hrec (n + 1)
    have hge : ∀ n, u 1 ≤ b n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [hbrec n]
          have hbβ : putnam_1992_b3_beta y < b n := lt_of_lt_of_le hu1β ih
          exact le_trans ih (putnam_1992_b3_beta_lt_step_of_beta_lt hy hbβ).le
    have hshift : Tendsto b atTop (𝓝 L) := hlim.comp (tendsto_add_atTop_nat 1)
    have hLge : u 1 ≤ L := ge_of_tendsto hshift (Eventually.of_forall hge)
    linarith
  · by_contra hgt
    push_neg at hgt
    have hge : ∀ n, x ≤ u n := by
      intro n
      induction n with
      | zero => simp [h0]
      | succ n ih =>
          rw [hrec n]
          have huβ : putnam_1992_b3_beta y < u n := lt_of_lt_of_le hgt ih
          exact le_trans ih (putnam_1992_b3_beta_lt_step_of_beta_lt hy huβ).le
    have hLge : x ≤ L := ge_of_tendsto hlim (Eventually.of_forall hge)
    linarith

private lemma putnam_1992_b3_integral_beta :
    ∫ y in Set.Icc (-1 : ℝ) 1, 2 * putnam_1992_b3_beta y = 4 + Real.pi := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
  unfold putnam_1992_b3_beta
  have hconst : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume (-1 : ℝ) 1 :=
    continuous_const.intervalIntegrable _ _
  have hsqrt : IntervalIntegrable
      (fun y : ℝ => 2 * Real.sqrt (1 - y ^ 2)) volume (-1 : ℝ) 1 :=
    ((by fun_prop : Continuous fun y : ℝ => 2 * Real.sqrt (1 - y ^ 2))).intervalIntegrable _ _
  calc
    ∫ y in (-1 : ℝ)..1, 2 * (1 + Real.sqrt (1 - y ^ 2)) =
        ∫ y in (-1 : ℝ)..1, (2 + 2 * Real.sqrt (1 - y ^ 2)) := by
      congr
      ext y
      ring
    _ = (∫ y in (-1 : ℝ)..1, (2 : ℝ)) +
        ∫ y in (-1 : ℝ)..1, 2 * Real.sqrt (1 - y ^ 2) := by
      rw [intervalIntegral.integral_add hconst hsqrt]
    _ = 4 + Real.pi := by
      rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_sqrt_one_sub_sq]
      norm_num
      ring

private lemma putnam_1992_b3_pair_region_volume :
    volume putnam_1992_b3_pair_region = ENNReal.ofReal (4 + Real.pi) := by
  have hclosed_meas :
      MeasurableSet {q : ℝ × ℝ | q.1 ∈ Set.Icc (-1 : ℝ) 1 ∧
        q.2 ∈ Set.Icc (-(putnam_1992_b3_beta q.1)) (putnam_1992_b3_beta q.1)} := by
    exact measurableSet_region_between_cc
      (f := fun y : ℝ => -(putnam_1992_b3_beta y))
      (g := fun y : ℝ => putnam_1992_b3_beta y) (s := Set.Icc (-1 : ℝ) 1)
      (by unfold putnam_1992_b3_beta; fun_prop)
      (by unfold putnam_1992_b3_beta; fun_prop) measurableSet_Icc
  have hpair_meas : MeasurableSet putnam_1992_b3_pair_region := by
    have hpre :
        putnam_1992_b3_pair_region =
          Prod.swap ⁻¹' {q : ℝ × ℝ | q.1 ∈ Set.Icc (-1 : ℝ) 1 ∧
            q.2 ∈ Set.Icc (-(putnam_1992_b3_beta q.1)) (putnam_1992_b3_beta q.1)} := by
      ext q
      simp only [putnam_1992_b3_pair_region, Set.mem_setOf_eq, Set.mem_preimage]
      constructor
      · intro hq
        constructor
        · exact abs_le.mp hq.1
        · exact abs_le.mp hq.2
      · intro hq
        exact ⟨abs_le.mpr hq.1, abs_le.mpr hq.2⟩
    rw [hpre]
    exact hclosed_meas.preimage measurable_swap
  rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply_symm hpair_meas]
  have hslice :
      (fun y : ℝ => volume ((fun x : ℝ => (x, y)) ⁻¹' putnam_1992_b3_pair_region)) =
        (Set.Icc (-1 : ℝ) 1).indicator
          (fun y : ℝ => ENNReal.ofReal (2 * putnam_1992_b3_beta y)) := by
    funext y
    by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hy]
      have habs_y : |y| ≤ 1 := abs_le.mpr hy
      have hpre : ((fun x : ℝ => (x, y)) ⁻¹' putnam_1992_b3_pair_region) =
          Set.Icc (-(putnam_1992_b3_beta y)) (putnam_1992_b3_beta y) := by
        ext x
        change (|y| ≤ 1 ∧ |x| ≤ putnam_1992_b3_beta y) ↔
          x ∈ Set.Icc (-(putnam_1992_b3_beta y)) (putnam_1992_b3_beta y)
        constructor
        · intro hx
          exact abs_le.mp hx.2
        · intro hx
          exact ⟨habs_y, abs_le.mpr hx⟩
      rw [hpre, Real.volume_Icc]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hy]
      have hnot_abs : ¬ |y| ≤ 1 := by
        intro hyabs
        exact hy (abs_le.mp hyabs)
      have hpre : ((fun x : ℝ => (x, y)) ⁻¹' putnam_1992_b3_pair_region) = ∅ := by
        ext x
        change (|y| ≤ 1 ∧ |x| ≤ putnam_1992_b3_beta y) ↔ x ∈ (∅ : Set ℝ)
        constructor
        · intro hx
          exact (hnot_abs hx.1).elim
        · intro hx
          exact False.elim hx
      rw [hpre, measure_empty]
  rw [hslice, lintegral_indicator measurableSet_Icc]
  have h_int :
      IntegrableOn (fun y : ℝ => 2 * putnam_1992_b3_beta y) (Set.Icc (-1 : ℝ) 1) volume := by
    exact ((by
      unfold putnam_1992_b3_beta
      fun_prop : Continuous fun y : ℝ => 2 * putnam_1992_b3_beta y)).integrableOn_Icc
  have h_nonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)]
      fun y : ℝ => 2 * putnam_1992_b3_beta y :=
    Eventually.of_forall fun _ => mul_nonneg (by norm_num) putnam_1992_b3_beta_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal h_int h_nonneg]
  congr 1
  exact putnam_1992_b3_integral_beta

private lemma putnam_1992_b3_region_volume :
    (volume putnam_1992_b3_region).toReal = 4 + Real.pi := by
  have hpre : (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹'
      putnam_1992_b3_pair_region = putnam_1992_b3_region := by
    ext p
    rfl
  have hvol : volume putnam_1992_b3_region = volume putnam_1992_b3_pair_region := by
    rw [← hpre]
    exact (MeasureTheory.volume_preserving_finTwoArrow ℝ).measure_preimage_emb
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).measurableEmbedding
      putnam_1992_b3_pair_region
  rw [hvol, putnam_1992_b3_pair_region_volume, ENNReal.toReal_ofReal]
  linarith [Real.pi_pos]

/--
For any pair $(x,y)$ of real numbers, a sequence $(a_n(x,y))_{n \geq 0}$ is defined as follows:
\begin{align*}
a_0(x,y)&=x, \\
a_{n+1}(x,y)&=\frac{(a_n(x,y))^2+y^2}{2},\text{ for $n \geq 0$.}
\end{align*}
Find the area of the region $\{(x,y) \mid (a_n(x,y))_{n \geq 0}\text{ converges}\}$.
-/
theorem putnam_1992_b3
  (a : (Fin 2 → ℝ) → (ℕ → ℝ))
  (ha : ∀ p, (a p) 0 = p 0 ∧ (∀ n, (a p) (n + 1) = (((a p) n) ^ 2 + (p 1) ^ 2) / 2)) :
  putnam_1992_b3_solution = (MeasureTheory.volume {p | ∃ L, Tendsto (a p) atTop (𝓝 L)}).toReal :=
by
  have hset : {p | ∃ L, Tendsto (a p) atTop (𝓝 L)} = putnam_1992_b3_region := by
    ext p
    have hrec : ∀ n, (a p) (n + 1) = putnam_1992_b3_step (p 1) ((a p) n) := by
      intro n
      rw [(ha p).2 n]
      rfl
    constructor
    · rintro ⟨L, hL⟩
      exact ⟨putnam_1992_b3_abs_y_le_one_of_fixed (putnam_1992_b3_limit_fixed hrec hL),
        putnam_1992_b3_abs_le_beta_of_tendsto (ha p).1 hrec hL⟩
    · intro hp
      exact putnam_1992_b3_exists_tendsto_of_mem_region (ha p).1 hrec hp.1 hp.2
  rw [putnam_1992_b3_solution, hset]
  exact putnam_1992_b3_region_volume.symm
