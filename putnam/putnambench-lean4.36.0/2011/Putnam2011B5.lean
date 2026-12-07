import Mathlib

open Topology Filter Matrix
open MeasureTheory Real Set

noncomputable section

private def putnam_2011_b5_K (b x : ℝ) : ℝ :=
  1 / (1 + (x - b) ^ 2)

private def putnam_2011_b5_weight (u v : ℝ) : ℝ :=
  (1 / 8) * (1 / (1 + (u - v) ^ 2))

private def putnam_2011_b5_recipSum (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, 1 / (1 + (a i - a j) ^ 2)

private def putnam_2011_b5_distSum (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (1 + (a i - a j) ^ 2)

private lemma putnam_2011_b5_K_nonneg (b x : ℝ) :
    0 ≤ putnam_2011_b5_K b x := by
  unfold putnam_2011_b5_K
  positivity

private lemma putnam_2011_b5_K_le_one (b x : ℝ) :
    putnam_2011_b5_K b x ≤ 1 := by
  unfold putnam_2011_b5_K
  rw [one_div]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (x - b)])

private lemma putnam_2011_b5_K_integrable (b : ℝ) :
    Integrable (fun x : ℝ => putnam_2011_b5_K b x) := by
  simpa [putnam_2011_b5_K, one_div] using
    (integrable_inv_one_add_sq.comp_sub_right b)

private lemma putnam_2011_b5_K_pair_integrable (u v : ℝ) :
    Integrable (fun x : ℝ => putnam_2011_b5_K u x * putnam_2011_b5_K v x) := by
  refine (putnam_2011_b5_K_integrable u).mul_bdd
    (c := 1)
    (putnam_2011_b5_K_integrable v).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (putnam_2011_b5_K_nonneg v x)]
    exact putnam_2011_b5_K_le_one v x

private lemma putnam_2011_b5_pair_pointwise_lower {u v x : ℝ}
    (hx : x ∈ Set.Icc u (u + 1)) :
    putnam_2011_b5_weight u v ≤ putnam_2011_b5_K u x * putnam_2011_b5_K v x := by
  have hy0 : 0 ≤ x - u := by linarith [hx.1]
  have hy1 : x - u ≤ 1 := by linarith [hx.2]
  have hy_sq : (x - u) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (x - u), sq_nonneg (1 - (x - u)), hy0, hy1]
  have hden1 : 1 + (x - u) ^ 2 ≤ 2 := by
    nlinarith
  have hsq2 : (x - v) ^ 2 ≤ 2 * (u - v) ^ 2 + 2 * (x - u) ^ 2 := by
    nlinarith [sq_nonneg ((u - v) - (x - u))]
  have hden2 : 1 + (x - v) ^ 2 ≤ 4 * (1 + (u - v) ^ 2) := by
    nlinarith [hsq2, hy_sq, sq_nonneg (u - v)]
  have hKu : (1 / 2 : ℝ) ≤ putnam_2011_b5_K u x := by
    unfold putnam_2011_b5_K
    exact one_div_le_one_div_of_le (by positivity : 0 < 1 + (x - u) ^ 2) hden1
  have hKv : (1 / (4 * (1 + (u - v) ^ 2)) : ℝ) ≤ putnam_2011_b5_K v x := by
    unfold putnam_2011_b5_K
    exact one_div_le_one_div_of_le (by positivity : 0 < 1 + (x - v) ^ 2) hden2
  have hmul := mul_le_mul hKu hKv (by positivity : 0 ≤ (1 / (4 * (1 + (u - v) ^ 2)) : ℝ))
    (putnam_2011_b5_K_nonneg u x)
  calc
    putnam_2011_b5_weight u v =
        (1 / 2 : ℝ) * (1 / (4 * (1 + (u - v) ^ 2))) := by
          unfold putnam_2011_b5_weight
          field_simp [show (1 + (u - v) ^ 2 : ℝ) ≠ 0 by positivity]
          ring
    _ ≤ putnam_2011_b5_K u x * putnam_2011_b5_K v x := hmul

private lemma putnam_2011_b5_pair_integral_lower (u v : ℝ) :
    putnam_2011_b5_weight u v ≤
      ∫ x : ℝ, putnam_2011_b5_K u x * putnam_2011_b5_K v x := by
  have hpair_int := putnam_2011_b5_K_pair_integrable u v
  have hpair_nonneg :
      0 ≤ᵐ[volume] fun x : ℝ => putnam_2011_b5_K u x * putnam_2011_b5_K v x :=
    Eventually.of_forall fun x => mul_nonneg
      (putnam_2011_b5_K_nonneg u x) (putnam_2011_b5_K_nonneg v x)
  have hset_le :
      (∫ x in Set.Icc u (u + 1), putnam_2011_b5_K u x * putnam_2011_b5_K v x) ≤
        ∫ x : ℝ, putnam_2011_b5_K u x * putnam_2011_b5_K v x :=
    setIntegral_le_integral (s := Set.Icc u (u + 1)) hpair_int hpair_nonneg
  have hvol_ne : volume (Set.Icc u (u + 1)) ≠ ⊤ := by
    simp [Real.volume_Icc]
  have hvol_real : volume.real (Set.Icc u (u + 1)) = 1 := by
    rw [Measure.real, Real.volume_Icc]
    norm_num
  have hconst_le :
      putnam_2011_b5_weight u v * volume.real (Set.Icc u (u + 1)) ≤
        ∫ x in Set.Icc u (u + 1), putnam_2011_b5_K u x * putnam_2011_b5_K v x :=
    setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Icc hvol_ne
      (fun x hx => putnam_2011_b5_pair_pointwise_lower hx) hpair_int.integrableOn
  have hconst :
      putnam_2011_b5_weight u v ≤
        ∫ x in Set.Icc u (u + 1), putnam_2011_b5_K u x * putnam_2011_b5_K v x := by
    simpa [hvol_real] using hconst_le
  exact hconst.trans hset_le

private lemma putnam_2011_b5_integral_square_eq_sum_integrals (a : ℕ → ℝ) (n : ℕ) :
    (∫ x : ℝ, ((∑ i ∈ Finset.range n, putnam_2011_b5_K (a i) x) ^ 2)) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ∫ x : ℝ, putnam_2011_b5_K (a i) x * putnam_2011_b5_K (a j) x := by
  calc
    (∫ x : ℝ, ((∑ i ∈ Finset.range n, putnam_2011_b5_K (a i) x) ^ 2)) =
        ∫ x : ℝ, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          putnam_2011_b5_K (a i) x * putnam_2011_b5_K (a j) x := by
          congr 1
          ext x
          rw [sq, Finset.sum_mul_sum]
    _ = ∑ i ∈ Finset.range n,
        ∫ x : ℝ, ∑ j ∈ Finset.range n,
          putnam_2011_b5_K (a i) x * putnam_2011_b5_K (a j) x := by
          rw [MeasureTheory.integral_finsetSum]
          intro i _
          exact integrable_finsetSum (Finset.range n) fun j _ =>
            putnam_2011_b5_K_pair_integrable (a i) (a j)
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ∫ x : ℝ, putnam_2011_b5_K (a i) x * putnam_2011_b5_K (a j) x := by
          apply Finset.sum_congr rfl
          intro i _
          rw [MeasureTheory.integral_finsetSum]
          intro j _
          exact putnam_2011_b5_K_pair_integrable (a i) (a j)

private lemma putnam_2011_b5_recip_integral_lower (a : ℕ → ℝ) (n : ℕ) :
    (1 / 8 : ℝ) * putnam_2011_b5_recipSum a n ≤
      ∫ x : ℝ, ((∑ i ∈ Finset.range n, putnam_2011_b5_K (a i) x) ^ 2) := by
  calc
    (1 / 8 : ℝ) * putnam_2011_b5_recipSum a n =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          putnam_2011_b5_weight (a i) (a j) := by
          simp [putnam_2011_b5_recipSum, putnam_2011_b5_weight, Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ∫ x : ℝ, putnam_2011_b5_K (a i) x * putnam_2011_b5_K (a j) x := by
          exact Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => putnam_2011_b5_pair_integral_lower (a i) (a j)
    _ = ∫ x : ℝ, ((∑ i ∈ Finset.range n, putnam_2011_b5_K (a i) x) ^ 2) := by
          rw [putnam_2011_b5_integral_square_eq_sum_integrals]

private lemma putnam_2011_b5_cauchy_lower {a : ℕ → ℝ} {C : ℝ}
    (hC : 0 < C)
    (hrec : ∀ n : ℕ, putnam_2011_b5_recipSum a n ≤ C * n) :
    ∀ n : ℕ, putnam_2011_b5_distSum a n ≥ C⁻¹ * n ^ 3 := by
  intro n
  by_cases hn : n = 0
  · subst hn
    simp [putnam_2011_b5_distSum]
  classical
  let s := Finset.range n
  let t : ℕ × ℕ → ℝ := fun p => 1 + (a p.1 - a p.2) ^ 2
  have ht_pos : ∀ p : ℕ × ℕ, 0 < t p := by
    intro p
    dsimp [t]
    positivity
  have ht_nonneg : ∀ p : ℕ × ℕ, 0 ≤ t p := fun p => (ht_pos p).le
  have hT_nonneg : 0 ≤ ∑ p ∈ s ×ˢ s, t p := by
    exact Finset.sum_nonneg fun p _ => ht_nonneg p
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq (s ×ˢ s)
    (fun p : ℕ × ℕ => Real.sqrt (t p))
    (fun p : ℕ × ℕ => (Real.sqrt (t p))⁻¹)
  have hleft :
      (∑ p ∈ s ×ˢ s, Real.sqrt (t p) * (Real.sqrt (t p))⁻¹) =
        (s ×ˢ s).card := by
    calc
      (∑ p ∈ s ×ˢ s, Real.sqrt (t p) * (Real.sqrt (t p))⁻¹) =
          ∑ p ∈ s ×ˢ s, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [mul_inv_cancel₀ (Real.sqrt_pos_of_pos (ht_pos p)).ne']
      _ = (s ×ˢ s).card := by simp
  have hfirst :
      (∑ p ∈ s ×ˢ s, (Real.sqrt (t p)) ^ 2) =
        ∑ p ∈ s ×ˢ s, t p := by
    apply Finset.sum_congr rfl
    intro p hp
    exact Real.sq_sqrt (ht_nonneg p)
  have hsecond :
      (∑ p ∈ s ×ˢ s, (Real.sqrt (t p) ^ 2)⁻¹) =
        ∑ p ∈ s ×ˢ s, (t p)⁻¹ := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Real.sq_sqrt (ht_nonneg p)]
  have hcard : ((s ×ˢ s).card : ℝ) = (n : ℝ) * n := by
    simp [s, Finset.card_product]
  have hscard : (s.card : ℝ) = (n : ℝ) := by
    simp [s]
  have hCS :
      (((n : ℝ) * n) ^ 2) ≤
        (∑ p ∈ s ×ˢ s, t p) * ∑ p ∈ s ×ˢ s, (t p)⁻¹ := by
    simpa [hleft, hfirst, hsecond, hcard, hscard] using hcauchy
  have hrec_prod :
      (∑ p ∈ s ×ˢ s, (t p)⁻¹) ≤ C * n := by
    have hprod :
        (∑ p ∈ s ×ˢ s, (t p)⁻¹) = putnam_2011_b5_recipSum a n := by
      simpa [putnam_2011_b5_recipSum, s, t, one_div] using
        (Finset.sum_product' s s
          (fun i j => ((1 + (a i - a j) ^ 2 : ℝ)⁻¹)))
    simpa [hprod] using hrec n
  have hmain :
      (((n : ℝ) * n) ^ 2) ≤ (∑ p ∈ s ×ˢ s, t p) * (C * n) :=
    hCS.trans (mul_le_mul_of_nonneg_left hrec_prod hT_nonneg)
  have hnpos_nat : 0 < n := Nat.pos_of_ne_zero hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hnpos_nat
  have hCnpos : 0 < C * (n : ℝ) := mul_pos hC hnpos
  have hlower_prod :
        (C⁻¹ * (n : ℝ) ^ 3) * (C * (n : ℝ)) ≤
        (∑ p ∈ s ×ˢ s, t p) * (C * (n : ℝ)) := by
    calc
      (C⁻¹ * (n : ℝ) ^ 3) * (C * (n : ℝ)) =
          ((n : ℝ) * n) ^ 2 := by
            field_simp [hC.ne', hnpos.ne']
      _ ≤ (∑ p ∈ s ×ˢ s, t p) * (C * (n : ℝ)) := hmain
  have hdist_prod :
      C⁻¹ * (n : ℝ) ^ 3 ≤ ∑ p ∈ s ×ˢ s, t p :=
    le_of_mul_le_mul_right hlower_prod hCnpos
  have hprod_dist :
      (∑ p ∈ s ×ˢ s, t p) = putnam_2011_b5_distSum a n := by
    simpa [putnam_2011_b5_distSum, s, t] using
      (Finset.sum_product' s s
        (fun i j => (1 + (a i - a j) ^ 2 : ℝ)))
  simpa [hprod_dist] using hdist_prod

private lemma putnam_2011_b5_sum_range_K (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (∑ i : Finset.range n, 1 / (1 + (x - a i) ^ 2)) =
      ∑ i ∈ Finset.range n, putnam_2011_b5_K (a i) x := by
  classical
  simpa [putnam_2011_b5_K, Finset.univ_eq_attach, one_div] using
    (Finset.sum_attach (Finset.range n)
      (fun i => ((1 + (x - a i) ^ 2)⁻¹ : ℝ)))

private lemma putnam_2011_b5_tsum_range_eq_distSum (a : ℕ → ℝ) (n : ℕ) :
    (∑' i : Finset.range n, ∑' j : Finset.range n, (1 + (a i - a j) ^ 2)) =
      putnam_2011_b5_distSum a n := by
  classical
  rw [tsum_fintype]
  calc
    (∑ i : Finset.range n, ∑' j : Finset.range n, (1 + (a i - a j) ^ 2)) =
        ∑ i : Finset.range n, ∑ j ∈ Finset.range n, (1 + (a i - a j) ^ 2) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [tsum_fintype]
          simpa [Finset.univ_eq_attach] using
            (Finset.sum_attach (Finset.range n)
              (fun j => (1 + (a i - a j) ^ 2 : ℝ)))
    _ = putnam_2011_b5_distSum a n := by
          simpa [putnam_2011_b5_distSum, Finset.univ_eq_attach] using
            (Finset.sum_attach (Finset.range n)
              (fun i => ∑ j ∈ Finset.range n, (1 + (a i - a j) ^ 2 : ℝ)))

/--
Let $a_1, a_2, \dots$ be real numbers. Suppose that there is a constant $A$ such that for all $n$,
\[
\int_{-\infty}^\infty \left( \sum_{i=1}^n \frac{1}{1 + (x-a_i)^2} \right)^2\,dx \leq An.
\]
Prove there is a constant $B>0$ such that for all $n$,
\[
\sum_{i,j=1}^n (1 + (a_i - a_j)^2) \geq Bn^3.
\]
-/
theorem putnam_2011_b5
  (a : ℕ → ℝ)
  (h : ∃ A : ℝ, ∀ n : ℕ, ∫ x : ℝ, ((∑ i : Finset.range n, 1 / (1 + (x - a i) ^ 2)) ^ 2) ≤ A * n) :
  ∃ B : ℝ, B > 0 ∧
    ∀ n : ℕ, ∑' i : Finset.range n, ∑' j : Finset.range n, (1 + (a i - a j) ^ 2) ≥ B * n ^ 3 :=
by
  rcases h with ⟨A, hA⟩
  have hrec_integral :
      ∀ n : ℕ, (1 / 8 : ℝ) * putnam_2011_b5_recipSum a n ≤ A * n := by
    intro n
    have hA_range :
        (∫ x : ℝ, ((∑ i ∈ Finset.range n, putnam_2011_b5_K (a i) x) ^ 2)) ≤ A * n := by
      convert hA n using 2
      ext x
      exact congrArg (fun y : ℝ => y ^ 2) (putnam_2011_b5_sum_range_K a n x).symm
    exact (putnam_2011_b5_recip_integral_lower a n).trans hA_range
  have hA_pos : 0 < A := by
    have h1 := hrec_integral 1
    have hsum1 : putnam_2011_b5_recipSum a 1 = 1 := by
      simp [putnam_2011_b5_recipSum]
    nlinarith [by simpa [hsum1] using h1]
  let C : ℝ := 8 * A
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  have hrec : ∀ n : ℕ, putnam_2011_b5_recipSum a n ≤ C * n := by
    intro n
    have hn := hrec_integral n
    dsimp [C]
    nlinarith
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, ?_⟩
  intro n
  rw [putnam_2011_b5_tsum_range_eq_distSum]
  exact putnam_2011_b5_cauchy_lower hC_pos hrec n
