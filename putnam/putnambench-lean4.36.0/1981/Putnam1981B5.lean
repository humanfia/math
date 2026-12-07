import Mathlib

open Topology Filter

private noncomputable def putnam_1981_b5_c (k : ℕ) : ℝ :=
  (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ))

private theorem putnam_1981_b5_sum_range_two_mul (f : ℕ → ℝ) :
    ∀ N : ℕ,
      (∑ i ∈ Finset.range (2 * N), f i) =
        (∑ k ∈ Finset.range N, f (2 * k)) +
          (∑ k ∈ Finset.range N, f (2 * k + 1)) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
      calc
        (∑ i ∈ Finset.range (2 * (N + 1)), f i)
            = (∑ i ∈ Finset.range (2 * N), f i) + f (2 * N) + f (2 * N + 1) := by
                rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega]
                rw [Finset.sum_range_succ, Finset.sum_range_succ]
        _ = ((∑ k ∈ Finset.range N, f (2 * k)) +
              (∑ k ∈ Finset.range N, f (2 * k + 1))) + f (2 * N) + f (2 * N + 1) := by
                rw [ih]
        _ = (∑ k ∈ Finset.range (N + 1), f (2 * k)) +
              (∑ k ∈ Finset.range (N + 1), f (2 * k + 1)) := by
                rw [Finset.sum_range_succ, Finset.sum_range_succ]
                abel

private theorem putnam_1981_b5_c_eq (k : ℕ) :
    putnam_1981_b5_c k = (1 : ℝ) / (2 * k + 1) - (1 : ℝ) / (2 * k + 2) := by
  unfold putnam_1981_b5_c
  have h1 : (((2 * k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have h2 : (((2 * k + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp [h1, h2]
  norm_num [Nat.cast_add, Nat.cast_mul]
  ring_nf

private theorem putnam_1981_b5_sum_c_eq_harmonic (N : ℕ) :
    (∑ k ∈ Finset.range N, putnam_1981_b5_c k) =
      (harmonic (2 * N) : ℝ) - (harmonic N : ℝ) := by
  induction N with
  | zero => simp [putnam_1981_b5_c]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      rw [putnam_1981_b5_c_eq]
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega]
      rw [harmonic_succ (2 * N + 1), harmonic_succ (2 * N), harmonic_succ N]
      norm_num [Nat.cast_add, Nat.cast_mul]
      have hA : (1 + (N : ℝ) * 2) ≠ 0 := by positivity
      have hB : (2 + (N : ℝ) * 2) ≠ 0 := by positivity
      have hC : (1 + (N : ℝ)) ≠ 0 := by positivity
      field_simp [hA, hB, hC]
      ring_nf

private theorem putnam_1981_b5_tendsto_two_mul_nat :
    Tendsto (fun N : ℕ => 2 * N) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b, fun a ha => ?_⟩
  nlinarith

private theorem putnam_1981_b5_tendsto_harmonic_two_sub :
    Tendsto (fun N : ℕ => (harmonic (2 * N) : ℝ) - (harmonic N : ℝ))
      atTop (𝓝 (Real.log 2)) := by
  have h2 :
      Tendsto (fun N : ℕ => (harmonic (2 * N) : ℝ) - Real.log (2 * N : ℕ))
        atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa [Function.comp_def] using
      Real.tendsto_harmonic_sub_log.comp putnam_1981_b5_tendsto_two_mul_nat
  have h1 :
      Tendsto (fun N : ℕ => (harmonic N : ℝ) - Real.log (N : ℕ))
        atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log
  have hlog :
      Tendsto (fun N : ℕ => Real.log (2 * N : ℕ) - Real.log (N : ℕ))
        atTop (𝓝 (Real.log 2)) := by
    have heq :
        ∀ᶠ N : ℕ in atTop,
          Real.log (2 * N : ℕ) - Real.log (N : ℕ) = Real.log 2 := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
      have h2N : (((2 * N : ℕ) : ℝ)) = (2 : ℝ) * N := by norm_num
      rw [h2N, Real.log_mul (by norm_num) hN']
      ring_nf
    exact tendsto_nhds_of_eventually_eq heq
  convert (h2.sub h1).add hlog using 1
  · ext N
    ring_nf
  · ring_nf

private theorem putnam_1981_b5_summable_c : Summable putnam_1981_b5_c := by
  have hp : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ (2 : ℝ))) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hp2 : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))) := by
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff (G := ℝ) 1).2 hp
  refine Summable.of_nonneg_of_le
    (g := putnam_1981_b5_c)
    (f := fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))) ?_ ?_ hp2
  · intro n
    unfold putnam_1981_b5_c
    positivity
  · intro n
    unfold putnam_1981_b5_c
    have hpos1 : 0 < (((2 * n + 1 : ℕ) : ℝ)) := by positivity
    have hpos2 : 0 < (((2 * n + 2 : ℕ) : ℝ)) := by positivity
    have hpos3 : 0 < (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ)) := by positivity
    rw [one_div_le_one_div (mul_pos hpos1 hpos2) hpos3]
    norm_num [Nat.cast_add, Nat.cast_mul]
    nlinarith [sq_nonneg (n : ℝ)]

private theorem putnam_1981_b5_tsum_c :
    (∑' k : ℕ, putnam_1981_b5_c k) = Real.log 2 := by
  exact (show HasSum putnam_1981_b5_c (Real.log 2) from by
    rw [putnam_1981_b5_summable_c.hasSum_iff_tendsto_nat]
    simpa [putnam_1981_b5_sum_c_eq_harmonic] using
      putnam_1981_b5_tendsto_harmonic_two_sub).tsum_eq

private theorem putnam_1981_b5_c_partial_le_one (N : ℕ) :
    (∑ k ∈ Finset.range N, putnam_1981_b5_c k) ≤ 1 := by
  have hnonneg : ∀ k, 0 ≤ putnam_1981_b5_c k := by
    intro k
    unfold putnam_1981_b5_c
    positivity
  have hle_tsum :
      (∑ k ∈ Finset.range N, putnam_1981_b5_c k) ≤
        ∑' k : ℕ, putnam_1981_b5_c k :=
    putnam_1981_b5_summable_c.sum_le_tsum (Finset.range N)
      (by intro k hk; exact hnonneg k)
  have hlog_lt_one : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (x := (2 : ℝ)) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  exact hle_tsum.trans (le_of_lt (putnam_1981_b5_tsum_c ▸ hlog_lt_one))

private theorem putnam_1981_b5_summable_of_pair
    (A : ℕ → ℝ)
    (hA_nonneg : ∀ n, 0 ≤ A n)
    (hA_zero : A 0 = 0)
    (hpair : ∀ k, A (2 * k) + A (2 * k + 1) =
      (1 / 2 : ℝ) * A k + putnam_1981_b5_c k) :
    Summable A := by
  have hpartial_even : ∀ N,
      (∑ i ∈ Finset.range (2 * N), A i) =
        (1 / 2 : ℝ) * (∑ k ∈ Finset.range N, A k) +
          ∑ k ∈ Finset.range N, putnam_1981_b5_c k := by
    intro N
    rw [putnam_1981_b5_sum_range_two_mul A N]
    calc
      (∑ k ∈ Finset.range N, A (2 * k)) +
          (∑ k ∈ Finset.range N, A (2 * k + 1))
          = ∑ k ∈ Finset.range N, (A (2 * k) + A (2 * k + 1)) := by
              rw [Finset.sum_add_distrib]
      _ = ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) * A k + putnam_1981_b5_c k) := by
              refine Finset.sum_congr rfl ?_
              intro k _
              exact hpair k
      _ = (1 / 2 : ℝ) * (∑ k ∈ Finset.range N, A k) +
            ∑ k ∈ Finset.range N, putnam_1981_b5_c k := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hbound : ∀ N, (∑ i ∈ Finset.range N, A i) ≤ 2 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
        by_cases hN0 : N = 0
        · subst N
          simp
        · by_cases hN1 : N = 1
          · subst N
            simp [hA_zero]
          · let M := (N + 1) / 2
            have hNle : N ≤ 2 * M := by
              dsimp [M]
              omega
            have hMlt : M < N := by
              dsimp [M]
              omega
            have hmono : (∑ i ∈ Finset.range N, A i) ≤ ∑ i ∈ Finset.range (2 * M), A i := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
              · intro x hx
                simp at hx ⊢
                exact lt_of_lt_of_le hx hNle
              · intro x hx hnot
                exact hA_nonneg x
            calc
              (∑ i ∈ Finset.range N, A i) ≤ ∑ i ∈ Finset.range (2 * M), A i := hmono
              _ = (1 / 2 : ℝ) * (∑ k ∈ Finset.range M, A k) +
                    ∑ k ∈ Finset.range M, putnam_1981_b5_c k := hpartial_even M
              _ ≤ (1 / 2 : ℝ) * 2 + 1 := by
                gcongr
                exact ih M hMlt
                exact putnam_1981_b5_c_partial_le_one M
              _ = 2 := by norm_num
  exact summable_of_sum_range_le hA_nonneg hbound

private theorem putnam_1981_b5_tsum_of_pair
    (A : ℕ → ℝ)
    (hA : Summable A)
    (hpair : ∀ k, A (2 * k) + A (2 * k + 1) =
      (1 / 2 : ℝ) * A k + putnam_1981_b5_c k) :
    (∑' k : ℕ, A k) = 2 * Real.log 2 := by
  have heven : Summable (fun k : ℕ => A (2 * k)) :=
    hA.comp_injective (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))
  have hodd : Summable (fun k : ℕ => A (2 * k + 1)) :=
    hA.comp_injective
      ((add_left_injective 1).comp (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0)))
  have hmain :
      (∑' k : ℕ, A k) = (1 / 2 : ℝ) * (∑' k : ℕ, A k) + Real.log 2 := by
    calc
      (∑' k : ℕ, A k)
          = (∑' k : ℕ, A (2 * k)) + (∑' k : ℕ, A (2 * k + 1)) := by
              exact (tsum_even_add_odd heven hodd).symm
      _ = ∑' k : ℕ, (A (2 * k) + A (2 * k + 1)) := by
              exact (heven.tsum_add hodd).symm
      _ = ∑' k : ℕ, ((1 / 2 : ℝ) * A k + putnam_1981_b5_c k) := by
              apply tsum_congr
              intro k
              exact hpair k
      _ = (∑' k : ℕ, (1 / 2 : ℝ) * A k) + ∑' k : ℕ, putnam_1981_b5_c k := by
              exact (hA.mul_left (1 / 2 : ℝ)).tsum_add putnam_1981_b5_summable_c
      _ = (1 / 2 : ℝ) * (∑' k : ℕ, A k) + Real.log 2 := by
              rw [tsum_mul_left, putnam_1981_b5_tsum_c]
  nlinarith

abbrev putnam_1981_b5_solution : Prop := True
-- True
/--
Let $B(n)$ be the number of ones in the base two expression for the positive integer $n$. For example, $B(6)=B(110_2)=2$ and $B(15)=B(1111_2)=4$. Determine whether or not $\exp \left(\sum_{n=1}^\infty \frac{B(n)}{n(n+1)}\right)$ is a rational number. Here $\exp(x)$ denotes $e^x$.
-/
theorem putnam_1981_b5
(sumbits : List ℕ → ℤ)
(B : ℕ → ℤ)
(hsumbits : ∀ bits : List ℕ, sumbits bits = ∑ i : Fin bits.length, (bits[i] : ℤ))
(hB : ∀ n > 0, B n = sumbits (Nat.digits 2 n))
: (∃ q : ℚ, Real.exp (∑' n : Set.Ici 1, B n / ((n : ℝ) * ((n : ℝ) + 1))) = q) ↔ putnam_1981_b5_solution :=
by
  let A : ℕ → ℝ := fun n => (B n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))
  have hcons (d : ℕ) (bits : List ℕ) :
      sumbits (d :: bits) = (d : ℤ) + sumbits bits := by
    rw [hsumbits (d :: bits), hsumbits bits]
    simp [Fin.sum_univ_succ]
  have hsumbits_nonneg (bits : List ℕ) : 0 ≤ sumbits bits := by
    rw [hsumbits bits]
    exact Finset.sum_nonneg fun i _ => by exact_mod_cast Nat.zero_le bits[i]
  have hB_nonneg : ∀ n, 0 ≤ A n := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp [A]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hBn_int : 0 ≤ B n := by
        rw [hB n hnpos]
        exact hsumbits_nonneg (Nat.digits 2 n)
      have hBn_real : 0 ≤ (B n : ℝ) := by exact_mod_cast hBn_int
      have hden : 0 ≤ (n : ℝ) * ((n : ℝ) + 1) := by positivity
      exact div_nonneg hBn_real hden
  have hA_zero : A 0 = 0 := by
    simp [A]
  have hB_one : B 1 = 1 := by
    rw [hB 1 (by norm_num)]
    norm_num [hsumbits]
  have hBeven : ∀ k, 0 < k → B (2 * k) = B k := by
    intro k hk
    rw [hB (2 * k) (by omega), hB k hk]
    have hd : Nat.digits 2 (2 * k) = 0 :: Nat.digits 2 k := by
      simpa [Nat.mul_comm] using
        (Nat.digits_add 2 (by norm_num) 0 k (by norm_num) (Or.inr (ne_of_gt hk)))
    rw [hd]
    simp [hcons]
  have hBodd : ∀ k, 0 < k → B (2 * k + 1) = B k + 1 := by
    intro k hk
    have hd : Nat.digits 2 (2 * k + 1) = 1 :: Nat.digits 2 k := by
      simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        (Nat.digits_add 2 (by norm_num) 1 k (by norm_num) (Or.inl (by norm_num)))
    rw [hB (2 * k + 1) (by omega), hB k hk]
    rw [hd, hcons]
    ring_nf
  have hpair : ∀ k, A (2 * k) + A (2 * k + 1) =
      (1 / 2 : ℝ) * A k + putnam_1981_b5_c k := by
    intro k
    by_cases hk : k = 0
    · subst k
      norm_num [A, putnam_1981_b5_c, hB_one]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have he := hBeven k hkpos
      have ho := hBodd k hkpos
      dsimp [A, putnam_1981_b5_c]
      rw [he, ho]
      norm_num [Nat.cast_add, Nat.cast_mul]
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      field_simp [hkR]
      ring_nf
  have hA_summable : Summable A :=
    putnam_1981_b5_summable_of_pair A hB_nonneg hA_zero hpair
  have hA_tsum : (∑' n : ℕ, A n) = 2 * Real.log 2 :=
    putnam_1981_b5_tsum_of_pair A hA_summable hpair
  have htarget :
      (∑' n : Set.Ici 1, B n / ((n : ℝ) * ((n : ℝ) + 1))) =
        ∑' n : ℕ, A n := by
    change (∑' n : Set.Ici (1 : ℕ), A n) = ∑' n : ℕ, A n
    rw [tsum_subtype]
    apply tsum_congr
    intro n
    by_cases hn : n ∈ Set.Ici (1 : ℕ)
    · simp [Set.indicator_of_mem hn, A]
    · have hn0 : n = 0 := by
        simp at hn
        omega
      simp [A, hn0]
  constructor
  · intro _
    trivial
  · intro _
    refine ⟨(4 : ℚ), ?_⟩
    rw [htarget, hA_tsum]
    have hpow := Real.log_pow (2 : ℝ) 2
    norm_num at hpow
    have hlog : 2 * Real.log 2 = Real.log (4 : ℝ) := hpow.symm
    rw [hlog, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    norm_num
