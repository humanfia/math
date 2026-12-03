import Mathlib

open Set Real

open Filter
open scoped BigOperators Topology

noncomputable section

abbrev putnam_1978_b2_solution : ℚ := 7 / 4
-- 7 / 4

private def putnam1978B2_H (n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range n, (1 : ℝ) / (r + 1)

private def putnam1978B2_posTerm (i j : ℕ) : ℝ :=
  (1 : ℝ) / (i ^ 2 * j + 2 * i * j + i * j ^ 2)

private def putnam1978B2_term (i j : ℕ) : ℝ :=
  putnam1978B2_posTerm (i + 1) (j + 1)

private def putnam1978B2_outerTerm (i : ℕ) : ℝ :=
  putnam1978B2_H (i + 3) / ((i + 1 : ℝ) * (i + 3 : ℝ))

private def putnam1978B2_tail (n : ℕ) : ℝ :=
  3 / (4 * (n + 1 : ℝ)) + 1 / (4 * (n + 2 : ℝ)) +
    putnam1978B2_H (n + 1) / (2 * (n + 1 : ℝ)) +
      putnam1978B2_H (n + 2) / (2 * (n + 2 : ℝ))

private def putnam1978B2_Hq (n : ℕ) : ℚ :=
  ∑ r ∈ Finset.range n, (1 : ℚ) / (r + 1)

private def putnam1978B2_posTermQ (i j : ℕ) : ℚ :=
  (1 : ℚ) / (i ^ 2 * j + 2 * i * j + i * j ^ 2)

private def putnam1978B2_termQ (i j : ℕ) : ℚ :=
  putnam1978B2_posTermQ (i + 1) (j + 1)

private def putnam1978B2_outerTermQ (i : ℕ) : ℚ :=
  putnam1978B2_Hq (i + 3) / ((i + 1 : ℚ) * (i + 3 : ℚ))

private lemma putnam1978B2_H_nonneg (n : ℕ) : 0 ≤ putnam1978B2_H n := by
  unfold putnam1978B2_H
  exact Finset.sum_nonneg fun r _ => by positivity

private lemma putnam1978B2_H_succ (n : ℕ) :
    putnam1978B2_H (n + 1) = putnam1978B2_H n + (1 : ℝ) / (n + 1) := by
  unfold putnam1978B2_H
  rw [Finset.sum_range_succ]

private lemma putnam1978B2_H_eq_harmonic (n : ℕ) :
    putnam1978B2_H n = ((harmonic n : ℚ) : ℝ) := by
  simp [putnam1978B2_H, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

private lemma putnam1978B2_Hq_cast (n : ℕ) :
    ((putnam1978B2_Hq n : ℚ) : ℝ) = putnam1978B2_H n := by
  simp [putnam1978B2_Hq, putnam1978B2_H, Rat.cast_sum, Rat.cast_natCast]

private lemma putnam1978B2_termQ_cast (i j : ℕ) :
    ((putnam1978B2_termQ i j : ℚ) : ℝ) = putnam1978B2_term i j := by
  simp [putnam1978B2_termQ, putnam1978B2_term, putnam1978B2_posTermQ,
    putnam1978B2_posTerm, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_natCast]

private lemma putnam1978B2_outerTermQ_cast (i : ℕ) :
    ((putnam1978B2_outerTermQ i : ℚ) : ℝ) = putnam1978B2_outerTerm i := by
  simp [putnam1978B2_outerTermQ, putnam1978B2_outerTerm, putnam1978B2_Hq_cast,
    Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]

private lemma putnam1978B2_H_div_tendsto_zero :
    Tendsto (fun n : ℕ => putnam1978B2_H n / (n : ℝ)) atTop (𝓝 0) := by
  have hsub :
      Tendsto (fun n : ℕ => ((harmonic n : ℚ) : ℝ) - Real.log (n : ℝ))
        atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log
  have hsubdiv :
      Tendsto
        (fun n : ℕ => (((harmonic n : ℚ) : ℝ) - Real.log (n : ℝ)) / (n : ℝ))
        atTop (𝓝 0) :=
    hsub.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlogdivR : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Asymptotics.IsLittleO.tendsto_div_nhds_zero Real.isLittleO_log_id_atTop
  have hlogdiv :
      Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    hlogdivR.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hmain :
      Tendsto (fun n : ℕ => ((harmonic n : ℚ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [sub_div, add_comm, add_left_comm, add_assoc] using hsubdiv.add hlogdiv
  simpa [putnam1978B2_H_eq_harmonic] using hmain

private lemma putnam1978B2_H_shift_div_tendsto_zero (k : ℕ) :
    Tendsto (fun n : ℕ => putnam1978B2_H (n + k) / ((n + k : ℕ) : ℝ))
      atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    putnam1978B2_H_div_tendsto_zero.comp (Filter.tendsto_add_atTop_nat k)

private lemma putnam1978B2_one_div_nat_add_tendsto_zero (k : ℕ) :
    Tendsto (fun n : ℕ => (1 : ℝ) / (n + k + 1 : ℝ)) atTop (𝓝 0) := by
  have hden :
      Tendsto (fun n : ℕ => (n : ℝ) + (k + 1 : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden

private lemma putnam1978B2_hasSum_telescope_one_div (r : ℕ) :
    HasSum (fun n : ℕ => (1 : ℝ) / (n + r + 1) - 1 / (n + r + 2))
      (1 / (r + 1 : ℝ)) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg ?_ _).2 ?_
  · intro n
    have hpos : 0 < (n + r + 1 : ℝ) := by positivity
    have hle : (n + r + 1 : ℝ) ≤ (n + r + 2 : ℝ) := by norm_num
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hpos hle)
  · have hsum : ∀ N : ℕ,
        (∑ n ∈ Finset.range N,
          ((1 : ℝ) / (n + r + 1) - 1 / (n + r + 2))) =
          1 / (r + 1 : ℝ) - 1 / (N + r + 1 : ℝ) := by
      intro N
      have h := Finset.sum_range_sub' (fun n : ℕ => (1 : ℝ) / (n + r + 1)) N
      calc
        (∑ n ∈ Finset.range N,
          ((1 : ℝ) / (n + r + 1) - 1 / (n + r + 2)))
            =
            ∑ n ∈ Finset.range N,
              ((1 : ℝ) / (n + r + 1) - 1 / ((n + 1 : ℕ) + r + 1)) := by
              apply Finset.sum_congr rfl
              intro x _
              have hx : (x + r + 2 : ℝ) = ((x + 1 : ℕ) + r + 1 : ℝ) := by
                norm_num [Nat.cast_add]
                ring_nf
              rw [hx]
        _ = 1 / (0 + r + 1 : ℝ) - 1 / (N + r + 1 : ℝ) := by
          simpa using h
        _ = 1 / (r + 1 : ℝ) - 1 / (N + r + 1 : ℝ) := by ring_nf
    have htail :
        Tendsto (fun N : ℕ => (1 : ℝ) / (N + r + 1 : ℝ)) atTop (𝓝 0) :=
      putnam1978B2_one_div_nat_add_tendsto_zero r
    have hlim :
        Tendsto (fun N : ℕ => 1 / (r + 1 : ℝ) - 1 / (N + r + 1 : ℝ))
          atTop (𝓝 (1 / (r + 1 : ℝ))) := by
      simpa using (tendsto_const_nhds (x := (1 / (r + 1 : ℝ))).sub htail)
    exact Filter.Tendsto.congr'
      (Eventually.of_forall fun N => (hsum N).symm)
      hlim

private lemma putnam1978B2_hasSum_one_div_mul_nat_add (k : ℕ) (hk : k ≠ 0) :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℝ) * (n + k + 1 : ℝ)))
      (putnam1978B2_H k / (k : ℝ)) := by
  have htel :
      HasSum
        (fun n : ℕ =>
          ∑ r ∈ Finset.range k,
            ((1 : ℝ) / (n + r + 1) - 1 / (n + r + 2)))
        (putnam1978B2_H k) := by
    simpa [putnam1978B2_H] using
      (hasSum_sum (s := Finset.range k)
        (fun r _ => putnam1978B2_hasSum_telescope_one_div r))
  have hscaled := htel.mul_left ((k : ℝ)⁻¹)
  have hcongr :
      HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℝ) * (n + k + 1 : ℝ)))
        ((k : ℝ)⁻¹ * putnam1978B2_H k) := by
    refine hscaled.congr_fun ?_
    intro n
    have hsum :
        (∑ r ∈ Finset.range k,
          ((1 : ℝ) / (n + r + 1) - 1 / (n + r + 2))) =
          1 / (n + 1 : ℝ) - 1 / (n + k + 1 : ℝ) := by
      have h := Finset.sum_range_sub' (fun r : ℕ => (1 : ℝ) / (n + r + 1)) k
      calc
        (∑ r ∈ Finset.range k,
          ((1 : ℝ) / (n + r + 1) - 1 / (n + r + 2)))
            =
            ∑ r ∈ Finset.range k,
              ((1 : ℝ) / (n + r + 1) - 1 / (n + (r + 1 : ℕ) + 1)) := by
              apply Finset.sum_congr rfl
              intro x _
              have hx : (n + x + 2 : ℝ) = (n + (x + 1 : ℕ) + 1 : ℝ) := by
                norm_num [Nat.cast_add]
                ring_nf
              rw [hx]
        _ = 1 / (n + 0 + 1 : ℝ) - 1 / (n + k + 1 : ℝ) := by
          simpa using h
        _ = 1 / (n + 1 : ℝ) - 1 / (n + k + 1 : ℝ) := by ring_nf
    rw [hsum]
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hnk : (n + k + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hkR, hn1, hnk]
    ring_nf
  simpa [div_eq_mul_inv, mul_comm] using hcongr

private lemma putnam1978B2_inner_hasSum_nat (i : ℕ) :
    HasSum (fun j : ℕ => putnam1978B2_term i j) (putnam1978B2_outerTerm i) := by
  have hk : i + 3 ≠ 0 := by omega
  have hbase := putnam1978B2_hasSum_one_div_mul_nat_add (i + 3) hk
  have hscaled := hbase.mul_left ((i + 1 : ℝ)⁻¹)
  have hcongr :
      HasSum (fun j : ℕ => putnam1978B2_term i j)
        ((i + 1 : ℝ)⁻¹ * (putnam1978B2_H (i + 3) / ((i + 3 : ℕ) : ℝ))) := by
    refine hscaled.congr_fun ?_
    intro j
    unfold putnam1978B2_term putnam1978B2_posTerm
    have hi : (i + 1 : ℝ) ≠ 0 := by positivity
    have hj : (j + 1 : ℝ) ≠ 0 := by positivity
    have hsum : (i + j + 4 : ℝ) ≠ 0 := by positivity
    norm_num [Nat.cast_add] at hi hj hsum ⊢
    field_simp [hi, hj, hsum]
    ring_nf
  convert hcongr using 1
  unfold putnam1978B2_outerTerm
  norm_num [Nat.cast_add]
  field_simp

private lemma putnam1978B2_inner_tsum_nat (i : ℕ) :
    (∑' j : ℕ, putnam1978B2_term i j) = putnam1978B2_outerTerm i :=
  (putnam1978B2_inner_hasSum_nat i).tsum_eq

private lemma putnam1978B2_tail_step (n : ℕ) :
    putnam1978B2_tail n - putnam1978B2_tail (n + 1) = putnam1978B2_outerTerm n := by
  unfold putnam1978B2_tail putnam1978B2_outerTerm
  have h2 := putnam1978B2_H_succ (n + 1)
  have h3 := putnam1978B2_H_succ (n + 2)
  rw [h3, h2]
  norm_num [Nat.cast_add] at *
  field_simp
  ring_nf

private lemma putnam1978B2_outer_partial_sum (N : ℕ) :
    (∑ i ∈ Finset.range N, putnam1978B2_outerTerm i) =
      (7 : ℝ) / 4 - putnam1978B2_tail N := by
  induction N with
  | zero =>
      norm_num [putnam1978B2_tail, putnam1978B2_H]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      rw [← putnam1978B2_tail_step N]
      ring_nf

private lemma putnam1978B2_tail_tendsto_zero :
    Tendsto putnam1978B2_tail atTop (𝓝 0) := by
  have h1 :
      Tendsto (fun n : ℕ => (3 : ℝ) / (4 * (n + 1 : ℝ))) atTop (𝓝 0) := by
    have h := (putnam1978B2_one_div_nat_add_tendsto_zero 0).const_mul ((3 : ℝ) / 4)
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  have h2 :
      Tendsto (fun n : ℕ => (1 : ℝ) / (4 * (n + 2 : ℝ))) atTop (𝓝 0) := by
    have h := (putnam1978B2_one_div_nat_add_tendsto_zero 1).const_mul ((1 : ℝ) / 4)
    convert h using 1
    · ext n
      field_simp
      ring_nf
    · ring_nf
  have h3 :
      Tendsto
        (fun n : ℕ => putnam1978B2_H (n + 1) / (2 * (n + 1 : ℝ))) atTop (𝓝 0) := by
    have h := (putnam1978B2_H_shift_div_tendsto_zero 1).const_mul ((1 : ℝ) / 2)
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  have h4 :
      Tendsto
        (fun n : ℕ => putnam1978B2_H (n + 2) / (2 * (n + 2 : ℝ))) atTop (𝓝 0) := by
    have h := (putnam1978B2_H_shift_div_tendsto_zero 2).const_mul ((1 : ℝ) / 2)
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  convert (h1.add h2).add (h3.add h4) using 1
  · ext n
    unfold putnam1978B2_tail
    ring_nf
  · norm_num

private lemma putnam1978B2_outer_hasSum :
    HasSum putnam1978B2_outerTerm ((7 : ℝ) / 4) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg ?_ _).2 ?_
  · intro n
    unfold putnam1978B2_outerTerm
    exact div_nonneg (putnam1978B2_H_nonneg _) (mul_nonneg (by positivity) (by positivity))
  · have hlim :
        Tendsto (fun n : ℕ => (7 : ℝ) / 4 - putnam1978B2_tail n) atTop (𝓝 ((7 : ℝ) / 4)) := by
      simpa using (tendsto_const_nhds (x := ((7 : ℝ) / 4))).sub putnam1978B2_tail_tendsto_zero
    simpa [putnam1978B2_outer_partial_sum] using hlim

private lemma putnam1978B2_inner_hasSum_nat_rat (i : ℕ) :
    HasSum (fun j : ℕ => putnam1978B2_termQ i j) (putnam1978B2_outerTermQ i) := by
  refine (Rat.isEmbedding_coe_real.isInducing.hasSum_iff
    (g := Rat.castHom ℝ) (fun j : ℕ => putnam1978B2_termQ i j)
      (putnam1978B2_outerTermQ i)).mp ?_
  convert putnam1978B2_inner_hasSum_nat i using 1
  · ext j
    exact putnam1978B2_termQ_cast i j
  · exact putnam1978B2_outerTermQ_cast i

private lemma putnam1978B2_inner_tsum_nat_rat (i : ℕ) :
    (∑' j : ℕ, putnam1978B2_termQ i j) = putnam1978B2_outerTermQ i :=
  (putnam1978B2_inner_hasSum_nat_rat i).tsum_eq

private lemma putnam1978B2_outer_hasSum_rat :
    HasSum putnam1978B2_outerTermQ ((7 : ℚ) / 4) := by
  refine (Rat.isEmbedding_coe_real.isInducing.hasSum_iff
    (g := Rat.castHom ℝ) putnam1978B2_outerTermQ ((7 : ℚ) / 4)).mp ?_
  convert putnam1978B2_outer_hasSum using 1
  · ext i
    exact putnam1978B2_outerTermQ_cast i
  · norm_num

private lemma putnam1978B2_rat_nat_tsum :
    (∑' i : ℕ, ∑' j : ℕ, putnam1978B2_termQ i j) = (7 : ℚ) / 4 := by
  calc
    (∑' i : ℕ, ∑' j : ℕ, putnam1978B2_termQ i j)
        = ∑' i : ℕ, putnam1978B2_outerTermQ i := by
          exact tsum_congr fun i => putnam1978B2_inner_tsum_nat_rat i
    _ = (7 : ℚ) / 4 := putnam1978B2_outer_hasSum_rat.tsum_eq

private lemma putnam1978B2_rat_pnat_tsum :
    (∑' i : ℕ+, ∑' j : ℕ+,
      (1 : ℚ) / (i ^ 2 * j + 2 * i * j + i * j ^ 2)) = (7 : ℚ) / 4 := by
  change (∑' i : ℕ+, ∑' j : ℕ+, putnam1978B2_posTermQ (i : ℕ) (j : ℕ)) =
    (7 : ℚ) / 4
  rw [← Equiv.pnatEquivNat.symm.tsum_eq
    (fun i : ℕ+ => ∑' j : ℕ+, putnam1978B2_posTermQ (i : ℕ) (j : ℕ))]
  refine Eq.trans (tsum_congr fun i => ?_) putnam1978B2_rat_nat_tsum
  rw [← Equiv.pnatEquivNat.symm.tsum_eq
    (fun j : ℕ+ => putnam1978B2_posTermQ ((Equiv.pnatEquivNat.symm i : ℕ)) (j : ℕ))]
  apply tsum_congr
  intro j
  simp [putnam1978B2_termQ, putnam1978B2_posTermQ, Equiv.pnatEquivNat]

/--
Find
\[
\sum_{i=1}^{\infty} \sum_{j=1}^{\infty} \frac{1}{i^2j + 2ij + ij^2}.
\]
-/
theorem putnam_1978_b2
: (∑' i : ℕ+, ∑' j : ℕ+, (1 : ℚ) / (i ^ 2 * j + 2 * i * j + i * j ^ 2) = putnam_1978_b2_solution) :=
by
  simpa [putnam_1978_b2_solution] using putnam1978B2_rat_pnat_tsum
