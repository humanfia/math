import Mathlib

open Filter Topology Nat

private noncomputable def putnam_1990_b2_q (x z : ℝ) (n : ℕ) : ℝ :=
  (1 - z * x ^ n) / (z - x ^ n)

private noncomputable def putnam_1990_b2_Q (x z : ℝ) (n : ℕ) : ℝ :=
  (Finset.Icc 1 n).prod fun i => putnam_1990_b2_q x z i

private def putnam_1990_b2_natEquivIciOne : ℕ ≃ Set.Ici (1 : ℕ) where
  toFun n := ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n)⟩
  invFun j := j.1 - 1
  left_inv n := by simp
  right_inv j := by
    ext
    exact Nat.sub_add_cancel j.2

private lemma putnam_1990_b2_abs_bound_shift_of_eventually_contract
    (u : ℕ → ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hcontract : ∀ᶠ n in atTop, |u (n + 1)| ≤ r * |u n|) :
    ∃ N : ℕ, ∀ k : ℕ, |u (N + k)| ≤ |u N| * r ^ k := by
  rcases eventually_atTop.1 hcontract with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro k
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hc := hN (N + k) (Nat.le_add_right N k)
      calc
        |u (N + (k + 1))| = |u ((N + k) + 1)| := by
          rw [Nat.add_assoc]
        _ ≤ r * |u (N + k)| := hc
        _ ≤ r * (|u N| * r ^ k) := by
          exact mul_le_mul_of_nonneg_left ih hr0
        _ = |u N| * r ^ (k + 1) := by ring

private lemma putnam_1990_b2_tendsto_zero_of_eventually_abs_succ_le
    (u : ℕ → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcontract : ∀ᶠ n in atTop, |u (n + 1)| ≤ r * |u n|) :
    Tendsto u atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  rcases putnam_1990_b2_abs_bound_shift_of_eventually_contract u hr0 hcontract with
    ⟨N, hbound_shift⟩
  let C : ℝ := |u N|
  have hbound : ∀ᶠ n in atTop, |u n| ≤ C * r ^ (n - N) := by
    refine eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    have h := hbound_shift (n - N)
    simpa [C, Nat.add_sub_of_le hn] using h
  have hrabs : |r| < 1 := by
    simpa [abs_of_nonneg hr0] using hr1
  have hpow : Tendsto (fun n : ℕ => C * r ^ (n - N)) atTop (𝓝 0) := by
    have hbase :=
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hrabs).comp (tendsto_sub_atTop_nat N)
    simpa using
      (tendsto_const_nhds.mul hbase :
        Tendsto (fun n : ℕ => C * r ^ (n - N)) atTop (𝓝 (C * 0)))
  exact squeeze_zero' (Filter.Eventually.of_forall fun n => abs_nonneg (u n)) hbound hpow

private lemma putnam_1990_b2_summable_norm_succ_sub_of_eventually_abs_succ_le
    (u : ℕ → ℝ) {r : ℝ} (hrpos : 0 < r) (hr1 : r < 1)
    (hcontract : ∀ᶠ n in atTop, |u (n + 1)| ≤ r * |u n|) :
    Summable fun n : ℕ => ‖u (n + 1) - u n‖ := by
  have hr0 : 0 ≤ r := le_of_lt hrpos
  have hr_ne : r ≠ 0 := ne_of_gt hrpos
  rcases putnam_1990_b2_abs_bound_shift_of_eventually_contract u hr0 hcontract with
    ⟨N, hbound_shift⟩
  let C0 : ℝ := |u N|
  let D : ℝ := C0 / r ^ N
  have habs_bound : ∀ᶠ n in atTop, |u n| ≤ D * r ^ n := by
    refine eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    have h := hbound_shift (n - N)
    have hpow : r ^ n = r ^ N * r ^ (n - N) := by
      rw [← pow_add, Nat.add_sub_of_le hn]
    calc
      |u n| = |u (N + (n - N))| := by rw [Nat.add_sub_of_le hn]
      _ ≤ C0 * r ^ (n - N) := by simpa [C0] using h
      _ = D * r ^ n := by
        dsimp [D]
        rw [hpow]
        field_simp [pow_ne_zero N hr_ne]
  have habs_bound_succ : ∀ᶠ n in atTop, |u (n + 1)| ≤ D * r ^ (n + 1) :=
    (tendsto_add_atTop_nat 1).eventually habs_bound
  let E : ℝ := D * (r + 1)
  have hrabs : |r| < 1 := by
    simpa [abs_of_nonneg hr0] using hr1
  have hg : Summable fun n : ℕ => E * r ^ n :=
    Summable.mul_left E (summable_geometric_of_norm_lt_one (R := ℝ) (by rwa [Real.norm_eq_abs]))
  refine Summable.of_norm_bounded_eventually_nat
    (f := fun n : ℕ => ‖u (n + 1) - u n‖) hg ?_
  filter_upwards [habs_bound, habs_bound_succ] with n hn hsucc
  have hnorm : ‖(‖u (n + 1) - u n‖ : ℝ)‖ = ‖u (n + 1) - u n‖ := by
    simp
  rw [hnorm]
  calc
    ‖u (n + 1) - u n‖ ≤ ‖u (n + 1)‖ + ‖u n‖ := norm_sub_le _ _
    _ = |u (n + 1)| + |u n| := by simp [Real.norm_eq_abs]
    _ ≤ D * r ^ (n + 1) + D * r ^ n := add_le_add hsucc hn
    _ = E * r ^ n := by
      dsimp [E]
      rw [pow_succ]
      ring

private lemma putnam_1990_b2_z_sub_pow_ne_zero
    (x z : ℝ) (xlt1 : |x| < 1) (zgt1 : |z| > 1)
    {i : ℕ} (hi : 1 ≤ i) :
    z - x ^ i ≠ 0 := by
  intro h
  have hz_eq : z = x ^ i := by linarith
  have hpowlt : |x ^ i| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) xlt1 (by omega)
  have : |z| < 1 := by
    simpa [hz_eq] using hpowlt
  linarith

private lemma putnam_1990_b2_q_tendsto
    (x z : ℝ) (xlt1 : |x| < 1) (hz : z ≠ 0) :
    Tendsto (putnam_1990_b2_q x z) atTop (𝓝 (1 / z)) := by
  have hxpow : Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one xlt1
  have hnum : Tendsto (fun n : ℕ => 1 - z * x ^ n) atTop (𝓝 (1 - z * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hxpow)
  have hden : Tendsto (fun n : ℕ => z - x ^ n) atTop (𝓝 (z - 0)) :=
    tendsto_const_nhds.sub hxpow
  have hlim :
      Tendsto (fun n : ℕ => (1 - z * x ^ n) / (z - x ^ n)) atTop
        (𝓝 ((1 - z * 0) / (z - 0))) :=
    hnum.div hden (by simpa using hz)
  rw [show putnam_1990_b2_q x z = fun n : ℕ => (1 - z * x ^ n) / (z - x ^ n) from rfl]
  simpa [hz] using hlim

private lemma putnam_1990_b2_Q_succ (x z : ℝ) (n : ℕ) :
    putnam_1990_b2_Q x z (n + 1) =
      putnam_1990_b2_Q x z n * putnam_1990_b2_q x z (n + 1) := by
  simpa [putnam_1990_b2_Q] using
    (Finset.prod_Icc_succ_top (a := 1) (b := n) (by omega)
      (fun i : ℕ => putnam_1990_b2_q x z i))

private lemma putnam_1990_b2_Q_eventually_contract
    (x z : ℝ) (xlt1 : |x| < 1) (zgt1 : |z| > 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ᶠ n in atTop,
        |putnam_1990_b2_Q x z (n + 1)| ≤ r * |putnam_1990_b2_Q x z n| := by
  have hzabspos : 0 < |z| := by linarith [zgt1]
  have hz : z ≠ 0 := abs_pos.mp hzabspos
  have hq := putnam_1990_b2_q_tendsto x z xlt1 hz
  have hone : |(1 : ℝ) / z| < 1 := by
    rw [abs_div, abs_one]
    rw [div_lt_one hzabspos]
    simpa using zgt1
  let r : ℝ := (|(1 : ℝ) / z| + 1) / 2
  have hrpos : 0 < r := by
    have hnon : 0 ≤ |(1 : ℝ) / z| := abs_nonneg _
    dsimp [r]
    nlinarith
  have hlt_r : |(1 : ℝ) / z| < r := by
    dsimp [r]
    nlinarith
  have hr1 : r < 1 := by
    dsimp [r]
    nlinarith
  have hq_bound : ∀ᶠ n in atTop, |putnam_1990_b2_q x z (n + 1)| ≤ r := by
    have hshift :
        Tendsto (fun n : ℕ => putnam_1990_b2_q x z (n + 1)) atTop (𝓝 (1 / z)) :=
      hq.comp (tendsto_add_atTop_nat 1)
    have habs :
        Tendsto (fun n : ℕ => |putnam_1990_b2_q x z (n + 1)|) atTop
          (𝓝 |(1 : ℝ) / z|) :=
      hshift.abs
    exact (habs.eventually (Iio_mem_nhds hlt_r)).mono fun n hn => le_of_lt hn
  refine ⟨r, hrpos, hr1, ?_⟩
  filter_upwards [hq_bound] with n hn
  rw [putnam_1990_b2_Q_succ]
  calc
    |putnam_1990_b2_Q x z n * putnam_1990_b2_q x z (n + 1)|
        = |putnam_1990_b2_Q x z n| * |putnam_1990_b2_q x z (n + 1)| := by
          rw [abs_mul]
    _ ≤ |putnam_1990_b2_Q x z n| * r := by
          exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
    _ = r * |putnam_1990_b2_Q x z n| := by ring

private lemma putnam_1990_b2_Q_tendsto_zero
    (x z : ℝ) (xlt1 : |x| < 1) (zgt1 : |z| > 1) :
    Tendsto (putnam_1990_b2_Q x z) atTop (𝓝 0) := by
  rcases putnam_1990_b2_Q_eventually_contract x z xlt1 zgt1 with
    ⟨r, hrpos, hr1, hcontract⟩
  exact putnam_1990_b2_tendsto_zero_of_eventually_abs_succ_le
    (putnam_1990_b2_Q x z) (le_of_lt hrpos) hr1 hcontract

private lemma putnam_1990_b2_Q_summable_norm_succ_sub
    (x z : ℝ) (xlt1 : |x| < 1) (zgt1 : |z| > 1) :
    Summable fun n : ℕ =>
      ‖putnam_1990_b2_Q x z (n + 1) - putnam_1990_b2_Q x z n‖ := by
  rcases putnam_1990_b2_Q_eventually_contract x z xlt1 zgt1 with
    ⟨r, hrpos, hr1, hcontract⟩
  exact putnam_1990_b2_summable_norm_succ_sub_of_eventually_abs_succ_le
    (putnam_1990_b2_Q x z) hrpos hr1 hcontract

private lemma putnam_1990_b2_fin_prod_succ_eq_zero_mul_Icc
    {M : Type} [CommMonoid M] (f : ℕ → M) (j : ℕ) :
    (∏ i : Fin (j + 1), f (i : ℕ)) = f 0 * (Finset.Icc 1 j).prod f := by
  calc
    (∏ i : Fin (j + 1), f (i : ℕ)) = (Finset.range (j + 1)).prod f := by
      simpa using (Fin.prod_univ_eq_prod_range f (j + 1))
    _ = ((Finset.range j).prod fun k => f (k + 1)) * f 0 := by
      rw [Finset.prod_range_succ']
    _ = (Finset.Icc 1 j).prod f * f 0 := by
      congr 1
      rw [Finset.range_eq_Ico, Finset.prod_Ico_add' f 0 j 1]
      simp [Finset.Ico_add_one_right_eq_Icc]
    _ = f 0 * (Finset.Icc 1 j).prod f := by rw [mul_comm]

private lemma putnam_1990_b2_set_Icc_prod_eq_finset_prod (f : ℕ → ℝ) (a b : ℕ) :
    (∏ i : Set.Icc a b, f (i : ℕ)) = (Finset.Icc a b).prod f := by
  calc
    (∏ i : Set.Icc a b, f (i : ℕ)) = ∏ i ∈ (Set.Icc a b).toFinset, f i := by
      exact Finset.prod_set_coe (s := Set.Icc a b) (f := f)
    _ = (Finset.Icc a b).prod f := by rw [Set.toFinset_Icc]

private lemma putnam_1990_b2_P_succ_eq_Q
    (x z : ℝ) (P : ℕ → ℝ) (xlt1 : |x| < 1) (zgt1 : |z| > 1)
    (hP : ∀ j ≥ 1,
      P j =
        (∏ i : Fin j, (1 - z * x ^ (i : ℕ))) /
          (∏ i : Set.Icc 1 j, (z - x ^ (i : ℕ))))
    (m : ℕ) :
    P (m + 1) =
      (1 - z) / (z - x ^ (m + 1)) * putnam_1990_b2_Q x z m := by
  have hPm := hP (m + 1) (by omega)
  rw [hPm]
  have hnum :
      (∏ i : Fin (m + 1), (1 - z * x ^ (i : ℕ))) =
        (1 - z) * (Finset.Icc 1 m).prod (fun i => 1 - z * x ^ i) := by
    simpa using
      putnam_1990_b2_fin_prod_succ_eq_zero_mul_Icc
        (fun i : ℕ => 1 - z * x ^ i) m
  have hden :
      (∏ i : Set.Icc 1 (m + 1), (z - x ^ (i : ℕ))) =
        (Finset.Icc 1 m).prod (fun i => z - x ^ i) * (z - x ^ (m + 1)) := by
    calc
      (∏ i : Set.Icc 1 (m + 1), (z - x ^ (i : ℕ))) =
          (Finset.Icc 1 (m + 1)).prod (fun i => z - x ^ i) := by
            exact putnam_1990_b2_set_Icc_prod_eq_finset_prod
              (fun i => z - x ^ i) 1 (m + 1)
      _ = (Finset.Icc 1 m).prod (fun i => z - x ^ i) * (z - x ^ (m + 1)) := by
            rw [Finset.prod_Icc_succ_top]
            omega
  rw [hnum, hden]
  unfold putnam_1990_b2_Q putnam_1990_b2_q
  rw [Finset.prod_div_distrib]
  let A := (Finset.Icc 1 m).prod fun i => 1 - z * x ^ i
  let B := (Finset.Icc 1 m).prod fun i => z - x ^ i
  let d := z - x ^ (m + 1)
  have hB : B ≠ 0 := by
    dsimp [B]
    exact Finset.prod_ne_zero_iff.mpr (by
      intro i hi
      exact putnam_1990_b2_z_sub_pow_ne_zero x z xlt1 zgt1 (by simp at hi; omega))
  have hd : d ≠ 0 := by
    dsimp [d]
    exact putnam_1990_b2_z_sub_pow_ne_zero x z xlt1 zgt1 (by omega)
  change ((1 - z) * A) / (B * d) = (1 - z) / d * (A / B)
  field_simp [hB, hd]

private lemma putnam_1990_b2_term_eq_Q_sub
    (x z : ℝ) (P : ℕ → ℝ) (xlt1 : |x| < 1) (zgt1 : |z| > 1)
    (hP : ∀ j ≥ 1,
      P j =
        (∏ i : Fin j, (1 - z * x ^ (i : ℕ))) /
          (∏ i : Set.Icc 1 j, (z - x ^ (i : ℕ))))
    (m : ℕ) :
    (1 + x ^ (m + 1)) * P (m + 1) =
      putnam_1990_b2_Q x z (m + 1) - putnam_1990_b2_Q x z m := by
  rw [putnam_1990_b2_P_succ_eq_Q x z P xlt1 zgt1 hP m, putnam_1990_b2_Q_succ]
  unfold putnam_1990_b2_q
  let A := putnam_1990_b2_Q x z m
  let d := z - x ^ (m + 1)
  have hd : d ≠ 0 := by
    dsimp [d]
    exact putnam_1990_b2_z_sub_pow_ne_zero x z xlt1 zgt1 (by omega)
  change
    (1 + x ^ (m + 1)) * ((1 - z) / d * A) =
      A * ((1 - z * x ^ (m + 1)) / d) - A
  field_simp [hd]
  ring

/--
Prove that for $|x|<1$, $|z|>1$, $1+\sum_{j=1}^\infty (1+x^j)P_j=0$, where $P_j$ is $\frac{(1-z)(1-zx)(1-zx^2) \cdots (1-zx^{j-1})}{(z-x)(z-x^2)(z-x^3) \cdots (z-x^j)}$.
-/
theorem putnam_1990_b2
(x z : ℝ)
(P : ℕ → ℝ)
(xlt1 : |x| < 1)
(zgt1 : |z| > 1)
(hP : ∀ j ≥ 1, P j = (∏ i : Fin j, (1 - z * x ^ (i : ℕ))) / (∏ i : Set.Icc 1 j, (z - x ^ (i : ℕ))))
: 1 + (∑' j : Set.Ici 1, (1 + x ^ (j : ℕ)) * P j) = 0 :=
by
  classical
  let T : ℕ → ℝ := fun m => (1 + x ^ (m + 1)) * P (m + 1)
  have hterm : ∀ m : ℕ,
      T m = putnam_1990_b2_Q x z (m + 1) - putnam_1990_b2_Q x z m := by
    intro m
    exact putnam_1990_b2_term_eq_Q_sub x z P xlt1 zgt1 hP m
  have hsum_range : ∀ N : ℕ,
      (Finset.range N).sum T = putnam_1990_b2_Q x z N - 1 := by
    intro N
    induction N with
    | zero =>
        simp [T, putnam_1990_b2_Q]
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        change putnam_1990_b2_Q x z N - 1 + T N =
          putnam_1990_b2_Q x z (N + 1) - 1
        rw [hterm N]
        ring
  have hQzero : Tendsto (putnam_1990_b2_Q x z) atTop (𝓝 0) :=
    putnam_1990_b2_Q_tendsto_zero x z xlt1 zgt1
  have hpartial : Tendsto (fun N : ℕ => (Finset.range N).sum T) atTop (𝓝 (-1)) := by
    have hlim :
        Tendsto (fun N : ℕ => putnam_1990_b2_Q x z N - 1) atTop (𝓝 (0 - 1)) :=
      hQzero.sub tendsto_const_nhds
    simpa [hsum_range] using hlim
  have hdiff_summable :
      Summable fun n : ℕ =>
        ‖putnam_1990_b2_Q x z (n + 1) - putnam_1990_b2_Q x z n‖ :=
    putnam_1990_b2_Q_summable_norm_succ_sub x z xlt1 zgt1
  have hT_summable_norm : Summable fun n : ℕ => ‖T n‖ :=
    hdiff_summable.congr fun n => (congrArg norm (hterm n)).symm
  have hT_hasSum : HasSum T (-1) :=
    (hasSum_iff_tendsto_nat_of_summable_norm hT_summable_norm).2 hpartial
  let F : Set.Ici (1 : ℕ) → ℝ := fun j => (1 + x ^ (j : ℕ)) * P (j : ℕ)
  have hF_hasSum : HasSum F (-1) := by
    exact (putnam_1990_b2_natEquivIciOne.hasSum_iff (f := F) (a := (-1 : ℝ))).mp
      (by
        simpa [T, F, Function.comp_def, putnam_1990_b2_natEquivIciOne] using hT_hasSum)
  have htsum : (∑' j : Set.Ici (1 : ℕ), F j) = -1 := hF_hasSum.tsum_eq
  simp [F, htsum]
