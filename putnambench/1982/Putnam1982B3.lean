import Mathlib

open Set Function Filter Topology Polynomial Real
open scoped BigOperators

noncomputable abbrev putnam_1982_b3_solution : ℝ := (4 / 3) * (Real.sqrt 2 - 1)
-- 4/3 * (Real.sqrt 2 - 1)

private def putnam_1982_b3_fiber (n m : ℕ) :
    Finset (Finset.Icc 1 n × Finset.Icc 1 n) :=
  (Finset.univ : Finset (Finset.Icc 1 n × Finset.Icc 1 n)).filter
    (fun x => x.1.1 + x.2.1 = m^2)

private noncomputable def putnam_1982_b3_squarePairs (n : ℕ) :
    Finset (Finset.Icc 1 n × Finset.Icc 1 n) := by
  classical
  exact (Finset.univ : Finset (Finset.Icc 1 n × Finset.Icc 1 n)).filter
    (fun x => ∃ m : ℕ, m^2 = x.1.1 + x.2.1)

private noncomputable def putnam_1982_b3_Q (x : ℝ) : ℝ :=
  x * (x + 1) * (2 * x + 1) / 6

private noncomputable def putnam_1982_b3_countFormula (n : ℕ) : ℝ :=
  let a : ℝ := Nat.sqrt (n + 1)
  let b : ℝ := Nat.sqrt (2 * n)
  2 * putnam_1982_b3_Q a - putnam_1982_b3_Q b - a +
    (b - a) * (2 * (n : ℝ) + 1)

private lemma putnam_1982_b3_card_pairs_sum_low (n k : ℕ) (hkn : k ≤ n + 1) :
    ((Finset.univ : Finset (Finset.Icc 1 n × Finset.Icc 1 n)).filter
      (fun x => x.1.1 + x.2.1 = k)).card = k - 1 := by
  let S : Set (Finset.Icc 1 n × Finset.Icc 1 n) :=
    {x | x.1.1 + x.2.1 = k}
  have hcardS : Fintype.card S =
      ((Finset.univ : Finset (Finset.Icc 1 n × Finset.Icc 1 n)).filter
        (fun x => x.1.1 + x.2.1 = k)).card := by
    exact Fintype.card_ofFinset _ (by intro x; simp [S])
  have hequiv : S ≃ (Finset.Icc 1 (k - 1)) := by
    refine
      { toFun := ?toFun
        invFun := ?invFun
        left_inv := ?left_inv
        right_inv := ?right_inv }
    · intro x
      refine ⟨x.1.1.1, ?_⟩
      have hxsum : x.1.1.1 + x.1.2.1 = k := x.2
      have hc1 : 1 ≤ x.1.1.1 := (Finset.mem_Icc.mp x.1.1.2).1
      have hd1 : 1 ≤ x.1.2.1 := (Finset.mem_Icc.mp x.1.2.2).1
      rw [Finset.mem_Icc]
      constructor
      · exact hc1
      · omega
    · intro c
      have hcI := Finset.mem_Icc.mp c.2
      have hc1 : 1 ≤ c.1 := hcI.1
      have hck : c.1 ≤ k - 1 := hcI.2
      have hclt : c.1 < k := by omega
      refine ⟨(⟨c.1, ?hc_n⟩, ⟨k - c.1, ?hd_n⟩), ?hsum⟩
      · rw [Finset.mem_Icc]
        constructor
        · exact hc1
        · omega
      · rw [Finset.mem_Icc]
        constructor
        · exact Nat.succ_le_of_lt (Nat.sub_pos_of_lt hclt)
        · rw [Nat.sub_le_iff_le_add]
          omega
      · dsimp
        exact Nat.add_sub_of_le (Nat.le_of_lt hclt)
    · intro x
      rcases x with ⟨⟨c, d⟩, hsum⟩
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        rfl
      · apply Subtype.ext
        dsimp
        have hsum' : c.1 + d.1 = k := hsum
        omega
    · intro c
      apply Subtype.ext
      simp
  calc
    ((Finset.univ : Finset (Finset.Icc 1 n × Finset.Icc 1 n)).filter
      (fun x => x.1.1 + x.2.1 = k)).card
        = Fintype.card S := hcardS.symm
    _ = Fintype.card (Finset.Icc 1 (k - 1)) := Fintype.card_congr hequiv
    _ = (Finset.Icc 1 (k - 1)).card := Fintype.card_coe _
    _ = k - 1 := by
      rw [Nat.card_Icc]
      omega

private lemma putnam_1982_b3_card_pairs_sum_high (n k : ℕ)
    (hkn : n + 1 < k) (hk2n : k ≤ 2 * n) :
    ((Finset.univ : Finset (Finset.Icc 1 n × Finset.Icc 1 n)).filter
      (fun x => x.1.1 + x.2.1 = k)).card = 2 * n + 1 - k := by
  let S : Set (Finset.Icc 1 n × Finset.Icc 1 n) :=
    {x | x.1.1 + x.2.1 = k}
  have hcardS : Fintype.card S =
      ((Finset.univ : Finset (Finset.Icc 1 n × Finset.Icc 1 n)).filter
        (fun x => x.1.1 + x.2.1 = k)).card := by
    exact Fintype.card_ofFinset _ (by intro x; simp [S])
  have hequiv : S ≃ (Finset.Icc (k - n) n) := by
    refine
      { toFun := ?toFun
        invFun := ?invFun
        left_inv := ?left_inv
        right_inv := ?right_inv }
    · intro x
      refine ⟨x.1.1.1, ?_⟩
      have hxsum : x.1.1.1 + x.1.2.1 = k := x.2
      have hc_le_n : x.1.1.1 ≤ n := (Finset.mem_Icc.mp x.1.1.2).2
      have hd_le_n : x.1.2.1 ≤ n := (Finset.mem_Icc.mp x.1.2.2).2
      rw [Finset.mem_Icc]
      constructor
      · rw [Nat.sub_le_iff_le_add]
        omega
      · exact hc_le_n
    · intro c
      have hcI := Finset.mem_Icc.mp c.2
      have hckn : k - n ≤ c.1 := hcI.1
      have hc_le_n : c.1 ≤ n := hcI.2
      have hclt : c.1 < k := by omega
      refine ⟨(⟨c.1, ?hc_n⟩, ⟨k - c.1, ?hd_n⟩), ?hsum⟩
      · rw [Finset.mem_Icc]
        constructor
        · have : 1 ≤ k - n := by omega
          omega
        · exact hc_le_n
      · rw [Finset.mem_Icc]
        constructor
        · exact Nat.succ_le_of_lt (Nat.sub_pos_of_lt hclt)
        · rw [Nat.sub_le_iff_le_add]
          omega
      · dsimp
        exact Nat.add_sub_of_le (Nat.le_of_lt hclt)
    · intro x
      rcases x with ⟨⟨c, d⟩, hsum⟩
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        rfl
      · apply Subtype.ext
        dsimp
        have hsum' : c.1 + d.1 = k := hsum
        omega
    · intro c
      apply Subtype.ext
      simp
  calc
    ((Finset.univ : Finset (Finset.Icc 1 n × Finset.Icc 1 n)).filter
      (fun x => x.1.1 + x.2.1 = k)).card
        = Fintype.card S := hcardS.symm
    _ = Fintype.card (Finset.Icc (k - n) n) := Fintype.card_congr hequiv
    _ = (Finset.Icc (k - n) n).card := Fintype.card_coe _
    _ = 2 * n + 1 - k := by
      rw [Nat.card_Icc]
      omega

private lemma putnam_1982_b3_squarePairs_eq_biUnion (n : ℕ) :
    putnam_1982_b3_squarePairs n =
      (Finset.Icc 1 (Nat.sqrt (2 * n))).biUnion (putnam_1982_b3_fiber n) := by
  classical
  ext x
  simp [putnam_1982_b3_squarePairs, putnam_1982_b3_fiber]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_, hm.symm⟩
    have hc1 : 1 ≤ x.1.1 := (Finset.mem_Icc.mp x.1.2).1
    have hd1 : 1 ≤ x.2.1 := (Finset.mem_Icc.mp x.2.2).1
    have hc2 : x.1.1 ≤ n := (Finset.mem_Icc.mp x.1.2).2
    have hd2 : x.2.1 ≤ n := (Finset.mem_Icc.mp x.2.2).2
    constructor
    · have hmpos : 0 < m := by
        by_contra hnot
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos hnot
        subst m
        omega
      exact hmpos
    · rw [Nat.le_sqrt']
      omega
  · rintro ⟨m, _hmI, hm⟩
    exact ⟨m, hm.symm⟩

private lemma putnam_1982_b3_squarePairs_card_nat_formula (n : ℕ) (hn : 1 ≤ n) :
    (putnam_1982_b3_squarePairs n).card =
      (∑ m ∈ Finset.Icc 1 (Nat.sqrt (n + 1)), (m^2 - 1)) +
      (∑ m ∈ Finset.Icc (Nat.sqrt (n + 1) + 1) (Nat.sqrt (2 * n)),
        (2 * n + 1 - m^2)) := by
  classical
  let a := Nat.sqrt (n + 1)
  let b := Nat.sqrt (2 * n)
  have hcard : (putnam_1982_b3_squarePairs n).card =
      ∑ m ∈ Finset.Icc 1 b, (putnam_1982_b3_fiber n m).card := by
    rw [putnam_1982_b3_squarePairs_eq_biUnion]
    rw [Finset.card_biUnion]
    intro m _hm l _hl hne
    change Disjoint (putnam_1982_b3_fiber n m) (putnam_1982_b3_fiber n l)
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp [putnam_1982_b3_fiber] at hx hx'
    have hsq : m^2 = l^2 := by omega
    exact hne ((Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0)) hsq)
  have hab : a ≤ b := by
    apply Nat.sqrt_le_sqrt
    omega
  have hpart : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
    ext m
    simp [Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp [Finset.mem_Icc] at hm1 hm2
    omega
  rw [hcard, hpart, Finset.sum_union hdisj]
  congr 1
  · apply Finset.sum_congr rfl
    intro m hm
    simp [putnam_1982_b3_fiber]
    have hmI := Finset.mem_Icc.mp hm
    have hmle : m^2 ≤ n + 1 := by
      exact (Nat.le_sqrt'.mp hmI.2)
    exact putnam_1982_b3_card_pairs_sum_low n (m^2) hmle
  · apply Finset.sum_congr rfl
    intro m hm
    simp [putnam_1982_b3_fiber]
    have hmI := Finset.mem_Icc.mp hm
    have hgt : n + 1 < m^2 := by
      have ham : a < m := by omega
      exact (Nat.sqrt_lt' (m := n + 1) (n := m)).mp ham
    have hle : m^2 ≤ 2 * n := by
      exact (Nat.le_sqrt'.mp hmI.2)
    exact putnam_1982_b3_card_pairs_sum_high n (m^2) hgt hle

private lemma putnam_1982_b3_sum_Icc_sq_real (a : ℕ) :
    (∑ m ∈ Finset.Icc 1 a, (m : ℝ)^2) = putnam_1982_b3_Q a := by
  induction a with
  | zero => simp [putnam_1982_b3_Q]
  | succ a ih =>
      have hnot : a + 1 ∉ Finset.Icc 1 a := by
        rw [Finset.mem_Icc]
        omega
      have hIcc : Finset.Icc 1 (a + 1) = insert (a + 1) (Finset.Icc 1 a) := by
        ext x
        rw [Finset.mem_Icc]
        simp [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnot, ih]
      simp [putnam_1982_b3_Q, Nat.cast_add, Nat.cast_one]
      ring_nf

private lemma putnam_1982_b3_sum_Icc_sq_sub_one_real (a : ℕ) :
    (∑ m ∈ Finset.Icc 1 a, ((m : ℝ)^2 - 1)) = putnam_1982_b3_Q a - a := by
  rw [Finset.sum_sub_distrib, putnam_1982_b3_sum_Icc_sq_real]
  simp [Nat.card_Icc]

private lemma putnam_1982_b3_sum_Icc_succ_sq_real (a b : ℕ) (hab : a ≤ b) :
    (∑ m ∈ Finset.Icc (a + 1) b, (m : ℝ)^2) =
      putnam_1982_b3_Q b - putnam_1982_b3_Q a := by
  have hpart : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
    ext m
    simp [Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp [Finset.mem_Icc] at hm1 hm2
    omega
  have htotal : (∑ m ∈ Finset.Icc 1 a, (m : ℝ)^2) +
        (∑ m ∈ Finset.Icc (a + 1) b, (m : ℝ)^2) = putnam_1982_b3_Q b := by
    rw [← Finset.sum_union hdisj, ← hpart, putnam_1982_b3_sum_Icc_sq_real]
  have hlow : (∑ m ∈ Finset.Icc 1 a, (m : ℝ)^2) = putnam_1982_b3_Q a :=
    putnam_1982_b3_sum_Icc_sq_real a
  linarith

private lemma putnam_1982_b3_sum_Icc_high_real (n a b : ℕ) (hab : a ≤ b) :
    (∑ m ∈ Finset.Icc (a + 1) b, ((2 * (n : ℝ) + 1) - (m : ℝ)^2)) =
      ((b : ℝ) - a) * (2 * (n : ℝ) + 1) -
        (putnam_1982_b3_Q b - putnam_1982_b3_Q a) := by
  rw [Finset.sum_sub_distrib, putnam_1982_b3_sum_Icc_succ_sq_real a b hab]
  rw [Finset.sum_const]
  simp [nsmul_eq_mul, Nat.card_Icc]
  rw [Nat.cast_sub hab]
  ring_nf

private lemma putnam_1982_b3_squarePairs_card_real_formula (n : ℕ) (hn : 1 ≤ n) :
    ((putnam_1982_b3_squarePairs n).card : ℝ) = putnam_1982_b3_countFormula n := by
  let a := Nat.sqrt (n + 1)
  let b := Nat.sqrt (2 * n)
  have hab : a ≤ b := by
    apply Nat.sqrt_le_sqrt
    omega
  have hnat := putnam_1982_b3_squarePairs_card_nat_formula n hn
  rw [hnat, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  have hlow_cast :
      (∑ m ∈ Finset.Icc 1 a, ((m ^ 2 - 1 : ℕ) : ℝ)) =
        ∑ m ∈ Finset.Icc 1 a, ((m : ℝ)^2 - 1) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hmI := Finset.mem_Icc.mp hm
    have hone : 1 ≤ m^2 := by nlinarith [hmI.1]
    rw [Nat.cast_sub hone]
    norm_num [Nat.cast_pow]
  have hhigh_cast :
      (∑ m ∈ Finset.Icc (a + 1) b, ((2 * n + 1 - m ^ 2 : ℕ) : ℝ)) =
        ∑ m ∈ Finset.Icc (a + 1) b, ((2 * (n : ℝ) + 1) - (m : ℝ)^2) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hmI := Finset.mem_Icc.mp hm
    have hm2le : m^2 ≤ 2 * n := Nat.le_sqrt'.mp hmI.2
    have hm2le' : m^2 ≤ 2 * n + 1 := by omega
    rw [Nat.cast_sub hm2le']
    norm_num [Nat.cast_pow, Nat.cast_mul]
  rw [hlow_cast, hhigh_cast]
  rw [putnam_1982_b3_sum_Icc_sq_sub_one_real a,
    putnam_1982_b3_sum_Icc_high_real n a b hab]
  unfold putnam_1982_b3_countFormula
  dsimp [a, b]
  ring

private lemma putnam_1982_b3_tendsto_real_sqrt_succ_div_sqrt :
    Tendsto (fun n : ℕ => Real.sqrt (n + 1 : ℝ) / Real.sqrt (n : ℝ))
      atTop (𝓝 1) := by
  have hratio : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop
      (𝓝 1) := by
    have h := tendsto_add_mul_div_add_mul_atTop_nhds (𝕜 := ℝ) (1 : ℝ) 0 1
      (d := 1) (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one, add_comm, add_left_comm, add_assoc] using h
  have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hratio
  have hsqrt' : Tendsto (fun n : ℕ => Real.sqrt (((n + 1 : ℕ) : ℝ) / (n : ℝ)))
      atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.sqrt_one] using hsqrt
  refine hsqrt'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnnz : Real.sqrt (n : ℝ) ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hn))
  rw [Real.sqrt_div (by positivity)]
  field_simp [hnnz]
  norm_num [Nat.cast_add, Nat.cast_one]

private lemma putnam_1982_b3_tendsto_one_div_real_sqrt :
    Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hsqrt_atTop : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop hsqrt_atTop

private lemma putnam_1982_b3_tendsto_nat_sqrt_succ_div_sqrt :
    Tendsto (fun n : ℕ => (Nat.sqrt (n + 1) : ℝ) / Real.sqrt (n : ℝ))
      atTop (𝓝 1) := by
  have hdiff : Tendsto (fun n : ℕ =>
      (Nat.sqrt (n + 1) : ℝ) / Real.sqrt (n : ℝ) -
        Real.sqrt (n + 1 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
      putnam_1982_b3_tendsto_one_div_real_sqrt
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    set a : ℝ := (Nat.sqrt (n + 1) : ℝ) with ha
    set r : ℝ := Real.sqrt (n + 1 : ℝ) with hr
    set s : ℝ := Real.sqrt (n : ℝ) with hs
    have hspos : 0 < s := by
      rw [hs]
      exact Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hle : a ≤ r := by
      rw [ha, hr]
      simpa [Nat.cast_add, Nat.cast_one] using
        (Real.nat_sqrt_le_real_sqrt (a := n + 1))
    have hlt : r < a + 1 := by
      rw [ha, hr]
      simpa [Nat.cast_add, Nat.cast_one] using
        (Real.real_sqrt_lt_nat_sqrt_succ (a := n + 1))
    have habs : |a - r| ≤ (1 : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith
    calc
      ‖(Nat.sqrt (n + 1) : ℝ) / Real.sqrt (n : ℝ) -
          Real.sqrt (n + 1 : ℝ) / Real.sqrt (n : ℝ)‖
          = |a / s - r / s| := by simp [Real.norm_eq_abs, a, r, s]
      _ = |(a - r) / s| := by ring_nf
      _ = |a - r| / s := by rw [abs_div, abs_of_pos hspos]
      _ ≤ 1 / s := div_le_div_of_nonneg_right habs hspos.le
      _ = 1 / Real.sqrt (n : ℝ) := by simp [s]
  have hsum := hdiff.add putnam_1982_b3_tendsto_real_sqrt_succ_div_sqrt
  simpa using hsum.congr' (Eventually.of_forall fun n => by ring)

private lemma putnam_1982_b3_tendsto_real_sqrt_two_mul_div_sqrt :
    Tendsto (fun n : ℕ => Real.sqrt ((2 * n : ℕ) : ℝ) / Real.sqrt (n : ℝ))
      atTop (𝓝 (Real.sqrt 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt hspos
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [hsne]

private lemma putnam_1982_b3_tendsto_nat_sqrt_two_mul_div_sqrt :
    Tendsto (fun n : ℕ => (Nat.sqrt (2 * n) : ℝ) / Real.sqrt (n : ℝ))
      atTop (𝓝 (Real.sqrt 2)) := by
  have hdiff : Tendsto (fun n : ℕ =>
      (Nat.sqrt (2 * n) : ℝ) / Real.sqrt (n : ℝ) -
        Real.sqrt ((2 * n : ℕ) : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
      putnam_1982_b3_tendsto_one_div_real_sqrt
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    set a : ℝ := (Nat.sqrt (2 * n) : ℝ) with ha
    set r : ℝ := Real.sqrt ((2 * n : ℕ) : ℝ) with hr
    set s : ℝ := Real.sqrt (n : ℝ) with hs
    have hspos : 0 < s := by
      rw [hs]
      exact Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hle : a ≤ r := by
      rw [ha, hr]
      exact Real.nat_sqrt_le_real_sqrt
    have hlt : r < a + 1 := by
      rw [ha, hr]
      exact Real.real_sqrt_lt_nat_sqrt_succ
    have habs : |a - r| ≤ (1 : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith
    calc
      ‖(Nat.sqrt (2 * n) : ℝ) / Real.sqrt (n : ℝ) -
          Real.sqrt ((2 * n : ℕ) : ℝ) / Real.sqrt (n : ℝ)‖
          = |a / s - r / s| := by simp [Real.norm_eq_abs, a, r, s]
      _ = |(a - r) / s| := by ring_nf
      _ = |a - r| / s := by rw [abs_div, abs_of_pos hspos]
      _ ≤ 1 / s := div_le_div_of_nonneg_right habs hspos.le
      _ = 1 / Real.sqrt (n : ℝ) := by simp [s]
  have hsum := hdiff.add putnam_1982_b3_tendsto_real_sqrt_two_mul_div_sqrt
  simpa using hsum.congr' (Eventually.of_forall fun n => by ring)

private lemma putnam_1982_b3_countFormula_scaled :
    Tendsto (fun n : ℕ =>
      putnam_1982_b3_countFormula n / (Real.sqrt (n : ℝ))^3) atTop
      (𝓝 putnam_1982_b3_solution) := by
  have hrewrite : (fun n : ℕ =>
      putnam_1982_b3_countFormula n / (Real.sqrt (n : ℝ))^3) =ᶠ[atTop]
      (fun n : ℕ =>
        let s : ℝ := Real.sqrt (n : ℝ)
        let A : ℝ := (Nat.sqrt (n + 1) : ℝ) / s
        let B : ℝ := (Nat.sqrt (2 * n) : ℝ) / s
        (2 / 3) * A^3 - (1 / 3) * B^3 + 2 * (B - A) +
          (A^2 - (1 / 2) * B^2) * (1 / s) +
          ((-5 / 3) * A + (5 / 6) * B) * (1 / s^2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    unfold putnam_1982_b3_countFormula putnam_1982_b3_Q
    dsimp
    set s : ℝ := Real.sqrt (n : ℝ) with hs
    have hspos : 0 < s := by
      rw [hs]
      exact Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hsne : s ≠ 0 := ne_of_gt hspos
    have hs_sq : s ^ 2 = (n : ℝ) := by
      rw [hs]
      exact Real.sq_sqrt (by positivity)
    rw [← hs_sq]
    field_simp [hsne]
    ring
  have hA := putnam_1982_b3_tendsto_nat_sqrt_succ_div_sqrt
  have hB := putnam_1982_b3_tendsto_nat_sqrt_two_mul_div_sqrt
  have hInv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using putnam_1982_b3_tendsto_one_div_real_sqrt
  have hInvNat : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hExpr : Tendsto (fun n : ℕ =>
        let s : ℝ := Real.sqrt (n : ℝ)
        let A : ℝ := (Nat.sqrt (n + 1) : ℝ) / s
        let B : ℝ := (Nat.sqrt (2 * n) : ℝ) / s
        (2 / 3) * A^3 - (1 / 3) * B^3 + 2 * (B - A) +
          (A^2 - (1 / 2) * B^2) * (1 / s) +
          ((-5 / 3) * A + (5 / 6) * B) * (1 / s^2)) atTop
      (𝓝 (2 / 3 - (3 : ℝ)⁻¹ * (Real.sqrt 2)^3 + 2 * (Real.sqrt 2 - 1))) := by
    simpa [one_div] using
      (((((hA.pow 3).const_mul (2 / 3 : ℝ)).sub
        ((hB.pow 3).const_mul (1 / 3 : ℝ))).add
        ((hB.sub hA).const_mul (2 : ℝ))).add
        (((hA.pow 2).sub ((hB.pow 2).const_mul (1 / 2 : ℝ))).mul hInv)).add
        ((((hA.const_mul (-5 / 3 : ℝ)).add
          (hB.const_mul (5 / 6 : ℝ))).mul hInvNat))
  have hval : (2 / 3 - (3 : ℝ)⁻¹ * (Real.sqrt 2)^3 + 2 * (Real.sqrt 2 - 1)) =
      putnam_1982_b3_solution := by
    have hs2 : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have hs3 : (Real.sqrt 2)^3 = 2 * Real.sqrt 2 := by
      rw [pow_succ, hs2]
    rw [hs3]
    simp [putnam_1982_b3_solution]
    ring
  have hExpr' : Tendsto (fun n : ℕ =>
      let s : ℝ := Real.sqrt (n : ℝ)
      let A : ℝ := (Nat.sqrt (n + 1) : ℝ) / s
      let B : ℝ := (Nat.sqrt (2 * n) : ℝ) / s
      (2 / 3) * A^3 - (1 / 3) * B^3 + 2 * (B - A) +
        (A^2 - (1 / 2) * B^2) * (1 / s) +
        ((-5 / 3) * A + (5 / 6) * B) * (1 / s^2)) atTop
      (𝓝 putnam_1982_b3_solution) := by
    simpa [hval] using hExpr
  exact hExpr'.congr' hrewrite.symm

private lemma putnam_1982_b3_square_set_ncard_eq_squarePairs_card (n : ℕ) :
    ({(c, d) : Finset.Icc 1 n × Finset.Icc 1 n | ∃ m : ℕ, m^2 = c + d}.ncard) =
      (putnam_1982_b3_squarePairs n).card := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  apply congr_arg Finset.card
  ext x
  simp [putnam_1982_b3_squarePairs]
/--
Let $p_n$ denote the probability that $c + d$ will be a perfect square if $c$ and $d$ are selected independently and uniformly at random from $\{1, 2, 3, \dots, n\}$. Express $\lim_{n \rightarrow \infty} p_n \sqrt{n}$ in the form $r(\sqrt{s} - t)$ for integers $s$ and $t$ and rational $r$.
-/
theorem putnam_1982_b3
(p : ℕ → ℝ)
(hp : p = fun n : ℕ => ({(c, d) : Finset.Icc 1 n × Finset.Icc 1 n | ∃ m : ℕ, m^2 = c + d}.ncard : ℝ) / n^2)
: Tendsto (fun n : ℕ => p n * Real.sqrt n) atTop (𝓝 putnam_1982_b3_solution) :=
by
  rw [hp]
  refine putnam_1982_b3_countFormula_scaled.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hcard_nat := putnam_1982_b3_square_set_ncard_eq_squarePairs_card n
  have hcard_real := putnam_1982_b3_squarePairs_card_real_formula n hn
  have hcount :
      (({(c, d) : Finset.Icc 1 n × Finset.Icc 1 n | ∃ m : ℕ, m^2 = c + d}.ncard : ℝ)) =
        putnam_1982_b3_countFormula n := by
    rw [hcard_nat, hcard_real]
  rw [hcount]
  set s : ℝ := Real.sqrt (n : ℝ) with hs
  have hspos : 0 < s := by
    rw [hs]
    exact Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsne : s ≠ 0 := ne_of_gt hspos
  have hs_sq : s ^ 2 = (n : ℝ) := by
    rw [hs]
    exact Real.sq_sqrt (by positivity)
  rw [← hs_sq]
  field_simp [hsne]
