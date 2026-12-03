import Mathlib

private lemma putnam_1996_a5_floor (p : ℕ) :
    Nat.floor (2 * p / (3 : ℚ)) = (2 * p) / 3 := by
  simpa using (Nat.floor_div_eq_div (K := ℚ) (2 * p) 3)

private lemma putnam_1996_a5_not_three_dvd {p : ℕ} (hpprime : p.Prime) (hpge3 : p > 3) :
    ¬ 3 ∣ p := by
  intro h
  rcases hpprime.eq_one_or_self_of_dvd 3 h with h31 | h3p
  · norm_num at h31
  · omega

private lemma putnam_1996_a5_mod_three {p : ℕ} (hpprime : p.Prime) (hpge3 : p > 3) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  have hnot : p % 3 ≠ 0 := by
    intro hmod
    exact putnam_1996_a5_not_three_dvd hpprime hpge3 (Nat.dvd_of_mod_eq_zero hmod)
  have hlt : p % 3 < 3 := Nat.mod_lt p (by norm_num)
  omega

private lemma putnam_1996_a5_zmod_natCast_ne_zero {p j : ℕ}
    (hj0 : 0 < j) (hjp : j < p) :
    (j : ZMod p) ≠ 0 := by
  have hnotdvd : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt hj0 hjp
  exact mt (ZMod.natCast_eq_zero_iff j p).mp hnotdvd

private lemma putnam_1996_a5_choose_div_eq
    {p i : ℕ} (hpprime : p.Prime) (hi0 : i ≠ 0) (hip : i < p) :
    i * (Nat.choose p i / p) = Nat.choose (p - 1) (i - 1) := by
  have hp0 : 0 < p := hpprime.pos
  have hdiv : p ∣ Nat.choose p i := hpprime.dvd_choose_self hi0 hip
  have hchoose : Nat.choose p i = p * (Nat.choose p i / p) := by
    calc
      Nat.choose p i = (Nat.choose p i / p) * p := (Nat.div_mul_cancel hdiv).symm
      _ = p * (Nat.choose p i / p) := by rw [Nat.mul_comm]
  have hrec0 := Nat.add_one_mul_choose_eq (p - 1) (i - 1)
  have hrec : p * Nat.choose (p - 1) (i - 1) = Nat.choose p i * i := by
    simpa [Nat.sub_add_cancel hp0, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] using hrec0
  apply Nat.eq_of_mul_eq_mul_left hp0
  calc
    p * (i * (Nat.choose p i / p))
        = p * ((Nat.choose p i / p) * i) := by rw [Nat.mul_comm i]
    _ = (p * (Nat.choose p i / p)) * i := by ring
    _ = Nat.choose p i * i := by rw [← hchoose]
    _ = p * Nat.choose (p - 1) (i - 1) := hrec.symm

private lemma putnam_1996_a5_choose_pred_cast
    {p n : ℕ} [Fact p.Prime] (hn : n < p) :
    ((Nat.choose (p - 1) n : ℕ) : ZMod p) = (-1 : ZMod p) ^ n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hn' : n < p := Nat.lt_trans n.lt_succ_self hn
      have hnonzero : ((n + 1 : ℕ) : ZMod p) ≠ 0 := by
        exact putnam_1996_a5_zmod_natCast_ne_zero (p := p) (j := n + 1) (Nat.succ_pos n) hn
      have hsub : ((p - 1 - n : ℕ) : ZMod p) = -((n + 1 : ℕ) : ZMod p) := by
        have hle : n + 1 ≤ p := le_of_lt hn
        have hnat : p - 1 - n = p - (n + 1) := by omega
        calc
          ((p - 1 - n : ℕ) : ZMod p) = ((p - (n + 1) : ℕ) : ZMod p) := by rw [hnat]
          _ = (p : ZMod p) - ((n + 1 : ℕ) : ZMod p) := by rw [Nat.cast_sub hle]
          _ = -((n + 1 : ℕ) : ZMod p) := by simp
      apply mul_right_cancel₀ hnonzero
      calc
        ((Nat.choose (p - 1) (n + 1) : ℕ) : ZMod p) * ((n + 1 : ℕ) : ZMod p)
            = ((Nat.choose (p - 1) n : ℕ) : ZMod p) * ((p - 1 - n : ℕ) : ZMod p) := by
              have hrec_cast :=
                congrArg (fun x : ℕ => (x : ZMod p)) (Nat.choose_succ_right_eq (p - 1) n)
              simpa [Nat.cast_mul] using hrec_cast
        _ = (-1 : ZMod p) ^ n * (-((n + 1 : ℕ) : ZMod p)) := by rw [ih hn', hsub]
        _ = (-1 : ZMod p) ^ (n + 1) * ((n + 1 : ℕ) : ZMod p) := by
          rw [pow_succ]
          ring

private lemma putnam_1996_a5_choose_div_cast
    {p i : ℕ} [Fact p.Prime] (hi1 : 1 ≤ i) (hip : i < p) :
    ((Nat.choose p i / p : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ (i - 1) / (i : ZMod p) := by
  have hpprime : p.Prime := Fact.out
  have hi0 : i ≠ 0 := Nat.ne_zero_of_lt hi1
  have hnonzero : (i : ZMod p) ≠ 0 := by
    exact putnam_1996_a5_zmod_natCast_ne_zero (p := p) (j := i) (Nat.pos_of_ne_zero hi0) hip
  have hmul_nat := putnam_1996_a5_choose_div_eq hpprime hi0 hip
  have hmul_cast :=
    congrArg (fun x : ℕ => (x : ZMod p)) hmul_nat
  have hpred : i - 1 < p := by omega
  have hmul :
      (i : ZMod p) * ((Nat.choose p i / p : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ (i - 1) := by
    simpa [Nat.cast_mul, putnam_1996_a5_choose_pred_cast (p := p) (n := i - 1) hpred]
      using hmul_cast
  rw [eq_div_iff hnonzero]
  simpa [mul_comm] using hmul

private lemma putnam_1996_a5_alt_even_eq_tail
    {F : Type*} [Field F] (m : ℕ)
    (hnz : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m → (j : F) ≠ 0) :
    (∑ i ∈ Finset.Ico 1 (2 * m + 1), (-1 : F) ^ (i - 1) / (i : F)) =
      ∑ j ∈ Finset.Ico (m + 1) (2 * m + 1), (1 : F) / (j : F) := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      have hnz_old : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m → (j : F) ≠ 0 := by
        intro j hj1 hj2
        exact hnz j hj1 (by omega)
      have hih := ih hnz_old
      by_cases hm0 : m = 0
      · subst m
        have h2 : (2 : F) ≠ 0 := hnz 2 (by norm_num) (by norm_num)
        norm_num [Finset.sum_Ico_succ_top]
        field_simp [h2]
        ring
      · have hL :
            (∑ i ∈ Finset.Ico 1 (2 * (m + 1) + 1), (-1 : F) ^ (i - 1) / (i : F)) =
              (∑ i ∈ Finset.Ico 1 (2 * m + 1), (-1 : F) ^ (i - 1) / (i : F)) +
                ((-1 : F) ^ (2 * m) / ((2 * m + 1 : ℕ) : F)) +
                ((-1 : F) ^ (2 * m + 1) / ((2 * m + 2 : ℕ) : F)) := by
          rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega]
          rw [Finset.sum_Ico_succ_top (a := 1) (b := 2 * m + 2) (by omega)]
          rw [Finset.sum_Ico_succ_top (a := 1) (b := 2 * m + 1) (by omega)]
          simp
        have hTold :
            (∑ j ∈ Finset.Ico (m + 1) (2 * m + 1), (1 : F) / (j : F)) =
              (1 : F) / ((m + 1 : ℕ) : F) +
                ∑ j ∈ Finset.Ico (m + 2) (2 * m + 1), (1 : F) / (j : F) := by
          rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
        have hTnew :
            (∑ j ∈ Finset.Ico ((m + 1) + 1) (2 * (m + 1) + 1),
                (1 : F) / (j : F)) =
              (∑ j ∈ Finset.Ico (m + 2) (2 * m + 1), (1 : F) / (j : F)) +
                (1 : F) / ((2 * m + 1 : ℕ) : F) +
                (1 : F) / ((2 * m + 2 : ℕ) : F) := by
          rw [show (m + 1) + 1 = m + 2 by omega]
          rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega]
          rw [Finset.sum_Ico_succ_top (a := m + 2) (b := 2 * m + 2) (by omega)]
          rw [Finset.sum_Ico_succ_top (a := m + 2) (b := 2 * m + 1) (by omega)]
        have hrel : (1 : F) / ((m + 1 : ℕ) : F) =
            (2 : F) * ((1 : F) / ((2 * m + 2 : ℕ) : F)) := by
          have hm1nz : ((m + 1 : ℕ) : F) ≠ 0 := hnz (m + 1) (by omega) (by omega)
          have h2mnz : ((2 * m + 2 : ℕ) : F) ≠ 0 :=
            hnz (2 * m + 2) (by omega) (by omega)
          field_simp [hm1nz, h2mnz]
          norm_num
          ring
        have hrel' : (((m + 1 : ℕ) : F))⁻¹ =
            (2 : F) * ((((2 * m + 2 : ℕ) : F))⁻¹) := by
          simpa [one_div] using hrel
        have hsign1 : (-1 : F) ^ (2 * m) = 1 := Even.neg_one_pow (by use m; ring)
        have hsign2 : (-1 : F) ^ (2 * m + 1) = -1 := Odd.neg_one_pow (by use m)
        rw [hL, hih, hTold, hTnew, hsign1, hsign2]
        simp only [one_div]
        rw [hrel']
        ring

private lemma putnam_1996_a5_alt_odd_eq_tail
    {F : Type*} [Field F] (m : ℕ)
    (hnz : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m + 1 → (j : F) ≠ 0) :
    (∑ i ∈ Finset.Ico 1 (2 * m + 2), (-1 : F) ^ (i - 1) / (i : F)) =
      ∑ j ∈ Finset.Ico (m + 1) (2 * m + 2), (1 : F) / (j : F) := by
  have h_even := putnam_1996_a5_alt_even_eq_tail (F := F) m (by
    intro j hj1 hj2
    exact hnz j hj1 (by omega))
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega]
  rw [Finset.sum_Ico_succ_top (a := 1) (b := 2 * m + 1) (by omega)]
  rw [Finset.sum_Ico_succ_top (a := m + 1) (b := 2 * m + 1) (by omega)]
  rw [h_even]
  have hsign : (-1 : F) ^ (2 * m) = 1 := Even.neg_one_pow (by use m; ring)
  simp [hsign]

private lemma putnam_1996_a5_tail_zero_reflect {p a b : ℕ} [Fact p.Prime]
    (hpgt : p > 3) (hb_le : b ≤ p + 1)
    (hstart : p + 1 - b = a) (hend : p + 1 - a = b) :
    (∑ j ∈ Finset.Ico a b, (1 : ZMod p) / (j : ZMod p)) = 0 := by
  let f : ℕ → ZMod p := fun j => (1 : ZMod p) / (j : ZMod p)
  let T : ZMod p := ∑ j ∈ Finset.Ico a b, f j
  have hreflect := Finset.sum_Ico_reflect f a (m := b) (n := p) hb_le
  have hreflect_same : (∑ j ∈ Finset.Ico a b, f (p - j)) = T := by
    simpa [T, hstart, hend] using hreflect
  have hneg : (∑ j ∈ Finset.Ico a b, f (p - j)) = -T := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ p := by
      have hjb := (Finset.mem_Ico.mp hj).2
      omega
    have hcast : ((p - j : ℕ) : ZMod p) = -((j : ℕ) : ZMod p) := by
      rw [Nat.cast_sub hjle]
      simp
    simp [f, hcast]
  have hTneg : T = -T := hreflect_same.symm.trans hneg
  have hadd : T + T = 0 := by
    calc
      T + T = T + (-T) := congrArg (fun x => T + x) hTneg
      _ = 0 := add_neg_cancel T
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    exact putnam_1996_a5_zmod_natCast_ne_zero (p := p) (j := 2) (by norm_num) (by omega)
  have hmul : (2 : ZMod p) * T = 0 := by simpa [two_mul] using hadd
  have hT0 : T = 0 := by
    exact (mul_eq_zero.mp hmul).resolve_left htwo_ne
  simpa [T, f] using hT0

private lemma putnam_1996_a5_tail_zero_one {p m : ℕ} [Fact p.Prime]
    (hpgt : p > 3) (hp : p = 3 * m + 1) :
    (∑ j ∈ Finset.Ico (m + 1) (2 * m + 1), (1 : ZMod p) / (j : ZMod p)) = 0 := by
  exact putnam_1996_a5_tail_zero_reflect
    (p := p) (a := m + 1) (b := 2 * m + 1) hpgt (by omega) (by omega) (by omega)

private lemma putnam_1996_a5_tail_zero_two {p m : ℕ} [Fact p.Prime]
    (hpgt : p > 3) (hp : p = 3 * m + 2) :
    (∑ j ∈ Finset.Ico (m + 1) (2 * m + 2), (1 : ZMod p) / (j : ZMod p)) = 0 := by
  exact putnam_1996_a5_tail_zero_reflect
    (p := p) (a := m + 1) (b := 2 * m + 2) hpgt (by omega) (by omega) (by omega)

/--
If $p$ is a prime number greater than 3 and $k = \lfloor 2p/3 \rfloor$, prove that the sum \[\binom p1 + \binom p2 + \cdots + \binom pk \] of binomial coefficients is divisible by $p^2$.
-/
theorem putnam_1996_a5
(p : ℕ)
(hpprime : Prime p)
(hpge3 : p > 3)
(k : ℕ)
(hk : k = Nat.floor (2*p/(3 : ℚ)))
: p^2 ∣ ∑ i ∈ Finset.Icc 1 k, Nat.choose p i :=
by
  have hpNat : Nat.Prime p := Nat.prime_iff.mpr hpprime
  letI : Fact p.Prime := ⟨hpNat⟩
  have hk_nat : k = (2 * p) / 3 := by
    rw [hk, putnam_1996_a5_floor]
  have hlt_of_mem : ∀ i ∈ Finset.Icc 1 k, i < p := by
    intro i hi
    have hi_le : i ≤ k := (Finset.mem_Icc.mp hi).2
    rw [hk_nat] at hi_le
    omega
  let Q : ℕ := ∑ i ∈ Finset.Icc 1 k, Nat.choose p i / p
  have hsum_factor :
      (∑ i ∈ Finset.Icc 1 k, Nat.choose p i) = p * Q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hip : i < p := hlt_of_mem i hi
    have hi0 : i ≠ 0 := Nat.ne_zero_of_lt hi1
    have hdiv : p ∣ Nat.choose p i := hpNat.dvd_choose_self hi0 hip
    calc
      Nat.choose p i = (Nat.choose p i / p) * p := (Nat.div_mul_cancel hdiv).symm
      _ = p * (Nat.choose p i / p) := by rw [Nat.mul_comm]
  have hQzero : ((Q : ℕ) : ZMod p) = 0 := by
    have hterm :
        ((Q : ℕ) : ZMod p) =
          ∑ i ∈ Finset.Icc 1 k, (-1 : ZMod p) ^ (i - 1) / (i : ZMod p) := by
      simp only [Q, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hip : i < p := hlt_of_mem i hi
      exact putnam_1996_a5_choose_div_cast (p := p) hi1 hip
    rw [hterm]
    rcases putnam_1996_a5_mod_three hpNat hpge3 with hmod | hmod
    · let m : ℕ := p / 3
      have hp_eq : p = 3 * m + 1 := by
        have h := Nat.mod_add_div p 3
        omega
      have hk_even : k = 2 * m := by
        rw [hk_nat]
        omega
      have hsum_Ico :
          (∑ i ∈ Finset.Icc 1 k, (-1 : ZMod p) ^ (i - 1) / (i : ZMod p)) =
            ∑ i ∈ Finset.Ico 1 (2 * m + 1),
              (-1 : ZMod p) ^ (i - 1) / (i : ZMod p) := by
        rw [hk_even, ← Finset.Ico_add_one_right_eq_Icc]
      rw [hsum_Ico]
      have hnz : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m → (j : ZMod p) ≠ 0 := by
        intro j hj1 hj2
        have hjlt : j < p := by omega
        exact putnam_1996_a5_zmod_natCast_ne_zero (p := p) (j := j) (by omega) hjlt
      rw [putnam_1996_a5_alt_even_eq_tail (F := ZMod p) m hnz]
      exact putnam_1996_a5_tail_zero_one (p := p) (m := m) hpge3 hp_eq
    · let m : ℕ := p / 3
      have hp_eq : p = 3 * m + 2 := by
        have h := Nat.mod_add_div p 3
        omega
      have hk_odd : k = 2 * m + 1 := by
        rw [hk_nat]
        omega
      have hsum_Ico :
          (∑ i ∈ Finset.Icc 1 k, (-1 : ZMod p) ^ (i - 1) / (i : ZMod p)) =
            ∑ i ∈ Finset.Ico 1 (2 * m + 2),
              (-1 : ZMod p) ^ (i - 1) / (i : ZMod p) := by
        rw [hk_odd, ← Finset.Ico_add_one_right_eq_Icc]
        congr 1
      rw [hsum_Ico]
      have hnz : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m + 1 → (j : ZMod p) ≠ 0 := by
        intro j hj1 hj2
        have hjlt : j < p := by omega
        exact putnam_1996_a5_zmod_natCast_ne_zero (p := p) (j := j) (by omega) hjlt
      rw [putnam_1996_a5_alt_odd_eq_tail (F := ZMod p) m hnz]
      exact putnam_1996_a5_tail_zero_two (p := p) (m := m) hpge3 hp_eq
  have hp_dvd_Q : p ∣ Q := (ZMod.natCast_eq_zero_iff Q p).mp hQzero
  rcases hp_dvd_Q with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  calc
    ∑ i ∈ Finset.Icc 1 k, Nat.choose p i = p * Q := hsum_factor
    _ = p * (p * r) := by rw [hr]
    _ = p ^ 2 * r := by ring
