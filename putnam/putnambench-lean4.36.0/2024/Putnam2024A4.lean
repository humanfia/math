import Mathlib

set_option maxHeartbeats 800000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false

private lemma putnam_2024_a4_zmod_nat_ne_zero_of_lt {p n : ℕ} [Fact p.Prime]
    (hnpos : 0 < n) (hnp : n < p) :
    ((n : ℕ) : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact (Nat.not_dvd_of_pos_of_lt hnpos hnp) h

private lemma putnam_2024_a4_int_cast_ne_zero_of_range {p : ℕ} {r : ℤ}
    (hr1 : 1 ≤ r) (hrp : r ≤ (p : ℤ) - 1) :
    (r : ZMod p) ≠ 0 := by
  have hrnonneg : 0 ≤ r := by linarith
  let rn : ℕ := r.toNat
  have hr_eq : (rn : ℤ) = r := Int.toNat_of_nonneg hrnonneg
  have hrn_pos : 0 < rn := by omega
  have hrn_lt : rn < p := by omega
  intro hz
  rw [← hr_eq, Int.cast_natCast] at hz
  rw [ZMod.natCast_eq_zero_iff] at hz
  exact (Nat.not_dvd_of_pos_of_lt hrn_pos hrn_lt) hz

private lemma putnam_2024_a4_cast_step {p : ℕ} {a r : ℤ} {m n : ℕ}
    (h : (p : ℤ) ∣ a ^ m - a ^ n - r) :
    ((a : ZMod p) ^ m = (a : ZMod p) ^ n + (r : ZMod p)) := by
  have hz : ((a ^ m - a ^ n - r : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h
  rw [Int.cast_sub, Int.cast_sub, Int.cast_pow, Int.cast_pow] at hz
  rw [sub_eq_zero] at hz
  rw [sub_eq_iff_eq_add] at hz
  simpa [add_comm] using hz

private lemma putnam_2024_a4_ap_closed {R : Type*} [CommRing R]
    (z : ℕ → R) (r : R) {N : ℕ}
    (hstep : ∀ n, 1 ≤ n ∧ n ≤ N → z n = z (n - 1) + r) :
    ∀ n, n ≤ N → z n = z 0 + (n : R) * r := by
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
      have hnle : n ≤ N := Nat.le_of_succ_le hn
      have hs := hstep (n + 1) ⟨by omega, by simpa using hn⟩
      have hs' : z (n + 1) = z n + r := by simpa using hs
      rw [hs', ih hnle]
      simp only [Nat.cast_add, Nat.cast_one]
      ring

private lemma putnam_2024_a4_ap_inj {p N : ℕ} [Fact p.Prime]
    {u d : ZMod p} (hd : d ≠ 0) (hNlt : N < p) :
    Set.InjOn (fun n : ℕ => u + (n : ZMod p) * d) (Set.Icc 0 N) := by
  intro n hn m hm hEq
  change u + (n : ZMod p) * d = u + (m : ZMod p) * d at hEq
  have hdiff : (((n : ZMod p) - (m : ZMod p)) * d = 0) := by
    calc
      (((n : ZMod p) - (m : ZMod p)) * d)
          = (u + (n : ZMod p) * d) - (u + (m : ZMod p) * d) := by ring
      _ = 0 := by rw [hEq, sub_self]
  have hnmz : (n : ZMod p) = (m : ZMod p) := by
    have hleft : ((n : ZMod p) - (m : ZMod p)) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_right hd
    exact sub_eq_zero.mp hleft
  have hmod := (ZMod.natCast_eq_natCast_iff n m p).mp hnmz
  rw [Nat.ModEq] at hmod
  have hnlt : n < p := lt_of_le_of_lt hn.2 hNlt
  have hmlt : m < p := lt_of_le_of_lt hm.2 hNlt
  have hnmod : n % p = n := Nat.mod_eq_of_lt hnlt
  have hmmod : m % p = m := Nat.mod_eq_of_lt hmlt
  rwa [hnmod, hmmod] at hmod

private lemma putnam_2024_a4_large_divisor_eq {p m : ℕ}
    (hp : p.Prime) (hp7 : 7 < p)
    (hdiv : m ∣ p - 1) (hgt : p - 5 < m) : m = p - 1 := by
  have hp1pos : 0 < p - 1 := by omega
  have hle : m ≤ p - 1 := Nat.le_of_dvd hp1pos hdiv
  by_contra hne
  have hlt : m < p - 1 := lt_of_le_of_ne hle hne
  rcases hdiv with ⟨q, hq⟩
  have hqpos : 0 < q := by
    by_contra hq0
    have : q = 0 := Nat.eq_zero_of_not_pos hq0
    subst q
    omega
  have hqne1 : q ≠ 1 := by
    intro hq1
    subst q
    omega
  have hqge2 : 2 ≤ q := by omega
  have hmul : 2 * m ≤ p - 1 := by nlinarith
  have hpge : 11 ≤ p := by
    by_contra hnot
    have hp_le10 : p ≤ 10 := by omega
    interval_cases p <;> norm_num at hp
  have hhalf : m ≤ p - 5 := by omega
  omega

private lemma putnam_2024_a4_long_ap_complement {p : ℕ} [Fact p.Prime]
    (hp5 : 5 < p) {u d y : ZMod p} (hd : d ≠ 0)
    (hnot : ¬ ∃ n : ℕ, n ≤ p - 5 ∧ y = u + (n : ZMod p) * d) :
    ∃ i : Fin 4, y = u - (((i.1 + 1 : ℕ) : ZMod p) * d) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let t : ZMod p := (y - u) * d⁻¹
  let m : ℕ := t.val
  have hm_lt : m < p := ZMod.val_lt t
  have htcast : ((m : ℕ) : ZMod p) = t := ZMod.natCast_zmod_val t
  have hcoord : y = u + (m : ZMod p) * d := by
    calc
      y = u + (y - u) := by abel
      _ = u + t * d := by
        simp [t, mul_assoc, inv_mul_cancel₀ hd]
      _ = u + (m : ZMod p) * d := by rw [htcast]
  have hm_gt : p - 5 < m := by
    by_contra hle_not
    have hm_le : m ≤ p - 5 := le_of_not_gt hle_not
    exact hnot ⟨m, hm_le, hcoord⟩
  let j : ℕ := p - m
  have hj_pos : 0 < j := by omega
  have hj_le4 : j ≤ 4 := by omega
  let i : Fin 4 := ⟨j - 1, by omega⟩
  refine ⟨i, ?_⟩
  have hij : i.1 + 1 = j := by
    dsimp [i]
    omega
  have hmj : m + j = p := by omega
  have hsum : ((m : ZMod p) + (j : ZMod p)) = 0 := by
    rw [← Nat.cast_add, hmj]
    simp
  have hmneg : (m : ZMod p) = -(j : ZMod p) := eq_neg_of_add_eq_zero_left hsum
  rw [hcoord, hij]
  rw [hmneg]
  ring

private lemma putnam_2024_a4_four_ap_relation {p : ℕ} [Fact p.Prime]
    {x u d : ZMod p} (i0 i1 ix ix2 : Fin 4)
    (h0 : (0 : ZMod p) = u + (i0.1 : ZMod p) * d)
    (h1 : (1 : ZMod p) = u + (i1.1 : ZMod p) * d)
    (hx : x = u + (ix.1 : ZMod p) * d)
    (hx2 : x ^ 2 = u + (ix2.1 : ZMod p) * d) :
    (((ix.1 : ZMod p) - i0.1) ^ 2 =
      ((i1.1 : ZMod p) - i0.1) * ((ix2.1 : ZMod p) - i0.1)) := by
  let A : ZMod p := (i1.1 : ZMod p) - i0.1
  let B : ZMod p := (ix.1 : ZMod p) - i0.1
  let C : ZMod p := (ix2.1 : ZMod p) - i0.1
  have hA : A * d = 1 := by
    calc
      A * d = (u + (i1.1 : ZMod p) * d) -
          (u + (i0.1 : ZMod p) * d) := by
        simp [A]
        ring
      _ = 1 - 0 := by rw [← h1, ← h0]
      _ = 1 := by simp
  have hB : B * d = x := by
    calc
      B * d = (u + (ix.1 : ZMod p) * d) -
          (u + (i0.1 : ZMod p) * d) := by
        simp [B]
        ring
      _ = x - 0 := by rw [← hx, ← h0]
      _ = x := by simp
  have hC : C * d = x ^ 2 := by
    calc
      C * d = (u + (ix2.1 : ZMod p) * d) -
          (u + (i0.1 : ZMod p) * d) := by
        simp [C]
        ring
      _ = x ^ 2 - 0 := by rw [← hx2, ← h0]
      _ = x ^ 2 := by simp
  have hrel : B ^ 2 = A * C := by
    have hB' : B = A * x := by
      rw [← hB]
      calc
        B = (A * d) * B := by rw [hA, one_mul]
        _ = A * (B * d) := by ring
    have hC' : C = A * x ^ 2 := by
      rw [← hC]
      calc
        C = (A * d) * C := by rw [hA, one_mul]
        _ = A * (C * d) := by ring
    rw [hB', hC']
    ring
  simpa [A, B, C] using hrel

private lemma putnam_2024_a4_four_ap_relation_contra {p : ℕ} [Fact p.Prime]
    (hp7 : 7 < p) (i0 i1 ix ix2 : Fin 4)
    (h01 : i0 ≠ i1) (h0x : i0 ≠ ix) (h0x2 : i0 ≠ ix2)
    (h1x : i1 ≠ ix) (h1x2 : i1 ≠ ix2) (hxx2 : ix ≠ ix2)
    (hrel : (((ix.1 : ZMod p) - i0.1) ^ 2 =
      ((i1.1 : ZMod p) - i0.1) * ((ix2.1 : ZMod p) - i0.1))) :
    False := by
  have h1nz : ((1 : ℕ) : ZMod p) ≠ 0 :=
    putnam_2024_a4_zmod_nat_ne_zero_of_lt (p := p) (n := 1)
      (by norm_num) (lt_trans (by norm_num) hp7)
  have h3nz : ((3 : ℕ) : ZMod p) ≠ 0 :=
    putnam_2024_a4_zmod_nat_ne_zero_of_lt (p := p) (n := 3)
      (by norm_num) (lt_trans (by norm_num) hp7)
  have h5nz : ((5 : ℕ) : ZMod p) ≠ 0 :=
    putnam_2024_a4_zmod_nat_ne_zero_of_lt (p := p) (n := 5)
      (by norm_num) (lt_trans (by norm_num) hp7)
  have h7nz : ((7 : ℕ) : ZMod p) ≠ 0 :=
    putnam_2024_a4_zmod_nat_ne_zero_of_lt (p := p) (n := 7)
      (by norm_num) hp7
  fin_cases i0 <;> fin_cases i1 <;> fin_cases ix <;> fin_cases ix2 <;>
    simp at h01 h0x h0x2 h1x h1x2 hxx2 hrel
  all_goals
    try contradiction
    have hzero := sub_eq_zero.mpr hrel
    ring_nf at hzero
    try exact h1nz (by simpa using hzero)
    try exact h3nz (by simpa using hzero)
    try exact h5nz (by simpa using hzero)
    try exact h7nz (by simpa using hzero)
    try exact h1nz (neg_eq_zero.mp (by simpa using hzero))
    try exact h3nz (neg_eq_zero.mp (by simpa using hzero))
    try exact h5nz (neg_eq_zero.mp (by simpa using hzero))
    try exact h7nz (neg_eq_zero.mp (by simpa using hzero))

private lemma putnam_2024_a4_no_four_ap {p : ℕ} [Fact p.Prime] (hp7 : 7 < p)
    {x u d : ZMod p}
    (h0 : ∃ i : Fin 4, (0 : ZMod p) = u + (i.1 : ZMod p) * d)
    (h1 : ∃ i : Fin 4, (1 : ZMod p) = u + (i.1 : ZMod p) * d)
    (hx : ∃ i : Fin 4, x = u + (i.1 : ZMod p) * d)
    (hx2 : ∃ i : Fin 4, x ^ 2 = u + (i.1 : ZMod p) * d)
    (h01v : (0 : ZMod p) ≠ 1) (h0xv : (0 : ZMod p) ≠ x)
    (h0x2v : (0 : ZMod p) ≠ x ^ 2) (h1xv : (1 : ZMod p) ≠ x)
    (h1x2v : (1 : ZMod p) ≠ x ^ 2) (hxx2v : x ≠ x ^ 2) :
    False := by
  rcases h0 with ⟨i0, h0i⟩
  rcases h1 with ⟨i1, h1i⟩
  rcases hx with ⟨ix, hxi⟩
  rcases hx2 with ⟨ix2, hx2i⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    apply h01v
    rw [h0i, h1i, h]
  have hi0x : i0 ≠ ix := by
    intro h
    apply h0xv
    rw [h0i, hxi, h]
  have hi0x2 : i0 ≠ ix2 := by
    intro h
    apply h0x2v
    rw [h0i, hx2i, h]
  have hi1x : i1 ≠ ix := by
    intro h
    apply h1xv
    rw [h1i, hxi, h]
  have hi1x2 : i1 ≠ ix2 := by
    intro h
    apply h1x2v
    rw [h1i, hx2i, h]
  have hixx2 : ix ≠ ix2 := by
    intro h
    apply hxx2v
    calc
      x = u + (ix.1 : ZMod p) * d := hxi
      _ = u + (ix2.1 : ZMod p) * d := by rw [h]
      _ = x ^ 2 := hx2i.symm
  exact putnam_2024_a4_four_ap_relation_contra hp7 i0 i1 ix ix2
    hi01 hi0x hi0x2 hi1x hi1x2 hixx2
    (putnam_2024_a4_four_ap_relation i0 i1 ix ix2 h0i h1i hxi hx2i)

private lemma putnam_2024_a4_prime_eq_seven {p : ℕ}
    (hp : p.Prime) (hp5 : 5 < p)
    (hmain : ∃ a r : ℤ, 1 ≤ r ∧ r ≤ p - 1 ∧
      ∃ e : ℕ → ℕ, Set.BijOn e (Set.Icc 0 (p - 5 : ℕ)) (Set.Icc 0 (p - 5 : ℕ)) ∧
        ∀ n, 1 ≤ n ∧ n ≤ (p - 5 : ℕ) →
          (p : ℤ) ∣ a ^ (e n : ℕ) - a ^ (e (n - 1) : ℕ) - r) :
    p = 7 := by
  by_cases hp_eq7 : p = 7
  · exact hp_eq7
  have hp7 : 7 < p := by
    have hpge7 : 7 ≤ p := by
      by_contra hnot
      have hp6 : p = 6 := by omega
      rw [hp6] at hp
      norm_num at hp
    exact lt_of_le_of_ne hpge7 (Ne.symm hp_eq7)
  rcases hmain with ⟨a, r, hr1, hrp, e, hbij, hdiv⟩
  haveI : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := a
  let rr : ZMod p := r
  let u : ZMod p := x ^ (e 0)
  have hrr_ne : rr ≠ 0 :=
    putnam_2024_a4_int_cast_ne_zero_of_range hr1 hrp
  have hstep : ∀ n, 1 ≤ n ∧ n ≤ p - 5 →
      x ^ (e n) = x ^ (e (n - 1)) + rr := by
    intro n hn
    simpa [x, rr] using
      (putnam_2024_a4_cast_step (p := p) (a := a) (r := r)
        (m := e n) (n := e (n - 1)) (hdiv n hn))
  have hclosed : ∀ n, n ≤ p - 5 →
      x ^ (e n) = u + (n : ZMod p) * rr := by
    simpa [u] using
      (putnam_2024_a4_ap_closed (R := ZMod p)
        (fun n => x ^ (e n)) rr hstep)
  have hNlt : p - 5 < p := by omega
  have hapinj := putnam_2024_a4_ap_inj (p := p) (N := p - 5)
    (u := u) (d := rr) hrr_ne hNlt
  have hpow_inj : Set.InjOn (fun k : ℕ => x ^ k) (Set.Icc 0 (p - 5)) := by
    intro i hi j hj hij
    rcases hbij.surjOn hi with ⟨n, hn, hen⟩
    rcases hbij.surjOn hj with ⟨m, hm, hem⟩
    have hAPeq : u + (n : ZMod p) * rr = u + (m : ZMod p) * rr := by
      calc
        u + (n : ZMod p) * rr = x ^ (e n) := (hclosed n hn.2).symm
        _ = x ^ i := by rw [hen]
        _ = x ^ j := hij
        _ = x ^ (e m) := by rw [hem]
        _ = u + (m : ZMod p) * rr := hclosed m hm.2
    have hnm : n = m := hapinj hn hm hAPeq
    rw [← hen, ← hem, hnm]
  have hx0 : x ≠ 0 := by
    intro hxzero
    have h1mem : 1 ∈ Set.Icc 0 (p - 5) := by constructor <;> omega
    have h2mem : 2 ∈ Set.Icc 0 (p - 5) := by constructor <;> omega
    have h12 : (1 : ℕ) = 2 := hpow_inj h1mem h2mem (by simp [hxzero])
    norm_num at h12
  have hfin : IsOfFinOrder x := (isUnit_iff_ne_zero.mpr hx0).isOfFinOrder
  have horder_pos : 0 < orderOf x := hfin.orderOf_pos
  have horder_gt : p - 5 < orderOf x := by
    by_contra hnot
    have hle : orderOf x ≤ p - 5 := le_of_not_gt hnot
    have horder_mem : orderOf x ∈ Set.Icc 0 (p - 5) := ⟨by omega, hle⟩
    have hzero_mem : 0 ∈ Set.Icc 0 (p - 5) := by constructor <;> omega
    have hpoweq : x ^ orderOf x = x ^ 0 := by simp [pow_orderOf_eq_one]
    have hzero_order : orderOf x = 0 := hpow_inj horder_mem hzero_mem hpoweq
    omega
  have horder_dvd : orderOf x ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hx0
  have horder : orderOf x = p - 1 :=
    putnam_2024_a4_large_divisor_eq hp hp7 horder_dvd horder_gt
  have hp1_gt2 : 2 < p - 1 := by omega
  have hnot_ap_exp (l : ℕ) (hl_gt : p - 5 < l) (hl_lt : l < p - 1) :
      ¬ ∃ n : ℕ, n ≤ p - 5 ∧ x ^ l = u + (n : ZMod p) * rr := by
    rintro ⟨n, hnle, hy⟩
    have hnI : n ∈ Set.Icc 0 (p - 5) := ⟨by omega, hnle⟩
    have henI := hbij.mapsTo hnI
    have hen_le : e n ≤ p - 5 := henI.2
    have hp_sub_lt : p - 5 < p - 1 := by omega
    have hen_lt : e n < p - 1 := lt_of_le_of_lt hen_le hp_sub_lt
    have hxeq : x ^ l = x ^ (e n) := by
      calc
        x ^ l = u + (n : ZMod p) * rr := hy
        _ = x ^ (e n) := (hclosed n hnle).symm
    have hmod := hfin.pow_eq_pow_iff_modEq.mp hxeq
    rw [horder, Nat.ModEq] at hmod
    have hlmod : l % (p - 1) = l := Nat.mod_eq_of_lt hl_lt
    have hemod : e n % (p - 1) = e n := Nat.mod_eq_of_lt hen_lt
    rw [hlmod, hemod] at hmod
    have hle_l : l ≤ p - 5 := by omega
    omega
  have hnot0 : ¬ ∃ n : ℕ, n ≤ p - 5 ∧ (0 : ZMod p) = u + (n : ZMod p) * rr := by
    rintro ⟨n, hnle, hy⟩
    have hxpow_zero : x ^ (e n) = 0 := by
      calc
        x ^ (e n) = u + (n : ZMod p) * rr := hclosed n hnle
        _ = 0 := hy.symm
    exact (pow_ne_zero (e n) hx0) hxpow_zero
  rcases putnam_2024_a4_long_ap_complement hp5 hrr_ne hnot0 with ⟨i0, hi0⟩
  rcases putnam_2024_a4_long_ap_complement hp5 hrr_ne
      (hnot_ap_exp (p - 4) (by omega) (by omega)) with ⟨i1, hi1⟩
  rcases putnam_2024_a4_long_ap_complement hp5 hrr_ne
      (hnot_ap_exp (p - 3) (by omega) (by omega)) with ⟨ix, hix⟩
  rcases putnam_2024_a4_long_ap_complement hp5 hrr_ne
      (hnot_ap_exp (p - 2) (by omega) (by omega)) with ⟨ix2, hix2⟩
  let s : ZMod p := x ^ 3
  let U : ZMod p := (u - rr) * s
  let D : ZMod p := -rr * s
  have hs1 : x ^ (p - 4) * s = 1 := by
    dsimp [s]
    rw [← pow_add]
    have hsum : p - 4 + 3 = p - 1 := by omega
    rw [hsum]
    simpa [horder] using (pow_orderOf_eq_one x)
  have hsx : x ^ (p - 3) * s = x := by
    dsimp [s]
    rw [← pow_add]
    have hsum : p - 3 + 3 = p := by omega
    rw [hsum]
    have hpowe : x ^ (p - 1) = 1 := by
      simpa [horder] using (pow_orderOf_eq_one x)
    calc
      x ^ p = x ^ (p - 1 + 1) := by
        congr
        omega
      _ = x := by
        rw [pow_succ, hpowe, one_mul]
  have hsx2 : x ^ (p - 2) * s = x ^ 2 := by
    dsimp [s]
    rw [← pow_add]
    have hsum : p - 2 + 3 = p + 1 := by omega
    rw [hsum]
    have hpowe : x ^ (p - 1) = 1 := by
      simpa [horder] using (pow_orderOf_eq_one x)
    have hp_pos : 1 ≤ p := by omega
    have hpdecomp : p - 1 + 2 = p + 1 := by
      rw [show (2 : ℕ) = 1 + 1 by norm_num, ← Nat.add_assoc,
        Nat.sub_add_cancel hp_pos]
    calc
      x ^ (p + 1) = x ^ (p - 1 + 2) := congrArg (fun n : ℕ => x ^ n) hpdecomp.symm
      _ = x ^ 2 := by
        rw [pow_add, hpowe, one_mul]
  have hscaled {i : Fin 4} {y : ZMod p}
      (hy : y = u - (((i.1 + 1 : ℕ) : ZMod p) * rr)) :
      y * s = U + (i.1 : ZMod p) * D := by
    rw [hy]
    simp only [U, D, s, Nat.cast_add, Nat.cast_one]
    ring
  have H0 : ∃ i : Fin 4, (0 : ZMod p) = U + (i.1 : ZMod p) * D := by
    refine ⟨i0, ?_⟩
    simpa using (hscaled (i := i0) hi0)
  have H1 : ∃ i : Fin 4, (1 : ZMod p) = U + (i.1 : ZMod p) * D := by
    refine ⟨i1, ?_⟩
    calc
      (1 : ZMod p) = x ^ (p - 4) * s := hs1.symm
      _ = U + (i1.1 : ZMod p) * D := hscaled (i := i1) hi1
  have HX : ∃ i : Fin 4, x = U + (i.1 : ZMod p) * D := by
    refine ⟨ix, ?_⟩
    calc
      x = x ^ (p - 3) * s := hsx.symm
      _ = U + (ix.1 : ZMod p) * D := hscaled (i := ix) hix
  have HX2 : ∃ i : Fin 4, x ^ 2 = U + (i.1 : ZMod p) * D := by
    refine ⟨ix2, ?_⟩
    calc
      x ^ 2 = x ^ (p - 2) * s := hsx2.symm
      _ = U + (ix2.1 : ZMod p) * D := hscaled (i := ix2) hix2
  have h01v : (0 : ZMod p) ≠ 1 := zero_ne_one
  have h0xv : (0 : ZMod p) ≠ x := fun h => hx0 h.symm
  have h0x2v : (0 : ZMod p) ≠ x ^ 2 := fun h => (pow_ne_zero 2 hx0) h.symm
  have h1xv : (1 : ZMod p) ≠ x := by
    intro h
    have ho := horder
    rw [← h] at ho
    simp at ho
    omega
  have h1x2v : (1 : ZMod p) ≠ x ^ 2 := by
    intro h
    have hdvd2 : orderOf x ∣ 2 := (orderOf_dvd_iff_pow_eq_one).mpr h.symm
    rw [horder] at hdvd2
    have hle2 : p - 1 ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
    omega
  have hxx2v : x ≠ x ^ 2 := by
    intro h
    have hpoweq : x ^ 1 = x ^ 2 := by simpa using h
    have hmod := hfin.pow_eq_pow_iff_modEq.mp hpoweq
    rw [horder, Nat.ModEq] at hmod
    have h1mod : 1 % (p - 1) = 1 := Nat.mod_eq_of_lt (by omega)
    have h2mod : 2 % (p - 1) = 2 := Nat.mod_eq_of_lt hp1_gt2
    rw [h1mod, h2mod] at hmod
    norm_num at hmod
  exact False.elim
    (putnam_2024_a4_no_four_ap hp7 H0 H1 HX HX2
      h01v h0xv h0x2v h1xv h1x2v hxx2v)

abbrev putnam_2024_a4_solution : Set ℕ := {7}
--{7}
/--
Find all primes $p > 5$ for which there exists an integer $a$ and an integer $r$ satisfying $1 \le r \le p - 1$ with the following property:
the sequence $1, a, a^2, ..., a^{p-5}$ can be rearranged to form a sequence $b_0, ..., b_{p-5}$ such that $b_n - b_{n-1} - r$ is divisible by $p$ for $1 \le n \le p - 5$.
-/
theorem putnam_2024_a4 :
    {p : ℕ | p.Prime ∧ 5 < p ∧ ∃ a r : ℤ, 1 ≤ r ∧ r ≤ p - 1 ∧
      ∃ e : ℕ → ℕ, Set.BijOn e (Set.Icc 0 (p - 5 : ℕ)) (Set.Icc 0 (p - 5 : ℕ)) ∧
        ∀ n, 1 ≤ n ∧ n ≤ (p - 5 : ℕ) →
          (p : ℤ) ∣ a ^ (e n : ℕ) - a ^ (e (n - 1) : ℕ) - r} =
    putnam_2024_a4_solution := by
  ext p
  constructor
  · rintro ⟨hp, hp5, hmain⟩
    have hp7 := putnam_2024_a4_prime_eq_seven hp hp5 hmain
    simp [putnam_2024_a4_solution, hp7]
  · intro hpmem
    have hp7 : p = 7 := by simpa [putnam_2024_a4_solution] using hpmem
    subst p
    refine ⟨by norm_num, by norm_num, ?_⟩
    refine ⟨3, 1, by norm_num, by norm_num, ?_⟩
    let e : ℕ → ℕ := fun n => if n = 0 then 0 else if n = 1 then 2 else 1
    refine ⟨e, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro x hx
        norm_num at hx ⊢
        interval_cases x <;> simp [e]
      · intro x hx y hy hxy
        norm_num at hx hy ⊢
        interval_cases x <;> interval_cases y <;> simp [e] at hxy ⊢
      · intro y hy
        norm_num at hy ⊢
        interval_cases y
        · exact ⟨0, by simp [e]⟩
        · exact ⟨2, by simp [e]⟩
        · exact ⟨1, by simp [e]⟩
    · intro n hn
      rcases hn with ⟨hn1, hn2⟩
      norm_num at hn1 hn2 ⊢
      interval_cases n <;> norm_num [e]
