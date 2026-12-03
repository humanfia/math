import Mathlib

private def putnam_1971_a5_rep (p q s : ℕ) : Prop :=
  ∃ m n : ℕ, m * p + n * q = s

private def putnam_1971_a5_unrep (p q : ℕ) : Set ℕ :=
  {s | ¬ putnam_1971_a5_rep p q s}

private def putnam_1971_a5_repBoundedBool (p q s : ℕ) : Bool :=
  (List.range (s + 1)).any fun m =>
    (List.range (s + 1)).any fun n =>
      decide (m * p + n * q = s)

private def putnam_1971_a5_unrepFinset (p q : ℕ) : Finset ℕ :=
  (Finset.range ((p - 1) * (q - 1))).filter fun s =>
    putnam_1971_a5_repBoundedBool p q s = false

private lemma putnam_1971_a5_int_unrep_eq (p q : ℕ) :
    {s : ℕ | ¬∃ m n : ℕ, m * (p : ℤ) + n * (q : ℤ) = s} =
      putnam_1971_a5_unrep p q := by
  ext s
  constructor
  · intro h hs
    rcases hs with ⟨m, n, hmn⟩
    exact h ⟨m, n, by exact_mod_cast hmn⟩
  · intro h hs
    rcases hs with ⟨m, n, hmn⟩
    exact h ⟨m, n, by exact_mod_cast hmn⟩

private lemma putnam_1971_a5_mem_closure_pair_iff (p q s : ℕ) :
    s ∈ AddSubmonoid.closure ({p, q} : Set ℕ) ↔ putnam_1971_a5_rep p q s := by
  simp [putnam_1971_a5_rep, AddSubmonoid.mem_closure_pair, mul_comm]

private lemma putnam_1971_a5_unrep_of_frobenius {p q s : ℕ}
    (hcop : Nat.Coprime p q) (hp : 1 < p) (hq : 1 < q)
    (hs : s ∈ putnam_1971_a5_unrep p q) :
    s ≤ p * q - p - q := by
  have hf := (frobeniusNumber_iff.mp (frobeniusNumber_pair hcop hp hq)).2
  by_contra hsle
  exact hs ((putnam_1971_a5_mem_closure_pair_iff p q s).1
    (hf s (Nat.lt_of_not_ge hsle)))

private lemma putnam_1971_a5_frobenius_add_one_eq {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    p * q - p - q + 1 = (p - 1) * (q - 1) := by
  let P := p - 1
  let Q := q - 1
  have hp_eq : p = P + 1 := by dsimp [P]; omega
  have hq_eq : q = Q + 1 := by dsimp [Q]; omega
  have hPpos : 0 < P := by dsimp [P]; omega
  have hQpos : 0 < Q := by dsimp [Q]; omega
  rw [hp_eq, hq_eq]
  simp only [Nat.add_sub_cancel_right]
  have hmul : (P + 1) * (Q + 1) = P * Q + (P + Q + 1) := by ring
  rw [hmul]
  have hfirst : P * Q + (P + Q + 1) - (P + 1) = P * Q + Q := by omega
  rw [hfirst]
  have hPQ : 1 ≤ P * Q := Nat.mul_pos hPpos hQpos
  omega

private lemma putnam_1971_a5_rep_iff_bounded {p q s : ℕ} (hp : 0 < p) (hq : 0 < q) :
    putnam_1971_a5_rep p q s ↔
      ∃ m ∈ Finset.range (s + 1), ∃ n ∈ Finset.range (s + 1), m * p + n * q = s := by
  constructor
  · rintro ⟨m, n, hmn⟩
    have hm_le_mul : m ≤ m * p := by
      simpa [mul_comm] using Nat.le_mul_of_pos_right hp (n := m)
    have hn_le_mul : n ≤ n * q := by
      simpa [mul_comm] using Nat.le_mul_of_pos_right hq (n := n)
    have hm_mul_le : m * p ≤ s := by omega
    have hn_mul_le : n * q ≤ s := by omega
    refine ⟨m, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hm_le_mul.trans hm_mul_le)),
      n, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hn_le_mul.trans hn_mul_le)), hmn⟩
  · rintro ⟨m, _hm, n, _hn, hmn⟩
    exact ⟨m, n, hmn⟩

private lemma putnam_1971_a5_repBoundedBool_eq_true (p q s : ℕ) :
    putnam_1971_a5_repBoundedBool p q s = true ↔
      ∃ m ∈ Finset.range (s + 1), ∃ n ∈ Finset.range (s + 1), m * p + n * q = s := by
  unfold putnam_1971_a5_repBoundedBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨m, hm, hmtrue⟩
    rw [List.any_eq_true] at hmtrue
    rcases hmtrue with ⟨n, hn, hntrue⟩
    rw [decide_eq_true_eq] at hntrue
    exact ⟨m, Finset.mem_range.mpr (List.mem_range.mp hm),
      n, Finset.mem_range.mpr (List.mem_range.mp hn), hntrue⟩
  · rintro ⟨m, hm, n, hn, hmn⟩
    refine ⟨m, List.mem_range.mpr (Finset.mem_range.mp hm), ?_⟩
    rw [List.any_eq_true]
    exact ⟨n, List.mem_range.mpr (Finset.mem_range.mp hn), by simpa using hmn⟩

private lemma putnam_1971_a5_unrep_ncard_eq_finset_card {p q : ℕ}
    (hcop : Nat.Coprime p q) (hp : 1 < p) (hq : 1 < q) :
    (putnam_1971_a5_unrep p q).ncard = (putnam_1971_a5_unrepFinset p q).card := by
  let B := (p - 1) * (q - 1)
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hset : putnam_1971_a5_unrep p q = (putnam_1971_a5_unrepFinset p q : Set ℕ) := by
    ext s
    constructor
    · intro hs
      have hsN : s ≤ p * q - p - q :=
        putnam_1971_a5_unrep_of_frobenius hcop hp hq hs
      have hsB : s < B := by
        dsimp [B]
        have hN := putnam_1971_a5_frobenius_add_one_eq hp hq
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsB, ?_⟩
      rw [Bool.eq_false_iff]
      intro htrue
      exact hs ((putnam_1971_a5_rep_iff_bounded hp0 hq0).2
        ((putnam_1971_a5_repBoundedBool_eq_true p q s).1 htrue))
    · intro hs
      have hsfin : s ∈ putnam_1971_a5_unrepFinset p q := by simpa using hs
      have hs' := Finset.mem_filter.mp hsfin
      intro hrep
      have htrue := (putnam_1971_a5_repBoundedBool_eq_true p q s).2
        ((putnam_1971_a5_rep_iff_bounded hp0 hq0).1 hrep)
      rw [hs'.2] at htrue
      contradiction
  rw [hset, Set.ncard_coe_finset]

private lemma putnam_1971_a5_not_both_rep {p q s : ℕ}
    (hcop : Nat.Coprime p q) (hp : 1 < p) (hq : 1 < q)
    (hs : s ≤ p * q - p - q)
    (hrep : putnam_1971_a5_rep p q s) :
    (p * q - p - q) - s ∈ putnam_1971_a5_unrep p q := by
  intro hcomp
  have hf := (frobeniusNumber_iff.mp (frobeniusNumber_pair hcop hp hq)).1
  rcases hrep with ⟨m, n, hmn⟩
  rcases hcomp with ⟨m', n', hmn'⟩
  apply hf
  rw [putnam_1971_a5_mem_closure_pair_iff]
  refine ⟨m + m', n + n', ?_⟩
  calc
    (m + m') * p + (n + n') * q = (m * p + n * q) + (m' * p + n' * q) := by ring
    _ = s + ((p * q - p - q) - s) := by rw [hmn, hmn']
    _ = p * q - p - q := Nat.add_sub_of_le hs

private lemma putnam_1971_a5_frobenius_size_bound {p q : ℕ}
    (hcop : Nat.Coprime p q) (hp : 1 < p) (hq : 1 < q)
    (hcard : (putnam_1971_a5_unrep p q).ncard = 35) :
    (p - 1) * (q - 1) ≤ 70 := by
  let N := p * q - p - q
  let R : Set ℕ := {s | s ≤ N ∧ putnam_1971_a5_rep p q s}
  let U : Set ℕ := {s | s ≤ N ∧ s ∈ putnam_1971_a5_unrep p q}
  have hN : N + 1 = (p - 1) * (q - 1) := by
    exact putnam_1971_a5_frobenius_add_one_eq hp hq
  have hUnrepFin : (putnam_1971_a5_unrep p q).Finite := by
    apply Set.finite_of_ncard_ne_zero
    omega
  have hRfin : R.Finite := (Finset.range (N + 1)).finite_toSet.subset (by
    intro s hs
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hs.1))
  have hUfin : U.Finite := (Finset.range (N + 1)).finite_toSet.subset (by
    intro s hs
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hs.1))
  have hUsub : U ⊆ putnam_1971_a5_unrep p q := by
    intro s hs
    exact hs.2
  have hRleU : R.ncard ≤ U.ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun s => N - s) ?maps ?inj hUfin
    · intro s hs
      exact ⟨Nat.sub_le _ _, putnam_1971_a5_not_both_rep hcop hp hq hs.1 hs.2⟩
    · intro x hx y hy hxy
      have hxN : N - x + x = N := Nat.sub_add_cancel hx.1
      have hyN : N - y + y = N := Nat.sub_add_cancel hy.1
      have hsum : (N - x) + x = (N - y) + y := by rw [hxN, hyN]
      change N - x = N - y at hxy
      rw [hxy] at hsum
      exact Nat.add_left_cancel hsum
  have hRunion : R ∪ U = {s | s ≤ N} := by
    ext s
    by_cases hle : s ≤ N
    · by_cases hrep : putnam_1971_a5_rep p q s
      · simp [R, U, hle, hrep, putnam_1971_a5_unrep]
      · simp [R, U, hle, hrep, putnam_1971_a5_unrep]
    · simp [R, U, hle]
  have hdisj : Disjoint R U := by
    rw [Set.disjoint_left]
    intro s hR hU
    exact hU.2 hR.2
  have hcard_range : ({s : ℕ | s ≤ N} : Set ℕ).ncard = N + 1 := by
    have hset : ({s : ℕ | s ≤ N} : Set ℕ) = (Finset.range (N + 1) : Set ℕ) := by
      ext s
      exact ⟨fun hs => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hs),
        fun hs => Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_range]
  have hpartition : R.ncard + U.ncard = N + 1 := by
    rw [← hcard_range, ← hRunion, Set.ncard_union_eq hdisj hRfin hUfin]
  have hUle : U.ncard ≤ 35 := by
    calc
      U.ncard ≤ (putnam_1971_a5_unrep p q).ncard := Set.ncard_le_ncard hUsub hUnrepFin
      _ = 35 := hcard
  have hNle : N + 1 ≤ 70 := by
    omega
  simpa [hN] using hNle

private lemma putnam_1971_a5_gcd_one_of_card {p q : ℕ}
    (hp : 0 < p)
    (hcard : (putnam_1971_a5_unrep p q).ncard = 35) :
    Nat.Coprime p q := by
  have hfinite : (putnam_1971_a5_unrep p q).Finite := by
    apply Set.finite_of_ncard_ne_zero
    omega
  by_contra hcop
  let d := Nat.gcd p q
  have hdgt : 1 < d := by
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_left q hp
    omega
  have hd_inj : Function.Injective fun t : ℕ => d * t + 1 := by
    intro x y hxy
    exact Nat.mul_left_cancel (by omega : 0 < d) (Nat.succ.inj hxy)
  have hinf : (putnam_1971_a5_unrep p q).Infinite := by
    refine Set.infinite_of_injective_forall_mem hd_inj ?_
    intro t hrep
    rcases hrep with ⟨m, n, hmn⟩
    have hdvd_lhs : d ∣ m * p + n * q := by
      exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left p q) m)
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_right p q) n)
    have hdvd : d ∣ d * t + 1 := by
      simpa [hmn] using hdvd_lhs
    have hdvd_one : d ∣ 1 := by
      have hiff : d ∣ 1 ↔ d ∣ d * t + 1 :=
        Nat.dvd_add_iff_right (dvd_mul_right d t) (n := 1)
      exact hiff.mpr hdvd
    have hdle : d ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd_one
    omega
  exact hinf.not_finite hfinite

private lemma putnam_1971_a5_forward_nat {p q : ℕ}
    (hpq : p > q) (hqpos : 0 < q)
    (hcard : (putnam_1971_a5_unrep p q).ncard = 35)
    (h58 : 58 ∈ putnam_1971_a5_unrep p q) :
    p = 11 ∧ q = 8 := by
  have hp : 0 < p := Nat.lt_trans hqpos hpq
  have hcop : Nat.Coprime p q := putnam_1971_a5_gcd_one_of_card hp hcard
  have hq1 : 1 < q := by
    by_contra hqle
    have hqeq : q = 1 := by omega
    have hall : ∀ s : ℕ, putnam_1971_a5_rep p q s := by
      intro s
      refine ⟨0, s, ?_⟩
      simp [hqeq]
    have hempty : putnam_1971_a5_unrep p q = ∅ := by
      ext s
      simp [putnam_1971_a5_unrep, hall s]
    have : (putnam_1971_a5_unrep p q).ncard = 0 := by simp [hempty]
    omega
  have hp1 : 1 < p := lt_trans hq1 hpq
  have hlowerN : 58 ≤ p * q - p - q :=
    putnam_1971_a5_unrep_of_frobenius hcop hp1 hq1 h58
  have hqne2 : q ≠ 2 := by
    intro hqeq
    apply h58
    rw [hqeq]
    exact ⟨0, 29, by norm_num⟩
  have hupperProd : (p - 1) * (q - 1) ≤ 70 :=
    putnam_1971_a5_frobenius_size_bound hcop hp1 hq1 hcard
  have hlowerProd : 59 ≤ (p - 1) * (q - 1) := by
    have hN : p * q - p - q + 1 = (p - 1) * (q - 1) :=
      putnam_1971_a5_frobenius_add_one_eq hp1 hq1
    omega
  have hqle : q ≤ 9 := by
    by_contra hqle
    have : 9 < q := Nat.lt_of_not_ge hqle
    have hpge : q + 1 ≤ p := by omega
    have hpminus : 10 ≤ p - 1 := by omega
    have hqminus : 9 ≤ q - 1 := by omega
    have hprodlarge : 90 ≤ (p - 1) * (q - 1) :=
      Nat.mul_le_mul hpminus hqminus
    omega
  have hple : p ≤ 71 := by
    have hq2 : 0 < q - 1 := by omega
    have h70 : 70 ≤ 70 * (q - 1) := by
      simpa using Nat.le_mul_of_pos_right hq2 (n := 70)
    have hmul : (p - 1) * (q - 1) ≤ 70 * (q - 1) :=
      hupperProd.trans h70
    have hpminus : p - 1 ≤ 70 :=
      Nat.le_of_mul_le_mul_right hmul hq2
    omega
  interval_cases q <;> interval_cases p <;>
    try omega
  all_goals
    first
    | omega
    | have hfalse : False := by
        norm_num at hcop
      exact False.elim hfalse
    | exact ⟨rfl, rfl⟩
    | exfalso
      have hcalc := putnam_1971_a5_unrep_ncard_eq_finset_card hcop hp1 hq1
      rw [hcalc] at hcard
      revert hcard
      native_decide

abbrev putnam_1971_a5_solution : ℤ × ℤ := (11, 8)
-- (11, 8)
/--
After each play of a certain game of solitaire, the player receives either $a$ or $b$ points, where $a$ and $b$ are positive integers with $a > b$; scores accumulate from play to play. If there are $35$ unattainable scores, one of which is $58$, find $a$ and $b$.
-/
theorem putnam_1971_a5
    (a b : ℤ)
    (hab : a > 0 ∧ b > 0 ∧ a > b)
    (pab : ℤ → ℤ → Prop)
    (hpab : ∀ x y, pab x y ↔
      {s : ℕ | ¬∃ m n : ℕ, m*x + n*y = s}.ncard = 35 ∧
      ¬∃ m n : ℕ, m*x + n*y = 58) :
    pab a b ↔ a = putnam_1971_a5_solution.1 ∧ b = putnam_1971_a5_solution.2 :=
  by
  constructor
  · intro hpab_ab
    rcases (hpab a b).1 hpab_ab with ⟨hcard_int, h58_int⟩
    let p : ℕ := a.toNat
    let q : ℕ := b.toNat
    have ha_cast : (p : ℤ) = a := by
      exact Int.toNat_of_nonneg (le_of_lt hab.1)
    have hb_cast : (q : ℤ) = b := by
      exact Int.toNat_of_nonneg (le_of_lt hab.2.1)
    have hqpos : 0 < q := by
      have : (0 : ℤ) < (q : ℤ) := by simpa [hb_cast] using hab.2.1
      exact_mod_cast this
    have hpq : p > q := by
      have : (q : ℤ) < (p : ℤ) := by
        simpa [ha_cast, hb_cast] using hab.2.2
      exact_mod_cast this
    have hcard : (putnam_1971_a5_unrep p q).ncard = 35 := by
      have hcard' :
          {s : ℕ | ¬∃ m n : ℕ, m * (p : ℤ) + n * (q : ℤ) = s}.ncard = 35 := by
        simpa [ha_cast, hb_cast] using hcard_int
      rw [putnam_1971_a5_int_unrep_eq p q] at hcard'
      exact hcard'
    have h58 : 58 ∈ putnam_1971_a5_unrep p q := by
      have h58' : ¬∃ m n : ℕ, m * (p : ℤ) + n * (q : ℤ) = (58 : ℤ) := by
        simpa [ha_cast, hb_cast] using h58_int
      have h58'' :
          58 ∈ {s : ℕ | ¬∃ m n : ℕ, m * (p : ℤ) + n * (q : ℤ) = s} := by
        simpa using h58'
      rw [putnam_1971_a5_int_unrep_eq p q] at h58''
      exact h58''
    rcases putnam_1971_a5_forward_nat hpq hqpos hcard h58 with ⟨hp, hq⟩
    constructor
    · rw [← ha_cast, hp]
      norm_num [putnam_1971_a5_solution]
    · rw [← hb_cast, hq]
      norm_num [putnam_1971_a5_solution]
  · rintro ⟨ha, hb⟩
    subst a
    subst b
    rw [hpab 11 8]
    constructor
    · change
        {s : ℕ |
          ¬∃ m n : ℕ, m * ((11 : ℕ) : ℤ) + n * ((8 : ℕ) : ℤ) = s}.ncard = 35
      rw [putnam_1971_a5_int_unrep_eq 11 8]
      rw [putnam_1971_a5_unrep_ncard_eq_finset_card
        (p := 11) (q := 8) (by norm_num) (by norm_num) (by norm_num)]
      native_decide
    · rintro ⟨m, n, hmn⟩
      have hnat : m * 11 + n * 8 = 58 := by
        exact_mod_cast hmn
      omega
