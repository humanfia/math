import Mathlib

open Set MvPolynomial

private def putnamRep (A B s : ℕ) : Prop :=
  ∃ m n : ℕ, m * A + n * B = s

private def putnamU (A B : ℕ) : Set ℕ :=
  {s | ¬ putnamRep A B s}

private noncomputable def putnamResidue
    (A B : ℕ) (hAB : 0 < A * B) (p : Fin B × Fin A) : Fin (A * B) :=
  ⟨(p.1.1 * A + p.2.1 * B) % (A * B), Nat.mod_lt _ hAB⟩

private lemma putnamResidue_injective {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hcop : A.Coprime B) :
    Function.Injective (putnamResidue A B (Nat.mul_pos hA hB)) := by
  intro p q hpq
  have hmodAB :
      p.1.1 * A + p.2.1 * B ≡ q.1.1 * A + q.2.1 * B [MOD A * B] := by
    exact congrArg Fin.val hpq
  have hmodA0 := hmodAB.of_dvd (dvd_mul_right A B)
  have hmodA : p.2.1 * B ≡ q.2.1 * B [MOD A] := by
    simpa [Nat.ModEq, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt p.2.2,
      Nat.mod_eq_of_lt q.2.2] using hmodA0
  have hnmod : p.2.1 ≡ q.2.1 [MOD A] :=
    Nat.ModEq.cancel_right_of_coprime hcop.gcd_eq_one hmodA
  have hnval : p.2.1 = q.2.1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt p.2.2, Nat.mod_eq_of_lt q.2.2] using hnmod
  have hmodB0 := hmodAB.of_dvd (dvd_mul_left B A)
  have hmodB : p.1.1 * A ≡ q.1.1 * A [MOD B] := by
    simpa [Nat.ModEq, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt p.1.2,
      Nat.mod_eq_of_lt q.1.2] using hmodB0
  have hmmod : p.1.1 ≡ q.1.1 [MOD B] :=
    Nat.ModEq.cancel_right_of_coprime hcop.symm.gcd_eq_one hmodB
  have hmval : p.1.1 = q.1.1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt p.1.2, Nat.mod_eq_of_lt q.1.2] using hmmod
  cases p with
  | mk p1 p2 =>
    cases q with
    | mk q1 q2 =>
      exact Prod.ext (Fin.ext hmval) (Fin.ext hnval)

private lemma putnamResidue_surjective {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hcop : A.Coprime B) :
    Function.Surjective (putnamResidue A B (Nat.mul_pos hA hB)) := by
  have hinj := putnamResidue_injective (A := A) (B := B) hA hB hcop
  exact ((Fintype.bijective_iff_injective_and_card _).2
    ⟨hinj, by simp [Fintype.card_prod, mul_comm]⟩).2

private lemma putnam_grid_sum_lt_two {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (p : Fin B × Fin A) :
    p.1.1 * A + p.2.1 * B < 2 * (A * B) := by
  have hm : p.1.1 * A < B * A := Nat.mul_lt_mul_of_pos_right p.1.2 hA
  have hn : p.2.1 * B < A * B := Nat.mul_lt_mul_of_pos_right p.2.2 hB
  nlinarith [show B * A = A * B by ring]

private lemma putnam_mod_eq_or_eq_add {t r N : ℕ}
    (hN : 0 < N) (ht : t < 2 * N) (hr : r < N) (hmod : t % N = r) :
    t = r ∨ t = N + r := by
  have hdivmod : t = (t / N) * N + t % N := (Nat.div_add_mod' t N).symm
  have hq : t / N < 2 := by
    rw [Nat.div_lt_iff_lt_mul hN]
    simpa [mul_comm] using ht
  interval_cases t / N <;> omega

private lemma putnam_rep_reduce_lt {A B s : ℕ}
    (hB : 0 < B) (hs : s < A * B) (hrep : putnamRep A B s) :
    ∃ p : Fin B × Fin A, p.1.1 * A + p.2.1 * B = s := by
  rcases hrep with ⟨m, n, hmn⟩
  let n' := n + (m / B) * A
  have hmdecomp : m = (m / B) * B + m % B := (Nat.div_add_mod' m B).symm
  have hs_eq : (m % B) * A + n' * B = s := by
    dsimp [n']
    nlinarith
  have hnlt : n' < A := by
    by_contra hle'
    push_neg at hle'
    have hAB_le_nB : A * B ≤ n' * B := Nat.mul_le_mul_right B hle'
    have hnB_le_s : n' * B ≤ s := by
      rw [← hs_eq]
      exact Nat.le_add_left _ _
    omega
  exact ⟨(⟨m % B, Nat.mod_lt _ hB⟩, ⟨n', hnlt⟩), hs_eq⟩

private lemma putnam_rep_of_ge_mul {A B s : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hcop : A.Coprime B)
    (hs : A * B ≤ s) : putnamRep A B s := by
  let N := A * B
  have hN : 0 < N := Nat.mul_pos hA hB
  obtain ⟨p, hp⟩ := putnamResidue_surjective (A := A) (B := B) hA hB hcop
    ⟨s % N, Nat.mod_lt _ hN⟩
  let T := p.1.1 * A + p.2.1 * B
  have hmod : T % N = s % N := by
    simpa [putnamResidue, T, N] using congrArg Fin.val hp
  have hTlt : T < 2 * N := by
    simpa [T, N] using putnam_grid_sum_lt_two hA hB p
  have hcases := putnam_mod_eq_or_eq_add hN hTlt (Nat.mod_lt _ hN) hmod
  have hsdiv : s = (s / N) * N + s % N := (Nat.div_add_mod' s N).symm
  have hqpos : 1 ≤ s / N := by
    have : 0 < s / N := Nat.div_pos hs hN
    omega
  rcases hcases with hT | hT
  · refine ⟨p.1.1 + (s / N) * B, p.2.1, ?_⟩
    calc
      (p.1.1 + (s / N) * B) * A + p.2.1 * B
          = T + (s / N) * N := by dsimp [T, N]; ring
      _ = (s / N) * N + s % N := by rw [hT]; ring
      _ = s := hsdiv.symm
  · refine ⟨p.1.1 + (s / N - 1) * B, p.2.1, ?_⟩
    have hsub : s / N = (s / N - 1) + 1 := by omega
    calc
      (p.1.1 + (s / N - 1) * B) * A + p.2.1 * B
          = T + (s / N - 1) * N := by dsimp [T, N]; ring
      _ = N + s % N + (s / N - 1) * N := by rw [hT]
      _ = ((s / N - 1) + 1) * N + s % N := by ring
      _ = (s / N) * N + s % N := by rw [← hsub]
      _ = s := hsdiv.symm

private lemma putnam_nat_grid_ne_mul {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hcop : A.Coprime B)
    {p : ℕ × ℕ}
    (hp : p ∈ (Finset.Icc 1 (B - 1) ×ˢ Finset.Icc 1 (A - 1))) :
    p.1 * A + p.2 * B ≠ A * B := by
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
  intro h
  have hdiv : A ∣ p.2 * B := by
    refine ⟨B - p.1, ?_⟩
    have hsub : A * (B - p.1) = A * B - A * p.1 := Nat.mul_sub_left_distrib A B p.1
    have hdiff : p.2 * B = A * B - p.1 * A := by omega
    rw [hsub]
    simpa [mul_comm p.1 A] using hdiff
  have hAdvd : A ∣ p.2 := (hcop.dvd_mul_right).1 hdiv
  have hp2lt : p.2 < A := by omega
  have hp2zero : p.2 = 0 := Nat.eq_zero_of_dvd_of_lt hAdvd hp2lt
  omega

private lemma putnam_nat_grid_high_card {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hcop : A.Coprime B) :
    (((Finset.Icc 1 (B - 1) ×ˢ Finset.Icc 1 (A - 1)).filter
        (fun p : ℕ × ℕ => A * B < p.1 * A + p.2 * B)).card) =
      ((A - 1) * (B - 1)) / 2 := by
  classical
  let P : Finset (ℕ × ℕ) := Finset.Icc 1 (B - 1) ×ˢ Finset.Icc 1 (A - 1)
  let high : ℕ × ℕ → Prop := fun p => A * B < p.1 * A + p.2 * B
  let low : ℕ × ℕ → Prop := fun p => p.1 * A + p.2 * B < A * B
  let H := P.filter high
  let L := P.filter low
  have hHL : H.card = L.card := by
    refine Finset.card_bij'
      (fun p hp => (B - p.1, A - p.2))
      (fun p hp => (B - p.1, A - p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      constructor
      · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        dsimp
        repeat constructor <;> omega
      · dsimp [low]
        have hsum :
            (B - p.1) * A + (A - p.2) * B + (p.1 * A + p.2 * B) =
              2 * (A * B) := by
          rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib]
          have hp1Ale : p.1 * A ≤ B * A := Nat.mul_le_mul_right A (by omega)
          have hp2Ble : p.2 * B ≤ A * B := Nat.mul_le_mul_right B (by omega)
          have hBA : B * A = A * B := by ring
          omega
        nlinarith
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      constructor
      · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        dsimp
        repeat constructor <;> omega
      · dsimp [high]
        have hsum :
            (B - p.1) * A + (A - p.2) * B + (p.1 * A + p.2 * B) =
              2 * (A * B) := by
          rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib]
          have hp1Ale : p.1 * A ≤ B * A := Nat.mul_le_mul_right A (by omega)
          have hp2Ble : p.2 * B ≤ A * B := Nat.mul_le_mul_right B (by omega)
          have hBA : B * A = A * B := by ring
          omega
        nlinarith
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      change (B - (B - p.1), A - (A - p.2)) = p
      exact Prod.ext (by omega) (by omega)
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      change (B - (B - p.1), A - (A - p.2)) = p
      exact Prod.ext (by omega) (by omega)
  have hnotHigh :
      P.filter (fun p : ℕ × ℕ => ¬ high p) = L := by
    ext p
    by_cases hp : p ∈ P
    · have hne := putnam_nat_grid_ne_mul hA hB hcop hp
      simp [L, low, high, hp]
      omega
    · simp [L, hp]
  have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := high)
  rw [hnotHigh] at hpart
  have hpart' : H.card + L.card = P.card := by
    simpa [H] using hpart
  have hPcard : P.card = (B - 1) * (A - 1) := by
    dsimp [P]
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
    have hb : B - 1 + 1 - 1 = B - 1 := by omega
    have ha : A - 1 + 1 - 1 = A - 1 := by omega
    rw [hb, ha]
  have htwice : P.card = 2 * H.card := by omega
  calc
    ((Finset.Icc 1 (B - 1) ×ˢ Finset.Icc 1 (A - 1)).filter
        (fun p : ℕ × ℕ => A * B < p.1 * A + p.2 * B)).card
        = H.card := by rfl
    _ = P.card / 2 := by
      rw [htwice]
      omega
    _ = ((A - 1) * (B - 1)) / 2 := by
      rw [hPcard, mul_comm]

private lemma putnam_grid_high_card {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hcop : A.Coprime B) :
    ((Finset.univ.filter
        (fun p : Fin B × Fin A => A * B < p.1.1 * A + p.2.1 * B)).card) =
      ((A - 1) * (B - 1)) / 2 := by
  classical
  let Dfin : Finset (Fin B × Fin A) :=
    Finset.univ.filter (fun p : Fin B × Fin A => A * B < p.1.1 * A + p.2.1 * B)
  let Dnat : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 (B - 1) ×ˢ Finset.Icc 1 (A - 1)).filter
      (fun p : ℕ × ℕ => A * B < p.1 * A + p.2 * B)
  have hcard : Dfin.card = Dnat.card := by
    refine Finset.card_bij (fun p hp => (p.1.1, p.2.1)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      have hpHigh : A * B < p.1.1 * A + p.2.1 * B := hp.2
      have hp1ne : p.1.1 ≠ 0 := by
        intro h0
        have hlt : p.1.1 * A + p.2.1 * B < A * B := by
          have h2 : p.2.1 * B < A * B := Nat.mul_lt_mul_of_pos_right p.2.2 hB
          simpa [h0] using h2
        omega
      have hp2ne : p.2.1 ≠ 0 := by
        intro h0
        have hlt : p.1.1 * A + p.2.1 * B < A * B := by
          have h1 : p.1.1 * A < B * A := Nat.mul_lt_mul_of_pos_right p.1.2 hA
          nlinarith [show B * A = A * B by ring, h0]
        omega
      constructor
      · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero hp1ne),
          Nat.le_sub_one_of_lt p.1.2⟩,
          Nat.succ_le_of_lt (Nat.pos_of_ne_zero hp2ne),
          Nat.le_sub_one_of_lt p.2.2⟩
      · exact hpHigh
    · intro p hp q hq hpq
      exact Prod.ext (Fin.ext (congrArg Prod.fst hpq)) (Fin.ext (congrArg Prod.snd hpq))
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      refine ⟨(⟨p.1, by omega⟩, ⟨p.2, by omega⟩), ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hp.2⟩
  calc
    (Finset.univ.filter
        (fun p : Fin B × Fin A => A * B < p.1.1 * A + p.2.1 * B)).card
        = Dfin.card := by rfl
    _ = Dnat.card := hcard
    _ = ((A - 1) * (B - 1)) / 2 := by
      exact putnam_nat_grid_high_card hA hB hcop

private lemma putnam_count {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hcop : A.Coprime B) :
    (putnamU A B).ncard = ((A - 1) * (B - 1)) / 2 := by
  classical
  let N := A * B
  have hN : 0 < N := Nat.mul_pos hA hB
  let high : Fin B × Fin A → Prop := fun p => N < p.1.1 * A + p.2.1 * B
  let D : Finset (Fin B × Fin A) := Finset.univ.filter high
  let score : Fin B × Fin A → ℕ := fun p => p.1.1 * A + p.2.1 * B - N
  have hUeq : putnamU A B = (D.image score : Set ℕ) := by
    ext s
    constructor
    · intro hsU
      have hslt : s < N := by
        by_contra hge
        push_neg at hge
        exact hsU (putnam_rep_of_ge_mul hA hB hcop (by simpa [N] using hge))
      have hspos : 0 < s := by
        by_contra hle
        push_neg at hle
        have hrep0 : putnamRep A B s := by
          refine ⟨0, 0, ?_⟩
          omega
        exact hsU hrep0
      obtain ⟨p, hp⟩ := putnamResidue_surjective (A := A) (B := B) hA hB hcop
        ⟨s, by simpa [N] using hslt⟩
      let T := p.1.1 * A + p.2.1 * B
      have hmod : T % N = s := by
        simpa [putnamResidue, T, N] using congrArg Fin.val hp
      have hTlt : T < 2 * N := by
        simpa [T, N] using putnam_grid_sum_lt_two hA hB p
      have hcases := putnam_mod_eq_or_eq_add hN hTlt hslt hmod
      rcases hcases with hT | hT
      · exact (hsU ⟨p.1.1, p.2.1, hT⟩).elim
      · change s ∈ (D.image score : Finset ℕ)
        rw [Finset.mem_image]
        refine ⟨p, ?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by dsimp [high, N, T] at hT ⊢; omega⟩
        · dsimp [score, N, T]
          omega
    · intro hsImg
      change s ∈ (D.image score : Finset ℕ) at hsImg
      rw [Finset.mem_image] at hsImg
      rcases hsImg with ⟨p, hpD, rfl⟩
      rw [Finset.mem_filter] at hpD
      intro hrep
      let T := p.1.1 * A + p.2.1 * B
      have hHigh : N < T := by simpa [D, high, T] using hpD.2
      have hTlt : T < 2 * N := by
        simpa [T, N] using putnam_grid_sum_lt_two hA hB p
      have hslt : T - N < A * B := by omega
      obtain ⟨q, hqsum⟩ := putnam_rep_reduce_lt hB hslt hrep
      have hcoin : putnamResidue A B hN q = putnamResidue A B hN p := by
        apply Fin.ext
        change (q.1.1 * A + q.2.1 * B) % N = T % N
        have hTN : T = N + (T - N) := by omega
        rw [hqsum, hTN]
        simp
      have hqp := putnamResidue_injective hA hB hcop hcoin
      have hsumT : q.1.1 * A + q.2.1 * B = T := by
        rw [hqp]
      omega
  have himgcard : (D.image score).card = D.card := by
    rw [Finset.card_image_of_injOn]
    intro p hp q hq hpq
    change p ∈ D at hp
    change q ∈ D at hq
    rw [Finset.mem_filter] at hp hq
    have hsum : p.1.1 * A + p.2.1 * B = q.1.1 * A + q.2.1 * B := by
      dsimp [score, N] at hpq
      omega
    apply putnamResidue_injective hA hB hcop
    apply Fin.ext
    dsimp [putnamResidue]
    rw [hsum]
  calc
    (putnamU A B).ncard = ((D.image score : Finset ℕ) : Set ℕ).ncard := by rw [hUeq]
    _ = (D.image score).card := by
      exact Set.ncard_coe_finset (D.image score)
    _ = D.card := himgcard
    _ = ((A - 1) * (B - 1)) / 2 := by
      exact putnam_grid_high_card hA hB hcop

private lemma putnam_int_set_eq_nat {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    {s : ℕ | ¬∃ m n : ℕ, m * x + n * y = (s : ℤ)}
      = putnamU x.toNat y.toNat := by
  have hxcast : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx
  have hycast : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hy
  ext s
  constructor
  · intro hs hrep
    rcases hrep with ⟨m, n, hmn⟩
    apply hs
    refine ⟨m, n, ?_⟩
    have hmnz :
        (m : ℤ) * (x.toNat : ℤ) + (n : ℤ) * (y.toNat : ℤ) = (s : ℤ) := by
      exact_mod_cast hmn
    simpa [hxcast, hycast] using hmnz
  · intro hs hrep
    rcases hrep with ⟨m, n, hmn⟩
    apply hs
    refine ⟨m, n, ?_⟩
    have hmnz :
        (m : ℤ) * (x.toNat : ℤ) + (n : ℤ) * (y.toNat : ℤ) = (s : ℤ) := by
      rw [hxcast, hycast]
      exact hmn
    exact_mod_cast hmnz

private lemma putnam_finite_coprime_of_pos {A B : ℕ}
    (_hA : 0 < A) (_hB : 0 < B) (hfin : (putnamU A B).Finite) :
    A.Coprime B := by
  by_contra hcop
  rcases (Nat.Prime.not_coprime_iff_dvd).mp hcop with ⟨p, hpprime, hpA, hpB⟩
  have hinj : Function.Injective (fun k : ℕ => p * k + 1) := by
    intro k l hkl
    have hsucc : (p * k).succ = (p * l).succ := by
      simpa [Nat.succ_eq_add_one] using hkl
    exact Nat.mul_left_cancel hpprime.pos (Nat.succ.inj hsucc)
  have hmem : ∀ k : ℕ, p * k + 1 ∈ putnamU A B := by
    intro k hrep
    rcases hrep with ⟨m, n, hmn⟩
    have hpdivA : p ∣ m * A := dvd_mul_of_dvd_right hpA m
    have hpdivB : p ∣ n * B := dvd_mul_of_dvd_right hpB n
    have hpdiv : p ∣ m * A + n * B := Nat.dvd_add hpdivA hpdivB
    rw [hmn] at hpdiv
    have hpdivk : p ∣ p * k := Nat.dvd_mul_right p k
    have hpone : p ∣ 1 := by
      convert Nat.dvd_sub hpdiv hpdivk using 1
      omega
    exact hpprime.not_dvd_one hpone
  exact (Set.infinite_of_injective_forall_mem hinj hmem) hfin

private lemma putnam_classify_nat {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hBA : B < A) (hcop : A.Coprime B)
    (hcard : (putnamU A B).ncard = 35) (h58 : ¬ putnamRep A B 58) :
    A = 11 ∧ B = 8 := by
  have hcount := putnam_count hA hB hcop
  have hdiv35 : ((A - 1) * (B - 1)) / 2 = 35 := by omega
  have hprodlt : (A - 1) * (B - 1) < 72 := by omega
  have hBle9 : B ≤ 9 := by
    by_contra hnot
    have hBge : 10 ≤ B := by omega
    have hAge : 10 ≤ A - 1 := by omega
    have hBmge : 9 ≤ B - 1 := by omega
    have hprodge : 10 * 9 ≤ (A - 1) * (B - 1) := Nat.mul_le_mul hAge hBmge
    omega
  interval_cases B
  · omega
  · exact False.elim (h58 ⟨0, 29, by omega⟩)
  · have hA36 : A = 36 := by omega
    subst A
    have hg : Nat.gcd 36 3 = 1 := hcop.gcd_eq_one
    norm_num at hg
  · omega
  · omega
  · have hA15 : A = 15 := by omega
    subst A
    have hg : Nat.gcd 15 6 = 1 := hcop.gcd_eq_one
    norm_num at hg
  · omega
  · have hA11 : A = 11 := by omega
    exact ⟨hA11, rfl⟩
  · omega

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
    pab a b ↔ a = ((11, 8) : ℤ × ℤ ).1 ∧ b = ((11, 8) : ℤ × ℤ ).2 := by
  constructor
  · intro hp
    rcases (hpab a b).1 hp with ⟨hcardZ, h58Z⟩
    let A := a.toNat
    let B := b.toNat
    have ha_pos : 0 < a := hab.1
    have hb_pos : 0 < b := hab.2.1
    have hba : b < a := hab.2.2
    have ha_nonneg : 0 ≤ a := le_of_lt ha_pos
    have hb_nonneg : 0 ≤ b := le_of_lt hb_pos
    have hAcast : (A : ℤ) = a := by
      simpa [A] using Int.toNat_of_nonneg ha_nonneg
    have hBcast : (B : ℤ) = b := by
      simpa [B] using Int.toNat_of_nonneg hb_nonneg
    have hApos : 0 < A := by
      have hAz : (0 : ℤ) < (A : ℤ) := by simpa [hAcast] using ha_pos
      exact_mod_cast hAz
    have hBpos : 0 < B := by
      have hBz : (0 : ℤ) < (B : ℤ) := by simpa [hBcast] using hb_pos
      exact_mod_cast hBz
    have hBA : B < A := by
      have hBAz : (B : ℤ) < (A : ℤ) := by simpa [hAcast, hBcast] using hba
      exact_mod_cast hBAz
    have hset : {s : ℕ | ¬∃ m n : ℕ, m * a + n * b = (s : ℤ)}
        = putnamU A B := by
      simpa [A, B] using putnam_int_set_eq_nat ha_nonneg hb_nonneg
    have hcardNat : (putnamU A B).ncard = 35 := by
      rw [← hset]
      exact hcardZ
    have h58Nat : ¬ putnamRep A B 58 := by
      have h58memZ : (58 : ℕ) ∈
          {s : ℕ | ¬∃ m n : ℕ, m * a + n * b = (s : ℤ)} := by
        simpa using h58Z
      have h58memNat : (58 : ℕ) ∈ putnamU A B := by
        rw [← hset]
        exact h58memZ
      exact h58memNat
    have hfin : (putnamU A B).Finite := Set.finite_of_ncard_pos (by omega)
    have hcop : A.Coprime B := putnam_finite_coprime_of_pos hApos hBpos hfin
    rcases putnam_classify_nat hApos hBpos hBA hcop hcardNat h58Nat with ⟨hA11, hB8⟩
    constructor
    · have : a = (11 : ℤ) := by
        rw [← hAcast]
        exact_mod_cast hA11
      simpa using this
    · have : b = (8 : ℤ) := by
        rw [← hBcast]
        exact_mod_cast hB8
      simpa using this
  · intro hsol
    rcases hsol with ⟨ha, hb⟩
    have ha11 : a = (11 : ℤ) := by simpa using ha
    have hb8 : b = (8 : ℤ) := by simpa using hb
    rw [ha11, hb8]
    apply (hpab 11 8).2
    constructor
    · have hset : {s : ℕ | ¬∃ m n : ℕ, m * (11 : ℤ) + n * (8 : ℤ) = (s : ℤ)}
          = putnamU 11 8 := by
        simpa using
          (putnam_int_set_eq_nat (x := (11 : ℤ)) (y := (8 : ℤ)) (by norm_num) (by norm_num))
      have hcount : (putnamU 11 8).ncard = ((11 - 1) * (8 - 1)) / 2 :=
        putnam_count (A := 11) (B := 8) (by norm_num) (by norm_num) (by norm_num)
      change ({s : ℕ | ¬∃ m n : ℕ, m * (11 : ℤ) + n * (8 : ℤ) = (s : ℤ)}).ncard = 35
      rw [hset, hcount]
    · intro hrep
      rcases hrep with ⟨m, n, hmn⟩
      omega
