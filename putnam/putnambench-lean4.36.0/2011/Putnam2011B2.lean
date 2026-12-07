import Mathlib

open Topology Filter Matrix

set_option maxHeartbeats 800000

-- {2, 5}
/--
Let $S$ be the set of all ordered triples $(p,q,r)$ of prime numbers for which at least one rational number $x$ satisfies $px^2+qx+r=0$. Which primes appear in seven or more elements of $S$?
-/
theorem putnam_2011_b2
  (S : Set (Fin 3 → ℕ))
  (t : ℕ)
  (hS : S = {s : Fin 3 → ℕ | (s 0).Prime ∧ (s 1).Prime ∧ (s 2).Prime ∧ ∃ x : ℚ, (s 0) * x ^ 2 + (s 1) * x + (s 2) = 0}) :
  (t.Prime ∧ ({s ∈ S | ∃ i : Fin 3, s i = t}.encard ≥ 7))
  ↔ t ∈ (({2, 5}) : Set ℕ ) := by
  have prime_sum_forces_two :
      ∀ {a b : ℕ}, a.Prime → b.Prime → (a + b).Prime → a = 2 ∨ b = 2 := by
    intro a b ha hb hs
    by_contra h
    push_neg at h
    have haodd : Odd a := ha.odd_of_ne_two h.1
    have hbodd : Odd b := hb.odd_of_ne_two h.2
    have hEven : Even (a + b) := haodd.add_odd hbodd
    have hsum2 : a + b = 2 := (hs.even_iff).1 hEven
    have ha2 : 2 ≤ a := ha.two_le
    have hb2 : 2 ≤ b := hb.two_le
    omega
  have prime_prod_forces_two :
      ∀ {a b : ℕ}, a.Prime → b.Prime → (a * b + 1).Prime → a = 2 ∨ b = 2 := by
    intro a b ha hb hs
    by_contra h
    push_neg at h
    have haodd : Odd a := ha.odd_of_ne_two h.1
    have hbodd : Odd b := hb.odd_of_ne_two h.2
    have hEven : Even (a * b + 1) := (haodd.mul hbodd).add_one
    have hprod2 : a * b + 1 = 2 := (hs.even_iff).1 hEven
    have ha2 : 2 ≤ a := ha.two_le
    have hb2 : 2 ≤ b := hb.two_le
    nlinarith
  have prime_triplet :
      ∀ {u : ℕ}, u.Prime → (u - 2).Prime → (u + 2).Prime → u = 5 := by
    intro u hu hm hp
    have hm_ge : 2 ≤ u - 2 := hm.two_le
    have hu_ge4 : 4 ≤ u := by omega
    have hcases : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have h3dvd : 3 ∣ u := (Nat.dvd_iff_mod_eq_zero).2 h0
      have hu3 : u = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hu).1 h3dvd).symm
      omega
    · have h3dvd : 3 ∣ u + 2 := by
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      have hu2eq3 : u + 2 = 3 :=
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3dvd).symm
      omega
    · have h3dvd : 3 ∣ u - 2 := by
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      have hum2eq3 : u - 2 = 3 :=
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hm).1 h3dvd).symm
      omega
  have card_pair_le :
      ∀ {α : Type} [DecidableEq α] (a b : α), ({a, b} : Finset α).card ≤ 2 := by
    intro α _ a b
    calc
      ({a, b} : Finset α).card = (insert a ({b} : Finset α)).card := rfl
      _ ≤ ({b} : Finset α).card + 1 := Finset.card_insert_le a {b}
      _ = 2 := by simp
  have card_four_le :
      ∀ {α : Type} [DecidableEq α] (a b c d : α), ({a, b, c, d} : Finset α).card ≤ 4 := by
    intro α _ a b c d
    calc
      ({a, b, c, d} : Finset α).card = (insert a ({b, c, d} : Finset α)).card := rfl
      _ ≤ ({b, c, d} : Finset α).card + 1 := Finset.card_insert_le a {b, c, d}
      _ ≤ 3 + 1 := by
        have h3 : ({b, c, d} : Finset α).card ≤ 3 := by
          calc
            ({b, c, d} : Finset α).card = (insert b ({c, d} : Finset α)).card := rfl
            _ ≤ ({c, d} : Finset α).card + 1 := Finset.card_insert_le b {c, d}
            _ ≤ 2 + 1 := by
              have h2 : ({c, d} : Finset α).card ≤ 2 := by
                calc
                  ({c, d} : Finset α).card = (insert c ({d} : Finset α)).card := rfl
                  _ ≤ ({d} : Finset α).card + 1 := Finset.card_insert_le c {d}
                  _ = 2 := by simp
              omega
            _ = 3 := by norm_num
        omega
      _ = 4 := by norm_num
  have root_cases :
      ∀ {p q r : ℕ}, p.Prime → r.Prime →
        (∃ x : ℚ, (p : ℚ) * x ^ 2 + (q : ℚ) * x + (r : ℚ) = 0) →
        q = p + r ∨ q = p * r + 1 := by
    intro p q r hp hr hxex
    obtain ⟨x, hx⟩ := hxex
    have hxneg : x < 0 := by
      by_contra hxnot
      have hxnonneg : 0 ≤ x := le_of_not_gt hxnot
      have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (Nat.zero_le q)
      have hr0 : (0 : ℚ) < r := by exact_mod_cast hr.pos
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith
    let P : Polynomial ℤ :=
      Polynomial.X ^ 2 + Polynomial.C (q : ℤ) * Polynomial.X + Polynomial.C ((p * r : ℕ) : ℤ)
    have hmonic : P.Monic := by
      dsimp [P]
      simpa [add_assoc] using
        (Polynomial.monic_X_pow_add
          (p := Polynomial.C (q : ℤ) * Polynomial.X + Polynomial.C ((p * r : ℕ) : ℤ))
          (n := 2)
          (by
            compute_degree! :
              (Polynomial.C (q : ℤ) * Polynomial.X + Polynomial.C ((p * r : ℕ) : ℤ)).degree <
                (2 : WithBot ℕ)))
    have hroot : Polynomial.aeval ((p : ℚ) * x) P = 0 := by
      dsimp [P]
      simp
      nlinarith [congrArg (fun y : ℚ => (p : ℚ) * y) hx]
    obtain ⟨z, hz_eq, hz_dvd_poly⟩ := exists_integer_of_is_root_of_monic hmonic hroot
    have hz_dvd : z ∣ ((p * r : ℕ) : ℤ) := by
      simpa [P] using hz_dvd_poly
    have hzneg : z < 0 := by
      by_contra hznot
      have hznonneg_int : 0 ≤ z := le_of_not_gt hznot
      have hznonneg : (0 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hznonneg_int
      have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
      have hzq : (z : ℚ) = (p : ℚ) * x := hz_eq.symm
      nlinarith
    let n : ℕ := z.natAbs
    have hz_nat : z = -(n : ℤ) := by
      dsimp [n]
      rcases Int.natAbs_eq z with h | h
      · nlinarith
      · exact h
    have hn_dvd_int : ((n : ℤ) ∣ ((p * r : ℕ) : ℤ)) := by
      dsimp [n]
      rwa [Int.natAbs_dvd]
    have hn_dvd : n ∣ p * r := by
      exact_mod_cast hn_dvd_int
    have hrootz_rat : Polynomial.aeval (z : ℚ) P = 0 := by
      simpa [hz_eq] using hroot
    have hz_eqn_rat : (z : ℚ) ^ 2 + (q : ℚ) * (z : ℚ) + ((p * r : ℕ) : ℚ) = 0 := by
      simpa [P] using hrootz_rat
    have hz_eqn_int : z ^ 2 + (q : ℤ) * z + ((p * r : ℕ) : ℤ) = 0 := by
      norm_num at hz_eqn_rat ⊢
      exact_mod_cast hz_eqn_rat
    have hn_eqn : (q : ℤ) * (n : ℤ) = (n : ℤ) ^ 2 + ((p * r : ℕ) : ℤ) := by
      have h := hz_eqn_int
      rw [hz_nat] at h
      norm_num at h ⊢
      nlinarith
    have hn_cases : n = 1 ∨ n = p ∨ n = r ∨ n = p * r := by
      by_cases hpdvdn : p ∣ n
      · obtain ⟨k, hk⟩ := hpdvdn
        have hk_dvd : k ∣ r := by
          apply Nat.dvd_of_mul_dvd_mul_left hp.pos
          rw [hk] at hn_dvd
          simpa [mul_assoc] using hn_dvd
        rcases (Nat.dvd_prime hr).mp hk_dvd with hk1 | hkr
        · right; left
          rw [hk, hk1]
          simp
        · right; right; right
          rw [hk, hkr]
      · have hcop : n.Coprime p := ((hp.coprime_iff_not_dvd).2 hpdvdn).symm
        have hn_dvd_r : n ∣ r := by
          exact (hcop.dvd_mul_left).1 (by simpa [mul_comm] using hn_dvd)
        rcases (Nat.dvd_prime hr).mp hn_dvd_r with hn1 | hnr
        · left; exact hn1
        · right; right; left; exact hnr
    rcases hn_cases with hn1 | hnp | hnr | hnpr
    · right
      have hqint : (q : ℤ) = ((p * r : ℕ) : ℤ) + 1 := by
        rw [hn1] at hn_eqn
        norm_num at hn_eqn ⊢
        nlinarith
      exact_mod_cast hqint
    · left
      have hqint : (q : ℤ) = (p : ℤ) + (r : ℤ) := by
        rw [hnp] at hn_eqn
        have hpzpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
        norm_num at hn_eqn ⊢
        nlinarith
      exact_mod_cast hqint
    · left
      have hqint : (q : ℤ) = (p : ℤ) + (r : ℤ) := by
        rw [hnr] at hn_eqn
        have hrzpos : (0 : ℤ) < r := by exact_mod_cast hr.pos
        norm_num at hn_eqn ⊢
        nlinarith
      exact_mod_cast hqint
    · right
      have hqint : (q : ℤ) = ((p * r : ℕ) : ℤ) + 1 := by
        rw [hnpr] at hn_eqn
        have hprzpos : (0 : ℤ) < ((p * r : ℕ) : ℤ) := by
          exact_mod_cast Nat.mul_pos hp.pos hr.pos
        norm_num at hn_eqn ⊢
        nlinarith
      exact_mod_cast hqint
  have h235 : (![2,5,3] : Fin 3 → ℕ) ∈ S := by
    rw [hS]
    simp
    norm_num
    exact ⟨(-1 : ℚ), by norm_num⟩
  have h352 : (![3,5,2] : Fin 3 → ℕ) ∈ S := by
    rw [hS]
    simp
    norm_num
    exact ⟨(-1 : ℚ), by norm_num⟩
  have h252 : (![2,5,2] : Fin 3 → ℕ) ∈ S := by
    rw [hS]
    simp
    norm_num
    exact ⟨((-1 : ℚ) / 2), by norm_num⟩
  have h572 : (![5,7,2] : Fin 3 → ℕ) ∈ S := by
    rw [hS]
    simp
    norm_num
    exact ⟨(-1 : ℚ), by norm_num⟩
  have h275 : (![2,7,5] : Fin 3 → ℕ) ∈ S := by
    rw [hS]
    simp
    norm_num
    exact ⟨(-1 : ℚ), by norm_num⟩
  have h5112 : (![5,11,2] : Fin 3 → ℕ) ∈ S := by
    rw [hS]
    simp
    norm_num
    exact ⟨(-2 : ℚ), by norm_num⟩
  have h2115 : (![2,11,5] : Fin 3 → ℕ) ∈ S := by
    rw [hS]
    simp
    norm_num
    exact ⟨((-1 : ℚ) / 2), by norm_num⟩
  let F : Finset (Fin 3 → ℕ) :=
    {![2,5,3], ![3,5,2], ![2,5,2], ![5,7,2], ![2,7,5], ![5,11,2], ![2,11,5]}
  have hFcard : F.card = 7 := by decide
  have hlarge2 : ({s ∈ S | ∃ i : Fin 3, s i = 2}.encard ≥ 7) := by
    have hsub : (F : Set (Fin 3 → ℕ)) ⊆ {s ∈ S | ∃ i : Fin 3, s i = 2} := by
      intro s hs
      have hs' :
          s = ![2,5,3] ∨ s = ![3,5,2] ∨ s = ![2,5,2] ∨ s = ![5,7,2] ∨
            s = ![2,7,5] ∨ s = ![5,11,2] ∨ s = ![2,11,5] := by
        simpa [F] using hs
      rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨h235, ⟨0, by norm_num⟩⟩
      · exact ⟨h352, ⟨2, by decide⟩⟩
      · exact ⟨h252, ⟨0, by norm_num⟩⟩
      · exact ⟨h572, ⟨2, by decide⟩⟩
      · exact ⟨h275, ⟨0, by norm_num⟩⟩
      · exact ⟨h5112, ⟨2, by decide⟩⟩
      · exact ⟨h2115, ⟨0, by norm_num⟩⟩
    have hmono := Set.encard_mono hsub
    rw [Set.encard_coe_eq_coe_finsetCard, hFcard] at hmono
    exact hmono
  have hlarge5 : ({s ∈ S | ∃ i : Fin 3, s i = 5}.encard ≥ 7) := by
    have hsub : (F : Set (Fin 3 → ℕ)) ⊆ {s ∈ S | ∃ i : Fin 3, s i = 5} := by
      intro s hs
      have hs' :
          s = ![2,5,3] ∨ s = ![3,5,2] ∨ s = ![2,5,2] ∨ s = ![5,7,2] ∨
            s = ![2,7,5] ∨ s = ![5,11,2] ∨ s = ![2,11,5] := by
        simpa [F] using hs
      rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨h235, ⟨1, by norm_num⟩⟩
      · exact ⟨h352, ⟨1, by norm_num⟩⟩
      · exact ⟨h252, ⟨1, by norm_num⟩⟩
      · exact ⟨h572, ⟨0, by norm_num⟩⟩
      · exact ⟨h275, ⟨2, by decide⟩⟩
      · exact ⟨h5112, ⟨0, by norm_num⟩⟩
      · exact ⟨h2115, ⟨2, by decide⟩⟩
    have hmono := Set.encard_mono hsub
    rw [Set.encard_coe_eq_coe_finsetCard, hFcard] at hmono
    exact hmono
  constructor
  · rintro ⟨htprime, hcard⟩
    by_contra hnotmem
    simp at hnotmem
    have ht_ne2 : t ≠ 2 := hnotmem.1
    have ht_ne5 : t ≠ 5 := hnotmem.2
    let T : Set (Fin 3 → ℕ) := {s ∈ S | ∃ i : Fin 3, s i = t}
    let Sum : Set (Fin 3 → ℕ) :=
      {s | (s 0).Prime ∧ (s 1).Prime ∧ (s 2).Prime ∧ s 1 = s 0 + s 2 ∧
        ∃ i : Fin 3, s i = t}
    let Prod : Set (Fin 3 → ℕ) :=
      {s | (s 0).Prime ∧ (s 1).Prime ∧ (s 2).Prime ∧ s 1 = s 0 * s 2 + 1 ∧
        ∃ i : Fin 3, s i = t}
    have hTsub : T ⊆ Sum ∪ Prod := by
      intro s hs
      rcases hs with ⟨hsS, hcontains⟩
      have hsdef :
          (s 0).Prime ∧ (s 1).Prime ∧ (s 2).Prime ∧
            ∃ x : ℚ, (s 0) * x ^ 2 + (s 1) * x + (s 2) = 0 := by
        simpa [hS] using hsS
      rcases hsdef with ⟨hp0, hp1, hp2, hx⟩
      rcases root_cases hp0 hp2 hx with hsum | hprod
      · left
        exact ⟨hp0, hp1, hp2, hsum, hcontains⟩
      · right
        exact ⟨hp0, hp1, hp2, hprod, hcontains⟩
    have hSum_le : Sum.encard ≤ (2 : ℕ∞) := by
      let SumMid : Set (Fin 3 → ℕ) :=
        {s | (s 0).Prime ∧ (s 1).Prime ∧ (s 2).Prime ∧ s 1 = s 0 + s 2 ∧ s 1 = t}
      let SumSide : Set (Fin 3 → ℕ) :=
        {s | (s 0).Prime ∧ (s 1).Prime ∧ (s 2).Prime ∧ s 1 = s 0 + s 2 ∧
          (s 0 = t ∨ s 2 = t)}
      have hSumSub : Sum ⊆ SumMid ∪ SumSide := by
        intro s hs
        rcases hs with ⟨hp0, hp1, hp2, hrel, hcont⟩
        rcases hcont with ⟨i, hi⟩
        fin_cases i
        · right
          have hi0 : s 0 = t := by simpa using hi
          exact ⟨hp0, hp1, hp2, hrel, Or.inl hi0⟩
        · left
          have hi1 : s 1 = t := by simpa using hi
          exact ⟨hp0, hp1, hp2, hrel, hi1⟩
        · right
          have hi2 : s 2 = t := by simpa using hi
          exact ⟨hp0, hp1, hp2, hrel, Or.inr hi2⟩
      have hMidSub :
          SumMid ⊆ (({![2,t,t-2], ![t-2,t,2]} : Finset (Fin 3 → ℕ)) : Set (Fin 3 → ℕ)) := by
        intro s hs
        rcases hs with ⟨hp0, hp1, hp2, hrel, hmid⟩
        have hsumprime : (s 0 + s 2).Prime := by simpa [hrel] using hp1
        rcases prime_sum_forces_two hp0 hp2 hsumprime with h0 | h2
        · have hs2 : s 2 = t - 2 := by omega
          have hs_eq : s = ![2,t,t-2] := by
            funext j
            fin_cases j <;> simp [h0, hmid, hs2]
          rw [hs_eq]
          simp
        · have hs0 : s 0 = t - 2 := by omega
          have hs_eq : s = ![t-2,t,2] := by
            funext j
            fin_cases j <;> simp [hs0, hmid, h2]
          rw [hs_eq]
          simp
      have hSideSub :
          SumSide ⊆ (({![t,t+2,2], ![2,t+2,t]} : Finset (Fin 3 → ℕ)) : Set (Fin 3 → ℕ)) := by
        intro s hs
        rcases hs with ⟨hp0, hp1, hp2, hrel, hside⟩
        have hsumprime : (s 0 + s 2).Prime := by simpa [hrel] using hp1
        have htwo := prime_sum_forces_two hp0 hp2 hsumprime
        rcases hside with hs0t | hs2t
        · rcases htwo with h0 | h2
          · exfalso; exact ht_ne2 (by omega)
          · have hs1 : s 1 = t + 2 := by nlinarith [hrel, hs0t, h2]
            have hs_eq : s = ![t,t+2,2] := by
              funext j
              fin_cases j <;> simp [hs0t, hs1, h2]
            rw [hs_eq]
            simp
        · rcases htwo with h0 | h2
          · have hs1 : s 1 = t + 2 := by nlinarith [hrel, h0, hs2t]
            have hs_eq : s = ![2,t+2,t] := by
              funext j
              fin_cases j <;> simp [h0, hs1, hs2t]
            rw [hs_eq]
            simp
          · exfalso; exact ht_ne2 (by omega)
      have hMid_le : SumMid.encard ≤ (2 : ℕ∞) := by
        calc
          SumMid.encard ≤ ((({![2,t,t-2], ![t-2,t,2]} : Finset (Fin 3 → ℕ)) : Set (Fin 3 → ℕ)).encard) :=
            Set.encard_mono hMidSub
          _ = (({![2,t,t-2], ![t-2,t,2]} : Finset (Fin 3 → ℕ)).card : ℕ∞) :=
            Set.encard_coe_eq_coe_finsetCard _
          _ ≤ (2 : ℕ∞) := by
            exact ENat.coe_le_coe.2
              (card_pair_le (![2,t,t-2] : Fin 3 → ℕ) (![t-2,t,2] : Fin 3 → ℕ))
      have hSide_le : SumSide.encard ≤ (2 : ℕ∞) := by
        calc
          SumSide.encard ≤ ((({![t,t+2,2], ![2,t+2,t]} : Finset (Fin 3 → ℕ)) : Set (Fin 3 → ℕ)).encard) :=
            Set.encard_mono hSideSub
          _ = (({![t,t+2,2], ![2,t+2,t]} : Finset (Fin 3 → ℕ)).card : ℕ∞) :=
            Set.encard_coe_eq_coe_finsetCard _
          _ ≤ (2 : ℕ∞) := by
            exact ENat.coe_le_coe.2
              (card_pair_le (![t,t+2,2] : Fin 3 → ℕ) (![2,t+2,t] : Fin 3 → ℕ))
      have hNoBoth : ¬ (SumMid.Nonempty ∧ SumSide.Nonempty) := by
        rintro ⟨⟨sm, hsm⟩, ⟨ss, hss⟩⟩
        have htm2prime : (t - 2).Prime := by
          rcases hsm with ⟨hp0, hp1, hp2, hrel, hmid⟩
          have hsumprime : (sm 0 + sm 2).Prime := by simpa [hrel] using hp1
          rcases prime_sum_forces_two hp0 hp2 hsumprime with h0 | h2
          · have hs2 : sm 2 = t - 2 := by omega
            simpa [hs2] using hp2
          · have hs0 : sm 0 = t - 2 := by omega
            simpa [hs0] using hp0
        have ht2prime : (t + 2).Prime := by
          rcases hss with ⟨hp0, hp1, hp2, hrel, hside⟩
          have hsumprime : (ss 0 + ss 2).Prime := by simpa [hrel] using hp1
          have htwo := prime_sum_forces_two hp0 hp2 hsumprime
          rcases hside with hs0t | hs2t
          · rcases htwo with h0 | h2
            · exfalso; exact ht_ne2 (by omega)
            · have hs1 : ss 1 = t + 2 := by nlinarith [hrel, hs0t, h2]
              simpa [hs1] using hp1
          · rcases htwo with h0 | h2
            · have hs1 : ss 1 = t + 2 := by nlinarith [hrel, h0, hs2t]
              simpa [hs1] using hp1
            · exfalso; exact ht_ne2 (by omega)
        exact ht_ne5 (prime_triplet htprime htm2prime ht2prime)
      by_cases hmid_nonempty : SumMid.Nonempty
      · have hside_empty : SumSide = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.2
          intro s hs
          exact hNoBoth ⟨hmid_nonempty, ⟨s, hs⟩⟩
        have hsub_mid : Sum ⊆ SumMid := by
          intro s hs
          rcases hSumSub hs with hm | hs
          · exact hm
          · rw [hside_empty] at hs
            exact False.elim hs
        exact (Set.encard_mono hsub_mid).trans hMid_le
      · have hmid_empty : SumMid = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.2
          intro s hs
          exact hmid_nonempty ⟨s, hs⟩
        have hsub_side : Sum ⊆ SumSide := by
          intro s hs
          rcases hSumSub hs with hm | hs
          · rw [hmid_empty] at hm
            exact False.elim hm
          · exact hs
        exact (Set.encard_mono hsub_side).trans hSide_le
    have hProd_le : Prod.encard ≤ (4 : ℕ∞) := by
      let G : Finset (Fin 3 → ℕ) :=
        {![2,t,(t-1)/2], ![(t-1)/2,t,2], ![t,2*t+1,2], ![2,2*t+1,t]}
      have hGcard : G.card ≤ 4 := by
        dsimp [G]
        exact card_four_le _ _ _ _
      have hsub : Prod ⊆ (G : Set (Fin 3 → ℕ)) := by
        intro s hs
        rcases hs with ⟨hp0, hp1, hp2, hrel, hcont⟩
        have hprodprime : (s 0 * s 2 + 1).Prime := by simpa [hrel] using hp1
        have htwo := prime_prod_forces_two hp0 hp2 hprodprime
        rcases hcont with ⟨i, hi⟩
        fin_cases i
        · have hi0 : s 0 = t := by simpa using hi
          rcases htwo with h0 | h2
          · exfalso; exact ht_ne2 (by omega)
          · have hs1 : s 1 = 2 * t + 1 := by nlinarith [hrel, hi0, h2]
            have hs_eq : s = ![t,2*t+1,2] := by
              funext j
              fin_cases j <;> simp [hi0, hs1, h2]
            rw [hs_eq]
            simp [G]
        · have hi1 : s 1 = t := by simpa using hi
          rcases htwo with h0 | h2
          · have hs2 : s 2 = (t - 1) / 2 := by
              have ht_eq : t = 2 * s 2 + 1 := by nlinarith [hrel, hi1, h0]
              omega
            have hs_eq : s = ![2,t,(t-1)/2] := by
              funext j
              fin_cases j <;> simp [h0, hi1, hs2]
            rw [hs_eq]
            simp [G]
          · have hs0 : s 0 = (t - 1) / 2 := by
              have ht_eq : t = s 0 * 2 + 1 := by nlinarith [hrel, hi1, h2]
              omega
            have hs_eq : s = ![(t-1)/2,t,2] := by
              funext j
              fin_cases j <;> simp [hs0, hi1, h2]
            rw [hs_eq]
            simp [G]
        · have hi2 : s 2 = t := by simpa using hi
          rcases htwo with h0 | h2
          · have hs1 : s 1 = 2 * t + 1 := by nlinarith [hrel, h0, hi2]
            have hs_eq : s = ![2,2*t+1,t] := by
              funext j
              fin_cases j <;> simp [h0, hs1, hi2]
            rw [hs_eq]
            simp [G]
          · exfalso; exact ht_ne2 (by omega)
      calc
        Prod.encard ≤ ((G : Set (Fin 3 → ℕ)).encard) := Set.encard_mono hsub
        _ = (G.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard G
        _ ≤ (4 : ℕ∞) := by exact ENat.coe_le_coe.2 hGcard
    have hT_le : T.encard ≤ (6 : ℕ∞) := by
      calc
        T.encard ≤ (Sum ∪ Prod).encard := Set.encard_mono hTsub
        _ ≤ Sum.encard + Prod.encard := Set.encard_union_le Sum Prod
        _ ≤ (2 : ℕ∞) + (4 : ℕ∞) := add_le_add hSum_le hProd_le
        _ = (6 : ℕ∞) := by norm_num
    have hbad : (7 : ℕ∞) ≤ (6 : ℕ∞) := by
      calc
        (7 : ℕ∞) ≤ T.encard := by simpa [T] using hcard
        _ ≤ (6 : ℕ∞) := hT_le
    norm_num at hbad
  · intro htmem
    rcases (by simpa using htmem : t = 2 ∨ t = 5) with rfl | rfl
    · exact ⟨by norm_num, hlarge2⟩
    · exact ⟨by norm_num, hlarge5⟩
