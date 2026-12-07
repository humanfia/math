import Mathlib

open Set

private def putnam_1974_a1_univ : Finset ℤ := Finset.Icc 1 16

private def putnam_1974_a1_witness : Finset ℤ :=
  {2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16}

private def putnam_1974_a1_good (s : Finset ℤ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
    a ≠ b → b ≠ c → a ≠ c →
      Int.gcd a b > 1 ∨ Int.gcd b c > 1 ∨ Int.gcd a c > 1

private def putnam_1974_a1_bad (a b c : ℤ) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    ¬ (Int.gcd a b > 1 ∨ Int.gcd b c > 1 ∨ Int.gcd a c > 1)

private def putnam_1974_a1_badb (a b c : ℤ) : Bool :=
  (decide (a ≠ b)) && (decide (b ≠ c)) && (decide (a ≠ c)) &&
    !((decide (Int.gcd a b > 1)) ||
      (decide (Int.gcd b c > 1)) ||
      (decide (Int.gcd a c > 1)))

private lemma putnam_1974_a1_bad_of_badb {a b c : ℤ}
    (h : putnam_1974_a1_badb a b c = true) :
    putnam_1974_a1_bad a b c := by
  simp [putnam_1974_a1_badb] at h
  simp [putnam_1974_a1_bad, not_or]
  tauto

private lemma putnam_1974_a1_badb_of_bad {a b c : ℤ}
    (h : putnam_1974_a1_bad a b c) :
    putnam_1974_a1_badb a b c = true := by
  rw [putnam_1974_a1_bad] at h
  simp [not_or] at h
  simp [putnam_1974_a1_badb]
  tauto

private def putnam_1974_a1_badTriples (s : Finset ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (s.product (s.product s)).filter fun p =>
    putnam_1974_a1_badb p.1 p.2.1 p.2.2

private def putnam_1974_a1_goodb (s : Finset ℤ) : Bool :=
  decide ((putnam_1974_a1_badTriples s).card = 0)

private lemma putnam_1974_a1_good_of_goodb {s : Finset ℤ}
    (h : putnam_1974_a1_goodb s = true) :
    putnam_1974_a1_good s := by
  intro a ha b hb c hc hab hbc hac
  by_contra hnot
  have hcard : (putnam_1974_a1_badTriples s).card = 0 :=
    of_decide_eq_true h
  have hbad : putnam_1974_a1_bad a b c := ⟨hab, hbc, hac, hnot⟩
  have hmem : (a, b, c) ∈ putnam_1974_a1_badTriples s := by
    simp [putnam_1974_a1_badTriples, ha, hb, hc, putnam_1974_a1_badb_of_bad hbad]
  have hpos : 0 < (putnam_1974_a1_badTriples s).card :=
    Finset.card_pos.mpr ⟨(a, b, c), hmem⟩
  omega

private lemma putnam_1974_a1_goodb_of_good {s : Finset ℤ}
    (h : putnam_1974_a1_good s) :
    putnam_1974_a1_goodb s = true := by
  apply decide_eq_true
  rw [putnam_1974_a1_badTriples, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, b, c⟩ hp_prod hp_bad_bool
  rcases Finset.mem_product.mp hp_prod with ⟨ha, hp_bc⟩
  rcases Finset.mem_product.mp hp_bc with ⟨hb, hc⟩
  rcases putnam_1974_a1_bad_of_badb hp_bad_bool with ⟨hab, hbc, hac, hnot⟩
  exact hnot (h a ha b hb c hc hab hbc hac)

private lemma putnam_1974_a1_witness_subset :
    putnam_1974_a1_witness ⊆ putnam_1974_a1_univ := by
  native_decide

private lemma putnam_1974_a1_witness_card :
    putnam_1974_a1_witness.card = 11 := by
  native_decide

private lemma putnam_1974_a1_witness_goodb :
    putnam_1974_a1_goodb putnam_1974_a1_witness = true := by
  native_decide

private def putnam_1974_a1_badSets : Finset (Finset ℤ) :=
  putnam_1974_a1_univ.powerset.filter fun s =>
    putnam_1974_a1_goodb s && decide (¬ s.card ≤ 11)

private lemma putnam_1974_a1_upper_cert :
    putnam_1974_a1_badSets.card = 0 := by
  native_decide

private lemma putnam_1974_a1_upper_finset {s : Finset ℤ}
    (hsub : s ⊆ putnam_1974_a1_univ)
    (hgood : putnam_1974_a1_good s) :
    s.card ≤ 11 := by
  have hmem : s ∈ putnam_1974_a1_univ.powerset := by
    simpa [Finset.mem_powerset] using hsub
  by_contra hnot
  have hgoodb : putnam_1974_a1_goodb s = true :=
    putnam_1974_a1_goodb_of_good hgood
  have hgt : 11 < s.card := by
    omega
  have hs_bad : s ∈ putnam_1974_a1_badSets := by
    simp [putnam_1974_a1_badSets, hmem, hgoodb, hgt]
  have hpos : 0 < putnam_1974_a1_badSets.card :=
    Finset.card_pos.mpr ⟨s, hs_bad⟩
  exact (Nat.ne_of_gt hpos) putnam_1974_a1_upper_cert

abbrev putnam_1974_a1_solution : ℕ := 11
-- 11
/--
Call a set of positive integers 'conspiratorial' if no three of them are pairwise relatively prime. What is the largest number of elements in any conspiratorial subset of the integers 1 through 16?
-/
theorem putnam_1974_a1
    (conspiratorial : Set ℤ → Prop)
    (hconspiratorial : ∀ S, conspiratorial S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, (a > 0 ∧ b > 0 ∧ c > 0) ∧ ((a ≠ b ∧ b ≠ c ∧ a ≠ c) → (Int.gcd a b > 1 ∨ Int.gcd b c > 1 ∨ Int.gcd a c > 1))) :
    IsGreatest {k | ∃ S, S ⊆ Icc 1 16 ∧ conspiratorial S ∧ S.encard = k} putnam_1974_a1_solution :=
by
  constructor
  · refine ⟨(putnam_1974_a1_witness : Set ℤ), ?_, ?_, ?_⟩
    · intro x hx
      have hx' : x ∈ putnam_1974_a1_univ := putnam_1974_a1_witness_subset hx
      simpa [putnam_1974_a1_univ] using hx'
    · rw [hconspiratorial]
      intro a ha b hb c hc
      have ha_univ : a ∈ putnam_1974_a1_univ := putnam_1974_a1_witness_subset ha
      have hb_univ : b ∈ putnam_1974_a1_univ := putnam_1974_a1_witness_subset hb
      have hc_univ : c ∈ putnam_1974_a1_univ := putnam_1974_a1_witness_subset hc
      refine ⟨?_, ?_⟩
      · constructor
        · exact (Finset.mem_Icc.mp ha_univ).1
        · constructor
          · exact (Finset.mem_Icc.mp hb_univ).1
          · exact (Finset.mem_Icc.mp hc_univ).1
      · rintro ⟨hab, hbc, hac⟩
        exact putnam_1974_a1_good_of_goodb putnam_1974_a1_witness_goodb
          a ha b hb c hc hab hbc hac
    · rw [putnam_1974_a1_solution]
      rw [Set.encard_coe_eq_coe_finsetCard, putnam_1974_a1_witness_card]
  · rintro k ⟨S, hSsub, hSconsp, hScard⟩
    rw [putnam_1974_a1_solution]
    classical
    have hSfin : S.Finite := (finite_Icc (1 : ℤ) 16).subset hSsub
    let s : Finset ℤ := hSfin.toFinset
    have hs_eq : (s : Set ℤ) = S := by
      ext x
      simp [s]
    have hs_sub : s ⊆ putnam_1974_a1_univ := by
      intro x hx
      have hxS : x ∈ S := by
        have hx' : x ∈ (s : Set ℤ) := hx
        rw [hs_eq] at hx'
        exact hx'
      have hxIcc := hSsub hxS
      simpa [putnam_1974_a1_univ] using hxIcc
    have hs_good : putnam_1974_a1_good s := by
      intro a ha b hb c hc hab hbc hac
      have haS : a ∈ S := by
        have ha' : a ∈ (s : Set ℤ) := ha
        rw [hs_eq] at ha'
        exact ha'
      have hbS : b ∈ S := by
        have hb' : b ∈ (s : Set ℤ) := hb
        rw [hs_eq] at hb'
        exact hb'
      have hcS : c ∈ S := by
        have hc' : c ∈ (s : Set ℤ) := hc
        rw [hs_eq] at hc'
        exact hc'
      exact ((hconspiratorial S).mp hSconsp a haS b hbS c hcS).2 ⟨hab, hbc, hac⟩
    have hcard_le : s.card ≤ 11 :=
      putnam_1974_a1_upper_finset hs_sub hs_good
    have hS_encard : S.encard = s.card := by
      simpa [s] using hSfin.encard_eq_coe_toFinset_card
    rw [hS_encard] at hScard
    calc
      k = (s.card : ℕ∞) := hScard.symm
      _ ≤ 11 := by exact_mod_cast hcard_le
