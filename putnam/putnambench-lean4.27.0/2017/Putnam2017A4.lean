import Mathlib

open Topology Filter

private lemma putnam_2017_a4_adjacent_of_sum_gt
    {N : ℕ}
    (score : Fin (2 * N) → Fin 11)
    (hsurj : ∀ k : Fin 11, ∃ i : Fin (2 * N), score i = k)
    (s : Finset (Fin (2 * N)))
    (hcard : s.card = N)
    (hgt :
      (∑ i ∈ s, ((score i : ℕ) : ℤ)) >
        ∑ i ∈ sᶜ, ((score i : ℕ) : ℤ)) :
    ∃ a ∈ s, ∃ b ∈ sᶜ, (score a : ℕ) = (score b : ℕ) + 1 := by
  classical
  have hcomp_card : sᶜ.card = N := by
    rw [Finset.card_compl, Fintype.card_fin, hcard]
    omega
  have hcross :
      ∃ a ∈ s, ∃ b ∈ sᶜ, (score b : ℕ) < (score a : ℕ) := by
    by_contra hnot
    push_neg at hnot
    have hcard_eq : s.card = sᶜ.card := by rw [hcard, hcomp_card]
    let e : (s : Type) ≃ ((sᶜ : Finset (Fin (2 * N))) : Type) :=
      Finset.equivOfCardEq hcard_eq
    have hsum_le_sub :
        (∑ x : s, ((score x : ℕ) : ℤ)) ≤
          ∑ x : s, ((score (e x) : ℕ) : ℤ) := by
      refine Finset.sum_le_sum ?_
      intro x hx
      exact_mod_cast hnot x x.property (e x) (e x).property
    have hsum_le :
        (∑ i ∈ s, ((score i : ℕ) : ℤ)) ≤
          ∑ i ∈ sᶜ, ((score i : ℕ) : ℤ) := by
      calc
        (∑ i ∈ s, ((score i : ℕ) : ℤ)) =
            ∑ x : s, ((score x : ℕ) : ℤ) := by
              exact (Finset.sum_coe_sort s (fun i => ((score i : ℕ) : ℤ))).symm
        _ ≤ ∑ x : s, ((score (e x) : ℕ) : ℤ) := hsum_le_sub
        _ = ∑ y : ((sᶜ : Finset (Fin (2 * N))) : Type), ((score y : ℕ) : ℤ) := by
              exact Equiv.sum_comp e
                (fun y : ((sᶜ : Finset (Fin (2 * N))) : Type) => ((score y : ℕ) : ℤ))
        _ = ∑ i ∈ sᶜ, ((score i : ℕ) : ℤ) := by
              exact Finset.sum_coe_sort sᶜ (fun i => ((score i : ℕ) : ℤ))
    exact (not_lt_of_ge hsum_le) hgt
  rcases hcross with ⟨a, ha, b, hb, hba⟩
  let below : Finset ℕ :=
    (Finset.range (score a : ℕ)).filter
      fun n => ∃ j ∈ sᶜ, (score j : ℕ) = n
  have hb_mem_below : (score b : ℕ) ∈ below := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hba, ⟨b, hb, rfl⟩⟩
  have hbelow_ne : below.Nonempty := ⟨(score b : ℕ), hb_mem_below⟩
  let t := below.max' hbelow_ne
  have ht_mem : t ∈ below := Finset.max'_mem below hbelow_ne
  have ht_range : t < (score a : ℕ) := by
    exact Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1
  rcases (Finset.mem_filter.mp ht_mem).2 with ⟨b0, hb0, hb0score⟩
  have ht_succ_le : t + 1 ≤ (score a : ℕ) := Nat.succ_le_of_lt ht_range
  by_cases hsucc : t + 1 = (score a : ℕ)
  · refine ⟨a, ha, b0, hb0, ?_⟩
    omega
  · have ht_succ_lt : t + 1 < (score a : ℕ) := lt_of_le_of_ne ht_succ_le hsucc
    have ht_succ_lt_11 : t + 1 < 11 := by
      exact lt_of_lt_of_le ht_succ_lt (Nat.le_of_lt (score a).isLt)
    rcases hsurj ⟨t + 1, ht_succ_lt_11⟩ with ⟨a0, ha0score_fin⟩
    have ha0score : (score a0 : ℕ) = t + 1 := by
      rw [ha0score_fin]
    have ha0_not_comp : a0 ∉ sᶜ := by
      intro ha0comp
      have hmem : t + 1 ∈ below := by
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr ht_succ_lt, ⟨a0, ha0comp, ha0score⟩⟩
      have hle_t : t + 1 ≤ t := Finset.le_max' below (t + 1) hmem
      omega
    have ha0 : a0 ∈ s := by
      by_contra ha0s
      exact ha0_not_comp (by simpa [Finset.mem_compl] using ha0s)
    refine ⟨a0, ha0, b0, hb0, ?_⟩
    omega

/--
A class with $2N$ students took a quiz, on which the possible scores were $0,1,\dots,10$. Each of these scores occurred at least once, and the average score was exactly $7.4$. Show that the class can be divided into two groups of $N$ students in such a way that the average score for each group was exactly $7.4$.
-/
theorem putnam_2017_a4
(N : ℕ)
(score : Fin (2 * N) → Fin 11)
(hsurj : ∀ k : Fin 11, ∃ i : Fin (2 * N), score i = k)
(havg : (∑ i : Fin (2 * N), (score i : ℝ)) / (2 * N) = 7.4)
: (∃ s : Finset (Fin (2 * N)), s.card = N ∧ (∑ i ∈ s, (score i : ℝ)) / N = 7.4 ∧ (∑ i ∈ sᶜ, (score i : ℝ)) / N = 7.4) :=
by
  classical
  let wZ : Fin (2 * N) → ℤ := fun i => ((score i : ℕ) : ℤ)
  let totalZ : ℤ := ∑ i, wZ i
  have hNpos : 0 < N := by
    rcases hsurj 0 with ⟨i, _⟩
    have : 0 < 2 * N := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    omega
  have hden : (2 * (N : ℝ)) ≠ 0 := by positivity
  have htotal_cast : ((totalZ : ℤ) : ℝ) = ∑ i : Fin (2 * N), (score i : ℝ) := by
    simp [totalZ, wZ]
  -- This identity makes the total score even, so a nonzero imbalance changes by
  -- at least two when one adjacent-score swap is made.
  have htotal_int : (5 * totalZ : ℤ) = 74 * (N : ℤ) := by
    have h37 : (7.4 : ℝ) = (37 : ℝ) / 5 := by norm_num
    have hmulR : ((5 * totalZ : ℤ) : ℝ) = ((74 * (N : ℤ) : ℤ) : ℝ) := by
      rw [h37] at havg
      have htotalR : ((totalZ : ℤ) : ℝ) / (2 * (N : ℝ)) = (37 : ℝ) / 5 := by
        rwa [htotal_cast]
      field_simp [hden] at htotalR
      norm_num
      linarith
    exact_mod_cast hmulR
  let candidates : Finset (Finset (Fin (2 * N))) :=
    (Finset.univ : Finset (Fin (2 * N))).powersetCard N
  have hcandidates_nonempty : candidates.Nonempty := by
    rw [Finset.powersetCard_nonempty]
    simp [Fintype.card_fin]
    omega
  let sumZ : Finset (Fin (2 * N)) → ℤ := fun s => ∑ i ∈ s, wZ i
  let imbalance : Finset (Fin (2 * N)) → ℕ :=
    fun s => Int.natAbs (2 * sumZ s - totalZ)
  rcases Finset.exists_min_image candidates imbalance hcandidates_nonempty with
    ⟨s, hs_candidates, hs_min⟩
  have hs_card : s.card = N := (Finset.mem_powersetCard.mp hs_candidates).2
  have hsplit : sumZ s + sumZ sᶜ = totalZ := by
    dsimp [sumZ, totalZ]
    exact Finset.sum_add_sum_compl s wZ
  have himbalance_zero : imbalance s = 0 := by
    by_contra hne
    have hdiff_ne : 2 * sumZ s - totalZ ≠ 0 := by
      exact fun hzero => hne (Int.natAbs_eq_zero.mpr hzero)
    have hcase : 2 * sumZ s > totalZ ∨ 2 * sumZ s < totalZ := by omega
    rcases hcase with hpos | hneg
    · have hsum_gt : sumZ s > sumZ sᶜ := by
        omega
      rcases putnam_2017_a4_adjacent_of_sum_gt score hsurj s hs_card hsum_gt with
        ⟨a, ha, b, hb, hab⟩
      let s' : Finset (Fin (2 * N)) := insert b (s.erase a)
      have hb_not_s : b ∉ s := by
        simpa [Finset.mem_compl] using hb
      have hb_not_erase : b ∉ s.erase a := by
        simp [hb_not_s]
      have hs'_card : s'.card = N := by
        rw [Finset.card_insert_of_notMem hb_not_erase, Finset.card_erase_of_mem ha, hs_card]
        omega
      have hs'_cand : s' ∈ candidates := by
        exact Finset.mem_powersetCard.mpr ⟨by intro x hx; simp, hs'_card⟩
      have hsum_s' : sumZ s' = sumZ s - 1 := by
        have hinsert := Finset.sum_insert (s := s.erase a) (a := b)
          (f := wZ) hb_not_erase
        have herase := Finset.sum_erase_add s wZ ha
        have hinsert' : sumZ s' = wZ b + ∑ x ∈ s.erase a, wZ x := by
          simpa [s', sumZ] using hinsert
        have herase' : (∑ x ∈ s.erase a, wZ x) + wZ a = sumZ s := by
          simpa [sumZ] using herase
        have habZ : wZ a = wZ b + 1 := by
          dsimp [wZ]
          exact_mod_cast hab
        omega
      have hnew_lt : imbalance s' < imbalance s := by
        have htwo_le : 2 ≤ 2 * sumZ s - totalZ := by
          omega
        dsimp [imbalance]
        rw [hsum_s']
        have hcalc : 2 * (sumZ s - 1) - totalZ = (2 * sumZ s - totalZ) - 2 := by ring
        rw [hcalc]
        have hnonneg' : 0 ≤ 2 * sumZ s - totalZ - 2 := by omega
        exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hnonneg' (by omega)
      exact not_lt_of_ge (hs_min s' hs'_cand) hnew_lt
    · have hsum_gt : sumZ sᶜ > sumZ s := by
        omega
      have hcomp_card : sᶜ.card = N := by
        rw [Finset.card_compl, Fintype.card_fin, hs_card]
        omega
      have hsum_gt_comp :
          (∑ i ∈ sᶜ, ((score i : ℕ) : ℤ)) >
            ∑ i ∈ (sᶜ)ᶜ, ((score i : ℕ) : ℤ) := by
        simpa [sumZ] using hsum_gt
      rcases putnam_2017_a4_adjacent_of_sum_gt score hsurj sᶜ hcomp_card hsum_gt_comp with
        ⟨a, ha, b, hb, hab⟩
      let s' : Finset (Fin (2 * N)) := insert a (s.erase b)
      have hb_in_s : b ∈ s := by
        simpa using hb
      have ha_not_s : a ∉ s := by
        simpa [Finset.mem_compl] using ha
      have ha_not_erase : a ∉ s.erase b := by
        simp [ha_not_s]
      have hs'_card : s'.card = N := by
        rw [Finset.card_insert_of_notMem ha_not_erase, Finset.card_erase_of_mem hb_in_s,
          hs_card]
        omega
      have hs'_cand : s' ∈ candidates := by
        exact Finset.mem_powersetCard.mpr ⟨by intro x hx; simp, hs'_card⟩
      have hsum_s' : sumZ s' = sumZ s + 1 := by
        have hinsert := Finset.sum_insert (s := s.erase b) (a := a)
          (f := wZ) ha_not_erase
        have herase := Finset.sum_erase_add s wZ hb_in_s
        have hinsert' : sumZ s' = wZ a + ∑ x ∈ s.erase b, wZ x := by
          simpa [s', sumZ] using hinsert
        have herase' : (∑ x ∈ s.erase b, wZ x) + wZ b = sumZ s := by
          simpa [sumZ] using herase
        have habZ : wZ a = wZ b + 1 := by
          dsimp [wZ]
          exact_mod_cast hab
        omega
      have hnew_lt : imbalance s' < imbalance s := by
        have htwo_le : 2 ≤ totalZ - 2 * sumZ s := by
          omega
        dsimp [imbalance]
        rw [hsum_s']
        have hcalc : 2 * (sumZ s + 1) - totalZ = (2 * sumZ s - totalZ) + 2 := by ring
        rw [hcalc]
        have hrewrite_new :
            2 * sumZ s - totalZ + 2 = - (totalZ - 2 * sumZ s - 2) := by ring
        have hrewrite_old : 2 * sumZ s - totalZ = - (totalZ - 2 * sumZ s) := by ring
        rw [hrewrite_new, hrewrite_old, Int.natAbs_neg, Int.natAbs_neg]
        exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)
      exact not_lt_of_ge (hs_min s' hs'_cand) hnew_lt
  have hbalanced : 2 * sumZ s = totalZ := by
    have hz : 2 * sumZ s - totalZ = 0 := Int.natAbs_eq_zero.mp himbalance_zero
    omega
  refine ⟨s, hs_card, ?_, ?_⟩
  · have hsum_cast : ((sumZ s : ℤ) : ℝ) = ∑ i ∈ s, (score i : ℝ) := by
      simp [sumZ, wZ]
    have hbalancedR : (2 : ℝ) * (∑ i ∈ s, (score i : ℝ)) =
        ∑ i : Fin (2 * N), (score i : ℝ) := by
      rw [← hsum_cast, ← htotal_cast]
      exact_mod_cast hbalanced
    have htotal_avg : (∑ i : Fin (2 * N), (score i : ℝ)) = 7.4 * (2 * (N : ℝ)) := by
      field_simp [hden] at havg
      linarith
    field_simp [show (N : ℝ) ≠ 0 by positivity]
    nlinarith
  · have hcomp_sum : sumZ sᶜ = sumZ s := by omega
    have hsum_cast : ((sumZ sᶜ : ℤ) : ℝ) = ∑ i ∈ sᶜ, (score i : ℝ) := by
      simp [sumZ, wZ]
    have hbalancedR : (2 : ℝ) * (∑ i ∈ sᶜ, (score i : ℝ)) =
        ∑ i : Fin (2 * N), (score i : ℝ) := by
      rw [← hsum_cast, ← htotal_cast, hcomp_sum]
      exact_mod_cast hbalanced
    have htotal_avg : (∑ i : Fin (2 * N), (score i : ℝ)) = 7.4 * (2 * (N : ℝ)) := by
      field_simp [hden] at havg
      linarith
    field_simp [show (N : ℝ) ≠ 0 by positivity]
    nlinarith
