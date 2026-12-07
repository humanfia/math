import Submission.PeriodEnergy

namespace Submission.PeriodBounds

open scoped ZMod

lemma differenceCount_zero {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) : PeriodEnergy.differenceCount S 0 = S.card := by
  classical
  rw [PeriodEnergy.differenceCount]
  have heq :
      (S.product S).filter (fun x => x.2 - x.1 = 0) =
        S.image fun r => (r, r) := by
    ext x
    constructor
    · intro hx
      have hxfilter := Finset.mem_filter.mp hx
      have hprod := Finset.mem_product.mp hxfilter.1
      have hxy := sub_eq_zero.mp hxfilter.2
      exact Finset.mem_image.mpr
        ⟨x.1, hprod.1, by ext <;> simp [hxy]⟩
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, hax⟩
      subst x
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, ha⟩, sub_self a⟩
  rw [heq, Finset.card_image_iff]
  intro r _ s _ hrs
  exact congrArg Prod.fst hrs

lemma sum_differenceCount {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) :
    ∑ t : ZMod p, PeriodEnergy.differenceCount S t = S.card ^ 2 := by
  classical
  let g : ZMod p × ZMod p → ZMod p := fun x => x.2 - x.1
  have h := Finset.card_eq_sum_card_fiberwise
    (s := S.product S) (t := (Finset.univ : Finset (ZMod p)))
    (f := g) (by intro x _; exact Finset.mem_univ _)
  calc
    ∑ t : ZMod p, PeriodEnergy.differenceCount S t =
        ∑ t : ZMod p, ((S.product S).filter fun x => g x = t).card := rfl
    _ = (S.product S).card := h.symm
    _ = S.card ^ 2 := by simp [pow_two]

lemma differenceCount_le_sq {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (t : ZMod p) :
    PeriodEnergy.differenceCount S t ≤
      PeriodEnergy.differenceCount S t ^ 2 := by
  let n := PeriodEnergy.differenceCount S t
  by_cases hn : n = 0
  · simp [n, hn]
  · have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    nlinarith

theorem two_mul_card_sq_le_additiveEnergy_add_card
    {p : ℕ} [NeZero p] (S : Finset (ZMod p)) :
    2 * S.card ^ 2 ≤ PeriodEnergy.additiveEnergy S + S.card := by
  classical
  let T : Finset (ZMod p) := Finset.univ.erase 0
  let c : ZMod p → ℕ := PeriodEnergy.differenceCount S
  have hcount : ∑ t ∈ T, c t + S.card = S.card ^ 2 := by
    have hsplit := Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod p))) (f := c)
      (Finset.mem_univ (0 : ZMod p))
    change (∑ t ∈ T, c t) + c 0 = ∑ t : ZMod p, c t at hsplit
    rw [show c 0 = S.card by exact differenceCount_zero S,
      show (∑ t : ZMod p, c t) = S.card ^ 2 by
        exact sum_differenceCount S] at hsplit
    omega
  have henergy : PeriodEnergy.additiveEnergy S =
      ∑ t ∈ T, c t ^ 2 + S.card ^ 2 := by
    have hsplit := Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod p))) (f := fun t => c t ^ 2)
      (Finset.mem_univ (0 : ZMod p))
    change (∑ t ∈ T, c t ^ 2) + c 0 ^ 2 =
      ∑ t : ZMod p, c t ^ 2 at hsplit
    rw [show c 0 = S.card by exact differenceCount_zero S] at hsplit
    exact hsplit.symm
  have hoff : ∑ t ∈ T, c t ≤ ∑ t ∈ T, c t ^ 2 := by
    apply Finset.sum_le_sum
    intro t _
    exact differenceCount_le_sq S t
  omega

theorem twenty_eight_le_additiveEnergy_of_card_four
    {p : ℕ} [NeZero p] (S : Finset (ZMod p)) (hcard : S.card = 4) :
    28 ≤ PeriodEnergy.additiveEnergy S := by
  have h := two_mul_card_sq_le_additiveEnergy_add_card S
  norm_num [hcard] at h
  omega

theorem nineteen_le_additiveEnergy_of_negationStable_card_three
    {p : ℕ} [NeZero p] [Fact p.Prime] (hp_two : p ≠ 2)
    (S : Finset (ZMod p)) (hneg : PeriodEnergy.NegationStable S)
    (hcard : S.card = 3) :
    19 ≤ PeriodEnergy.additiveEnergy S := by
  classical
  obtain ⟨r, hr, hS⟩ :=
    Cassels.neg_stable_finset_card_three hp_two S hneg hcard
  have hr_neg : r ≠ -r := by
    intro h
    apply hr
    exact (Cassels.zmod_neg_eq_self_iff_eq_zero_of_prime_ne_two
      hp_two r).mp h.symm
  let T : Finset (ZMod p) := Finset.univ.erase 0
  let c : ZMod p → ℕ := PeriodEnergy.differenceCount S
  have hcr : 2 ≤ c r := by
    change 2 ≤ PeriodEnergy.differenceCount S r
    rw [PeriodEnergy.differenceCount]
    let P : Finset (ZMod p × ZMod p) := {(0, r), (-r, 0)}
    have hPcard : P.card = 2 := by simp [P, hr]
    have hPsub : P ⊆
        (S.product S).filter (fun x => x.2 - x.1 = r) := by
      intro x hx
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;>
        simp [Finset.mem_filter, Finset.mem_product, hS, hr]
    rw [← hPcard]
    exact Finset.card_le_card hPsub
  have hcnr : 2 ≤ c (-r) := by
    change 2 ≤ PeriodEnergy.differenceCount S (-r)
    rw [PeriodEnergy.differenceCount]
    let P : Finset (ZMod p × ZMod p) := {(r, 0), (0, -r)}
    have hPcard : P.card = 2 := by simp [P, hr]
    have hPsub : P ⊆
        (S.product S).filter (fun x => x.2 - x.1 = -r) := by
      intro x hx
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;>
        simp [Finset.mem_filter, Finset.mem_product, hS, hr]
    rw [← hPcard]
    exact Finset.card_le_card hPsub
  let bonus : ZMod p → ℕ := fun t => if t = r ∨ t = -r then 2 else 0
  have htwo_add_le_sq {n : ℕ} (hn : 2 ≤ n) : n + 2 ≤ n ^ 2 := by
    nlinarith
  have hpoint (t : ZMod p) (ht : t ∈ T) :
      c t + bonus t ≤ c t ^ 2 := by
    by_cases htr : t = r
    · subst t
      simp only [bonus, true_or, ↓reduceIte]
      exact htwo_add_le_sq hcr
    · by_cases htnr : t = -r
      · subst t
        simp only [bonus, or_true, ↓reduceIte]
        exact htwo_add_le_sq hcnr
      · simp only [bonus, htr, htnr, or_self, ↓reduceIte, add_zero]
        exact differenceCount_le_sq S t
  have hbonus : ∑ t ∈ T, bonus t = 4 := by
    have hbonus_eq (t : ZMod p) :
        bonus t = (if t = r then 2 else 0) +
          (if t = -r then 2 else 0) := by
      by_cases htr : t = r
      · subst t
        simp [bonus, hr_neg]
      · by_cases htnr : t = -r
        · subst t
          simp [bonus, htr]
        · simp [bonus, htr, htnr]
    simp_rw [hbonus_eq]
    rw [Finset.sum_add_distrib]
    simp [T, hr]
  have hoff : ∑ t ∈ T, c t + 4 ≤ ∑ t ∈ T, c t ^ 2 := by
    have hsum := Finset.sum_le_sum fun t ht => hpoint t ht
    rw [Finset.sum_add_distrib, hbonus] at hsum
    exact hsum
  have hcount : ∑ t ∈ T, c t + 3 = 9 := by
    have hsplit := Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod p))) (f := c)
      (Finset.mem_univ (0 : ZMod p))
    change (∑ t ∈ T, c t) + c 0 = ∑ t : ZMod p, c t at hsplit
    rw [show c 0 = 3 by
        change PeriodEnergy.differenceCount S 0 = 3
        rw [differenceCount_zero, hcard],
      show (∑ t : ZMod p, c t) = 9 by
        change (∑ t : ZMod p, PeriodEnergy.differenceCount S t) = 9
        rw [sum_differenceCount, hcard]
        norm_num] at hsplit
    exact hsplit
  have henergy : PeriodEnergy.additiveEnergy S =
      ∑ t ∈ T, c t ^ 2 + 9 := by
    have hsplit := Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod p))) (f := fun t => c t ^ 2)
      (Finset.mem_univ (0 : ZMod p))
    change (∑ t ∈ T, c t ^ 2) + c 0 ^ 2 =
      ∑ t : ZMod p, c t ^ 2 at hsplit
    rw [show c 0 = 3 by
      change PeriodEnergy.differenceCount S 0 = 3
      rw [differenceCount_zero, hcard]] at hsplit
    norm_num at hsplit
    exact hsplit.symm
  omega

theorem not_belowHouseFourthMomentThreshold_of_card_four_of_twentyNine_le
    {p : ℕ} [NeZero p] (S : Finset (ZMod p))
    (hcard : S.card = 4) (hp : 29 ≤ p) :
    ¬PeriodEnergy.belowHouseFourthMomentThreshold S := by
  intro hthreshold
  let E := PeriodEnergy.additiveEnergy S
  have hE : 28 ≤ E :=
    twenty_eight_le_additiveEnergy_of_card_four S hcard
  have hmul : p * 28 ≤ p * E := Nat.mul_le_mul_left p hE
  have hmulZ : ((p * 28 : ℕ) : ℤ) ≤ ((p * E : ℕ) : ℤ) := by
    exact_mod_cast hmul
  have hpZ : (29 : ℤ) ≤ p := by exact_mod_cast hp
  unfold PeriodEnergy.belowHouseFourthMomentThreshold at hthreshold
  simp only [hcard] at hthreshold
  change (1089 : ℤ) * (((p * E : ℕ) : ℤ) - (4 ^ 4 : ℕ)) <
    5776 * ((4 : ℤ) * ((p : ℤ) - 4)) at hthreshold
  norm_num at hthreshold hmulZ
  omega

theorem not_belowHouseFourthMomentThreshold_of_negationStable_card_three_of_eleven_le
    {p : ℕ} [NeZero p] [Fact p.Prime] (S : Finset (ZMod p))
    (hneg : PeriodEnergy.NegationStable S) (hcard : S.card = 3)
    (hp : 11 ≤ p) :
    ¬PeriodEnergy.belowHouseFourthMomentThreshold S := by
  intro hthreshold
  have hp_two : p ≠ 2 := by omega
  let E := PeriodEnergy.additiveEnergy S
  have hE : 19 ≤ E :=
    nineteen_le_additiveEnergy_of_negationStable_card_three hp_two S hneg hcard
  have hmul : p * 19 ≤ p * E := Nat.mul_le_mul_left p hE
  have hmulZ : ((p * 19 : ℕ) : ℤ) ≤ ((p * E : ℕ) : ℤ) := by
    exact_mod_cast hmul
  have hpZ : (11 : ℤ) ≤ p := by exact_mod_cast hp
  unfold PeriodEnergy.belowHouseFourthMomentThreshold at hthreshold
  simp only [hcard] at hthreshold
  change (1089 : ℤ) * (((p * E : ℕ) : ℤ) - (3 ^ 4 : ℕ)) <
    5776 * ((3 : ℤ) * ((p : ℤ) - 3)) at hthreshold
  norm_num at hthreshold hmulZ
  omega

end Submission.PeriodBounds
