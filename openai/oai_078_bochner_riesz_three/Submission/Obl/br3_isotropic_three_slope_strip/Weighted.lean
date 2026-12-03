import Mathlib

noncomputable section

namespace Submission.Obl.br3_isotropic_three_slope_strip

open Finset
open scoped Classical

/-- A good fiber of a dominated probability law has a large support. -/
theorem large_good_fiber {I T : Type*} [Fintype I] [Fintype T]
    (w : I → T → ℝ) (μ : I → ℝ) (π : T → ℝ) (G : T → Prop)
    {L A B : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hw : ∀ i t, 0 ≤ w i t) (hμ : ∀ i, 0 ≤ μ i)
    (hπ : ∀ t, 0 ≤ π t) (hμsum : ∑ i, μ i = 1) (hπsum : ∑ t, π t = 1)
    (hwsum : ∑ t, ∑ i, w i t = 1)
    (hdom : ∀ i t, w i t ≤ L * μ i * π t) (hcap : ∀ i, μ i ≤ A)
    (hbad : (∑ t, if G t then 0 else π t) ≤ B)
    (hsmall : L * B ≤ 1 / 2) :
    ∃ t, G t ∧ 1 ≤ 4 * L * A *
      ((univ.filter (fun i => 0 < w i t)).card : ℝ) := by
  classical
  let F : T → ℝ := fun t => ∑ i, w i t
  have hF (t : T) : F t ≤ L * π t := by
    calc
      _ ≤ ∑ i, L * μ i * π t := sum_le_sum fun i _ => hdom i t
      _ = L * π t := by rw [← sum_mul, ← mul_sum, hμsum]; ring
  have hbadF : (∑ t, if G t then 0 else F t) ≤ L * B := by
    calc
      _ ≤ ∑ t, L * (if G t then 0 else π t) := by
        apply sum_le_sum
        intro t _
        split_ifs <;> simpa using hF t
      _ = L * (∑ t, if G t then 0 else π t) := (mul_sum ..).symm
      _ ≤ L * B := mul_le_mul_of_nonneg_left hbad hL
  have hex : ∃ t, G t ∧ π t / 4 < F t := by
    by_contra! hn
    have htotal : (∑ t, F t) ≤ (∑ t, if G t then 0 else F t) + 1 / 4 := by
      calc
        _ ≤ ∑ t, ((if G t then 0 else F t) + π t / 4) := by
          apply sum_le_sum
          intro t _
          by_cases ht : G t
          · simpa only [ht, if_true, zero_add] using hn t ht
          · simp only [ht, if_false]
            linarith [hπ t]
        _ = _ := by rw [sum_add_distrib, ← sum_div, hπsum]
    change (∑ t, F t) = 1 at hwsum
    linarith
  obtain ⟨t, ht, hFt⟩ := hex
  have hπpos : 0 < π t := by
    by_contra hn
    have hz : π t = 0 := le_antisymm (le_of_not_gt hn) (hπ t)
    have hh := hF t
    rw [hz] at hh hFt
    linarith
  let S := univ.filter (fun i => 0 < w i t)
  have hsupport : F t = ∑ i ∈ S, w i t := by
    symm
    simp only [S, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : 0 < w i t
    · simp only [hi, if_true]
    · simp only [hi, if_false]
      exact le_antisymm (hw i t) (le_of_not_gt hi)
  have hcard : F t ≤ (S.card : ℝ) * (L * A * π t) := by
    rw [hsupport]
    calc
      _ ≤ ∑ i ∈ S, L * A * π t := by
        apply sum_le_sum
        intro i _
        exact (hdom i t).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcap i) hL) (hπ t))
      _ = _ := by simp
  refine ⟨t, ht, ?_⟩
  change 1 ≤ 4 * L * A * (S.card : ℝ)
  have hh : 1 * π t < (4 * L * A * (S.card : ℝ)) * π t := by nlinarith
  exact ((mul_lt_mul_iff_left₀ hπpos).mp hh).le

/-- Conditional independent triples select a large common support of three columns. -/
theorem common_support_triple {I J : Type*} [Fintype I] [Fintype J]
    (q : I → J → ℝ) (μ : I → ℝ) (ν : J → ℝ)
    (G : J → J → J → Prop) {K A B : ℝ}
    (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hq : ∀ i j, 0 ≤ q i j) (hqsum : ∑ i, ∑ j, q i j = 1)
    (hμ : ∀ i, μ i = ∑ j, q i j) (hν : ∀ j, ν j = ∑ i, q i j)
    (hcap : ∀ i, μ i ≤ A) (hdom : ∀ i j, q i j ≤ K * μ i * ν j)
    (hbad : (∑ a, ν a * ∑ b, ν b * ∑ c, if G a b c then 0 else ν c) ≤ B)
    (hsmall : K ^ 3 * B ≤ 1 / 2) :
    ∃ (a b c : J) (S : Finset I), G a b c ∧
      1 ≤ 4 * K ^ 3 * A * (S.card : ℝ) ∧
      ∀ i ∈ S, 0 < q i a ∧ 0 < q i b ∧ 0 < q i c := by
  classical
  have hμ0 (i : I) : 0 ≤ μ i := by rw [hμ]; exact sum_nonneg fun j _ => hq i j
  have hν0 (j : J) : 0 ≤ ν j := by rw [hν]; exact sum_nonneg fun i _ => hq i j
  have hμsum : ∑ i, μ i = 1 := by simpa only [hμ] using hqsum
  have hνsum : ∑ j, ν j = 1 := by
    simp_rw [hν]
    rw [sum_comm]
    exact hqsum
  let r : I → J → ℝ := fun i j => q i j / μ i
  have hr0 (i : I) (j : J) : 0 ≤ r i j := div_nonneg (hq i j) (hμ0 i)
  have hrd (i : I) (j : J) : r i j ≤ K * ν j := by
    by_cases hi : μ i = 0
    · simp only [r, hi, div_zero]
      exact mul_nonneg hK (hν0 j)
    · have hip : 0 < μ i := lt_of_le_of_ne (hμ0 i) (Ne.symm hi)
      apply (div_le_iff₀ hip).2
      calc
        q i j ≤ K * μ i * ν j := hdom i j
        _ = K * ν j * μ i := by ring
  let π : (J × J × J) → ℝ := fun t => ν t.1 * ν t.2.1 * ν t.2.2
  let w : I → (J × J × J) → ℝ := fun i t =>
    μ i * r i t.1 * r i t.2.1 * r i t.2.2
  have hw0 (i : I) (t : J × J × J) : 0 ≤ w i t := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (hμ0 i) (hr0 i _)) (hr0 i _)) (hr0 i _)
  have hπ0 (t : J × J × J) : 0 ≤ π t :=
    mul_nonneg (mul_nonneg (hν0 _) (hν0 _)) (hν0 _)
  have hπsum : ∑ t, π t = 1 := by
    simp only [π, Fintype.sum_prod_type, ← mul_sum, hνsum, mul_one]
  have hwsum : ∑ t, ∑ i, w i t = 1 := by
    rw [sum_comm]
    calc
      _ = ∑ i, μ i := by
        apply sum_congr rfl
        intro i _
        by_cases hi : μ i = 0
        · simp [w, hi]
        · have hrs : ∑ j, r i j = 1 := by
            dsimp [r]
            rw [← sum_div, ← hμ i, div_self hi]
          simp only [w, Fintype.sum_prod_type, ← mul_sum, hrs, mul_one]
      _ = 1 := hμsum
  have hwd (i : I) (t : J × J × J) : w i t ≤ K ^ 3 * μ i * π t := by
    calc
      _ ≤ μ i * (K * ν t.1) * (K * ν t.2.1) * (K * ν t.2.2) := by
        apply mul_le_mul _ (hrd i _) (hr0 i _)
          (mul_nonneg (mul_nonneg (hμ0 i) (mul_nonneg hK (hν0 _)))
            (mul_nonneg hK (hν0 _)))
        apply mul_le_mul _ (hrd i _) (hr0 i _)
          (mul_nonneg (hμ0 i) (mul_nonneg hK (hν0 _)))
        exact mul_le_mul_of_nonneg_left (hrd i _) (hμ0 i)
      _ = _ := by dsimp [π]; ring
  have hb : (∑ t : J × J × J, if G t.1 t.2.1 t.2.2 then 0 else π t) ≤ B := by
    simpa only [π, Fintype.sum_prod_type, mul_sum, mul_ite, mul_zero, mul_assoc] using hbad
  obtain ⟨t, ht, hcard⟩ := large_good_fiber w μ π
    (fun t => G t.1 t.2.1 t.2.2) (pow_nonneg hK 3) hA hw0 hμ0 hπ0
    hμsum hπsum hwsum hwd hcap hb hsmall
  refine ⟨t.1, t.2.1, t.2.2, univ.filter (fun i => 0 < w i t), ht, hcard, ?_⟩
  intro i hi
  have hp : 0 < w i t := (mem_filter.mp hi).2
  have hrq (j : J) (hz : q i j = 0) : r i j = 0 := by simp [r, hz]
  constructor
  · apply lt_of_le_of_ne (hq i _)
    intro hz
    have hh := hrq t.1 hz.symm
    simp [w, hh] at hp
  constructor
  · apply lt_of_le_of_ne (hq i _)
    intro hz
    have hh := hrq t.2.1 hz.symm
    simp [w, hh] at hp
  · apply lt_of_le_of_ne (hq i _)
    intro hz
    have hh := hrq t.2.2 hz.symm
    simp [w, hh] at hp

end Submission.Obl.br3_isotropic_three_slope_strip
