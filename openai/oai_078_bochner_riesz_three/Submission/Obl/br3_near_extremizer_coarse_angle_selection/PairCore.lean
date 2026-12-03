import Submission.Obl.br3_near_extremizer_coarse_angle_selection.PairTwoCopy
import Submission.Obl.br3_near_extremizer_coarse_angle_selection.Reduction

/-!
# Pair concentration

Every sufficiently fine finite cap test with excess above `-1` has two
conditionally independent labels agreeing in direction to depth `a - 9/γ`
with probability at least one half. This is `PairConcentration γ (9 / γ)`
of `Reduction.lean`.
Written by session x0272 from Mathlib and the accepted lib.
-/

namespace Submission.Obl.br3_near_extremizer_coarse_angle_selection

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RateModel

theorem pair_concentration_core {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) :
    PairConcentration γ (9 / γ) := by
  classical
  intro E hE
  obtain ⟨ρ₀, hρ₀, Herr⟩ := exists_precision_threshold
    (C := 4 * Real.log 2 + Real.log (640000 * (E + 1))) (κ := 1) one_pos
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hρs a ha haE F hexc
  have hρ1 : ρ < 1 := hρs.trans_le (min_le_right _ _)
  have herr := Herr ρ hρ hρs
  set ℓ := Real.log (1 / ρ) with hℓdef
  have hℓ : 0 < ℓ := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  set K := 9 / γ with hK
  have hKpos : 0 < K := by positivity
  -- the information and conditional-time terms
  set I := ∑ i, ∑ j, F.p i j * Real.log (F.p i j / (F.μ i * F.ν j)) with hI
  set T := ∑ i, ∑ j, F.p i j *
    Real.log ((∑ k, if F.c k = F.c j then F.p i k else 0) / F.μ i) with hT
  have hLT : logTransport F.p F.μ F.ν F.c = I + 2 * T := by
    unfold logTransport
    rw [hI, hT, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have hTb : -T ≤ ℓ + Real.log 2 := by
    have h1 := table_conditional_time_le F.p F.μ F.c F.nonneg F.prob F.row
    have h2 := distinct_time_log_card_le F.c hρ hρ1 (t := 1) zero_le_one
      (fun j => (F.time j).1) (by
        intro j k hjk
        rw [Real.rpow_one]
        exact F.sep j k hjk)
    rw [one_mul] at h2
    linarith
  have hexc' : logTransport F.p F.μ F.ν F.c < ℓ * ((1 - γ) * a - F.h + 1) := by
    have : logTransport F.p F.μ F.ν F.c / ℓ < (1 - γ) * a - F.h + 1 := by
      unfold FiniteCapData.excess at hexc
      linarith
    rwa [div_lt_iff₀ hℓ, mul_comm] at this
  have h2c := two_copy_lower F hρ hρ1 ha
  -- the mean level
  set M := ∑ i, ∑ j, ∑ l, pairW F i j l * (lev F j l : ℝ) with hM
  have hexp : (2 * a - (1 + γ) - 2 * F.h) - 2 * γ * M ≤
      ∑ i, ∑ j, ∑ l, pairW F i j l * pairExp F j l := by
    have hle : ∑ i, ∑ j, ∑ l, pairW F i j l *
        ((2 * a - (1 + γ) - 2 * F.h) - 2 * γ * (lev F j l : ℝ)) ≤
        ∑ i, ∑ j, ∑ l, pairW F i j l * pairExp F j l := by
      apply sum_le_sum; intro i _
      apply sum_le_sum; intro j _
      apply sum_le_sum; intro l _
      apply mul_le_mul_of_nonneg_left _ (pairW_nonneg F i j l)
      unfold pairExp bdep
      have hb := le_max_left (a - (lev F j l : ℝ) - 1) 0
      nlinarith
    have heq : ∑ i, ∑ j, ∑ l, pairW F i j l *
        ((2 * a - (1 + γ) - 2 * F.h) - 2 * γ * (lev F j l : ℝ)) =
        (2 * a - (1 + γ) - 2 * F.h) - 2 * γ * M := by
      have hsplit : ∀ i j l, pairW F i j l *
          ((2 * a - (1 + γ) - 2 * F.h) - 2 * γ * (lev F j l : ℝ)) =
          (2 * a - (1 + γ) - 2 * F.h) * pairW F i j l -
            2 * γ * (pairW F i j l * (lev F j l : ℝ)) := fun i j l => by ring
      simp_rw [hsplit, sum_sub_distrib, ← mul_sum]
      rw [sum_pairW F, hM]
      ring
    linarith
  have hlogN : Real.log (640000 * ((⌊a⌋₊ : ℝ) + 1)) ≤ Real.log (640000 * (E + 1)) := by
    apply Real.log_le_log (by positivity)
    have : (⌊a⌋₊ : ℝ) ≤ E := (Nat.floor_le ha).trans haE
    linarith
  have herr' : 4 * Real.log 2 + Real.log (640000 * (E + 1)) < ℓ := by
    rwa [div_lt_one hℓ] at herr
  have hkey : 2 * γ * (a - M) < 9 := by
    have h1 : ℓ * ((2 * a - (1 + γ) - 2 * F.h) - 2 * γ * M) -
        Real.log (640000 * (E + 1)) ≤ 2 * I := by
      have := mul_le_mul_of_nonneg_left hexp hℓ.le
      linarith
    have h2 : 2 * I < 2 * (ℓ * ((1 - γ) * a - F.h + 1)) + 4 * ℓ + 4 * Real.log 2 := by
      rw [hLT] at hexc'
      linarith
    have h3 : ℓ * (2 * γ * (a - M)) < ℓ * 9 := by nlinarith
    exact lt_of_mul_lt_mul_left h3 hℓ.le
  -- Markov's inequality for the depth deficit
  have hlev_le : ∀ j l, (lev F j l : ℝ) ≤ a := fun j l =>
    (Nat.cast_le.mpr (lev_le F j l)).trans (Nat.floor_le ha)
  have hmarkov : (∑ i, ∑ j, ∑ l, if K ≤ a - lev F j l then pairW F i j l else 0) * K ≤
      a - M := by
    calc (∑ i, ∑ j, ∑ l, if K ≤ a - lev F j l then pairW F i j l else 0) * K
        = ∑ i, ∑ j, ∑ l, (if K ≤ a - lev F j l then pairW F i j l * K else 0) := by
          simp only [sum_mul, ite_mul, zero_mul]
      _ ≤ ∑ i, ∑ j, ∑ l, pairW F i j l * (a - lev F j l) := by
          apply sum_le_sum; intro i _
          apply sum_le_sum; intro j _
          apply sum_le_sum; intro l _
          split_ifs with h
          · exact mul_le_mul_of_nonneg_left h (pairW_nonneg F i j l)
          · exact mul_nonneg (pairW_nonneg F i j l) (sub_nonneg.mpr (hlev_le j l))
      _ = a - M := by
          have hsplit : ∀ i j l, pairW F i j l * (a - lev F j l) =
              a * pairW F i j l - pairW F i j l * (lev F j l : ℝ) := fun i j l => by ring
          simp_rw [hsplit, sum_sub_distrib, ← mul_sum]
          rw [sum_pairW F, hM]
          ring
  have hbad : (∑ i, ∑ j, ∑ l, if K ≤ a - lev F j l then pairW F i j l else 0) < 1 / 2 := by
    have hKM : (a - M) < K / 2 := by
      rw [hK]
      rw [show 9 / γ / 2 = 9 / (2 * γ) by ring, lt_div_iff₀ (by positivity)]
      linarith
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_right hcon hKpos.le
    linarith
  -- close pairs have close directions
  have hnear : ∀ j l, a - (lev F j l : ℝ) < K →
      |(F.r l * star (F.r j)).im| ≤ 16 * ρ ^ (max (a - K) 0) := by
    intro j l hjl
    have h1 : ang F j l ≤ ρ ^ (lev F j l : ℝ) := ang_le_lev F j l
    have h2 : ρ ^ (lev F j l : ℝ) ≤ ρ ^ (max (a - K) 0) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
        (max_le (by linarith) (Nat.cast_nonneg _))
    have h3 : 0 ≤ ρ ^ (max (a - K) 0) := Real.rpow_nonneg hρ.le _
    unfold ang at h1
    linarith
  have hpn : 1 - (∑ i, ∑ j, ∑ l, if K ≤ a - lev F j l then pairW F i j l else 0) ≤
      pairNear F K := by
    rw [← sum_pairW F]
    simp only [← sum_sub_distrib]
    unfold pairNear
    apply sum_le_sum; intro i _
    apply sum_le_sum; intro j _
    apply sum_le_sum; intro l _
    by_cases h : K ≤ a - lev F j l
    · simp only [h, if_true, sub_self]
      split_ifs
      · exact pairW_nonneg F i j l
      · exact le_rfl
    · have hlt : a - (lev F j l : ℝ) < K := lt_of_not_ge h
      simp only [h, if_false, sub_zero, hnear j l hlt, if_true]
      exact le_rfl
  linarith

end Submission.Obl.br3_near_extremizer_coarse_angle_selection
