/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedGridAlphabetCapacity.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedGridAlphabetCapacity.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedGridAlphabetCapacity.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedGridObservation
import Submission.Obl.br3_selected_profile_affine_block_laws.GridAlphabetCapacity

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}

/-- The ENTIRE canonical observation alphabet has a finite logarithmic
capacity, including time and slope labels and all data-grid bins. Thus
rare angular events can be charged on the original law. -/
theorem matchedGridAlphabet_log_card_bound {ρ m i v : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v)
    (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ)
    (hnorm : ∀ j, ‖V j‖ ≤ 2 ∧ ‖A j‖ ≤ 2)
    (htime : ∀ ω, |time ω| ≤ 1) (hnormal : ∀ ω, |normal ω| ≤ 1) :
    Real.log (Fintype.card (MatchedGridAlphabet ρ m i v time normal particle V A)) ≤
      6 * (i + (1 + m) * v) * Real.log (1 / ρ) +
        6 * Real.log 2 + 4 * Real.log 17 + 2 * Real.log 3 := by
  let B := i + (1 + m) * v
  let L := matchedApertureDepths m i v
  let data := matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle)
  have hmv : 0 ≤ m * v := mul_nonneg hm hv
  have hB : 0 ≤ B := by dsimp only [B]; nlinarith only [hi, hv, hmv]
  have hLB (k : Fin 4) : L k ≤ B := by
    fin_cases k
    · change i ≤ i + (1 + m) * v
      nlinarith only [hv, hmv]
    · change i + v ≤ i + (1 + m) * v
      nlinarith only [hmv]
    · change i + m * v ≤ i + (1 + m) * v
      nlinarith only [hv]
    · exact le_rfl
  have hdata (ω : Ω) (k : Fin 4) : |data ω k| ≤ (8 : ℕ) := by
    have hc : |scalarDepthRepresentative ρ v (time ω)| ≤ 1 := by
      simpa only [Nat.cast_one] using scalarDepthRepresentative_abs_le_nat ρ v (time ω) 1
        (by simpa only [Nat.cast_one] using htime ω)
    have hR : |scalarDepthRepresentative ρ (m * v) (normal ω)| ≤ 1 := by
      simpa only [Nat.cast_one] using scalarDepthRepresentative_abs_le_nat ρ (m * v) (normal ω) 1
        (by simpa only [Nat.cast_one] using hnormal ω)
    have h := particleFrame_abs_le hc hR (hnorm (particle ω)).1 (hnorm (particle ω)).2 k
    simpa only [data, matchedPrefixData, Function.comp_apply, Nat.cast_ofNat,
      show (4 : ℝ) * 2 = 8 by norm_num] using h
  have hdatacap := dataDepthGrid_log_card_bound hρ hρ1.le hB L hLB data 8 hdata
  have hlabelDepth (k : Fin 2) : (![v, m * v] : Fin 2 → ℝ) k ≤ B := by
    fin_cases k
    · change v ≤ i + (1 + m) * v
      nlinarith only [hi, hmv]
    · change m * v ≤ i + (1 + m) * v
      nlinarith only [hi, hv]
  have hlabelData (ω : Ω) (k : Fin 2) : |(![time ω, normal ω] : Fin 2 → ℝ) k| ≤ (1 : ℕ) := by
    fin_cases k
    · simpa [Matrix.cons_val] using htime ω
    · simpa [Matrix.cons_val] using hnormal ω
  have hlabelcap := dataDepthGrid_log_card_bound hρ hρ1.le hB ![v, m * v] hlabelDepth
    (fun ω => ![time ω, normal ω]) 1 hlabelData
  change Real.log ((univ.image (matchedLabelGrid ρ m v time normal)).card : ℝ) ≤ _ at hlabelcap
  norm_num only [Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat] at hdatacap hlabelcap
  have hdatapos : 0 < (univ.image (dataDepthGrid ρ L data)).card := card_pos.mpr
    ⟨dataDepthGrid ρ L data (Classical.choice inferInstance), mem_image_of_mem _ (mem_univ _)⟩
  have hlabelpos : 0 < (univ.image (matchedLabelGrid ρ m v time normal)).card := card_pos.mpr
    ⟨matchedLabelGrid ρ m v time normal (Classical.choice inferInstance), mem_image_of_mem _ (mem_univ _)⟩
  have hprod : Real.log (Fintype.card (MatchedGridAlphabet ρ m i v time normal particle V A)) =
      Real.log ((univ.image (dataDepthGrid ρ L data)).card : ℝ) +
        Real.log ((univ.image (matchedLabelGrid ρ m v time normal)).card : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr hdatapos.ne') (Nat.cast_ne_zero.mpr hlabelpos.ne')]
  rw [hprod]
  calc
    _ ≤ 4 * (B * Real.log (1 / ρ) + Real.log 2 + Real.log 17) +
        2 * (B * Real.log (1 / ρ) + Real.log 2 + Real.log 3) := add_le_add hdatacap hlabelcap
    _ = _ := by dsimp only [B]; ring

theorem matchedGridAlphabet_normalized_card_bound {ρ m i v : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v)
    (hell : 1 ≤ Real.log (1 / ρ))
    (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ)
    (hnorm : ∀ j, ‖V j‖ ≤ 2 ∧ ‖A j‖ ≤ 2)
    (htime : ∀ ω, |time ω| ≤ 1) (hnormal : ∀ ω, |normal ω| ≤ 1) :
    Real.log (Fintype.card (MatchedGridAlphabet ρ m i v time normal particle V A)) / Real.log (1 / ρ) ≤
      6 * (i + (1 + m) * v) + 6 * Real.log 2 + 4 * Real.log 17 + 2 * Real.log 3 := by
  have h := matchedGridAlphabet_log_card_bound hρ hρ1 hm hi hv time normal particle V A hnorm htime hnormal
  have he : 0 < Real.log (1 / ρ) := by linarith only [hell]
  let C := 6 * Real.log 2 + 4 * Real.log 17 + 2 * Real.log 3
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hdiv : C / Real.log (1 / ρ) ≤ C :=
    (div_le_iff₀ he).mpr (le_mul_of_one_le_right hC hell)
  calc
    _ ≤ (6 * (i + (1 + m) * v) * Real.log (1 / ρ) + C) / Real.log (1 / ρ) :=
      div_le_div_of_nonneg_right (by simpa only [C, add_assoc] using h) he.le
    _ = 6 * (i + (1 + m) * v) + C / Real.log (1 / ρ) := by field_simp [he.ne'] <;> ring
    _ ≤ 6 * (i + (1 + m) * v) + C := add_le_add le_rfl hdiv
    _ = _ := by dsimp only [C]; ring

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
