/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PhysicalObservationAlphabet.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/PhysicalObservationAlphabet.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 50d9ef21321ffbd83252e32dedb364ddc289bf54.
Source: Submission/Obl/br3_transport_of_cap_bounds/PhysicalObservationAlphabet.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedProfile
import Submission.Obl.br3_selected_profile_affine_block_laws.GridAlphabetCapacity

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open scoped Classical

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- The actual full grid alphabet at an arbitrary real depth tuple.
Negative depths are allowed and use the existing clamped dyadic clock. -/
abbrev PhysicalGridAlphabet (ρ m v : ℝ) (L : Fin 4 → ℝ) (time normal : Ω → ℝ)
    (particle : Ω → Fin n) (V A : Fin n → ℂ) :=
  (univ.image (dataDepthGrid ρ L (matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle)))) ×
    (univ.image (matchedLabelGrid ρ m v time normal))

noncomputable def physicalGridObservation (ρ m v : ℝ) (L : Fin 4 → ℝ) (time normal : Ω → ℝ)
    (particle : Ω → Fin n) (V A : Fin n → ℂ) (ω : Ω) :
    PhysicalGridAlphabet ρ m v L time normal particle V A :=
  (finiteGridTag (dataDepthGrid ρ L (matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle))) ω,
    finiteGridTag (matchedLabelGrid ρ m v time normal) ω)

lemma matchedPhysicalProfile_eq_physicalGrid_information [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (particle : Ω → Fin n) (V A : Fin n → ℂ)
    (ρ m : ℝ) (time normal : Ω → ℝ) (q : Fin 5 → ℝ) :
    matchedPhysicalProfile μ particle V A ρ m time normal q =
      Submission.Lib.BR3PacketFinite.Information.mutualInformation μ particle
        (physicalGridObservation ρ m (depthTimeSplit q).2 (depthTimeSplit q).1 time normal particle V A) /
          Real.log (1 / ρ) := rfl

variable [Nonempty Ω]

/-- Every fixed bounded extension of the physical depth domain has
uniform logarithmic alphabet capacity, independently of the sample law
and every raw particle/label alphabet. -/
theorem physicalGridAlphabet_log_card_bound {ρ m v B : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B)
    (L : Fin 4 → ℝ) (hL : ∀ k, L k ≤ B) (hv : v ≤ B) (hmv : m * v ≤ B)
    (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ)
    (hnorm : ∀ j, ‖V j‖ ≤ 2 ∧ ‖A j‖ ≤ 2)
    (htime : ∀ ω, |time ω| ≤ 1) (hnormal : ∀ ω, |normal ω| ≤ 1) :
    Real.log (Fintype.card (PhysicalGridAlphabet ρ m v L time normal particle V A)) ≤
      6 * B * Real.log (1 / ρ) + 6 * Real.log 2 + 4 * Real.log 17 + 2 * Real.log 3 := by
  let data := matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle)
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
  have hdatacap := dataDepthGrid_log_card_bound hρ hρ1.le hB L hL data 8 hdata
  have hlabelDepth (k : Fin 2) : (![v, m * v] : Fin 2 → ℝ) k ≤ B := by
    fin_cases k
    · simpa [Matrix.cons_val] using hv
    · simpa [Matrix.cons_val] using hmv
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
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr hdatapos.ne') (Nat.cast_ne_zero.mpr hlabelpos.ne')]
  change Real.log ((univ.image (dataDepthGrid ρ L data)).card : ℝ) + _ ≤ _
  linarith only [hdatacap, hlabelcap]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
