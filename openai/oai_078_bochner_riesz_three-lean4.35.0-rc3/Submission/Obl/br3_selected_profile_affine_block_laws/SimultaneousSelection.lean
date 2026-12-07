/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/SimultaneousSelection.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Lib.BR3Transport

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset

/-- A finite list of near-saturated deficits has a common set of typical
parts. The estimate depends on the number of deficits, not the alphabet
of the sample space or the probabilities of individual conditioning cells. -/
theorem simultaneous_deficit_retention {Ω I : Type*} [Fintype Ω] [Fintype I]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (d : I → Ω → ℝ) {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η)
    (hlower : ∀ j ω, -ε ≤ d j ω)
    (hmean : ∀ j, (∑ ω, p ω * d j ω) ≤ ε) :
    (∑ ω ∈ univ.filter (fun ω => ∀ j, d j ω ≤ η), p ω) ≥
      1 - 2 * (Fintype.card I : ℝ) * ε / η := by
  classical
  let total := fun ω => ∑ j, (d j ω + ε)
  have htotal (ω : Ω) : 0 ≤ total ω :=
    sum_nonneg fun j _ => by linarith [hlower j ω]
  have hmeanTotal : (∑ ω, p ω * total ω) ≤ 2 * (Fintype.card I : ℝ) * ε := by
    calc
      _ = ∑ j, ∑ ω, p ω * (d j ω + ε) := by
        simp only [total, mul_sum]
        rw [sum_comm]
      _ = ∑ j, ((∑ ω, p ω * d j ω) + ε) := by
        simp only [mul_add, sum_add_distrib]
        simp only [← sum_mul, hp1, one_mul]
      _ ≤ ∑ _j : I, (2 * ε) := sum_le_sum fun j _ => by linarith [hmean j]
      _ = _ := by simp; ring
  let bad := univ.filter (fun ω => ¬∀ j, d j ω ≤ η)
  have hbad (ω : Ω) (hω : ω ∈ bad) : η ≤ total ω := by
    have hn : ¬∀ j, d j ω ≤ η := (mem_filter.mp hω).2
    push Not at hn
    obtain ⟨j, hj⟩ := hn
    have hsingle : d j ω + ε ≤ total ω :=
      single_le_sum (f := fun k => d k ω + ε)
        (fun k _ => by linarith [hlower k ω]) (mem_univ j)
    linarith
  have hmassBad : (∑ ω ∈ bad, p ω) * η ≤ 2 * (Fintype.card I : ℝ) * ε := by
    calc
      _ = ∑ ω ∈ bad, p ω * η := sum_mul ..
      _ ≤ ∑ ω ∈ bad, p ω * total ω :=
        sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hbad ω hω) (hp ω)
      _ ≤ ∑ ω, p ω * total ω :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun ω _ _ => mul_nonneg (hp ω) (htotal ω))
      _ ≤ _ := hmeanTotal
  have hmass : (∑ ω ∈ univ.filter (fun ω => ∀ j, d j ω ≤ η), p ω) +
      (∑ ω ∈ bad, p ω) = 1 := by
    simp only [bad, sum_filter]
    rw [← sum_add_distrib]
    convert hp1 using 1
    apply sum_congr rfl
    intro ω _
    by_cases h : ∀ j, d j ω ≤ η <;> simp [h]
  have hupper : (∑ ω ∈ bad, p ω) ≤ 2 * (Fintype.card I : ℝ) * ε / η :=
    (le_div_iff₀ hη).mpr hmassBad
  linarith

/-- A typical conditioning cell can also be chosen with controlled mass.
The finite tag alphabet is fixed before precision, so this cost is subpower. -/
theorem exists_typical_deficit_cell {Ω I : Type*} [Fintype Ω] [Fintype I]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (d : I → Ω → ℝ) {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η)
    (hlower : ∀ j ω, -ε ≤ d j ω)
    (hmean : ∀ j, (∑ ω, p ω * d j ω) ≤ ε)
    (hsmall : 2 * (Fintype.card I : ℝ) * ε ≤ η / 2) :
    ∃ ω, 0 < p ω ∧ 1 / (2 * (Fintype.card Ω : ℝ)) ≤ p ω ∧ ∀ j, d j ω ≤ η := by
  classical
  let good := univ.filter (fun ω => ∀ j, d j ω ≤ η)
  have hmass : (1 / 2 : ℝ) ≤ ∑ ω ∈ good, p ω := by
    have h := simultaneous_deficit_retention p hp hp1 d hε hη hlower hmean
    have he : 2 * (Fintype.card I : ℝ) * ε / η ≤ 1 / 2 :=
      (div_le_iff₀ hη).mpr (by linarith)
    linarith
  have hgood : good.Nonempty := by
    by_contra hn
    have hz := not_nonempty_iff_eq_empty.mp hn
    rw [hz, sum_empty] at hmass
    norm_num at hmass
  obtain ⟨ω, hω, hmax⟩ := exists_max_image good p hgood
  have hsum : (∑ q ∈ good, p q) ≤ (good.card : ℝ) * p ω := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (fun q hq => hmax q hq)
  have hcard : (good.card : ℝ) ≤ (Fintype.card Ω : ℝ) := by
    exact_mod_cast card_le_card (filter_subset (fun ω => ∀ j, d j ω ≤ η) univ)
  have hl : (1 / 2 : ℝ) ≤ (Fintype.card Ω : ℝ) * p ω :=
    hmass.trans (hsum.trans (mul_le_mul_of_nonneg_right hcard (hp ω)))
  have hpω : 0 < p ω := by
    have hK : 0 ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hK : 0 < (Fintype.card Ω : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty Ω from ⟨ω⟩)
  refine ⟨ω, hpω, ?_, (mem_filter.mp hω).2⟩
  exact (div_le_iff₀ (by positivity : 0 < 2 * (Fintype.card Ω : ℝ))).mpr (by nlinarith)

end Submission.Obl.br3_selected_profile_affine_block_laws
