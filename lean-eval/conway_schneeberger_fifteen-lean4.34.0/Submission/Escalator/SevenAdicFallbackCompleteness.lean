import Submission.Escalator.SevenAdicFallbackResidues7

namespace Submission.Escalator

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem sevenAdic_fallback_complete_7 {m : ℕ}
    (hlow : 9 * 7 < m) (hhigh : m ≤ 81 * 7)
    (hbad : sevenAdicSquarefreeBadResidue m)
    (hnot : ¬ sevenAdicHasSmallGoodShift m 7) :
    m ∈ sevenAdicFallbackValues 7 := by
  have hbadResidue := sevenAdic_badResidue_mod_588 hbad
  have hnotResidue : ¬ sevenAdicResidueHasSmallGoodShift (m % 588) 7 := by
    intro hshift
    exact hnot ((sevenAdic_smallShift_iff_residue hlow).mpr hshift)
  have hquotientHigh : m / 588 ≤ 0 := by
    have hmul := Nat.div_mul_le_self m 588
    omega
  have hresidue := sevenAdic_fallback_residues_7
    ⟨m % 588, Nat.mod_lt _ (by norm_num)⟩ hbadResidue hnotResidue
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hresidue
  rcases hresidue with hresidue | hresidue | hresidue | hresidue
  all_goals have hdecomposition := Nat.mod_add_div m 588
  all_goals rw [hresidue] at hdecomposition
  all_goals interval_cases hquotient : m / 588
  all_goals norm_num [hquotient] at hdecomposition
  all_goals subst m
  all_goals first | omega | norm_num [sevenAdicFallbackValues]

private theorem sevenAdic_fallback_complete_119 {m : ℕ}
    (hlow : 9 * 119 < m) (hhigh : m ≤ 81 * 119)
    (hbad : sevenAdicSquarefreeBadResidue m)
    (hnot : ¬ sevenAdicHasSmallGoodShift m 119) :
    m ∈ sevenAdicFallbackValues 119 := by
  have hbadResidue := sevenAdic_badResidue_mod_588 hbad
  have hnotResidue : ¬ sevenAdicResidueHasSmallGoodShift (m % 588) 119 := by
    intro hshift
    exact hnot ((sevenAdic_smallShift_iff_residue hlow).mpr hshift)
  have hquotientHigh : m / 588 ≤ 16 := by
    have hmul := Nat.div_mul_le_self m 588
    omega
  have hresidue := sevenAdic_fallback_residues_119
    ⟨m % 588, Nat.mod_lt _ (by norm_num)⟩ hbadResidue hnotResidue
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hresidue
  rcases hresidue with hresidue | hresidue | hresidue | hresidue | hresidue | hresidue | hresidue
  all_goals have hdecomposition := Nat.mod_add_div m 588
  all_goals rw [hresidue] at hdecomposition
  all_goals interval_cases hquotient : m / 588
  all_goals norm_num [hquotient] at hdecomposition
  all_goals subst m
  all_goals first | omega | norm_num [sevenAdicFallbackValues]

private theorem sevenAdic_fallback_complete_238 {m : ℕ}
    (hlow : 9 * 238 < m) (hhigh : m ≤ 81 * 238)
    (hbad : sevenAdicSquarefreeBadResidue m)
    (hnot : ¬ sevenAdicHasSmallGoodShift m 238) :
    m ∈ sevenAdicFallbackValues 238 := by
  have hbadResidue := sevenAdic_badResidue_mod_588 hbad
  have hnotResidue : ¬ sevenAdicResidueHasSmallGoodShift (m % 588) 238 := by
    intro hshift
    exact hnot ((sevenAdic_smallShift_iff_residue hlow).mpr hshift)
  have hquotientHigh : m / 588 ≤ 32 := by
    have hmul := Nat.div_mul_le_self m 588
    omega
  have hresidue := sevenAdic_fallback_residues_238
    ⟨m % 588, Nat.mod_lt _ (by norm_num)⟩ hbadResidue hnotResidue
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hresidue
  rcases hresidue with hresidue | hresidue | hresidue | hresidue | hresidue | hresidue
  all_goals have hdecomposition := Nat.mod_add_div m 588
  all_goals rw [hresidue] at hdecomposition
  all_goals interval_cases hquotient : m / 588
  all_goals norm_num [hquotient] at hdecomposition
  all_goals subst m
  all_goals first | omega | norm_num [sevenAdicFallbackValues]

private theorem sevenAdic_fallback_complete_266 {m : ℕ}
    (hlow : 9 * 266 < m) (hhigh : m ≤ 81 * 266)
    (hbad : sevenAdicSquarefreeBadResidue m)
    (hnot : ¬ sevenAdicHasSmallGoodShift m 266) :
    m ∈ sevenAdicFallbackValues 266 := by
  have hbadResidue := sevenAdic_badResidue_mod_588 hbad
  have hnotResidue : ¬ sevenAdicResidueHasSmallGoodShift (m % 588) 266 := by
    intro hshift
    exact hnot ((sevenAdic_smallShift_iff_residue hlow).mpr hshift)
  have hquotientHigh : m / 588 ≤ 36 := by
    have hmul := Nat.div_mul_le_self m 588
    omega
  have hresidue := sevenAdic_fallback_residues_266
    ⟨m % 588, Nat.mod_lt _ (by norm_num)⟩ hbadResidue hnotResidue
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hresidue
  rcases hresidue with hresidue | hresidue | hresidue | hresidue | hresidue | hresidue
  all_goals have hdecomposition := Nat.mod_add_div m 588
  all_goals rw [hresidue] at hdecomposition
  all_goals interval_cases hquotient : m / 588
  all_goals norm_num [hquotient] at hdecomposition
  all_goals subst m
  all_goals first | omega | norm_num [sevenAdicFallbackValues]

private theorem sevenAdic_fallback_complete_280 {m : ℕ}
    (hlow : 9 * 280 < m) (hhigh : m ≤ 81 * 280)
    (hbad : sevenAdicSquarefreeBadResidue m)
    (hnot : ¬ sevenAdicHasSmallGoodShift m 280) :
    m ∈ sevenAdicFallbackValues 280 := by
  have hbadResidue := sevenAdic_badResidue_mod_588 hbad
  have hnotResidue : ¬ sevenAdicResidueHasSmallGoodShift (m % 588) 280 := by
    intro hshift
    exact hnot ((sevenAdic_smallShift_iff_residue hlow).mpr hshift)
  have hquotientHigh : m / 588 ≤ 38 := by
    have hmul := Nat.div_mul_le_self m 588
    omega
  have hresidue := sevenAdic_fallback_residues_280
    ⟨m % 588, Nat.mod_lt _ (by norm_num)⟩ hbadResidue hnotResidue
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hresidue
  rcases hresidue with hresidue | hresidue | hresidue | hresidue | hresidue | hresidue | hresidue | hresidue
  all_goals have hdecomposition := Nat.mod_add_div m 588
  all_goals rw [hresidue] at hdecomposition
  all_goals interval_cases hquotient : m / 588
  all_goals norm_num [hquotient] at hdecomposition
  all_goals subst m
  all_goals first | omega | norm_num [sevenAdicFallbackValues]

private theorem sevenAdic_fallback_complete_287 {m : ℕ}
    (hlow : 9 * 287 < m) (hhigh : m ≤ 81 * 287)
    (hbad : sevenAdicSquarefreeBadResidue m)
    (hnot : ¬ sevenAdicHasSmallGoodShift m 287) :
    m ∈ sevenAdicFallbackValues 287 := by
  have hbadResidue := sevenAdic_badResidue_mod_588 hbad
  have hnotResidue : ¬ sevenAdicResidueHasSmallGoodShift (m % 588) 287 := by
    intro hshift
    exact hnot ((sevenAdic_smallShift_iff_residue hlow).mpr hshift)
  have hquotientHigh : m / 588 ≤ 39 := by
    have hmul := Nat.div_mul_le_self m 588
    omega
  have hresidue := sevenAdic_fallback_residues_287
    ⟨m % 588, Nat.mod_lt _ (by norm_num)⟩ hbadResidue hnotResidue
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hresidue
  rcases hresidue with hresidue | hresidue | hresidue | hresidue | hresidue | hresidue | hresidue
  all_goals have hdecomposition := Nat.mod_add_div m 588
  all_goals rw [hresidue] at hdecomposition
  all_goals interval_cases hquotient : m / 588
  all_goals norm_num [hquotient] at hdecomposition
  all_goals subst m
  all_goals first | omega | norm_num [sevenAdicFallbackValues]

private theorem sevenAdic_fallback_complete_329 {m : ℕ}
    (hlow : 9 * 329 < m) (hhigh : m ≤ 81 * 329)
    (hbad : sevenAdicSquarefreeBadResidue m)
    (hnot : ¬ sevenAdicHasSmallGoodShift m 329) :
    m ∈ sevenAdicFallbackValues 329 := by
  have hbadResidue := sevenAdic_badResidue_mod_588 hbad
  have hnotResidue : ¬ sevenAdicResidueHasSmallGoodShift (m % 588) 329 := by
    intro hshift
    exact hnot ((sevenAdic_smallShift_iff_residue hlow).mpr hshift)
  have hquotientHigh : m / 588 ≤ 45 := by
    have hmul := Nat.div_mul_le_self m 588
    omega
  have hresidue := sevenAdic_fallback_residues_329
    ⟨m % 588, Nat.mod_lt _ (by norm_num)⟩ hbadResidue hnotResidue
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hresidue
  rcases hresidue with hresidue | hresidue | hresidue | hresidue | hresidue | hresidue | hresidue
  all_goals have hdecomposition := Nat.mod_add_div m 588
  all_goals rw [hresidue] at hdecomposition
  all_goals interval_cases hquotient : m / 588
  all_goals norm_num [hquotient] at hdecomposition
  all_goals subst m
  all_goals first | omega | norm_num [sevenAdicFallbackValues]

theorem sevenAdic_fallback_complete (m complement : ℕ)
    (hcomplement : complement ∈ ordinarySevenAdicComplements)
    (hlow : 9 * complement < m) (hhigh : m ≤ 81 * complement)
    (hbad : sevenAdicSquarefreeBadResidue m)
    (hnot : ¬ sevenAdicHasSmallGoodShift m complement) :
    m ∈ sevenAdicFallbackValues complement := by
  simp only [ordinarySevenAdicComplements, List.mem_cons, List.not_mem_nil, or_false] at hcomplement
  rcases hcomplement with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sevenAdic_fallback_complete_7 hlow hhigh hbad hnot
  · exact sevenAdic_fallback_complete_119 hlow hhigh hbad hnot
  · exact sevenAdic_fallback_complete_238 hlow hhigh hbad hnot
  · interval_cases m
    all_goals (norm_num [
      sevenAdicSquarefreeBadResidue,
      sevenAdicHasSmallGoodShift,
      sevenAdicGoodForCriterion
    ] at hbad) <;> norm_num [
      sevenAdicHasSmallGoodShift,
      sevenAdicGoodForCriterion
    ] at hnot
  · exact sevenAdic_fallback_complete_266 hlow hhigh hbad hnot
  · exact sevenAdic_fallback_complete_280 hlow hhigh hbad hnot
  · exact sevenAdic_fallback_complete_287 hlow hhigh hbad hnot
  · interval_cases m
    all_goals (norm_num [
      sevenAdicSquarefreeBadResidue,
      sevenAdicHasSmallGoodShift,
      sevenAdicGoodForCriterion
    ] at hbad) <;> norm_num [
      sevenAdicHasSmallGoodShift,
      sevenAdicGoodForCriterion
    ] at hnot
  · exact sevenAdic_fallback_complete_329 hlow hhigh hbad hnot

end Submission.Escalator
