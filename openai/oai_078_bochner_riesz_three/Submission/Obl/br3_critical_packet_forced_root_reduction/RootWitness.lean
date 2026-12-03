/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/RootWitness.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/RootWitness.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.RootGap

/-!
Actual finite coefficient-root witnesses below the least certificate.
If the norm option and all wide observations lie below a level, a better
test has a thin aperture with positive mass. Unused labels are filled
with natural depths before extracting this occupied witness.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

namespace CoefficientRootTest

/-- Unoccupied aperture labels may be assigned natural depths without
changing the table or its coefficient-root score. -/
noncomputable abbrev fillUnused {S : PacketSystem} (T : CoefficientRootTest S) :
    CoefficientRootTest S := by
  classical
  exact { T with
    b := fun j => if ∃ i, 0 < T.law i j then T.b j else S.HP / 2
    a := fun j => if ∃ i, 0 < T.law i j then T.a j else S.HP / 2 }

theorem fillUnused_valid {S : PacketSystem} {T : CoefficientRootTest S}
    (hT : T.Valid) (hHP : 0 ≤ S.HP) : T.fillUnused.Valid := by
  classical
  refine ⟨hT.1, hT.2.1, ?_, ?_⟩
  · intro j
    by_cases hj : ∃ i, 0 < T.law i j
    · simpa only [fillUnused, if_pos hj] using hT.2.2.1 j
    · simp only [fillUnused, if_neg hj]
      exact ⟨by positivity, le_rfl, le_rfl⟩
  · intro i j hij
    have hj : ∃ i, 0 < T.law i j := ⟨i, hij⟩
    simpa only [fillUnused, if_pos hj] using hT.2.2.2 i j hij

theorem fillUnused_score {S : PacketSystem} {T : CoefficientRootTest S}
    (hT : T.Valid) (γ : ℝ) : T.fillUnused.score γ = T.score γ := by
  classical
  have hw : (∑ i, ∑ j, T.law i j * apWeight γ
      (T.fillUnused.b j) (T.fillUnused.a j)) =
      ∑ i, ∑ j, T.law i j * apWeight γ (T.b j) (T.a j) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : 0 < T.law i j
    · have hj : ∃ i, 0 < T.law i j := ⟨i, hij⟩
      simp only [fillUnused, if_pos hj]
    · have hz : T.law i j = 0 := le_antisymm (le_of_not_gt hij) (hT.1 i j)
      simp only [hz, zero_mul]
  change (_ + _ + _ + (S.ℓ / 2) * _) / S.ℓ =
    (_ + _ + _ + (S.ℓ / 2) * _) / S.ℓ
  rw [hw]

end CoefficientRootTest

namespace PacketSystem

/-- If the norm option is below the requested level and all wide tests
are below it, an actual occupied thin aperture occurs in a better test.
The positive table entry rules out an unused-label artifact. -/
theorem exists_occupied_thin_root_test {S : PacketSystem} {γ α K : ℝ}
    (hγ : 0 ≤ γ) (hHP : 0 ≤ S.HP) (hα : 0 ≤ α)
    (hell : 0 < S.ℓ) (hK : K < (PacketSystem.rootLevel S) γ)
    (hnorm : ((3 / 2 : ℝ) * Real.log (∑ i, ‖S.co i‖ ^ 2)) / S.ℓ ≤ K)
    (hwide : (PacketSystem.rootWideLevel S) γ α ≤ K) :
    ∃ T : CoefficientRootTest S, T.Valid ∧ K < T.score γ ∧
      ∃ (i : Fin S.n) (j : Fin T.labels),
        0 < T.law i j ∧ T.b j < S.HP / 2 - α := by
  classical
  obtain hn | ⟨T, hT, hscore⟩ := norm_or_root_test hell hK
  · exact False.elim ((not_lt_of_ge hnorm) hn)
  have hU := CoefficientRootTest.fillUnused_valid hT hHP
  have hs : K < T.fillUnused.score γ := by
    simpa only [CoefficientRootTest.fillUnused_score hT γ] using hscore
  refine ⟨T.fillUnused, hU, hs, ?_⟩
  by_contra hthin
  push_neg at hthin
  have hUw : T.fillUnused.Wide α := by
    intro j
    by_cases hj : ∃ i, 0 < T.law i j
    · obtain ⟨i, hi⟩ := hj
      exact hthin i j hi
    · simp only [CoefficientRootTest.fillUnused, if_neg hj]
      linarith
  have hle := le_csSup (rootWideValues_bddAbove S α hγ hell)
    (show T.fillUnused.score γ ∈ (PacketSystem.rootWideValues S) γ α from
      ⟨T.fillUnused, hU, hUw, rfl⟩)
  exact (not_le_of_gt hs) (hle.trans hwide)

end PacketSystem

end Submission.Obl.br3_critical_packet_forced_root_reduction
