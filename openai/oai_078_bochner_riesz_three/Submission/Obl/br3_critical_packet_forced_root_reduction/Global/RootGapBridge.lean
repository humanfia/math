/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Global/RootGapBridge.lean.
Earlier source attribution, where present, is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Global.Forced
import Submission.Obl.br3_critical_packet_forced_root_reduction.ForcedCriterion

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

namespace RootTest

/-- The two presentations have the same table and geometric root apertures. -/
abbrev toCoefficient {S : PacketSystem} (Q : RootTest S) : CoefficientRootTest S :=
  ⟨Q.k, Q.q, Q.U, Q.z, Q.w, Q.b, Q.a⟩

theorem toCoefficient_valid {S : PacketSystem} {Q : RootTest S} (hQ : Q.Valid) :
    Q.toCoefficient.Valid := hQ

theorem toCoefficient_score {S : PacketSystem} (Q : RootTest S) (γ : ℝ) :
    Q.toCoefficient.score γ = Q.score γ / S.ℓ := rfl

end RootTest

namespace CoefficientRootTest

abbrev toRootTest {S : PacketSystem} (Q : CoefficientRootTest S) : RootTest S :=
  ⟨Q.labels, Q.law, Q.frame, Q.z, Q.w, Q.b, Q.a⟩

theorem toRootTest_valid {S : PacketSystem} {Q : CoefficientRootTest S} (hQ : Q.Valid) :
    Q.toRootTest.Valid := hQ

end CoefficientRootTest

namespace PacketSystem

/-- The actual wide-root supremum controls all root tests whose occupied
apertures are wide. Unoccupied labels are filled at the natural depth. -/
theorem rootGap_of_wideLevel_gap {S : PacketSystem} {γ α κ : ℝ}
    (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hHP : 0 ≤ S.HP) (hℓ : 0 < S.ℓ)
    (hgap : κ ≤ rootLevel S γ - rootWideLevel S γ α) :
    RootGap S γ α κ := by
  classical
  intro Q hQ hwide
  let T := Q.toCoefficient
  have hT : T.Valid := hQ
  have hfill := CoefficientRootTest.fillUnused_valid hT hHP
  have hfillwide : T.fillUnused.Wide α := by
    intro j
    by_cases hj : ∃ i, 0 < T.law i j
    · obtain ⟨i, hi⟩ := hj
      simpa only [CoefficientRootTest.fillUnused, ite_eq_left (show ∃ i, 0 < T.law i j
        from ⟨i, hi⟩)] using hwide i j hi
    · simp only [CoefficientRootTest.fillUnused, ite_eq_right hj]
      linarith
  have hbound : T.fillUnused.score γ ≤ rootWideLevel S γ α :=
    le_csSup (rootWideValues_bddAbove S α hγ hℓ)
      ⟨T.fillUnused, hfill, hfillwide, rfl⟩
  rw [CoefficientRootTest.fillUnused_score hT γ] at hbound
  change Q.score γ / S.ℓ ≤ rootWideLevel S γ α at hbound
  apply (div_le_iff₀ hℓ).mp
  linarith

/-- The converse uses the actual nonempty family of wide coefficient-root
tests. Thus the occupied-label root gap is the same quantitative condition. -/
theorem wideLevel_gap_of_rootGap {S : PacketSystem} {γ α κ : ℝ}
    (he : 0 < S.ε) (hHP : 0 ≤ S.HP) (hα : 0 ≤ α) (hℓ : 0 < S.ℓ)
    (hco : ∃ i, S.co i ≠ 0) (hgap : RootGap S γ α κ) :
    κ ≤ rootLevel S γ - rootWideLevel S γ α := by
  have hne := rootWideValues_nonempty S γ he hHP hα hco
  have hupper : rootWideLevel S γ α ≤ rootLevel S γ - κ := by
    apply csSup_le hne
    rintro _ ⟨Q, hQ, hwide, rfl⟩
    have hraw := hgap Q.toRootTest (CoefficientRootTest.toRootTest_valid hQ)
      (fun _ j _ => hwide j)
    exact (div_le_iff₀ hℓ).mpr hraw
  linarith

/-- Replacing the observation sites leaves the input's root gap unchanged. -/
theorem rootGap_of_sameInput {S S' : PacketSystem} (hsame : SameInput S S')
    {γ α κ : ℝ} (hgap : RootGap S γ α κ) : RootGap S' γ α κ := by
  obtain ⟨t, m, c, W, Y, ψ, scol, rfl⟩ := hsame
  intro Q hQ hwide
  let Q₀ : RootTest S := ⟨Q.k, Q.q, Q.U, Q.z, Q.w, Q.b, Q.a⟩
  exact hgap Q₀ hQ hwide

end PacketSystem

end Submission.Obl.br3_critical_packet_forced_root_reduction
