-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/EarlierBounds.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.EarlierMixture
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.MixtureBounds

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)

/-- Turn actual earlier cell queries into an earlier score test in the
single fixed class. Zero geometric weights require no query. -/
theorem exists_earlier_test_of_cell_bounds
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {γ K : ℝ}
    {Bₑ : ClassBounds} (hearlier : (F.earlierSystem color).InClass Bₑ)
    (hroot : S.RootBoundedS γ K)
    (μ L : GeometricIndex S r bstar → ℝ) (P : Aperture → Prop)
    (hμ : ∀ j, 0 ≤ μ j) (hμsum : (∑ j, μ j) = 1)
    (hcell : ∀ j, μ j ≠ 0 →
      ∃ (N : ℕ) (p : Fin (F.roots j).n → Fin N → ℝ) (D : Fin N → Aperture),
        (F.earlierCellSystem color j).EndpointLaw p D ∧
          (∀ O a, 0 < p O a → P (D a)) ∧
          L j ≤ (F.earlierCellSystem color j).scoreNat γ p D) :
    ∃ U : ScoreTest, U.Valid Bₑ γ ∧
      Submission.Obl.br3_forced_root_gap_rate_improvement.PacketSystem.SameInput S U.system ∧
      U.system.t = r ∧ U.rootBound = K ∧
      (∀ O a, 0 < U.law O a → P (U.aperture a)) ∧
      (∑ j, Real.negMulLog (μ j)) + (∑ j, μ j * L j) ≤ U.score γ := by
  classical
  have hchoose (j : GeometricIndex S r bstar) :
      ∃ (N : ℕ) (p : Fin (F.roots j).n → Fin N → ℝ) (D : Fin N → Aperture),
        (∀ O a, 0 ≤ p O a) ∧
        (μ j ≠ 0 → (F.earlierCellSystem color j).EndpointLaw p D ∧
          (∀ O a, 0 < p O a → P (D a)) ∧
          L j ≤ (F.earlierCellSystem color j).scoreNat γ p D) := by
    by_cases hj : μ j = 0
    · exact ⟨0, fun _ a => Fin.elim0 a, fun a => Fin.elim0 a,
        fun _ a => Fin.elim0 a, fun hn => (hn hj).elim⟩
    · obtain ⟨N, p, D, hp, hP, hscore⟩ := hcell j hj
      exact ⟨N, p, D, hp.1, fun _ => ⟨hp, hP, hscore⟩⟩
  choose k p ap hnonneg hpack using hchoose
  obtain ⟨T, hT, hsame, ht, heps, hHP, N, q, D, hlaw, hprov, hscore⟩ :=
    F.exists_earlier_geometric_mixture color γ hearlier k μ p ap hμ hμsum hnonneg
      (fun j hj => (hpack j hj).1)
  let U : ScoreTest := ⟨T, K, N, q, D⟩
  refine ⟨U, ⟨hT, ?_, hlaw⟩, hsame, ht, rfl, ?_, ?_⟩
  · exact (Submission.Obl.br3_forced_root_gap_rate_improvement.PacketSystem.rootBoundedS_of_sameInput
      hsame).mpr hroot
  · intro O a ha
    obtain ⟨j, o, b, hj, hab, hD⟩ := hprov O a ha
    change P (D a)
    rw [hD]
    exact (hpack j hj).2.1 o b hab
  · change _ ≤ T.scoreNat γ q D
    rw [hscore]
    apply add_le_add (le_refl _)
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : μ j = 0
    · simp [hj]
    · exact mul_le_mul_of_nonneg_left (hpack j hj).2.2 (hμ j)

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
