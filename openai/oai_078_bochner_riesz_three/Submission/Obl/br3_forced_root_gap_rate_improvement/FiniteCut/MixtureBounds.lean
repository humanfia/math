-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/MixtureBounds.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.MergedMixture

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators

/-- Merge actual class laws on their original physical rows. Empty or
zero-weight classes need no test and introduce no copied observations. -/
theorem PacketSystem.exists_merged_mixture_of_bounds (S : PacketSystem)
    {I : Type*} [Fintype I] [Nonempty I] (γ : ℝ) (μ L : I → ℝ)
    (P : Aperture → Prop)
    (hμ : ∀ j, 0 ≤ μ j) (hμsum : (∑ j, μ j) = 1) (hℓ : 0 ≤ S.ℓ)
    (hcell : ∀ j, μ j ≠ 0 →
      ∃ (N : ℕ) (p : Fin S.m → Fin N → ℝ) (D : Fin N → Aperture),
        S.EndpointLaw p D ∧ (∀ O a, 0 < p O a → P (D a)) ∧
          L j ≤ S.scoreNat γ p D) :
    ∃ (N : ℕ) (q : Fin S.m → Fin N → ℝ) (D : Fin N → Aperture),
      S.EndpointLaw q D ∧ (∀ O a, 0 < q O a → P (D a)) ∧
      (∑ j, Real.negMulLog (μ j)) + (∑ j, μ j * L j) ≤
        S.scoreNat γ q D + (3 / 2 : ℝ) * Real.log (Fintype.card I) := by
  classical
  have hchoose (j : I) :
      ∃ (N : ℕ) (p : Fin S.m → Fin N → ℝ) (D : Fin N → Aperture),
        (∀ O a, 0 ≤ p O a) ∧
        (μ j ≠ 0 → S.EndpointLaw p D ∧ (∀ O a, 0 < p O a → P (D a)) ∧
          L j ≤ S.scoreNat γ p D) := by
    by_cases hj : μ j = 0
    · exact ⟨0, fun _ a => Fin.elim0 a, fun a => Fin.elim0 a,
        fun _ a => Fin.elim0 a, fun hn => (hn hj).elim⟩
    · obtain ⟨N, p, D, hp, hP, hscore⟩ := hcell j hj
      exact ⟨N, p, D, hp.1, fun _ => ⟨hp, hP, hscore⟩⟩
  choose k p ap hnonneg hpack using hchoose
  obtain ⟨N, q, D, hlaw, hrow, hprov, hscore⟩ :=
    PacketSystem.exists_merged_class_mixture S k μ p ap γ hμ hμsum hnonneg
      (fun j hj => (hpack j hj).1) hℓ
  refine ⟨N, q, D, hlaw, ?_, ?_⟩
  · intro O a ha
    obtain ⟨j, b, hj, hab, hD⟩ := hprov O a ha
    rw [hD]
    exact (hpack j hj).2.1 O b hab
  · have hm : (∑ j, μ j * L j) ≤ ∑ j, μ j * S.scoreNat γ (p j) (ap j) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : μ j = 0
      · simp [hj]
      · exact mul_le_mul_of_nonneg_left (hpack j hj).2.2 (hμ j)
    linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
