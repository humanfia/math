-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/CanonicalScore.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474,
commit 270e36b1bcdeda3392531c0a2273622a918162ae, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/CanonicalScore.lean.
Earlier source attributions are preserved. Shared coordinate lemmas are
imported through aliases, and all packet systems are the accepted o110 type.
-/

/-
Adapted from this LOT tree, o084, session x0308, branch x0308 at 449941407bfa856d87b27f81b0263c1cc300be81.
Source: Submission/Obl/br3_gevrey_unit_population_moment/Packet/CanonicalScore.lean
Earlier source attributions are retained. The common PacketSystem framework
is the existing owned one, and only namespace/module paths are changed.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Systems
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.PhaseEnvelope

/-! Exact score conversion for canonical coefficient tests. The probability
law may be biased and its aperture assignment may be stochastic. Geometry
enters only when certifying that the resulting physical endpoint law is
compatible. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators

namespace PacketSystem

theorem mass_pos_of_canonical (S : PacketSystem) {C : ℝ} {co : Fin S.m → ℂ}
    (hco : ∀ i, co i = (C : ℂ) * (PacketSystem.pairing S) i (PacketSystem.input S))
    {i : Fin S.m} (hi : co i ≠ 0) : 0 < (PacketSystem.mass S) i := by
  have hp : (PacketSystem.pairing S) i (PacketSystem.input S) ≠ 0 := by
    intro hz
    exact hi (by rw [hco i, hz, mul_zero])
  exact sq_pos_of_pos (norm_pos_iff.mpr hp)

theorem log_mass_of_canonical (S : PacketSystem) {C : ℝ} (hC : 0 < C)
    {co : Fin S.m → ℂ} (hco : ∀ i, co i = (C : ℂ) * (PacketSystem.pairing S) i (PacketSystem.input S))
    {i : Fin S.m} (hi : co i ≠ 0) :
    Real.log ((PacketSystem.mass S) i) = Real.log (‖co i‖ ^ 2) - 2 * Real.log C := by
  have hm : ‖co i‖ ^ 2 = C ^ 2 * (PacketSystem.mass S) i := by
    rw [hco i, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC, mul_pow]
    rfl
  have hl : Real.log (‖co i‖ ^ 2) = 2 * Real.log C + Real.log ((PacketSystem.mass S) i) := by
    rw [hm, Real.log_mul (pow_ne_zero _ hC.ne') (PacketSystem.mass_pos_of_canonical S hco hi).ne',
      Real.log_pow]
    norm_num
  linarith

/-- Canonical coefficients rescale masses by exactly `C²`; isotropic
translation of both aperture depths adds exactly `b₀*ell` to the score. -/
theorem canonical_endpoint_score (S : PacketSystem) {C : ℝ} (hC : 0 < C)
    (co : Fin S.m → ℂ) (hco : ∀ i, co i = (C : ℂ) * (PacketSystem.pairing S) i (PacketSystem.input S))
    {k : ℕ} (q : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture)
    (γ b₀ : ℝ) (b a : Fin k → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hqsum : (∑ i, ∑ j, q i j) = 1)
    (hsupp : ∀ i j, 0 < q i j → co i ≠ 0)
    (hb : ∀ j, (D j).b = b₀ + b j) (ha : ∀ j, (D j).a = b₀ + a j) :
    (PacketSystem.scoreNat S) γ q D = rootScoreNat q co γ (PacketSystem.ℓ S) b a + b₀ * (PacketSystem.ℓ S) - 3 * Real.log C := by
  have hm : (∑ i, ∑ j, q i j * Real.log ((PacketSystem.mass S) i)) =
      (∑ i, ∑ j, q i j * Real.log (‖co i‖ ^ 2)) - 2 * Real.log C := by
    calc
      _ = ∑ i, ∑ j, (q i j * Real.log (‖co i‖ ^ 2) - q i j * (2 * Real.log C)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases hz : q i j = 0
        · simp [hz]
        · rw [PacketSystem.log_mass_of_canonical S hC hco (hsupp i j (lt_of_le_of_ne (hq i j) (Ne.symm hz)))]
          ring
      _ = _ := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [hqsum]
        ring
  have hw : (∑ i, ∑ j, q i j * apWeight γ (D j).b (D j).a) =
      (∑ i, ∑ j, q i j * apWeight γ (b j) (a j)) + 2 * b₀ := by
    calc
      _ = ∑ i, ∑ j, (q i j * apWeight γ (b j) (a j) + q i j * (2 * b₀)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hb, ha]
        simp only [apWeight]
        ring
      _ = _ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [hqsum]
        ring
  simp only [scoreNat, rootScoreNat]
  rw [hm, hw]
  ring

/-- Canonical coefficient nonvanishing supplies the mass part of endpoint-law
admissibility for EVERY supported stochastic aperture assignment. -/
theorem endpointLaw_of_canonical (S : PacketSystem) {C : ℝ} {co : Fin S.m → ℂ}
    (hco : ∀ i, co i = (C : ℂ) * (PacketSystem.pairing S) i (PacketSystem.input S))
    {k : ℕ} {q : Fin S.m → Fin k → ℝ} {D : Fin k → Aperture}
    (hq : ∀ i j, 0 ≤ q i j) (hqsum : (∑ i, ∑ j, q i j) = 1)
    (hsupp : ∀ i j, 0 < q i j → co i ≠ 0 ∧ (PacketSystem.Admissible S) (D j) ∧ (PacketSystem.Compat S) i (D j)) :
    (PacketSystem.EndpointLaw S) q D := by
  refine ⟨hq, hqsum, ?_⟩
  intro i j hij
  obtain ⟨hi, hadm, hcompat⟩ := hsupp i j hij
  exact ⟨hadm, hcompat, PacketSystem.mass_pos_of_canonical S hco hi⟩

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
