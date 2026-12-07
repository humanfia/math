-- Adapted from this LOT tree, obligation o150, session x0544, commit 43511db72865da7b7219e15c7661ebfd7c7abfcf
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/PreparedCount.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricClasses
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.PreparedClasses
import Submission.Lib.BR3PacketAssembly.TagPrecision

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)

/-- A single polynomial population bound applies to all localizers.
It is expressed in the original precision, before numerical preparation. -/
theorem root_count_polynomial (hS : S.InClass B) (hC : 0 < C) (hQ : 0 ≤ Q)
    (j : GeometricIndex S r bstar) :
    ((F.roots j).n : ℝ) ≤ max C 1 * S.ε ^ (-(Q * B'.Hhi)) := by
  have hT := F.valid j
  have hell : 0 < S.ℓ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  have hΛ : 0 < cutFrequency S r bstar := by
    change 0 < (F.localSystem j).lam
    linarith [hT.2.2.1]
  have hlogΛ : Real.log (cutFrequency S r bstar) ≤ B'.Hhi * S.ℓ := by
    have hh := mul_le_mul_of_nonneg_right hT.2.2.2.2.1 hell.le
    change (Real.log (cutFrequency S r bstar) / S.ℓ) * S.ℓ ≤ B'.Hhi * S.ℓ at hh
    simpa only [div_mul_cancel₀ _ hell.ne'] using hh
  have hlogε : Real.log S.ε = -S.ℓ := by simp [PacketSystem.ℓ, one_div]
  have hpow : cutFrequency S r bstar ^ Q ≤ S.ε ^ (-(Q * B'.Hhi)) := by
    rw [Real.rpow_def_of_pos hΛ, Real.rpow_def_of_pos hS.1, hlogε]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hlogΛ hQ]
  exact (F.count j).trans (mul_le_mul (le_max_left _ _) hpow
    (Real.rpow_nonneg hΛ.le _) (by positivity))

/-- Common numerical range for every prepared coefficient class. -/
noncomputable def preparedPopulationBound
    (_F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H) : ℕ :=
  ⌊max C 1 * S.ε ^ (-(Q * B'.Hhi))⌋₊

theorem le_preparedPopulationBound (hS : S.InClass B) (hC : 0 < C) (hQ : 0 ≤ Q)
    (j : GeometricIndex S r bstar) : (F.localSystem j).n ≤ F.preparedPopulationBound :=
  Nat.le_floor (F.root_count_polynomial hS hC hQ j)

end GeometricCutFamily

/-- Both numerical tags have negligible cost uniformly across the
entire geometric family. No population or chosen grid enters the threshold. -/
theorem uniform_prepared_tag_precision (B' : ClassBounds) (hB' : B'.Valid)
    (C Q : ℝ) (hC : 0 < C) (hQ : 0 ≤ Q) (nm ng : ℕ)
    (hnm : 0 < nm) (hng : 0 < ng) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ e : ℝ, 0 < e → e < min ε₀ 1 →
      Real.log (Fintype.card (FiniteCut.PreparedTag nm ng
        ⌊max C 1 * e ^ (-(Q * B'.Hhi))⌋₊) : ℝ) ≤ η * Real.log (1 / e) := by
  have hHhi : 0 ≤ B'.Hhi := (hB'.2.1.le.trans hB'.2.2.1).trans hB'.2.2.2.1
  obtain ⟨εN, hεN, hnum⟩ := Submission.Lib.BR3PacketAssembly.exists_numerical_tag_precision
    (by norm_num : 1 < 2) 2 (le_max_right C 1) (mul_nonneg hQ hHhi)
      (show 0 < η / 2 by positivity)
  obtain ⟨εC, hεC, hcost⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := Real.log ((nm : ℝ) * ng)) (show 0 < η / 2 by positivity)
  refine ⟨min εN εC, lt_min hεN hεC, ?_⟩
  intro e he heps
  have heN : e < min εN 1 := lt_min
    ((heps.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
    (heps.trans_le (min_le_right _ _))
  have heC : e < min εC 1 := lt_min
    ((heps.trans_le (min_le_left _ _)).trans_le (min_le_right _ _))
    (heps.trans_le (min_le_right _ _))
  have hn := hnum e he heN ⌊max C 1 * e ^ (-(Q * B'.Hhi))⌋₊
    (Nat.floor_le (by positivity))
  have hell : 0 < Real.log (1 / e) :=
    Real.log_pos ((one_lt_div he).mpr (heps.trans_le (min_le_right _ _)))
  have hc := (div_lt_iff₀ hell).mp (hcost e he heC)
  have hnmng : 0 < (nm : ℝ) * ng := by positivity
  have hnumpos : 0 < (((Nat.log 2 ⌊max C 1 * e ^ (-(Q * B'.Hhi))⌋₊ + 1) ^ 2 : ℕ) : ℝ) := by
    positivity
  simp only [FiniteCut.PreparedTag, Fintype.card_prod, Fintype.card_fin]
  change Real.log (((nm * ng) *
    ((Nat.log 2 ⌊max C 1 * e ^ (-(Q * B'.Hhi))⌋₊ + 1) *
      (Nat.log 2 ⌊max C 1 * e ^ (-(Q * B'.Hhi))⌋₊ + 1)) : ℕ) : ℝ) ≤ _
  rw [← pow_two, Nat.cast_mul, Nat.cast_mul,
    Real.log_mul hnmng.ne' hnumpos.ne']
  linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
