-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalScaleRange.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 4aa12881fed00aaddda58f2018e8681590c62b22, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalScaleRange.lean.
The packet model is imported from accepted o110 via aliases.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.LocalScales
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.LowOutput
import Submission.Lib.BR3PacketAssembly.TimeBoxes

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

theorem PacketSystem.nominal_frequency_lower {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {r bstar h : ℝ} (hh : h ≤ S.HP - r - 2 * bstar) :
    S.ε ^ (-h) ≤ S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2) := by
  have he := hS.1
  have hlam : 0 < S.lam := by linarith [hS.2.2.1]
  have hΛ : 0 < S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2) := by positivity
  have hℓ : 0 < S.ℓ :=
    Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos
      hS
  have hdepth : Real.log (S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) / S.ℓ =
      S.HP - r - 2 * bstar := local_frequency_depth he hS.2.1 hlam r bstar
  have hlog := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq
    hS
  change Real.log S.ε = -S.ℓ at hlog
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos he (-h)) hΛ).mp
  rw [Real.log_rpow he, hlog]
  calc
    _ = h * S.ℓ := by ring
    _ ≤ (S.HP - r - 2 * bstar) * S.ℓ := mul_le_mul_of_nonneg_right hh hℓ.le
    _ = _ := by rw [← hdepth, div_mul_cancel₀ _ hℓ.ne']

/-- The cut's target test scale automatically lies between its root scale
and one. Only the literal duration and aperture-depth inequalities enter;
the upper bound imports ACCEPTED natural packet-scale geometry. -/
theorem PacketSystem.nominal_test_scale_range {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {r bstar : ℝ} (hd : 0 ≤ S.t - r)
    (hbHP : 2 * bstar ≤ S.HP - S.t) :
    (S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ (-(1 : ℝ) / 2) ≤ S.ρt / S.ε ^ bstar ∧
      S.ρt / S.ε ^ bstar ≤ 1 := by
  have he := hS.1
  have he1 := hS.2.1
  have hlam : 0 < S.lam := by linarith [hS.2.2.1]
  have hΛ : 0 < S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2) := by positivity
  have hℓ : 0 < S.ℓ :=
    Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos
      hS
  have hdepth : Real.log (S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) / S.ℓ =
      S.HP - r - 2 * bstar := local_frequency_depth he he1 hlam r bstar
  have hplanck : (S.t - r) * Real.log (1 / S.ε) ≤
      Real.log (S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) := by
    calc
      _ ≤ (S.HP - r - 2 * bstar) * S.ℓ :=
        mul_le_mul_of_nonneg_right (by linarith only [hbHP]) hℓ.le
      _ = _ := by rw [← hdepth, div_mul_cancel₀ _ hℓ.ne']
  have hnat := Submission.Lib.BR3PacketAssembly.TimeBoxes.natural_scale_facts hΛ he hplanck
  have htarget := local_target_velocity_scale he hlam r bstar S.t
  have hroot : 0 < (S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hΛ _
  have hfactor : 1 ≤ S.ε ^ (-((S.t - r) / 2)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he1.le (by linarith only [hd])
  constructor
  · calc
      _ = _ * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hfactor hroot.le
      _ = _ := htarget
  · exact htarget ▸ hnat.2.2.2.2

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
