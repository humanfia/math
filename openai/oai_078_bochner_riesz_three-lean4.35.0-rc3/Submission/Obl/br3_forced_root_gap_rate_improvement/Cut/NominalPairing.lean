-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalPairing.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalPairing.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalSystem

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

theorem localVelocity_nominalLocalVelocity {sv : ℝ} (hsv : 0 < sv) (V W : E2) :
    localVelocity sv V (nominalLocalVelocity sv V W) = W := by
  simp only [localVelocity, nominalLocalVelocity, smul_smul, mul_inv_cancel₀ hsv.ne', one_smul]
  abel

theorem localPosition_nominalLocalPosition {sv sc : ℝ} (hsv : 0 < sv) (hsc : 0 < sc)
    (Cr : ℝ) (V X : E2) (c : ℝ) (Y : E2) :
    localPosition sv sc Cr V X (nominalLocalTime sc Cr c)
      (nominalLocalPosition sv sc Cr V X c Y) = Y := by
  unfold localPosition
  rw [localTime_nominalLocalTime hsc]
  simp only [nominalLocalPosition, smul_smul, mul_inv_cancel₀ (mul_pos hsc hsv).ne', one_smul]
  abel

namespace PacketSystem

/-- The exact nominal system tests the normalized local input by the SAME
physical integral. This identity uses no dyadic clock equality, no
integrability assumption and no approximation hypothesis. -/
theorem nominalLocalize_pairing (S : PacketSystem) (r bstar Cr : ℝ) (V X : E2)
    {m : ℕ} (ι : Fin m → Fin S.m) (R : NominalRootData) (scol : Fin m → ℕ)
    (he : 0 < S.ε) (hlam : 0 < S.lam) (O : Fin m) (f : E2 → ℂ) :
    (nominalLocalize S r bstar Cr V X ι R scol).pairing O
      (normalizedLocalInput (S.ε ^ bstar) V (fun v => S.lam * S.Φ Cr X v) f) =
        S.pairing (ι O) f := by
  have hsv : 0 < S.ε ^ bstar := Real.rpow_pos_of_pos he _
  have hsc : 0 < S.ε ^ r := Real.rpow_pos_of_pos he _
  have hρ : 0 < S.ρt := by dsimp [ρt]; positivity
  have hp := packetTest_rescale S.Φ S.lam hsv hsc hρ Cr V X
    (nominalLocalTime (S.ε ^ r) Cr (S.c (ι O)))
    (nominalLocalVelocity (S.ε ^ bstar) V (S.W (ι O)))
    (nominalLocalPosition (S.ε ^ bstar) (S.ε ^ r) Cr V X (S.c (ι O)) (S.Y (ι O)))
    (S.ψ (ι O)) f
  rw [localTime_nominalLocalTime hsc, localVelocity_nominalLocalVelocity hsv,
    localPosition_nominalLocalPosition hsv hsc] at hp
  simp only [pairing, packetTest] at hp ⊢
  rw [nominalLocalize_rhot S r bstar Cr V X ι R scol he hlam]
  exact hp

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
