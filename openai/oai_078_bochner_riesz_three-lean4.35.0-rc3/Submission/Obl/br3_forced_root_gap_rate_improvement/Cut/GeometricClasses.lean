-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/GeometricClasses.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricFamily
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.CentralClasses
import Submission.Lib.BR3Transport

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)

/-- Apply the constructed coefficient/cap partition simultaneously in
the actual normalized cut systems. Every bound on the finite alphabet
is a fixed-class quantity, shared by all geometric localizers. -/
theorem coefficient_classes (hB' : B'.Valid) (hS : S.InClass B)
    {γ ξ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hξ : 0 < ξ)
    (hC : 0 < C) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (hlogC : Real.log C ≤ ξ * S.ℓ)
    (henergy : 0 < ∑ i, ‖S.co i‖ ^ 2)
    (hfloor : ∀ O, S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O)
    (j : GeometricIndex S r bstar) :
    Nonempty (FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ
      (⌈(E * B'.Hhi + ξ) / ξ⌉₊ + 1)
      (⌈((Q * B'.Hhi + ξ) + 2 * (B'.Hhi / 2)) / ξ⌉₊ + 1)) := by
  have hT : (F.localSystem j).InClass B' := F.valid j
  have hell : 0 < S.ℓ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  have hHP : 0 ≤ (F.localSystem j).HP :=
    (hB'.2.1.le.trans hB'.2.2.1).trans hT.2.2.2.1
  have hΛ : 0 < cutFrequency S r bstar := by
    change 0 < (F.localSystem j).lam
    linarith [hT.2.2.1]
  have hlogΛ : Real.log (cutFrequency S r bstar) ≤ B'.Hhi * S.ℓ := by
    have hh := mul_le_mul_of_nonneg_right hT.2.2.2.2.1 hell.le
    change (Real.log (cutFrequency S r bstar) / S.ℓ) * S.ℓ ≤ B'.Hhi * S.ℓ at hh
    simpa only [div_mul_cancel₀ _ hell.ne'] using hh
  exact FiniteCut.exists_central_coefficient_classes (F.localSystem j).V (F.localSystem j).X
    (F.localSystem j).co hell (by linarith) (by linarith [hT.2.2.2.2.1]) hξ hγ hγ1
    hC hQ hE hΛ (F.inputNorm_sq_pos_of_physical_floor hC hS.1 henergy hfloor j)
    (F.count j) (F.energy j) (F.floor j) hlogC hlogΛ

end GeometricCutFamily

/-- A single precision threshold constructs the whole physical family
and all of its bounded coefficient/cap class menus. Every original
physical row has the fixed floor, as supplied by restrictPhysicalFloor. -/
theorem uniform_geometric_class_families (B : ClassBounds) (hB : B.Valid)
    (τ : ℝ) (hτ : 0 < τ) (hτH : τ ≤ B.Hhi)
    (floorPower ξ P : ℝ) (hξ : 0 < ξ) (hP : 0 < P)
    (hpower : floorPower / 2 + ξ + 1 ≤ τ * P) :
    ∃ (B' : ClassBounds) (C Q E Kenergy ε₀ : ℝ) (H : ℕ → ℝ),
      B'.Valid ∧ 0 < C ∧ 0 ≤ Q ∧ 0 ≤ E ∧ 0 ≤ Kenergy ∧
      (∀ k, 0 ≤ H k) ∧ 0 < ε₀ ∧
      ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      0 < (∑ i, ‖S.co i‖ ^ 2) →
      (∀ O, S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O) →
      ∀ r bstar : ℝ, 0 ≤ r → 0 ≤ bstar →
      2 * bstar ≤ S.HP - S.t → τ ≤ S.t - r →
      ∃ F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H,
        ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 → ∀ j : GeometricIndex S r bstar,
          Nonempty (FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
            (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ
            (⌈(E * B'.Hhi + ξ) / ξ⌉₊ + 1)
            (⌈((Q * B'.Hhi + ξ) + 2 * (B'.Hhi / 2)) / ξ⌉₊ + 1)) := by
  obtain ⟨B', C, Q, E, Kenergy, ε₁, H, hB', hC, hQ, hE, hK, hH, hε₁, hfamily⟩ :=
    uniform_geometric_cut_families B hB τ hτ hτH floorPower ξ P hξ hP hpower
  obtain ⟨ε₂, hε₂, hsmall⟩ :=
    Submission.Lib.BR3Transport.exists_precision_threshold (C := Real.log C) hξ
  refine ⟨B', C, Q, E, Kenergy, min ε₁ (min ε₂ 1), H, hB', hC, hQ, hE, hK, hH,
    lt_min hε₁ (lt_min hε₂ (by norm_num)), ?_⟩
  intro S hS heps henergy hfloor r bstar hr hb hbHP ht
  obtain ⟨F⟩ := hfamily S hS (heps.trans_le (min_le_left _ _)) r bstar hr hb hbHP ht
  have hlog := hsmall S.ε hS.1 (heps.trans_le (min_le_right _ _))
  have hell : 0 < S.ℓ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  have hlogC : Real.log C ≤ ξ * S.ℓ := ((div_lt_iff₀ hell).mp hlog).le
  exact ⟨F, fun γ hγ hγ1 j => F.coefficient_classes hB' hS hγ hγ1 hξ hC hQ hE hlogC
    henergy hfloor j⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
