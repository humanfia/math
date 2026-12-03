-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalCutLaw.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 4aa12881fed00aaddda58f2018e8681590c62b22, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalCutLaw.lean.
The packet model is imported from accepted o110 via aliases.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalCutFactory
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalEndpoint
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.RelativeCutError
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalScaleRange

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

/-- One actual central cut and ONE constructed coloring work for EVERY
later endpoint law above the fixed output floor. The localized duration
is exactly t-r, every observation marginal is preserved, and all original
canonical coefficient data remain attached to the returned root family. -/
theorem exists_nominal_central_system_laws {S : PacketSystem} {B B' : ClassBounds}
    (hB : B.Valid) (hB' : B'.Valid) (hS : S.InClass B) {A₀ : ℝ}
    (hA₀ : 1 ≤ A₀) (henv : ∀ k, B.A k ≤ A₀ ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3)
    (hA' : ∀ k, (4 * A₀) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3 ≤ B'.A k)
    (ha₀ : B'.a₀ ≤ B.a₀) (ha₁ : B.a₁ ≤ B'.a₁)
    (hcolors : 4 * (B.J * 104976 + 1) ≤ B'.J) (hR : B.R ≤ B'.R)
    (hMorig : ∀ k, B.M k ≤ B'.M k)
    {Rcut D C Q E P N : ℝ} {J : ℕ} {H M : ℕ → ℝ}
    (r bstar Cr : ℝ) (V X : E2) (hr : 0 ≤ r) (hb : 0 ≤ bstar)
    (hCr : Cr ∈ Set.Icc (S.ε ^ r / 2) (1 - S.ε ^ r / 2))
    (hbHP : 2 * bstar ≤ S.HP - S.t)
    (hlam : 1 < S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2))
    (hHlo : B'.Hlo ≤ S.HP - r - 2 * bstar)
    (hHhi : S.HP - r - 2 * bstar ≤ B'.Hhi) (htlo : B'.tlo ≤ S.t - r)
    (s : ℝ) (hs : s = (S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ (-(1 : ℝ) / 2))
    (hcut : HasCentralPhysicalCut Rcut D C Q E P J H M
      S.lam (S.ε ^ bstar) (S.ε ^ r) Cr s V X S.Φ S.input N)
    (hJ : J ≤ B'.J) (hD : D ≤ B'.R) (h4 : 4 ≤ B'.R)
    (hM : ∀ k, D ^ (k + 1) * (Nat.factorial k : ℝ) ^ 5 ≤ B'.M k)
    (hRcut : Rcut ≤ B'.R)
    (hc : ∀ O, nominalLocalTime (S.ε ^ r) Cr (S.c O) ∈ Set.Icc (0 : ℝ) 1)
    (hW : ∀ O, ‖nominalLocalVelocity (S.ε ^ bstar) V (S.W O)‖ ≤ Rcut)
    (hY : ∀ O, ‖nominalLocalPosition (S.ε ^ bstar) (S.ε ^ r) Cr V X
      (S.c O) (S.Y O)‖ ≤ Rcut)
    (hψ : ∀ O, PacketWindow Rcut M (S.ψ O))
    (floorPower ξ h Kenergy Etotal : ℝ)
    (hC : 0 ≤ C) (hK : 0 ≤ Kenergy) (hN : 0 ≤ N) (hE : 0 ≤ Etotal)
    (henergy : N ^ 2 ≤ Kenergy * Etotal)
    (hΛ : S.ε ^ (-h) ≤ S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2))
    (hP : 0 ≤ P) (hpower : floorPower / 2 + ξ + 1 ≤ h * P)
    (hsmall : C ^ 2 * Kenergy * S.ε ^ 2 ≤ 1) (hhalf : S.ε ^ ξ ≤ 1 / 2) :
    ∃ (R : NominalRootData) (g : Fin S.m → Fin (4 * (B.J * 104976 + 1))),
      let T := (PacketSystem.nominalLocalize S) r bstar Cr V X id R (fun O => (g O).val)
      T.InClass B' ∧
      (R.n : ℝ) ≤ C * (S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ Q ∧
      (∑ i, ‖R.co i‖ ^ 2) ≤ C * N ^ 2 ∧
      (∀ i, (S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ (-E) * N ^ 2 ≤ ‖R.co i‖ ^ 2) ∧
      (∀ i, PacketWindow 100 (fun k => (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10)
        (fun v => star (R.η i v) / (C : ℂ)) ∧
        R.co i = (C : ℂ) * packetTest S.lam S.Φ Cr (S.ε ^ bstar * s)
          (localVelocity (S.ε ^ bstar) V (R.V i))
          (X + (S.ε ^ r * S.ε ^ bstar) • R.X i)
          (fun v => star (R.η i v) / (C : ℂ)) S.input) ∧
      HasNominalRootTails S r bstar Cr V X R s N H ∧
      (∀ O, S.ε ^ floorPower * Etotal ≤ S.mass O →
        ‖S.pairing O S.input‖ ≤ 2 * ‖T.pairing O T.input‖) ∧
      ∀ (γ : ℝ) (k : ℕ) (π : Fin S.m → Fin k → ℝ) (Dap : Fin k → Aperture),
        S.EndpointLaw π Dap →
        (∀ O j, 0 < π O j → bstar ≤ (Dap j).b) →
        (∀ O j, 0 < π O j → S.ε ^ floorPower * Etotal ≤ S.mass O) →
        ∃ (L : ℕ) (p : Fin S.m → Fin L → ℝ) (Eap : Fin L → Aperture),
          (∀ O, (∑ l, p O l) = ∑ j, π O j) ∧ T.EndpointLaw p Eap ∧
          S.scoreNat γ π Dap ≤ T.scoreNat γ p Eap + bstar * S.ℓ +
            3 * Real.log 2 + (1 / 2 : ℝ) * Real.log 16 := by
  have he : 0 < S.ε := hS.1
  have hlamS : 0 < S.lam := by linarith [hS.2.2.1]
  have hCr0 : Cr ∈ Set.Icc (0 : ℝ) 1 := by
    have hsc := Real.rpow_pos_of_pos he r
    exact ⟨by linarith [hCr.1], by linarith [hCr.2]⟩
  have hscale := PacketSystem.nominal_test_scale_range hS (hB'.2.1.le.trans htlo) hbHP
  have hsρ : s ≤ S.ρt / S.ε ^ bstar := by simpa only [hs] using hscale.1
  obtain ⟨R, hroot, hn, hcoenergy, hfloor, hcanon, habs, htail⟩ :=
    exists_nominal_central_roots hS r bstar Cr V X hCr0 s hs hcut hJ hD h4 hM hc hsρ hscale.2 hW hY hψ
  have hroot' : R.AtomsIn B' ((S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ (-(1 : ℝ) / 2)) :=
    hs ▸ hroot
  obtain ⟨g, hclass⟩ := (PacketSystem.exists_nominalLocalize_inClass S) hB hS hA₀ henv hA' ha₀ ha₁
    hcolors hR hMorig r bstar Cr V X hr hb hCr hbHP hlam hHlo hHhi htlo id
    Function.injective_id R hroot' hc (fun O => (hW O).trans hRcut) (fun O => (hY O).trans hRcut)
  let T := (PacketSystem.nominalLocalize S) r bstar Cr V X id R (fun O => (g O).val)
  -- Expose the same-family pointwise comparison before any law is chosen.
  have hamp (O : Fin S.m) (hO : S.ε ^ floorPower * Etotal ≤ S.mass O) :
      ‖S.pairing O S.input‖ ≤ 2 * ‖T.pairing O T.input‖ := by
    have hrel := relative_error_of_power_bound he hS.2.1.le hΛ hP hpower hC hK hN hE henergy
      hO (habs (fun O => (g O).val) O) hsmall
    have hrel' : ‖S.pairing O S.input - T.pairing O T.input‖ ≤ (1 / 2 : ℝ) * ‖S.pairing O S.input‖ :=
      hrel.trans (mul_le_mul_of_nonneg_right hhalf (norm_nonneg _))
    have htri : ‖S.pairing O S.input‖ ≤
        ‖S.pairing O S.input - T.pairing O T.input‖ + ‖T.pairing O T.input‖ := by
      calc
        _ = ‖(S.pairing O S.input - T.pairing O T.input) + T.pairing O T.input‖ := by
          rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith only [htri, hrel']
  refine ⟨R, g, hclass, hn, hcoenergy, hfloor, hcanon, htail, hamp, ?_⟩
  intro γ k π Dap hπ hbase hoccupied
  exact (PacketSystem.endpointLaw_nominalLocalize S) r bstar Cr V X R (fun O => (g O).val)
    he hS.2.1 hlamS (hB'.2.1.le.trans htlo) (fun O => (hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O).1)
    hc π Dap hπ hbase 2 γ (by norm_num) (fun O j hOj => hamp O (hoccupied O j hOj))

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
