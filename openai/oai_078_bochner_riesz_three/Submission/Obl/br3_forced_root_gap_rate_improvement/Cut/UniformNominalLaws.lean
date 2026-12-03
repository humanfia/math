-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/UniformNominalLaws.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 4aa12881fed00aaddda58f2018e8681590c62b22, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/UniformNominalLaws.lean.
The packet model is imported from accepted o110 via aliases.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.UniformNominalCut
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalBounds
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalPrecision

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open MeasureTheory
open scoped BigOperators

/-- Fixed original bounds and a fixed remaining-duration floor determine
ALL decomposition, energy and enlarged-class constants before systems,
localizers and laws. The returned single root family keeps its canonical
tests and EVERY later subset tail, and transfers EVERY above-floor law. -/
theorem uniform_nominal_central_systems (B : ClassBounds) (hB : B.Valid)
    (τ : ℝ) (hτ : 0 < τ) (hτH : τ ≤ B.Hhi)
    (floorPower ξ P : ℝ) (hξ : 0 < ξ) (hP : 0 < P) (hpower : floorPower / 2 + ξ + 1 ≤ τ * P) :
    ∃ (A₀ D C Q E Kenergy ε₀ : ℝ) (J : ℕ) (H : ℕ → ℝ),
      1 ≤ A₀ ∧ 1 ≤ D ∧ 0 < C ∧ 0 ≤ Q ∧ 0 ≤ E ∧ 0 ≤ Kenergy ∧ 0 < J ∧
      (∀ k, 0 ≤ H k) ∧ 0 < ε₀ ∧
      (∀ S : PacketSystem, S.InClass B → ∀ (bstar : ℝ) (V : E2),
        (eLpNorm ((PacketSystem.cutInput S) B bstar V) 2 volume).toReal ^ 2 ≤ Kenergy * ∑ i, ‖S.co i‖ ^ 2) ∧
      let B' := (ClassBounds.nominalCutBounds B) A₀ D τ J
      B'.Valid ∧ ∀ S : PacketSystem, S.InClass B → S.ε < min ε₀ 1 →
      ∀ (r bstar Cr : ℝ) (V X : E2), 0 ≤ r → 0 ≤ bstar →
      Cr ∈ Set.Icc (S.ε ^ r / 2) (1 - S.ε ^ r / 2) →
      2 * bstar ≤ S.HP - S.t →
      τ ≤ S.t - r →
      (∀ O, nominalLocalTime (S.ε ^ r) Cr (S.c O) ∈ Set.Icc (0 : ℝ) 1) →
      (∀ O, ‖nominalLocalVelocity (S.ε ^ bstar) V (S.W O)‖ ≤ systemCutRadius B) →
      (∀ O, ‖nominalLocalPosition (S.ε ^ bstar) (S.ε ^ r) Cr V X
        (S.c O) (S.Y O)‖ ≤ systemCutRadius B) →
      let N := (eLpNorm ((PacketSystem.cutInput S) B bstar V) 2 volume).toReal
      let s := (S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ (-(1 : ℝ) / 2)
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
        (∀ O, S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O →
          ‖S.pairing O S.input‖ ≤ 2 * ‖T.pairing O T.input‖) ∧
        ∀ (γ : ℝ) (k : ℕ) (π : Fin S.m → Fin k → ℝ) (Dap : Fin k → Aperture),
          S.EndpointLaw π Dap →
          (∀ O j, 0 < π O j → bstar ≤ (Dap j).b) →
          (∀ O j, 0 < π O j → S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O) →
          ∃ (L : ℕ) (p : Fin S.m → Fin L → ℝ) (Eap : Fin L → Aperture),
            (∀ O, (∑ l, p O l) = ∑ j, π O j) ∧ T.EndpointLaw p Eap ∧
            S.scoreNat γ π Dap ≤ T.scoreNat γ p Eap + bstar * S.ℓ +
              3 * Real.log 2 + (1 / 2 : ℝ) * Real.log 16 := by
  classical
  obtain ⟨A₀, hA₀, henv⟩ := hB.2.2.2.2.2.2
  obtain ⟨D, C, Q, E, J, H, _, hD, hC, hQ, hE, hJ, hH, hcut⟩ :=
    uniform_system_central_cut B hB P hP
  obtain ⟨Kenergy, hKenergy, hinputenergy⟩ := uniform_system_cut_input_energy B hB
  have hinputTotal (S : PacketSystem) (hS : S.InClass B) (bstar : ℝ) (V : E2) :
      (eLpNorm ((PacketSystem.cutInput S) B bstar V) 2 volume).toReal ^ 2 ≤ Kenergy * ∑ i, ‖S.co i‖ ^ 2 := by
    apply (hinputenergy S hS bstar V).trans
    apply mul_le_mul_of_nonneg_left _ hKenergy
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => sq_nonneg ‖S.co i‖)
  obtain ⟨ε₀, hε₀, hprecision⟩ := nominal_precision_threshold C Kenergy τ ξ hKenergy hτ hξ
  let B' := (ClassBounds.nominalCutBounds B) A₀ D τ J
  have hB' : B'.Valid := ClassBounds.valid_nominalCutBounds hB hA₀ hτ hτH D J
  refine ⟨A₀, D, C, Q, E, Kenergy, ε₀, J, H, hA₀, hD, hC, hQ, hE, hKenergy, hJ, hH,
    hε₀, hinputTotal, hB', ?_⟩
  intro S hS heps r bstar Cr V X hr hb hCr hbHP htlo hc hW hY
  let N := (eLpNorm ((PacketSystem.cutInput S) B bstar V) 2 volume).toReal
  let s := (S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ (-(1 : ℝ) / 2)
  obtain ⟨hsmall, hhalf, hfreq⟩ := hprecision S.ε hS.1 (heps.trans_le (min_le_left _ _))
  have hΛ := PacketSystem.nominal_frequency_lower hS (r := r) (bstar := bstar) (h := τ)
    (by linarith only [htlo, hbHP])
  have hlam := hfreq.trans hΛ
  have hcutS := hcut S hS r bstar Cr V X hr hb hCr hlam
  have hNenergy : N ^ 2 ≤ Kenergy * ∑ i, ‖S.co i‖ ^ 2 := hinputTotal S hS bstar V
  have h100 : (100 : ℝ) ≤ B'.R := (le_max_right D 100).trans (le_max_right _ _)
  have hRcut : systemCutRadius B ≤ B'.R := max_le (le_max_left _ _) (by linarith only [h100])
  have hψ (O : Fin S.m) : PacketWindow (systemCutRadius B) B.M (S.ψ O) := by
    have hh := hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O
    exact ⟨hh.2.2.2.1, fun v hv => (hh.2.2.2.2.1 v hv).trans (le_max_left _ _), hh.2.2.2.2.2⟩
  exact exists_nominal_central_system_laws hB hB' hS hA₀ henv (fun _ => le_rfl) le_rfl le_rfl
    (by dsimp [B', ClassBounds.nominalCutBounds]; omega) (le_max_left _ _)
    (fun _ => le_max_left _ _) r bstar Cr V X hr hb hCr hbHP (by linarith only [hlam])
    (by change τ ≤ _; linarith only [htlo, hbHP])
    (by change _ ≤ B.Hhi; linarith only [hS.2.2.2.2.1, hr, hb]) htlo
    s rfl hcutS (by dsimp [B', ClassBounds.nominalCutBounds]; omega)
    ((le_max_left D 100).trans (le_max_right _ _)) (by linarith only [h100])
    (fun _ => le_max_right _ _) hRcut hc hW hY hψ floorPower ξ τ Kenergy
    (∑ i, ‖S.co i‖ ^ 2) hC.le hKenergy ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun i _ => sq_nonneg ‖S.co i‖) hNenergy hΛ hP.le hpower hsmall hhalf

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
