-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/CurrentIsotropic.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentRelative
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Isotropic

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace GeometricCutFamily.CurrentWinnerData

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep) {γ ξ : ℝ} {nm ng : ℕ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  (tag : (GeometricIndex S r bstar × Fin q) → Fin nm × Fin ng) (K : ℝ)

theorem composition_root_geometry (hS : S.InClass B)
    (hsub : ∀ j, W.retained j ⊆ (M j.1).whole (tag j))
    {err : ℝ} (herr : 0 ≤ err) :
    (W.composition M tag K).RootGeometry (S.t - r) bstar err := by
  intro a ha
  let j := (Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a
  have hg := W.retained_root_geometry M tag hsub j
  refine ⟨?_, hg.1, hg.2⟩
  change (F.localSystem j.1).HP ≤ S.HP - (S.t - (S.t - r)) - 2 * bstar + err
  rw [F.localSystem_HP hS j.1]
  linarith

theorem isotropic_value_formula (hS : S.InClass B) :
    entropy (tableMeasure x.probability) (F.jointWinnerTag x W.win) / S.ℓ +
      (∑ j, W.currentProb j * W.isotropicEarlierValue M tag W.retained j) / S.ℓ =
    (W.composition M tag K).Hloc +
      ∑ a, (W.composition M tag K).p a *
        (Real.log ((W.composition M tag K).N a) / S.ℓ +
          (3 / 2 : ℝ) * (Real.log ((W.composition M tag K).m a) / S.ℓ) + (S.HP - r) / 2) := by
  have hell : 0 < S.ℓ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  rw [← W.composition_Hloc M tag K,
    W.composition_normalized_value M tag K (W.isotropicEarlierValue M tag W.retained)]
  apply congrArg (fun z => (W.composition M tag K).Hloc + z)
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg (fun z => (W.composition M tag K).p a * z)
  let j := (Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a
  change (Real.log (W.retained j).card +
    (3 / 2 : ℝ) * Real.log ((M j.1).mass (tag j).1) + ((S.HP - r) / 2) * S.ℓ) / S.ℓ =
      Real.log (W.retained j).card / S.ℓ +
      (3 / 2 : ℝ) * (Real.log ((M j.1).mass (tag j).1) / S.ℓ) + (S.HP - r) / 2
  field_simp [hell.ne']
  <;> ring

/-- Construct all isotropic composition fields: the actual greedy cap
lower bound, natural-separation near-isotropic root estimate, and exact
isotropic earlier test with the current retained-class marginal. -/
theorem composition_isoData (hB' : B'.Valid) (hS : S.InClass B)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hξ : 0 < ξ) (hC : 0 < C) (hq : 0 < q)
    (hbzero : bstar = 0) (hrt : r ≤ S.HP)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {Bₑ : ClassBounds}
    (hearlier : (F.earlierSystem color).InClass Bₑ) (hroot : S.RootBoundedS γ K)
    (hsub : ∀ j, W.retained j ⊆ (M j.1).whole (tag j))
    {err : ℝ} (hmesh : 2 * ξ ≤ err)
    (hnearerr : (1 / 2 : ℝ) * Real.log (18 ^ 4 * (B'.J : ℝ)) / S.ℓ ≤ err)
    (hisoerr : ((3 / 2 : ℝ) * ξ * S.ℓ + 3 * Real.log C +
      (3 / 2 : ℝ) * Real.log q) / S.ℓ ≤ err) :
    (W.composition M tag K).IsoData γ Bₑ (S.t - r) err := by
  classical
  have hell : 0 < S.ℓ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  have hrid : S.t - (S.t - r) = r := by ring
  have hHP (j : GeometricIndex S r bstar) : (F.localSystem j).HP = S.HP - r := by
    rw [F.localSystem_HP hS j, hbzero]
    ring
  have hHPpos (j : GeometricIndex S r bstar) : 0 ≤ (F.localSystem j).HP :=
    (hB'.2.1.le.trans hB'.2.2.1).trans (F.valid j).2.2.2.1
  dsimp only [CompositionData.IsoData, ExtendedLaw.toTest]
  rw [hrid]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    let j := (Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a
    have hn := W.retained_nonempty j ha
    have hnwhole : ((M j.1).whole (tag j)).Nonempty := by
      obtain ⟨i, hi⟩ := hn
      exact ⟨i, hsub j hi⟩
    have hcap := (M j.1).isotropic_lower hS.1 hS.2.1 hell
      (by linarith [hHPpos j.1] : 0 ≤ (F.localSystem j.1).HP / 2)
      hξ hγ hγ1 (tag j) hnwhole
    rw [hHP j.1] at hcap
    change 2 * ((S.HP - r) / 2) - err ≤ (((tag j).2.val : ℝ) * ξ)
    linarith
  · intro a ha α hα Qr hQr hwide
    let j := (Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a
    have hw : Qr.WidthsGe ((F.localSystem j.1).HP / 2 - α) := by
      rw [hHP j.1]
      exact hwide
    let Q' : RootTest (PacketSystem.restrictRoots (F.localSystem j.1) (W.retained j)) :=
      ⟨Qr.k, Qr.q, Qr.U, Qr.z, Qr.w, Qr.b, Qr.a⟩
    have hQ' : Q'.Valid := by
      refine ⟨hQr.1, hQr.2.1, hQr.2.2.1, ?_⟩
      intro i l hil
      have hs := hQr.2.2.2 i l hil
      refine ⟨?_, hs.2⟩
      intro hz
      apply hs.1
      change (winningSystem (F.localSystem j.1) (prep j.1) j.2).co i = 0
      rw [winningSystem_co (F.localSystem j.1) (prep j.1) j.2 i]
      exact hz
    have hscore : Q'.score γ = Qr.score γ := by
      apply congrArg (fun co : Fin (F.localSystem j.1).n → ℂ =>
        rootScoreNat Qr.q co γ (F.localSystem j.1).ℓ Qr.b Qr.a)
      funext i
      exact (winningSystem_co (F.localSystem j.1) (prep j.1) j.2 i).symm
    have hraw := (M j.1).retained_rootTest_near_isotropic hB' (F.valid j.1) hγ
      (tag j) (W.retained j) (hsub j) (W.retained_nonempty j ha) Q' hQ' hα hw
    rw [hscore] at hraw
    conv at hraw => rhs; lhs; lhs; rhs; rw [hHP j.1]
    change Qr.score γ ≤ Real.log (W.retained j).card +
      (3 / 2 : ℝ) * Real.log ((M j.1).mass (tag j).1) +
      ((S.HP - r) / 2) * S.ℓ + 2 * α * S.ℓ +
      (1 / 2 : ℝ) * Real.log (18 ^ 4 * (B'.J : ℝ)) at hraw
    change Qr.score γ / S.ℓ ≤
      Real.log (W.retained j).card / S.ℓ +
        (3 / 2 : ℝ) * (Real.log ((M j.1).mass (tag j).1) / S.ℓ) +
        (S.HP - r) / 2 + 2 * α + err
    apply (div_le_iff₀ hell).mpr
    have herr := (div_le_iff₀ hell).mp hnearerr
    simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hell.ne']
    linarith
  · obtain ⟨U, hU, hsame, ht, hK, hshape, hs⟩ := W.exists_current_isotropic_earlier_test
      hS hC color hearlier hroot hrt hq M tag W.retained hsub
      (fun j hj => W.retained_nonempty j hj)
    refine ⟨U, hU, hsame, ht, hK, hshape, ?_⟩
    exact W.normalized_earlier_comparison hS _ hsame (W.isotropic_value_formula M tag K hS)
      (by linarith only [hs]) hisoerr

end GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
