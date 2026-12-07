-- Adapted from this LOT tree, obligation o150, session x0544, commit efa73002897fdee513320b451e3705ffa95f814b
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/UniformComposition.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GreedyPreparation
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentGeometry

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

/-- Uniform positive-cut composition on the actual physical output
floor. All classes, meshes and precision thresholds precede the systems,
their finite populations and every full current sample law. -/
theorem uniform_high_floor_relative_composition
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (B : ClassBounds) (hB : B.Valid)
    (τ rmin floorPower err : ℝ) (hτ : 0 < τ) (hτH : τ ≤ B.Hhi)
    (hrmin : 0 < rmin) (herr : 0 < err) :
    ∃ (B' Bₑ : ClassBounds) (ε₀ : ℝ), B'.Valid ∧ Bₑ.Valid ∧ 0 < ε₀ ∧
      ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      0 < (∑ i, ‖S.co i‖ ^ 2) →
      (∀ O, S.ε ^ floorPower * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O) →
      ∀ r bstar : ℝ, rmin ≤ r → 0 ≤ bstar →
      2 * bstar ≤ S.HP - S.t → τ ≤ S.t - r →
      ∀ (k : ℕ) (D : Fin k → Aperture) (Ω : Type) [Fintype Ω]
        [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (x : ExtendedLaw S D Ω) (K : ℝ), S.RootBoundedS γ K →
      (∀ ω, 0 < x.probability ω → bstar ≤ (D (x.label ω)).b) →
      ∃ A : CompositionData (x.toTest K),
        A.IsRel γ B' Bₑ (S.t - r) bstar err ∧
        A.RootGeometry (S.t - r) bstar err ∧
        (∀ j, A.A j ≤ (A.loc j).rootBound) ∧
        (∀ j, (A.loc j).system.HP = S.HP - r - 2 * bstar) ∧
        (∀ j, 0 < A.p j → ∀ b a : ℝ, 0 ≤ b → b ≤ a →
          a ≤ (A.loc j).system.HP / 2 → ∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2),
          ((Submission.Obl.br3_forced_root_gap_rate_improvement.PacketSystem.activeRootCap
            (A.loc j).system U z w b a).card : ℝ) ≤
            (1 / S.ε) ^ (A.g j + err / 10 - apWeight γ b a)) ∧
        (∀ astar R : ℝ,
          (∀ ω, 0 < x.probability ω → (D (x.label ω)).a ≤ astar + R) →
          ∀ j, 0 < A.p j → ∀ O a, 0 < (A.loc j).law O a →
            ((A.loc j).aperture a).a ≤ astar - bstar + R) := by
  classical
  let ξ := err / 20
  have hξ : 0 < ξ := div_pos herr (by norm_num)
  have hξeq : 20 * ξ = err := by dsimp [ξ]; ring
  let P := (|floorPower| + ξ + 2) / τ
  have hP : 0 < P := div_pos (by positivity) hτ
  have hpower : floorPower / 2 + ξ + 1 ≤ τ * P := by
    have hid : τ * P = |floorPower| + ξ + 2 := by dsimp [P]; field_simp
    rw [hid]
    linarith [le_abs_self floorPower, abs_nonneg floorPower]
  obtain ⟨B', C, Q, E, Kenergy, ε₁, H, hB', hC, hQ, hE, hKenergy, hH, hε₁, hfamily⟩ :=
    uniform_geometric_class_families B hB τ hτ hτH floorPower ξ P hξ hP hpower
  let nm := ⌈(E * B'.Hhi + ξ) / ξ⌉₊ + 1
  let ng := ⌈((Q * B'.Hhi + ξ) + 2 * (B'.Hhi / 2)) / ξ⌉₊ + 1
  have hnm : 0 < nm := by dsimp [nm]; omega
  have hng : 0 < ng := by dsimp [ng]; omega
  letI : Nonempty (Fin nm) := ⟨⟨0, hnm⟩⟩
  letI : Nonempty (Fin ng) := ⟨⟨0, hng⟩⟩
  let q := Fintype.card (Fin nm × Fin ng)
  have hq : 0 < q := Fintype.card_pos
  let loss : Fin 5 → ℝ := ![
    (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4),
    GeometricCutFamily.CurrentWinnerData.scoreCost q,
    3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 + (3 / 2 : ℝ) * Real.log q,
    3 * Real.log C + (3 / 2 : ℝ) * Real.log q,
    (1 / 2 : ℝ) * Real.log (18 ^ 4 * (B'.J : ℝ))]
  let L := (∑ i : Fin 5, |loss i|) + 1
  have hloss (i : Fin 5) : loss i ≤ L := by
    have ha := Finset.single_le_sum (s := Finset.univ) (fun j _ => abs_nonneg (loss j))
      (Finset.mem_univ i)
    dsimp only [L]
    linarith [le_abs_self (loss i)]
  obtain ⟨ε₂, hε₂, hsmall⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := L) (show 0 < err / 2 by positivity)
  refine ⟨B', geometricEarlierBounds B B' rmin, min ε₁ (min ε₂ 1), hB',
    valid_geometricEarlierBounds hB hrmin, lt_min hε₁ (lt_min hε₂ (by norm_num)), ?_⟩
  intro S hS hε henergy hfloor r bstar hrminr hb hbHP hduration k D Ω _ _ _ x K hroot hbase
  have hell : 0 < S.ℓ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  have hr : 0 ≤ r := hrmin.le.trans hrminr
  have hrt : r ≤ S.t := by linarith
  have hrHP : r ≤ S.HP := hrt.trans hS.2.2.2.2.2.2.1
  have hsmall' : L / S.ℓ < err / 2 := hsmall S.ε hS.1 (hε.trans_le (min_le_right _ _))
  have hcost (i : Fin 5) : loss i / S.ℓ ≤ L / S.ℓ :=
    div_le_div_of_nonneg_right (hloss i) hell.le
  obtain ⟨F, hmenus⟩ := hfamily S hS (hε.trans_le (min_le_left _ _)) henergy hfloor
    r bstar hr hb hbHP hduration
  let M : ∀ j : GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng :=
    fun j => Classical.choice (hmenus γ hγ hγ1 j)
  let prep := fun (j : GeometricIndex S r bstar) (i : Fin (F.localSystem j).n) => (M j).encodedTag i
  let tag := fun (j : GeometricIndex S r bstar × Fin q) =>
    (Fintype.equivFin (Fin nm × Fin ng)).symm j.2
  obtain ⟨R⟩ := F.exists_current_refinement hS hr hb hrt x hbase
    (fun ω _ => hfloor (x.site ω))
  obtain ⟨W⟩ := F.exists_current_winners x R hq prep (fun ω _ => hfloor (x.site ω))
  have hsub (j : GeometricIndex S r bstar × Fin q) :
      W.retained j ⊆ (M j.1).whole (tag j) := by
    change Finset.univ.filter (fun i => (M j.1).encodedTag i = j.2) ⊆ _
    rw [(M j.1).encodedTag_fiber]
  obtain ⟨color, hcolor⟩ := F.exists_earlierSystem_inClass hB hB' hS hrmin hrminr hrt
    hb hbHP
  have hrooterr : ξ + (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4) / S.ℓ ≤ err := by
    have hh := hcost 0
    change ((1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4)) / S.ℓ ≤ L / S.ℓ at hh
    linarith
  have hscoreerr : GeometricCutFamily.CurrentWinnerData.scoreCost q / S.ℓ ≤ err := by
    have hh := hcost 1
    change GeometricCutFamily.CurrentWinnerData.scoreCost q / S.ℓ ≤ L / S.ℓ at hh
    linarith
  have hretErr : (2 * ξ * S.ℓ + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 +
      (3 / 2 : ℝ) * Real.log q) / S.ℓ ≤ err := by
    have hid : (2 * ξ * S.ℓ + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 +
        (3 / 2 : ℝ) * Real.log q) / S.ℓ = 2 * ξ + loss 2 / S.ℓ := by
      dsimp [loss]
      field_simp [hell.ne']
      <;> ring
    rw [hid]
    linarith [hcost 2]
  refine ⟨W.composition M tag K, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact W.composition_isRel M tag K hB' hS hγ hγ1 hξ hr hb hrt hC hq
      (by linarith : 0 ≤ (S.HP - r - 2 * bstar) / 2)
      (fun i => (color i).val) hcolor hroot hsub hbase hrooterr hscoreerr hretErr
  · exact W.composition_root_geometry M tag K hS hsub herr.le
  · exact W.composition_root_lower M tag K hS hξ.le hB'.2.2.2.2.1
  · intro a
    exact F.localSystem_HP hS _
  · intro a ha b a' hb' hba ha' U z w
    have hc := W.localTest_activeRootCap_le hS hγ hγ1 hξ M tag hsub
      ((Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a)
      b a' hb' hba ha' U z w
    have hξloss : 2 * ξ = err / 10 := by dsimp [ξ]; ring
    rw [hξloss] at hc
    exact hc
  · intro astar R hshape a ha
    exact W.localTest_aperture_depth M tag
      ((Fintype.equivFin (GeometricIndex S r bstar × Fin q)).symm a) ha hshape

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
