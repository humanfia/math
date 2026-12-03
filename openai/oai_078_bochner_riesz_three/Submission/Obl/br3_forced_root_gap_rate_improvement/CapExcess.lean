-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/CapExcess.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/CapExcess.lean.
Earlier source attribution, where present, is preserved below.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.ForcedCriterion
import Submission.Obl.br3_forced_root_gap_rate_improvement.RootGap
import Submission.Obl.br3_forced_root_gap_rate_improvement.CanonicalTightness

/-!
The no-forced-array implication in the boundary alternative: a fixed
positive cap excess in nearly saturating local systems would produce a
forced array of actual coefficient-root tests.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

theorem no_forced_cap_excess_threshold {γ β ζ D : ℝ}
    (hnot : ¬ ForcedSaturation γ β) (hγ : 0 ≤ γ) (hζ : 0 < ζ) (hD : 0 < D) :
    ∃ η : ℝ, 0 < η ∧ ∀ B : ClassBounds, B.Valid →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (T : ScoreTest) (N m g δ : ℝ),
        T.Valid B γ → T.system.ε < ε₀ → T.system.t ≤ D →
        T.rootBound = (PacketSystem.rootLevel T.system) γ →
        T.deficit γ β ≤ η * T.system.t →
        δ ≤ ζ / 16 → 0 < N → 0 < m →
        ((Finset.univ.filter (fun i => T.system.co i ≠ 0)).card : ℝ) ≤ N →
        (∀ i, T.system.co i ≠ 0 → ‖T.system.co i‖ ^ 2 ≤ m) →
        Real.log N + (3 / 2 : ℝ) * Real.log m + (T.system.ℓ / 2) * g ≤
          (PacketSystem.rootLevel T.system) γ * T.system.ℓ + δ * T.system.ℓ →
        g < T.system.HP + ζ := by
  obtain ⟨η, hη, hηprop⟩ := no_forced_root_gap_threshold_bounded_duration hnot hγ
    (show 0 < ζ / 16 by positivity) (show 0 < ζ / 4 by positivity) hD
  refine ⟨η, hη, ?_⟩
  intro B hB
  obtain ⟨ε₁, hε₁, hgap⟩ := hηprop B hB
  obtain ⟨ε₂, hε₂, hexcess⟩ := exists_root_gap_precision B hB ζ hζ
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro T N m g δ hT hε ht hcan hsat hδ hN hm hpop hmass hroot
  by_contra h
  have hge : T.system.HP + ζ ≤ g := le_of_not_gt h
  have hlow := hexcess T.system γ (ζ / 16) N m g δ hT.1
    (hε.trans_le (min_le_right _ _)) hγ (by positivity) le_rfl hδ hN hm
    (PacketSystem.nonzero_coeff_of_endpointLaw hT.2.2) hpop hmass hroot hge
  have hupp := hgap T hT (hε.trans_le (min_le_left _ _)) ht hcan hsat
  exact (not_lt_of_ge hlow) hupp

/-- Replacing a supplied root certificate by the least one only decreases
the deficit, so the cap-excess criterion also applies to arbitrary valid tests. -/
theorem no_forced_cap_excess_threshold_any_certificate {γ β ζ D : ℝ}
    (hnot : ¬ ForcedSaturation γ β) (hγ : 0 ≤ γ) (hζ : 0 < ζ) (hD : 0 < D) :
    ∃ η : ℝ, 0 < η ∧ ∀ B : ClassBounds, B.Valid →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (T : ScoreTest) (N m g δ : ℝ),
        T.Valid B γ → T.system.ε < ε₀ → T.system.t ≤ D →
        T.deficit γ β ≤ η * T.system.t →
        δ ≤ ζ / 16 → 0 < N → 0 < m →
        ((Finset.univ.filter (fun i => T.system.co i ≠ 0)).card : ℝ) ≤ N →
        (∀ i, T.system.co i ≠ 0 → ‖T.system.co i‖ ^ 2 ≤ m) →
        Real.log N + (3 / 2 : ℝ) * Real.log m + (T.system.ℓ / 2) * g ≤
          PacketSystem.rootLevel T.system γ * T.system.ℓ + δ * T.system.ℓ →
        g < T.system.HP + ζ := by
  obtain ⟨η, hη, hclasses⟩ := no_forced_cap_excess_threshold hnot hγ hζ hD
  refine ⟨η, hη, ?_⟩
  intro B hB
  obtain ⟨ε₀, hε₀, htests⟩ := hclasses B hB
  refine ⟨ε₀, hε₀, ?_⟩
  intro T N m g δ hT hε ht hsat hδ hN hm hpop hmass hroot
  exact htests (T.canonicalRoot γ) N m g δ (ScoreTest.valid_canonicalRoot hγ hT)
    hε ht rfl ((ScoreTest.deficit_canonicalRoot_le hT).trans hsat)
    hδ hN hm hpop hmass hroot

/-- Local composition may supply a certificate before its canonical
replacement. Saturation and valid growth make that replacement uniformly
small, so a near-sharp supplied root comparison also excludes cap excess. -/
theorem no_forced_cap_excess_of_supplied_comparison {γ β ζ D : ℝ}
    (hnot : ¬ ForcedSaturation γ β) (hG : PacketGrowth γ β)
    (hγ : 0 ≤ γ) (hζ : 0 < ζ) (hD : 0 < D) :
    ∃ η : ℝ, 0 < η ∧ ∀ B : ClassBounds, B.Valid →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (T : ScoreTest) (N m g δ : ℝ),
        T.Valid B γ → T.system.ε < ε₀ → T.system.t ≤ D →
        T.deficit γ β ≤ η * T.system.t →
        δ ≤ ζ / 32 → 0 < N → 0 < m →
        ((Finset.univ.filter (fun i => T.system.co i ≠ 0)).card : ℝ) ≤ N →
        (∀ i, T.system.co i ≠ 0 → ‖T.system.co i‖ ^ 2 ≤ m) →
        Real.log N + (3 / 2 : ℝ) * Real.log m + (T.system.ℓ / 2) * g ≤
          T.rootBound * T.system.ℓ + δ * T.system.ℓ →
        g < T.system.HP + ζ := by
  obtain ⟨η₀, hη₀, hclasses⟩ :=
    no_forced_cap_excess_threshold_any_certificate hnot hγ hζ hD
  let ν := ζ / (64 * D)
  have hν : 0 < ν := div_pos hζ (by positivity)
  have hνD : ν * D = ζ / 64 := by dsimp [ν]; field_simp
  refine ⟨min η₀ ν, lt_min hη₀ hν, ?_⟩
  intro B hB
  obtain ⟨ε₁, hε₁, hcap⟩ := hclasses B hB
  obtain ⟨ε₂, hε₂, htight⟩ := PacketGrowth.rootBound_sub_rootLevel_le hG hγ hB hν
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro T N m g δ hT hε ht hsat hδ hN hm hpop hmass hroot
  have htpos := PacketSystem.t_pos_of_inClass hB hT.1
  have hℓ := PacketSystem.ℓ_pos_of_inClass hT.1
  have hdef₀ : T.deficit γ β ≤ η₀ * T.system.t :=
    hsat.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) htpos.le)
  have hdefν : T.deficit γ β ≤ ν * T.system.t :=
    hsat.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) htpos.le)
  have htight' := htight T hT (hε.trans_le (min_le_right _ _))
  have hνt : ν * T.system.t ≤ ν * D := mul_le_mul_of_nonneg_left ht hν.le
  have hdiff : T.rootBound - PacketSystem.rootLevel T.system γ ≤ ζ / 32 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hdiff hℓ.le
  have hδmul := mul_le_mul_of_nonneg_right hδ hℓ.le
  apply hcap T N m g (ζ / 16) hT (hε.trans_le (min_le_left _ _)) ht hdef₀
    le_rfl hN hm hpop hmass
  nlinarith

end Submission.Obl.br3_forced_root_gap_rate_improvement
