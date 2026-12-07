-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Global/PhysicalOffBoundary.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CapClassTransport
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Isotropic
import Submission.Obl.br3_forced_root_gap_rate_improvement.Nonzero

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

namespace CompositionData

/-- Literal cap counts of the local winning coefficient families. These
are counts of original nonzero source atoms, with every orientation and
center allowed; no classical-law certificate is hidden in the predicate. -/
def PhysicalCapCounts {T : ScoreTest} (C : CompositionData T) (γ : ℝ) : Prop :=
  ∀ J, 0 < C.p J → ∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ (C.loc J).system.HP / 2 →
    ∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2),
      ((PacketSystem.activeRootCap (C.loc J).system U z w b a).card : ℝ) ≤
        (1 / (C.loc J).system.ε) ^ (C.g J - apWeight γ b a)

/-- The physical local transport theorem supplies the actual
`CompositionData.OffBoundary` conclusion. Uniform precision comes before
all incoming tests, all populations, and every current localizer law. -/
theorem exists_physical_offBoundary_precision
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    (B' : ClassBounds) (hB' : B'.Valid) {γ η μ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) (hμ : 0 < μ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (T : ScoreTest) (C : CompositionData T) (d bstar R : ℝ),
      T.system.ε < ε₀ → C.IsBase γ B' d bstar R → C.RootGeometry d bstar R →
      C.PhysicalCapCounts γ →
      (∀ J, 0 < C.p J → ∀ O j, 0 < (C.loc J).law O j →
        ((C.loc J).aperture j).a + d + μ ≤ (C.loc J).system.HP / 2) →
      C.OffBoundary γ d η := by
  classical
  obtain ⟨ε₀, hε₀, hlocal⟩ := PacketSystem.exists_cap_class_transport_bound
    htransport B' hB' hγ hγ1 hη hμ
  refine ⟨ε₀, hε₀, ?_⟩
  intro T C d bstar R hε hbase hgeom hcaps hmargin J hJ
  obtain ⟨hvalid, ht, heps, hN, hNN, hm, hroot⟩ := hbase.2.2.1 J hJ
  obtain ⟨hHP, hpop, hsource⟩ := hgeom J hJ
  have hs := hlocal (C.loc J).system hvalid.1 (by rw [heps]; exact hε)
    (C.m J) (C.g J) hm hsource (hcaps J hJ) (C.loc J).labels (C.loc J).law
    (C.loc J).aperture hvalid.2.2 (by simpa only [ht] using hmargin J hJ)
  have hell := PacketSystem.ℓ_pos_of_inClass hvalid.1
  have hℓeq : (C.loc J).system.ℓ = T.system.ℓ := by
    unfold PacketSystem.ℓ
    rw [heps]
  obtain ⟨i, hi⟩ := PacketSystem.nonzero_coeff_of_endpointLaw hvalid.2.2
  have hn : (0 : ℝ) < (Finset.univ.filter (fun i => (C.loc J).system.co i ≠ 0)).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  have hlog := Real.log_le_log hn hpop
  have hA : C.A J * T.system.ℓ = Real.log (C.N J) +
      (3 / 2 : ℝ) * Real.log (C.m J) + (T.system.ℓ / 2) * C.g J := by
    dsimp only [A]
    have hne : T.system.ℓ ≠ 0 := by rw [← hℓeq]; exact hell.ne'
    field_simp
  have hclass : PacketSystem.capClassValueNat (C.loc J).system (C.m J) (C.g J) ≤
      C.A J * (C.loc J).system.ℓ := by
    dsimp only [PacketSystem.capClassValueNat]
    rw [hℓeq, hA]
    linarith
  rw [ht] at hs
  change (C.loc J).score γ / (C.loc J).system.ℓ ≤ C.A J + γ * d / 2 + η
  apply (div_le_iff₀ hell).mpr
  change (C.loc J).system.scoreNat γ (C.loc J).law (C.loc J).aperture ≤ _
  nlinarith

/-- Cap-count rounding with depth loss `loss` costs exactly `loss / 2`
in the physical off-boundary bound. -/
theorem exists_physical_offBoundary_precision_with_loss
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    (B' : ClassBounds) (hB' : B'.Valid) {γ η μ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) (hμ : 0 < μ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (T : ScoreTest) (C : CompositionData T) (d bstar R loss : ℝ),
      T.system.ε < ε₀ → C.IsBase γ B' d bstar R → C.RootGeometry d bstar R →
      (∀ J, 0 < C.p J → ∀ b a : ℝ, 0 ≤ b → b ≤ a →
        a ≤ (C.loc J).system.HP / 2 → ∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2),
        ((PacketSystem.activeRootCap (C.loc J).system U z w b a).card : ℝ) ≤
          (1 / (C.loc J).system.ε) ^ (C.g J + loss - apWeight γ b a)) →
      (∀ J, 0 < C.p J → ∀ O j, 0 < (C.loc J).law O j →
        ((C.loc J).aperture j).a + d + μ ≤ (C.loc J).system.HP / 2) →
      C.OffBoundary γ d (η + loss / 2) := by
  classical
  obtain ⟨ε₀, hε₀, hlocal⟩ := PacketSystem.exists_cap_class_transport_bound
    htransport B' hB' hγ hγ1 hη hμ
  refine ⟨ε₀, hε₀, ?_⟩
  intro T C d bstar R loss hε hbase hgeom hcaps hmargin J hJ
  obtain ⟨hvalid, ht, heps, hN, hNN, hm, hroot⟩ := hbase.2.2.1 J hJ
  obtain ⟨hHP, hpop, hsource⟩ := hgeom J hJ
  have hs := hlocal (C.loc J).system hvalid.1 (by rw [heps]; exact hε)
    (C.m J) (C.g J + loss) hm hsource (hcaps J hJ) (C.loc J).labels (C.loc J).law
    (C.loc J).aperture hvalid.2.2 (by simpa only [ht] using hmargin J hJ)
  have hell := PacketSystem.ℓ_pos_of_inClass hvalid.1
  have hℓeq : (C.loc J).system.ℓ = T.system.ℓ := by
    unfold PacketSystem.ℓ
    rw [heps]
  obtain ⟨i, hi⟩ := PacketSystem.nonzero_coeff_of_endpointLaw hvalid.2.2
  have hn : (0 : ℝ) < (Finset.univ.filter (fun i => (C.loc J).system.co i ≠ 0)).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  have hlog := Real.log_le_log hn hpop
  have hA : C.A J * T.system.ℓ = Real.log (C.N J) +
      (3 / 2 : ℝ) * Real.log (C.m J) + (T.system.ℓ / 2) * C.g J := by
    dsimp only [A]
    have hne : T.system.ℓ ≠ 0 := by rw [← hℓeq]; exact hell.ne'
    field_simp
  have hclass : PacketSystem.capClassValueNat (C.loc J).system (C.m J) (C.g J + loss) ≤
      (C.A J + loss / 2) * (C.loc J).system.ℓ := by
    dsimp only [PacketSystem.capClassValueNat]
    rw [hℓeq]
    nlinarith [hA]
  rw [ht] at hs
  change (C.loc J).score γ / (C.loc J).system.ℓ ≤ C.A J + γ * d / 2 + (η + loss / 2)
  apply (div_le_iff₀ hell).mpr
  change (C.loc J).system.scoreNat γ (C.loc J).law (C.loc J).aperture ≤ _
  nlinarith

/-- The exact local clock and the actual transferred aperture depths
turn the usual fixed-shape off-boundary guard into the physical margin.
This is the `d=2h` clause of the inherited composition contract, with no
local output floor or unproved classical-transport conclusion supplied. -/
theorem exists_offBoundary_of_transferred_depths
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    (B' : ClassBounds) (hB' : B'.Valid) {γ R : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hR : 0 < R) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (T : ScoreTest) (C : CompositionData T) (d bstar astar : ℝ),
      T.system.ε < ε₀ → C.IsBase γ B' d bstar R → C.RootGeometry d bstar R →
      C.PhysicalCapCounts γ →
      (∀ J, 0 < C.p J → (C.loc J).system.HP =
        T.system.HP - (T.system.t - d) - 2 * bstar) →
      (∀ J, 0 < C.p J → ∀ O j, 0 < (C.loc J).law O j →
        ((C.loc J).aperture j).a ≤ astar - bstar + R) →
      astar + d + 2 * R ≤ (T.system.HP - (T.system.t - d)) / 2 →
      C.OffBoundary γ d R := by
  obtain ⟨ε₀, hε₀, hphysical⟩ := exists_physical_offBoundary_precision
    htransport B' hB' hγ hγ1 hR hR
  refine ⟨ε₀, hε₀, ?_⟩
  intro T C d bstar astar hε hbase hgeom hcaps hclock hdepth hguard
  apply hphysical T C d bstar R hε hbase hgeom hcaps
  intro J hJ O j hOj
  rw [hclock J hJ]
  linarith [hdepth J hJ O j hOj]

end CompositionData

end Submission.Obl.br3_forced_root_gap_rate_improvement
