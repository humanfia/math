import Submission.Obl.br3_forced_root_gap_rate_improvement.GapGrowth
import Submission.Obl.br3_forced_root_gap_rate_improvement.Frozen

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

namespace PacketSystem

theorem gapCondition_iff_canonical_rootGap {S : PacketSystem} {κ γ K : ℝ}
    (hκ : κ ≠ 0) (hγ : 0 ≤ γ) (hℓ : 0 < S.ℓ) (hK : S.RootBoundedS γ K) :
    GapCondition S κ γ K ↔ K = rootLevel S γ ∧ RootGap S γ (κ * S.t) (κ * S.t) := by
  constructor
  · intro h
    obtain ⟨hleast, hwindow⟩ := h.resolve_left hκ
    have hcan := (rootBound_least_iff hγ hℓ hK).mpr hleast
    refine ⟨hcan, ?_⟩
    intro Q hQ hwide
    rw [← hcan]
    exact hwindow Q.k Q.q Q.U Q.z Q.w Q.b Q.a hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2 hwide
  · rintro ⟨hcan, hgap⟩
    refine Or.inr ⟨(rootBound_least_iff hγ hℓ hK).mp hcan, ?_⟩
    intro k q U z w b a hq hprob hshape hsupp hwide
    let Q : RootTest S := ⟨k, q, U, z, w, b, a⟩
    have h := hgap Q ⟨hq, hprob, hshape, hsupp⟩ hwide
    rwa [← hcan] at h

end PacketSystem

/-- For a nonzero gap parameter, the frozen predicate is precisely the
canonical actual-root-gap growth predicate used by the global argument. -/
theorem restrictedGrowth_iff_gapRestrictedGrowth {κ γ β : ℝ}
    (hκ : κ ≠ 0) (hγ : 0 ≤ γ) :
    RestrictedGrowth κ γ β ↔ GapRestrictedGrowth γ β κ := by
  constructor
  · intro h B hB ν hν
    obtain ⟨ε₀, hε₀, hupper⟩ := h B hB ν hν
    refine ⟨ε₀, hε₀, ?_⟩
    intro T hT hε hcan hgap
    exact hupper T.system hT.1 hε T.rootBound hT.2.1
      ((PacketSystem.gapCondition_iff_canonical_rootGap hκ hγ
        (PacketSystem.logPrecision_pos hT.1) hT.2.1).mpr ⟨hcan, hgap⟩)
      T.labels T.law T.aperture hT.2.2
  · intro h B hB ν hν
    obtain ⟨ε₀, hε₀, hupper⟩ := h B hB ν hν
    refine ⟨ε₀, hε₀, ?_⟩
    intro S hS hε K hK hgap k π D hπ
    obtain ⟨hcan, hrootgap⟩ :=
      (PacketSystem.gapCondition_iff_canonical_rootGap hκ hγ
        (PacketSystem.logPrecision_pos hS) hK).mp hgap
    exact hupper ⟨S, K, k, π, D⟩ ⟨hS, hK, hπ⟩ hε hcan hrootgap

theorem forcedSaturation_of_restricted_failure {κ γ β : ℝ}
    (hκ : 0 < κ) (hγ : 0 ≤ γ)
    (hfail : ∀ Δ : ℝ, 0 < Δ → ¬ RestrictedGrowth κ γ (β - Δ)) :
    ForcedSaturation γ β := by
  apply (forcedSaturation_iff_restricted_failure hγ).mpr
  refine ⟨κ, hκ, ?_⟩
  intro Δ hΔ hgap
  exact hfail Δ hΔ ((restrictedGrowth_iff_gapRestrictedGrowth hκ.ne' hγ).mpr hgap)

/-- Excluding forced arrays is enough for the exact improvement conclusion,
for each fixed positive duration-normalized gap parameter. -/
theorem restricted_improvement_of_no_forced {γ β : ℝ}
    (hγ : 0 ≤ γ) (hnot : ¬ ForcedSaturation γ β) {κ : ℝ} (hκ : 0 < κ) :
    ∃ Δ : ℝ, 0 < Δ ∧ RestrictedGrowth κ γ (β - Δ) := by
  classical
  by_contra h
  push Not at h
  exact hnot (forcedSaturation_of_restricted_failure hκ hγ h)

end Submission.Obl.br3_forced_root_gap_rate_improvement
