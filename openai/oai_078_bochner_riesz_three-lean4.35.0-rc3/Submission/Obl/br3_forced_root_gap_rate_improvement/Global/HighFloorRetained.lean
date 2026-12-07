-- Adapted from this LOT tree, obligation o139, session x0506, commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Global/RetainedStep.lean
-- Earlier provenance is retained below. The accepted o110 model is unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Retained
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.UniformForced

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

/-- A physical positive-cut composition contract gives a uniformly
controlled actual retained earlier test. All classes and thresholds are
chosen before the incoming finite test. -/
theorem retained_step_of_high_floor_composition {γ β : ℝ} (hG : PacketGrowth γ β)
    (hC : CompositionRelHighFloorContract γ) {B : ClassBounds} (hB : B.Valid)
    {floorPower d rmin R : ℝ} (hd : 0 < d) (hrmin : 0 < rmin) (hR : 0 < R) :
    ∃ Bₑ : ClassBounds, Bₑ.Valid ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest,
        T.Valid B γ → T.system.ε < ε₀ → rmin ≤ T.system.t - d →
        (∀ O, T.system.ε ^ floorPower * (∑ i, ‖T.system.co i‖ ^ 2) ≤ T.system.mass O) →
        ∃ Tret : ScoreTest, Tret.Valid Bₑ γ ∧
          PacketSystem.SameInput T.system Tret.system ∧
          Tret.system.t = T.system.t - d ∧ Tret.rootBound = T.rootBound ∧
          Tret.deficit γ β ≤ (3 / 2 : ℝ) * (T.deficit γ β + 5 * R) - R := by
  obtain ⟨B', Bₑ, hB', hBₑ, εC, hεC, hcontract⟩ :=
    hC B hB floorPower d hd rmin hrmin R hR
  have hH : 0 < B.Hhi := hB.2.1.trans_le (hB.2.2.1.trans hB.2.2.2.1)
  let νₑ := R / (B.Hhi + 1)
  let νₗ := R / (d + 1)
  have hνₑ : 0 < νₑ := div_pos hR (by linarith)
  have hνₗ : 0 < νₗ := div_pos hR (by linarith)
  have hνₑH : νₑ * B.Hhi ≤ R := by
    dsimp [νₑ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < B.Hhi + 1)]
    nlinarith
  have hνₗd : νₗ * d ≤ R := by
    dsimp [νₗ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < d + 1)]
    nlinarith
  obtain ⟨εE, hεE, hGE⟩ := PacketGrowth.deficit_ge hG hBₑ hνₑ
  obtain ⟨εL, hεL, hGL⟩ := PacketGrowth.deficit_ge hG hB' hνₗ
  refine ⟨Bₑ, hBₑ, min εC (min εE εL), lt_min hεC (lt_min hεE hεL), ?_⟩
  intro T hT hε hr hfloor
  have hεC' := hε.trans_le (min_le_left _ _)
  have hεE' := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεL' := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C, hrel, -⟩ := hcontract 0 le_rfl T hT hεC' hr hfloor
    (fun O j hpos => (hT.2.2.2.2 O j hpos).1.1)
  have hbefore : C.Kstar 0 ≤ T.rootBound + β * (T.system.t - d) + 2 * R := by
    obtain ⟨Tall, hTall, hsame, ht, hK, hlow⟩ := hrel.2.1
    have hGE' := hGE Tall hTall (by
      rw [PacketSystem.ε_of_sameInput hsame]
      exact hεE')
    unfold ScoreTest.deficit at hGE'
    rw [ht, hK] at hGE'
    have htH : T.system.t - d ≤ B.Hhi := by
      have htHP := hT.1.2.2.2.2.2.2.1
      have hHPH := hT.1.2.2.2.2.1
      linarith
    have herror : νₑ * (T.system.t - d) ≤ R :=
      (mul_le_mul_of_nonneg_left htH hνₑ.le).trans hνₑH
    linarith
  have hlocal : ∀ J, 0 < C.p J → (C.loc J).nscore γ ≤
      (C.loc J).rootBound + β * d + R := by
    intro J hJ
    obtain ⟨hvalid, ht, heps, -, -, -, -⟩ := hrel.1.2.2.1 J hJ
    have hloc := hGL (C.loc J) hvalid (by rw [heps]; exact hεL')
    unfold ScoreTest.deficit at hloc
    rw [ht] at hloc
    linarith
  exact C.retained_earlier_deficit_le (PacketSystem.ℓ_pos_of_inClass hT.1)
    hrel hbefore hlocal

end Submission.Obl.br3_forced_root_gap_rate_improvement
