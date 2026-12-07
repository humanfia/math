import Submission.Obl.br3_forced_root_gap_rate_improvement.PhysicalFloor

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

namespace ScoreTest

/-- Actual near-saturated tests can be restricted to a fixed output
floor on every physical row, keeping the original coefficient input. -/
theorem exists_high_floor_test {γ β δ : ℝ} {B : ClassBounds}
    (hB : B.Valid) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 0 ≤ β)
    (hG : PacketGrowth γ β) (hδ : 0 < δ) (hgap : 8 * δ ≤ β * B.tlo) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      T.deficit γ β ≤ δ → ∃ U : ScoreTest, U.Valid B γ ∧
        PacketSystem.SameInput T.system U.system ∧ U.system.t = T.system.t ∧
        U.rootBound = T.rootBound ∧ U.deficit γ β ≤ 4 * δ ∧ U.HasPhysicalFloor B := by
  obtain ⟨ε₀, hε₀, hhigh⟩ := uniform_highOutput hB hγ hγ1 hβ hG hδ hgap
  refine ⟨ε₀, hε₀, ?_⟩
  intro T hT hε hsat
  obtain ⟨-, hv, hfloor, hdef⟩ := hhigh T hT hε hsat
  let U := (T.highOutput B).restrictPhysicalFloor B
  refine ⟨U, valid_restrictPhysicalFloor hv hfloor,
    sameInput_restrictPhysicalFloor (T.highOutput B) B, rfl, rfl, ?_,
    hasPhysicalFloor_restrictPhysicalFloor (T.highOutput B) B⟩
  change ((T.highOutput B).restrictPhysicalFloor B).deficit γ β ≤ 4 * δ
  rw [deficit_restrictPhysicalFloor hv hfloor]
  exact hdef

end ScoreTest

end Submission.Obl.br3_forced_root_gap_rate_improvement
