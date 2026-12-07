-- Adapted from this LOT tree, obligation o139, session x0506, commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Global/Retained.lean
-- Earlier provenance is retained below. The accepted o110 model is unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Deficits

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

namespace CompositionData

variable {T : ScoreTest} (C : CompositionData T)

/-- The four-deficit calculation applies to a specified physical earlier
law, so its row and assigned-frame metadata can be kept by the caller. -/
theorem retained_test_deficit_le {γ β d bstar R : ℝ} {B' : ClassBounds}
    (hℓ : 0 < T.system.ℓ) (hbase : C.IsBase γ B' d bstar R)
    (hbefore : C.Kstar bstar ≤ T.rootBound + β * (T.system.t - d) + 2 * R)
    (hlocal : ∀ J, 0 < C.p J → (C.loc J).nscore γ ≤
      (C.loc J).rootBound + β * d + R)
    {Tret : ScoreTest} (ht : Tret.system.t = T.system.t - d)
    (hK : Tret.rootBound = T.rootBound)
    (hlow : C.Kstar bstar - (3 / 2 : ℝ) * (∑ J, C.p J * C.d1 J) - R ≤
      Tret.nscore γ) :
    Tret.deficit γ β ≤ (3 / 2 : ℝ) * (T.deficit γ β + 5 * R) - R := by
  have hbudget := C.deficit_budget hℓ hbase hbefore hlocal
  have hrest : 0 ≤ ∑ J, C.p J * (C.d2 R J + C.d3 γ β d R J) := by
    apply Finset.sum_nonneg
    intro J _
    rcases (hbase.1 J).eq_or_lt with hz | hpos
    · rw [← hz, zero_mul]
    · obtain ⟨-, h2, h3⟩ := hbudget.2.1 J hpos
      exact mul_nonneg hpos.le (add_nonneg h2 h3)
  have hsplit : (∑ J, C.p J * (C.d1 J + C.d2 R J + C.d3 γ β d R J)) =
      (∑ J, C.p J * C.d1 J) +
        (∑ J, C.p J * (C.d2 R J + C.d3 γ β d R J)) := by
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  have hbudget' := hbudget.2.2
  rw [hsplit] at hbudget'
  have hbound : C.d0 β d bstar R + (3 / 2 : ℝ) * (∑ J, C.p J * C.d1 J) ≤
      (3 / 2 : ℝ) * (T.deficit γ β + 5 * R) := by
    linarith [hbudget.1]
  unfold ScoreTest.deficit at hbound ⊢
  rw [ht, hK]
  unfold d0 at hbound
  linarith

/-- The retained earlier test uses the full current marginal on localizers.
The four-deficit budget makes it near-saturating without selecting a single
geometric localizer. -/
theorem retained_earlier_deficit_le {γ β d bstar R : ℝ} {B' Bₑ : ClassBounds}
    (hℓ : 0 < T.system.ℓ) (hrel : C.IsRel γ B' Bₑ d bstar R)
    (hbefore : C.Kstar bstar ≤ T.rootBound + β * (T.system.t - d) + 2 * R)
    (hlocal : ∀ J, 0 < C.p J → (C.loc J).nscore γ ≤
      (C.loc J).rootBound + β * d + R) :
    ∃ Tret : ScoreTest, Tret.Valid Bₑ γ ∧ PacketSystem.SameInput T.system Tret.system ∧
      Tret.system.t = T.system.t - d ∧ Tret.rootBound = T.rootBound ∧
      Tret.deficit γ β ≤ (3 / 2 : ℝ) * (T.deficit γ β + 5 * R) - R := by
  obtain ⟨Tret, hTret, hsame, ht, hK, hlow⟩ := hrel.2.2
  exact ⟨Tret, hTret, hsame, ht, hK,
    C.retained_test_deficit_le hℓ hrel.1 hbefore hlocal ht hK hlow⟩

end CompositionData

end Submission.Obl.br3_forced_root_gap_rate_improvement
