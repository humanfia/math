-- Adapted from this LOT tree, obligation o139, session x0506, commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Global/Deficits.lean
-- Earlier provenance is retained below. The accepted o110 model is unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Composition
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.OffBoundary
import Submission.Lib.BR3PacketFinite.Composition

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

namespace CompositionData

variable {T : ScoreTest} (C : CompositionData T)

noncomputable def positiveLocalizers : Finset (Fin C.nJ) :=
  Finset.univ.filter (fun J => 0 < C.p J)

theorem sum_positiveLocalizers {γ : ℝ} {B' : ClassBounds} {d bstar R : ℝ}
    (hbase : C.IsBase γ B' d bstar R) (f : Fin C.nJ → ℝ) :
    (∑ J ∈ C.positiveLocalizers, C.p J * f J) = ∑ J, C.p J * f J := by
  classical
  unfold positiveLocalizers
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro J _
  split_ifs with hJ
  · rfl
  · have hz : C.p J = 0 := le_antisymm (le_of_not_gt hJ) (hbase.1 J)
    simp [hz]

noncomputable def d0 (β d bstar R : ℝ) : ℝ :=
  T.rootBound + β * (T.system.t - d) - C.Kstar bstar + 2 * R

noncomputable def d2 (R : ℝ) (J : Fin C.nJ) : ℝ :=
  C.A J - (C.loc J).rootBound + R

noncomputable def d3 (γ β d R : ℝ) (J : Fin C.nJ) : ℝ :=
  (C.loc J).rootBound + β * d - (C.loc J).nscore γ + R

/-- Apply the accepted four-deficit calculation on the actual positive
localizer support. Empty localizers require no valid conditional law. -/
theorem deficit_budget {γ β d bstar R : ℝ} {B' : ClassBounds}
    (hℓ : 0 < T.system.ℓ) (hbase : C.IsBase γ B' d bstar R)
    (hbefore : C.Kstar bstar ≤ T.rootBound + β * (T.system.t - d) + 2 * R)
    (hlocal : ∀ J, 0 < C.p J → (C.loc J).nscore γ ≤
      (C.loc J).rootBound + β * d + R) :
    0 ≤ C.d0 β d bstar R ∧
      (∀ J, 0 < C.p J → 0 ≤ C.d1 J ∧ 0 ≤ C.d2 R J ∧ 0 ≤ C.d3 γ β d R J) ∧
      C.d0 β d bstar R +
        (∑ J, C.p J * (C.d1 J + C.d2 R J + C.d3 γ β d R J)) ≤
        T.deficit γ β + 5 * R := by
  classical
  let s := C.positiveLocalizers
  have hs (J : Fin C.nJ) : J ∈ s ↔ 0 < C.p J := by simp [s, positiveLocalizers]
  have hsum : ∑ J ∈ s, C.p J = 1 := by
    have h := C.sum_positiveLocalizers hbase (fun _ => 1)
    simp only [mul_one] at h
    exact h.trans hbase.2.1
  have hbefore' : C.Hloc + bstar + (∑ J ∈ s, C.p J * C.Aall J) ≤
      T.rootBound + β * (T.system.t - d) + 2 * R := by
    rw [show s = C.positiveLocalizers from rfl, C.sum_positiveLocalizers hbase]
    exact hbefore
  have hsplit : T.nscore γ ≤ C.Hloc + bstar +
      (∑ J ∈ s, C.p J * (C.loc J).nscore γ) + R := by
    rw [show s = C.positiveLocalizers from rfl, C.sum_positiveLocalizers hbase]
    exact hbase.2.2.2
  have hbalance : T.system.t - (T.system.t - d) = d := by ring
  have hb := Submission.Lib.BR3PacketFinite.finite_composition_deficit_budget s
    C.p C.Aall C.A (fun J => (C.loc J).rootBound) (fun J => (C.loc J).nscore γ)
    hsum T.rootBound β (T.system.t - d) T.system.t C.Hloc bstar R (T.nscore γ)
    hbefore' (fun J hJ => C.A_le_Aall hℓ hbase J ((hs J).mp hJ))
    (fun J hJ => (hbase.2.2.1 J ((hs J).mp hJ)).2.2.2.2.2.2)
    (fun J hJ => by simpa only [hbalance] using hlocal J ((hs J).mp hJ)) hsplit
  dsimp only at hb
  simp only [hbalance, s, C.sum_positiveLocalizers hbase] at hb
  refine ⟨?_, ?_, ?_⟩
  · simpa only [d0, Kstar] using hb.1
  · intro J hJ
    simpa only [d1, d2, d3] using hb.2.1 J ((hs J).mpr hJ)
  · simpa only [d0, d1, d2, d3, Kstar, ScoreTest.deficit] using hb.2.2

end CompositionData

end Submission.Obl.br3_forced_root_gap_rate_improvement
