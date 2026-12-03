import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Selection
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Elongated

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketScore

namespace ScoreTest

/-- An exact site-tag marginal determines the probability of every tag
event under the literal physical endpoint table. -/
theorem eventProb_eq_site_marginal {T : ScoreTest} {J : Type*} [Fintype J] [DecidableEq J]
    (tag : Fin T.system.m → J) (weight : J → ℝ)
    (hmarg : ∀ j, fiberMass (fun O => ∑ a, T.law O a) tag j = weight j)
    (bad : J → Prop) [DecidablePred bad] :
    T.eventProb (fun O _ => bad (tag O)) = ∑ j, if bad j then weight j else 0 := by
  classical
  rw [T.eventProb_eq_bad_tag_sum (fun O _ => tag O) bad]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [← hmarg j]
  unfold tagProb tagMass fiberMass
  apply Finset.sum_congr rfl
  intro O _
  by_cases hj : tag O = j
  · simp only [if_pos hj]
  · simp only [if_neg hj, Finset.sum_const_zero]

/-- A site-tag event dominated on occupied pairs by a physical aperture
event has no larger probability. The exact tag marginal is retained. -/
theorem site_marginal_event_le {T : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT : T.Valid B γ) {J : Type*} [Fintype J] [DecidableEq J]
    (tag : Fin T.system.m → J) (weight : J → ℝ)
    (hmarg : ∀ j, fiberMass (fun O => ∑ a, T.law O a) tag j = weight j)
    (bad : J → Prop) [DecidablePred bad]
    (event : Fin T.system.m → Fin T.labels → Prop) [∀ O a, Decidable (event O a)]
    (hsupp : ∀ O a, 0 < T.law O a → bad (tag O) → event O a) :
    (∑ j, if bad j then weight j else 0) ≤ T.eventProb event := by
  rw [← T.eventProb_eq_site_marginal tag weight hmarg bad]
  exact eventProb_mono_on_support hT _ _ (fun O a hb hp => hsupp O a hp hb)

end ScoreTest

end Submission.Obl.br3_forced_root_gap_rate_improvement
