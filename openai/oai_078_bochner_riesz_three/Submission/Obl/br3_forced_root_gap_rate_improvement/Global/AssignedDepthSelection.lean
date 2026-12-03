import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.OutputFloorBoundary
import Submission.Obl.br3_forced_root_gap_rate_improvement.SiteEvents

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

/-- At an early retained time, the literal current tag distribution has
few assigned caps with a wide normal strip or a nearly isotropic base.
The tolerance is fixed before the analytic class and the floor power. -/
theorem assigned_depth_bad_mass_small {γ β : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : γ / 2 < β) (hG : PacketGrowth γ β)
    (htransport : PositiveTransport) {α κ h rmin ϑ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hκ3 : κ ≤ 3)
    (hh : 0 < h) (hrmin : 0 < rmin) (hϑ : 0 < ϑ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ClassBounds, B.Valid → ∀ power : ℝ,
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      rmin ≤ T.system.t - h / 2 → T.system.t + 2 * h ≤ min α (κ / 4) →
      T.HasOutputFloorAt power → T.rootBound = PacketSystem.rootLevel T.system γ →
      PacketSystem.RootGap T.system γ α κ → T.deficit γ β ≤ δ →
      ∀ {J : Type*} [Fintype J] [DecidableEq J]
        (tag : Fin T.system.m → J) (weight b a : J → ℝ),
      (∀ j, fiberMass (fun O => ∑ z, T.law O z) tag j = weight j) →
      (∀ O z, 0 < T.law O z →
        (T.aperture z).b = b (tag O) ∧ (T.aperture z).a = a (tag O)) →
      (∑ j, if a j < (T.system.HP - (T.system.t + 2 * h)) / 2 then weight j else 0) ≤ ϑ ∧
      (∑ j, if (T.system.HP - (T.system.t + 2 * h)) / 2 - α / 4 ≤ b j
        then weight j else 0) ≤ ϑ := by
  have hrel := compositionRelHighFloorContract htransport hγ hγ1
  obtain ⟨δa, hδa, Ha⟩ := offBoundary_prob_small_uniform_output_floor hβ hG hrel
    (h := h / 4) (rmin := rmin) (μ := h / 4) (ϑ := ϑ)
    (by positivity) hrmin (by positivity) hϑ
  obtain ⟨δb, hδb, Hb⟩ := rootGap_prob_small_early hG hγ.le hγ1.le
    (show 0 ≤ β by linarith) (α := α) hκ hκ3 hϑ
  refine ⟨min δa δb, lt_min hδa hδb, ?_⟩
  intro B hB power
  obtain ⟨εa, hεa, ha⟩ := Ha B hB power
  obtain ⟨εb, hεb, hb⟩ := Hb B hB
  refine ⟨min εa εb, lt_min hεa hεb, ?_⟩
  intro T hT hε hr ht hfloor hcan hgap hdef J _ _ tag weight b a hmarg hdepth
  have htimeα : T.system.t + 2 * h ≤ α := ht.trans (min_le_left _ _)
  have htimeκ : T.system.t ≤ κ / 4 := by
    have hh' := ht.trans (min_le_right _ _)
    linarith only [hh', hh]
  have hbounda := ha T hT (hε.trans_le (min_le_left _ _))
    (by linarith only [hr]) hfloor (hdef.trans (min_le_left _ _))
  have hboundb := hb T hT (hε.trans_le (min_le_right _ _)) htimeκ hcan hgap
    (hdef.trans (min_le_right _ _))
  constructor
  · apply le_trans (ScoreTest.site_marginal_event_le hT tag weight hmarg
      (fun j => a j < (T.system.HP - (T.system.t + 2 * h)) / 2)
      (fun _ z => (T.aperture z).a ≤ (T.system.HP - T.system.t) / 2 - h / 4 - h / 4) ?_) hbounda
    intro O z hp hbad
    rw [(hdepth O z hp).2]
    linarith only [hbad, hh]
  · apply le_trans (ScoreTest.site_marginal_event_le hT tag weight hmarg
      (fun j => (T.system.HP - (T.system.t + 2 * h)) / 2 - α / 4 ≤ b j)
      (fun _ z => T.system.HP / 2 - α ≤ (T.aperture z).b) ?_) hboundb
    intro O z hp hbad
    rw [(hdepth O z hp).1]
    linarith only [hbad, htimeα, hα]

end Submission.Obl.br3_forced_root_gap_rate_improvement
