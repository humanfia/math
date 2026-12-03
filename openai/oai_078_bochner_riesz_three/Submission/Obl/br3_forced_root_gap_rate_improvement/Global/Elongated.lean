-- Adapted from this LOT tree, obligation o139, session x0506, commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Global/Elongated.lean
-- Earlier provenance is retained below. The accepted o110 model is unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.RootGapBridge
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.ForcedComposition

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

namespace ScoreTest

theorem eventProb_mono_on_support {T : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT : T.Valid B γ) (E F : Fin T.system.m → Fin T.labels → Prop)
    [∀ O j, Decidable (E O j)] [∀ O j, Decidable (F O j)]
    (hEF : ∀ O j, E O j → 0 < T.law O j → F O j) :
    T.eventProb E ≤ T.eventProb F := by
  apply Finset.sum_le_sum
  intro O _
  apply Finset.sum_le_sum
  intro j _
  by_cases hpos : 0 < T.law O j
  · by_cases hE : E O j
    · simp [hE, hEF O j hE hpos]
    · simp only [hE, ite_false]
      split_ifs <;> linarith [hT.2.2.1 O j]
  · have hz : T.law O j = 0 := le_antisymm (le_of_not_gt hpos) (hT.2.2.1 O j)
    simp [hz]

theorem eventProb_neither_ge {T : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT : T.Valid B γ) (E F : Fin T.system.m → Fin T.labels → Prop)
    [∀ O j, Decidable (E O j)] [∀ O j, Decidable (F O j)] :
    1 - T.eventProb E - T.eventProb F ≤
      T.eventProb (fun O j => ¬E O j ∧ ¬F O j) := by
  have hpoint (O : Fin T.system.m) (j : Fin T.labels) :
      T.law O j ≤ (if E O j then T.law O j else 0) +
        (if F O j then T.law O j else 0) +
        (if ¬E O j ∧ ¬F O j then T.law O j else 0) := by
    by_cases hE : E O j <;> by_cases hF : F O j <;>
      simp [hE, hF] <;> linarith [hT.2.2.1 O j]
  have hsum := Finset.sum_le_sum fun O (_ : O ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpoint O j
  simp only [Finset.sum_add_distrib, hT.2.2.2.1] at hsum
  unfold eventProb
  linarith

/-- At early times, excluding both uncertainty slack and wide smaller
depths leaves a positive-aspect boundary event of large current probability. -/
theorem elongated_event_prob_ge {T : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT : T.Valid B γ) {α h μ p₁ p₂ : ℝ}
    (ht : T.system.t ≤ α) (hsmall : h + μ ≤ α / 4)
    (hslack : T.eventProb (fun _ j => (T.aperture j).a ≤
      (T.system.HP - T.system.t) / 2 - h - μ) ≤ p₁)
    (hwide : T.eventProb (fun _ j => T.system.HP / 2 - α ≤
      (T.aperture j).b) ≤ p₂) :
    1 - p₁ - p₂ ≤ T.eventProb (fun _ j =>
      (T.system.HP - T.system.t) / 2 - h - μ ≤ (T.aperture j).a ∧
      (T.aperture j).a ≤ (T.system.HP - T.system.t) / 2 ∧
      α / 4 ≤ (T.aperture j).a - (T.aperture j).b) := by
  classical
  let E := fun (_ : Fin T.system.m) (j : Fin T.labels) => (T.aperture j).a ≤
    (T.system.HP - T.system.t) / 2 - h - μ
  let F := fun (_ : Fin T.system.m) (j : Fin T.labels) =>
    T.system.HP / 2 - α ≤ (T.aperture j).b
  have hneither := eventProb_neither_ge hT E F
  have hmono := eventProb_mono_on_support hT (fun O j => ¬E O j ∧ ¬F O j)
    (fun _ j => (T.system.HP - T.system.t) / 2 - h - μ ≤ (T.aperture j).a ∧
      (T.aperture j).a ≤ (T.system.HP - T.system.t) / 2 ∧
      α / 4 ≤ (T.aperture j).a - (T.aperture j).b) (by
        intro O j hgood hpos
        have h1 : (T.system.HP - T.system.t) / 2 - h - μ < (T.aperture j).a :=
          lt_of_not_ge hgood.1
        have h2 : (T.aperture j).b < T.system.HP / 2 - α := lt_of_not_ge hgood.2
        have h3 := (hT.2.2.2.2 O j hpos).1.2.2
        exact ⟨h1.le, h3, by linarith⟩)
  change 1 - T.eventProb E - T.eventProb F ≤ _ at hneither
  change T.eventProb E ≤ p₁ at hslack
  change T.eventProb F ≤ p₂ at hwide
  linarith

end ScoreTest

theorem forced_elongated_event {γ β : ℝ} (hγ : 0 ≤ γ) (hβ : γ / 2 < β)
    (hG : PacketGrowth γ β) (hrel : CompositionRelForcedContract γ)
    (hroot : CompositionRootContract γ) {B : ClassBounds} (hB : B.Valid)
    {α κ h rmin μ : ℝ} (hh : 0 < h) (hrmin : 0 < rmin) (hμ : 0 < μ)
    (hκ : 0 < κ) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest,
      T.Valid B γ → T.system.ε < ε₀ →
      rmin ≤ T.system.t - 2 * h → T.system.t ≤ α → h + μ ≤ α / 4 →
      T.rootBound = PacketSystem.rootLevel T.system γ →
      κ ≤ PacketSystem.rootLevel T.system γ - PacketSystem.rootWideLevel T.system γ α →
      T.deficit γ β ≤ δ →
      (1 / 2 : ℝ) ≤ T.eventProb (fun _ j =>
        (T.system.HP - T.system.t) / 2 - h - μ ≤ (T.aperture j).a ∧
        (T.aperture j).a ≤ (T.system.HP - T.system.t) / 2 ∧
        α / 4 ≤ (T.aperture j).a - (T.aperture j).b) := by
  obtain ⟨δ₁, hδ₁, ε₁, hε₁, hslack⟩ := offBoundary_prob_small hβ hG hrel hB
    hh hrmin hμ (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨δ₂, hδ₂, ε₂, hε₂, hwide⟩ := rootGap_prob_small hG hroot hB hκ
    (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro T hT hε hr ht hsmall hcan hgap hdef
  have hHP : 0 ≤ T.system.HP :=
    (PacketSystem.t_pos_of_inClass hB hT.1).le.trans hT.1.2.2.2.2.2.2.1
  have hraw := PacketSystem.rootGap_of_wideLevel_gap hγ hα.le hHP
    (PacketSystem.ℓ_pos_of_inClass hT.1) hgap
  have hslack' := hslack T hT (hε.trans_le (min_le_left _ _)) hr
    (hdef.trans (min_le_left _ _))
  have hwide' := hwide T hT (hε.trans_le (min_le_right _ _)) hcan hraw
    (hdef.trans (min_le_right _ _))
  convert ScoreTest.elongated_event_prob_ge hT ht hsmall hslack' hwide' using 1 <;> norm_num

end Submission.Obl.br3_forced_root_gap_rate_improvement
