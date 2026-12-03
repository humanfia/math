/-
Adapted from this LOT tree, obligation o139, session x0595, branch x0595 at
6d23a5f, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Global/EarlyBoundary.lean
(the session's own notes there credit x0504/x0506/x0476 for inherited parts).
Only the namespace and the module paths were changed (Systems/Interface -> Model).
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.EarlyRootGap
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Elongated
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.EventConditioning
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.ForcedComposition

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketScore

/-- At sufficiently early times a literal coefficient-root gap rules out
nearly isotropic endpoint labels on a saturated physical law. This uses the
physical root transfer directly and requires no composition down to the root. -/
theorem rootGap_prob_small_early {γ β : ℝ} (hG : PacketGrowth γ β)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 0 ≤ β)
    {α κ ϑ : ℝ}
    (hκ : 0 < κ) (hκ3 : κ ≤ 3) (hϑ : 0 < ϑ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ClassBounds, B.Valid →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest,
      T.Valid B γ → T.system.ε < ε₀ → T.system.t ≤ κ / 4 →
      T.rootBound = PacketSystem.rootLevel T.system γ →
      PacketSystem.RootGap T.system γ α κ → T.deficit γ β ≤ δ →
      T.eventProb (fun _ j => T.system.HP / 2 - α ≤ (T.aperture j).b) ≤ ϑ := by
  classical
  let c := κ / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let δ := ϑ * c / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro B hB
  have hH : 0 < B.Hhi := hB.2.1.trans_le (hB.2.2.1.trans hB.2.2.2.1)
  let ν := δ / B.Hhi
  have hν : 0 < ν := div_pos hδ hH
  obtain ⟨εR, hεR, hroot⟩ := PacketSystem.exists_uniform_endpoint_root_gap_bound B hB
    (show 0 < κ / 4 by positivity)
  obtain ⟨εG, hεG, hgrowth⟩ := PacketGrowth.deficit_ge hG hB hν
  obtain ⟨εL, hεL, hlog⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := (3 / 2 : ℝ) * Real.log 2) hδ
  refine ⟨min εR (min εG εL), lt_min hεR (lt_min hεG hεL), ?_⟩
  intro T hT hε ht hcan hgap hdef
  have hεR' := hε.trans_le (min_le_left _ _)
  have hεG' := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεL' := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let E := fun (_ : Fin T.system.m) (j : Fin T.labels) =>
    T.system.HP / 2 - α ≤ (T.aperture j).b
  let tag := fun (O : Fin T.system.m) (j : Fin T.labels) => decide (E O j)
  have htH : T.system.t ≤ B.Hhi := hT.1.2.2.2.2.2.2.1.trans hT.1.2.2.2.2.1
  have hνt : ν * T.system.t ≤ δ := by
    calc
      _ ≤ ν * B.Hhi := mul_le_mul_of_nonneg_left htH hν.le
      _ = δ := div_mul_cancel₀ _ hH.ne'
  have hall : ∀ x, 0 < T.tagProb tag x → -(δ) ≤ (T.condTag tag x).deficit γ β := by
    intro x hx
    exact (neg_le_neg hνt).trans
      (hgrowth _ (ScoreTest.valid_condTag hT tag hx) hεG')
  have hbad : ∀ x : Bool, x = true → 0 < T.tagProb tag x →
      c ≤ (T.condTag tag x).deficit γ β := by
    intro x hx hp
    subst x
    have hv := ScoreTest.valid_condTag hT tag hp
    have hsupp : ∀ O j, 0 < (T.condTag tag true).law O j →
        T.system.HP / 2 - α ≤ (T.aperture j).b := by
      intro O j hpos
      exact ScoreTest.condEvent_support E hpos
    have hscore := hroot T.system hT.1 hεR' γ T.rootBound α κ
      hγ hγ1 hκ.le hκ3 hT.2.1 hcan hgap
      T.labels (T.condTag tag true).law T.aperture hv.2.2 hsupp
    have hnscore : (T.condTag tag true).nscore γ ≤
        T.rootBound - κ + T.system.t + κ / 4 :=
      (div_le_iff₀ (PacketSystem.ℓ_pos_of_inClass hT.1)).mpr hscore
    have ht0 : 0 ≤ T.system.t := (PacketSystem.t_pos_of_inClass hB hT.1).le
    have hβt := mul_nonneg hβ ht0
    change κ / 2 ≤ T.rootBound + β * T.system.t - (T.condTag tag true).nscore γ
    linarith
  have hbound := ScoreTest.bad_tag_prob_le hT tag (fun x => x = true)
    (show 0 < c + δ by positivity) hdef hall hbad
  have hcost : (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ ≤ δ :=
    (hlog T.system.ε hT.1.1 (lt_min hεL' hT.1.2.1)).le
  have hevent : T.eventProb E = ∑ x, if x = true then T.tagProb tag x else 0 := by
    rw [ScoreTest.eventProb_eq_tagProb]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, add_zero]
    rfl
  change T.eventProb E ≤ ϑ
  rw [hevent]
  refine hbound.trans ?_
  simp only [Fintype.card_bool, Nat.cast_ofNat]
  rw [div_le_iff₀ (show 0 < c + δ by positivity)]
  have hmul := mul_nonneg hϑ.le hδ.le
  dsimp [δ] at *
  nlinarith

/-- The forced elongated event at early times needs only positive-time
composition. The original root gap is used through its physical transfer. -/
theorem forced_elongated_event_early {γ β : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hβ : γ / 2 < β) (hG : PacketGrowth γ β) (hrel : CompositionRelForcedContract γ)
    {α κ h rmin μ : ℝ}
    (hh : 0 < h) (hrmin : 0 < rmin) (hμ : 0 < μ)
    (hκ : 0 < κ) (hκ3 : κ ≤ 3) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ClassBounds, B.Valid →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest,
      T.Valid B γ → T.system.ε < ε₀ →
      rmin ≤ T.system.t - 2 * h → T.system.t ≤ min α (κ / 4) → h + μ ≤ α / 4 →
      T.rootBound = PacketSystem.rootLevel T.system γ →
      PacketSystem.RootGap T.system γ α κ →
      T.deficit γ β ≤ δ →
      (1 / 2 : ℝ) ≤ T.eventProb (fun _ j =>
        (T.system.HP - T.system.t) / 2 - h - μ ≤ (T.aperture j).a ∧
        (T.aperture j).a ≤ (T.system.HP - T.system.t) / 2 ∧
        α / 4 ≤ (T.aperture j).a - (T.aperture j).b) := by
  have hβ0 : 0 ≤ β := by linarith
  obtain ⟨δ₁, hδ₁, hslackClasses⟩ := offBoundary_prob_small_uniform hβ hG hrel
    hh hrmin hμ (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨δ₂, hδ₂, hwideClasses⟩ := rootGap_prob_small_early hG hγ hγ1 hβ0
    (α := α) hκ hκ3 (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro B hB
  obtain ⟨ε₁, hε₁, hslack⟩ := hslackClasses B hB
  obtain ⟨ε₂, hε₂, hwide⟩ := hwideClasses B hB
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro T hT hε hr ht hsmall hcan hgap hdef
  have hslack' := hslack T hT (hε.trans_le (min_le_left _ _)) hr
    (hdef.trans (min_le_left _ _))
  have hwide' := hwide T hT (hε.trans_le (min_le_right _ _))
    (ht.trans (min_le_right _ _)) hcan hgap (hdef.trans (min_le_right _ _))
  convert ScoreTest.elongated_event_prob_ge hT (ht.trans (min_le_left _ _)) hsmall
    hslack' hwide' using 1 <;> norm_num

end Submission.Obl.br3_forced_root_gap_rate_improvement
