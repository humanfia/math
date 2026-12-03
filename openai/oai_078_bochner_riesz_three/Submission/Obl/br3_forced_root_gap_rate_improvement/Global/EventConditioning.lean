/-
Adapted from this LOT tree, obligation o139, session x0595, branch x0595 at
6d23a5f, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Global/EventConditioning.lean
(the session's own notes there credit x0504/x0506/x0476 for inherited parts).
Only the namespace and the module paths were changed (Systems/Interface -> Model).
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Selection

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketScore

namespace ScoreTest

noncomputable abbrev condEvent (T : ScoreTest)
    (E : Fin T.system.m → Fin T.labels → Prop) [∀ O j, Decidable (E O j)] : ScoreTest :=
  T.condTag (fun O j => decide (E O j)) true

theorem eventProb_eq_tagProb (T : ScoreTest)
    (E : Fin T.system.m → Fin T.labels → Prop) [∀ O j, Decidable (E O j)] :
    T.eventProb E = T.tagProb (fun O j => decide (E O j)) true := by
  simp only [eventProb, tagProb, tagMass, decide_eq_true_eq]

theorem valid_condEvent {T : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT : T.Valid B γ) (E : Fin T.system.m → Fin T.labels → Prop)
    [∀ O j, Decidable (E O j)] (hE : 0 < T.eventProb E) :
    (T.condEvent E).Valid B γ := by
  apply valid_condTag hT
  rwa [← eventProb_eq_tagProb]

theorem condEvent_support {T : ScoreTest}
    (E : Fin T.system.m → Fin T.labels → Prop) [∀ O j, Decidable (E O j)]
    {O : Fin T.system.m} {j : Fin T.labels} (hpos : 0 < (T.condEvent E).law O j) :
    E O j := by
  change 0 < tagTable T.law (fun O j => decide (E O j)) true O j at hpos
  unfold tagTable at hpos
  split_ifs at hpos with htag
  · simpa only [decide_eq_true_eq] using htag
  · exact False.elim ((lt_irrefl 0) hpos)

/-- The loss from conditioning on a positive current event is divided by
that event's actual probability. The complementary branch needs only the
uniform lower deficit bound. -/
theorem condEvent_deficit_le {T : ScoreTest} {B : ClassBounds} {γ β ω : ℝ}
    (hT : T.Valid B γ) (hω : 0 ≤ ω)
    (E : Fin T.system.m → Fin T.labels → Prop) [∀ O j, Decidable (E O j)]
    (hE : 0 < T.eventProb E)
    (hlower : ∀ x : Bool, 0 < T.tagProb (fun O j => decide (E O j)) x →
      -ω ≤ (T.condTag (fun O j => decide (E O j)) x).deficit γ β) :
    (T.condEvent E).deficit γ β ≤
      (T.deficit γ β + (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ + ω) / T.eventProb E := by
  let tag := fun (O : Fin T.system.m) (j : Fin T.labels) => decide (E O j)
  have hℓ := PacketSystem.ℓ_pos_of_inClass hT.1
  have hsplit := sum_tagProb_deficit_le (β := β) hT tag
  have hent := tagEntropy_le_log_card (B := tag) hT.2.2.1 hT.2.2.2.1
  have hent' : (3 / 2 : ℝ) * tagEntropy T.law tag / T.system.ℓ ≤
      (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ := by
    simp only [Fintype.card_bool, Nat.cast_ofNat] at hent
    apply div_le_div_of_nonneg_right _ hℓ.le
    linarith
  have hp := tagProb_nonneg hT tag false
  have hq := tagProb_nonneg hT tag true
  have hsum : T.tagProb tag false + T.tagProb tag true = 1 := by
    simpa only [Fintype.sum_bool, add_comm] using sum_tagProb hT tag
  have hterm : -ω ≤ T.tagProb tag false * (T.condTag tag false).deficit γ β := by
    rcases hp.eq_or_lt with hz | hp0
    · rw [← hz, zero_mul]
      linarith
    · have hlo := hlower false hp0
      have hmul := mul_le_mul_of_nonneg_left hlo hp
      have hcap : T.tagProb tag false ≤ 1 := by linarith
      nlinarith
  simp only [Fintype.sum_bool] at hsplit
  rw [le_div_iff₀ hE, eventProb_eq_tagProb]
  change (T.condTag tag true).deficit γ β * T.tagProb tag true ≤ _
  linarith

end ScoreTest

/-- Uniform growth supplies the complementary lower bound before any
finite event or law is chosen. -/
theorem PacketGrowth.condEvent_deficit_le {γ β ν : ℝ} (hG : PacketGrowth γ β)
    {B : ClassBounds} (hB : B.Valid) (hν : 0 < ν) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest,
      T.Valid B γ → T.system.ε < ε₀ →
      ∀ (E : Fin T.system.m → Fin T.labels → Prop) [∀ O j, Decidable (E O j)],
        0 < T.eventProb E → (T.condEvent E).deficit γ β ≤
          (T.deficit γ β + (3 / 2 : ℝ) * Real.log 2 / T.system.ℓ +
            ν * T.system.t) / T.eventProb E := by
  obtain ⟨ε₀, hε₀, hlower⟩ := PacketGrowth.deficit_ge hG hB hν
  refine ⟨ε₀, hε₀, ?_⟩
  intro T hT hε E _ hE
  apply ScoreTest.condEvent_deficit_le hT
    (mul_nonneg hν.le (PacketSystem.t_pos_of_inClass hB hT.1).le) E hE
  intro x hx
  exact hlower _ (ScoreTest.valid_condTag hT _ hx) hε

end Submission.Obl.br3_forced_root_gap_rate_improvement
