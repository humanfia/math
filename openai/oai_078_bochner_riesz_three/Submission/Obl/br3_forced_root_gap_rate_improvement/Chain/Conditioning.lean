import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.Monotone
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.EventConditioning
import Submission.Obl.br3_forced_root_gap_rate_improvement.SampleBudget

/-!
# Conditioning extended laws: bridges and the weighted tag selection

* `eventMass_eq_eventProb`, `eventMass_tag_eq`: event masses of (site, label) events of an
  extended law are those of its physical table.
* `condition_condition_probability`, `toTest_condition_condition`: conditioning twice is
  conditioning on the conjunction; `eventMass_condition`: conditional masses.
* `condition_tag_toTest`: conditioning on a (site, label) tag gives `ScoreTest.condTag`.
* `exists_good_tag`: **the weighted tag rule** (paper Section 10).  If all tag conditionals
  have deficit at least `-ω`, some tag value has probability at least `1/(2N)` and conditional
  deficit at most `2δ + ω + 3 log N / ℓ`; the number `N` of tags enters only through
  `log N / ℓ`.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open scoped BigOperators
open Submission.Lib.BR3PacketScore
open Submission.Lib.BR3PacketFinite.Information (fiberMass)

section Bridges

variable {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]

theorem eventMass_eq_eventProb {T : ScoreTest} (x : ExtendedLaw T.system T.aperture Ω)
    (hx : x.physicalTable = T.law) (E : Fin T.system.m → Fin T.labels → Prop)
    [∀ O j, Decidable (E O j)] :
    x.eventMass (fun ω => E (x.site ω) (x.label ω)) = T.eventProb E := by
  unfold ExtendedLaw.eventMass ScoreTest.eventProb
  rw [← hx]
  unfold ExtendedLaw.physicalTable
  rw [Submission.Lib.BR3Homogenization.FiniteObservations.table_event]

theorem eventMass_tag_eq {T : ScoreTest} (x : ExtendedLaw T.system T.aperture Ω)
    (hx : x.physicalTable = T.law) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin T.system.m → Fin T.labels → ι) (n : ι) :
    x.eventMass (fun ω => B (x.site ω) (x.label ω) = n) = T.tagProb B n := by
  rw [eventMass_eq_eventProb x hx (fun O j => B O j = n)]
  rfl

theorem eventMass_condition (x : ExtendedLaw S D Ω) (A : Ω → Prop) [DecidablePred A]
    (hA : 0 < x.eventMass A) (B : Ω → Prop) [DecidablePred B] :
    (x.condition A hA).eventMass B = x.eventMass (fun ω => A ω ∧ B ω) / x.eventMass A := by
  unfold ExtendedLaw.eventMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  change (if B ω then (if A ω then x.probability ω / x.eventMass A else 0) else 0) = _
  by_cases hA' : A ω <;> by_cases hB' : B ω <;> simp [hA', hB'] <;> rfl

theorem condition_condition_probability (x : ExtendedLaw S D Ω) (A : Ω → Prop)
    [DecidablePred A] (hA : 0 < x.eventMass A) (B : Ω → Prop) [DecidablePred B]
    (hB : 0 < (x.condition A hA).eventMass B) (hAB : 0 < x.eventMass (fun ω => A ω ∧ B ω)) :
    ((x.condition A hA).condition B hB).probability =
      (x.condition (fun ω => A ω ∧ B ω) hAB).probability := by
  funext ω
  have hm := eventMass_condition x A hA B
  change (if B ω then (if A ω then x.probability ω / x.eventMass A else 0) /
      (x.condition A hA).eventMass B else 0) =
    (if A ω ∧ B ω then x.probability ω / x.eventMass (fun ω => A ω ∧ B ω) else 0)
  rw [hm]
  by_cases hA' : A ω <;> by_cases hB' : B ω <;> simp only [hA', hB', if_true, if_false,
    and_self, and_true, true_and, and_false, false_and, zero_div]
  field_simp

theorem physicalTable_congr (x y : ExtendedLaw S D Ω) (hp : x.probability = y.probability)
    (hs : x.site = y.site) (hl : x.label = y.label) : x.physicalTable = y.physicalTable := by
  unfold ExtendedLaw.physicalTable
  rw [hp, hs, hl]

theorem toTest_condition_condition (x : ExtendedLaw S D Ω) (A : Ω → Prop)
    [DecidablePred A] (hA : 0 < x.eventMass A) (B : Ω → Prop) [DecidablePred B]
    (hB : 0 < (x.condition A hA).eventMass B) (hAB : 0 < x.eventMass (fun ω => A ω ∧ B ω))
    (K : ℝ) :
    ((x.condition A hA).condition B hB).toTest K =
      (x.condition (fun ω => A ω ∧ B ω) hAB).toTest K := by
  unfold ExtendedLaw.toTest
  rw [physicalTable_congr _ _ (condition_condition_probability x A hA B hB hAB) rfl rfl]

theorem fiberMass_scaled_indicator {Ω' S' : Type*} [Fintype Ω'] (p : Ω' → ℝ) (A : Ω' → Prop)
    [DecidablePred A] (c : ℝ) (f : Ω' → S') (s : S') :
    fiberMass (fun ω => if A ω then p ω / c else 0) f s =
      fiberMass (fun ω => if A ω then p ω else 0) f s / c := by
  unfold fiberMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  dsimp only
  by_cases hA : A ω <;> by_cases hf : f ω = s <;> simp [hA, hf]

theorem fiberMass_indicator_of_fiber {Ω' S' : Type*} [Fintype Ω'] (p : Ω' → ℝ) (f : Ω' → S')
    (P : S' → Prop) [DecidablePred P] (s : S') :
    fiberMass (fun ω => if P (f ω) then p ω else 0) f s =
      if P s then fiberMass p f s else 0 := by
  classical
  unfold fiberMass
  by_cases hs : P s
  · rw [if_pos hs]
    apply Finset.sum_congr rfl
    intro ω _
    dsimp only
    by_cases hω : f ω = s
    · rw [if_pos hω, if_pos hω, if_pos (hω ▸ hs)]
    · rw [if_neg hω, if_neg hω]
  · rw [if_neg hs]
    apply Finset.sum_eq_zero
    intro ω _
    dsimp only
    by_cases hω : f ω = s
    · rw [if_pos hω, if_neg (fun h => hs (hω ▸ h))]
    · rw [if_neg hω]

/-- Conditioning on a (site, label) tag is the test's tag conditional. -/
theorem condition_tag_toTest {T : ScoreTest} (x : ExtendedLaw T.system T.aperture Ω)
    (hx : x.physicalTable = T.law) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin T.system.m → Fin T.labels → ι) (n : ι)
    (hA : 0 < x.eventMass (fun ω => B (x.site ω) (x.label ω) = n)) :
    (x.condition _ hA).toTest T.rootBound = T.condTag B n := by
  have hmass' : tagMass T.law B n = x.eventMass (fun ω => B (x.site ω) (x.label ω) = n) :=
    (eventMass_tag_eq x hx B n).symm
  unfold ExtendedLaw.toTest
  show (⟨T.system, T.rootBound, T.labels, (x.condition _ hA).physicalTable, T.aperture⟩ :
    ScoreTest) = { T with law := tagTable T.law B n }
  congr 1
  funext O j
  unfold tagTable
  rw [hmass']
  have hTl : T.law O j = x.physicalTable O j := by rw [hx]
  rw [hTl]
  show fiberMass (fun ω => if B (x.site ω) (x.label ω) = n then
      x.probability ω / x.eventMass (fun ω => B (x.site ω) (x.label ω) = n) else 0)
      (fun ω => (x.site ω, x.label ω)) (O, j) = _
  rw [fiberMass_scaled_indicator]
  have h := fiberMass_indicator_of_fiber x.probability (fun ω => (x.site ω, x.label ω))
    (fun q => B q.1 q.2 = n) (O, j)
  simp only at h
  rw [h]
  split_ifs
  · rfl
  · rw [zero_div]

theorem eventMass_congr (x : ExtendedLaw S D Ω) (A A' : Ω → Prop) [DecidablePred A]
    [DecidablePred A'] (h : ∀ ω, A ω ↔ A' ω) : x.eventMass A = x.eventMass A' := by
  unfold ExtendedLaw.eventMass
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hω : A ω
  · rw [if_pos hω, if_pos ((h ω).mp hω)]
  · rw [if_neg hω, if_neg (fun h' => hω ((h ω).mpr h'))]

/-- Conditioning depends only on the event, not on its decidability instance or form. -/
theorem condition_congr_toTest (x : ExtendedLaw S D Ω) (A A' : Ω → Prop) [DecidablePred A]
    [DecidablePred A'] (h : ∀ ω, A ω ↔ A' ω) (hA : 0 < x.eventMass A)
    (hA' : 0 < x.eventMass A') (K : ℝ) :
    (x.condition A hA).toTest K = (x.condition A' hA').toTest K := by
  have hp : (x.condition A hA).probability = (x.condition A' hA').probability := by
    funext ω
    change (if A ω then x.probability ω / x.eventMass A else 0) =
      (if A' ω then x.probability ω / x.eventMass A' else 0)
    rw [eventMass_congr x A A' h]
    by_cases hω : A ω
    · rw [if_pos hω, if_pos ((h ω).mp hω)]
    · rw [if_neg hω, if_neg (fun h' => hω ((h ω).mpr h'))]
  unfold ExtendedLaw.toTest
  rw [physicalTable_congr (x.condition A hA) (x.condition A' hA') hp rfl rfl]

/-- The tag conditional for any form of the tag event. -/
theorem condition_tag_toTest' {T : ScoreTest} (x : ExtendedLaw T.system T.aperture Ω)
    (hx : x.physicalTable = T.law) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin T.system.m → Fin T.labels → ι) (n : ι) (A : Ω → Prop) [DecidablePred A]
    (hAB : ∀ ω, A ω ↔ B (x.site ω) (x.label ω) = n) (hA : 0 < x.eventMass A) :
    (x.condition A hA).toTest T.rootBound = T.condTag B n := by
  have hA' : 0 < x.eventMass (fun ω => B (x.site ω) (x.label ω) = n) := by
    rw [← eventMass_congr x A _ hAB]; exact hA
  rw [condition_congr_toTest x A _ hAB hA hA' T.rootBound]
  exact condition_tag_toTest x hx B n hA'

end Bridges

/-- **The weighted tag rule.** -/
theorem exists_good_tag {T : ScoreTest} {B' : ClassBounds} {γ β : ℝ} (hT : T.Valid B' γ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (tag : Fin T.system.m → Fin T.labels → ι) {δ ω : ℝ} (hδ : 0 ≤ δ) (hω : 0 < ω)
    (hdef : T.deficit γ β ≤ δ)
    (hall : ∀ j, 0 < T.tagProb tag j → -ω ≤ (T.condTag tag j).deficit γ β) :
    ∃ n, 1 / (2 * (Fintype.card ι : ℝ)) ≤ T.tagProb tag n ∧
      (T.condTag tag n).deficit γ β ≤
        2 * δ + ω + 3 * Real.log (Fintype.card ι) / T.system.ℓ := by
  classical
  have hℓ := PacketSystem.ℓ_pos_of_inClass hT.1
  set L := (3 / 2 : ℝ) * Real.log (Fintype.card ι) / T.system.ℓ with hL
  have hL0 : 0 ≤ L := by
    rw [hL]
    apply div_nonneg _ hℓ.le
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have := Real.log_nonneg this
    positivity
  set c := 2 * δ + ω + 3 * Real.log (Fintype.card ι) / T.system.ℓ with hc
  have hcL : c = 2 * δ + ω + 2 * L := by rw [hc, hL]; ring
  have hcω : 0 < c + ω := by rw [hcL]; linarith
  have hbad := ScoreTest.bad_tag_prob_le hT tag (fun j => c < (T.condTag tag j).deficit γ β)
    hcω hdef hall (fun j hb _ => le_of_lt hb)
  have hhalf : (δ + ω + (3 / 2 : ℝ) * Real.log (Fintype.card ι) / T.system.ℓ) / (c + ω) =
      1 / 2 := by
    rw [div_eq_iff hcω.ne', hcL, ← hL]
    ring
  rw [hhalf] at hbad
  -- the good tags carry at least half of the mass
  have hsum := ScoreTest.sum_tagProb hT tag
  have hgood : (1 / 2 : ℝ) ≤ ∑ j, if c < (T.condTag tag j).deficit γ β then 0
      else T.tagProb tag j := by
    have h1 : (∑ j, T.tagProb tag j) = (∑ j, if c < (T.condTag tag j).deficit γ β then
        T.tagProb tag j else 0) + ∑ j, if c < (T.condTag tag j).deficit γ β then 0
        else T.tagProb tag j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    linarith
  by_contra hcon
  push Not at hcon
  have hlt : (∑ j, if c < (T.condTag tag j).deficit γ β then 0 else T.tagProb tag j) <
      ∑ _j : ι, 1 / (2 * (Fintype.card ι : ℝ)) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro j _
    by_cases hb : c < (T.condTag tag j).deficit γ β
    · rw [if_pos hb]
      have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
      positivity
    · rw [if_neg hb]
      by_contra hge
      push Not at hge
      exact hb (hcon j hge)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have : (Fintype.card ι : ℝ) * (1 / (2 * (Fintype.card ι : ℝ))) = 1 / 2 := by
    field_simp
  linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
