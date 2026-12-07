import Mathlib
import Submission.MorseEventDelta
import Submission.RegularSlabSliceDelta

/-!
# Finite chronological induction for the signed delta

The local geometry is isolated in `MorsePosition.EventDeltaCrossings`.
This file performs the remaining finite induction.  Between event brackets the
delta is transported by the regular-slab flow; at a bracket it is transported
by the literal birth/saddle calculation.  Choosing the least remaining event
keeps the recursion independent of any arbitrary enumeration.
-/

noncomputable section

namespace Submission

open Set

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}

namespace SignedFramedLevelCobordism

/-- Regular-slab transport in either chronological order. -/
theorem sliceSign_positiveDelta_eq_of_avoid_between
    (C : SignedFramedLevelCobordism S₀ S₁)
    (P : MorsePosition C.cobordism) {a b : ℝ}
    (ha : sliceRegular C.cobordism.G a)
    (hb : sliceRegular C.cobordism.G b)
    (havoid : ∀ t ∈ P.eventTimes, t ∉ Icc (min a b) (max a b)) :
    (C.sliceSign a ha).positiveDelta = (C.sliceSign b hb).positiveDelta := by
  rcases le_total a b with hab | hba
  · apply C.sliceSign_positiveDelta_eq_of_avoid_eventTimes P hab ha hb
    intro t ht htab
    exact havoid t ht (by
      simpa [min_eq_left hab, max_eq_right hab] using htab)
  · symm
    apply C.sliceSign_positiveDelta_eq_of_avoid_eventTimes P hba hb ha
    intro t ht htba
    exact havoid t ht (by
      simpa [min_eq_right hba, max_eq_left hba] using htba)

end SignedFramedLevelCobordism

namespace MorsePosition

variable {C : SignedFramedLevelCobordism S₀ S₁}

/-- The isolation field of an event comparison also isolates its event time in
the finite chronological schedule. -/
theorem eq_eventTime_of_mem_comparison_interval
    (P : MorsePosition C.cobordism)
    (K : P.EventDeltaCrossings)
    (t : ℝ) (ht : t ∈ P.eventTimes) {u : ℝ}
    (hu : u ∈ P.eventTimes)
    (huI : u ∈ Icc (K t ht).some.before (K t ht).some.after) :
    u = t := by
  let E := (K t ht).some
  let q := P.eventCenter u hu
  have hqcore : q ∈ coreCriticalPoints C.cobordism :=
    P.eventCenter_mem_coreCriticalPoints u hu
  have hqtime : tcoord q ∈ Icc E.before E.after := by
    rw [P.eventCenter_time u hu]
    exact huI
  have hqeq : q = P.eventCenter t ht := by
    exact E.isolates q hqcore.1 hqtime
  calc
    u = tcoord q := (P.eventCenter_time u hu).symm
    _ = tcoord (P.eventCenter t ht) := congrArg tcoord hqeq
    _ = t := P.eventCenter_time t ht

/-- Chronological induction on an explicitly supplied set of remaining event
times.  The hypotheses say that `s` is exactly the part of the global schedule
strictly between the two regular slices. -/
private theorem slice_positiveDelta_eq_of_remainingEvents
    (P : MorsePosition C.cobordism)
    (K : P.EventDeltaCrossings) :
    ∀ (k : ℕ) (s : Finset ℝ) (a b : ℝ),
      s.card = k →
      a < b →
      s ⊆ P.eventTimes →
      (∀ t ∈ s, a < t ∧ t < b) →
      (∀ t ∈ P.eventTimes, t ∈ Icc a b → t ∈ s) →
      (ha : sliceRegular C.cobordism.G a) →
      (hb : sliceRegular C.cobordism.G b) →
      (C.sliceSign a ha).positiveDelta =
        (C.sliceSign b hb).positiveDelta := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro s a b hcard hab hsub hinside hexact ha hb
      by_cases hs : s = ∅
      · subst s
        apply C.sliceSign_positiveDelta_eq_of_avoid_between P ha hb
        intro u hu huI
        have huab : u ∈ Icc a b := by
          simpa [min_eq_left hab.le, max_eq_right hab.le] using huI
        simpa using hexact u hu huab
      · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
        let t := s.min' hsne
        have hts : t ∈ s := Finset.min'_mem s hsne
        have htevent : t ∈ P.eventTimes := hsub hts
        let E := (K t htevent).some
        have htinside : a < t ∧ t < b := hinside t hts
        have hEbefore : E.before < t := by
          calc
            E.before < tcoord (P.eventCenter t htevent) := E.before_lt
            _ = t := P.eventCenter_time t htevent
        have hEafter : t < E.after := by
          calc
            t = tcoord (P.eventCenter t htevent) :=
              (P.eventCenter_time t htevent).symm
            _ < E.after := E.lt_after
        have hleftAvoid :
            ∀ u ∈ P.eventTimes,
              u ∉ Icc (min a E.before) (max a E.before) := by
          intro u hu huI
          rcases le_total a E.before with habe | heba
          · have hua : a ≤ u := by
              have := huI.1
              simpa [min_eq_left habe] using this
            have hube : u ≤ E.before := by
              have := huI.2
              simpa [max_eq_right habe] using this
            have hub : u ≤ b := hube.trans (hEbefore.trans htinside.2).le
            have hus : u ∈ s := hexact u hu ⟨hua, hub⟩
            have htu : t ≤ u := Finset.min'_le s u hus
            linarith [hEbefore]
          · have hueb : E.before ≤ u := by
              have := huI.1
              simpa [min_eq_right heba] using this
            have hua : u ≤ a := by
              have := huI.2
              simpa [max_eq_left heba] using this
            have huInterval : u ∈ Icc E.before E.after :=
              ⟨hueb, hua.trans (htinside.1.trans hEafter).le⟩
            have hut := P.eq_eventTime_of_mem_comparison_interval K
              t htevent hu huInterval
            linarith [hua, htinside.1, hut]
        have hleft :
            (C.sliceSign a ha).positiveDelta =
              (C.sliceSign E.before E.before_regular).positiveDelta :=
          C.sliceSign_positiveDelta_eq_of_avoid_between P ha
            E.before_regular hleftAvoid
        have hlocal :
            (C.sliceSign E.before E.before_regular).positiveDelta =
              (C.sliceSign E.after E.after_regular).positiveDelta :=
          E.delta_eq
        let s' := s.erase t
        by_cases hs' : s' = ∅
        · have hrightAvoid :
              ∀ u ∈ P.eventTimes,
                u ∉ Icc (min E.after b) (max E.after b) := by
            intro u hu huI
            rcases le_total E.after b with heab | hbae
            · have hue : E.after ≤ u := by
                have := huI.1
                simpa [min_eq_left heab] using this
              have hub : u ≤ b := by
                have := huI.2
                simpa [max_eq_right heab] using this
              have hua : a ≤ u :=
                htinside.1.le.trans (hEafter.le.trans hue)
              have hus : u ∈ s := hexact u hu ⟨hua, hub⟩
              have hut : u = t := by
                by_contra hut
                have hu' : u ∈ s' := by
                  exact Finset.mem_erase.mpr ⟨hut, hus⟩
                have : u ∉ s' := by simp [hs']
                exact this hu'
              linarith [hEafter, hue, hut]
            · have hub : b ≤ u := by
                have := huI.1
                simpa [min_eq_right hbae] using this
              have hue : u ≤ E.after := by
                have := huI.2
                simpa [max_eq_left hbae] using this
              have huInterval : u ∈ Icc E.before E.after :=
                ⟨(hEbefore.trans htinside.2).le.trans hub, hue⟩
              have hut := P.eq_eventTime_of_mem_comparison_interval K
                t htevent hu huInterval
              linarith [htinside.2, hub, hut]
          have hright :
              (C.sliceSign E.after E.after_regular).positiveDelta =
                (C.sliceSign b hb).positiveDelta :=
            C.sliceSign_positiveDelta_eq_of_avoid_between P
              E.after_regular hb hrightAvoid
          exact hleft.trans (hlocal.trans hright)
        · have hs'card : s'.card < k := by
            rw [← hcard]
            exact Finset.card_erase_lt_of_mem hts
          have hs'sub : s' ⊆ P.eventTimes := by
            intro u hu
            exact hsub (Finset.mem_of_mem_erase hu)
          have hs'after : ∀ u ∈ s', E.after < u := by
            intro u hu
            have hus : u ∈ s := Finset.mem_of_mem_erase hu
            have hutne : u ≠ t := (Finset.mem_erase.mp hu).1
            have htu : t ≤ u := Finset.min'_le s u hus
            have htult : t < u := lt_of_le_of_ne htu hutne.symm
            by_contra hnot
            have huInterval : u ∈ Icc E.before E.after :=
              ⟨(hEbefore.trans htult).le, le_of_not_gt hnot⟩
            exact hutne (P.eq_eventTime_of_mem_comparison_interval K
              t htevent (hsub hus) huInterval)
          obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs'
          have hafterb : E.after < b :=
            (hs'after u₀ hu₀).trans (hinside u₀
              (Finset.mem_of_mem_erase hu₀)).2
          have hs'inside : ∀ u ∈ s', E.after < u ∧ u < b := by
            intro u hu
            exact ⟨hs'after u hu,
              (hinside u (Finset.mem_of_mem_erase hu)).2⟩
          have hs'exact : ∀ u ∈ P.eventTimes,
              u ∈ Icc E.after b → u ∈ s' := by
            intro u hu huI
            have hua : a ≤ u :=
              htinside.1.le.trans (hEafter.le.trans huI.1)
            have hus : u ∈ s := hexact u hu ⟨hua, huI.2⟩
            have hut : u ≠ t := by
              intro hut
              subst u
              linarith [hEafter, huI.1]
            exact Finset.mem_erase.mpr ⟨hut, hus⟩
          have hright := ih s'.card hs'card s' E.after b rfl hafterb
            hs'sub hs'inside hs'exact E.after_regular hb
          exact hleft.trans (hlocal.trans hright)

/-- A finite family of complete-slice crossings proves endpoint delta
invariance for the whole signed cobordism.  Each crossing may have an arbitrary
unchanged exterior contribution. -/
theorem endpoint_positiveDelta_eq_of_eventCrossings
    (P : MorsePosition C.cobordism)
    (K : P.EventDeltaCrossings) :
    S₀.positiveDelta = S₁.positiveDelta := by
  have h0 : sliceRegular C.cobordism.G 0 :=
    C.cobordism.sliceRegular_of_le_quarter (by norm_num)
  have h1 : sliceRegular C.cobordism.G 1 :=
    C.cobordism.sliceRegular_of_three_quarter_le (by norm_num)
  have heventInside : ∀ t ∈ P.eventTimes, (0 : ℝ) < t ∧ t < 1 := by
    intro t ht
    rw [P.mem_eventTimes_iff] at ht
    obtain ⟨v, hv, hvt⟩ := ht
    have hlower : (1 / 4 : ℝ) < t := by
      by_contra h
      exact hv.1.2
        ((C.cobordism.sliceRegular_of_le_quarter (le_of_not_gt h))
          v hv.1.1 hvt)
    have hupper : t < (3 / 4 : ℝ) := by
      by_contra h
      exact hv.1.2
        ((C.cobordism.sliceRegular_of_three_quarter_le (le_of_not_gt h))
          v hv.1.1 hvt)
    constructor <;> linarith
  have hslices :
      (C.sliceSign 0 h0).positiveDelta = (C.sliceSign 1 h1).positiveDelta := by
    apply slice_positiveDelta_eq_of_remainingEvents P K
      P.eventTimes.card P.eventTimes 0 1 rfl (by norm_num)
      (fun _ h => h) heventInside
    · intro t ht _
      exact ht
  calc
    S₀.positiveDelta = (C.sliceSign 0 h0).positiveDelta :=
      C.sliceSign_zero_positiveDelta.symm
    _ = (C.sliceSign 1 h1).positiveDelta := hslices
    _ = S₁.positiveDelta := C.sliceSign_one_positiveDelta

/-- Compatibility wrapper for the earlier, stronger local-model comparison
API.  Chronological induction itself only consumes the induced complete-slice
crossings. -/
theorem endpoint_positiveDelta_eq_of_eventComparisons
    (P : MorsePosition C.cobordism) (hn : 2 ≤ n)
    (K : P.EventDeltaComparisons hn) :
    S₀.positiveDelta = S₁.positiveDelta :=
  P.endpoint_positiveDelta_eq_of_eventCrossings
    (P.eventDeltaCrossingsOfComparisons hn K)

end MorsePosition

end Submission
