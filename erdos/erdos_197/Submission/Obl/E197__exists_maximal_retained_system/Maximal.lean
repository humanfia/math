import Submission.Lib.RankedDilation

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Submission.Obl.E197__exists_maximal_retained_system

open Submission.Lib.RankedDilation

/-- A chain ordered by strict improvement has a countable cofinal subchain, since the
stability masses lie in the extended nonnegative reals. -/
theorem exists_maximal_of_common_descendants {e : Bool → ℕ → ℕ}
    (initial : ∃ m : Model, m.Full e)
    (transitive : ∀ {a b c : Model}, a.Full e → b.Full e → c.Full e →
      Descends a b → Descends b c → Descends a c)
    (monotoneMass : ∀ {a b : Model}, a.Full e → b.Full e → Descends a b →
      b.stabilityMass ≤ a.stabilityMass)
    (bound : ∀ chain : ℕ → Model, (∀ n, (chain n).Full e) →
      (∀ n, Descends (chain (n + 1)) (chain n)) →
      ∃ d : Model, d.Full e ∧ ∀ n, Descends d (chain n)) :
    ∃ m : Model, m.Full e ∧ m.Maximal e := by
  classical
  let F := {m : Model // m.Full e}
  let mass : F → ℝ≥0∞ := fun m ↦ m.val.stabilityMass
  let R (a b : F) := a = b ∨ Descends b.val a.val ∧ mass a < mass b
  have htrans {a b c : F} : R a b → R b c → R a c := by
    rintro (rfl | ⟨hba, hab⟩) hbc
    · exact hbc
    rcases hbc with rfl | ⟨hcb, hlt⟩
    · exact Or.inr ⟨hba, hab⟩
    exact Or.inr ⟨transitive c.property b.property a.property hcb hba, hab.trans hlt⟩
  have : Nonempty F := ⟨⟨initial.choose, initial.choose_spec⟩⟩
  suffices ∃ m : F, ∀ a, R m a → R a m by
    obtain ⟨m, hm⟩ := this
    refine ⟨m.val, m.property, fun d hd hdm ↦ le_of_not_gt fun hlt ↦ ?_⟩
    rcases hm ⟨d, hd⟩ (Or.inr ⟨hdm, hlt⟩) with heq | ⟨_, hrev⟩
    · exact hlt.ne (congrArg mass heq).symm
    · exact hlt.asymm hrev
  apply exists_maximal_of_nonempty_chains_bounded _ @htrans
  intro s hs hne
  have relate {a b : F} (ha : a ∈ s) (hb : b ∈ s) (hlt : mass a < mass b) :
      Descends b.val a.val := by
    have hne' : a ≠ b := fun heq ↦ hlt.ne (congrArg mass heq)
    rcases hs ha hb hne' with (heq | h) | (heq | h)
    · exact (hne' heq).elim
    · exact h.1
    · exact (hne' heq.symm).elim
    · exact (hlt.asymm h.2).elim
  let u := mass '' s
  by_cases htop : sSup u ∈ u
  · obtain ⟨b, hb, heq⟩ := htop
    refine ⟨b, fun a ha ↦ ?_⟩
    by_cases hab : a = b
    · exact Or.inl hab
    rcases hs ha hb hab with h | (h | ⟨_, hlt⟩)
    · exact h
    · exact Or.inl h.symm
    · exact (hlt.not_ge (heq ▸ le_sSup (show mass a ∈ u from mem_image_of_mem mass ha))).elim
  obtain ⟨v, hv, hvlt, hvlim, hvmem⟩ :=
    (isLUB_sSup u).exists_seq_strictMono_tendsto_of_notMem htop (hne.image mass)
  choose chain hchain heq using hvmem
  obtain ⟨d, hd, hdc⟩ := bound (fun n ↦ (chain n).val) (fun n ↦ (chain n).property)
    (fun n ↦ relate (hchain n) (hchain (n+1)) (by
      rw [heq, heq]
      exact hv (Nat.lt_succ_self n)))
  refine ⟨⟨d, hd⟩, fun a ha ↦ Or.inr ?_⟩
  have halt : mass a < sSup u :=
    (le_sSup (mem_image_of_mem mass ha)).lt_of_ne (fun h ↦ htop (h ▸ mem_image_of_mem mass ha))
  obtain ⟨n, hn⟩ := (hvlim.eventually (lt_mem_nhds halt)).exists
  have hlt : mass a < mass (chain n) := (heq n).symm ▸ hn
  exact ⟨transitive hd (chain n).property a.property (hdc n) (relate ha (hchain n) hlt),
    hlt.trans_le (monotoneMass hd (chain n).property (hdc n))⟩

theorem maximal_of_descends {e : Bool → ℕ → ℕ} {m d : Model}
    (hm : m.Full e) (hd : d.Full e) (hmax : m.Maximal e) (hdesc : Descends d m)
    (transitive : ∀ {a b c : Model}, a.Full e → b.Full e → c.Full e →
      Descends a b → Descends b c → Descends a c)
    (monotoneMass : ∀ {a b : Model}, a.Full e → b.Full e → Descends a b →
      b.stabilityMass ≤ a.stabilityMass) : d.Maximal e :=
  fun a ha had ↦ (hmax a ha (transitive ha hd hm had hdesc)).trans (monotoneMass hd hm hdesc)

end Submission.Obl.E197__exists_maximal_retained_system
