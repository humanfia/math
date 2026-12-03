import Submission.Obl.br3_critical_packet_forced_root_reduction.ExtendedLaw

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

namespace ExtendedLaw

variable {S : PacketSystem} {n : ℕ} {D : Fin n → Aperture}
  {Ω : Type*} [Fintype Ω]

theorem ext_law {x y : ExtendedLaw S D Ω}
    (hp : x.probability = y.probability) (hs : x.site = y.site) (hl : x.label = y.label) :
    x = y := by
  cases x
  cases y
  cases hp
  cases hs
  cases hl
  rfl

/-- The conditional mass of a second event is the normalized mass of
the intersection in the original full sample. -/
theorem condition_eventMass (x : ExtendedLaw S D Ω)
    (A B : Ω → Prop) [DecidablePred A] [DecidablePred B]
    (hA : 0 < x.eventMass A) :
    (x.condition A hA).eventMass B = x.eventMass (fun ω => A ω ∧ B ω) / x.eventMass A := by
  classical
  unfold eventMass condition
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases ha : A ω <;> by_cases hb : B ω <;> simp [ha, hb, eventMass]

/-- Successive conditioning and direct intersection conditioning are
exactly the same law on the old physical and auxiliary sample carrier. -/
theorem condition_inter (x : ExtendedLaw S D Ω)
    (A B : Ω → Prop) [DecidablePred A] [DecidablePred B]
    (hA : 0 < x.eventMass A)
    (hB : 0 < (x.condition A hA).eventMass B)
    (hAB : 0 < x.eventMass (fun ω => A ω ∧ B ω)) :
    (x.condition A hA).condition B hB = x.condition (fun ω => A ω ∧ B ω) hAB := by
  classical
  refine ext_law (x := (x.condition A hA).condition B hB)
    (y := x.condition (fun ω => A ω ∧ B ω) hAB) ?_ rfl rfl
  funext ω
  change (if B ω then (if A ω then x.probability ω / x.eventMass A else 0) /
    (x.condition A hA).eventMass B else 0) =
    if A ω ∧ B ω then x.probability ω / x.eventMass (fun ω => A ω ∧ B ω) else 0
  rw [x.condition_eventMass A B hA]
  by_cases ha : A ω <;> by_cases hb : B ω <;> simp only [ha, hb, and_self, and_false,
    false_and, ite_true, ite_false, zero_div]
  field_simp

end ExtendedLaw

end Submission.Obl.br3_critical_packet_forced_root_reduction
