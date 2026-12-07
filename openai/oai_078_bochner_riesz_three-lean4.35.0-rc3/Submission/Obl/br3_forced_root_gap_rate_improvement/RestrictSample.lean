-- Adapted from this LOT tree, obligation o150, session x0544, commit 43511db72865da7b7219e15c7661ebfd7c7abfcf
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/RestrictSample.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.PhysicalFloor
import Submission.Obl.br3_forced_root_gap_rate_improvement.ExtendedLaw

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

namespace ExtendedLaw

variable {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]

/-- Restrict physical observations on the full old sample carrier.
Only the site coordinates change; every incoming stochastic label stays. -/
theorem exists_restrictObservations (x : ExtendedLaw S D Ω)
    {m : ℕ} (f : Fin m → Fin S.m) (hf : Function.Injective f)
    (hsupport : ∀ ω, 0 < x.probability ω → x.site ω ∈ Set.range f) :
    ∃ y : ExtendedLaw (Cut.PacketSystem.restrictObservations S f) D Ω,
      y.probability = x.probability ∧ y.label = x.label ∧
      (∀ ω, 0 < x.probability ω → f (y.site ω) = x.site ω) ∧
      y.physicalTable = fun O a => x.physicalTable (f O) a := by
  classical
  have hsum : 0 < ∑ ω, x.probability ω := by rw [x.total]; norm_num
  obtain ⟨ω₀, -, hω₀⟩ := (Finset.sum_pos_iff_of_nonneg (fun ω _ => x.nonneg ω)).mp hsum
  let site : Ω → Fin m := fun ω => if hp : 0 < x.probability ω then
    Classical.choose (hsupport ω hp) else Classical.choose (hsupport ω₀ hω₀)
  have hsite (ω : Ω) (hp : 0 < x.probability ω) : f (site ω) = x.site ω := by
    simp only [site, dite_eq_left hp]
    exact Classical.choose_spec (hsupport ω hp)
  let y : ExtendedLaw (Cut.PacketSystem.restrictObservations S f) D Ω := {
    probability := x.probability
    site := site
    label := x.label
    nonneg := x.nonneg
    total := x.total
    support := fun ω hp => by
      change S.Admissible (D (x.label ω)) ∧ S.Compat (f (site ω)) (D (x.label ω)) ∧
        0 < S.mass (f (site ω))
      rw [hsite ω hp]
      exact x.support ω hp }
  refine ⟨y, rfl, rfl, hsite, ?_⟩
  funext O a
  change Fin m at O
  unfold physicalTable Submission.Lib.BR3Homogenization.FiniteObservations.table
    Submission.Lib.BR3PacketFinite.Information.fiberMass
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hz : x.probability ω = 0
  · simp only [y, hz, ite_self]
  have hp : 0 < x.probability ω := lt_of_le_of_ne (x.nonneg ω) (Ne.symm hz)
  have he : site ω = O ↔ x.site ω = f O :=
    ⟨fun ho => by rw [← hsite ω hp, ho], fun ho => hf ((hsite ω hp).trans ho)⟩
  dsimp only [y]
  by_cases hL : (site ω, x.label ω) = (O, a)
  · have hlabel : x.label ω = a := congrArg (fun z : Fin m × Fin k => z.2) hL
    have hR : (x.site ω, x.label ω) = (f O, a) :=
      Prod.ext (he.mp (congrArg Prod.fst hL)) hlabel
    simp only [if_pos hL, if_pos hR]
    split_ifs with hactual
    · rfl
    · exact (hactual hL).elim
  · have hR : (x.site ω, x.label ω) ≠ (f O, a) := by
      intro hR
      have hlabel : x.label ω = a := congrArg (fun z : Fin S.m × Fin k => z.2) hR
      exact hL (Prod.ext (he.mpr (congrArg Prod.fst hR)) hlabel)
    simp only [if_neg hL, if_neg hR]
    split_ifs with hactual
    · exact (hL hactual).elim
    · rfl

/-- On the physical output floor the full sample law descends to the
actual finite floor subsystem, with exactly its pulled-back physical table. -/
theorem exists_restrictPhysicalFloor (x : ExtendedLaw S D Ω) (B : ClassBounds)
    (hfloor : ∀ ω, 0 < x.probability ω →
      S.ε ^ (4 * B.Hhi + 2) * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass (x.site ω)) :
    ∃ y : ExtendedLaw (Cut.PacketSystem.fiberSystem S (physicalFloorTag S B) true) D Ω,
      y.probability = x.probability ∧ y.label = x.label ∧
      (∀ ω, 0 < x.probability ω →
        Cut.fiberObservation (physicalFloorTag S B) true (y.site ω) = x.site ω) ∧
      y.physicalTable = fun O a => x.physicalTable
        (Cut.fiberObservation (physicalFloorTag S B) true O) a := by
  classical
  apply x.exists_restrictObservations _ (Cut.fiberObservation_injective _ _)
  intro ω hω
  apply (Cut.mem_range_fiberObservation_iff _ _ _).mpr
  simpa only [physicalFloorTag, decide_eq_true_eq] using hfloor ω hω

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
