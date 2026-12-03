import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.UniformComposition
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.CompositionDeficits
import Submission.Obl.br3_critical_packet_forced_root_reduction.SampleBudget

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cut

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

/-- Restrict the actual current law to its good cap-bin event BEFORE
forming the exact isotropic earlier law. Neither cap maxima nor bad-event
scores are averaged against an uncontrolled outer bound. -/
theorem isotropic_replacement_on_current_event
    {S : PacketSystem} {B B' Bₑ : ClassBounds} {k : ℕ} {D : Fin k → Aperture}
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (x : ExtendedLaw S D Ω) (K : ℝ) {γ β r err η ν ζ δ : ℝ}
    (hS : S.InClass B) (hr : 0 ≤ r) (hrt : r ≤ S.t)
    (A : CompositionData (x.toTest K))
    (hrel : A.IsRel γ B' Bₑ (S.t - r) 0 err)
    (hcond : ConditionableComposition γ B' Bₑ r 0 err x K A)
    (hbefore : A.Kstar 0 ≤ K + β * r + 2 * err)
    (hνd : ν * (S.t - r) ≤ err)
    (hlocal : ∀ U : ScoreTest, U.Valid B' γ → U.system.ε = S.ε →
      U.system.t = S.t - r → U.nscore γ ≤ U.rootBound + (β + ν) * (S.t - r))
    (hcap : ∀ j, 0 < A.p j → (A.loc j).deficit γ β ≤ η * (S.t - r) →
      A.g j ≤ S.HP - r + ζ)
    (hθ : 0 < η * (S.t - r) + err)
    (hbadBudget : (x.toTest K).deficit γ β + 5 * err ≤ (η * (S.t - r) + err) / 2)
    (hδ : 0 ≤ δ)
    (hconditional : ∀ (event : Ω → Prop) [DecidablePred event]
      (hevent : 0 < x.eventMass event),
      ((x.condition event hevent).toTest K).deficit γ β ≤
        (((x.toTest K).deficit γ β + (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t) /
          x.eventMass event))
    (hconditionalBudget : (x.toTest K).deficit γ β +
      (3 / 2 : ℝ) * Real.log 2 / S.ℓ + ν * S.t ≤ δ) :
    ∃ U : ScoreTest, U.Valid Bₑ γ ∧ PacketSystem.SameInput S U.system ∧
      U.system.t = r ∧ U.rootBound = K ∧
      (∀ O a, 0 < U.law O a →
        (U.aperture a).b = (S.HP - r) / 2 ∧ (U.aperture a).a = (S.HP - r) / 2) ∧
      U.deficit γ β ≤ 2 * δ + ν * (S.t - r) + 3 * err + ζ / 2 := by
  classical
  have hell : 0 < S.ℓ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  let good := fun j : Fin A.nJ => A.g j ≤ S.HP - r + ζ
  have hlocal' (j : Fin A.nJ) (hj : 0 < A.p j) :
      (A.loc j).nscore γ ≤ (A.loc j).rootBound + β * (S.t - r) + err := by
    obtain ⟨hv, ht, hε, -⟩ := hrel.1.2.2.1 j hj
    have hh := hlocal (A.loc j) hv hε ht
    nlinarith only [hh, hνd]
  have hbefore' : A.Kstar 0 ≤ K + β * (S.t - (S.t - r)) + 2 * err := by
    convert hbefore using 1 <;> ring
  have hbad : (∑ j, if ¬ good j then A.p j else 0) ≤ (1 / 2 : ℝ) := by
    have hh := A.bad_localizer_mass_le hell hrel.1 hbefore' hlocal' hθ (fun j => ¬ good j)
      (fun j hj hbad => by
        by_contra hn
        exact hbad (hcap j hj (le_of_not_gt hn)))
    exact hh.trans ((div_le_iff₀ hθ).mpr (by linarith only [hbadBudget]))
  have hsplit : (∑ j, if good j then A.p j else 0) +
      (∑ j, if ¬ good j then A.p j else 0) = 1 := by
    rw [← hrel.1.2.1, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : good j <;> simp [hj]
  obtain ⟨t, hptag, hrestrict⟩ := hcond
  let event := fun ω => good (t ω)
  have hmass : x.eventMass event = ∑ j, if good j then A.p j else 0 := by
    have hh := fiber_sum_mul x.probability t (fun j => if good j then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero] at hh
    simp_rw [← hptag] at hh
    exact hh.symm
  have hhalf : (1 / 2 : ℝ) ≤ x.eventMass event := by rw [hmass]; linarith
  have hevent : 0 < x.eventMass event := lt_of_lt_of_le (by norm_num) hhalf
  obtain ⟨A', hrel', hiso', -, -, e, he⟩ := hrestrict good hevent
  have hlocal'' (j : Fin A'.nJ) (hj : 0 < A'.p j) :
      (A'.loc j).nscore γ ≤ (A'.loc j).rootBound + (β + ν) * (S.t - r) := by
    obtain ⟨hv, ht, hε, -⟩ := hrel'.1.2.2.1 j hj
    exact hlocal (A'.loc j) hv hε ht
  have hcap' (j : Fin A'.nJ) (hj : 0 < A'.p j) :
      A'.g j ≤ S.HP - (S.t - (S.t - r)) + ζ := by
    obtain ⟨hg, hgeq⟩ := he j hj
    have hrid : S.t - (S.t - r) = r := by ring
    rw [hrid, hgeq]
    exact hg
  obtain ⟨U, hU, hsame, ht, hK, hshape, hdef⟩ :=
    A'.isotropic_earlier_deficit_le hrel' hiso' hlocal'' hcap'
  have hdefgood : ((x.condition event hevent).toTest K).deficit γ β ≤ 2 * δ := by
    refine (hconditional event hevent).trans ?_
    apply (div_le_iff₀ hevent).mpr
    nlinarith only [hconditionalBudget, hhalf, hδ]
  have hrid : S.t - (S.t - r) = r := by ring
  refine ⟨U, hU, hsame, ?_, hK, ?_, ?_⟩
  · change U.system.t = S.t - (S.t - r) at ht
    rwa [hrid] at ht
  · intro O a ha
    have hh := hshape O a ha
    change (U.aperture a).b = (S.HP - (S.t - (S.t - r))) / 2 ∧
      (U.aperture a).a = (S.HP - (S.t - (S.t - r))) / 2 at hh
    rwa [hrid] at hh
  · linarith

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
