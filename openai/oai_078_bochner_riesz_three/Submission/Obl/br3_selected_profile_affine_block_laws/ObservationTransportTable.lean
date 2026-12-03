/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ObservationTransportTable.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ObservationTransportTable.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/ObservationTransportTable.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Lib.BR3PacketScore.Pushforward
import Submission.Lib.BR3PacketAssembly.TransportInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Lib.BR3PacketFinite.Information
  (entropy conditional mutualInformation tableMeasure mutual_product_table_eq)
open Submission.Lib.BR3PacketScore (pushTable pushTable_nonneg pushTable_sum entropy_comp_push conditional_comp_push)

variable {Ω I G C : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype G] [DecidableEq G] [MeasurableSpace G] [MeasurableSingletonClass G]
  [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]

open scoped Classical

/-- Push the current law onto its original particle and observation labels. -/
noncomputable def observationTransportTable (p : Ω → ℝ) (particle : Ω → I) (obs : Ω → G) : I → G → ℝ :=
  fun i g => pushTable p (fun ω => (particle ω, obs ω)) (i, g)

lemma observationTransportTable_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (particle : Ω → I) (obs : Ω → G) : ∀ i g, 0 ≤ observationTransportTable p particle obs i g :=
  fun i g => pushTable_nonneg hp _ (i, g)

lemma observationTransportTable_pos_iff (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (particle : Ω → I) (obs : Ω → G) (i : I) (g : G) :
    0 < observationTransportTable p particle obs i g ↔
      ∃ ω, 0 < p ω ∧ particle ω = i ∧ obs ω = g := by
  unfold observationTransportTable pushTable
  constructor
  · intro h
    obtain ⟨ω, _, hω⟩ := (sum_pos_iff_of_nonneg (fun ω _ => ite_nonneg (hp ω) le_rfl)).mp h
    by_cases hh : (particle ω, obs ω) = (i, g)
    · exact ⟨ω, by simpa only [ite_eq_left hh] using hω, (Prod.mk.inj hh).1, (Prod.mk.inj hh).2⟩
    · simp only [ite_eq_right hh] at hω
      exact False.elim ((lt_self_iff_false 0).mp hω)
  · rintro ⟨ω, hω, ht, hg⟩
    have hh := single_le_sum (s := univ)
      (f := fun v => if (particle v, obs v) = (i, g) then p v else 0)
      (fun v _ => ite_nonneg (hp v) le_rfl) (mem_univ ω)
    exact hω.trans_le (by simpa only [ht, hg, ite_true] using hh)

lemma observationTransportTable_prob (p : Ω → ℝ) (hp1 : ∑ ω, p ω = 1)
    (particle : Ω → I) (obs : Ω → G) : (∑ i, ∑ g, observationTransportTable p particle obs i g) = 1 := by
  change (∑ i, ∑ g, pushTable p (fun ω => (particle ω, obs ω)) (i, g)) = 1
  rw [← Fintype.sum_prod_type, pushTable_sum, hp1]

lemma observationTransportTable_row (p : Ω → ℝ) (particle : Ω → I) (obs : Ω → G) (i : I) :
    (∑ g, observationTransportTable p particle obs i g) = fiberMass p particle i := by
  unfold observationTransportTable pushTable fiberMass
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  by_cases hi : particle ω = i
  · simp only [Prod.mk.injEq, hi, true_and, ite_eq_left hi]
    exact Fintype.sum_ite_eq (obs ω) (fun _ => p ω)
  · simp only [Prod.mk.injEq, hi, false_and, ite_false, sum_const_zero]

lemma observationTransportTable_weight (p : Ω → ℝ) (particle : Ω → I) (obs : Ω → G) (w : G → ℝ) :
    (∑ i, ∑ g, observationTransportTable p particle obs i g * w g) = ∑ ω, p ω * w (obs ω) := by
  change (∑ i, ∑ g, pushTable p (fun ω => (particle ω, obs ω)) (i, g) * w g) = _
  rw [← Fintype.sum_prod_type (fun x : I × G =>
    pushTable p (fun ω => (particle ω, obs ω)) x * w x.2)]
  unfold pushTable
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  exact Fintype.sum_ite_eq (particle ω, obs ω) (fun q => p ω * w q.2)

/-- The concrete pushed table has the information/time score on the original
current law, including all repeated real-valued time fibers. -/
theorem observationTransportTable_score (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (particle : Ω → I) (obs : Ω → G) (timeCode : G → C) (time : C → ℝ)
    (htime : Function.Injective time) (ρ : ℝ) (w : G → ℝ) :
    let q := observationTransportTable p particle obs
    transportScore ρ w q (fun i => ∑ g, q i g) (time ∘ timeCode) =
      (∑ ω, p ω * w (obs ω)) - mutualInformation (tableMeasure p) particle obs / Real.log (1 / ρ) +
        2 * conditional (tableMeasure p) (fun ω => timeCode (obs ω)) particle / Real.log (1 / ρ) := by
  let q := observationTransportTable p particle obs
  have hq := observationTransportTable_nonneg p hp particle obs
  have hq1 := observationTransportTable_prob p hp1 particle obs
  have hinfo : tableInformation q = mutualInformation (tableMeasure (fun x : I × G => q x.1 x.2)) Prod.fst Prod.snd := by
    rw [tableInformation_eq_sum q hq]
    exact (mutual_product_table_eq q hq hq1).symm
  have hcond := Submission.Lib.BR3PacketAssembly.Information.conditional_time_of_product_table q hq hq1 timeCode
  have hlog : (∑ i, ∑ g, q i g * Real.log (fiberMass (q i) timeCode (timeCode g) / ∑ k, q i k)) =
      -conditional (tableMeasure (fun x : I × G => q x.1 x.2)) (fun x => timeCode x.2) Prod.fst := by
    simpa only [neg_neg] using (congrArg Neg.neg hcond).symm
  have hinfo' : mutualInformation (tableMeasure p) particle obs =
      mutualInformation (tableMeasure (fun x : I × G => q x.1 x.2)) Prod.fst Prod.snd := by
    have hT := entropy_comp_push p hp (fun ω => (particle ω, obs ω))
      (Prod.fst : I × G → I) Measurable.of_discrete
    have hG := entropy_comp_push p hp (fun ω => (particle ω, obs ω))
      (Prod.snd : I × G → G) Measurable.of_discrete
    have hTG := entropy_comp_push p hp (fun ω => (particle ω, obs ω))
      (fun x : I × G => (x.1, x.2)) Measurable.of_discrete
    unfold mutualInformation
    rw [hT, hG, hTG]
    rfl
  have hcond' : conditional (tableMeasure p) (fun ω => timeCode (obs ω)) particle =
      conditional (tableMeasure (fun x : I × G => q x.1 x.2)) (fun x => timeCode x.2) Prod.fst :=
    conditional_comp_push p hp (fun ω => (particle ω, obs ω))
      (fun x : I × G => timeCode x.2) Prod.fst Measurable.of_discrete Measurable.of_discrete
  change transportScore ρ w q (fun i => ∑ g, q i g) (time ∘ timeCode) = _
  rw [Submission.Lib.BR3PacketAssembly.Information.transportScore_time_comp_injective
    q (fun i => ∑ g, q i g) ρ w timeCode time htime]
  unfold transportScore
  rw [hinfo, hlog, ← hinfo', ← hcond', observationTransportTable_weight]
  ring

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
