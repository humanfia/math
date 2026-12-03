import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation
import Submission.Lib.RankInheritance
import Submission.Lib.LinkedPhaseSections
import Submission.Obl.E197__exists_full_descendant
import Submission.Obl.E197__full_phases_linked_at_origin
import Submission.Obl.E197__exists_ordinary_common_rank_of_null_joint_pullback
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues

open MeasureTheory Set
open Submission.Lib.RankedDilation Submission.Lib.RankInheritance
open Submission.Lib.LinkedPhaseSections

namespace Submission.Obl.E197__maximal_origin_and_joint_stability

private theorem mem_joint {S : Bool → Set Phase} {p : Phase} {c : Bool}
    (hc : p ∈ S c) (hd : p ∈ S (!c)) : p ∈ S false ∩ S true := by
  cases c
  · exact ⟨hc, hd⟩
  · exact ⟨hd, hc⟩

/-- A residue set with zero joint mass cannot carry the ordinary common-rank set
produced by angular reflection. The two anchor phases can be chosen to satisfy all
countably many origin-band tests simultaneously. -/
private theorem joint_density_pos {e : Bool → ℕ → ℕ} {m : Model}
    (he : AvoidingPartition e) (hm : m.Full e)
    (origin : ∀ b : ℚ, 0 < b → Inherits m.law m.law m.haar (Ioo 0 (b : ℝ)))
    {G : Set Phase} (hG : ∀ᵐ p ∂m.haar, p ∈ G)
    (linked : ∀ v ∈ G, ∀ w ∈ G, LinkedAtOrigin m v w) :
    let J := stable m.law m.haar false univ ∩ stable m.law m.haar true univ
    let ν := Measure.map (project m.ordinaryCoordinate) (m.haar.restrict J)
    ∀ᵐ s ∂m.ordinaryHaar, 0 < ν.rnDeriv m.ordinaryHaar s := by
  obtain ⟨_, _, _, _, hprob, _, _, _, _, _, hbase, _, _⟩ := hm.1
  let : IsProbabilityMeasure m.haar := ⟨hprob⟩
  let π := project m.ordinaryCoordinate
  have hπ : MeasurePreserving π m.haar m.ordinaryHaar := ⟨measurable_project _, rfl⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map π
  let J := stable m.law m.haar false univ ∩ stable m.law m.haar true univ
  let ν := Measure.map π (m.haar.restrict J)
  let A := {s | ν.rnDeriv m.ordinaryHaar s = 0}
  have hA : MeasurableSet A := (Measure.measurable_rnDeriv _ _) (measurableSet_singleton 0)
  have hdom : ν ≤ m.ordinaryHaar := Measure.map_mono Measure.restrict_le_self hπ.measurable
  let : IsFiniteMeasure ν := isFiniteMeasure_of_le m.ordinaryHaar hdom
  suffices m.ordinaryHaar A = 0 from
    (measure_eq_zero_iff_ae_notMem.mp this).mono fun _ h ↦ pos_iff_ne_zero.mpr h
  by_contra hpos
  have hzero : ν A = 0 := measure_eq_zero_iff_ae_notMem.mpr
    ((Measure.rnDeriv_pos hdom.absolutelyContinuous).mono fun _ h ↦ h.ne')
  have hnull : m.haar ((π ⁻¹' A) ∩ J) = 0 := by
    change (Measure.map π (m.haar.restrict J)) A = 0 at hzero
    rwa [Measure.map_apply hπ.measurable hA, Measure.restrict_apply (hπ.measurable hA)] at hzero
  obtain ⟨c, hBpos⟩ := E197.exists_ordinary_common_rank_of_null_joint_pullback
    e m he hm origin G hG linked A hA (pos_iff_ne_zero.mpr hpos) hnull
  let B := A ∩ common (projectLaw m.ordinaryCoordinate m.law) m.ordinaryHaar c univ
  have hB : MeasurableSet B := hA.inter measurableSet_common
  have hpull := (pullback_domains (phase_marginal_of_base hbase) hπ c univ MeasurableSet.univ).2
  have hbands : ∀ᵐ p ∂m.haar, ∀ b : ℚ, 0 < b →
      p ∈ stable m.law m.haar (!c) (Ioo 0 (b : ℝ)) → p ∈ stable m.law m.haar (!c) univ := by
    refine ae_all_iff.mpr fun b ↦ ?_
    by_cases hb : 0 < b
    · exact ((origin b hb) (!c)).mono fun _ h _ ↦ h.2
    · exact ae_of_all _ fun _ h ↦ (hb h).elim
  let T := {p ∈ G | π p ∈ B → ∀ b : ℚ, 0 < b → p ∉ stable m.law m.haar (!c) (Ioo 0 (b : ℝ))}
  have hT : ∀ᵐ p ∂m.haar, p ∈ T := by
    filter_upwards [hG, hpull, hbands, measure_eq_zero_iff_ae_notMem.mp hnull]
      with p hp hc hd hj
    refine ⟨hp, fun hpB b hb hband ↦ hj ⟨hpB.1, ?_⟩⟩
    exact mem_joint (S := fun k ↦ stable m.law m.haar k univ)
      (hc (Or.inr hpB.2)) (hd b hb hband)
  obtain ⟨v, hv, w, hw, hvB, hwB, hweights⟩ := E197.exists_doubled_weight_bound_on_common_residues
    e m he hm c B hB hBpos inter_subset_right T hT
  obtain ⟨b, hb, hvBand | hwBand⟩ := linked v hv.1 w hw.1 c c 2 (by norm_num) hweights
  · exact hv.2 hvB b hb hvBand
  · exact hw.2 hwB b hb hwBand

end Submission.Obl.E197__maximal_origin_and_joint_stability

theorem Submission.E197.maximal_origin_and_joint_stability : ∀ (e : Bool → ℕ → ℕ) (m : Submission.Lib.RankedDilation.Model), Submission.Lib.RankedDilation.AvoidingPartition e → Submission.Lib.RankedDilation.Model.Full m e → Submission.Lib.RankedDilation.Model.Maximal m e → Submission.Lib.RankedDilation.Model.Regular m := by
  intro e m he hm hmax
  obtain ⟨d, hd, hdesc⟩ := exists_full_descendant e m he hm
  have origin (b : ℚ) (hb : 0 < b) : Inherits m.law m.law m.haar (Ioo 0 (b : ℝ)) :=
    maximal_inherits_initial hm hd hmax hdesc (by exact_mod_cast hb)
  obtain ⟨G, hG, linked⟩ := full_phases_linked_at_origin e m he hm
  exact ⟨origin, Obl.E197__maximal_origin_and_joint_stability.joint_density_pos he hm origin hG linked⟩
