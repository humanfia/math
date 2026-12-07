import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation
import Submission.Lib.RankInheritance
import Submission.Lib.NormalizedDilation
import Submission.Obl.E197__full_extension_of_dyadic_samples
import Submission.Obl.E197__realizes_backward_limit_on_retained_phases
import Submission.Obl.E197__realizes_countable_phase_tower
import Submission.Obl.E197__exists_maximal_retained_system.BackwardLimits
import Submission.Obl.E197__exists_maximal_retained_system.Mass
import Submission.Obl.E197__exists_maximal_retained_system.Maximal
import Submission.Obl.E197__exists_maximal_retained_system.Recurrence
import Submission.Obl.E197__exists_maximal_retained_system.Tower

open Filter MeasureTheory Set
open scoped Topology
open Submission.Lib.RankedDilation
open Submission.Lib.NormalizedDilation (descends_trans_of_accumulates factor_comp projectLaw_comp)

namespace Submission.Obl.E197__exists_maximal_retained_system

private theorem exists_initial_full {e : Bool → ℕ → ℕ} (he : AvoidingPartition e) :
    ∃ m : Model, m.Full e := by
  have hzero (γ : ℕ →₀ ℤ) :
      Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ j * ‖characterValue γ 0‖) atTop (𝓝 0) := by
    simp [characterValue, Finsupp.sum]
  obtain ⟨m, _, _, hm, _⟩ := E197.full_extension_of_dyadic_samples e
    (fun j ↦ (2 : ℝ) ^ j) (fun _ ↦ 0) he (fun j ↦ ⟨j, rfl⟩)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)) (fun γ ↦ Or.inl (hzero γ))
  exact ⟨m, hm⟩

private theorem complete_empirical_model {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    {b : Model} (hb : b.Realizes e) (hdyadic : ∀ j, ∃ k : ℕ, b.scale j = (2 : ℝ) ^ k) :
    ∃ (d : Model) (i : ℕ → ℕ), d.Full e ∧ IsFactor d b i ∧ projectLaw i d.law = b.law := by
  classical
  have hreal := hb
  obtain ⟨_, hscale, _, _, _, _, _, _, _, hrates, _, _, _⟩ := hreal
  obtain ⟨d, _, i, hd, _, _, _, hretain⟩ :=
    E197.full_extension_of_dyadic_samples e b.scale b.frequency he hdyadic hscale (fun γ ↦ by
      by_cases hrel : ∀ p ∈ b.group, characterValue γ p = 0
      · exact Or.inl ((hrates γ).1 hrel)
      · push Not at hrel
        exact Or.inr ((hrates γ).2 hrel))
  exact ⟨d, i, hd, hretain b hb rfl rfl⟩

private theorem exists_full_lift {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    {m : Model} (hm : m.Full e) {P : Law} (ha : Accumulates m.law P) :
    ∃ (d : Model) (i : ℕ → ℕ), d.Full e ∧ IsFactor d m i ∧ projectLaw i d.law = P := by
  obtain ⟨N, s, _, hdyadic, hreal⟩ := E197.realizes_backward_limit_on_retained_phases e m P he hm ha
  exact complete_empirical_model he hreal hdyadic

private theorem full_backward_limits {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e) :
    IsCompact (backwardLimits m.law) ∧ (backwardLimits m.law).Nonempty ∧
    (∃ T : backwardLimits m.law ≃ₜ backwardLimits m.law,
      ∀ P, ((T P).val : Measure Entry) = dilate 2 P.val) ∧
    ∀ P ∈ backwardLimits m.law, ∀ Q, Accumulates P Q → Q ∈ backwardLimits m.law := by
  obtain ⟨_, _, _, _, hprob, _, _, _, _, _, hbase, hranks, _⟩ := hm.1
  have : IsProbabilityMeasure m.haar := ⟨hprob⟩
  obtain ⟨hc, T, hf, hb⟩ := Submission.Lib.NormalizedDilation.exists_normalized_dyadic_dynamics m.haar
  exact backwardLimits_of_action hc T hf (fun n P ↦ hb P n) ⟨m.law, hbase, hranks⟩

private theorem common_full_descendant {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    (a : ℕ → Model) (ha : ∀ n, (a n).Full e) (hnext : ∀ n, Descends (a (n + 1)) (a n)) :
    ∃ d : Model, d.Full e ∧ ∀ n, Descends d (a n) := by
  classical
  have : TopologicalSpace.MetrizableSpace Law := instMetrizableSpaceProbabilityMeasure Entry
  choose i hf hacc using hnext
  let K (n : ℕ) := backwardLimits (a n).law
  have hK (n : ℕ) := full_backward_limits (ha n)
  obtain ⟨b, hb, hdyadic, hchain⟩ :=
    E197.realizes_countable_phase_tower e a (towerCoordinates i) K he
      (fun n ↦ ⟨(ha n).1, (ha n).2.2.1⟩) (fun n ↦ (hK n).1.isClosed)
      (fun _ ↦ rfl) (towerCoordinates_add i)
      (towerCoordinates_descend i hf hacc (fun n P Q hP hPQ ↦ (hK n).2.2.2 P hP Q hPQ))
  obtain ⟨d, j, hd, hfactor, hlaw⟩ := complete_empirical_model he hb hdyadic
  refine ⟨d, hd, fun n ↦ ?_⟩
  obtain ⟨k, hk, hmem⟩ := hchain n
  refine ⟨j ∘ k, factor_comp hfactor hk, ?_⟩
  rwa [← projectLaw_comp, hlaw]

end Submission.Obl.E197__exists_maximal_retained_system

open Submission.Obl.E197__exists_maximal_retained_system in
theorem Submission.E197.exists_maximal_retained_system : ∀ (e : Bool → ℕ → ℕ), Submission.Lib.RankedDilation.AvoidingPartition e → ∃ (m : Submission.Lib.RankedDilation.Model) (X : Submission.Lib.RankedDilation.System), Submission.Lib.RankedDilation.Model.Full m e ∧ Submission.Lib.RankedDilation.Model.Maximal m e ∧ Submission.Lib.RankedDilation.System.Retained X m e := by
  intro e he
  have transitive {a b c : Model} (_ha : a.Full e) (_hb : b.Full e) (hc : c.Full e)
      (hab : Descends a b) (hbc : Descends b c) : Descends a c :=
    descends_trans_of_accumulates hab hbc
      (fun P Q hp hq ↦ (full_backward_limits hc).2.2.2 P hp Q hq)
  obtain ⟨m, hm, hmax⟩ := exists_maximal_of_common_descendants (exists_initial_full he)
    @transitive (fun hd hb hdb ↦ stabilityMass_mono hd hb hdb) (common_full_descendant he)
  obtain ⟨hc, hne, ⟨T, hT⟩, _⟩ := full_backward_limits hm
  obtain ⟨X, hsub, hcompact, herg, hstep⟩ := exists_recurrent_laws hc hne T hT
  refine ⟨m, X, hm, hmax, hcompact, herg, fun P ↦ ?_⟩
  have hacc : Accumulates m.law P.val := hsub P.property
  obtain ⟨d, i, hd, hfactor, hlaw⟩ := exists_full_lift he hm hacc
  have hdesc : Descends d m := ⟨i, hfactor, hlaw.symm ▸ hacc⟩
  have hmaxd := maximal_of_descends hm hd hmax hdesc @transitive
    (fun ha hb hab ↦ stabilityMass_mono ha hb hab)
  obtain ⟨_, _, _, _, hprob, _, _, _, _, _, hbase, _, _⟩ := hm.1
  have : IsProbabilityMeasure m.haar := ⟨hprob⟩
  exact ⟨(hstep P).1, (hstep P).2, hacc,
    Submission.Lib.RankInheritance.inherits_univ_of_accumulates hbase hacc,
    d, i, hd, hmaxd, hfactor, hlaw⟩
