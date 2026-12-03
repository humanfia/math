import Submission.Lib.NormalizedDilation
import Submission.Obl.E197__realizes_backward_limit_on_retained_phases

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Submission.Obl.E197__exists_full_descendant

open Lib.RankedDilation Lib.NormalizedDilation

/-- Compactness of the normalized laws gives a limit of inverse dyadic dilates
of the specified model. -/
theorem exists_accumulation {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e) :
    ∃ P, Accumulates m.law P := by
  obtain ⟨_, _, _, _, hmass, _, _, _, _, _, hbase, hcol, _⟩ := hm
  let : IsProbabilityMeasure m.haar := ⟨hmass⟩
  let : MetrizableSpace Law := instMetrizableSpaceProbabilityMeasure Entry
  let P : normalized m.haar := ⟨m.law, hbase, hcol⟩
  let orbit (n : ℕ) := ((dyadicHomeomorph m.haar).symm^[n] P).val
  have hmem (n : ℕ) : orbit n ∈ normalized m.haar := ((dyadicHomeomorph m.haar).symm^[n] P).property
  obtain ⟨Q, _, k, hk, hlim⟩ := (isCompact_normalized m.haar).tendsto_subseq hmem
  exact ⟨Q, orbit ∘ k, k, hk, hlim, fun j ↦ dyadicHomeomorph_inverse_iterate P (k j)⟩

/-- Complete the retained realization of one backward limit by extending its
prescribed dyadic samples. -/
theorem descendant_of_extension {e : Bool → ℕ → ℕ} {m : Model}
    (he : AvoidingPartition e) (hm : m.Full e)
    (extend : ∀ (N : ℕ → ℝ) (v : ℕ → Phase), (∀ j, ∃ k : ℕ, N j = (2 : ℝ)^k) →
      Tendsto N atTop atTop →
      (∀ γ : ℕ →₀ ℤ, Tendsto (fun j ↦ N j * ‖characterValue γ (v j)‖) atTop (𝓝 0) ∨
        Tendsto (fun j ↦ N j * ‖characterValue γ (v j)‖) atTop atTop) →
      ∃ (d : Model) (s i : ℕ → ℕ), d.Full e ∧ StrictMono s ∧ d.scale = N ∘ s ∧
        (∀ j, project i (d.frequency j) = v (s j)) ∧
        ∀ b : Model, b.Realizes e → b.scale = N → b.frequency = v →
          IsFactor d b i ∧ projectLaw i d.law = b.law) :
    ∃ d : Model, d.Full e ∧ Descends d m := by
  obtain ⟨P, ha⟩ := exists_accumulation hm.1
  obtain ⟨N, s, _, hpow, hreal⟩ :=
    E197.realizes_backward_limit_on_retained_phases e m P he hm ha
  let b : Model := ⟨N, m.frequency ∘ s, m.group, m.shift, m.haar, P, m.ordinaryCoordinate⟩
  have hb : b.Realizes e := hreal
  obtain ⟨_, hN, _, _, _, _, _, _, _, hrates, _⟩ := hreal
  have hχ (γ : ℕ →₀ ℤ) :
      Tendsto (fun j ↦ N j * ‖characterValue γ (b.frequency j)‖) atTop (𝓝 0) ∨
        Tendsto (fun j ↦ N j * ‖characterValue γ (b.frequency j)‖) atTop atTop := by
    by_cases h : ∀ p ∈ b.group, characterValue γ p = 0
    · exact Or.inl ((hrates γ).1 h)
    · push Not at h
      exact Or.inr ((hrates γ).2 h)
  obtain ⟨d, _, i, hd, _, _, _, hfactor⟩ := extend N b.frequency hpow hN hχ
  obtain ⟨hgroup, hlaw⟩ := hfactor b hb rfl rfl
  exact ⟨d, hd, i, hgroup, hlaw ▸ ha⟩

end Submission.Obl.E197__exists_full_descendant
