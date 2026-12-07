import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.RelativeNeutrality
import Submission.Obl.relative_characteristic_wake.CharacteristicNonsymmetry
import Submission.Obl.relative_characteristic_wake.Locus
import Submission.Obl.attachment_periodic_access_height.NeutralCritical
import Submission.Obl.localized_attachment_neutral_data.CyclePhase

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.localized_attachment_neutral_data
open Submission.Obl.relative_characteristic_wake

/-- The neutral data required by o105, before any simplicity assertion. -/
def NeutralData (c z : ℂ) : Prop :=
  Complex.im (c ^ 3) ≠ 0 ∧
  Injective (fun n : ℕ => (Tantibar c)^[n] 0) ∧
  (Tantibar c)^[5] z = z ∧
  (∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z) ∧
  deriv ((Tantibar c)^[10]) z = 1 ∧
  Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)

/-- Chart independence of the common-landing condition in the frozen type. -/
theorem exists_bottcher_common_iff {c : ℂ} (hc : c ∈ Mandelbar) :
    (∃ b : OpenPartialHomeomorph ℂ ℂ, Bottcher c b ∧
      ∃ p : ℂ, Tendsto (ray b 371) atBot (𝓝 p) ∧
        Tendsto (ray b 404) atBot (𝓝 p)) ↔ CharacteristicCommonLanding c := by
  exact exists_bottcher_commonLanding_iff hc

/-- The closure used in the frozen statement is the canonical common-landing closure. -/
theorem common_landing_closure_eq :
    closure {c : ℂ | c ∈ Mandelbar ∧
      ∃ b : OpenPartialHomeomorph ℂ ℂ, Bottcher c b ∧
        ∃ p : ℂ, Tendsto (ray b 371) atBot (𝓝 p) ∧
          Tendsto (ray b 404) atBot (𝓝 p)} =
    closure {c : ℂ | c ∈ Mandelbar ∧ CharacteristicCommonLanding c} := by
  congr 1
  ext c
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨hc, (exists_bottcher_common_iff hc).mp h⟩
  · rintro ⟨hc, h⟩
    exact ⟨hc, (exists_bottcher_common_iff hc).mpr h⟩

/-- A neutral common landing supplies all of o105's data at the phase attracting
    the critical value. The parabolic multiplicity is unrestricted. -/
theorem neutral_data_of_common_landing {c p : ℂ}
    (hc : c ∈ Mandelbar)
    (hl : Tendsto (ray (bchart c) 371) atBot (𝓝 p))
    (hp : (Tantibar c)^[5] p = p)
    (hd : deriv ((Tantibar c)^[10]) p = 1) :
    ∃ z : ℂ, NeutralData c z ∧
      ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} \ {z}) := by
  have hcommon := (characteristic_common_iff_five hc hl).mpr hp
  obtain ⟨hinj, k, _, ht⟩ :=
    Submission.Obl.attachment_periodic_access_height.neutral_critical_orbit hp hd
  obtain ⟨hfix, hper, hroot, _⟩ := characteristic_cycle_root_access hc hl hcommon k
  have hmul := (neutral_five_phase hp hd k).2
  have hns := characteristic_nonsymmetric_of_critical_limit hc hl hcommon ⟨k, ht⟩
  exact ⟨(Tantibar c)^[k] p, ⟨hns, hinj, hfix, hper, hmul, ht⟩, hroot⟩

/-- The remaining attachment input is precisely the odd-five bridge. -/
theorem relative_neutral_data_of_bridge
    (hbridge : ∀ c p : ℂ, c ∈ Mandelbar →
      c ∈ closure {a : ℂ | a ∈ Mandelbar ∧ CharacteristicCommonLanding a} →
      c ∈ closure (Mandelbar \ closure {a : ℂ | a ∈ Mandelbar ∧ CharacteristicCommonLanding a}) →
      Tendsto (ray (bchart c) 371) atBot (𝓝 p) →
      (Tantibar c)^[10] p = p → deriv ((Tantibar c)^[10]) p = 1 →
      (Tantibar c)^[5] p = p)
    {c : ℂ} (hc : c ∈ Mandelbar)
    (hleft : c ∈ closure {a : ℂ | a ∈ Mandelbar ∧ CharacteristicCommonLanding a})
    (hright : c ∈ closure (Mandelbar \
      closure {a : ℂ | a ∈ Mandelbar ∧ CharacteristicCommonLanding a})) :
    ∃ z : ℂ, NeutralData c z ∧
      ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} \ {z}) := by
  obtain ⟨p, hl, hp, hd⟩ := relative_common_landing_parabolic hc hleft hright
  exact neutral_data_of_common_landing hc hl (hbridge c p hc hleft hright hl hp hd) hd

end Submission.Obl.localized_attachment_neutral_data
