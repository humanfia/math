import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.PortraitContinuationAssembly
import Submission.Obl.attachment_periodic_access_height.NoncriticalParameterAngle
import Submission.Obl.attachment_periodic_access_height.AccumulationParabolic

-- v4.36 port: noncomputable section
noncomputable section


/-!
# The characteristic side near repelling landing points
-/

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

def CharacteristicCommonLanding (c : ℂ) : Prop :=
  ∃ p : ℂ, Tendsto (ray (bchart c) 371) atBot (𝓝 p) ∧
    Tendsto (ray (bchart c) 404) atBot (𝓝 p)

/-- The candidate side is described by common landing on the Mandelbar set
and by the canonical parameter angle on its exterior. -/
def characteristicSide : Set ℂ := {c |
  (c ∈ Mandelbar ∧ CharacteristicCommonLanding c) ∨
  (c ∉ Mandelbar ∧ ∃ φ ∈ Ioo ((371 : ℝ) / 1023) (404 / 1023),
    ppar c = rpt (2 * green c 0) φ)}

lemma common_landing_iff_eq {c p₁ p₂ : ℂ}
    (hl₁ : Tendsto (ray (bchart c) 371) atBot (𝓝 p₁))
    (hl₂ : Tendsto (ray (bchart c) 404) atBot (𝓝 p₂)) :
    CharacteristicCommonLanding c ↔ p₁ = p₂ := by
  constructor
  · rintro ⟨p, h₁, h₂⟩
    exact (tendsto_nhds_unique hl₁ h₁).trans (tendsto_nhds_unique hl₂ h₂).symm
  · intro hp
    exact ⟨p₁, hl₁, hp ▸ hl₂⟩

lemma common_landing_near_repelling {c₀ p₁ p₂ : ℂ} (hc₀ : c₀ ∈ Mandelbar)
    (hl₁ : Tendsto (ray (bchart c₀) 371) atBot (𝓝 p₁))
    (hl₂ : Tendsto (ray (bchart c₀) 404) atBot (𝓝 p₂))
    (hp₁ : (Tantibar c₀)^[10] p₁ = p₁) (hp₂ : (Tantibar c₀)^[10] p₂ = p₂)
    (hrep₁ : 1 < ‖deriv ((Tantibar c₀)^[10]) p₁‖)
    (hrep₂ : 1 < ‖deriv ((Tantibar c₀)^[10]) p₂‖) :
    ∀ᶠ a in 𝓝 c₀, a ∈ Mandelbar → (CharacteristicCommonLanding a ↔ p₁ = p₂) := by
  by_cases hp : p₁ = p₂
  · subst p₂
    filter_upwards [land_together_stable hc₀ hl₁ hl₂ hp₁ hrep₁] with a ha haM
    obtain ⟨q, _, hq₁, hq₂⟩ := ha haM
    exact ⟨fun _ => rfl, fun _ => ⟨q, hq₁, hq₂⟩⟩
  · filter_upwards [land_apart_stable hc₀ hp hl₁ hl₂ hp₁ hp₂ hrep₁ hrep₂]
      with a ha haM
    constructor
    · rintro ⟨q, hq₁, hq₂⟩
      exact (ha haM q q hq₁ hq₂ rfl).elim
    · exact fun h => (hp h).elim

lemma characteristicSide_near_repelling_of_escaping_test {c₀ p₁ p₂ : ℂ}
    (hc₀ : c₀ ∈ Mandelbar)
    (hl₁ : Tendsto (ray (bchart c₀) 371) atBot (𝓝 p₁))
    (hl₂ : Tendsto (ray (bchart c₀) 404) atBot (𝓝 p₂))
    (hp₁ : (Tantibar c₀)^[10] p₁ = p₁) (hp₂ : (Tantibar c₀)^[10] p₂ = p₂)
    (hrep₁ : 1 < ‖deriv ((Tantibar c₀)^[10]) p₁‖)
    (hrep₂ : 1 < ‖deriv ((Tantibar c₀)^[10]) p₂‖)
    (houter : ∀ᶠ a in 𝓝 c₀, a ∉ Mandelbar → ∀ φ ∈ Icc (0 : ℝ) 1,
      ppar a = rpt (2 * green a 0) φ →
      ((371 : ℝ) / 1023 < φ ∧ φ < 404 / 1023 ↔ p₁ = p₂)) :
    ∀ᶠ a in 𝓝 c₀, a ∈ characteristicSide ↔ p₁ = p₂ := by
  filter_upwards [common_landing_near_repelling hc₀ hl₁ hl₂ hp₁ hp₂ hrep₁ hrep₂,
    houter] with a hain haout
  by_cases haM : a ∈ Mandelbar
  · simpa only [characteristicSide, mem_ofPred_eq, haM, true_and, not_true_eq_false,
      false_and, or_false] using hain haM
  · simp only [characteristicSide, mem_ofPred_eq, haM, false_and, not_false_eq_true,
      true_and, false_or]
    constructor
    · rintro ⟨φ, hφ, heq⟩
      apply (haout haM φ ?_ heq).mp hφ
      constructor <;> linarith [hφ.1, hφ.2]
    · intro hp
      obtain ⟨φ, hφ, heq⟩ := exists_parameter_angle haM
      exact ⟨φ, (haout haM φ ⟨hφ.1, hφ.2.le⟩ heq).mpr hp, heq⟩

/-- A repelling portrait cannot contribute a boundary point once the escaping
and Mandelbar descriptions agree near it. -/
theorem not_frontier_characteristicSide_of_escaping_test {c₀ p₁ p₂ : ℂ}
    (hc₀ : c₀ ∈ Mandelbar)
    (hl₁ : Tendsto (ray (bchart c₀) 371) atBot (𝓝 p₁))
    (hl₂ : Tendsto (ray (bchart c₀) 404) atBot (𝓝 p₂))
    (hp₁ : (Tantibar c₀)^[10] p₁ = p₁) (hp₂ : (Tantibar c₀)^[10] p₂ = p₂)
    (hrep₁ : 1 < ‖deriv ((Tantibar c₀)^[10]) p₁‖)
    (hrep₂ : 1 < ‖deriv ((Tantibar c₀)^[10]) p₂‖)
    (houter : ∀ᶠ a in 𝓝 c₀, a ∉ Mandelbar → ∀ φ ∈ Icc (0 : ℝ) 1,
      ppar a = rpt (2 * green a 0) φ →
      ((371 : ℝ) / 1023 < φ ∧ φ < 404 / 1023 ↔ p₁ = p₂)) :
    c₀ ∉ frontier characteristicSide := by
  have hn := characteristicSide_near_repelling_of_escaping_test hc₀ hl₁ hl₂
    hp₁ hp₂ hrep₁ hrep₂ houter
  by_cases hp : p₁ = p₂
  · have hi : c₀ ∈ interior characteristicSide :=
      mem_interior_iff_mem_nhds.mpr (hn.mono fun _ h => h.mpr hp)
    exact fun hf => hf.2 hi
  · have hi : c₀ ∈ interior characteristicSideᶜ :=
      mem_interior_iff_mem_nhds.mpr (hn.mono fun _ h => mt h.mp hp)
    rw [interior_compl] at hi
    exact fun hf => hi hf.1

/-- Once the repelling realization input is supplied, every Mandelbar point
of this boundary has a neutral landing point for one of the two rays. -/
theorem frontier_characteristicSide_neutral_of_repelling_test
    (houter : ∀ (c p₁ p₂ : ℂ), c ∈ Mandelbar →
      Tendsto (ray (bchart c) 371) atBot (𝓝 p₁) →
      Tendsto (ray (bchart c) 404) atBot (𝓝 p₂) →
      (Tantibar c)^[10] p₁ = p₁ → (Tantibar c)^[10] p₂ = p₂ →
      1 < ‖deriv ((Tantibar c)^[10]) p₁‖ → 1 < ‖deriv ((Tantibar c)^[10]) p₂‖ →
      ∀ᶠ a in 𝓝 c, a ∉ Mandelbar → ∀ φ ∈ Icc (0 : ℝ) 1,
        ppar a = rpt (2 * green a 0) φ →
        ((371 : ℝ) / 1023 < φ ∧ φ < 404 / 1023 ↔ p₁ = p₂))
    {c : ℂ} (hc : c ∈ frontier characteristicSide ∩ Mandelbar) :
    ∃ p : ℂ, (Tendsto (ray (bchart c) 371) atBot (𝓝 p) ∨
      Tendsto (ray (bchart c) 404) atBot (𝓝 p)) ∧
      (Tantibar c)^[10] p = p ∧ ‖deriv ((Tantibar c)^[10]) p‖ = 1 := by
  obtain ⟨p₁, hp₁, hl₁⟩ := (bchart_bottcher hc.2).ray_lands 371
  obtain ⟨p₂, hp₂, hl₂⟩ := (bchart_bottcher hc.2).ray_lands 404
  by_cases hrep₁ : 1 < ‖deriv ((Tantibar c)^[10]) p₁‖
  · by_cases hrep₂ : 1 < ‖deriv ((Tantibar c)^[10]) p₂‖
    · exact (not_frontier_characteristicSide_of_escaping_test hc.2 hl₁ hl₂ hp₁ hp₂
        hrep₁ hrep₂ (houter c p₁ p₂ hc.2 hl₁ hl₂ hp₁ hp₂ hrep₁ hrep₂) hc.1).elim
    · exact ⟨p₂, Or.inr hl₂, hp₂, le_antisymm (le_of_not_gt hrep₂)
        (le_of_not_gt (not_attracting_of_landing hc.2 hl₂ hp₂))⟩
  · exact ⟨p₁, Or.inl hl₁, hp₁, le_antisymm (le_of_not_gt hrep₁)
      (le_of_not_gt (not_attracting_of_landing hc.2 hl₁ hp₁))⟩

end Submission.Obl.attachment_periodic_access_height
