import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.FinitePortraitContinuation
import Submission.Obl.attachment_periodic_access_height.PortraitStability
import Submission.Obl.attachment_periodic_access_height.GreenSublevelConnected

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Assembling radial continuation into a parameter-side test

The continuation and compact-map uniqueness inputs are kept explicit here.
They are proved separately; this module supplies the finite-neighborhood and
landing-pattern assembly.
-/

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

/-- A radial portrait can be continued with its landing point arbitrarily
close to the old one. The common potential may depend on that neighborhood. -/
def HasRadialContinuation (c₀ : ℂ) (k : ℤ) (p : ℂ) : Prop :=
  ∀ ε > 0, ∃ S > 0, ∀ᶠ a in 𝓝 c₀, green a 0 < S ∧
    ∃ q ∈ closedBall p ε, RadialLandingPortrait a k q S

lemma radial_continuation_of_uniform_paths {c₀ p : ℂ} {k : ℤ}
    (hpaths : ∃ r > 0, ∃ S > 0, ∀ᶠ a in 𝓝 c₀, green a 0 < S ∧
      ∀ q ∈ closedBall p r, (Tantibar a)^[10] q = q → RadialLandingPortrait a k q S)
    (hfixed : ∀ ε > 0, ∀ᶠ a in 𝓝 c₀,
      ∃ q ∈ closedBall p ε, (Tantibar a)^[10] q = q) :
    HasRadialContinuation c₀ k p := by
  obtain ⟨r, hr, S, hS, hpath⟩ := hpaths
  intro ε hε
  refine ⟨S, hS, ?_⟩
  filter_upwards [hpath, hfixed (min ε r) (lt_min hε hr)] with a ha hq
  obtain ⟨q, hq, hqfix⟩ := hq
  exact ⟨ha.1, q, closedBall_subset_closedBall (min_le_left _ _) hq,
    ha.2 q (closedBall_subset_closedBall (min_le_right _ _) hq) hqfix⟩

/-- Fixed points in small neighborhoods have exactly the old equality pattern. -/
lemma fixed_equality_pattern_near {c₀ p₁ p₂ : ℂ}
    (hrep : 1 < ‖deriv ((Tantibar c₀)^[10]) p₁‖) :
    ∃ r > 0, ∀ᶠ a in 𝓝 c₀, ∀ q₁ ∈ closedBall p₁ r,
      ∀ q₂ ∈ closedBall p₂ r, (Tantibar a)^[10] q₁ = q₁ →
      (Tantibar a)^[10] q₂ = q₂ → (q₁ = q₂ ↔ p₁ = p₂) := by
  by_cases hp : p₁ = p₂
  · subst p₂
    obtain ⟨r, hr, huniq⟩ := fixed_unique_near hrep
    refine ⟨r, hr, ?_⟩
    filter_upwards [huniq] with a ha q₁ hq₁ q₂ hq₂ hf₁ hf₂
    exact ⟨fun _ => rfl, fun _ => ha q₁ hq₁ q₂ hq₂ hf₁ hf₂⟩
  · have hd : 0 < dist p₁ p₂ := dist_pos.mpr hp
    refine ⟨dist p₁ p₂ / 3, by positivity, Filter.Eventually.of_forall ?_⟩
    intro a q₁ hq₁ q₂ hq₂ _ _
    constructor
    · intro hq
      have htri := dist_triangle p₁ q₁ p₂
      have h₁ : dist p₁ q₁ ≤ dist p₁ p₂ / 3 := by
        simpa only [mem_closedBall, dist_comm] using hq₁
      have h₂ : dist q₁ p₂ ≤ dist p₁ p₂ / 3 := by
        simpa only [mem_closedBall, ← hq] using hq₂
      exfalso
      linarith
    · exact fun h => (hp h).elim

/-- The only analytic input in the itinerary converse is uniqueness of a
fixed point for the compact-image inverse word. -/
lemma radial_portrait_eq_of_compact_unique
    (hunique : ∀ (c : ℂ), c ∉ Mandelbar → ∀ (F : ℂ → ℂ) (K : Set ℂ),
      DifferentiableOn ℂ F (criticalSublevel c) → IsCompact K → K ⊆ criticalSublevel c →
      MapsTo F (criticalSublevel c) K → ∀ p ∈ criticalSublevel c,
      ∀ q ∈ criticalSublevel c, F p = p → F q = q → p = q)
    {c p q : ℂ} (hc : c ∉ Mandelbar) {S φ : ℝ}
    (hS : green c 0 < S) (hφ : ppar c = rpt (2 * green c 0) φ)
    (hinterval : (371 : ℝ) / 1023 < φ ∧ φ < 404 / 1023)
    (hp : RadialLandingPortrait c 371 p S) (hq : RadialLandingPortrait c 404 q S) :
    p = q := by
  obtain ⟨F, K, hF, hK, hKD, hFK, hFp, hFq⟩ :=
    common_inverse_word_of_radial_portraits hc hS hφ hinterval hp hq
  apply hunique c hc F K hF hK hKD hFK p ?_ q ?_ hFp hFq
  · change green c p < 2 * green c 0
    rw [hp.green_zero]
    linarith [green_zero_pos hc]
  · change green c q < 2 * green c 0
    rw [hq.green_zero]
    linarith [green_zero_pos hc]

/-- For escaping parameters near a repelling portrait, the characteristic
parameter-angle interval is equivalent to the original common-landing pattern. -/
theorem escaping_side_of_radial_continuations
    (hunique : ∀ (c : ℂ), c ∉ Mandelbar → ∀ (F : ℂ → ℂ) (K : Set ℂ),
      DifferentiableOn ℂ F (criticalSublevel c) → IsCompact K → K ⊆ criticalSublevel c →
      MapsTo F (criticalSublevel c) K → ∀ p ∈ criticalSublevel c,
      ∀ q ∈ criticalSublevel c, F p = p → F q = q → p = q)
    {c₀ p₁ p₂ : ℂ}
    (hrep : 1 < ‖deriv ((Tantibar c₀)^[10]) p₁‖)
    (hcont₁ : HasRadialContinuation c₀ 371 p₁)
    (hcont₂ : HasRadialContinuation c₀ 404 p₂)
    (hn : ∀ᶠ a in 𝓝 c₀, a ∉ Mandelbar → ∀ φ : ℝ,
      ppar a = rpt (2 * green a 0) φ → ∀ i < 10,
      (∀ m : ℤ, -2 * ((portraitNumerator 371 i : ℝ) / 1023) - φ ≠ m) ∧
      ∀ m : ℤ, -2 * ((portraitNumerator 404 i : ℝ) / 1023) - φ ≠ m) :
    ∀ᶠ a in 𝓝 c₀, a ∉ Mandelbar → ∀ φ ∈ Icc (0 : ℝ) 1,
      ppar a = rpt (2 * green a 0) φ →
      ((371 : ℝ) / 1023 < φ ∧ φ < 404 / 1023 ↔ p₁ = p₂) := by
  obtain ⟨r, hr, heq⟩ := fixed_equality_pattern_near hrep (p₂ := p₂)
  obtain ⟨S₁, _, hc₁⟩ := hcont₁ r hr
  obtain ⟨S₂, _, hc₂⟩ := hcont₂ r hr
  filter_upwards [heq, hc₁, hc₂, hn] with a haeq ha₁ ha₂ han haM φ hφrange hφ
  obtain ⟨hS₁, q₁, hq₁, hp₁⟩ := ha₁
  obtain ⟨hS₂, q₂, hq₂, hp₂⟩ := ha₂
  have heq := haeq q₁ hq₁ q₂ hq₂ hp₁.1 hp₂.1
  have hp₁' := hp₁.mono (min_le_left S₁ S₂)
  have hp₂' := hp₂.mono (min_le_right S₁ S₂)
  have hS : green a 0 < min S₁ S₂ := lt_min hS₁ hS₂
  constructor
  · intro hinterval
    exact heq.mp (radial_portrait_eq_of_compact_unique hunique haM hS hφ hinterval hp₁' hp₂')
  · intro hp
    have hq := heq.mpr hp
    rw [← hq] at hp₂'
    exact common_radial_portrait_parameter_angle haM hS hφ hφrange hp₁' hp₂'
      (han haM φ hφ)

end Submission.Obl.attachment_periodic_access_height
