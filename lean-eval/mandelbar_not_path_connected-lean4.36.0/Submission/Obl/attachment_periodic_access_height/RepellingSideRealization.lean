import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.CharacteristicSide
import Submission.Obl.attachment_periodic_access_height.RayCycleLanding
import Submission.Obl.attachment_periodic_access_height.LandingPath
import Submission.Obl.attachment_periodic_access_height.CompactImageFixed

/-!
# Realization of the characteristic side near repelling portraits

The continued radial paths and the uniqueness of the compact inverse word
close the analytic inputs to the finite itinerary argument.
-/

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

lemma tantibar_ray_of_mem {c : ℂ} (hc : c ∈ Mandelbar) (k : ℤ) (s : ℝ) :
    Tantibar c (ray (bchart c) k s) = ray (bchart c) (-2 * k) (s + 1 / 10) := by
  apply tantibar_ray
  rw [(mem_mandelbar_iff_green c).mp hc]
  positivity

lemma repelling_fixed_near {c p : ℂ} (hp : (Tantibar c)^[10] p = p)
    (hrep : 1 < ‖deriv ((Tantibar c)^[10]) p‖) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 c, ∃ q ∈ closedBall p ε, (Tantibar a)^[10] q = q := by
  obtain ⟨r, _, μ, hμ, hev⟩ := exists_repelling_continuation hp hrep
  have he : ∀ᶠ a in 𝓝 c, ‖(Tantibar a)^[10] p - p‖ < (μ - 1) * ε := by
    have hcont : Continuous (fun a : ℂ => ‖(Tantibar a)^[10] p - p‖) :=
      ((continuous_iterate_tantibar 10).comp
        (continuous_id.prodMk continuous_const)).sub continuous_const |>.norm
    apply hcont.continuousAt.eventually_lt continuousAt_const
    rw [hp, sub_self, norm_zero]
    positivity
  filter_upwards [hev, he] with a ha he
  obtain ⟨q, _, hq, hbound, _⟩ := ha
  refine ⟨q, ?_, hq⟩
  rw [mem_closedBall, dist_eq_norm]
  nlinarith

theorem radial_continuation_at_repelling {c p : ℂ} (hc : c ∈ Mandelbar) (k : ℤ)
    (hl : Tendsto (ray (bchart c) k) atBot (𝓝 p))
    (hp : (Tantibar c)^[10] p = p)
    (hrep : 1 < ‖deriv ((Tantibar c)^[10]) p‖) :
    HasRadialContinuation c k p := by
  apply radial_continuation_of_uniform_paths
  · apply finite_radial_portrait_continuation hc k
    intro i
    have hi := repelling_iterate hp hrep i.val
    have hli := ray_landing_orbit_of_forward k (tantibar_ray_of_mem hc) hl i.val
    obtain ⟨r, hr, U, hU, hev⟩ := landing_path hc (portraitNumerator k i.val) hli hi.1 hi.2
    refine ⟨r, hr, U, hU, ?_⟩
    filter_upwards [hev] with a ha q hq hqfix
    obtain ⟨γ, hγ, hγ₀, hγG, hγray⟩ := ha q hq hqfix
    refine ⟨γ, hγ, hγ₀, hγG, ?_⟩
    intro u hu
    exact hγray u ⟨(green_nonneg a 0).trans_lt hu.1, hu.2⟩ hu.1
  · exact repelling_fixed_near hp hrep

lemma criticalSublevel_fixed_unique {c : ℂ} (hc : c ∉ Mandelbar)
    {F : ℂ → ℂ} {K : Set ℂ} (hF : DifferentiableOn ℂ F (criticalSublevel c))
    (hK : IsCompact K) (hKD : K ⊆ criticalSublevel c)
    (hFK : MapsTo F (criticalSublevel c) K)
    {p q : ℂ} (hp : p ∈ criticalSublevel c) (hq : q ∈ criticalSublevel c)
    (hFp : F p = p) (hFq : F q = q) : p = q :=
  fixed_point_unique_of_compact_image (isOpen_criticalSublevel c)
    (isConnected_criticalSublevel hc).isPreconnected (isBounded_criticalSublevel c)
    hF hK hKD hFK hp hq hFp hFq

theorem escaping_side_near_repelling {c p₁ p₂ : ℂ} (hc : c ∈ Mandelbar)
    (hl₁ : Tendsto (ray (bchart c) 371) atBot (𝓝 p₁))
    (hl₂ : Tendsto (ray (bchart c) 404) atBot (𝓝 p₂))
    (hp₁ : (Tantibar c)^[10] p₁ = p₁) (hp₂ : (Tantibar c)^[10] p₂ = p₂)
    (hrep₁ : 1 < ‖deriv ((Tantibar c)^[10]) p₁‖)
    (hrep₂ : 1 < ‖deriv ((Tantibar c)^[10]) p₂‖) :
    ∀ᶠ a in 𝓝 c, a ∉ Mandelbar → ∀ φ ∈ Icc (0 : ℝ) 1,
      ppar a = rpt (2 * green a 0) φ →
      ((371 : ℝ) / 1023 < φ ∧ φ < 404 / 1023 ↔ p₁ = p₂) := by
  apply escaping_side_of_radial_continuations
    (fun c hc F K hF hK hKD hFK p hp q hq =>
      criticalSublevel_fixed_unique hc hF hK hKD hFK hp hq)
    hrep₁ (radial_continuation_at_repelling hc 371 hl₁ hp₁ hrep₁)
    (radial_continuation_at_repelling hc 404 hl₂ hp₂ hrep₂)
  have hn₁ := noncritical_portrait_of_repelling_orbit hc 371 (tantibar_ray_of_mem hc)
    hl₁ hp₁ (fun i => (repelling_iterate hp₁ hrep₁ i).2)
  have hn₂ := noncritical_portrait_of_repelling_orbit hc 404 (tantibar_ray_of_mem hc)
    hl₂ hp₂ (fun i => (repelling_iterate hp₂ hrep₂ i).2)
  filter_upwards [hn₁, hn₂] with a ha₁ ha₂ haM φ hφ i hi
  exact ⟨ha₁ haM φ hφ i hi, ha₂ haM φ hφ i hi⟩

theorem characteristicSide_near_repelling {c p₁ p₂ : ℂ} (hc : c ∈ Mandelbar)
    (hl₁ : Tendsto (ray (bchart c) 371) atBot (𝓝 p₁))
    (hl₂ : Tendsto (ray (bchart c) 404) atBot (𝓝 p₂))
    (hp₁ : (Tantibar c)^[10] p₁ = p₁) (hp₂ : (Tantibar c)^[10] p₂ = p₂)
    (hrep₁ : 1 < ‖deriv ((Tantibar c)^[10]) p₁‖)
    (hrep₂ : 1 < ‖deriv ((Tantibar c)^[10]) p₂‖) :
    ∀ᶠ a in 𝓝 c, a ∈ characteristicSide ↔ p₁ = p₂ :=
  characteristicSide_near_repelling_of_escaping_test hc hl₁ hl₂ hp₁ hp₂ hrep₁ hrep₂
    (escaping_side_near_repelling hc hl₁ hl₂ hp₁ hp₂ hrep₁ hrep₂)

theorem frontier_characteristicSide_neutral {c : ℂ}
    (hc : c ∈ frontier characteristicSide ∩ Mandelbar) :
    ∃ p : ℂ, (Tendsto (ray (bchart c) 371) atBot (𝓝 p) ∨
      Tendsto (ray (bchart c) 404) atBot (𝓝 p)) ∧
      (Tantibar c)^[10] p = p ∧ ‖deriv ((Tantibar c)^[10]) p‖ = 1 :=
  frontier_characteristicSide_neutral_of_repelling_test
    (fun _ _ _ => escaping_side_near_repelling) hc

end Submission.Obl.attachment_periodic_access_height
