import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.RepellingStability
import Submission.Obl.attachment_periodic_access_height.Landing

/-!
# Stability of the landing pattern at repelling points

Let `c₀` be a Mandelbar parameter and let the rays of angles `k / 1023` land at repelling fixed
points of `f_{c₀}^10`. For Mandelbar parameters `a` near `c₀`:

* the ray lands near the old landing point (`landing_near`);
* `f_a^10` has at most one fixed point near a repelling fixed point of `f_{c₀}^10`
  (`fixed_unique_near`), by uniform expansion;
* two rays landing together keep landing together (`land_together_stable`), and two rays landing
  at different points keep landing at different points (`land_apart_stable`).

So "the rays `k₁`, `k₂` land together" is locally constant on Mandelbar parameters near any
parameter where both landing points are repelling: the Mandelbar half of a parameter-space side
function for wakes.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

variable {c₀ p : ℂ}

/-- Landing points of nearby Mandelbar parameters are near a repelling landing point. -/
theorem landing_near (hc₀ : c₀ ∈ Mandelbar) (k : ℤ)
    (hland : Tendsto (ray (bchart c₀) k) atBot (𝓝 p)) (hp : (Tantibar c₀)^[10] p = p)
    (hrep : 1 < ‖deriv ((Tantibar c₀)^[10]) p‖) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 c₀, a ∈ Mandelbar → ∀ q : ℂ, Tendsto (ray (bchart a) k) atBot (𝓝 q) →
      ‖q - p‖ ≤ ε := by
  obtain ⟨S, hS⟩ := ray_tail_near_repelling hc₀ k hland hp hrep hε
  filter_upwards [hS] with a ha haM q hq
  have h0 : green a 0 = 0 := (mem_mandelbar_iff_green a).mp haM
  have hev : ∀ᶠ s in atBot, ray (bchart a) k s ∈ closedBall p ε := by
    filter_upwards [Iic_mem_atBot S] with s hs
    rw [mem_closedBall, dist_eq_norm]
    refine (ha s hs ?_).le
    rw [h0]
    positivity
  have := isClosed_closedBall.mem_of_tendsto hq hev
  rwa [mem_closedBall, dist_eq_norm] at this

/-- Near a repelling fixed point, nearby parameters have at most one fixed point. -/
theorem fixed_unique_near (hrep : 1 < ‖deriv ((Tantibar c₀)^[10]) p‖) :
    ∃ r > 0, ∀ᶠ a in 𝓝 c₀, ∀ q ∈ closedBall p r, ∀ q' ∈ closedBall p r,
      (Tantibar a)^[10] q = q → (Tantibar a)^[10] q' = q' → q = q' := by
  obtain ⟨r, hr, μ, hμ, hexp⟩ := exists_uniform_expansion hrep
  refine ⟨r, hr, ?_⟩
  filter_upwards [hexp] with a ha q hq q' hq' hfq hfq'
  have h := ha q hq q' hq'
  rw [hfq, hfq'] at h
  by_contra hne
  have hpos : 0 < ‖q - q'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  nlinarith

/-- Rays landing together at a repelling point keep landing together. -/
theorem land_together_stable (hc₀ : c₀ ∈ Mandelbar) {k₁ k₂ : ℤ}
    (hl₁ : Tendsto (ray (bchart c₀) k₁) atBot (𝓝 p))
    (hl₂ : Tendsto (ray (bchart c₀) k₂) atBot (𝓝 p)) (hp : (Tantibar c₀)^[10] p = p)
    (hrep : 1 < ‖deriv ((Tantibar c₀)^[10]) p‖) :
    ∀ᶠ a in 𝓝 c₀, a ∈ Mandelbar → ∃ q : ℂ, (Tantibar a)^[10] q = q ∧
      Tendsto (ray (bchart a) k₁) atBot (𝓝 q) ∧ Tendsto (ray (bchart a) k₂) atBot (𝓝 q) := by
  obtain ⟨r, hr, huniq⟩ := fixed_unique_near hrep
  filter_upwards [huniq, landing_near hc₀ k₁ hl₁ hp hrep hr, landing_near hc₀ k₂ hl₂ hp hrep hr]
    with a hu hn₁ hn₂ haM
  have hb := bchart_bottcher haM
  obtain ⟨q₁, hq₁, hlq₁⟩ := hb.ray_lands k₁
  obtain ⟨q₂, hq₂, hlq₂⟩ := hb.ray_lands k₂
  have hd₁ := hn₁ haM q₁ hlq₁
  have hd₂ := hn₂ haM q₂ hlq₂
  have heq : q₁ = q₂ := hu q₁ (by rw [mem_closedBall, dist_eq_norm]; exact hd₁) q₂
    (by rw [mem_closedBall, dist_eq_norm]; exact hd₂) hq₁ hq₂
  exact ⟨q₁, hq₁, hlq₁, heq ▸ hlq₂⟩

/-- Rays landing at two different repelling points keep landing at different points. -/
theorem land_apart_stable (hc₀ : c₀ ∈ Mandelbar) {k₁ k₂ : ℤ} {p₁ p₂ : ℂ} (hne : p₁ ≠ p₂)
    (hl₁ : Tendsto (ray (bchart c₀) k₁) atBot (𝓝 p₁))
    (hl₂ : Tendsto (ray (bchart c₀) k₂) atBot (𝓝 p₂)) (hp₁ : (Tantibar c₀)^[10] p₁ = p₁)
    (hp₂ : (Tantibar c₀)^[10] p₂ = p₂) (hrep₁ : 1 < ‖deriv ((Tantibar c₀)^[10]) p₁‖)
    (hrep₂ : 1 < ‖deriv ((Tantibar c₀)^[10]) p₂‖) :
    ∀ᶠ a in 𝓝 c₀, a ∈ Mandelbar → ∀ q₁ q₂ : ℂ, Tendsto (ray (bchart a) k₁) atBot (𝓝 q₁) →
      Tendsto (ray (bchart a) k₂) atBot (𝓝 q₂) → q₁ ≠ q₂ := by
  have hd : 0 < ‖p₁ - p₂‖ / 3 := by
    have := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    positivity
  filter_upwards [landing_near hc₀ k₁ hl₁ hp₁ hrep₁ hd, landing_near hc₀ k₂ hl₂ hp₂ hrep₂ hd]
    with a hn₁ hn₂ haM q₁ q₂ hlq₁ hlq₂ heq
  have h₁ := hn₁ haM q₁ hlq₁
  have h₂ := hn₂ haM q₂ hlq₂
  rw [heq] at h₁
  have : ‖p₁ - p₂‖ ≤ ‖q₂ - p₁‖ + ‖q₂ - p₂‖ := by
    calc ‖p₁ - p₂‖ = ‖(q₂ - p₂) - (q₂ - p₁)‖ := by ring_nf
      _ ≤ ‖q₂ - p₂‖ + ‖q₂ - p₁‖ := norm_sub_le _ _
      _ = ‖q₂ - p₁‖ + ‖q₂ - p₂‖ := add_comm _ _
  linarith

end Submission.Obl.attachment_periodic_access_height
