import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.HeightContrapositive
import Submission.Obl.attachment_periodic_access_height.CharacteristicSide
import Submission.Obl.simple_parabolic_five_component_gate

-- v4.36 port: noncomputable section
noncomputable section


/-!
# The height bound at attachment points of the common-landing locus

Let `L` be a closed set containing every Mandelbar parameter at which the rays `371/1023` and
`404/1023` land together, and containing `H`. At a point `c ∈ frontier H ∩ Mandelbar` that is
attached to `Mandelbar \ L` (`c ∈ closure (Mandelbar \ L)`), with simple parabolic data, both rays
landing at `z`, and the single-parameter strip package of half-height `|t|` (`StripPackage`), the
height conclusion holds for the ray `371/1023` (`heightBound_of_attachment`).

Proof by contradiction: if it fails, every open-gate `a ∈ Mandelbar` near `c` has both rays landing
together (`colanding_of_not_heightBound`), while every gate-closed `a` near `c` lies in
`closure H ⊆ L` (the accepted `simple_parabolic_five_component_gate`, o065). So a neighbourhood of
`c` meets `Mandelbar` only inside `L`.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

/-- The single-parameter strip package of half-height `h`: the inverse of `Φ` continued along the
strip `{|Im ζ| < h}`, conjugating `F_c` to `ζ ↦ ζ + 1`, whose left end is a repelling fixed point
`P` of `F_c`. -/
def StripPackage (c : ℂ) (Φ : ℂ → ℂ) (U : Set ℂ) (h : ℝ) : Prop :=
  ∃ (P : ℂ) (χ : ℂ → ℂ) (S : Set ℂ), (Tantibar c)^[10] P = P ∧
    1 < ‖deriv ((Tantibar c)^[10]) P‖ ∧ IsOpen S ∧ DifferentiableOn ℂ χ S ∧ InjOn χ S ∧
    (∀ ζ ∈ S, ζ + 1 ∈ S → (Tantibar c)^[10] (χ ζ) = χ (ζ + 1)) ∧
    (∀ ζ : ℂ, |ζ.im| < h → ζ ∈ S) ∧
    (∀ h' < h, ∀ ε > 0, ∃ x₀ : ℝ, ∀ ζ : ℂ, ζ.re ≤ x₀ → |ζ.im| ≤ h' → ‖χ ζ - P‖ < ε) ∧
    (∃ R₁ : ℝ, ∀ ζ : ℂ, R₁ < ζ.re → |ζ.im| < h → χ ζ ∈ U ∧ Φ (χ ζ) = ζ)

/-- The height bound at attachment points, for a pair of rays `k₁`, `k₂ ≡ -32 k₁` landing at `z`. -/
theorem heightBound_of_attachment_pair {H L : Set ℂ}
    (hH : H = connectedComponentIn {a : ℂ | ∃ p : ℂ, (Tantibar a)^[5] p = p ∧
      (∀ n : ℕ, 0 < n → n < 5 → (Tantibar a)^[n] p ≠ p) ∧
      ‖deriv ((Tantibar a)^[10]) p‖ < 1} (Complex.mk (-5883 / 5000) (447 / 2500)))
    (hLc : IsClosed L) (hHL : H ⊆ L)
    {k₁ k₂ : ℤ} (hk : (1023 : ℤ) ∣ k₂ + 32 * k₁)
    (hLland : ∀ a ∈ Mandelbar, (∃ q : ℂ, Tendsto (ray (bchart a) k₁) atBot (𝓝 q) ∧
      Tendsto (ray (bchart a) k₂) atBot (𝓝 q)) → a ∈ L)
    {c z : ℂ} {Φ Ψ : ℂ → ℂ} {U : Set ℂ} {R : ℝ}
    (hcM : c ∈ Mandelbar) (hcH : c ∈ frontier H) (hcA : c ∈ closure (Mandelbar \ L))
    (hD : Data c z) (hA : Att c z Φ U) (hR : Rep c z Ψ R)
    (hγ₁ : Access c z (ray (bchart c) k₁)) (hγ₂ : Access c z (ray (bchart c) k₂))
    (hstrip : ∀ t₀ : ℝ, (∀ᶠ n : ℕ in atTop, (Φ ((Tantibar c)^[10 * n] c)).im = t₀) →
      t₀ ≠ 0 → StripPackage c Φ U |t₀|) :
    HeightBound c z (ray (bchart c) k₁) Φ Ψ R := by
  by_contra hnot
  obtain ⟨t₀, ht₀⟩ := eventually_im_const hA
  by_cases ht0 : t₀ = 0
  · -- a zero critical height is below every tail height
    obtain ⟨L, hLt, a₀, ha₀⟩ := tail_height_lt_of_not_heightBound hD hR hγ₁ ht₀ hnot
    rw [ht0, abs_zero] at hLt
    obtain ⟨-, -, hz5, -, hd1, hd2, -⟩ := hD
    obtain ⟨a, ha⟩ := access_tail hz5 hd1 hd2 hγ₁ hR (R + 2)
    obtain ⟨ξ, hξ1, hξ2⟩ := ha (min a a₀ - 1) (by linarith [min_le_left a a₀])
    have := ha₀ (min a a₀ - 1) (by linarith [min_le_right a a₀]) ξ (by linarith) hξ2
    linarith [abs_nonneg ξ.im]
  obtain ⟨P, χ, S, hP, hrep, hSo, hχd, hχi, hχF, hS, hlim, hχΦ⟩ := hstrip t₀ ht₀ ht0
  -- the gate is open outside `closure H` (o065)
  obtain ⟨r, hr, hgate⟩ := Submission.simple_parabolic_five_component_gate H c z hH hcH hD
  have hcol := colanding_of_not_heightBound_pair hD hA hR hcM hk hγ₁ hγ₂ ht₀ hnot hP hrep hSo hχd
    hχi hχF hS hlim hχΦ r hr
  -- a neighbourhood of `c` meets `Mandelbar` only inside `L`
  have hN : ∀ᶠ a in 𝓝 c, a ∈ Mandelbar → a ∈ L := by
    filter_upwards [hcol, Metric.ball_mem_nhds c hr] with a ha hab haM
    by_cases haH : a ∈ closure H
    · exact (hLc.closure_subset_iff.mpr hHL) haH
    · have hog : OpenGate z r a := fun v hv => hgate a hab haH v hv
      obtain ⟨q, h1, h2⟩ := ha hog haM
      exact hLland a haM ⟨q, h1, h2⟩
  rw [mem_closure_iff_frequently] at hcA
  obtain ⟨a, ⟨haM, haL⟩, hNa⟩ := (hcA.and_eventually hN).exists
  exact haL (hNa haM)

theorem heightBound_of_attachment {H L : Set ℂ}
    (hH : H = connectedComponentIn {a : ℂ | ∃ p : ℂ, (Tantibar a)^[5] p = p ∧
      (∀ n : ℕ, 0 < n → n < 5 → (Tantibar a)^[n] p ≠ p) ∧
      ‖deriv ((Tantibar a)^[10]) p‖ < 1} (Complex.mk (-5883 / 5000) (447 / 2500)))
    (hLc : IsClosed L) (hHL : H ⊆ L)
    (hLland : ∀ a ∈ Mandelbar, CharacteristicCommonLanding a → a ∈ L)
    {c z : ℂ} {Φ Ψ : ℂ → ℂ} {U : Set ℂ} {R : ℝ}
    (hcM : c ∈ Mandelbar) (hcH : c ∈ frontier H) (hcA : c ∈ closure (Mandelbar \ L))
    (hD : Data c z) (hA : Att c z Φ U) (hR : Rep c z Ψ R)
    (hγ₁ : Access c z (ray (bchart c) 371)) (hγ₂ : Access c z (ray (bchart c) 404))
    (hstrip : ∀ t₀ : ℝ, (∀ᶠ n : ℕ in atTop, (Φ ((Tantibar c)^[10 * n] c)).im = t₀) →
      t₀ ≠ 0 → StripPackage c Φ U |t₀|) :
    HeightBound c z (ray (bchart c) 371) Φ Ψ R :=
  heightBound_of_attachment_pair hH hLc hHL (by norm_num) (fun a haM hq => hLland a haM hq)
    hcM hcH hcA hD hA hR hγ₁ hγ₂ hstrip

end Submission.Obl.attachment_periodic_access_height
