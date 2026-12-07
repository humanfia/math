import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.RelativeWake
import Submission.Obl.attachment_periodic_access_height.HeightAttachment
import Submission.Obl.attachment_periodic_access_height.RootSeparation
import Submission.Obl.normalized_fatou_coordinates_five
import Submission.Obl.attachment_periodic_access_height.StripLeftEnd

/-!
# Reduction of o064 to attachment data and the strip package

With the relative wake (`relativeWake`) the core statement follows from two inputs
(`core_of_attachment_data`):

* `hdata`: at every Mandelbar point of `commonLandingLocus ∩ closure (Mandelbar \ commonLandingLocus)`
  there is `z` with simple parabolic `Data c z`, `c ∈ frontier H`, and both rays `371/1023`,
  `404/1023` landing at `z`;
* `hstrip`: the single-parameter strip package of half-height `|t|` at such parameters.

`Root` and `Access` come from `root_access_of_ray_period_five`, the coordinates from the accepted
`normalized_fatou_coordinates_five`, and the height bound from `heightBound_of_attachment`.
-/

open Complex Filter Topology Set Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

theorem relativeBoundary_of_attachment_data
    (hdata : ∀ H : Set ℂ, H = connectedComponentIn AttractingFive cW →
      ∀ c ∈ Mandelbar, c ∈ commonLandingLocus → c ∈ closure (Mandelbar \ commonLandingLocus) →
        ∃ z : ℂ, Data c z ∧ c ∈ frontier H ∧
          Tendsto (ray (bchart c) 371) atBot (𝓝 z) ∧ Tendsto (ray (bchart c) 404) atBot (𝓝 z))
    (hstrip : ∀ (c z : ℂ) (Φ : ℂ → ℂ) (U : Set ℂ), c ∈ Mandelbar → Data c z → Att c z Φ U →
      ∀ t₀ : ℝ, (∀ᶠ n : ℕ in atTop, (Φ ((Tantibar c)^[10 * n] c)).im = t₀) → t₀ ≠ 0 →
        StripPackage c Φ U |t₀|) :
    RelativeBoundaryStatement := by
  intro H hH c hcM hcL hcN
  obtain ⟨z, hD, hcH, hl₁, hl₂⟩ := hdata H hH c hcM hcL hcN
  have hb := bchart_bottcher hcM
  have h371 : ¬ (31 : ℤ) ∣ 371 := by decide
  have h404 : ¬ (31 : ℤ) ∣ 404 := by decide
  obtain ⟨hroot, hacc₁⟩ := root_access_of_ray_period_five hcM hb h371 hl₁ hD.2.2.1
  have hacc₂ : Access c z (ray (bchart c) 404) := hb.access_of_ray h404 hl₂
  obtain ⟨h3, hinj, hz5, hper, hd1, hd2, hcz⟩ := hD
  obtain ⟨Φ, Ψ, U, R, hA, hR⟩ :=
    Submission.normalized_fatou_coordinates_five c z h3 hinj hz5 hper hd1 hd2 hcz
  have hD : Data c z := ⟨h3, hinj, hz5, hper, hd1, hd2, hcz⟩
  refine ⟨z, ray (bchart c) 371, hD, hroot, hcH, hacc₁, Φ, Ψ, U, R, hA, hR, ?_⟩
  exact heightBound_of_attachment hH isClosed_commonLandingLocus
    (component_subset_commonLandingLocus hH) (fun a haM hCL => subset_closure ⟨haM, hCL⟩)
    hcM hcH hcN hD hA hR hacc₁ hacc₂ (hstrip c z Φ U hcM hD hA)

/-- **o064 from attachment data and the strip package.** -/
theorem core_of_attachment_data
    (hdata : ∀ H : Set ℂ, H = connectedComponentIn AttractingFive cW →
      ∀ c ∈ Mandelbar, c ∈ commonLandingLocus → c ∈ closure (Mandelbar \ commonLandingLocus) →
        ∃ z : ℂ, Data c z ∧ c ∈ frontier H ∧
          Tendsto (ray (bchart c) 371) atBot (𝓝 z) ∧ Tendsto (ray (bchart c) 404) atBot (𝓝 z))
    (hstrip : ∀ (c z : ℂ) (Φ : ℂ → ℂ) (U : Set ℂ), c ∈ Mandelbar → Data c z → Att c z Φ U →
      ∀ t₀ : ℝ, (∀ᶠ n : ℕ in atTop, (Φ ((Tantibar c)^[10 * n] c)).im = t₀) → t₀ ≠ 0 →
        StripPackage c Φ U |t₀|) :
    CoreStatement :=
  core_of_relative_boundary (relativeBoundary_of_attachment_data hdata hstrip)

/-- **o064 from attachment data and the repelling property of strip ends.** The strip package
itself is `exists_strip_left_end`; only the repelling property of its end `P` is assumed. -/
theorem core_of_attachment_data_repelling
    (hdata : ∀ H : Set ℂ, H = connectedComponentIn AttractingFive cW →
      ∀ c ∈ Mandelbar, c ∈ commonLandingLocus → c ∈ closure (Mandelbar \ commonLandingLocus) →
        ∃ z : ℂ, Data c z ∧ c ∈ frontier H ∧
          Tendsto (ray (bchart c) 371) atBot (𝓝 z) ∧ Tendsto (ray (bchart c) 404) atBot (𝓝 z))
    (hrepel : ∀ (c z : ℂ) (Φ : ℂ → ℂ) (U : Set ℂ) (t₀ : ℝ) (P : ℂ), c ∈ Mandelbar → Data c z →
      Att c z Φ U → (∀ᶠ n : ℕ in atTop, (Φ ((Tantibar c)^[10 * n] c)).im = t₀) → t₀ ≠ 0 →
      (Tantibar c)^[10] P = P → IsStripEnd c Φ U |t₀| P →
      1 < ‖deriv ((Tantibar c)^[10]) P‖) :
    CoreStatement := by
  refine core_of_attachment_data hdata (fun c z Φ U hcM hD hA t₀ ht₀ ht0 => ?_)
  obtain ⟨P, hP, hend⟩ := exists_strip_left_end hD hA ht₀ (abs_pos.mpr ht0) le_rfl
  exact stripPackage_of_repelling hend hP (hrepel c z Φ U t₀ P hcM hD hA ht₀ ht0 hP hend)

end Submission.Obl.attachment_periodic_access_height
