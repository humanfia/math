import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.FinalReduction
import Submission.Obl.attachment_periodic_access_height.RelativeNeutrality
import Submission.Obl.attachment_periodic_access_height.CharacteristicCycleAccess
import Submission.Obl.attachment_periodic_access_height.CharacteristicNonsymmetry
import Submission.Obl.attachment_periodic_access_height.NeutralCritical

-- v4.36 port: noncomputable section
noncomputable section


/-!
# The attachment data from four named inputs

At an attachment point `c` of the common-landing locus, x0277's `relative_common_landing_parabolic`
gives the landing point `p` of the ray `371/1023` with `F p = p`, `F'(p) = 1`. The data `hdata` of
`core_of_attachment_data_cycle` then follows (`attachment_data_of_inputs`) from:

* `hbridge`: `f^5 p = p` (the odd-five bridge);
* `hsimple`: `F''(p) ≠ 0` (no cusp);
* `hchar`: the critical value is attracted to `p` (`p` is the characteristic point);
* `hfront`: `c ∈ frontier H`.

Exact period five, `Im c³ ≠ 0`, the injective critical orbit and the landing of the ray `404/1023`
are proved here from existing results.
-/

open Complex Filter Topology Set Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

/-- The attachment locus. -/
def IsAttachment (c : ℂ) : Prop :=
  c ∈ Mandelbar ∧ c ∈ commonLandingLocus ∧ c ∈ closure (Mandelbar \ commonLandingLocus)

theorem attachment_data_of_inputs
    (hbridge : ∀ c p : ℂ, IsAttachment c → Tendsto (ray (bchart c) 371) atBot (𝓝 p) →
      (Tantibar c)^[10] p = p → deriv ((Tantibar c)^[10]) p = 1 → (Tantibar c)^[5] p = p)
    (hsimple : ∀ c p : ℂ, IsAttachment c → Tendsto (ray (bchart c) 371) atBot (𝓝 p) →
      (Tantibar c)^[5] p = p → deriv ((Tantibar c)^[10]) p = 1 →
      deriv (deriv ((Tantibar c)^[10])) p ≠ 0)
    (hchar : ∀ c p : ℂ, IsAttachment c → Tendsto (ray (bchart c) 371) atBot (𝓝 p) →
      (Tantibar c)^[5] p = p → deriv ((Tantibar c)^[10]) p = 1 →
      Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 p))
    (hfront : ∀ (H : Set ℂ) (c p : ℂ), H = connectedComponentIn AttractingFive cW →
      IsAttachment c → Data c p → Tendsto (ray (bchart c) 371) atBot (𝓝 p) → c ∈ frontier H) :
    ∀ H : Set ℂ, H = connectedComponentIn AttractingFive cW →
      ∀ c ∈ Mandelbar, c ∈ commonLandingLocus → c ∈ closure (Mandelbar \ commonLandingLocus) →
        ∃ z : ℂ, Data c z ∧ c ∈ frontier H ∧
          Tendsto (ray (bchart c) 371) atBot (𝓝 z) ∧ Tendsto (ray (bchart c) 404) atBot (𝓝 z) := by
  intro H hH c hcM hcL hcN
  have hatt : IsAttachment c := ⟨hcM, hcL, hcN⟩
  obtain ⟨p, hl, hp10, hpd⟩ := relative_common_landing_parabolic hcM hcL hcN
  have hp5 := hbridge c p hatt hl hp10 hpd
  have hcommon : CharacteristicCommonLanding c := (characteristic_common_iff_five hcM hl).mpr hp5
  have hl404 : Tendsto (ray (bchart c) 404) atBot (𝓝 p) := by
    obtain ⟨q, hq1, hq2⟩ := hcommon
    rwa [tendsto_nhds_unique hl hq1] 
  obtain ⟨hp5', hper, -, -⟩ := characteristic_cycle_root_access hcM hl hcommon 0
  simp only [Function.iterate_zero, id] at hp5' hper
  have hinj := (neutral_critical_orbit hp5 hpd).1
  have ht := hchar c p hatt hl hp5 hpd
  have h3 : (c ^ 3).im ≠ 0 :=
    characteristic_nonsymmetric_of_critical_limit hcM hl hcommon ⟨0, by simpa using ht⟩
  have hD : Data c p := ⟨h3, hinj, hp5, hper, hpd, hsimple c p hatt hl hp5 hpd, ht⟩
  exact ⟨p, hD, hfront H c p hH hatt hD hl, hl, hl404⟩

/-- **o064 from five named inputs**: the odd-five bridge, simplicity, the characteristic point,
the attachment to `H` (all at attachment points), and the position of the strip end. -/
theorem core_of_named_inputs
    (hbridge : ∀ c p : ℂ, IsAttachment c → Tendsto (ray (bchart c) 371) atBot (𝓝 p) →
      (Tantibar c)^[10] p = p → deriv ((Tantibar c)^[10]) p = 1 → (Tantibar c)^[5] p = p)
    (hsimple : ∀ c p : ℂ, IsAttachment c → Tendsto (ray (bchart c) 371) atBot (𝓝 p) →
      (Tantibar c)^[5] p = p → deriv ((Tantibar c)^[10]) p = 1 →
      deriv (deriv ((Tantibar c)^[10])) p ≠ 0)
    (hchar : ∀ c p : ℂ, IsAttachment c → Tendsto (ray (bchart c) 371) atBot (𝓝 p) →
      (Tantibar c)^[5] p = p → deriv ((Tantibar c)^[10]) p = 1 →
      Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 p))
    (hfront : ∀ (H : Set ℂ) (c p : ℂ), H = connectedComponentIn AttractingFive cW →
      IsAttachment c → Data c p → Tendsto (ray (bchart c) 371) atBot (𝓝 p) → c ∈ frontier H)
    (hcycle : ∀ (c z : ℂ) (Φ : ℂ → ℂ) (U : Set ℂ) (t₀ : ℝ) (P : ℂ), c ∈ Mandelbar → Data c z →
      Att c z Φ U → (∀ᶠ n : ℕ in atTop, (Φ ((Tantibar c)^[10 * n] c)).im = t₀) → t₀ ≠ 0 →
      (Tantibar c)^[10] P = P → IsStripEnd c Φ U |t₀| P →
      P ∉ Submission.Obl.parabolic_basin_jordan_boundary.markedCycle c z) :
    CoreStatement :=
  core_of_attachment_data_cycle (attachment_data_of_inputs hbridge hsimple hchar hfront) hcycle

end Submission.Obl.attachment_periodic_access_height
