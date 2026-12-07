import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.AttachmentData
import Submission.Obl.attachment_periodic_access_height.RepellingSideRealization

/-!
# The attachment data without identifying the characteristic point

The frozen statement allows any access at the critical value's cycle point `z = f^k(p)`, where `p`
is the landing point of the ray `371/1023`. So the height contrapositive is run at `z` with the
rays `portraitNumerator 371 k` and `portraitNumerator 404 k` landing there
(`heightBound_of_attachment_pair`). Their common landing for a nearby parameter `a` gives common
landing of `371/404` (`commonLanding_of_cycle_pair`): both landing points equal `f^{10-k}(P)`.

`core_of_named_inputs_nochar`: the core statement from `hbridge`, `hsimple`, `hfront`, `hcycle`
(no characteristic-point input).
-/

open Complex Filter Topology Set Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.parabolic_basin_jordan_boundary (markedCycle)

namespace Submission.Obl.attachment_periodic_access_height

/-- **Transfer of common landing along the cycle.** -/
theorem commonLanding_of_cycle_pair {a P : ℂ} (haM : a ∈ Mandelbar) {j : ℕ} (hj : j ≤ 10)
    (h1 : Tendsto (ray (bchart a) (portraitNumerator 371 j)) atBot (𝓝 P))
    (h2 : Tendsto (ray (bchart a) (portraitNumerator 404 j)) atBot (𝓝 P)) :
    CharacteristicCommonLanding a := by
  have hb := bchart_bottcher haM
  obtain ⟨q, hq, hlq⟩ := hb.ray_lands 371
  obtain ⟨q', hq', hlq'⟩ := hb.ray_lands 404
  have hf := tantibar_ray_of_mem haM
  have e1 := tendsto_nhds_unique (ray_landing_orbit_of_forward 371 hf hlq j) h1
  have e2 := tendsto_nhds_unique (ray_landing_orbit_of_forward 404 hf hlq' j) h2
  have hback : ∀ {x : ℂ}, (Tantibar a)^[10] x = x → x = (Tantibar a)^[10 - j] ((Tantibar a)^[j] x) := by
    intro x hx
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj, hx]
  have hqq : q = q' := by
    rw [hback hq, hback hq', e1, e2]
  exact ⟨q, hlq, hqq ▸ hlq'⟩

lemma not_dvd_portraitNumerator_404 {k : ℕ} (hk : k ≤ 10) :
    ¬ (31 : ℤ) ∣ portraitNumerator 404 k := by
  interval_cases k <;> decide

lemma dvd_portraitNumerator_pair {k : ℕ} (hk : k ≤ 10) :
    (1023 : ℤ) ∣ portraitNumerator 404 k + 32 * portraitNumerator 371 k := by
  interval_cases k <;> decide

theorem core_of_named_inputs_nochar
    (hbridge : ∀ c p : ℂ, IsAttachment c → Tendsto (ray (bchart c) 371) atBot (𝓝 p) →
      (Tantibar c)^[10] p = p → deriv ((Tantibar c)^[10]) p = 1 → (Tantibar c)^[5] p = p)
    (hsimple : ∀ c p : ℂ, IsAttachment c → Tendsto (ray (bchart c) 371) atBot (𝓝 p) →
      (Tantibar c)^[5] p = p → deriv ((Tantibar c)^[10]) p = 1 →
      deriv (deriv ((Tantibar c)^[10])) p ≠ 0)
    (hfront : ∀ (H : Set ℂ) (c z : ℂ), H = connectedComponentIn AttractingFive cW →
      IsAttachment c → Data c z → c ∈ frontier H)
    (hcycle : ∀ (c z : ℂ) (Φ : ℂ → ℂ) (U : Set ℂ) (t₀ : ℝ) (P : ℂ), c ∈ Mandelbar → Data c z →
      Att c z Φ U → (∀ᶠ n : ℕ in atTop, (Φ ((Tantibar c)^[10 * n] c)).im = t₀) → t₀ ≠ 0 →
      (Tantibar c)^[10] P = P → IsStripEnd c Φ U |t₀| P → P ∉ markedCycle c z) :
    CoreStatement := by
  apply core_of_relative_boundary
  intro H hH c hcM hcL hcN
  have hatt : IsAttachment c := ⟨hcM, hcL, hcN⟩
  obtain ⟨p, hl, hp10, hpd⟩ := relative_common_landing_parabolic hcM hcL hcN
  have hp5 := hbridge c p hatt hl hp10 hpd
  have hcommon : CharacteristicCommonLanding c := (characteristic_common_iff_five hcM hl).mpr hp5
  have hl404 : Tendsto (ray (bchart c) 404) atBot (𝓝 p) := by
    obtain ⟨q, hq1, hq2⟩ := hcommon
    rwa [tendsto_nhds_unique hl hq1]
  obtain ⟨-, hper, -, -⟩ := characteristic_cycle_root_access hcM hl hcommon 0
  simp only [Function.iterate_zero, id] at hper
  have hd2 := hsimple c p hatt hl hp5 hpd
  obtain ⟨k, hk, hinj, h5k, hperk, hd1k, hd2k, htend⟩ := parabolic_data_at_cycle hp5 hper hpd hd2
  set z := (Tantibar c)^[k] p with hz
  have h3 : (c ^ 3).im ≠ 0 :=
    characteristic_nonsymmetric_of_critical_limit hcM hl hcommon ⟨k, htend⟩
  have hD : Data c z := ⟨h3, hinj, h5k, hperk, hd1k, hd2k, htend⟩
  obtain ⟨-, -, hroot, hacc₁⟩ := characteristic_cycle_root_access hcM hl hcommon k
  have hb := bchart_bottcher hcM
  have hl404k := ray_landing_orbit_of_forward 404 (tantibar_ray_of_mem hcM) hl404 k
  have hacc₂ : Access c z (ray (bchart c) (portraitNumerator 404 k)) :=
    hb.access_of_ray (not_dvd_portraitNumerator_404 hk) hl404k
  have hfr := hfront H c z hH hatt hD
  obtain ⟨-, -, hz5', hper', hd1', hd2', hcz'⟩ := hD
  obtain ⟨Φ, Ψ, U, R, hA, hR⟩ :=
    Submission.normalized_fatou_coordinates_five c z h3 hinj hz5' hper' hd1' hd2' hcz'
  have hD : Data c z := ⟨h3, hinj, hz5', hper', hd1', hd2', hcz'⟩
  refine ⟨z, ray (bchart c) (portraitNumerator 371 k), hD, hroot, hfr, hacc₁, Φ, Ψ, U, R,
    hA, hR, ?_⟩
  refine heightBound_of_attachment_pair hH isClosed_commonLandingLocus
    (component_subset_commonLandingLocus hH) (dvd_portraitNumerator_pair hk)
    (fun a haM ⟨q, h1, h2⟩ => subset_closure ⟨haM, commonLanding_of_cycle_pair haM hk h1 h2⟩)
    hcM hfr hcN hD hA hR hacc₁ hacc₂ (fun t₀ ht₀ ht0 => ?_)
  obtain ⟨P, hP, hend⟩ := exists_strip_left_end hD hA ht₀ (abs_pos.mpr ht0) le_rfl
  exact stripPackage_of_repelling hend hP (repelling_of_stripEnd hD hA (abs_pos.mpr ht0) hend hP
    (hcycle c z Φ U t₀ P hcM hD hA ht₀ ht0 hP hend))

end Submission.Obl.attachment_periodic_access_height
