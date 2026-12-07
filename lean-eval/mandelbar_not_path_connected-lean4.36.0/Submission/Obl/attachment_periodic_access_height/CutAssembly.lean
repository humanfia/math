import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.CycleExclusion

/-!
# The reduction with a parameter cut

`attachment_witness` produces the boundary data of the core statement at one attachment point
`c ∈ Mandelbar ∩ L ∩ closure (Mandelbar \ L)` (with `L = commonLandingLocus`) from the odd-five
bridge, the simplicity of the parabolic point and the attachment to `H` at that point.

If an open set `Q ∋ cW` has no point of `L` on its frontier, the relative wake cut by `Q` still
contains `H` (which is connected, lies in `L` and meets `Q`), and its frontier in `Mandelbar` adds
no new points: a point of `Mandelbar ∩ frontier Q` is not in `L`, hence strictly closer to
`Mandelbar \ L` than to `L`, hence away from the closure of the relative wake
(`relativeWake_cut_properties`). So the three inputs are needed only at attachment points in
`closure Q` (`core_of_three_inputs_cut`).
-/

open Complex Filter Topology Set Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.parabolic_basin_jordan_boundary (markedCycle)

namespace Submission.Obl.attachment_periodic_access_height

/-- **The boundary data at one attachment point**, from the three inputs at that point. -/
theorem attachment_witness {H : Set ℂ} (hH : H = connectedComponentIn AttractingFive cW) {c : ℂ}
    (hcM : c ∈ Mandelbar) (hcL : c ∈ commonLandingLocus)
    (hcN : c ∈ closure (Mandelbar \ commonLandingLocus))
    (hbridge : ∀ p : ℂ, Tendsto (ray (bchart c) 371) atBot (𝓝 p) →
      (Tantibar c)^[10] p = p → deriv ((Tantibar c)^[10]) p = 1 → (Tantibar c)^[5] p = p)
    (hsimple : ∀ p : ℂ, Tendsto (ray (bchart c) 371) atBot (𝓝 p) →
      (Tantibar c)^[5] p = p → deriv ((Tantibar c)^[10]) p = 1 →
      deriv (deriv ((Tantibar c)^[10])) p ≠ 0)
    (hfront : ∀ z : ℂ, Data c z → c ∈ frontier H) :
    ∃ (z : ℂ) (γ : ℝ → ℂ), Data c z ∧
      ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} \ {z}) ∧
      c ∈ frontier H ∧ Access c z γ ∧
      ∃ (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), Att c z Φ U ∧ Rep c z Ψ R ∧
        HeightBound c z γ Φ Ψ R := by
  obtain ⟨p, hl, hp10, hpd⟩ := relative_common_landing_parabolic hcM hcL hcN
  have hp5 := hbridge p hl hp10 hpd
  have hcommon : CharacteristicCommonLanding c := (characteristic_common_iff_five hcM hl).mpr hp5
  have hl404 : Tendsto (ray (bchart c) 404) atBot (𝓝 p) := by
    obtain ⟨q, hq1, hq2⟩ := hcommon
    rwa [tendsto_nhds_unique hl hq1]
  obtain ⟨-, hper, -, -⟩ := characteristic_cycle_root_access hcM hl hcommon 0
  simp only [Function.iterate_zero, id] at hper
  have hd2 := hsimple p hl hp5 hpd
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
  have hfr := hfront z hD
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
    (strip_end_not_mem_markedCycle c z Φ U t₀ P hcM hD hA ht₀ ht0 hP hend))

/-- **The relative wake cut by `Q`.** If no point of the common-landing locus lies on the frontier
of the open set `Q ∋ cW`, then `relativeWake ∩ Q` is an admissible wake whose Mandelbar frontier
consists of attachment points in `closure Q`. -/
theorem relativeWake_cut_properties {H : Set ℂ} (hH : H = connectedComponentIn AttractingFive cW)
    {Q : Set ℂ} (hQo : IsOpen Q) (hcWQ : cW ∈ Q)
    (hcut : ∀ a ∈ frontier Q, a ∉ commonLandingLocus) :
    IsOpen (relativeWake ∩ Q) ∧ cW ∈ relativeWake ∩ Q ∧ (0 : ℂ) ∉ closure (relativeWake ∩ Q) ∧
      H ⊆ relativeWake ∩ Q ∧
      ∀ c ∈ frontier (relativeWake ∩ Q) ∩ Mandelbar, c ∈ closure Q ∧ c ∈ commonLandingLocus ∧
        c ∈ closure (Mandelbar \ commonLandingLocus) := by
  obtain ⟨hopen, hmarked, hzero, hHB, hfr⟩ := relativeWake_properties hH
  have hHL := component_subset_commonLandingLocus hH
  have hcW : cW ∈ H := by
    rw [hH]
    exact mem_connectedComponentIn marked_mem_attractingFive
  refine ⟨hopen.inter hQo, ⟨hmarked, hcWQ⟩, fun h0 => hzero (closure_mono inter_subset_left h0),
    fun a ha => ⟨hHB ha, ?_⟩, ?_⟩
  · -- `H` is connected, lies in `L`, and meets `Q`
    have hHpc : IsPreconnected H := by
      rw [hH]
      exact isPreconnected_connectedComponentIn
    have hcov : H ⊆ Q ∪ (closure Q)ᶜ := by
      intro b hb
      by_cases hbQ : b ∈ closure Q
      · left
        by_contra hbQ'
        exact hcut b ⟨hbQ, by rwa [hQo.interior_eq]⟩ (hHL hb)
      · right
        exact hbQ
    exact hHpc.subset_left_of_subset_union hQo isClosed_closure.isOpen_compl
      ((disjoint_compl_right (a := closure Q)).mono_left subset_closure) hcov ⟨cW, hcW, hcWQ⟩ ha
  · rintro c ⟨hc, hcM⟩
    rcases frontier_inter_subset relativeWake Q hc with ⟨hcB, hcQ⟩ | ⟨hcB, hcQ⟩
    · obtain ⟨hcL, hcN⟩ := hfr c ⟨hcB, hcM⟩
      exact ⟨hcQ, hcL, hcN⟩
    · exfalso
      have hcL : c ∉ commonLandingLocus := hcut c hcQ
      have hLne : commonLandingLocus.Nonempty := ⟨cW, hHL hcW⟩
      have hpos : 0 < infDist c commonLandingLocus :=
        (isClosed_commonLandingLocus.notMem_iff_infDist_pos hLne).mp hcL
      have hN0 : infDist c (Mandelbar \ commonLandingLocus) = 0 :=
        infDist_zero_of_mem ⟨hcM, hcL⟩
      have hopen' : IsOpen {x : ℂ | infDist x (Mandelbar \ commonLandingLocus) <
          infDist x commonLandingLocus} :=
        isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)
      have hcmem : c ∈ {x : ℂ | infDist x (Mandelbar \ commonLandingLocus) <
          infDist x commonLandingLocus} := by
        show infDist c (Mandelbar \ commonLandingLocus) < infDist c commonLandingLocus
        rw [hN0]
        exact hpos
      obtain ⟨x, hxU, hxB⟩ := mem_closure_iff.mp hcB _ hopen' hcmem
      have hxB' : infDist x commonLandingLocus < infDist x (Mandelbar \ commonLandingLocus) := hxB
      have hxU' : infDist x (Mandelbar \ commonLandingLocus) < infDist x commonLandingLocus := hxU
      linarith

/-- **The core statement from the three inputs at attachment points in `closure Q`**, for any open
`Q ∋ cW` whose frontier avoids the common-landing locus. -/
theorem core_of_three_inputs_cut {Q : Set ℂ} (hQo : IsOpen Q) (hcWQ : cW ∈ Q)
    (hcut : ∀ a ∈ frontier Q, a ∉ commonLandingLocus)
    (hbridge : ∀ c p : ℂ, IsAttachment c → c ∈ closure Q →
      Tendsto (ray (bchart c) 371) atBot (𝓝 p) →
      (Tantibar c)^[10] p = p → deriv ((Tantibar c)^[10]) p = 1 → (Tantibar c)^[5] p = p)
    (hsimple : ∀ c p : ℂ, IsAttachment c → c ∈ closure Q →
      Tendsto (ray (bchart c) 371) atBot (𝓝 p) →
      (Tantibar c)^[5] p = p → deriv ((Tantibar c)^[10]) p = 1 →
      deriv (deriv ((Tantibar c)^[10])) p ≠ 0)
    (hfront : ∀ (H : Set ℂ) (c z : ℂ), H = connectedComponentIn AttractingFive cW →
      IsAttachment c → c ∈ closure Q → Data c z → c ∈ frontier H) :
    CoreStatement := by
  intro H hH
  obtain ⟨hopen, hmarked, hzero, hHB, hfr⟩ := relativeWake_cut_properties hH hQo hcWQ hcut
  refine ⟨relativeWake ∩ Q, hopen, hmarked, hzero, hHB, fun c hc _ => ?_⟩
  obtain ⟨hcQ, hcL, hcN⟩ := hfr c hc
  have hatt : IsAttachment c := ⟨hc.2, hcL, hcN⟩
  exact attachment_witness hH hc.2 hcL hcN (hbridge c · hatt hcQ) (hsimple c · hatt hcQ)
    (hfront H c · hH hatt hcQ)

end Submission.Obl.attachment_periodic_access_height
