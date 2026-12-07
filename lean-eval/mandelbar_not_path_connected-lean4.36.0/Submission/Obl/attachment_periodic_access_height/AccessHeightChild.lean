import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.CutAssembly

/-!
# The access height at an attachment point with given parabolic data

This is the content of the split child `attachment_periodic_access_height` (o111; the same statement as the superseded o107): at an
attachment point `c` of the common-landing locus, with simple parabolic data `Data c z` and
`c ∈ frontier H`, there is a periodic escaping access to `z` and one normalized coordinate pair
with the height bound (`access_height_of_data`). No numerical input is needed: the landing point
`p` of the ray `371/1023` is neutral (`relative_common_landing_parabolic`), so a critical point of
`F` lies in its basin (`exists_critical_point_neutral`), and the critical orbit, which tends to the
cycle of `z`, tends to the cycle of `p`. Hence `z` is on the orbit of `p` (`landing_in_data_cycle`),
`f^5 p = p`, and the rays `portraitNumerator 371 k`, `portraitNumerator 404 k` land at `z`.

`closure_bottcher_landing_eq` identifies the locus written with an arbitrary Böttcher coordinate
(as in the split) with `commonLandingLocus`.
-/

open Complex Filter Topology Set Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

/-- **Critical capture.** A neutral `F`-fixed point `p` lies on the cycle of the point `z` of the
parabolic data. -/
theorem landing_in_data_cycle {c z p : ℂ} (hD : Data c z) (hp10 : (Tantibar c)^[10] p = p)
    (hpd : deriv ((Tantibar c)^[10]) p = 1) : ∃ k : ℕ, k < 10 ∧ z = (Tantibar c)^[k] p := by
  obtain ⟨w, hwI, hdw⟩ := exists_critical_point_neutral hp10 hpd
  obtain ⟨j, -, hjw⟩ := exists_iterate_eq_zero_of_deriv_eq_zero hdw
  have hA := tendsto_critical_value_ten (interior_subset hwI) hjw
  obtain ⟨-, -, -, -, -, -, hzt⟩ := hD
  have hB : Tendsto (fun m : ℕ => (Tantibar c)^[10 * m] c) atTop (𝓝 z) := by
    have h2 : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
      tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
    refine (hzt.comp h2).congr (fun m => ?_)
    simp only [Function.comp_apply]
    congr 1
    ring
  have hzeq : z = (Tantibar c)^[j + 1] p := tendsto_nhds_unique hB hA
  have hper : IsPeriodicPt (Tantibar c) 10 p := hp10
  exact ⟨(j + 1) % 10, Nat.mod_lt _ (by norm_num), by rw [hzeq, hper.iterate_mod_apply]⟩

/-- **The access height at an attachment point with given simple parabolic data.** -/
theorem access_height_of_data {H : Set ℂ} (hH : H = connectedComponentIn AttractingFive cW)
    {c z : ℂ} (hcM : c ∈ Mandelbar) (hcL : c ∈ commonLandingLocus)
    (hcN : c ∈ closure (Mandelbar \ commonLandingLocus)) (hD : Data c z)
    (hcH : c ∈ frontier H) :
    ∃ γ : ℝ → ℂ, Access c z γ ∧ ∃ (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ),
      Att c z Φ U ∧ Rep c z Ψ R ∧ HeightBound c z γ Φ Ψ R := by
  obtain ⟨p, hl, hp10, hpd⟩ := relative_common_landing_parabolic hcM hcL hcN
  obtain ⟨k, hk10, hzk⟩ := landing_in_data_cycle hD hp10 hpd
  have hz5 : (Tantibar c)^[5] z = z := hD.2.2.1
  -- `f^5 p = p`
  have hback : (Tantibar c)^[10 - k] z = p := by
    rw [hzk, ← iterate_add_apply, show 10 - k + k = 10 by omega, hp10]
  have hp5 : (Tantibar c)^[5] p = p := by
    rw [← hback, ← iterate_add_apply, add_comm, iterate_add_apply, hz5]
  have hcommon : CharacteristicCommonLanding c := (characteristic_common_iff_five hcM hl).mpr hp5
  have hl404 : Tendsto (ray (bchart c) 404) atBot (𝓝 p) := by
    obtain ⟨q, hq1, hq2⟩ := hcommon
    rwa [tendsto_nhds_unique hl hq1]
  obtain ⟨-, -, -, hacc₁⟩ := characteristic_cycle_root_access hcM hl hcommon k
  rw [← hzk] at hacc₁
  have hb := bchart_bottcher hcM
  have hl404k := ray_landing_orbit_of_forward 404 (tantibar_ray_of_mem hcM) hl404 k
  rw [← hzk] at hl404k
  have hacc₂ : Access c z (ray (bchart c) (portraitNumerator 404 k)) :=
    hb.access_of_ray (not_dvd_portraitNumerator_404 hk10.le) hl404k
  obtain ⟨h3, hinj, hz5', hper', hd1', hd2', hcz'⟩ := hD
  obtain ⟨Φ, Ψ, U, R, hA, hR⟩ :=
    Submission.normalized_fatou_coordinates_five c z h3 hinj hz5' hper' hd1' hd2' hcz'
  have hD : Data c z := ⟨h3, hinj, hz5', hper', hd1', hd2', hcz'⟩
  refine ⟨ray (bchart c) (portraitNumerator 371 k), hacc₁, Φ, Ψ, U, R, hA, hR, ?_⟩
  refine heightBound_of_attachment_pair hH isClosed_commonLandingLocus
    (component_subset_commonLandingLocus hH) (dvd_portraitNumerator_pair hk10.le)
    (fun a haM ⟨q, h1, h2⟩ => subset_closure ⟨haM, commonLanding_of_cycle_pair haM hk10.le h1 h2⟩)
    hcM hcH hcN hD hA hR hacc₁ hacc₂ (fun t₀ ht₀ ht0 => ?_)
  obtain ⟨P, hP, hend⟩ := exists_strip_left_end hD hA ht₀ (abs_pos.mpr ht0) le_rfl
  exact stripPackage_of_repelling hend hP (repelling_of_stripEnd hD hA (abs_pos.mpr ht0) hend hP
    (strip_end_not_mem_markedCycle c z Φ U t₀ P hcM hD hA ht₀ ht0 hP hend))

/-- The common-landing locus written with an arbitrary Böttcher coordinate. -/
theorem closure_bottcher_landing_eq :
    closure {c : ℂ | c ∈ Mandelbar ∧ ∃ b : OpenPartialHomeomorph ℂ ℂ, Bottcher c b ∧
      ∃ p : ℂ, Tendsto (ray b 371) atBot (𝓝 p) ∧ Tendsto (ray b 404) atBot (𝓝 p)} =
      commonLandingLocus := by
  unfold commonLandingLocus
  congr 1
  ext c
  constructor
  · rintro ⟨hcM, b, hb, p, h1, h2⟩
    refine ⟨hcM, p, ?_, ?_⟩
    · rwa [← ray_eq_bchart_ray hcM hb]
    · rwa [← ray_eq_bchart_ray hcM hb]
  · rintro ⟨hcM, p, h1, h2⟩
    exact ⟨hcM, bchart c, bchart_bottcher hcM, p, h1, h2⟩

/-- **The split child `attachment_periodic_access_height` (o111; the same statement as the superseded o107)**, in its frozen form (as
circulated by x0306). Proved from `access_height_of_data`. -/
theorem relative_access_height_frozen : ∀ (L H : Set ℂ) (c z : ℂ), (fun (F : ℂ → ℕ → ℂ → ℂ) (r : OpenPartialHomeomorph ℂ ℂ → ℤ → ℝ → ℂ) => (fun (D : ℂ → OpenPartialHomeomorph ℂ ℂ → Prop) => L = closure {c : ℂ | c ∈ LeanEval.ComplexAnalysis.Mandelbar ∧ ∃ b : OpenPartialHomeomorph ℂ ℂ, D c b ∧ ∃ p : ℂ, Filter.Tendsto (r b 371) Filter.atBot (nhds p) ∧ Filter.Tendsto (r b 404) Filter.atBot (nhds p)} → (H = connectedComponentIn {a : ℂ | ∃ p : ℂ, F a 5 p = p ∧ (∀ n : ℕ, 0 < n → n < 5 → F a n p ≠ p) ∧ ‖deriv (F a 10) p‖ < 1} (Complex.mk (-5883 / 5000) (447 / 2500))) → c ∈ LeanEval.ComplexAnalysis.Mandelbar → c ∈ L ∩ closure (LeanEval.ComplexAnalysis.Mandelbar \ L) → (Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => F c n 0) ∧ F c 5 z = z ∧ (∀ n : ℕ, 0 < n → n < 5 → F c n z ≠ z) ∧ deriv (F c 10) z = 1 ∧ deriv (deriv (F c 10)) z ≠ 0 ∧ Filter.Tendsto (fun n : ℕ => F c (5 * n) c) Filter.atTop (nhds z)) → ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M} \ {z}) → c ∈ frontier H → ∃ γ : ℝ → ℂ, (Continuous (γ) ∧ Function.Injective (γ) ∧ Filter.Tendsto (γ) Filter.atBot (nhds z) ∧ (∀ s : ℝ, F c 10 ((γ) s) = (γ) (s + 1)) ∧ (∀ s : ℝ, ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n ((γ) s)‖ ≤ M)) ∧ (∀ s t : ℝ, (γ) s ≠ F c 5 ((γ) t))) ∧ ∃ (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (F c 5) U U ∧ (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => F c (10 * n) w) Filter.atTop (nhds z)) ∧ DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧ (∀ w ∈ U, Φ (F c 5 w) = starRingEnd ℂ (Φ w) + 1 / 2) ∧ (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧ Filter.Eventually (fun n : ℕ => F c (10 * n) c ∈ U) Filter.atTop) ∧ (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → F c 5 (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) ∧ ∃ t : ℝ, Filter.Eventually (fun n : ℕ => (Φ (F c (10 * n) c)).im = t) Filter.atTop ∧ ∀ a : ℝ, ∃ (q : ℝ) (ξ : ℂ), q < a ∧ ξ.re < -R - 2 ∧ Ψ ξ = (γ) q ∧ |t| ≤ |ξ.im|) (fun (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) => b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖F c n w‖ ≤ M)} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ b.source → b (F c 1 w) = (starRingEnd ℂ (b w)) ^ 2) ∧ Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ)))) (fun (c : ℂ) (n : ℕ) => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n) (fun (b : OpenPartialHomeomorph ℂ ℂ) (k : ℤ) (s : ℝ) => b.symm (Complex.exp (Complex.ofReal (Real.rpow 1024 s) + Complex.ofReal (2 * Real.pi * (k : ℝ) / 1023) * Complex.I))) := by
  intro L H c z
  simp only []
  intro hL hH hcM hcB hD _ hcH
  have hL' : L = commonLandingLocus := by
    rw [hL, ← closure_bottcher_landing_eq]
    rfl
  subst hL'
  have hH' : H = connectedComponentIn AttractingFive cW := hH
  obtain ⟨γ, hacc, Φ, Ψ, U, R, hA, hR, hHB⟩ := access_height_of_data hH' hcM hcB.1 hcB.2 hD hcH
  exact ⟨γ, hacc, Φ, Ψ, U, R, hA, hR, hHB⟩

end Submission.Obl.attachment_periodic_access_height
