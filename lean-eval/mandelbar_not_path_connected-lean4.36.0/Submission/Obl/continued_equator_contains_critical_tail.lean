import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.continued_equator_contains_critical_tail.Absorption
set_option linter.unusedVariables false

/-!
# Continuation of the repelling equator to the critical tail

The analytic chart gives a local reflection commuting with the odd return. Its
symmetric absorbing Fatou chart agrees with the supplied attracting coordinate
up to a real translation. Thus zero height fixes the critical tail by reflection,
which makes its original chart values real.
-/

open Complex Filter Topology Set Function
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis
open Submission.Obl.continued_equator_contains_critical_tail
open Submission.Obl.marked_parabolic_fatou_reflection
open Submission.Obl.normalized_fatou_coordinates_five

theorem Submission.continued_equator_contains_critical_tail : ∀ (c z : ℂ) (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ) (σ : ℂ → ℂ) (x₀ : ℝ), Complex.im (c ^ 3) ≠ 0 → Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) → (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) U U ∧ (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (w)) Filter.atTop (nhds z)) ∧ DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧ (∀ w ∈ U, Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (w)) = starRingEnd ℂ (Φ w) + 1 / 2) ∧ (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧ Filter.Eventually (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c) ∈ U) Filter.atTop) → (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) → Filter.Eventually (fun n : ℕ => (Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c))).im = 0) Filter.atTop → AnalyticAt ℂ σ z → deriv σ z ≠ 0 → x₀ < -R → (∀ x : ℝ, x < x₀ → (σ (Ψ (x : ℂ))).im = 0) → Filter.Eventually (fun n : ℕ => (σ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c)).im = 0) Filter.atTop := by
  intro c z Φ Ψ U R σ x₀ hnonreal hinj hfix hperiod hd1 hd2 ht hA hRep hheight hσ hdσ hx₀ hx
  obtain ⟨hU, hUconn, hmU, htU, hΦ, hiΦ, heΦ, hcover, hcriticalU⟩ := hA
  obtain ⟨hΨ, hiΨ, heΨ, htΨ⟩ := hRep
  obtain ⟨h, hh, hdh, hhz, hinv, hcomm, hchart⟩ :=
    reflection_from_repelling hfix hiΨ heΨ htΨ hσ hdσ hx
  obtain ⟨a, s, e, R1, C, ha, hF⟩ := exists_normalized_infinity hfix hd1 hd2
  let G : ℂ → ℂ := fun u => coord a z s ((Tantibar c)^[5] (uncoord a z s u))
  let B : ℂ → ℂ := fun u => coord a z s (conj (h (uncoord a z s u)))
  have hGdef : ∀ u, G u = coord a z s ((Tantibar c)^[5] (uncoord a z s u)) := fun _ => rfl
  have hBdef : ∀ u, B u = coord a z s (conj (h (uncoord a z s u))) := fun _ => rfl
  obtain ⟨hBlim, hBG, hBB⟩ := normalized_reflection ha hh hhz hdh hF hcomm hinv
  obtain ⟨p⟩ := exists_symmetric_petal (G := G) (B := B) hF hBlim hBG (eventually_add_ne_zero s)
  have hp : ∀ u ∈ petal p.R, u + s ≠ 0 := p.property
  let q := p.planeChart (z := z) ha hp
  have hqg : MapsTo ((Tantibar c)^[5]) q.source q.source :=
    p.maps_plane ha hp hGdef p.mapsG
  have hqJ : MapsTo (fun w => conj (h w)) q.source q.source :=
    p.maps_plane ha hp hBdef p.mapsB
  have hqeq : ∀ w ∈ q.source, q ((Tantibar c)^[5] w) = conj (q w) + 1 / 2 :=
    fun w hw => p.plane_odd_return (T := (Tantibar c)^[5]) ha hp hGdef hw
  have hqref : ∀ w ∈ q.source, q (conj (h w)) = conj (q w) :=
    fun w hw => p.plane_reflection (J := fun v => conj (h v)) ha hp hBdef hw
  have habs {w : ℂ}
      (hwt : Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z))
      (hwn : ∀ n : ℕ, (Tantibar c)^[10 * n] w ≠ z) :
      ∀ᶠ n in atTop, (Tantibar c)^[10 * n] w ∈ q.source :=
    absorbs_planeChart p ha hp hGdef hfix hwt hwn (even_step c w)
  have hzU : z ∉ U := by
    intro hz
    have he := congrArg Complex.re (heΦ z hz)
    rw [hfix] at he
    simp only [add_re, conj_re, div_ofNat_re, one_re] at he
    linarith
  have hUabs : ∀ w ∈ U, ∃ n : ℕ, (((Tantibar c)^[5])^[2])^[n] w ∈ q.source := by
    intro w hw
    have hne : ∀ n : ℕ, (Tantibar c)^[10 * n] w ≠ z := by
      intro n hn
      apply hzU
      have hm := ((hmU.iterate 2).iterate n) hw
      rwa [return_iterate, hn] at hm
    obtain ⟨n, hn⟩ := (habs (htU w hw) hne).exists
    exact ⟨n, by rwa [return_iterate]⟩
  obtain ⟨b, hb, hcompare⟩ := compare_coordinates (differentiable_return c)
    hU hΦ hiΦ hmU heΦ hcover q.open_source
    (p.analytic_planeChart ha hp).differentiableOn q.injOn hqg hqeq hUabs
  have hcriticalP : ∀ᶠ n in atTop, (Tantibar c)^[5 * n] c ∈ q.source :=
    odd_tail_of_even_tail hqg (habs (critical_even_tendsto ht)
      (fun n => iterate_c_ne hinj hfix (10 * n)))
  have hmS : MapsTo ((Tantibar c)^[5]) {w | w ∈ U ∧ (Φ w).im = 0}
      {w | w ∈ U ∧ (Φ w).im = 0} := by
    intro w hw
    refine ⟨hmU hw.1, ?_⟩
    rw [heΦ _ hw.1]
    simp only [add_im, conj_im, hw.2, neg_zero, div_ofNat_im, one_im, zero_div, add_zero]
  have hcriticalReal := odd_tail_of_even_tail hmS (hcriticalU.and hheight)
  filter_upwards [hcriticalP, hcriticalReal, ht.eventually hchart] with n hn hreal hchartn
  let w := (Tantibar c)^[5 * n] c
  have hqw : (q w).im = 0 := by
    rw [hcompare w ⟨hreal.1, hn⟩, add_im, hreal.2, hb, zero_add]
  have hfixed : conj (h w) = w :=
    q.injOn (hqJ hn) hn ((hqref w hn).trans (conj_eq_of_im_zero hqw))
  change (σ w).im = 0
  change σ (conj (h w)) = conj (σ w) at hchartn
  rw [hfixed] at hchartn
  have hi := congrArg Complex.im hchartn
  simp only [conj_im] at hi
  linarith
